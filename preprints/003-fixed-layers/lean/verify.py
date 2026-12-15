"""Offline reconstruction, compilation and optional kernel replay for preprint 003."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
COMMIT = "bc079c289aeb68e72d51cefb41f71dac3a6fd677"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FIT = "New.Congruences.FitTwistsExist"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(cond, why):
    if not cond:
        raise SystemExit(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def inputs():
    files = {p.name for p in ROOT.glob("*.lean")}
    files.update(p.relative_to(ROOT).as_posix() for p in (ROOT / "FixedLayers").glob("*.lean"))
    files.update({"lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py", "modules.json"})
    for row in (ROOT / "SHA256SUMS").read_text("utf8").splitlines():
        h, f = row.split("  ", 1)
        require(f in files and sha((ROOT / f).read_bytes()) == h, "input mismatch: " + f)
        files.remove(f)
    require(not files, "unlisted inputs: " + repr(files))
    plan = json.loads((ROOT / "modules.json").read_bytes())
    names = [m["name"] for m in plan["modules"]]
    require(len(set(names)) == len(names) == 929 and plan["commit"] == COMMIT, "wrong plan")
    print("Verified 116 public Lean files, the build inputs and the reconstruction plan.")
    return plan


def split_fit(raw):
    # Local adaptation of the proof tail. The original declaration and
    # imports remain in the last file. The three predecessors hold earlier lemmas.
    tail = """  have h_small : D.HasSmallRatios θ :=
    { coprime := h_coprime
      height_le := fun j p s hp => HeightLe.of_le h_error fun κ => h_ratio κ j p s hp }
  have h_bound : ∀ j : D.LiftIndex, ∃ γ : ℕ → ℝ, D.IsDenominatorBound θ j γ := by
    intro j
    exact ⟨_, sum_clearingBound_add_padicValNat_le D, fun κ => h_denominators κ j⟩
  exact ⟨θ, { toHasSmallRatios := h_small, exists_denominator_bound := h_bound }⟩
"""
    lines = raw.splitlines(keepends=True)[:530] + tail.encode().splitlines(keepends=True)
    parts = {FIT+"Part1": b"".join(lines[:256])}
    for i, (left, right) in enumerate([(256,403), (404,512), (513,537)], 1):
        header = lines[:5] + [f"import {FIT}Part{i}\n".encode()] + lines[5:45]
        parts[FIT + ("Part"+str(i+1) if i < 3 else "")] = b"".join(header + lines[left:right])
    parts[FIT] += b"\n"
    return parts


def reconstruct(plan, upstream, src):
    rows = plan["modules"]
    paths = [m["git_path"] for m in rows if "git_path" in m]
    require(len(paths) == 810, "wrong external source count")
    request = "".join(f"{COMMIT}:{p}\n" for p in paths).encode()
    env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    stream = subprocess.check_output(["git", "-C", str(upstream), "cat-file", "--batch"],
                                     input=request, env=env)
    offset, git_files = 0, {}
    for f in paths:
        end = stream.index(b"\n", offset)
        item = stream[offset:end].split()
        require(len(item) == 3 and item[1] == b"blob", "missing Git object: " + f)
        size = int(item[2])
        git_files[f] = stream[end+1:end+size+1]
        offset = end+size+2
    fit_path = next(m["git_path"] for m in rows if m["name"] == FIT)
    require(sha(git_files[fit_path]) == plan["original_fit_sha256"], "unexpected FitTwistsExist")
    parts = split_fit(git_files[fit_path])
    seen, names = set(), {m["name"] for m in rows}
    for m in rows:
        name = m["name"]
        require(re.fullmatch(r"[\w.']+", name) and all(name.split(".")), "bad module name")
        rel = Path(*name.split(".")).with_suffix(".lean")
        if name in parts:
            raw = parts[name]
        elif "git_path" in m:
            raw = git_files[m["git_path"]]
        else:
            raw = (ROOT / rel).read_bytes()
            # Five local files had one CRLF each in the checked sources.
            if m.get("crlf_lines"):
                ll = raw.split(b"\n")
                for i in m["crlf_lines"]:
                    ll[i-1] += b"\r"
                raw = b"\n".join(ll)
        require(sha(raw) == m["sha256"], "checked source mismatch: " + name)
        imports = set(re.findall(r"(?m)^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)",
                                 raw.decode("utf8")))
        require((imports & names) <= seen, "out-of-order import in " + name)
        target = src / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        seen.add(name)
    print("Reconstructed and rehashed all 929 modules.", flush=True)


def check_axioms(source, text):
    expected = re.findall(r"(?m)^#print axioms ([\w.]+)", source.read_text("utf8"))
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require(sorted(expected) == sorted(n for n,_ in reports), "axiom report mismatch: "+str(source))
    for n, axioms in reports:
        require(set(map(str.strip, axioms.split(","))) <= STANDARD, "unexpected axiom: "+n)


def build(args, plan, out):
    bindir = args.bin.resolve()
    ext = ".exe" if os.name == "nt" else ""
    lean, checker = (str(bindir / (s+ext)) for s in ["lean", "leanchecker"])
    lib, logs = out / "lib", out / "logs"
    lib.mkdir()
    logs.mkdir()
    search = [lib]
    packages = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    for pkg in packages:
        dep = args.packages.resolve() / pkg["name"]
        rev = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"], text=True)
        require(rev.strip() == pkg["rev"], "dependency mismatch: "+pkg["name"])
        search.append(dep / ".lake/build/lib/lean")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="1",
               PATH=str(bindir)+os.pathsep+os.environ["PATH"])
    for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(key, None)
    version = subprocess.check_output([lean,"--version"], env=env, text=True)
    require("4.36.0" in version and LEAN_COMMIT in version, "unexpected compiler: "+version)
    print(version.strip(), flush=True)
    options = ["-j1", "--tstack=400000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
               "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true", "-DmaxHeartbeats=4000000"]
    for mode in (["build","replay"] if args.replay else ["build"]):
        for idx, m in enumerate(plan["modules"], 1):
            name = m["name"]
            rel = Path(*name.split("."))
            source = (out / "src" / rel).with_suffix(".lean")
            obj = (lib / rel).with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            cmd = ([lean, str(source), "-o", str(obj), "-i", str(obj.with_suffix(".ilean")),
                    "--root="+str(out / "src"), *options] if mode == "build"
                   else [checker, name, "--verbose"])
            print(mode, idx, name, flush=True)
            proc = subprocess.run(args.prefix+cmd, env=env, cwd=lib, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = logs / (mode+"-"+name+".txt")
            log.write_bytes(proc.stdout)
            require(proc.returncode == 0 and obj.is_file(), "failed, see "+str(log))
            text = proc.stdout.decode("utf8", errors="replace")
            if mode == "build":
                check_axioms(source, text)
            else:
                require(re.findall(r"(?m)^replaying ([^\s]+)", text) == [name], "check "+str(log))
    print("All requested checks passed.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--inputs-only", action="store_true", help="check the public snapshot")
    modes.add_argument("--prepare-only", action="store_true", help="also reconstruct all sources")
    modes.add_argument("--replay", action="store_true", help="compile and replay each module")
    ap.add_argument("--upstream", type=Path, help="local goldbach-proofs Git repository")
    ap.add_argument("--out", type=Path, help="new directory, outside the checked sources")
    ap.add_argument("--packages", type=Path, help="prebuilt .lake/packages")
    ap.add_argument("--bin", type=Path, help="Lean toolchain bin directory")
    ap.add_argument("--prefix", nargs=argparse.REMAINDER, default=[], help="optional command guard")
    args = ap.parse_args()
    plan = inputs()
    if args.inputs_only:
        return
    require(args.upstream and args.out, "supply --upstream and --out")
    if not args.prepare_only:
        require(args.bin and args.packages, "supply --bin and --packages")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    reconstruct(plan, args.upstream.resolve(), out / "src")
    if not args.prepare_only:
        build(args, plan, out)


if __name__ == "__main__":
    main()

