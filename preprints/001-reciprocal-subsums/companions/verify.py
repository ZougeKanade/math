"""Offline checks for the two companion proofs. Python 3.11+, no downloads."""
import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / "lean"
BASE_ID = "ddbba3499ec31e0f67bd7cbd4cdf219e494f005ecbd232b578e865a3c96ddb74"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8-sig")


def axioms(source, output):
    names = re.findall(r"(?m)^#print axioms (\w+\.\w+)", read(source))
    rows = re.findall(r"'(\w+\.\w+)' depends on axioms:\s*\[([^\]]*)\]", output)
    check(names and sorted(names) == sorted(n for n, _ in rows)
          and len(set(names)) == len(rows), f"Incomplete axiom report for {source}")
    result = {}
    for name, body in rows:
        used = set(map(str.strip, body.split(",")))
        check(used <= STANDARD, f"Unexpected axioms for {name}: {used}")
        result[name] = sorted(used)
    return result


def inputs(parts):
    paths = {"P312": BASE}
    paths.update({"P312" + part: ROOT / ("Part-" + part) / "lean" for part in parts})
    ids, modules, deps = {}, {}, {}
    for ns, root in paths.items():
        manifest = root / "SHA256SUMS"
        ids[ns] = sha(manifest)
        sources = sorted((root / ns).glob("*.lean"))
        pending = {p.relative_to(root).as_posix() for p in sources}
        if ns == "P312":
            check(ids[ns] == BASE_ID, "Part I snapshot changed")
            pending.update(["lean-toolchain", "lakefile.toml", "lake-manifest.json"])
        else:
            pending.update(["AxiomAudit.lean", "audit-output.txt"])
        for row in read(manifest).splitlines():
            expected, name = row.split("  ", 1)
            check(name in pending and sha(root / name) == expected, f"Mismatch: {ns}/{name}")
            pending.remove(name)
        check(not pending, f"Unlisted inputs: {pending}")
        if ns != "P312":
            axioms(root / "AxiomAudit.lean", read(root / "audit-output.txt"))
        for path in sources:
            mod = ns + "." + path.stem
            modules[mod] = path
            deps[mod] = set(re.findall(
                r"(?m)^(?:public\s+)?import\s+(P312\w*\.\w+)\s*$", read(path)))
    seen = set()
    todo = ["P312.Audit"] + ["P312" + part + ".MainResults" for part in parts]
    while todo:
        mod = todo.pop()
        if mod not in seen:
            check(mod in modules, f"Missing module: {mod}")
            seen.add(mod)
            todo.extend(deps[mod])
    check(seen == set(modules), f"Unreachable modules: {set(modules) - seen}")
    list(graphlib.TopologicalSorter(deps).static_order())
    return paths, ids, modules, deps


def schedule(deps, jobs, run):
    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    waiting, active = [], {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            waiting.extend(graph.get_ready())
            while waiting and len(active) < jobs:
                mod = waiting.pop(0)
                active[pool.submit(run, mod)] = mod
            finished, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                future.result()
                graph.done(active.pop(future))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=["II", "III", "both"], default="both")
    parser.add_argument("--check-only", action="store_true",
                        help="Check digests, local imports and recorded axiom lists only")
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--packages", type=Path, help="Prebuilt .lake/packages directory")
    parser.add_argument("--out", type=Path, help="New output directory")
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=1)
    parser.add_argument("--replay", action="store_true", help="Replay every local module")
    args = parser.parse_args()
    parts = ("II", "III") if args.part == "both" else (args.part,)
    paths, ids, modules, deps = inputs(parts)
    print(f"Inputs checked: {len(modules)} modules", ids, flush=True)
    if args.check_only:
        return
    if not (args.bin and args.packages and args.out):
        parser.error("Supply --bin, --packages and --out for compilation")
    out = args.out.resolve()
    suffix = ".exe" if os.name == "nt" else ""
    lean = args.bin.resolve() / ("lean" + suffix)
    checker = lean.with_name("leanchecker" + suffix)
    search = [out]
    for pkg in json.loads(read(BASE / "lake-manifest.json"))["packages"]:
        dep = args.packages.resolve() / pkg["name"]
        head = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"],
                                       text=True).strip()
        check(head == pkg["rev"], f"Dependency revision mismatch: {dep}")
        lib = dep / ".lake/build/lib/lean"
        # Lake's lock also contains build-time tools with no imported modules.
        if lib.is_dir():
            search.append(lib)
    env = os.environ.copy()
    for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env.update(LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="1",
               PATH=str(lean.parent) + os.pathsep + env.get("PATH", ""))
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    check("4.36.0" in version and LEAN_COMMIT in version, version)
    check(not args.replay or checker.is_file(), f"Missing {checker}")
    out.mkdir(parents=True, exist_ok=False)
    logs = out / "logs"
    logs.mkdir()
    for ns in paths:
        (out / ns).mkdir()
    print(version, flush=True)

    def run(tag, cwd, command):
        start = time.time()
        proc = subprocess.run(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        end = time.time()
        body = proc.stdout.decode("utf-8", errors="replace").replace("\r", "")
        log = logs / (tag + ".txt")
        log.write_bytes(body.encode())
        record = dict(command=list(map(str, command)), start=start, end=end,
                      exit=proc.returncode, log_sha256=sha(log))
        (logs / (tag + ".json")).write_text(json.dumps(record), encoding="utf-8")
        print(tag, proc.returncode, round(end - start, 2), flush=True)
        check(proc.returncode == 0 and "error:" not in body and "warning:" not in body,
              f"See {log}")
        return body

    def compile_one(mod):
        source = modules[mod]
        obj = out / source.parent.name / (source.stem + ".olean")
        body = run("build-" + mod, source.parents[1],
                   [lean, "-j1", "-o", obj, source.relative_to(source.parents[1])])
        check(obj.is_file(), f"Missing {obj}")
        if mod == "P312.Audit":
            axioms(source, body)

    def replay(mod):
        body = run("replay-" + mod, modules[mod].parents[1], [checker, "-v", mod])
        check("replaying " + mod in body, f"Missing replay for {mod}")

    schedule(deps, args.jobs, compile_one)
    reports = {}
    for part in parts:
        root = paths["P312" + part]
        source = root / "AxiomAudit.lean"
        body = run("axioms-" + part, root, [lean, "-j1", source.name])
        report = axioms(source, body)
        check(report == axioms(source, read(root / "audit-output.txt")),
              f"Axiom dependencies changed in Part {part}")
        reports[part] = len(report)
    if args.replay:
        schedule({mod: set() for mod in modules}, args.jobs, replay)
    check(inputs(parts)[1] == ids, "Inputs changed during verification")
    summary = dict(manifests=ids, compiler=version, modules=len(modules),
                   axiom_reports=reports, replay=args.replay)
    (out / "verified.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("Verified", summary)


if __name__ == "__main__":
    main()
