"""Offline verification of the P312 sources with an existing Mathlib cache.

Python 3.11+. No dependency resolution or downloads. Use an empty output
location. Optionally replay this project's declarations with leanchecker.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    names = {p.relative_to(ROOT).as_posix() for p in (ROOT/'P312').glob('*.lean')}
    names.update(['lakefile.toml', 'lean-toolchain', 'lake-manifest.json'])
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        expected, name = line.split('  ')
        require(name in names and digest(ROOT/name) == expected, 'input mismatch: '+name)
        names.remove(name)
    require(not names, 'unlisted inputs: '+repr(names))
    return digest(ROOT/'SHA256SUMS')


def order():
    seen, active, result = set(), set(), []
    def visit(mod):
        if mod in seen:
            return
        require(mod not in active, 'cyclic import: '+mod)
        active.add(mod)
        text = (ROOT/'P312'/(mod+'.lean')).read_text(encoding='utf-8-sig')
        for dep in re.findall(r'(?m)^(?:public )?import P312\.(\w+)\s*$', text):
            visit(dep)
        active.remove(mod)
        seen.add(mod)
        result.append(mod)
    visit('Audit')
    require(seen == {p.stem for p in (ROOT/'P312').glob('*.lean')}, 'unreachable source')
    return result


def audit(log):
    source = (ROOT/'P312/Audit.lean').read_text(encoding='utf-8')
    expected = set(re.findall(r'(?m)^#print axioms (P312\.\w+)', source))
    got = re.findall(r"'(P312\.\w+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require(expected and {n for n,_ in got} == expected and len(got) == len(expected),
            'missing or duplicate axiom results')
    for name, axioms in got:
        require(set(map(str.strip, axioms.split(','))) <= STANDARD, 'unexpected axiom: '+name)
    print(len(got), 'axiom reports checked')


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--bin', type=Path, required=True, help='installed Lean toolchain bin directory')
    a.add_argument('--packages', type=Path, required=True, help='prebuilt .lake/packages directory')
    a.add_argument('--out', type=Path, required=True, help='new output directory')
    a.add_argument('--replay', action='store_true', help='also run leanchecker per project module')
    a.add_argument('--prefix', nargs=argparse.REMAINDER, default=[],
                   help='optional local resource guard command, followed by its arguments')
    args = a.parse_args()
    key = inputs()
    mods = order()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    (out/'P312').mkdir()
    logs = out/'logs'
    logs.mkdir()
    exe = '.exe' if os.name == 'nt' else ''
    lean = args.bin.resolve()/('lean'+exe)
    checker = args.bin.resolve()/('leanchecker'+exe)
    packages = json.loads((ROOT/'lake-manifest.json').read_bytes())['packages']
    paths = [out]
    for pkg in packages:
        dep = args.packages.resolve()/pkg['name']
        revision = subprocess.check_output(['git', '-C', str(dep), 'rev-parse', 'HEAD'],
                                           text=True).strip()
        require(revision == pkg['rev'], 'dependency revision mismatch: '+pkg['name'])
        paths.append(dep/'.lake/build/lib/lean')
    env = os.environ.copy()
    env.pop('LEAN_SYSROOT', None)
    env.pop('LEAN_SRC_PATH', None)
    env.update(LEAN_PATH=os.pathsep.join(map(str,paths)), LEAN_NUM_THREADS='1',
               PATH=str(lean.parent)+os.pathsep+env['PATH'])
    version = subprocess.check_output([str(lean),'--version'],env=env,text=True).strip()
    require('4.36.0' in version and COMMIT in version, 'unexpected compiler: '+version)
    info = dict(manifest=key, version=version, modules=mods, lean_path=env['LEAN_PATH'],
                replay=args.replay)
    (logs/'inputs.json').write_text(json.dumps(info,indent=2),encoding='utf-8')
    print(version, key, flush=True)

    def run(tag, argv):
        start = time.monotonic()
        while True:
            r = subprocess.run(args.prefix+argv, cwd=ROOT, env=env,
                               stdin=subprocess.DEVNULL, capture_output=True)
            if r.stderr.strip()!=b'busy' or time.monotonic()-start>1200:
                break
            time.sleep(1.2)
        sec = round(time.monotonic()-start,3)
        body = (r.stdout+b'\n'+r.stderr).decode('utf-8',errors='replace').replace('\r','')
        (logs/(tag+'.txt')).write_text(body,encoding='utf-8')
        record = dict(tag=tag,exit=r.returncode,elapsed_including_wait=sec,argv=args.prefix+argv)
        with (logs/'commands.jsonl').open('a',encoding='utf-8') as f:
            f.write(json.dumps(record)+'\n')
        print(tag,r.returncode,sec,flush=True)
        require(r.returncode==0 and 'error:' not in body and 'warning:' not in body,
                'check diagnostics in '+str(logs/(tag+'.txt')))
        if args.prefix:
            time.sleep(.35)
        return body

    for mod in mods:
        obj = out/'P312'/(mod+'.olean')
        body = run('build-'+mod,[str(lean),'-j1','-o',str(obj),'P312/'+mod+'.lean'])
        require(obj.is_file(),'missing object: '+mod)
        if mod=='Audit':
            audit(body)
    if args.replay:
        for mod in mods:
            body = run('replay-'+mod,[str(checker),'-v','P312.'+mod])
            require(('replaying P312.'+mod) in body, 'missing replay: '+mod)
    require(key==inputs(),'inputs changed during verification')
    print('Complete',len(mods),'modules. Kernel replay requested:',args.replay)


if __name__=='__main__':
    main()
