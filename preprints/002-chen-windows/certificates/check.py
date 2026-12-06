"""Reproduce the three rational calculations and bind output to source bytes."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent

def check(name):
    if name not in ("lower", "lower_grid", "upper"):
        raise ValueError(name)
    source = root / (name + ".py")
    digest = sha256(source.read_bytes()).hexdigest()
    started = datetime.now(timezone.utc)
    run = subprocess.run([sys.executable, "-B", source.name], cwd=root,
                         capture_output=True, text=True, check=True)
    if run.stderr or digest != sha256(source.read_bytes()).hexdigest():
        raise RuntimeError("Diagnostics or concurrent source change", run.stderr)
    return dict(command="python -B " + source.name, python=sys.version.split()[0],
                sha256=digest, started=started.isoformat(),
                finished=datetime.now(timezone.utc).isoformat(),
                exit=run.returncode, output=run.stdout.splitlines())

if __name__ == "__main__":
    for item in (sys.argv[1:] or ["lower", "lower_grid", "upper"]):
        print(json.dumps(check(item)), flush=True)
