"""Independent integer check of the primitive table in upper.py.

Run with Python 3 and no optimization. Only the unmodified source prefix
ending after the construction of both tables is executed. At each return
from table(), a profile hook reads the otherwise discarded jF. No file in
the certificate is rewritten. The checked prefix is pinned below by its
SHA-256 after universal newline normalization.

Reference versions, SHA-256 with LF newlines
  upper.py   dc114863708e3fdbafe3ad2ff62aa450365cb47ba5cfaa0afd183459ed098df4

The check concerns the finite table inequalities. Divide the integer
endpoints by B to recover rational bounds. Interpolation, integration,
the choice of cells and the final sum require separate checks.
"""

import hashlib
from pathlib import Path
import sys


PREFIX_SHA = "eaaf78865fee4c1848c633ff9116cf34ca592b6e583d9c46898c0677e0e9213e"


def check(jf, jF, upper, n, B):
    assert (n, B) == (10000, 10**18)
    m = 11*n - 1
    assert len(jf) == len(jF) == m+1
    assert all(type(z) is int for arr in (jf, jF) for z in arr)
    assert not any(jf[:2*n+1]) and not any(jF[:n+1])
    sign = 1 if upper else -1
    prev = None
    for i in range(n, m+1):
        # Construct witnesses for the f and F endpoints independently.
        values = []
        for w in (jF[i-n], 2*B+jf[i-n]):
            q, r = divmod(n*w, i)
            v = q + int(upper and r != 0)
            assert sign*(i*v - n*w) >= 0, ("divides", upper, i)
            values.append(v)
        if prev is not None:
            for arr, u, v in zip((jf, jF), prev, values):
                if arr is jf and i <= 2*n:
                    continue  # The exact zero alternative was checked above.
                # Clear 2 B n^3 from updates with h = 1/n.
                gap = 2*n**3*(arr[i]-arr[i-1]) - n**2*(u+v)
                assert sign*gap >= B, ("updates", upper, i, arr is jf)
        prev = values
    print("upper", upper, "n", n, "m", m, "last jf,jF", jf[m], jF[m])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    path = Path(__file__).resolve().with_name("upper.py")
    source = path.read_text(encoding="utf-8")
    prefix = source[:source.index("def J(")]
    assert hashlib.sha256(prefix.encode()).hexdigest() == PREFIX_SHA
    namespace = {"__name__": "primitive_table_check"}
    seen = []

    def capture(frame, event, result):
        if event != "return" or frame.f_globals is not namespace:
            return
        if frame.f_code.co_name != "table":
            return
        local = frame.f_locals
        upper = local["upper"]
        assert upper is bool(len(seen)) and result is local["jf"]
        check(result, local["jF"], upper, namespace["N"], namespace["B"])
        seen.append(result)

    code = compile(prefix, str(path), "exec")
    previous = sys.getprofile()
    try:
        sys.setprofile(capture)
        exec(code, namespace)
    finally:
        sys.setprofile(previous)
    tables = namespace["tables"]
    assert len(seen) == len(tables) == 2
    assert all(x is y for x, y in zip(seen, tables))
    print("Both directed primitive tables passed.")


if __name__ == "__main__":
    main()
