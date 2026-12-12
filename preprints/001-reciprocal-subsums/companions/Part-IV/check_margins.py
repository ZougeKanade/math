"""Independent exact arithmetic check of the inequalities used in Part IV.
Run with Python 3.10 or later. No third-party packages.
Pass Manuscript.tex to compare the published table and theta coefficients.
"""
from fractions import Fraction as R
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Please enable assertions by running Python without -O.")

EXPECTED = "4dfad199da1f404e4feeb823dc8166f6f11f84af8beef35545f94b15c426d6f0"


def check_source(path, rows):
    source = Path(path).read_bytes()
    if sha256(source).hexdigest() != EXPECTED:
        raise SystemExit("Expected the original Part IV TeX source (UTF-8, LF).")
    text = source.decode("utf-8").split(r"\label{sec:parameters}", 1)[1]
    array = text.split(r"\end{array}", 1)[0]
    printed = []
    for line in array.splitlines():
        cols = [c.strip() for c in line.rstrip().rstrip(chr(92)).split("&")]
        if len(cols) == 6 and all(col.isdigit() for col in cols[1:]):
            printed.append(list(map(int, cols[1:])))
    coeffs = text.split("The coefficient of", 1)[1].split(r"\[", 1)[1].split(r"\]", 1)[0]
    slopes = list(map(int, re.findall(r"-?[0-9]+", coeffs)))
    assert len(printed) == len(rows) == len(slopes) == 11
    assert printed == [list(row[:5]) for row in rows]
    assert slopes == [row[-1] for row in rows]
    print("Source SHA-256, 55 entries and 11 coefficients matched.")


def parameters(sigma, rho, theta, direct):
    a = 2-sigma
    r = 1-rho
    g = r-a/2 + (rho/4 if direct else 0)
    tau = R(1,16)+7*rho+50*theta
    beta = R(1,2)+5*theta
    kappa = beta+rho+5*theta
    q = R(1,2)+tau+rho+4*g+30*theta
    y = R(1,2)-rho-4*g-22*theta
    v = 4*g+15*theta
    d = a-R(3,2)-10*theta
    b = R(1,5)-g
    h0 = b/2
    d0 = d+b
    budget = a-1-kappa-tau-6*theta
    def gap(h):
        return (a-1-h)/2-2*g-20*theta
    e = q-d0-gap(d0)
    A = h0+2*g+15*theta
    assert 2*r-2*g+(rho/2 if direct else 0) == a
    assert r-theta-y-v-beta == theta
    assert r-theta+q-v-beta == 1+tau+9*theta
    assert a-1-beta-2*theta == d+3*theta
    assert kappa+r-theta == 1+beta+4*theta
    assert (a-kappa-2*g-5*theta)-(2*(a-r)-d-h0)==h0-3*rho-2*g-25*theta
    assert y-(a-r-d-h0)==h0-2*rho-4*g-32*theta
    assert 2*beta-1-theta == 9*theta
    assert R(4,5)*(3*rho+2*g)+R(1,5)*(2*rho+4*g)==(14*rho+12*g)/5
    assert (2*gap(d0)+4*g+30*theta) == R(1,2)-b
    margins = (
        y-(a-r-d0),
        budget-h0-2*g,
        gap(q),
        budget-2*e-2*g,
        gap(d0)-2*e-2*g,
        1+tau-2*q+d0,
        r-kappa-h0-2*g-10*theta,
        h0-(14*rho+12*g)/5-32*theta,
        a-kappa-2*g-10*theta-2*q+d+h0,
        a-1-d0-2*A-theta,
        beta-rho-2*A-theta,
    )
    # Additional hypotheses at the same affine vertices.
    extra = (
        a-R(192,100),
        a-1-tau-8*theta,
        r-R(8,10),
        2*a-3*r-(1+beta)/2,
        beta+R(8,10)-1-theta/8-8*g-22*theta,
        beta-rho-(R(1,2)-b)-theta,
        y,
        d,
        b,
        1-(9*rho+R(1,16)+25*theta),
    )
    return margins,extra

def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python check_margins.py [Manuscript.tex]")
    # The last column of the printed certificate is the theta coefficient.
    out = []
    slopes = None
    for direct,limit,scale in ((True,R(81,1520),30400),(False,R(27,400),16000)):
        c = R(2,3) if direct else R(1,2)
        origin,_ = parameters(R(0),R(0),R(0),direct)
        if not out:
            out.append([v*160 for v in origin])
        for sigma,rho in ((R(0),R(0)),(limit,R(0)),(limit,c*limit)):
            f,h = parameters(sigma,rho,R(0),direct)
            f1,_ = parameters(sigma,rho,R(1),direct)
            df = [v-u for u,v in zip(f,f1)]
            if slopes is None:
                slopes = df
            assert slopes == df
            assert min(f) >= (1-sigma/limit)/10
            if sigma:
                out.append([v*scale for v in f])
            for z in (R(0),R(1,10**6)):
                assert min(parameters(sigma,rho,z,direct)[1]) > 0
            full = parameters(sigma,rho,(1-sigma/limit)/10**6,direct)[0]
            assert min(full) >= R(99724,10**6)*(1-sigma/limit)
            if sigma and rho:
                assert full[1] == full[3] == 0
        example = R(37,19) if direct else R(29,15)
        assert (1-(2-example)/limit)/10**6 == R(1,81000000)
    out.append(slopes)
    for idx,row in enumerate(zip(*out),1):
        assert all(v.denominator==1 for v in row)
        print(idx,*row)
    assert min(slopes) == -276
    if len(sys.argv) == 2:
        check_source(sys.argv[1], list(zip(*out)))
    print('All arithmetic checks passed. This does not verify the proof.')

if __name__ == '__main__':
    main()
