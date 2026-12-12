"""Exact numerical margins in Covering and separation for short samples
of prime reciprocals. Python 3.10 or newer, no third-party packages.

Run without arguments to check the transcribed arithmetic. With one TeX
file argument also require an exact match to the source used here.
No implication in the proof is established by these arithmetic checks.
No universal starting point for x is computed.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

EXPECTED = "41e38b2dfdffedb8b310e320539294ee269e2028b1c034c820d8b423a03271fa"
strict = []
equal = []


def gt(name, a, b):
    gap = Q(a) - Q(b)
    if gap <= 0:
        raise ArithmeticError((name, a, b, gap))
    strict.append((name, gap))


def eq(name, a, b):
    if Q(a) != Q(b):
        raise ArithmeticError((name, a, b))
    equal.append(name)


half = Q(1, 2)
delta = Q(1, 100000)
sigma = 10 * delta
C0 = 10**8
omega = Q("0.0002")
theta = Q("0.00001")
a = Q(139, 70)
P = Q("1.99")
beta = half + 5*theta


def transfer():
    gt("pool to sample", 2-delta, P)
    gt("whole block fits", 101, 100)
    gt("two halves eventually long enough", 49 * (C0//49+1), C0)
    gt("coordinate cap", 1, 2*delta)
    gt("target clearance after rounding", Q(1,3), 0)
    gt("one-sided accuracy", 30, 1)
    gt("exponent gain over integral benchmark", sigma, delta)
    eq("exponent in the ratio", sigma-delta, 9*delta)
    eq("log power in the ratio", 2+Q(3,2), Q(7,2))
    eq("sampling rate", C0*delta/2, 500)
    gt("sampling tail", C0*delta/2, 400)
    gt("union over all labels", 400, 34)
    gt("small volume and repetitions", P, 1+sigma)
    gt("integer radius", 2, 1+sigma)
    gt("lower bound on r", P-1-delta-sigma, a-1)
    eq("recovered exponent", P-1-delta-sigma, Q("0.98989"))
    gt("old columns distinguish the labels", Q("0.9")*C0*P, 31)
    for j in (30,31,32,33):
        gt("label cutoff", j+1, j)
    gt("new Gaussian finite label cutoff", 40, 32)
    gt("R cutoff", 2, 1+sigma+3*delta)
    gt("Fourier length", P-1-sigma-3*delta, Q("0.98"))
    gt("good indices", Q("0.98"), delta)
    gt("absorb the long progressions", 3*delta, delta)
    gt("common multiplier class", P-2*delta, a)
    gt("new representative height", omega, sigma+2*delta)
    eq("height surplus", omega-sigma-2*delta, Q(1,12500))


def multipliers():
    b = 14
    D1 = Q("0.143")
    eps = Q("0.00001")
    gt("integer image coordinate", 8, Q(1,70)+eps+1+1+2+2*omega)
    gt("row norms in the covering argument", 3, 1+omega+Q(3,4))
    gt("termination of projection iteration", 5, 1+omega+3)
    eq("outer-centre expectation", b*D1, Q("2.002"))
    gt("selection slack", b*D1, Q("2.001"))
    eq("squared error saving", Q("2.001")-2-2*omega, Q("0.0006"))
    gt("squared error", Q("2.001"), 2+2*omega)
    gt("power-rank contradiction", Q("0.00035")-Q("0.0001"), b*eps)
    for qmax, nu in ((Q(1,70), Q("1.04")), (Q(1,105), Q("1.016"))):
        gt("dyadic convergence", 2, nu)
        gt("positive growth", nu, 1)
        for rho in (Q(0), qmax):
            tau_min = half if qmax == Q(1,70) else Q("0.1459")+14*rho
            tau_max = half if qmax == Q(1,70) else Q("0.146")+14*rho
            gt("columns after restriction", a, 1+tau_max)
            t_max = rho/(nu-1)
            loss = b*rho+Q("0.00035")+nu*D1
            gt("batch size", tau_min, loss)
            gt("balancing", 1-rho-t_max, loss)
    gt("quadratic determinant with relaxed heights", P, a+2*omega+eps/2)
    eq("rho bound", (2-a)*Q(2,3), Q(1,105))
    eq("cubic column bound", 3*(1+omega)+(1+beta)/2, Q("3.750625"))
    gt("cubic determinant", 2*P, 3*(1+omega)+(1+beta)/2)


def cubic():
    lower = (
        ("0.6589", "0.2163", "0.1446", "0.2534"),
        ("0.4922", "0.0306", "0.00175", "0.1582"),
    )
    for col, rho in enumerate((Q(0), Q(1,105))):
        r = 1-rho
        tau = Q("0.146")+14*rho
        g = Q(1,140)-Q(3,4)*rho
        eq("local height loss", g, r-a/2+rho/4)
        eq("quadratic comparison", 2*(r+omega-g)+rho/2, a+2*omega)
        B = 1+tau+2*rho+2*g+13*theta
        A = rho+2*g+8*theta
        gt("local size fits", a, B)
        gt("local projection loses negligible size", B, 1+tau)
        gt("local selection error", A+2*theta, rho+2*g+5*theta)
        gt("local assignment count", rho+2*g+6*theta, rho+2*g+5*theta)
        gt("local load", r-rho-2*g-6*theta, rho+4*theta)
        eq("local batch size", B-2*rho-2*g-10*theta, 1+tau+3*theta)
        gt("local rank", rho+4*theta+r-theta, 1+theta)
        gt("quadratic compression tail", 1+theta, 1+theta/2)
        gt("quadratic target dimension", 2*beta, 1+theta/2)
        gt("quadratic partial trace", beta+r, 1+theta/2+2*A)
        q = half+tau+4*rho+8*g+30*theta
        d = a-Q("1.5")-10*theta
        v = rho+6*g+11*theta
        kappa = beta+rho+5*theta
        gt("q lower", q, Q("0.703"))
        gt("q upper", Q("0.818"), q)
        gt("d lower", d, Q("0.4856"))
        gt("d upper", Q("0.4857"), d)
        gt("pair bound j=2", Q("0.402"), a-r-(q+d)/2)
        gt("pair bound j=3", Q("0.51"), a-r-d)
        gt("large coefficient balancing", r-Q("0.402")-v, beta)
        eq("large coefficient size", r+q-v-beta, B+theta)
        eq("large coefficient error slack", v-theta-(A+4*g), 2*theta)
        gt("cubic error summation", 8*theta+theta, 4*theta)
        gt("cubic rank after contraction", kappa+r-theta, 1+beta+2*theta)
        gt("small third moment", a, 1+beta+2*theta+d)
        gt("second moment in that case", Q("0.741"), (a-r+d)/2)
        gt("small third moment first partial trace", a, 1+theta+Q("0.741"))
        gt("small third moment second partial trace", beta+r, 1+theta)
        gt("cubic output dimension", 3*beta, 1+beta+theta)
        b_max, J = (q-d)/2, (3*q-d)/2
        values = (a-J-2*g-5*theta-kappa,
                  a-b_max-2*g-5*theta-kappa-1-tau-theta,
                  a-1-theta-J-4*g-16*theta,
                  r-1+beta-theta-2*(b_max+2*g+8*theta))
        print("Appendix E, rho =", rho, "exact margins =", *(str(t) for t in values))
        for j, (value, bound) in enumerate(zip(values,lower[col]), 1):
            gt("printed margin %d" % j, value, Q(bound))


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python check_short_samples.py [manuscript.tex]")
    if len(sys.argv) == 2:
        digest = sha256(Path(sys.argv[1]).read_bytes()).hexdigest()
        if digest != EXPECTED:
            raise SystemExit("Different TeX source: "+digest)
        print("TeX SHA-256 verified", digest)
    transfer()
    multipliers()
    cubic()
    print(len(strict), "strict comparisons and", len(equal), "identities verified.")
    print("Numerical margins only, conditional on the arguments in the manuscript.")
