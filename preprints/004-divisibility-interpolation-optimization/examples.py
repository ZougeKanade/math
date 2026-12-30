"""Finite checks for the paper. Python >= 3.10. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod, lcm
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run without -O.")


def shifts():
    a = [1,4,9,16,3,19,33]
    x,y = 3,2
    for j in range(2,32):
        x,y = 3*x+4*y,2*x+3*y
        k = x*x
        assert k == 1+2*y*y
        h = [x-i for i in (1,2,3,4)] + [y-i for i in (1,3,4)]
        other = [x+i for i in (1,2,3,4)] + [2*(y+i) for i in (1,3,4)]
        assert all(v>0 and v*w==k-u for u,v,w in zip(a,h,other))
        assert all(h[i]%2 == 0 for i in (0,2,6))
        if j == 2:
            assert k == 289 and h == [16,15,14,13,11,9,8]
            assert other == [18,19,20,21,26,30,32]
    print("Seven shifts: 30 simultaneous factorizations checked.")


def rank(rows,p):
    piv = {}
    for row in rows:
        a = [x%p for x in row]
        for j in range(len(a)):
            x = a[j]
            if x:
                if j not in piv:
                    inv = pow(x,-1,p)
                    piv[j] = [v*inv%p for v in a]
                    break
                a = [(v-x*w)%p for v,w in zip(a,piv[j])]
    return len(piv)


def normal():
    # y^2+c*y=x^3+x+b0. Set t=x/y, s=1/x.
    # Then s=t^2(1+s^2+b0*s^3)-c*t*s^2.
    # In characteristic two c=1 gives a smooth model with no affine 2-torsion.
    # Use the last coordinate as affine pivot. Its neighbour is a
    # uniformizer. Vary the others independently to first normal order.
    total = 0
    for p in (2,3,5,7,11,13,17,19,23):
        c,b0 = (1,0) if p==2 else (0,1)
        assert p == 2 or (-16*31)%p != 0
        n = 22
        def mul(a,b):
            return [sum(a[i]*b[k-i] for i in range(k+1))%p for k in range(n)]
        def shift(a):
            return [0]+a[:-1]
        one = [1]+[0]*(n-1)
        t = shift(one)
        s = [0]*n
        for _ in range(n):
            b = mul(s,s)
            w = shift(shift([(x+y+b0*z)%p for x,y,z in zip(one,b,mul(s,b))]))
            s = [(x-c*y)%p for x,y in zip(w,shift(b))]
        b = mul(s,s)
        def quotient(a):
            assert a[0] == 0
            return a[1:]+[0]
        def check(D,d,m,single,Q,expect):
            nonlocal total
            v = ([shift(b),shift(s),s,t,one] if D == 5 else
                 [mul(b,s),b,quotient(b),s,quotient(s),one])
            assert v[-2][1] == 1
            J = []
            for I in combinations_with_replacement(range(D),d):
                a = one
                for i in I:
                    a = mul(a,v[i])
                col = a[:2*m+single]
                for j in range(D-2):
                    if j not in I:
                        col += [0]*m
                        continue
                    co = list(I)
                    co.remove(j)
                    a = one
                    for i in co:
                        a = mul(a,v[i])
                    col += [(I.count(j)*z)%p for z in a[:m]]
                if Q is not None:
                    x,y = Q
                    assert (y*y+c*y-x**3-x-b0)%p == 0
                    q = [1,x,y,x*x,x*y,x**3]
                    col.append(prod(q[i] for i in I))
                    for j in range(1,D):
                        col.append(sum(prod(q[i] for k,i in enumerate(I) if k!=l)
                                       for l,i in enumerate(I) if i==j))
                J.append(col)
            assert (rank(J,p) == len(J[0])) == expect,(p,D,d,m,single,Q)
            total += 1
        for d in (3,4):
            for e in (0,1):
                check(5,d,7,e,None,d==4)
            check(6,d,9,0,None,d==4)
            check(6,d,8,0,(0,b0),True)
            for x in range(p):
                if not c and (x**3+x+b0)%p == 0:
                    check(6,d,8,0,(x,0),d==4)
    print("Ambient interpolation:",total,"matrices including successive centres.")


def fibres():
    # Compute 1, y and y^2 modulo (1+X^3)^3-cX^6, then eliminate.
    for c in (0,2):
        q = [1,0,0,3,0,0,3-c,0,0,1]
        u = [1]+[0]*8
        basis = {}
        for j in range(3):
            v = list(map(F,u))
            for k in range(8,-1,-1):
                if not v[k]:
                    continue
                if k not in basis:
                    basis[k] = [a/v[k] for a in v]
                    break
                v = [a-v[k]*b for a,b in zip(v,basis[k])]
            # y=X+1/X^2 and the constant term of q equals 1.
            xpart = [a-u[-1]*b for a,b in zip([0]+u[:8],q)]
            for _ in range(2):
                u = [a-u[0]*b for a,b in zip(u[1:]+[0],q[1:])]
            u = [a+b for a,b in zip(u,xpart)]
        assert sorted(basis) == [0,7,8]
    print("Complete fibres: degrees {0,7,8} over the rationals for both cubics.")


def periods():
    n = 0
    for p,alpha,beta,h in product((2,3,5,7),(1,2,3),(1,2,3),(1,2,3)):
        ds = [p**alpha,p**beta]
        for t in range(p+1):
            ds.append(F((t**p-t)**h,p**(alpha+beta)).denominator)
        assert lcm(*ds) == p**max(alpha,beta,alpha+beta-h)
        n += 1
    print("Triangular examples:",n,"evaluation-denominator checks.")


def channels():
    def opt(x,y):
        d = y/(x+y)
        return d,d*d*x+(1-d)**2*y,y/9
    d,x,y = opt(F(1),F(1))
    assert (d,x,y) == (F(1,2),F(1,2),F(1,9))
    d,x,y = opt(x,y)
    assert (d,x,y) == (F(2,11),F(1,11),F(1,81))
    assert F(1,4)*(F(1,2)+F(1,9)) > x
    print("Left inverses: optimal successive choices 1/2 and 2/11.")


def gaps():
    def labels(ns,H):
        acc = defaultdict(set)
        q = prod(ns)
        # For four columns bound the last coordinate by the exact inequalities.
        if len(ns)==4:
            w = q//ns[-1]
            for prefix in product(*(range(n) for n in ns[:-1])):
                a = q-sum(k*(q//n) for k,n in zip(prefix,ns))
                for j in range(max(0,(a-H+w-1)//w),min(ns[-1],(a-1)//w+1)):
                    assert 0<a-j*w<=H
                    acc[a-j*w].add(prefix+(j,))
        else:
            for ks in product(*(range(n) for n in ns)):
                h = q-sum(k*(q//n) for k,n in zip(ks,ns))
                if 0<h<=H:
                    acc[h].add(ks)
        return acc
    groups = interior = boundary = four = 0
    for ts in ((0,1),(0,2),(-1,0,2),(0,1,2),(1,-1,0),(0,1,3),(0,1,2,3)):
        gs = [prod(i-j for j in ts if i!=j) for i in ts]
        G = lcm(*gs)
        for B,A,delta in product(range(1,4),range(1,28 if len(ts)==4 else 15),(-2*G,-G,G,2*G)):
            b = B**(len(ts)-1)
            ns = [A-t*B for t in ts]
            dest = [n+delta*b for n in ns]
            H = min(ns+dest)
            if H<2 or max(ns+dest)>27:
                continue
            groups += 1
            four += int(len(ts)==4)
            old,new = labels(ns,H),labels(dest,H)
            for h in range(1,H+1):
                image = set()
                for ks in old[h]:
                    M = []
                    for g,n,k in zip(gs,ns,ks):
                        m,rem = divmod(h+g*b*k,n)
                        assert rem==0
                        M.append(m)
                    out = tuple(k+(delta//g)*m for k,g,m in zip(ks,gs,M))
                    image.add(out)
                    if h<H:
                        interior += 1
                    else:
                        boundary += 1
                    if (ts,A,B,delta,h,ks)==((0,1,2),7,1,2,1,(3,1,2)):
                        assert M==[1,0,1] and out==(4,1,3)
                assert image == new[h] and len(image)==len(old[h])
        if ts==(0,1,3):
            assert (groups,interior,boundary)==(362,1254,487)
    assert (groups,four,interior,boundary)==(418,56,1302,527)
    print("Gap transfer:",groups,"pairs of rows including",four,"four-column pairs,",
          interior,"interior and",boundary,"boundary representations.")


if __name__ == '__main__':
    shifts()
    normal()
    fibres()
    periods()
    channels()
    gaps()
