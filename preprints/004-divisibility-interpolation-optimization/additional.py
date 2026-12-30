"""Supplementary finite checks for the revised draft. Use Python 3.12 without -O."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import gcd, prod, lcm
from random import Random

if not __debug__:
    raise RuntimeError('Keep assertions enabled.')


def modulus_check():
    # Illustrate why the modulus multiplies the denominator-clearing factor
    # in Lemma 2.4. These finite tests concern only the first group.
    w, D, M = 17, F(1,8), 2
    t, L = (1,3,5,11), (2,1,1,1)
    a = tuple(D*(x*x-1) for x in t)
    assert a == (0,1,3,15)
    s = [F(y,w-x) for x,y in zip(t,L)]
    d = lcm(*(z.denominator for u in s for z in (u,D/u)))
    assert d==168 and d%M==0
    for H,n,want in ((d,79,755),(M*d,67,1280)):
        Z = w+H*n
        k = D*(Z*Z-1)
        assert k%M == 0
        for i in range(4):
            f = s[i]*(Z-t[i])
            g = D/s[i]*(Z+t[i])
            R = F(5,11) if i==0 else F(1)
            assert all(v.denominator==1 for v in (H*s[i],H*D/s[i],f,g,R*f,g/R))
            assert R*f*(g/R)==k-a[i]
            if i==0:
                assert R*f==want and (R*f%2==0)==(H==M*d)
            if H==M*d:
                assert H*s[i]%M==H*D/s[i]%M==0 and R*f%L[i]==0
    print('First group: weak choice gives 755, prescribed choice gives 1280.')


def pell():
    # Seven shifts 1,4,9,16 and 3,19,33.  x^2 - 2 y^2 = 1.
    a = (1,4,9,16,3,19,33)
    x,y = 17,12
    first = [x-i for i in (1,2,3,4)]+[y-i for i in (1,3,4)]
    L = [gcd(t,12) for t in first]
    hits = 0
    for _ in range(120):
        if x%12==5 and y%12==0:
            k = x*x
            assert k == 2*y*y+1
            h = [x-i for i in (1,2,3,4)]+[y-i for i in (1,3,4)]
            for i,u in enumerate(h):
                assert 0<u and u%L[i]==0 and (k-a[i])%u==0
                assert abs((1 if i<4 else 2)*u*u-k)<20*x
            hits += 1
        x,y = 3*x+4*y,2*x+3*y
    assert hits>5
    print('Seven shifts: simultaneous Pell terms',hits,'divisor moduli',L)


def rank(rows,p):
    piv = {}
    for row in rows:
        a = [v%p for v in row]
        for i in range(len(a)):
            if a[i]:
                if i not in piv:
                    sc = pow(a[i],-1,p)
                    piv[i] = [v*sc%p for v in a]
                    break
                a = [(v-a[i]*u)%p for v,u in zip(a,piv[i])]
    return len(piv)


def jet_check():
    # Plane model y^2=x^3+x+1.  H=D*O.  Direct rank on the affine chart X_0=1.
    rng=Random(941)
    checks=exception=square=oversized=equality_pass=equality_fail=0
    for p in (11,13,17,19,23):
        pts=[(x,y) for x,y in product(range(p),repeat=2) if (y*y-x**3-x-1)%p==0]
        def plus(P,Q):
            if P is None: return Q
            if Q is None: return P
            x,y=P
            z,w=Q
            if x==z and (y+w)%p==0:return None
            t=(3*x*x+1)*pow(2*y,-1,p) if P==Q else (w-y)*pow(z-x,-1,p)
            u=(t*t-x-z)%p
            return (u,(t*(x-u)-y)%p)
        for D in (5,6):
            mons=list(combinations_with_replacement(range(D),3))
            rows={}
            for point in pts:
                x,y=point
                v=(1,x,y,x*x,x*y,x**3)[:D]
                rows[point]=[[prod(v[i] for i in m) for m in mons]]
                for j in range(1,D):
                    rows[point].append([sum(prod(v[i] for k,i in enumerate(m) if k!=l)
                                 for l in range(3) if m[l]==j) for m in mons])
            for doubles in ([5,6,7] if D==5 else [7,8,9]):
                for singles in sorted({0,3*D-2*doubles}):
                    if len(pts)<singles+doubles:continue
                    for _ in range(18):
                        ps=rng.sample(pts,doubles+singles)
                        jet=[]
                        total=None
                        for i,P in enumerate(ps):
                            m=2 if i<doubles else 1
                            jet+=rows[P][:D if m==2 else 1]
                            for _ in range(m):total=plus(total,P)
                        eq=(2*doubles+singles==3*D)
                        exc=(D==5 and doubles==7)
                        expected=not exc and (not eq or total is not None)
                        assert (rank(jet,p)==len(jet))==expected,(p,D,doubles,singles,total)
                        checks+=1
                        exception+=exc
                        square+=exc and len(jet)==len(mons)
                        oversized+=exc and len(jet)>len(mons)
                        equality_pass+=eq and expected
                        equality_fail+=eq and not exc and total is None
    assert (checks,exception,square,oversized,equality_pass,equality_fail)==(990,180,90,90,421,29)
    print('Interpolation: direct cubic jet matrices',checks,'seven doubles on a quintic:',
          square,'square and',oversized,'oversized targets,',
          'boundary pass/fail excluding exception',equality_pass,equality_fail)

def channel_check():
    # F=R^2, E=R^3, Y=[I;0]; common D=[I,v]. Channels are
    # B_±=[J ± v0*w; ±w], J unipotent, w=(1,-2), v0=(2,-1).
    # Phi_v(X)=2 J X J' + 2 (v+v0)(wXw')(v+v0)'.
    def step(v,X):
        a,b,c=X
        r,t=v
        def single(s):
            i,j=1+s*(r+2),1-2*s*(r+2)
            k,l=s*(t-1),1-2*s*(t-1)
            return (i*i*a+2*i*j*b+j*j*c,
                    i*k*a+(i*l+j*k)*b+j*l*c,
                    k*k*a+2*k*l*b+l*l*c)
        return tuple(x+y for x,y in zip(single(1),single(-1)))
    X=(1,0,1)
    for k in range(1,16):
        X=step((-2,1),X)
        assert X==(2**k*(1+k*k),2**k*k,2**k)
    for v in product(range(-5,6),repeat=2):
        a,b,c=step(v,(1,0,0))
        assert a>=2 and c>=0 and (a-2)*c>=b*b
    print('Left inverses: lower inequality on 121 grid points, Jordan formula through step 15.')


def period_check():
    # Periods: triangular A. Enumerate all first-RHS coefficients mod 4.
    # For the second RHS only its value matters at a given t.
    # p=2,a=b=1,h=1,E=3.  For integer b1,b2: 2|b2, 4|2b1-P b2.
    # Admissibility of x>=0 is eventually constant for each fixed RHS.
    S=[]
    for t in range(4):
        V=set()
        for i in range(4**4):
            t1=sum(((i>>(2*j))%4)*t**j for j in range(4))%4
            for v in range(0,4,2):
                if (2*t1-(t*t-t)*v)%4==0:
                    V.add((i,v))
        # B2(t) need only its value mod 2 for the first test, and P*B2(t)
        # uses at most parity as P is even.  v=0 represents all even B2(t).
        assert all(((i,0) in V)==((i,2) in V) for i in range(256))
        S.append({i for i,v in V if v==0})
    assert S[0]==S[2] and S[1]==S[3] and S[0]!=S[1]
    # b1=t^3, b2=2 gives nonnegative solution for large even t and
    # no solution for odd t (P=t^2-t, b1-P has parity t).
    print('Triangular example: tested parity classes of coefficients and divisibility modulo 4.')

    # A=(2t+1,2t+3), E=2. On each residue, 8*x2 = a-2*b+4*c+k*(2t+1).
    # Test by direct enumeration of BOTH endpoints for each integer RHS.
    total=0
    for a,b,c in product(range(4),range(-2,3),range(-2,3)):
        for t in range(11,96):
            A,B=2*t+1,2*t+3
            n=a*t*t+b*t+c
            feasible=[((n-B*j)//A,j) for j in range(n//B+1) if (n-B*j)%A==0]
            vec=[]
            for k in range(-2,12):
                u=4*a*t-3*a+6*b-4*c-k*B
                v=a-2*b+4*c+k*A
                if min(u,v)>=0 and v%8==0:
                    assert u%8==0
                    vec.append((u//8,v//8))
            assert feasible==vec
            if (a,b,c)==(1,1,0):
                assert feasible==([(t//4,t//4)] if t%4==0 else [])
            total+=1
    assert total==8500
    print('One-row tests against direct enumeration:', total)

def fibre_check():
    # On y²=x³+x+1 put t=y/x.  (t)_infty=O+(0,1)+(0,-1).
    # Compute actual labels on p(t)=0 via x³=t²x²-x-1.
    # Test N(m) using spans of restriction matrices for E=0.
    p=7
    count=0
    for s in (2,3,4,5):
        # Separately compute the local spaces of Fibres at both points
        # above x=0 by Taylor series, truncated at x^s.
        def mul(u,v):
            return [sum(u[j]*v[i-j] for j in range(i+1))%p for i in range(s)]
        y=[1]
        for i in range(1,s):
            c=int(i in (1,3))-sum(y[j]*y[i-j] for j in range(1,i))
            y.append(c*pow(2,-1,p)%p)
        inv=[1]
        for i in range(1,s):
            inv.append(-sum(y[j]*inv[i-j] for j in range(1,i+1))%p)
        u=[0]+inv[:-1]
        def both(v,par):
            return v+[(-1)**par*a%p for a in v]
        for wide in [False,True]:
            V=[]
            val=[1]+[0]*(s-1)
            for j in range(1,s):
                val=mul(val,u)
                V.append(both(val,j))
                if wide: V.append(both([0]+val[:-1],j))
            # On D the two leading polar vectors of t^j and xt^(j+1)
            # are independent. The regular subspace is <1> or <1,x,y>.
            low=[0,2,3] if wide else [0]
            assert len(low)+rank(V,p)==s*(1+int(wide))
            J=[]
            predicted=list(low)
            prev=0
            for k in range(2,2*s+2):
                i=(k-3*(k%2))//2
                if i>=1:
                    vec=y if k%2 else [1]+[0]*(s-1)
                    J.append(both(([0]*i+vec)[:s],k%2))
                cur=rank(V,p)+rank(J,p)-rank(V+J,p)
                if cur>prev: predicted.append(s+k)
                prev=cur
            patterns=set()
            for poly in [(0,)*s,(1,)+(0,)*(s-1),(1,1)+(0,)*(s-2),(0,-1)+(0,)*(s-2)]:
                # coordinate vectors in basis x^a*t^j, 0<=a<3,0<=j<s
                def times_t(v):
                    out=[]
                    for i in range(0,3*s,s):
                        seq=[0]+v[i:i+s-1]
                        out.extend((y-v[i+s-1]*z)%p for y,z in zip(seq,poly))
                    return out
                def times_x(v):
                    hi=v[2*s:]
                    corr=times_t(times_t(hi+[0]*(2*s)))
                    return ([-z%p for z in hi]+[(a-b)%p for a,b in zip(v,hi)]
                            +[(a+b)%p for a,b in zip(v[s:2*s],corr)])
                one=[1]+[0]*(3*s-1)
                labels=[]
                v=one
                for _ in range(s):
                    labels.append(v)
                    if wide: labels.append(times_x(v))
                    v=times_t(v)
                r=rank(labels,p)
                assert r==len(labels)
                H=[]
                jumps=[]
                last=0
                for m in range(3*s+2):
                    if m!=1:
                        # pole order 2i or 2i+3, as x^i or x^i*y
                        v=one if m%2==0 else times_t(times_x(one))
                        for _ in range((m-3*(m%2))//2):
                            v=times_x(v)
                        H.append(v)
                    dim=rank(H,p)+r-rank(H+labels,p)
                    if dim>last:
                        assert dim==last+1
                        jumps.append(m)
                    last=dim
                assert last==r
                assert jumps==predicted
                if not wide: assert jumps[1]>s+2
                patterns.add(tuple(jumps))
                count+=1
            assert len(patterns)==1
            print('Fibres genus 1, s',s,'dim U',1+int(wide),'jumps',next(iter(patterns)))
    print('Fibres restrictions',count)


if __name__=='__main__':
    modulus_check()
    pell()
    jet_check()
    channel_check()
    period_check()
    fibre_check()
