"""Two-mark improvement. Python 3 standard library, exact integer interval bounds."""
if not __debug__:
    raise RuntimeError("Run without -O")

from fractions import Fraction as Q
from functools import lru_cache

from bisect import bisect_right

def r(x): return Q(str(x))
def up(x,n=10**14): return Q(-((-x.numerator*n)//x.denominator),n)
def low(x,n=10**14): return -up(-x,n)


# Fbar(s)=(2+Jf(s-1))/s, fbar(s)=JF(s-1)/s, JF starts at 1.
# For s>=1 each integer slab has abs derivative <=2, second <=6.
# Store lower/upper integer multiples of 1/B for primitives.
N=10000
B=10**18
def table(upper):
    jf,jF=[0]*(11*N),[0]*(11*N)
    def div(a,b):return -((-a)//b) if upper else a//b
    def values(i):
        return div(jF[i-N]*N,i),div((2*B+jf[i-N])*N,i)
    f,F=values(N)
    e=(B+2*N**3-1)//(2*N**3)
    if not upper:e=-e
    for i in range(N+1,11*N):
        g,G=values(i)
        jf[i]=0 if i<=2*N else jf[i-1]+div(f+g,2*N)+e
        jF[i]=jF[i-1]+div(F+G,2*N)+e
        f,F=g,G
    return jf
tables=[table(False),table(True)]
def J(s,upper):
    if s<=2:return Q(0)
    z=s*N
    i=int(z)
    T=tables[upper]
    return (T[i]+(z-i)*(T[i+1]-T[i]))/B+(1 if upper else -1)*Q(1,4*N*N)
def integral(line,l,h,upper):
    a,b=line
    return (J(a/l+b-1,upper)-J(a/h+b-1,not upper))/a
def level(lo,hi):return min(1-hi,Q(57,160)+Q(3,5)*lo)
@lru_cache(None)
def coeff(D,t0,t1):
    a,b=Q(3,50),Q(1,5)
    lines=[(D,Q(0)),(Q(1,2),Q(1,2)),(Q(57,64),-Q(3,2)),
           (1-t1,Q(-1)),(Q(57,160)+Q(3,5)*t0,Q(3,5))]
    cuts={a,b}
    for i,(c,d) in enumerate(lines):
        for e,f in lines[:i]:
            if d!=f and a<(z:=(e-c)/(d-f))<b: cuts.add(z)
    cuts=sorted(cuts)
    cost=2/D+integral(lines[0],a,b,True)
    for l,h in zip(cuts,cuts[1:]):
        def v(i):return lines[i][0]+(l+h)/2*lines[i][1]
        i=max(0,min(1,2,key=v),min(3,4,key=v),key=v)
        cost-=integral(lines[i],l,h,False)
    return up(cost)

# Two-mark gain. All exponents represented by integers in units 1/Z.
Z=1600000
h=Z//4000
def Dlo(a,b):return min(Z-b,57*Z//160+3*a//5)
def Dhi(a,b):return min(Z-a,57*Z//160+(3*b+4)//5)
def Elo(a,b):return min((Z+a)//2,57*Z//64-(3*b+1)//2)
def Ehi(a,b):return min((Z+b+1)//2,57*Z//64-3*a//2)
@lru_cache(None)
def gains(u,v):
    # Valid iff actual t in [u,v] and actual D0 strictly below row threshold.
    rows=[]
    for l in range(Z//10,Z//5,h):
        L=l+h
        a=max(Elo(l,L),Dlo(u+l,v+L))
        b=max(Ehi(l,L),Dhi(u+l,v+L))
        if a<=3*L:continue
        val=0
        for k in range(max(Z*6//100,((b-l)//4//h)*h),l,h):
            K=k+h
            p=max(Elo(k,K),Dlo(u+k,v+K),Dlo(u+l+k,v+L+K))
            e=Elo(l+k,L+K)
            if e>L+K+v:p=max(p,e)
            p=min(p,l+4*k)
            if p<=b:continue
            assert p>2*(L+K)-L and b>L+2*K
            val+=2*(p-b)*Z*h*h*B//(L*K*(b-l-k)*(p-l-k))
        if val:rows.append((a,val))
    rows.sort()
    ss=[0]
    for a,v in rows:ss.append(ss[-1]+v)
    return [a for a,v in rows],ss
def gain(x,y,d,grid):
    u=int(x*grid)*Z//grid
    v=(-int((-y*grid)//1))*Z//grid
    A,S=gains(u,v)
    return Q(S[-1]-S[bisect_right(A,int(d*Z))],B)
def costs(boxes,grid):
    lo=max(level(*z) for z in boxes)
    hi=max(min(1-a,Q(57,160)+Q(3,5)*b) for a,b in boxes)
    x,y=boxes[0]
    c=coeff(lo,x,y)
    g=gain(x,y,hi,grid)
    assert 0<c-g<=c
    return c-g
def triple(n):
    def vertex(i,j):
        u=Q(1,4)+Q(i,12*n)
        v=u+Q(j,8*n)
        return u,v,1-u-v
    result=Q(0)
    def one(points):
        boxes=[(min(c),max(c)) for c in zip(*points)]
        m=sum(1/(u*v*w) for u,v,w in points)/(3*192*n*n)
        nonlocal result
        result+=up(costs(boxes,1000)*m)
    for i in range(n):
        for j in range(n-i):
            a,b,c=vertex(i,j),vertex(i+1,j),vertex(i,j+1)
            one([a,b,c])
            if i+j+1<n:one([b,c,vertex(i+1,j+1)])
    return result
def semi(a):
    n=200
    step=(a-Q(1,4))/n
    result=Q(0)
    for j in range(n):
        x=Q(1,4)+step*j
        result+=up(costs([(x,x+step)],4000)*step/(x*(1-x)))
    return result
T=triple(100)
assert T==Q(".49928642676051")
for beta,bound,c in [(".267",".79974512529639",".052"),
                     (".2695",".84289091701413",".0092"),
                     (".27",".85148692955823",".00064")]:
    S=semi(Q(beta))
    assert T+S==Q(bound)
    assert Q(".85213539")-T-S>Q(c)
    print(beta, "triple", T, "pair", S, "total", T+S, "coefficient", c)
