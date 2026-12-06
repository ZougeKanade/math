"""Direct coefficient by four rational comparisons. Python 3, assertions required."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")

T, z, c, b = F(571,1000), F(142,1000), F(25,128), F(57,64)
u = (2-F(7,32)-2*T)/3
d, h, K = u-z, z-u/2, T-3*z
assert min(d,h,K)>0 and T==(1+z)/2

def loglo(x):
    w=(x-1)/(x+1)
    assert 0<=w<=F(3,5)
    return 2*sum(w**j/j for j in range(1,121,2))

def loghi(x):
    w=F(3,5)
    assert 2*w**121/(121*(1-w*w)) < F(1,10**24)
    return loglo(x)+F(1,10**24)

def cap(s):
    assert 1<=s<=4
    return 1+max(s-3,0)**2/4

base=2/T*loglo(T/z-1)
out=4*loghi(c*(1-z)/z/(1-c))+2/b*loghi((b-F(5,2)*c)/(4*c*(b-F(5,8))))
out+=4*loghi((1-z)/(6*z))*(cap((1-z)/(2*z))-1)
G=cap(1+(T-2*u)/d)

def vertex(x,y,w):
    t=z-h*x
    p=t-h*y
    q=p-2*h*w
    a=t+p+q
    f=(t,p,q,(1+t)/2-a,T-a)
    assert min(f)>0
    v=G*h**4/12
    for r in f:
        v/=r
    return v

verts=((1,0,0),(0,1,0),(0,0,1),(0,0,0))
bounds=[F(n,10**6) for n in (1856,1754,1973,2190)]
assert all(vertex(*v)<bnd for v,bnd in zip(verts,bounds))
cost=(sum(bounds)+bounds[0])/5
assert cost==F(9629,5000000)
result=base-out-cost
assert result>F(8522053,10**7)>F(85213539,10**8)
print("loss at most",cost)
print("lower bound rounded down, in units of 10^-12:",result*10**12//1)
