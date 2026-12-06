"""Direct three-mark lower certificate. Run without -O."""
if not __debug__:
    raise RuntimeError("Run without -O")

from fractions import Fraction as F
T,z,c,k,h=F(571,1000),F(142,1000),F(25,128),F(57,64),F(249,448)
u=(2-F(7,32)-2*T)/3
d=u-z
def loglo(x):
    w=(x-1)/(x+1)
    assert 0<=w<=F(3,5)
    return 2*sum(w**j/j for j in range(1,121,2))
def loghi(x):
    return loglo(x)+F(1,10**24)
def gcap(s):
    assert s<=4
    return 1+max(s-3,0)**2/4
base=2/T*loglo(T/z-1)
out=4*loghi(c*(1-z)/z/(1-c))+2/k*loghi((k-F(5,2)*c)/(4*c*(k-F(5,8))))
out+=4*loghi((1-z)/(6*z))*(gcap((1-z)/(2*z))-1)
G=gcap(1+(T-2*u)/d)
# t >= p >= u/2, q in [u-p,p]. Enlarge to boxes and integrate in q by convexity.
n,m=64,6

step=(z-u/2)/n
P=10**19
total=0
for i in range(n):
    t=u/2+i*step
    l=(1+t)/2
    for j in range(i+1):
        p=u/2+(j+1)*step
        w=(2*p-u)/m
        subtotal=0
        for r in range(m+1):
            q=u-p+r*w
            a=t+step+p+q
            assert l>a
            subtotal+=(1 if r in [0,m] else 2)/(q*(l-a)*(T-a))
        term=step**2*G*(T-l)*w*subtotal/(t*(p-step))
        total+=int(P*term)+1
cost=F(total,P)
result=base-out-cost
print("certified lower bound, rounded down to 12 places:", result*10**12//1, "/ 10^12")
assert result>F(85213539,10**8)
