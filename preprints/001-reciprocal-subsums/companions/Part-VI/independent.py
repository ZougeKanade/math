"""Second derivation from the row formulas. No imports from the main checker."""
from fractions import Fraction as Q
from collections import Counter
if not __debug__:
    raise RuntimeError("Enable assertions")
t=Q(1,10**8)
C=Q(2,31)-Q('0.000945')+200*t
end=(Q(1,2)-C)*12/47
assert 1/(2-end)==Q(364250000,687912301)
start=Q(".11142")
example=2-Q(2000,1059)
assert start < example < end
def check(s):
    A=2-s
    T=A-Q(3,2)
    beta=Q(1,2)+5*t
    d=T-10*t
    nodes=list(map(Q,"0 .023 .031 .0375 .043 .0538 .055".split()))+[s/2]
    slack=Q(47,8)*(end-s)
    # Solve rho=P-delta for the short-column rule in row 4.
    intercept=Q(2,31)+Q(".0026")/Q("99.2")+200*t
    fold=(Q(1,2)-2*s-intercept-slack)*Q(2,9)
    assert nodes[4]<fold<Q('.0525')<nodes[5]
    data=[]
    scope=[]
    count=0
    zeros=Counter()
    for row,(lower,upper) in enumerate(zip(nodes,nodes[1:])):
        grid=[lower,upper]
        if row==4: grid.extend([fold,Q('.0525')])
        # Keep every original vertex, including the moving fold and the
        # fixed switch, and add the midpoint of each resulting segment.
        grid=sorted(set(grid))
        for z in sorted(grid+[(a+b)/2 for a,b in zip(grid,grid[1:])]):
            count+=1
            r=1-z
            w=2*r-A
            Y=r-Q(1,2)-2*w
            b=Q(".0026") if row>=5 else 0
            def pair(p,cut):
                return (144*p+2*r)/31-cut+200*t
            tau=[6*z+(2-28*z)/(63-Q(32,15))+180*t,
                 pair(z,Q(".0028")),pair(z,Q(".003066")-Q(".0275")*(z-Q(".04145"))),
                 pair(z,Q(".003066")-Q(".0275")*(z-Q(".04145"))),
                 pair(z,Q(".00330")+Q(".063")*(z-Q(".048"))),
                 pair(z,Q(".00373")+Q(".14")*(z-Q(".054"))),
                 C+9*z/2][row]
            Hq=1+tau
            H=Hq if row<4 else 1+(intercept if row==4 else C)+9*z/2
            Hb=1+pair(z+b,Q(".00390")) if b else Hq
            P=T+r-H-w
            q=beta+z+tau+2*w+25*t
            v=A-1-q
            cap=Y-22*t
            oldP=A-1-(beta+z+5*t)-tau-6*t-w
            load=A-(beta+z+5*t)-w-10*t
            D=d+Q(".2692") if row==0 else A-1-4*w+v-Q(".001") if row<3 else q-3*v+2*w+800*t
            U=(A-1-D)/2
            assert beta-z-t>U
            loss=q-D-U
            G=D+cap-A+r
            assert min(oldP,G,D-d-2*z-w-100*t,v-w-40*t)>0
            paid=max(0,loss,2*loss-G)
            assert oldP>paid and load>2*q-D+2*paid
            if row<3:
                fee=A-r-D-3*U/2+w/2+30*t
                assert U-w-20*t>loss and oldP>fee and load>2*q-D+fee
            else:
                assert U-w-20*t>2*loss
            if row==0:
                h=Q(".1346")
                assert min(Q(1,4)-h-z-w-100*t,beta-z-t-h-w-100*t,oldP-h,
                           h-3*z-w-32*t,load-A+r-h,load-2*(A-r)+d+h)>0
                continue
            p=U-2*w
            B=min(A-1-Hq+Y,(r+Y-1)/2-z)
            assert p+B/2>0
            if row<3:
                assert P>oldP>max(2*z,z-p) and A-H<r
                continue
            assert (z-P+slack>0)==(row>4 or (row==4 and z>fold))
            E=max(0,z-P+slack)
            m=min(E,max(E,z-p)-P)
            Y0=Y-Hq+H
            assert max(0,m)<min(Y0,U)
            candidate=(max(0,m)+min(Y0,U))/2
            assert m<candidate<min(Y0,U)
            scope.append((H-A+r-U,row,z))
            if row==6 and z==upper:
                print("right edge  rho, m, U, Y0, H-A+r",*(f"{float(a):.10f}" for a in (z,m,U,Y0,H-A+r)))
                print("exact U, H-A+r",U,H-A+r)
            D0=D-T
            D1=A-r-Y0-T
            assert D1==s+w+Hq-H
            assert 0<=E<z and E<Y0 and D0>max(2*P,P+D1,P+z-U)
            assert m<U and m<=P and (z-p<P if z<=Q('.0525') else p>m+w)
            assert D0-2*P+m+w+max(E,m+Hb-H)<Y+b
            R=r-w-z
            L=Q(3,2)-r+w
            U1=(Q(1,2)-D1)/2
            small=max(0,D1-2*P)
            S=2*(small+max(0,z-2*P))+2*w+D1+max(0,z-P)
            assert U1-2*w>z and z<Q(".060")<U1 and Q(".12")+L<r-w-D1
            assert max(small+z,small+max(0,z-P)+L,S+w+Hq-Y-T)<R
            assert S+w+z<Y0
            if row==6 and z==upper: assert 3*P-z==2*slack
            triple=[P+E-z,2*P-E,3*P-z]
            data.append(triple)
            for i,x in enumerate(triple):
                assert x>=0 and (x>0 or s==end)
                if not x: zeros[i]+=1
    minima=list(map(min,zip(*data)))
    assert min(scope)[0]>0
    print("row points",count,"min H-A+r-U, row and rho",*min(scope))
    assert minima==[slack,slack,2*slack]
    print("sigma",s,"gamma",1/A,"fold",fold,"margins",*minima,"zeros",dict(zeros))
for s in sorted({start+(end-start)*i/8 for i in range(9)} | {example}):
    check(s)
# Evaluate the obstructing inequality just beyond the endpoint.
s=end+Q(1,10**8)
z=s/2
P=Q(1,2)-2*s+z-C-9*z/2
assert 3*P-z==-Q(47,4*10**8)
print("Beyond the endpoint the same growth test fails:",3*P-z)
