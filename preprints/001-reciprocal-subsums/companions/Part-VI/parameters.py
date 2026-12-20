"""Rational checks for Tables 1 and 2. Use --all for the entire list. Python 3.10+."""
from fractions import Fraction as F
import sys
θ = F(1,10**8)
σ0 = F('.11142')
K0 = F(2,31)-F('.000945')+200*θ
σ1 = F(12,47)*(F(1,2)-K0)
assert σ1 == F(40587699,364250000)
σ = σ0
a = 2-σ
β = F(1,2)+5*θ
vals=[]
def test(name,x):
    assert x>0 or (σ==σ1 and x==0 and name in ('P3','first E','second growth')),(side,p,name,x,float(x))
    if "--all" in sys.argv:
        print(side,p,name,x)
    vals.append((x,name,p,side))

def order13(p):
    assert F('.053') <= p <= F('.056')
    r=1-p
    λ=F('.0075')
    W=F(2,31)-p/2-F('.000945')
    t=5*p+W+200*θ
    d=[0,0,F(0),p,p]+[p+(k-1)*λ for k in range(5,14)]
    assert sum(d)==11*p+72*λ
    v=W+2*p-12*λ
    α=F(25,13)
    inc=F('.0017')
    c=(25*v+12*d[13]-sum(d)-2*r)/13
    test("sup-constant",c-F('.00198'))
    test("sup-drift",13*(c-inc)-40*θ)
    test("sup-end",-(α**6)*θ+inc*(α**6-1)/(α-1)-p-4*θ)
    zcap=p+5*θ+5*v+F(18,13)*(p+4*θ)+θ
    test("sup-z",F('.43')-zcap)
    for q in (-θ,p+4*θ):
        for z in (0,zcap):
            f=v+q+z
            target=α*q+inc
            A=f-z-target-3*θ
            g=f+p+d[13]+2*θ
            test("sup-lower",f-z)
            test("sup-h",F('.9')-f)
            test("sup-w",t-10*θ+q+z-p-100*θ-g)
            test("sup-d",r-2*θ-g)
            A=13*A
            for i in reversed(range(2,14)):
                gain=g-p-d[i]-2*θ-z
                test("sup-k",gain)
                A+=gain
            test("sup-a",A-2*r-θ)
    h=(2*r-31*W-11*p-5*λ+160*θ)/15
    H=h+F('.000070')
    Hp=H+30*θ
    Z=F('.165')
    fmax=F('.112')
    zmax=Z+9*(W+h)+F(16,15)*(p+4*θ-h)
    test("cm-h",h)
    test("cm-bound",p-H)
    test("cm-increase",h+F(31,16)**10*(H-h)-p-4*θ)
    test("cm-z",F('.70')-zmax)
    test("cm-zmax",r-2*θ-W-5*p-8*θ-zmax)
    test("cm-global",H-p-4*θ+Z-fmax)
    test("cm-low",Z-p-5*θ)
    for q in (H,p+4*θ):
        for z in (0,zmax):
            f=W+q+z
            tar=h+F(31,16)*(q-h)
            A=f-z-tar-3*θ
            test("cm-f",F('.9')-f)
            test("cm-a",f-z)
            for _ in range(2):
                A=4*A+3*(f-z)+p+λ
                f+=2*p+2*θ
            test("cm-d",r-2*θ-f)
            test("cm-w",t-10*θ+q+z-p-100*θ-f)
            test("cm-end",A-2*r-θ)
    test("cm-start",W-θ)
    test("cm-f1",fmax-W-p-2*Hp)
    test("cm-space",r-2*θ-W-4*p-2*Hp-4*θ)
    test("cm-gap",31*W+19*p-33*Hp-44*θ+2*λ-2*r-θ)
    for l,y,z in ((-θ,F(0),F(0)),(-θ,Hp,F(0)),(-θ,Hp,Hp),(Hp,F(0),F(0))):
        f=W+p+l+z+y
        test("cm-fpos",f-z)
        A=3*W+p+2*l-2*z+y-4*Hp-4*θ
        A=4*A+3*(f-z)+p+λ
        f+=2*p+2*θ
        A=2*A+f-z
        f+=p+2*θ
        test("cm-direct",A-2*r-θ)
        test("cm-width",t-10*θ+l+z+y-p-100*θ-f)
    return t

def bridge(p,w):
    assert F('.055')<=p<=F('.056') and 0<=w<=F('.00145')
    r=1-p
    W=F(2,31)-p/2-F('.000945')
    t=5*p+W+195*θ
    h=(2*r-31*W-11*p+160*θ)/15
    H=h+F('.000070')
    Hp=H+30*θ
    Z=F('.11')
    fmax=F('.04')
    zmax=Z+9*(W+h)+F(16,15)*(p+4*θ-h)
    test('bridge peak',h+F(31,16)**10*(H-h)-p-4*θ)
    test('bridge z',F('.70')-zmax)
    test('bridge r',r-2*θ-W-5*p-zmax-12*θ)
    test('bridge A',H-p-4*θ+Z-fmax)
    test('bridge seed',Z-p-5*θ)
    test('bridge init',W-500*θ)
    for q0 in (H,p+4*θ):
        target=h+F(31,16)*(q0-h)
        for z in (0,zmax):
            f=W+q0+z
            A=W+q0-target-3*θ
            test('bridge f',F('.9')-f)
            for _ in range(4):
                A=2*A+f-z
                f+=p+2*θ
            test('bridge prec',A-2*r-θ)
            test('bridge width',t+q0+z-p-100*θ-f)
    B=4*w+F('.00010')
    test('bridge range',fmax-H-θ-Hp-B)
    test('bridge dim',p-4*Hp-F(3,2)*B-θ-F('.001'))
    test('bridge vol',B/2-2*w-F('.00004'))
    return t+5*θ

def paired(short=False,aux=False):
    p=1-r
    front=side>=5
    ε=F('.0028') if side==1 else F('.003066')-F('.0275')*(p-F('.04145')) if side<=3 else F('.00330')+F('.063')*(p-F('.048'))
    if front: ε=F('.00373')+F('.14')*(p-F('.054'))
    Z=F('.16')
    n0=10
    eta=F('.000070')
    fmax=F('.110')
    if side==6 and not aux and not short:
        tt=bridge(p,σ-2*p)
        assert tt==F(2,31)+F(9,2)*p-F(".000945")+200*θ
        return tt
    if short and side>=5:
        return order13(p)
    if short:
        assert not aux and F('.043')<=p<=F('.056')
        ε=(8*p-F('.0026'))/F('99.2')
        Z=F('.160')
        fmax=F('.112')
    if aux:
        assert side>=5 and not short
        p+=F('.0026')
        ε=F('.00390')
        Z=F('.170')
        n0=9
        eta=F('.00016')
        fmax=F('.117')
    w=(2*r-11*p)/31-ε
    t=5*p+w+200*θ
    h=(31*ε+160*θ)/15
    H=h+eta
    Hp=H+30*θ
    test('pair-peak',h+F(31,16)**n0*(H-h)-p-4*θ)
    zmax=Z+(n0-1)*(w+h)+F(16,15)*(p+4*θ-h)
    test('zmax',F('.70')-zmax)
    if not short: test('angle-fourth',Hp-(3*p-Z)/2-F(17,4)*θ)
    test('angle-upper',H-p-4*θ-fmax+Z)
    test('angle-band',Z-p-5*θ)
    test('pair-w',w-500*θ)
    test('pair-w-max',F('.053')-w)
    test('pair-H',p-H)
    for q0 in (H,p+4*θ):
        target=F(31,16)*(q0-ε)-10*θ
        test('drift',target-q0)
        for z in (0,zmax):
            f=w+q0+z
            A=w+q0-target-3*θ
            test('pair-f',F('.9')-f)
            for _ in range(4):
                assert -1<A<3
                A=2*A+f-z
                f+=p+2*θ
            test('pair-drift',A-2*r-θ)
            test('pair-end',r-2*θ-f)
            test('pair-width',t+q0+z-p-110*θ-f)
    if short:
        test("short f", fmax-w-p-2*Hp)
        test("short Z", Z-p-5*θ)
        test("short rank", r-2*θ-w-4*p-2*Hp-6*θ)
        test("short gain",31*w+19*p-33*Hp-45*θ-2*r)
        test("short width",t-w-5*p-116*θ)
        assert t==F(2,31)+F(9,2)*p+F('.0026')/F('99.2')+200*θ
        return t
    for z in (0,Hp):
        b=w+2*z+p
        test('f0-max',fmax-b)
        A=F(3,2)*b-6*z-5*Hp+b-p-z
        B=3*(b-p)-6*z-5*Hp+b-p-z
        C=2*b-p-3*z-2*Hp
        for j in range(1,4):
            C=2*C+w+z+j*p
            A,B=2*A+w+z+j*p,2*B+w+z+j*p
        assert (5*A+3*B)/8==(63*w+37*p)/2-40*Hp
        assert C==23*w+19*p+15*z-16*Hp
        assert (5*A+3*C)/8==(51*w+43*p)/2-31*Hp
        A2=A+4*(2*p-b-Hp)
        C2=C+4*(2*p-b-Hp)
        assert (7*A2+17*C2)/24==(121*w+145*p)/6-27*Hp
        test('pair-gain',((5*A+3*C)/8 if front else B-15*z if side<=3 else (5*A+3*B)/8)-2*r-F('.00001'))
        cost=b+3*p+8*θ
        test('pair-density',t+2*z-111*θ-p-cost)
        test('pair-width2',r-2*θ-cost)
    return t

def plain5():
    m=15
    u = (2-28*p)/(63-F(32,m))
    t = u+6*p+180*θ
    test("u",u-500*θ)
    test("t",r-t-m*p-600*θ)
    test("z",1-m*(p+7*θ))
    test("starting",(m-1)*(u+θ)-p-6*θ)
    for z in (F(0),m*(p+7*θ)):
        for q0 in (-θ,p+6*θ):
            w=u+θ
            e=w-(w+q0)/m
            for j in range(5):
                e=2*e+w+q0+j*p
            test("end",e-2*r-θ)
            f=w+q0+z+24*θ+5*(p+2*θ)
            test("last",r-θ-f)
            test("all",t-10*θ+q0+z-2*θ-p-100*θ-f)
    return t
def old_large(b,mixed):
    D=d+b
    u=(a-1-D)/2
    lam=u-2*g-20*θ
    delta=q-D-u
    G=D+Y-a+r
    test("old z",G)
    test("old b",b-2*p-2*g-100*θ)
    test("old q",a-1-q-2*g-40*θ)
    for j,J in enumerate((0,delta,2*delta-G)):
        test("old pair n"+str(j),P-J)
        test("old pair load"+str(j),L-2*q+D-2*J)
    if mixed:
        Z=a-r-D-F(3,2)*u+g+30*θ
        test("old one precision",lam-delta)
        test("old one n",P-Z)
        test("old one load",L-2*q+D-Z)
    else:
        test("old pair precision",lam-2*delta)
def run():
    α=F('.12')
    test('α',α-σ)
    test('extreme',a-1-α)
    test("prefix dim",r-prefixdim)
    test("Gaussian",β+prefixdim-1-θ/8-8*g-22*θ)
    test("Gaussian 2",2*β-1-θ/8)
    test("volume",2*a-3*r-(1+β+θ)/2)
    test("sample",a-1-t-8*θ)
    assert r-θ+q-4*g-15*θ-β==1+t+9*θ
    assert r-θ-Y-4*g-15*θ-β==θ
    if side==0:
        H=W=F('.1346')
        U=F(1,4)-(H+W)/2
        test("early U",U-p-2*g-100*θ)
        test("early cap",β-p-θ-H-2*g-100*θ)
        test("early P",P-W)
        test("early L",L-a+r-H)
        test("early switch",H-3*p-2*g-32*θ)
        test("early second",L-2*(a-r)+d+H)
        old_large(H+W,True)
def left():
    w=2*g
    v=a-1-q
    run()
    B=v
    test("B smaller",(r+Y-1)/2-p-B)
    U=2*w-B/2+F('.0005')
    D=a-1-2*U
    old_large(D-d,True)
    test('dir',B)
    test('angd',U)
    test("D cap",β-p-θ-U)
    test("two-factor gap",P-2*p)
    test("two-factor minimum",r-a+1+t)
    test("D vs q",q-D)
    test('E1',P+U-2*w-p)
    test('first',r-w-P-D+d)
    test('P positive',P)
    test('raw small',a-1-t-8*θ)
    test('count',r-β-2*w-40*θ)
    test('three-probe gap',2*a-3*r-β)
# (5.9) gives a norm <= x^-19 after discarding exceptional targets.
# Its square contributes x^(s-38) after division by the main weight.
# These two redundant sanity checks only track that fixed precision.
TARGET_NORM_POWER = 19
SQUARED_ERROR_POWER = 2 * TARGET_NORM_POWER
def right():
    v=a-1-q
    capture=v-2*g-400*θ
    D=q-v-2*capture
    test("capture",capture)
    test("D<q",q-D)
    old_large(D-d,False)
    test("D cap",β-p-θ-(a-1-D)/2)
    test("prefix",r-prefixdim)
    test("batch projection",β+prefixdim-1-θ/8-8*g-22*θ)
    test("probe Gaussian",2*a-3*r-(1+β+θ)/2)
    test("three-probe gap",2*a-3*r-β)
    test("A>H",a-1-t-8*θ)
    test("room j",2*r-F('1.5'))
    j=F('1.5')
    d0=a-j
    w=2*g
    y=F('.5')-p-2*w
    q0=1+t-y
    ell=j-r+w
    tl=paired(short=True) if side>=4 else t
    if side in [4,5]:test('smaller H',t-tl)
    P0=d0+r-1-tl-w
    b=F(0)
    t1=t
    if side>=5:
        b=F('.0026')
        t1=paired(aux=True)
        test("gain tau",t1-t)
    shift=t-tl
    y0=y-shift
    test("Y0",y0)
    test("adjust M",P0-t1+tl)
    test("Yb",2*r-1-2*w-y-b)
    test("trim",r-y-b)
    test("aux-count",a-1-t1)
    test("project",r-F('.5')-b)
    test("P",P0)
    test("B2",F('.5')-p-2*w)
    test("P0-v",P0-v+10**3*θ)
    δ=F(47,8)*(σ1-σ)
    c=max(F(0),p-P0+δ)
    test("P3",P0+c-p)
    test("c<rho",p-c)
    test("c+1",j-c-1)
    U=(a-1-D)/2
    Δ0=D-d0
    E=c
    for B0 in (a-1-q0,(r+y-1)/2-p):
        test("first excess",U-2*w+B0/2)
    if side<4 or (side==4 and p<=F('.0525')):
        test("first cross",P0+U-2*w-p)
    if side>=5 or (side==4 and p>=F(".0525")):
        test("first cross avg",U-3*w-E+P0)
        test("first cross alt",2*U-5*w-p+P0)
        test("M smaller",2*P0-p+U-2*w)
        test("Raw alt",2*U-p-2*w+P0)
        test("cap alt",y+b-Δ0-p+U-3*w+3*P0-E)
        test("tail alt",y+b-Δ0-2*p+2*U-5*w+4*P0-t1+tl)

    test("first E",2*P0-E)
    test("first raw E",Δ0-P0-max(σ+w+shift,p-U))
    test("first raw E2",Δ0-2*P0)
    test("first raw cap",y0-E+P0)
    test("first E vs Y",y0-E)
    test("K clamp",E+SQUARED_ERROR_POWER-r)
    test("first raw signal",U-E+P0)
    test("first zero",Δ0)
    test("first first",r-w-max(p-U+2*w,E)-Δ0-E)
    test("first raw cross",Δ0+U-p)
    R=Δ0+E-3*P0
    test("first cap",y+b-R-w-E)
    test("first cap gain",y+b+P0-t1+tl-R-w-E)
    test("first E clamp",P0+SQUARED_ERROR_POWER-r)
    # This compares Y0 to rho. The proof chooses m < Z' < min(Y0,U).
    test("first Z clamp",y0-p)
    Δ1=a-r-y0-d0
    assert Δ1==σ+w+shift
    U1=(a-1-d0-Δ1)/2
    test("D1",Δ1)
    test("second cross",U1-2*w-p)
    test("second raw angle",U1-F('.060'))
    test("second raw turn",r-w-Δ1-2*F('.060')-ell)
    test("second m",j-p-1)
    E1=p
    R1=r-w-E1
    test("second full",F('.060')-E1)
    test("second growth",3*P0-E1)
    for Ds in (F(0),Δ1-2*P0):
        test("S0",R1-Ds-E1)
        for z in (0,E1-P0):
            test("S1",R1-Ds-z-ell)
            for z2 in (0,E1-2*P0):
                S2=2*(Ds+z2)+2*w+Δ1+z
                test("S2",y0-E1-w-S2)
                test("S2 gain",R1-S2-w-q0+d0)
    test("positive L",ell)
    test("T positive",d0)
    test("lift",a-r)
    test("third",2*a-3*r)

def verify(sig):
    global σ,a,side,p,r,β,d,P,L,Y,g,q,t,prefixdim,κ,vals
    vals=[]
    σ=sig
    a=2-σ
    if not __debug__:
        raise RuntimeError("Enable assertions")
    side=-2
    for p in (F('.053'),F('.056')):
        order13(p)
    for p in (F(".055"),F(".056")):
        for w in (F(0),F(".00145")):bridge(p,w)
    side=-1
    for p in (F(0),F(1,14),σ):
        w=max(0,(2-28*p)/31)
        test("full t",F('.67')-6*p-w-60*θ)
        test("full r",1-8*p-w-40*θ)
    test("full size",a-1-F('.67'))
    cuts=[F(0),F('.0230'),F('.0310'),F('.0375'),F('.043'),F('.0538'),F('.055'),σ/2]
    assert cuts==sorted(set(cuts))
    for side in range(len(cuts)-1):
        prefixdim=F('.948') if side<=3 else F('.944')
        nodes=cuts[side:side+2]
        if side>=3:
            values=[]
            for p in nodes:
                r=1-p
                tt=paired(short=(side>=4))
                pp=a-F(3,2)+r-1-tt-(σ-2*p)
                values.append(p-pp+F(47,8)*(σ1-σ))
            f,g0=values
            if f*g0<0:
                corner=nodes[0]-f*(nodes[1]-nodes[0])/(g0-f)
                assert nodes[0]<corner<nodes[1]
                nodes=nodes+[corner]
                print("c crossing",side,corner,float(corner))
        if side==4:nodes=nodes+[F('.0525')]
        for p in nodes:
            r=1-p
            g=σ/2-p
            t=plain5() if side==0 else paired()
            κ=β+p+5*θ
            q=β+p+t+4*g+25*θ
            Y=r-θ-β-4*g-16*θ
            d=a-F(3,2)-10*θ
            P=a-1-κ-t-6*θ-2*g
            L=a-κ-2*g-10*θ
            if side<=2:
                if side==0: run()
                else: left()
            else:
                right()
    print("σ",σ,"N",len(vals),"zeros",sorted(set(n for x,n,_,_ in vals if x==0)))
    print("gamma",1/a,float(1/a),"strict",min(v for v in vals if v[0]>0))
    for name in ["bridge dim","first cross","first E","first cap","P3","second growth","S2"]:
        val,_,p0,side0=min(item for item in vals if item[1]==name)
        print(name,side0,p0,val,round(float(val),10))


def barrier(k):
    assert k in (2,3)
    p=σ1/2
    r=1-p
    H=1+K0+F(9,2)*p
    T=F('.5')-σ1
    A=2-σ1
    P=T+r-H
    assert 3*P==p
    E=k*P
    Y=F('.5')-p
    q=H-Y
    s=list(map(F, ('.370','.82','.930') if k==2 else ('.073','.225','.52','.90')))
    f=[s[i]+(i+1)*P for i in range(k)]+[r]
    F0=[T+i*P+s[i] for i in range(k+1)]
    assert max(F0)<A and F0[-1]>H+P
    assert s[-1]>r-E and max(s[:-1])<r-E
    assert f==sorted(f) and min(f)>0
    assert all(F0[i]-f[i]==H-r for i in range(k))
    assert all(s[i+1]>f[i] for i in range(k))
    assert H-s[-1]<T+E-P
    assert A-2*r==0 and H-r<q
    Ds=(F('.5')-4*P if k==2 else 2*p)-2*P
    for i in range(k+1):
        left=0 if i==0 else f[i-1]
        assert F0[i]-left<q
        assert F0[i]-2*left<T+Ds
        assert F0[i]-left-f[i]<T
        assert F0[i]>f[i]
        if i>0:
            assert F0[i]-s[i]-left==T-s[i-1]
        if i<k:
            assert F0[i]-s[i]-1<T-s[k-1]
            assert F0[i]-s[i]-1-r<T+E-r
    print("block",k,"T+Ds",float(T+Ds),"q",float(q))
    for i in range(k+1):
        print(i,*[round(float(z),8) for z in (s[i],F0[i],f[i],T+i*P)])

if __name__=="__main__":
    verify(σ0)
    verify(F(118,1059))
    verify(σ1)
    barrier(2)
    barrier(3)
