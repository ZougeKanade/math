"""Exact test of the finite profile implications, Python 3.10+."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import json

ROOT = Path(__file__).resolve().parent
sigma = Q(12, 65)
A = 2 - sigma
B = A - 1
T = A - Q(3, 2)
theta = Q(1, 10**7)
epsilon = 10 * theta
SUPPORTS = tuple(tuple(map(Q, row)) for row in (
    ('.044','.051','.0800'),
    ('.051','.056','.0785'),
    ('.054','.056','.0778'),
    ('.056','.064','.0790'),
    ('.064','.071','.0800'),
))

def require(cond, label):
    if not cond:
        raise ValueError(label)

def inputs():
    # The three outer intervals use conservative affine lower budgets.
    ranges = [
        ('0','.027','.036','.064','.027',2),
        ('.027','.034','.033','.052','.0255',2),
        ('.078','6/65','.0427','.0139','.0139',1),
    ]
    for i, (a,c,U,b,d,k) in enumerate(ranges,1):
        yield i,Q(a),Q(c),Q(U),Q(b),Q(d),Q(0),k,([1,0,0,0,0] if i==3 else [1,1,1,1,0])
    raw = json.loads((ROOT/'profiles.json').read_text(encoding='utf8'))
    require(len(raw)==45,'number of interior profiles')
    for i, row in enumerate(raw,4):
        require(row['id']==i and len(row['tests'])==5,i)
        a,c,o = (Q(row[k],10**7) for k in ('left','right','offset'))
        U,b = (Q(row[k],10**8) for k in ('U','step'))
        yield i,a,c,U,b,b,o,2,row['tests']

def zero(i,a,c,p,o,domains):
    if o:
        require(any(L<=a<c<=H and o==s for L,H,s in domains),('support',i))
        return 7*p/2+o
    if i==3:
        return Q(13,25)
    require(c<=Q('.044') or a>=Q('.071'),('slope domain',i))
    s=Q('.09') if c<=Q('.044') else Q('.16') if a>=Q('.0765') else Q('.15')
    require(not a<Q('.0765')<c,('slope break',i))
    value=4*p+2*(1+p)/(15+8*(1-s)**2)+epsilon
    require(s*(1-value-p)>p,('slope feasibility',i,p))
    return value

def mixed(rec,p,U,D,t):
    """Evaluate the iterates themselves. The first moving cap suffices."""
    mark,cut,n,y,g=rec
    require(mark=='M' and cut in (0,1) and n in (2,3),'mixed format')
    y,g=Q(y,10**8),Q(g,10**8)
    R=D-(t-3*p if cut else 0)
    require(0<y<=1 and g>=0,'initial window')
    def advance(u):
        v=D-u
        return t-2*p-v,p+v
    mlo,_=advance(U)
    mhi,_=advance(R)
    tests=[t-2*p,mlo,g+n*mlo-U,B-g-n*mhi-p,y-p-2*R]
    for k in range(1,n+1):
        # Both branches of Y_k+g_{k-1}-2u have slope 2k-3.
        u=R if k==1 else U
        gain,cost=advance(u)
        last=g
        for _ in range(k-1):
            last+=gain
        tests.extend([y-k*cost+last-2*u,sigma+g+gain-(k-1)*cost+last-2*u])
    # Also walk the unsimplified recurrence at both physical endpoints.
    if min(R,D)>=U:
        for u in (U,min(R,D)):
            gain,cost=advance(u)
            h,z=g,y
            for _ in range(n):
                if h>u:
                    break
                z=min(z-cost,sigma+h+gain)
                require(z+h>2*u and z>0,('transfer',p,u))
                h+=gain
            require(h>u and B-h>=p,'exit')
    return min(tests)

def verify():
    xs=list(inputs())
    ordered=sorted((a,c) for _,a,c,*_ in xs)
    require(ordered[0][0]==0 and ordered[-1][-1]==sigma/2,'endpoints')
    require(all(c==d for (a,c),(d,h) in zip(ordered,ordered[1:])),'coverage')
    counts=Counter()
    bounds=[]
    cuts=[]
    for i,a,c,U,b0,b1,o,k0,tests in xs:
        require(0<=a<c<=sigma/2 and 0<U<1,('domain',i))
        for L,test in enumerate(tests,1):
            # At the terminal level U>D is exactly U+9*b>2*w.
            require(L!=5 or test==0,('terminal',i))
            name=test if type(test) is int else 'M'
            if i>=4:
                counts[name]+=1
            if name=='M':
                counts['steps'+str(test[2])]+=1
                if test[1]:
                    cuts.append((i,L))
            for p,b in [(a,b0),(c,b1)]:
                w=sigma-2*p
                q=zero(i,a,c,p,o,SUPPORTS)
                require(q<min(1-p,B) and b>0 and 2*w<U+9*b<2,('bounds',i,p))
                t0=T-2*theta
                require(t0>2*p and k0*t0-Q(k0*(k0+5),2)*p>2*w,('base',i,p))
                D=2*w-(2*L-1)*b
                t=T-L*p-2*(L+1)*theta
                if name=='M':
                    gap=mixed(test,p,U,D,t)
                else:
                    require(test in range(4) and (test==0 or t>2*p),('prefix',i,L,p))
                    gap=U-D+sum((t-(j+2)*p for j in range(1,test+1)),Q(0))
                require(gap>0,(i,L,p,gap))
                bounds.append((gap,i,L,p,name))
    require([counts[k] for k in (0,1,2,3,'M')]==[102,19,24,28,52],'branch counts')
    require(cuts==[(16,3),(34,1),(35,1),(42,1)],'cuts')
    require((counts['steps2'],counts['steps3'])==(46,6),'depths')
    tests=[('middle',lambda r:r[1]>=4),('mixed',lambda r:r[4]=='M'),
           ('outer',lambda r:r[1]<4)]
    print('Coverage:',len(xs),'closed intervals, 0 to',sigma/2)
    print('Middle profiles:',dict(counts))
    print('Cuts (row, level):',cuts)
    for title,select in tests:
        gap,i,L,p,k=min(r for r in bounds if select(r))
        print(title,'min',gap,'at row',i,'level',L,'p',p,'test',k)
        if title=='middle':
            require(gap==Q(228717,1300000000),'middle margin')
        if title=='mixed':
            require(gap==Q(3667779,1300000000),'mixed margin')
    print('A =',A,'conditional exponent =',1/A)
    print('Finite implications only. Arithmetic preparation is an assumption.')

if __name__=='__main__':
    verify()
