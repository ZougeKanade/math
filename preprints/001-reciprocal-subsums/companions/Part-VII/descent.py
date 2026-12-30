"""Independent rational replay of the five scalar descent schedules.
No lattice assertion follows from these numerical comparisons alone.
"""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import json

A=Q(118,65)
unit=10**6
datafile=Path(__file__).with_name('descent.json')

def need(ok):
    if not ok:
        raise ArithmeticError('invalid descent witness')

def paths(d,m,g,size):
    # Cost of all compositions, evaluated by shortest paths on a DAG.
    h=[0]+[None]*size
    for i in range(size):
        for length in range(1,min(size-i,len(d)-m-1)+1):
            j=i+length
            cost=h[i]+d[m+length]-g
            if h[j] is None or cost<h[j]:
                h[j]=cost
    return h

def run(block):
    lo,hi,c,a=(Q(i,10**8) for i in block['x'])
    S,B=(Q(i,unit) for i in block['p'])
    N=block['N']
    need(0<lo<hi<1 and 0<c and 3*(1-lo)<2*a and a==Q('1.81538')<A)
    need(0<S<1 and B>0 and N==48)
    ends=(lo,hi)
    def base(p):
        return 7*p/2+c
    for p in ends:
        need(p<base(p)<1-p and S*(1-p-base(p))>p and B*p>=base(p)-p)
    parent=[int(j*(1-lo)/a)+1 for j in range(N+1)]
    d=[0,-unit,0]
    for j in range(3,N+1):
        need(1<=parent[j]<j)
        d.append(d[parent[j]]+unit)
    def pure(d0,k):
        need(2<=k<=N)
        for p in ends:
            h=base(p)
            u=[None,0,(1-S)*h-p]
            for j in range(3,k+1):
                need(p*d0[j]<unit*h)
                u.append(h-p-p*d0[j]/unit+(1-S)*u[-1]+S*u[-2])
            need(u[-1]>2*(1-p))
    @lru_cache(None)
    def increasing(s,alpha):
        rem=(1-hi-base(hi))/hi
        psi=0
        while rem:
            w=min(rem,B)
            psi+=w*(s+alpha*psi)
            rem-=w
        need(psi>1)
    count=change=real_change=0
    smallest=Q(1)
    for row in block['y']:
        m,g,J,t,*extra=row
        need(3<=m<N and 0<=g<d[m] and 0<=J and m+J<=48)
        if J==0:
            need(not extra)
            h=paths(d,m,g,N)
            pure([z if i<3 else min(z,g+h[i]) for i,z in enumerate(d)],t)
        else:
            count+=1
            h=paths(d,m,g,J)
            alpha,*ks=extra
            alpha=Q(alpha,unit)
            s=Q(t,unit)
            q,M=parent[m]-1,len(ks)
            need(1<=q<m and g>=d[q]+unit and 0<s<1)
            need(0<=alpha<=Q('.32') and all(2<=k<=N for k in ks))
            if alpha:
                need(M>0 and s<=Q('.08'))
                increasing(s,alpha)
            if lo<1-q*a/m<hi:
                change+=1
            cut=1-q*A/m
            if lo<cut<hi:
                real_change+=1
            # The extension is compared on the full parameter interval.
            # Arithmetic use of the positive-width rule is restricted to p<=cut.
            for p in sorted({lo,hi,max(lo,min(hi,cut))}):
                T=base(p)
                om=m*(1-p)-a*q
                actual=m*(1-p)-A*q
                need(om<a and (p>cut or 0<=actual<=om))
                if alpha:
                    need(alpha*(2*om*(1+s)+B*p)<=M*(1-s)*(1-s-alpha)*p*(1+s))
                else:
                    need(s*(1-p-T)>p)
                lam=p*(d[m+1]-g)/unit
                R=T-p-p*d[q+1]/unit-M*lam
                need(R>(p if M else 0))
                u=[0,R/(1+s)-p*h[1]/unit]
                for j in range(2,J+1):
                    u.append(R-p*h[j]/unit+(1-s)*u[-1]+s*u[-2])
                result=u[-1]
                for i,k in enumerate(ks,1):
                    L=R-p+(M-i)*lam
                    need(L>0)
                    v=[None,0,(1-s)*L]
                    for j in range(3,k+1):
                        v.append(L-p*d[j]/unit+(1-s)*v[-1]+s*v[-2])
                    result+=L+v[-1]
                need(result>2*om)
                smallest=min(smallest,result-2*om)
        d[m]=g
        for j in range(3,N+1):
            d[j]=min(d[j],d[parent[j]]+unit)
        for j in range(N-1,2,-1):
            d[j]=min(d[j],d[j+1])
    pure(d,block['k'])
    need(smallest>=Q(11487914,10**14))
    print('range',lo,hi,'offset',c,'updates',len(block['y']),'mixed',count,
          'interior roots (relaxed, actual)',change,real_change,
          'mixed margin x 10^14 floored',int(smallest*10**14))
    return len(block['y']),count,change,real_change

if __name__=='__main__':
    raw=json.loads(datafile.read_text(encoding='utf8'))
    need(len(raw)==5)
    totals=[sum(x) for x in zip(*(run(z) for z in raw))]
    need(totals==[4259,3902,406,350])
    print('Totals (updates, mixed, relaxed roots, actual roots):',*totals)
