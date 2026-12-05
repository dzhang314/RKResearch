from previous10 import previous
from fivespectralcert import *
from functools import lru_cache
from math import prod
from itertools import combinations
def inlet_at(h12):
    g0=h12['g'];s,x,y,z,w,k,eta,zet,pn=[h12[t]for t in('s','x','y','z','w','k','eta','zet','pn')]
    old=h12['rs'];rs=old+[k];F=[pp(pn,t)for t in rs];hh=2*O/3;sn=s/x;c=[Z,hh,*rs,sn];h=[Z,hh**3/6]+[Z]*6;f=[Z,h[1]*hh/2]+[v/27 for v in F]+[Z];R=[[Z]*8 for _ in range(8)];R[1][:2]=[hh/2]*2
    for a,b in combinations(c,2):nz(a-b)
    for t in [x,s,h12['M0'],pn[0],pp(pn,sn),*F,h12['P1'],2*y-1,y-2,y*y-4*y+1]:nz(t)
    def cp(t,j):return [a**j for a in t]
    def make(t,v,r):
        D0=solve([cp(r,j)for j in range(1,len(r)+1)],[(t**(j+1)-v)/(j+1)+(eta*v*(t-1)if j==4 else Z)for j in range(1,len(r)+1)])
        return [t-3*v/4-sum(D0,Z),3*v/4,*D0]
    for j,(t,q)in enumerate(zip(rs,F)):
        r=rs[:min(j+1,4)];row=make(t,q,r);R[j+2][:len(row)]=row
    a0=h12['a0']/x;d=h12['d']/x;nz(d);R[-1]=[a0,Z]+solve([cp(rs,j)for j in range(5)],[sn**(j+1)/(j+1)-a0*(Z**j)-d*sn**j for j in range(5)])+[d]
    def av(v):return [dot(row,v)for row in R]
    def check0(v):check(v,'1e-84')
    def interp(q,b):return P(inter(q,b))
    f1=f[2];a3=(av(cp(c,3))[2]-O/4)/nz(f1);bb=interp(rs[:2],[(a-c[i]**5/5)/nz(f[i])for i,a in enumerate(av(cp(c,4)))if i in(2,3)]);ll=interp(rs[:2],[a/nz(f[i])for i,a in enumerate(av(f))if i in(2,3)])
    for j in range(1,6):
        a=av(cp(c,j));comp=lambda i,t: (h[i]if j==2 else(a3*f[i]if j==3 else(bb(t)*f[i]if j==4 else Z)))
        if j<5:check0([a[i]-t**(j+1)/(j+1)-comp(i,t)for i,t in enumerate(c)if i!=1])
        check0([a[-1]-sn**(j+1)/(j+1)])
    check0([av(h)[i]-f[i]for i in range(8)]+[av(f)[i]-ll(c[i])*f[i]for i in range(8)if i!=1])
    delta=[t-c[i]**6/6 for i,t in enumerate(av(cp(c,5)))];cf=[t*m for t,m in zip(c,f)];ac=av(cf);check0([ac[7],delta[7]])
    B5=hull(rs);lm=[1/nz(P(B5).derivative()(t))for t in rs]
    def dd(vec):
        q=[l*a/nz(b)for l,a,b in zip(lm,vec[2:7],f[2:7])];return sum(q,Z),dot(q,rs)
    L0,R0=dd(delta);L1,R1=dd(ac);tau=R0/nz(L0);nz(L1);check0([R1-tau*L1]);pole=x*tau
    for t in c:nz(t-tau)
    gg=[v/nz(t-tau)for v,t in zip(f,c)]
    U,V=[interp(rs[:4],[vv[i]/nz(gg[i])for i in range(2,6)])for vv in(delta,ac)]
    check0([delta[i]-gg[i]*U(c[i])for i in range(8)if i!=1]+[ac[i]-gg[i]*V(c[i])for i in range(8)if i!=1]);nz(U(tau));nz(V(tau))
    # The exact generic square proof uses primitive scalar residuals, not floating tableau rank.
    ell=h12['I'];Jf=pri([Z]+pn);G=hull(rs);Jg=pri(add(G,pn,-G[0]/pn[0]));dJ=[(sum((l*pp(j,t)/v for l,t,v in zip(lm,rs,F)),Z),sum((l*t*pp(j,t)/v for l,t,v in zip(lm,rs,F)),Z))for j in (Jf,Jg)]
    for a,b in dJ:nz(a);check0([b-a*tau])
    FC=[pp(pri(ell),t)/v for t,v in zip(old,F[:4])];FL=interp(old,FC);check0([FL[2],FL[3]])
    # K=(JI-T*L)/B4; analytic proportionality to the chosen zero diagonal.
    B4=P(hull(old));K0=(P(pri(ell))-P(pn)*P([FL[0],FL[1]]))//B4;nz(K0[1]);check0([K0(k)]);nz(P(pn)(tau))
    return locals()
