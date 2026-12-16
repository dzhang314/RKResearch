#!/usr/bin/env python3
"""Exact verifier: six literal regular affine linked fresh-terminal roles."""
assert __debug__
from pathlib import Path
from runpy import run_path
from time import monotonic
from itertools import zip_longest
import sys
from sympy.polys.rings import ring
from sympy.polys.domains import GF
p=1019;F=GF(p)
R,y,T,a=ring("Y T a",F)
A,aa=ring("a",F)
def co(f,k,v=0):
    ans={}
    for m,c in f.items():
        if m[v]==k:
            mm=list(m);mm[v]=0
            ans[tuple(mm)]=c
    return R.from_dict(ans)
def cf(f,v):
    return [co(f,k,v) for k in range(f.degree(v)+1)] if f else [R.zero]
def inv(n):return pow(n%p,-1,p)
# Consume the tracked model basis, and independently validate its exact scalar
# place against the tracked sealed-field equations. No local head snapshot.
root=Path(__file__).resolve().parent
provider=run_path(str(root/"sdirk16-affine-linked-fresh-NB-all-six.py"))
head=run_path(str(root/"sdirk16-sealed-head-field-check.py"))
assert provider["p"]==p
v,w,z,H=provider["HEAD"]
assert (v,w,z,H)==(600,933,873,734)
for equation,x in zip(head["data"](p,v,w,z),(v,w,z,H)):
    head["simple"](equation,x)
det=head["scalar_moment_det"](v,w,z,H,p)
assert det==274
mom,model_basis=provider["scalar_head"]()
RT=sum(((model_basis[0][j]+T*model_basis[1][j]+T*T*model_basis[2][j])*y**j
        for j in range(5)),R.zero)
print("Legal",p,"residue, protected moments",mom,"model det",det,flush=True)
def M(f):return sum((c*mom[k]for k,c in enumerate(cf(f,0))),R.zero)
def mu(f):
    return sum((c*y**(k+1)*inv(k+1)for k,c in enumerate(cf(f,0))),R.zero)-f
def val(f,v):return sum((c*v**k for k,c in enumerate(cf(f,0))),R.zero)
b=2*a-1;Do=a**3-7*a*a+10*a-2;S=a*a-4*a+2;e=4*a**3-24*a*a+39*a-17
h=3*a-5;H0=(a-3)*(a-2)**2*(a-1)**3
third_b="--third-b" in sys.argv
side_a="--penultimate-a" in sys.argv
side_b="--penultimate-b" in sys.argv
third_a="--third-a" in sys.argv
assert set(sys.argv[1:])<={"--third-b","--penultimate-a","--penultimate-b","--third-a","--guards"}
assert not (side_a and side_b) and not (side_b and third_b) and (side_b or not third_a)
tau=b if side_b else a if side_a else R.one
i=(a if third_a else R.one) if side_b else (b if third_b else R.one if side_a else a)
beta=S if side_b else Do*S if side_a else Do
Q=(y-1)*(y-a)*(y-b); Qt=Q.exquo(y-tau)
Kn=Do*(-2+4*y-y*y)-2*h*(y-1)*(y-a)
cs=3*S*Do;k0,k1,k2=cf(Kn,0);hh=k2-3*Do
Cn=cs+3*S*k1*inv(2)+S*hh+hh+(S*k2-hh)*y
f=mu(Kn)
q0,q1,q2,q3=[M(Q*y**j)for j in range(4)]
b0=q2-T*q1;l=T*q0-q1;c=q3-T*q2
B=b0+l*y;Z=c-b0*y
Omega=b0*b0+l*c;JM=q0*q2-q1*q1
A0,A1,A2=[M((y-T)*mu(y**j*Qt))for j in range(3)]
mm=l*A1+b0*A0;vm=l*A2+c*A0;wm=b0*A2-c*A1
J=wm+tau*vm-tau*tau*mm
U=(k1+tau*k2)*wm-k0*(vm-tau*mm)+y*(k2*(wm+tau*vm)+(k0+tau*k1)*mm)
E=(Cn*U-2*H0*J*Qt).exquo(beta)
e0,e1,e2=cf(E,0)
BX=b0*e1+c*e2-l*e0;Bflat=(BX*beta).exquo(cs)
Uh=co(U,0)*B+co(U,1)*Z
P0=4*a**3-18*a*a+26*a-12;P1=-2*h*(a+1);P=P0+P1*y+h*y*y
LX=P1*B+h*(y*B+Z)
HX=(4*e*y+P0)*B-3*(e+h)*Z+(Z-(y+2)*B)*P
X=LX*Uh-Bflat*HX
Fs=(a-1)**2*S*e
Fr=S*e*(y-a)*(y-b)*val(RT,1)+2*e*(y-1)*(y-b)*val(RT,a)-Do*(y-1)*(y-a)*val(RT,b)
Ur=(Kn*Fr-2*Do*Fs*RT).exquo(Q)
Br=(Cn*Ur-2*H0*Fr).exquo((a-1)**2*S*Do);Us=3*Ur.exquo((a-1)**2)
g1=val(mu(y*Kn),i);g2=val(mu(f),i);f_i=val(f,i);Ri=val(RT,i)
I=(Br*(g1-y*f_i)-H0*P*Ri)*Bflat+(Br*g2-H0*(4*e-P)*Ri)*Uh
LR=co(Br,1)*B+co(Br,2)*(y*B+Z)
HR=co(Us,0)*B+co(Us,1)*Z+(Z-(y+2)*B)*Br
XR=LX*HR-HX*LR
if third_b:
    # Exact old algebra from the analytic addendum, not a residue-only factor.
    from sympy import QQ, Poly, symbols
    xi=symbols('a');kappa=-(xi**3-7*xi**2+10*xi-2)-2*(3*xi-5)
    v=- (xi**3-7*xi**2+10*xi-2)*kappa**2*(2*xi-1)**4-36*(xi-1)**5*(3*xi-5)*(xi-3)*(xi-2)**2
    assert Poly(v,xi,domain=QQ).rem(Poly(4*xi**3-24*xi**2+39*xi-17,xi,domain=QQ)).is_zero
    XR=XR.exquo(e); I=I.exquo(e)
# Exact e2^(degree-1) times the affine remainder, without inverting e2.
def rem_pair(f,deg):
    A0,A1=co(f,deg-1),co(f,deg);pw=R.one
    for k in range(deg-2,-1,-1):
        pw*=e2
        A0,A1=-e0*A1+pw*co(f,k),e2*A0-e1*A1
    return A0,A1
def norm(r,deg):
    x,y=r
    return (e2*x*x-e1*x*y+e0*y*y).exquo(e2**(deg-1))
def wedge(rr,ss,deg1,deg2):
    x,y=rr;u,v=ss
    return (x*v-y*u).exquo(e2**(min(deg1,deg2)-1))
def degs(p):return (p.degree(y),p.degree(T),p.degree(a))
rx=rem_pair(X,4);ri=rem_pair(I,3);rr=rem_pair(XR,4)
olddiv=H0*e**2 if side_b else H0
Nx=norm(rx,4).exquo(olddiv);Ni=norm(ri,3).exquo(olddiv)
Cxi=wedge(rx,ri,4,3).exquo(olddiv);Cxr=wedge(rx,rr,4,4).exquo(olddiv)
m=10 if side_b else 7 if side_a else 9
iold=19 if third_b else 18 if i==R.one else 22
odeg=12 if side_b else 6
crossold=10 if third_b else 13
rows=(E,X,I,XR)
assert tuple(map(degs,rows))==((2,2,m),(4,4,14),(3,5,iold),(4,4,crossold))
inner=(Nx,Ni,Cxi,Cxr)
assert tuple(map(degs,inner))==(
    (0,16,4*m+28-odeg),(0,16,3*m+2*iold-odeg),
    (0,15,3*m+14+iold-odeg),(0,14,3*m+14+crossold-odeg))
print("Direct rows E, X, third, early cross:",list(map(degs,rows)),flush=True)
print("Deflated Nx, Ni, coupled XI and XXR:",list(map(degs,inner)),flush=True)

# Deterministic scalar resultant interpolation over F_p[i], i^2=-1.
# For degree bound L<2p, R=R0+(a^p-a)R1; evaluate R0 on F_p,
# and R1 on i+F_p where a^p-a=-2i. No affine root grid is scanned.
import numpy as np
from functools import lru_cache
assert p%4==3
from sympy import isprime
assert isprime(p)
def add2(x,y):
    a,b=divmod(x,p);c,d=divmod(y,p)
    return (b+d)%p+p*((a+c)%p)
def sub2(x,y):
    a,b=divmod(x,p);c,d=divmod(y,p)
    return (b-d)%p+p*((a-c)%p)
def mul2(x,y):
    a,b=divmod(x,p);c,d=divmod(y,p)
    return (b*d-a*c)%p+p*((a*d+b*c)%p)
@lru_cache(None)
def inv2(x):
    a,b=divmod(x,p)
    k=inv(a*a+b*b)
    return (b*k)%p+p*((-a*k)%p)
def power2(x,k):
    r=1
    while k:
        if k&1:r=mul2(r,x)
        x=mul2(x,x);k>>=1
    return r
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def finite_res(A,B):
    scale=1
    while True:
        n,m=len(A)-1,len(B)-1
        if m<0 or n<0:return 0
        if not m:return mul2(scale,power2(B[0],n))
        if not n:return mul2(scale,power2(A[0],m))
        if n<m:
            if n*m%2:scale=sub2(0,scale)
            A,B=B,A
            continue
        b=B[-1];ib=inv2(b);r=A[:]
        for j in range(n-m,-1,-1):
            v=mul2(r.pop(),ib)
            if v:
                for k in range(m):r[k+j]=sub2(r[k+j],mul2(v,B[k]))
        trim(r)
        if not r:return 0
        if n*m%2:scale=sub2(0,scale)
        scale=mul2(scale,power2(b,n-len(r)+1))
        A,B=B,r
def padded_res(A,B):
    n,m=len(A)-1,len(B)-1
    A=trim(A);B=trim(B)
    n0,m0=len(A)-1,len(B)-1
    if n0<0 or m0<0:return 0
    if n0<n and m0<m:return 0
    sc=1
    if n0<n:
        sc=power2(B[-1],n-n0)
        if m*(n-n0)%2:sc=sub2(0,sc)
    if m0<m:
        sc=power2(A[-1],m-m0)
    return mul2(sc,finite_res(A,B))

def coefficient_rows(f):
    coefs=np.zeros((f.degree(T)+1,f.degree(a)+1),dtype=np.int64)
    for (j,k,l),c in f.items():
        assert j==0
        coefs[k,l]=int(c)%p
    return coefs
def eval_mat(rows,xs,imag):
    xs=np.array(xs,dtype=np.int64)[None,:]
    re=np.zeros((len(rows),xs.size),dtype=np.int64);im=re.copy()
    for c in rows.T[::-1]:
        re,im=(xs*re-im*imag+c[:,None])%p,(xs*im+re*imag)%p
    return re+p*im
def interp_consecutive(vals):
    n=len(vals)
    di=np.array([[x%p,x//p]for x in vals],dtype=np.int64)
    out=np.zeros((n,2),dtype=np.int64)
    bas=np.zeros(n,dtype=np.int64);bas[0]=1
    for k in range(n):
        out[:k+1]=(out[:k+1]+bas[:k+1,None]*di[0][None,:])%p
        if k+1<n:
            di=(di[1:]-di[:-1])%p
            old=bas[:k+1].copy()
            bas[1:k+2]=old*inv(k+1)%p
            bas[0]=0
            bas[:k+1]=(bas[:k+1]-k*old*inv(k+1))%p
    return out
def shift_back_i(q):
    n=len(q)
    v=np.array([q[-1]],dtype=np.int64)
    for c in q[-2::-1]:
        u=np.zeros((len(v)+1,2),dtype=np.int64)
        u[1:]=v
        u[:-1,0]=(u[:-1,0]+v[:,1])%p
        u[:-1,1]=(u[:-1,1]-v[:,0])%p
        u[0]=(u[0]+c)%p
        v=u
    return v
def scalar_values(am,bm,xs,imag):
    va=eval_mat(am,xs,imag).T.tolist()
    vb=eval_mat(bm,xs,imag).T.tolist()
    return [padded_res(a,b)for a,b in zip(va,vb)]
def outer(F0,G0,cap,label):
    t=monotonic();am=coefficient_rows(F0);bm=coefficient_rows(G0)
    assert p<=cap<2*p
    # Three real evaluations check the Euclidean sign and padding directly.
    T0,t0=ring("T",F)
    for v in (0,1,71):
        aa0=eval_mat(am,[v],0)[:,0].tolist()
        bb0=eval_mat(bm,[v],0)[:,0].tolist()
        n=len(aa0)-1;m=len(bb0)-1
        mat=[[0]*i+w[::-1]+[0]*(k-i-1)for w,k in ((aa0,m),(bb0,n))for i in range(k)]
        from sympy.polys.matrices import DomainMatrix
        syl=DomainMatrix.from_list(mat,F).det()
        assert int(syl)%p==padded_res(aa0,bb0)
    v0=scalar_values(am,bm,range(p),0)
    R0=interp_consecutive(v0)
    n=cap-p+1
    vals=scalar_values(am,bm,range(n),1)
    seen=eval_mat(np.array([R0[:,0]]),range(n),1)[0].tolist()
    assert np.all(R0[:,1]==0)
    q=[mul2(sub2(v,w),inv2((p-2)*p))for v,w in zip(vals,seen)]
    R1=shift_back_i(interp_consecutive(q))
    assert np.all(R1[:,1]==0)
    ans=np.zeros(cap+1,dtype=np.int64)
    ans[:p]=R0[:,0]
    ans[p:p+n]+=R1[:,0]
    ans[1:1+n]-=R1[:,0]
    ans%=p
    assert np.any(ans)
    for im in (2,3):
        ss=scalar_values(am,bm,[5,375,1000],im)
        assert ss==eval_mat(np.array([ans]),[5,375,1000],im)[0].tolist()
    res=A.from_dict({(j,):int(v)for j,v in enumerate(ans) if v})
    print(label,"old degree",res.degree(),"LC",int(res.LC)%p,"seconds",round(monotonic()-t,3),flush=True)
    return res

from dataclasses import dataclass
def pad(f,v,n):
    return [co(f,k,v) for k in range(n+1)]
@dataclass
class Basic:
    zero=A.zero
    one=A.one
    m: object
    def add(self,x,y): return x+y
    def sub(self,x,y): return x-y
    def mul(self,x,y): return (x*y).rem(self.m)
    def red(self,z): return z.rem(self.m)
    def inv(self,x):
        s,t,g=x.gcdex(self.m)
        assert g==A.one
        return s

def pttrim(x):
    while x and not x[-1]:x.pop()
    return x
def ptqr(k,x,y):
    assert y
    x=x[:];m=len(y)-1;q=[k.zero]*max(0,len(x)-m)
    iy=k.inv(y[-1])
    while len(x)>m:
        z=k.mul(x[-1],iy);l=len(x)-1-m;q[l]=z;x.pop()
        for j in range(m):x[l+j]=k.sub(x[l+j],k.mul(z,y[j]))
        pttrim(x)
    return q,x
def ptnormal(k,x):
    if not x:return x
    ix=k.inv(x[-1]);return [k.mul(a,ix)for a in x]
def ptgcd(k,x,y):
    while y:x,y=y,ptqr(k,x,y)[1]
    return ptnormal(k,x)
def ptder(k,x):
    return pttrim([k.mul(k.red(j*A.one),u)for j,u in enumerate(x) if j>0])
def afibre(k,f,m):
    return pttrim([k.red(a_only(v)) for v in pad(f,1,m)])
def a_only(f):
    return A.from_dict({(k,):v for (i,j,k),v in f.items() if not i and not j})

### Diagnose exact named reductions without the large outer run.
RTa,tA,aA=ring("T a",F)
def rrta(f):
    return RTa.from_dict({(j,k):v for (i,j,k),v in f.items()if not i})
def oldres(f,g):
    X=rrta(f).resultant(rrta(g))
    return A.from_dict(dict(X.items()))
FC=(q1*q3-q2*q2)*A0+(q1*q2-q0*q3)*A1+JM*A2
Kb=oldres(FC,mm).exquo(a_only(JM))
Lt=oldres(val(B,tau),c-tau*b0)
Ko=oldres(Omega,J).exquo(Lt)



Ff=sum((coef*(-b0)**j*l**(3-j) for j,coef in enumerate(cf(f,0))),R.zero)
Kf=oldres(Omega,Ff).exquo(a_only(JM)**3)
Jm=a_only(JM); scale_old=a_only(H0*Do*S*e*h)
Eold=a_only(e); factors=(Jm,Kb,Lt,Ko,Kf,Eold)
assert tuple(w.degree() for w in factors)==((4,9,6,12,18,3) if side_a or side_b else (4,12,4,12,18,3))
assert tuple(w.degree(T) for w in (FC,mm,val(B,tau),c-tau*b0,Omega,J,Ff))==(1,2,1,1,2,2,3)
assert all(fa.gcd(fa.diff(aa)).degree()==0 for fa in factors)
for a0,fa in enumerate(factors):
    for fb in factors[a0+1:]:
        assert fa.gcd(fb).degree()==0
assert Jm.gcd(a_only(q0)).degree()==0
assert all(gcd.gcd(scale_old).degree()==0 for gcd in (Kb,Ko,Kf))
assert Eold.gcd(a_only(H0*Do*S*h)).degree()==0
assert Lt.gcd(a_only(co(val(B,tau),1,1))).degree()==0
def Yres(F1,F2):
    return R.from_dict({(0,*v):k for v,k in F1.resultant(F2).items()})
def ap(k,padn,g): return afibre(k,g,padn)
def af(v,k): return afibre(k,v,v.degree(T))
def no_projective_common(K,forms):
    g=[]
    for f0,padn in forms:
        g=ptgcd(K,g,ap(K,padn,f0))
    at_inf=all(not K.red(a_only(co(f1,d1,1))) for f1,d1 in forms)
    return g==[K.one] and not at_inf
gchecks=[]
for old,forms,auxs in (
   (Kb,((FC,1),(mm,2)),()),
   (Ko,((Omega,2),(J,2)),(e2,l*co(Cn,0)-b0*co(Cn,1))),
   (Kf,((Omega,2),(Ff,3)),(e2,l*e1-2*b0*e2))):
    check=0
    for g,_ in old.factor_list()[1]:
        K=Basic(g);joint=[]
        for w,n in forms:
            joint=ptgcd(K,joint,ap(K,n,w))
        inf=all(not K.red(a_only(co(f1,d1,1))) for f1,d1 in forms)
        assert len(joint)-1+inf==1
        assert not inf or old==Kb # matching projective pads are used
        for w in auxs:assert no_projective_common(K,(*forms,(w,w.degree(T))))
        if old==Kb:assert K.red(a_only(co(FC,1,1))) or K.red(a_only(co(FC,0,1)))
        check+=g.degree()
    gchecks.append(check)
expected=(Kb.monic()**24)*(Ko.monic()**6)*(Kf.monic()**2)
if side_b:
    j0,j1,j2=pad(J,1,2)
    assert Eold.gcd(a_only(j2*(j1*j1-4*j0*j2))).degree()==0
    print("ghost guards: K_base, K_Omega, K_f",gchecks,
          "with two simple J_b centres at each e-root",flush=True)
    expected*=Eold.monic()**24
else:
    assert Eold.gcd(a_only(val(Kn,tau))).degree()==0
    center_e=Yres(P,E)
    Elo=a_only(co(center_e,4,1))
    assert center_e.degree(T)==4 and Eold.gcd(Elo).degree()==0
    assert Eold.gcd(a_only(Yres(P,Cn))).degree()==0
    num_zy=Z-y*B
    test_e=(Yres(P,B),Yres(P,num_zy))
    echecks=0
    for g,_ in Eold.factor_list()[1]:
        K=Basic(g);res=af(center_e,K);assert len(res)==5
        assert ptgcd(K,res,ptder(K,res))==[K.one]
        for Aux in test_e:
            assert ptgcd(K,res,af(Aux,K))==[K.one]
        echecks+=g.degree()
    print("ghost guards: K_base, K_Omega, K_f",gchecks,"with four e-ghost centres over each of",echecks,flush=True)

    if not third_b: expected*=Eold.monic()**4
assert expected.degree()==(396 if side_b else 396-72*side_a+12*(not third_b))

if "--guards" not in sys.argv:
    if side_b and third_a:
        bound=(1504,1704,1888)
        limits=((1492,570),(1694,791),(1888,747))
    elif side_b:
        bound=(1504,1640,1760)
        limits=((1492,570),(1630,635),(1760,29))
    elif side_a and third_b:
        bound=(1324,1518,1648)
        limits=((1312,333),(1508,454),(1648,893))
    elif side_a:
        bound=(1372,1502,1616)
        limits=((1360,403),(1492,676),(1616,372))
    elif third_b:
        bound=(1532,1734,1872)
        limits=((1520,413),(1724,686),(1872,345))
    else:
        bound=(1580,1782,1968)
        limits=((1568,662),(1772,625),(1968,1))
    r1=outer(Nx,Cxr,bound[0],"X vs coupled XXR")
    r2=outer(Nx,Cxi,bound[1],"X vs coupled XI")
    r3=outer(Nx,Ni,bound[2],"X vs separate I")
    assert tuple((v.degree(),int(v.LC)%p)for v in (r1,r2,r3))==limits
    deflate=[r.exquo(expected)for r in (r1,r2,r3)]
    assert all(q0 for q0 in deflate)
    assert deflate[0].gcd(deflate[1]).gcd(deflate[2])==A.one
    print("exact common old residue divisor:",expected.degree(),
          "with coprime remaining triple",tuple(z.degree()for z in deflate),flush=True)
