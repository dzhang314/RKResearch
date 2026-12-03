"""Scout exact simple integral place for the four noncentral truthful contacts."""
from itertools import permutations
from hashlib import sha256
from sympy import fraction, symbols, expand, Rational as Q, Poly, rem
from math import isqrt
from pathlib import Path
from os import environ
import json
from projection import *

z,s=symbols("z s")
g0=-Q(3,2)*z*z*(z-2)*sum(c*z**j for j,c in enumerate(
    [-600*s+8400,-3300*s-21850,10475*s+22470,-11160*s-11430,5715*s+2880,-1440*s-288,144*s]))
f=12*z**2-45*z+40; d=15*(z-2)**2
g1=-3*z*(z-2)*f*sum(c*z**j for j,c in enumerate([200,-105*s-305,155*s+150,-75*s-24,12*s]))
g2=-f*f*sum(c*z**j for j,c in enumerate([-60,30*s+55,-27*s-12,6*s]))
a0=3*z*z-15*z+20
a2=z*f-2*d
for i,g in enumerate((g0,g1,g2)):
    lhs=16*z*z*d**(2-i)*f**(i+1)*(f-d)*(f-s*d)
    rhs=z**(2-i)*f**3*(3*z*z*f*f-15*z*f*d+20*d*d)*2**(i+1)*(2-z)*(2-s*z)
    assert expand(lhs-rhs-16*a0*f*a2*g)==0
    assert Poly(g,z).degree()==9-i
assert Poly(a0,z).discriminant()==-15
repo=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
old=(repo/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
assert sha256(old).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
old=json.loads(old)["A"]
for i,j,w0 in ((5,0,z-2),(7,0,f),(7,3,a2)):
    n0,d0=[sum(Q(c)*z**k for k,c in enumerate(v0)) for v0 in old[i][j]]
    assert rem(d0,w0,z)==0 and Poly(n0,z).gcd(Poly(w0,z)).degree()==0
print("original degree-nine, -eight, -seven contact numerators and literal opening poles rederived")

def rat(c,p):
    return int(c.p)*pow(int(c.q),-1,p)%p
def coeffs(expr,p,H0):
    D=Poly(expr,A,h);out=[0]*(max(i for (i,j),v in D.terms())+1)
    for (i,j),v in D.terms():out[i]=(out[i]+rat(v,p)*pow(H0,j,p))%p
    return out
def ev(expr,p,H0,A0):
    return sum(v*pow(A0,i,p)for i,v in enumerate(coeffs(expr,p,H0)))%p
def sr(M,p,aug=0):
    M=[list(row)for row in M]
    mr,mc=len(M),len(M[0])-aug
    i=0; piv=[]
    for j in range(mc):
        k=next((r for r in range(i,mr) if M[r][j]%p),None)
        if k is None:continue
        M[i],M[k]=M[k],M[i]
        v=pow(M[i][j],-1,p);M[i]=[v*x%p for x in M[i]]
        for k in range(mr):
            if k!=i:
                v=M[k][j];M[k]=[(a-v*b)%p for a,b in zip(M[k],M[i],strict=True)]
        piv.append(j);i+=1
        if i==mr:break
    return M,piv

def check(p,only=None):
    ff=fmpz_mod_poly_ctx(p);Y=ff.gen();T1=1-Y;W=Y*T1
    fH=ff([int(c)for c in Poly(H,h).all_coeffs()[::-1]])
    for ht,mu in fH.roots():
        ht=int(ht);h0=(1-ht)%p
        if mu!=1 or ht in (0,1) or (only is not None and ht!=only[0]):continue
        fP=ff(coeffs(P,p,ht))
        if fP.degree()!=6 or fP.gcd(fP.derivative()).degree():continue
        for a,mu in fP.roots():
            a=int(a)
            if mu!=1 or a==0 or (only is not None and a!=only[1]):continue
            S1=ev(s1,p,ht,a)
            if not S1:continue
            b=-ev(s0,p,ht,a)*pow(S1,-1,p)%p
            if b==1:continue
            assert ev(F.subs(B,b),p,ht,a)==ev(G.subs(B,b),p,ht,a)==0
            qp=[ev(q.nth(i),p,ht,a)for i in range(5)]
            V=[qp[0]*pow(a,-1,p)%p]
            for i in range(1,4):
                V.append((qp[i]-(b+5*(1-b)*pow(i+1,-1,p))*V[-1])*pow(a,-1,p)%p)
            assert V[-1]==1
            D=[0]+[(V[i]*pow(i+2,-1,p))%p for i in range(4)]
            assert ff(D)(ht)==0
            VP=ff(V)(1-Y);DP=ff(D)(1-Y)
            assert DP != 0 and VP(h0)!=0
            assert ff(qp)==(a+b*Y)*ff(V)+5*(1-b)*ff(D)
            def Int(P0,x=1):
                return sum(int(v)*pow(j+1,-1,p)*pow(x,j+1,p) for j,v in enumerate(P0.coeffs()))%p
            w=[W*(Y-h0)*VP,W*(Y-h0)*T1*VP,W*DP,Y]
            M,piv=sr([[Int(p0*Y**j,h0 if i==3 else 1)for j in range(5)]for i,p0 in enumerate(w)],p,1)
            if len(piv)!=4:continue
            R=Y**4-ff([u[-1]for u in M])
            rr=R.roots()
            if len(rr)!=4 or any(k!=1 for _,k in rr):continue
            rr=tuple(sorted(int(x) for x,_ in rr))
            if len(set(rr+(0,1,h0)))!=7:continue
            assert Int(W*(Y-h0)*DP*R)==0 and Int(Y*R,h0)==0 and Int(W*DP*R)==0
            M0,jj=sr([[Int(W*W0*Y**i)for i in range(5)]for W0 in [VP,T1*VP,DP]],p)
            if len(jj)!=3:continue
            L=[]
            for k in range(5):
                if k not in jj:
                    L.append(ff([((-M0[jj.index(j)][k])%p if j in jj else int(j==k))for j in range(5)]))
            assert all(l(h0)==0 for l in L)
            out=[]
            for rho,u,x,y in permutations(rr):
                ir=pow(rho,-1,p);s=u*ir%p;x0=x*ir%p
                def ipow(i,c):
                    return (pow(c,i+4,p)*pow(i+4,-1,p)
                         -(1+s)*pow(c,i+3,p)*pow(i+3,-1,p)
                         +s*pow(c,i+2,p)*pow(i+2,-1,p))%p
                F0=12*Y**2-45*Y+40
                dg=[-3*pow(2,-1,p)*Y**2*(Y-2)*ff([-600*s+8400,-3300*s-21850,10475*s+22470,
                  -11160*s-11430,5715*s+2880,-1440*s-288,144*s]),
                -3*Y*(Y-2)*F0*ff([200,-105*s-305,155*s+150,-75*s-24,12*s]),
                -F0*F0*ff([-60,30*s+55,-27*s-12,6*s])]
                row=[]
                for l in L:
                    sol,jj0=sr([[ipow(i,cc) for i in range(3)]+[int(l(c))*c*ir%p]
                                for cc,c in ((1,rho),(s,u),(x0,x))],p,1)
                    assert len(jj0)==3
                    row.append(sum((v*p0[-1]for v,p0 in zip(dg,sol,strict=True)),ff.zero()))
                gg=row[0].gcd(row[1])
                out.append((tuple((rho,u,x,y)),tuple(t.degree()for t in row),gg.degree()))
            if not all(deg==(9,9) and k==0 for _,deg,k in out):continue
            return ht,a,b,h0,rr,out,jj

if __name__=="__main__":
    p=283
    assert all(p%k for k in range(2,isqrt(p)+1))
    t,a,b,h0,rr,tab,j=check(p,only=(178,216))
    assert (t,a,b,h0,rr,j)==(178,216,40,106,(69,142,178,215),[0,1,2])
    assert len(tab)==24 and all(d==(9,9) and g==0 for _,d,g in tab)
    print("simple affine place",p,"T_h,A,B,h,old,lower pivots",t,a,b,h0,rr,j)
    print(len(tab),"all degree-nine, finite no and infinite no; digest",sha256(repr(tab).encode()).hexdigest())
