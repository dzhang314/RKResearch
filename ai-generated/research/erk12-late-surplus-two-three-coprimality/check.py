#!/usr/bin/env python3
"""Uniform coprimality on the late-surplus (2,3) chart, including both possible new-pole chronologies."""
from pathlib import Path
from math import factorial
import importlib.util
import flint

def sibling(name):
    pa=Path(__file__).resolve().parent.parent/name/'check.py'
    spec=importlib.util.spec_from_file_location('source_'+name.replace('-','_'),pa)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def D5(X):return 132*X**5-330*X**4+300*X**3-120*X*X+20*X-1


def D4(X):return 66*X**4-132*X**3+84*X**2-18*X+1
def calc(typ,Sn,p,h,data,dn):
 C=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(p)([int(v) for v in h.coeffs()]),fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(C);X=R.gen();t=C.gen();one=C.one();zero=C.zero()
 def spec(A,i,vs):
  ma=[max(k[j] for k in A) for j in range(4)];dv={j:[one] for j in vs}
  for j in vs:
   for l in range(ma[j]):dv[j].append(dv[j][-1]*vs[j])
  dd=[zero]*(ma[i]+1)
  for k,v in A.items():
   s=C(int(v)%p)
   for j in vs:
    if k[j]:s*=dv[j][k[j]]
   dd[k[i]]+=s
  return R(dd)
 s=spec(Sn,0,{2:t});g=s.gcd(spec(dn,0,{2:t}))
 if s.degree()!=(3 if typ=='mid' else 12):return None,'z leader'
 if g.degree()==0:return 'no z',''
 if g.degree()!=1:return None,'multiple z'
 z=-g[0]/g[1];Pz=3*z*z-15*z+20
 if t*z*(z-1)*(z-2)*Pz==0:return None,'z collision'
 l0=D5(2*t);lam=(8*D5(z*t)/(z*z*Pz)-l0)/(z-2)
 if lam==0:return None,'lambda'
 e=2-l0/lam;xi=t*e
 if (2*xi-1 if typ=='mid' else D4(xi))!=0:return 'marker mismatch',''
 if xi*(xi-1)*(e-2)*(e-z)==0:return None,'anchor'
 fr=spec(data['fr'],1,{0:z,2:t});R3=spec(data['R3'],1,{0:z,2:t});MM=spec(data['M'],1,{0:z})
 if max(fr.degree()-4,R3.degree()-18,MM.degree()-85)<0:return None,'r leader'
 n=fr.gcd(R3).gcd(MM)
 if n.degree()==0:return 'no r',[fr.degree(),R3.degree(),MM.degree()]
 if n.degree()!=1:return None,'multiple r'
 r=-n[0]/n[1];a=spec(data['A'],3,{0:z,1:r,2:t});q=spec(data['Zq'],3,{0:z,1:r,2:t})
 if a.degree()<2 and q.degree()<3:return None,'x leader'
 n=a.gcd(q)
 if n.degree()==0:return 'no x',''
 if n.degree()!=1:return None,'multiple x'
 x=-n[0]/n[1]
 if r*(r-1)*(r-2)*(r-z)*x*(x-1)*(x-2)*(x-z)*(x-r)==0:return None,'rx collision'
 K=X*(X-2)*(X-z);Er=(X-1)*K;E=(X-r)*Er
 J=lambda q:R([zero]+[v*pow(i+1,-1,p) for i,v in enumerate(q.coeffs())])
 Br=J(Er);S5=-(X*(z-2)**2+z*z-7*z+12)*Pz.inverse();D=S5+(3+z+r)*C(5).inverse();Bs=J(X*Er)+(5*S5+3+z)*Br
 if D(r)*D(x)*E(x)==0:return None,'fit'
 W,rem=divmod(-2*X*D5(t*X),(X-e)*(3*lam));assert not rem
 wr=-J(E)(r)/D(r);wx=-J(E)(x)/D(x)
 mr,mx=wr-5*Br(r),wx-5*Br(x)
 if mr==0:return None,'mr'
 cs=K(r)**2/(2*mr);V=r+r*(r-1)*(2*z+1-3*r-5*cs)
 tau=V*(r-2)*(r-z)/mr;Ps=-K*K.derivative()-5*cs*Er
 delta=(Ps(x)-tau*(mx-5*E(x)))/E(x);psi=cs-(X-r)*tau-delta*D
 fh=K*K*C(2).inverse()+delta*Bs
 Z=psi*(W-5*Br)-fh
 F=X*D5(X);Pstar,rem=divmod(F,X-xi);assert not rem
 fp=F.derivative()(xi)
 if fp==0:return None,'multiple node'
 mb=lambda f,j:sum((v*(factorial(j)*factorial(i)*pow(factorial(i+j+1),-1,p)%p) for i,v in enumerate(f.coeffs())),zero)
 ome=mb(Pstar,2)/(1-xi)**2
 def det(a,b):
  a=[s*C(h).inverse() for s,h in zip(a,[1,3,8,20])];b=[s*C(h).inverse() for s,h in zip(b,[1,3,8,20])]
  ij=lambda i,j:a[i]*b[j]-a[j]*b[i]
  A,B,H=ij(2,3),-ij(1,3),ij(1,2);E,F,G=ij(1,2)+ij(0,3),-ij(0,2),ij(0,1)
  return A*(E*G-F*F)-B*(B*G-F*H)+H*(B*F-E*H)
 # Old root at r or x; the nonzero alternative is not discarded if residue clocks collide.
 old=[]
 for att,other,w in [(r,x,wr),(x,r,wx)]:
  if e!=att:continue
  kap=-3*lam*w/2-fp
  yy,rem=divmod(Z,X*(X-2)*(X-z)*(X-other))
  if rem:return None,'oldrem'
  if yy.degree()!=2:return None,'oldYLeader'
  B=X*(X-2*t)*(X-z*t)*(X-other*t)
  sm=[R([kap*mb(X*B,j)+ome*B(xi)*xi*(1-xi)**j,-t*(kap*mb(B,j)+ome*B(xi)*(1-xi)**j)]) for j in range(2,7)]
  dd=det(sm[:4],sm[1:])
  if yy.gcd(dd).degree()!=0:return None,'oldchow'
  old.append('r' if att==r else 'x')
 # If the actual pole is neither old reading, division of D5(tY) by Y-e is polynomial
 # BEFORE evaluating; the true regular fits must still agree after reduction at a colliding residue.
 if W(r)!=wr or W(x)!=wx:
  return 'old only '+','.join(old),'true-fit mismatch for new pole'
 yy,rem=divmod(Z,X*(X-2)*(X-z)*(X-r)*(X-x))
 if rem:return None,'newrem'
 B=X*(X-2*t)*(X-z*t)*(X-r*t)*(X-x*t)
 # Stage 11 is the shared new label. Multiply the actual head correction by psi(e).
 kapn=-3*lam*(5*Br(e)*psi(e)+fh(e))/2-psi(e)*fp
 sm=[kapn*mb(B,j)+psi(e)*ome*B(xi)*(1-xi)**j for j in range(2,7)]
 if det(sm[:4],sm[1:])==0:return None,'new11'
 # Stage 12 is the shared new label. All six early nonshared roots, including clock ty, are now known.
 if yy.degree()!=1:return None,'linleader'
 y=-yy[0]/yy[1];B6=B*(X-t*y)
 dd=det([mb(Pstar,j) for j in range(2,6)],[mb(B6,j) for j in range(2,6)])
 if dd==0:return None,'new12'
 return 'new11/12 and '+','.join(old),[str(n) if h.degree()<2 else '*' for n in [t,z,r,x,e,y,det(sm[:4],sm[1:]),dd]]

def exact_norm(A,B):
    # Exact fixed-degree Sylvester determinant in z, interpolated as an integer polynomial in t.
    # The degree bound is symbolic, so no numerical inference is made from agreeing samples.
    def rows(d):
        nz=max(k[0] for k in d);nt=max(k[2] for k in d)
        return [flint.fmpz_poly([d.get((j,0,i,0),0) for i in range(nt+1)]) for j in range(nz+1)]
    aa=rows(A.to_dict());bb=rows(B.to_dict());X=flint.fmpz_poly([0,1]);ad=len(aa)-1;bd=len(bb)-1
    bound=ad*max(q.degree() for q in bb)+bd*max(q.degree() for q in aa)
    assert bound==2316
    def value(j):
        a=flint.fmpz_poly([q(j) for q in aa]);b=flint.fmpz_poly([q(j) for q in bb])
        if a.degree()<ad and b.degree()<bd:return flint.fmpz(0)
        if a.degree()<ad:return (-1)**((ad-a.degree())*bd)*b.leading_coefficient()**(ad-a.degree())*a.resultant(b)
        return a.leading_coefficient()**(bd-b.degree())*a.resultant(b)
    v=[value(j) for j in range(bound+1)];cs=[];fac=1
    for k in range(bound+1):
        if k:fac*=k
        assert not v[0]%fac;cs.append(v[0]//fac)
        v=[b-a for a,b in zip(v,v[1:])]
    f=flint.fmpz_poly()
    for k in reversed(range(bound+1)):f=f*(X-k)+cs[k]
    assert f(bound+1)==value(bound+1) and f.degree()==1740
    return f
CASES={
 'mid':{16:(107,[24,1],'no r'),36:(109,[50,100,1],'no r'),84:(109,[92,1],'no r'),
        113:(109,[63,81,1],'old only x'),121:(109,[76,10,1],'old only r'),183:(109,[47,59,108,85,1],'new11/12 and ')},
 'quart':{64:(109,[104,1],'no r'),144:(109,[81,1],'no r'),336:(109,[7,1],'no r'),
          452:(109,[82,1],'old only x'),484:(109,[44,1],'old only r'),732:(109,[85,1],'new11/12 and ')}}
def main():
    data=sibling('erk12-late-surplus-two-three-z3-row-rank').original_polynomials()
    sibling('erk12-late-surplus-two-three-unmarked-shared-complete').symbolic()
    C=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,e,t,_=C.gens()
    raw=C.from_dict(data['fr']).resultant(C.from_dict(data['R3']),'r');raw=raw//raw.content()
    N=raw//(z**29*(z-2)**17);assert raw==N*z**29*(z-2)**17
    facts=N.factor()[1];ts=flint.fmpz_poly([0,1])
    d5=[-1,20,-120,300,-330,132];Ys=lambda Y:sum(d5[i]*sum(Y**j*e**(i-1-j) for j in range(i)) for i in range(1,6))
    sr=z*z*(3*z*z-15*z+20)*Ys(2*t)-8*Ys(z*t);S=sr//(z-2);assert sr==S*(z-2)
    for typ,places in CASES.items():
        H=2*e-1 if typ=='mid' else D4(e);Sn=S.resultant(H,'r');Sn=Sn//Sn.content()
        assert Sn.degrees()==((3,0,4,0) if typ=='mid' else (12,0,16,0))
        seen=[]
        for q,mul in sorted(facts,key=lambda l:l[0].degrees()[0]):
            nz,_,nt,_=q.degrees()
            if not nt:
                assert q in [z-3,3*z-5,9*z*z-46*z+60];continue
            if typ=='quart' and nz==81:un=exact_norm(Sn,q)
            else:
                r=Sn.resultant(q,'z');dd=r.to_dict()
                un=flint.fmpz_poly([dd.get((0,0,j,0),0) for j in range(r.degrees()[2]+1)])
            unit=un.content();pr=un//unit
            if pr.leading_coefficient()<0:pr=-pr;unit=-unit
            cf,fact=pr.factor();assert cf==1
            rebuilt=flint.fmpz_poly([1])
            for ff,ex in fact:rebuilt*=ff**ex
            assert un==unit*rebuilt
            witness={'mid':{3:[(1,3),(16,1)],26:[(36,1),(84,1)],81:[(1,18),(113,1),(121,1),(183,1)]},
                     'quart':{3:[(1,12),(64,1)],26:[(144,1),(336,1)],81:[(1,72),(452,1),(484,1),(732,1)]}}
            assert sorted((f.degree(),int(m)) for f,m in fact)==witness[typ][nz]
            for f,m in sorted(fact,key=lambda l:l[0].degree()):
                if f.degree()==1:assert f==ts;continue
                d=f.degree();p,h,flag=places[d];h=flint.nmod_poly(h,p)
                fr=flint.nmod_poly([int(v)%p for v in f.coeffs()],p)
                assert fr.degree()==d and h.factor()[1]==[(h,1)] and not fr%h and fr.derivative().gcd(h).degree()==0
                out=calc(typ,Sn.to_dict(),p,h,data,N.to_dict());assert out[0]==flag
                if flag=='no r':assert out[1]==([3,16,85] if nz==3 else [4,18,85])
                if flag.startswith('old only'):assert out[1]=='true-fit mismatch for new pole'
                if d==732:assert out[1]==['24','84','59','53','97','7','17','13']
                seen.append(d);print(typ,'scale degree',d,'place',p,'residue degree',h.degree(),':',('both new stage orders' if flag.startswith('new11') else flag))
        assert set(seen)==set(places)
    print('the calibrated affine marker is coprime to F on the entire stated real late-surplus (2,3) chart')
if __name__=='__main__':main()
