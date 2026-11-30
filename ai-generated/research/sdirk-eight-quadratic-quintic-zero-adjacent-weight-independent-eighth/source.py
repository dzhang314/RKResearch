"""Direct fifth and five true ordinary pegs; no terminal derivative."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed'))
from zero_local import model,uni,read,extend,mod,L4,L5,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,factors
from collections import Counter
def cast(P,f,ip):return P([ip(v) for v in f.coeffs()])
def gate(K,P,G,A,B,m,ha,hb,s,hs,Qs,S4):
 Y=P.gen();delta=G*(B-A);D=Qs(G*Y);h=delta*S4(G*Y);m0=s-1-2*hs;m1=s*s/2-s-2*hs;a=(B*m0-m1)/(B-A);b=m0-a;assert a*A*A+b*B*B==s**3/3-s*s-4*hs/3
 site=(A,B,s)
 def vec(x,hi,av,cv):return (hi,x*hi,hi+av,x**3-x**4/4+2*hi+cv)
 rows=[vec(A,ha,K(0),K(0)),vec(B,hb,m*ha,m*A**3),vec(s,hs,a*ha+b*hb,a*A**3+b*B**3)]
 E=(Y-A)*(Y-B)*(Y-s);I=P(0)
 for i,j,k,v in ((A,B,s,ha),(B,s,A,hb),(s,A,B,hs)):I+=v*(Y-j)*(Y-k)/((i-j)*(i-k))
 m0=(Y-1)*D-2*h;m1=(Y*Y/2-Y)*D-2*h;m2=(Y**3/3-Y*Y)*D-4*h/3
 def read(q):return q[0]*m0+q[1]*m1+q[2]*m2
 row=(h,Y*h,h+read(I),(Y**3-Y**4/4)*D+2*h+read(Y**3-E));f=P.zero()
 for j in itertools.permutations(range(4)):
  f+=(-1)**sum(j[u]>j[v] for u in range(4) for v in range(u+1,4))*rows[0][j[0]]*rows[1][j[1]]*rows[2][j[2]]*row[j[3]]
 b,rr=divmod(f,E);assert rr.is_zero();return b
def allbase(fr,p,vt,vu,visit,verify=None):
 from flint import nmod_poly
 phi=nmod_poly([2,-1,-4,1],p);assert phi(vu)==0 and phi.derivative()(vu)!=0 and (2*vt**2-1)%p==0 and (4*vt)%p!=0
 gam,H,Qh,site=model(fr);n=uni(gam,p,vt,vu);assert gam.degrees()[2]==n.degree()==9 and n.gcd(n.derivative()).degree()==0 and H.degrees()[4]==2
 counts=Counter();records=[]
 for f,e in factors(n):
  assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(K);G=K(-int(f[0])) if f.degree()==1 else K.gen();get=lambda q:read(q,K,P,K(vt),K(vu),G,K(0),4)
  A0,B0,m0,ha0,hb0=[get(c)[0] for c in site[:5]];QS=get(Qh);HF=get(H);assert HF.degree()==2 and HF.gcd(HF.derivative()).degree()==0;u0=G**2*(B0-A0)*ha0*hb0*QS[1]*HF[2];assert not u0.is_zero()
  absprod=1;dcount=0
  for g,ge in factors(HF):
   assert ge==1;U,T,ip,s=extend(K,P,g);G0,A,B,m,ha,hb=map(ip,(G,A0,B0,m0,ha0,hb0));L=T([mod(z,p) for z in L4]);Lx=T([mod(z,p) for z in L5]);Q=cast(T,QS,ip);hs=cast(T,get(site[-1]),ip)(s);x=1-G0;c=x-G0*vu;d=x-2*G0*vu;a,b=G0*A,G0*B;pegs=[a,b,c,x];q=G0*s;u1=ip(u0)
   for j,k in itertools.combinations(pegs+[q],2):u1*=j-k
   for j in pegs+[q]:u1*=Q(j)*L(j)
   assert not u1.is_zero() and G0*(B-A)*L(q)==Q(q)*hs
   Y=T.gen();ww=Q**2*Lx;E=T.one()
   for k in pegs:E*=Y-k
   IQ=[]
   for base in (Y*ww,-ww):
    R=T.zero()
    for i in pegs:
     pad=E//(Y-i);R+=(-base(i)/(pad(i)*L(i)))*pad
    Z=base+L*R;Z-=Z(q)/(L(q)*E(q))*L*E
    z,r=divmod(Z,E*(Y-q));assert r.is_zero();IQ.append(z(G0*Y))
   f5=gate(U,T,G0,A,B,m,ha,hb,s,hs,Q,L)
   assert f5.degree()==2 and f5.gcd(f5.derivative()).degree()==0
   if verify:verify(U,T,G0,A,B,m,ha,hb,s,hs,Q,L,Lx,pegs,q,f5,IQ,p)
   u1*=f5[2];counts['fourth ordinate']+=f.degree()*g.degree()
   for j,e0 in factors(f5):
    assert e0==1;V,Z,jp,y=extend(U,T,j);C0,C1=[cast(Z,a1,jp) for a1 in IQ];d0,d1=C0(y),C1(y);wt=f.degree()*g.degree()*j.degree();u2=jp(u1)*d1;assert not u2.is_zero()
    for a1 in (A,B,s,x/G0,c/G0,d/G0):u2*=y-jp(a1)
    assert not u2.is_zero()
    rho=-d0/d1;M=C0+rho*C1;mm,r=divmod(M,Z.gen()-y);assert r.is_zero() and mm.degree()==2 and mm.gcd(mm.derivative()).degree()==0
    vals=[jp(z) for z in (G0,A,B,m,ha,hb,s,hs,x,c,d)];counts['fifth ordinate']+=wt
    unit,degree=visit(V,Z,fr,p,vt,vu,wt,vals,cast(Z,Q,jp),cast(Z,L,jp),y,rho,mm,u2*mm[2]);absprod=absprod*unit%p;dcount+=degree
  assert dcount==8*f.degree() and absprod%p;counts['ordered profiles']+=dcount;records.append((f,absprod))
 assert counts=={'fourth ordinate':18,'fifth ordinate':36,'ordered profiles':72};print('full grade-preserved gamma/fourth/fifth/ordered candidates; every square system and genuine mixed augmented determinant a unit',fr,p,vt,vu,counts,flush=True)
 return n/n.leading_coefficient(),records
