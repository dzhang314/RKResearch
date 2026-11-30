"""Lower reverse degree at an actual silent eighth: pure-profile and signed-slope parents."""
from pathlib import Path
import itertools,sys
OLD=Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth'
sys.path.insert(0,str(OLD))
import importlib.util
def extmod(n,f):
 sp=importlib.util.spec_from_file_location(n,f);o=importlib.util.module_from_spec(sp);sp.loader.exec_module(o);return o
old=extmod('old_weighted_gate',OLD/'source.py')
from flint import nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq_poly
def checked_integrals():
 V=fmpq_poly([0,1])
 L=fmpq_poly(list(old.L4));P=fmpq_poly(list(old.L5));C=V**3-3*V**2/2+3*V/5-fmpq_poly([1])/20
 def W(f):return sum((f[n]*V**(n-1-j)/(j+1) for n in range(1,f.degree()+1) for j in range(n)),V*0)
 def I(f):return sum(f[n]/(n+1) for n in range(f.degree()+1))
 assert all(I(L*V**j)==0 for j in range(4)) and all(I(P*V**j)==0 for j in range(5))
 assert 44100*(L*W(P)-P*W(L))==1 and 2800*(C*W(L)-L*W(C))==1
 print('adjacent monic determinant constants 1/44100 and 1/2800; interval moments verified')
def pure(p,v,u,fr):
 g=nmod_poly([0,1],p);A=2+2*v;B=2-2*v if fr=='star' else 3+4*v;m=0 if fr=='star' else (1+6*v)*pow(2,-1,p)%p;k=1+2*u-u*u
 L=lambda x:70*x**4-140*x**3+90*x*x-20*x+1
 f=(A-1)*L(B*g)-(B-1-m)*L(A*g);h=2*L((1+u)*g)-k*L(g)
 assert f.degree()==4 and h.degree()==4
 z=int(f.resultant(h));assert z
 return f,h,z
def source(fr,p,vt,vu):
 gamma,H,Qhat,site=old.model(fr);F=old.uni(gamma,p,vt,vu);assert gamma.degrees()[2]==F.degree()==9 and F.gcd(F.derivative()).degree()==0 and H.degrees()[4]==2
 assert (2*vt*vt-1)%p==0 and 4*vt%p and (vu**3-4*vu**2-vu+2)%p==0 and (3*vu**2-8*vu-1)%p
 records=[];nf=0;ct=0
 for f,e in old.factors(F):
  assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));W=fq_default_poly_ctx(K);g=K(-int(f[0])) if f.degree()==1 else K.gen();get=lambda q:old.read(q,K,W,K(vt),K(vu),g,K(0),4)
  A,B,m,ha,hb=[get(z)[0] for z in site[:5]];q0=get(Qhat);h=get(H);assert h.degree()==2 and h.gcd(h.derivative()).degree()==0 and q0.degree()<=1
  guard=g*(B-A)*ha*hb*(-K(4)/3+2*(A+B)-2*A*B)*h[2];assert not guard.is_zero()
  normf=1;dimension=0
  for j,mul in old.factors(h):
   assert mul==1;U,V,ip,s=old.extend(K,W,j);G,a,b,m0,ha0,hb0,base=map(ip,(g,A,B,m,ha,hb,guard));Q=old.cast(V,q0,ip);hs=old.cast(V,get(site[-1]),ip)(s)
   X=V.gen();L=V([old.mod(a1,p) for a1 in old.L4]);P=V([old.mod(a1,p) for a1 in old.L5]);x=1-G;c=x-G*vu;pegs=[G*a,G*b,c,x,G*s]
   D=V.one()
   for i in pegs:D*=X-i
   for i,k in itertools.combinations(pegs,2):base*=i-k
   for i in pegs:base*=L(i)
   assert not base.is_zero() and G*(b-a)*L(G*s)==Q(G*s)*hs
   WW=Q**2*P;R=V.zero()
   for i in pegs:
    q,rr=divmod(D,X-i);assert rr.is_zero();R+=(WW(i)/(q(i)*L(i)))*q
   C,rr=divmod(L*R-WW,D);assert rr.is_zero() and C.degree()<=3
   C=C(G*X);J=old.gate(U,V,G,a,b,m0,ha0,hb0,s,hs,Q,L)
   assert J.degree()==2 and J.gcd(J.derivative()).degree()==0
   q=C%J;z=(q[0]**2-q[0]*q[1]*J[1]/J[2]+q[1]**2*J[0]/J[2])*J[2]**3
   assert not z.is_zero() and J.gcd(C).degree()==0
   unit=base*J[2]*z;assert not unit.is_zero()
   normf=normf*int(unit.norm())%p;dimension+=f.degree()*j.degree()
  assert dimension==2*f.degree() and normf;nf+=1;ct+=dimension;records.append((f,normf))
 assert ct==18
 print('true fourth/fifth slope resultant',fr,p,vt,vu,'gamma degree 9 in',nf,'fields; fourth degree',ct,'all fixed (2,3) Sylvesters units',flush=True)
 return F/F.leading_coefficient(),records
