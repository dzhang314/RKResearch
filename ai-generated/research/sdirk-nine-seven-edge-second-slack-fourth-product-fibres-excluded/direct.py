"""Independent literal original-prefix, eight-feature filtered cardinals and true fifth Gram at each residue."""
from pathlib import Path
import contextlib,io,ast,sys,json,importlib.util
from functools import reduce
from math import factorial,comb,prod
from flint import nmod_poly as P,fmpz_mod_poly_ctx,fq_default_ctx as FQ,fq_default_poly_ctx as FC
def gram(F,PC,p,q,u,z,x,w):
 from fractions import Fraction
 hvar=PC.gen();u,v,t,c,a=[F(i)for i in(u,2-u,2*q,3*q,4*q)];T=7*q+2;fn=lambda n,d=1:F(n)/F(d)
 L=lambda n:PC([sum((fn(comb(n,j)*comb(j,k)*(-1)**(n-j),factorial(j))for j in range(k,n+1)),F(0))for k in range(n+1)])
 l3,l4=L(3),L(4)
 def mu(n,pol):
  # Independently integrate in h, taking the lower endpoint -1, rather than using scalar coefficient moments.
  def primitive(f):
   Q=PC([F(0)]+[c/F(k+1)for k,c in enumerate(f.coeffs())]);return Q-Q(-1)
  for _ in range(n):pol=primitive(pol)-pol
  return primitive(pol)(T-1)/F(T)
 def solve(M,y):
  A=[list(row)+[d]for row,d in zip(M,y)];n=len(M[0])
  for j in range(n):
   k=next((k for k in range(j,len(A))if not A[k][j].is_zero()),None)
   if k is None:return None
   A[j],A[k]=A[k],A[j];iv=F(1)/A[j][j];A[j]=[v*iv for v in A[j]]
   for i in range(len(A)):
    if i!=j:
     cc=A[i][j];A[i]=[v-cc*a for v,a in zip(A[i],A[j])]
  assert all(l[-1].is_zero()for l in A[n:]);return[l[-1]for l in A[:n]]
 lam=mu(7,PC.one());H=[u,v,t,z,c,x,a];dup=[(i,j)for i in range(7)for j in range(i)if H[i]==H[j]]
 assert not dup
 U=prod((hvar-k for k in H[:4]),start=PC.one());sc=mu(4,U)/lam
 assert not sc.is_zero()
 Fc=U(c)/sc;X=PC.gen();A3=[c,x,a];prod3=solve([[h**k for h in A3]for k in range(3)],[mu(3,X**i*l3)for i in range(3)])
 r3=solve([[h**i for h in H]for i in range(6)]+[[F(int(i==4))for i in range(7)]],[mu(3,X**i)for i in range(6)]+[prod3[0]/Fc])
 assert all(not v.is_zero()for v in r3[5:])
 # Rebuild all eight original strict rows to get the two literal high features.
 h=[F(0)]+H;N=[[F(0)for _ in range(8)]for _ in range(8)];N[1][0],N[2][0]=H[:2]
 Y=lambda h:(h*h-2*h-1)/F(2)
 for i,V in[(3,F(0)),(4,F(0)),(5,Fc),(6,prod3[1]/r3[5])]:
  w0=h[i];vt,vz=(F(0),F(0))if i<5 else solve([[Y(t),Y(z)],[t*Y(t),z*Y(z)]],[V,2*w0*V/F(3)])
  if i==5:assert vz.is_zero()
  R=solve([[F(1),F(1),F(1)],[F(0),u,v],[F(0),u*u,v*v]],[w0-vt-vz,Y(w0)-vt*t-vz*z,(V+w0*Y(w0))/F(2)-vt*t*t-vz*z*z]);N[i][:3]=R
  if i>=5:N[i][3],N[i][4]=vt,vz
 r4=[F(0)]+solve([[g**j for g in H[:5]]for j in range(5)],[mu(4,X**j)for j in range(5)])+[F(0),F(0)]
 N[7]=[(r4[j]-sum((r3[i-1]*N[i][j]for i in range(1,7)),F(0)))/r3[6]for j in range(8)]
 assert all(N[7][j].is_zero()for j in (6,7))and [sum(r,F(0))for r in N]==h
 v0=[F(1)]*8
 for j in range(4):
  v0=[sum((a*b for a,b in zip(r,v0)),F(0))for r in N]
  if j==2:F3=v0[1:]
 F4=v0[1:];assert all(r3[i]*F3[i]==g for i,g in zip((4,5,6),prod3)) and r3[6]*F4[6]==lam
 E=[[h**i for h in H]for i in range(5)]+[F3,[h*g for h,g in zip(H,F3)],F4];em=[X**i for i in range(5)]+[l3,X*l3,l4]
 ell=solve(list(zip(*E))+[[F(int(i==4))for i in range(8)]],[F(0)]*7+[F(1)])
 assert ell is not None
 K=sum((c*f for c,f in zip(ell,em)),PC.zero());assert mu(2,K).is_zero();D=mu(2,X*K);Y=mu(2,X**2*K)
 assert not D.is_zero()
 Q=X**2-(Y/D)*X+w;nums=solve(E,[mu(2,Q*f)for f in em])
 assert nums is not None
 dd=[Q(h)for h in H];bad=[i for i,d in enumerate(dd)if d.is_zero()]
 assert not bad
 ww=[n/d for n,d in zip(nums,dd)];obs=[(X**i,[h**i for h in H])for i in range(3)]+[(l3,F3),(X*l3,[h*f for h,f in zip(H,F3)]),(l3*l3,[g*g for g in F3])]
 aa,bb,cc,nn,mm,ss=[mu(2,f)-sum((w*v for w,v in zip(ww,V)),F(0))for f,V in obs]
 GG=(aa*cc-bb*bb)*ss-cc*nn*nn+2*bb*nn*mm-aa*mm*mm
 assert not GG.is_zero();return GG

def run():
 root=Path(__file__).resolve().parent;previous=root.parent/'sdirk-nine-seven-edge-second-slack-fourth-head-collisions-excluded'/'direct.py';fs=importlib.util.spec_from_file_location('split_direct',previous);sd=importlib.util.module_from_spec(fs);fs.loader.exec_module(sd)
 arcs=json.loads((root/'quotient-fibres.json').read_text());split={}
 for p,q in((191,138),(233,35)):
  f=io.StringIO()
  with contextlib.redirect_stdout(f):sd.check(p,q)
  raw=ast.literal_eval(f.getvalue().split('incidences ',1)[1]);assert len(raw)==12
  for order in(0,1):
   ty,z,x,sum5,sy=raw[6*order+5];assert ty==4 and z==4*q%p and sy%p;split[p,order]=(z,x,sy)
 for arc in arcs:
  p,q,u,order=[arc[h] for h in ('p','q','u','order')];h=P(arc['support'],p);re=P([1],p);assert h.gcd(h.derivative()).is_one();counts=[0,0,0]
  for pt in arc['parts']:
   d=P(pt['modulus'],p);re*=d;assert d.factor()[1]==[(d,1)];f=FQ(modulus=fmpz_mod_poly_ctx(p)(pt['modulus']),fq_type='FQ_NMOD');PC=FC(f);w=f.gen()
   if pt['tag']=='no z':counts[0]+=d.degree();continue
   x,z=f(pt['x']),f(pt['z'])
   if pt['tag']=='seventh':
    zs,xs,sy=split[p,order];assert z==f(zs)and x==f(xs)and sy%p;counts[1]+=d.degree()
   else:
    assert pt['tag']=='square';g=gram(f,PC,p,q,u,z,x,w);assert g==f(pt['unit'])and int(g.norm())==pt['norm'];counts[2]+=d.degree()
  assert re==h
  print('literal',p,q,'donor',u,'weighted gap-free components: no-z (exact eliminator), two arbitrary-split quartic controls, direct strict-prefix R2-Gram:',counts,'total',h.degree())
if __name__=='__main__':run()
