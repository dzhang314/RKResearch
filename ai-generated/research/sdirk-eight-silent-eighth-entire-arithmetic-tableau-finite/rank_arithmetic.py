"""No rank-one arithmetic shape pencil, by source guards and full finite fibers."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'))
from clock import *
# One-variable arithmetic in K[g], and its explicitly reduced quotient algebra.
def gd(f,h):
 n=h.degrees()[2];ic=inv_constant(coeff(h,2,n));q=zero
 while f and (k:=f.degrees()[2])>=n:
  v=red(ic*coeff(f,2,k))*g**(k-n);q+=v;f=red(f-v*h)
 return q,f
def mon(f):return red(f*inv_constant(coeff(f,2,f.degrees()[2])))
def invg(f,h):
 a,b=f,h;u,v=one,zero
 while b:
  q,r0=gd(a,b);a,b,u,v=b,r0,v,red(u-q*v)
 assert a.degrees()[2]==0
 w=gd(red(u*inv_constant(a)),h)[1];assert gd(red(f*w),h)[1]==1
 return w
@lru_cache(None)
def rank_source():
 M=fourth_row('arithmetic')
 _,(A0,B0,_,ha0,hb0,H0,D0,*_)=geometry('arithmetic')
 A,B,ha,hb,H,D=[shrink(v) for v in (A0,B0,ha0,hb0,H0,D0)]
 x=1-g;c=red(x-u*g);q=g*s;a,b=g*A,g*B;k=1+2*u-u*u
 gu=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H,D)
 def divs(f,ns):
  for v,n in zip(gu,ns):
   if n:f=divK(f,red(v**n))
  return f
 def minor(i,j,k,l,ex):
  w=red(M[i][k]*M[j][l]-M[i][l]*M[j][k]);return divs(w,ex)
 A0=minor(0,1,0,1,());B0=minor(0,1,0,2,());C0=minor(0,1,1,2,())
 E0=minor(0,2,0,1,(3,2,2,1,1,0,0,1));F0=minor(1,2,0,1,(3,2,2,0,0,1,1,0,1))
 I0=minor(0,2,1,2,(3,2,2,1,1,0,0,1))
 assert all(w.degrees()[3]==2 for w in (A0,B0,C0,E0,F0,I0))
 rows=[(B0,C0,(4,4,4,1,1,1,1,1,1,1)),(A0,E0,(4,4,4,1,1,2,2,1,2,1,3)),(A0,F0,(4,4,4,2,2,1,1,2,1,1,3)),(C0,I0,(4,4,4,1,1,2,2,1,2,1))]
 U=[]
 for aa,bb,ex in rows:
  v=divs(syl(aa,bb,3),ex);U.append(v);print('fixed (2,2) rank Sylvester parents',v.degrees()[2:],'guard powers',ex,flush=True)
 assert [w.degrees()[2:] for w in U]==[(28,0,7),(31,0,6),(31,0,6),(35,0,12)]
 def lt(e):return red(((b-e)*ev(L4,a)*inv_constant(ha)+(e-a)*ev(L4,b)*inv_constant(hb))*inv_constant(red(B-A)))
 P=mon(red(k*lt(c)*ev(L4,x)-2*lt(x)*ev(L4,c)))
 assert P.degrees()[2:]==(9,0,0)
 return *U,P,D
@lru_cache(None)
def at9():
 F,G,H,I,P,D=rank_source();m=lambda h:gd(h,P)[1];d=m(D);ivd=invg(coeff(d,4,2),P);d=m(red(ivd*d))
 assert d.degrees()[4]==2 and coeff(d,4,2)==1
 def ds(f):
  f=m(f);Q0=zero
  while f and (n:=f.degrees()[4])>=2:
   t=coeff(f,4,n)*s**(n-2);Q0+=t;f=m(red(f-t*d))
  assert not f;return Q0
 FF,II=ds(F),ds(I)
 assert not m(red(F-d*FF)) and not m(red(I-d*II))
 print('K[g]/P9: monic d=D/LC(D); true d divides F,I, quotient s degrees',FF.degrees()[4],II.degrees()[4],flush=True)
 # The mod-P9 Sylvester of (F,I) has rank defect at least two on every component.
 # Two independent kernel elements are (I/d,-F/d) and s*(I/d,-F/d)
 # in the source map restricted to degree <12 and <7 multiplier spaces;
 # deg(F/d)=5 and deg(I/d)<=10.
 assert FF.degrees()[4]==5 and II.degrees()[4]<=10
 return FF,II
def at0(a,b):
 n,m=a.degrees()[4],b.degrees()[4];l=13
 aa=[coeff(a,4,j) for j in range(n,-1,-1)];bb=[coeff(b,4,j) for j in range(m,-1,-1)]
 sy=[[zero]*i+aa+[zero]*(m-i-1) for i in range(m)]+[[zero]*i+bb+[zero]*(n-i-1) for i in range(n)]
 tr=lambda f:red(f)%g**l;R=[[tr(w) for w in row] for row in sy]
 sz=n+m;v=0;blocks=[]
 while sz and v<12:
  piv=next(((i,j) for i in range(sz) for j in range(sz) if coeff(R[i][j],2,0)),None)
  if piv:
   i,j=piv;R[0],R[i]=R[i],R[0]
   for row in R:row[0],row[j]=row[j],row[0]
   h=R[0][0];inv=inv_constant(coeff(h,2,0));r=1
   while r<l:inv=tr(2*inv-h*inv*inv);r*=2
   assert tr(inv*h)==1
   lead=[tr(w*inv) for w in R[0][1:]]
   R=[[tr(f-row[0]*v) if row[0] and v else f for f,v in zip(row[1:],lead)] for row in R[1:]];sz-=1
  else:
   assert all(not coeff(w,2,0) for row in R for w in row)
   v+=sz;blocks.append(sz)
   if v>=12:break
   assert l>1;R=[[w//g for w in row] for row in R];l-=1
 print('original 13x13 K[[gamma]] unit-pivot blocks',blocks,'proved valuation >=',v,flush=True);assert v>=12
def specgs(f,p,t0,u0):
 U=nmod_mpoly_ctx.get(('g','s'),p);D={}
 for (i,j,k,z,s),q in f.to_dict().items():
  assert not z;key=k,s;D[key]=(D.get(key,0)+int(q.p)*pow(int(q.q),-1,p)*pow(t0,i,p)*pow(u0,j,p))%p
 return U.from_dict(D)
def un(v,p):return nmod_poly([int(v.to_dict().get((i,0),0)) for i in range(v.degrees()[0]+1)],p)
def run():
 F,G,H,I,P,D=rank_source();FF,II=at9();at0(F,G)
 for p,t0,u0 in ((1129,203,238),(1783,79,191)):
  sp=lambda f:specgs(f,p,t0,u0)
  f,g0,h,i,pp,ff,ii=map(sp,(F,G,H,I,P,FF,II));p9=un(pp,p)
  assert p9.degree()==9 and p9.gcd(p9.derivative())==1
  assert [w.degrees()[1] for w in (f,g0,h,i)]==[7,6,6,12]
  main=[un(f.resultant(q,1),p) for q in (g0,h,i)]
  print('fixed (7,6),(7,6),(7,12) gamma projections',p,[v.degree() for v in main],flush=True)
  assert [v.degree() for v in main]==[385,385,581]
  a,b,c=main
  z=nmod_poly([0,1],p);a,rem=divmod(a,z**12);assert not rem;c,rem=divmod(c,p9**2);assert not rem
  assert a.degree()==373 and c.degree()==563
  # A fixed integer combination of necessary companions is still necessary.
  for mix in range(1,32):
   v=(b+mix*c)%a
   if a.gcd(v)==1:break
  else:raise AssertionError('rank regular')
  seq,dig=cert(a,v,p);print('regular true gamma/P9 nonzero',p,'deg/LC',a.degree(),int(a.leading_coefficient()),v.degree(),int(v.leading_coefficient()),'companion mix',mix,'Bezout',dig,flush=True)
  if args.vectors and p==1129:emit(seq)
  # No assumption of irreducible P9.  Unit of this norm rules out simultaneous
  # zeros on all factors of every characteristic-zero component.
  df,di=FF.degrees()[4],II.degrees()[4]
  assert ff.degrees()[1]==df and ii.degrees()[1]==di
  # Source reduction modulo P9 has degree at most eight in gamma; fixed
  # s-Sylvester is taken before reducing its determinant modulo this degree nine.
  v=un(ff.resultant(ii,1),p)%p9
  seq,dig=cert(p9,v,p);print('P9 exceptional: reduced divided original s-parents',p,df,di,'rank resultant residue',v.degree(),'Bezout',dig,flush=True)
  if args.vectors and p==1129:emit(seq)
if __name__=='__main__':run()
