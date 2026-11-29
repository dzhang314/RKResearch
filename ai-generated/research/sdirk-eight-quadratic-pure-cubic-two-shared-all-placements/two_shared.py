"""Placement-independent original-field pure cubic / two common roots test."""
from flint import fmpq_mpoly_ctx,fmpq as Q
from itertools import product
C=fmpq_mpoly_ctx.get(('v','w','Y'));v,w,Y=C.gens()
O=C.constant(0);I=C.constant(1)
def rd(f):
 if isinstance(f,(int,Q)):return C.constant(f)
 return (f%(v*v-2))%(w*w-15)
def conj(f,k):
 return C.from_dict({e:a*(-1)**e[k] for e,a in f.to_dict().items()})
def inv(f):
 f=rd(f);assert f and not f.degrees()[2]
 a=conj(f,0);b=conj(f,1);c=conj(a,1);co=rd(a*b*c);nm=rd(co*f)
 assert nm.degrees()==(0,0,0)
 out=rd(co/nm.to_dict()[(0,0,0)]);assert rd(out*f)==1;return out
def ev(f,x):
 z=O
 for i in range(f.degrees()[2],-1,-1):
  c=C.from_dict({(a,b,0):h for (a,b,j),h in f.to_dict().items() if i==j});z=rd(z*x+c)
 return z
def ip(a,b,VA,VB):return rd(((b-Y)*VA+(Y-a)*VB)*inv(b-a))
def coeff(f,k):return C.from_dict({(i,j,0):h for (i,j,l),h in f.to_dict().items() if l==k})
def sp(f,p,v0,w0):
 return sum(int(h.p)*pow(int(h.q),-1,p)*pow(v0,i,p)*pow(w0,j,p) for (i,j,l),h in f.to_dict().items() if not l)%p
def run():
 rs=[I/2,(5+w)/10,(5-w)/10];L4=Y**4-2*Y**3+Q(9,7)*Y**2-Q(2,7)*Y+Q(1,70)
 L3=Y**3-Q(3,2)*Y**2+Q(3,5)*Y-Q(1,20);assert rd((Y-rs[0])*(Y-rs[1])*(Y-rs[2]))==L3
 for name,k in product(('star','arithmetic'),range(3)):
  r=rs[k];A=2+v;B=2-v if name=='star' else 3+2*v;m=O if name=='star' else (1+3*v)/2
  ha=(A-1)/2;hb=(B-1-m)/2;L=ip(A,B,ha,hb)
  K=rd(-coeff(L,0)*inv(coeff(L,1)));g=rd(r*inv(K));assert ev(L,K)==0 and g
  H=rd((A*B-(A+B+A*B)*Y+(1+(A+B)/2)*Y**2-Y**3/3)*inv(-Q(4,3)+2*(A+B)-2*A*B))
  s=rd(3+(A+B)/2);E2=rd((Y-A)*(Y-B));E3=rd(E2*(Y-s))
  assert rd(H-L-coeff(H,3)*E3)==0 and ev(H,s)==ev(L,s)
  assert rd((s-A)*(s-B)*(A-B))
  holes=[rd(x*inv(g)) for j,x in enumerate(rs) if j!=k];h4=[ev(H,hh) for hh in holes];assert all(h4)
  h=ev(H,s);hs=(ha,hb,h);nodes=(A,B,s)
  Le=ip(A,B,rd(ev(L4,rd(g*A))*inv(ha)),rd(ev(L4,rd(g*B))*inv(hb)))
  LA=ip(A,B,I,rd((hb+m*ha)*inv(hb)));LT=ip(A,B,rd((A**3+A-1-A**4/4)*inv(ha)),rd((B**3+B-1-m+m*A**3-B**4/4)*inv(hb)))
  mu0=rd(s-1-2*h);mu1=rd(s*s/2-s-2*h);al=rd((B*mu0-mu1)*inv(B-A));be=mu0-al
  D=rd(ev(L4,rd(g*s))-ev(Le,s)*h);RA=rd(h+al*ha+be*hb-ev(LA,s)*h);RT=rd(s**3-s**4/4+2*h+al*A**3+be*B**3-ev(LT,s)*h)
  def tap(y,hv):
   y0,y1,y2=rd(y-1-2*hv),rd(y*y/2-y-2*hv),rd(y**3/3-y*y-Q(4,3)*hv)
   cc=[rd((y2-(b+c)*y1+b*c*y0)*inv(rd((a-b)*(a-c)))) for a,b,c in [(A,B,s),(B,s,A),(s,A,B)]]
   va=rd(hv+sum((a*b for a,b in zip(cc,hs)),O)-ev(LA,y)*hv)
   vt=rd(y**3-y**4/4+2*hv+sum((a*b**3 for a,b in zip(cc,nodes)),O)-ev(LT,y)*hv)
   ve=rd(ev(L4,rd(g*y))-ev(Le,y)*hv)
   return rd(D*va-RA*ve),rd(D*vt-RT*ve)
  hole5=[tap(hh,O) for hh in holes];assert all(a or b for a,b in hole5)
  f,t=tap(Y,L);fa,ar=divmod(f,E3);ff,br=divmod(t,E3)
  # Native polynomial division in the unreduced ambient ring may distribute v or w.
  if ar or br:
   def bypoly(f):
    r=f;q=O
    while r and r.degrees()[2]>=3:
     k=r.degrees()[2];a=coeff(r,k)*Y**(k-3);q+=a;r=rd(r-a*E3)
    assert not r and rd(q*E3)==f;return q
   fa,ff=bypoly(f),bypoly(t)
  assert rd(fa*E3)==f and rd(ff*E3)==t and fa.degrees()[2]==ff.degrees()[2]==1
  det=rd(coeff(fa,0)*coeff(ff,1)-coeff(fa,1)*coeff(ff,0));assert det
  full0=rd(ev(f,O)*ev(t,I)-ev(f,I)*ev(t,O));assert full0==rd(ev(E3,O)*ev(E3,I)*det)
  for vv in (406,723):
   # w=+sqrt(15) is arbitrary; the other sign exchanges the two named roots.
   w0=next(i for i in range(1129) if (i*i-15)%1129==0)
   sm=lambda v:sp(v,1129,vv,w0)
   vals=[sm(z) for z in [g,K,s,*h4,*(a for a,b in hole5),det,full0]]
   assert all(vals[:7]) and vals[-2] and vals[-1]
   coeffs=[sm(coeff(z,i)) for z in (fa,ff) for i in (0,1)]
   print('native row',[*vals[3:7],*coeffs,vals[-2]])
   print(name,'remaining cubic root label',k,'v place',vv,'g,K,s*,H4(two holes),original A-tap at two fifth holes,paid linear resultant,raw 0/1 determinant',vals)
if __name__=='__main__':run()
