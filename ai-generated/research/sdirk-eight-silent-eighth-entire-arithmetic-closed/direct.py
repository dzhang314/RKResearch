"""Independent complete split-place elimination from actual peg interpolation
and literal fifth taps at test amplitudes zero and one; no source eliminant is read."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
import sys
sys.dont_write_bytecode=True
sp=spec_from_file_location('actual',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'/'direct.py');ph=module_from_spec(sp);sp.loader.exec_module(ph)
p,t,u,A,B,m,ha,hb,k,P,iv,H,L3,L4,Z,interp,prod,van,det,nmod_mpoly_ctx,LA,LT=[getattr(ph,j) for j in ('p','t','u','A','B','m','ha','hb','k','P','iv','H','L3','L4','Z','interp','prod','van','det','nmod_mpoly_ctx','LA','LT')]
grades={'h':(20,17,0,3),'j':(22,20,0,4),'p9':(9,0,0,0),'pa':(9,3,0,0),'pb':(9,3,0,0),'U':(9,3,0,0),'E':(20,4,0,0),'D':(4,2,0,0),'Q':(4,2,2,0),'f':(15,15,3,2),'A':(19,15,3,2),'M':(17,17,6,2)}
@lru_cache(None)
def bases(xs):
 return [interp(xs,[int(i==j) for j in range(len(xs))]) for i in range(len(xs))]
def ip(xs,vals,d):
 f=sum((v*l for v,l in zip(vals,bases(tuple(xs[:d+1]))) if v),P([]))
 assert all(int(f(x))==v for x,v in zip(xs,vals)),('interpolation grade',d)
 return f
def physical(g,s):
 a,b,q=g*A%p,g*B%p,g*s%p;x,c=(1-g)%p,(1-g-g*u)%p
 heads=(a,b,q);five=(*heads,c,x);four=(*heads,x);hs=(ha,hb,int(H(s)));hf=hs[-1]
 if len(set(five))!=5 or not hf:return
 m0=s-1-2*hf;m1=s*s*iv(2)-s-2*hf;al=(B*m0-m1)*iv(B-A)%p;be=(m0-al)%p
 E2=(s-A)*(s-B)%p;line=interp((A,B),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
 D=(int(L4(q))-int(line(s))*hf)*iv(E2)%p
 if not D:return
 RA=(hf+al*ha+be*hb-int(LA(s))*hf)*iv(E2)%p
 RT=(s**3-s**4*iv(4)+2*hf+al*A**3+be*B**3-int(LT(s))*hf)*iv(E2)%p
 dl=g*g*(B-A)*E2*hf%p;ds=[dl*iv(v)%p for v in hs]
 ww=[van(five)*iv(prod(e-v for v in five if v!=e))*int(L4(e))%p for e in five]
 shapes=(Z*L4,-L4,L3);F=[interp(heads,[d*int(f(e)) for d,e in zip(ds,heads)]) for f in shapes]
 M=[[] for i in range(4)]
 for f,v0 in zip(shapes,F):
  M[0].append(P([int(v0(x)),-int(f(x))]));M[1].append(P([k*int(v0(c)),-2*int(f(c))]))
  M[2].append(P([sum(k*k*ww[i]*ds[i]**2*int(f(e)) for i,e in enumerate(heads)),2*k*ww[3]*int(v0(c))+k*k*ww[4]*int(v0(x))]))
  def der(z):
   rr=interp(four,[-d*d*int(f(e))*int(L4(e)) for e,d in zip(four,(*ds,z))]);dp=lambda e:int(f(e))*int(L4.derivative()(e))-int(f.derivative()(e))*int(L4(e))
   return van(four)*(k*k*int(rr.derivative()(c))-4*int(rr.derivative()(x))+4*z*z*(dp(c)-dp(x))+4*z*(k*int(v0.derivative()(c))*int(L4(c))-2*int(v0.derivative()(x))*int(L4(x))))%p
  M[3].append(interp((0,1,2),[der(z) for z in (0,1,2)]))
 units=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,hf)
 def dd(v,ex):return v*iv(prod(pow(u,n,p) for u,n in zip(units,ex)))
 H0=dd(det(*M[:3]),(4,2,2,1,1,1,1,1,1));J0=dd(det(M[0],M[1],M[3]),(4,1,1,1,1,0,0,1))

 scal={'D':D}
 dl0=interp((a,b),(int(L4(a))*iv(ha),int(L4(b))*iv(hb)))
 scal['p9']=g*(k*int(dl0(c))*int(L4(x))-2*int(dl0(x))*int(L4(c)))%p
 for name,e,he in [('pa',a,ha),('pb',b,hb)]:
  ll=interp((e,q),(int(L4(e))*iv(he),int(L4(q))*iv(hf)))
  scal[name]=g*hf*(k*int(ll(c))*int(L4(x))-2*int(ll(x))*int(L4(c)))%p
 scal['U']=dd(int(H0[0])*iv(D),(7,3,3,0,0,0,0,0,0,2))%p
 cross=[M[0][i]*M[1][j]-M[1][i]*M[0][j] for i,j in ((1,2),(2,0),(0,1))]
 rows=[[int(z[n]) for z in cross] for n in range(3)]
 val=sum(rows[0][i]*(rows[1][(i+1)%3]*rows[2][(i+2)%3]-rows[1][(i+2)%3]*rows[2][(i+1)%3]) for i in range(3))
 scal['E']=dd(val,(4,3,3,1,1,1,1,1,1,1))%p
 out={j:{(0,0):v} for j,v in scal.items()}
 for tag,z in [('h',H0),('j',J0)]:out[tag]={(0,i):int(z[i]) for i in range(grades[tag][3]+1)}
 R0=[];R1=[];v4=van(four)
 for f,F0 in zip(shapes,F):
  R0.append(interp(four,[-v4*d*d*int(f(e))*int(L4(e)) for d,e in zip((*ds,0),four)]))
  R1.append(interp(four,[0,0,0,-v4*int(F0(x))*int(L4(x))]))
 ys=[];yr=[]
 for y in range(p):
  if y in (A,B,s) or g*y%p in (x,c):continue
  q5=g*y%p;e3=(y-A)*(y-B)*(y-s)
  def tap(h):
   b0,b1,b2=y-1-2*h,y*y*iv(2)-y-2*h,y**3*iv(3)-y*y-4*h*iv(3)
   co=[(b2-(bb+cc)*b1+bb*cc*b0)*iv((aa-bb)*(aa-cc))%p for aa,bb,cc in ((A,B,s),(B,s,A),(s,A,B))]
   return (h+sum(v*e for v,e in zip(co,hs))-int(LA(y))*h)%p,(y**3-y**4*iv(4)+2*h+sum(v*e**3 for v,e in zip(co,(A,B,s)))-int(LT(y))*h)%p
  a0,b0=tap(0);a1,b1=tap(1)
  ja=(RT*(a1-a0)-RA*(b1-b0))%p;ma=(RA*b0-RT*a0)%p

  ka0=D*a0-RA*int(L4(q5));kt0=D*b0-RT*int(L4(q5));ea=D*(a1-a0)+RA*int(line(y));et=D*(b1-b0)+RT*int(line(y))
  qg=(ka0*et-kt0*ea)*iv(D*e3)%p
  w=[P([ma*int(f0(q5))-ja*dl*int(f(q5))]) for f,f0 in zip(shapes,F)]
  wa=[P([-ka0*int(f0(q5))-ea*dl*int(f(q5))]) for f,f0 in zip(shapes,F)]
  ws=[P([v4*dl*ja*int(f0(q5))*int(L4(q5))+ma*int(rr(q5)),ma*int(r1(q5))]) for f0,rr,r1 in zip(F,R0,R1)]
  simple=(g**3*(s-A)*(s-B)*e3)%p
  compound=(g**9*(s-A)**3*(s-B)**3*(x-a)*(x-b)*(x-q)*hf*e3**2*(x-q5))%p
  ff=det(M[0],M[1],w)*iv(simple);fa=det(M[0],M[1],wa)*iv(simple);fm=det(M[0],w,ws)*iv(compound)
  ys.append(y);yr.append({'Q':P([qg]),'f':ff,'A':fa,'M':fm})
  if len(ys)==9:break
 for name in ('Q','f','A','M'):
  dy,dz=grades[name][-2:];vv={}
  for zz in range(dz+1):
   ff=ip(ys,[int(v[name][zz]) for v in yr],dy)
   for yy in range(dy+1):vv[yy,zz]=int(ff[yy])
  out[name]=vv
 return out

def reconstruct():
 sxs=[];st=[];U=nmod_mpoly_ctx.get(('g','s','y','z'),p)
 for s0 in range(p):
  if s0 in (A,B) or not int(H(s0)):continue
  xs=[];vals=[]
  for g0 in range(1,p):
   vv=physical(g0,s0)
   if vv is None:continue
   xs.append(g0);vals.append(vv)
   if len(xs)==25:break
  tmp={}
  for tag,(ng,ns,ny,nz) in grades.items():
   v={}
   for y in range(ny+1):
    for z in range(nz+1):
     h=ip(xs,[f[tag][y,z] for f in vals],ng)
     for k in range(ng+1):v[k,y,z]=int(h[k])
   tmp[tag]=v
  sxs.append(s0);st.append(tmp)
  if len(sxs)==23:break
 out={}
 for tag,(ng,ns,ny,nz) in grades.items():
  w={}
  for (i,y,z) in st[0][tag]:
   f=ip(sxs,[a[tag][i,y,z] for a in st],ns)
   for s0,co in enumerate(f.coeffs()):
    if co:w[i,s0,y,z]=int(co)
  out[tag]=U.from_dict(w);assert out[tag].degrees()==grades[tag]
 print('reconstructed by literal coordinates: 23 fourths, 25 diagonals at each, 9 paid raw fifth tap samples per pair, multigrades verified',flush=True)
 return U,out
def run():
 U,a=reconstruct();G,S,Y,Z=U.gens();x=1-G;c=x-G*u;q=G*S
 hh=sum((int(v)*S**i for i,v in enumerate(H.coeffs())),U.constant(0));D=a['D']
 guards=[G,S-A,S-B,x-G*A,x-G*B,c-G*A,c-G*B,x-q,c-q,hh,D]
 def div(f,gs,ex):
  for g,n in zip(gs,ex):
   if n:f,r=divmod(f,g**n);assert not r
  return f
 p9=a['p9']*iv(int(a['p9'].to_dict()[(9,0,0,0)]));rr=div(a['h'].resultant(a['j'],3),guards,(15,12,12,1,1,1,1,1,1,6))
 T=div(rr,(p9,a['pa'],a['pb'],a['U'],a['E']),(1,1,1,1,1));assert T.degrees()==(45,11,0,0)
 univar=lambda v:P([int(v.to_dict().get((i,0,0,0),0)) for i in range(v.degrees()[0]+1)])
 ps=[]
 for tag,ex,n,w in [('f',(7,6,6,1,1,1,1,1,1,4),4,(140,50)),('A',(7,6,6,1,1,1,1,1,1,4,2),0,(164,53)),('M',(8,6,6,1,1,0,0,1,0,2,1),6,(176,80))]:
  z=div(a['h'].resultant(a[tag],3),guards,ex);f=div(a['Q'].resultant(z,2),[D],[n])
  assert f.degrees()==(*w,0,0);ps.append(univar(T.resultant(f,1)))
 pp=univar(p9);X=P([0,1]);f,v,w=ps;dd=f.gcd(v).gcd(w)
 def ord(f,h):
  n=0
  while not f%h:f=f//h;n+=1
  return n
 low=f//(X**53*pp**16);assert f.degree()==3774 and (ord(f,X),ord(f,pp))==(53,16)
 for mix in range(1,64):
  q0=(v+mix*w)%low
  if low.gcd(q0)==1:break
 d,b0,c0=low.xgcd(q0);assert d==1 and low*b0+q0*c0==1
 sig=[[int(v) for v in zz.coeffs()] for zz in (low,q0,b0,c0)];digest=sha256((';'.join(','.join(map(str,z)) for z in sig)).encode()).hexdigest()
 print('independent actual p=',p,'input gamma degrees and LCs',[(v.degree(),int(v.leading_coefficient())) for v in ps],'infinity deficit',3790-f.degree(),'main origin/P9 valuations',ord(f,X),ord(f,pp),'joint boundary multiplicities',ord(dd,X),ord(dd,pp),'joint degree',dd.degree(),'mix',mix,'Bezout digest',digest,flush=True)
if __name__=='__main__':run()
