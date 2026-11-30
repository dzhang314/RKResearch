"""Independent literal paid-row interpolation, with no terminal derivative at any step."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
import sys
sys.dont_write_bytecode=True
sp=spec_from_file_location('actual',Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-entire-arithmetic-clock-finite'/'direct.py');ph=module_from_spec(sp);sp.loader.exec_module(ph)
p,t,u,A,B,m,ha,hb,k,P,iv,H,L3,L4,Z,interp,prod,van,det,nmod_mpoly_ctx,LA,LT=[getattr(ph,j) for j in ('p','t','u','A','B','m','ha','hb','k','P','iv','H','L3','L4','Z','interp','prod','van','det','nmod_mpoly_ctx','LA','LT')]
grades={'h':(20,17,0,3),'D':(4,2,0,0),'Q':(4,2,2,0),'f':(15,15,3,2),'M':(17,17,6,2),'E':(4,3,1,0),'G':(4,3,1,0),'PA':(4,1,1,0),'PT':(4,1,1,0),'cubic':(0,3,1,0),'Xi':(4,7,2,0),'RA':(0,2,0,0),'RT':(0,2,0,0)}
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
 if len(set(five))!=5 or not hf or (s-2+2*t)*(17*s*s-17*(6+8*t)*s+237+380*t)%p==0:return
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
 units=(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,hf)
 def dd(v,ex):return v*iv(prod(pow(u,n,p) for u,n in zip(units,ex)))
 H0=dd(det(*M[:3]),(4,2,2,1,1,1,1,1,1))
 out={j:{(0,0):v} for j,v in [('D',D),('RA',RA),('RT',RT)]};out['h']={(0,i):int(H0[i]) for i in range(4)}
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
  if not ja:continue
  qg=(ka0*et-kt0*ea)*iv(D*e3)%p;pa=(ka0+ea*int(H(y)))*iv(e3)%p;pt=(kt0+et*int(H(y)))*iv(e3)%p
  nodes=(A,B,s,y);hh=[*hs,ma*iv(ja)%p];Hq=interp(nodes,[ja*z%p for z in hh]);trials=[];vals=[]
  for xi in range(7):
   h=int(Hq(xi))*iv(ja)%p;qleg=(int(L4(g*xi%p))-int(line(xi))*h)%p;At=int(LA(xi))*h+RA*iv(D)*qleg;Tau=int(LT(xi))*h+RT*iv(D)*qleg
   ms=(xi-1-2*h,xi*xi*iv(2)-xi-2*h,xi**3*iv(3)-xi*xi-4*h*iv(3),xi**4*iv(4)-xi**3+Tau-2*h);weights=[sum(int(z[j])*ms[j] for j in range(4))%p for z in bases(tuple(nodes))];assert all((sum(a*q**j for a,q in zip(weights,nodes))-ms[j])%p==0 for j in range(4));trials.append(xi);vals.append((ja*ja*D*(At-h-sum(a*v for a,v in zip(weights,hh))))%p)
  vXi=int(ip(trials,vals,4)[4]);cub=int(Hq[3]);
  w=[P([ma*int(f0(q5))-ja*dl*int(f(q5))]) for f,f0 in zip(shapes,F)]
  ws=[P([v4*dl*ja*int(f0(q5))*int(L4(q5))+ma*int(rr(q5)),ma*int(r1(q5))]) for f0,rr,r1 in zip(F,R0,R1)]
  simple=(g**3*(s-A)*(s-B)*e3)%p
  compound=(g**9*(s-A)**3*(s-B)**3*(x-a)*(x-b)*(x-q)*hf*e3**2*(x-q5))%p
  ff=det(M[0],M[1],w)*iv(simple);fm=det(M[0],w,ws)*iv(compound)
  ys.append(y);yr.append({'Q':P([qg]),'f':ff,'M':fm,**{i:P([j]) for i,j in [('E',ea),('G',et),('PA',pa),('PT',pt),('cubic',cub),('Xi',vXi)]}})
  if len(ys)==9:break
 for name in ('Q','f','M','E','G','PA','PT','cubic','Xi'):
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
  out[tag]=U.from_dict(w);assert out[tag].degrees()==grades[tag],(tag,out[tag].degrees(),grades[tag])
 print('reconstructed by literal coordinates: 23 fourths, 25 diagonals at each, 9 paid raw fifth tap samples per pair, multigrades verified',flush=True)
 return U,out

def build():
 U,a=reconstruct();G,S,Y,Z=U.gens();x=1-G;c=x-G*u;q=G*S;h=sum((int(v)*S**i for i,v in enumerate(H.coeffs())),U.constant(0));D=a['D'];Cs=(S-2+2*t)*(S*S-(6+8*t)*S+(237+380*t)*iv(17));gs=(G,S-A,S-B,x-G*A,x-G*B,c-G*A,c-G*B,x-q,c-q,h,D)
 def qu(f,d):
  q,r=divmod(f,d);assert r.is_zero();return q
 ps=[]
 for tag,ex,n,m in [('f',(7,6,6,1,1,1,1,1,1,4),4,3),('M',(8,6,6,1,1,0,0,1,0,2,1),6,4)]:
  z=a['h'].resultant(a[tag],3)
  for w,e in zip(gs,ex):
   if e:z=qu(z,w**e)
  ps.append(qu(a['Q'].resultant(z,2),D**n*Cs**m))
 co=lambda x,n:U.from_dict({(i,j,0,0):w for (i,j,k,z),w in x.to_dict().items() if k==n and not z});cs=[co(a['Q'],i) for i in range(3)];sy=lambda x,y:a[x].resultant(a[y],2);K=[('q'+str(i),w) for i,w in enumerate(cs)]+[('disp',cs[1]**2-4*cs[0]*cs[2]),('slopeA',sy('E','PA')),('slopeT',sy('G','PT')),('cubic',qu(sy('Q','cubic'),Cs)),('A4',a['RA']),('T4',a['RT']),('sixth',qu(sy('Q','Xi'),Cs*Cs))];vv=nmod_mpoly_ctx.get(('U','s'),p)
 def flip(q):
  d=q.degrees()[0];return vv.from_dict({(d-i,j):int(z) for (i,j,l,h),z in q.to_dict().items()})
 return list(map(flip,ps)),[(n,flip(q)) for n,q in K]
if __name__=='__main__':
 from gates import split
 from receipt import finish
 a,b=build();split(a,b,p,False);finish(True);print('all ten original physical cuts and both finite clock sections verified from separate tap grids, including literal four-predecessor sixth sampling',flush=True)
