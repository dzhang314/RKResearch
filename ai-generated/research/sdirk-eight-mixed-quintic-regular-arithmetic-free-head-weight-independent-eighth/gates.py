"""Original small-DVR initial terms, fixed integer-height bounds, and split-place coprimality."""
from parents import *
from math import comb
from flint import nmod_mpoly_ctx,nmod_poly
from hashlib import sha256
from collections import defaultdict
EX={'q0':0,'q1':0,'q2':3,'disp':0,'slopeA':9,'slopeT':0,'cubic':6,'A4':0,'T4':0,'sixth':9}
PL=((1783,79,191),(114689,55626,13970))
def rat(a,p):return int(a.p)*pow(int(a.q),-1,p)%p
def vinit(A,B,k):
 # Ring K[g]/g^(k+1); restore fixed s grades by a projective change s=j+1/Z.
 n,m=A.degrees()[4],B.degrees()[4];g=f.g;cap=g**(k+1);tr=lambda a:f.red(a)%cap;mul=lambda a,b:tr(a*b);trA,trB=tr(A),tr(B)
 for j in range(12):
  def revj(z,n):
   h=[f.coeff(z,4,i) for i in range(n+1)];return [sum((comb(i,l)*j**(i-l)*h[i] for i in range(l,n+1)),f.zero) for l in range(n,-1,-1)]
  aa=revj(trA,n);lc=aa[-1];c0=f.coeff(lc,2,0)
  if not c0.is_zero():break
 else:raise AssertionError('truncated local parent constant missing')
 bb=revj(trB,m);iv=f.inv_constant(c0);e=tr(1-mul(lc,iv));inv=f.one;q=f.one
 for _ in range(k):q=mul(q,e);inv+=q
 inv=mul(iv,inv);assert mul(inv,lc)==1;aa=[mul(v,inv) for v in aa[:-1]]
 v=[f.zero]*n
 def shift(v,a):return [tr(c-mul(v[-1],d)) for c,d in zip([a]+v[:-1],aa)]
 for a in reversed(bb):v=shift(v,a)
 mat=[v]
 for z in range(1,n):mat.append(shift(mat[-1],f.zero))
 hh={0:f.one}
 for row in mat:
  nn={}
  for mask,var in hh.items():
   if var.is_zero():continue
   for j0,b0 in enumerate(row):
    if not mask&(1<<j0):
     q1=mask|(1<<j0);nn[q1]=nn.get(q1,f.zero)+(-1)**((mask>>(j0+1)).bit_count())*mul(var,b0)
  hh=nn
 out=tr(hh.get((1<<n)-1,f.zero));pw=f.one
 for _ in range(m):pw=mul(pw,lc)
 out=mul((-1)**(n*m)*pw,out);assert (out%g**k).is_zero() if k else True;v=f.coeff(out,2,k);assert not v.is_zero();return v

def spec(poly,p,v,u,rev=False):
 C=nmod_mpoly_ctx.get(('U','s'),p);n=poly.degrees()[2];d={}
 for (i,j,k,z,s),a in poly.to_dict().items():
  assert not z;e=(n-k if rev else k,s);d[e]=(d.get(e,0)+rat(a,p)*(v**i)*(u**j))%p
 return C.from_dict(d)
def uni(f0,p):
 d=f0.to_dict();assert f0.degrees()[1]<=0;return nmod_poly([int(d.get((i,0),0)) for i in range(f0.degrees()[0]+1)],p)
def sec(f0,ax,a,p):
 z=f0.subs({ax:a});d=z.to_dict();return nmod_poly([int(d.get((0,i) if ax==0 else (i,0),0)) for i in range(z.degrees()[1-ax]+1)],p)

def split(PP,LL,p,save):
 P,M=PP;a,b=P.degrees(),M.degrees();assert (a,b)==((140,41),(176,68));blk=[]
 for axis in (0,1):
  for j in range(2,20):
   xx,yy=sec(P,axis,j,p),sec(M,axis,j,p)
   if xx.degree()==a[1-axis] and yy.degree()==b[1-axis] and xx.gcd(yy)==1:break
  else:raise AssertionError('missing section')
  blk.append(('clockAt'+str(axis),xx,yy));print('degree-preserving clock sections',p,axis,j,xx.degree(),yy.degree(),flush=True)
 for label,L in LL:
  ds=L.degrees();AA=[uni(L.resultant(v,1),p) for v in PP];nom=ds[0]*a[1]+ds[1]*a[0];q,yy=AA;assert q.degree()==nom-EX[label] and q.gcd(yy)==1,(label,q.degree(),nom,yy.degree(),q.gcd(yy));print('physical cut',p,label,ds,'true primary degree, comparison residue degree and leading pair',q.degree(),yy.degree(),int(q.leading_coefficient()),int(yy.leading_coefficient()),flush=True);blk.append((label,q,yy));
 from receipt import keep
 for tag,xx,yy in blk:keep(p,tag,xx,yy,save)

def run(PP):
 FF=fixed();init={}
 for name,L in FF:
  k=EX[name]
  if k:init[name]=vinit(L,PP[0],k);print('original gamma-adic initial',name,k,'nonzero number-field coefficient',sha256(str(init[name]).encode()).hexdigest(),flush=True)
 for p,v,u in PL:
  cp=[spec(q,p,v,u,True) for q in PP];LL=[(name,spec(q,p,v,u,True)) for name,q in FF];
  for name,val in init.items():
   L=dict(LL)[name];F=uni(L.resultant(cp[0],1),p);assert int(F.leading_coefficient())==int(spec(val,p,v,u).to_dict().get((0,0),0))
  split(cp,LL,p,False)
