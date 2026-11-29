"""Finite full exact tableau set on the genuine noncubic star chart, including coprime."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True;sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-unique-shape-rank'))
from rank import *
def six():
 M,guards,(Aa,Bb,h4,x,q,c),D,E,_=cal()
 _,(AA,BB,_,ha0,hb0,H,_,_,_,_,_,_)=geometry('star')
 EAA,_,PAA,*_=geometry('star')[0];yy=(3*ss-1)/2
 mm=shrink(rd(4*Az(EAA,5,yy)*Az(H,4,yy)-4*(yy-AA)*(yy-BB)*(yy-ss)*Az(PAA,5,yy)))
 y=(3*s-1)/2;ha,hb=shrink(ha0),shrink(hb0);a,b,q5=g*Aa,g*Bb,g*y
 C0=red(g*g*(Bb-Aa)*(s-Aa)*(s-Bb));Delta=red(C0*h4);heads=(a,b,q,x)
 V=reduce_red(heads[j]-heads[i] for i,j in combinations(range(4),2))
 ratioSq=(red(Delta*inv_constant(ha))**2,red(Delta*inv_constant(hb))**2,red(C0*C0))
 rr=[]
 for i in range(3):
  def shape(w):return red(w*ev(L4,w) if i==0 else -ev(L4,w) if i==1 else ev(L3,w))
  a1,b1,q1=[shape(w) for w in (a,b,q)]
  def FF(w):return red((s-Bb)*h4*inv_constant(ha)*a1*(w-b)*(w-q)-(s-Aa)*h4*inv_constant(hb)*b1*(w-a)*(w-q)+(Bb-Aa)*q1*(w-a)*(w-b))
  Ry=zero
  for j,ej in enumerate(heads):
   O=[w for h,w in enumerate(heads) if h!=j];Vj=red((-1)**(3-j)*reduce_red(O[l]-O[h] for h,l in combinations(range(3),2)))
   val=red(ratioSq[j]*shape(ej)) if j<3 else red(r*FF(x))
   Ry-=red(Vj*reduce_red(q5-w for w in O)*val*ev(L4,ej))
  rr.append(red(V*Delta*E*FF(q5)*ev(L4,q5)+mm*red(Ry)))
 return (*M,rr),(*guards,(D,4))
fac={(0,1,2):(4,2,2,1,1,1,1,1,1), (0,1,3):(4,1,1,1,1,0,0,1),
 (0,1,4):(3,1,1,0,0,0,0,0,0,1,1,1), (0,2,4):(6,3,3,1,1,0,0,1,0,1,1,1,0,0,1),
 (1,2,4):(6,3,3,0,0,1,1,0,1,1,1,1,0,0,1)}
nfac=(18,8,8,2,2,1,1,2,1,3,3,3,1,1,3,0,2)
sfac=(5,3,3,1,1,1,1,1,1,0,0,0,0,0,1,0,2)
cfac=((1,),(7,3,3,0,0,0,0,0,0,0,0,0,0,0,2,0,1),())
def sgn(q):return (-1)**sum(a>b for i,a in enumerate(q) for b in q[i+1:])
@lru_cache(None)
def full():
 M,guards=six()
 def exact(f,ex,lab):
  raw=f.degrees()[2:]
  for (dd,i),n in zip(guards,ex):
   for _ in range(n):
    if dd==guards[-1][0]:qq,rr=divmod(f,dd);assert not rr
    else:qq=try_divisor(f,dd,i);assert qq is not None
    assert red(qq*dd)==f;f=qq
  print(lab,'raw',raw,'divisors',ex,'retained',f.degrees()[2:],flush=True);return f
 minors={tag:exact(mat_minor(*(M[i] for i in tag)),ex,'minor'+str(tag)) for tag,ex in fac.items()}
 ix=(0,1,2,5);F=M[4]
 def row(i,k):return [coeff(w,3,k) for w in M[i]]
 assert all(w.degrees()[3]<=1 for i in ix for w in M[i]) and all(w.degrees()[3]<=0 for w in F)
 N=zero
 for i,j in combinations(ix,2):
  k,l=[h for h in ix if h not in (i,j)]
  N+=sgn((i,j,k,l))*red(mat_minor(F,row(i,0),row(j,0))*mat_minor(F,row(k,1),row(l,1)))
 N=exact(N,nfac,'4x4 direct split-column sum')
 T=exact(mat_minor(*[[coeff(minors[i,j,4],3,k) for k in (0,1,2)] for i,j in ((0,1),(0,2),(1,2))]),sfac,'3x3 coefficient determinant')
 L,U,W=[exact(coeff(minors[t],3,i),nm,'flat coefficient '+str((t,i))) for (t,i),nm in zip([((0,1,3),4),((0,1,2),0),((0,1,2),3)],cfac)]
 P=syl(U,W,4)
 assert [q.degrees()[2:] for q in (N,T,L,U,W,P)]==[(31,0,15),(44,0,21),(13,0,0),(9,0,3),(14,0,2),(60,0,0)]
 print('flat ratio source: fixed (3,2) Sylvester gamma degree 60; independent gamma polynomial degree 13')
 return N,T,L,P
def probe():
 N,T,L,P=full()
 for p,tt,uu in ((1129,203,238),(1783,79,191)):
  def arr(f,idx):
   v=[0]*(f.degrees()[idx]+1)
   for ex,a in f.to_dict().items():
    h,vv,k,z,s=ex;assert idx in (2,4) and not z and not ex[6-idx]
    assert int(a.q)%p
    i=ex[idx];v[i]=(v[i]+int(a.p)*pow(int(a.q),-1,p)*pow(tt,h,p)*pow(uu,vv,p))%p
   return nmod_poly(v,p)
  for tag,n,m,q1,q2,i in [('g=2',15,21,at(N,2,C.constant(2)),at(T,2,C.constant(2)),4),('s=4',31,44,at(N,4,C.constant(4)),at(T,4,C.constant(4)),2),('flat',13,60,L,P,2)]:
   f,h=arr(q1,i),arr(q2,i);u0,a,b=f.xgcd(h);assert f.degree()==n and h.degree()==m and u0==1 and a*f+b*h==1
   seq=[[int(x) for x in pp.coeffs()] for pp in (f,h,a,b)];dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
   print('gate',tag,p,tt,uu,'degrees / LC',(f.degree(),int(f.leading_coefficient())),(h.degree(),int(h.leading_coefficient())),'digest',dig)
   if args.vectors and p==1129:print('VECTOR',residues(seq,p))
if __name__=='__main__':probe()
