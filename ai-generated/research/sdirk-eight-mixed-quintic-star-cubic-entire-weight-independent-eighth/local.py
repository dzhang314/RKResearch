from heights2 import *
from charts import P as QP,gcd as hgcd,pd,mul,tr,inv as hinv,mon
def cc(z,h,axis,ui=0):
 data=z.to_dict();assert all(all(k==0 for j,k in enumerate(ex) if j not in (0,1,axis)) for ex in data);res=[]
 for j in range(z.degrees()[axis]+1):
  cf={a[1]:v for a,v in data.items() if a[0]==ui and a[axis]==j};res.append(QP([cf.get(k,0) for k in range(1+max(cf.keys(),default=-1))])%h)
 return tr(res)
def sm(a,b,h,sgn=1):return tr([((a[i] if i<len(a) else QP([]))+sgn*(b[i] if i<len(b) else QP([])))%h for i in range(max(len(a),len(b)))])
def const(a,v):return tr([z*v for z in a])
def nloc(a,b,c,h):
 # The multiplication matrix for a+b*u+c*u² in the original cubic coefficient algebra (possibly a product after adjoining an actual height).
 add=lambda x,y,k=1:sm(x,y,h,k);m=lambda x,y:mul(x,y,h)
 a1=add(a,c);a2=add(add(a,const(b,4)),const(c,17));b1=add(b,const(c,4));b2=add(b,const(c,2));l0=add(m(a1,a2),m(b1,b2),-1);l1=add(m(b,a2),m(c,b2),-1);l2=add(m(b,b1),m(c,a1),-1)
 return add(add(m(a,l0),m(const(c,2),l1)),m(const(b1,2),l2),-1)
def nt(z,h,i):return nloc(*(cc(z,h,i,j) for j in range(3)),h)
def evp(z,p0):return rd(sum((co(z,3,j)*p0**j for j in range(z.degrees()[3]+1)),zero))
def sat(z,gd,h):
 f=tr(z);start=f;gs=[];H=mon(gd,h)
 while f:
  c=hgcd(H,f,h)
  if len(c)==1:break
  q,r=pd(f,c,h);assert not r and mul(q,c,h)==f;f=q;gs.append(len(c)-1)
 return f,gs
def for_tz(T,h,S=None):
 a,b=[[cc(co(co(T,2,i),4,j),h,3) for j in range(3)] for i in (0,1)]
 cs=[sm(mul(a[i],b[j],h),mul(a[j],b[i],h),h,-1) for i,j in ((0,1),(0,2),(1,2))];g=cs[0]
 for z in cs[1:]:g=hgcd(g,z,h)
 return g,a,b
@lru_cache(None)
def src():
 fl,gs,oo=form();S,T,D,Q6,D4=oo;aaa,bb,ccc=(co(D,4,i) for i in (2,1,0));dd0,ee,ff=(co(Q6,4,i) for i in (2,1,0));P6=rd(rd(aaa*ff-ccc*dd0)**2-rd(aaa*ee-bb*dd0)*rd(bb*ff-ccc*ee));return fl,dict(gs),(S,T),P6
def clean(ff,qs,tag):
 f=QP(ff);z,gs,(S,T),RR=src()
 if tag=='d':G=cc(gs['d'],f,3)
 elif tag=='H':G=cc(gs['H'],f,3)
 else:G,a,b=for_tz(T,f);print('true T rank-loss original p grade',f.degree(),len(G)-1,flush=True)
 assert G;G=mon(G,f);out=[]
 for i,q in enumerate(qs):
  aa=nt(q,f,3);v,ee=sat(aa,G,f);print('original p norm and exact guard quotient',f.degree(),tag,i,len(aa)-1,ee,len(v)-1,flush=True)
  out.append(v)
  if i>=2:break
 return G,out
def smode(z,mod,uu,tt,axis,pv=None):
 d={}
 for (i,j,r,p,x),a in z.to_dict().items():
  assert x==0
  sc=pow(uu,i,mod)*pow(tt,j,mod)%mod*int(a.p)*pow(int(a.q),-1,mod)%mod
  if axis==3:assert r==0;k=p
  else:k=r;sc=sc*pow(pv,p,mod)%mod
  d[k]=(d.get(k,0)+sc)%mod
 return nmod_poly([d.get(i,0) for i in range(1+max(d.keys(),default=-1))],mod)
def pt_6(m,uu,tt):
 z,gs,(S,T),RR=src();C=nmod_mpoly_ctx.get(('r','p'),m);rr=[]
 for zz in (z[0],RR):
  cf={}
  for (i,j,r,p,x),a in zz.to_dict().items():sc=pow(uu,i,m)*pow(tt,j,m)%m*int(a.p)*pow(int(a.q),-1,m)%m;cf[r,p]=(cf.get((r,p),0)+sc)%m
  q=C.from_dict(cf);assert q.degrees()[0]==zz.degrees()[2];rr.append(q)
 w=rr[0].resultant(rr[1],0);return nmod_poly([w.to_dict().get((0,j),0) for j in range(w.degrees()[1]+1)],m)
def ko(q,m,tt):
 def elem(z):return sum((int(v.p)*pow(int(v.q),-1,m)%m*pow(tt,j,m) for j,v in enumerate(z.coeffs())),0)%m
 return nmod_poly([elem(z) for z in q],m)

def atu(z,h,p0,ui):
 ds=z.to_dict();assert all(v[-1]==0 for v in ds);out=[]
 for j in range(z.degrees()[2]+1):
  rv=QP([])
  for k in reversed(range(z.degrees()[3]+1)):
   pay=[ds.get((ui,t,j,k,0),0) for t in range(z.degrees()[1]+1)];rv=(rv*p0+QP(pay))%h
  out.append(rv)
 return tr(out)
