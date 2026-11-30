"""Original polynomial chart split over each irreducible rational terminal field, never modular cancellation."""
from sym import *
from flint import fmpq_poly as P,fmpz_poly
from functools import lru_cache
@lru_cache(None)
def aux():
 U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;e=X*X-4*X+2;H=(6-18*X+9*X*X-X**3)/8;q=div(at(L,r)*C-at(C,r)*L,X-r);l0=2*(X-3)*L%e;l1=2*(X-3)*q%e;D=div(L-l0*H,e);W=div(q-l1*H,e);d0,d1,d2=[co(D,4,j) for j in range(3)];w0,w1,w2=[co(W,4,j) for j in range(3)]
 de=rd(d0*w2-d2*w0);bv=rd(co(l0,4,0)*co(l1,4,1)-co(l0,4,1)*co(l1,4,0));tl=rd((d0-d2*p)*co(l1,4,1)-(w0-w2*p)*co(l0,4,1));return de,bv,tl

def tr(a):
 a=a[:]
 while a and not a[-1]:a.pop()
 return a
def inv(a,h):
 g,u,v=a.xgcd(h);assert g.degree()==0;return (u/g[0])%h
def mul(a,b,h):
 z=[P([]) for j in range(max(0,len(a)+len(b)-1))]
 for i,x in enumerate(a):
  for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%h
 return tr(z)
def pd(a,b,h):
 a,b=tr(a),tr(b);assert b;qs=[P([]) for k in range(max(0,len(a)-len(b)+1))];u=inv(b[-1],h)
 while len(a)>=len(b):
  i=len(a)-len(b);c=(a[-1]*u)%h;qs[i]=c
  for j,s in enumerate(b):a[i+j]=(a[i+j]-c*s)%h
  a=tr(a)
 return tr(qs),a
def mon(a,h):return [(z*inv(a[-1],h))%h for z in a]
def gcd(a,b,h):
 a,b=tr(a),tr(b)
 while b:a,b=b,pd(a,b,h)[1]
 return mon(a,h)
def cv(z,h):
 d=z.to_dict();assert all(not(i or a or X) for i,t,r,a,X in d);vv=[]
 for j in range(z.degrees()[2]+1):vv.append(P([d.get((0,i,j,0,0),0) for i in range(z.degrees()[1]+1)])%h)
 return tr(vv)
def cvpt(z,h,r0,u0):
 # The scalar field element r0 lies in Q(t), whereas the cubic gap may specialize to any root;
 # treat each u-coordinate separately, so no inverse from the tensor product is ever required.
 ds=z.to_dict();ee=[{} for j in range(z.degrees()[3]+1)]
 for (u,t,r,p,x),v in ds.items():
  assert not x
  if u==u0:
   key=t,r;ee[p][key]=ee[p].get(key,Q(0))+v
 def ev(dic):
  j0=max((j for i,j in dic),default=-1);i0=max((i for i,j in dic),default=-1);a=P([])
  for j in reversed(range(j0+1)):a=(a*r0+P([dic.get((i,j),0) for i in range(i0+1)]))%h
  return a
 return tr([ev(d) for d in ee])
def split(q):
 h=P(q);(F,G,Z,H),*_=orig();K0,V0,T1=aux();f=mon(cv(F,h),h);k=gcd(f,cv(K0,h),h);b=gcd(f,cv(V0,h),h);fr,r=pd(f,k,h);assert not r and mul(fr,k,h)==f;bs=gcd(fr,b,h);rem,r0=pd(fr,bs,h);assert not r0 and mul(rem,bs,h)==fr
 print('original Q(t) factor split; degree, leading, F, false common quadratic, collinear affine, regular',h.degree(),int(h[h.degree()]),len(f)-1,len(k)-1,len(bs)-1,len(rem)-1,flush=True);r0=None;gg=None
 if len(bs)>1:
  assert len(bs)==2;r0=(-bs[0])%h;tg=cvpt(T1,h,r0,0);assert len(tg)==2;tg=mon(tg,h);gs=[cvpt(G,h,r0,j) for j in range(3)];gg=[]
  for a in gs:
   v,rr=pd(a,tg,h);assert not rr and a==mul(v,tg,h);gg.append(v)
  assert max(map(len,gg))==2;print('collinear actual reduced denominator linear coefficient is a true degree-one product exclusion, paid homogeneous rear divides it in each u coordinate; retained G grades',[len(x)-1 for x in gg],flush=True)
 return rem,r0,gg
def gap_chart(q):
 h=P(q);U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;E=X*X-4*X+2;H4=(6-18*X+9*X**2-X**3)/8;l=2*(X-3)*L%E;D=div(L-l*H4,E);d0,d2=[cv(co(D,4,j),h)[0] for j in (0,2)];p0=d0*inv(d2,h)%h
 k=1+2*u-u*u;met=rd(2*at(L,t-u)*at(l,t)-k*at(L,t)*at(l,t-u));f=[P([2]),P([-1]),P([-4]),P([1])];gs=[cv(co(met,0,i),h)[0] for i in range(3)];uactive=gcd(f,gs,h);un,r0=pd(f,uactive,h);assert not r0 and len(uactive)==2 and len(un)==3;ua=uactive[0]*(-1)%h;(_,G,*_),*_=orig();gp=[];dd=G.to_dict()
 for j in range(G.degrees()[2]+1):
  res=[]
  for l0 in range(G.degrees()[3]+1):
   poly=P([])
   for i in reversed(range(3)):poly=(poly*ua+P([dd.get((i,z,j,l0,0),0) for z in range(G.degrees()[1]+1)]))%h
   res.append(poly)
  r1,rr=pd(tr(res),[-p0,P([1])],h);assert not rr and mul(r1,[-p0,P([1])],h)==tr(res);gp.append(r1)
 print('original alternate monic-27 suffix split 1+2; true D(s) factor removes the false product from G at each marked-clock coefficient over the degree-one suffix',flush=True);return ua,un,gp
