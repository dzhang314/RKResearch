"""Independent actual-stage slopes and literal seven-site signed square sums, with the double omitted."""
from physical import *
import importlib.util
spec=importlib.util.spec_from_file_location('five_lit',R/'sdirk-eight-undetected-five-active-silent-fifth-eighth/direct.py');L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
def early(K,V,fr,tag,v,s):
 A=K(2+2*v);B=K(2-2*v if fr=='star' else 3+4*v);m=K(0) if fr=='star' else K(1+6*v)/2;ha=(A-1)/2;hb=(B-1-m)/2;X=V.gen();nd=[A,B,s]
 def h4(z):
  def residual(h):
   f,e,d=L.ord3(z,h);return d-(A+B)*e+A*B*f
  a=residual(K(0));return -a/(residual(K(1))-a)
 hs=h4(s);hh=[ha,hb,hs];idx={'Second':0,'Third':1,'Fourth':2}[tag];y=nd[idx];e2=(s-A)*(s-B);assert not e2.is_zero()
 lA=L.ips(X,[A,B],[K(1),(hb+m*ha)/hb]);lT=L.ips(X,[A,B],[(A**3-A**4/4+2*ha)/ha,(B**3-B**4/4+2*hb+m*A**3)/hb]);a,t=L.literal(K,X,[A,B],[ha,hb],s,hs);ra=(a-lA(s)*hs)/e2;rt=(t-lT(s)*hs)/e2
 def row(h):
  a,t=L.literal(K,X,nd,hh,y,h);return a-lA(y)*h,t-lT(y)*h
 a0,t0=row(K(0));a1,t1=row(K(1));ap,tp=a1-a0,t1-t0
 def vals(g):
  lf=lambda z:L.leg(g*z)[0];li=L.ips(X,[A,B],[lf(A)/ha,lf(B)/hb]);d=(lf(s)-hs*li(s))/e2
  def true(h):
   a,t=row(h);p=lf(y)-li(y)*h;return d*a-ra*p,d*t-rt*p
  assert all(q.is_zero() for q in true(hh[idx]))
  E=d*ap+ra*li(y);T=d*tp+rt*li(y);F=[b-a for a,b in zip(true(K(0)),true(K(1)))];assert F==[E,T]
  return E,T
 return rt*ap-ra*tp,vals
def recj(fr,tag,p,v,u):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);A=K(2+2*v);B=K(2-2*v if fr=='star' else 3+4*v);deg=1 if fr=='star' else (2 if tag=='Fourth' else 3)
 s=[K(i) for i in range(19) if K(i) not in (A,B)][:deg+4];js=[early(K,W,fr,tag,v,q)[0] for q in s];p0=L.ips(W.gen(),s[:deg+1],js[:deg+1]);assert p0.degree()==deg and all(p0(q)==z for q,z in zip(s,js));out=nmod_poly(list(map(int,p0.coeffs())),p);assert out==un(mod(original(fr,tag)[0],p,v,u),1);return out
def raw(fr,tag,p,v,u,K,W,s):
 j,vals=early(K,W,fr,tag,v,s);assert j.is_zero();gs=[K(i) for i in range(8)];vs=[vals(g) for g in gs];out=[L.ips(W.gen(),gs[:5],[v[i] for v in vs[:5]]) for i in (0,1)];assert all([x(g) for x in out]==list(z) for g,z in zip(gs,vs));assert tuple(out)==standard(fr,tag,p,v,u,K,W,s);return out
def phys(fr,tag,p,v,u,K,W,g,s):
 U=W.gen();a=K(2+2*v);b=K(2-2*v if fr=='star' else 3+4*v);m=K(0) if fr=='star' else K(1+6*v)/2;ha,hb=(a-1)/2,(b-1-m)/2;sub=[g*a,g*b,g*s,1-g*(1+u),1-g];ii={'Second':0,'Third':1,'Fourth':2}[tag];d=sub[ii];k=K(1+2*u-u*u)
 def mh(h):
  s0,s1,s2=L.ord3(s,h);return s2-(a+b)*s1+a*b*s0
 hs=-mh(K(0))/(mh(K(1))-mh(K(0)));h=[ha,hb,hs];j0,j1=[i for i in range(3) if i!=ii]
 weights=[41,216,27,272,27,216,41];quads=lambda F:[F(i)/6 for i in range(7)]
 def integ(F,f):return sum((w*f(x) for w,x in zip(weights,quads(F))),F(0))/840
 assert all(integ(K,lambda x:x**j)==K(1)/(j+1) for j in range(8))
 def mask(F,ns,z):return L.prod(F(1),[z-v for v in ns])
 M=[integ(K,lambda x:x**j*mask(K,sub,x)) for j in range(3)];assert not (M[0]*M[2]-M[1]**2).is_zero()
 def co(t):
  if not M[1].is_zero():return (-(M[2]+t*M[0])/M[1],t)
  return (t,-(M[2]+t*M[1])/M[0])
 def read(t):
  j,l=co(t);w0=[]
  for i,e in enumerate(sub):
   rest=sub[:i]+sub[i+1:];w0.append(integ(K,lambda x:mask(K,rest,x)*(x*x+j*x+l)))
  V=L.ips(U,[sub[j0],sub[j1]],[h[j0]*w0[j0],h[j1]*w0[j1]])
  return 2*V(sub[3])*w0[4]-k*V(sub[4])*w0[3],V
 vs=[K(i) for i in range(5)];rv=[read(x)[0] for x in vs];gap=L.ips(U,vs[:3],rv[:3]);assert gap.degree()==2 and all(gap(x)==y for x,y in zip(vs,rv))
 for ft,e in factors(gap):
  F,V,ip,t=extend(K,W,ft);A0=ip(M[0]);A1=ip(M[1]);A2=ip(M[2])
  if not A1.is_zero():a1=-(A2+t*A0)/A1;a0=t
  else:a1=t;a0=-(A2+t*A1)/A0
  Y=V.gen();miss=Y**2+a1*Y+a0;fj,ex=factors(miss)[0];S,P,jp,rr=extend(F,V,fj);zz=-jp(a1)-rr;up=lambda z:jp(ip(z));nodes=list(map(up,sub))+[rr,zz];DD=up(d);x=P.gen();bc=[];pr=[]
  for i,ei in enumerate(nodes):
   rest=nodes[:i]+nodes[i+1:];den=mask(S,rest,ei);assert not den.is_zero();pr.append(den);bc.append(integ(S,lambda z:mask(S,rest,z))/den)
  assert all(sum((b*z**j for b,z in zip(bc,nodes)),S(0))==S(1)/(j+1) for j in range(8))
  vb=L.ips(x,[nodes[j0],nodes[j1]],[up(h[j0])*bc[j0]*pr[j0],up(h[j1])*bc[j1]*pr[j1]])
  singles=[j for j in range(7) if j!=ii];hh={j:vb(nodes[j])/(bc[j]*pr[j]) for j in singles};assert all(not bc[j].is_zero() for j in singles) and 2*hh[3]==up(k)*hh[4]
  vv=sum((bc[j]*(nodes[j]-DD)*hh[j]**2 for j in singles),S(0));assert not vv.is_zero()
 return 1
if __name__=='__main__':
 for p,v,u in ((5023,849,3020),(65521,181,34073)):
  for fr in ('star','arithmetic'):
   for w in (v,p-v):
    for tag in ('Second','Third','Fourth'):
     j=recj(fr,tag,p,w,u);run(fr,tag,p,w,u,raw,phys,j);print('literal-equal earlier reading and actual unit-amplitude slopes; direct six singleton original mass-square sum',fr,tag,p,w,u,flush=True)
