from arith_source import *
from projection import back,top,qmod,uni
from sections import Section
import sympy as sy
def sym(f):
 K=sy.QQ.algebraic_field(sy.sqrt(2));P={}
 for (i,w,j,s,t),z in f.to_dict().items():
  assert i==w==s==0;x=sy.QQ(int(z.p),int(z.q)*(2 if t else 1));y=K([x,0]) if t else K([x]);P[(j,)]=P.get((j,),K.zero)+y
 return sy.Poly.from_dict(P,sy.Symbol('g'),domain=K)
@lru_cache(None)
def small(fr):
 S=fourth(fr);T,F,U,E,vs=rawsource(fr);p0=sym(top(S,3)).gcd(sym(top(E,3)))
 out=[('g',g),('Q21',vs['q21']),('Q4',vs['q4'])]
 for j,(q,n) in enumerate(p0.factor_list()[1]):
  if q.degree()==1 and q.as_expr()==sy.Symbol('g'):continue
  out.append(('I'+str(j),back(q)))
 print('arith original leading s gcd factors',fr,[(q.degree(),n,str(q.as_expr())[:135]) for q,n in p0.factor_list()[1]],flush=True);return out

@lru_cache(None)
def core(fr):
 Z=diagonal(fr);seq=small(fr);rules={'g':232 if fr else 172,'Q21':20,'Q4':48,'I1':6 if fr else 3,'I2':3}
 for nm,q in seq:
  f=primitive(q);pow0=one
  for _ in range(rules[nm]):pow0=can(pow0*f)
  Z=primitive(div(Z,pow0));print('original retained arithmetic diagonal factors',fr,nm,rules[nm],Z.degrees(),flush=True)
 assert Z.degrees()[2]==(1695 if fr else 1776);return Z
def subfields(fr):
 S=fourth(fr);E=rawsource(fr)[3];vs=rawsource(fr)[4]
 for nm,q in small(fr):
  if nm=='g':continue
  poly=sym(q);assert [(f.degree(),i) for f,i in poly.factor_list()[1]]==[(q.degrees()[2],1)]
  F=Section(q);a,b=F.cv(S),F.cv(E);da,db=len(a)-1,len(b)-1
  if nm=='Q21':
   D,N=F.cv(vs['den']),F.cv(vs['num']);dd=F.gcd(D,N);z=-dd[0];assert len(dd)==2 and dd[1]==1
   def at(v):
    t=qp([])
    for c in v[::-1]:t=(t*z+c)%F.Q
    return t
   for pol in [a,b]:assert not at(pol) and not at([h*i for i,h in enumerate(pol) if i])
   deg=2;assert (da,db)==(42,11)
  elif nm=='Q4':
   su=F.cv(vs['sig']);f=F.gcd(su,b);assert len(f)==3
   d=[qp([])]*(2*len(f)-1)
   for j,x in enumerate(f):
    for k,y in enumerate(f):d[j+k]=(d[j+k]+x*y)%F.Q
   assert not F.rem(a,d) and not F.rem(b,d);deg=4;assert (da,db)==(37,11)
  elif nm=='I1':
   su=F.cv(vs['sig']);d=F.gcd(F.gcd(a,su),b);assert len(d)==2;deg=1;assert (da,db)==(40,8 if fr else 10)
  else:
   assert nm=='I2' and fr and (da,db)==(41,8);deg=0
  p=30119;v0=4375;cs=uni(qmod(q,p,v0));ggs=sorted([(int(g),n) for g,n in cs.roots()]);assert ggs and cs.degree()==q.degrees()[2]
  for gg,n0 in ggs:
   assert n0==1
   def aspol(Q):
    dd=Q.to_dict();return nmod_poly([sum(int(c)*pow(gg,j,p) for (j,k),c in dd.items() if k==i)%p for i in range(Q.degrees()[1]+1)],p)
   j,k=map(lambda el:aspol(qmod(el,p,v0)),(S,E));assert (j.degree(),k.degree(),j.gcd(k).degree())==(da,db,deg)
  print('original retained arithmetic field: fourth finite gcd',fr,nm,F.Q.degree(),da,db,deg,flush=True)
def direct_projection(p,vv,fr):
 T,F,_,E,vs=rawsource(fr);conv=lambda z:modbase(intbasis(z),p,2*vv);r=conv(T).resultant(conv(F),0);sig=conv(vs['sig']);g0=r.context().gen(1);r,b=divmod(r,g0**34*sig**5);assert not b
 K=nmod_mpoly_ctx.get(('g','s'),p);S=K.from_dict({(j,k):a for (i,j,k),a in r.to_dict().items()});Em=qmod(E,p,vv);G=uni(S.resultant(Em,1));h=G
 def lead(q):
  z=q.to_dict();j=q.degrees()[1];return nmod_poly([int(z.get((k,j),0)) for k in range(q.degrees()[0]+1)],p)
 cuts=[nmod_poly([0,1],p),uni(qmod(vs['q21'],p,vv)),uni(qmod(vs['q4'],p,vv)),lead(S).gcd(lead(Em))]
 for d in cuts:
  while (q:=h.gcd(d)).degree()>0:h=h//q
 assert G.degree()==2569 and h.degree()==(1695 if fr else 1776);return S,Em,h
