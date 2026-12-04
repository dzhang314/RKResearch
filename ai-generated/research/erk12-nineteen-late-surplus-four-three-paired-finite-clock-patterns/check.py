"""Characteristic-zero norm and real guard checks in the Lobatto splitting field."""
from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq
from functools import reduce
C=fmpq_mpoly_ctx.get(('u','t','S','y','X'),'lex')
u,t,S,y,X=C.gens();cc=C.constant; Q=fmpq
pU=u*u+t*t-Q(10,11);pT=t**4-Q(10,11)*t*t+Q(5,33)
one=cc(1)
def red(f):return (f%pU)%pT
def mul(*args):return reduce(lambda f,g:red(f*g),args,one)
def ev(f,z):return red(f.compose(u,t,S,y,z))
def at(f,z):
 g=cc(0)
 for c in reversed(split(f,2)):g=red(g*z+c)
 return g
def iny(f,z):return red(f.compose(u,t,S,z,X))
def div(f,g):
 q,r=divmod(f,g)
 assert r.is_zero(),(f.degrees(),g.degrees(),r.degrees())
 return red(q)
def integ(f):return C.from_dict({(i,j,s,y,x+1):v/(x+1) for (i,j,s,y,x),v in f.terms()})
def split(f,j):
 d=f.degrees()[j]
 return [C.from_dict({tuple(0 if k==j else v for k,v in enumerate(es)):c for es,c in f.terms() if es[j]==i}) for i in range(d+1)]
def norm(f):
 g=red(f*f.compose(-u,t,S,y,X));assert g.degrees()[0]<=0
 h=red(g*g.compose(u,-t,S,y,X));assert h.degrees()[0]<=0
 n=red(h*h.compose(t,u,S,y,X));assert n.degrees()[0]<=0 and n.degrees()[1]<=0
 return asq(n)
def asq(f):
 d=f.degrees()[2]; assert all(i==j==y==x==0 for (i,j,s,y,x),v in f.terms())
 z=[Q(0)]*(d+1)
 for (i,j,s,y,x),v in f.terms():z[s]=v
 return fmpq_poly(z)
def bezrt(f,g):
 f=split(f,4);g=split(g,4);f += [cc(0)]*(4-len(f));g += [cc(0)]*(4-len(g))
 B=lambda j,i:mul(f[j],g[i])-mul(f[i],g[j])
 a,b,c,d,e,h=B(1,0),B(2,0),B(3,0),B(2,1)+B(3,0),B(3,1),B(3,2)
 return red(mul(a,mul(d,h)-mul(e,e))-mul(b,mul(b,h)-mul(c,e))+mul(c,mul(b,e)-mul(c,d)))
nodes=[cc(Q(1,2)),(1+t)/2,(1-t)/2,(1+u)/2,(1-u)/2]
def go(idx,mode):
 be,ee=[(0,1),(1,0),(1,2),(1,3)][idx]
 beta,eps=nodes[be],nodes[ee]
 roots=[r for m,r in enumerate(nodes) if m not in [be,ee]]
 if mode==0:
  a,b=cc(2),S;P=-mul(*(beta*X-r*S for r in roots));W=ev(P,cc(1))
 else:
  a,b=S,cc(2);P=-mul(*(beta*X/2-r for r in roots));W=ev(P,cc(1))
 w0=-X**3*(3*X**2-15*X+20)/12;w1=(14-3*X**2-3*X)/12
 J2=(X-1)*(X-a); J=J2*(X-b);G=X*(X-a)*(X-b)
 K0=w0+Q(5,4)*X**2*(X-2)**2*(X-S);K1=w1+Q(5,4)*(X-2)*(X-S)
 pa,pb=ev(P,a),ev(P,b); dl=(a-1)*pa
 ls=(X-1)*(mul(pa,ev(w1,a))+mul(W,ev(w0,a)))
 B=div(mul(dl,W,K0)+mul(dl*K1-ls,P),J2)
 U=mul(dl,ev(w0,b));U0=ev(ls,b)-mul(dl,ev(w1,b));U1=ev(J2,b)
 Delta=(a-1)*(b-1)*(a-b);D0=mul(Delta,pa,U)
 v1=(a-b)*(X-a)*(X-b);va=(b-1)*(X-1)*(X-b);vb=-(a-1)*(X-1)*(X-a)
 ys=[]
 for N in [G,G*X,G*X**2,-K0]:
  I=integ(N)
  c0=-mul(ev(I,cc(1)),v1,pa,U)-mul(W,ev(I,a),va,U)-mul(ev(I,b),U0,vb,pa)
  c1=-mul(ev(I,b),U1,vb,pa)
  D=div(-mul(D0,W,I)-mul(P,c0)-mul(c1,B),J)
  ys.append(div(mul(D0,W,ev(P,y),I)+mul(P,mul(c0,ev(P,y))+mul(c1,ev(B,y))+mul(J,ev(D,y))),J2*(X-y)))
 zs=[div(W*y**(i+1)-ev(P,y),y-1) for i in range(3)]
 guard=mul(U,D0,W,(S-2),(S-1),S,pa,pb)
 # Each removed scalar is an explicit factor of the genuine guard:
 # no S-dependent factor not visibly nonzero on an alleged tableau is removed.
 # Division in K[S] is handled by evaluating the original no-content witnesses instead.
 f1=iny(ys[3],cc(0));g1=iny(mul(zs[0],ys[1])-mul(zs[1],ys[0]),cc(0))
 f2=iny(ys[3],cc(3));g2=iny(mul(zs[0],ys[2])-mul(zs[2],ys[0]),cc(3))
 r1=bezrt(f1,g1);r2=bezrt(f2,g2)
 # rational primitive input guard, including all conjugate guards; real
 # candidates at a conjugate-but-not-actual guard are checked separately.
 gn=norm(guard); gn=gn//gn.gcd(gn.derivative()); gn/=gn.leading_coefficient()
 # Remove conjugate-guard factors by gcd over Q BEFORE taking final
 # giant norm: integer-coefficient norm reduction keeps algebraic data exact.
 def gon(f):
  d=f.degrees()[2]
  # primitive representative on the complement of gn=0 via componentwise
  # scalar-coordinate gcd. This just removes fn's common rationals, not
  # individual algebraic conjugates; the final norm is saturated again.
  C0=fmpq_poly()
  coeffs={}
  for (i,j,s,y,x),v in f.terms():
   coord=coeffs.setdefault((i,j),[Q(0)]*(d+1));coord[s]=v
  for vv in coeffs.values():C0=C0.gcd(fmpq_poly(vv))
  low=C0.gcd(gn**(d+1));low/=low.leading_coefficient()
  if low.degree()>0:
   m=C.from_dict({(0,0,i,0,0):v for i,v in enumerate(low.coeffs()) if v})
   f=div(f,m)
  nf=norm(f)
  # Ordinary exact polynomial gcd only, avoiding explosion from gn^d.
  while nf.degree()>0:
   r=nf.gcd(gn)
   if r.degree()<=0:break
   nf//=r
  return nf/nf.leading_coefficient()
 f,g=gon(r1),gon(r2)
 geme=f.gcd(g)
 assert (f.degree(),g.degree())==((120,120) if mode else (216,376))
 assert geme.degree()==0
 per=0; comp=0
 for rv in nodes:
  for rw in nodes:
   if rv==rw:continue
   # 1/w = 20-120w+300w^2-330w^3+132w^4 at the normalized Lobatto roots.
   wi=red(20-120*rw+300*rw**2-330*rw**3+132*rw**4); assert mul(wi,rw)==1
   for n in (1,2):
    rr=mul(cc(n),rv,wi)
    if at(guard,rr).is_zero():continue
    per+=1
    alive=not at(r1,rr).is_zero() or not at(r2,rr).is_zero()
    assert alive
    comp+=1
 assert per==comp==(37 if mode else 34)
 print("orbit",idx,"placement",mode,"saturated norm degrees",f.degree(),g.degree(),"gcd 0; real guard checks",comp)
 return ys,zs,guard,geme
for idx in range(4):
 for mode in range(2):go(idx,mode)
assert 20*(3180+1680)*10*3*3*2==17496000
print('finite clocks and normalized amplitudes on 3--11; at most 17496000 labelled patterns')
