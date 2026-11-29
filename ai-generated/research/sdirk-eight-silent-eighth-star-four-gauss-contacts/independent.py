"""Fresh split-prime replay from numerical-in-Fp physical heads and signed
tail interpolation; no import of a symbolic pencil, graph, or eliminant."""
from flint import nmod_poly,nmod_mpoly_ctx
from hashlib import sha256
from itertools import combinations
from functools import lru_cache
p,t,u=1783,79,191
iv=lambda v:pow(int(v)%p,-1,p)
def P(cs):return nmod_poly([int(v)%p for v in cs],p)
Z=P([0,1]);L4=P([iv(70),-2*iv(7),9*iv(7),-2,1]);L3=P([-iv(20),3*iv(5),-3*iv(2),1])
A,B=(2+2*t)%p,(2-2*t)%p;ha,hb=(A-1)*iv(2)%p,(B-1)*iv(2)%p;k=(1+2*u-u*u)%p
HH=lambda y:(6-18*y+9*y*y-y**3)*iv(8)%p
def prod(v):
 o=1
 for z in v:o=o*z%p
 return o
def van(xs):return prod(xs[j]-xs[i] for i,j in combinations(range(len(xs)),2))
@lru_cache(None)
def basis(xs):
 bs=[]
 for i,e in enumerate(xs):
  f=P([1])
  for j,v in enumerate(xs):
   if i!=j:f*=Z-v
  bs.append(f*iv(f(e)))
 return bs
def interp(xs,vs):return sum((f*int(w) for f,w in zip(basis(tuple(xs)),vs)),P([]))
def assemble(g,s):
 a,b,q=g*A%p,g*B%p,g*s%p;y=(3*s-1)*iv(2)%p;q5=g*y%p;x=(1-g)%p;c=(x-g*u)%p
 heads=(a,b,q);h=(ha,hb,HH(s));five=(*heads,c,x);four=(*heads,x)
 if len(set((*five,q5)))!=6 or not h[2]:return
 Dlt=g*g*(B-A)*(s-A)*(s-B)*h[2]%p
 # Direct solving of both normalized literal fifth-tap reads at amplitudes 0,1:
 eval4=lambda y:int(L4(g*y%p))
 LL=interp((A,B),[eval4(A)*iv(ha),eval4(B)*iv(hb)])
 Lg=(eval4(s)-int(LL(s))*h[2])*iv((s-A)*(s-B))%p
 Lh=interp((A,B),(1,1))
 mu=lambda h5:(y-1-2*h5,y*y*iv(2)-y-2*h5,y**3*iv(3)-y*y-4*h5*iv(3))
 def read(h5):
  m0,m1,m2=mu(h5);qs=[]
  for aa,bb,cc in ((A,B,s),(B,s,A),(s,A,B)):
   qs.append((m2-(bb+cc)*m1+bb*cc*m0)*iv((aa-bb)*(aa-cc))%p)
  return (Lg*(h5+sum(v*hh for v,hh in zip(qs,h))-int(Lh(y))*h5)-iv(4)*(eval4(y)-int(LL(y))*h5))%p
 cn=read(0);en=4*(read(1)-cn)%p;mn=-4*cn%p
 samples=[]
 for z0 in (0,1,2,3):
  cols=[];ds=(*[Dlt*iv(v)%p for v in h],z0)
  for S in (Z*L4,-L4,L3):
   F=interp(heads,[(Dlt*int(S(e))*iv(w))%p for e,w in zip(heads,h)])
   f1=int(F(x))-z0*int(S(x));f2=k*int(F(c))-2*z0*int(S(c))
   V5=van(five);coeff=[V5*iv(prod(e-f for j,f in enumerate(five) if j!=i))*int(L4(e))%p for i,e in enumerate(five)]
   f3=sum(k*k*coeff[i]*ds[i]**2*int(S(e)) for i,e in enumerate(heads))+z0*(2*k*coeff[3]*int(F(c))+k*k*coeff[4]*int(F(x)))
   V=van(four);R=interp(four,[-d*d*int(S(e))*int(L4(e)) for e,d in zip(four,ds)])
   dp=lambda e:int(S(e))*int(L4.derivative()(e))-int(S.derivative()(e))*int(L4(e))
   f4=V*(k*k*int(R.derivative()(c))-4*int(R.derivative()(x))+4*z0*z0*(dp(c)-dp(x))+4*z0*(k*int(F.derivative()(c))*int(L4(c))-2*int(F.derivative()(x))*int(L4(x))))
   f5=mn*int(F(q5))-Dlt*en*int(S(q5))
   cols.append(tuple(v%p for v in (f1,f2,f3,f4,f5)))
  samples.append(cols)
 ret=[]
 for i,n in enumerate((1,1,1,2,0)):
  row=[]
  for j in range(3):
   vv=[r[j][i] for r in samples];ps=interp(tuple(range(n+1)),vv[:n+1]);assert all(int(ps(k))==w for k,w in enumerate(vv));row.append(ps)
  ret.append(row)
 return ret
C=nmod_mpoly_ctx.get(('s','z'),p);S,V=C.gens()
def sp(g):
 ss=[];grid=[]
 for s in range(p):
  r=assemble(g,s)
  if not r:continue
  ss.append(s);grid.append(r)
  if len(ss)==31:break
 rows=[]
 for j,n in enumerate((1,1,1,2,0)):
  row=[]
  for l in range(3):
   vs={}
   for k0 in range(n+1):
    v=[int(r[j][l][k0]) for r in grid];h=interp(tuple(ss[:-2]),v[:-2]);assert all(int(h(s))==w for s,w in zip(ss,v))
    for a,z in enumerate(h.coeffs()):vs[a,k0]=int(z)
   row.append(C.from_dict(vs))
  rows.append(row)
 return rows
def det(A,B,D):return sum((A[i]*(B[(i+1)%3]*D[(i+2)%3]-B[(i+2)%3]*D[(i+1)%3]) for i in range(3)),C.constant(0))
def fixed(a,b,m,n):
 d,e=a.degrees()[1],b.degrees()[1]
 if min(d,e)<0 or (d<m and e<n):return C.constant(0)
 assert d<=m and e<=n
 v=a.resultant(b,1)
 def lc(f,i):return C.from_dict({(k[0],0):v for k,v in f.to_dict().items() if k[1]==i})
 if d<m:v*=((-1)**n*lc(b,e))**(m-d)
 if e<n:v*=lc(a,d)**(n-e)
 return v
def un(f):return P([f.to_dict().get((i,0),0) for i in range(f.degrees()[0]+1)])
def replay(g):
 rows=sp(g);a=g*A%p;b=g*B%p;q=g*S;y=(3*S-1)*iv(2);q5=g*y;x=1-g;c=x-g*u;H=(6-18*S+9*S*S-S**3)*iv(8)
 units=(g,S-A,S-B,x-a,x-b,c-a,c-b,x-q,c-q,y-A,y-B,y-S,x-q5,c-q5,H,V)
 def divide(f,pows):
  for k,n in zip(units,pows):
   if not n:continue
   if isinstance(k,int):f=f*iv(k**n)
   else:
    f,r=divmod(f,k**n);assert not r
  return f
 raw={t:det(*(rows[j] for j in t)) for t in combinations(range(5),3)}
 a0=divide(raw[0,2,4],(6,3,3,1,1,0,0,1,0,1,1,1,0,0,1))
 b0=divide(raw[1,2,4],(6,3,3,0,0,1,1,0,1,1,1,1,0,0,1))
 a1=divide(raw[0,1,2],(4,2,2,1,1,1,1,1,1))
 b1=divide(raw[0,1,4],(3,1,1,0,0,0,0,0,0,1,1,1))
 h=un(divide(fixed(a0,b0,2,2),(10,4,4,1,1,1,1,1,1,0,0,0,0,0,1)))
 l=un(divide(fixed(a1,b1,3,2),(7,6,6,1,1,1,1,1,1,0,0,0,0,0,4)))
 assert (h.degree(),l.degree())==(35,29)
 aux=[l];zdeg=(1,1,1,2,0)
 for tag in combinations(range(5),3):
  if tag!=(0,1,2):aux.append(un(fixed(a1,raw[tag],3,sum(zdeg[i] for i in tag))))
 for k1 in range(1,p):
  b=sum((x*pow(k1,i,p) for i,x in enumerate(aux)),P([]))%h
  d,U,V0=h.xgcd(b)
  if d==1:break
 assert U*h+V0*b==1
 return [[int(v) for v in pp.coeffs()] for pp in (h,b,U,V0)]
def main():
 al=[a for a in range(p) if not L4(a)];assert len(al)==4
 M=[]
 for side in ('c2','c3','c9','c10'):
  for v in al:
   g= v*iv(A) if side=='c2' else v*iv(B) if side=='c3' else (1-v)*iv(1+u) if side=='c9' else 1-v
   M.append(replay(g%p))
 disp='|'.join(';'.join(','.join(map(str,f)) for f in seq) for seq in M)
 print('Direct literal star, four actual head/terminal Gauss contacts, all four roots, p=1783 t=79 u=191.')
 print('Every local pencil reconstructed from 31 fourth-clock values and 4 terminal-ratio evaluations; exact full 35/29 degrees; gcd 1 in 16/16.')
 print('all 16 complete component digests',sha256(disp.encode()).hexdigest())
if __name__=='__main__':main()
