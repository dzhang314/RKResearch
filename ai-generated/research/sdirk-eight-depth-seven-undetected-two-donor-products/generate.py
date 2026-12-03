"""Construct two literal, unsaturated donor sextics in each whole original clock algebra."""
import argparse,ast,contextlib,gzip,hashlib,importlib.util,io,json,math,re,sys
from pathlib import Path
from flint import fmpq_poly as Q
sys.set_int_max_str_digits(0)
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--output',type=Path);a=p.parse_args()
ai=a.repo/'ai-generated';src=ai/'lean/RKCert/ReviewedNative'
base=ai/'research/sdirk-eight-depth-seven-source-only-impossible/clockring.py'
spec=importlib.util.spec_from_file_location('true_clock',base);m=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(m)
records=[]
for d in (7,28):
 with contextlib.redirect_stdout(io.StringIO()):E,P,g,x,y,_,mod=m.field(d)
 z=E();one=E(1);ig=g.inverse();T=P([0,1]);V=P(2)-T
 def pt(v):
  den=math.lcm(int(v.a.denom()),int(v.b.denom()))
  return [den,list(map(int,v.a*den)),list(map(int,v.b*den))]
 def enc(s):return [pt(x) for x in s]
 def printpoly(q):return enc(q.c)
 def prod(s):return math.prod(s,start=P(1))
 def I(q):return q.integral()(one)
 def n(q,k):
  for _ in range(k):q=q.integral()-q*g
  return q
 def ipow(q,k):return I(q**k)
 def pk(poly,coef):return sum((poly[i]*c for i,c in enumerate(coef)),P())
 def monic(factors):
  # Ascending coefficients of a polynomial in the moment variable; the coefficients are polynomials in the free donor t.
  out=[P(1)]
  for root in factors:
   out=[(out[k-1] if k else P())-root*(out[k] if k<len(out) else P()) for k in range(1+len(out))]
  return out
 def bez(f,v):
  u,h=P(1),P();s,t=P(),P(1)
  while v:
   q,r=f.quo(v);f,v=v,r;u,h=h,u-q*h;s,t=t,s-q*t
  ik=f.c[-1].inverse();return f*ik,u*ik,s*ik
 j=(1-T)*ig-1;h=T*ig-1;hx=x*ig-1;X=(1-y)*ig-1;Z=3*X/2
 # r is the physical delayed column multiplied by (8!)^2, never normalized by its leading moment.
 e0=(T-x)*n(P(1),2);L=I(n(P(1),7));E0=I(n(e0,4));r=(e0*L-n(P(1),3)*E0)*E(40320**2)
 U=(h*h-2*h-1)*(h-hx)*(h-3*hx/2);uAt=U(1-g-g*T)
 M=[I(r*j**k) for k in range(5)];mom=[I(U*j**k) for k in range(5)];sq=[I(r*r*j**k) for k in range(2)]
 Y=[I(n(r*j**k,2))*ig**2 for k in range(2)]
 # Cross-check the preexisting native scalar phase reads at their actual unnormalized scale.
 raw=(src/f'SDIRK8DonorFitD{d}RData.lean').read_text()
 def native(key):
  a,b,c=re.search(r'^def v_'+key+r' : Form:=atom ([0-9]+) (\[[-0-9,]*\]) (\[[-0-9,]*\])$',raw,re.M).groups()
  return E(Q(ast.literal_eval(b))/(1+int(a)),Q(ast.literal_eval(c))/(1+int(a)))
 assert all(M[k]*g**k==native('m'+str(k)) for k in range(5))
 assert all(Y[k]*g**(2+k)==native('y'+str(k)) for k in range(2))
 C=[-I(U*(1+2*j-j*j)*j**k)/2 for k in range(2)];iz=(Z-X).inverse()
 split=lambda a,b:[(Z*a-b)*iz,(b-X*a)*iz]
 rho=split(*Y);eps=split(*C)
 for aa in [g,X,Z,Z-X,*rho,*eps]:assert aa*aa.inverse()==1
 fixed=[z,X,Z];F=prod(T-v for v in fixed);Fi=[prod(T-v for j,v in enumerate(fixed) if j!=i) for i in range(3)]
 den=[f(v) for f,v in zip(Fi,fixed)];B=[];D=[]
 for i in range(3):
  k=monic([T,V]+[P(q) for j,q in enumerate(fixed) if i!=j]);B.append(pk(M,k));D.append(pk(mom,k))
 lam=B[1]*(eps[0]/rho[0])-D[1]
 k0=(D[0]+lam).exact(B[0]);assert k0.degree()==0
 ratios=[k0.c[0],eps[0]/rho[0],eps[1]/rho[1]]
 assert all(D[i]+lam==B[i]*ratios[i] for i in range(3));assert lam.degree()<=2
 invs=[v.inverse() for v in ratios];rfix=[uAt(v)*inv for v,inv in zip(fixed,invs)]
 donor=monic([P(w) for w in fixed]+[V]);zu=pk(M,donor);zv=pk(mom,donor)+lam
 theta=F*(sq[1]-V*sq[0])+sum((Fi[i]*B[i]*(rfix[i]/den[i]) for i in range(3)),P())
 A=theta*zv-uAt*zu**2;B2=A(V)
 assert (zu.degree(),zv.degree(),theta.degree(),A.degree(),B2.degree())==(1,2,4,6,6)
 gcd,A0,B0=bez(A,B2);assert gcd==1 and A*A0+B2*B0==1
 assert A0.degree()<=5 and B0.degree()<=5
 row={'d':d,'ig':pt(ig),'r':printpoly(r),'Uj':printpoly(uAt),'M':enc(M),'V':enc(mom),'square':enc(sq),'Y':enc(Y),'C':enc(C),'fixed':enc(fixed),'rho':enc(rho),'eps':enc(eps),'inverses':enc([g.inverse(),X.inverse(),Z.inverse(),iz,*[s.inverse() for s in rho],*[s.inverse() for s in eps]]),'denInv':enc([v.inverse() for v in den]),'ratio':enc(ratios),'ratioInv':enc(invs),'rfix':enc(rfix),'mfix':[printpoly(v) for v in B],'vfix':[printpoly(v) for v in D],'lambda':printpoly(lam),'donorMu':printpoly(zu),'donorMass':printpoly(zv),'donorSquare':printpoly(theta),'P':printpoly(A),'reflect':printpoly(B2),'left':printpoly(A0),'right':printpoly(B0)}
 records.append(row);print('d',d,'actual jet scales, both order-paid U/jU tests, three original mass ratios, retained raw sextic degrees',A.degree(),B2.degree(),'exact Euclid cofactors',A0.degree(),B0.degree())
data=(json.dumps(records,separators=(',',':'),sort_keys=True)+'\n').encode()
print('two complete unsaturated donor identities',len(data),'bytes, SHA256',hashlib.sha256(data).hexdigest())
if a.output:
 with a.output.open('wb') as target:
  with gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=target) as f:f.write(data)
