"""Original fixed-diagonal Segres, elementary irreducibility, and pole-free cubic/cubic quartic fits."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import sys,json,hashlib
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as F,fmpz_mod_poly_ctx as PC,fq_default_ctx as FF,fq_default_poly_ctx as PP
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals'));import quartic as Q
def polynomials(n):
 T=ZZ.get(('g','u','v'));g,u,v=T.gens();raw,_=Q.m.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);S,rem=divmod(raw[0]*raw[3]-raw[1]*raw[2],168955354770571264*h**3);assert rem.is_zero()and S.degrees()==(42,18,18);G=Q.original();U=ZZ.get(('u','v'));R=[]
 for W in (S,G):
  mx=int(W.degrees()[0]);d={}
  for(i,j,k),v in W.to_dict().items():d[j,k]=d.get((j,k),0)+n**(mx-int(i))*v
  w=U.from_dict(d);R.append(w//w.content())
 return R
def full(H,n):
 p=H[0].resultant(H[1],1);d=p.to_dict();assert p.degrees()==(540,0);full=Z([d.get((i,0),0)for i in range(541)]);full=full//full.content();strict=full
 if n==6:strict,v=divmod(full,Z([-2,1])**4);assert v.is_zero()and strict(2)
 if strict.leading_coefficient()<0:strict=-strict
 assert strict.degree()=={4:540,6:536}[n];return strict
def pattern(f,p):
 r=F(list(map(int,f)),p);assert r.degree()==f.degree()and r.gcd(r.derivative()).is_one();fs=sorted(r.factor()[1],key=lambda z:(z[0].degree(),list(map(int,z[0]))));assert all(e==1 for h,e in fs);return [h for h,e in fs]
def prove_irreducible(f,n):
 primes={4:[1009,1013,1019,1021,1031,1033,1039],6:[1009,1019,1021,1033,1039]}[n];mask=(1<<(f.degree()+1))-1;data=[]
 for p in primes:
  li=sorted(q.degree()for q in pattern(f,p));a=1
  for k in li:a|=a<<k
  mask&=a;data.append([p,li]);print('degree pattern',p,li,'retained',mask.bit_count())
 assert mask==1+(1<<f.degree());return data
def address(K,phi):
 return K.gen()if phi.degree()>1 else K(-int(phi[0])*pow(int(phi[1]),-1,int(phi.modulus()))%int(phi.modulus()))
def opfield(phi,p):
 return FF(modulus=PC(p)(list(map(int,phi))),var='u')if phi.degree()>1 else FF(p,1)
def leg(X):return 70*X**4-140*X**3+90*X**2-20*X+1
def cubic(K,g,s,x,rev):
 P=PP(K);z=K(0);one=K(1);Y=P([0,1]);b=1+2*s-s*s;k=4*s-b*(2-s);j=4*s**3-12*s*s+3*s+2;d=[one,b,-b*j/k];sites=[one+i*s for i in range(3)]
 def quad(nodes,vals):
  b0=(vals[1]-vals[0])/(nodes[1]-nodes[0]);b1=((vals[2]-vals[1])/(nodes[2]-nodes[1])-b0)/(nodes[2]-nodes[0]);return vals[0]+b0*(Y-nodes[0])+b1*(Y-nodes[0])*(Y-nodes[1])
 D=quad(sites,d);P0=quad(sites,[leg(g*x)/z for x,z in zip(sites,d)]);phi=(Y-sites[0])*(Y-sites[1])*(Y-sites[2]);E,r=divmod(leg(g*Y)-D*P0,phi);assert r.is_zero() and E.degree()<=1
 V=(Y-1)/b-D[1]/2-D[2]*(1+Y+(Y-1)/b)/3;U=P([z]+[D[i]/(i+1)for i in range(3)])-D;kap=-2*s**3*(s-2)*(s-1)**2/(3*b*k*k);assert U-D*V==kap*phi
 num=E*V**2-kap*P0*V;den=kap*U;assert num.degree()<=3 and den.degree()<=3
 checks=[s,s-1,s-2,b,k,j,kap,phi(x),V(x),U(x),U(x)-D(x)*V(x),num(x),den(x)];assert all(not w.is_zero()for w in checks)
 B=num(x)/den(x);nodes=[1-g*w if rev else g*w for w in sites];dd=quad(nodes,d);pp=quad(nodes,[leg(w)/z for w,z in zip(nodes,d)]);return B,pp-B*dd,checks
def at(H,K,u):
 P=PP(K);return [P([sum((int(v)*u**int(i)for(i,k),v in w.to_dict().items()if k==j),K(0))for j in range(int(w.degrees()[1])+1)])for w in H]
def field(H,strict,n,p):
 ph=pattern(strict,p)[0];K=opfield(ph,p);U=address(K,ph);sg=pow(n,-1,p);g=K(sg);h,k=at(H,K,U);G,A,B=h.xgcd(k);assert A*h+B*k==G and h.degree()==18 and k.degree()==15 and G.degree()==1;v=-G[0]/G[1]
 co,M=Q.m.core(g,U,v);assert not co[0].is_zero();a,d=co[1]/co[0],co[2]/co[0];assert all((r[0]+r[1]*a+r[2]*d+r[3]*a*d).is_zero()for r in M)
 bf,af,F0=cubic(K,g,U,a/g,False);br,ar,F1=cubic(K,g,v,d/g,True);w=bf*ar**2-br*af**2;cc=[w[i]for i in range(5)];assert all(not q.is_zero()for q in cc)
 prod=reduce(lambda x,y:x*y,[h.leading_coefficient(),k.leading_coefficient(),co[0],*F0,*F1,*cc],K(1));enc=lambda t:list(map(int,t.to_list()))
 print('place',p,'u degree',ph.degree(),'opposite degrees 18/15, one linear gcd; original fourth pivot, all paid denominators and five coefficients nonzero')
 return dict(p=p,phi=list(map(int,ph)),v=enc(v),cl=[enc(a),enc(d)],coeffs=[enc(t)for t in cc],guardProduct=enc(prod))
def certify(d,n):
 H=polynomials(n);f=full(H,n);sha=hashlib.sha256(repr(list(map(int,f))).encode()).hexdigest();assert f.factor()[1]==[(f,1)];print('original strict degree',f.degree(),'full projection 540, removed physical factor (u-2)^'+str(4 if n==6 else 0),'; original coefficient digest',sha)
 degs=prove_irreducible(f,n);r=dict(n=n,sha=sha,partitions=degs,places=[field(H,f,n,p)for p in (1009,1013)]);target=d/'controls.json'
 if '--emit'in sys.argv:target.write_text(json.dumps(r,sort_keys=True,separators=(',',':'))+'\n')
 else:assert json.loads(target.read_text())==r
