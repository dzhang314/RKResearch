"""Independent physical fifth and signed 3x4/cofactor reconstruction, with scalar fixed Sylvesters."""
from marked import *
import importlib.util
sp=importlib.util.spec_from_file_location('fifth_literal',Path(__file__).resolve().parent.parent/'sdirk-eight-seven-ordinary-separate-eighth-no-fifth-double/direct.py');p5=importlib.util.module_from_spec(sp);sp.loader.exec_module(p5)
L=p5.L;full=p5.full;L0=p5.L0
from flint import nmod_mat
def raw(fr,p,v,u,K,W,t,s,y,i):
 u,t,s,y=map(K,(u,t,s,y));U=1+t;A=K(2+2*v);B=K(2-2*v if fr=='star' else 3+4*v);pp=[A,B,s,y,t-u,t];mask=[*pp,t-2*u]
 if U.is_zero() or any(a==b for a,b in itertools.combinations(mask,2)):return
 q=full(K,W,v,fr,1/U,*pp[:4])
 if q is None:return
 q0,hs,_,a0,ea,*_=q;wt=[41,216,27,272,27,216,41];mom=[[K(0),K(0)] for _ in range(7)]
 for j,w in enumerate(wt):
  x=K(j)/6;z=[U*x-h for h in pp]
  for ix in range(7):
   f=K(w)*L.prod(K(1),[h for k,h in enumerate(z) if k+1!=ix])/840;mom[ix][0]+=f;mom[ix][1]+=x*f
 m,n=mom[0];ww=[m*y0-n*x0 for x0,y0 in mom[1:]];a,b=[j for j in range(3) if j!=i];pa,pb=pp[a],pp[b];ga=pb-pa;E=(y-pa)*(y-pb);g=ga if b==2 else K(1);ha,hb=hs[a],hs[b];vv=[(pb-x)*ha*ww[a]+(x-pa)*hb*ww[b] for x in pp];kap=1+2*u-u*u;num,den=-U**4*a0,U**4*ea
 F=(ga*num*ww[3]-den*vv[3])/(U*E*g);T=(2*vv[4]*ww[5]-kap*vv[5]*ww[4])/(U*U*g);ls=[U**4*L.leg(z/U)[0] for z in pp];ks=[U**6*L0.kern(z/U,pp[i]/U) for z in pp]
 rows=[[ls[j],ks[j],-hs[j],-pp[j]*hs[j]] for j in (a,b)]+[[den*ls[3],den*ks[3],-num,-y*num]];c=[(-1)**j*L.det(K,[[x for k,x in enumerate(row) if k!=j] for row in rows]) for j in range(4)];B0=[c[0]*ls[j]+c[1]*ks[j] for j in (4,5)];V0=[c[2]+c[3]*pp[j] for j in (4,5)];S=ga*ha*hb*(2*B0[0]*V0[1]-kap*B0[1]*V0[0])/(E**2*g**3)
 C=-L.det(K,[[ls[j],ks[j],hs[j]*vv[j]] for j in (a,b)]+[[ga*ww[4]*ls[4],ga*ww[4]*ks[4],vv[4]**2]])/(U**2*g**3*(pp[4]-pa)*(pb-pp[4] if b==2 else pp[4]-pb))
 return list(map(int,(U**4*q0,F,T,S,C)))
def array(fr,p,v,u,i):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);R=nmod_mpoly_ctx.get(('t','s','y'),p);dd=[{} for _ in range(5)];xs=[];tabs=[];ip=L0.interp;ns=13 if i==2 else 14
 A=(2+2*v)%p;B=(2-2*v if fr=='star' else 3+4*v)%p
 for t in range(100):
  if t in [(e+j*u)%p for e in (A,B) for j in range(3)]:continue
  ys=[];zz=[]
  for s in range(100):
   if s in (A,B,t,(t-u)%p,(t-2*u)%p):continue
   zs=[];evs=[]
   for y in range(90):
    val=raw(fr,p,v,u,K,W,t,s,y,i)
    if val is None:continue
    evs.append(val);zs.append(y)
    if len(zs)==9:break
   if len(zs)!=9:continue
   pol=[ip(p,zs[:7],[z[k] for z in evs[:7]]) for k in range(5)];assert all([int(a(y)) for a in pol]==b for y,b in zip(zs[7:],evs[7:]));ys.append(s);zz.append(pol)
   if len(ys)==ns+2:break
  if len(ys)!=ns+2:continue
  vals=[[ip(p,ys[:ns],[int(z[k][j]) for z in zz[:ns]]) for j in range(7)] for k in range(5)];assert all(int(vals[k][j](s))==int(z[k][j]) for k in range(5) for j in range(7) for s,z in zip(ys[ns:],zz[ns:]));xs.append(t);tabs.append(vals)
  if len(xs)==32:break
 assert len(xs)==32
 for k,j,l in itertools.product(range(5),range(7),range(ns)):
  f=ip(p,xs[:30],[int(m[k][j][l]) for m in tabs[:30]]);assert all(int(f(t))==int(z[k][j][l]) for t,z in zip(xs[30:],tabs[30:]))
  for t,a in enumerate(f.coeffs()):
   if a:dd[k][t,l,j]=int(a)
 res=[R.from_dict(z) for z in dd];assert res==[modxyz(z,p,v,u) for z in marked(fr,i)];print('all five literal trivariate parents from physical fifth, actual mass and head minors',i+2,fr,p,v,u,flush=True);return res
def fastsyl(a,b,p):
 ea,eb=a.degrees()[1],b.degrees()[1];cap=a.degrees()[0]*eb+b.degrees()[0]*ea
 def coeff(z):
  ds=z.to_dict();return [nmod_poly([int(ds.get((t,s),0)) for t in range(z.degrees()[0]+1)],p) for s in range(z.degrees()[1],-1,-1)]
 x,y=coeff(a),coeff(b);vals=[]
 for t in range(cap+4):
  xx=[int(c(t)) for c in x];yy=[int(c(t)) for c in y];M=[[0]*j+xx+[0]*(eb-j-1) for j in range(eb)]+[[0]*j+yy+[0]*(ea-j-1) for j in range(ea)];vals.append(int(nmod_mat(M,p).det()))
 fact=[1];X=nmod_poly([0,1],p)
 for j in range(1,cap+1):fact.append(fact[-1]*j%p)
 nodes=[(X-j,nmod_poly([vals[j]*(-1)**(cap-j)*pow(fact[j]*fact[cap-j],-1,p)%p],p)) for j in range(cap+1)]
 while len(nodes)>1:
  nxt=[(a*b,c*b+d*a) for (a,c),(b,d) in zip(nodes[::2],nodes[1::2])];nodes=nxt+(nodes[-1:] if len(nodes)%2 else [])
 out=nodes[0][1];assert all(int(out(t))==vals[t] for t in range(cap+1,cap+4));return out
def prove(fr,p,v,u,i,pol,expected=None):
 q,*ls=pol;R=nmod_mpoly_ctx.get(('t','s'),p);th,x=R.gens();X=nmod_poly([0,1],p)
 def cy(z):return [R.from_dict({(t,s):a for (t,s,y),a in z.to_dict().items() if y==j}) for j in range(z.degrees()[2]+1)]
 m=cy(q);ds=[cy(z) for z in ls]
 if fr=='arithmetic':arr=[(fr,[p5.detbin(m[::-1],z[::-1]) for z in ds])]
 else:
  a=(3*x-1)*pow(2,-1,p);h=m[2];c=-m[1]-h*a;assert m[0]==c*a;arr=[]
  for law,n,h0 in (('alternate',a,th**0),('cubic',c,h)):arr.append((law,[sum(z[j]*n**j*h0**(len(z)-j-1) for j in range(len(z))) for z in ds]))
 for law,planes in arr:
  f,t,s,c=planes;p0,br,k=verify4(law,p,v,u,planes,i,expected[law] if expected is not None else None);full,e,j,paid=expected[law] if expected is not None else DEGS4[law];h=X**4-16*X**3+126*X**2-536*X+1001
  P=fastsyl(f,t,p);A,r=divmod(P,(X+1)**e*h**j);assert r.is_zero() and P.degree()==full and A.degree()==paid
  B=fastsyl(f,c,p)+k*fastsyl(t,s,p);sc=liftmarked(law,i,expected[law] if expected is not None else None)[1];assert A*mqp(sc,p)==p0 and B%p0==br and p0.gcd(B)==1
  print('three independent scalar theta determinants with three extra height checks each',i+2,law,p,v,u,paid,B.degree(),flush=True)
def run(i,expected=None):
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for v0 in (v,p-v):
   for fr in ('star','arithmetic'):prove(fr,p,v0,u,i,array(fr,p,v0,u,i),expected)
if __name__=='__main__':run(2)
