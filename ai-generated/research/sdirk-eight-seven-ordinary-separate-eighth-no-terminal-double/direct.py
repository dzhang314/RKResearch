"""True trial-stage taps, closed seven-sample integration, inverse Hilbert matrix and fixed scalar Sylvesters."""
from terminal import *
from raw import full,L
from flint import nmod_mat
def kern(x,d):
 M=((16,-120,240,-140),(-120,1200,-2700,1680),(240,-2700,6480,-4200),(-140,1680,-4200,2800));return sum(c*x**j*d**k for j,row in enumerate(M) for k,c in enumerate(row))
def raw(fr,p,v,u,K,W,t,s,y):
 v,u,t,s,y=map(K,(v,u,t,s,y));U=1+t;A=2+2*v;B=2-2*v if fr=='star' else 3+4*v;pp=[A,B,s,y,t-u,t];mask=[*pp,t-2*u]
 if U.is_zero() or any(a==b for a,b in itertools.combinations(mask,2)):return
 q=full(K,W,int(v),fr,1/U,*pp[:4])
 if q is None:return
 q0,hs,hy,a0,ea,b0,eb=q;wts=(41,216,27,272,27,216,41);mm=[[K(0),K(0)] for _ in range(4)]
 for j,w in enumerate(wts):
  x=K(j)/6;z=[U*x-n for n in pp]
  for idx in range(4):
   val=(K(w)/840)*L.prod(K(1),[a for k,a in enumerate(z) if k+1!=idx]);mm[idx][0]+=val;mm[idx][1]+=x*val
 m,mn=mm[0];ww=[m*b-mn*a for a,b in mm[1:]];ha,hb,h4=hs;ga=B-A;vals=[(B-z)*ha*ww[0]+(z-A)*hb*ww[1] for z in pp[:3]]
 Es=(s-A)*(s-B);E3=(y-A)*(y-B)*(y-s);F=(ga*h4*ww[2]-vals[2])/(Es*U);ls=[U**4*L.leg(z/U)[0] for z in pp[:4]];den=[K(1)]*3+[U**4*ea];num=[*hs,-U**4*a0];out=[]
 for i in (4,5):
  ks=[U**6*kern(z/U,pp[i]/U) for z in pp[:4]];G=L.det(K,[[ls[j],ks[j],hs[j]*vals[j]] for j in range(3)])/(Es*U)
  mat=[[den[j]*ls[j],den[j]*ks[j],-num[j],-num[j]*pp[j]] for j in range(4)];C=(ga/(ha*hb))*L.det(K,mat)/(Es*E3);out.extend([int(x) for x in (U**4*q0,F,G,C)])
 return out
def interp(p,x,y):
 a=nmod_poly([],p);b=nmod_poly([1],p);X=nmod_poly([0,1],p)
 for k,v in zip(x,y):a+=((v-int(a(k)))*pow(int(b(k)),-1,p)%p)*b;b*=X-k
 return a
def array(fr,p,v,u):
 K=fq_default_ctx(p,1);W=fq_default_poly_ctx(K);R=nmod_mpoly_ctx.get(('t','s','y'),p);dd=[{} for _ in range(8)];xs=[];tabs=[]
 for t in range(85):
  ys=[];zz=[]
  if t in [(2+2*v+j*u)%p for j in range(3)]+[((2-2*v if fr=='star' else 3+4*v)+j*u)%p for j in range(3)]:continue
  for s in range(80):
   evs=[];zs=[]
   if (1+t)%p==0 or s in (t%p,(t-u)%p,(t-2*u)%p,(2+2*v)%p,(2-2*v if fr=='star' else 3+4*v)%p):continue
   for y in range(80):
    val=raw(fr,p,v,u,K,W,t,s,y)
    if val is None:continue
    evs.append(val);zs.append(y)
    if len(zs)==5:break
   if len(zs)!=5:continue
   pol=[interp(p,zs[:3],[evs[j][k] for j in range(3)]) for k in range(8)];assert all([int(a(y)) for a in pol]==b for y,b in zip(zs[3:],evs[3:]));ys.append(s);zz.append(pol)
   if len(ys)==7:break
  if len(ys)!=7:continue
  vals=[[interp(p,ys[:5],[int(z[k][j]) for z in zz[:5]]) for j in range(3)] for k in range(8)]
  assert all(int(vals[k][j](s))==int(z[k][j]) for k in range(8) for j in range(3) for s,z in zip(ys[5:],zz[5:]));xs.append(t);tabs.append(vals)
  if len(xs)==22:break
 assert len(xs)==22
 for k in range(8):
  for j,l in itertools.product(range(3),range(5)):
   f=interp(p,xs[:20],[int(m[k][j][l]) for m in tabs[:20]]);assert all(int(f(t))==int(z[k][j][l]) for t,z in zip(xs[20:],tabs[20:]))
   for t,x in enumerate(f.coeffs()):
    if x:dd[k][t,l,j]=int(x)
 res=[R.from_dict(z) for z in dd]
 for ii,i in enumerate((4,5)):
  assert res[4*ii:4*ii+4]==[modxyz(w,p,v,u) for w in shapes(fr,i)]
 print('independent all literal q,F,G,K coefficients; 2 held-out samples in each of y,s,t',fr,p,v,u,flush=True);return res
def sylpoly(a,b,p):
 ea,eb=a.degrees()[1],b.degrees()[1];cap=a.degrees()[0]*eb+b.degrees()[0]*ea
 def slice(z):
  ds=z.to_dict();return [nmod_poly([int(ds.get((t,s),0)) for t in range(z.degrees()[0]+1)],p) for s in range(z.degrees()[1],-1,-1)]
 x,y=slice(a),slice(b);vals=[]
 for t in range(cap+4):
  xx=[int(c(t)) for c in x];yy=[int(c(t)) for c in y];M=[[0]*j+xx+[0]*(eb-j-1) for j in range(eb)]+[[0]*j+yy+[0]*(ea-j-1) for j in range(ea)];vals.append(int(nmod_mat(M,p).det()))
 X=nmod_poly([0,1],p);d=vals[:cap+1];out=X*0;e=X**0
 for k in range(cap+1):
  out+=d[0]*e
  if k<cap:d=[(b-a)%p for a,b in zip(d,d[1:])];e=e*(X-k)*pow(k+1,-1,p)
 assert all(int(out(t))==vals[t] for t in range(cap+1,cap+4));return out
def prove(fr,i,pol,p,v,u):
 q,F,G,K=pol;S=nmod_mpoly_ctx.get(('t','s'),p);T,X=S.gens();U=1+T
 def cy(z):return [S.from_dict({(t,s):a for (t,s,y),a in z.to_dict().items() if y==j}) for j in range(3)]
 if fr=='arithmetic':
  M=[cy(z) for z in (q,F,G)]
  D=sum((-1)**sum(a[j]>a[k] for j,k in itertools.combinations(range(3),2))*M[0][a[0]]*M[1][a[1]]*M[2][a[2]] for a in itertools.permutations(range(3)));D,r=divmod(D,U**2);assert not r
  def syly(a,b):
   # The fixed quadratic Sylvester determinant in y, by its homogeneous binary identity.
   c,d,e=cy(a);h,j,k=cy(b);return (e*h-k*c)**2-(e*j-k*d)*(d*h-j*c)
  R=syly(q,F);C=syly(q,K);assert [D,R,C]==[redplane(z,p,v,u) for z in arithmetic(i)];arr=[('arithmetic',D,R,D,C,None)]
 else:
  # Divide the interpolated raw quadratic by its known ordinary affine factor, then solve the other.
  c0,c1,c2=cy(q);z=(3*X-1)*pow(2,-1,p);v0=c1+c2*z;assert c0==-z*v0 and c2.degrees()[1]==0
  def sub(m,n,h):
   w=cy(m);return w[0]*h*h+w[1]*n*h+w[2]*n*n
  arr=[]
  for label,n,h in (('alternate',z,T**0),('cubic',-v0,c2)):
   a,b,c=[sub(m,n,h) for m in (F,G,K)];arr.append((label,a,b,b,c,un(h,p) if label=='cubic' else None))
 for law,a,b,c,d,pad in arr:
  H,J=sylpoly(a,b,p),sylpoly(c,d,p)
  if pad is not None:H,rem=divmod(H,pad**8);assert rem.is_zero()
  Z=final(law,i,p,v,u);assert Z==(H,J) and H.gcd(J)==1
  print('direct literal scalar fixed-grade Sylvesters with three height holdouts',fr,law,i+5,p,v,u,H.degree(),J.degree(),flush=True)
def main():
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for fr in ('arithmetic','star'):
   for v0 in (v,p-v):
    q=array(fr,p,v0,u)
    for ix,i in enumerate((4,5)):prove(fr,i,q[4*ix:4*ix+4],p,v0,u)
if __name__=='__main__':main()
