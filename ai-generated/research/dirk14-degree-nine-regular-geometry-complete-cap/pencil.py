from flint import nmod_poly as P,nmod_mat as M
def comp(n,k):
 if k==1:return [(n,)]
 return [(i,)+j for i in range(n+1)for j in comp(n-i,k-1)]
def pencil(p,sv):
 n=3
 q=lambda co:P(co,p);x=q([0,1]);b=x*(x-sv)
 jp=x*q([1,-27,225,-825,1485,-1287,429]);hp=x*q([1,-20,120,-300,330,-132]);S,rr=divmod(jp,b);assert not rr and S.degree()==5;cs=pow(int(hp(sv)),-1,p);J0=q([1]);
 def rho(f):return [int(z)for z in (f%S).coeffs()]+[0]*(5-len((f%S).coeffs()))
 def ant(f):
  return q([0]+[(int(f[i])*pow(i+1,-1,p))%p for i in range(f.degree()+1)])
 nEq=7
 # T[r][i][j] multiplies coefficient i of N, coefficient j of W.
 T=[[[0]*5 for i in range(n+1)]for t in range(nEq)]
 for i in range(n+1):
  for j in range(5):
   prod=rho(x**(i+j));
   for k in range(4):T[k][i][j]=prod[k+1]
  for k in range(3):
   I=ant(b*x**(i+k));U,r0=divmod(I-hp*(int(I(sv))*cs%p),b);assert not r0
   for j in range(5):
    T[4+k][i][j]=rho(U*x**j)[4]
 # Matrix evaluates source monomial multidegree (4,0) times every bilinear
 # generator at factorization N=(X-z)L; target has multidegree (5,1).
 src=comp(4,n);dest=comp(5,n);didx={u:i for i,u in enumerate(dest)};m=nEq*len(src);assert m==5*len(dest)
 inds=[]
 for t in range(nEq):
  for i in range(n):
   for j in range(5):
    v0=T[t][i+1][j];v1=(-T[t][i][j])%p
    if v0==v1==0:continue
    vec=[]
    for k,u in enumerate(src):
     v=u[:i]+(u[i]+1,)+u[i+1:];row=t*len(src)+k;col=j*len(dest)+didx[v];vec.append(row*m+col)
    inds.append((v0,v1,vec))
 def det(z):
  row=[0]*(m*m)
  for b,h,ix in inds:
   val=(b+h*z)%p
   for k in ix:row[k]=val
  return int(M(m,m,row,p).det())
 return m,det
def interpolation(vals,p):
 # forward differences at integer points (0,...,d) to monomials; d<p.
 q=lambda co:P(co,p);xx=q([0,1]);base=q([1]);v=vals[:];out=q([])
 for k in range(len(vals)):
  out+=base*v[0];base*= (xx-k)*pow(k+1,-1,p);v=[(a-b)%p for a,b in zip(v[1:],v)]
 return out
