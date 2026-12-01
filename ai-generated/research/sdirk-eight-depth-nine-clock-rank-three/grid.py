"""Independent finite ordinary-point scalar Sylvester grids through the original composite bounds."""
from sources import norm,F
from fibres import sparse
def values(q,n,p):
 a=[F([-i,1],p)for i in range(n)];tree=[a]
 while len(a)>1:
  a=[a[i]*a[i+1]if i+1<len(a)else a[i]for i in range(0,len(a),2)];tree.append(a)
 vals=[q%tree[-1][0]]
 for a in reversed(tree[:-1]):vals=[vals[i//2]%h for i,h in enumerate(a)]
 return [int(t[0])for t in vals]
def grid(gd,P,W,p,r):
 d,m,pp=norm.coeff(sparse(P));e,n,qq=norm.coeff(sparse(W));N=d*n+e*m+1;assert N<p and r.degree()<N;U=norm.U
 def tab(d,m,cf):
  v=(U*(N*(m+1)))();gd.grid(p,N,d,m+1,(U*len(cf))(*[x%p for x in cf]),v);return v
 aa=tab(d,m,pp);bb=tab(e,n,qq);vv=values(r,N,p);drops=[0,0,0,0]
 for j in range(N):
  a=F(aa[j*(m+1):(j+1)*(m+1)],p);b=F(bb[j*(n+1):(j+1)*(n+1)],p);i,k=a.degree(),b.degree();drops[(i<m)+2*(k<n)]+=1
  if min(i,k)<0 or(i<m and k<n):v=0
  else:v=int(a.resultant(b))*pow(int(a[i]),n-k,p)*pow(int(b[k]),m-i,p)*(-1 if (m-i)*n%2 else 1)%p
  assert v==vv[j]
 return N,drops
