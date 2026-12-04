from early import *
from functools import lru_cache
from itertools import combinations
from math import prod
ls=newcoef[:4];a0,a1,de=newcoef[4:]
L=P(ls);F=p*L+R*((a0+a1*X)*(X-1)+de*L(O));S=k*S1-p;T=k*T0;G=F**2+S*L*F-T*L**2
assert G.degree()==14
for q in g.xr+[x1,x2,O]:assert 0 in G(q)
mid=[near(G,v,.000001,245)for v in (.20466189,.38136837,.52280135,.79603957,.81111720,1.01321037)]
R14=g.xr+[x1,x2]+mid+[O]
assert all(abs(t-u)>A('.00594')for i,t in enumerate(R14)for u in R14[:i]);fz=[F(t)/nz(L(t))for t in R14]
rw=[k*L(t)**2/nz(F(t)*G.derivative()(t))for t in R14]
md=[0,6,1,4];mw=[(h0[j]+O/nz(F(rr[j])))/nz(T0.derivative()(rr[j]))for j in md]
c=g.c[:9]+[x1,x2,rr[1],rr[4]]+mid+[O]
w=[mw[0],Z,rw[0],Z,rw[1],mw[1],rw[2],rw[3],rw[4],rw[5],rw[6],mw[2],mw[3]]+rw[7:]
f=g.f[:9]+[z1,z2,Z,Z]+fz[7:];h=g.h
for n in range(4):
 for j in range(14-4*n):
  z=dot(w,[z**n*t**j for z,t in zip(f,c)])-(O/(j+1)if n==0 else Z)
  assert 0 in z and abs(z)<A('1e-35')
V=[[x**j for j in range(6)]+[hh,ff,x*ff]for x,hh,ff in zip(c,h,f)];io=M(V[:9]).inv()
S0=[X**j for j in range(6)]+[P([])]*3
def fit(j):
 z=[(dot(g.Ao[i],[v[j]for v in V])-S0[j].integral()(c[i]))/nz(f[i])for i in g.ids]
 return P(sole(g.vand(g.xr[:3],3),z[:3]))
rh=[fit(j)for j in range(9)]
UL=M([[p.integral()(x)+ff*v(x)for p,v in zip(S0,rh)]for x,ff in zip(c[9:],f[9:])])
E=[[p(x)+ff*q(x)for p,q in zip(ps,qs)]for x,ff in zip(c[9:],f[9:])]
target=[[a(x)+ff*b(x)+lamb*gc*(D8(x)+ff*V8(x))for x,ff in zip(c[9:],f[9:])]for a,b,gc in zip(UA,UB,bg)]
TW=[[Z]*11 for _ in range(11)]
for i in range(9):
 n=min(i+1,3);mt=M([e[:n]for e in E[:n]]).transpose()
 TW[i][:n]=sole(mt,[v[i]for v in target[:n]])
for j in range(10):
 y=1-c[9+j];TW[9][j]=(w[9+j]*y**2/2-sum((w[9+i]*(1-c[9+i])*TW[i][j]for i in range(9)),Z))/nz(w[18]*(1-c[18]))
 TW[10][j]=(w[9+j]*y-sum((w[9+i]*TW[i][j]for i in range(10)),Z))/nz(w[19])
old=((UL-M(TW)*M(V[9:]))*io).tolist()
tab=[v+[Z]*(20-len(v))for v in g.Ao]+[a+b for a,b in zip(old,TW)]
for i in range(11):
 for j in range(3):assert 0 in dot(TW[i],[v[j]for v in E])-target[j][i]
B15=[[t**j for t in c]for j in range(8)]+[h,[z*z for z in h]]+[[u*t**j for u,t in zip(f,c)]for j in range(4)]+[[Z]*9+target[0]]
b15=M([v[:15]for v in B15]);assert A('9.462e-40')<b15.det()<A('9.463e-40')
print('actual 15-dimensional through-eight span: first-fifteen minor in (9.462,9.463)e-40')
def adj(j,A):return [sum((w[i]*(1-c[i])**j*A[i][k]for i in range(20)),Z)-w[k]*(1-c[k])**(j+1)/(j+1)for k in range(20)]
Y=[1-x for x in c];wk=[i for i in range(18)if i not in(1,3)]
b16=[[t**j for t in c]for j in range(10)]+[[z*t**j for z,t in zip(f,c)]for j in range(6)]
rp=[Z]*20;rp[18]=w[18]*Y[18]**3/6;sol=sole(M([[row[i]for i in wk]for row in b16]),[-row[18]*rp[18]for row in b16])
for i,v in zip(wk,sol):rp[i]=v
r=rp
for v0 in B15:
 for j in range(3):assert 0 in dot(r,[t**j*z for t,z in zip(c,v0)])
# The null row can also be written without solving a linear system.
T4=divmod(T0,M4)[0]
row_formula=[bb*(T4(xx)-T4(O)*ff/f[-1])for bb,xx,ff in zip(w,c,f)]
for i in (0,5,11,12):
 xx=c[i];card=divmod(M4,X-xx)[0]*(O/nz(M4.derivative()(xx)))
 row_formula[i]-=g.I(T4*card)
assert 0 in row_formula[-1]
fac=r[18]/nz(row_formula[18])
for a,b in zip(r,row_formula):assert 0 in a-fac*b
def tail():
 rr=[]
 for ses in combinations(range(11,19),3):
  coeff=sole(M([[Y[i]**j for j in range(1,4)]for i in ses]),[r[i]/w[i]for i in ses])
  err=M([[r[i]/w[i],Y[i]*r[i]/w[i],sum((a*Y[i]**(j+2)/(j+2)for j,a in enumerate(coeff)),Z)]for i in ses]).det()
  rr.append(abs(err).lower());nz(err)
 assert len(rr)==56 and min(rr)>A('3.57e-25')
 print('56 terminal cubic interpolation determinants have absolute value >3.57e-25')
tail()
diff=[v-z for v,z in zip(r,adj(2,tab))]
for z in diff[-2:]:assert 0 in z
u=sole(M([[w[i]*Y[i]**j for i in range(17,20)]for j in range(3)]),[0,0,1])
A1=[row.copy()for row in tab]
for i in range(17,20):
 for j in range(18):A1[i][j]+=u[i-17]*diff[j]
ress=[adj(3,A1),[sum((r[i]*A1[i][j]for i in range(20)),Z)for j in range(20)]]
ls=[sole(b15,[-dot(z,v)for v in B15])for z in ress]
km=M([[w[i]*Y[i]**j for i in range(15,20)]for j in range(4)]+[r[15:]])
zw=[sole(km,[0,0,0,int(k==0),int(k==1)])for k in range(2)]
A12=[row.copy()for row in A1]
for i in range(15,20):
 for j in range(15):A12[i][j]+=sum((zw[k][i-15]*ls[k][j]for k in range(2)),Z)

@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def gen(total,low,t0):
  if not total:yield ();return
  for j in range(low,total+1):
   for t in trees(j):
    if j==low and t<t0:continue
    for rest in gen(total-j,j,t):yield(t,)+rest
 return list(gen(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def den(t):return size(t)*prod(den(q)for q in t)
def profiles(A):
 @lru_cache(None)
 def ap(t):return [dot(row,val(t))for row in A]
 @lru_cache(None)
 def val(t):
  if not t:return [O]*20
  return [prod(vals,start=O)for vals in zip(*(ap(u)for u in t))]
 return val

def close(z,bound='1e-18'):assert 0 in z and abs(z)<A(bound),z
def audit():
 assert all(abs(w[i])>A('.000929')for i in range(20)if i not in(1,3))
 assert all(abs(w[i]*f[i])>A('1.319e-7')for i in [*g.ids,9,10,*range(13,20)])
 for i in [j for j in range(20)if j not in(1,3)]:
  close(f[i]**2+S(c[i])*f[i]-T(c[i]))
 print('32 scalar/marked moments; 14 genuine physical marks at separation >.00594, minimum nonzero |bf| >1.319e-7')
 for i,row in enumerate(A12):
  assert all(z==Z for z in row[i+1:])
  close(sum(row,Z)-c[i]);close(dot(row,[x*x for x in c])-c[i]**3/3-h[i]);close(dot(row,h)-f[i])
 for row in [adj(0,A12),adj(1,A12),[x-y for x,y in zip(adj(2,A12),r)]]:
  for z in row:close(z)
 for v in B15:
  close(dot(adj(3,A12),v));close(dot(r,[dot(row,v)for row in A12]))
 Vt=profiles(A12)
 ntests=0
 for n in range(1,13):
  for t in trees(n):
   v=Vt(t);close(dot(w,v)-O/den(t),'4e-31');ntests+=1
   if n<=8:
    for j in range(14-n):close(dot(w,[x**j*z for x,z in zip(c,v)])-O*n/(den(t)*(n+j)))
    for j in range(10-n):close(dot(w,[ff*x**j*z for x,ff,z in zip(c,f,v)]))
    for j in range(3):close(dot(r,[x**j*z for x,z in zip(c,v)]))
 assert ntests==7813
 t=(((),(),()),(((),(),(),(),(),()),));assert size(t)==13
 z=dot(w,Vt(t))-O/den(t);assert A('1.0125e-5')<z<A('1.0126e-5')
 print('all 7813 originals through order 12; certified root/stage residual checks; literal size-13 discrepancy in (1.0125,1.0126)e-5')
 for n,lo,hi in [(9,'1.911e-50','1.912e-50'),(10,'-1.199e-56','-1.198e-56'),(11,'-7.546e-66','-7.545e-66')]:
  col=[[t**j for t in c]for j in range(n)]+[h,[z*z for z in h]]+[[a*t**j for a,t in zip(f,c)]for j in range(n-4)]
  if n==9:col+=[[t*v for t,v in zip(c,[Z]*9+target[0])]]
  ncol=len(col);z=M([v[:ncol]for v in col]).det();assert A(lo)<z<A(hi)
 assert all(abs(r[i])>A('1.413e-10')for i in range(9,19))
 print('fixed true-product ranks through 9/10/11 are at least 17/18/20; terminal annihilator span checked')
if __name__=='__main__':audit()
