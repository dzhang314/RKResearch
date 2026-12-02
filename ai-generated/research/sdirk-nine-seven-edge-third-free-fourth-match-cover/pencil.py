"""Raw polynomial rows in D*tau0, preserving actual marked source gaps; variable w stands for true scaled fifth product tau."""
from math import comb,factorial
from itertools import combinations,permutations
def ca(q,u,z,cn,iv,case):
 one=cn(1);zero=cn(0);rr=lambda a,b:cn(a)*iv(cn(b))
 t,c,nom,I=[k*q for k in(2,3,4,7)];T=I+2;old=[u,2-u,t,z,c];h=old[case];idx=[i for i in range(6)if i!=case]
 def fmul(a,b):return [sum((a[i]*b[k-i]for i in range(max(0,k+1-len(b)),min(k+1,len(a)))),zero)for k in range(len(a)+len(b)-1)]
 def fac(lst):
  v=[one]
  for o in lst:v=fmul(v,[-o,one])
  return v
 def ev(f,x):
  s=zero
  for v in reversed(f):s=s*x+v
  return s
 def add(*f):return [sum((s[j]for s in f if j<len(s)),zero)for j in range(max(map(len,f)))]
 def sc(f,c):return [v*c for v in f]
 L=lambda n:[sum((rr(comb(n,j)*comb(j,k)*(-1)**(n-j),factorial(j))for j in range(k,n+1)),zero)for k in range(n+1)]
 L3,L4=L(3),L(4);mm=[[sum((rr(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1))*T**(i+k)for i in range(n+1)for k in range(j+1)),zero)for j in range(9-n)]for n in range(8)]
 mu=lambda n,f:sum((v*x for v,x in zip(f,mm[n])),zero);la=mu(7,[one]);nu=lambda o,w:mu(3,fmul(fac([o,w]),L3))
 U=fac(old[:4]);Uc=ev(U,c);sc0=mu(4,U)*iv(la);n0=mu(3,fmul([-c,one],L3));n1=mu(3,[zero]+fmul([-c,one],L3));aa=-mu(3,U)+sc0*mu(3,L3);bb=-mu(3,[zero]+U)+sc0*mu(3,[zero]+L3);det=nom*n0-n1
 j=(nom*aa-bb)*iv(det);cc=(aa-n0*j)*iv(la);K=add(U,fmul([-sc0-j*c,j],L3),sc(L4,cc));D=mu(2,[zero]+K);Y=mu(2,[zero,zero]+K)
 if case<4:
  ns=-((c-h)*mu(3,[zero]+U)-sc0*nu(h,zero));ds=-(c-h)*mu(3,U)+sc0*mu(3,fmul([-h,one],L3))
 else:ns,ds=n1,n0
 # physical s=ns/ds, with original lost-slope gcd check independent
 def product(fs):
  r=one
  for v in fs:r*=v
  return r
 Sgap=[ns-x*ds for x in old];poolmom=mu(3,fac(old));guards=[z-oo for oo in [u,2-u,t,c]]+[sc0,D,ds]+Sgap+[h-nom,ns-nom*ds,poolmom]
 def val(tau):
  S=[tau,-Y,D];rho=mu(2,fmul(S,L4))*iv(la);theta=(rho*n0-mu(2,fmul(S,fmul([-c,one],L3))))*iv(det);b0=rho-nom*theta;B=[b0,theta];fun=lambda f:mu(2,fmul(S,f))-mu(3,fmul(B,f));k0=fun(L3);rows=[]
  for i in idx:
   if i==5:
    lb=I*ds-ns;LP=(lb*lb-2*lb*ds-ds**2)*rr(1,2);bd=b0*ds+theta*ns;sd=tau*ds**2-Y*ns*ds+D*ns**2;A=(2*lb*ds**2-(lb-4*ds)*LP)*bd+3*LP*sd
    E0=poolmom*(Sgap[4]if case==4 else one);E1=nu(c,h)*product([gap for k,gap in enumerate(Sgap)if k not in (4,case)])-E0*sum((v*ns**j*ds**(3-j)for j,v in enumerate(L3)),zero)
    rows.append([ds*E0*A,lb*E0*A,E1*4*lb*bd,E1*((lb-4*ds)*bd-3*sd)]);continue
   x=old[i];l=I-x;l2=ev(L(2),l);d=ev(S,x);b=ev(B,x);v=fac(old[:i]+old[i+1:])
   if i<4:
    Vi=fac(old[:i]+old[i+1:4]);a=Uc*mu(3,fmul([-ns,ds],v));ww=b*a+(x-c)*(ds*x-ns)*(Uc*fun(Vi)-sc0*k0*ev(Vi,c));G=-ev(L3,x);g0=one
   else:
    a=mu(3,fmul([-ns,ds],U));ww=b*a+(ds*c-ns)*sc0*k0;G=Uc-sc0*ev(L3,c);g0=sc0
   A=(2*l-(l-4)*l2)*ww+3*l2*d*a;rows.append([g0*A,g0*l*A,G*4*l*ww,G*((l-4)*ww-3*d*a)])
  return rows
 p0,p1=val(zero),val(one);return [[[v,b-v]for v,b in zip(row,row1)]for row,row1 in zip(p0,p1)],dict(ns=ns,ds=ds,gg=guards,hs=[old[i]if i<5 else None for i in idx],ys=old,idx=idx,dy=(D,Y),sc=sc0,Fc_num=Uc)
def minors(rows,zero,one):
 def pmul(A,B):return [sum((A[i]*B[k-i] for i in range(max(0,k+1-len(B)),min(k+1,len(A)))),zero) for k in range(len(A)+len(B)-1)]
 for ix in combinations(range(5),4):
  a=[zero]*5
  for per in permutations(range(4)):
   sg=(-1)**sum(per[i]>per[j] for j in range(4) for i in range(j));v=[one]
   for i,j in zip(ix,per):v=pmul(v,rows[i][j])
   a=[x+sg*y for x,y in zip(a,v)]
  yield ix,a
def gaps(data,ix):
 h=data['hs'];d,n=data['ds'],data['ns']
 for i,j in combinations(ix,2):
  a,b=h[i],h[j]
  yield (b-a)if b is not None else n-d*a
