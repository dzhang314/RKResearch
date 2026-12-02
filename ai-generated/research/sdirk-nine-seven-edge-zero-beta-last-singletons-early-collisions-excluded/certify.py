"""Complete marked head coverage, normalized mass calibration and independent signed transfer."""
from flint import nmod_poly as P,nmod_mat as M
from math import factorial,comb,prod
from hashlib import sha256
D=[9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]
def run(p,q,verbose=True):
 X=P([0,1],p);one=X**0;iv=lambda x:pow(int(x)%p,-1,p);V=lambda A:M([[x]for x in A],p)
 assert P(D,p).degree()==8 and not P(D,p)(q)and P(D,p).derivative()(q)
 T=(7*q+2)%p;I=(7*q)%p;t,c,a,e=[j*q%p for j in range(2,6)];sig=(14*q-2)%p
 lag=[one]
 for _ in range(8):
  f=lag[-1];ip=f.integral();lag.append(ip-int(ip(-1))-f)
 mom=[[(sum(comb(n,a)*comb(j,k)*(-1)**(n-a+j-k)*factorial(k)*iv(factorial(k+a+1))*pow(T,k+a,p)for a in range(n+1)for k in range(j+1))%p)for j in range(10-n)]for n in range(8)]
 mu=lambda n,f:sum(int(w)*y for w,y in zip(f,mom[n]))%p;nod=lambda hs:prod((X-h for h in hs),start=one);la=mom[7][0];nu=lambda b,d:mu(3,lag[3]*nod([b,d]));ss=sorted(int(t)for t,m in(X**2-2*X-1).roots()if m==1);assert len(ss)==2 and len(set(ss+[t,c,a,e]))==6 and T*la*nu(c,a)
 logs=[];cert=[];controls=[]
 for swap in(False,True):
  u,v=ss[::(-1 if swap else 1)];base=nod([u,v,t]);k0=len(logs)
  for typ in range(5):
   def pars(j):return (j,[u,v,t,j][typ])if typ<4 else(a,j)
   def head(j):
    z,x=pars(j);U=base*(X-z)
    return (((c-x)*la*mu(3,(X-a)*U)if typ<4 else(c-a)*la*mu(3,(X-x)*U))-nu(x,a)*mu(4,U))%p
   vals=[head(j)for j in range(5)];b=(vals[2]-2*vals[1]+vals[0])*iv(2)%p;H=P([vals[0],vals[1]-vals[0]-b,b],p)
   deg=2 if typ==3 else 1;assert H.degree()==deg and all(H(j)==y for j,y in enumerate(vals));roots=sorted(int(z)for z,m in H.roots()if m==1);assert len(roots)==deg
   for z0 in roots:
    z,x=pars(z0);hs=[u,v,t,z,c,x,a];C=list(dict.fromkeys(hs[:4]+hs[5:]));j=5 if typ<4 else 6;k=hs[:4].index(hs[j])
    assert len(set(hs[:5]))==5 and len(C)==5 and len(set(hs))==6 and c!=a!=x!=c and e not in hs
    U=nod(hs[:4]);wc4=mu(4,U)*iv(U(c))%p;Fc=la*iv(wc4)%p;wc=nu(x,a)*iv((c-x)*(c-a)*Fc)%p
    pooled={}
    for h in C:
     J=nod([l for l in C if h!=l]);pooled[h]=(mu(3,J)-wc*int(J(c)))*iv(J(h))%p
    rw=[pooled.get(h,wc)for h in hs];rw[j]=1;rw[k]=(pooled[hs[k]]-1)%p
    assert all((sum(w*pow(h,i,p)for h,w in zip(hs,rw))-mom[3][i])%p==0 for i in range(6))
    F=[0,0,0,0,Fc,nu(c,a)*iv((x-c)*(x-a)*rw[5])%p,nu(c,x)*iv((a-c)*(a-x)*rw[6])%p];G=[0]*6+[la*iv(rw[6])%p];assert F[j] and F[k]==G[k]==0
    ff=[X**i for i in range(5)]+[lag[3],X*lag[3],lag[4]];E=[[pow(h,i,p)for h in hs]for i in range(5)]+[F,[h*f%p for h,f in zip(hs,F)],G]
    slopes=[mu(2,(X-e)*f)for f in ff];rhs=[mu(2,X*(X-e)*f)for f in ff];R=[]
    for line,sl in zip(E,slopes):
     line=line[:];line[j]=(line[j]-line[k])%p;R.append(line+[sl])
    mat=M(R,p);dt=int(mat.det());assert dt;sol=list(map(int,mat.solve(V(rhs)).entries()));y=sol[-1]
    assert y!=e and all(h not in(y,e)for h in hs);w=[d*iv((h-y)*(h-e))%p for h,d in zip(hs,sol)];Wj=w[j];assert Wj
    # Normalized variable coordinates: w[j]=coefficient of m; w[k]=pooled reading.
    w[k]=(w[k]-Wj)%p
    def tail(f,pay):
     s0=(mu(2,f)-sum(a*b for a,b in zip(w,pay)))%p;s1=(mu(2,X*f)-sum(h*a*b for h,a,b in zip(hs,w,pay)))%p
     return [(s1-e*s0)*iv(y-e)%p,(y*s0-s1)*iv(y-e)%p]
    wx=tail(one,[1]*7);assert all(wx);F+= [t*iv(w)%p for t,w in zip(tail(lag[3],F),wx)];G+= [t*iv(w)%p for t,w in zip(tail(lag[4],G),wx)];w+=wx
    B=Wj*F[j]**2%p;A=(mu(2,lag[3]**2)-sum(a*b*b for i,(a,b)in enumerate(zip(w,F))if i!=j))%p;assert A*B
    m=B*iv(A)%p;rw[k]=(rw[k]+1-m)%p;rw[j]=m;w[k]=(w[k]+(1-m)*Wj)%p;w[j]=m*Wj%p;F[j]=F[j]*iv(m)%p;G[j]=G[j]*iv(m)%p
    hh=hs+[y,e];assert (mu(2,lag[3]**2)-sum(a*b*b for a,b in zip(w,F)))%p==0
    # Unknown product Z of the two final R1-only sites, no fixed clock or raw weight inverse.
    beta=X+1+I*(2-I);Dq=[X+h*h-sig*h for h in hh];nums=[((4+beta)*(I-h)*a-4*beta*a-3*beta*b)*iv(2)for h,a,b in zip(hh,w,rw+[0,0])]
    match=[(X**i,[pow(h,i,p)for h in hh])for i in range(6)]+[(X**i*lag[3],[pow(h,i,p)*f%p for h,f in zip(hh,F)])for i in range(3)]
    for f,vv in match:assert sum((n*r for n,r in zip(nums,vv)),start=X*0)==P([mu(1,(X**2-sig*X)*f),mu(1,f)],p)
    det9=int(M([v for f,v in match],p).det());assert det9
    guards=[int(n(-d[0]))for d,n in zip(Dq,nums)];assert all(guards)
    feature=[(one,[1]*9),(X,hh),(lag[3],F),(X*lag[3],[h*f%p for h,f in zip(hh,F)]),(lag[4],G)]
    def gram(zv):
     ww=[int(n(zv)/d(zv))for n,d in zip(nums,Dq)]
     def read(i,jj):
      f,vv=feature[i];f1,v1=feature[jj];return(mu(1,f*f1)-sum(wa*x*y for wa,x,y in zip(ww,vv,v1)))%p
     return [int(M([[read(i,jj)for jj in(0,1,j1)]for i in(0,1,2)],p).det())*prod(int(d(zv))for d in Dq)%p for j1 in(2,3,4)]
    pts=[i for i in range(p)if all(d(i)for d in Dq)][:12];ans=[gram(i)for i in pts];vand=M([[pow(h,i,p)for i in range(10)]for h in pts[:10]],p)
    pol=[P(list(map(int,vand.solve(V([a[k]for a in ans[:10]])).entries())),p)for k in range(3)];assert all([int(n(i))for n in pol]==ans[jj]for jj,i in enumerate(pts));R,S,Gm=pol;assert R.degree()==S.degree()==Gm.degree()==4
    g,b0,b1=R.xgcd(S);assert g==one and R*b0+S*b1==one;rt=int(R.resultant(S));assert rt
    row=(typ,z,x,y,A,B,m,rt);logs.append((swap,row,dt,det9,guards,[list(map(int,j))for j in pol]))
    if not swap:cert.append([list(map(int,j))for j in(R,S,b0,b1)]);controls.append(row)
  assert len(logs)-k0==6
 if verbose:
  print('complete place',p,'simple q',q,'both donor assignments; case,z,x,y,A,B,m,quartic Sylvester',controls)
  print('12 rank-eight calibrations, 12 rank-nine transfer matrices, 108 finite denominator vetoes, 12 full degree 4+4 gcds; digest',sha256(repr(logs).encode()).hexdigest())
 return cert
if __name__=='__main__':run(191,138);run(233,35)
