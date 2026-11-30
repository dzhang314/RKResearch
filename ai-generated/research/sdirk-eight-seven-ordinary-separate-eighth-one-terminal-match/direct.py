"""Raw physical fifths, signed quadrature, Hilbert kernel, full projections and final rectangular ranks."""
from kernel import *
from raw import L,full,integral
def pegs(fr,i,e,F,v,u,th,z):
 A=F(2+2*v);B=F(2-2*v if fr=='star' else 3+4*v);t=(A,B)[i]+e*u if i<2 else th;s=th if i<2 else (t-e*u if i==2 else z);y=t-e*u if i==3 else z;return t,[A,B,s,y,t-(1-e)*u]
def kernelval(F,x,d):
 M=((16,-120,240,-140),(-120,1200,-2700,1680),(240,-2700,6480,-4200),(-140,1680,-4200,2800));return sum((c*x**i*d**j for i,r in enumerate(M) for j,c in enumerate(r)),F(0))
def vals(fr,i,e,p,v,u,F,W,th,z):
 t,pp=pegs(fr,i,e,F,v,u,th,z);U=1+t;sit=[*pp,t-2*u]
 if U.is_zero() or any(a==b for a,b in itertools.combinations(sit,2)):return None
 q=full(F,W,v,fr,1/U,*pp[:4])
 if q is None:return None
 qo,hs,h5,a0,ea,t0,et=q;num=hs+[-a0*U**4];den=[F(1)]*3+[ea*U**4];ix=[h for h in range(4) if h!=i];a,b,k=ix;h1,h2=hs[a],hs[b];ee=[x/U for x in pp];L4=[U**4*L.leg(x)[0] for x in ee];K=[U**6*kernelval(F,x,ee[i]) for x in ee]
 def moments(skip=None):
  # 7-point exact rule, all three moments from the same physical mask at its seven sample points.
  w=[41,216,27,272,27,216,41];m=[F(0),F(0),F(0)]
  for j,b in enumerate(w):
   y=F(j)/6;y0=F(b)*L.prod(F(1),[U*y-x for k,x in enumerate(pp) if k!=skip])/840;m[0]+=y0;m[1]+=y*y0;m[2]+=y*y*y0
  return m
 m=moments();K0=[moments(j) for j in range(5)];row=[sum(((pp[ix[(j+1)%3]]-pp[ix[(j+2)%3]])*num[ix[j]]*den[ix[(j+1)%3]]*den[ix[(j+2)%3]]*K0[ix[j]][l] for j in range(3)),F(0)) for l in range(3)];sh=[L.det(F,[[m[(j+1)%3],m[(j+2)%3]],[row[(j+1)%3],row[(j+2)%3]]]) for j in range(3)];ww=[sum((x*y for x,y in zip(sh,kv)),F(0)) for kv in K0];vv=[(pp[b]-x)*h1*ww[a]+(x-pp[a])*h2*ww[b] for x in pp];head=[[L4[j],K[j],num[j]*vv[j]] for j in (a,b)];C=L.det(F,head+[[den[k]*L4[k],den[k]*K[k],num[k]*vv[k]]]);sc=(pp[b]-pp[a])*ww[-1];D=-L.det(F,head+[[sc*L4[-1],sc*K[-1],vv[-1]**2]])
 return [U**4*qo,C/((z-pp[a])*(z-pp[b]))**2,D]
def fiber(fr,i,e,p,v,u,F,W,th):
 _,_,C,D,*_=source7(fr,i,e);m=max(2,C.degrees()[5],D.degrees()[5]);ds=[];X=W.gen()
 for j in range(m+24):
  z=F(j);w=vals(fr,i,e,p,v,u,F,W,th,z)
  if w is not None:ds.append((z,w))
  if len(ds)==m+3:break
 if len(ds)!=m+3:return None
 a=[L.ips(X,[r[0] for r in ds[:m+1]],[r[1][k] for r in ds[:m+1]]) for k in range(3)];assert all([f(x) for f in a]==b for x,b in ds[m+1:]);return a
def parent(fr,i,e,p,v,u):
 F=fq_default_ctx(p,1);W=fq_default_poly_ctx(F);X=W.gen();P,q,C,*_=source7(fr,i,e);n=P.degrees()[3]+6;nm=C.degrees()[5];ds=[]
 for j in range(n+30):
  x=F(j);a=fiber(fr,i,e,p,v,u,F,W,x)
  if a is None:continue
  u0=[a[0][k] for k in range(2,-1,-1)];v0=[a[1][k] for k in range(nm,-1,-1)];o=F(0);mat=[[o]*h+u0+[o]*(nm-1-h) for h in range(nm)]+[[o]*h+v0+[o]*(1-h) for h in range(2)];ds.append((x,L.det(F,mat)))
  if len(ds)==n+4:break
 assert len(ds)==n+4;h=L.ips(X,[r[0] for r in ds[:n+1]],[r[1] for r in ds[:n+1]]);assert h.degree()==n and all(h(x)==a for x,a in ds[n+1:]);hh=nmod_poly(list(map(int,h.coeffs())),p);pad=nmod_poly([-(2-2*v if fr=='star' else 3+4*v) if i==0 else -(2+2*v) if i==1 else 1,1],p);res,rr=divmod(hh,pad**6);assert rr.is_zero() and res==modrr(P,p,v,u);return res
def rref(F,M):
 A=[a[:] for a in M];j=0;ps=[]
 for k in range(len(A[0])):
  h=next((t for t in range(j,len(A)) if not A[t][k].is_zero()),None)
  if h is None:continue
  A[j],A[h]=A[h],A[j];v=A[j][k];A[j]=[x/v for x in A[j]]
  for h in range(len(A)):
   if h!=j:A[h]=[x-A[h][k]*y for x,y in zip(A[h],A[j])]
  ps.append(k);j+=1
 return A,ps
def site(fr,i,e,p,v,u,F,W,t,ps,ch,o):
 U=1+t;es=[x/U for x in ps];ii=[k for k in range(4) if k!=i];q,hs,hf,*_=full(F,W,v,fr,1/U,*ps[:4]);assert q.is_zero() and hf is not None;hh=hs+[hf];d=es[i];dd=ps[i];assert all(integral(F,lambda x:x**j*kernelval(F,x,d))==d**j for j in range(4));bf=[L.leg(w)[0] for w in es];kf=[kernelval(F,w,d) for w in es];M=[[bf[j],kf[j],-hh[j],-hh[j]*ps[j]] for j in ii];rows,pivs=rref(F,M);assert len(pivs)==3;free=next(j for j in range(4) if j not in pivs);vec=[F(0)]*4;vec[free]=F(1)
 for m,j in enumerate(pivs):vec[j]=-rows[m][free]
 B=[vec[0]*a+vec[1]*b for a,b in zip(bf,kf)];V=[vec[2]+vec[3]*x for x in ps];assert all(B[j]==hh[j]*V[j] for j in ii);k0=F(1+2*u-u*u);k=k0/2 if e else 2/k0
 def m(skip=None):return [integral(F,lambda x:x**j*L.prod(F(1),[x-e for k,e in enumerate(es) if k!=skip])) for j in (2,1,0)]
 z=[m(j) for j in range(5)];mat=[m()+[F(0)]]+[[hh[j]*x for x in z[j]]+[-V[j]] for j in ii]+[[B[-1]*x for x in z[-1]]+[-V[-1]**2], [hh[i]*k*B[-1]*x for x in z[i]]+[B[i]*V[-1]-(hh[i]*V[-1]+k*B[-1])*V[i]]];rr,pi=rref(F,mat);assert len(pi)==4;return F(1)
if __name__=='__main__':
 for p,v,u in ((65521,181,34073),(65519,4860,16708)):
  for fr in ('star','arithmetic'):
   for z in (v,p-v):
    for i,e in itertools.product(range(4),(0,1)):run(fr,i,e,p,z,u,parent(fr,i,e,p,z,u),fiber,site)
    print('separate eighth one-match: original held-out projected heights, inverse Hilbert kernel and direct full rectangular ranks',fr,p,z,u,flush=True)
