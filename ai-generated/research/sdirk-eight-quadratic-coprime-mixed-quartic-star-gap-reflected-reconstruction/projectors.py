from star_basis import *
def dz(q):
 ds=q.to_dict();assert all(e[0]==e[3]==e[4]==0 for e in ds);den=lcm(*(int(b.q) for b in ds.values()));cs={a:int(z.p)*(den//int(z.q)) for a,z in ds.items()};n=gcd(*cs.values());return [Z([cs.get((0,j,k,0,0),0)//n for j in range(1+q.degrees()[1])]) for k in range(1+q.degrees()[2])]
def ures(a,b,m,n):
 df,dg=a.degree(),b.degree()
 if not a or not b or (df<m and dg<n):return 0
 return a.resultant(b)*((-1)**(n*(m-df))*b.leading_coefficient()**(m-df) if df<m else a.leading_coefficient()**(n-dg))
def recon(vals,st):
 ff=1;cc=[]
 for j in range(len(vals)):
  a,r=divmod(vals[0],ff);assert not r;cc.append(a);vals=[y-x for x,y in zip(vals,vals[1:])];ff*=j+1
 X=Z([0,1]);P=Z([])
 for k in range(len(cc)-1,-1,-1):P=P*(X-st-k)+cc[k]
 return P
def saveZ(path,z):
 with gzip.open(path,'wb') as w:pickle.dump([int(v) for v in z.coeffs()],w)
def loadZ(path):
 with gzip.open(path,'rb') as w:return Z(pickle.load(w))
def proj(F,Q,tag):
 path=cache('exact-'+tag+'.gz')
 if path.exists():return loadZ(path)
 a,b=map(dz,(F,Q));m,n=len(a)-1,len(b)-1;D=max(x.degree() for x in a)*n+max(x.degree() for x in b)*m;st=-D//2
 k0=time.monotonic();sample=lambda j:int(ures(Z([q(j) for q in a]),Z([q(j) for q in b]),m,n));vals=[sample(j) for j in range(st,st+D+2)];print('full exact integer Sylvester samples',tag,m,n,D,round(time.monotonic()-k0,2),flush=True)
 q=recon(vals[:-1],st);assert q(st+D+1)==vals[-1] and q(st-1)==sample(st-1);q=q//q.content();print('exact primitive original fourth projection',tag,q.degree(),round(time.monotonic()-k0,2),flush=True);saveZ(path,q);return q
def modp(q,p,V):
 data=q.to_dict();res={}
 for (i,j,k,v,w),a in data.items():
  assert not w;co=res.setdefault((i,k),{});co[j]=(co.get(j,0)+int(a.p)*pow(int(a.q),-1,p)*pow(V,v,p))%p
 return {i:[M([res.get((i,k),{}).get(j,0) for j in range(1+max(res.get((i,k),{}),default=-1))],p) for k in range(1+q.degrees()[2])] for i in {z[0] for z in data}}
def interp_mod(samples,p):
 n=len(samples);fact=[1]
 for j in range(1,n):fact.append(fact[-1]*j%p)
 invs=[pow(fact[-1],-1,p)]
 for j in range(n-1,0,-1):invs.append(invs[-1]*j%p)
 fi=invs[::-1];l=M([a*i%p for a,i in zip(samples,fi)],p);r=M([a if not j%2 else -a for j,a in enumerate(fi)],p);c=(l*r).coeffs();x=M([0,1],p)
 def tree(a,b):
  if b-a==1:return M([c[a] if a<len(c) else 0],p),x-a
  t=(a+b)//2;k,m=tree(a,t);v,w=tree(t,b);return k+m*v,m*w
 return tree(0,n)[0]
def modproj(F,G,p,V,tag):
 path=cache(f'outer-{tag}-{p}-{V}.gz')
 if path.exists():
  with gzip.open(path,'rb') as w:return M(pickle.load(w),p)
 ff,gg=[modp(q,p,V)[0] for q in (F,G)];m,n=len(ff)-1,len(gg)-1;D=max(q.degree() for q in ff)*n+max(q.degree() for q in gg)*m;assert D+2<p
 sample=lambda k:int(ures(M([q(k) for q in ff],p),M([q(k) for q in gg],p),m,n));vals=[sample(j) for j in range(D+1)];z=interp_mod(vals,p);assert z(D+1)==sample(D+1) and z(p-1)==sample(p-1) and z;z=z/z.leading_coefficient()
 with gzip.open(path,'wb') as w:pickle.dump([int(a) for a in z.coeffs()],w)
 print('complete reduced fixed-grade secondary projector',p,V,tag,m,n,D,z.degree(),flush=True);return z
def prim_guard(q,label):
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head()
 return {'H':H,'sY':s-Y,'YAB':ev(E,0,Y),'tY':g-Y,'ts':g-s,'tAB':ev(E,0,g),'B0':bs[0],'B1':bs[1],'FC':FC,'St':ev(S,0,g),'Tt':ev(T,0,g),'z':z}[label]
@lru_cache(None)
def H0():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();return scalar(div(mirror(4)[0],div(ev(T,0,g),rv(H*ev(E,0,s)))))
@lru_cache(None)
def universal():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();zz,W,f=early(4);x=y;c=g-1-x;d=g-1+x;k=2-x*x;Su=lambda z:ev(S,0,z);Tu=lambda z:ev(T,0,z)
 n=rv((1-x)*Su(c)*Tu(d)*Tu(g)-(1+x)*Su(d)*Tu(c)*Tu(g)+2*x*k*Su(g)*Tu(c)*Tu(d));b=scalar(div(div(n,rv(x*(x*x-1))),D**2));assert b.degrees()[:3]==(4,21,35) and not op(b,0,1) and not op(b,0,3)
 c0,c1,c2=[op(b,0,j) for j in (0,2,4)];f=ev(f,0,1+x);d0,d1,d2,d3=[op(f,0,j) for j in range(4)];G=div(Tu(g),D)
 m1=rv(c2*d1*d1-c1*d1*d3+c0*d3*d3);m1=div(m1,G);q=m1.gcd(op(T,0,2));m1=div(m1,q);m1=div(m1,bs[0]) if not m1%bs[0] else m1
 m2=div(rv(c2*d0*d0-c1*d0*d2+c0*d2*d2),G);m1,m2=map(scalar,(m1,m2));assert m1.degrees()[1:3]==(59,81) and m2.degrees()[1:3]==(66,93),(m1.degrees(),m2.degrees())
 return H0(),m1,m2
@lru_cache(None)
def sectors(case):
 if case=='fourth':F,Q=mirror(4)[:2]
 elif case=='fifth':F,Q=H0(),mirror(5)[1]
 else:F,Q,_=universal()
 f=proj(F,Q,case);assert f.degree()=={'fourth':6471,'fifth':5208,'all':6564}[case];zs=f.factor()[1];print('original fourth spectrum',case,[(n.degree(),m) for n,m in zs],flush=True);return zs
if __name__=='__main__':sectors(os.environ.get('RK8_CASE','fourth'))
