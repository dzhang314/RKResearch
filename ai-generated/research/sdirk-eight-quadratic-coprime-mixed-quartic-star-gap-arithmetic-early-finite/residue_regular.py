"""Secondary fourth projections: retain all formal inner/outer grades; final gcd gives an upper, not a claimed lift."""
from infinity import *
def red3(q,p,V=0):
 C=nmod_mpoly_ctx.get(('x','s','t'),p);mp=modp(q,p,V);z={}
 for i,zs in mp.items():
  for k,a in enumerate(zs):
   for j,x in enumerate(a.coeffs()):
    if x:z[i,j,k]=int(x)
 return C.from_dict(z)
def do_mod(AA,BB,m,n,D,p,name):
 path=cache('diagnostic-'+name+'-'+str(p)+'.gz')
 if path.exists():
  with gzip.open(path,'rb') as io:return M(pickle.load(io),p)
 assert D+2<p
 def sample(j):return int(ures(M([q(j) for q in AA],p),M([q(j) for q in BB],p),m,n))
 vv=[sample(j) for j in range(D+1)];q=interp_mod(vv,p);assert q(p-1)==sample(p-1) and q(D+1)==sample(D+1) and q;q/=q.leading_coefficient()
 with gzip.open(path,'wb') as io:pickle.dump([int(x) for x in q.coeffs()],io)
 print('complete diagnostic padded secondary',name,m,n,D,q.degree(),flush=True);return q
def pres(i,p,V=0):
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();u=y;zz,W,f=early(i);k=1+2*u-u*u;t=g;c=t-u;St=ev(S,0,t);Tt=ev(T,0,t)
 ra=div(rv((t-zz)*ev(S,0,c)*Tt-k*(c-zz)*St*ev(T,0,c)),u);B2=geom()[-1];rhs=[ra,B2,ev(W,0,t-2*u)];L6=placement(i)[-1];FF=modp(L6,p,V)[0];m=len(FF)-1;ds=L6.degrees()[1];fc=red3(f,p,V)
 yields=[];G=save_pair(0);N=modproj(L6,G,p,V,'arithEarlySixth'+str(i));print('initial primary',i,p,N.degree(),flush=True)
 for j,q in enumerate(rhs):
  g0=red3(q,p,V);assert fc.degrees()[0]==f.degrees()[0] and g0.degrees()[0]==q.degrees()[0];R=fc.resultant(g0,0);co=R.to_dict();BB=[M([int(co.get((0,ss,k),0)) for ss in range(R.degrees()[1]+1)],p) for k in range(R.degrees()[2]+1)];qD=q.degrees();ff=f.degrees();n=ff[2]*qD[0]+qD[2]*ff[0];ds2=ff[1]*qD[0]+qD[1]*ff[0]
  rr=do_mod(FF,BB,m,n,ds*n+ds2*m,p,'arithEarly'+str(i)+'co'+str(j)+(('v'+str(V)) if V else ''));N=N.gcd(rr);print('new diagnostic common diameter',i,p,j,N.degree(),flush=True)
 ref=sectors('fourth');ref2=origmid();unique={tuple(int(a) for a in n.coeffs()):'R'+str(i) for i,(n,k) in enumerate(ref)};unique.update({tuple(int(a) for a in n.coeffs()):'M'+str(i) for i,(n,k) in enumerate(ref2)})
 rem=N;parts=[]
 for nn,name in unique.items():
  n=M(list(nn),p);col=rem.gcd(n);cc=[]
  while col.degree()>0:cc.append(col.degree());rem=rem//col;col=rem.gcd(n)
  if cc:parts.append((name,n.degree(),cc))
 print('diagnostic common fourth vs existing original factors',i,p,parts,'unseen degree',rem.degree(),flush=True)
 if rem.degree():print('unseen residual factors',[(v.degree(),k,str(v)[:90]) for v,k in rem.factor()[1]],flush=True)
 return N
if __name__=='__main__':
 p=int(os.environ.get('RK8_PRIME','65537'));i=int(os.environ.get('RK8_SITE','5'));pres(i,p,int(os.environ.get('RK8_V','0')))
