from source import *
from hashlib import sha256
ps=[[(1019,913),(1021,871)],[(1009,72),(1021,236)],[(1009,50),(1013,929)]]
def run():
 out=[]
 for j in range(3):
  hs=columns(j);deg,cap,nn,e,res=exact(j,hs);f=Z(FACES[j]);assert len(f.factor()[1])==1 and f.factor()[1][0][0]==f and e==24 and nn==[156,174,174][j]
  digest=sha256(repr([[int(z)for z in a]for a in res]).encode()).hexdigest();ph=[]
  for p,u in ps[j]:
   ff=nmod_poly(FACES[j],p);assert ff.degree()==f.degree()and ff(u)==0 and ff.derivative()(u)!=0;ctx=fmpz_mod_mpoly_ctx.get(('g','v'),p);T=nmod_poly([0,1],p);z=nmod_poly(list(map(int,sum((u**k*w for k,w in enumerate(res)),Z([])))),p);z,rm=divmod(z,T**e);assert rm.is_zero()and z.degree()==nn-e and z[0]
   hh=[fmp(h,p,u,ctx)for h in hs];assert [w.degrees()[1]for w in hh]==[6,6,6,15];ls=[]
   for i,k in combinations(range(4),2):
    w=hh[i].resultant(hh[k],1);c=w.to_dict();assert all(r==0 for a,r in c);a=nmod_poly([c.get((i,0),0)for i in range(w.degrees()[0]+1)],p);ls.append(a)
   a,b=divmod(ls[0],T**e);assert b.is_zero()and a*z.leading_coefficient()==z*a.leading_coefficient();z=z*pow(int(z.leading_coefficient()),-1,p)
   assert reduce(lambda a,b:a.gcd(b),[z]+ls[1:]).is_one();ell,W=next((h,w)for h in range(1,200)if(w:=sum((h**i*x for i,x in enumerate(ls[1:])),nmod_poly([],p))%z).gcd(z).is_one());ph.append(dict(p=p,u=u,source=list(map(int,z)),rr=[list(map(int,q))for q in ls],ell=ell,w=list(map(int,W))))
   print('occupied site',j,'ratio field degree',f.degree(),'place',p,u,'raw six projection degrees',*[x.degree()for x in ls],'complete strict gcd one')
  print('original first wedge projection nominal/exact/zero-order/strict degree',cap,nn,e,nn-e)
  out.append(dict(site=j,field=FACES[j],inputG=deg,nominal=cap,degree=nn,order=e,sha=digest,places=ph))
 return out
if __name__=='__main__':
 xs=json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':(R/'controls.json').write_text(xs)
 else:assert (R/'controls.json').read_text()==xs
