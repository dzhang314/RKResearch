"""All symmetric gamma fibers and BOTH original ordered ratios at two complete places."""
from projection import *
from flint import fmpz_mod_poly_ctx as MP,fq_default_ctx as FF,fq_default_poly_ctx as FP
from itertools import permutations
from functools import reduce
def scalar(a):return list(map(int,a.to_list()))
def ratioFit(q,h,g,S,P):
 F0=lambda a:q(a)%h
 def iv(a):
  d,x,_=F0(a).xgcd(h);assert d.is_one();return F0(x)
 g=F0(g);u=F0(q.gen());v=F0(q([S])-u);zero=F0(0);one=F0(1)
 def det(m):
  n=len(m);s=zero
  for p in permutations(range(n)):
   a=F0((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i)))
   for i,j in enumerate(p):a=F0(a*m[i][j])
   s=F0(s+a)
  return s
 def interp(xs,ys):
  out=[zero]*3
  for i,x in enumerate(xs):
   a,b=[y for j,y in enumerate(xs)if j!=i];v=F0(ys[i]*iv((x-a)*(x-b)));out=[F0(y+v*z)for y,z in zip(out,[a*b,-a-b,one])]
  return out
 def at(a,x):return F0(a[0]+x*(a[1]+x*a[2]))
 leg=lambda x:F0(70*x**4-140*x**3+90*x*x-20*x+1)
 def initial(s,rev):
  b=F0(1+2*s-s*s);k=F0(4*s-b*(2-s));j=F0(4*s**3-12*s**2+3*s+2);z=[one,b,F0(-b*j*iv(k))];ls=[one,F0(1+s),F0(1+2*s)];xs=[F0(1-g*t)if rev else F0(g*t)for t in ls];return interp(xs,z),interp(xs,[F0(leg(x)*iv(y))for x,y in zip(xs,z)]),interp(ls,z)
 df,pf,tf=initial(u,False);dr,pr,tr=initial(v,True)
 rows=[[pr[i],-pf[i],df[i],-dr[i]]for i in range(3)];co=[F0((-1)**j*det([r[:j]+r[j+1:]for r in rows]))for j in range(4)];assert F0(co[0]*co[3]-co[1]*co[2]).is_zero();iv(co[0]);iv(co[1])
 W=lambda w:F0(eq.q.central(w,g,u,v));D=W('INN');a=F0(W('CNN')*iv(D));d=F0(W('NNC')*iv(D))
 def fourth(s,df,pf,T,c,local):
  beta=F0(1+2*s-s*s);x=F0(local*iv(g));U=F0(x*(T[0]+x*(T[1]*iv(2)+x*T[2]*iv(3)))-at(T,x));V=F0((x-1)*iv(beta)-T[1]*iv(2)-T[2]*(1+x+(x-1)*iv(beta))*iv(3));iv(V)
  return F0(leg(c)*V**2-U*V*at(pf,c)),F0(U*(U-V*at(df,c)))
 n,b=fourth(u,df,pf,tf,a,a);nr,br=fourth(v,dr,pr,tr,d,F0(1-d))
 r=F0(-n*co[1]+b*co[2]);t=F0(-nr*co[0]+br*co[3])
 # In the full two-root algebra, invertibility, not merely being nonzero, excludes every ordered lift.
 def norm(z):return z[0]**2+S*z[0]*z[1]+P*z[1]**2
 assert not norm(r).is_zero()and not norm(t).is_zero() and r.gcd(h).is_one()and t.gcd(h).is_one()
 return norm(r),norm(t)
def run():
 data=[];jobs=[]
 for p in (1009,1013):
  (M,J,G,C,I,B),gf,_,_=split(p);fs=sorted(gf.factor()[1],key=lambda w:(w[0].degree(),str(w[0])));place=[]
  for f,e in fs:
   assert e==1 and f.degree()>1;K=FF(modulus=MP(p)(list(map(int,f))),var='g');g=K.gen();q=FP(K)
   def tab(z):
    dg,ds,dp=z.degrees();a=z.to_dict()
    return [[K(list(map(int,F([int(a.get((i,j,t),0))for i in range(dg+1)],p)%f)))for j in range(ds+1)]for t in range(dp+1)]
   cc,ii,jj=[q(tab(z)[0])for z in (C,I,B)];assert cc.degree()==9
   sig=cc.gcd(ii).gcd(jj);assert sig.degree()==1;S=-sig[0]/sig[1]
   a,b,t=[q([q(poly)(S)for poly in tab(z)])for z in [M,J,G]];assert [z.degree()for z in(a,b,t)]==[3,3,14]
   rp=a.gcd(b).gcd(t);assert rp.degree()==1;P=-rp[0]/rp[1];h=q([P,-S,1]);assert h.gcd(h.derivative()).is_one();shape=sorted(z.degree()for z,k in h.factor()[1]);nf,nr=ratioFit(q,h,g,S,P)
   ff=list(map(int,f));vn=scalar(nf);rn=scalar(nr);jobs.append([p,ff,vn]);jobs.append([p,ff,rn]);place.append(dict(gamma=ff,sigma=scalar(S),pi=scalar(P),shape=shape,forward=vn,reflected=rn))
   print('p',p,'gamma degree',f.degree(),'sigma/pi gcds 1/1 degree, ordered quadratic',shape,': both fourth mismatch norms units')
  data.append(dict(p=p,parts=place))
  assert sum(len(z['gamma'])-1 for z in place)==726
 out=D/'fibres.json';all0=dict(places=data,units=jobs)
 if '--emit'in sys.argv:out.write_text(json.dumps(all0,separators=(',',':'))+'\n')
 else:assert all0==json.loads(out.read_text())
if __name__=='__main__':run()
