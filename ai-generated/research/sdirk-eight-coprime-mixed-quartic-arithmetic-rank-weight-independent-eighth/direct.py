"""Independent low-dimensional determinants and original four-ordinary auxiliary identity on actual algebraic rank-loss readings."""
from quietrank import *
from flint import nmod,nmod_mpoly_ctx
from sympy import primerange,sqrt_mod
def run(samples=9):
 Q,F,G,h,hs,J,D,A,B,C,L,TC,TL=geometry0();P=rankP();UU,GG,zz=exactthird();a,b,H=original();rho,rrr=primary();rs=[*rho,rrr];
 def ev1(q,i,vals,p):
  d=[nmod(0,p)]*(1+q.degrees()[i])
  for ks,c in q.to_dict().items():
   z=nmod(int(c.p),p)/nmod(int(c.q),p)
   for k,v in enumerate(ks):
    if k!=i and v:z*=vals[k]**v
   d[ks[i]]+=z
  return M(d,p)
 for p in (65537,65521,12007):
  vv=sqrt_mod(2,p,all_roots=True);assert len(vv)==2;cc0=nmod_mpoly_ctx.get(('s','t'),p);ns=[]
  for v in vv:
   def pol(q):
    dd={}
    for (i,j,s,t,k),c in q.to_dict().items():assert not(i or j);dd[s,t]=(dd.get((s,t),0)+int(c.p)*pow(int(c.q),-1,p)*pow(int(v),k,p))%p
    return cc0.from_dict(dd)
   ar=[pol(g) for g in (a,b,H)];assert [q.degrees()[0] for q in ar]==[11,11,9];row=[]
   for g in ar[1:]:
    res=ar[0].resultant(g,0);d0=res.to_dict();assert all(not i for i,t in d0);row.append(M([int(d0.get((0,k),0)) for k in range(1+res.degrees()[1])],p))
   ns.append(row)
  for x,y,u in zip(ns[0],ns[1],rs[:2]):
   q=x*y;ux=M(list(map(int,u.coeffs())),p);assert q.degree()==ux.degree()==u.degree() and q*ux.leading_coefficient()==ux*q.leading_coefficient()
  print('two coefficientwise independent direct bivariate Sylvesters, both signs',p,[q.degree() for q in rs[:2]],flush=True)
 nr=next(n for n,k in rs[2].factor()[1] if n.degree()==84);cnt=0
 for p in primerange(12000,20000):
  p=int(p);vvs=sqrt_mod(2,p,all_roots=True);N=lambda a:nmod(a,p);X=M([0,1],p)
  if not vvs:continue
  for x0,m in M(list(map(int,nr.coeffs())),p).roots():
   for v in map(N,vvs):
    vs=[None,None,None,x0,v];s1=[ev1(u,2,vs,p) for u in (a,b,H)];g=s1[0].gcd(s1[1]).gcd(s1[2]);
    if g.degree()!=1:continue
    s=-g[0]/g[1];vs[2]=s;ys=[ev1(u,1,vs,p) for u in (Q,F,G)];yy=ys[0].gcd(ys[1]).gcd(ys[2]);
    if yy.degree()!=1:continue
    Y=-yy[0]/yy[1];vs[1]=Y;read=lambda q:ev1(q,0,vs,p);aa,bb,hs0,jj,d0,hn=[read(q)[0] for q in (A,B,hs,J,D,h)];pts=(aa,bb,s,Y);U=x0+1
    if len(set(map(int,pts)))!=4 or min(map(bool,(hs0,jj,d0,hn,U)))==False:continue
    m0=(1+3*v)/2;hsites=((aa-1)/2,(bb-1-m0)/2,hs0,hn/jj);c=X**3-3*U*X*X/2+3*U*U*X/5-U**3/20;l=X**4-2*U*X**3+9*U*U*X*X/7-2*U**3*X/7+U**4/70
    def fit(xs,vs):
     f=M([],p);w=M([1],p)
     for j,h in zip(xs,vs):f+=w*((h-f(j))/w(j));w*=X-j
     return f
    def ex(f,q):a,r=divmod(f,q);assert r.is_zero();return a
    tc,tl=[fit(pts[:3],[g(j)/u for j,u in zip(pts,hsites)][:3]) for g in (c,l)];assert tc(Y)*hsites[-1]==c(Y) and tl(Y)*hsites[-1]==l(Y);B4=(X-aa)*(X-bb)*(X-s)*(X-Y);q=ex(c*tl-l*tc,B4);gap=2*q(x0-X)-(1+2*X-X*X)*q(x0);phi=X**3-4*X**2-X+2;assert read(P)==d0*q and read(UU)==d0*gap and read(GG)[0]==phi.resultant(d0*gap)
    done=0
    for lam in (2,3,5,7,11,13):
     S=lam*c+l;T=lam*tc+tl
     if any(S(a)==0 for a in pts):continue
     raw=T*T*l;w=ex(raw+S*fit(pts,[-raw(a)/S(a) for a in pts]),B4);assert w==T[2]*tl[2]*S-lam*T*q
     for u in (3,4,7):k=1+2*u-u*u;assert 2*q(x0-u)-k*q(x0)==gap(u)
     done+=1
    assert done;cnt+=1;print('independent rank-loss head and auxiliary physical fit',p,int(x0),int(s),int(Y),int(v),done,flush=True)
    if cnt>=samples:return
 raise AssertionError('too few generic rank-loss points')
if __name__=='__main__':run()
