from itertools import combinations
from linkfront import *
def run():
 bx,det,rho,off=contraction(scal,['.1424360513','.0390141347'],2,radius='1e-120');g=scal(*bx,True);vs,p,me,wt,M0=g['vs'],g['p'],g['me'],g['wt'],g['M0'];weights=[wt[i]for i in (1,3,5,6)];ks=[]
 for j,z in enumerate(vs):
  co=hull(vs[:j]+vs[j+1:]);ks.append(g['fun'](0,co)/nz(pp(co,z)))
 [nz(k)for k in ks];W=[k/nz(w*pp(M0,z))for k,w,z in zip(ks,weights,vs)];C=inter(vs,W);Qm=g['L0'][0]*g['L0'][2]-g['L0'][1]**2;nz(Qm);print('already earned primary two-by-two minor, rough-at-12 separate',Qm.str(12));z2=Z
 for i,m in enumerate(me):
  G=hull([Z]+me[:i]+me[i+1:]);L=inter([O,m],[-pp(C,x)/nz(pp(p,x))for x in (O,m)]);pi0=add(C,mul(p,L));mu=[sum((k*z**j/nz(z-m)for k,z in zip(ks,vs)),Z)for j in range(5)];lam=[pp(pri(mul(pi0,pri([Z]*j+G))),O)for j in range(4)];tabs=[determinant([[v[k]for k in ix]for v in(mu[:4],mu[1:],lam)])for ix in combinations(range(4),3)];[nz(v)for v in tabs]
  # Independent integral/quadrature versions of *all three* rows, and companion identity μ(XS)=m μ(S)+L₀(S).
  check([mu[j]-pp(pri([Z]*j+mul(pi0,G)),O)for j in range(5)],'1e-80');check([lam[j]-sum((ww*pp(pi0,x)*pp(pri([Z]*j+G),x)for x,ww in zip(g['nodes'],wt)),Z)for j in range(4)],'1e-80');check([mu[j+1]-m*mu[j]-g['L0'][j]for j in range(4)],'1e-81');print('measured at 12',m.str(11),'four required zero minors, each excluded',*[v.str(9)for v in tabs])
 return locals()
if __name__=='__main__':run()
