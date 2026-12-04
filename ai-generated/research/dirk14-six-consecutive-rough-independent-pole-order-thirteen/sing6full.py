from sing6geometry import *
eta=A('-.4');a=A('.411');q=params(eta,a);qm,qb,fish,H3,S1,ea,wa,la,gf,eighth=[q[k]for k in('qm','qb','fish','H3','S1','ea','wa','la','gf','eighth')]
hs=[rt(H3,z)for z in('.3314054544','.84036604816','1.63455771123')]+[O,w5,u6];b=rt(eighth,'1.2901006533');term,C3,kap=comp(q,a,b,hs[:3]);fresh=[rt(C3,z)for z in('.07057877247','.08600660781','.8172246544')];GS=hull0(old+[a*s,b*s]+fresh+term);RB=S1(1-scale*X)
def U(z):return z,omega(z),Z,Z
def rg(z):return z,kap*qm(z)**2*S1(z)/nz(pm(z)*GS.derivative()(z)),lam*pm(z),fish(z)
def gen():
 hide=oldmark[1]*s**4;rows=[U(Z),(s*u,Z,hide,hide/nz(s*u-eta)),rg(old[0]),rg(old[1]),rg(old[2]),U(s),rg(a*s),rg(b*s)]+[rg(t)for t in fresh]+[U(n),U(m)]+[rg(t)for t in reversed(term)]+[U(O)]
 c,bw,f,g=map(list,zip(*rows));return c,bw,f,g,[Z,s**3*u**3/6]+[Z]*18
xs=[Z]+hs+[v];gs=[Z]+[pb(t)/nz(qb(t))for t in hs]+[Z];kpoly=[X**j for j in range(4)]+[P([]),X**4,P([]),X**5,P([])];lpoly=[P([])]*4+[P([O]),P([]),X,P([]),X**2]
V=[[p(t)+z*l(t)for t,z in zip(xs,gs)]for p,l in zip(kpoly,lpoly)];der=[P([]),P([]),RB*(hs[0]**3/(6*gs[1]))]
def tgt(j,i):return kpoly[j].integral()(xs[i])+gs[i]*der[j](xs[i])/nz(RB(xs[i]))
def row(k):return sole(M([r[:k]for r in V[:k]]),[tgt(j,k-1)for j in range(k)])
ll=[row(i)for i in(1,2,3)]
def interp(j):
 h=len(ll)-1;return fit0(hs[:h],[(dot(r,V[j])-kpoly[j].integral()(xs[i]))/gs[i]for i,r in enumerate(ll)if i])
for j in (3,4):der.append(interp(j)*RB)
ll.append(row(4))
for j in (5,6):der.append(interp(j)*RB)
ll+=[row(5),row(6)]
for j in (7,8):der.append(fit0(hs[:5],[RB(xs[i])*(dot(rr,V[j])-kpoly[j].integral()(xs[i]))/gs[i]for i,rr in enumerate(ll)if i]))
ll+=[row(7),row(8)]
for i,rr in enumerate(ll):
 for j in range(9):
  er=dot(rr,V[j])-tgt(j,i);assert 0 in er and abs(er)<A('1e-110'),(i,j,er)
