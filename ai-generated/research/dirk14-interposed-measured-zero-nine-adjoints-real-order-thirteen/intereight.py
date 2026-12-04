from interlocal import *
from interdisc import discr
import sys
def Dco(w):
 def det(h):
  a=[Z,h]
  for j in range(1,6):a.append(w*a[-1]+mu[j])
  return M([[a[j+2]-v*a[j+1],mu[j+2]-v*mu[j+1],a[j+3]/(j+3)-v*a[j+2]/(j+2),-v**j/((j+2)*(j+3))]for j in range(4)]).det()
 c=det(Z);ps=det(O);ng=det(-O);return ps+ng-2*c,ps-ng
def defl(w):
 a,b=Dco(w);return b*pb(w)-2*a*K(w)
def eighth(seed):
 w=rt(defl,seed);nz(Dco(w)[0]);nz(pb(w));nz(qb(w))
 xs=x+[w];gg=g+[pb(w)/qb(w)];VV=[[p(t)+f*l(t)for f,t in zip(gg,xs)]for p,l in zip(sc,mk)];TT=[[p.integral()(t)+f*e(t)for t,f in zip(xs,gg)]for p,e in zip(sc,adj)];W7=M(VV[:7]);r=sole(W7,[r[-1]for r in TT[:7]]);zero(dot(r,VV[7])-TT[7][-1]);nz(W7.det());pd0=w;H=prod((X-z for z in hs+[w]),start=P([O]));gp=[pb(z)/qb(z)for z in hs+[w]]
 mom=[sum((z**j/(f*H.derivative()(z))for z,f in zip(hs+[w],gp)),Z)for j in range(1,7)];fa=mom[0]/nz(-K(w)/pb(w));a=[Z,-K(w)/pb(w)];
 for j in range(1,6):a.append(w*a[-1]+mu[j])
 for h1,h2 in zip(mom,a[1:]):zero(h1-fa*h2)
 A4=[[mom[j+1]-v*mom[j],mom[j+2]-v*mom[j+1]]for j in range(4)];nzm=nz(M(A4[:2]).det())
 if __name__=='__main__':print('fifth',w.str(12),'physical c',(1-d*w).str(12),'lower determinant',W7.det().str(8),'two moment rank',nzm.str(6),'deflation derivative exterior',Dco(w)[0].str(6))
 return xs,gg,cols+[r]
def sixth(seed,prt=False):
 xs,gg,rows=eighth(seed);hs5=hs+[xs[-1]];H5=prod((X-z for z in hs5),start=P([O]));pgi=[i for i,x in enumerate(gg)if 0 not in x];ks=sc[:7]+[X**5,P([])];ls=mk[:7]+[P([]),X**2];Vnew=[[p(t)+g*l(t)for t,g in zip(xs,gg)]for p,l in zip(ks,ls)];der=[a*qb for a in adj[:7]]
 for j in (7,8):
  newq=ipt(hs5,[qb(xs[i])/gg[i]*(dot(rows[i],Vnew[j])-ks[j].integral()(xs[i]))for i in pgi]);der.append(newq)
 hm=M(Vnew[:7]);kern=[sole(hm.transpose(),[-z for z in a])+[O if i==j else Z for j in (7,8)]for i,a in enumerate(Vnew[7:],7)]
 F=[];G=[]
 for k in kern:
  kp=sum((p*a for p,a in zip(ks,k)),P([]));lp=sum((p*a for p,a in zip(ls,k)),P([]));ep=sum((p*a for p,a in zip(der,k)),P([]))
  p1,r=divmod(qb*kp+pb*lp,H5);[zero(q)for q in r.coeffs()];p2,r=divmod(qb*qb*kp.integral()+pb*ep,H5);[zero(q)for q in r.coeffs()];F.append(p1);G.append(p2)
 ge=F[0]*G[1]-F[1]*G[0];nz(ge[4])
 return xs,gg,rows,ks,ls,der,F,G,ge
