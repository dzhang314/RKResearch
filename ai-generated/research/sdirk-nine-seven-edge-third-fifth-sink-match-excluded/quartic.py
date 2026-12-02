from system import *
def quartpair(q,u,s,p,E,t,K):
 Q,x=cc.dual(s,p,K,lambda a:K(1)/a);I=Q(1);z=Q(0);c=3*Q(q);ii=7*Q(q);g=curve.head(Q(q),Q(u),x,Q(s)-x,Q,Q.inv);H=g['old'];U=curve.fac(H[:4]);uc=curve.ev(U,c);w=g['sc'];L=g['L'];M=g['m'];l3=L(3);S=[Q(t),-g['Y'],g['D']];B=g['B'](Q(t));ps=lambda v:M(2,curve.mul(S,v))-M(3,curve.mul(B,v));E=list(map(Q,E));ast=M(3,curve.mul(E,l3));ds=ps(l3);r=[]
 for j,h in enumerate(H):
  if j==4:a,d,r4=w*ast,w*ds,M(4,U)
  else:
   v=curve.fac(H[:j]+H[j+1:4]);vc=curve.ev(v,c);a=uc*M(3,curve.mul(E,v))-w*ast*vc;d=uc*ps(v)-w*ds*vc;r4=-vc*M(4,curve.mul([-c,I],v))
  W=curve.ev(B,h)*a+curve.ev(E,h)*d;l=ii-h;ll=curve.ev(L(2),l);h3=ll*curve.ev(S,h)*a-curve.ev(l3,l)*W;h4=ll*curve.ev(E,h)*curve.ev(S,h)*r4-curve.ev(L(4),l)*W;r.append([h3,l*h3,h4,-curve.ev(L(4),h)*W])
 assert all(v.b==K(0)for j in (0,1,4)for v in r[j]);assert all(a.a+s*a.b==b.a and -a.b==b.b for a,b in zip(r[2],r[3]))
 Z=[[v.a for v in r[j]]for j in (0,1,4)]+[[v.a for v in r[2]],[v.b for v in r[2]]];return [det([Z[i]for i in js])for js in combinations(range(5),4)]
