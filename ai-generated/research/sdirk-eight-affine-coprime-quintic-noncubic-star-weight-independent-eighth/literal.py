"""Entire coefficient arrays from direct head, pole, terminal and actual fifth-tap readings."""
from origin import NP,MC,combinations
from functools import reduce
def ip(xs,ys,n,p):
 X=NP([0,1],p);v=NP([],p);d=NP([1],p)
 for x,y in zip(xs[:n+1],ys[:n+1]):v+=d*((y-int(v(x)))*pow(int(d(x)),-1,p)%p);d*=X-x
 assert all(int(v(x))==y%p for x,y in zip(xs,ys));return v
def grids(p,v,u):
 inv=lambda a:pow(int(a)%p,-1,p);pr=lambda xs:reduce(lambda a,b:a*b%p,xs,1);sdeg=(3,5,4,6);gdeg=(13,17,17,21);A,B=(2+2*v)%p,(2-2*v)%p;ha,hb=(A-1)*inv(2)%p,(B-1)*inv(2)%p;k=(1+2*u-u*u)%p;E=lambda Y:(Y-A)*(Y-B)%p;H=lambda Y:(6-18*Y+9*Y**2-Y**3)*inv(8)%p;L=lambda X:(70*X**4-140*X**3+90*X**2-20*X+1)*inv(70)%p;Q=lambda X:(20*X**3-30*X**2+12*X-1)*inv(20)%p
 ss=[s for s in range(p) if s not in (A,B) and (3*s-1)*inv(2)%p not in (A,B,s)][:10];gg=[];grows=[];checks=0
 for g in range(1,p):
  a,b,x,c=g*A%p,g*B%p,(1-g)%p,(1-(1+u)*g)%p;P=(a,b,c,x);la,lb=L(a),L(b);ha0,hb0=H(A),H(B);assert (ha,hb)==(ha0,hb0)
  if len(set(P))!=4 or not la*lb:continue
  E4=pr((x-a,x-b,c-a,c-b));delta=(b-a)*la*lb%p;V=pr(z-y for y,z in combinations(P,2));den=[pr(t-other for other in P if t!=other) for t in P]
  ell=lambda Y:((B-Y)*la*inv(ha)+(Y-A)*lb*inv(hb))*inv(B-A)%p;D=lambda Y:(L(g*Y)-ell(Y)*H(Y))*inv(E(Y))%p
  rx=[n for n in range(20) if n not in P][:5];prr=[]
  for r in rx:
   def sj(X):
    S=L(X)*((b-X)*lb*(a-r)*ha+(X-a)*la*(b-r)*hb)%p;J=(delta*Q(X)-L(X)*((b-X)*lb*Q(a)+(X-a)*la*Q(b)))%p;return S,J
   Sx,Jx=sj(x);Sc,Jc=sj(c);C0=(2*(x-r)*Jc-k*(c-r)*Jx)%p;E0=(2*(x-r)*Sc-k*(c-r)*Sx)%p
   def F(X):
    S,J=sj(X);return (C0*S-E0*J)*inv(delta)%p
   X0=F(x)*inv(x-r)%p;assert F(a)==C0*(a-r)*ha%p and F(b)==C0*(b-r)*hb%p and 2*F(c)%p==k*(c-r)*X0%p
   ww=[X0*(a-r)*la*inv(ha),X0*(b-r)*lb*inv(hb),2*C0*(c-r)*L(c)*inv(k),C0*(x-r)*L(x)]
   def R(X):return V*sum(w*pr(X-t for t in P if t!=e)*inv(d) for e,w,d in zip(P,ww,den))%p
   def Hraw(s):return (F(g*s)-C0*(g*s-r)*H(s))*inv(E(s))%p
   def Lraw(s):return (V*X0*(g*s-r)*L(g*s)-H(s)*R(g*s))*inv(E(s))%p
   vs=[[] for i in range(4)]
   for s in ss:
    y=(3*s-1)*inv(2)%p;ht,lt=Hraw(s),Lraw(s);U=(ell(y)+4*D(s)*(5-s)*inv(3))%p;v5=(D(y)-D(s))*inv(y-s)%p
    if U:
     change=E(y)*(y-s)*v5*inv(U)%p;hy=(H(y)+change)%p;m0,m1,m2=(y-1-2*hy)%p,(y*y*inv(2)-y-2*hy)%p,(y**3*inv(3)-y*y-4*hy*inv(3))%p;taps=[]
     for e,f,h in ((A,B,s),(B,s,A),(s,A,B)):taps.append((m2-(f+h)*m1+f*h*m0)*inv((e-f)*(e-h))%p)
     assert all(sum(z*e**j for z,e in zip(taps,(A,B,s)))%p==m for j,m in enumerate((m0,m1,m2)));am=sum(z*h for z,h in zip(taps,(ha,hb,H(s))))%p
     assert (taps[2]*E(s)-8*change*inv(3))%p==0 and (am-E(y)*inv(4)-(5-s)*change*inv(3))%p==0
     assert (4*D(s)*am-E(y)*D(y)+ell(y)*change)%p==0;checks+=1
    vals=(ht,(U*(Hraw(y)-ht)*inv(y-s)-C0*(g*y-r)*v5)%p,lt,(U*(Lraw(y)-lt)*inv(y-s)-v5*R(g*y))%p);divs=(g*v,g*v,g**3*E4,g**3*E4)
    for i,(n,d) in enumerate(zip(vals,divs)):vs[i].append(n*inv(d)%p)
   prr.append([ip(ss,vv,n,p) for vv,n in zip(vs,sdeg)])
  qq=[[[ip(rx,[int(z[i][j]) for z in prr],2,p)[t] for j in range(n+1)] for t in range(3)] for i,n in enumerate(sdeg)];gg.append(g);grows.append(qq)
  if len(gg)==25:break
 C=MC.get(('g','s'),p);out=[]
 for i,dg in enumerate(gdeg):
  row=[]
  for t in range(3):
   D={}
   for j in range(sdeg[i]+1):
    q=ip(gg,[int(a[i][t][j]) for a in grows],dg,p)
    for k,v0 in enumerate(q.coeffs()):D[k,j]=int(v0)
   row.append(C.from_dict(D))
  out.append(row)
 assert checks>1000;print('literal',p,'all four complete three-variable rows from 25 diagonals x 5 poles x 10 fourths, genuine fifth predecessor checks',checks,flush=True);return out
