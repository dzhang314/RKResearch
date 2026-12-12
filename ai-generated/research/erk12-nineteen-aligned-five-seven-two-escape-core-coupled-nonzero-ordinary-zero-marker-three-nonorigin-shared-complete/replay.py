#!/usr/bin/env python3
# Characteristic-zero proof in README; below are its bounded split-good-place checks.
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import permutations
from collections import Counter
P=1697; C=fmpz_mod_poly_ctx(P); X=C.gen(); z0=C(0); D=C([-1,20,-120,300,-330,132]); rr=sorted(int(r) for r,m in D.roots())
assert rr==[216,337,849,1361,1482]
iv=lambda a:pow(int(a)%P,-1,P); n=lambda a:int(a)%P
f=lambda x:x*x*(2-x)
w=lambda x,v:(-x**3*(3*x*x-15*x+20)+(14-3*x*x-3*x)*v)*iv(12)
def comp(U,A,B):
 return sum((U[i]*B**i*A**(U.degree()-i) for i in range(U.degree()+1)),z0)
first=Counter(); debug=[]; Ectx=fq_default_ctx(P,2,var='u'); EZ=fq_default_poly_ctx(Ectx); Z=EZ.gen(); ez=lambda a:Ectx(n(a))
for a,b,c in permutations(rr,3):
 t=n(a*iv(2)); B=n(b*iv(t)); Cc=n(c*iv(t))
 G0=((X*D)//((X-a)*(X-b)*(X-c))).compose(t*X)
 assert G0(1)!=0 and len({0,1,2,B,Cc})==5
 G=G0*iv(G0(1)); H,rem=divmod(G-f(X),X*(X-1))
 if rem!=0 or H.degree()!=1: debug.append(('H',a,b,c,str(H),str(rem)));continue
 R0=n(-H[0]*iv(H[1]))
 if R0 in (0,1,2,B,Cc):debug.append(('R guard',a,b,c,R0));continue
 for S,L in permutations([B,Cc,R0],2):
  e=n(S+L);j=n(S*L);U=n(7*e-3*j-16); q2=n(4-2*e+j)
  if U==0 or q2==0 or j==0: debug.append(('U',a,b,c,S,L));continue
  R=f(X)+2*X*(X-1)*(X-2-U)*iv(U);q=6*q2*X*iv(U)
  E=G*G-G*R-q*w(X,G)
  A=(3*e-6)*X-3*j; Bn=3*j*(X-2)
  cut=X*X*(X-1)
  for zz in (S,L):
   if zz not in (B,Cc):cut*=X-zz
  E1,rem=divmod(E,cut)
  if rem!=0 or E1.degree()!=6-cut.degree():debug.append(('E',a,b,c,S,L,str(E1),str(rem)));continue
  # Fresh regular clock cannot be zero/harmonic; guard only needed if outside the old anchors.
  if E1.gcd(H).degree()!=0 and R0 not in (S,L):debug.append(('fresh harmonic',a,b,c,S,L));continue
  M=comp(E1,A,Bn)
  GG=-(X-1)*(3*X-7)*iv(3)-(X-1)*(X*X-e*X+j)*iv(3*q2)
  K=(X-2)*w(X,G)-G*GG
  Lp=-X*(X-2)**2*(G-f(X))*iv(6)
  g2=E1.gcd(M)
  if g2.degree()>0:
   # Evaluate the true second cross-difference after division by z-x,
   # using the first secant partner z=Bn/A homogeneously.
   md=max(K.degree(),Lp.degree())
   T=sum(((K*Lp[jd]-Lp*K[jd])*X**(jd-1-i)*Bn**i*A**(md-1-i)
          for jd in range(1,md+1) for i in range(jd)),z0)
   g2=g2.gcd(T)
   if g2.degree()>0:debug.append(('both reg',a,b,c,S,L,str(g2)))
  for R1 in (B,Cc):
   if M(R1)==0:debug.append(('mix',a,b,c,S,L,R1))
   if R1 not in (S,L):
    dv=n((5*e*R1*R1-4*e*R1-6*j*R1+6*j-4*R1**3+2*R1*R1)*iv(4*R1))
    line=(R1*(R1-2)*(R1-1)*(R1*R1-e*R1+j)) + dv*(X-f(R1))
    sq=X*X-X*R(R1)-q(R1)*w(R1,X)
    if sq.gcd(line).degree()!=0:debug.append(('echo',a,b,c,S,L,R1,str(sq.gcd(line))))
  if A(B)*Cc==Bn(B):
   def vals(HH):
    rr0=R(HH); qq=q(HH)
    sq=Z*Z-ez(rr0)*Z-ez(qq)*w(ez(HH),Z)
    KH=(HH-2)*w(ez(HH),Z)-Z*ez(GG(HH)); DH=-ez(HH*(HH-2)**2*iv(6))*(Z-ez(f(HH)))
    f0=ez(f(HH))
    if HH in (S,L):
     sq,rem=divmod(sq,Z-f0); assert rem==0 and sq.degree()==1
    assert sq(f0)!=0
    roots=sq.roots(); assert sum(m for z,m in roots)==sq.degree()
    ans=[(KH(z),DH(z)) for z,m in roots]; assert all(weight!=0 for _,weight in ans)
    return ans
   for v1,d1 in vals(B):
    for v2,d2 in vals(Cc):
     if v1*d2==d1*v2:debug.append(('both hosts',a,b,c,S,L,str(v1/d1)))
  first[(int(S==R0 or L==R0),)]+=1
assert not debug,debug
assert first=={(1,):240,(0,):120}
print('Three nonorigin shared roots: all 360 distinct sixth/seventh frames fail at the true eighth/ninth.')

zero=C(0)
iv=lambda a:pow(int(a)%P,-1,P); n=lambda a:int(a)%P
f=lambda x:x*x*(2-x)
wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
def gg(x,v):return [(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
def lag(nodes,vals):
 v=zero
 for a,z in zip(nodes,vals):
  p=C(z)
  for u in nodes:
   if u!=a:p=p*(X-u)*iv(a-u)
  v+=p
 return v
def setup(S):
 J=(X-1)*(X-2)*(X-S)
 ps=[(1,1),(2,-4),(2,0),(S,n(f(S))),(S,0)]
 hh=[0,0,n(-4*iv(3)),n(wh(S)),n(-S**3*(3*S*S-15*S+20)*iv(12))]
 bs=[beta(*p)for p in ps]
 M=[[n(b[i]) for b in bs]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]); M[i],M[k]=M[k],M[i]
  M[i]=[n(a*iv(M[i][i]))for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[n(a-M[k][i]*b)for a,b in zip(M[k],M[i])]
 M=[row[5:] for row in M]
 interp=lambda L:[n(sum(L[i]*M[i][j]for i in range(5)))for j in range(5)]
 dot=lambda a,b:sum(u*v for u,v in zip(a,b))
 dp=interp([(a-1)*b for a,b in ps])
 W=lambda x,v:dot(dp,gg(x,v))
 ev=lambda A,x: A(x) if isinstance(A,type(X)) else n(A)
 assert all(n(W(*p))==w for p,w in zip(ps,hh))
 co=[interp([a**5 for a,b in ps]),interp([a*a*b for a,b in ps]),interp(hh)]
 sf=[lambda x:x**6*iv(6),lambda x:0*x,lambda x:0*x]
 F=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 Lv=[]; Pv=[]; A=[]; B=[]
 for i in range(3):
  I=lambda x,v:dot(co[i],gg(x,v))
  L0=[-1,3,0][i];LS=n((I(S,0)-sf[i](S))*iv(hh[-1]))
  L=L0+(LS-L0)*(X-2)*iv(S-2)
  m=[1,2,S]; av=[1,-4,n(f(S))]; wv=[hh[0],hh[1],hh[3]]
  V=lag(m,[n((I(a,b)-sf[i](a)-L(a)*w0)*iv(b))for a,b,w0 in zip(m,av,wv)])
  cs=lambda x,v:I(x,v)-sf[i](x)-W(x,v)*L-v*V
  a=cs(X,0);b=cs(X,1)-a
  A.append(a);B.append(b);Lv.append(L);Pv.append(V)
 assert 6*A[0]+A[1]-A[2]==0 and 6*B[0]+B[1]-B[2]==J
 R0=lag([0,1,2,S],[0,1,-4,n(f(S))])
 R1=lag([0,1,2,S],[0,0,0,n(3*S*wh(S)*iv(2*f(S)))])
 Delta=lambda x,v:(x-1)*v-dot(dp,beta(x,v))
 def E(i,x,v,z): return F[i](x,v)-dot(co[i],beta(x,v))-ev(Lv[i],z)*Delta(x,v)
 return J,W,Lv,Pv,A,B,R0,R1,Delta,E
out=Counter();failed=[]
for a,b,c in permutations(rr,3):
 t=n(a*iv(2)); S=n(b*iv(t)); T=n(c*iv(t))
 assert len({0,1,2,S,T})==5 and wh(S)!=0
 G0=((X*D)//((X-a)*(X-b)*(X-c))).compose(t*X); assert G0(1)!=0
 G=G0*iv(G0(1)); N0,nrem=divmod(G,X);assert nrem==0 and N0.degree()==2
 J,W,Lv,Pv,A,B,R0,R1,Delta,E=setup(S)
 C0=(G*G-G*R0);K0=G*R1-3*X*W(X,G)*iv(2)
 C0,dc=divmod(C0,X*X*(X-1));K0,dk=divmod(K0,X*X*(X-1));assert dc==dk==0
 Pq=[]
 for ai,bi in zip(A,B):
  v,r=divmod(ai+G*bi,X*J);assert r==0;assert v.degree()<=2;Pq.append(v)
 mat=[[n(P[k])for k in range(3)]for P in (N0,Pq[0],Pq[1])]
 DD=n(sum(mat[0][i]*(mat[1][(i+1)%3]*mat[2][(i+2)%3]-mat[1][(i+2)%3]*mat[2][(i+1)%3]) for i in range(3)))
 if DD==0: failed.append(('reg-reg rank',a,b,c))
 p0,p1=[n(aa(T))for aa in A[:2]]
 Q0=J(T)*Pq[0]-B[0](T)*N0; Q1=J(T)*Pq[1]-B[1](T)*N0
 Q=p1*Q0-p0*Q1
 if Q.degree()!=2 or (p0==p1==0):failed.append(('mixed lead',a,b,c,str(Q),p0,p1));continue
 num,dem=(p0*N0,Q0)if p0 else (p1*N0,Q1)
 M=num*num*K0-num*dem*(R0(T)*K0+C0*R1(T))+3*T*C0*dem*(W(T,0)*dem+(W(T,1)-W(T,0))*num)*iv(2)
 Qr,rem=divmod(Q,X-T); assert rem==0 and Qr.degree()==1
 gd=Qr.gcd(M)
 if gd.degree()>0: failed.append(('mixed root',a,b,c,str(gd)))
 de=p0*E(1,T,X,T)-p1*E(0,T,X,T)
 if de.degree()!=1:
  failed.append(('echo determinant',a,b,c,str(de)));continue
 v8=n(-de[0]*iv(de[1]))
 if v8==0 or v8==G(T):
  out['echo forbidden exact?']+=1
  if v8==G(T):failed.append(('echo generic G',a,b,c))
  else:failed.append(('echo zero',a,b,c))
  continue
 c0=n(v8*(v8-R0(T)));k0=n(v8*R1(T)-3*T*W(T,v8)*iv(2))
 if k0==0:
  failed.append(('echo old k leading',a,b,c,c0));continue
 kk=n(c0*iv(k0))
 i=0 if p0 else 1
 E1=n(E(i,T,v8,T))
 if E1==0:failed.append(('echo donor zero',a,b,c));continue
 tau=(X-v8)*n([p0,p1][i]*iv(v8*E1))
 W9=W(T,X)+tau*Delta(T,v8)
 eq=X*X-X*(R0(T)+kk*R1(T))+3*T*kk*W9*iv(2)
 assert eq(v8)==0
 v9=n(-eq[1]-v8)
 if v9 in (0,v8,G(T)):
  failed.append(('echo other root',a,b,c,v8,v9,n(G(T))))
  continue
 W8=n(W(T,v8)); W9=n(W9(v9)); assert Delta(T,v8)%P!=0
 if W9==n(W(T,v9)):failed.append(('echo W9 equals base',a,b,c))
 ns=[n((aa(T)+bb(T)*v8)*iv(v8*J(T)))for aa,bb in zip(A,B)]
 B0=[aa+G*bb-G*J*ss for aa,bb,ss in zip(A,B,ns)]
 B0.append(G*G-G*(R0+kk*R1)+3*X*kk*W(X,G)*iv(2))
 E0=[[E(i,T,v8,X),E(i,T,v9,X)]for i in range(3)]
 E0[-1][1]+=W9-W(T,v9)
 E0.append([3*X*kk*Delta(T,v8)*iv(2),3*X*kk*Delta(T,v9)*iv(2)])
 md=[]
 for i,j,l in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]:
  H=B0[i]*(E0[j][0]*E0[l][1]-E0[j][1]*E0[l][0])-B0[j]*(E0[i][0]*E0[l][1]-E0[i][1]*E0[l][0])+B0[l]*(E0[i][0]*E0[j][1]-E0[i][1]*E0[j][0])
  Qr,r=divmod(H,(X if l==2 else X*X)*(X-1));assert r==0
  assert Qr.degree()<= (5 if l==2 else 4)
  if l==2:assert Qr.degree()==5
  md.append(Qr)
 ggcd=md[0]
 for q in md[1:]:ggcd=ggcd.gcd(q)
 if ggcd.degree()>0:failed.append(('echo tenth fresh',a,b,c,str(ggcd)))
 ranks=lambda x:any(E0[i][0](x)*E0[j][1](x)!=E0[i][1](x)*E0[j][0](x)for i,j in [(0,1),(0,2),(1,2)])
 if not ranks(2)or not ranks(S):failed.append(('echo tenth old',a,b,c))
 out['echo tested']+=1
assert not failed,failed
assert out=={'echo tested':60}
print('Three nonorigin shared roots: all 60 paired sixth/seventh frames fail at the true eighth through tenth.')
