#!/usr/bin/env python3
"""Exact prime-place certificate; original prefix rows are solved, not specialized."""
import io, contextlib
from pathlib import Path
from functools import lru_cache
from math import prod
from flint import fmpz_poly, nmod_poly, nmod_mat

def original_polynomials():
    path=Path(__file__).resolve().parent.parent/'erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant'/'replay.py'
    ns={}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(path.read_text().split('g4=fp(')[0],str(path),'exec'),ns)
    return {k:v.to_dict() for k,v in dict(M=ns['M135'],fr=ns['fp'](ns['fr']),R3=ns['R3'],A=ns['fp'](ns['a2']),Zq=ns['fp'](ns['Zq'])).items()}

def specialize(data,ind,pars,p=None):
    a=[0]*(1+max(m[ind] for m in data))
    for m,w in data.items():
        val=int(w)
        for l in range(4):
            if l!=ind: val*=pow(int(pars[l]),m[l]) if p is None else pow(int(pars[l]),m[l],p)
        a[m[ind]]+=val
    return fmpz_poly(a) if p is None else nmod_poly(a,p)

def scalar(p,Z,R,T,x0):
    X=nmod_poly([0,1],p);c=lambda k:X[1]*k
    P=3*Z*Z-15*Z+20
    def d5(y):return 132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    def F(y):return y*d5(y)
    s=d5(2*T);k=(8*d5(Z*T)/(Z*Z*P)-s)/(Z-2)
    assert k and T
    e=2-s/k;assert F(T*e)
    L=lambda y:s+(y-2)*k
    wd=3*L(X);wn=-2*X*d5(T*X)
    K=X*(X-2)*(X-Z);Er=(X-1)*K;E=(X-R)*Er
    Br=Er.integral();B1=(X*Er).integral();S5=-(X*(Z-2)**2+Z*Z-7*Z+12)/P
    D=S5+(3+Z+R)/c(5);Bs=B1+(5*S5+3+Z)*Br;mn=wn-5*Br*wd
    mr=mn(R)/wd(R);mx=mn(x0)/wd(x0)
    assert mr and mx and E(x0) and D(x0) and D(R)
    Cs=K(R)**2/(2*mr);V=R+R*(R-1)*(2*Z+1-3*R-5*Cs)
    tau=V*(R-2)*(R-Z)/mr;Ps=-K*K.derivative()-5*Cs*Er
    delta=(Ps(x0)-tau*(mx-5*E(x0)))/E(x0);psi=Cs-(X-R)*tau-delta*D
    yy,rem=divmod(psi*mn-(K*K/c(2)+delta*Bs)*wd, K*(X-R)*(X-x0))
    assert not rem and yy.degree()==2
    roots=yy.roots();assert len(roots)==2 and all(n==1 for u,n in roots)
    a,b=sorted([y for y,n in roots],key=int)
    ud=(Ps-delta*E)*wd-tau*(mn-5*E*wd)
    assert all(E(y)*wd(y)*ud(y)*(y-x0) for y in (a,b))
    def JF(y):return 132*y**7/c(7)-55*y**6+60*y**5-30*y**4+20*y**3/c(3)-y*y/c(2)
    rows=[];qrows=[]
    for u in [c(2),Z,R,x0,a,b]:
        w=wn(u)/wd(u);m=mn(u)/wd(u);last=c(0)
        if u==2 or u==Z: gh=c(0)
        elif u==R: gh=mr
        elif u==x0:gh=mx+5*(x0-R)*mx*Er(R)/mr
        else:
            kx=(D(u)*m+Bs(u))/E(x0);kr=((u-R)*m-kx*(mx-5*E(x0)))/mr
            gh=m+5*(kx*Er(x0)+kr*Er(R))
            last=(x0-u)*kx*E(x0)
        rows.append([w,u*w,u*u*w,JF(T*u),gh,last])
    det=lambda matrix:nmod_mat([[int(v) for v in row] for row in matrix],p).det()
    dt=[det([w[:5] for w in rows[:4]+[rows[i]]]) for i in (4,5)];assert all(dt)
    last=det(rows)
    return [int(n) for n in (Z,R,T,x0,e,a,b,ud(a),ud(b),*dt,last)]

@lru_cache(None)
def grade(T):return sum(1+grade(v) for v in T)
def treebank(maxg):
 out=[[()]]
 for g in range(1,maxg+1):
    bank=[t for ts in out for t in ts]
    def gen(n,j):
        if n==0:yield ()
        else:
          for q in range(j,len(bank)):
            t=bank[q];m=grade(t)+1
            if m>n:break
            for u in gen(n-m,q):yield (t,)+u
    out.append(list(gen(g,0)))
 return out
def solve(A,B,n,p):
 M=[[int(x)%p for x in r]+[int(y)%p] for r,y in zip(A,B)]; piv=[];k=0
 for j in range(n):
   h=next((h for h in range(k,len(M)) if M[h][j]),None)
   if h is None:continue
   M[k],M[h]=M[h],M[k];iv=pow(M[k][j],-1,p);M[k]=[v*iv%p for v in M[k]]
   for h in range(len(M)):
     if h==k:continue
     co=M[h][j]
     if co:M[h]=[(x-co*y)%p for x,y in zip(M[h],M[k])]
   piv.append(j);k+=1
 if any(v[-1] for v in M[k:]):return None,None
 x=[0]*n
 for i,j in enumerate(piv):x[j]=M[i][-1]
 ker=[]
 for f in range(n):
   if f not in piv:
     u=[0]*n;u[f]=1
     for i,j in enumerate(piv):u[j]=-M[i][f]%p
     ker.append(u)
 return x,ker
def prefix(p,Z,R,T,x,y,k,theta=-1):
 inv=lambda v:pow(int(v)%p,-1,p); dot=lambda u,v:sum(a*b for a,b in zip(u,v))%p
 X=nmod_poly([0,1],p);c=lambda j:X[1]*j;Z,R,T=map(c,[Z,R,T])
 P=3*Z*Z-15*Z+20; D5=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
 ls=D5(2*T); lm=(8*D5(Z*T)/(Z**2*P)-ls)/(Z-2);w=lambda u:-2*u*D5(T*u)/(3*(ls+(u-2)*lm))
 K=X*(X-2)*(X-Z);Er=(X-1)*K;E=(X-R)*Er;B=Er.integral()
 mr=w(R)-5*B(R);cs=K(R)**2/(2*mr);Vrow=R+R*(R-1)*(2*Z+1-3*R-5*cs)
 clk=[int(j)%p for j in (0,theta,1,2,2,Z,Z,R,R,x,y,k)];d=[0]*12;d[1]=-theta*theta*inv(2)%p
 V=[int(a)%p for a in (0,0,1,-4,0,Z**2*(2-Z),0,Vrow,0,0,0,0)];v3=-theta*inv(4)%p
 WV=[0]*12;Wknown={i:int(w(c(clk[i]))) for i in [0,4,6,8,9,10,11]}
 A=[];bank=treebank(8);Ts=[t for ts in bank for t in ts]
 @lru_cache(None)
 def model(t):return prod(model(g)*inv(grade(g)+1)%p for g in t)%p
 def phis():
    # Lower rows known; zero-padded primitive weights, independent of future entries.
    values={};avs={};N=len(A)
    for t in Ts:
      value=[prod(avs[g][i] for g in t)%p for i in range(N)]
      values[t]=value;avs[t]=[dot(row,value) for row in A]
    return values,avs
 def feat(i,m,ww):
    if m<2:return []
    res=[d[i]]
    if m>=3:res.extend(pow(clk[i],j,p)*V[i]%p for j in range(min(m-2,4)))
    if m>=5:res.extend(pow(clk[i],j,p)*ww%p for j in range(m-4))
    return res
 for i in range(12):
    if i==0:A.append([]);continue
    values,avs=phis()
    fw=[clk[h]*V[h]%p for h in range(i)];eq=[[1]*i,clk[:i],d[:i]];rhs=[clk[i],clk[i]**2*inv(2)+d[i],v3*V[i]]
    if i in Wknown:eq.append(fw);rhs.append(Wknown[i])
    if i==11:eq.append([int(j==10) for j in range(i)]);rhs.append(0)
    for m in range(1,7):
        f=[feat(h,m,WV[h]) for h in range(i)]
        b0=feat(i,m,0);b1=[(a-b)%p for a,b in zip(feat(i,m,1),b0)]
        for t in bank[m-1]:
          co=model(t)*inv(grade(t)+1)%p; pure=[(v-co*pow(xx,m,p))%p for v,xx in zip(avs[t],clk)]
          lam,ker=solve(f,pure,len(b0),p)
          if lam is None: return 'earlier pure representation inconsistent',i,m,t
          if ker: continue  # No dependence on a residue-field kernel that could shrink on lifting.
          wco=dot(lam,b1)
          eq.append([(v-wco*ww)%p for v,ww in zip(values[t],fw)]);rhs.append(co*pow(clk[i],m,p)+dot(lam,b0))
    sol,ker=solve(eq,rhs,i,p)
    if sol is None:return 'linear row inconsistent',i+1,len(eq)
    if ker:return 'row unknown',i+1,len(ker),sol,ker
    A.append(sol);WV[i]=dot(sol,fw)
 values,avs=phis()
 rr=[]
 for m in range(2,9):
    data=[[int((a-model(t)*pow(x,grade(t),p))%p) for a,x in zip(values[t],clk)] for ts in bank[:m+1] for t in ts]
    sol,ker=solve(data,[0]*len(data),12,p);rr.append((m,12-len(ker)))
 return 'full',rr,A,WV

def gate(p,Z,R,T,x,y,k,pr=False):
  res=prefix(p,Z,R,T,x,y,k);assert res[0]=='full',res;_,rr,A,WV=res;assert (7,10) in rr
  inv=lambda v:pow(int(v)%p,-1,p); dot=lambda u,v:sum(a*b for a,b in zip(u,v))%p
  X=nmod_poly([0,1],p);c=lambda j:X[1]*j;Z,R,T=map(c,[Z,R,T]);tau=c(-1)
  P=3*Z*Z-15*Z+20;D5=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
  l0=D5(2*T);lm=(8*D5(Z*T)/(Z**2*P)-l0)/(Z-2);wd=3*(l0+(X-2)*lm);wn=-2*X*D5(T*X)
  K=X*(X-2)*(X-Z);Er=(X-1)*K;B=Er.integral();mr=wn(R)/wd(R)-5*B(R);cc=K(R)**2/(2*mr)
  vr=R+R*(R-1)*(2*Z+1-3*R-5*cc)
  clk=[int(j)%p for j in (0,tau,1,2,2,Z,Z,R,R,x,y,k)]
  d=[0]*12;d[1]=-inv(2)%p
  V=[int(q)%p for q in (0,0,1,-4,0,Z**2*(2-Z),0,vr,0,0,0,0)]
  bank=treebank(7);values={};avs={}
  @lru_cache(None)
  def model(t):return prod(model(g)*inv(grade(g)+1)%p for g in t)%p
  for ts in bank:
   for t in ts:
    value=[prod(avs[g][i] for g in t)%p for i in range(12)]
    values[t]=value;avs[t]=[dot(row,value) for row in A]
  def jf(x):
    x=T*x;return 132*x**7*inv(7)-55*x**6+60*x**5-30*x**4+20*x**3*inv(3)-x*x*inv(2)
  def feat(i,m):
    if m<2:return []
    res=[d[i]]
    if m>=3:res.extend(pow(clk[i],j,p)*V[i]%p for j in range(min(m-2,4)))
    if m>=5:res.extend(pow(clk[i],j,p)*WV[i]%p for j in range(m-4))
    if m==7:res.extend([int(jf(c(clk[i])))%p,A[i][7] if len(A[i])>=8 else 0])
    return res
  eq=[[1]*12,clk[:],d[:],[(u*v)%p for u,v in zip(clk,V)]];rhs=[X*wd,X**2*wd*inv(2),X*0,wn]
  for m in range(1,8):
    f=[feat(i,m) for i in range(12)]
    for t in bank[m-1]:
      co=model(t)*inv(grade(t)+1)%p;pure=[(v-co*pow(x,m,p))%p for x,v in zip(clk,avs[t])]
      lam,ker=solve(f,pure,len(f[0]),p)
      assert lam is not None and not ker,(m,t)
      row=values[t][:];q=co*X**m*wd
      if m>=5:
       off=1+min(m-2,4);q+=sum((lam[off+j]*X**j*wn for j in range(m-4)),0*X)
      if m==7:q+=lam[-2]*jf(X)*wd;row[7]=(row[7]-lam[-1])%p
      eq.append(row);rhs.append(q)
  M=[[int(x)%p for x in r] for r in eq];rhs=rhs[:];k0=0; ids=list(range(len(M)))
  for j in range(12):
     h=next((h for h in range(k0,len(M)) if M[h][j]),None)
     if h is None:continue
     ids[k0],ids[h]=ids[h],ids[k0];M[k0],M[h]=M[h],M[k0];rhs[k0],rhs[h]=rhs[h],rhs[k0];s=inv(M[k0][j]);M[k0]=[v*s%p for v in M[k0]];rhs[k0]*=s
     for h in range(len(M)):
      if h!=k0 and (c0:=M[h][j]):
       M[h]=[(a-c0*b)%p for a,b in zip(M[h],M[k0])];rhs[h]-=c0*rhs[k0]
     k0+=1
  ids=ids[:k0]; minor=int(nmod_mat([[int(v) for v in eq[j]] for j in ids],p).det()); assert k0==12 and minor
  assert all(v.degree()<=8 for v in rhs[:k0]);return ids,minor,rhs[:k0]

def test8(p,Z,R,T,x,y,k):
  _,rr,A,W=prefix(p,Z,R,T,x,y,k);ids,minor,num=gate(p,Z,R,T,x,y,k)
  X=nmod_poly([0,1],p);c=lambda j:X[1]*j;Z,R,T=map(c,[Z,R,T]);tau=c(-1)
  P=3*Z*Z-15*Z+20;D5=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
  ls=D5(2*T);lm=(8*D5(Z*T)/(Z**2*P)-ls)/(Z-2);den=3*(ls+(X-2)*lm);wn=-2*X*D5(T*X)
  K=X*(X-2)*(X-Z);Er=(X-1)*K;Br=Er.integral();mr=wn(R)/den(R)-5*Br(R);Cs=K(R)**2/(2*mr);Vrow=R+R*(R-1)*(2*Z+1-3*R-5*Cs)
  clk=list(map(c,[0,-1,1,2,2,int(Z),int(Z),int(R),int(R),x,y,k]));V=[c(int(j)) for j in (0,0,1,-4,0,Z**2*(2-Z),0,Vrow,0,0,0,0)]
  d=[c(0)]*12;d[1]=c(-1)/2
  def jf(x):
    x=T*x;return 132*x**7/c(7)-55*x**6+60*x**5-30*x**4+20*x**3/c(3)-x*x/c(2)
  G=[c(row[7]) if len(row)>7 else c(0) for row in A]
  candidates=[('X3W',[u**3*w for u,w in zip(clk,W)],X**3*wn),('XJF',[u*jf(u) for u in clk],X*jf(X)*den),('XG',[u*g for u,g in zip(clk,G)],X*num[7])]
  old=[d]+[[v*u**l for u,v in zip(clk,V)] for l in range(4)]+[[w*u**l for u,w in zip(clk,W)] for l in range(3)]+[[jf(u) for u in clk],G]
  target=[0*X]*5+[wn,X*wn,X**2*wn,jf(X)*den,num[7]]
  for name,ov,form in candidates:
    M=list(zip(*(old+[ov])));sol,ker=solve(M,[0]*12,11,p)
    if not ker:break
  assert not ker and name=='X3W'
  target.append(form);clean=[0,c(2),Z,R,c(x),c(y),c(k)]
  H=X*0+1
  for u in clean:H*=X-u
  def app(row,vec):return sum((w*a for w,a in zip(row,vec)),c(0))
  def response(vec):return sum((a*int(b) for a,b in zip(num,vec)),X*0)
  c2=[u**2 for u in clk]; ac2=[app(row,c2) for row in A]
  want=[('cAc6',[u**6 for u in clk],True,c(1)/7),('cA(c3Ac2)',[u**3*a for u,a in zip(clk,ac2)],True,c(1)/21),('Ac7',[u**7 for u in clk],False,c(1)/8)]
  vv=[]
  for tn,src,mark,lcoef in want:
     reads=[(u if mark else 1)*app(row,src)-lcoef*u**8 for u,row in zip(clk,A)]
     sol,ker=solve(M,reads,11,p);assert sol and not ker
     pred=(X if mark else 1)*response(src)-lcoef*X**8*den
     residual=pred-sum((a*b for a,b in zip(target,sol)),0*X)
     q,rem=divmod(residual,H);assert not rem and q.degree()<=2
     vv.append(q)
  mat=[[int(q[i]) for i in range(3)] for q in vv]
  from flint import nmod_mat
  return rr,ids,minor,mat,int(nmod_mat(mat,p).det())

def main():
    data=original_polynomials(); p=997;Z=3;R=445
    M=specialize(data['M'],1,[Z,0,0,0]);fac=M.factor()[1]
    assert [(q.degree(),int(m)) for q,m in sorted(fac,key=lambda item:item[0].degree())]==[(1,35),(50,1)]
    linear=next(q for q,m in fac if q.degree()==1);H=next(q for q,m in fac if q.degree()==50)
    assert linear==fmpz_poly([-4,1]); h=nmod_poly([int(a) for a in H.coeffs()],p)
    assert h.degree()==50 and not h(R) and h.derivative()(R)
    obs=lambda n,i,T=0:specialize(data[n],i,[Z,R,T,0],p)
    f,g=obs('fr',2),obs('R3',2);h1=f.gcd(g)
    assert (f.degree(),g.degree(),h1.degree())==(5,10,1); T=-h1[0]/h1[1];assert int(T)==103
    f,g=obs('A',3,T),obs('Zq',3,T);h2=f.gcd(g)
    assert (f.degree(),g.degree(),h2.degree())==(2,3,1); x=-h2[0]/h2[1];assert int(x)==285
    cv=lambda n:nmod_poly([0,1],p)[1]*n
    U=scalar(p,cv(Z),cv(R),T,x)
    assert U[:11]==[3,445,103,285,679,281,918,506,118,406,898]
    print('z=3: (r-4)^35 and one irreducible degree-50 factor; r=4 gives D(r)=0')
    print('good place mod 997: r=445, t=103, x=285; full (5,10) and (2,3) pairs with linear gcds')
    print('coprime marker e=679; charge roots 281,918; charge numerators 506,118; fifth minors 406,898')
    for y,k in [(281,918),(918,281)]:
        ranks,ids,minor,quadratics,det=test8(p,Z,R,int(T),int(x),y,k)
        assert ranks==[(2,1),(3,2),(4,3),(5,5),(6,7),(7,10),(8,11)]
        assert quadratics==[[644,789,286],[419,497,257],[285,161,541]] and det==116
        print('y,k',y,k,'pure-prefix ranks',[a[1] for a in ranks],'; twelve-equation minor',minor,'at zero-based rows',ids)
        print('three divided grade-eight residuals in basis 1,X,X^2:',quadratics,'; determinant',det)
    print('first 12 plus new distinct clean rows 13,14: pure grade 8 rank >= 11+2=13 > 12')
if __name__=='__main__':main()
