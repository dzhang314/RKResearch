"""Exact equations for two true chronological compatibilities and actual moments."""
from itertools import permutations
def compute(Z,O,s,free,sqrt,nz=lambda a:a):
  def plus(a,b):return [(a[i] if i<len(a) else Z)+(b[i]if i<len(b)else Z)for i in range(max(len(a),len(b)))]
  def sc(p,c):return [v*c for v in p]
  def mul(p,q):
    r=[Z]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
      for j,b in enumerate(q):r[i+j]+=a*b
    return r
  def nod(nodes):
    p=[O]
    for k in nodes:p=mul(p,[-k,O])
    return p
  def ev(p,c):
    v=Z
    for q in reversed(p):v=v*c+q
    return v
  def integ(p,c=O):return c*ev([v/(i+1)for i,v in enumerate(p)],c)
  def ip(a,b):return integ(mul([Z,O,-O],mul(a,b)))
  def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z)
  def det(A):
    n=len(A);v=Z
    for perm in permutations(range(n)):
      x=O if sum(perm[i]>perm[j]for i in range(n)for j in range(i+1,n))%2==0 else -O
      for i in range(n):x=x*A[i][perm[i]]
      v+=x
    return v
  guard=[]
  def lin(A,b):
    d=nz(det(A));guard.append(d)
    return [det([[b[i]if j==k else A[i][j]for j in range(len(b))]for i in range(len(b))])/d for k in range(len(b))]
  def cards(nodes):
    r=[]
    for i,c in enumerate(nodes):
      f=nod(nodes[:i]+nodes[i+1:]);r.append(sc(f,O/nz(ev(f,c))))
    return r
  old=s['old'];z=old[3];V=s['V'];dv=s['DV'];alpha=-3*O/10;beta=5*O/12;x3=81*O/100
  fixed=[z,*free,x3]
  U=plus(plus(sc([Z]+V,O-beta),sc(dv,-5*beta)),sc(V,alpha))
  A0=[];w=[]
  for xi in fixed:
    u=ev(U,xi);g=ev(V,xi);A0.append([xi*u,u,-xi*g,-g]);w.append(-xi*xi*u)
  m,n,ep,t=lin(A0,w);a=t/nz(ep);k=n+a*(a-m);nz(k)
  Q=plus(mul([m-a,O],U),sc(V,-ep))
  R=plus(mul([n,m,O],U),sc(mul([t,ep],V),-O))
  F=nod(fixed);qr=R[5]-F[3];qc=R[4]-F[2]-qr*F[3];disc=qr**2-4*qc
  sd=sqrt(disc);rt=[(-qr-sd)/2,(-qr+sd)/2]
  order=(2,4,3,5,0,1);c=[(fixed+rt)[i]for i in order]+[O];cx=4
  scalar=old+c[:cx]+c[cx+1:];ww=[integ(p)for p in cards(scalar)]
  raw=ww[6:10]+[-O]+ww[10:]
  T=[O-x for x in c];qv=[v*ev(Q,x)for v,x in zip(T,c,strict=True)];chi=-T[5]**2/nz(2*qv[5]);e=sc(qv,chi)
  KW=[b*ev(s['K6'],x)for b,x in zip(raw,c,strict=True)];kw=KW[:];kw[cx]=Z
  K=cards(c);nu=[p[6]for p in K];L=[[Z]+s[n]for n in ('Lx','Ly','Lh')];ll=[p[1:]for p in L]
  payouts=[]
  for i,f in enumerate(L):
    aa=ip(ll[i],Q);bb=Z if i<2 else ip(ll[i],U)
    # compensated degree-five and high degree-four coefficient tests of T F on R7:
    aa+=(O-sum(c,Z)-Q[4])*bb
    payouts.append([integ(mul(l,f))+(aa+bb*x)*q for l,x,q in zip(K,c,nu,strict=True)])
  wx=payouts[0]
  M=[[Z]*7 for _ in range(7)];M[5][4]=(T[4]**2/2+e[4])/nz(T[5])
  A4=(T[5]**2*M[5][4]-T[4]**3/3)/nz(e[4]);A5=2*T[5]/3
  B4=e[5]*M[5][4]/e[4];rel=[(x-c[5])/nz(c[4]-c[5])for x in c]
  A=[A5+(A4-A5)*r for r in rel];B=sc(rel,B4)
  rows=[T,[t**2 for t in T],e,[v**3 for v in T],[v*t for v,t in zip(e,T,strict=True)]]
  obj=[[t**2/2+u for t,u in zip(T,e,strict=True)],[t**3/3+u*a for t,u,a in zip(T,e,A,strict=True)],[u*b for u,b in zip(e,B,strict=True)]]
  for i,j in [(3,2),(2,3)]:
    q0=lin([p[i+1:6]for p in rows[:j]],[p[i]for p in obj[:j]])
    for u,v in enumerate(q0):M[i+u+1][i]=v
  er3=dot(e[4:6],[M[j][3]for j in (4,5)])-obj[2][3]
  kw2=[kw,wx];M3=[dot(rows[3],[r[i]for r in M])-T[i]**4/4 for i in range(7)];Et=[dot(rows[4],[r[i]for r in M])for i in range(7)]
  p3=lin([p[:2]for p in kw2],[-dot(p[2:],M3[2:])for p in kw2]);pe=lin([p[:2]for p in kw2],[-dot(p[2:],Et[2:])for p in kw2])
  for i in (1,0):
    ncol=5-i
    rhs=[v[i]for v in obj]+[p3[i]+T[i]**4/4,pe[i]]
    sol=lin([r[i+1:6]for r in rows[:ncol]],rhs[:ncol])
    for u,v in enumerate(sol):M[i+1+u][i]=v
  er1=dot(rows[4][2:6],[M[j][1]for j in range(2,6)])-pe[1]
  for i in range(6):M[6][i]=T[i]-sum((M[j][i]for j in range(i+1,6)),Z)
  return [er3,er1],dict(c=c,T=T,qv=qv,e=e,M=M,ww=ww,sites=scalar,lam=raw,kw=kw,KW=KW,payout=payouts,L=L,U=U,Q=Q,R=R,F=F,disc=disc,chi=chi,guard=guard,a=a,k=k,ep=ep,eval=ev,integ=integ,ip=ip,dot=dot,det=det,mul=mul,sc=sc,nod=nod,A=A,B=B,R7=nod(c))
