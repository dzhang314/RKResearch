
s=d
def rgcd(a,b):
 if not env['DIRECT']:return a.gcd(b)
 while b:a,b=b,a%b
 return a
def eval_gcd(polys,up):
 g=R.zero()
 for v in polys:g=rgcd(g,up(v))
 return g.degree()==0
def col_basis(t):
 W=Z**2*(Z-s)**4
 f= W/(W(t))
 At=(f*(1-f.derivative()(t)*(Z-t))).derivative()
 Mt=(-(Z-t)*f).derivative()
 G=Z**2*(Z-s)**3*(Z-t)**2
 D=(-2*G/(s*s*(s-t)**2)).derivative()
 em=[R.zero(),D,At]; psi=[D,s*D,t*At]; m=[D,R.zero(),Mt]
 return em,psi,m
def bank_big(t,d,e,h,H,fc,gc,Y,Xi,JXi,Me,JMe):
 l,g,u=h
 P=Z*(Z-s)**2*(Z-t)*(Z-d)*(Z-e)
 V=[vpoly(s),vpoly.derivative()(s),vpoly(t),vpoly(d),vpoly(e)]
 def sdet(eta,tail):
  hh=[[l,s*l,s*s*l],[g,s*g+l,s*s*g+2*s*l],[one,t,t*t],[one,d,d*d],[eta,e*eta,e*e*eta]]
  out=0
  for i in [i for i in (0,1,4) if i<len(tail)]:
   out+=det([(hh[j] if j in (i,2,3) else [zero]*3)+[V[j]]+([] if t0 is None else [t0]) for j,t0 in enumerate(tail)])
  return out
 jp=[[prim(Z**k*P,r) for r in (s,t,d,e)] for k in range(2)]
 S=[[j[0],zero,*j[1:]] for j in jp]
 assert vpoly.derivative()(s)*jp[0][0]!=0
 B=sdet(zero,S[0]);A=sdet(one,S[0])-B
 if isinstance(A,BP):
  assert A.degree()==0
  eta=-B*(one/A.d[(0,0)])
 else:
  assert A!=0
  eta=-B/A
 q=sdet(eta,S[1])
 L=sdet(zero,[None]*4)
 G=Z*prod(Z-r for r in (s,t,d,e)); dc=G/G.derivative()(s)
 ca=[card(r,(zero,s,t,d,e)) for r in (t,d)]
 ca=[-c+c.derivative()(s)*dc for c in ca]
 D=[]
 for k in range(2):
  vals=[u*prim(Z**k*ca[0],r)+H*prim(Z**k*ca[1],r) for r in (s,t,d,e)]
  D.append(sdet(eta,[vals[0],zero,*vals[1:]]))
 C=JXi*Me-Xi*JMe
 no=[q,C,*D]
 has=[q,(fc*t-gc)*(fc*d-gc),fc*D[1]-gc*D[0],Xi*D[0]+L*C]
 return no,has,q
def large_pair(t,d,e):
 phi,psi,m=col_basis(t)
 chi=[v-d*w for v,w in zip(psi,phi)]
 f=[g(d) for g in phi]; l=[g(d) for g in chi]
 j=[prim(g,d) for g in phi]; it=[prim(g,d) for g in chi]
 pc=[g(d) for g in m];pj=[prim(g,d) for g in m]
 pfe=[g(e) for g in phi];pfj=[prim(g,e) for g in phi]
 pce=[g(e) for g in chi];pcj=[prim(g,e) for g in chi]
 pme=[g(e) for g in m];pmj=[prim(g,e) for g in m]
 def run(h,H,fc,gc,Y,xv,xj,mv,mj):
  return bank_big(t,d,e,h,H,fc,gc,Y,xv,xj,mv,mj)
 k=next(k for k in range(3) if l[k]!=0); i,jj=[i for i in range(3) if i!=k]
 h=[None]*3;h[i]=BP(F,{(1,0):one});h[jj]=BP(F,{(0,1):one})
 h[k]=(1-l[i]*h[i]-l[jj]*h[jj])*(one/l[k])
 Fc=dot(h,f);Ic=dot(h,it)
 H=dot(h,j)-Ic*Fc;Y=dot(h,pc)+H
 q4=Ic*Y-dot(h,pj)
 A,B,q=run(h,H,Fc,d*Fc+1,Y,dot(h,pfe)-Fc*dot(h,pce),dot(h,pfj)-Fc*dot(h,pcj),
    dot(h,pme)-Y*dot(h,pce),dot(h,pmj)-Y*dot(h,pcj))
 r=[unit(F,p,ex,[q4,*A]),unit(F,p,ex,[q4,*B])]
 if not r[0]:
  # Restrict the plane along its explicit scalar line.
  R0=R.gen()
  def evalbp(pp,x,y):
   if not isinstance(pp,BP):return R([pp])
   return sum((v*x**i*y**j for (i,j),v in pp.d.items()),R.zero())
  A00=q.d.get((0,0),zero);cu=q.d.get((1,0),zero);cv=q.d.get((0,1),zero)
  assert q.degree()==1
  xx,yy=(R0,(-A00-cu*R0)/cv) if cv!=0 else (R([-A00/cu]),R0)
  gcd=R.zero()
  for pp in (q4,*A):gcd=rgcd(gcd,evalbp(pp,xx,yy))

  assert gcd.degree()==1
  root=-gcd[0]/gcd[1]
  test=lambda a:evalbp(a,xx,yy)(root)
  la,ga,u=map(test,h)
  Hr,Fcr,Yr=map(test,(H,Fc,Y))
  assert u==0 and Hr==0 and la!=0 and ga!=0
  D=phi[1];T=phi[2];M=m[2]
  assert D(d)!=0
  Xi_scaled=(1-Fcr*(t-d))*(T-T(d)/D(d)*D)
  H_scaled=prim(Xi_scaled,d)
  B=-Yr*(t-d)
  M_scaled=M+B*T-(M(d)+B*T(d)+H_scaled)/D(d)*D
  assert prim(M_scaled,d)!=0 or prim(Xi_scaled,e)*M_scaled(e)-Xi_scaled(e)*prim(M_scaled,e)!=0
 assert r[1]

 # Singular/pole fourth guards, under both large-head assumptions.
 pole=env['cross'](f,l)
 assert any(pole) and pole[2]!=0
 Hp=-dot(pole,pc);U4=dot(pole,j)-Hp
 assert Hp!=0 and U4!=0
 Kp=(dot(pole,[prim(g,d) for g in psi])-d*Hp)/U4;Yp=dot(pole,pj)/U4
 D,T,M=phi[1],phi[2],m[2]
 df=D(d);assert df!=0
 A=prim(D,d)/df;B=prim(T,d)-T(d)*A;C=prim(M,d)-M(d)*A
 assert B!=0 and A!=(d-s) and C!=(d-s)*B
 hsing=[(d-s)/df,one/df,zero]
 pts=[(pole,Hp,Kp,Yp),(hsing,zero,d,d-s),(hsing,A-(d-s),d,A)]
 for h,H,k,Y in pts:
  xv=[g(e)-k*v(e) for g,v in zip(psi,phi)]
  xj=[prim(g,e)-k*prim(v,e) for g,v in zip(psi,phi)]
  A,B,q=run(h,H,one,k,Y,dot(h,xv),dot(h,xj),dot(h,pme)-Y*dot(h,pfe),dot(h,pmj)-Y*dot(h,pfj))
  assert any(z!=0 for z in A) and any(z!=0 for z in B)

def col_extra(t):
 # Ea primitive: Taylor through order 3 of the reciprocal
 # of x^2(x-t)^2 at s, multiplied by the latter.
 x=Z-s
 W=Z**2*(Z-t)**2
 w=W(s); a=W.derivative()(s)/w; b=W.derivative().derivative()(s)/(2*w)
 c=W.derivative().derivative().derivative()(s)/(6*w)
 A=(W*(1-a*x+(a*a-b)*x*x+(-c+2*a*b-a**3)*x**3)/w).derivative()
 Rl=(-W*(x-a*x*x+(a*a-b)*x**3)/w).derivative()
 Rg=(-W*(x*x-a*x**3)/(2*w)).derivative()
 return A,Rl,Rg
def fifth_small(t,d,e,l,g,u,H,fc,gc,Y,Xi,JXi,Me,JMe,W,Ye):
 P=Z*(Z-s)**2*(Z-t)*(Z-d)*(Z-e)
 V=[vpoly(s),vpoly.derivative()(s),vpoly(t),vpoly(d),vpoly(e)]
 def rs(h):return [[l,s*l,s*s*l],[g,s*g+l,s*s*g+2*s*l],[u,t*u,t*t*u],[H,d*H,d*d*H],[h,e*h,e*e*h]]
 J=[[prim(Z**i*P,r) for r in (s,t,d,e)] for i in range(2)]
 J=[[j[0],zero,*j[1:]] for j in J]
 def full(h,vals):return det([r+[v,k] for r,v,k in zip(rs(h),V,vals)])
 scal=[]
 for vals in J:
  B=full(zero,vals);scal.append((B,full(one,vals)-B))
 diag=(JXi*Me-Xi*JMe,JXi-W*Me-Xi*Ye,-W)
 G=Z*prod(Z-r for r in (s,t,d,e)); dc=G/G.derivative()(s)
 ca=[card(r,(zero,s,t,d,e)) for r in (s,t,d,e)]
 ca=[-c+c.derivative()(s)*dc for c in ca]
 M=[]; aff=[]
 for i in range(2):
  vals=[]; aps=[]
  for h in (zero,one,-one):
   p=lambda r:dot([l,u,H,h],[prim(Z**i*b,r) for b in ca])-g*prim(Z**i*dc,r)
   v=[p(s),-l*s**i,p(t),p(d),p(e)]
   vals.append(full(h,v))
   aps.append(det([r+[q,t0] for r,q,t0 in zip(rs(h)[:4],V[:4],v[:4])]+[
       [fc*fc,fc*gc,gc*gc,zero,-Y*(fc if i==0 else gc)]]))
  assert aps[1]+aps[2]==2*aps[0]
  M.append((vals[0],(vals[1]-vals[2])*(one/2),(vals[1]+vals[2])*(one/2)-vals[0]))
  aff.append((aps[0],aps[1]-aps[0]))
 L=det([r+[v] for r,v in zip(rs(zero)[:4],V[:4])])
 masks=[tuple(fc*v-gc*u for u,v in zip(*M)),tuple(Xi*u+L*v for u,v in zip(M[0],diag))]
 def rank_minor(ids,h):
  w=fc*s-gc; z=w*g+fc*l
  p=[(w*l,s*w*l),(z,s*z+w*l),(u*(fc*t-gc),t*u*(fc*t-gc)),
     (H*(fc*d-gc),d*H*(fc*d-gc)),(h*(fc*e-gc),e*h*(fc*e-gc))]
  return det([[*p[i],V[i],J[0][i]] for i in ids])
 for ids in combinations(range(5),4):
  if 1 in ids and 0 not in ids:continue
  z=rank_minor(ids,zero);aff.append((z,rank_minor(ids,one)-z))
 return scal,[diag,*M],masks,aff
def both_small(t,d,e):
 phi,psi,m=col_basis(t);D,T,M=phi[1],phi[2],m[2]
 A,Rl,Rg=col_extra(t);d0=D(d);assert d0!=0
 perp=lambda f:f-f(d)/d0*D
 xs=BP(F,{(1,0):one}); us=BP(F,{(0,1):one})
 # Instead of constructing BP-valued univariate polynomials, keep the
 # polynomial basis and evaluate linear combinations at each needed point.
 def ev(col,r):return dot([x for x,p in col],[p(r) for x,p in col])
 def jv(col,r):return dot([x for x,p in col],[prim(p,r) for x,p in col])
 def scale_probe(l,g,u,fc,gc,Y,regular):
  wd=lambda x:(1-fc*(x-d)) if regular else (x-gc)
  ye=lambda x:Y*(x-d) if regular else Y
  xi=[(l*wd(s),perp(A)),(u*wd(t),perp(T))]
  if regular:H=jv(xi,d)
  else:
   Jd=prim(D,d)/d0
   n=[(l,perp(Rl)),(g,perp(Rg)),(u,perp(M)),
      (-l*Y,perp(A)),(-u*Y,perp(T))]
   H=jv(n,d)/(Jd-Y)
  mark=[(l,perp(Rl)),(g,perp(Rg)),(u,perp(M)),
        (-l*ye(s),perp(A)),(-u*ye(t),perp(T)),(-H*(one/d0),D)]
  r4=jv(mark,d)+H*ye(d)
  C=fifth_small(t,d,e,l,g,u,H,fc,gc,Y,
       ev(xi,e),jv(xi,e),ev(mark,e),jv(mark,e),wd(e),ye(e))
  return C,r4,jv(xi,d)-H*wd(d)
 def no_man(C,b):
  S,N,Q,A=C
  (B0,T0),(B1,T1)=S
  r5=T0*B1-T1*B0
  lm=lambda B,T,z:z[0]*T*T-z[1]*B*T+z[2]*B*B
  r=[unit(F,p,ex,[*b,r5,*[lm(B,T,z) for B,T in S for z in N]]),
     unit(F,p,ex,[*b,r5,*[lm(B,T,q) for B,T in S for q in Q],
                  *[T*a[0]-B*a[1] for B,T in S for a in A]])]
  return r
 F0=xs;gc=d*F0+1;Y=1+(d-s)*F0
 g=F0*(one/d0);l=Y*(one/d0)
 C,q4,qq=scale_probe(l,g,us,F0,gc,Y,True)
 assert qq==0
 res=no_man(C,[q4])
 # Nonunit fourth: u,H both tiny force gamma unit and k=d.
 gamma=one/d0;l=(d-s)*gamma; Y=d-s
 # Get the unique u from the scalar fourth relation after normalizing H.
 def jc(x):
  wp=lambda f:prim(perp(f),d)
  return l*(s-d)*wp(A)+x*(t-d)*wp(T)
 assert jc(one)!=jc(zero)
 u=-jc(zero)/(jc(one)-jc(zero))
 assert prim(D,d)/d0 !=Y
 C,a,b=scale_probe(l,gamma,u,one,d,Y,False)
 assert a==b==0
 S,N,Q,A=C
 def gcdd(qs):
  G=R.zero()
  for q in qs:G=rgcd(G,R(list(q)))
  return G.degree()==0
 res.extend([gcdd([*S,*N]),gcdd([*S,*Q,*A])])
 assert tuple(res)==(True,True,True,True)

def reg_u_only(t,d,e):
 phi,psi,m=col_basis(t); D,T,M=phi[1],phi[2],m[2]
 A,_,_=col_extra(t)
 df=D(d);assert df!=0
 perp=lambda q:q-q(d)/df*D
 bt=prim(perp(T),d); ka=prim(perp(A),d); cm=prim(perp(M),d)
 assert bt!=0
 F0=one/(t-d);Y=cm/((t-d)*bt)
 du=M(d)-(t-s)*T(d);assert du!=0
 u=(Y-(t-s)*F0)/du
 g=(F0-u*T(d))/df;l=(t-s)*g
 X=BP(F,{(1,0):one})
 P=Z*(Z-s)**2*(Z-t)*(Z-d)*(Z-e)
 vals=[[prim(Z**i*P,r) for r in (s,t,d,e)] for i in range(2)]
 J=[[j[0],zero,*j[1:]] for j in vals]
 V=[vpoly(s),vpoly.derivative()(s),vpoly(t),vpoly(d),vpoly(e)]
 def hg(eta):return [[l,s*l,s*s*l],[g,s*g+l,s*s*g+2*s*l],
                       [one,t,t*t],[X,d*X,d*d*X],[eta,e*eta,e*e*eta]]
 def head(eta,tail):
  R=hg(eta); out=0
  for ids in combinations([i for i in range(len(tail)) if i!=2],2):
   out+=det([(R[j] if j in (2,*ids) else [zero]*3)+[V[j]]+([] if z is None else [z]) for j,z in enumerate(tail)])
  return out
 B=[head(zero,j) for j in J];Tsc=[head(one,j)-b for j,b in zip(J,B)]
 up=lambda p:R([p.d.get((i,0),zero) for i in range(p.degree()+1)]) if isinstance(p,BP) else R([p])
 gd=lambda qs:eval_gcd(qs,up)
 poles=gd(Tsc)
 assert poles
 # Xi/eps^2 is known from its zero at d and the fourth head.
 w=lambda r:1-F0*(r-d)
 K=(X-l*w(s)*ka)*(one/bt)
 xv=l*w(s)*perp(A)(e)+K*perp(T)(e)
 xj=l*w(s)*prim(perp(A),e)+K*prim(perp(T),e)
 mp=l*D+u*M-Y*(t-d)*(g*D+u*T)
 v=mp(e);j=prim(mp,e)
 C0=xj*v-xv*j;C1=-w(e)*v
 G=Z*prod(Z-r for r in (s,t,d,e));dc=G/G.derivative()(s)
 c=card(t,(zero,s,t,d,e));mp0=u*(-c+c.derivative()(s)*dc)
 Jm=[[prim(Z**i*mp0,s),zero,*[prim(Z**i*mp0,r) for r in (t,d,e)]] for i in range(2)]
 Dm=[(head(zero,j),head(one,j)-head(zero,j)) for j in Jm]
 L=head(zero,[None]*4)
 cross=[Tsc[0]*B[1]-Tsc[1]*B[0]]
 el=lambda p,q:[T*p-b*q for b,T in zip(B,Tsc)]
 no=gd([*cross,*el(C0,C1),*[r for p,q in Dm for r in el(p,q)]])
 cp=[*cross,*el(F0*Dm[1][0]-(d*F0+1)*Dm[0][0],F0*Dm[1][1]-(d*F0+1)*Dm[0][1]),
     *el(xv*Dm[0][0]+L*C0,xv*Dm[0][1]+L*C1)]
 def rank(ids,eta):
  w0=w(s); w1=-w0*g+F0*l
  rows=[[-w0*l,-s*w0*l],[w1,s*w1-w0*l],[-K,-t*K],[-X,-d*X],[-w(e)*eta,-e*w(e)*eta]]
  return det([rows[i]+[V[i],J[0][i]] for i in ids])
 for ids in combinations(range(5),4):
  if 1 in ids and 0 not in ids:continue
  q=rank(ids,zero);cp.extend(el(q,rank(ids,one)-q))
 assert no and gd(cp) and u!=0

def sing_H_only(t,d,e):
 phi,psi,m=col_basis(t); D,T,M=phi[1],phi[2],m[2]
 A,_,_=col_extra(t)
 df=D(d);assert df!=0
 perp=lambda q:q-q(d)/df*D
 Ji=prim(D,d)/df
 Bt=prim(perp(T),d);Bm=prim(perp(M),d)
 assert Bt!=0 and Ji!=(d-s) and Bm!=(d-s)*Bt
 # Normalize F=1 (unit on the singular fourth line), k=d, Y=J(D)(d)/D(d).
 g=one/df;l=(d-s)*g;H=Ji-l*df;assert H!=0
 X=BP(F,{(1,0):one})
 P=Z*(Z-s)**2*(Z-t)*(Z-d)*(Z-e)
 vals=[[prim(Z**i*P,r) for r in (s,t,d,e)] for i in range(2)]
 J=[[j[0],zero,*j[1:]] for j in vals]
 V=[vpoly(s),vpoly.derivative()(s),vpoly(t),vpoly(d),vpoly(e)]
 def hg(eta):return [[l,s*l,s*s*l],[g,s*g+l,s*s*g+2*s*l],
                       [X,t*X,t*t*X],[one,d,d*d],[eta,e*eta,e*e*eta]]
 def head(eta,tail):
  R=hg(eta); out=0
  for ids in combinations([i for i in range(len(tail)) if i!=3],2):
   out+=det([(R[j] if j in (3,*ids) else [zero]*3)+[V[j]]+([] if z is None else [z]) for j,z in enumerate(tail)])
  return out
 B=[head(zero,j) for j in J];Tsc=[head(one,j)-b for j,b in zip(J,B)]
 up=lambda p:R([p.d.get((i,0),zero) for i in range(p.degree()+1)]) if isinstance(p,BP) else R([p])
 gd=lambda qs:eval_gcd(qs,up)
 poles=gd(Tsc)
 assert poles
 w=lambda r:r-d
 xv=l*w(s)*perp(A)(e)+X*w(t)*perp(T)(e)
 xj=l*w(s)*prim(perp(A),e)+X*w(t)*prim(perp(T),e)
 mh=l*w(s)*prim(perp(A),d)+X*w(t)*prim(perp(T),d)
 mp=-H/df*D
 v=mp(e);j=prim(mp,e)
 C0=xj*v-xv*j;C1=-w(e)*v
 G=Z*prod(Z-r for r in (s,t,d,e));dc=G/G.derivative()(s)
 c=card(d,(zero,s,t,d,e));mp0=H*(-c+c.derivative()(s)*dc)
 Jm=[[prim(Z**i*mp0,s),zero,*[prim(Z**i*mp0,r) for r in (t,d,e)]] for i in range(2)]
 Dm=[(head(zero,j),head(one,j)-head(zero,j)) for j in Jm]
 L=head(zero,[None]*4)
 cross=[Tsc[0]*B[1]-Tsc[1]*B[0]]
 el=lambda p,q:[T*p-b*q for b,T in zip(B,Tsc)]
 no=gd([*cross,*el(C0,C1),*[r for p,q in Dm for r in el(p,q)]])
 cp=[*cross,*el(Dm[1][0]-d*Dm[0][0],Dm[1][1]-d*Dm[0][1]),
     *el(xv*Dm[0][0]+L*C0,xv*Dm[0][1]+L*C1)]
 def rank(ids,eta):
  w0=w(s); w1=w0*g+l
  rows=[[w0*l,s*w0*l],[w1,s*w1+w0*l],[w(t)*X,t*w(t)*X],[mh,d*mh],[w(e)*eta,e*w(e)*eta]]
  return det([rows[i]+[V[i],J[0][i]] for i in ids])
 for ids in combinations(range(5),4):
  if 1 in ids and 0 not in ids:continue
  q=rank(ids,zero);cp.extend(el(q,rank(ids,one)-q))
 assert no and gd(cp)

n=0
assert len(simple)==5 and sorted(k for r,k in raw)==[1,1,1,1,1,2]
assert s!=0
for t,d,e in permutations(simple,3):
 large_pair(t,d,e)
 both_small(t,d,e)
 reg_u_only(t,d,e)
 sing_H_only(t,d,e)
 n+=1
assert n==60
print("Both early collision: 60 third/fourth/fifth residue role assignments.")
print("Two medium heads: regular banks, refined diagonal/primitive, and nonunit fourth planes/points excluded.")
print("Both small, regular third-only medium, and singular fourth-only medium all excluded.")
