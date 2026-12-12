
s=d
def rgcd(a,b):
 if not env['DIRECT']:return a.gcd(b)
 while b:a,b=b,a%b
 return a

def fifth(first,h,Zeta,fc,gc,Y,Xi,JXi,Me,JMe,W,Ye):
 H=h[first.index(s)]
 # Rows 0..2 simple, row 3 confluent at s, and row 4 the ordinary fifth.
 P=Z*prod(Z-r for r in (*first,s,e)); inds=range(5)
 V=[vpoly(r) for r in first]+[vpoly.derivative()(s),vpoly(e)]
 def rows(eta):
  return [[z,r*z,r*r*z] for r,z in zip(first,h)]+[[Zeta,s*Zeta+H,s*s*Zeta+2*s*H],[eta,e*eta,e*e*eta]]
 T=[]
 for k in range(2):
  vals=[prim(Z**k*P,r) for r in first]+[zero,prim(Z**k*P,e)]
  fn=lambda a:det([r+[v,j] for r,v,j in zip(rows(a),V,vals)])
  B=fn(zero);T.append((B,fn(one)-B))
 C5=(JXi*Me-Xi*JMe,JXi-W*Me-Xi*Ye,-W)
 G=Z*prod(Z-r for r in (*first,e));dc=G/G.derivative()(s)
 u=[card(r,(zero,*first,e)) for r in (*first,e)]
 vs=[-v+v.derivative()(s)*dc for v in u]
 mark=[];affs=[]
 for k in range(2):
  ms=[];apps=[]
  for j in (zero,one,-one):
   pj=lambda r:dot(h+[j],[prim(Z**k*x,r) for x in vs])-Zeta*prim(Z**k*dc,r)
   vals=[pj(r) for r in first]+[-H*s**k,pj(e)]
   mm=[c+[v,u] for c,v,u in zip(rows(j),V,vals)]
   ms.append(det(mm))
   apps.append(det(mm[:4]+[[fc*fc,fc*gc,gc*gc,zero,-Y*(fc if k==0 else gc)]]))
  assert apps[1]+apps[2]==2*apps[0]
  affs.append((apps[0],apps[1]-apps[0]))
  mark.append((ms[0],(ms[1]-ms[2])*(one/2),(ms[1]+ms[2])*(one/2)-ms[0]))
 lam=det([r+[v] for r,v in zip(rows(zero)[:4],V[:4])])
 qd=[tuple(fc*v-gc*u for u,v in zip(*mark)),tuple(Xi*u+lam*v for u,v in zip(mark[0],C5))]
 jj=[prim(P,r) for r in first]+[zero,prim(P,e)]
 for exc in range(5):
  def trial(eta):
   n=[[(fc*r-gc)*z,r*(fc*r-gc)*z] for r,z in zip(first,h)]
   ws=fc*s-gc
   if exc==first.index(s):
    n.extend([[ws*H,s*ws*H],[(fc*e-gc)*eta,e*(fc*e-gc)*eta]])
    v=V[:3]+[vpoly(s),vpoly(e)]
    j=jj[:3]+[prim(P,s),jj[4]]
   else:
    c=fc*H+ws*Zeta
    n.extend([[c,s*c+ws*H],[(fc*e-gc)*eta,e*(fc*e-gc)*eta]])
    v=V;j=jj
   return det([n[k]+[v[k],j[k]] for k in inds if k!=exc])
  a=trial(zero);affs.append((a,trial(one)-a))
 return T,[C5,*mark],qd,affs

def live(first):
 ff,mm=basis(first); fs=[f.derivative()(s) for f in ff]
 ls=[(r-s)*v for r,v in zip(first,fs)]
 ip=first.index(s); ii=[one if i==ip else zero for i in range(3)]
 ps=[p.derivative()(s) for p in mm]
 vf=[f(e) for f in ff];jf=[prim(f,e) for f in ff]
 vq=[f(e) for f in mm];jq=[prim(f,e) for f in mm]
 vl=[(r-s)*v for r,v in zip(first,vf)];jl=[(r-s)*j for r,j in zip(first,jf)]
 # All-live regular fourth: chi(d)/(d-s)=1.
 k=next(k for k in range(3) if ls[k]!=0);i,j=[i for i in range(3) if i!=k]
 h=[None]*3;h[i]=BP(F,{(1,0):one});h[j]=BP(F,{(0,1):one})
 h[k]=(1-ls[i]*h[i]-ls[j]*h[j])*(one/ls[k])
 H=h[ip];fc=dot(h,fs);zeta=H*fc
 Y=dot(h,ps)+zeta
 q4=H*(Y-1)
 data=fifth(first,h,zeta,fc,s*fc+1,Y,
             dot(h,vf)-fc*dot(h,vl),dot(h,jf)-fc*dot(h,jl),
             dot(h,vq)-Y*dot(h,vl),dot(h,jq)-Y*dot(h,jl),
             1-fc*(e-s),Y*(e-s))
 T,no,q,a=data
 (B0,T0),(B1,T1)=T
 elim=lambda B,T,z:z[0]*T*T-z[1]*T*B+z[2]*B*B
 rr=[Y-1,T0*B1-T1*B0]
 assert unit(F,p,ex,[*rr,*[elim(B,T,z) for B,T in T for z in no]])
 assert unit(F,p,ex,[*rr,*[elim(B,T,z) for B,T in T for z in q],
                     *[T*z[0]-B*z[1] for B,T in T for z in a]])
 # Exact residue projective lines for a nonunit chi(d)/(d-s).
 pole=env['cross'](fs,ls);sing=env['cross'](ls,ii)
 assert any(pole) and any(sing)
 Zp=-dot(pole,ps)
 assert Zp!=0
 kp=s+pole[ip]/Zp;Yp=pole[ip]/Zp
 Fs=dot(sing,fs)
 assert Fs!=0
 Hs=dot(sing,ps)
 assert Hs!=0
 points=[(pole,Zp,kp,Yp),*((sing,v,s,(Hs+v)/Fs) for v in (zero,-Hs))]
 def gcd_bank(scal,q,a=()):
  g=R.zero()
  for ts in (*scal,*q,*a):g=rgcd(g,R(list(ts)))
  return g.degree()==0
 for h,zeta,k,Y in points:
  vv=[(r-k)*v for r,v in zip(first,vf)];jj=[(r-k)*j for r,j in zip(first,jf)]
  T,no,q,a=fifth(first,h,zeta,one,k,Y,
                  dot(h,vv),dot(h,jj),dot(h,vq)-Y*dot(h,vf),dot(h,jq)-Y*dot(h,jf),e-k,Y)
  assert gcd_bank(T,no) and gcd_bank(T,q,a)

def live_balanced(a,b,e):
 first=(s,a,b)
 ff,mm=basis(first)
 f1=[r.derivative()(s) for r in ff]
 f2=[r.derivative().derivative()(s)/2 for r in ff]
 p1=[r.derivative()(s) for r in mm];p2=[r.derivative().derivative()(s)/2 for r in mm]
 chi1=[(r-s)*v for r,v in zip(first,f1)]
 chi2=[(r-s)*v for r,v in zip(first,f2)]
 x=BP(F,{(1,0):one}); y=BP(F,{(0,1):one})
 k=next(i for i in (1,2) if chi1[i]!=0); j=3-k
 h=[zero,None,None];h[j]=x;h[k]=(1-x*chi1[j])*(one/chi1[k])
 r2=dot(h,chi2); f0=dot(h,f1);Y=dot(h,p1);cz=dot(h,f2)
 early=y*(1-Y)+(dot(h,p2)-r2*Y)*(one/6)
 czeta=y*f0+(r2*f0-cz)*(one/6)
 def rows(eta):
  return [[y,s*y,s*s*y],[one,a,a*a],[one,b,b*b],[czeta,s*czeta+y,s*s*czeta+2*s*y],[eta,e*eta,e*e*eta]]
 V=[vpoly(r) for r in first]+[vpoly.derivative()(s),vpoly(e)]
 def dval(eta,tail):
  hrows=rows(eta)
  inds=range(len(tail));total=0
  for l in [i for i in (0,3,4) if i<len(tail)]:
   data=[(hrows[i] if i in (1,2,l) else [zero]*3)+[V[i]]+([] if v is None else [v]) for i,v in enumerate(tail)]
   total+=det(data)
  return total
 P=Z*(Z-s)**2*(Z-a)*(Z-b)*(Z-e)
 JP=[[prim(Z**j*P,r) for r in first]+[zero,prim(Z**j*P,e)] for j in range(2)]
 assert vpoly.derivative()(s)*JP[0][0]!=0
 c0=dval(zero,JP[0]);t0=dval(one,JP[0])-c0
 assert t0.degree()==0 and t0.d[(0,0)]!=0
 eta=-c0*(one/t0.d[(0,0)])
 scalar=dval(eta,JP[1]); lam=dval(zero,[None]*4)
 vf=[r(e) for r in ff]; jf=[prim(r,e) for r in ff]
 vm=[r(e) for r in mm];jm=[prim(r,e) for r in mm]
 chi=[(r-s)*v for r,v in zip(first,vf)]; jchi=[(r-s)*j for r,j in zip(first,jf)]
 Xi=dot(h,vf)-f0*dot(h,chi); JXi=dot(h,jf)-f0*dot(h,jchi)
 Me=dot(h,vm)-Y*dot(h,chi); JMe=dot(h,jm)-Y*dot(h,jchi)
 diag=JXi*Me-Xi*JMe
 G=Z*prod(Z-r for r in (*first,e));dc=G/G.derivative()(s)
 cards=[card(r,(zero,*first,e)) for r in (a,b)]
 mc=[-v+v.derivative()(s)*dc for v in cards]
 ds=[]
 for k in range(2):
  vals=[dot(h[1:],[prim(Z**k*v,r) for v in mc]) for r in first]+[zero,dot(h[1:],[prim(Z**k*v,e) for v in mc])]
  ds.append(dval(eta,vals))
 no=unit(F,p,ex,[early,scalar,diag,*ds])
 Gc=s*f0+1; CM=(f0*a-Gc)*(f0*b-Gc)
 comp=unit(F,p,ex,[early,scalar,CM,f0*ds[1]-Gc*ds[0],Xi*ds[0]+lam*diag])
 assert no and comp
def one_live(a,b,e):
 first=(s,a,b); ff,mm=basis(first)
 chi=(a-s)*ff[1].derivative()(s)
 assert chi!=0
 A=one/chi
 f=A*ff[1].derivative()(s); f2=A*ff[1].derivative().derivative()(s)/2
 r2=(a-s)*f2
 Y=A*mm[1].derivative()(s); p2=A*mm[1].derivative().derivative()(s)/2
 assert Y!=1
 U=(r2*Y-p2)/(F(6)*(1-Y))
 Zz=U*f+(r2*f-f2)/6
 X=BP(F,{(1,0):one})
 V=[vpoly(r) for r in first]+[vpoly.derivative()(s),vpoly(e)]
 def rows(eta):
  return [[U,s*U,s*s*U],[one,a,a*a],[X,b*X,b*b*X],[Zz,s*Zz+U,s*s*Zz+2*s*U],[eta,e*eta,e*e*eta]]
 def dval(eta,tail):
  hrows=rows(eta);total=0
  for low in combinations([i for i in range(len(tail)) if i!=1],2):
   data=[(hrows[i] if i in (1,*low) else [zero]*3)+[V[i]]+([] if v is None else [v]) for i,v in enumerate(tail)]
   total+=det(data)
  return total
 P=Z*(Z-s)**2*(Z-a)*(Z-b)*(Z-e)
 JP=[[prim(Z**j*P,r) for r in first]+[zero,prim(Z**j*P,e)] for j in range(2)]
 B=[dval(zero,p) for p in JP]; T=[dval(one,p)-tt for p,tt in zip(JP,B)]
 up=lambda f:R([f.d.get((i,0),zero) for i in range(f.degree()+1)]) if isinstance(f,BP) else R([f])
 pole=rgcd(up(T[0]),up(T[1])).degree()==0
 Vphi=A*ff[1](e);Jphi=A*prim(ff[1],e)
 assert pole
 wa=-(U*ff[0].derivative()(s)+(1-f*(b-s))*X*ff[2].derivative()(s))*(one/f)
 Xi=U*ff[0](e)+wa*Vphi+(1-f*(b-s))*X*ff[2](e)
 JXi=U*prim(ff[0],e)+wa*Jphi+(1-f*(b-s))*X*prim(ff[2],e)
 Me=A*mm[1](e)-(a-s)*Y*Vphi;JMe=A*prim(mm[1],e)-(a-s)*Y*Jphi
 diag=JXi*Me-Xi*JMe; diagT=-(1-f*(e-s))*Me
 G=Z*prod(Z-r for r in (*first,e));dc=G/G.derivative()(s)
 cc=card(a,(zero,*first,e));mc=A*(-cc+cc.derivative()(s)*dc)
 vals=[[prim(Z**k*mc,r) for r in first]+[zero,prim(Z**k*mc,e)] for k in range(2)]
 marks=[(dval(zero,v),dval(one,v)-dval(zero,v)) for v in vals]
 S=[T[0]*B[1]-T[1]*B[0]]
 def elm(c,h):return [ts*c-bs*h for bs,ts in zip(B,T)]
 def dom(polys):
  gg=R.zero()
  for p in polys:gg=rgcd(gg,up(p))
  return gg.degree()==0
 no=dom([*S,*elm(diag,diagT),*[u for d,t in marks for u in elm(d,t)]])
 lam=dval(zero,[None]*4); Gc=s*f+1
 cp=[*S,*elm(f*marks[1][0]-Gc*marks[0][0],f*marks[1][1]-Gc*marks[0][1]),
      *elm(Xi*marks[0][0]+lam*diag,Xi*marks[0][1]+lam*diagT)]
 # Divide the two head columns of the true rank-three bank by epsilon^2.
 def rank_minor(ids,eta):
  vs=[-U,-wa*A,(f*(b-s)-1)*X]
  rr=[[z,r*z] for r,z in zip(first,vs)]
  rr.extend([[f*U-Zz,s*(f*U-Zz)-U],[(f*(e-s)-1)*eta,e*(f*(e-s)-1)*eta]])
  return det([rr[i]+[V[i],JP[0][i]] for i in ids])
 for ids in combinations(range(5),4):
  if 3 in ids and 0 not in ids:continue
  cc0=rank_minor(ids,zero)
  cp.extend(elm(cc0,rank_minor(ids,one)-cc0))
 assert no and dom(cp)

def early(first,e):
 a,t,b=first
 assert s!=t
 _,mm=basis(first)
 G=Z*prod(Z-r for r in first)
 ell=[prim(Z**i*G,t) for i in range(3)]
 ph=G*R([-ell[1],ell[0]]); ps=G*R([-ell[2],zero,ell[0]])
 F1=ph.derivative()(s); G1=ps.derivative()(s)
 ja,ka=prim(ph,a),prim(ps,a);jb,kb=prim(ph,b),prim(ps,b)
 U0=(Z*ja*(b-s)+jb*(s-a))/(b-a);V0=(Z*ka*(b-s)+kb*(s-a))/(b-a)
 U1=(jb-Z*ja)/(b-a);V1=(kb-Z*ka)/(b-a)
 D=F1*V0-G1*U0
 X=prim(ph,s)*V1-prim(ps,s)*U1
 H=(one if s==a else Z)
 S=H*(G1*U1-F1*V1)
 q0=mm[0].derivative()(s)+Z*mm[2].derivative()(s)
 q4=X*(q0*D+S)+H*D*D
 P=Z*(Z-s)*prod(Z-r for r in (*first,e))
 T=[]
 for k in range(2):
  q=Z**k*P
  jp=[prim(q,r) for r in first]+[zero,prim(q,e)]
  vv=[vpoly(r) for r in first]+[D*vpoly.derivative()(s),vpoly(e)]
  fn=lambda eta:det([m+[v,j] for m,v,j in zip(
     [[h,h*r,h*r*r] for r,h in zip(first,[one,zero,Z])]+[[S,s*S+D*H,s*s*S+2*s*D*H],[eta,e*eta,e*e*eta]],
     vv,jp)])
  B=fn(zero);T.append((B,fn(one)-B))
 (B0,T0),(B1,T1)=T
 Q,rem=divmod(R(T0*B1-T1*B0),Z**(1 if s==a else 3))
 assert rem.is_zero()
 assert rgcd(q4,Q).degree()==0
def dead_match(a,b,e):
 first=(a,s,b); _,mm=basis(first)
 G=Z*prod(Z-r for r in first); ell=[prim(Z**i*G,s) for i in range(3)]
 ph=G*R([-ell[1],ell[0]]);ps=G*R([-ell[2],zero,ell[0]])
 f1,f2=ph.derivative()(s),ph.derivative().derivative()(s)/2
 g1,g2=ps.derivative()(s),ps.derivative().derivative()(s)/2
 N4=(f2*g1-f1*g2)/6
 U=(Z*prim(ph,a)*(b-s)+prim(ph,b)*(s-a))/(b-a)
 Vv=(Z*prim(ps,a)*(b-s)+prim(ps,b)*(s-a))/(b-a)
 D=f1*Vv-g1*U
 assert D.degree()==1
 z=-D[0]/D[1]
 assert z!=0 and U(z)!=0 and f1!=0 and N4!=0
 p1=mm[0].derivative()(s)+z*mm[2].derivative()(s)
 assert p1!=0
 P=Z*(Z-s)**2*(Z-a)*(Z-b)*(Z-e)
 jp=[[prim(Z**j*P,r) for r in first]+[zero,prim(Z**j*P,e)] for j in range(2)]
 vf=[vpoly(r) for r in first]+[vpoly.derivative()(s),vpoly(e)]
 check=vf[1]*vf[3]*(jp[0][1]*jp[1][4]-jp[1][1]*jp[0][4])
 assert check!=0 and len({a,s,b,e})==4
 def Q(H):
  ts=[]
  for j in jp:
   fn=lambda eta:det([q+[v,k] for q,v,k in zip(
     [[one,a,a*a],[zero,zero,zero],[z,b*z,b*b*z],[H,s*H,s*s*H],[eta,e*eta,e*e*eta]],vf,j)])
   B=fn(zero);ts.append((B,fn(one)-B))
  (B0,T0),(B1,T1)=ts
  return T0*B1-T1*B0
 assert Q(-p1)!=0

assert len(simple)==5 and sorted(k for r,k in raw)==[1,1,1,1,1,2]
n=0
for a,b in combinations(simple,2):
 first=(s,a,b)
 for e in (r for r in simple if r not in first):
  live(first)
  live_balanced(a,b,e)
  one_live(a,b,e)
  one_live(b,a,e)
  for rr in permutations(first):
   if rr[1]!=s:early(rr,e)
  dead_match(a,b,e)
  dead_match(b,a,e)
  n+=1
assert n==30
print("First-three/fourth coalescence: 120 matched-live and 60 matched-dead early branches.")
print("Three-live fourth: 30 regular leading planes, 60 singular points, 30 pole points.")
print("Small-head regular: 30 balanced planes and 60 single-dominant residue checks.")
print("All scopes include both fifth completion alternatives.")
