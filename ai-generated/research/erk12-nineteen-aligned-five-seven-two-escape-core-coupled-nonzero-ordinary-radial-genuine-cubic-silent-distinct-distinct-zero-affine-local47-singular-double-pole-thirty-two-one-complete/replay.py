from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from hashlib import sha256
from math import comb
from json import loads
from flint import fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs\",\"c0efb8d720a604cf49a1dcf1b96b81615e2ba47f6b2b40b3b1cc639b7b2ffeee\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-four-twenty-five-disc\",\"8679d76e67f9090e3e56ab42431edeefd96aaa2052a3bc821f0ddd4dc0a68c60\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-calibration-pole-eleven-thirty-six-disc\",\"158d7d9dc8a5d92f62a67ce27d8bb84bdc4dfadd9a477f5d16eab3a2d54c4d4f\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc\",\"6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite\",\"ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection\",\"119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2\"]]")
for q,h in pins:
    assert sha256((base/q/'SHA256SUMS').read_bytes()).hexdigest()==h,q
pencil=base/pins[0][0]/'replay.py'
assert sha256(pencil.read_bytes()).hexdigest()=='654680037eb3120a41adbde2ffda6779bee07c6c0e7107d9d69d5d977022f3d1'
data={'__file__':str(pencil)}
with redirect_stdout(StringIO()):
    exec(compile(pencil.read_text().split('\nassert C.degree()==160',1)[0],str(pencil),'exec'),data)
C=data['C']
assert C.degree()==160
app=data['how']
MM=data['Ms']
co=[(h,e)for h,e in C.factor()[1]if int(h(32))%47==0]
assert len(co)==1
H13,ec=co[0]
assert H13.degree()==13 and ec==3
assert int(H13.leading_coefficient())%47==24 and int(H13.derivative()(32))%47==26
assert int(data['n'](32))%47==int(data['d'](32))%47==17
assert data['ff']%H13==0 and all(z%H13==0 for z in data['rr'])
print('degree-13 exact common center with simple t=32, r=1 place')
for i,j in ((1,0),(0,1),(2,0),(1,1),(0,2)):
    assert all(app(v,33,it=i,ir=j)%H13==0 for v in MM)
for i,j in ((3,0),(2,1),(1,2),(0,3)):
    assert all(app(v,33,it=i,ir=j)%H13!=0 for v in MM)
def ev(q,a=32,b=1,i=0,j=0):
    return sum(c*comb(k,i)*comb(l,j)*pow(a,k-i,47)*pow(b,l-j,47)
     for (k,l),c in q.items()if k>=i and l>=j)%47
p,y=data['P'],data['Y']
pcs=[[ev(v,i=3-j,j=j)for v in MM]for j in range(4)]
rows=data['reshape']([p(list(u))for u in zip(*pcs)])
g=p(0)
for v in data['mins'](rows,3):g=g.gcd(v)
assert g==(y-34)**3 and data['rank'](data['reshape'](pcs[3]),47)==3
assert data['rank'](data['reshape'](pcs[0]),47)==3
print('exact first and second M jets vanish; cubic finite gcd (z-34)^3, horizontal/vertical rank 3')
g=data['z']['g']
l=g['guard']['lead']
Pnum=g['a']*g['r']*(g['gamma']/4-2*g['zeta'])
def pay(x):
    num,den=x.n.to_dict(),x.d.to_dict()
    rdeg=max(j for i,j in num)
    assert app(num,rdeg)%H13==0
    dd=ev(den)
    assert dd!=0 and ev(num)==0
    return (ev(num,i=1)+34*ev(num,j=1))*pow(dd,-1,47)%47
assert pay(l)==16 and pay(Pnum)==24
print('true auxiliary l and pre-division pi numerator vanish, direction units 16,24; pi residue 25')

old=base/pins[1][0]/'replay.py'
sym=base/pins[-1][0]/'replay.py'
assert sha256(old.read_bytes()).hexdigest()=='01c11fdfac6e18cc3d9bf43747ce741faff54efc743bd7db6393ac8fc5f69f16'
assert sha256(sym.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
raw=old.read_text()
a=raw.index('src=sym.read_text()')
b=raw.index("K=S['GF'](47)")+len("K=S['GF'](47)")
sub=raw[a:b]
mark="S={}\nexec(compile(code,str(sym)"
hook=loads("[[\"    assert l!=K.zero\\n    pi=a*r*(gam/4-2*zeta)/l\",\"    assert l==K.zero\\n    pi=K(25)\"],[\"Arow=[];Brow=[];Erow=[];Frow=[];ell=[]\",\"Arow=[];Brow=[];Erow=[];Frow=[];ell=[];Num=[]\"],[\"L=s.rem((hh*s.quo(AA+BB*s.f(x),S)+BB)*s.inv2(hh*s.quo(K0+K1*s.f(x),S)+K1,T),T)\",\"Num.append(s.rem(hh*s.quo(AA+BB*s.f(x),S)+BB,T));L=s.R.zero\"],[\"    self.AA,self.BB,self.EE,self.FF,self.ell=Arow,Brow,Erow,Frow,ell\",\"    self.Num=Num\\n    self.Den=s.rem(hh*s.quo(K0+K1*s.f(x),S)+K1,T)\\n    self.AA,self.BB,self.EE,self.FF,self.ell=Arow,Brow,Erow,Frow,ell\"]]")
rules="\n".join(f"assert code.count({a!r})==1\ncode=code.replace({a!r},{b!r})" for a,b in hook)
assert sub.count(mark)==1
sub=sub.replace(mark,rules+"\n"+mark)
vals={'sym':sym}
exec(compile(sub,str(old),'exec'),vals)
S,K=vals['S'],vals['K']
Pmod=fmpz_mod_poly_ctx(47)
t,r=32,1
C=S['Chart'](K,K(t),K(r))
assert C.Den==0
x=C.x;Q,T=C.Q,C.T
assert Q==x*x+13*x+27 and T==x*x+38*x+25 and C.hbar==8
assert [a for a in range(47) if Q(K(a))==0]==[6,28]
assert [a for a in range(47) if T(K(a))==0]==[11,45]
assert C.Num==[10*x+38,33*x+22,6*x+4]
ratio=C.rem(C.Num[1]*C.inv2(C.Num[0],T),T)
ratio2=C.rem(C.Num[2]*C.inv2(C.Num[0],T),T)
assert ratio==8 and ratio2==10 and 3*(C.R.one+ratio)/2+ratio2==0
print('calibration numerators and integral ratios',C.Num,ratio,ratio2,flush=True)

def raw_rows(A,extras):
    x=A.x
    z=A.K.zero
    src=A.init_rows([])
    q=A.rem(A.Num[1]*A.inv2(A.Num[0],A.T),A.T).get((0,),z)
    old=[]
    for i,row in enumerate(src[:2]):
         c0=row[1].get((0,),z); c1=row[2].get((0,),z)
         pp=c0+x*c1
         a=A.quo(row[0]-pp*(x-2)*A.D/12,x-2)
         c=A.quo(row[-1]+pp*(x-2)*A.N/12,x-2)
         taus=[]
         for S0,V,W in extras:
              dj=A.db(S0,V)
              bj=(S0-2)*(A.N(S0)-A.D(S0)*V)/12
              orig=A.EE[i](S0)+A.FF[i](S0)*V
              taus.append(A.R(orig-c0*dj-c1*(S0*dj+bj)))
         old.append([a,*taus,c])
    return old

def lower(A,extras):
    x=A.x;z=A.K.zero
    old=raw_rows(A,extras)
    q=A.rem(A.Num[1]*A.inv2(A.Num[0],A.T),A.T).get((0,),z)
    assert -A.K0-(x-2)**2*A.N/12==-(x-2)*A.P
    assert -A.K1+(x-2)**2*A.D/12==(x-2)*A.m-A.R2
    C0=A.quo(-A.K0-(x-2)**2*A.N/12,x-2)
    H0=A.quo(-A.K1+(x-2)**2*A.D/12,x-2)
    return [[H0,*[A.R.zero]*len(extras),C0],
            [b-a*q for a,b in zip(*old)]]
def eliminate(A,row,extras):
   x=A.x
   p0,p1=row[1].get((0,),A.K.zero),row[2].get((0,),A.K.zero)
   p=p0+x*p1
   hh=A.quo(row[0]-p*(x-2)*A.D/12,x-2)
   cc=A.quo(row[-1]+p*(x-2)*A.N/12,x-2)
   taps=[]
   for src,(z,v,w)in zip(row[3:-1],extras):
      dj=A.db(z,v); bj=(z-2)*(A.N(z)-A.D(z)*v)/12
      taps.append(src-p0*dj-p1*(z*dj+bj))
   return [hh,*taps,cc]

rr=lower(C,[])
print('new compensated original two rows',rr,flush=True)
h=[z[0]for z in rr];c=[z[1]for z in rr]
B10=C.quo(h[0]*c[1]-h[1]*c[0],(x-1)*Q*T)
assert B10==5*x*x+28*x+15
print('unit actual compensated tenth quadratic',B10,flush=True)
if B10!=0:
    q=Pmod([int(B10.get((i,),K.zero))for i in range(B10.degree()+1)])
    assert q.factor()[1]==[(Pmod([10,1]),1),(Pmod([5,1]),1)]
    print('actual compensated tenth factors',q.factor(),flush=True)
    for v0,e0 in q.factor()[1]:
      poly=S['Poly'].from_dict({(i,):int(c)for i,c in enumerate(v0.coeffs())},(S['symbols']('Y'),),domain=K)
      L=S['Ext'](poly);z=L.generator
      tag=(-int(v0[0]))%47
      assert tag in (37,42)
      A=S['Chart'](L,L(t),L(r));u=A.x
      rs=lower(A,[])
      hc=[(v(z),w(z))for v,w in rs]
      print('tenth head eq',v0,z,hc,flush=True)
      v=next((-c/h for h,c in hc if h!=L.zero),None)
      assert v==L({37:-17,42:13}[tag]) and all(a*v+b==L.zero for a,b in hc)
      print('unit physical tenth head',tag,v,flush=True)
      W=A.P(z)-A.m(z)*v

      Rho=A.quo((u-2)*A.R1+3*u*A.R2/2,(u-1)*(u-2)*A.Q)
      assert Rho.degree()<=0
      c0,_,_=map(A.coe2,A.LateSQ)
      aa=A.coe2(A.rem(A.hbar**2*A.f(u)+A.hbar*A.Snorm,A.T))
      tt=A.rem(A.hbar*A.Num[0],A.T)
      bb=A.coe2(A.rem(-3*u*tt*A.inv2(2*(u-2),A.T),A.T))
      cc=A.coe2(tt)
      h0,c0t=raw_rows(A,[])[0]
      tail=h0(z)*v+c0t(z)
      M=[[aa[i],bb[i],cc[i]]for i in range(2)]+[[v*A.Snorm(z),-3*z*tail/2,(z-2)*tail]]
      R=c0+[v*v-v*A.R0(z)]
      det2=S['det'](M,L.one)
      wv=S['solve'](M,R,L.one)
      d0,cv={37:(-15,[-4,17,-11]),42:(-5,[-7,21,3])}[tag]
      assert det2==L(d0)!=L.zero and wv==list(map(L,cv))
      print('unit physical old+tenth square solve (k*rho,k*s,u*s)',det2,wv,flush=True)
      a0,g0,e0=wv
      ex0=[(z,v,W)]
      rows=lower(A,ex0)
      h,d,c=rows[0];hh,e,cc=rows[1]
      ii=h*e-hh*d; jj=-c*e+cc*d; tt0=-h*cc+hh*c
      rawh,rawt,rawc=raw_rows(A,ex0)[0]
      qnew=(u-2)*e0-3*u*g0/2
      sq=jj*jj-jj*ii*(A.R0+A.Snorm*a0)-ii*qnew*(rawh*jj+rawt*tt0+rawc*ii)
      cut=(u-1)*A.Q*A.T*(u-z)
      U=A.quo(sq,cut)
      assert jj.degree()==5 and ii.degree()==2 and U.degree()==4 and S['pgcd'](U,ii).degree()==0
      print('full-degree repaired actual eleventh U and unit denominator gcd',U,S['pgcd'](U,ii),flush=True)

      Pfix=A.P.monic()
      Z0=A.t*u
      Psi=132*Z0**7/7-330*Z0**6/6+300*Z0**5/5-120*Z0**4/4+20*Z0**3/3-Z0**2/2
      theta=(u-L.one/A.t)*Psi
      bv,cv,gv=theta.gcdex(Pfix)
      assert gv==A.R.one
      U0L=((u-2)*jj*bv)%Pfix
      mm0=[[(U0L*u**j%Pfix).get((i,),L.zero)for j in range(3)]for i in range(1,5)]
      print('honest repaired profile zero-affine maximal minor residues',
            [S['det']([mm0[i]for i in J],L.one)for J in combinations(range(4),3)],flush=True)
      q=S['Poly'].from_dict(U.monic().to_dict(),(S['symbols']('Y11'),),domain=L)
      E=S['Ext'](q);s=E.generator
      AA=S['Chart'](E,E(t),E(r))
      X10,V10,W10=E(z),E(v),E(W)
      ex10=[(X10,V10,W10)]
      rr11=lower(AA,ex10)
      M11=[[f(s)for f in row[:-1]]for row in rr11]
      I11=S['det'](M11,E.one)
      V11,Tap11=S['solve'](M11,[-row[-1](s)for row in rr11],E.one)
      V11_10=(s-2)*Tap11
      W11=AA.P(s)-AA.m(s)*V11
      ex=ex10+[(s,V11,W11)]
      cc0=(X10-2)*(AA.N(X10)-AA.D(X10)*V10)/12
      cc1=(s-2)*(AA.N(s)-AA.D(s)*V11)/12
      Delta10=AA.db(X10,V10)
      mom0=cc1-Delta10*V11_10
      mom1=s*cc1-(X10*Delta10+cc0)*V11_10
      x=AA.x
      def phi(X):
          z=AA.t*X
          return 132*z**7/7-330*z**6/6+300*z**5/5-120*z**4/4+20*z**3/3-z**2/2
      def feat(X,V,W,physicalF=None):
          J=physicalF
          if J is None:
              J=AA.AA[0]+AA.BB[0]*V if X is x else AA.AA[0](X)+AA.BB[0](X)*V
          return [X**j*V for j in range(5)]+[J,X*J,X*X*W,phi(X)]
      def dl(fun,vanish=False):
          h=fun(x,AA.f(x),AA.wh(x))
          a=fun(x,E.one,E.zero);b=fun(x,E.zero,E.one);c=fun(x,E.zero,E.zero)
          vec=isinstance(h,list)
          if not vec:h,a,b,c=[h],[a],[b],[c]
          R=[]
          inv=AA.inv2(5*(x-2)/4,AA.T)
          for g,v,w,z in zip(h,a,b,c):
              rem=AA.rem(g,AA.Snorm)
              if vanish:assert rem==0
              R.append(AA.rem(inv*(AA.hbar*AA.quo(g-rem,AA.Snorm)+v-z+(w-z)*(AA.W0*AA.hbar-AA.m)),AA.T))
          return R if vec else R[0]
      G=AA.old_data_scalar(feat,physical=False)
      G.extend(list(map(list,zip(*[AA.coe2(f)for f in dl(feat)]))))
      t0,c0=raw_rows(AA,[])[0]
      t1,t01,c1=raw_rows(AA,ex10)[0]
      F10=(X10-2)*(t0(X10)*V10+c0(X10))
      F11=(s-2)*(t1(s)*V11+t01(s)*Tap11+c1(s))
      G.extend((feat(*ex[0],physicalF=F10),feat(*ex[1],physicalF=F11)))
      norm=S['norm_ext']
      gd=norm(S['det'](G,E.one))
      print('actual eleventh and actual grade-7 determinant multiplication norms',norm(I11),gd,flush=True)
      assert norm(I11)==L({37:-19,42:14}[tag])!=L.zero and gd==L({37:14,42:-22}[tag])!=L.zero
      Hrows=lower(AA,ex)
      rawF=raw_rows(AA,ex)[0]
      for j,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
          paid=AA.fit0(Tk)
          iT=lambda x,v:S['dot'](paid,AA.gg(x,v))
          sT=lambda x:x**7/7 if j==0 else x*0
          dT=lambda x,v,w:Tk(x,v,w)-S['dot'](paid,AA.bb(x,v))
          da=AA.coe2(dl(dT,True))
          db=[dT(*g)for g in ex]
          baseT=lambda x,v,w:iT(x,v)-sT(x)
          rhs=AA.old_data_scalar(baseT,physical=False)
          rhs.extend(AA.coe2(dl(baseT)))
          rhs.extend((baseT(*ex[0])+da[0]*cc0+da[1]*X10*cc0,
                      baseT(*ex[1])+da[0]*mom0+da[1]*mom1+db[0]*V11_10))
          co=S['solve'](G,rhs,E.one)
          assert co is not None
          pp=AA.R.from_dict({(i,):a for i,a in enumerate(co[:5])})
          qq=x*x*co[7]
          Hg=eliminate(AA,[iT(x,E.one)-iT(x,E.zero)-pp+AA.m*qq,*map(AA.R,da+db),
                       iT(x,E.zero)-sT(x)-AA.P*qq-phi(x)*co[8]],ex)
          Hrows.append([a-(AA.R(co[5])+x*co[6])*b for a,b in zip(Hg,rawF)])
      A11=lower(AA,ex10)
      hh1,dd1,cc1=A11[0];hh2,dd2,cc2=A11[1]
      IF=hh1*dd2-hh2*dd1
      HF=-cc1*dd2+cc2*dd1
      TF=-hh1*cc2+hh2*cc1
      U2=AA.R.from_dict({q:E(c)for q,c in U.monic().to_dict().items()})
      UU=AA.quo(U2,x-s)
      for jj,rr0 in enumerate(Hrows[2:]):
          nez=(rr0[0]*HF+rr0[1]*TF+rr0[-1]*IF)%UU
          mm=[[(nez*x**j0%UU).get((i0,),E.zero)for j0 in range(3)]for i0 in range(3)]
          nn0=norm(S['det'](mm,E.one))
          assert nn0==L({37:(9,-22,9),42:(11,-6,11)}[tag][jj])!=L.zero
          print('actual twelfth grade-seven residual norm after exact zero newest tap',tag,jj,nn0,flush=True)
print('complete paid (32,1) residue exclusion; (32,17) not claimed')
