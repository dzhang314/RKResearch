from pathlib import Path
from hashlib import sha256
from itertools import combinations
from json import loads
from flint import fmpz_mod_poly_ctx
base=Path(__file__).resolve().parent.parent
pins=loads("[[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-four-twenty-five-disc\",\"8679d76e67f9090e3e56ab42431edeefd96aaa2052a3bc821f0ddd4dc0a68c60\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-thirty-two-fourteen-disc\",\"6f76399abc4f32cdacaa390bc27ccf460235adfc5c7a214ca52a4e6d260c001c\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection\",\"119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-twelfth-hermite\",\"ffe23d6f307d5e6c7b054919327d576a3b4ef99b567d1df1555a8ae23c2f795e\"],[\"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree\",\"9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b\"]]")
for q,h in pins:
    assert sha256((base/q/'SHA256SUMS').read_bytes()).hexdigest()==h,q
old=base/pins[0][0]/'replay.py'
sym=base/pins[2][0]/'replay.py'
assert sha256(old.read_bytes()).hexdigest()=='01c11fdfac6e18cc3d9bf43747ce741faff54efc743bd7db6393ac8fc5f69f16'
assert sha256(sym.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
raw=old.read_text()
a=raw.index('src=sym.read_text()')
b=raw.index("K=S['GF'](47)")+len("K=S['GF'](47)")
sub=raw[a:b]
mark="S={}\nexec(compile(code,str(sym)"
hook=loads("[[\"Arow=[];Brow=[];Erow=[];Frow=[];ell=[]\",\"Arow=[];Brow=[];Erow=[];Frow=[];ell=[];Num=[]\"],[\"L=s.rem((hh*s.quo(AA+BB*s.f(x),S)+BB)*s.inv2(hh*s.quo(K0+K1*s.f(x),S)+K1,T),T)\",\"Num.append(s.rem(hh*s.quo(AA+BB*s.f(x),S)+BB,T));L=s.R.zero\"],[\"    self.AA,self.BB,self.EE,self.FF,self.ell=Arow,Brow,Erow,Frow,ell\",\"    self.Num=Num\\n    self.Den=s.rem(hh*s.quo(K0+K1*s.f(x),S)+K1,T)\\n    self.AA,self.BB,self.EE,self.FF,self.ell=Arow,Brow,Erow,Frow,ell\"]]")
rules="\n".join(f"assert code.count({a!r})==1\ncode=code.replace({a!r},{b!r})" for a,b in hook)
assert sub.count(mark)==1
sub=sub.replace(mark,rules+"\n"+mark)
vals={'sym':sym}
exec(compile(sub,str(old),'exec'),vals)
S,K=vals['S'],vals['K']
Pmod=fmpz_mod_poly_ctx(47)

t,r=11,36
C=S['Chart'](K,K(t),K(r))
assert C.Den==0
x=C.x;Q,T=C.Q,C.T
assert Q==T==x*x+10*x+1 and C.Num==[8*x+9,23*x+20,24*x+27]
ratio=C.rem(C.Num[1]*C.inv2(C.Num[0],T),T)
ratio2=C.rem(C.Num[2]*C.inv2(C.Num[0],T),T)
assert ratio==44 and ratio2==3 and 3*(C.R.one+ratio)/2+ratio2==0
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
assert B10==11*x*x+24*x+25
print('actual compensated tenth degree / residue',B10.degree(),B10,flush=True)
if B10!=0:
    q=Pmod([int(B10.get((i,),K.zero))for i in range(B10.degree()+1)])
    assert q.factor()[1]==[(Pmod([45,15,1]),1)]
    print('actual compensated tenth factors',q.factor(),flush=True)
    for v0,e0 in q.factor()[1]:
      poly=S['Poly'].from_dict({(i,):int(c)for i,c in enumerate(v0.coeffs())},(S['symbols']('Y'),),domain=K)
      L=S['Ext'](poly);z=L.generator
      A=S['Chart'](L,L(t),L(r));u=A.x
      rs=lower(A,[])
      hc=[(v(z),w(z))for v,w in rs]
      print('tenth head eq',v0,z,hc,flush=True)
      v=next((-c/h for h,c in hc if h!=L.zero),None)
      assert v==5*z and hc[0][0]!=L.zero and hc[1][0]!=L.zero and all(a*v+b==L.zero for a,b in hc)
      print('tenth head and consistent',v,True)
      W=A.P(z)-A.m(z)*v

      c0,c1,c2=map(A.coe2,A.LateSQ)
      aug0=[[rr,-a,-b]for rr,a,b in zip(c0,c1,c2)]
      aug0.append([v*v-v*A.R0(z),-(v*A.R1(z)-3*z*W/2),-(v*A.R2(z)+(z-2)*W)])
      assert all(row[2]==L.zero for row in aug0)
      pm=aug0[0][0]*aug0[2][1]-aug0[0][1]*aug0[2][0]
      assert pm!=L.zero
      print('original homogeneous old/tenth square projective rank 2',pm,flush=True)
      c2=A.coe2(A.rem(A.hbar*A.Num[0],A.T))
      ht,ct=raw_rows(A,[])[0]
      M=[[c1[i],c2[i]]for i in range(2)]+[[v*A.R1(z)-3*z*W/2,(z-2)*(ht(z)*v+ct(z))]]
      R=c0+[v*v-v*A.R0(z)]
      for I in combinations(range(3),2):
         y=S['solve']([M[i]for i in I],[R[i]for i in I],L.one)
         ok=False if y is None else all(S['dot'](row,y)==r0 for row,r0 in zip(M,R))
         print('tenth revised eta rows / solve',I,M,R,y,ok,flush=True)
         if I!=(0,2):continue
         assert ok and y==[11*z-5,-22*z-15]
         k,eta=y
         ex0=[(z,v,W)]
         rows=lower(A,ex0)
         h,d,c=rows[0]; hh,e,cc=rows[1]
         i0=h*e-hh*d; j0=-c*e+cc*d; t0=-h*cc+hh*c
         rawh,rawt,rawc=raw_rows(A,ex0)[0]
         U0=j0*j0-j0*i0*A.R0-i0*k*(j0*A.R1-3*u*(A.P*i0-A.m*j0)/2)-(u-2)*i0*eta*(rawh*j0+rawt*t0+rawc*i0)
         cut0=(u-1)*A.Q*A.T*(u-z)
         U=A.quo(U0,cut0)
         print('revised eta U11 degree / monic',U.degree(),U.monic() if U!=0 else U,flush=True)
         print('U11 head determinant gcd and values',S['pgcd'](i0,U),[U(L(j))for j in (0,1,2)],flush=True)

         assert i0.degree()==2 and j0.degree()==5 and U.degree()==4 and S['pgcd'](i0,U).degree()==0
         Pfix=A.P.monic()
         Tth=A.t*u
         PHI=132*Tth**7/7-330*Tth**6/6+300*Tth**5/5-120*Tth**4/4+20*Tth**3/3-Tth**2/2
         theta=(u-L.one/A.t)*PHI
         B0,B1,gcd0=theta.gcdex(Pfix)
         assert gcd0==A.R.one and (B0*theta)%Pfix==A.R.one
         pL=((u-2)*j0*B0)%Pfix
         rM=[[(pL*u**j%Pfix).get((i,),L.zero)for j in range(3)]for i in range(1,5)]
         minors=[S['det']([rM[i]for i in J],L.one)for J in combinations(range(4),3)]
         assert all(m==L.zero for m in minors)
         print('compensated genuine zero-affine rank minors (not an exclusion)',minors,flush=True)
         q=S['Poly'].from_dict(U.monic().to_dict(),(S['symbols']('Y11'),),domain=L)
         E=S['Ext'](q);s=E.generator
         AA=S['Chart'](E,E(t),E(r));AA.k=E(k)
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
         G=AA.old_data_scalar(feat,physical=True)
         G.extend(list(map(list,zip(*[AA.coe2(f)for f in dl(feat)]))))
         t0,c0=raw_rows(AA,[])[0]
         t1,t01,c1=raw_rows(AA,ex10)[0]
         F10=(X10-2)*(t0(X10)*V10+c0(X10))
         F11=(s-2)*(t1(s)*V11+t01(s)*Tap11+c1(s))
         G.extend((feat(*ex[0],physicalF=F10),feat(*ex[1],physicalF=F11)))
         norm=S['norm_ext']
         gd=norm(S['det'](G,E.one))
         print('actual eleventh and actual grade-7 determinant multiplication norms',norm(I11),gd,flush=True)
         assert norm(I11)==20-L.generator!=L.zero
         assert gd==-9*L.generator-18!=L.zero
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
             rhs=AA.old_data_scalar(baseT,physical=True)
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
             assert nn0==[21*L.generator+21,12*L.generator+12,-19*L.generator-19][jj]!=L.zero
             print('Hermite no-newest-tap actual twelfth multiplication norm',jj,nn0,flush=True)
         cut=(x-1)*AA.Q*AA.T*(x-X10)*(x-s)
         for j1,j2 in combinations(range(2,5),2):
             J=AA.quo(S['det']([Hrows[i]for i in (0,1,j1,j2)],AA.R.one),cut)
             assert J==0
         print('all three ordinary twelfth determinant residues vanish; no leading pivot claimed')
         break
