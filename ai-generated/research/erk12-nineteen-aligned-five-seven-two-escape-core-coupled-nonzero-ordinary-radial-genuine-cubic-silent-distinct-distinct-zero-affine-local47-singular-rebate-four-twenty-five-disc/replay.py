
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
base=Path(__file__).resolve().parent.parent
sym=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
degree=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree'/'replay.py'
assert sha256((sym.parent/'SHA256SUMS').read_bytes()).hexdigest()=='119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2'
assert sha256(sym.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
assert sha256((degree.parent/'SHA256SUMS').read_bytes()).hexdigest()=='9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b'
assert sha256(degree.read_bytes()).hexdigest()=='8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
u={'__file__':str(degree)}
with redirect_stdout(StringIO()):
 exec(compile(degree.read_text().split('\nraw=A.init_rows([])',1)[0],str(degree),'exec'),u)
AA=u['A'];xx=AA.x
def blend(z):return 3*(z[0]+z[1])/2+z[2]
assert [blend(z)for z in (AA.AA,AA.BB,AA.EE,AA.FF,AA.ell)]==[
    AA.K0,AA.K1,-5*(xx-2)**2*AA.f(xx)/4,5*(xx-2)**2/4,AA.K.one]
assert (xx-2)*AA.D==12*AA.m+14-3*xx*xx-3*xx
print('exact generic blended row gives both rebate moment equations')

src=sym.read_text().split('\nfrom pathlib import Path',1)[0]
sp=src.split('\n    Rrows=s.init_rows([])',1)
code=sp[0]+'\n    return\n'+sp[1][sp[1].index('\n def quo('):]

a=code.index('    assert pgcd(Q,x*(x-1)*(x-2)).degree()==0')
be=code.index('    ht=f0(1);hi=f0(2)',a)
code=code[:a]+'''    assert pgcd(Q,x*(x-2)).degree()==0
    assert pgcd(T,x*(x-2)).degree()==0
    self.Q,self.T,self.D,self.N,self.P,self.m=Q,T,D,N,P,m
    S=(x-1)*Q
    assert N-D*s.f(x)==S*a*(x-r)
    assert P-m*s.f(x)-s.wh(x)==(x-2)*S*a*(x-r)/12
    zz=zeta*(x-2)+gam/4
    hh=s.rem(zz*s.inv2(x,T),T)
    self.hbar,self.Snorm,self.W0,self.zz=hh,S,(x-2)*a*(x-r)/12,zz
''' +code[be:]
code=code.replace("Gs=s.scalar_quad_interpolant(f0(0),f0(0),(x-2)*s.wh(x)*s.inv2(s.f(x),Q))",
                  "Gs=s.scalar_quad_interpolant(f0(0),f0(0),(x-2)*s.wh(x),s.f(x))")
code=code.replace("PL=s.scalar_quad_interpolant(P0,P1,PR)",
                  "PL=s.scalar_quad_interpolant(P0,P1,Vraw(x,s.f(x),s.wh(x)),s.f(x))")
code=code.replace("L=s.rem((AA+BB*VT)*s.inv2(K0+K1*VT,T),T)",
         "L=s.rem((hh*s.quo(AA+BB*s.f(x),S)+BB)*s.inv2(hh*s.quo(K0+K1*s.f(x),S)+K1,T),T)")
code=code.replace("self.R1=s.scalar_quad_interpolant(f0(0),f0(0),3*x*s.wh(x)*s.inv2(s.f(x),Q)/2)",
                  "self.R1=s.scalar_quad_interpolant(f0(0),f0(0),3*x*s.wh(x)/2,s.f(x))")
code=code.replace("self.R2=s.scalar_quad_interpolant(f0(0),f0(0),-(x-2)*s.wh(x)*s.inv2(s.f(x),Q))",
                  "self.R2=s.scalar_quad_interpolant(f0(0),f0(0),-(x-2)*s.wh(x),s.f(x))")
a=code.index('    b=s.rem(VT*VT')
b0=code.index(' def quo(self,p,q):',a)
code=code[:a]+'''    ff=s.f(x);wx=s.wh(x)
    b=s.rem(hh*hh*s.quo(ff*ff-ff*s.R0,S)+hh*(2*ff-s.R0)+S,T)
    ka=s.rem(hh*hh*(s.quo(ff*s.R1-3*x*wx/2,S)-3*x*s.W0/2)+hh*(s.R1+3*x*m/2),T)
    ub=s.rem(hh*hh*(s.quo(ff*s.R2+(x-2)*wx,S)+(x-2)*s.W0)+hh*(s.R2-(x-2)*m),T)
    self.LateSQ=(b,ka,ub)
    return
''' +code[b0:]
code=code.replace(" def scalar_quad_interpolant(self,y,z,F):"," def scalar_quad_interpolant(self,y,z,F,den=1):")
code=code.replace("return l+M*self.rem((F-l)*self.inv2(M,Q),Q)",
    "return l+M*self.rem(self.quo(F-den*l,x-1)*self.inv2((x-2)*den,Q),Q)")
code=code.replace("    if isinstance(hp,list):",
    "    if isinstance(hp,list):\n        hp=[self.quo(q-a,x-1) for q,a in zip(hp,out[0])]")
code=code.replace("out.extend(self.coe2(self.rem(hp,self.Q)))",
                  "out.extend(self.coe2(self.rem(self.quo(hp-out[0],x-1),self.Q)))")

a=code.index('    s=self;x=self.x\n    out=[]',code.index(' def init_rows'))
b0=code.index(' def head_minor',a)
code=code[:a]+'''    assert not E
    s=self;x=s.x
    hh,S=s.hbar,s.Snorm
    qw=s.inv2(5*(x-2)/4,s.T)
    Wv=s.W(x,s.K.one)-s.W(x,s.K.zero)
    out=[]
    for i in range(3):
        bas=s.EE[i]+s.FF[i]*s.f(x)
        first=s.quo(bas,S)
        n0=s.FF[i]+first*hh
        if i==2:n0+=hh*s.W0-s.m-Wv
        c=s.coe2(s.rem(qw*n0,s.T))
        ell=s.ell[i]
        out.append([s.BB[i]-ell*s.K1+ell*(x-2)**2*s.D/12,*map(s.R,c),
                    s.AA[i]-ell*s.K0-ell*(x-2)**2*s.N/12])
    out.append([(x-2)*s.D,s.R(12),s.R(0),-(x-2)*s.N])
    return out
''' +code[b0:]
S={}
exec(compile(code,str(sym),'exec'),S)
K=S['GF'](47)
from flint import fmpz_mod_poly_ctx
Pmod=fmpz_mod_poly_ctx(47)
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from math import gcd
from collections import defaultdict
old=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales'/'replay.py'
assert sha256((old.parent/'SHA256SUMS').read_bytes()).hexdigest()=='7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9'
assert sha256(old.read_bytes()).hexdigest()=='60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3'
g={'__file__':str(old)}
with redirect_stdout(StringIO()):
 exec(compile(old.read_text().split('guard.update(D_at_late=',1)[0],str(old),'exec'),g)

for t,r in ((4,25),):
 try:
    A=S['Chart'](K,K(t),K(r))
    print('reciprocal normalized old data',t,r,'Q,T',A.Q,A.T,'h',A.hbar,'common D/Z pole',S['pgcd'](S['pgcd'](A.D,A.zz),A.T),flush=True)
 except (AssertionError,ZeroDivisionError)as e:
    ee=e.__traceback__
    while ee:
       ln=ee.tb_lineno
       if ee.tb_frame.f_code.co_filename==str(sym):print(t,r,'guard failure',ln,code.splitlines()[ln-1],str(e),flush=True)
       ee=ee.tb_next
    continue
 def ev(poly):
    return sum(int(c)*pow(t,i,47)*pow(r,j,47)for (i,j),c in poly.to_dict().items())%47
 def ar(q):
    d=ev(q.d);assert d!=0
    return ev(q.n)*pow(d,-1,47)%47
 F0=g['Fcurve']
 assert ev(F0)==ev(F0.derivative(0))==ev(F0.derivative(1))==0
 lead=sum(int(c)*pow(t,i,47)for (i,j),c in F0.to_dict().items()if j==36)%47
 assert lead!=0
 print('integral singular F residue with unit r leader',t,r,lead)
 H=Pmod([ar(q)for q in g['B10'].a])
 assert H==8*Pmod([20,14,1])
 print(t,r,'B10',H,H.factor(),flush=True)
 for h,e in H.factor()[1]:
    if h.degree()==1: L=K;y=L(-int(h[0]))
    else:
       Q=S['Poly'].from_dict({(i,):int(c)for i,c in enumerate(h.coeffs())},(S['symbols']('Y'),),domain=K)
       L=S['Ext'](Q);y=L.generator
    def val(z):
       a=L.zero
       for w in reversed(z.a):a=a*y+L(ar(w))
       return a
    C=S['Chart'](L,L(t),L(r));v0=val(g['Dg']);v1=val(g['Cp'])
    assert h.degree()==2 and all(h(i)!=0 for i in range(47))
    assert v0!=L.zero and v1!=L.zero
    w0=val(g['Hg']);w1=val(g['Hp'])
    print('head pivots',h,v0,w0,v1,w1,flush=True)
    V=w0/v0 if v0!=L.zero else (w1/v1 if v1!=L.zero else None)
    assert V is not None
    if v0*V!=w0 or v1*V!=w1:
       print('inconsistent head pivots',h,flush=True);continue
    u=(y-2)*(C.N(y)-C.D(y)*V)/12
    errs=[sum(f(y)*d for f,d in zip(row[:-1],(V,u,y*u)))+row[-1](y) for row in C.init_rows([])]
    assert all(e==L.zero for e in errs)
    print('true head and weighted moments, actual four lower residuals',V,u,y*u,errs,flush=True)

    g0,g1,g2=C.LateSQ
    c0,c1,c2=C.coe2(g0),C.coe2(g1),C.coe2(g2)
    W=C.P(y)-C.m(y)*V
    row=[[c1[i],c2[i]]for i in range(2)]+[[V*C.R1(y)-3*y*W/2,V*C.R2(y)+(y-2)*W]]
    rhs=c0+[V*V-V*C.R0(y)]
    for I in combinations(range(3),2):
       d=S['det']([row[i]for i in I],L.one)
       if d==L.zero:continue
       ret=S['solve']([row[i]for i in I],[rhs[i]for i in I],L.one)
       square_ok=all(S['dot'](row[i],ret)==rhs[i]for i in range(3))
       assert I==(0,1) and d!=L.zero and ret==[L(17),L(22)] and square_ok
       print('actual augmented reciprocal late squares',t,r,h,I,d,ret,square_ok,flush=True)
       if square_ok:
          print('late clock residue h values',[(a,C.hbar(L(a)))for a in range(47)if C.T(L(a))==L.zero],flush=True)
          for a in range(47):
             X=L(a)
             if C.T(X)!=L.zero or C.hbar(X)!=L.zero:continue
             k,u0=ret
             print('pole old square W coefficient and two V roots',-3*X*k/2+(X-2)*u0,
                   [L.one,-(-3*k/2-u0)*C.m(L.one)]if a==1 else 'nonliteral',flush=True)

       if square_ok:
          k0,u0=ret
          x=C.x
          eta0=5*(y-2)*(V-C.f(y))/4
          chi0=u
          S6=C.init_rows([])
          base=[]
          for j,row0 in enumerate(S6[:3]):
             h0,h1=row0[1].get((0,),L.zero),row0[2].get((0,),L.zero)
             mm=h0+x*h1
             original=C.EE[j](y)+C.FF[j](y)*V+(W-C.W(y,V)if j==2 else L.zero)
             qd=original-h0*eta0-h1*(y*eta0+chi0)
             hq=C.quo(row0[0]-mm*(x-2)*C.D/12,x-2)
             cq=C.quo(row0[-1]+mm*(x-2)*C.N/12,x-2)
             base.append([hq,C.R(qd),cq])
          Rval=C.R0+k0*C.R1+u0*C.R2
          qval=-3*x*k0/2+(x-2)*u0
          zeros=(x-1)*C.Q*C.T*(x-y)
          print('extra-tap constants for true reduced stage11',t,r,[row[1]for row in base],flush=True)
          for ii,jj in combinations(range(3),2):
             r1,r2=base[ii],base[jj]
             den=r1[0]*r2[1]-r2[0]*r1[1]
             num=-r1[2]*r2[1]+r2[2]*r1[1]
             eq=num*num-num*den*Rval-qval*den*(C.P*den-C.m*num)
             qqq=C.quo(eq,zeros)
             print('genuine (compensated) eleventh rows',ii,jj,'H,D,U degrees',num.degree(),den.degree(),qqq.degree(),
                   'old-repeat D gcd degree',S['pgcd'](den,zeros).degree(),
                   'D vs H gcd degree',S['pgcd'](num,den).degree(),
                   'U',qqq.monic() if qqq!=0 else qqq,flush=True)

       if square_ok and (t,r)==(4,25):
          k0,u0=ret
          # Reconstruct the compensated eleventh polynomial in the tenth residue field.
          x=C.x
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
          def lower(A,extras):
             rows=[]
             for i,row in enumerate(A.init_rows([])[:3]):
                Ts=[A.R(A.EE[i](z)+A.FF[i](z)*v+(w-A.W(z,v)if i==2 else A.K.zero))
                    for z,v,w in extras]
                rows.append(eliminate(A,[*row[:-1],*Ts,row[-1]],extras))
             return rows
          extra=[(y,V,W)]
          A0=lower(C,extra)
          chosen=A0[:2]
          D11=S['det']([v[:-1]for v in chosen],C.R.one)
          H11=S['det']([[-r0[-1],*r0[1:-1]]for r0 in chosen],C.R.one)
          R0=C.R0+k0*C.R1+u0*C.R2
          q0=-3*x*k0/2+(x-2)*u0
          s00=(x-1)*C.Q*C.T*(x-y)
          U0=C.quo(H11**2-H11*D11*R0-q0*D11*(C.P*D11-C.m*H11),s00)
          assert U0.degree()==4 and S['pgcd'](D11,H11).degree()==0 and S['pgcd'](D11,s00).degree()==0 and S['pgcd'](D11,U0).degree()==0
          poly=S['Poly'].from_dict(U0.monic().to_dict(),(S['symbols']('Y11'),),domain=L)
          E=S['Ext'](poly);v11=E.generator
          A=S['Chart'](E,E(t),E(r));A.k=E(k0)
          y=E(y);V=E(V);W=E(W)
          ex10=[(y,V,W)]
          rr=lower(A,ex10)
          vd=S['det']([[w(v11)for w in ar[:-1]]for ar in rr[:2]],E.one)
          norm=lambda z:S['norm_ext'](z)
          assert norm(vd)!=L.zero
          head,tap=S['solve']([[w(v11)for w in ar[:-1]]for ar in rr[:2]],[-ar[-1](v11)for ar in rr[:2]],E.one)
          tau=(v11-2)*tap
          W11=A.P(v11)-A.m(v11)*head
          ex=ex10+[(v11,head,W11)]
          C10=(y-2)*(A.N(y)-A.D(y)*V)/12
          C11=(v11-2)*(A.N(v11)-A.D(v11)*head)/12
          dd=A.db(y,V)
          moment0=C11-dd*tau;moment1=v11*C11-(y*dd+C10)*tau
          x=A.x
          zt=A.t*x
          Phi=132*zt**7/7-330*zt**6/6+300*zt**5/5-120*zt**4/4+20*zt**3/3-zt**2/2
          def feature(X,V,W):
             phi=132*(X*A.t)**7/7-330*(X*A.t)**6/6+300*(X*A.t)**5/5-120*(X*A.t)**4/4+20*(X*A.t)**3/3-(X*A.t)**2/2
             return [X**j*V for j in range(5)]+[X**j*W for j in range(3)]+[phi]
          def dl(fun,vanish=False):
             h0=fun(x,A.f(x),A.wh(x))
             a=fun(x,E.one,E.zero);b=fun(x,E.zero,E.one);c=fun(x,E.zero,E.zero)
             isvec=isinstance(h0,list)
             if not isvec: h0,a,b,c=[h0],[a],[b],[c]
             out=[]
             inv=A.inv2(5*(x-2)/4,A.T)
             for gg,u,v,w in zip(h0,a,b,c):
                 rc=A.rem(gg,A.Snorm)
                 if vanish:assert rc==0
                 out.append(A.rem(inv*(A.hbar*A.quo(gg-rc,A.Snorm)+u-w+(v-w)*(A.W0*A.hbar-A.m)),A.T))
             return out if isvec else out[0]
          G=A.old_data_scalar(feature,physical=True)
          G.extend(list(map(list,zip(*[A.coe2(e)for e in dl(feature)]))))
          G.extend(feature(*g)for g in ex)
          gd=S['det'](G,E.one)
          print('normalized (4,25) eleventh determinant norm and grade-seven determinant norm',norm(vd),norm(gd),flush=True)
          assert norm(gd)!=L.zero
          rr=lower(A,ex)
          for i,Tk in enumerate((lambda x,v,w:x**6,lambda x,v,w:x**3*v,lambda x,v,w:x*w)):
             f0=A.fit0(Tk)
             ig=lambda x,v:S['dot'](f0,A.gg(x,v))
             st=lambda u:u**7/7 if i==0 else u*0
             Dt=lambda x,v,w:Tk(x,v,w)-S['dot'](f0,A.bb(x,v))
             da=A.coe2(dl(Dt,True))
             db=[Dt(*a)for a in ex]
             row=lambda x,v,w:ig(x,v)-st(x)
             rhs=A.old_data_scalar(row,physical=True)
             rhs.extend(A.coe2(dl(row)))
             rhs.extend((row(*ex[0])+da[0]*C10+da[1]*y*C10,
                         row(*ex[1])+da[0]*moment0+da[1]*moment1+db[0]*tau))
             cf=S['solve'](G,rhs,E.one)
             assert cf is not None
             pp=A.R.from_dict({(i,):a for i,a in enumerate(cf[:5])})
             qq=A.R.from_dict({(i,):a for i,a in enumerate(cf[5:8])})
             kk=cf[8]
             rr.append(eliminate(A,[ig(x,E.one)-ig(x,E.zero)-pp+A.m*qq,*map(A.R,da+db),
                                     ig(x,E.zero)-st(x)-A.P*qq-kk*Phi],ex))
          zero12=(x-1)*A.Q*A.T*(x-y)*(x-v11)
          R0=A.R0+E(k0)*A.R1+E(u0)*A.R2
          q0=-3*x*E(k0)/2+(x-2)*E(u0)
          for ids in [(0,1,3,4)]:
             J=A.quo(S['det']([rr[i]for i in ids],A.R.one),zero12)
             print('actual twelfth augmented subset',ids,'degree',J.degree(),
                    'leader norm',norm(J[(J.degree(),)])if J!=0 else 0,flush=True)
             assert J.degree()==2 and norm(J[(2,)])!=L.zero
             J=J.monic()
             for j in (3,4,5):
                a0=[rr[i]for i in (0,1,j)]
                U1=S['det']([v[:-1]for v in a0],A.R.one)
                H1=S['det']([[-r0[-1],*r0[1:-1]]for r0 in a0],A.R.one)
                q1=A.quo(H1**2-H1*U1*R0-q0*U1*(A.P*U1-A.m*H1),zero12)
                c,d=A.coe2(q1%J)
                vv=c*c-c*d*J.get((1,),E.zero)+d*d*J[0,]
                assert norm(vv)!=L.zero
                print('actual square norm',j,norm(vv),flush=True)
          # Old-repeat check using the same rank-supplying row subsystems.
          for z0 in (E.one,y,v11):
             wf=[S['det']([[c(z0)for c in rr[j][:-1]]for j in J],E.one)for J in [(0,1,3),(0,1,4),(0,1,5)]]
             assert norm(wf[0])!=L.zero
             print('old site determinant norms',z0,[norm(v)for v in wf],flush=True)
          for pol in (A.Q,A.T):
             for j in (3,4,5):
                 q=S['det']([rr[i][:-1]for i in (0,1,j)],A.R.one)
                 # A unit in E[X]/pol is proved by its quadratic norm and then the quartic norm.
                 v,w=A.coe2(q%pol)
                 nv=v*v-v*w*pol.get((1,),E.zero)+w*w*pol[0,]
                 assert norm(nv)!=L.zero
                 print('old quadratic determinant norm',j,norm(nv),flush=True)
       break
    else:print('reciprocal augmented late square has no unit pivot', t,r,h,flush=True)
