"""Exact four-ordinary-label end-seven checks (all-dirty weighted SDIRK10)."""
from sympy import *
from sympy.polys.rings import ring
from sympy import ZZ as integers

assert __debug__

def number_field(p):
    assert p.is_irreducible
    if p.degree()==1:
        return QQ
    # Each factor gets its own root label: the symbolic field cache keys on it.
    F=QQ.algebraic_field(AlgebraicNumber((p,Dummy("rho"))))
    m=F.mod.to_list()
    assert tuple(c/m[0] for c in m)==tuple(QQ.convert(c) for c in p.monic().all_coeffs())
    return F

def ordinary_sixth_all_old_ordinary():
    A,u,x=symbols('A u x')
    K=QQ.frac_field(u)
    def PolyA(f):return Poly(f,A,domain=K)
    def LP(f):return sum(c*A**j/((j+1)*(j+2)) for (j,),c in Poly(f,x).terms())
    for mode,y,z in [('STAR',1+u,3-u),('AP',1+u,1+2*u)]:
      k=1+2*u-u*u;H=-2+u+4*u*u-u**3
      U=cancel(2*x-1-x*x/2+((3*u-2)*(x-1)*(x-y)/H if mode=='AP' else 0))
      r=(S.One,y,z);T=(x-1)*(x-y)*(x-z)
      h=1+(x-1)/k
      d1=2*(x+h)/3
      B=cancel(h-1-Poly(U,x).nth(1)-Poly(U,x).nth(2)*d1)
      m=cancel(integrate(U,x)-U)
      eta=cancel(Poly(U,x).nth(2)*(S.One/3-B.diff(x)))
      C=PolyA(LP(x*U)-(A-2)*LP(U))
      def red(f):return PolyA(f).rem(C)
      p=-(x-A)*U
      mup=cancel(integrate(p,x)-p)
      La=0
      for i,t in enumerate(r):
        s,j=[b for k,b in enumerate(r) if k!=i]
        La+=cancel(-mup.subs(x,t)/U.subs(x,t)/((t-s)*(t-j)))*(x-s)*(x-j)
      La=cancel(La)
      L4=cancel((mup+U*La)/T)
      assert Poly(L4,x).degree()==1
      v=A-2
      u0,w0=map(red,(LP(U),LP(T)))
      L,Lt,LaA,BA,mA,TA,Ut,Tt=[red(a) for a in (L4.subs(x,v),La.subs(x,v),La.subs(x,A),B.subs(x,A),m.subs(x,A),T.subs(x,A),U.subs(x,v),T.subs(x,v))]
      mul=lambda *L: reduce_poly(L)
      def reduce_poly(F):
       a=PolyA(1)
       for f in F:a=(a*f).rem(C)
       return a
      Q1=mul(L,w0,w0,mA,eta,TA)-mul(u0,w0,Lt,mA,eta,TA)+mul(u0,BA,mul(PolyA(A**2),u0,BA)+mul(mA,LaA),mul(Ut,w0)-mul(u0,Tt))
      res=C.resultant(Q1)
      
      tau=2*u*(3*u-2)/H if mode=="AP" else 0
      L3=Matrix([[1,0,0],[u,1,0],[z-1-tau,tau,1]])
      eold=L3*Matrix([b**3 for b in r])-Matrix([b**4/4 for b in r])
      Pe=0
      for i,b in enumerate(r):
       s,j=[a for k,a in enumerate(r) if k!=i]
       Pe+=cancel(eold[i]/(U.subs(x,b)*(b-s)*(b-j)))*(x-s)*(x-j)
      v3=Poly(expand(x**3-T),x)
      Ce=cancel(v3.nth(1)+v3.nth(2)*d1-Pe)
      e0=T-integrate(T,x)
      E0,Ee,PP=map(red,(e0.subs(x,A),Ce.subs(x,A),A**2*LP(U)))
      Q2=mul(eta,mul(LaA,E0)-mul(PP,Ee))-mul(BA,mul(PP,BA)+mul(mA,LaA))
      R2=C.resultant(Q2)
      PW=lambda f:Poly(fraction(cancel(f))[0],u,domain=QQ)
      g=PW(res).gcd(PW(R2))
      paid=[]
      guard=u*k*(y-z)*(z-1)*(H*(u-1)*(u-2)*(4*u**3-12*u**2+3*u+2) if mode=='AP' else 1)
      while (d:=g.gcd(PW(guard))).degree():g=g.exquo(d);paid.append(factor(d.as_expr()))
      assert (C.degree(),Q1.degree(),Q2.degree(),PW(res).degree(),PW(R2).degree()) == ((3,2,2,12,6) if mode=="STAR" else (3,2,2,72,39))
      receipts=[]


      from sympy.polys.rings import ring
      for F,mult in factor_list(g.as_expr(),u)[1]:
        O=Poly(F,u,domain=QQ).monic()
        D=number_field(O)
        w0=-O.nth(0) if O.degree()==1 else D.unit
        R,a=ring(A,D)
        def co(c):
          p,s=map(PW,fraction(cancel(c)))
          assert O.gcd(s).degree()==0
          q=(p*s.invert(O)).rem(O)
          if O.degree()==1:return D.convert(q.nth(0))
          z=D.zero
          for v in q.all_coeffs():z=z*w0+D(v)
          return z
        def special(P):
          return R.from_dict({(i,):co(v) for (i,),v in P.terms()})
        G=special(C).gcd(special(Q1)).gcd(special(Q2))
        forbidden=[A,A-1,A-y,A-z,A-3,A-2-y,A-2-z,LP(U),LP(T),B.subs(x,A),m.subs(x,A)]
        rest=G
        for pole in forbidden:
          f=special(PolyA(pole))
          while (d:=rest.gcd(f)).degree()>0:rest=rest.exquo(d)
        assert G.degree()==1 and rest.degree()==0
        receipts.append(O.degree())
      assert receipts==([3,3] if mode=="STAR" else [1,2,3,5,6])
      print("Ordinary sixth, three old ordinary, restored factors",mode,receipts)


def ordinary_sixth_old_triple_repeated_fourth():
    A,x,v=symbols("A x v")
    P=lambda f:Poly(f,A,domain=QQ)
    num=lambda f:P(fraction(cancel(f))[0])
    LP=lambda f:sum(c*A**j/((j+1)*(j+2)) for (j,),c in Poly(f,x).terms())
    for lab,y,z,s in [('STAR',A,4-A,4-A),('AP2',A,2*A-1,2*A-1),('AP3',(A+1)/2,A,(A+1)/2)]:
     u=y-1;k=1+2*u-u*u;H=-2+u+4*u*u-u**3
     U=Poly(cancel(2*x-1-x*x/2+((3*u-2)*(x-1)*(x-y)/H if lab!='STAR' else 0)),x)
     D1=2*(x+1+(x-1)/k)/3
     B=cancel((x-1)/k-U.nth(1)-U.nth(2)*D1)
     C=num(B.subs(x,A)).monic()
     guard=num(A*(A-1)*(A-s)*(s-1)*k*(H if lab!='STAR' else 1))
     def strip(f,h):
      while (a:=f.gcd(h)).degree(): f=f.exquo(a)
      return f
     C=strip(C,guard).monic()
     assert C.degree()==(6 if lab=='AP2' else 3)
     for F,_ in factor_list(C.as_expr(),A)[1]:
      O=P(F).monic()
      K=number_field(O)
      au=K.unit if O.degree()>1 else -O.nth(0)
      R,rv=ring(v,K)
      def red(f):
       p,d=map(P,fraction(cancel(f)))
       assert O.gcd(d).degree()==0
       return (p*d.invert(O)).rem(O).as_expr()
      def rp(f,w=x):
       return sum(red(a)*w**j for (j,),a in Poly(f,w).terms())
      ev=lambda f,a:red(f.subs(x,a))
      mu=lambda f:rp(integrate(f,x)-f)
      def conv(f):
       q=Poly(red(f),A,domain=QQ)
       if O.degree()==1:return K.convert(q.nth(0))
       r=K.zero
       for a in q.all_coeffs():r=r*au+K(a)
       return r
      def vp(f):return R.from_dict({i:conv(a) for i,a in Poly(f,v).terms()})
      U0=rp(U.as_expr())
      P2=(x-1)*(x-s);T3=(x-A)*P2
      m=mu(U0);eta=red(U.nth(2)*(S.One/3-B.diff(x)))
      l=lambda f:red(LP(x*f)-(A-2)*LP(f))
      ls=[l(U0), l(P2)]
      assert ls[1]
      th=red(-ls[0]/ls[1]); VV=rp(U0+th*P2)
      t0=red(2*u*(3*u-2)/H) if lab!='STAR' else 0
      L=Matrix([[1,0,0],[u,1,0],[z-1-t0,t0,1]])
      old=(S.One,y,z); g0=[ev(U0,b) for b in old]
      o=L*Matrix([j**3 for j in old])-Matrix([j**4/4 for j in old])
      f=L*Matrix([j*g for j,g in zip(old,g0)])
      def fit(fs):
       P=0
       for i,a in enumerate(old):
        b,c=[j for k,j in enumerate(old) if k!=i]
        P+=red(fs[i]/((a-b)*(a-c)))*(x-b)*(x-c)
       return rp(P)
      Pe=fit([red(j/g) for j,g in zip(o,g0)])
      Pf=fit([red(j/g) for j,g in zip(f,g0)])
      S0=Poly(expand(x**3-T3),x)
      S1=Poly(expand(x*U0-U.nth(2)*T3),x)
      Ce=rp(S0.nth(1)+D1*S0.nth(2)-Pe);Cf=rp(S1.nth(1)+D1*S1.nth(2)+x-Pf)
      E0=rp(-mu(T3)+VV*Ce)
      E1=rp(mu(S1.as_expr())+VV*Cf+A*P2*(B*th-eta*(x-A)))
      diff=rp(VV*(VV-U0))
      pf=rp(-(x-A)*VV);mup=mu(pf);La=fit([red(-ev(mup,b)/g) for b,g in zip(old,g0)])
      E2=rp(ev(U0,A)*(mup+VV*La))
      RR=[(E0,rp(-ev(Ce,A)*diff)),(E1,rp(-ev(Cf,A)*diff)),(E2,rp(ev(mup,A)*diff))]
      RR=[(vp(a.subs(x,v)),vp(b.subs(x,v))) for a,b in RR]
      a,b,c=RR
      det=lambda a,b:a[0]*b[1]-a[1]*b[0]
      G=det(a,b).gcd(det(a,c)).gcd(det(b,c))
      to= (x-1)*(x-s)*(x-v)
      ZT=vp(to.subs(x,A))
      J0=vp(integrate((x-A)*to,x).subs(x,A))
      muTo=vp((integrate(to,x)-to).subs(x,A))
      pfA=vp(ev(mup,A))
      tv=A-2
      alpha=vp(ev(U0,A)); VA=vp(ev(VV,A));muVA=vp(ev(mu(VV),A));vt=vp(ev(VV,tv))
      sht=vp(to.subs(x,tv))
      def cap(c):
       d0=alpha+c-VA
       return ZT*J0*(-2*d0*muVA-pfA*(vt-d0)) + (alpha-VA)*(c-VA)*J0*(-2*muTo-J0)-ZT*pfA*pfA*sht
      # Match RR's affine order: (coefficient of c, constant).
      E=(cap(R.one)-cap(R.zero),cap(R.zero))
      for row in (a,b,c):G=G.gcd(det(E,row))
      h=vp((v-A)*(v-1)*(v-s)*(v-A+2))*J0*vp(VV.subs(x,v))
      F0=G
      for guard in (h,):
       while (d:=G.gcd(guard)).degree()>0:G=G.exquo(d)
      assert F0.degree()==3 and G.degree()==0
      print("Ordinary sixth, old triple and triple fourth, restored degree",lab,O.degree())


def ordinary_sixth_old_triple_fresh_fourth():
    A,x=symbols('A x')
    P=lambda f:Poly(f,A,domain=QQ)
    PN=lambda f:P(fraction(cancel(f))[0])
    LP=lambda f:cancel(sum(c*A**j/((j+1)*(j+2)) for (j,),c in Poly(f,x).terms()))
    for lab,y,z,s in [('STAR',A,4-A,4-A),('AP2',A,2*A-1,2*A-1),('AP3',(A+1)/2,A,(A+1)/2)]:
     u=y-1;k=1+2*u-u*u;H=-2+u+4*u*u-u**3
     U=Poly(cancel(2*x-1-x*x/2+((3*u-2)*(x-1)*(x-y)/H if lab!='STAR' else 0)),x)
     V=(x-1)*(x-s)
     ell=lambda f:LP((x-A+2)*f)
     gam=ell(V);gam0=ell(U.as_expr())
     h=1+(x-1)/k;D1=2*(x+h)/3
     B=cancel(h-1-U.nth(1)-U.nth(2)*D1); m=cancel(integrate(U.as_expr(),x)-U.as_expr())
     eta=cancel(U.nth(2)*(S.One/3-B.diff(x)))
     assert PN(gam).gcd(PN(gam0)).degree()==0
     if lab!='STAR':
      expected=(S(1)/6,S.Zero) if lab=='AP2' else (S(1)/8,-S(1)/3)
      assert tuple(cancel(gam0.subs(A,solve(u-j,A)[0])) for j in (1,2))==expected
      for j in (1,2):
       Aa=solve(u-j,A)[0]
       UU=x/2 if j==1 else S.Half
       BB=(x-2)/2 if j==1 else x-1
       assert cancel(U.as_expr().subs(A,Aa)-UU)==0
       assert cancel(B.subs(A,Aa)-BB)==0
       if lab=='AP2' and j==2: assert Aa!=1
     th=cancel(-gam0/gam)
     lead=cancel(th*B.diff(x)-eta)
     con=cancel(th*B.subs(x,0)+eta*A)
     assert PN(lead).gcd(PN(con)).monic().as_expr()==(A-3 if lab=='AP2' else 1)
     v=cancel(-con/lead)

     def evalv(q,v):
      Q=Poly(q,x)
      out=S.Zero
      for q in Q.all_coeffs():out=cancel(v*out+q)
      return out
     tau=cancel(2*u*(3*u-2)/H) if lab!='STAR' else 0
     old=(S.One,y,z);g=[U.eval(t) for t in old]
     L=Matrix([[1,0,0],[u,1,0],[z-1-tau,tau,1]])
     e=L*Matrix([t**3 for t in old])-Matrix([t**4/4 for t in old])
     f=L*Matrix([t*l for t,l in zip(old,g)])
     def fit(fs):
      P0=0
      for i,t in enumerate(old):
       b,c=[t0 for j,t0 in enumerate(old) if j!=i]
       P0+=cancel(fs[i]/((t-b)*(t-c)))*(x-b)*(x-c)
      return cancel(P0)
     Pe=fit([cancel(t/l) for t,l in zip(e,g)])
     Pf=fit([cancel(t/l) for t,l in zip(f,g)])
     T=(x-A)*V
     Se=Poly(expand(x**3-T),x); Sf=Poly(expand(x*U.as_expr()-U.nth(2)*T),x)
     Ce=cancel(Se.nth(1)+Se.nth(2)*D1-Pe)
     Cf=cancel(Sf.nth(1)+Sf.nth(2)*D1+x-Pf)
     E0=T-integrate(T,x);F0=integrate(Sf.as_expr(),x)-Sf.as_expr()
     VV=cancel(U.as_expr()+th*V)
     ua=cancel(U.eval(A)); ba=cancel(B.subs(x,A))
     p=-(x-A)*VV; mup=cancel(integrate(p,x)-p)
     La=fit([cancel(-mup.subs(x,t)/l) for t,l in zip(old,g)])
     PP=cancel(mup.subs(x,A))
     E4=cancel(E0+VV*Ce); F4=cancel(F0+VV*Cf)
     Q0=evalv(cancel(mup+VV*La),v)
     E=cancel(th*evalv(E4,v)*PP+ua*(th*Ce.subs(x,A)+ba*(v-A))*Q0)
     F=cancel(th*evalv(F4,v)*PP+ua*(th*Cf.subs(x,A)+ba*(th*v+U.nth(2)*(v-A)))*Q0)
     G=PN(E).gcd(PN(F))
     t=A-2
     guards=[A,k,H if lab!='STAR' else 1,u*(z-y)*(z-1),eta,gam,lead,ua,th,PP,
             v-A,v-1,v-s,v-t,t-A,t-1,t-s,VV.subs(x,v),VV.subs(x,1)]
     assert (PN(E).degree(),PN(F).degree())=={'STAR':(28,31),'AP2':(69,75),'AP3':(56,59)}[lab]
     for f in guards:
      while (j:=G.gcd(PN(f))).degree():G=G.exquo(j)

     assert G.degree()=={'STAR':6,'AP2':29,'AP3':22}[lab]
     # q_R L action on pure T4 and the genuine f fixes h=g6; then use true Nf6.
     To=(x-1)*(x-s)*(x-v)
     J0=cancel(sum(a*A**(i+1)/(i+1) for (i,),a in Poly((x-A)*To,x).terms()))
     G=G.monic()
     assert G.gcd(PN(J0)).degree()==0
     if G.degree():
      def red(f):
       a,b=map(P,fraction(cancel(f)))
       assert not G.gcd(b).degree()
       return (a*b.invert(G)).rem(G).as_expr()
      h=red(red(evalv(VV,t))+red(PP)*red(evalv(To,t))/red(J0))
      cv=red(evalv(VV,v))
      dv=red(cv-red(evalv(U.as_expr(),v)))
      dd=red(-red(Q0)/(cv*dv))
      cut=red(red(evalv(mup,t))+h*(red(evalv(La,t))+dd*(h-red(evalv(U.as_expr(),t)))))
      assert G.gcd(P(cut)).degree()==0
      print('Ordinary sixth, old triple and ordinary fourth, retained degree',lab,G.degree())


def triple_sixth_old_triple():
    A,x=symbols("A x")
    P=lambda f:Poly(f,A,domain=QQ)
    N=lambda f:P(fraction(cancel(f))[0])
    ja=lambda f:cancel(sum(c*A**(i+1)/(i+1) for (i,),c in Poly(f,x).terms()))
    Field=QQ.frac_field(A)
    cv=lambda f:Field.from_sympy(f)
    pn=lambda f:P(f.numer.as_expr())
    for lab,y,z,s in [('STAR',A,4-A,4-A),('AP2',A,2*A-1,2*A-1),('AP3',(A+1)/2,A,(A+1)/2)]:
     a=y-1;k=1+2*a-a*a;H=-2+a+4*a*a-a**3
     U=Poly(cancel(2*x-1-x*x/2+((3*a-2)*(x-1)*(x-y)/H if lab!='STAR' else 0)),x)
     h=1+(x-1)/k;D1=2*(x+h)/3;U2=U.nth(2)
     B=cancel(h-1-U.nth(1)-U2*D1)
     eta=cancel(U2*(S.One/3-B.diff(x)));ek=cv(eta)
     T=(x-A)*(x-1)*(x-s)
     M=[cv(cancel(A**j*U.eval(A)/2-ja(x**j*U.as_expr()))) for j in range(3)]
     D=[cv(ja(x**j*T)) for j in range(2)]
     m0,m1,m2=M;d0,d1=D
     d=m0*m2-m1*m1;f0=d1*m0-d0*m1;f1=d0*m2-d1*m1
     le=ek*f0-cv(B.diff(x))*d;co=ek*f1-cv(B.subs(x,0))*d
     assert pn(m0).gcd(pn(m1)).gcd(pn(m2)).degree()==0
     old=(S.One,y,z)
     tau=cancel(2*a*(3*a-2)/H) if lab!="STAR" else 0
     L=Matrix([[1,0,0],[a,1,0],[z-1-tau,tau,1]])
     g=[U.eval(t) for t in old]
     e=L*Matrix([t**3 for t in old])-Matrix([t**4/4 for t in old])
     f=L*Matrix([t*l for t,l in zip(old,g)])
     def fit(fs):
      P0=0
      for i,t in enumerate(old):
       b,c=[t0 for j,t0 in enumerate(old) if i!=j]
       P0+=cancel(fs[i]/((t-b)*(t-c)))*(x-b)*(x-c)
      return cancel(P0)
     Pe=fit([cancel(t/l) for t,l in zip(e,g)])
     Pf=fit([cancel(t/l) for t,l in zip(f,g)])
     Se=Poly(expand(x**3-T),x); Sf=Poly(expand(x*U.as_expr()-U2*T),x)
     Ce=cancel(Se.nth(1)+Se.nth(2)*D1-Pe)
     Cf=cancel(Sf.nth(1)+Sf.nth(2)*D1+x-Pf)
     E0=T-integrate(T,x);F0=integrate(Sf.as_expr(),x)-Sf.as_expr()
     def ev(p,a):
      out=Field.zero
      for c in Poly(p,x).all_coeffs():out=a*out+cv(cancel(c))
      return out
     guard=cv(A*k*(y-z)*(y-1)*(z-1)*eta*(H if lab!='STAR' else 1))
     def strip(F,S):
      assert S
      while (r:=F.gcd(S)).degree():F=F.exquo(r)
      return F.monic()
     assert not strip(pn(d).gcd(pn(f0)),N(A)).degree()
     assert not strip(pn(le).gcd(pn(co)),N(A*eta)).degree()
     for mode in ('generic','singular'):
      if mode=='generic':
       v=-co/le
       w=(v*m1-m2)/(v*m0-m1)
       xi=(v*m0-m1)/(v*d0-d1)
      else:
       v=m1/m0
       es=ek*d0-ev(B,v)*m0
       assert pn(d).gcd(pn(es)).degree()==0
       w=(ek*d1-ev(B,v)*m1)/es
       xi=Field.zero
      uv,uw=ev(U.as_expr(),v),ev(U.as_expr(),w)
      Tv,Tw=ev(T,v),ev(T,w)
      Bv,Bw=ev(B,v),ev(B,w)
      cc=uv+ek*Tv/Bv
      bb=uw+xi*Tw
      delta=cc-uv
      # (tiny) fourth-tap strict multipliers of the two old model discrepancies.
      nt=Tw*(Bw*xi-ek)*Bv/ek
      nf=Tw*(Bw*xi-ek)*(v+cv(U2)*Bv/ek)
      e=cc*delta*(ev(E0,w)+bb*ev(Ce,w)+nt)-bb*(bb-uw)*(ev(E0,v)+cc*ev(Ce,v))
      f=cc*delta*(ev(F0,w)+bb*ev(Cf,w)+nf)-bb*(bb-uw)*(ev(F0,v)+cc*ev(Cf,v))
      G=pn(e).gcd(pn(f))
      if mode=='singular': G=G.gcd(pn(d))
      gg=G.degree()
      gs=[guard,v-w,cc,bb,Tv,Tw,Bv]
      if mode=='generic':gs.extend([d,le,v*m0-m1,v*d0-d1,xi])
      else:gs.extend([m0,es])
      for p in gs:G=strip(G,pn(p))
      assert not G.degree()
      print("Triple sixth, old triple",lab,mode,"degree checks",pn(e).degree(),pn(f).degree(),gg)


def triple_sixth_old_ordinary_zero_denominator():
    u,x,v=symbols("u x v")
    P=lambda f:Poly(f,u,domain=QQ)
    C=P(4*u**3-12*u**2-3*u+6).monic()
    K=number_field(C); R,rv=ring(v,K)
    def red(f):
     n,d=map(P,fraction(cancel(f)));assert C.gcd(d).degree()==0
     return (n*d.invert(C)).rem(C).as_expr()
    def rp(f,*s):return sum(red(c)*prod(x**i for x,i in zip(s,j)) for j,c in Poly(f,*s).terms())
    ev=lambda f,a:red(f.subs(x,a))
    J=lambda f:rp(integrate(f,x),x)
    mu=lambda f:rp(J(f)-f,x)
    unit=lambda f:C.gcd(P(red(f))).degree()==0
    a=2*u+3;y=1+u;z=1+2*u
    old=(S.One,y,z)
    H=-2+u+4*u*u-u**3;k=1+2*u-u*u
    T=(x-1)*(x-y)*(x-z)
    U=rp(2*x-1-x*x/2+(3*u-2)*(x-1)*(x-y)/H,x)
    Dt=rp(2*(x+1+(x-1)/k)/3,x)
    B=rp((x-1)/k-U.coeff(x,1)-U.coeff(x,2)*Dt,x)
    m=mu(U)
    eta=red(U.coeff(x,2)*(S.One/3-B.coeff(x,1)))
    aT,UA,BA=[ev(f,a) for f in (T,U,B)]
    xi=red((UA/2-ev(J(U),a))/(ev(J(T),a)-aT/2))
    b=red(UA+xi*aT)
    assert red(b-(34*u**2/73 - 378*u/73 - 527*S.One/146))==0
    assert unit(BA*xi-eta)
    t=red(2*u*(3*u-2)/H)
    L=Matrix([[1,0,0],[u,1,0],[2*u-t,t,1]])
    g=[ev(U,r) for r in old]
    fxt=L*Matrix([a*b for a,b in zip(old,g)])
    ext=L*Matrix([r**3 for r in old])-Matrix([r**4/4 for r in old])
    def interp(fs):
     Q=0
     for i,p in enumerate(old):
      z,w=[b for j,b in enumerate(old) if j!=i]
      Q+=red(fs[i]/(g[i]*(p-z)*(p-w)))*(x-z)*(x-w)
     return rp(Q,x)
    Pe,Pf=map(interp,(list(ext),list(fxt)))
    Se=Poly(expand(x**3-T),x)
    Sf=Poly(expand(x*U-U.coeff(x,2)*T),x)
    Ce=rp(Se.nth(1)+Se.nth(2)*Dt-Pe,x)
    Cf=rp(Sf.nth(1)+Sf.nth(2)*Dt+x-Pf,x)
    E0=-mu(T);F0=mu(Sf.as_expr())
    D=red(BA*(b-UA)-eta*aT)
    BV,mV,TV=[rp(f.subs(x,v),v) for f in (B,m,T)]
    E4=rp(BV*rp(E0.subs(x,v),v)+mV*rp(Ce.subs(x,v),v),v)
    F4=rp(BV*rp(F0.subs(x,v),v)+mV*rp(Cf.subs(x,v),v),v)
    E5=rp(ev(E0+b*Ce,a)+D*BV/eta,v)
    F5=rp(ev(F0+b*Cf,a)+D*(v+U.coeff(x,2)*BV/eta),v)
    def toR(f):
     C0={}
     for (i,),c in Poly(f,v).terms():
      one=K.zero
      for n in P(red(c)).all_coeffs():one=one*K.unit+K(n)
      C0[(i,)]=one
     return R.from_dict(C0)
    Ee=toR(rp(mV*eta*TV*E5-b*(b-UA)*E4*BV,v))
    Ff=toR(rp(mV*eta*TV*F5-b*(b-UA)*F4*BV,v))
    assert (Ee.degree(),Ff.degree())==(7,7)
    fg=Ee.gcd(Ff)
    for c in (toR(rp(TV*(v-a),v)),toR(BV),toR(mV)):
     while (d:=fg.gcd(c)).degree()>0:fg=fg.exquo(d)
    assert fg.degree()==0
    print('Triple sixth, three old ordinary clocks, zero moment denominator: exact cubic unit and only padded T3 factors')


def triple_sixth_old_ordinary_generic():
    A,u,x=symbols("A u x")
    K=QQ.frac_field(u)
    PA=lambda f:Poly(f,A,domain=K)
    oldpoly=lambda f:Poly(fraction(cancel(f))[0],u,domain=QQ)
    lp=lambda f:sum(c*A**i/((i+1)*(i+2)) for (i,),c in Poly(f,x).terms())
    ja=lambda f:sum(c*A**(i+1)/(i+1) for (i,),c in Poly(f,x).terms())
    for name,y,z in [('STAR',1+u,3-u),('AP',1+u,1+2*u)]:
     k,H=1+2*u-u*u,-2+u+4*u*u-u**3
     U=Poly(cancel(2*x-1-x*x/2+((3*u-2)*(x-1)*(x-y)/H if name=="AP" else 0)),x)
     h=1+(x-1)/k;D1=2*(x+h)/3
     B=cancel(h-1-U.nth(1)-U.nth(2)*D1)
     m=cancel(integrate(U.as_expr(),x)-U.as_expr())
     U2=U.nth(2); eta=cancel(U2*(S.One/3-B.diff(x)))
     T=(x-1)*(x-y)*(x-z)
     D,S0,W=map(PA,(lp(U.as_expr()),lp(x*U.as_expr()),lp(T)))
     UA,BA,TA,MA=map(PA,(U.eval(A),B.subs(x,A),T.subs(x,A),m.subs(x,A)))
     LU=D*PA(ja(x*U.as_expr()))-S0*PA(ja(U.as_expr()))-(PA(A)*D-S0)*UA/2
     LT=D*PA(ja(x*T))-S0*PA(ja(T))-(PA(A)*D-S0)*TA/2
     old=(S.One,y,z)
     tau=cancel(2*u*(3*u-2)/H) if name=="AP" else 0
     L=Matrix([[1,0,0],[u,1,0],[z-1-tau,tau,1]])
     gs=[U.eval(a) for a in old]
     ee=L*Matrix([a**3 for a in old])-Matrix([a**4/4 for a in old])
     ff=L*Matrix([a*b for a,b in zip(old,gs)])
     def fit(fs):
      P0=0
      for i,t in enumerate(old):
       s,w=[r for j,r in enumerate(old) if i!=j]
       P0+=cancel(fs[i]/((t-s)*(t-w)))*(x-s)*(x-w)
      return cancel(P0)
     Pe=fit([cancel(a/b) for a,b in zip(ee,gs)])
     Pf=fit([cancel(a/b) for a,b in zip(ff,gs)])
     SE=Poly(expand(x**3-T),x);SF=Poly(expand(x*U.as_expr()-U2*T),x)
     CE=cancel(SE.nth(1)+D1*SE.nth(2)-Pe)
     CF=cancel(SF.nth(1)+D1*SF.nth(2)+x-Pf)
     E0=T-integrate(T,x);F0=integrate(SF.as_expr(),x)-SF.as_expr()
     for who in ("ordinary","triple"):
      C=D*PA(B.subs(x,0))+S0*PA(B.diff(x))+PA(eta)*W if who=="ordinary" else BA*LU+PA(eta)*LT
      def mul(*S):
       A0=PA(1)
       for b in S:A0=A0*b
       return A0
      def R(f):return f
      def hm(f,d):
       return sum((mul(PA(c),D**(d-i),S0**i) for (i,),c in Poly(f,x).terms()),PA(0))
      UH,TH,BH=hm(U.as_expr(),2),hm(T,3),hm(B,1)
      CH=R(mul(UH,W)-TH)
      ans=[]
      for f0,f1,deg in ((E0,CE,4),(F0,CF,3)):
       OH,CH1=hm(f0,deg),hm(f1,2)
       if who=="ordinary":
        BG=R(mul(UA,LT)-mul(TA,LU))
        O=mul(TA,mul(BA,LU)+PA(eta)*LT)
        fourth=R(mul(D**(4-deg),W,OH)+mul(CH,CH1))
        fifth=R(mul(PA(f0.subs(x,A)),LT)+mul(BG,PA(f1.subs(x,A))))
        q=mul(TH,W) if deg==4 else mul(TH,-S0+U2*W)
        ZZ=-mul(D,CH,TH,fifth,LT)-mul(CH,O,q,LT)-mul(D,W,fourth,BG,BG-mul(UA,LT))
       else:
        fourth=R(mul(BA,PA(f0.subs(x,A)))+mul(MA,PA(f1.subs(x,A))))
        q=BA if deg==4 else R(PA(eta*A)+U2*BA)
        fifth=R(mul(PA(eta),D**(4-deg),W,OH)+mul(PA(eta),CH,CH1)-mul(D,TH,BH+eta*W,q))
        ZZ=mul(MA,TA,W,fifth)+mul(BA,fourth,CH,TH)
       ans.append(R(ZZ))

      assert C.degree()==(3 if who=="ordinary" else 7)
      from math import factorial
      def bank(f):
       coeff=[]
       for i in range(f.degree()+1):
        p,q=map(lambda s:Poly(s,u,domain=QQ),fraction(cancel(f.nth(i))))
        coeff.append((p,q))
       den=Poly(1,u,domain=QQ)
       for p,q in coeff:den=den.lcm(q)
       known=Poly(u*k*(z-y)*(z-1)*((u-1)*(u-2)*H*(4*u**3-12*u**2+3*u+2) if name=='AP' else 1),u,domain=QQ)
       d=den
       while (a:=d.gcd(known)).degree(): d=d.exquo(a)
       assert d.degree()==0
       b=[p*den.exquo(q) for p,q in coeff]
       from math import lcm
       c=lcm(*(int(a.q) for p in b for a in p.all_coeffs()))
       return [(c*p).set_domain(integers) for p in b]
      def sampling(c,e):
       B=(len(c)-1)*max(p.degree() if p else 0 for p in e)+(len(e)-1)*max(p.degree() if p else 0 for p in c)
       start=17
       while not all(c[-1].eval(t) and e[-1].eval(t) for t in range(start,start+B+1)):start+=B+1
       assert c[-1] and e[-1]
       data=[]
       for t in range(start,start+B+1):
        p,q=(Poly.from_list([x0.eval(t) for x0 in reversed(x)],A,domain=integers) for x in (c,e))
        data.append(int(p.resultant(q)))
       W=Poly(1,u,domain=integers);res=Poly(0,u,domain=integers)
       for j in range(B+1):
        a,b=divmod(data[0],factorial(j)); assert b==0
        res+=a*W
        data=[n-m for m,n in zip(data,data[1:])]
        W=W*Poly(u-start-j,u,domain=integers)
       t=start+B+1
       p,q=(Poly.from_list([x0.eval(t) for x0 in reversed(x)],A,domain=integers) for x in (c,e))
       if p.degree()==len(c)-1 and q.degree()==len(e)-1: assert p.resultant(q)==res.eval(t)
       return res.set_domain(QQ)
      cp=bank(C); ep,fp=map(bank,ans)
      outer=[sampling(cp,ep),sampling(cp,fp)]
      g=outer[0].gcd(outer[1])
      guard=oldpoly(u*k*(z-y)*(z-1)*((u-1)*(u-2)*H*(4*u*u*u-12*u*u+3*u+2) if name=="AP" else 1))
      # Record rather than assume any lost leading root.
      lc=oldpoly(C.LC())
      while (r:=lc.gcd(guard)).degree():lc=lc.exquo(r)
      assert lc.degree()==0
      dd=(C.degree(),*[q.degree() for q in ans],*[q.degree() for q in outer])
      assert dd=={("STAR","ordinary"):(3,36,35,30,30),("STAR","triple"):(7,24,24,56,42),
                 ("AP","ordinary"):(3,36,35,219,225),("AP","triple"):(7,24,24,368,354)}[name,who]
      print("Triple sixth, three old ordinary clocks",name,who,"inner/outer degrees",*dd)
      while (d:=g.gcd(guard)).degree()>0:g=g.exquo(d)
      print('gcd',g.degree(),[Poly(i,u).degree() for i,j in factor_list(g.as_expr(),u)[1]],flush=True)
      for O0,mul0 in factor_list(g.as_expr(),u)[1]:
       O=Poly(O0,u,domain=QQ).monic()
       F=number_field(O)
       q=-O.nth(0) if O.degree()==1 else F.unit
       Q,b=ring(A,F)
       def coef(c):
        a,d=map(oldpoly,fraction(cancel(c)))
        assert not O.gcd(d).degree()
        p=(a*d.invert(O)).rem(O)
        if O.degree()==1:return F.convert(p.nth(0))
        z0=F.zero
        for p0 in p.all_coeffs():z0=z0*q+F(p0)
        return z0
       def vt(poly):
        return Q.from_dict({i:coef(c) for i,c in poly.terms()})

       def vtbank(rows):
        ans={}
        for i,coef_u in enumerate(rows):
         pp=coef_u.set_domain(QQ).rem(O)
         if O.degree()==1: a0=F.convert(pp.nth(0))
         else:
          a0=F.zero
          for c in pp.all_coeffs(): a0=a0*q+F(c)
         if a0:ans[i,]=a0
        return Q.from_dict(ans)
       def modrank(C0,prime):
        C0=C0.monic()
        d,e=O.degree(),C0.degree()
        N0=d*e
        def modq(c):
         n,h=int(c.numerator),int(c.denominator)
         if not h%prime:raise ZeroDivisionError
         return n*pow(h,-1,prime)%prime
        Obar=[modq(QQ.convert(O.nth(j))) for j in range(d)]
        if d>1:
         def trans(c):
          p=[modq(j) for j in reversed(c.to_list())]
          return p+[0]*(d-len(p))
        else:
         def trans(c):return [modq(c)]
        Cs=[trans(C0.get((i,),F.zero)) for i in range(e)]
        def mul0(a,b):
         p=[0]*(2*d-1)
         for i,x in enumerate(a):
          if x:
           for j,y in enumerate(b):
            p[i+j]+=x*y
         for i in range(2*d-2,d-1,-1):
          s=p[i]%prime
          if s:
           for j,c in enumerate(Obar):p[i-d+j]-=s*c
         return p[:d]
        def Uact(m):
         out=[]
         for i in range(0,N0,d):
          b=m[i:i+d];v=b[-1]
          out.extend([(r-v*s)%prime for r,s in zip([0]+b[:-1],Obar)])
         return out
        def Aact(m):
         top=m[-d:]
         out=[0]*d+m[:-d]
         for i,c in enumerate(Cs):
          for j,z in enumerate(mul0(top,c)):
           out[i*d+j]=(out[i*d+j]-z)%prime
         return out
        def seed(rows):
         out=[0]*N0
         for p in reversed(rows):
          out=Aact(out)
          r=p.set_domain(QQ).rem(O)
          for j in range(d):out[j]=(out[j]+modq(QQ.convert(r.nth(j))))%prime
         return out
        basis=[None]*N0;work=[seed(ep),seed(fp)]
        rank=0
        while work and rank<N0:
         w=work.pop()
         for j in range(N0):
          if w[j]:
           if basis[j] is None:
            iv=pow(w[j],-1,prime)
            w=[v*iv%prime for v in w]
            basis[j]=w;rank+=1
            work.extend([Uact(w),Aact(w)])
            break
           vv=w[j];b=basis[j]
           w=[(x-vv*y)%prime for x,y in zip(w,b)]
        return rank==N0
       def cert(C0):
        if not C0.degree(): return "empty"
        for p in (211,379,1019,1579,2617,4099,10079):
         try:
          if modrank(C0,p):return p
         except ZeroDivisionError:pass
        return False
       C0=vtbank(cp)
       test=cert(C0)
       if not test:
        bad=(PA(A),PA(A-1),PA(A-y),PA(A-z),D,W,S0-D,S0-y*D,S0-z*D,S0-PA(A)*D)
        # B(A), m(A) are paid units only when A is the actual fourth.
        if who=="triple":bad+=BA,MA
        G=C0
        for bb in bad:
         vs=vt(bb)
         while (d:=G.gcd(vs)).degree()>0:G=G.exquo(d)
        test=cert(G)
        print('  restored old degree, retained A degree, full-rank prime',O.degree(),G.degree(),test)
       else:
        print('  restored old degree, retained A degree, full-rank prime',O.degree(),C0.degree(),test)
       assert test


if __name__=="__main__":
    ordinary_sixth_all_old_ordinary()
    ordinary_sixth_old_triple_repeated_fourth()
    ordinary_sixth_old_triple_fresh_fourth()
    triple_sixth_old_triple()
    triple_sixth_old_ordinary_zero_denominator()
    triple_sixth_old_ordinary_generic()
