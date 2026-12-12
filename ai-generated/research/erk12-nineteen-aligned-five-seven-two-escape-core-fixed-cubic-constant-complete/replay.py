#!/usr/bin/env python3
"""Exact finite-place replay for the constant ordinary multiplier chart."""
from collections import Counter
from itertools import combinations
from math import prod

import flint as F
import sympy as S


def inlet_factors(t, p, I, J, R):
    A = -I*p**2*t+2*J*p*t-R*p-2*R*t+p**3*t-p**2*t**2
    # B is the remaining quadratic factor of the first-three resultant.
    B = (4*I*p**4-6*J*p**3+10*R*p**2-3*p**5)*t**2
    B += (12*I**2*p**4-34*I*J*p**3+42*I*R*p**2-21*I*p**5
          +24*J**2*p**2-60*J*R*p+30*J*p**4+36*R**2-38*R*p**3+9*p**6)*t
    B += 6*I*R*p**3-8*J*R*p**2+12*R**2*p-5*R*p**4
    return A, B


def symbolic():
    t, u, p, I, J, R, X = S.symbols("t u p I J R X")
    P = lambda x: x**3-I*x**2+J*x-R
    E0 = -P(t)*u*(p-2*u)-t*P(u)*(2*t-p)
    E1 = -P(t)*p**2*(p-2*u)-t*P(p)*(3*p**2-4*p*(u+t)+6*u*t)
    f0, f1 = S.cancel(E0/(t-u)), S.cancel(E1/(p-t))
    assert all(S.denom(f) == 1 for f in [f0, f1])
    A, B = inlet_factors(t,p,I,J,R)
    assert S.expand(S.resultant(f0,f1,u)+t*A*B)==0
    assert S.expand(f1-p*A-2*(A+t*P(p))*(u-p))==0
    Q = (t*p*u+((t-p)*(p-2*u)-p*u)*X)/(4*t*(p-2*u))
    test = -4*Q*(X-p/2)/X+(X-p)*(1-p/(2*t))
    assert S.cancel(test-p**2*(X-t)*(X-u)/(2*X*t*(p-2*u)))==0
    phi = X**2*(6*X**2-15*p*X+10*p**2)/120
    assert S.expand(S.diff(X*phi,X)-X**2*(X-p)**2/4)==0
    print("symbolic resultant, excluded factor, new V read and primitive: exact")


def raw_rows(K,t,u,p,a,b,l,ss,tt,rr,x):
 z=K(0);one=K(1)
 P=lambda x:x*x*x-ss*x*x+tt*x-rr; rat=lambda x:l*x/P(x)
 X=[t,u,p,p,a,b,x,x]
 be=[-one/t,(2*t-p)/(t*(p-2*u)),(3*p*p-4*p*(u+t)+6*u*t)/(t*p*(p-2*u)),one,rat(a),rat(b),rat(x),z]
 h=[one,one,one,z,one,one,one,z]
 mark=lambda v:[a*b for a,b in zip(X,v)]
 bm1=mark(be);bm2=mark(bm1);bm3=mark(bm2);bm4=mark(bm3)
 hm1=mark(h);hm2=mark(hm1);hm3=mark(hm2)
 def lag(x,qs,ys):
   res=z
   for i,y in enumerate(ys):
      for j,q in enumerate(qs):
         if i!=j:y=y*(x-q)/(qs[i]-q)
      res+=y
   return res
 def solve(inputs,ys,n,ignore_padding=False):
   M=[[v[j]for j in range(n)]+[y] for v,y in zip(inputs,ys)]
   for i in range(n):
      q=next(j for j in range(i,n)if M[j][i]!=0)
      M[i],M[q]=M[q],M[i]
      piv=M[i][i];M[i]=[v/piv for v in M[i]]
      for j in range(n):
         if j!=i:
            w=M[j][i]
            M[j]=[u-w*v for u,v in zip(M[j],M[i])]
   return [v[-1]for v in M]+([z]*(8-n) if not ignore_padding else [])
 def dot(a,b):return sum((x*y for x,y in zip(a,b)),z)
 M=[[z]*8,[ (bm1[1]+h[1])/(2*be[0]),z,z,z,z,z,z,z]]
 hh1=[dot(v,h)for v in M];aa1=[dot(v,bm1)-bm2[i]/3 for i,v in enumerate(M)]
 hh=lambda x:lag(x,[t,u],hh1)
 aa=lambda x:lag(x,[t,u],aa1)
 M.append(solve([be,h],[(bm1[2]+h[2])/2,hh(p)],2))
 hh2s=[dot(v,hm1)for v in M]; aa2s=[dot(v,bm2)-bm3[i]/4 for i,v in enumerate(M)]
 hh2=lambda x:lag(x,[t,u,p],hh2s)
 aa2=lambda x:lag(x,[t,u,p],aa2s)
 Nbe=[(q+h0)/2 for q,h0 in zip(bm1,h)]
 Ngh=[hh(q)*h0 for q,h0 in zip(X,h)]
 Ngh1=[hh2(q)*h0 for q,h0 in zip(X,h)]
 Nb1=[b0*q*q/3+aa(q)*h0 for b0,q,h0 in zip(be,X,h)]
 Nb2=[b0*q*q*q/4+aa2(q)*h0 for b0,q,h0 in zip(be,X,h)]
 lows=[be,h,hm1,bm1,bm2]
 rhs=[Nbe,Ngh,Ngh1,Nb1,Nb2]
 for i in range(3,6):
    M.append(solve(lows[:i],[o[i]for o in rhs[:i]],i))
 def N(v):return [dot(w,v)for w in M]+[z]*(8-len(M))
 def D(r):
   nr=N(r);nyr=N(mark(r));nnr=N(nr)
   return [a*b-c-d for a,b,c,d in zip(X,nr,nyr,nnr)]
 r=bm2; d0=D(r);qfun=lambda X:lag(X,[t,u,p,a],[d0[i]for i in [0,1,2,4]])
 if d0[3]!=0 or d0[5]!=qfun(b):return "early commutator",[]
 Hr=[a+b for a,b in zip(bm3,Nb2)]
 rha=[x*n-h0*qfun(x)for x,n,h0 in zip(X,Nb2,h)]
 M.append(solve(lows+[Hr],[o[6]for o in rhs+[rha]],6))
 M.append(solve(lows+[Hr,hm2],[z]*6+[one],7))
 for c,d in zip(lows+[Hr],rhs+[rha]):
    if N(c)!=d:return "low mismatch",[]
 sig=N(hm2)
 if sig[7]!=1:return "scale bad",[]
 # Check the already proved second transport and the raw-eleven scalar factor.
 k0=1-p/(2*t)
 V=[(x-p)*(b0*(x-p/2)+hh0*k0) for x,b0,hh0 in zip(X,be,h)]
 va=N(V);wh=[a+b for a,b in zip(mark(V),va)]
 om=D(wh);vv=D(va)
 if any(a!=0 for a in vv):return "second transport mismatch",[]
 b0=[h]
 for _ in range(4):b0.append(mark(b0[-1]))
 b0 += [sig,mark(sig)]
 def residue(row):
   test=[[rr[i]for rr in b0]for i in range(7)]
   # solve takes a system of rows, not columns, and attaches a zero pad by default.
   mu=solve(test,row[:7],7,True)
   return row[7]-dot(mu,[r[7]for r in b0])
 if residue(om)!=0:return "old cubic mismatch",[]
 out=[residue(N(hm3)),residue(N(sig)),residue([a-b/6 for a,b in zip(N(bm4),mark(bm4))])]
 return ("new grade6" if any(a!=0 for a in out)else "survive",out)


def retained_rows(QK,t,u,p,a,b,L,ss,tt,rr,alpha,gamma,delta,q):
    quiets=[q]
    zk=QK(0);one=QK(1);Q=F.fq_default_poly_ctx(QK);X=Q([zk,one])
    PP=lambda x:x*x*x-ss*x*x+tt*x-rr
    rat=lambda x:L*x/PP(x)
    def solve(M,ys):
       M=[list(v)+[y]for v,y in zip(M,ys)]
       n=len(M)
       for i in range(n):
           q0=next(j for j in range(i,n)if M[j][i]!=0)
           M[i],M[q0]=M[q0],M[i]
           piv=M[i][i];M[i]=[a/piv for a in M[i]]
           for j in range(n):
               if j!=i:
                   w=M[j][i];M[j]=[a-w*b for a,b in zip(M[j],M[i])]
       return [v[-1]for v in M]
    def lag(x,qs,ys):
       r=Q([]) if isinstance(x,type(X)) else zk
       for i,y in enumerate(ys):
          for j,z in enumerate(qs):
             if i!=j:y=y*(x-z)/(qs[i]-z)
          r+=y
       return r
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),zk)
    def mk(y7,y8h,q):# y7 h flag; y8 fixed q for the matched test.
       Y=[t,u,p,p,a,b,q,q]
       be=[-one/t,(2*t-p)/(t*(p-2*u)),(3*p*p-4*p*(u+t)+6*u*t)/(t*p*(p-2*u)),one,rat(a),rat(b),rat(q) if y7 else one,rat(q) if y8h else one]
       h=[one,one,one,zk,one,one,one if y7 else zk,one if y8h else zk]
       mark=lambda r:[a*b for a,b in zip(Y,r)]
       by=mark(be);by2=mark(by);by3=mark(by2);by4=mark(by3);hy=mark(h);hy2=mark(hy);hy3=mark(hy2)
       N=[[zk]*8,[(by[1]+h[1])/(2*be[0]),zk,zk,zk,zk,zk,zk,zk]]
       def taps(inp,rhs,n):
           return solve([a[:n] for a in inp],rhs)+[zk]*(8-n)
       hh1=[dot(r,h)for r in N]; bb1=[dot(r,by)-by2[i]/3 for i,r in enumerate(N)]
       H1=lambda x:lag(x,[t,u],hh1);B1=lambda x:lag(x,[t,u],bb1)
       N.append(taps([be,h],[(by[2]+h[2])/2,H1(p)],2))
       hh2=[dot(r,hy)for r in N];bb2=[dot(r,by2)-by3[i]/4 for i,r in enumerate(N)]
       H2=lambda x:lag(x,[t,u,p],hh2);B2=lambda x:lag(x,[t,u,p],bb2)
       Nb=[(x*b0+h0)/2 for x,b0,h0 in zip(Y,be,h)]
       Nh=[h0*H1(x)for x,h0 in zip(Y,h)]
       Nhy=[h0*H2(x)for x,h0 in zip(Y,h)]
       Nby=[x*x*b0/3+h0*B1(x)for x,b0,h0 in zip(Y,be,h)]
       Nby2=[x*x*x*b0/4+h0*B2(x)for x,b0,h0 in zip(Y,be,h)]
       inps=[be,h,hy,by,by2];rhss=[Nb,Nh,Nhy,Nby,Nby2]
       for i in range(3,6):N.append(taps(inps[:i],[r[i]for r in rhss[:i]],i))
       def adv(w):return [dot(r,w)for r in N]+[zk]*(8-len(N))
       def D(r):
          ar=adv(r);yar=adv(mark(r));aar=adv(ar)
          return [x*v-u-z for x,v,u,z in zip(Y,ar,yar,aar)]
       dr=D(by2);R=lambda x:lag(x,[t,u,p,a],[dr[i]for i in [0,1,2,4]])
       assert dr[3]==0 and dr[5]==R(b)
       hats=[x+y for x,y in zip(by3,Nby2)]
       Rhs=[x*y-h0*R(x)for x,y,h0 in zip(Y,Nby2,h)]
       inps.append(hats);rhss.append(Rhs)
       assert all(adv(c)[:6]==d[:6]for c,d in zip(inps,rhss))
       return (Y,be,h,mark,by4,hy2,hy3,N,adv,inps,rhss,taps)
    Y,be,h,mark,by4,hy2,hy3,N,adv,inps,rhss,taps=mk(False,False,quiets[0])
    sig=adv(hy2)
    assert sig[3]!=0
    eta=-p*p/(10*t*(p-2*u))
    phi=X*X*(6*X*X-15*p*X+10*p*p)/120
    Qp=list([alpha,gamma,delta])
    lam=lag(X,Qp,[phi(z)/(z*(z-p))for z in Qp])
    Bpol=[X/2,Q([]),Q([]),X*X/3,X**3/4,X**4/4]
    M=[a[:6]for a in inps]
    qpol=[]
    zero=[zk]*8
    for f,model,s0 in [(hy3,Q([]),zero),(sig,Q([]),zero),(by4,X**5/6,mark(by4))]:
       # f as a linear combination of six input arrays on six donors:
       coeff=solve([[v[i]for v in M]for i in range(6)],f[:6])
       poly=sum((a*b for a,b in zip(coeff,Bpol)),Q([]))-model
       truep=adv(f)[3]-s0[3]/6
       ellp=truep/sig[3]
       f0=poly+ellp*phi/eta
       val=[f0(z)/(z*(z-p)**2)for z in Qp]
       qj=lag(X,Qp,val)
       qpol.append((qj,poly,ellp))

    rankrows=[[lam[i]for i in range(3)]]+[[qj[i]for i in range(3)]for qj,_,_ in qpol]
    def det3(rows):
       a,b,c=rows
       return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    from itertools import combinations
    rr0=any(det3(T)!=0 for T in combinations(rankrows,3))
    assert rr0
    for q in quiets:
        cand=[]
        for qj,poly,ellp in qpol:
            ellq=-eta*poly(q)/phi(q)
            mj=(ellq-ellp)/(q-p)
            cand.append(qj+mj*lam/eta)
        deg=2
        if PP(q)==0:
            cand2=[]
            for v in cand:
                pv,rv=divmod(v,X-q)
                assert not rv
                cand2.append(pv)
            cand=cand2;deg=1
        gc=cand[0].gcd(cand[1]).gcd(cand[2])
        assert max(P.degree()for P in cand)==deg and gc.degree()==0
    for q in quiets:
      assert PP(q)!=0 and q!=t and q!=u
      for flag in [True,False]:
       Y,be,h,mark,by4,hy2,hy3,N,adv,inps,rhss,taps=mk(flag,not flag,q)
       N.append(taps(inps,[i[6]for i in rhss],6))
       sig=adv(hy2)
       base=[h]
       for _ in range(4):base.append(mark(base[-1]))
       base += [sig,mark(sig)]
       oldtests=[[v[i]for v in base]for i in range(7)]
       pred=[]
       for f,m0 in [(hy3,[zk]*8),(sig,[zk]*8),(by4,[r/6 for r in mark(by4)])]:
          old=[a-b for a,b in zip(adv(f),m0)]
          coeff=solve(oldtests,old[:7])
          pr=[]
          for tau in [zk,one]:
             new=taps(inps,[a[7]-tau*b[6]for a,b in zip(rhss,inps)],6)
             new[6]=tau
             signew=dot(new,hy2)
             expected=dot(coeff,[v[7]for v in base[:5]]+[signew,q*signew])
             pr.append(dot(new,f)-m0[7]-expected)
          pred.append((pr[0],pr[1]-pr[0]))
       ob=[a0*b1-a1*b0 for (a0,a1),(b0,b1)in combinations(pred,2)]
       assert any(x!=0 for x in ob)
    return (1, 1, 2)



def setup(q, rs, K, Z):
    for roots in combinations(rs,3):
        I = sum(roots) % q
        J = sum(a*b for a,b in combinations(roots,2)) % q
        R = prod(roots) % q
        P = lambda x: x**3-I*x*x+J*x-R
        for p0, q0 in [tuple(z for z in rs if z not in roots),
                       tuple(z for z in rs if z not in roots)[::-1]]:
            p,r = K(p0),K(q0)
            assert P(p) and P(r) and p and r and p != r
            _, B = inlet_factors(Z,p,I,J,R)
            assert B.degree()==2 and B.gcd(B.derivative()).degree()==0
            ts = B.roots()
            assert len(ts)==2 and all(m==1 for _,m in ts)
            for t,_ in ts:
                A,_ = inlet_factors(t,p,I,J,R)
                dy = 2*(A+t*P(p))
                assert t and A and dy
                u=p-p*A/dy
                assert all([p-2*u,u-t,u-p,t-p,P(t),P(u),r-t,r-u])
                L=-P(t)/t**2
                assert -P(t)*u*(p-2*u)-t*P(u)*(2*t-p)==0
                assert -P(t)*p*p*(p-2*u)-t*P(p)*(3*p*p-4*p*(u+t)+6*u*t)==0
                qcal=(t*p*u+((t-p)*(p-2*u)-p*u)*Z)/(t*(p-2*u))
                R4=Z**2*(Z-p)*L+P(Z)*qcal
                assert R4.degree()==4
                M,rem=divmod(R4,(Z-t)*(Z-u))
                assert not rem and M.degree()==2
                M=M/M.leading_coefficient()
                assert M.gcd(M.derivative()).degree()==0
                assert all(M(x) for x in [K(0),t,u,p,r,*map(K,roots)])
                ab=M.roots()
                assert len(ab)==2 and all(m==1 for _,m in ab)
                yield (roots,K(I),K(J),K(R),p,r,t,u,L,R4,M,[z for z,_ in ab])


def main():
    symbolic()
    q=787
    C=F.fmpz_mod_poly_ctx(q)
    D=C([-1,20,-120,300,-330,132])
    rs=sorted(int(a) for a,m in D.roots() if m==1)
    assert D.degree()==5 and rs==[21,253,394,535,767] and len({0,1,*rs})==7

    J12=F.fq_default_ctx(q,12,'j')
    Pol=F.fq_default_poly_ctx(J12)
    Z=Pol([J12(0),J12(1)])
    clocks=0
    raw_mask=Counter()
    for roots,I,J,R,p,r,t,u,L,R4,M,ab in setup(q,rs,J12,Z):
        clocks+=1
        P=lambda x:x**3-I*x*x+J*x-R
        V,rem=divmod(L*Z*(Z-p/2)+(1-p/(2*t))*P(Z),(Z-t)*(Z-u))
        assert not rem and V.degree()<=1
        Dp,rem=divmod(1-P(Z)/P(p),Z-p)
        assert not rem
        lam=(6*Z**2-9*p*Z+p**2+p**3*Dp)/120
        gate=(Z-p)*M+4*lam*(-M[1]-2*Z-4*V/R4.leading_coefficient())
        phi=r*r*(6*r*r-15*p*r+10*p*p)/120
        assert phi and r and r-p
        assert (M(r)*(r-p) != -4*phi/(r*(r-p))*
                (-M[1]-2*r-4*M(r)*(r-p/2)/(r*(r-p))))
        assert gate.degree()==3 and gate.gcd(gate.derivative()).degree()==0
        assert gate.gcd(M*(Z-t)*(Z-u)*(Z-p)*P(Z)).degree()==0
        roots_x=gate.roots()
        assert len(roots_x)==3 and all(m==1 for _,m in roots_x)
        for a,b in [ab,ab[::-1]]:
            for x,_ in roots_x:
                result,out=raw_rows(J12,t,u,p,a,b,L,I,J,R,x)
                assert result=="new grade6", result
                raw_mask[tuple(int(bool(z)) for z in out)] += 1
    assert clocks==40 and sum(raw_mask.values())==240
    print("constant cubic: 20 interior fixed-label fixtures, 40 inlet roots, 40 quiet-raw gates")
    print(f"raw literal11: 240 original blocks excluded, nonzero residual masks {sorted(raw_mask.items())}")

    J2=F.fq_default_ctx(q,2,'j')
    Pol=F.fq_default_poly_ctx(J2)
    Z=Pol([J2(0),J2(1)])
    counts=[0,0,0]
    for roots,I,J,R,p,r,t,u,L,R4,M,ab in setup(q,rs,J2,Z):
        for a,b in [ab,ab[::-1]]:
            results=retained_rows(J2,t,u,p,a,b,L,I,J,R,*map(J2,roots),r)
            counts=[a+b for a,b in zip(counts,results)]
    assert counts==[80,80,160]
    print("retained literal11: 80 different-active rank gates, 80 active/quiet gcds, 160 same-clock affine gates")
    print("complete nonzero constant-multiplier scope only; unrestricted real ERK12 remains 19–20")


if __name__ == "__main__":
    main()
