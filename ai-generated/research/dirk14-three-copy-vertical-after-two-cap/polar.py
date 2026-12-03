#!/usr/bin/env python3
import sympy as S
Q=S.Rational; Sx,Z=S.symbols("s Z")
ff=[Sx*Sx-3*Sx+1,7*Sx*Sx-22*Sx+7,Sx**3-4*Sx*Sx+6*Sx-7,7*Sx**3-6*Sx*Sx+4*Sx-1]
for i,f in enumerate(ff):
 Pol=S.Poly(f,Sx)
 root=Pol.real_roots()[0]
 K=S.QQ.algebraic_field(S.AlgebraicNumber((Pol,root)))
 e=K.convert;s=K.unit;one=K.one;zero=K.zero
 r=(4*s-1-s*s)/(s*(s+1));u=s*r
 al=-s*(s-2)*(5*s*s-14*s+5)/(6*(s-1)*(2*s-1)*(s*s-4*s+1))
 g1=one/6;g2=-one/6;dt=g2-g1;kap=-al
 la=3*(r-1)*(r-2);hr=r**3/(36*(r-1));hu=u**3*(2*r-u)/(36*(r-1)*(2*u-r));hd=al*dt
 P=lambda f:S.Poly.from_list([f],Z,domain=K) if isinstance(f,type(s)) else S.Poly(f,Z,domain=K)
 Y=P(Z)
 def ev(p,y):
    v=zero
    for t in p.rep.to_list():v=v*y+t
    return v
 def cf(p,j):return p.rep.nth(j)
 def dots(v,w):return sum((a*b for a,b in zip(v,w)),zero)
 def cards(xx):
     return [S.prod(Y-P(t)for j,t in enumerate(xx)if j!=i).mul_ground(
          one/S.prod(x-t for j,t in enumerate(xx)if j!=i))
         for i,x in enumerate(xx)]
 def fit(xs,vs):return sum((p.mul_ground(v)for p,v in zip(cards(xs),vs)),P(0))
 def row(xs,ms):return [dots([cf(p,j)for j in range(len(xs))],ms)/x for p,x in zip(cards(xs),xs)]
 R0=[6*hr,r/2-6*hr/r]
 R1=row([one,r,u],[u**2/2,u**3/3,u**4/4+la*hu])
 assert R1[0]==6*hu
 PP=fit([r,u],[(dots(R0,[one,r**4])-r**5/5)/hr,
                 (dots(R1,[one,r**4,u**4])-u**5/5)/hu])
 QQ=fit([r,u],[R0[1],dots(R1[1:],[hr,hu])/hu])
 d=row([one,r,u],[one/2,one/3+g2,one/4+3*g2/2+la*hd])
 assert d[0]*g1==g2/2+hd and dots(d[1:],[hr,hu])==hd*ev(QQ,one)
 CC=fit([r,u,one],[(dots(R0,[one,r**5])-r**6/6)/hr,
                   (dots(R1,[one,r**5,u**5])-u**6/6)/hu,
                   (dots(d,[one,r**5,u**5])-one/6-2*g2)/hd])
 RR=fit([r,u,one],[R0[1]*r,dots(R1[1:],[r*hr,u*hu])/hu,dots(d[1:],[r*hr,u*hu])/hd])
 def T(p):return P(la*cf(p,3))+PP.mul_ground(cf(p,4))+CC.mul_ground(cf(p,5))
 F=Y*(Y-1)*(Y-P(r))*(Y-P(u))
 J0=F.integrate();T0=T(F)
 JJ=(Y*F).integrate()-Y*J0
 TT=T(Y*F)-Y*T0
 jd=JJ.gcd(TT)

 assert jd==Y-P([one,one,u,r][i])
 print("True sixth scalar polar field %d gives the original collision %s."%(i,["1","1","u","r"][i]))
