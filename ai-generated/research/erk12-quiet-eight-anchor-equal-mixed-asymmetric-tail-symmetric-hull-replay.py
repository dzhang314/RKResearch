"""Quiet eight equal mixed: asymmetric physical tail but a symmetric living hull."""
from itertools import permutations
from sympy import Matrix, Poly, QQ, Rational, cancel, numer, rem, subresultants, symbols

Y,s,p,a,m=symbols("Y s p a m")
D5=132*Y**5-330*Y**4+300*Y**3-120*Y**2+20*Y-1
D4=42*Y**4-84*Y**3+56*Y**2-14*Y+1
J=Y**2-s*Y+p
def V(f):
    r=Poly(rem(f,J,Y),Y)
    return Matrix((r.nth(0),r.nth(1)))
d,b,t=V(D5),V(D4),V(Y*D5)
L=Matrix.hstack(d,-b).det()
H=Matrix.hstack(t,-b).det()
K=Matrix.hstack(d,t).det()
uv=p-s/2+Rational(1,4)
X,Y0=(s-1)**2-2*uv,uv**2
odd=Rational(33,4)*X**2-462*X*Y0-Rational(15,8)*X+2772*Y0**2+Rational(141,2)*Y0+Rational(5,64)
assert cancel(L-2*H+4*(s-1)*odd)==0
sub={s:3*a/(2*(2-m)),p:a*a*m/(2*(2-m))}
def primitive(q):return Poly(numer(cancel(q.subs(sub))),a,m).primitive()[1]
U=primitive(cancel(((a*L-H)*D5.subs(Y,a)+K*D4.subs(Y,a))/(a*a-s*a+p)))
W=primitive(cancel((L-2*H)/(s-1)))
assert U.degree_list()==(12,4) and W.degree_list()==(8,4)
assert Poly(U.as_expr(),a).LC()==91476*m**4
sr=subresultants(U.as_expr(),W.as_expr(),a)
res=Poly(sr[-1],m).primitive()[1]
fac=res.factor_list()[1]
assert res.degree()==80
assert {f.as_expr():e for f,e in fac if f.degree()==1}=={m:20,m-2:16}
Fs=[f for f,e in fac if f.degree()>1]
assert [(f.degree(),f.LC()) for f in Fs]==[(8,341138),(8,2637376),(12,25176592),(16,917924479808)]
assert all(e==1 for f,e in fac if f.degree()>1)
DL=primitive(L).as_expr()
for f in Fs[:2]:
    f=f.monic()
    def reduce(q):return Poly(q,m,domain=QQ).rem(f).as_expr()
    def redc(q):return Poly.from_dict({i:reduce(c) for i,c in Poly(q,a).terms()},a)
    r=next(r for q in reversed(sr) if not (r:=redc(q)).is_zero)
    assert r.degree()==1
    aa=reduce(-r.nth(0)*Poly(r.nth(1),m,domain=QQ).invert(f).as_expr())
    val=0
    for cc in Poly(DL,a).all_coeffs():
        val=reduce(val*aa+reduce(cc))
    assert val==0

def field_check(f,mod,mr,ar,nodes):
    def dv(x,y):return int(x)*pow(int(y),-1,mod)%mod
    assert int(f.LC())%mod and int(f.eval(mr))%mod==0
    assert mr not in (0,1,2) and ar not in (0,1) and (3*ar+2*mr-4)%mod
    G=Poly(U.as_expr().subs(m,mr),a,modulus=mod).gcd(
        Poly(W.as_expr().subs(m,mr),a,modulus=mod)).monic()
    assert G==Poly(a-ar,a,modulus=mod)
    j=Poly(Y**2-dv(3*ar,2*(2-mr))*Y+dv(ar*ar*mr,2*(2-mr)),Y,modulus=mod)
    dj,kj=Poly(D5,Y,modulus=mod).rem(j),Poly(D4,Y,modulus=mod).rem(j)
    pivot=int(dj.nth(1)*kj.nth(0)-dj.nth(0)*kj.nth(1))%mod
    assert pivot
    r=Poly((Y-dv(1,2))*D5,Y,modulus=mod).rem(j)
    i=next(i for i in (0,1) if int(kj.nth(i))%mod)
    lam=-dv(r.nth(i),kj.nth(i))
    hull=Poly((Y-dv(1,2))*D5+lam*D4,Y,modulus=mod).monic()
    tri=hull.exquo(j*Poly(Y-ar,Y,modulus=mod))
    assert tri==Poly(prod3(nodes),Y,modulus=mod)
    def jn(z):return (z*z-dv(3*z-mr,2*(2-mr)))%mod
    l=lambda z:dv(z*(z-1)**2,4)
    M=lambda z:dv(z*z*(6*z*z-15*z+10),120)
    rows=[]
    for live11 in (False,True):
        vals=[]
        for c,g in permutations(nodes,2):
            C,G=dv(c,ar),dv(g,ar)
            assert (C-mr)*(C-1)*C*G*(G-C)*(G-1)*(G-mr)*jn(C)*jn(G)*jn(0)*jn(1)%mod
            P=lambda z:(z-G)*jn(z)%mod
            n=(-6*C*C+9*C-1+dv(1-dv(P(C),P(1)),1-C))%mod
            B=(C-G)*(C-mr)%mod
            T=dv(n,30*(1-C)*P(C))
            if live11:
                ls=dv(30*B,n)
                D=2*C-G-mr+4*(mr-1)*(C-G)
                q=dv(B*l(C)+ls*(C-1)*M(C),D+ls*(C-1))
                w=dv(T,q-M(C))
            else:
                ls=-dv(B*l(C),(C-1)*M(C))
                D=2*C-G-mr+dv(B*(C-1)*(C-dv(1,2)),l(C))
                q=dv(B-dv(ls*n,30),D+ls*(C-1))
                w=dv(dv(q,P(C))-T,M(C))
            # The identical Hermite functional is the e-free ordinary equation.
            hd=dv(4,(1-C)*P(1))
            h0=-dv(4,C*P(0))
            hc=w+dv(4,C*(C-1)**2*P(C))
            h1=120*T+hd-dv(480*M(C),C*(C-1)**2*P(C))
            P5,dp5=Poly(D5,Y,modulus=mod),Poly(D5,Y,modulus=mod).diff()
            vals.append(int(h1*P5.eval(ar)+hd*ar*dp5.eval(ar)+hc*P5.eval(c)+h0*P5.eval(0))%mod)
        assert all(vals)
        rows.append(vals)
    return rows

def prod3(nodes):
    return (Y-nodes[0])*(Y-nodes[1])*(Y-nodes[2])
r12=field_check(Fs[2],239,18,223,[64,136,176])
r16=field_check(Fs[3],137,84,76,[51,62,66])
assert r12==[[20,40,162,51,236,175],[59,175,79,73,64,215]]
assert r16==[[105,48,114,35,1,80],[24,49,115,58,120,128]]
print("quiet eight equal mixed asymmetric tail symmetric hull",
      [8,8,12,16],[239,18,223,r12],[137,84,76,r16])
