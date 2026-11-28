#!/usr/bin/env python3
"""D/S orientation, front one D, rear two D; exact trace+affine reads."""
from itertools import product,combinations
from sympy import QQ, Poly, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring
from flint import fmpq as Fq,fmpq_mpoly_ctx,fmpq_poly
H,h,u=field('h,u',QQ);HR=H.ring;Z,O=H.zero,H.one
PR,t=ring('t',H)
m=1+h;a=-h;b=h
ctx=fmpq_mpoly_ctx.get(('h','u'),ordering='lex');h0,u0=ctx.gens()
L3=lambda x:x**3-3*m*m*x/5
L4=lambda x:x**4-6*m*m*x*x/7+3*m**4/35
kap=lambda w:1+2*w-w*w
D0=lambda w:-2+w+4*w*w-w**3
C=lambda w:4*w**3-12*w*w+3*w+2
q=lambda w:-kap(w)*C(w)/D0(w)
def interp(xs,vals):
    P=PR.zero
    for i,(x,g) in enumerate(zip(xs,vals)):
        T=PR.one
        for j,y in enumerate(xs):
            if j!=i:T=T*(t-y)/(x-y)
        P+=g*T
    return P

def at(F,x):return sum((g*x**i for (i,),g in F.items()),Z)
def co(F,i):return F.get((i,),Z)
def fl(p):return ctx.from_dict({I:Fq(int(x.numerator),int(x.denominator)) for I,x in p.items()})
def strip(p,gd):
    assert p
    for f in gd:
        while not p.is_constant():
            z=p.gcd(f)
            if z.is_constant():break
            p,r=divmod(p,z);assert not r
    return p/p.leading_coefficient()
def hp(p):
    D=p.to_dict();assert all(j==0 for i,j in D)
    return fmpq_poly([D.get((i,0),0) for i in range(int(p.degrees()[0])+1)])
def deg(p):return tuple(map(int,p.degrees()))
def safe(gd,tests):
    for x in tests:assert strip(fl(x.denom),gd).is_constant(),('unsupported actual denominator',x.denom)

def rear(law):
    w=2*h
    if law=='A':return -3*h,kap(w)/2,q(w)/2,(3*w-2,D0(w))
    return 3*h-2,kap(w)/2,kap(w)/2,(w-1,w-2)

def setup(lf,lr):
    d,ra,rd,gr=rear(lr)
    J=-2*L4(a)/ra
    fA,fD=L3(a)/L4(a),L3(d)/L4(d)
    s1=(fD-fA)/(d-a);s0=fA-s1*a
    f=s0+s1*t
    D=(t-a)*(t-d)
    N,rr=divmod(L3(t)-f*L4(t),D);assert not rr
    guards=[h,m,d-a,d-b,L4(a),L4(d),ra,rd,*gr,at(N,b)]
    if lf=='A':
        x,y=a+u,a+2*u;gx,gy=kap(u)/2,q(u)/2
        guards.extend((u,3*u-2,D0(u),gx,gy,x-d,y-d,x-b,y-b,at(N,x),at(N,y)))
        M=interp((x,y),(at(N,x)/gx,at(N,y)/gy))
        A0=interp((a,x,y),(-J/2,-J*gx,-J*gy))
        A1=interp((a,x,y),(-J*ra,L4(x)/gx,L4(y)/gy))
    else:
        # u is the star product U, not the first physical offset.
        W=u;chi=1+W
        P=(t-a)**2-2*(t-a)+W
        T0=-J*chi/2*PR.one;T1=(2*L4(t)).rem(P)/chi
        Nr=N.rem(P);M=2*Nr/chi
        c0,c1=co(Nr,0),co(Nr,1)
        norm=c0*c0-co(P,1)*c0*c1+co(P,0)*c1*c1
        guards.extend((W,W-1,chi,at(P,d),at(P,b),norm))
        A0=T0+(-J/2-at(T0,a))/W*P
        A1=T1+(-J*ra-at(T1,a))/W*P
    Mh=at(M,b);Nb=at(N,b)
    guards.append(Mh)
    assert all(guards)
    true=tuple(fl(x.numer) for x in guards)
    def trace(A,Mscaled):
        D3=f*A+D*Mscaled
        return ((10-5*m/3)*co(D3,3)+(10-10*m/9)*co(D3,1)/m**2
          -35*((6-m)*co(A,0)+m*m*(6-5*m/3)*co(A,2))/(12*m**4))
    # Scalar affine rows for graph b, U at b, U at the missing D d, trace.
    aff=((-2*Nb,Mh),(at(A0,b)-2*L4(b),at(A1,b)+J/2),
         (at(A0,d)-L4(d)/rd,at(A1,d)+J*rd),(trace(A0,PR.zero),trace(A1,M)))
    safe(true,(*guards,*M.values(),*A0.values(),*A1.values(),*N.values(),*(z for r in aff for z in r)))
    eq=[]
    for j,k in [(0,3),(0,1),(0,2),(1,3),(2,3),(1,2)]:
        r0,r1=aff[j];s0,s1=aff[k]
        c=r0*s1-r1*s0
        if c:
            safe(true,(c,))
            eq.append(((j,k),strip(fl(c.numer),true)))
    return eq,true,tuple(z for z in true if deg(z)[1]==0), (d,f,D,N,J,A0,A1,M,aff)

def main():
    quartic=fmpq_poly([-4,-16,16,-6,1])
    for lf,lr in product(('A','S'),repeat=2):
        eq,gu,gh,*_=setup(lf,lr)
        dd=dict(eq)
        if lf=='A':
            values=(147,146,164) if lr=='A' else (144,108,163)
            p=None
            for (j,k),want in zip((((0,1),(1,3)),((0,1),(1,2)),((0,3),(0,1))),values):
                assert max(deg(dd[j])[1],deg(dd[k])[1])>0
                q=hp(strip(dd[j].resultant(dd[k],'u'),gh))
                assert q.degree()==want
                p=q if p is None else p.gcd(q)
            assert p.degree()==0
            print('front arithmetic, rear',lr,'h projections',values,'unit gcd',flush=True)
            continue
        # Two polynomials both independent of u have a vacuous nominal resultant.
        # Take the actual necessary h equations directly instead.
        p=None;d0=[]
        for i,q in eq:
            if deg(q)[1]:continue
            f=hp(strip(q,gh));d0.append(f.degree())
            p=f if p is None else p.gcd(f)
        assert d0==([5,16,12] if lr=='A' else [4,15,8])
        assert p==quartic*(fmpq_poly([-1,1]) if lr=='A' else 1)
        assert sorted((f.degree(),e) for f,e in p.factor()[1])==([(1,1),(4,1)] if lr=='A' else [(4,1)])
        for f,e in p.factor()[1]:
            hh=symbols('hh')
            K=QQ.alg_field_from_poly(Poly(sum(hh**i*QQ.to_sympy(QQ.convert(f[i]))
                  for i in range(len(f))),hh,domain=QQ))
            R,U=ring('U',K);eta=K.unit
            xp=[eta**i for i in range(1+max(deg(a0)[0] for _,a0 in eq))]
            def ev(q):
                d0={}
                for (i,j),c in q.to_dict().items():d0[j,]=d0.get((j,),K.zero)+K.convert(QQ.convert(c))*xp[i]
                return R.from_dict({i:x for i,x in d0.items() if x})
            g=R.zero
            for i,q in eq:g=g.gcd(ev(q))
            assert g.degree()==0
            print('front star, rear',lr,'exact h field degree',f.degree(),'unit star-product gcd',flush=True)
    print('every oriented D/S (1,2) literal phase excluded over characteristic zero')

if __name__=="__main__":
    main()
