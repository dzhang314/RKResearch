"""Independent Jacobi two-affine-contact eliminant at the variable horizon."""
from jacobi import compose_data
from nodal import det

def extra(l,h,k,C):
    import sympy as s
    nu=C(s.Rational(2,3))*k
    ys=[(l+1)*h,l*(l+1)*h,l*h,nu*l*h]
    J,W=compose_data()
    def ev(c,y):
        x=C(0)
        for a in reversed(c): x=x*y+C(a)
        return x
    def W0(y):
        return [(1-y)*ev(w,y) for w in W]
    a=[W0(y) for y in ys]
    L1,R1=(1+l)**3,2*l+1
    L2,R2=3*(4+k)*(1+l)**3*(13*l*l+(23+4*k)*l+13),52*(2*l+1)*(5*l*l+12*l+5)
    aa=[L1*c-R1*d for c,d in zip(a[1],a[2],strict=True)]
    ab=[L1*ys[1]*c-R1*ys[2]*d for c,d in zip(a[1],a[2],strict=True)]
    ba=[L2*c-R2*d for c,d in zip(a[1],a[3],strict=True)]
    bb=[L2*ys[1]*c-R2*ys[3]*d for c,d in zip(a[1],a[3],strict=True)]
    evs=[[ev(j,y) for j in J] for y in ys]
    E1,E2,E3=[evs[i]for i in [0,1,2]]
    A,B,C,D=[det([E1,E2,E3,v]) for v in [aa,ab,ba,bb]]
    return C*B-A*D

def mod_extra(p,k):
    import sympy as sy
    from flint import nmod_mpoly_ctx
    ring=nmod_mpoly_ctx.get(('ell','h'),p)
    l,h=ring.gens()
    def C(a):
        q=sy.Rational(a)
        assert int(q.q)%p
        return ring.constant(int(q.p)*pow(int(q.q),-1,p)%p)
    return extra(l,h,C(k),C)
