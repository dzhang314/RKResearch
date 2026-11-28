"""Exact arithmetic rear physical head and signed read model."""
from head_model import C,q,r,g,mul,ev,integ,co,guard,divide,head_reduced,reduce_coef
from functools import lru_cache
from flint import nmod_mpoly_ctx,nmod_poly

u=q  # q already reconstructed in all head coefficients.
@lru_cache(None)
def model():
    K,H,N,f0,f1,gs,abc=head_reduced()
    x=1-g
    c,d=x-g*u,x-2*g*u
    k=1+2*u-u*u
    one=C.constant(1)
    Hr=-2+u+4*u*u-u**3
    Jr=2+3*u-12*u*u+4*u**3
    F=divide(Hr*ev(H,d)+2*Jr*ev(H,c)-k*Jr*ev(H,x),u*u)
    assert co(F,5)==-8*g**4*H[-1]
    D=mul(mul(N,[-x,one]),[c*d,-(c+d),one])
    A=ev(H,r);B=integ(H)
    J=lambda P,j:A*integ(P,j)-B*r**j*ev(P,r)
    h4,h5=J(H,4),J(H,5)
    j0,j1=J(D,0),J(D,1)
    Cut2=D[-1]*h4-H[-1]*j0
    Cut1=D[-2]*h4+D[-1]*h5-H[-2]*j0-H[-1]*j1
    Term=k*ev(N,c)+2*ev(N,x)
    assert co(Term,7)==g**5*N[-1]
    guards=gs[:-1]+(f1,H[-1],N[-1],A,B)
    P=[guard(a,guards) for a in (Cut2,Cut1,F,Term)]
    return K,tuple(a for a,k in P),tuple(k for a,k in P),guards,(H,N,f0,f1)

def to_mod(p,*ps):
    c=nmod_mpoly_ctx.get(("u","r","gamma"),p,ordering="lex")
    return tuple(c.from_dict({m:reduce_coef(z,p) for m,z in a.to_dict().items()}) for a in ps)

def as_gamma(W,p):
    assert W.degrees()[:2]==(0,0)
    a=W.to_dict()
    return nmod_poly([int(a.get((0,0,i),0)) for i in range(W.degrees()[2]+1)],p)
