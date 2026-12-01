"""Independent six-row Jacobi/cardinal contact matrix."""
import sympy as s

# J_n monic for the exact pairing ∫_0^1 Y f(Y)g(Y) dY.
def compose_data():
 F=s.Rational
 J=[]
 for n in range(4,8):
    M=s.Matrix([[F(1,i+j+2) for i in range(n)] for j in range(n)])
    c=tuple(M.inv()*s.Matrix([-F(1,n+j+2) for j in range(n)]))+(F(1),)
    assert all(sum(c[i]*F(1,i+j+2) for i in range(n+1))==0 for j in range(n))
    J.append(c)
 W=[tuple(sum(c[d]*F(1,d+1-i) for d in range(i+1,len(c)))
          for i in range(len(c)-1)) for c in J]
 return J,W

def matrix(l,h,k,C):
 # Field embedding C for exact rational constants in the ground ring.
 nu=C(s.Rational(2,3))*k
 ys=[(l+1)*h,l*(l+1)*h,l*h,nu*l*h]
 J,W=compose_data()
 def ev(c,y):
    out=C(0)
    for c_ in reversed(c):out=out*y+C(c_)
    return out
 def card(c,y):
    return (1-y)*(C(s.Rational(1,2))-y)*ev(c,y)
 ee=[[ev(j,y) for j in J] for y in ys]
 e1=[(1+l)**3*card(w,ys[1])-(2*l+1)*card(w,ys[2]) for w in W]
 e2=[3*(4+k)*(1+l)**3*(13*l*l+(23+4*k)*l+13)*card(w,ys[1])-
        52*(2*l+1)*(5*l*l+12*l+5)*card(w,ys[3]) for w in W]
 return ee+[e1,e2]

def jacobi_mod(p,k0):
 from flint import nmod_mpoly_ctx
 C=nmod_mpoly_ctx.get(('ell','h'),p)
 l,h=C.gens()
 def f(q):
    q=s.Rational(q)
    return C.constant(int(q.p)*pow(int(q.q),-1,p)%p)
 return matrix(l,h,f(k0),f)
