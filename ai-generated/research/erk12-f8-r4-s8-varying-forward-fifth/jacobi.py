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
