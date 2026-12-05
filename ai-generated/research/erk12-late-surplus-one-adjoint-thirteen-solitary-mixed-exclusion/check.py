"""Local basis and dirty-status cancellation; then replay the already pinned scale elimination."""
from pathlib import Path
import runpy
import sympy as S
def main():
    f,v,w,a,b,c,M,D,T=S.symbols('f v w a b c M D T');d=-f*f/2
    assert S.factor(S.Matrix([[1,d,0],[1,0,v],[1,0,w]]).det()-d*(v-w))==0
    # Classes are dirty, clean/first, clean/second. The clean/second weight is T.
    cut=M-D-T
    Y=lambda q,h:a+b*q+c*h
    total=D*Y(d,0)+cut*Y(0,v)+T*Y(0,w)
    assert S.expand(total-(a*M+b*d*D+c*(v*cut+w*T)))==0
    # A truly marked clean quadrature must subtract only the dirty incidence, not all of fibre f.
    assert S.expand((D+cut+T)*f**5-D*f**5-(cut+T)*f**5)==0
    print('Mixed/doubled local basis determinant and scalar, marked and polynomial dirty-status separation checked symbolically.')
    base=Path(__file__).resolve().parent.parent
    runpy.run_path(str(base/'erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/check.py'))['main']()
if __name__=='__main__':main()
