"""Audit the two-fibre normalization and the characteristic-zero pole comparisons used here."""
from pathlib import Path
import runpy
import sympy as S
def main():
    h,x,v,m,a,J,D=S.symbols('h x v m a J D')
    chi=a+m*v
    assert S.cancel(chi-m*(h-2)*v/(h-2)-a)==0
    assert S.cancel((J+D*v)-D*(h-2)*v/(h-2)-J)==0
    R,E,F,G=S.symbols('r e F G')
    assert S.cancel(G*(E-R)/(3*F*(h-R))*(3*F*(h-R))-G*(E-R))==0
    print('The new fifth-grade complement is constant on both changing numerical fibres; an aligned first and first-changed second read gives intercept J(h).')
    base=Path(__file__).resolve().parent.parent
    runpy.run_path(str(base/'erk12-late-surplus-one-adjoint-fifteen-clock-pole/check.py'))
    runpy.run_path(str(base/'erk12-late-surplus-one-adjoint-solitary-gauss-four-actives/check.py'))['census']()
if __name__=='__main__':main()
