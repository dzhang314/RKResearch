"""Exact cleared ordinary-adjoint recurrences, including the two top terms."""
import sympy as S

def check():
    k,c,T,D=S.symbols("k c T D")
    m=S.symbols("m0:5")
    q=[m[j+1]-T*m[j]for j in range(4)]
    low=[(j+2)*k*q[j]+m[j+1]for j in range(3)]
    for j in range(2):
        assert S.expand(low[j+1]-T*low[j]-((1+k*(j+3))*q[j+1]-k*T*(j+2)*q[j]))==0
    eliminate=lambda j:k*T*(1+c*(j+2))-c*D*(1+k*(j+3))
    assert S.expand(eliminate(1)-eliminate(0)-k*c*(T-D))==0
    z,J,Dlt=S.symbols("m3 Jsum delta")
    q2,q3=z,(J-T)*z
    v7=20*(-q3/4+J*z/5-Dlt*(-S.Rational(1,4)+S.Rational(1,5)))
    v8=12*(-(q3-D*q2)/3+q3/4-Dlt*(-S.Rational(1,3)+S.Rational(1,4)))
    assert S.expand(v7-((5*T-J)*z+Dlt))==0
    assert S.expand(v8-((4*D+T-J)*z+Dlt))==0
    assert S.expand(v7-v8-4*(T-D)*z)==0
    print("Exact cleared adjacent donor recurrences and both top-term collision identities.")

if __name__=="__main__":check()
