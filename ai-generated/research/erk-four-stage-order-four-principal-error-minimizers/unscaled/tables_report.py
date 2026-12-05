#!/usr/bin/env python3
"""Tabulate optimizers (decimal display) and exact classical/3/8 comparisons."""
import sympy as S
from exact_norms import U,V,W,Q
F=S.Rational
def table(u,v):
    D=3-4*(u+v)+6*u*v;d=v*(v-u)/(2-4*u);d4=(3-4*v)*(1-u)/(2*D)
    b4=D/(12*(1-u)*(1-v));b3=(2*u-1)/(12*v*(v-u)*(v-1));b2=(2*v-1)/(12*u*(u-v)*(u-1));b1=1-b2-b3-b4
    a32=d/u;a43=1/(24*b4*d);a42=(d4-a43*v)/u
    A=S.Matrix([[0,0,0,0],[u,0,0,0],[v-a32,a32,0,0],[1-a42-a43,a42,a43,0]])
    return A,S.Matrix([[b1,b2,b3,b4]])
def compare(label,A,b):
    c=A*S.ones(4,1);C=S.diag(*c);powc=lambda n:c.applyfunc(lambda z:z**n);sq=lambda v:v.applyfunc(lambda z:z*z)
    pairs=[(120,A**3*c),(30,C*A**2*c),(60,A**2*powc(2)),(15,C*A*powc(2)),(40,A*C*A*c),(10,C**2*A*c),(20,A*powc(3)),(5,powc(4)),(20,sq(A*c))]
    r=[S.expand(k*(b*x)[0]-1)for k,x in pairs]
    L1=sum(abs(x)for x in r);L2sq=sum(x*x for x in r)
    print(label,'U,V',S.N((5*c[1]-2)/2,20),S.N((5*c[2]-3)/3,20))
    print('A strict lower coefficients',*[S.N(A[i,j],17)for i in range(4)for j in range(i)])
    print('b',*[S.N(x,17)for x in b])
    print('signed grade-five residuals',*[S.N(x,17)for x in r])
    print('L1,L2sq,L2,lex',S.N(L1,20),S.N(L2sq,20),S.N(S.sqrt(L2sq),20),[S.N(x,16)for x in sorted(map(abs,r),reverse=True)])
    if all(x.is_Rational for x in r):print('exact L1,L2sq',L1,L2sq)
def main():
    A=S.Matrix([[0,0,0,0],[F(1,2),0,0,0],[0,F(1,2),0,0],[0,0,1,0]])
    compare('Classical RK4',A,S.Matrix([[F(1,6),F(1,3),F(1,3),F(1,6)]]))
    A=S.Matrix([[0,0,0,0],[F(1,3),0,0,0],[-F(1,3),1,0,0],[1,-1,1,0]])
    compare('3/8 rule',A,S.Matrix([[F(1,8),F(3,8),F(3,8),F(1,8)]]))
    m=S.Float('0.103283045494292446271911653158',30)
    opts=[('lexicographic minimax',-m,(2-17*m)/(3+12*m)),('L1',-S.Float('0.0011927131184133353448841043104766357',35),S.Integer(0)),
      ('L2',-S.Float('0.05768361054015986153099314059147299265176',40),-S.Float('0.01475405589717396413276012891955514284083',40))]
    for label,u,v in opts:compare(label,*table(2*(1+u)/5,3*(1+v)/5))
if __name__=='__main__':main()
