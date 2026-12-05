#!/usr/bin/env python3
"""Exact analytic certificates for lexicographic minimax of grade-five defects."""
import sympy as S
from exact_norms import U,V,D,N,Q,W
F=S.Rational
def certify():
    r=F(13,125)
    # Rational feasible upper bound excluding all degenerate cases.
    w= W.subs({U:-r,V:F(7,125)});q=Q.subs({U:-r,V:F(7,125)})
    assert (w,q)==(-F(24283,234375),F(3677261,36367364))
    assert max(abs(w),abs(q),r,F(7,125))==r
    print('rational feasible U,V',-r,F(7,125),'W,Q',w,q,'maximum',r)
    # Partial fraction and derivative signs.
    u,v,a,w=S.symbols('u v a w',real=True);D1=3-4*(u+v)+6*u*v
    q0=S.cancel(Q.subs({U:(5*u-2)/2,V:(5*v-3)/3}))
    assert S.cancel(q0-(F(5,6)/(1-v)*(v*(v-u)/(2-4*u)+(3-4*v)**2*(1-u)/(2*D1))-1))==0
    assert S.cancel(S.diff(q0,u)-F(5,6)/(1-v)*(2*v-1)*(2*v/(2-4*u)**2-(3-4*v)**2/(2*D1**2)))==0
    assert S.expand(D1-(1-2*u)*(3-4*v)-2*u*(1-v))==0
    # For 1/3<=u<1/2, 1/2<v<3/4, D1>=2(1-2u)(3-4v);
    # this makes the displayed u derivative strictly positive.
    qa=S.cancel(q0.subs({u:(1-a)/2,v:1-w}));da=(1+3*a)*w-a
    pa=(-7*a*a+6*a-15)/(24*a*(3*a+1))+5*w/(12*a)+5*(a-1)**2*(a+1)/(24*a*(3*a+1)*da)
    assert S.cancel(qa-pa)==0
    assert S.cancel(S.diff(q0,v)-F(5,12)/(1-2*u)*(4*u*u*(1-u)-D1**2)/D1**2)==0
    ulo,uhi=F(2,5)*(1-r),F(2,5)*(1+r)
    vlo,vhi=F(3,5)*(1-r),F(3,5)*(1+r)
    assert F(1,3)<ulo<uhi<F(1,2) and F(1,2)<vlo<vhi<F(2,3)
    # D1 decreases in both coordinates; u²(1-u) increases.
    dmax=D1.subs({u:ulo,v:vlo});margin=4*ulo*ulo*(1-ulo)-dmax*dmax
    assert margin==F(367515319,152587890625)>0
    print('derivative monotonicity box',ulo,uhi,vlo,vhi,'D max',dmax,'Q_v margin',margin)
    m=S.symbols('m',real=True);v0=(2-17*m)/(3+12*m)
    assert S.cancel(W.subs({U:-m,V:v0})+m)==0
    assert S.cancel(S.diff(v0,m)+75/(3+12*m)**2)==0
    P=8448*m**5+10976*m**4-2164*m**3-944*m**2+611*m-52
    assert S.cancel(Q.subs({U:-m,V:v0})-m+P/(12*(4*m+1)**2*(44*m*m+32*m-1)))==0
    lower=F(103,1000);upper=r
    assert P.subs(m,lower)<0<P.subs(m,upper)
    assert 12*lower**2+20*lower-2>0 and 44*lower**2+32*lower-1>0
    assert v0.subs(m,upper)>upper/4 and v0.subs(m,lower)<lower
    # Strict decrease Q(-m,v0(m))-m wherever 0<=v0<=m in the box;
    # other m prohibited by W constraint. Sign bracket certifies unique root.
    lo=F(1032830454942924462719116,10**25)
    hi=F(1032830454942924462719117,10**25)
    assert lower<lo<hi<upper and P.subs(m,lo)<0<P.subs(m,hi)
    print('lexicographic residual minimum quintic',P,'isolating interval',lo,hi)
    root=S.CRootOf(P,2) # three real roots; unique root in bracket.
    # This root index is used only for numerical display.
    print('m numerical',S.N(root,30),'V numerical',S.N(v0.subs(m,root),30))
if __name__=='__main__':certify()
