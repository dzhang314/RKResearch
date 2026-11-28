from reg_mod import *
from lost import lost
def candidates(front):
    _,v,par=setup(front)
    (A,B,ha,hb,a,b,c,x,d,k,H4)=setup(front)[0]
    S,E2,U,sa,sb,sc,sx=v
    alpha,beta,Z=par
    P9=coeff(beta,3,2)
    xa,ya=[coeff(sa,3,i) for i in (0,1)]
    xb,yb=[coeff(sb,3,i) for i in (0,1)]
    D6=quo(red(xa*yb-xb*ya),g,2)
    D7,_=lost(front)
    Cprod=red((x-a)*(x-b)*(c-a)*(c-b))
    return P9,D6,D7,Cprod
