#!/usr/bin/env python3
from arithmetic_fast import *
def make():
    x=a+u;z=a+2*u
    T=interp((a,x,z),(Rat(1)/2,kap(u)/2,q(u)/2))
    F=interp((a,x,z),(2*l4(a),2*l4(x)/kap(u),2*l4(z)/q(u)))
    P=mul(mul([-a,Rat(1)],[-x,Rat(1)]),[-z,Rat(1)])
    Q,R=divide(add(L4,scal(mul(F,T),-1)),P)
    assert not R and len(Q)==2
    return Q,T,F
if __name__=='__main__':
    E,T,F=make()
    print('pure factor',[(deg(f.n),deg(f.d),[(deg(g),e) for g,e in f.n.factor()[1]]) for f in E])
    k=ev(E,b)
    print('pure b root guard',deg(k.n),deg(k.d),[(deg(g),e) for g,e in k.n.factor()[1]])
    for j,x in enumerate(E):print(' coefficient',j,'numerator',x.n,'denominator',x.d)
