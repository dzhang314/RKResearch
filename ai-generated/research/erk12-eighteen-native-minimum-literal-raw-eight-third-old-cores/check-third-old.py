from sympy import expand, symbols

z,u,v,ba,bb,bc,ga,gb,gc,gd,k,x,Hr,Hq,Hp=symbols("z u v ba bb bc ga gb gc gd k x Hr Hq Hp")
rr=gb-x*ga
qMatch=k*bb-gc
rMatch=k*ba-rr
f=ba*Hr+bb*Hq+bc*Hp
F=z*ba*Hr+u*bb*Hq+v*bc*Hp
g=rr*Hr+gc*Hq+gd*Hp
G=z*rr*Hr+u*gc*Hq+v*gd*Hp
assert expand(G-v*g-k*F+v*k*f+(u-v)*Hq*qMatch-(rr-k*ba)*(z-v)*Hr)==0
assert expand(g-k*f+Hr*rMatch+Hq*qMatch-(gd-k*bc)*Hp)==0
for n in range(3):
    assert expand((1+x)*ga*z**n+rr*z**n+gc*u**n+gd*v**n-(ga*z**n+gb*z**n+gc*u**n+gd*v**n))==0
print("third-old adjusted donor comparison and degree-0..2 moment shifts passed")
