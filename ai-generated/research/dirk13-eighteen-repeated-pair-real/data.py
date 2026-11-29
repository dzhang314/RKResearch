import sympy as S
Q=S.Rational; X,k=S.symbols('X k')
r,u,z=Q(7,5),Q(14,11),-Q(3,10); g1,g2=Q(1,6),-Q(1,6); de=g2-g1; la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1)); hd=de*(r-Q(1,2))/la
hu=S.cancel(u**3*(2*r-1)*(5*r*u-10*r-3*u*u+5*u)/(36*(r-1)*(4*r*r*u+r*r-13*r*u+r+4*u)))
assert u==-(r*r+r)/(r*r-4*r+1)

Y0=[Q(0),Q(1),r,Q(1),u,z]; G0=[Q(0),g1,Q(0),g2,Q(0),Q(0)]; H0=[Q(0),Q(0),hr,hd,hu,k]
rows=[[Q(0)]*6 for _ in range(6)];rows[1][1]=Q(1,2);rows[2][1]=6*hr;rows[2][2]=r/2-6*hr/r
Td=Q(1,2)-de/(r-1); Tr=de/(r*(r-1)); d2=(g2/2+hd-g1*Td)/de
rows[3][1:4]=[Td-d2,Tr,d2]
for j in range(1,4):rows[j][0]=Y0[j]-sum(rows[j][1:])
act=lambda v,w: S.expand(sum(x*y for x,y in zip(v,w)))
B=S.interpolate([(Y0[i],(act(rows[i],[a**4 for a in Y0])-Y0[i]**5/5-Q(9,5)*G0[i])/H0[i]) for i in [2,3]],X)
VQ=S.interpolate([(Y0[i],act(rows[i],H0)/H0[i]) for i in [2,3]],X)
for i,t,h in [(4,u,hu),(5,z,k)]:
    nodes=[Q(1),r,u] if i==4 else [Q(1),r,u,z]
    b=[t*t/2,t**3/3,t**4/4+la*h]
    if i==5:b.append(t**5/5+B.subs(X,t)*h)
    s=S.Matrix([[a**j for a in nodes] for j in range(1,len(nodes)+1)]).inv()*S.Matrix(b)
    rep=(h-g1*s[0])/de
    rows[i][1:i+1]=[s[0]-rep,s[1],rep,*s[2:]]
    rows[i][0]=t-sum(rows[i][1:]);rows[i]=list(map(S.expand,rows[i]))
F=S.Poly(S.fraction(S.cancel(act(rows[5],H0)-k*VQ.subs(X,z)))[0],k,domain=S.QQ).primitive()[1]
assert F.degree()==2 and F.is_irreducible
jz=S.CRootOf(F.as_expr(),0)
assert F.count_roots(Q('-1.9428601'),Q('-1.9428597'))==1 and F.count_roots(-S.oo,Q('-1.9428601'))==0
for i,(t,g,h) in enumerate(zip(Y0,G0,H0)):
    tg=[t,t*t/2,t**3/3+g,t**4/4+Q(3,2)*g+la*h,t**5/5+Q(9,5)*g+h*B.subs(X,t)]
    for m,c1 in enumerate(tg):assert not S.rem(act(rows[i],[s**m for s in Y0])-c1,F.as_expr(),k)
    assert not S.rem(act(rows[i],G0)-g/2-h,F.as_expr(),k)
    assert not S.rem(act(rows[i],H0)-h*VQ.subs(X,t),F.as_expr(),k)
assert F.as_expr()==22702080000*k**2+44209625600*k+199463751
for i in [0,1]:
    t,g=Y0[i],G0[i]
    assert act(rows[i],[y**5 for y in Y0])==t**6/6+2*g
    assert act(rows[i],[y*h for y,h in zip(Y0,H0)])==0
K=S.QQ.algebraic_field(jz); Kn=K.convert
PX=lambda a:S.Poly(a,X,domain=K)
K1=PX(X); M=PX(X*S.prod(X-a for a in [Q(1),r,u,z]));Kap=-hd/de
IV=[2,3,4,5]
C=PX(S.interpolate([(Y0[i],((act(rows[i],[a**5 for a in Y0])-Y0[i]**6/6-2*G0[i])/H0[i]).subs(k,jz)) for i in IV],X))
R=PX(S.interpolate([(Y0[i],(act(rows[i],[a*b for a,b in zip(Y0,H0)])/H0[i]).subs(k,jz)) for i in IV],X))
P=PX(S.interpolate(list(zip([Q(0),Q(1),r,u,z],[Q(0),Kap*g1,hr,hu,jz])),X))
B,VQ=PX(B),PX(VQ)

def T(p):return PX(la*p.nth(3))+B.mul_ground(p.nth(4))+C.mul_ground(p.nth(5))
I=(K1*P).integrate()-K1*P.integrate()
A=T(K1*P)-K1*T(P)+(K1-1).mul_ground(Kap)+K1*VQ-R
J=P.integrate(); JM=M.integrate(); LL=T(P)-VQ-Kap; KM=T(M)
Qp=-I-P*A
Full=M*A*A*J+Qp*A*JM-M*I*A*LL-I*Qp*KM
# Cross-multiplication leaves an exact square in the quadratic field.
q5=PX(X**2+X*(639723378496*jz/104129066587+Q(19331042761861,15619359988050))
       -Q(589862855667,371889523525)-100172076672*jz/14875580941)
base=PX(X**4*S.prod((X-a)**2 for a in [Q(1),r,u,z]))*q5**2
assert Full.degree()==16 and Full.LC()!=0 and Full==base.mul_ground(Full.LC())
# Replay uses exact smaller radicals for jz and the fifth proper site.
