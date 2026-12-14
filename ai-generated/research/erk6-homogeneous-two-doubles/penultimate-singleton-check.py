# Run in the same Python namespace after the consecutive-repeat checker,
# which supplies field, quadratic, nodes, pair_data, value and symbol x.
a,u,Z=s.symbols("a u Z")
D=10*x*x-12*x+3
S=(12*x*x-15*x+4)/D
T=(15*x*x-20*x+6)/(5*D)
D4=50*x**4-120*x**3+105*x**2-40*x+6
P4=50*x**4-40*x**3-25*x*x+30*x-6
P8=20000*x**8-68000*x**7+80000*x**6-21000*x**5-35950*x**4+37860*x**3-15795*x*x+3132*x-243
P14=(10000000*x**14-72000000*x**13+223900000*x**12-380580000*x**11
     +345500000*x**10-61811000*x**9-259104500*x**8+380659800*x**7-294284700*x**6
     +148862550*x**5-51659595*x**4+12255750*x**3-1906821*x*x+175770*x-7290)
M=s.cancel(5*D*(a*a-S*a+T))
for power,res in [
        (1,-5*(x-1)**2*D**2*D4*P4*P8),
        (2,-25*(x-1)**2*D**4*D4*P14)]:
    E0=s.expand((1-x*Z)**2*(1-(S-a)*Z)**power)
    Q=s.expand(sum(s.Rational(720,factorial(j))*E0.coeff(Z,6-j)
                   *s.prod(u+h for h in range(2,j)) for j in range(2,7)))
    N=s.cancel(D**power*(1-a)**4*Q.subs(u,(x-a)/(1-a)))
    assert s.expand(s.resultant(M,N,a)-res)==0

def mul(A,B,K):
    C=[K(0)]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): C[i+j]=C[i+j]+a*b
    return C
def Qall(K,cs):
    E0=[K(1)]
    for t in cs: E0=mul(E0,[K(1),-t],K)
    E0 += [K(0)]*(5-len(E0))
    Q=[K(0)]*5
    for j in range(2,7):
        v=[K(720)/factorial(j)*E0[6-j]]
        for i in range(2,j): v=mul(v,[K(i),K(1)],K)
        for i,w in enumerate(v): Q[i]=Q[i]+w
    return Q
def cubic_res(A,k,f3,u,v,w,G,H,J,a53):
    y32=G*u/(A*(A-u))
    y42=J*u/(A*(A-u))+H*((v-G)/A+G/(A-u))/(A-v)
    return k*u*G*H*(f3-a53*y32/(A-v))-y42/(A-w)

for PP,p,power in ((P4,11,1),(P8,61,1),(P14,47,2)):
    assert s.Poly(PP,x,domain=s.ZZ).content()==1
    K=field(PP,p); X,S0,T0=nodes(K); E=quadratic(K,S0,T0)
    AA,BB=E(0,1),E(S0,-1)
    tail=value(E,Qall(E,[E(X),E(X)]+[BB]*power),(E(X)-AA)/(1-AA))
    A=-tail.a/tail.b; B=S0-A
    assert not (A*A-S0*A+T0)
    Q=Qall(K,[X,X]+[B]*power)
    h=[K(1)]
    for i in range(1,5): h.append(Q[i]/Q[0]-((1-A)/(A-X))*h[i-1])
    assert not h[4]
    f3=h[2]+h[3]
    m,W=pair_data(X,B,A)
    def w(a,b):return W(a,b,2,3) if power==1 else W(a,b,0,3)
    d,b=(K(0),B) if power==1 else (B,K(0))
    i_b=2 if power==1 else 0
    k=720*m[3]*(1-A); Ta=w(1,3)-m[3]*(1-A)
    rho_b=b-d; rho_x=X-d; rho_a=A-d
    C=rho_a*rho_x*(1-A)*(w(i_b,3)*rho_b+Ta*rho_x)
    wanted=(K(1)/2-d)**3/6
    U=(wanted-C)/(rho_b*rho_x*(rho_a*Ta+rho_x*w(1,1)))
    def cp(v):return C+v*rho_b*rho_x*(rho_a*w(i_b,3)+rho_x*(w(i_b,1)-m[i_b]*v))-wanted
    if power==1:
        W00=w(0,0)
        # Second 0 stage 3; first x either stage 2 or stage 4.
        assert cp(B-w(0,2)/m[2])
        assert w(0,2)-m[2]*B+W00
        # Second 0 stage 4; first x stage 3.
        J=(w(0,2)-m[2]*B)/W00
        assert cubic_res(A,k,f3,B,X,K(0),U,-1-J,J,Ta/m[3])
        # Second 0 stage 4; first x stage 2.
        p2=-m[2]*B*X*X; p1=B*X*(A*w(2,3)+X*w(2,1)); p0=C-wanted
        F=quadratic(K,-p1/p2,p0/p2); G=F(0,1)
        H=(F(w(0,2))-F(m[2])*(F(B)-G))/F(W00); J=-1-H
        r=cubic_res(F(A),F(k),F(f3),F(X),F(B),F(0),G,H,J,F(w(2,3)/m[3]))
        assert r.norm()
        print("origin double",s.degree(PP,x),p,"four contradictions",flush=True)
    else:
        Wdd=w(2,2)
        Dcol=w(1,2)-m[2]*(1-B)+Wdd+w(2,3)
        assert U-X                 # First x at stage 2.
        assert Dcol                # First x at stage 4.
        # First x at stage 3, early order d,x,d.
        assert cubic_res(A,k,f3,B,X,B,X-U,Dcol/Wdd,K(1),Ta/m[3])
        print("nonzero double",s.degree(PP,x),p,"three contradictions",flush=True)
