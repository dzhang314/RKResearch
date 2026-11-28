"""Literal physical rows 2--5: signed homogeneous amplitude, no T(c5) pivot."""
from itertools import permutations

def comp(F,X):
    v=X*0
    for a in reversed(F.coeffs()):v=v*X+a
    return v

def W_read(F,P):
    val=[0]*F.degree()
    for n in range(1,F.degree()+1):
        for j in range(n):val[n-1-j]+=F[n]/(j+1)
    return P(val)

def signed_fifth(K,P,g0,eta,V,F,D,s,A,B,m,ha,hb,hs):
    Y=P.gen();W=comp(W_read(D,P),g0*Y)
    amplitude=V*g0*(B-A)*eta*comp(F,g0*Y)/2800
    def moments(Y,H,D):
        return ((Y-1)*D-2*H,(Y**2/2-Y)*D-2*H,(Y**3/3-Y**2)*D-4*H/3)
    p0,p1,p2=moments(s,hs,K(1))
    aa=(B*p0-p1)/(B-A);bb=p0-aa
    assert aa*A*A+bb*B*B==p2
    def row(Y,H,C,D):
        return H,Y*H,H+C,Y**3-Y**4/4+2*H+D
    rows=[
        row(A,ha,K(0),K(0)),
        row(B,hb,m*ha,m*A**3),
        row(s,hs,aa*ha+bb*hb,aa*A**3+bb*B**3)
    ]
    E3=(Y-A)*(Y-B)*(Y-s)
    I=P(0)
    for i,z in enumerate((A,B,s)):
        Z=P(1)
        for j,w in enumerate((A,B,s)):
            if i!=j:Z*=(Y-w)/(z-w)
        I+=(ha,hb,hs)[i]*Z
    cU=Y**3-E3
    assert cU.degree()<=2 and I.degree()<=2
    M=moments(Y,amplitude,W)
    J=lambda c:sum(c[i]*M[i] for i in range(3))
    row5=(amplitude,Y*amplitude,amplitude+J(I),(Y**3-Y**4/4)*W+2*amplitude+J(cU))
    out=P(0)
    for idx in permutations(range(4)):
        sign=(-1)**sum(idx[i]>idx[j] for i in range(4) for j in range(i+1,4))
        out+=sign*rows[0][idx[0]]*rows[1][idx[1]]*rows[2][idx[2]]*row5[idx[3]]
    out,r=divmod(out,E3)
    assert not r and out.degree()<=8
    return out
