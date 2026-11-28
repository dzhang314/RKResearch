"""Symmetric head-pair bridge for the actual lost coefficient in the sixth read."""
from base_model import *
from fifth_graph import geometry,cz
from itertools import combinations
from flint import fmpq_poly

I=4; X=s; z=r
def dt(A,i):
    q=zero
    for es,v in A.to_dict().items():
        if es[i]:
            n=es[i]; es=es[:i]+(n-1,)+es[i+1:]
            q+=C.from_dict({es:n*v})
    return q
def prod(seq):
    F=one
    for a in seq:F=red(F*a)
    return F
def scale(F,S):return red(F*S)
def expr(F):
    return C.from_dict({e[:5]:v for e,v in F.to_dict().items()})
def xquot(P,Q0):
    assert coeff(Q0,I,Q0.degrees()[I])==1
    B=zero
    while P and P.degrees()[I]>=Q0.degrees()[I]:
        a=P.degrees()[I]; j=a-Q0.degrees()[I]
        r0=coeff(P,I,a)*X**j
        B+=r0;P=red(P-r0*Q0)
    return B,P
def prem(P0,Q0,N=None):
    # lead^N * P0 mod Q0. N also coherent across pencils.
    d=Q0.degrees()[I]
    e=coeff(Q0,I,d)
    P=P0;n=0
    while P and P.degrees()[I]>=d:
        a=P.degrees()[I];j=a-d
        P=red(e*P-coeff(P,I,a)*X**j*Q0)
        n+=1
    if N is not None:
        assert n<=N
        if n<N:P=red(e**(N-n)*P)
    return P
def gdiv(A,B):
    d=B.degrees()[2]; v=coeff(B,2,d); vv=inv_constant(v)
    U=zero
    while A and A.degrees()[2]>=d:
        i=A.degrees()[2]; C0=coeff(A,2,i)*vv*g**(i-d)
        C0=red(C0); U+=C0
        A=red(A-C0*B)
    return U,A

def defl(F,gs):
    ee=[]
    for U in gs:
        if not F:
            assert False,'zero parent before deflation'
        e=0
        while F.degrees()[2]>=U.degrees()[2]:
            D,Y=gdiv(F,U)
            if Y:break
            assert red(D*U)==F
            F=D;e+=1
        ee.append(e)
    return F,tuple(ee)

def gauge():
    (_,rest)=geometry('star')
    D,L=rest[6],rest[9]
    d0,d1,d2=map(expr,(cz(D,4,i) for i in range(3)))
    l0,l1=map(expr,(cz(L,5,i) for i in range(2)))
    e0=red(d0-Q(9,8)*l1)
    assert d2==red(g**4+l1/8)
    E=X*X-4*g*X+2*g*g
    K= -X**3+9*g*X*X-18*g*g*X+6*g**3
    Qh=d2*X*X+g*d1*X+g*g*e0
    a1=g*d1; a0=g*g*e0
    return d2,e0,l0,l1,E,K,Qh,a1,a0

@lru_cache(None)
def build():
    d2,e0,l0,l1,E,K,Qh,a1,a0=gauge()
    x=1-g;c=red(x-g*u); k=red(1+2*u-u*u)
    L4x=ev(L4,X);L3x=ev(L3,X)
    E_x,E_c=at(E,I,x),at(E,I,c)
    # V_i vector of K² times E-basis mole. U/V have the same denominator d2^7.
    # Taking differences removes any need to invert a partial meromorphic shape.
    V0=prem(K*K,Qh,7);V1=prem(X*K*K,Qh,7)
    v00,v10=coeff(V0,I,0),coeff(V0,I,1)
    v01,v11=coeff(V1,I,0),coeff(V1,I,1)
    HV=red(v00*v11-v01*v10)
    print('head determinant raw',HV.degrees()[2:],flush=True)
    # This det may have a gamma/d2 scale, but never remove a non-unit denominator.
    # Make a smaller adjugate inverse by dividing a common exactly verified power first.
    rows=[[],[],[],[],[]]
    f_and_r=[]
    for F0 in (X*L4x,-L4x,L3x):
        S=red(F0);SX=at(S,I,x);SC=at(S,I,c)
        U=xquot(2*(X-3*g)*S,E)[1]
        ux=at(U,I,x)
        F=red(E_x*U+(z*SX-ux)*E) # F=g E_x T, z=g*T(x)/S(x)
        a_n=red(k*at(F,I,c)-2*E_x*z*SC)
        LJ,M=xquot(red(K*F-8*g**4*E_x*S),E)
        assert not M
        B=prem(LJ,Qh,2)
        rows[0].append(a_n)
        for j in (0,1):rows[j+1].append(coeff(B,I,j))
        # Dt := (gT)^2 ell4 + S R; actual R is polynomial cubic.
        R0=xquot(-4*(X-3*g)**2*S*L4x,E)[1]
        A,Y0=xquot(red(K*K*R0+64*g**8*S*L4x),E)
        assert not Y0
        rhs=-prem(A,Qh,7)
        b0,b1=coeff(rhs,I,0),coeff(rhs,I,1)
        n0=red(b0*v11-b1*v01);n1=red(v00*b1-v10*b0)
        HR=red(HV*R0+E*(n0+n1*X))
        # HR=HV R.  Both rear rows are linear in shape for fixed z.
        rx=red(at(HR,I,x)+HV*z*z*SX*at(L4x,I,x))
        rc=red(k*k*at(HR,I,c)+4*HV*z*z*SC*at(L4x,I,c))
        rows[3].append(rx);rows[4].append(rc)
        f_and_r.append((S,F,HR,R0))
    print('raw rows entry degrees gamma,z',[[f.degrees()[2:4] for f in row] for row in rows],flush=True)
    # Physical units, including actual H4(s),H4(y), actual nongeneric D and E.
    Hunit=red(HV)
    # Strip exact d2 and pure gamma from the convenient H determinant guard.
    Hunit,ee=defl(Hunit,(g,d2))
    print('HV defl gamma,d2',ee,Hunit.degrees()[2:],flush=True)
    G=red(a1*a1-4*d2*a0)  # true s != y
    # Resultant of E and Qh via exact reduction down to affine in the E2 quotient.
    W=xquot(Qh,E)[1]
    e_l,e_r=coeff(W,I,1),coeff(W,I,0)
    VE=red(e_r**2+4*g*e_r*e_l+2*g*g*e_l*e_l)
    VE,vg=defl(VE,(g,))
    Gauss=xquot(L4x,E)[1]
    gl,gr=coeff(Gauss,I,1),coeff(Gauss,I,0)
    Gaus=red(gr**2+4*g*gr*gl+2*g*g*gl*gl)
    D=red(a1*a1-4*d2*a0)
    D,df=defl(D,(g,))
    gs=(g,d2,e0,l1,l0+7*l1,Hunit,VE,D,Gaus,E_x,E_c,at(Qh,I,x),at(Qh,I,c))
    names=('g','d2','e0_UNGUARDED','ell1','E_constant','H_at_s_y','E_shell','s-y','Gauss_early','E_x','E_c','Q_x','Q_c')
    gs,names=tuple(v for i,v in enumerate(gs) if i!=2),tuple(v for i,v in enumerate(names) if i!=2)
    return rows,gs,names,HV,f_and_r

def minor(rows,it):
    A,B,D=[rows[i] for i in it]
    return red(sum(((A[i]*B[j]-A[j]*B[i])*D[k] for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),zero))
def divrows(rows,gs,names):
    for i,row in enumerate(rows):
        for f in row:
            assert f
        for w,name in zip(gs,names):
            e=0
            while True:
                ds=[gdiv(f,w) for f in row]
                if any(v for t,v in ds):break
                row=[t for t,v in ds];e+=1
            if e:print('common row',i,name,e,flush=True)
        rows[i]=row
    return rows

def polynomial_modes(subs=(0,1,2,3,4)):
    rows,gs,names,*deps=build()
    rows=divrows(rows,gs,names)
    allm={}
    for I0 in combinations(subs,3):
        F=minor(rows,I0)
        if not F:
            print('structurally zero',I0,flush=True);continue
        N,ee=defl(F,gs)
        assert N.degrees()[I]==0
        print('minor',I0,'gamma/z',F.degrees()[2:4],N.degrees()[2:4], dict((n,e) for n,e in zip(names,ee) if e),flush=True)
        allm[I0]=N
    return allm,deps
if __name__=='__main__':polynomial_modes()
