"""Fixed D_h loss: true δ-rescaled cubic head, rear and literal sixth."""
from dh_probe import *
from recover import recover,nodal_matrix

VECTORS=[]

def det(A,K):
    if len(A)==1:return A[0][0]
    return sum(((-1)**j*a*det([[row[i] for i in range(len(A)) if i!=j] for row in A[1:]],K)
                for j,a in enumerate(A[0])),K(0))
def kernel_line(A,K,n):
    r,rows,_=rank(A,K,n)
    if r!=n-1:return r,None
    M=[A[j] for j in rows]
    w=[(-1)**k*det([[row[i] for i in range(n) if i!=k] for row in M],K) for k in range(n)]
    assert any(v!=0 for v in w)
    assert all(sum((a*b for a,b in zip(row,w)),K(0))==0 for row in A)
    return r,w

def field(fib):
    p,u0,K,FP,g0,th,z0,fp,e0,e1,e2=fib
    fz=frame(p,u0,g0,th,z0,K,FP)
    X=FP.gen();V=X/g0
    x=1-g0;c=x-g0*K(u0);k=K(1+2*u0-u0*u0)
    assert g0!=0 and k!=0 and z0!=0
    d2,d1,d0,l0,l1,B0,K0,Qh,*_=gauge()
    d=fz(d2)[0]
    assert d!=0
    Qp=fz(Qh)
    B=fz(B0);N4=B*Qp/d
    assert polynomial_at_field(B,x)!=0 and polynomial_at_field(B,c)!=0
    L4p=fz(ev(L4,s));L3p=fz(ev(L3,s))
    L=fz(l0)[0]+fz(l1)[0]*V
    H=(-V**3+9*V*V-18*V+6)/8
    hh,Hi,_=H.xgcd(N4)
    assert hh==1 and (H*Hi)%N4==1
    De=(g0*g0*fz(d0)[0]-th)/(g0*g0)
    assert De==0
    assert L4p==L*H+d*N4/g0**4+(De/(g0*g0))*B
    U3=(2*(X-3*g0)*L3p)%B
    ep=lambda F,Y:evalp(F,Y,K)
    M=[[] for _ in range(4)]
    data=[]
    for j,P1 in enumerate((X,FP(1),FP(0),FP(0))):
        eta=K(int(j==2));nu=K(int(j==3))
        G=eta*U3+nu*B
        Tp=P1*L+De*G/g0
        S=P1*L4p+De*eta*L3p
        Qhead,rm=divmod(H*G-P1*B/g0-g0*eta*L3p,B);assert not rm
        head=Qhead%Qp
        Rd=(-g0*L*G-Hi*Tp*B)%N4
        rear=[]
        for e,de in ((x,z0),(c,2*z0/k)):
            rear.append(ep(Rd,e)+(g0*ep(L,e)+de*ep(L4p,e))*ep(G,e)-g0*ep(L,e)*de*eta*ep(L3p,e))
        for row,a in zip(M,(head[0],head[1],*rear)):row.append(a)
        data.append((P1,FP(eta),G,Tp,S,Rd))
    r,shape=kernel_line(M,K,4)
    print('Dh rescaled true linear ranks',fp,fp.degree(),'mult',(e0,e1,e2),
          [rank(M[:j],K,4)[0] for j in (2,3,4)],flush=True)
    if r==4:return 'excluded rescaled linear rank'
    if r!=3:return 'unresolved rescaled rank'
    A,E,G,T,S,Rd=[sum((a*b[j] for a,b in zip(shape,data)),FP(0)) for j in range(6)]
    J,rem=divmod(A*B/g0**2+E*L3p-H*G/g0,N4)
    assert not rem and J.degree()<=1
    P6=(8*V-56)*d*A+g0**4*((8*V-56)*De-9*L)*J+9*d*G/g0
    N=(2*g0*A*L*G+De*G*G)*L4p+A*L4p*Rd-g0**2*E*L3p*A*L*L+De*E*L3p*Rd
    dp= k*ep(T,x)*ep(N.derivative(),c)-2*ep(T,c)*ep(N.derivative(),x)
    N6=N4*(X-x)*(X-c)
    W,rem=divmod(N,N6)
    print('Dh rescaled shape line',fp,shape,'N degree',N.degree(),'sixth degree',P6.degree(),
          'derivative',dp,'nodal remainder degree',rem.degree(),
          'shape tail units',ep(A,x)!=0,ep(A,c)!=0,flush=True)
    if dp!=0:return 'excluded rescaled terminal derivative'
    if rem:return 'excluded rescaled true nodal remainder'
    if W.degree()!=2:
        mode,W2=recover(S,T,N6,K,FP,x,c,k)
        print('Dh independent monic rank',fp,mode,flush=True)
        if mode=='inconsistent':
            L0=nodal_matrix(S,T,N6,K,FP,x,c,k)
            a,si,sj=rank(M,K,4)
            b,_,_=rank(L0,K,3)
            cb,ri,rj=rank(L0,K,4)
            assert a==3 and b==3 and cb==4
            pol=[int(t) for t in fp.coeffs()]
            conv=lambda a:list(map(int,a.to_list()))
            VECTORS.append((pol,[[conv(M[i][j]) for j in sj] for i in si],
                            [[conv(v) for v in L0[i]] for i in ri]))
            print('Dh unit augmented ranks',fp,'monic',b,'augmented',cb,'residue pivots',si,sj,ri,flush=True)
            return 'excluded monic linear recovery'
        if mode=='solved':W=W2
    if W.degree()==2 and W.gcd(P6)==1:return 'excluded rescaled sixth'
    print('Dh retained possible true sixth',W,P6,W.gcd(P6),flush=True)
    return 'unresolved monic or sixth'


def serialize():
    assert len(VECTORS)==5
    print('BEGIN LEAN DH VECTORS',flush=True)
    for r in sorted(VECTORS,key=lambda r:len(r[0])):
        print('  ⟨'+', '.join(map(str,r))+'⟩,',flush=True)
    print('END LEAN DH VECTORS',flush=True)

if __name__=='__main__':
    M,D,Gu,Sn,res=data_for()
    audit(M,D,Gu,Sn,res)
    ans=Counter(field(fib) for fib in res)
    assert ans=={'excluded monic linear recovery':5}
    print('Dh rescaling census',dict(ans),flush=True)
    serialize()
