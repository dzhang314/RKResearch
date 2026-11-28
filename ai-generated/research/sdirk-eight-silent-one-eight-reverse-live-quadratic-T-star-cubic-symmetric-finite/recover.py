"""Monic ordinary residual recovery independent of a vanishing cofactor scale."""
def divdiff(F,X,K):
    z=F-F
    for j in range(1,F.degree()+1):
        for k in range(j):z+=F[j]*X**(j-1-k)/K(k+1)
    return z

def solve_full(A,K,dim):
    for j in range(dim):
        i=next((i for i in range(j,len(A)) if A[i][j]!=0),None)
        if i is None:return 'rank drop',None
        a=A[i][j];A[i],A[j]=A[j],[k/a for k in A[i]]
        for i in range(len(A)):
            if i!=j:
                u=A[i][j];A[i]=[v-u*w for v,w in zip(A[i],A[j])]
    if any(A[i][-1]!=0 for i in range(dim,len(A))):return 'inconsistent',None
    return 'solved',[A[i][-1] for i in range(dim)]
def nodal_matrix(S,F,E,K,P,x,c,k):
    # E is monic D6, not a nodal polynomial scaled by an amplitude.
    X=P.gen();P0=[E,E*X,E*X*X]
    W=divdiff(S,X,K)
    B=lambda Q:S*divdiff(Q,X,K)-Q*W
    U=[B(a) for a in P0]
    UU=[U[1],U[0],-F*F,-U[2]]
    M=[[d[j] for d in UU] for j in range(max(d.degree() for d in UU)+1)]
    def ev(P,a):
        q=K(0)
        for r in reversed(P.coeffs()):q=q*a+r
        return q
    def tail(A):
        V=A.derivative()
        return k*ev(F,x)*ev(V,c)-2*ev(F,c)*ev(V,x)
    M.append([tail(P0[1]),tail(P0[0]),K(0),-tail(P0[2])])
    return M

def recover(S,F,E,K,P,x,c,k):
    X=P.gen()
    mode,sol=solve_full(nodal_matrix(S,F,E,K,P,x,c,k),K,3)
    if mode!='solved':return mode,None
    m,n,mu=sol
    return 'solved',X*X+m*X+n
