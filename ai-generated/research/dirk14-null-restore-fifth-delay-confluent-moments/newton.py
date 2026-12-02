"""An exact Newton-basis adjugate for the height-cleared signed moments."""
def cleared_top(ys,coeff,jmax):
    """Output top Newton coordinates of X^j adj(M_q)(1) (j=0..jmax).

    Requires only ring arithmetic on the abscissae ys and monomial
    coefficients of q. Numerical labels need not be distinct here.
    """
    n=len(ys)
    assert n>0 and coeff and jmax>=0
    zero=ys[0]*0
    one=zero+1
    def prod(rr):
        w=one
        for v in rr:
            w=w*v
        return w

    def divide(c,y):
        if len(c)==1:
            return c[0],[zero]
        u=[zero]*(len(c)-1)
        u[-1]=c[-1]
        for k in range(len(u)-2,-1,-1):
            u[k]=c[k+1]+y*u[k+1]
        return c[0]+y*u[0],u

    # T_{ij} is the i-th Newton coefficient of q N_j mod E.
    T=[[zero]*n for _ in range(n)]
    for j in range(n):
        p=list(coeff)
        for i in range(j,n):
            T[i][j],p=divide(p,ys[i])
    d=[T[i][i]for i in range(n)]
    pref=[one]
    for x in d:
        pref.append(pref[-1]*x)
    suf=[one]*(n+1)
    for i in range(n-1,-1,-1):
        suf[i]=d[i]*suf[i+1]
    a=[one]
    for i in range(1,n):
        a.append(-sum((T[i][j]*a[j]*prod(d[j+1:i])for j in range(i)),zero))
    v=[a[i]*suf[i+1]for i in range(n)]
    top=[]
    for _ in range(jmax+1):
        top.append(v[-1])
        v=[ys[i]*v[i]+(v[i-1] if i else zero)for i in range(n)]
    return top,pref[-1]
