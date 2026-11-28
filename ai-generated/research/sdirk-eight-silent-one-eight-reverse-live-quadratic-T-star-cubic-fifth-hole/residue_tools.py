from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def mod(q,p):
    return int(q.numerator)*pow(int(q.denominator),-1,p)%p
def factors(f):
    z,v=f.factor();k=f**0*z
    for g,e in v:k*=g**e
    assert k==f
    return v
def read(A,K,W,t0,u0,g0,r0,i):
    q=[K(0)]*(A.degrees()[i]+1)
    for es,v in A.to_dict().items():
        j,k,l,m,n=es
        sc=mod(v,K.characteristic())*t0**j*u0**k*g0**l
        if i==4: sc*=r0**m
        else: assert i==3 and not n
        q[es[i]]+=sc
    return W(q)
def extend(K,W,P):
    if P.degree()==1:return K,W,lambda x:x,-P[0]/P[1]
    p=K.characteristic();n=K.degree();m=P.degree()
    V=fmpz_mod_poly_ctx(p).random_element(degree=n*m,monic=True,irreducible=True)
    B=fq_default_ctx(modulus=V,var='x');U=fq_default_poly_ctx(B)
    vv=U(list(map(int,K.modulus().coeffs()))).roots(multiplicities=False)
    assert len(vv)==n
    k=vv[0]
    def emb(x):return U(list(map(int,x.to_list())))(k)
    ww=U([emb(c) for c in P.coeffs()]).roots(multiplicities=False)
    assert len(ww)==m
    return B,U,emb,ww[0]
