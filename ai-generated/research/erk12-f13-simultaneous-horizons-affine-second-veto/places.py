"""Prime-place regular scalar and original y gate census."""
from flint import fq_default_ctx,fq_default_poly_ctx,nmod_poly,fmpz
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import prod

def check(p):
    assert fmpz(p).is_prime()
    J0=nmod_poly([-1,20,-120,300,-330,132],p)
    rr=J0.roots()
    if len(rr)!=5 or any(m!=1 for a,m in rr):return
    R=sorted(int(a)for a,m in rr)
    @lru_cache(None)
    def field(k):
        F=fq_default_ctx(p,k,'z')
        assert F.modulus().is_irreducible()
        return F,fq_default_poly_ctx(F)
    F,B=field(1); b=B([0,1]); z,o=F(0),F(1)
    def det(A):
        n=len(A)
        return sum((-1)**sum(q[j]>q[k]for j in range(n)for k in range(j+1,n))*
                   prod((A[i][q[i]]for i in range(n)))for q in permutations(range(n)))
    def solve(M,a):
        d=det(M)
        if d==0:raise ValueError("pivot")
        return [det([row[:j]+[a[i]]+row[j+1:]for i,row in enumerate(M)])/d for j in range(len(M))]
    def rem(v,L):
        v=list(v)
        while len(v)>4:
            s=len(v)-5
            a=v.pop()
            for j in range(4):v[s+j]-=a*L[j]
        return v+[B.zero()]*(4-len(v))
    def inte(v):return [B.zero()]+[a/F(j+1)for j,a in enumerate(v)]
    J=[B([z])-B([o/F(132)]),B([F(5)/F(33)]),B([-F(10)/F(11)]),
       B([F(25)/F(11)]),B([-F(5)/2]),B.one()]
    guards=Counter();cnt=Counter();ys=Counter();name=[]
    for hi,ei in permutations(range(5),2):
        h,e=F(R[hi]),F(R[ei])
        Q=[ [h**(k+2)/(k+2)for k in range(5)],
            [h**(k+3)/(k+3)for k in range(5)],
            [e**(k+3)/(k+3)-h*e**(k+2)/(k+2)for k in range(5)] ]
        M=[q[:3]for q in Q]
        if det(M)==0:guards["mesh-pivot"]+=1;continue
        l0=solve(M,[-q[4]for q in Q]);l1=solve(M,[-q[3]for q in Q])
        L=[B([a])+b*w for a,w in zip(l0,l1)]+[b,B.one()]
        W=[rem([B.zero()]+J,L),rem([B.zero()]*2+J,L),
           rem(inte([B.zero()]+L),L),rem(inte([B.zero()]*2+L),L)]
        D=det(W)
        H=sum(L[j]*h**j for j in range(5))
        if L[0].degree()!=1 or H.degree()!=1:guards["linear-factor-drop"]+=1;continue
        F4,rem0=divmod(D,L[0]*H)
        assert rem0.is_zero()
        if F4.degree()!=4:guards["det-leading"]+=1;continue
        cnt["ordered-H/E"]+=1
        LL=[[int(a[j])for j in range(a.degree()+1)]for a in L]
        for g,m in F4.factor()[1]:
            if m!=1:guards["det-multiple"]+=1;continue
            k=g.degree();gg=[int(g[i])for i in range(k+1)]
            split=False
            for n in range(1,5):
                FF,P=field(k*n)
                gx=P(gg)
                br=gx.roots()
                if len(br)!=k or any(a!=1 for x,a in br):continue
                sur=[]
                for bb,_ in br:
                    f=P([P(u).evaluate(bb)for u in LL])
                    fr=f.roots()
                    if len(fr)!=4 or any(a!=1 for x,a in fr):break
                    ss=[x for x,_ in fr]
                    sur.append((bb,f,ss))
                if len(sur)==k:split=True;break
            if not split:guards["L4-degen-or-unrepresented"]+=1;continue
            X=P([0,1]);J5=P([-FF(1)/132,FF(5)/33,-FF(10)/11,FF(25)/11,-FF(5)/2,FF(1)])
            T0=X*J5
            def II(f):
                return P([FF(0)]+[f[j]/FF(j+1)for j in range(f.degree()+1)])
            for bb,f,ss in sur:
                if any(a in [FF(t)for t in R+[0,1]]for a in ss):
                    guards["clock-collision"]+=1;continue
                a0=II(X*f);a1=II(X**2*f)
                j0=T0 % f
                assert j0.gcd(f).degree()==0
                ji=j0.inverse_mod(f);u0=(ji*a0)%f;u1=(ji*a1)%f
                assert u0[2]*u1[3]-u0[3]*u1[2]==0
                a2,a3=u0[2],u0[3]
                if a2==0 and a3==0:a2,a3=u1[2],u1[3]
                if a2==0 and a3==0:guards["no-delay-pivot"]+=1;continue
                d=a2-bb*a3
                Kvis=(d*d+bb*d*a3+f[2]*a3*a3)*X+a2*a3*X**2+a3*a3*X**3
                T1=(T0*Kvis)%f
                cnt["residue-scalar-mesh"]+=1
                for q in permutations(ss):
                    t,u,x,y=q
                    K3=X*(X-t)*(X-u)
                    Q0=[K3*X**i for i in range(3)];Iq=[II(g)for g in Q0]
                    M=[[g.evaluate(v)for g in Iq]for v in (t,u,x)]
                    dd=det(M)
                    if dd==0:guards["early-actual-pivot"]+=1;continue
                    A=[solve(M,[G.evaluate(v)for v in (t,u,x)])for G in (T0,T1)]
                    C=[sum(a*g.evaluate(x)for a,g in zip(w,Q0))for w in A]
                    U=[sum(a*g.evaluate(y)for a,g in zip(w,Iq))-G.evaluate(y)
                       for w,G in zip(A,(T0,T1))]
                    ans=C[0]*U[1]-C[1]*U[0]
                    ys["zero"if ans==0 else "nonzero"]+=1
                    if ans==0 and len(name)<8:name.append((hi,ei,k,n))
    print(p,R,dict(cnt),dict(guards),dict(ys),name,flush=True)
    return not guards and dict(cnt)=={"ordered-H/E":20,"residue-scalar-mesh":80} and dict(ys)=={"nonzero":1920}
if __name__=="__main__":
    assert check(100003)
    assert check(100019)
