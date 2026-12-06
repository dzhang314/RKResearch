"""The obligatory half-clock cannot be clean at a remaining quartet."""
from itertools import permutations, combinations
from flint import nmod_poly,nmod_mat
p=10000019;rr=[6975565,5512784,5000010,4487236,3024455];L=[0,*rr,1]
inv=lambda a:pow(int(a)%p,-1,p)
x=nmod_poly([0,1],p);Lpoly=nmod_poly([1],p)
for z in L:Lpoly*=x-z
assert len(set(L))==7 and all((132*y**5-330*y**4+300*y**3-120*y*y+20*y-1)%p==0 for y in rr)
assert all(p%i for i in range(2,3163))
from flint import fq_default_ctx,fq_default_poly_ctx
K=fq_default_ctx(p,6,'z'); Pol=fq_default_poly_ctx(K);X=Pol.gen()
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
def invertible(rows):
    """Return True only if an explicitly constructed inverse satisfies M X = I."""
    n=len(rows);Z=K.zero();O=K.one()
    identity=[[O if i==j else Z for j in range(n)] for i in range(n)]
    A=[[K(v) if isinstance(v,int) else v for v in row]+I for row,I in zip(rows,identity)]
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]!=0),None)
        if j is None:return False
        A[i],A[j]=A[j],A[i];inv_pivot=A[i][i].inverse()
        A[i]=[x*inv_pivot for x in A[i]]
        for j in range(n):
            if j==i:continue
            coeff=A[j][i]
            if coeff!=0:A[j]=[x-coeff*y for x,y in zip(A[j],A[i])]
    X=[row[n:] for row in A]
    return all(sum((rows[i][k]*X[k][j] for k in range(n)),Z)==identity[i][j] for i in range(n) for j in range(n))
def W(z,j):return [z**(j+i+1)*inv(i+j+1) for i in range(3)]
def lin(*pairs):
    return [sum((s*l[i] for s,l in pairs),K.zero()) for i in range(3)]
def roots_g(P):
    r=P.roots();assert len(r)==P.degree() and all(n==1 for _,n in r);return [a for a,n in r]
def integ0(q,t):return sum((y*t**(j+1)*inv(j+1)for j,y in enumerate(q)),K.zero())
def getQ(t,f,g):
    P=(X-f)*(X-g);ms=[integ0(P*X**j,t) for j in range(4)]
    h=ms[0]*ms[2]-ms[1]**2
    return X*X+(ms[1]*ms[2]-ms[0]*ms[3])/h*X+(ms[1]*ms[3]-ms[2]**2)/h
from collections import Counter
def validate(roots,hs,A,K):
    Z=K.zero()
    def W(z,j):return [z**(i+j+1)*inv(i+j+1)for i in range(3)]
    def lin(*data):return [sum((k*v[i] for k,v in data),Z)for i in range(3)]
    cnt=Counter()
    for i,j,k in permutations(range(3)):
        a,b,c=roots[i],roots[j],roots[k];ha,hb,hc=hs[i],hs[j],hs[k]
        one=W(a,1);two=lin((ha,W(b,2)),(-a*ha,W(b,1)),(-hb,W(a,2)))
        end=lin((1,W(A,3)),(-a-b,W(A,2)),(a*b,W(A,1)))
        assert invertible([one,two,end])
        cnt['two']+=1
        mat=[one+[Z,Z,Z],W(a,2)+[ha,Z,Z],W(a,3)+[Z,ha,a*ha],lin((1,W(b,2)),(-a,W(b,1)))+[hb,Z,Z],lin((1,W(b,3)),(-a*a,W(b,1)))+[Z,hb,b*hb],lin((1,W(c,3)),(-a-b,W(c,2)),(a*b,W(c,1)))+[-(a+b)*hc,hc,c*hc]]
        assert invertible(mat)
        cnt['three']+=1
    return cnt
def pole(t,f,ga):
    G=Pol.one()
    for y in ga:G*=X-y
    ep=Pol.zero()
    for z in ga:
        H=(X-f)*G//(X-z);w=integ0(H,t)/H(z)
        assert w!=0
        ep+=w*z*D(z)*(G//(X-z))
    assert ep.degree()==2 and all(ep(y)!=0 for y in ga)
    return roots_g(ep)
def run():
    c=Counter()
    for A,B,C in permutations(rr,3):
        a,b,k=[K(x) for x in (A,B,(1+C)*inv(2)%p)]
        for t,f in [(a,K(0)),(b,K(0)),(b,a)]:
            Q=getQ(t,f,k);g1,g2=roots_g(Q);G=[k,g1,g2]
            assert Q(k)!=0 and all(Q(K(y))!=0 for y in [0,*rr,1])
            for r in pole(t,f,G):
                hs=[z*D(z)/(z-r) for z in G]
                c.update(validate(G,hs,a,K));c['one-fixed']+=1
        f,g=K(0),a;q=getQ(b,f,g);x1,x2=roots_g(q)
        assert q(k)!=0 and all(q(K(y))!=0 for y in [0,*rr,1])
        ww=[]
        for u in [x1,x2]:
            P=(X-f)*(X-g)*q//(X-u);om=integ0(P,b)/P(u);assert om!=0;ww.append(om*u*D(u))
        l=(ww[0]+ww[1])*X-ww[0]*x2-ww[1]*x1
        ga=[k,x1,x2];assert all(l(z)!=0 for z in ga)
        hs=[z*D(z)/l(z) for z in ga]
        c.update(validate(ga,hs,a,K));c['two-fixed']+=1
    assert c=={'two':2520,'three':2520,'one-fixed':360,'two-fixed':60}
    print('360 one-fixed pole profiles and 60 two-fixed affine profiles, including every candidate conjugate.')
    print('All 2520 two-early and 2520 three-early true chronological matrices have independently checked inverse products.')
if __name__=='__main__':run()
