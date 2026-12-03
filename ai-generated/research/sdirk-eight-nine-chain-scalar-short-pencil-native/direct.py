"""Exact literal word-row controls and independent polynomial integrals."""
from fractions import Fraction as F
from itertools import product

def mat(A,v):return [sum(a*x for a,x in zip(row,v))for row in A]
def dot(v,w):return sum(x*y for x,y in zip(v,w))
def run(N,c,tokens,v):
    for mark in tokens:
        v=mat(N,v)if mark is None else [(a-mark)*x for a,x in zip(c,v)]
    return v
def sig(e,f):return ((None,None,None),(None,e,None),(None,e,f))
def tail():return ((None,),(None,None),(None,0))
def parity(w):return (-1)**sum(t is not None for t in w)
def mirror(w):return tuple(None if e is None else 1-e for e in reversed(w))
def det(A):
    a,b,c=A
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-c[(i+1)%3]*b[(i+2)%3])for i in range(3))
count=0
for seed in range(15):
    n=10;N=[[F(((7*i+3*j+seed)%13)-6,5+j)if i>j else F(0)for j in range(n)]for i in range(n)]
    g=F(2+seed,9);c=[g+sum(r)for r in N];D=list(zip(*N));cb=[1-x for x in c]
    b=[F((i*7+seed)%6-3,3+i)if i%3 else F(0)for i in range(n)]
    H=[F((-1)**i*(seed+i),1+i)for i in range(n)];R=H[::-1]
    for P,V,ns,ss in ((b,H,(c,cb),(8,7)),(R,[F(1)]*n,(c,cb),(1,2))):
        forward=P==b
        wlist=sig(cb[ss[0]],cb[ss[1]])if forward else tail()
        qlist=tail()if forward else sig(c[ss[0]],c[ss[1]])
        array1=[[dot(run(D,cb,w,P),run(N,c,q,V))for q in qlist]for w in wlist]
        array2=[[parity(w)*dot(P,run(N,c,q+mirror(w),V))for q in qlist]for w in wlist]
        assert array1==array2 and det(array1)==det(list(zip(*array2)))
        count+=9
print(f'{count} literal two-sided matrix entries and determinant transposes with signed, zero and repeated-weight coordinates; no physical order claimed.')

def poly_action(g,p,q):
    out=[F(0)]*(len(p)+1)
    for k,a in enumerate(p):
        out[k]-=(g if q is None else q)*a
        out[k+1]+=(F(1,k+1)if q is None else 1)*a
    return out
def polrun(g,w,p):
    for q in w:p=poly_action(g,p,q)
    return p
def phi(g,t):
    s=g*g*(3*t-2*g);k=4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
    return [s*a-k*b for a,b in zip(polrun(g,(None,g+t),[1]),polrun(g,(None,None),[1]))]
def beta(i,j):
    from math import factorial as fact
    return F(fact(i)*fact(j),fact(i+j+1))
def integrate(p,q):return sum(a*b*beta(i,j)for i,a in enumerate(p)for j,b in enumerate(q))
def model(g,w,n=1):
    if not w:return F(1,n)
    q,*u=w
    return (model(g,u,n+1)/n-g*model(g,u,n))if q is None else (model(g,u,n+1)-q*model(g,u,n))
def one(g,t,w):
    return g*g*(3*t-2*g)*model(g,(None,g+t)+w)-(4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t))*model(g,(None,None)+w)
count=0
for g,t,u in product([F(1,5),F(-3,4),F(2)],[F(2,5),F(0),F(3)],[F(-1,3),F(0),F(4,5)]):
    p=phi(g,t);h=phi(g,u)
    mm=integrate(polrun(g,(None,)*3,p),h)
    assert mm==integrate(polrun(g,(None,)*3,h),p)
    values=[]
    for w in sig(g+u,g+2*u):
        q=polrun(g,w,[1]);row=[]
        for v in tail():
            a=integrate(polrun(g,v,p),q)
            assert a==parity(w)*one(g,t,v+mirror(w))
            row.append(a)
        values.append(row)
    assert det(values)==det(list(zip(*values)));count+=9
print(f'{count} exact paid scalar entries and 27 symmetric couplings independently recomputed by direct ordinary polynomial integration against reflected monomials.')
