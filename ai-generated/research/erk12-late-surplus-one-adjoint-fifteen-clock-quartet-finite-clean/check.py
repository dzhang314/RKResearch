"""Nonzero projective-resultant witnesses and exclusion of the exceptional proportional precursor functionals."""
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
def cubic(T,f):
    M=[int(((x-f)*x**j).integral()(T))for j in range(5)]
    D=M[0]*M[2]-M[1]**2
    assert D%p
    G0=x**3+(M[1]*M[3]-M[0]*M[4])*inv(D)*x+(M[1]*M[4]-M[2]*M[3])*inv(D)
    G1=x**2+(M[1]*M[2]-M[0]*M[3])*inv(D)*x+(M[1]*M[3]-M[2]**2)*inv(D)
    return G0,G1
def one(t,a,f,l):
    G0,G1=cubic(t,f);G=Pol([int(x)for x in (G0+l*G1).coeffs()]);ga=roots_g(G)
    assert all(G(K(y))!=0 for y in [0,*rr,1])
    cnt=Counter()
    for r in pole(K(t),K(f),ga):
        hs=[z*D(z)/(z-r)for z in ga];assert all(h!=0 for h in hs)
        cnt.update(validate(ga,hs,K(a),K))
    return cnt
def two(b,a,z):
    c=K(z);q=getQ(K(b),K.zero(),K(a));ga=roots_g(q)
    assert q(c)!=0 and all(q(K(y))!=0 for y in [0,*rr,1])
    u,v=ga
    vals=[]
    for g in ga:
        num=X*(X-a)*q//(X-g)
        om=integ0(num,K(b))/num(g);assert om!=0
        vals.append(om*g*D(g))
    l=(sum(vals,K.zero()))*X-vals[0]*v-vals[1]*u
    ga.append(c)
    assert all(l(w)!=0 for w in ga)
    return validate(ga,[w*D(w)/l(w)for w in ga],K(a),K)
from functools import lru_cache
@lru_cache(None)
def fld(d):
    k=fq_default_ctx(p,6*d,"j");return k,fq_default_poly_ctx(k)
sf=3*inv(4)%p;qq=297*inv(256)%p
def comp(q,scale):return nmod_poly([int(c)*pow(scale,i,p) for i,c in enumerate(q)],p)
def F(y):return y*(((((132*y-330)*y+300)*y-120)*y+20)*y-1)
def R(t,f):
 g0,g1=cubic(t,f);D=comp(g0,sf)*g1-g0*comp(g1,sf)
 D=D//x;assert D.degree()==4 and D[0] and D.gcd(D.derivative()).degree()==0
 assert g0.gcd(g1).degree()==0
 c=Counter();bads=[]
 for fac,e in D.factor()[1]:
  d=fac.degree();K,Q=fld(d); red=lambda P:Q([int(i)for i in P.coeffs()])
  ls=red(fac).roots();assert len(ls)==d
  T=K(t);ff=K(f);S=K(sf);rat=K(qq);G0=red(g0);G1=red(g1)
  for a,_ in ls:
   b=S*a
   assert G1(a)!=0
   l=-G0(a)/G1(a);g=G0+l*G1;z=-l-a-b
   assert a!=b and a!=z and b!=z and all(g(K(y))!=0 for y in [0,*rr,1])
   assert g(a)==g(b)==g(z)==0
   C=((b-z)*F(a)+(z-a)*F(b)/rat)/(b-a)
   def I(P):return sum((P[j]*T**(j+1)*inv(j+1)for j in range(P.degree()+1)),K.zero())
   def w(y):
    H=(Q.gen()-ff)*g//(Q.gen()-y);return I(H)/H(y)
   val=C*(w(a)+rat*w(b))+w(z)*F(z)
   assert val!=0
   c['one']+=1
 return c,bads
def rank2():
 c=Counter()
 for a,b in permutations(rr,2):
    F,G=K.zero(),K(a);t=K(b);Q=getQ(t,F,G);u,v=roots_g(Q)
    s=K(3)/4;q=K(297)/256
    assert u*s!=v and v*s!=u
    def f(z):return z*D(z)
    def m(z):
        N=(X-F)*(X-G)*Q//(X-z);return integ0(N,t)/N(z)
    e=m(u)*f(u);ee=m(v)*f(v)
    L=(e+ee)*X-e*v-ee*u
    for y in [u,v]:
        for x,z in [(y,s*y),(y/s,y)]:
            assert L(z)*f(x)*q-L(x)*f(z)!=0
            c['two']+=1
 return c

if __name__=='__main__':
 import sympy as sp
 u,v=sp.symbols('u v')
 I=lambda z,j:sp.Matrix([z**(k+j+1)/sp.Integer(j+k+1) for k in range(3)])
 skew=I(v,2)-u*I(v,1)
 ident=-u**6*v**2*(u-v)**2*(3*u-4*v)/1440
 assert sp.factor(sp.Matrix.hstack(I(u,1),I(u,2),skew).det()-ident)==0
 assert (skew.subs(v,3*u/4)+135*u*I(u,1)/128-297*I(u,2)/256).applyfunc(sp.factor).is_zero_matrix
 cnt=Counter();witness=Counter();checked=Counter()
 for a in rr:
    for t,f in [(a,0),*((b,f)for b in rr if b!=a for f in (0,a))]:
        l=0 if (t==a and f==0) else -1
        # Both values are certified, not presumed to hold generically.
        if l not in (0,-1):raise ValueError(l)
        try:k=one(t,a,f,l)
        except (AssertionError,ZeroDivisionError):
            l=-1 if l==0 else 0;k=one(t,a,f,l)
        cnt.update(k);witness[l]+=1
        k,bad=R(t,f);assert not bad;checked.update(k)
    for b in rr:
        if b!=a:cnt.update(two(b,a,2))
 checked.update(rank2())
 assert sum(witness.values())==45 and cnt=={'two':660,'three':660} and checked=={'one':180,'two':80}
 print('45 one-fixed and 20 two-fixed witness clock configurations: all 660 two-early and 660 three-early inverses verified.')
 print('The special rank-drop factor 3u-4v and the exceptional ratio 297/256 were checked symbolically.')
 print('All 180 one-fixed substitutions and all 80 two-fixed substitutions exclude simultaneous exceptional clock and defect ratios.')
