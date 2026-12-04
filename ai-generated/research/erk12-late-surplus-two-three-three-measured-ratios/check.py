"""A compact all-halves subresultant check; the remaining quartic need not split."""
from flint import nmod_poly,fq_default_poly_ctx
p=1009
X=nmod_poly([0,1],p)
early=[0,999,979,74,868,728,252]
E=X*0+1
for h in early:E*=X-h
d0=nmod_poly([976,415,806,0,1],p); d1=nmod_poly([895,401,263,1],p)
t0=nmod_poly([0,969,1005],p);t1=nmod_poly([0,1006,605],p)
q=X-(1004*113%p)
def F(x):return x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)
def comp(f,y):return sum((int(a)*y**j for j,a in enumerate(f.coeffs())),y*0)
def inv(n):return pow(n,-1,p)
mom=[(inv(j+1)-inv(42))%p for j in range(6)]
lob=X*0
for j,a in enumerate([-1,20,-120,300,-330,132],1):
    for i in range(j):lob+=a*mom[i]*X**(j-1-i)
assert all(not ((lob*E*d+q*q*t)%F(X)) for d,t in [(d0,t0),(d1,t1)])
assert d0.gcd(d1).degree()==0 and len(set(early))==7
half=2*X-1;six,rem=divmod(d0*comp(d1,half)-d1*comp(d0,half),X-1)
assert not rem and six.degree()==6 and six(1) and six.gcd(d1).degree()==0
jobs=[(1,'base',i) for i in early]+[(1,'base',(i+1)*inv(2)%p) for i in early]
for f,m in six.factor()[1]:
    assert m==1
    jobs.append((f.degree(),'factor',f))
result=[];exceptional=[]
for degree,mode,v in jobs:
    ctx=fq_default_poly_ctx(p,degree,'u',fq_type='FQ_NMOD');field=ctx.base_field()
    embed=lambda h:ctx([int(a) for a in h.coeffs()])
    if mode=='base':roots=[field(v)]
    else:
        roots=[u for u,k in embed(v).roots() if k==1]
        assert len(roots)==v.degree()
    Y=ctx([0,1])
    E0,D0,D1,T0,T1,Q=map(embed,(E,d0,d1,t0,t1,q))
    for u in roots:
        v0=2*u-1
        assert u!=v0
        pivot=u if E0(u)!=0 else v0
        assert D1(pivot)!=0
        par=-D0(pivot)/D1(pivot)
        H=E0*(D0+par*D1)
        assert H(u)==H(v0)==0
        if u==0 or v0==0:
            exceptional.append('zero half' if u==0 else 'zero double')
            continue
        assert F(u)!=0
        T=T0+par*T1
        N=(1-Y)**2*(v0-Y)*T*Q
        C,rem=divmod(F(u)*N-N(u)*F(Y),Y*(Y-u))
        assert rem.is_zero() and C.degree()<=4
        J,rem=divmod(H,Y*(Y-u)*(Y-v0))
        assert rem.is_zero() and J.degree()==8
        result.append(C.gcd(J).degree())
assert sorted(exceptional)==['zero double','zero half'] and result==[0]*18
print('smooth M135 place: 20 ordered half/double choices; zero half and zero double excluded by physical multiplicities')
print('remaining 18: the quartic and octic have gcd degree 0 on every choice, whereas a tableau requires degree at least 2')
