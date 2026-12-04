"""Local duplicate census and the pooled reciprocal test in the half field."""
from itertools import product,permutations
def census():
    by_case=[]
    for same in (False,True):
        count=0
        for dirty in range(6):
            # Group 0 is clean. Remaining groups are the possibly present dirty statuses.
            for extra in product(range(3),repeat=dirty+1):
                if sum(extra)>1+int(same):continue
                group=[j for j,n in enumerate(extra) for _ in range(1+n)]
                blocks=[set(k for k,v in enumerate(group) if v==j) for j in range(len(extra))]
                for marked in permutations(range(len(group)),3 if same else 2):
                    i,k=marked[:2];first18=marked[2:]  # two measured doubles, then optional initial defect.
                    if same and extra[group[first18[0]]]==0:continue
                    # g_i=B_i may be normalized to 1; D=B-g has D_i=0,D_k!=0.
                    # Since B_18=g_18=0, a dirty g_i or D_k needs an unassigned compensating donor.
                    forbidden_g={i,*first18};forbidden_d={i,k,*first18}
                    if group[i] and blocks[group[i]]<=forbidden_g:continue
                    if group[k] and blocks[group[k]]<=forbidden_d:continue
                    assert blocks[0].issubset(marked)
                    count+=1
        by_case.append(count)
    assert min(by_case)>0
    return by_case
print('two true doubled reads and the optional first-defect row cover every clean at the double; admissible count patterns:',census())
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
def check_pair(P,u,v,k,d,Y):
    # Mobius conjugate polynomial, with the input rational denominator cleared.
    den=k*(v-Y)-d;num=v*den-d*(v-Y);m=P.degree()
    if m<2:return 0
    other=sum((a*num**j*den**(m-j) for j,a in enumerate(P.coeffs())),Y*0)
    both=P.gcd(other)
    # v is already absent; remove all fixed or infinite partners.
    bad=both.gcd(den*(k*(v-Y)-2*d)*(Y-v))
    return (both//bad).degree()
# The reflected reciprocal criterion is exact for a distinct pair at k=0 too.
for aa,bb in [(3,4),(3,9)]:
    u0,v0=2,6  # arbitrary non-method test data for this isolated algebraic routine.
    kk=((1-u0)*(inv(v0-aa)+inv(v0-bb)))%p
    assert check_pair((X-aa)*(X-bb),u0,v0,kk,1-u0,X)==2
assert not check_pair((X-4)*(X-7),2,6,0,-1,X)
result=[];lams=[];exceptional=[]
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
        T=T0+par*T1
        L=embed(lob)
        A,rem=divmod(L*H+T*Q**2,F(Y))
        assert rem.is_zero() and A.degree()<=10
        assert Q(u)!=0 and Q(v0)!=0 and A(u)!=0
        nu=-A(u)/(4*Q(u))
        lam=A(v0)/(nu*Q(v0));lams.append(lam==1)
        D=(1-Y)**2*(v0-Y)*A*Q(u)+(1-u)**3*A(u)*Q
        P,rem=divmod(D,Y-u)
        assert rem.is_zero()
        J,rem=divmod(H,Y*(Y-u)*(Y-v0))
        assert rem.is_zero() and J.degree()==8
        opts=P.gcd(J)
        result.append((opts.degree(),check_pair(opts,u,v0,lam+2,1-u,Y)))
assert sorted(exceptional)==['zero double','zero half'] and result==[(0,0)]*18
print('all 18 nonzero oriented choices: normalized pooled numerator, g normalization and doubled lambda well-defined; no candidate reciprocal pair')
