"""Literal ninth data re-binding and exact rank for every remaining causal suffix."""
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations,permutations
from pathlib import Path
import sys
from flint import arb_mat as M

PRE=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-polar-repeat-nine"
sys.path.insert(0,str(PRE))
sp=spec_from_file_location("nine",PRE/"replay.py")
nine=module_from_spec(sp);sp.loader.exec_module(nine)
A,AP,Q,eight,six,lift=nine.A,nine.AP,nine.Q,nine.eight,nine.six,nine.lift

def rads(row,rows,*a):
    return [*row,*[v for rr in rows for v in rr],*[v for x in a for v in x]]

def first_nine(d,r,xt):
    F,Y,S,H,rows,T0,R0,R1,eta,ell,off=eight.real_head()
    Z,O=F.Z,F.O
    det=six.nz(lift(d.det,r))
    T=AP([lift(c,r)/det for c in d.cs])
    assert T.degree()==4
    U=six.nz(r*lift(d.u,r)/det)*eta
    other=[six.bisect(lambda x:T(A(x)),Q(l,1000),Q(h,1000),108)
           for l,h in [(164,165),(801,802),(937,938)]]
    assert (xt<A(Q(-12,1000))) and xt>A(Q(-13,1000))
    more=[xt,*other]
    X=AP([0,1])
    known=[r*y for y in Y[3:6]]
    full=[O,Z,2*r,3*r,*known,r,*more]
    for i,x in enumerate(full):
        for y in full[:i]:six.nz(x-y)
    B=six.hull([O,2*r,3*r])
    Om=X*B*(X-r)*six.hull(known)*T
    assert Om.degree()==12
    for j in range(2):assert six.I(Om*X**j).contains(0)
    nn=[];bw=[]
    for i,v in enumerate(full):
        L=six.hull([w for j,w in enumerate(full)if j!=i])
        n=six.nz(six.I(L));nn.append(n)
        bw.append(six.nz(n/six.nz(L(v))))
    for j,(v,s) in enumerate(zip(known,S[3:6]),4):assert (nn[j]-v*U/six.nz(s)).contains(0)
    for k in range(14):
        assert (sum((w*F.power(v,k)for v,w in zip(full,bw)),Z)-O/(k+1)).contains(0)
    pool=r*U/nn[7]
    portion=six.nz((pool-S[6])/six.nz(S[7]-S[6]))
    six.nz(O-portion)
    old=[bw[0],bw[2]/2,bw[3]/2]
    new=[bw[1],bw[2]/2,bw[3]/2,*bw[4:7],bw[7]*(1-portion),bw[7]*portion,*bw[8:]]
    ss=[*S,*[U*v/n for v,n in zip(more,nn[8:])]]
    N=[*[r*v for v in Y],*more]
    for u in old+new+ss[1:]:six.nz(u)
    assert len(new)==len(ss)==len(N)==12
    for j in range(7):
        assert sum((w*s*B(v)*v**j for v,w,s in zip(N,new,ss)),Z).contains(0)
    ratio=(1-3*r)/(1-2*r)
    six.nz(ratio*(ratio+1)*(ratio-1)*(3*ratio-2)*(16*ratio-5)*
        (5*ratio*ratio-5*ratio+1)*(32*ratio*ratio-32*ratio+7))
    six.nz(-(B*B).derivative()(more[-1]))
    v=xt/r
    sv=ss[8]
    eta_s=sv/eta
    eq=d.f(r,xt,lift)
    assert eq[0].contains(0) and eq[1].contains(0)
    assert (sv-eta*eq[3]).contains(0)
    la,lb=ell(v)
    T0v=T0(v)
    off=[Z,*Y[3:7],v]
    actual=[F.primitive(p,v)+eta_s*
            (F.dot(p,T0v)-la*F.ev(p,Y[1])-lb*F.ev(p,Y[2]))for p in F.cards(off)]
    B0=[actual[0],eta_s*la,eta_s*lb,*actual[1:-1],Z,actual[-1]]
    S9=ss[:9]
    Y9=[*Y,v]
    zeta=(sv*R0(v)-F.dot(B0,S9))/six.nz(S9[7]-S9[6])
    six.nz(zeta)
    B0[6]-=zeta;B0[7]+=zeta
    assert len(B0)==9
    for j in range(6):
        assert (F.defj(B0,Y9,j)-eta_s*T0v[j]).contains(0)
    assert (F.dot(B0,H+[Z])-sv).contains(0)
    assert (F.dot(B0,S9)-sv*R0(v)).contains(0)
    assert (F.dot(B0,[u*h for u,h in zip(Y9,S9)])-sv*R1(v)).contains(0)
    assert all(u.is_finite()for u in rads(B0,rows,new,old,ss,N))
    return F,Y9,rows+[B0],ss,new,old,N,r,eta,ell,T0,R0,R1,B

def live(u):return u>0 or u<0

def complete(head,order):
    F,Y,rows,ss,new,_,N,r,eta,ell,T,R0,R1,B=head
    Y=[*Y,*[N[i]/r for i in order]]
    S=[*ss[:9],*[ss[i]for i in order]]
    W=[*new[:9],*[new[i]for i in order]]
    X=[*N[:9],*[N[i]for i in order]]
    Z=F.Z
    rows=rows[:]
    for i in range(9,12):
        v=Y[i];s=S[i];h=s/eta
        la,lb=ell(v)
        out=[v**(j+1)/(j+1)+h*t for j,t in enumerate(T(v))]+[s*R0(v),s*R1(v)]
        tests=[[F.power(y,j)for y in Y[:i+1]]for j in range(6)]
        tests += [S[:i+1],[u*y for u,y in zip(S,Y[:i+1])]]
        rhs=[b-h*(a[1]*la+a[2]*lb)for b,a in zip(out,tests)]
        donors=[0,*range(3,i+1)]
        piv=next(p for p in combinations(donors,8)
                 if live(M([[a[j]for j in p]for a in tests]).det()))
        mat=M([[a[j]for j in piv]for a in tests])
        tap=mat.solve(M([[b]for b in rhs]))
        row=[Z]*(i+1);row[1],row[2]=h*la,h*lb
        for k,j in enumerate(piv):row[j]=tap[k,0]
        for a,b in zip(tests,out):
            e=F.dot(a,row)-b
            assert e.is_finite() and e.contains(0)
        rows.append(row)
    return rows,Y,S,W,X,B

def masked(head,tableau):
    F,_,_,_,_,_,_,_,_,_,_,_,_,_=head
    rows,Y,S,W,X,B=tableau
    P=[B(x)*(x-X[-1])*(x-X[-2]) for x in X[:10]]
    def6=[F.defj(a,Y[:i+1],6)for i,a in enumerate(rows[:10])]
    read=[F.dot(def6,[w*p*F.power(x,j)for w,p,x in zip(W,P,X)])for j in range(2)]
    assert all(u.is_finite() for u in read) and any(live(u)for u in read)
    return tuple((u>0)-(u<0) for u in read)

def start():
    d=nine.data()
    return first_nine(d,*nine.prove_root(d))

def census_suffix(head):
    check={}
    for order in permutations((9,10,11)):
        literal=complete(head,order)
        check[order]=masked(head,literal)
    assert len(check)==6 and all(any(v)for v in check.values())
    print("All six true suffix orders have their exact eight-read pivots; a masked D6 test blocks every fixed-data order-14 completion.")
    print("Masked D6 signs in lexicographic chronology:",list(check.values()))
    return complete(head,(9,10,11))
