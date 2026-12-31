"""Exact parametric L1 cancellation / L2 truncation frontier at fixed A.

Floating-point active-face proposals are accepted only with rational KKT
certificates covering closed parameter intervals.
"""
from optimize_output import *
from scipy.optimize import minimize,LinearConstraint


def problem(scaled):
    _,p,A,parents=next(x for x in panel() if x[0]=="RK4-four-parents")
    s=len(A);grams={}
    aggregate(A,[0]*s,p+1,scaled,grams=grams)
    P=matrix(sum((grams[n][0] for n in range(1,p+1)),np.zeros((s+1,s+1),dtype=object)))
    G=matrix(grams[p+1][0])/grams[p+1][1]
    old=[rational_vec(b) for b in parents]
    b0=old[0];N=S.Matrix.hstack(*P[:,:s].nullspace())
    assert P[:,:s]*b0==P[:,s] and P[:,:s]*N==S.zeros(s+1,N.cols)
    best=min((b.col_join(S.Matrix([-1])).T*G*b.col_join(S.Matrix([-1])))[0] for b in old)
    # Normalize by the best parent squared norm; does not change the Pareto set.
    return A,b0,N,G/best,best

def project(ineq,k):
    """Exact Fourier-Motzkin projection of c+d*lambda+f*u >= 0."""
    stack=[]
    for _ in range(k):
        stack.append(ineq)
        pos=[x for x in ineq if x[-1]>0]
        neg=[x for x in ineq if x[-1]<0]
        new=[x[:-1] for x in ineq if x[-1]==0]
        new.extend(tuple(-n[-1]*a+p[-1]*b for a,b in zip(p[:-1],n[:-1]))
                   for p in pos for n in neg)
        ineq=list(set(new))
    low=S.Rational(0);high=None
    for c,d in ineq:
        if d>0:low=max(low,-c/d)
        elif d<0:high=-c/d if high is None else min(high,-c/d)
        elif c<0:return None
    if high is not None and high<low:return None
    def lift(lam,ray=False):
        v=[]
        for level in reversed(stack):
            a=None;b=None
            for row in level:
                c,d,*f=row
                constant=(0 if ray else c)+d*lam+sum(x*y for x,y in zip(f[:-1],v))
                if f[-1]>0:
                    z=-constant/f[-1];a=z if a is None else max(a,z)
                elif f[-1]<0:
                    z=-constant/f[-1];b=z if b is None else min(b,z)
                else:assert constant>=0
            assert a is None or b is None or a<=b
            x=S.Rational(0)
            if a is not None:x=max(x,a)
            if b is not None:x=min(x,b)
            v.append(x)
        return S.Matrix(v)
    xlo=lift(low)
    if high is None:ds=lift(S.Rational(1),True)
    elif high==low:ds=S.zeros(k,1)
    else:ds=(lift(high)-xlo)/(high-low)
    return low,high,xlo-low*ds,ds

def solve_path(scaled):
    A,b0,N,G,best=problem(scaled);s=len(A);r=N.cols
    H=G[:s,:s];v=G[:s,s];K=N.T*H*N;rhs=N.T*(v-H*b0)
    assert K.det()>0
    zstar=K.inv()*rhs;bstar=b0+N*zstar
    Kf=np.array(K,dtype=float);eig,U=np.linalg.eigh(Kf)
    W=U@np.diag(1/np.sqrt(eig))
    M=np.array(N,dtype=float)@W;base=np.array(bstar,dtype=float).ravel()
    start=np.linalg.solve(W,-np.array(zstar,dtype=float).ravel())
    # t >= +/- (base+M u).
    LC=LinearConstraint(np.block([[M,-np.eye(s)],[-M,-np.eye(s)]]),
                        -np.inf,np.r_[-base,base])
    def propose(lam):
        l=float(lam);scale=max(1,l)
        x0=np.r_[start,np.abs(base+M@start)]
        opt=minimize(lambda x:(.5*np.dot(x[:r],x[:r])+l*sum(x[r:]))/scale,x0,
            jac=lambda x:np.r_[x[:r],np.full(s,l)]/scale,
            constraints=[LC],method="SLSQP",options={"ftol":1e-13,"maxiter":1000})
        return base+M@opt.x[:r]
    def certificate(sign,probe):
        zeros=[i for i,a in enumerate(sign) if not a]
        C=N[zeros,:] if zeros else S.zeros(0,r)
        si=S.Matrix(sign)
        J=K.row_join(C.T).col_join(C.row_join(S.zeros(len(zeros))))
        rhs0=rhs.col_join(-b0[zeros,0] if zeros else S.zeros(0,1))
        rhs1=(-N.T*si).col_join(S.zeros(len(zeros),1))
        try:
            q0=choose_solution(J,rhs0);q1=choose_solution(J,rhs1)
        except ValueError:return
        a=b0+N*q0[:r,0];b=N*q1[:r,0]
        # Each inequality is affine in lambda and the free dual
        # coordinates.  The primal part is unique by strict convexity.
        free=J.nullspace()
        T=S.Matrix.hstack(*free) if free else S.zeros(J.rows,0)
        assert T[:r,:]==S.zeros(r,T.cols)
        inequalities=[]
        for i,sg in enumerate(sign):
            if sg:inequalities.append((sg*a[i],sg*b[i],[0]*T.cols))
            else:assert a[i]==0 and b[i]==0
        for j in range(len(zeros)):
            for sg in (-1,1):
                inequalities.append((sg*q0[r+j],1+sg*q1[r+j],
                                     [sg*x for x in T.row(r+j)]))
        if not T.cols:
            low=S.Rational(0);high=None
            for c,d,_ in inequalities:
                if d>0:low=max(low,-c/d)
                elif d<0:high=-c/d if high is None else min(high,-c/d)
                elif c<0:return
        else:
            projection=project([tuple([c,d]+f) for c,d,f in inequalities],T.cols)
            if projection is None:return
            low,high,u0,u1=projection
            q0=q0+T*u0;q1=q1+T*u1
            # Independently check the whole certified interval without LP.
            for j in range(len(zeros)):
                for sg in (-1,1):
                    c=sg*q0[r+j];d=1+sg*q1[r+j]
                    assert c+d*low>=0
                    if high is None:assert d>=0
                    else:assert c+d*high>=0
            for c,d,_ in inequalities[:sum(x!=0 for x in sign)]:
                assert c+d*low>=0
                if high is None:assert d>=0
                else:assert c+d*high>=0
        if probe<low or (high is not None and probe>high):return
        if high is not None and low>=high:return
        assert J*q0==rhs0 and J*q1==rhs1
        return {"lo":low,"hi":high,"intercept":a,"slope":b,"sign":sign,
                "dual_intercept":q0[r:,0],"dual_slope":q1[r:,0]}
    def find(lam):
        guess=propose(lam)
        for tol in (1e-9,1e-8,1e-7,1e-6,1e-5,1e-4,1e-3):
            sign=[0 if abs(x)<tol else (1 if x>0 else -1) for x in guess]
            c=certificate(sign,lam)
            if c is not None:return c
        raise AssertionError(("no exact face",str(lam),guess))
    regions=[]
    c=certificate([int(S.sign(x)) for x in bstar],S.Rational(0))
    assert c is not None;regions.append(c)
    probe=S.Rational(1,1024)
    while probe<1<<20:
        c=find(probe)
        regions.append(c)
        if c["hi"] is None:break
        probe*=2
    assert regions[-1]["hi"] is None
    # Fill all uncovered finite intervals, using exact endpoints.
    for _ in range(100):
        regions.sort(key=lambda c:c["lo"])
        cursor=S.Rational(0);gap=None
        for c in regions:
            if c["lo"]>cursor:
                gap=(cursor,c["lo"]);break
            if c["hi"] is None:
                cursor=None;break
            cursor=max(cursor,c["hi"])
        if cursor is None:break
        assert gap is not None
        regions.append(find((gap[0]+gap[1])/2))
    else:raise AssertionError("gap cover limit")
    # Reduce duplicate active-set intervals.
    unique={}
    for c in regions:unique[(c["lo"],c["hi"],tuple(c["sign"]))]=c
    regions=sorted(unique.values(),key=lambda c:c["lo"])
    # Strict convexity guarantees consistency on all overlaps.
    def E(b):
        z=b.col_join(S.Matrix([-1]));return (z.T*G*z)[0]
    points=[]
    for c in regions:
        for lam in [c["lo"]]+([] if c["hi"] is None else [c["hi"]]):
            b=c["intercept"]+lam*c["slope"]
            L=sum(map(abs,b));e=E(b)
            assert direct(A,list(map(Q,b)),4,False)==[0]*4
            assert direct(A,list(map(Q,b)),5,scaled)[-1]==Q(e*best)
            points.append((lam,L,e))
    points=sorted(set(points))
    end=regions[-1];assert end["hi"] is None and end["slope"]==S.zeros(s,1)
    assert sum(map(abs,end["intercept"]))==1
    result={"best_parent_squared":str(best),"regions":[{k:([str(x) for x in v] if isinstance(v,S.MatrixBase) else v if isinstance(v,list) or v is None else str(v)) for k,v in c.items()} for c in regions],
            "breakpoints":[[str(x) for x in p] for p in points]}
    print(scaled,"regions",len(regions),"points",len(points),flush=True)
    for lam,L,e in points:print(float(lam),float(L),float(e),flush=True)
    return result

def verify(data,scaled):
    A,b0,N,G,best=problem(scaled);s=len(A);H=G[:s,:s];v=G[:s,s]
    assert S.Rational(data["best_parent_squared"])==best
    assert (N.T*H*N).det()>0
    cursor=S.Rational(0)
    for c in data["regions"]:
        lo=S.Rational(c["lo"]);hi=None if c["hi"] is None else S.Rational(c["hi"])
        assert cursor is None or lo<=cursor
        a,d,eta0,eta1=[S.Matrix(list(map(S.Rational,c[k]))) if c[k] else S.zeros(0,1)
                       for k in ("intercept","slope","dual_intercept","dual_slope")]
        sign=S.Matrix(c["sign"]);zeros=[i for i,x in enumerate(sign) if not x]
        C=N[zeros,:] if zeros else S.zeros(0,N.cols)
        assert N.T*(H*a-v)+C.T*eta0==S.zeros(N.cols,1)
        assert N.T*(H*d+sign)+C.T*eta1==S.zeros(N.cols,1)
        # Order equations are affine in b, even outside the sign cell.
        assert direct(A,list(map(Q,a)),4,False)==[0]*4
        assert direct(A,list(map(Q,a+d)),4,False)==[0]*4
        inequalities=[]
        for i,x in enumerate(sign):
            if x:inequalities.append((x*a[i],x*d[i]))
            else:assert a[i]==0 and d[i]==0
        for x,y in zip(eta0,eta1):
            inequalities.extend(((x,1+y),(-x,1-y)))
        for x,y in inequalities:
            assert x+y*lo>=0
            if hi is None:assert y>=0
            else:assert x+y*hi>=0
        if hi is None:
            assert d==S.zeros(s,1) and sum(map(abs,a))==1
            cursor=None
        elif cursor is not None:cursor=max(cursor,hi)
    assert cursor is None

if __name__=="__main__":
    import sys
    path=Path(__file__).with_name("pareto-output.json")
    if "--verify" in sys.argv:
        result=json.loads(path.read_text())
    else:
        result={k:solve_path(sc) for k,sc in (("relative",False),("conventional",True))}
        path.write_text(json.dumps(result,indent=2)+"\n")
    for key,scaled in (("relative",False),("conventional",True)):
        verify(result[key],scaled)
    print("All 36 rational interval certificates verified")
