"""Exact fixed-stage output optimizer with no full tree-condition enumeration."""
from aggregate import *
from masks import A4,b4,A38,b38
from functools import reduce
from math import gcd
import sympy as S
from sympy.polys.matrices import DomainMatrix
import json
from time import perf_counter
import sys
# Share the existing division-free graded span recurrence; do not
# enumerate trees or recover feasibility from a squared Gram matrix.
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk-signed-reverse"))
from augmented_span import constraint_basis

def combine(methods):
    """Independent blocks with the first stage merged; return each old output."""
    A=[[]];maps=[]
    for a,b in methods:
        assert not any(a[0])
        jmap=[0]+list(range(len(A),len(A)+len(b)-1));maps.append(jmap)
        for i,row in enumerate(a[1:],1):
            v=[Q(0)]*len(A)
            for j,x in enumerate(row):
                if x:
                    assert j<i
                    v[jmap[j]]=Q(x)
            A.append(v)
    outputs=[]
    for (_,b),jmap in zip(methods,maps):
        v=[Q(0)]*len(A)
        for j,x in enumerate(b):v[jmap[j]]+=Q(x)
        outputs.append(v)
    return A,outputs

def matrix(a):return S.Matrix(a.tolist())
def rational_vec(x):return S.Matrix(list(map(S.Rational,x)))
def choose_solution(A,r):
    x,params=A.gauss_jordan_solve(r)
    return x.subs({v:0 for v in params})

def quadratic_optimum(G,b0,N):
    s=b0.rows;H=G[:s,:s];v=G[:s,s]
    if N.cols==0:return b0,0
    N=S.Matrix.hstack(*N.columnspace())
    K=N.T*H*N;r=N.T*(v-H*b0)
    z=choose_solution(K,r)
    assert K*z==r
    out=b0+N*z
    flat=K.nullspace()
    if flat:
        # Among equal-error minimizers select the unique minimum ||b||_2.
        T=N*S.Matrix.hstack(*flat)
        out=out-T*choose_solution(T.T*T,T.T*out)
    return out,len(flat)

def fixed_output_constraints(A,p):
    """Actual-tree basis of the affine order equations over Q."""
    D=lcm(*(Q(x).denominator for row in A for x in row))
    M=[[(j,int(D*Q(x))) for j,x in enumerate(row) if x] for row in A]
    rows=constraint_basis(p,M,D)
    # Primitive integer rows avoid giant but irrelevant common factors.
    raw=[v for v,_ in rows]
    P=S.Matrix([[x//abs(gcd(*v)) for x in v] for v in raw])
    return P,[t for _,t in rows]

def optimize(A,parents,p,scaled):
    s=len(A)
    P,_=fixed_output_constraints(A,p)
    # Check feasibility before computing the expensive principal Gram.
    # The last coordinate is the order target, not a squared norm.
    kernel=DomainMatrix.from_Matrix(P).nullspace().to_Matrix()
    vectors=[kernel.row(i).T for i in range(kernel.rows)]
    k=next((i for i,v in enumerate(vectors) if v[-1]!=0),None)
    if k is None:
        raise ValueError("no order-p output exists on this stage matrix")
    b0=-vectors[k][:s,0]/vectors[k][-1]
    basis=[v[:s,0]+v[-1]*b0 for i,v in enumerate(vectors) if i!=k]
    N=S.Matrix.hstack(*basis) if basis else S.zeros(s,0)
    assert P[:,:s]*b0==P[:,s] and P[:,:s]*N==S.zeros(P.rows,N.cols)
    grams={}
    aggregate(A,[0]*s,p+1,scaled,grams=grams)
    G=matrix(grams[p+1][0])
    denominator=grams[p+1][1]
    full,flat=quadratic_optimum(G,b0,N)
    old=[rational_vec(b) for b in parents]
    assert all(P[:,:s]*b==P[:,s] for b in old+[full])
    directions=[b-old[0] for b in old[1:]]
    blend_basis=S.Matrix.hstack(*directions) if directions else S.zeros(s,0)
    blend,bflat=quadratic_optimum(G,old[0],blend_basis)
    def norm(b):
        w=b.col_join(S.Matrix([-1]))
        return (w.T*G*w)[0]/denominator
    old_e=[norm(b) for b in old]
    assert norm(full)<=norm(blend)<=min(old_e)
    if p<=9:
        for b in old+[full,blend]:
            e=direct(A,list(map(Q,b)),p+1,scaled)[-1]
            assert e==Q(norm(b))
    return {"width":s,"order":p,"feasible_dimension":N.cols,"minimizer_dimension":flat,
            "blend_dimension":blend_basis.rank(),"blend_minimizer_dimension":bflat,
            "old_squared":[str(x) for x in old_e],"blend_squared":str(norm(blend)),
            "optimal_squared":str(norm(full)),
            "old_b_l1":[str(sum(map(abs,b))) for b in old],
            "blend_b_l1":str(sum(map(abs,blend))),"optimal_b_l1":str(sum(map(abs,full))),
            "optimal_b":[str(x) for x in full],"blend_b":[str(x) for x in blend]}

def generic_rk4(c2,c3):
    c=list(map(Q,[0,c2,c3,1]))
    b=list(map(Q,choose_solution(S.Matrix([[x**k for x in c] for k in range(4)]),
                                S.Matrix([Q(1,k+1) for k in range(4)]))))
    v3=(Q(1,6)-Q(1,8))/(b[2]*(1-c3))
    v4=(Q(1,6)-b[2]*v3)/b[3]
    a32=v3/c2
    a43=Q(1,24)/(b[3]*a32*c2)
    a42=(v4-a43*c3)/c2
    A=[[],[c2],[c3-a32,a32],[1-a42-a43,a42,a43]]
    assert direct(A,b,4,False)==[0]*4
    return A,b

def panel():
    z=json.loads((Path(__file__).parent.parent/"erk-accuracy-external-exact-high-orders"/"external-tables.json").read_text())
    def load(name):
        v=z[name];assert not v["squares"]
        return [[Q(x[0]) for x in row] for row in v["A"]],[Q(x[0]) for x in v["b"]]
    cases={"RK4-38":(4,[(A4,b4),(A38,b38)]),
           "p6-Golden-Huta":(6,[load(n) for n in ("Golden6","Huta6","Huta62")]),
           "RK4-four-parents":(4,[(A4,b4),(A38,b38),generic_rk4(Q(1,4),Q(3,4)),
                                generic_rk4(Q(1,5),Q(3,5))]),
           "p8-Shanks":(8,[load("Shanks8")])}
    return [(name,p,*combine(ms)) for name,(p,ms) in cases.items()]

def main():
    result={}
    for name,p,A,parents in panel():
        result[name]={}
        for scaled in (False,True):
            start=perf_counter()
            r=optimize(A,parents,p,scaled)
            result[name]["conventional" if scaled else "relative"]=r
            print(name,scaled,r["feasible_dimension"],r["minimizer_dimension"],
                  "norm ratios",float(Q(r["optimal_squared"])/min(map(Q,r["old_squared"]))),
                  float(Q(r["blend_squared"])/min(map(Q,r["old_squared"]))),
                  "seconds",perf_counter()-start,flush=True)
            Path(__file__).with_name("output-optimization.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    import sys
    if "--extrap12" in sys.argv:
        from extrapolation import euler_extrapolation
        A,b=euler_extrapolation(12)
        r=optimize(A,[b],12,False)
        assert r["feasible_dimension"]==0
        Path(__file__).with_name("output-unique-p12.json").write_text(json.dumps(r,indent=2)+"\n")
    else:main()
