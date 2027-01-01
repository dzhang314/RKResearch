"""Independent checks for the actual-tree witness extension of graded spans."""
from optimize_output import *
from augmented_span import tree_witness_bases, _rational_rows
from time import perf_counter

def exact_row(A,t):
    f,_=tree_features(augmented(A),t,False)
    return S.Matrix([list(map(S.Rational,f))])

def main():
    # The retained actual trees must be a complete basis of the exact
    # augmented row space, not merely have the expected dimension.
    probes=0
    for name,p,A,parents in panel():
        P,trees=fixed_output_constraints(A,p)
        actual=S.Matrix.vstack(*(exact_row(A,t) for t in trees))
        complete=S.Matrix.vstack(*(exact_row(A,t) for n in range(1,p+1)
                                   for t in direct_shapes(n)))
        assert P.rank()==actual.rank()==complete.rank()==P.col_join(complete).rank()
        assert P.col_join(actual).rank()==P.rank()
        assert all(P[:,:-1]*rational_vec(b)==P[:,-1] for b in parents)
        probes+=1
    # A zero stage matrix cannot have order two. Extract a literal
    # combination of actual tree conditions whose stage row is zero
    # while its exact right-hand side is nonzero.
    P,trees=fixed_output_constraints([[0]],2)
    assert all(P[:,:-1].T*z==S.zeros(1,1) for z in P[:,:-1].T.nullspace())
    z=next(z for z in P[:,:-1].T.nullspace() if (z.T*P[:,-1])[0]!=0)
    assert z.T*P[:,:-1]==S.zeros(1,1)
    print("direct row-space checks",probes,"inconsistent zero-stage-matrix order-two",trees,
          list(map(str,z)),flush=True)
    # Use the existing compact signed reverse construction. All accepted
    # grade rows are independently evaluated from the actual witnesses.
    path=Path(__file__).resolve().parent.parent/"erk-signed-reverse"/"tableau-12-weighted.json"
    data=json.loads(path.read_text())
    A=[list(map(Q,r)) for r in data["A"]];b=list(map(Q,data["b"]))
    D=lcm(*(x.denominator for row in A for x in row))
    M=[[(j,int(D*x)) for j,x in enumerate(row) if x] for row in A]
    counts=[0]*14;grades=[];accepted=[];failures=[]
    start=perf_counter()
    for n,bs in tree_witness_bases(13,M,D,counts):
        grades.append(len(bs))
        for v,t in bs:
            assert size(t)==n
            assert exact_row(A,t)==S.Matrix([[S.Rational(Q(n*x,v[-1])) for x in v[:-1]]+[1]])
            defect=n*sum(w*x for w,x in zip(b,v[:-1]))-v[-1]
            if n<=12:
                assert defect==0
                accepted.append(([n*x for x in v[:-1]]+[v[-1]],t))
            elif defect:failures.append((t,str(Q(defect,v[-1]))))
    joint=_rational_rows(accepted,True)
    assert len(joint)==26 and failures
    print("p12 widths/ranks",len(A),grades,"candidates",sum(counts[:13]),sum(counts),
          "joint",len(joint),"time",perf_counter()-start,flush=True)
    print("first failing tree and relative defect",failures[0],flush=True)

def size(t):return 1+sum(size(u) for u in t)
if __name__=="__main__":main()
