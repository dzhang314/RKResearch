"""Strengthen the certified twenty-stage real order-13 witness's scalar rule."""
from hashlib import sha256
from pathlib import Path

pred=Path(__file__).resolve().parent.parent / "dirk14-degree-seven-half-trapezoid-local-origin-order13"
assert sha256((pred/"SHA256SUMS").read_bytes()).hexdigest()==(
    "0dbd3436f432cf518b0ceb4969c2fd72b38cf52012143954010bcde3e04bdef9"
)
blob=(pred/"replay.py").read_bytes()
assert sha256(blob).hexdigest()==(
    "a150de4b74bd9d912a12bb9ce15aa9088b278bed268e14a4b65286f0ed45f5e4"
)
source=blob.decode()


def once(old,new):
    global source
    assert source.count(old)==1
    source=source.replace(old,new)


# Same old spectral embedding, actual Phi/Psi contacts, and fold.
# The scalar rule now pays two hull moments, both exactly linear
# in the coefficients of the unknown monic quadratic.
once("""    xfirst=[B(Q(i,7))for i in range(1,5)]
    C0=hull(ox+xfirst+[x6,z])
    x5=im(C0,1)/nz(im(C0))
    yr=xfirst+[x5,x6,z]
""","""    xfirst=[B(Q(i,7)) for i in range(1,4)]
    fixed=hull(ox+xfirst+[x6,z])
    m=[im(fixed,j) for j in range(4)]
    sz,pz=solve([[-m[1],m[0]],[-m[2],m[1]]],[-m[2],-m[3]])
    dd=sz*sz-4*pz
    assert B("0.361")<dd<B("0.363")
    x4,x5=(sz-dd.sqrt())/2,(sz+dd.sqrt())/2
    assert B("0.155")<x4<B("0.156") and B("0.756")<x5<B("0.758")
    new_hull=hull(ox+xfirst+[x4,x5,x6,z])
    intersects(im(new_hull),Z)
    intersects(im(new_hull,1),Z)
    yr=xfirst+[x4,x5,x6,z]
""")
# The first two original D3 heights already determine an
# affine target.  The old proof allows any theta*P2 target
# with those two original readings; this pays one more pad.
once("    s3=interp(3,[w[i]*(dot(L[i],p[3])-X[i]**4/4)/nz(W[i])for i in (1,2)]+[Z])",
     "    s3=interp(2,[w[i]*(dot(L[i],p[3])-X[i]**4/4)/nz(W[i])for i in (1,2)])")
once("""    defect=nz(14*dot(b,[x**13 for x in c])-O)
    assert B("1.08253e-6")<defect<B("1.08255e-6")
    print("Twenty literal lower-triangular stages and a strictly nonzero original order-14 bush.",flush=True)
""","""    tests(D3,4)
    for j in range(14):
        intersects(dot(b,[x**j for x in c]),O/(j+1))
    defect=nz(112*dot(b,mul([x**5 for x in c],apply(A0,[x**7 for x in c])))-O)
    assert B("-0.000340366597")<defect<B("-0.000340366596")
    print("Twenty literal lower-triangular stages; exact scalar degree 13 and actual D3 on BP4.",flush=True)
    print("The original order-14 mixed bush 112 b^T c^5 A(c^7)-1 lies in (-0.000340366597,-0.000340366596).",flush=True)
""")
# Checked immutable input; no dependency is written or changed.
scope={"__name__":"degree13_scalar_replay","__file__":str(pred/"replay.py")}
exec(compile(source,str(pred/"replay.py"),"exec"),scope)
A,b,c=scope["physical"]()
scope["all_trees"](A,b)
