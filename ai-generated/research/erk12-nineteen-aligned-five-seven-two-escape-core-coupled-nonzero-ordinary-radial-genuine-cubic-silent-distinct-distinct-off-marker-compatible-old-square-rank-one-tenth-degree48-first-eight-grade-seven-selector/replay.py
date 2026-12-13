"""Held one literal rank-direction remainder; no square, signs or stage solve."""
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
PREV = BASE+"off-marker-compatible-old-square-rank-one-tenth-degree48-real-interval-selector"
SRC = "5d29c104c9bcb2e613d9e5b0730bd19b00f6d2a4565377588aca0dd80e17a43c"
REC = "c2df1d40ff97071f12909f12538307276ab017c91d857a65a5415a3356ce7550"
CUT = b"\n    nd = K.mul(B[1],B[1])-4*K.mul(B[0],B[2])\n"
CUT_SHA = "cd260182f9e8e2afa35dc8daddce570150e61b6975a4928552c21f809775c0e4"


def fixed(path,digest):
    with path.open("rb") as f:
        x=f.read(32769)
    if len(x)>32768 or sha256(x).hexdigest()!=digest:
        raise ValueError("wrong checked input: "+str(path))
    return x


def test(env,root,fl,signs):
    need=env["need"]
    need(signs.get("positive_eligible_certified")==20 and signs.get("negative_eligible_certified")==1
         and signs.get("unresolved_embeddings")==0 and signs.get("real_Y_candidates")==40
         and tuple(signs.get("B_coefficients",()))==env["B_HASHES"],
         "the original quadratic nonsquare/live-count receipt")
    h,K,old,B=env["inputs"](fl,root)
    m,w=K.mul,h["wire"]
    need(len(B)==3 and B[2] and tuple(w(b) for b in B)==env["B_HASHES"],
         "original raw tenth quadratic before its degree-two remainder")
    zet,e,j,g,z0,Phi,beta,s,pi,Sigma=(old[i] for i in
            ("zeta","e","j","g","z0","Phi","beta","s","pi","Sigma"))
    p0,p1,p2=(-6*j,-16*zet+18*e-6*j-20,8*zet-6*e+3*j+4)
    C0,C1=(-8*zet-6*e+6*j+20,16*zet-6*e+3*j-4)
    a0,a1=(-e-2*z0,2-2*zet)
    need(g-2*zet==z0 and (p0,p1,p2)==(-2*C0-4*a0,C0-2*C1+4*(a0-a1),C1+4*a1),
         "literal P2 product-coefficient identity")
    M=2*(Phi+2*(zet-beta))
    sixjs=6*m(j,s)
    need(p0 and (p0,p1,p2)==(-m(sixjs,pi),-2*M+m(sixjs,Sigma),M-sixjs),
         "independent P2 old quadratic identity")
    R=[m(B[2],u)-m(p2,v) for u,v in zip((p0,p1,p2),B)]
    need(not R[2],"exact leading cancellation with original B scale")
    nz=[i for i in range(2) if R[i]]
    return dict(status="PAID true first-eight grade-seven rank" if nz else "OPEN zero pure direction",
                active_middle_rank=8 if nz else None,necessary_real_clock_candidates=40,
                B_coefficients=[w(b) for b in B],P2_coefficients=[w(z) for z in (p0,p1,p2)],
                scaled_linear_remainder=[w(R[0]),w(R[1])],nonzero_indices=nz,
                no_psi_test=True,signed_chains=0,head_rows_solved=0)


def main():
    if len(sys.argv)!=1 or not __debug__:
        raise ValueError("one fixed rank-direction test only")
    setrlimit(RLIMIT_CPU,(35,40))
    setrlimit(RLIMIT_AS,(512*2**20,512*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("wrong exact coefficient interface")
    root=Path(__file__).resolve().parent.parent
    source=fixed(root/PREV/"replay.py",SRC)
    if source.count(CUT)!=1:
        raise ValueError("wrong literal source boundary")
    p=source.split(CUT,1)[0]
    if len(p)!=7204 or sha256(p).hexdigest()!=CUT_SHA:
        raise ValueError("wrong original receiver-and-B prefix")
    env={"__name__":"_receiver_and_B_only","__file__":str(root/PREV/"replay.py")}
    exec(compile(p+b"\n    return h,K,old,B\n","<pinned receiver and B coefficient slice>","exec"),env)
    signs=loads(fixed(root/PREV/"receipt.txt",REC))
    try:
        R=test(env,root,fl,signs)
    except env["Open"] as er:
        R=dict(status="OPEN coefficient or rank guard",reason=str(er),active_middle_rank=None)
    line=dumps(R,sort_keys=True,separators=(",",":"))
    if len(line.encode())>8191:
        raise ValueError("output cap")
    print(line,flush=True)


if __name__=="__main__":
    main()
