#!/usr/bin/env python3
"""Held degree-eight Bezout rank gate from the three actual unpaid-h5 scalar equations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE="ai-generated/research/"
CO="erk12-live-terminal-rho-saturated-h5-coefficients/"
UP="erk12-live-terminal-rho-unpaid-h5-two-cubic-hosts/"
GS="erk12-live-terminal-rho-unpaid-h5-gs-zero-cut/"
MO="erk12-live-terminal-rho-regular-h5-projection/"
CO_REC,UP_REC=CO+"receipt.json",UP+"receipt.json"
GS_PROOF=GS+"README.md"
MO_CHECK,MO_PROOF=MO+"check_regular_h5_projection.py",MO+"written-regular-h5-projection.md"
PROOF="c24f968a9bb3e00e2840cf29acaa32839c8558e2c17bfa789af73697726278c4"
CO_CHECK="1b53001dd4e11a0c929596f91c41bf3843e8a4f7ca01998f071e484ef08324bf"
UP_CHECK="5afebac29c0156ec1d57941ef89ef3361f9743e1a217b94d783d0d08e9941669"
PIN={
    CO_REC:"f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c",
    CO+"SHA256SUMS":"4afc4f83b3150db23f0524ca33cf5e90786ec374158ad8033beb30d663a39ac0",
    UP_REC:"4e25dd534f65b8ff8a870a6d8fc1bc5e8234ba6bc1771bceba1e19577c225d92",
    UP+"SHA256SUMS":"ed38cd3be378c6c63b4d1d72b8c8e074e3bf71cda567e260169321cb98cf1732",
    GS_PROOF:"7ed18d403942bb90ee74255e0f0c954cd0b5f84a48792a30ba997dc49d3a73cc",
    GS+"SHA256SUMS":"daa0545f8586f741ba1a6f849c7244e41d3902682457bae2a03e20f0aec29af4",
    MO_CHECK:"1de0272c3f437016f702fbf1b7da23141f4bb8c6d09d2c1957195cc6e4835613",
    MO_PROOF:"eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a",
}
CAP={"bytes_each":65536,"receipt_bytes":32768,"interval_ops":4600,"integer_divisions":0,
     "register_bits":4096,"dimension":8,"max_row_shift":2048,
     "external_wall_seconds":12,"external_memory_mib":128}
HEX=re.compile(r"-?0x[0-9a-f]+\Z")
SIXTY_OVER=(60,30,20,15,12)


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def auth(path,digest):
    with path.open("rb") as f:
        raw=f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==digest,
         "pinned bytes: "+str(path))
    return raw


def read(a,v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v),"outward dyadic pair")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def ingress(repo,proof):
    auth(proof,PROOF)
    raw={k:auth(repo/BASE/k,h) for k,h in PIN.items()}
    for d,key in ((CO,CO_REC),(UP,UP_REC),(GS,GS_PROOF)):
        manifest={name:h for h,name in
                  (z.split() for z in raw[d+"SHA256SUMS"].decode("ascii").splitlines())}
        need(manifest[Path(key).name]==PIN[key],"canonical archive manifest: "+d)
    coeff,prior=map(json.loads,(raw[CO_REC],raw[UP_REC]))
    need(coeff["status"]=="SATURATED_H5_COEFFICIENT_ENCLOSURES"
         and coeff["checker_sha256"]==CO_CHECK and coeff["endpoint_scale"]=="2^-768"
         and coeff["moment_scale"]==3600 and prior["checker_sha256"]==UP_CHECK
         and prior["endpoint_scale"]=="2^-768" and prior["total_ops"]==379
         and prior["counts"]["divide"]==0 and prior["inputs"][CO_REC]==PIN[CO_REC]
         and prior["e_g_guard"]["status"]=="NONZERO_PADDED_E_G_EXCLUDES_E_ZERO_ON_REGULAR_CANDIDATES"
         and prior["e_g_guard"]["sign"]==-1 and prior["p_bound_if_both_certified"]==11,
         "accepted exact e/g guard and its fixed affine moments")
    filename=repo/BASE/MO_CHECK
    old={"__name__":"_accepted_moment_primitives_only","__file__":str(filename)}
    exec(compile(raw[MO_CHECK],str(filename),"exec",dont_inherit=True),old)
    a,gamma,Mbase=old["ingress"](repo,repo/BASE/MO_PROOF)
    need(a["NOPS"]<=27 and a["CT"]["divide"]==0,"only fixed archived moment ingress")
    a["CAP"]=dict(a["CAP"],interval_ops=CAP["interval_ops"],integer_divisions=0,
                  register_bits=CAP["register_bits"])
    a["CT"]["dyadic_row_scale"]=0

    def bank(k,n):
        raw=coeff["reverse_read"][k]
        need(len(raw)==n and all(len(x)==2 for x in raw),"exact affine F/G bank")
        return tuple(tuple(read(a,z) for z in x) for x in raw)

    e=tuple(read(a,x) for x in prior["e_p0_p1"])
    g=tuple(read(a,x) for x in prior["g_p0_p1_p2"])
    need(len(e)==2 and len(g)==3,"actual affine e and padded quadratic g")
    return a,old,gamma,Mbase,bank("F",3),bank("G",2),e,g


def polynomials(a,old,gamma,Mbase,F,G,e,g):
    Z,O,rho=a["Z"],a["O"],a["RHO"]
    pm,pa,ps=old["poly"](a)
    A,A1,A2=F
    B0,B1=G
    mid=O+gamma

    def sc(v,x):
        return tuple(x*y for y in v)

    def neg(v):
        return tuple(x.by(-1) for x in v)

    def ua(f,h,subtract=False):
        n=max(len(f),len(h))
        fc,hc=list(f)+[(Z,)]*(n-len(f)),list(h)+[(Z,)]*(n-len(h))
        op=ps if subtract else pa
        return tuple(tuple(op(x,y)) for x,y in zip(fc,hc,strict=True))

    def us(f,h):
        return ua(f,h,True)

    def um(f,h):
        out=[(Z,)]*(len(f)+len(h)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(h):
                out[i+j]=tuple(pa(out[i+j],pm(x,y)))
        return tuple(out)

    def weight(m0,m1,m2):
        return mid*m1-m2-gamma*m0

    def M_read(m):
        return tuple(weight(*m[i:i+3]).by(60) for i in range(4))

    M=tuple(tuple(z) for z in zip(M_read(Mbase[1:]),M_read(neg(Mbase[:-1])),strict=True))
    H=tuple((Mbase[0]-Mbase[k+1]).by(SIXTY_OVER[k]) for k in range(5))
    HF=tuple(weight(*H[k:k+3]) for k in range(3))
    Ah=((HF[1],),(HF[0].by(-1),))
    Bh=((HF[2],),(HF[1].by(-1),))
    Xi2=(e[1].by(-1),)
    d,S,W=(A1,neg(A)),(A2,neg(A1)),(B1,neg(B0))
    L0,L1,L2=tuple((M[i+1],neg(M[i])) for i in range(3))
    L3=tuple(ps(A1,sc(A,rho)))
    t=(neg(sc(g,rho)),g)
    K1=us(um(d,L1),um(W,L0))
    K2=us(um(d,L2),um(W,L1))
    Q=ua(um(d,t),um((e,),K1))
    U=ua(um(S,t),um((e,),K2))

    def c_row(d_,S_,e_):
        return us(us(um((Xi2,),us(um(d_,L1),um(S_,L0))),
                     um((L3,),us(um(d_,Bh),um(S_,Ah)))),
                  um((e_,),us(um(Ah,L1),um(Bh,L0))))

    C=c_row(tuple((x[0],) for x in d),tuple((x[0],) for x in S),(e[0],))
    cross=c_row(d,S,e)
    need(len(Q)==len(U)==len(C)==len(cross)==3
         and all(len(x)==4 for x in (*Q,*U))
         and all(len(x)==2 for x in C) and all(len(x)==3 for x in cross),
         "exact padded u/p degrees, no arbitrary trimming")
    exact_zero_overlap=[]
    C_check=[]
    for r,s in zip(C,cross,strict=True):
        need(not s[2].sign(),"p squared vanishes exactly by the repeated determinant row")
        exact_zero_overlap.append(s[2].enc())
        C_check.append(tuple(r[j].meet(s[j]) for j in range(2)))
    return Q,U,tuple(C_check),exact_zero_overlap


def projection(a,old,Q,U,C):
    pm,pa,ps=old["poly"](a)
    q0,q1,q2=Q
    u0,u1,u2=U
    c0,c1,c2=C
    D=pa(ps(pm(q0,ps(pm(u1,c2),pm(u2,c1))),
            pm(q1,ps(pm(u0,c2),pm(u2,c0)))),
         pm(q2,ps(pm(u0,c1),pm(u1,c0))))
    I=ps(pm(q2,c0),pm(q0,c2))
    J=ps(pm(q2,c1),pm(q1,c2))
    K=ps(pm(q1,c0),pm(q0,c1))
    R=ps(pm(I,I),pm(J,K))
    need(len(D)==8 and len(R)==9,"padded degree seven and eight projection arrays")
    return D,R


def bezout(a,D,R):
    n=CAP["dimension"]
    Z=a["Z"]
    D=list(D)+[Z]
    need(n==8 and len(D)==len(R)==n+1,"degree-eight pair for the finite-root test")
    mat=[[Z for _ in range(n)] for _ in range(n)]
    for i in range(1,n+1):
        for j in range(i):
            c=D[i]*R[j]-D[j]*R[i]
            for k in range(i-j):
                r,s=i-1-k,j+k
                mat[r][s]=mat[r][s]+c
    return mat


def normalize(a,row):
    largest=max(max(abs(x.lo),abs(x.hi)) for x in row)
    if not largest:
        return row,0
    k=a["BITS"]+1-largest.bit_length()
    need(abs(k)<=CAP["max_row_shift"],"bounded exact row normalization power")
    if k>0:
        return [x.by(1<<k) for x in row],k
    if k<0:
        def shift(x):
            a["tick"]("dyadic_row_scale")
            return a["I"](x.lo>>-k,-((-x.hi)>>-k))
        return [shift(x) for x in row],k
    return row,k


def full_rank(a,mat):
    rows=[normalize(a,r) for r in mat]
    M=[x for x,k in rows]
    starting=[k for x,k in rows]
    chain=[]
    dsign=1

    def lower_abs(x):
        return x.lo if x.lo>0 else -x.hi if x.hi<0 else 0

    while M:
        n=len(M)
        need(all(len(r)==n for r in M),"square active block")
        pos=max(((i,j) for i in range(n) for j in range(n)),
                key=lambda ij:lower_abs(M[ij[0]][ij[1]]))
        i,j=pos
        if not lower_abs(M[i][j]):
            exact_zero=all(x.zero() for row in M for x in row)
            return {"status":"UNRESOLVED_EXACT_ZERO_BLOCK" if exact_zero
                             else "UNRESOLVED_NO_SEPARATED_PIVOT",
                    "active_size":n,"pivot_chain":chain,"starting_row_shifts":starting}
        if i:
            M[0],M[i]=M[i],M[0]
            dsign=-dsign
        if j:
            for r in M:
                r[0],r[j]=r[j],r[0]
            dsign=-dsign
        p=M[0][0]
        rec={"active_size":n,"pivot_at":list(pos),"pivot":p.enc(),"pivot_sign":p.sign()}
        if n==1:
            chain.append(rec)
            return {"status":"CERTIFIED_FULL_RANK_EXCLUDES_REGULAR_UNPAID_H5",
                    "bezout_determinant_sign":dsign*p.sign(),
                    "pivot_chain":chain,"starting_row_shifts":starting}
        if n%2:
            dsign*=p.sign()
        out,shifts=[],[]
        for r in M[1:]:
            h=r[0]
            canceled=p*h-h*M[0][0]
            need(not canceled.sign(),"leading coordinate cancels analytically")
            v,k=normalize(a,[p*r[l]-h*M[0][l] for l in range(1,n)])
            out.append(v)
            shifts.append(k)
        rec["trailing_positive_power_of_two_shifts"]=shifts
        chain.append(rec)
        M=out
    raise AssertionError("nonempty degree-eight Bezout test")


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--zero-free-proof",type=Path,required=True)
    args=ap.parse_args()
    a,old,gamma,Mbase,F,G,e,g=ingress(args.repo,args.zero_free_proof)
    Q,U,C,zero_slots=polynomials(a,old,gamma,Mbase,F,G,e,g)
    D,R=projection(a,old,Q,U,C)
    outcome=full_rank(a,bezout(a,D,R))
    need(a["CT"]["divide"]==0 and a["NOPS"]<=CAP["interval_ops"],"one bounded no-division matrix read")
    out={"scope":"live distinct normalized (rho,1), d!=0 and h5 not assumed: three genuine scalar cuts",
         "not_claimed":"no conclusion for other placements or collisions or any unrestricted RK bound",
         "no_root_scan":True,
         "degree_caps":{"Q_omega":[3,2],"U_omega":[3,2],"C":[1,2],
                        "D_pr":7,"R_pr":8,"Bezout_dimension":8},
         "C_p_squared_exactly_zero_overlap_enclosures":zero_slots,
         "D_pr_ascending":[x.enc() for x in D],"R_pr_ascending":[x.enc() for x in R],
         "moment_scale":3600,"D_pr_scale":3600**9,"R_pr_scale":3600**12,
         "unrescaled_bezout_entry_scale":3600**21,"endpoint_scale":"2^-768",
         "rank_test":outcome,"inputs":PIN,"proof_sha256":PROOF,
         "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
         "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"]}
    data=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(data.encode("utf-8"))<=CAP["receipt_bytes"],"bounded zero-free receipt")
    print(data)


if __name__=="__main__":
    main()
