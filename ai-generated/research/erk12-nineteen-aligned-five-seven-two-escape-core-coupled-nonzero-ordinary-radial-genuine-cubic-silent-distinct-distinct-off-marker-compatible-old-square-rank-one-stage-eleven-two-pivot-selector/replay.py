"""Held two original eleventh pivots on the authenticated tenth field only."""
from hashlib import sha256
from json import dumps,loads
from pathlib import Path
from resource import RLIMIT_AS,RLIMIT_CPU,setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
PREV = BASE+"off-marker-compatible-old-square-rank-one-tenth-degree48-real-interval-selector"
ST11 = BASE+"off-marker-compatible-old-square-rank-one-stage-eleven-raw-bridge"
SRC = "5d29c104c9bcb2e613d9e5b0730bd19b00f6d2a4565377588aca0dd80e17a43c"
REC = "c2df1d40ff97071f12909f12538307276ab017c91d857a65a5415a3356ce7550"
ST11_SHA = "a27783838e8c1ec2680e1175a6cefb762ca719aa7b5a7c33ad1adef4d368bcc6"
CUT = b"\n    nd = K.mul(B[1],B[1])-4*K.mul(B[0],B[2])\n"
CUT_SHA = "cd260182f9e8e2afa35dc8daddce570150e61b6975a4928552c21f809775c0e4"
RET0 = b'pre+b"\\n    return BB.a\\n"'
RET1 = b'pre+b"\\n    return BB.a,Ig.a,Ip.a,Xi.a,Lc.a\\n"'
BIND0 = b'B = Benv["screen"](h,K,r,old,stats,{})'
BIND1 = b'B,Ig,Ip,Xi,Lc = Benv["screen"](h,K,r,old,stats,{})'


def fixed(path,h):
    with path.open("rb") as f:
        s=f.read(32769)
    if len(s)>32768 or sha256(s).hexdigest()!=h:
        raise ValueError("invalid exact source input: "+str(path))
    return s


def calc(env,fl,root,rec):
    need=env["need"]
    rows=rec.get("intervals",[])
    neg=[r for r in rows if r.get("B_discriminant_sign")==-1]
    need(rec.get("positive_eligible_certified")==20 and rec.get("negative_eligible_certified")==1
         and rec.get("unresolved_embeddings")==0 and rec.get("real_Y_candidates")==40
         and tuple(rec.get("B_coefficients",()))==env["B_HASHES"]
         and len(neg)==1 and neg[0].get("embedding")==9 and neg[0].get("old_signs")==[1,1],
         "observed tenth field and distinct old square classes")
    h,K,d,B,Ig,Ip,Xi,Lc=env["inputs"](fl,root)
    need(len(B)==3 and B[2] and B[0] and tuple(h["wire"](f) for f in B)==env["B_HASHES"],
         "fixed genuine quadratic and nonzero constant")
    need(len(Ig)<=3 and len(Ip)<=3 and 1<=len(Xi)<=2 and 1<=len(Lc)<=2
         and Xi[0] and d["Phi"] and d["pi"],"original compensated row degree and scale guards")
    m,w=K.mul,h["wire"]
    a=(Xi[1] if len(Xi)==2 else K.zero)+(Lc[1] if len(Lc)==2 else K.zero)

    def linprod(u,v):
        need(len(u)==2 and len(v)<=3,"padded affine times quadratic cap")
        r=[K.zero]*4
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                r[i+j]=r[i+j]+m(x,y)
        return r

    def test(u,f):
        L=linprod([m(4*d["Phi"],c) for c in u],Ig)
        R=linprod([m(5*d["pi"],c) for c in f],Ip)
        A=[K.red(x-y) for x,y in zip(L,R)]
        deg=max([i for i,c in enumerate(A) if c],default=-1)
        n=max(0,deg-1)
        for j in range(deg,1,-1):
            c=A[j]
            A=[m(B[2],x) for x in A]
            for i in range(3):
                A[j-2+i]=K.red(A[j-2+i]-m(c,B[i]))
            need(not A[j],"exact pseudo-remainder high coefficient cancellation")
        need(not any(A[2:]),"literal linear remainder cap")
        return dict(division_free_remainder=[w(A[0]),w(A[1])],
                    leading_scale_power=n,nonzero=bool(A[0] or A[1]))

    y=test([K.zero,K.one],[Xi[0],a])
    # S(X)=b2*Y' at X=Y, so the scale on the conjugate read is 4*Phi*b2*Y'.
    S=[-B[1],-B[2]]
    other=test(S,[m(B[2],Xi[0])+m(a,S[0]),m(a,S[1])])
    need(y["nonzero"] or other["nonzero"],"two common roots would contradict the original unit D_g")
    return dict(Y_pivot=y,Y_conjugate_pivot=other,
                status="PAID common-pivot-free original eleventh head" if y["nonzero"] and other["nonzero"]
                       else "OPEN exact old Y repeat pivot" if not y["nonzero"]
                       else "OPEN exact new conjugate singular pivot",
                head_rows_solved=0,signed_chains=0,unchecked_Psi=True)


def main():
    if not __debug__ or len(sys.argv)!=1:
        raise ValueError("fixed two-slot pivot read only")
    setrlimit(RLIMIT_CPU,(35,40))
    setrlimit(RLIMIT_AS,(512*2**20,512*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("wrong pinned interface")
    root=Path(__file__).resolve().parent.parent
    fixed(root/ST11/"SHA256SUMS",ST11_SHA)
    B=fixed(root/PREV/"replay.py",SRC)
    if B.count(CUT)!=1:
        raise ValueError("wrong sealed coefficient cut")
    p=B.split(CUT,1)[0]
    if len(p)!=7204 or sha256(p).hexdigest()!=CUT_SHA or p.count(RET0)!=1 or p.count(BIND0)!=1:
        raise ValueError("wrong coefficient prefix or return adapter")
    p=p.replace(RET0,RET1).replace(BIND0,BIND1)
    env={"__name__":"_raw_paid_head_coefficients","__file__":str(root/PREV/"replay.py")}
    exec(compile(p+b"\n    return h,K,old,B,Ig,Ip,Xi,Lc\n","<pinned raw head coefficient outputs>","exec"),env)
    try:
        o=calc(env,fl,root,loads(fixed(root/PREV/"receipt.txt",REC)))
    except env["Open"] as er:
        o=dict(status="OPEN coefficient or arithmetic guard",reason=str(er))
    r=dumps(o,sort_keys=True,separators=(",",":"))
    if len(r.encode())>8191:
        raise ValueError("stdout cap")
    print(r,flush=True)


if __name__=="__main__":
    main()
