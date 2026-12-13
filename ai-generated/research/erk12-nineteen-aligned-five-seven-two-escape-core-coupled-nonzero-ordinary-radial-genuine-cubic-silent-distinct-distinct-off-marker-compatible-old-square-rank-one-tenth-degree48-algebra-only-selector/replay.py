"""Held fraction-free tenth support on one degree-48 field; no signs or stage solve."""
from base64 import b64encode
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from time import process_time
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
PREV = BASE + "off-marker-compatible-old-square-rank-one-two-real-field-selector"
BRIDGE = BASE + "off-marker-compatible-old-square-rank-one-tenth-bridge"
PREV_SRC = "fca7797dc2c9efde50eeddbe141382a6d51fd65b96420079a8eade85cb134cbd"
PREV_REC = "83fa78be47b3e9d3ae3180904e7125212ec5da78fbbf730be567d56e01f357c6"
BRIDGE_MANIFEST = "8c3592efbdd18fc4dab891f1bb6d9c8c99e5642a1e4ae9ebee91ae7df276ffe8"
CUT = b"\n    tests = [K.one,nq,nt,m(nq,nt)]\n"
CUT_SHA = "ac2d8aae09d076b191455523b18322f93ead516d2179ca8985219df6808df60b"
OLD_QUERIES = [24,22,20,18]
OLD_PRODUCTS, NEW_PRODUCTS, INVERSIONS = 4096, 2048, 20
PREM_STEPS, OUTPUT_CAP, R_RAW_CAP, PROGRESS_CAP = 256, 32768, 16384, 4096
START = process_time()
PROGRESS = 0


def fixed(path, digest, cap=16384):
    with path.open("rb") as f:
        data = f.read(cap+1)
    if len(data)>cap or sha256(data).hexdigest()!=digest:
        raise ValueError("wrong bounded pinned input: "+str(path))
    return data


def progress(label, **extra):
    global PROGRESS
    msg = dumps(dict(phase=label,cpu_s=round(process_time()-START,3),**extra),sort_keys=True)+"\n"
    PROGRESS += len(msg.encode())
    if PROGRESS>PROGRESS_CAP:
        raise ValueError("stderr progress cap")
    sys.stderr.write(msg)
    sys.stderr.flush()


def context(fl, root):
    fixed(root/BRIDGE/"SHA256SUMS",BRIDGE_MANIFEST,4096)
    old = list(map(loads,fixed(root/PREV/"receipt.txt",PREV_REC,4096).splitlines()))
    if (len(old)!=3 or old[0].get("degree")!=9 or old[0].get("admissible_real_embeddings")!=0
        or old[1].get("degree")!=48 or old[1].get("queries")!=OLD_QUERIES
        or old[1].get("simultaneous_signs")!={"++":21,"+-":2,"-+":1,"--":0}
        or old[2].get("unclassified_fields")!=0):
        raise ValueError("wrong observed real ingress")
    source = fixed(root/PREV/"replay.py",PREV_SRC)
    if source.count(CUT)!=1:
        raise ValueError("wrong coefficient-only boundary")
    pre = source.split(CUT,1)[0]
    if len(pre)!=9093 or sha256(pre).hexdigest()!=CUT_SHA:
        raise ValueError("wrong coefficient-only prefix")
    # The only appended line returns the paid coefficients. None of the old
    # four signed queries, main loop, or degree-nine field arithmetic is imported.
    env = {"__name__":"_old_exact_coefficients_only","__file__":str(root/PREV/"replay.py")}
    exec(compile(pre+b"\n    return locals()\n","<pinned old coefficients only>","exec"),env)
    path = root/env["PROJ"]
    rr = env["fields"](fixed(path/"receipt.txt",env["REC_SHA"],8192))[1]
    if rr.get("degree")!=48:
        raise ValueError("wrong single authorized field")
    provider = env["prefix"](path/"replay.py")
    progress("start-old-literal-coefficients")
    (fbd,F),(gbd,G) = provider["build"](fl,provider["midpoint"]())
    if fbd!=(14,5) or gbd!=(18,6):
        raise ValueError("wrong old coefficient degree")
    K = env["Field"](fl,rr["factor"])
    need,wire = env["need"],env["wire"]
    stats = dict(old_products=0,new_products=0,field_inversions=0,
                 inverse_cache_hits=0,pseudo_steps=0)
    mul0,inv0 = K.mul,K.inv
    cache = []

    def old_mul(*args):
        stats["old_products"] += len(args)
        need(stats["old_products"]<=OLD_PRODUCTS,"old field multiplication cap")
        return mul0(*args)

    def inv(v):
        for x,w in cache:
            if x==v:
                stats["inverse_cache_hits"] += 1
                return w
        stats["field_inversions"] += 1
        need(stats["field_inversions"]<=INVERSIONS,"checked field inverse cap")
        ans = inv0(v)
        cache.append((v,ans))
        return ans

    K.mul,K.inv = old_mul,inv
    progress("start-old-r-gcd")
    r,degs = env["head"](F,G,K)
    need(degs==old[1]["receiver_euclid_degrees"] and wire(r)==old[1]["receiver_wire"],
         "authenticated old affine r")
    progress("paid-old-r",old_products=stats["old_products"],field_inversions=stats["field_inversions"])
    D = env["old_guards"](K,r,{"exact_guard_groups":[]})
    need(D is not None and [wire(D["nq"]),wire(D["nt"])]==old[1]["discriminant_wires"],
         "authenticated old scalar/discriminant guards")
    ar,dr = env["bits"](r,env["FIELD_BITS"])
    items = [len(ar),dr]+ar
    sizes = [max(1,(i.bit_length()+7)//8) for i in items]
    size = sum(5+n for n in sizes)
    capsule = dict(r_wire=old[1]["receiver_wire"],r_wire_bytes=size)
    if size<=R_RAW_CAP:
        raw = b"".join(bytes([i<0])+n.to_bytes(4,"big")+abs(i).to_bytes(n,"big")
                       for i,n in zip(items,sizes))
        need(len(raw)==size and sha256(raw).hexdigest()==capsule["r_wire"],
             "raw receiver encoding must match the inherited digest")
        capsule["r_wire_b64"] = b64encode(raw).decode("ascii")
    else:
        capsule["r_wire_b64"] = None
    K.mul = mul0
    progress("paid-old-frame",old_products=stats["old_products"],field_inversions=stats["field_inversions"])
    return env,K,r,D,stats,capsule


def screen(env,K,r,d,stats,capsule):
    need,trim,wire,bits = (env[i] for i in ("need","trim","wire","bits"))
    c = K.c

    def m(*us):
        p = K.one
        for u in us:
            if not p or not u:
                return K.zero
            if p==K.one:
                p = u if isinstance(u,K.Q) else K.Q([u])
            elif u!=K.one:
                stats["new_products"] += 1
                need(stats["new_products"]<=NEW_PRODUCTS,"new native field multiplication cap")
                p = K.red(p*u)
        return p

    K.mul = m
    iv = K.inv

    def coefficient(v):
        p = v if isinstance(v,K.Q) else K.Q([v])
        need(p.degree()<48,"unexpected unreduced field coefficient")
        bits(p,env["FIELD_BITS"])
        return p

    class P:
        __slots__ = ("a",)

        def __init__(self,a=()):
            if isinstance(a,P):
                self.a = a.a
                return
            self.a = trim(coefficient(v) for v in (a if isinstance(a,(tuple,list)) else (a,)))
            need(len(self.a)<=11,"clock register degree cap ten")

        def __getitem__(self,i):
            return self.a[i] if 0<=i<len(self.a) else K.zero

        def deg(self):
            return len(self.a)-1

        def leader(self):
            return self.a[-1]

        def __bool__(self):
            return bool(self.a)

        def __eq__(self,b):
            return self.a==P(b).a

        def __add__(self,b):
            b = P(b)
            return P([self[i]+b[i] for i in range(max(len(self.a),len(b.a)))])

        __radd__ = __add__

        def __neg__(self):
            return P([-a for a in self.a])

        def __sub__(self,b):
            return self+(-P(b))

        def __rsub__(self,b):
            return P(b)+(-self)

        def __mul__(self,b):
            b = P(b)
            if not self or not b:
                return P()
            n = len(self.a)+len(b.a)-1
            need(n<=11,"uncut clock product degree cap ten")
            z = [K.zero]*n
            for i,a in enumerate(self.a):
                if a:
                    for j,u in enumerate(b.a):
                        if u:
                            z[i+j] = z[i+j]+m(a,u)
            return P(z)

        __rmul__ = __mul__

        def __pow__(self,n):
            need(type(n) is int and 0<=n<=5,"physical power cap")
            p = P(1)
            for _ in range(n):
                p *= self
            return p

        def scale(self,s):
            if not s:
                return P()
            if s==K.one:
                return self
            return P([m(a,s) for a in self.a])

        def shift(self,j):
            need(j>=0 and len(self.a)+j<=11,"clock shift register cap")
            return P([K.zero]*j+self.a) if self else P()

        def digest(self):
            return [wire(p) for p in self.a]

    one,x = P(1),P((0,1))
    dx = x-2
    f = -x*x*dx

    def prem(A,B):
        if B.deg()==0:
            return P()
        need(B.deg()>0,"nonzero pseudo-divisor")
        ell,dB = B.leader(),B.deg()
        for j in range(A.deg(),dB-1,-1):
            stats["pseudo_steps"] += 1
            need(stats["pseudo_steps"]<=PREM_STEPS,"clock pseudo-elimination cap")
            aj = A[j]
            A = A.scale(ell)
            if aj:
                A = A-B.shift(j-dB).scale(aj)
            need(A.deg()<j,"exact high-index cancellation")
        return A

    def split(B,test):
        # Returned disjoint geometric parts: test-zero, test-nonzero.
        if B.deg()==0:
            return one,one
        need(1<=B.deg()<=2,"fixed two-slot projective split")
        R = prem(test,B)
        if not R:
            return B,one
        if R.deg()==0:
            return one,B
        need(B.deg()==2 and R.deg()==1,"expected affine pseudo-remainder")
        b0,b1,b2,r0,r1 = B[0],B[1],B[2],R[0],R[1]
        s2 = m(r1,r1)
        if m(b0,s2)-m(b1,r0,r1)+m(b2,r0,r0):
            return one,B
        other = P((m(b1,r1)-m(b2,r0),m(b2,r1)))
        need(other.deg()==1 and R*other==B.scale(s2)
             and m(R[0],other[1])!=m(R[1],other[0]),
             "exact projective split multiply-back and separability")
        return R,other

    def monic_div(A,B):
        need(B.leader()==K.one,"monic-only original anchor division")
        lead = B.deg()
        q = [K.zero]*max(0,A.deg()-lead+1)
        for j in range(len(q)-1,-1,-1):
            q[j] = A[j+lead]
            A = A-B.shift(j).scale(q[j])
            need(A.deg()<j+lead,"exact division cancellation")
        return P(q),A

    def coordinate(B):
        # W=ell*Y. For D>=deg(F), view(F,D) evaluates ell**D*F(Y).
        ell,D = B.leader(),B.deg()
        need(1<=D<=2 and ell,"nonzero projective scale")
        powers = [K.one]
        for j in range(5):
            powers.append(m(powers[-1],ell))
        U = P([m(B[i],powers[D-1-i]) for i in range(D)]+[K.one])

        def lift(F,D):
            need(0<=D<=5 and F.deg()<=D,"projective clock degree padding")
            return P([m(a,powers[D-j]) for j,a in enumerate(F.a)])

        need(lift(B,D)==U.scale(ell),"projective coordinate multiply-back")
        return U,ell,lambda p,h: prem(lift(p,h),U)

    A,B,t,j,q,e = (d[k] for k in ("A","B","t","j","q","e"))
    pi,s,zet,g0,z0,Phi = (d[k] for k in ("pi","s","zeta","g","z0","Phi"))
    invA = iv(A)
    a = 4*m(d["h"],iv(m(A,d["fr"])))
    kap12 = a-4*m(d["b3"],invA)
    D = -3*x+P(m(16*B-5*A,invA))+(x-1).scale(kap12)
    J = (x-P(r)).scale(a)
    Zs = dx.scale(zet)+P(g0)
    T = x*x-x.scale(d["Sigma"])+P(pi)
    Q = x*x-x.scale(e)+P(j)
    Bo = (x-1)*Q
    ds = D[1]-m(a,zet)
    need(ds and x*D-J*Zs==T.scale(ds) and m(ds,pi)==m(a,r,z0)
         and prem(Q,dx)==P(q),"literal original secant and q")
    chi = K.one-m(c(3,2),j,s)
    Mp = (x-1).scale(m(c(4,5),Phi))-dx.scale(q)  # true Phi*M_plus
    Lc = dx.scale(m(c(4,5),zet-chi))+P(m(c(1,5),4*g0+2-e-4*chi))
    Xi = 3*Mp-2*Lc
    need(Lc and 5*Xi==x.scale(16*zet-6*e+3*j-4)+P(-8*zet-6*e+6*j+20),
         "true affine multiplier coefficients")
    Ig = (3*T).scale(j)+(D*Lc).scale(pi)
    Ip = 4*x*Zs+T.scale(2*m(j,s))+D*Mp         # true Phi*C_plus
    Ep = 4*x*x+J*Mp                            # true Phi*E_plus
    BB = (12*x*x+J*Xi).scale(j)+(x*Lc).scale(4*m(a,r,z0))
    need(BB.deg()<=2 and BB[0] and Ig*Ep-(Lc*J*Ip).scale(pi)==T*BB,
         "literal scaled tenth compatibility and nonzero constant")
    out = dict(capsule,degree48=48,raw_degree=BB.deg(),B_coefficients=BB.digest(),
               head_rows_solved=0,old_real_embeddings=21,signed_chains=0,parts=[])
    progress("paid-original-tenth-polynomial",raw_degree=BB.deg(),new_products=stats["new_products"])

    def part(B,tag,**ext):
        if B.deg()>0:
            out["parts"].append(dict(degree=B.deg(),factor=B.digest(),status=tag,**ext))

    def finish(deg,known,quadratic=False):
        need(sum(p["degree"] for p in out["parts"])==deg,"candidate degree accounting")
        return dict(out,radical_degree=deg,operations=stats,
                    known_real_candidates=known,
                    quadratic_real_count="OPEN" if quadratic else None,
                    status="OPEN necessary algebraic support" if known or quadratic
                    else "EMPTY stated tenth algebraic support")

    if BB.deg()==0:
        return finish(0,0)
    M = BB
    if BB.deg()==2 and not (m(BB[1],BB[1])-4*m(BB[0],BB[2])):
        M = P((BB[1],2*BB[2]))  # exact doubled root, retained once
        need(M*M==BB.scale(4*BB[2]),"exact repeated quadratic factor")
    degree = M.deg()
    old1,M = split(M,dx*(x-1))
    part(old1,"EMPTY filled 2 or independently excluded 1",coordinate="Y")
    if M.deg()==2 and not prem(M,T):
        part(M,"EMPTY paper degree-20 late repeat",coordinate="Y")
        return finish(degree,0)

    # The two old discriminants are nonsquares by the pinned real sign table.
    if M.deg()==2 and not prem(M,Q):
        if prem(Ig,Q) or prem(Ip,Q):
            part(M,"EMPTY harmonic repeat restores earlier head",coordinate="Y")
            return finish(degree,0)
        part(M,"OPEN genuine harmonic repeat: both pivots zero",coordinate="Y",k="unpaid")
        return finish(degree,42)
    bad,wd = split(M,Ig)
    both,wp = split(bad,Ip)
    part(both,"EMPTY simultaneous zero raw coefficients at a new clock",coordinate="Y")
    progress("paid-true-pivot-splits",using_Dg=wd.deg(),using_scaled_Cp=wp.deg(),
             new_products=stats["new_products"])
    if wd.deg()==wp.deg()==0:
        return finish(degree,0)

    # One common q^2 scale for both old and new raw square coefficients.
    # The only X division in the anchored coefficients is exact monic X-2.
    q2 = m(q,q)
    u = x.scale(t)
    Pmark = (132*u**5-330*u**4+300*u**3-120*u*u+20*u-1).scale(m(c(-4,3),invA))
    mark_m = P(c(1,3))+dx.scale(m(c(1,3),A+4*B,invA))+((x-1)*dx).scale(m(c(1,12),kap12))
    R0 = f.scale(q2)-Bo.scale(4*q)
    R2 = ((x-1)*((3*x-7).scale(q2)+Q.scale(q))).scale(c(1,3))
    L1,L2 = x.scale(m(c(-3,2),q2)),dx.scale(q2)
    k1 = m(c(15,2),q)+3*(4-e)
    raw1 = (x-1)*(x.scale(m(c(-3,2),q2))*(3*x-7)
                  +Q*(P(-3*q)+dx.scale(k1)))
    part1,err = monic_div(raw1,dx)
    need(not err and part1*dx==raw1,"literal R1 monic filled division multiply-back")
    R1 = part1.scale(c(1,3))
    need(prem(R0,dx)==P(-4*q2) and not prem(R1,dx) and not prem(R2,dx)
         and prem(Pmark,dx)==P(c(-4,3)) and prem(mark_m,dx)==P(c(1,3)),
         "literal common square scale and filled anchors")
    G = prem(f*Zs+x*Bo,T)
    W = prem(Pmark*Zs-mark_m*G,T)
    need(not prem(12*W+x**3*(3*x*x-15*x+20)*Zs-(14-3*x*x-3*x)*G,T),
         "safe original old marker/driver")
    e0 = prem(G*(G.scale(q2)-Zs*R0),T)
    e1 = prem(Zs*(G*R1+W*L1),T)
    e2 = prem(Zs*(G*R2+W*L2),T)
    need(e2 and not prem(6*e2+(Bo*x*x*dx*dx*Zs).scale(m(q,Phi)),T),
         "exact genuine nonzero square column")
    k = e2.deg()
    nu,la0,la1 = e2[k],e0[k],e1[k]
    need(nu and e0.scale(nu)==e2.scale(la0) and e1.scale(nu)==e2.scale(la1),
         "projective affine old square multiply-back")
    out["old_square_projective"] = [wire(v) for v in (nu,la0,la1)]
    progress("paid-old-affine-square",new_products=stats["new_products"])

    linear = 0
    quadratic = False
    for B,I,H,name in ((wd,Ig,f*Ig+(Lc*Bo*J).scale(pi),"D_g"),
                       (wp,Ip,f*Ip+Bo*Ep,"Phi*C_plus")):
        if B.deg()==0:
            continue
        progress("start-one-square-slice",pivot=name,degree=B.deg(),new_products=stats["new_products"])
        U,ell,read = coordinate(B)
        Kscale = wire(ell)
        # All three F_i are ell^10 times the respective q^2-scaled physical
        # square remainders; no inconsistent numerator/denominator rescaling.
        Ii,Hi = read(I,2),read(H,5)
        Wd = prem(read(Pmark,5)*Ii-read(mark_m,2)*Hi,U)
        HI = prem(Hi*Ii,U)
        IW = prem(Ii*Wd,U)
        F0 = prem((Hi*Hi).scale(q2)-HI*read(R0,3),U)
        F1 = prem(HI*read(R1,3)+IW*read(L1,1),U)
        F2 = prem(HI*read(R2,3)+IW*read(L2,1),U)
        S0,S1 = F0.scale(nu)-F2.scale(la0),F1.scale(nu)-F2.scale(la1)
        z,v = split(U,S1)
        zz,bad = split(z,S0)
        spec = dict(coordinate="Z=ell*Y",ell=Kscale,raw_Y_support=B.digest(),pivot=name)
        part(bad,"EMPTY incompatible original first square",**spec)
        if zz.deg():
            part(zz,"OPEN k free in original first square",**spec)
            linear += 21 if zz.deg()==1 else 0
            quadratic = quadratic or zz.deg()==2
        bad,v = split(v,S0+4*S1)
        part(bad,"EMPTY actual k=-4",**spec)
        if not la0:
            bad,v = split(v,S0)
            part(bad,"EMPTY actual square coefficient is zero",**spec)
        if v.deg():
            # Same pseudo-reduction scale on the ratio, including degree drops.
            h = max(S0.deg(),S1.deg())
            need(h>=0,"unpaid retained affine-square coefficient")
            if v.deg()==1:
                # Homogeneous evaluation at the linear quotient, padded
                # to the same degree for both sides. No field inverse.
                vv0,vv1 = v[0],v[1]
                num,den = K.zero,K.zero
                for j in range(h,-1,-1):
                    if j==h:
                        num,den = S0[j],S1[j]
                        p = K.one
                    else:
                        p = m(p,vv1)
                        num = m(num,-vv0)+m(S0[j],p)
                        den = m(den,-vv0)+m(S1[j],p)
                A0,A1 = P(num),P(den)
            else:
                need(v==U,"unsplit quadratic retains its original monic scale")
                A0,A1 = S0,S1
            need(A1,"nonzero retained square direction")
            part(v,"OPEN necessary affine-square support",k_num=A0.digest(),
                 k_den=A1.digest(),**spec)
            linear += 21 if v.deg()==1 else 0
            quadratic = quadratic or v.deg()==2
        progress("done-one-square-slice",pivot=name,new_products=stats["new_products"])
    return finish(degree,linear,quadratic)


def main():
    if not __debug__ or len(sys.argv)!=1:
        raise ValueError("fixed degree48 only")
    setrlimit(RLIMIT_CPU,(95,100))
    setrlimit(RLIMIT_AS,(768*2**20,768*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("pinned exact field interface")
    root = Path(__file__).resolve().parent.parent
    env,K,r,d,stats,capsule = context(fl,root)
    try:
        out = screen(env,K,r,d,stats,capsule)
    except env["Open"] as err:
        out = dict(capsule,status="OPEN guard or cap",reason=str(err),operations=stats)
    data = (dumps(out,sort_keys=True,separators=(",",":"))+"\n").encode()
    if len(data)>OUTPUT_CAP:
        raise ValueError("stdout byte cap")
    sys.stdout.buffer.write(data)
    sys.stdout.buffer.flush()


if __name__=="__main__":
    main()
