"""Held original origin-receiver rank-nine certificate, one prime and no row solve."""
from ast import ClassDef, FunctionDef, parse
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
from time import process_time
import sys

P0 = 65537
START = process_time()
PIN = "af47c03f87315255c22c0694dd6d2973fc3c1cc998c5503102e68351d44ca7c7"
C_SHA = "5ea30265f2e072f2efa143b51cc6d05820ea8959dba45b07f5cecb32a6775554"
S_SHA = "923a1f62a055a20dd1b2cb9d9306f1603ef91c22ec853027715a6a3729ccbe31"
M_SHA = "62830b17f98117532f2e2ab56734976aaa1d5bfd17c77afc47b5c2d3f6c6f91c"
K_SHA = "5e2792896bd35437b3f0a22d601de24cbb268992e20ec25d8be7066c1bb18343"
F4 = [9, -270, 3330, -13596, 17600]
CUTS = (
    (b"class Poly:\n", b"\ndef original_data", 3077,
     "79709a6f1d68d81b3d58423d9dd94f49c92eb822fd12770cc502fddefd8d5c20",
     ((ClassDef, "Poly"), (FunctionDef, "inv_linear"))),
    (b"def det6(", b"\ndef main(", 607,
     "defa7a113ed175c1b83348125af29aa47463fc6842907ba52d06a826fb496596",
     ((FunctionDef, "det6"),)),
)


class Open(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Open(msg)


def read(path, sha):
    with path.open("rb") as fd:
        data = fd.read(131073)
    need(len(data) <= 131072 and sha256(data).hexdigest() == sha, "immutable input bytes: " + path.name)
    return data


def inputs():
    here = Path(__file__).resolve().parent
    rows = [r.split("\t") for r in read(here/"PINNED.tsv", PIN).decode("utf-8").splitlines()]
    need(len(rows) == 10 and len(set(map(tuple, rows))) == 10, "ten exact input pins")
    got = {}
    for h, s in rows:
        p = Path(s).parts
        need(len(p) == 4 and p[:2] == ("ai-generated", "research")
             and all(x not in ("", ".", "..") for x in p), "immutable sibling path")
        v = read(here.parent.joinpath(*p[2:]), h)
        if h in (C_SHA, S_SHA, M_SHA, K_SHA):
            got[h] = v
    c, s, m = (loads(got[h]) for h in (C_SHA, S_SHA, M_SHA))
    need((c["raw_degree"], c["remaining_radical_degree"]) == (94, 42)
         and s["parent_receipt_sha256"] == C_SHA and s["quartic"]["factor_ascending"] == F4
         and s["degree38"]["ordered_sign_counts_Q_T"] == {"++": 12, "+-": 1, "-+": 3, "--": 0}
         and m["prime"] == 13 and m["base_degree"] == 38
         and m["determinant_degree_before_base_reduction"] == 81 and m["remainder_degree"] == 36
         and any(m["remainder_ascending"]), "fixed previous coefficient, real and marker scope")
    a = sorted((f for f in c["factorization"] if f["paid_guard_factors"] == []),
               key=lambda f:f["degree"])
    need([(x["degree"], x["multiplicity"]) for x in a] == [(4, 1), (38, 1)]
         and a[0]["factor_ascending"] == F4, "archived degree38 factor only")
    p38 = a[1]["factor_ascending"]
    need(type(p38) is list and len(p38) == 39 and p38[-1] > 0
         and all(type(v) is int and v.bit_length() <= 2048 for v in p38),
         "bounded literal factor vector")

    env = {"need": need}
    body = got[K_SHA]
    for a, b, size, sha, shape in CUTS:
        need(body.count(a) == 1 and body.count(b) == 1, "unique archived helper boundaries")
        i = body.index(a)
        sub = body[i:body.index(b, i+1)]
        need(len(sub)==size and sha256(sub).hexdigest()==sha, "exact bounded helper slice")
        ast = parse(sub.decode("utf-8"))
        need(tuple((type(v), v.name) for v in ast.body) == shape, "helper AST top-level scope")
        exec(compile(ast, "<pinned short polynomial helpers>", "exec"), env)
    return p38, env["Poly"], env["inv_linear"], env["det6"]


class Base:
    """Native F65537[t]/p38; every consumed inverse certifies a unit."""
    def __init__(self, fl, a):
        need(a[-1] % P0, "p38 leading integer at fixed prime is nonunit")
        self.ctx=fl.fmpz_mod_poly_ctx(P0)
        self.zero=self.ctx([])
        self.one=self.ctx([1])
        self.kind=type(self.one)
        self.t=self.ctx([0,1])
        self.mod=self.ctx([u%P0 for u in a])*self.c(pow(a[-1] % P0,-1,P0))
        need(self.mod.degree()==38 and int(self.mod[38])==1, "monic degree38 basis")
        self.cache=[]
        self.products=0

    def c(self, a, b=1):
        need(b % P0, "zero integer denominator")
        return self.ctx([a*pow(b % P0,-1,P0)%P0])

    def cast(self, v):
        return v if isinstance(v,self.kind) else self.c(v)

    def add(self,a,b):
        return a+b

    def neg(self,a):
        return -a

    def mul(self,*args):
        w=self.one
        for a in args:
            a=self.cast(a)
            if not a or not w:
                return self.zero
            if w==self.one:
                w=a
            elif a!=self.one:
                self.products+=1
                need(self.products<=8000 and process_time()-START<9, "native product or voluntary CPU cap")
                w=(w*a)%self.mod
        return w

    def pw(self,a,n):
        need(0<=n<=5,"fixed scalar power cap")
        return self.mul(*([a]*n))

    def inv(self,z,label="true fixed old anchor"):
        z=self.cast(z)
        for a,b in self.cache:
            if a==z:
                return b
        need(z and len(self.cache)<32,"zero consumed scalar or inverse cap: "+label)
        a,b,u,v=self.mod,z,self.zero,self.one
        for _ in range(40):
            if not b:
                break
            k,r=divmod(a,b)
            need(k*b+r==a and (not r or r.degree()<b.degree()),"exact coefficient inverse division")
            a,b,u,v=b,r,v,(u-k*v)%self.mod
        need(not b and a.degree()==0,"nonunit consumed scalar: "+label)
        r=self.mul(u,self.c(pow(int(a[0]),-1,P0)))
        need(self.mul(r,z)==self.one,"verified coefficient unit: "+label)
        self.cache.append((z,r))
        return r

    def wire(self,v):
        return [int(x) for x in v.coeffs()]


def original(K, Poly, inv_linear):
    x=Poly(K,[0,1])
    dx=x-2
    p=lambda a:Poly(K,[a])
    t=K.t
    c,m,iv=K.c,K.mul,K.inv

    def d5(v):
        return (v**5).scale(132)-(v**4).scale(330)+(v**3).scale(300) \
               -(v*v).scale(120)+v.scale(20)-1

    A,B=d5(p(2*t))[0],d5(p(t))[0]
    b3=-528*K.pw(t,5)
    Qt=528*K.pw(t,4)-528*K.pw(t,3)+180*K.pw(t,2)-24*t+1
    n=1584*K.pw(t,4)-1320*K.pw(t,3)+360*K.pw(t,2)-36*t+1
    R,rN=n+40*m(t,Qt),2*n
    N=40*m(t,n)-R
    Pi=4*N
    H=R+m(rN,2-m(n,c(1,2))-20*t)
    D=3*m(n+1,R)-m(rN,3*A+4*b3)
    J=-4*n
    xi=m(1-n,c(1,2))
    qN,eN=m(n,J),2*H+m(xi,J)
    gN=H+qN-m(J,c(1,4))
    ZN=m(10*H-3*eN+3*J,c(1,4))
    need(gN-2*ZN==N,"true original origin z0 formula")
    iH,iD,iPi=iv(H,"H_circ"),iv(D,"D_circ"),iv(Pi,"Pi_circ")
    iA=iv(A,"A=D5(2t)")
    r=m(rN,iv(R,"origin scale denominator R"))
    a=m(4*H,R,iv(m(A,rN,rN),"A*r_N^2"))
    j,q,e,g,zeta,z0=(m(v,iH) for v in (J,qN,eN,gN,ZN,N))
    pi,s=m(Pi,iD),m(D,iPi)
    Phi=m(j,s+c(3,4)+m(n,c(9,4)))
    iPhi=iv(Phi,"actual old plus scalar Phi")
    need(Phi==2*zeta-3*e+m(j,c(3,2))+4+m(j,s),"same original Phi scale")
    chi=K.one-m(c(3,2),j,s)
    beta=K.one-m(j,s)
    theta=m(c(3,10),n-3-4*s)

    T=x*x-x.scale(2+m(xi,pi))+pi
    Q=x*x-x.scale(e)+j
    Bo=(x-1)*Q
    f=-x*x*dx
    J1=(x-r).scale(a)
    Za=x.scale(zeta)+z0
    kap12=a-m(4*b3,iA)
    Daff=x.scale(-3)+p(m(16*B-5*A,iA))+(x-1).scale(kap12)
    ds=Daff[1]-m(a,zeta)
    need(x*Daff-J1*Za==T.scale(ds) and m(ds,pi)==m(a,r,z0)
         and Q.eval(c(2))==q and Q-(x*dx).scale(beta)==T.scale(m(j,s)),
         "literal old secant and both monic old factors")
    P=d5(x.scale(t)).scale(m(c(-4,3),iA))
    mm=p(c(1,3))+dx.scale(m(c(1,3),A+4*B,iA))+((x-1)*dx).scale(m(c(1,12),kap12))
    Lc=x.scale(m(c(4,5),zeta-chi))+m(j,theta)
    Mp=(x-1).scale(m(c(4,5),Phi))-dx.scale(q)
    need(Lc==dx.scale(m(c(4,5),zeta-chi))+m(c(1,5),4*g+2-e-4*chi)
         and 3*Mp[0]==2*Lc[0],"actual constant origin head identity Xi(0)=0")
    Dg=T.scale(3*j)+(Daff*Lc).scale(pi)
    Cp=(x*Za).scale(4)+T.scale(2*m(j,s))+Daff*Mp
    Ep=(x*x).scale(4)+J1*Mp
    rho=m(-4*z0,theta)
    lam=m(c(5,4),pi,rho-Lc[1])
    I=Dg.scale(Phi)+Cp.scale(lam)
    E=(Lc*J1).scale(m(Phi,pi))+Ep.scale(lam)
    Head=f*I+Bo*E
    Io=3*j+m(Daff[0],Lc[0])
    need(Dg[0]==m(pi,Io) and Cp[0]==m(c(2,3),Io)
         and m(I[0],a,r,j,Lc[0])==m(Head[0],Io)
         and I.deg()<=2 and E.deg()<=2 and Head.deg()<=5,
         "true common unweighted origin-head pair: no division at X10 or X11")

    # Cleared old square: all earlier identities hold over the exact field.
    q2=m(q,q)
    ii=iv(n,"L_t in true old harmonic ratio")
    bn=m(H,Pi)-m(J,D)
    mn=qN+2*gN
    Z0N=m(H,c(9,2))+m(qN,c(3,2))-eN
    C0N=m(ZN-Z0N,n,Pi)+m(mn,m(xi,Pi)-2*D,c(1,2))
    C1N=m(3*qN+4*H-eN,n,Pi,c(3,4))-m(J,D,n,c(1,4))-m(mn,D,c(1,2))
    # ii only certifies the exact n guard in this compared denominator.
    need(m(ii,n)==K.one,"actual old n scale")
    Lnorm=m(D,N+2*ZN)+m(4*xi,N,ZN)+m(4*ZN,ZN)
    U0,U1=2*D-4*m(n,N)+4*ZN,D+4*m(xi,N)+4*ZN
    a0=m(qN,bn,U0)+m(4*bn-m(2*qN+4*gN,Pi),Lnorm)
    a1=m(qN,bn,U1)+m(4*bn-m(qN+4*ZN,Pi),Lnorm)
    kn,kd=m(n,a0),m(C0N,Lnorm)
    omega=m(6*(m(a0,C1N)-m(C0N,a1)),iPhi,iH,iPi)
    invq=iv(q,"Q(2)")
    cstar=c(15,2)+m(3*(4-e),invq)
    un=omega-m(cstar,kn)
    GZ=f*Za+x*Bo
    Aold=((x-1).scale(beta)-Za)*(x.scale(q)+Za.scale(4))
    Lden=m(H,Pi,Lnorm)
    norm=m(N,Lnorm,iH,iH,iD)
    need((Za*(p(g+m(zeta,m(xi,pi)-2))-dx.scale(zeta))).rem(T)==p(norm),
         "old Z_s norm checked without its inverse")
    need(not (Za*(a0+dx.scale(a1))-Aold.scale(Lden)).rem(T),
         "common denominator old A/Z_s multiply-back")
    cold=(p(C0N)+dx.scale(C1N)).scale(m(iH,ii,iPi))
    # kd(A/Z_s) = kn*C - (Phi/6)*(kd*omega_actual)*delta.
    need(not (Aold.scale(kd)-Za*(cold.scale(kn)-dx.scale(m(Phi,omega,c(1,6))))).rem(T),
         "cleared original old square coefficient read")

    R0=f.scale(q2)-Bo.scale(4*q)
    R2=((x-1)*((x.scale(3)-7).scale(q2)+Q.scale(q))).scale(c(1,3))
    k1=m(c(15,2),q)+3*(4-e)
    R1=((x-1)*(x.scale(m(c(-3,2),q2))*(x.scale(3)-7)
                +Q*(dx.scale(k1)-3*q))).exact(dx,"literal original R1 monic cut").scale(c(1,3))
    L1,L2=x.scale(m(c(-3,2),q2)),dx.scale(q2)
    qstar=L1.scale(kn)+L2.scale(un)
    ss=R0.scale(kd)+R1.scale(kn)+R2.scale(un)-mm*qstar
    sqscale=m(q2,kd)
    need(P.eval(c(2))==c(-4,3) and P[0]==m(c(4,3),iA)
         and mm.eval(c(2))==c(1,3) and R0.eval(c(2))==-4*q2
         and not (R1.eval(c(2)) or R2.eval(c(2))),"genuine filled normalizations")
    U=((Head*Head).scale(sqscale)-ss*Head*I-qstar*P*I*I).exact(x*Bo*T,
                                                             "true origin old-square monic division")
    need(U.deg()<=4,"lower exact degree-four cap")

    # Genuine pure direction; the only origin cut is the final monic X.
    psi=Poly(K,[0,0]+[m(P[jj],c(1,jj+2)) for jj in range(6)])
    Lpsi=(psi-P.scale(m(psi.eval(c(2)),c(-3,4)))).exact(dx,"true filled Psi cut")
    fi=(-(inv_linear(Bo,x,0)**2)*inv_linear(Bo,x,2)).rem(Bo)
    need((f*fi).rem(Bo)==p(1),"literal harmonic f-unit multiply-back")
    Apsi=(-(Lpsi*fi)).rem(Bo)
    i0,i1,i2=(inv_linear(T,x,jj) for jj in (0,1,2))
    ti=(((i0**3)*i1).rem(T)*(i2**2)).rem(T).scale(iv(beta,"old noncolliding pair beta"))
    mu=(((Za*Lpsi+GZ*Apsi).rem(T)*ti).rem(T)).scale(m(-6*q,iPhi))
    need((mu*Bo*x*x*dx).rem(T)==(Za*Lpsi+GZ*Apsi).rem(T).scale(m(-6*q,iPhi)),
         "literal true late Psi fit multiply-back")
    r2=R2.exact(dx,"true R2 filled factor").scale(m(invq,invq))
    dm=r2-mm
    C=I*(P+f*dm).exact(Bo,"true K6 harmonic normalization")+E*dm
    need(C*Bo==I*P+Head*dm,"original compressed K6 normalization")
    Ap=Za-(x-1).scale(beta)
    O3=(Head-C*Ap.scale(m(6*q,iPhi))).exact(T,"original O old late cut")
    F3=(I*(Lpsi+f*Apsi).exact(Bo,"original Psi harmonic normalization")
        +E*Apsi-C*mu).exact(T,"original Psi old late cut")
    w,eta=O3[0],F3[0]
    pp=(F3.scale(w)-O3.scale(eta)).exact(x,"original first-eight pure kernel at true zero")
    need(O3.deg()<=3 and F3.deg()<=3 and pp.deg()<=2,"original pure cubic/quadratic caps")
    return U,pp,w,kd


def timeout(_sig,_frame):
    raise TimeoutError("single fixed residue witness wall cap")


def main():
    if len(sys.argv)!=1 or not __debug__:
        raise ValueError("fixed one-prime selector")
    setrlimit(RLIMIT_CPU,(10,12))
    setrlimit(RLIMIT_AS,(448*2**20,448*2**20))
    signal(SIGALRM,timeout)
    alarm(16)
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("fixed FLINT interface")
    try:
        a,Poly,inv_linear,det6=inputs()
        K=Base(fl,a)
        U,p,w,kd=original(K,Poly,inv_linear)
        d=det6(K,U,p)
        result=dict(prime=P0,base_degree=38,rank_sites="physical 3..11",
                    status=("PAID actual first-nine grade-seven rank on the stated origin chart"
                            if d else "OPEN padded determinant reduces to zero"),
                    U_degree=U.deg(),p_Psi_degree=p.deg(),determinant_ascending=K.wire(d),
                    O3_0_nonzero_in_residue=bool(w),square_multiplier_nonzero_in_residue=bool(kd),
                    base_products=K.products,checked_scalar_unit_inverses=len(K.cache),
                    new_receiver_roots_adjoined=0,rows_solved=0)
    except Open as exc:
        result=dict(prime=P0,status="OPEN fixed residue witness",reason=str(exc),
                    new_receiver_roots_adjoined=0,rows_solved=0)
    out=dumps(result,sort_keys=True,separators=(",",":"))
    if len(out.encode())+1>8192:
        raise ValueError("bounded single witness receipt")
    print(out,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
