"""Held one-prime witness of the original eleventh grade-seven rank determinant."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import dumps, loads
from math import gcd, isqrt
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from time import process_time
import sys

P0 = 65537
BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
S = "off-marker-compatible-old-square-rank-one-"
OLD = BASE+S+"two-real-field-selector"
PROJ = BASE+S+"cleared-scale-selector"
ALG = BASE+S+"tenth-degree48-algebra-only-selector"
REAL = BASE+S+"tenth-degree48-real-interval-selector"
RANK = BASE+S+"tenth-degree48-first-eight-grade-seven-selector"
PIVOT = BASE+S+"stage-eleven-two-pivot-selector"
PIN_SHA = "a906edb576da1ba3b9b2d170f17c7b350e02247db23884ae25ac1993b9cfca43"
OLD_CUT = b"\n    tests = [K.one,nq,nt,m(nq,nt)]\n"
OLD_CUT_SHA = "ac2d8aae09d076b191455523b18322f93ead516d2179ca8985219df6808df60b"
R_WIRE = "75c7e512c5dbcbc39807f889dcf712c34385d69f0fd5f1840722c8c1f8b4509f"
B_WIRES = [
    "56dd24a3ba0463cebcadc0c870d52e5166edfcf001f2691c1d918cc10bafb672",
    "cabbe505fc8d97ca9a20fcb9287ff2ca52001245b8d7f07787afd9837b0a3c0a",
    "273556238327e4253fa567b49e76c5e1b61334362e2191ac30415481db62e18f",
]
START = process_time()


class Open(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Open(msg)


def fixed(path, digest):
    with path.open("rb") as fp:
        b = fp.read(65537)
    if len(b)>65536 or sha256(b).hexdigest()!=digest:
        raise ValueError("not the sealed bounded input: "+str(path))
    return b


def inputs(here, root):
    wires = {}
    for line in fixed(here/"PINNED.tsv",PIN_SHA).decode("utf-8").splitlines():
        sha, path = line.split("\t")
        rel = Path(path).relative_to("ai-generated/research")
        if len(rel.parts)!=2 or rel.parts[0] in (".",".."):
            raise ValueError("unexpected pinned coordinate")
        wires[str(rel)] = fixed(root/rel,sha)
    def get(dir, file):
        return wires[dir+"/"+file]
    old = get(OLD,"replay.py")
    if old.count(OLD_CUT)!=1:
        raise ValueError("not the coefficient-only boundary")
    pre = old.split(OLD_CUT,1)[0]
    if len(pre)!=9093 or sha256(pre).hexdigest()!=OLD_CUT_SHA:
        raise ValueError("wrong original low-coefficient prefix")
    h = {"__name__":"_original_old_coefficients_only",
         "__file__":str(root/OLD/"replay.py")}
    exec(compile(pre+b"\n    return locals()\n","<authenticated old scalar coefficients>","exec"),h)
    h["Open"] = Open
    a=loads(get(ALG,"receipt.txt"))
    b=loads(get(REAL,"receipt.txt"))
    c=loads(get(RANK,"receipt.txt"))
    d=loads(get(PIVOT,"receipt.txt"))
    old_count=[loads(line) for line in get(OLD,"receipt.txt").splitlines()]
    target=h["fields"](get(PROJ,"receipt.txt"))[1]
    need(target["degree"]==48 and old_count[1]["degree"]==48
         and old_count[1]["receiver_wire"]==a["r_wire"]==R_WIRE
         and old_count[1]["receiver_euclid_degrees"][-1]==1,
         "authenticated exact affine field and receiver")
    need(a["B_coefficients"]==b["B_coefficients"]==c["B_coefficients"]==B_WIRES
         and a["raw_degree"]==a["radical_degree"]==2 and len(a["parts"])==1
         and a["parts"][0]["degree"]==2 and a["parts"][0]["pivot"]=="D_g"
         and a["parts"][0]["status"]=="OPEN necessary affine-square support"
         and b["unresolved_embeddings"]==0 and b["real_Y_candidates"]==40,
         "actual tenth domain and first affine square")
    need(c["active_middle_rank"]==8 and c["no_psi_test"]
         and d["Y_pivot"]["nonzero"] and d["Y_conjugate_pivot"]["nonzero"]
         and d["status"]=="PAID common-pivot-free original eleventh head",
         "authenticated rank-eight and two nonzero raw head pivots")
    return h,target["factor"],a["r_wire_b64"]


def decode_r(enc):
    need(type(enc) is str and len(enc)==13276,"wrong bounded exact receiver word size")
    raw=b64decode(enc,validate=True)
    need(len(raw)==9956 and b64encode(raw).decode("ascii")==enc
         and sha256(raw).hexdigest()==R_WIRE,"wrong exact receiver word")
    pos=0
    def item():
        nonlocal pos
        need(pos+5<=len(raw),"receiver integer header")
        sign=raw[pos]; n=int.from_bytes(raw[pos+1:pos+5],"big"); pos+=5
        need(sign in (0,1) and 1<=n<=16384 and pos+n<=len(raw),"receiver frame")
        ws=raw[pos:pos+n]; pos+=n
        need(ws[0]!=0 or (n==1 and sign==0),"receiver nonminimal integer")
        u=int.from_bytes(ws,"big")
        return -u if sign else u
    n,d=item(),item()
    need(1<=n<=48 and d>0,"receiver basis degree and denominator")
    aa=[item() for _ in range(n)]
    need(pos==len(raw) and aa[-1] and gcd(d,*aa)==1,"noncanonical receiver word")
    return aa,d


class Base:
    """Fp[t]/(monic degree-48 polynomial), no field assumption."""
    def __init__(self,fl,f):
        need(len(f)==49 and f[-1]%P0,"p48 integer leader is not a unit")
        self.ctx=fl.fmpz_mod_poly_ctx(P0)
        self.zero=self.ctx([])
        self.one=self.ctx([1])
        self.t=self.ctx([0,1])
        self.Q=type(self.one)
        self.f=self.ctx([a%P0 for a in f])*self.c(pow(f[-1],-1,P0))
        need(self.f.degree()==48 and int(self.f[48])==1
             and self.f.gcd(self.f.derivative()).degree()==0,"p48 reduced basis not separable")
        self.products=0
        self.cache=[]

    def c(self,a,b=1):
        need(b%P0,"nonunit rational scalar denominator")
        return self.ctx([a*pow(b,-1,P0)%P0])

    def cast(self,v):
        return v if isinstance(v,self.Q) else self.c(v)

    def add(self,a,b):
        return a+b

    def neg(self,a):
        return -a

    def mul(self,*vs):
        p=self.one
        for u in vs:
            if not p or not u:
                return self.zero
            u=self.cast(u)
            if p==self.one:
                p=u
            elif u!=self.one:
                self.products+=1
                need(self.products<=12000 and process_time()-START<17,
                     "bounded native field products or voluntary CPU stop")
                p=(p*u)%self.f
        return p

    def scale(self,a,b,d=1):
        return self.mul(a,self.c(b,d))

    def inv(self,z):
        for a,b in self.cache:
            if z==a:
                return b
        need(z and len(self.cache)<40,"zero consumed residue scalar or inverse cap")
        a,b=self.f,z
        u,v=self.zero,self.one
        for _ in range(49):
            if not b:
                break
            q,r=divmod(a,b)
            need(q*b+r==a and (not r or r.degree()<b.degree()),"base Euclid multiply-back")
            a,b,u,v=b,r,v,(u-q*v)%self.f
        need(not b and a.degree()==0,"nonunit consumed residue scalar")
        u=self.mul(u,self.c(pow(int(a[0]),-1,P0)))
        need(self.mul(u,z)==self.one,"base inverse multiply-back")
        self.cache.append((z,u))
        return u

    def wire(self,z):
        return [int(c) for c in z.coeffs()]


class Quad:
    """Monic Z^2+b1 Z+b0 ell; no inversion of a quadratic coefficient."""
    def __init__(self,K,b1,b0ell):
        self.K,self.b1,self.b0ell=K,b1,b0ell
        self.zero=(K.zero,K.zero)
        self.one=(K.one,K.zero)
        self.z=(K.zero,K.one)

    def cast(self,a):
        return a if type(a) is tuple else (self.K.cast(a),self.K.zero)

    def add(self,a,b):
        return a[0]+b[0],a[1]+b[1]

    def neg(self,a):
        return -a[0],-a[1]

    def mul(self,*pairs):
        u=self.one
        m=self.K.mul
        for v in pairs:
            if u==self.zero or v==self.zero:
                return self.zero
            if v==self.one:
                continue
            if u==self.one:
                u=v
                continue
            a,b=u; c,d=v
            e=m(b,d)
            u=m(a,c)-m(self.b0ell,e),m(a,d)+m(b,c)-m(self.b1,e)
        return u

    def wire(self,v):
        return [self.K.wire(z) for z in v]


class Poly:
    """Short receiver polynomial over the base or quadratic ring."""
    def __init__(self,R,values=()):
        self.R=R
        a=[R.cast(x) for x in values]
        while a and a[-1]==R.zero:
            a.pop()
        need(len(a)<=11,"receiver degree register cap ten")
        self.a=a

    def __getitem__(self,i):
        return self.a[i] if 0<=i<len(self.a) else self.R.zero

    def deg(self):
        return len(self.a)-1

    def __bool__(self):
        return bool(self.a)

    def __eq__(self,b):
        return isinstance(b,Poly) and self.R is b.R and self.a==b.a

    def _coerce(self,b):
        if isinstance(b,Poly):
            need(self.R is b.R,"cross-ring polynomial operation")
            return b
        return Poly(self.R,[b])

    def __add__(self,b):
        b=self._coerce(b); R=self.R
        return Poly(R,[R.add(self[i],b[i]) for i in range(max(len(self.a),len(b.a)))])

    __radd__=__add__

    def __neg__(self):
        return Poly(self.R,[self.R.neg(z) for z in self.a])

    def __sub__(self,b):
        return self+(-self._coerce(b))

    def __rsub__(self,b):
        return self._coerce(b)+(-self)

    def __mul__(self,b):
        b=self._coerce(b); R=self.R
        if not self or not b:
            return Poly(R)
        n=self.deg()+b.deg()+1
        need(n<=11,"uncut receiver product degree cap ten")
        out=[R.zero]*n
        for i,a in enumerate(self.a):
            if a!=R.zero:
                for j,v in enumerate(b.a):
                    if v!=R.zero:
                        out[i+j]=R.add(out[i+j],R.mul(a,v))
        return Poly(R,out)

    def __pow__(self,n):
        need(type(n) is int and 0<=n<=5,"fixed receiver power cap")
        w=Poly(self.R,[1])
        for _ in range(n):
            w=w*self
        return w

    def scale(self,v):
        return Poly(self.R,[self.R.mul(z,self.R.cast(v)) for z in self.a])

    def eval(self,x,R=None):
        R=self.R if R is None else R
        a=R.zero
        for c in reversed(self.a):
            a=R.add(R.mul(a,x),R.cast(c))
        return a

    def lift(self,R):
        return Poly(R,self.a)

    def division(self,m):
        R=self.R
        need(self.R is m.R and m and m[m.deg()]==R.one,"no nonmonic receiver division")
        q=[R.zero]*max(0,self.deg()-m.deg()+1); v=self.a[:]
        for i in range(len(q)-1,-1,-1):
            z=q[i]=v[i+m.deg()]
            for j,b in enumerate(m.a):
                v[i+j]=R.add(v[i+j],R.neg(R.mul(z,b)))
            need(v.pop()==R.zero,"monic receiver high cancellation")
        q,r=Poly(R,q),Poly(R,v)
        need(q*m+r==self and r.deg()<m.deg(),"monic quotient/remainder multiply-back")
        return q,r

    def exact(self,m,why):
        q,r=self.division(m)
        need(not r,why)
        return q

    def rem(self,m):
        return self.division(m)[1]


def inv_linear(M,x,a):
    K=M.R
    v=M.eval(K.c(a))
    u=(M-v).exact(x-a,"literal linear anchor division").scale(K.neg(K.inv(v)))
    need((u*(x-a)).rem(M)==Poly(K,[1]),"linear anchor inverse multiply-back")
    return u


def original_data(K,r,d):
    x=Poly(K,[0,1]); dx=x-2; f=-x*x*dx
    p=lambda u: Poly(K,[u])
    c,m,iv=K.c,K.mul,K.inv
    A,B,t,j,q,e=(d[k] for k in ("A","B","t","j","q","e"))
    pi,s,zet,g,z0,Phi=(d[k] for k in ("pi","s","zeta","g","z0","Phi"))
    invA=iv(A); a=4*m(d["h"],iv(m(A,d["fr"])))
    kap12=a-4*m(d["b3"],invA)
    D=x.scale(-3)+p(m(16*B-5*A,invA))+(x-1).scale(kap12)
    J=(x-r).scale(a)
    Zs=dx.scale(zet)+g
    T=x*x-x.scale(d["Sigma"])+pi
    Q=x*x-x.scale(e)+j
    Bo=(x-1)*Q
    ds=D[1]-m(a,zet)
    beta=d["beta"]
    need(x*D-J*Zs==T.scale(ds) and m(ds,pi)==m(a,r,z0)
         and Q.eval(c(2))==q and Q-(x*dx).scale(beta)==T.scale(m(j,s)),
         "original old secant and harmonic remainder identities")
    chi=K.one-m(c(3,2),j,s)
    Mp=(x-1).scale(m(c(4,5),Phi))-dx.scale(q)
    Lc=dx.scale(m(c(4,5),zet-chi))+m(c(1,5),4*g+2-e-4*chi)
    Xi=Mp.scale(3)-Lc.scale(2)
    need(Xi.scale(5)==x.scale(16*zet-6*e+3*j-4)+(-8*zet-6*e+6*j+20),
         "original affine compensation")
    Ig=T.scale(3*j)+(D*Lc).scale(pi)
    Ip=(x*Zs).scale(4)+T.scale(2*m(j,s))+D*Mp
    Ep=(x*x).scale(4)+J*Mp
    BB=((x*x).scale(12)+J*Xi).scale(j)+(x*Lc).scale(4*m(a,r,z0))
    need(BB.deg()==2 and Ig*Ep-(Lc*J*Ip).scale(pi)==T*BB,
         "actual original tenth cross polynomial")
    ell=BB[2]; inell=iv(ell); iv(BB[0])
    iv(m(BB[1],BB[1])-4*m(BB[0],ell))
    L=Quad(K,BB[1],m(BB[0],ell))
    Y=L.mul(L.cast(inell),L.z)
    need(BB.eval(Y,L)==L.zero,"monic quadratic tenth multiply-back")

    q2=m(q,q); u=x.scale(t)
    P=( (u**5).scale(132)-(u**4).scale(330)+(u**3).scale(300)
              -(u*u).scale(120)+u.scale(20)-1 ).scale(m(c(-4,3),invA))
    mark_m=p(c(1,3))+dx.scale(m(c(1,3),A+4*B,invA))+((x-1)*dx).scale(m(c(1,12),kap12))
    R0=f.scale(q2)-Bo.scale(4*q)
    R2=((x-1)*((x.scale(3)-7).scale(q2)+Q.scale(q))).scale(c(1,3))
    L1,L2=x.scale(m(c(-3,2),q2)),dx.scale(q2)
    k1=m(c(15,2),q)+3*(4-e)
    raw1=(x-1)*(x.scale(m(c(-3,2),q2))*(x.scale(3)-7)+Q*(dx.scale(k1)-3*q))
    R1=raw1.exact(dx,"filled R1 monic division").scale(c(1,3))
    need(R0.eval(c(2))==-4*q2 and not (R1.eval(c(2)) or R2.eval(c(2)))
         and P.eval(c(2))==c(-4,3) and mark_m.eval(c(2))==c(1,3),
         "actual common square scale and filled anchors")
    GZ=f*Zs+x*Bo
    G=GZ.rem(T); W=(P*Zs-mark_m*G).rem(T)
    e0=(G*(G.scale(q2)-Zs*R0)).rem(T)
    e1=(Zs*(G*R1+W*L1)).rem(T)
    e2=(Zs*(G*R2+W*L2)).rem(T)
    need(e2 and not (e2.scale(6)+(Bo*x*x*dx*dx*Zs).scale(m(q,Phi))).rem(T),
         "true old nonzero u-column normalization")
    j2=e2.deg()
    nu,l0,l1=e2[j2],e0[j2],e1[j2]
    need(e0.scale(nu)==e2.scale(l0) and e1.scale(nu)==e2.scale(l1),
         "old affine-square full remainder equality")
    powers=[K.one]
    for _ in range(5):
        powers.append(m(powers[-1],ell))
    def read(A,h):
        need(0<=h<=5 and A.deg()<=h,"fixed common square homogenization")
        return L.mul(L.cast(powers[h]),A.eval(Y,L))
    Hi=read(f*Ig+(Lc*Bo*J).scale(pi),5)
    Ii=read(Ig,2)
    Wd=L.add(L.mul(read(P,5),Ii),L.neg(L.mul(read(mark_m,2),Hi)))
    HI,IW=L.mul(Hi,Ii),L.mul(Ii,Wd)
    F0=L.add(L.mul(L.cast(q2),Hi,Hi),L.neg(L.mul(HI,read(R0,3))))
    F1=L.add(L.mul(HI,read(R1,3)),L.mul(IW,read(L1,1)))
    F2=L.add(L.mul(HI,read(R2,3)),L.mul(IW,read(L2,1)))
    kn=L.add(L.mul(L.cast(nu),F0),L.neg(L.mul(L.cast(l0),F2)))
    kd=L.add(L.mul(L.cast(nu),F1),L.neg(L.mul(L.cast(l1),F2)))
    un=L.add(L.mul(L.cast(l0),kd),L.neg(L.mul(L.cast(l1),kn)))
    nukn,nukd=L.mul(L.cast(nu),kn),L.mul(L.cast(nu),kd)
    sqscale=L.mul(L.cast(q2),nukd)
    rstar=R0.lift(L).scale(nukd)+R1.lift(L).scale(nukn)+R2.lift(L).scale(un)
    qstar=L1.lift(L).scale(nukn)+L2.lift(L).scale(un)
    ss=rstar-mark_m.lift(L)*qstar

    sy=L.mul(L.cast(4*Phi),Y)
    by=L.mul(L.cast(-5*pi),L.add(L.cast(Xi[0]),L.mul(L.cast(Xi[1]+Lc[1]),Y)))
    I=Ig.lift(L).scale(sy)+Ip.lift(L).scale(by)
    E=(Lc*J).scale(pi).lift(L).scale(sy)+Ep.lift(L).scale(by)
    HL=f.lift(L)*I+Bo.lift(L)*E
    XL=x.lift(L)
    Yfactor=XL-Y
    fL,bL,tL=f.lift(L),Bo.lift(L),T.lift(L)
    Fharm=((fL*fL).scale(sqscale)-ss*fL-qstar*P.lift(L)).exact(bL,"authentic harmonic square division")
    U=(Fharm*I*I+(fL.scale(L.add(sqscale,sqscale))-ss)*E*I
        +(bL*E*E).scale(sqscale)).exact(tL*Yfactor,"authentic late and tenth square division")
    need(I.deg()<=2 and HL.deg()<=5 and E.deg()<=2 and U.deg()<=4,
         "original head and square caps")

    # The same Psi direction, with the unit multiple int(X*P).
    psi=Poly(K,[0,0]+[m(P[i],c(1,i+2)) for i in range(6)])
    Lpsi=(psi-P.scale(m(psi.eval(c(2)),c(-3,4)))).exact(dx,"Psi filled division")
    fI=(-(inv_linear(Bo,x,0)**2)*inv_linear(Bo,x,2)).rem(Bo)
    need((f*fI).rem(Bo)==p(1),"harmonic f inverse")
    Apsi=(-(Lpsi*fI)).rem(Bo)
    i0,i1,i2=(inv_linear(T,x,b) for b in (0,1,2))
    ti=(((i0**3)*i1).rem(T)*(i2**2)).rem(T).scale(iv(beta))
    mu=(((Zs*Lpsi+GZ*Apsi).rem(T)*ti).rem(T)).scale(m(-6*q,iv(Phi)))
    need((mu*Bo*x*x*dx).rem(T)==(Zs*Lpsi+GZ*Apsi).rem(T).scale(m(-6*q,iv(Phi))),
         "genuine mu_Psi multiply-back")
    r2=R2.exact(dx,"true R2 has a filled factor").scale(iv(q2))
    Dm=r2-mark_m
    C=I*(P+f*Dm).exact(Bo,"old pure K6 anchor division").lift(L)+E*Dm.lift(L)
    # Explicit multiply-back without inverting the receiver's I.
    need(C*bL==I*P.lift(L)+HL*Dm.lift(L),"compressed K6 coefficient equality")
    Aper=Zs-(x-1).scale(beta)
    O3=(HL-C*Aper.scale(m(6*q,iv(Phi))).lift(L)).exact(tL,"genuine O late division")
    F3=(I*(Lpsi+f*Apsi).exact(Bo,"true Psi harmonic fit").lift(L)
          +E*Apsi.lift(L)-C*mu.lift(L)).exact(tL,"genuine F_Psi late division")
    omega,eta=O3.eval(Y),F3.eval(Y)
    pp=(F3.scale(omega)-O3.scale(eta)).exact(Yfactor,"genuine first-eight kernel at saved Y")
    need(O3.deg()<=3 and F3.deg()<=3 and pp.deg()<=2,"compressed pure rank degree caps")
    return L,U,pp,j2


def det6(L,U,F):
    # Ascending coefficients of U,XU,F,XF,X^2 F,X^3 F.
    A=[[p[j-i] for j in range(6)] for p,k in ((U,2),(F,4)) for i in range(k)]
    dp={0:L.one}
    for row in A:
        nex={}
        for mask,value in dp.items():
            for j,w in enumerate(row):
                if ((mask>>j)&1) or w==L.zero or value==L.zero:
                    continue
                z=L.mul(value,w)
                if (mask>>(j+1)).bit_count()&1:
                    z=L.neg(z)
                n=mask|(1<<j)
                nex[n]=L.add(nex.get(n,L.zero),z)
        dp=nex
    return dp.get(63,L.zero)


def main():
    if not __debug__ or len(sys.argv)!=1:
        raise ValueError("fixed one-prime determinant only")
    setrlimit(RLIMIT_CPU,(20,25))
    setrlimit(RLIMIT_AS,(384*2**20,384*2**20))
    import flint as fl
    if fl.__version__!="0.9.0" or any(P0%d==0 for d in range(2,isqrt(P0)+1)):
        raise ValueError("pinned modular backend and literal prime")
    here=Path(__file__).resolve().parent
    try:
        env,p48,word=inputs(here,here.parent)
        K=Base(fl,p48)
        num,den=decode_r(word)
        need(den%P0,"actual cached receiver integer denominator is nonunit")
        r=K.mul(K.ctx([a%P0 for a in num]),K.c(pow(den,-1,P0)))
        old=env["old_guards"](K,r,{"exact_guard_groups":[]})
        need(old is not None,"original old scalar ingress drops at this prime")
        L,U,f,i=original_data(K,r,old)
        d=det6(L,U,f)
        ans=dict(status=("PAID actual first-nine grade-seven rank in stated chart"
                         if d!=L.zero else "OPEN padded determinant reduces to zero"),
                 prime=P0,base_degree=48,quadratic_degree=2,selected_old_square_column=i,
                 U_degree=U.deg(),p_Psi_degree=f.deg(),determinant=L.wire(d),
                 base_products=K.products,base_unit_inverses=len(K.cache),
                 signed_chains=0,old_receiver_gcds=0,head_rows_solved=0,zero_clock_removed=False,
                 dirty_clock_removed=False)
    except Open as e:
        ans=dict(status="OPEN guarded one-prime reduction",prime=P0,reason=str(e),
                 signed_chains=0,old_receiver_gcds=0,head_rows_solved=0)
    out=dumps(ans,sort_keys=True,separators=(",",":"))
    if len(out.encode("utf-8"))>8191:
        raise ValueError("fixed stdout cap")
    print(out,flush=True)


if __name__=="__main__":
    main()
