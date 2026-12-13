from hashlib import sha256
from json import loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit

P61 = 61
CLEAN = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector"
OBS = "59d1473348a03e8693b67a5b7a6827210f0251a0afdfec1f2d2a63a55c145b6d"
SPECS = (
    ("2601", 1), ("16240a251b0f1a01", 7), ("16060f301b323a0a2d3801", 10),
    ("0e1f063b240c13053b10382233142c242101", 17),
)


def want(ok, why):
    if not ok:
        raise ValueError(why)


def trim(seq, z):
    a = list(seq)
    while a and a[-1] == z:
        a.pop()
    return tuple(a)


class Poly:
    def __init__(self, z, one, add, neg, mul, inv):
        self.z, self.one = z, one
        self.add, self.neg, self.mul, self.inv = add, neg, mul, inv

    def at(self, a, j):
        return a[j] if j < len(a) else self.z

    def plus(self, a, b):
        return trim((self.add(self.at(a,i), self.at(b,i))
                     for i in range(max(len(a),len(b)))), self.z)

    def scale(self, a, r):
        return trim((self.mul(x,r) for x in a), self.z)

    def sub(self, a, b):
        return self.plus(a, tuple(map(self.neg,b)))

    def times(self, a, b):
        if not a or not b:
            return ()
        c = [self.z]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            if u != self.z:
                for j,v in enumerate(b):
                    if v != self.z:
                        c[i+j] = self.add(c[i+j], self.mul(u,v))
        return trim(c,self.z)

    def value(self, a, x):
        v = self.z
        for c in reversed(a):
            v = self.add(self.mul(v,x),c)
        return v

    def div(self, a, b):
        want(bool(b),"zero divisor")
        if len(a)<len(b):
            return (),a
        inv = self.one if b[-1]==self.one else self.inv(b[-1])
        q = [self.z]*(len(a)-len(b)+1)
        a = list(a)
        while len(a)>=len(b):
            j=len(a)-len(b)
            q[j]=self.mul(a[-1],inv)
            for i,u in enumerate(b):
                a[i+j]=self.add(a[i+j],self.neg(self.mul(u,q[j])))
            a=list(trim(a,self.z))
        return trim(q,self.z),tuple(a)

    def rem(self,a,b):
        return self.div(a,b)[1]

    def gcd(self,a,b):
        while b:
            a,b=b,self.rem(a,b)
        return self.scale(a,self.inv(a[-1])) if a else ()


B = Poly(0,1,lambda a,b:(a+b)%P61,lambda a:(-a)%P61,
         lambda a,b:a*b%P61,lambda a:pow(a,-1,P61))


def ground_digits(w):
    cs = tuple(bytes.fromhex(w))
    want(all(c<P61 for c in cs),"non-ground wire digit")
    return cs


def extend(f):
    want(f and f[-1]==1,"nonmonic residue presentation")

    def inv(a):
        r,s,u,v=f,a,(),(1,)
        while s:
            q,w=B.div(r,s)
            r,s,u,v=s,w,v,B.sub(u,B.times(q,v))
        want(len(r)==1,"nonunit in authenticated residue field")
        out=B.rem(B.scale(u,B.inv(r[0])),f)
        want(B.rem(B.times(a,out),f)==(1,),"field inverse multiply-back")
        return out

    return Poly((),(1,),B.plus,lambda a:B.scale(a,P61-1),
                lambda a,b:B.rem(B.times(a,b),f),inv)


def kernel(M,O):
    N=[row[:] for row in M]
    piv=[]
    det=O.one
    for j in range(7):
        k=len(piv)
        i=next((l for l in range(k,6) if N[l][j]!=O.z),None)
        if i is None:
            continue
        if i!=k:
            N[i],N[k]=N[k],N[i]
            det=O.neg(det)
        p=N[k][j]
        det=O.mul(det,p)
        ip=O.inv(p)
        N[k]=[O.mul(u,ip) for u in N[k]]
        for l in range(6):
            if l!=k and N[l][j]!=O.z:
                c=N[l][j]
                N[l]=[O.add(u,O.neg(O.mul(c,v))) for u,v in zip(N[l],N[k])]
        piv.append(j)
        if len(piv)==6:
            break
    if len(piv)!=6:
        return piv,None,None
    j=next(i for i in range(7) if i not in piv)
    v=[O.z]*7
    v[j]=O.one
    for i,k in enumerate(piv):
        v[k]=O.neg(N[i][j])
    for row in M:
        z=O.z
        for a,b in zip(row,v):
            z=O.add(z,O.mul(a,b))
        want(z==O.z,"kernel multiply-back")
    want(det!=O.z,"zero selected minor")
    return piv,det,v


def read_pol(a,f,O):
    def w(s):
        if s=="-":
            return O.z
        t=ground_digits(s)
        want(t and t[-1] and len(t)<len(f),"noncanonical field wire")
        return t
    return trim(map(w,a),O.z)


def one(data,wire,d):
    f=ground_digits(wire)
    want(len(f)==d+1 and data["degree"]==d,"unexpected degree")
    O=extend(f)
    h,i,u,old,theta=[read_pol(data[k],f,O) for k in ("H","I","U","old","Theta")]
    want([len(h),len(i),len(u),len(old),len(theta)]==[6,3,5,7,9]
         and old[-1]==u[-1]==O.one,"authenticated degree/leader shape")
    X=(O.z,O.one)
    lift=lambda c: (c%P61,) if c%P61 else O.z
    z2=lift(2)
    dd=(-1,20,-120,300,-330,132)
    marker=tuple(lift(-4*q*pow(7,j,P61)*B.inv(3*42%P61)) for j,q in enumerate(dd))
    psi=(O.z,O.z)+tuple(lift(q*pow(7,j+2,P61)*B.inv(j+2)) for j,q in enumerate(dd))
    want(theta==O.times(psi,(lift(-B.inv(7)),O.one)),"original Theta wire")
    pp=O.value(marker,z2)
    want(pp==lift(-4*B.inv(3)),"original P(2)")
    fn=O.sub(psi,O.scale(marker,O.mul(O.value(psi,z2),O.inv(pp))))
    divisor=(O.neg(z2),O.one)
    ps,rem=O.div(fn,divisor)
    want(not rem and O.times(ps,divisor)==fn and len(ps)<=7,"exact filled division")
    ip=O.times(i,marker)
    cols=[(O.z,)*j+h for j in range(4)]+[ip,O.times(X,ip),O.times(i,ps)]
    want(max(map(len,cols))<=9,"true polynomial degree cap")
    rems=[O.rem(col,old) for col in cols]
    M=[[O.at(rem,j) for rem in rems] for j in range(6)]
    piv,det,v=kernel(M,O)
    if v is None:
        print(wire,"OPEN compressed rank",len(piv),flush=True)
        return 0
    num=()
    for a,b in zip(cols,v):
        num=O.plus(num,O.scale(a,b))
    p0,rem=O.div(num,old)
    want(not rem and O.times(old,p0)==num and len(p0)<=3,"exact p0 multiply-back")
    g=O.gcd(u,p0)
    passed=len(g)==1
    wd=lambda a: bytes(a).hex() if a else "-"
    print(wire,"pivots",piv,"minor",wd(det),"p0",list(map(wd,p0)),
          "gcd",list(map(wd,g)),"RANK-9-PAID" if passed else "OPEN",flush=True)
    return d if passed else 0


def main():
    setrlimit(RLIMIT_CPU,(3,4))
    setrlimit(RLIMIT_AS,(128*2**20,128*2**20))
    base=Path(__file__).resolve().parent.parent
    with (base/CLEAN/"receipt.txt").open("rb") as f:
        raw=f.read(16*1024+1)
    want(len(raw)<=16*1024 and sha256(raw).hexdigest()==OBS,"immutable clean receipt")
    lines=raw.decode("utf-8").splitlines()
    want(lines.count("OPEN 3c01 original old/tenth/eleventh Chart guard unpaid")==1,
         "unexpected 3c01 provenance")
    records=[loads(s) for s in lines if s.startswith("{")]
    want([(a["factor"],a["degree"]) for a in records]==list(SPECS),"unexpected clean fields")
    paid=sum(one(data,wire,d) for data,(wire,d) in zip(records,SPECS))
    print("geometric roots rank-nine paid/open on four fields:",paid,35-paid,flush=True)
    print("3c01 OPEN: authenticated raw coefficient wires not archived; no replay",flush=True)


if __name__=="__main__":
    main()
