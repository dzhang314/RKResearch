#!/usr/bin/env python3
"""Ground-polynomial-only septic type of the one repeated-good f12."""

import ast
import json
from hashlib import sha256
from math import comb, lcm
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P=19
D=12
PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
F11=PREFIX+"repeated-good-f11-type-preflight"
CLOSED=PREFIX+"repeated-good-f11-sole-orbit-fifth"
PRIME="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-sole-orbit-fifth": "c14b8cbe38a0a711abce14ed0d6d2b90d0f8218673ecdca25b2b1210f5ccd2e3",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-type-preflight": "fb8dc722593ecfe3a63b2968713b28bc1432d45b508a7cc04da4e6c9615e14e8",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete": "c9df3573ad1756b85fddf5bcad23d18b4631db25f1f84d7099d633b6aa964c3c",
}
F11_OUT="8b758340abef5d64dae976210636558834e59fbcf7975a31331db3d0543c5da5"
F11_SOURCE="8fdd937f63fa4cded7d2bd98f3616bb3b47f2edbc42c77a3fcd3d44271e50ea7"
F11_CLOSED_OUT="faf435b4465fe6a1dc6848ac8f587449e8c0bbbcc1b9a1d7124867cc34cf3300"
F11_POLY="addd1bd916bdbe9fb5659661b73acceee59c6c14dfc1c64c9d0f0964a3a362e9"
H_OTHER="2b4cbd8a4dd03d860eebb900acee2749e84b35db44336e1faa037a2bd810de0b"
UNTOUCHED_FOR_F11="2422975602a367453dfcc8215a3c5505ecbc3ff20c6f531bec1e93d7dfef3d91"
PREVIOUS_FULL="61e30c1d9e50b1b9f2d50fe8acf36dbd76f3348ad566f3fec2df2ccfd51ddc67"
A0=nmod_poly([],P)
A1=nmod_poly([1],P)
T=nmod_poly([0,1],P)
Q=P**D


def req(q,label,value=None):
    if not q:
        raise ValueError((label,value))


def sha(x):
    return sha256(x).hexdigest()


def js(o):
    return json.dumps(o,ensure_ascii=True,separators=(",",":"))


def hs(o):
    return sha(js(o).encode("ascii"))


def only(lines,label):
    x,=[s[len(label):] for s in lines if s.startswith(label)]
    return json.loads(x)


def emit(label,obj):
    print(label+" "+js(obj),flush=True)


def co(y):
    return [int(y[i]) for i in range(y.degree()+1)]


def ground(a,degree,digest):
    req(type(a) is list and len(a)==degree+1 and a[-1]==1 and
        all(type(v) is int and 0<=v<P for v in a) and hs(a)==digest,
        "ground input",degree)
    return nmod_poly(a,P)


def div_ground(a,b):
    q,r=divmod(a,b)
    req(not r and q*b==a,"exact ground division",b.degree())
    return q


def load_data():
    own=Path(__file__).resolve().parent
    rows=(own/"PINNED.tsv").read_text().splitlines()
    req(rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1,"own pin header")
    req(dict(s.split("\t") for s in rows[1:])==PINS,"own pin rows")
    roots=tuple(Path(x).resolve() for x in
                environ.get("RK_M5_INPUT_ROOTS",str(own.parent)).split(pathsep))
    paths={n:next(r/n for r in roots if (r/n/"SHA256SUMS").is_file()
                  and sha((r/n/"SHA256SUMS").read_bytes())==digest) for n,digest in PINS.items()}
    for path,digest in ((paths[F11],F11_OUT),(paths[CLOSED],F11_CLOSED_OUT)):
        req((path/"expected.stderr").read_bytes()==b"" and
            sha((path/"expected.txt").read_bytes())==digest,"trusted literal output",path.name)
    x=(paths[F11]/"expected.txt").read_text().splitlines()
    q=[json.loads(s[11:]) for s in x if s.startswith("polynomial ")]
    specs=[(11,F11_POLY),(109,H_OTHER),(666,UNTOUCHED_FOR_F11),(732,PREVIOUS_FULL)]
    req(len(q)==4 and [(a["degree"],a["coefficients_sha256"]) for a in q]==specs,
        "f11 receipts exact degrees")
    f11,h,raw,prev=[ground(a["coefficients"],d,di) for a,(d,di) in zip(q,specs)]
    c=nmod_poly([7,1],P)
    req(f11**6*raw==prev and raw==c**12*h**6 and h.gcd(c)==A1 and h.gcd(h.derivative())==A1,
        "f11 complement and separate zero-clock support")
    y=(paths[CLOSED]/"expected.txt").read_text().splitlines()
    req(only(y,"scope ")=={"selected_f11_residue_excluded":True,
                         "removed_necessary_residue_mass":66,
                         "remaining_necessary_residue_mass":666,
                         "no_change_to_unrestricted_stage_bound":True},
        "actual fifth excludes just f11")
    co0=only(y,"retained complements ")
    req(co0["untested_complement_degree"]==666 and co0["untested_complement_sha256"]==UNTOUCHED_FOR_F11
        and co0["full_retained_degree"]==732 and co0["full_retained_sha256"]==PREVIOUS_FULL,
        "actual fifth scope linked to exact complements")
    # The wrapper independently verifies the prime-field theorem manifest and its
    # entries; this recognises its exact endpoint but never executes its proof.
    req(sha((paths[PRIME]/"SHA256SUMS").read_bytes())==PINS[PRIME],
        "pinned separate prime-field theorem")
    src=(paths[F11]/"preflight11.py").read_bytes()
    req(sha(src)==F11_SOURCE,"pinned integer Jacobi source")
    names={"legendre","jacobi"}
    defs=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name in names]
    req(len(defs)==2 and {n.name for n in defs}==names,"exact Jacobi definitions")
    env={"comb":comb}
    exec(compile(ast.Module(body=defs,type_ignores=[]),str(paths[F11]/"preflight11.py"),"exec"),env)
    j7,j6=env["jacobi"](7),env["jacobi"](6)
    req((len(j7),len(j6),j7[-1],j6[-1],j7[0],j6[0])==(8,7,6435,1716,-8,7),"Jacobi invariants")
    return h,c,raw,j7,j6


def select(h,c,raw):
    y=T
    pts={}
    for j in range(1,D+1):
        y=pow(y,P,h)
        if j in (1,4,6,12):
            pts[j]=h.gcd(y-T)
    linear=pts[1]
    req(linear.degree()==2 and pts[4]==linear==pts[6],
        "only prior degree-one factors in proper-divisor tests")
    f=div_ground(pts[12],linear)
    req(f.degree()==D and f.gcd(f.derivative())==A1 and f.gcd(linear)==A1 and f.gcd(c)==A1,
        "selected disjoint degree twelve")
    w=T%f
    req(pow(w,Q,f)==w and f.gcd(pow(w,P**6,f)-w)==A1 and f.gcd(pow(w,P**4,f)-w)==A1,
        "independent degree-twelve irreducibility")
    other=div_ground(h,f)
    nonlinear=div_ground(h,linear)
    other_nonlinear=div_ground(nonlinear,f)
    req(other_nonlinear.degree()==95 and other==linear*other_nonlinear,"other nonlinear support retained")
    prime=c**12*linear**6
    joined=nonlinear**6
    raw_untested=c**12*other**6
    joined_untested=other_nonlinear**6
    req(prime.degree()==24 and joined.degree()==642 and raw_untested.degree()==594 and
        joined_untested.degree()==570 and joined*prime==raw and
        raw_untested*f**6==raw and joined_untested*f**6==joined and
        prime*joined_untested==raw_untested and raw_untested.gcd(f)==A1 and
        prime.gcd(joined)==A1,"full disjoint mass reconciliation")
    return f,linear,prime,joined,raw_untested,joined_untested


def polynomial(name,f):
    x=co(f)
    emit("polynomial",{"name":name,"degree":f.degree(),"sha256":hs(x),"coefficients":x})


class GroundQuotientSeptic:
    """Only nmod_poly over the ground field; no finite-field constructors."""
    def __init__(self,mod,j7,j6):
        self.mod=mod
        j6=j6+[0]
        inv=pow(6435,-1,P)
        self.w=[(nmod_poly([a,b],P)*inv)%mod for a,b in zip(j7,j6)]
        req(len(self.w)==8 and self.w[-1]==A1 and self.w[0]!=A0 and self.w[0].gcd(mod)==A1,
            "monic nonzero septic in the certified quotient")
        self.x=[A0,A1]
        self.count=0

    @staticmethod
    def trim(a):
        i=len(a)
        while i and not a[i-1]:
            i-=1
        return a[:i]

    def minus(self,a,b):
        n=max(len(a),len(b))
        pad=lambda v:v+[A0]*(n-len(v))
        return self.trim([x-y for x,y in zip(pad(a),pad(b))])

    def plus_constant(self,a,c):
        return self.trim([(a[0] if a else A0)+c]+a[1:])

    def ax(self,c,d):
        return (c*d)%self.mod

    def mod_w(self,a):
        z=self.trim(a)
        while len(z)>7:
            i=len(z)-8
            key=z[-1]
            for j in range(8):
                z[i+j]=z[i+j]-self.ax(key,self.w[j])
            req(not z[-1],"monic septic leading cancellation")
            z=self.trim(z)
        return z

    def mul(self,a,b):
        req(len(a)<=7 and len(b)<=7,"degree-six residue multiplication")
        self.count+=1
        req(self.count<=400,"ground quotient product cap")
        if not a or not b:
            return []
        z=[A0]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                z[i+j]=z[i+j]+self.ax(c,d)
        return self.mod_w(z)

    def power(self,a,n):
        ans=[A1]
        for digit in bin(n)[2:]:
            ans=self.mul(ans,ans)
            if digit=="1":
                ans=self.mul(ans,a)
        return ans

    def compose(self,a,b):
        c=[]
        for v in reversed(a):
            c=self.plus_constant(self.mul(c,b),v)
        return c

    def p_twist(self,a,xp):
        return self.compose([pow(c,P,self.mod) for c in a],xp)

    def prem(self,a,b):
        req(bool(b),"nonzero pseudo-remainder divisor")
        r=a[:]
        while len(r)>=len(b):
            n=len(r)
            i=n-len(b)
            l=r[-1]
            z=[self.ax(c,b[-1]) for c in r]
            for j,d in enumerate(b):
                z[i+j]=z[i+j]-self.ax(l,d)
            req(not z[-1],"pseudo-remainder leading cancellation")
            r=self.trim(z)
            req(len(r)<n,"pseudo-remainder degree descent")
        return r

    def gcd_degree(self,a,b):
        aa,bb=self.trim(a),self.trim(b)
        while bb:
            aa,bb=bb,self.prem(aa,bb)
        req(bool(aa),"nonzero final gcd")
        return len(aa)-1

    @staticmethod
    def enc(a):
        return [co(c) for c in a]

    def type(self):
        der=self.trim([v*j for j,v in enumerate(self.w) if j])
        req(self.gcd_degree(self.w,der)==0,"square-free residue septic")
        req(pow(T%self.mod,Q,self.mod)==T%self.mod and Q.bit_length()<=51,"coefficient field Frobenius")
        xq=self.power(self.x,Q)
        xp=self.power(self.x,P)
        independent=self.x
        for _ in range(D):
            independent=self.p_twist(independent,xp)
        req(xq==independent,"binary power versus twelve semilinear p-steps")
        gcounts={}
        y=self.x
        counts={}
        for j in range(1,8):
            y=self.compose(y,xq)
            gcounts[j]=self.gcd_degree(self.w,self.minus(y,self.x))
            leftover=gcounts[j]-sum(d*n for d,n in counts.items() if j%d==0)
            req(leftover>=0 and leftover%j==0,"Frobenius degree ledger",(j,leftover))
            counts[j]=leftover//j
        relative=[j for j in sorted(counts) for _ in range(counts[j])]
        req(relative and sum(relative)==7 and lcm(*relative)<=12,"septic type recombination",relative)
        ell=lcm(*relative)
        y=self.x
        for _ in range(ell):
            y=self.compose(y,xq)
        req(y==self.x,"recovered full Frobenius period",ell)
        w=self.enc(self.w)
        en=self.enc(xq)
        emit("ground septic type",{"relative_degrees":relative,"gcd_degrees":[gcounts[j] for j in range(1,8)],
                                  "relative_frobenius_period":ell,"monic_coefficients":w,
                                  "monic_coefficients_sha256":hs(w),"X_to_q_coefficients":en,
                                  "X_to_q_sha256":hs(en),"monic_residue_products":self.count,
                                  "native_extension_contexts":0,"split_fields":0})
        req(not any(j in (5,7) for j in relative),
            "multiplicity-six consistency diagnostic; all support kept",relative)


def main():
    req(len(argv)==1,"one preflight only")
    h,c,raw,j7,j6=load_data()
    f,linear,prime,joined,other,joined_other=select(h,c,raw)
    for name,z in (("selected repeated-good f12",f),
                   ("two separately excluded prime-field linears",linear),
                   ("prime-field exclusion factor in raw complement",prime),
                   ("raw residual after f11 only",raw),
                   ("joined residual after f11 and prime-field theorem",joined),
                   ("raw other support if f12 isolated, not removed",other),
                   ("joined other support if f12 isolated, not removed",joined_other)):
        polynomial(name,z)
    emit("mass reconciliation",{"raw_after_f11":666,"separately_proved_prime_field_mass":24,
                                "separate_zero_clock_mass":12,"separate_two_linear_mass":12,
                                "joined":642,"selected_mass":72,"other_raw_if_selected":594,
                                "other_joined_if_selected":570,"removed_in_this_preflight":0})
    GroundQuotientSeptic(f,j7,j6).type()
    print("No pair, derivative, fifth test, other parameter, diagonal, or lift evaluated.")


if __name__=="__main__":
    main()
