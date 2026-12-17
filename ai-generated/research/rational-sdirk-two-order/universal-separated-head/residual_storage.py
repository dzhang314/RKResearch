"""Matched coefficient-storage and arithmetic tests for centered SDIRK.

The ordinary tableau generator records its own factors; no fitted surrogate.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import fsum, isqrt, sqrt
from sys import argv
from functools import lru_cache
from replay import Method, dot, mv, ev
from one_step_storage import round_binary, amplification, decimal

class Capture(Method):
    def build_captured(self):
        self.literal, self.lifts = {}, []
        self.coefficient_trace = (self.literal,self.lifts)
        self.build_block_reuse(centered=True)
        self.coefficient_trace = None
        self.pins={}
        for lift in self.lifts:
            t,s,c=lift["t"],lift["s"],lift["c"]
            ids=lift["indices"]
            assert [sum(row) for row in lift["Dpad"]] == [1]+[0]*(lift["q"]-1)
            heads={x:i for x,i in zip(c[:t+1],ids[:t+1])}
            for j in range(t+1,s):
                i=ids[j]
                assert i not in self.pins
                self.pins[i]=(lift,j,heads)
                assert heads[c[j]] < i and sum(lift["correction"][j-t-1])==0
                # Verify exact sparse physical row difference pre/post fold.
                physical=self.A[i][:-1]
                ref=self.A[heads[c[j]]]
                reference=ref[:-1]+[F(0)]*(i-len(ref)+1)
                wanted=lift["correction"][j-t-1][:]+[F(0)]*(i-lift["m"])
                for k,a in enumerate(lift["S"][j]):
                    if not a:continue
                    assert ids[k]<i
                    wanted[ids[k]]+=a
                    row=mv(list(map(list,zip(*lift["Dpad"]))),ev(c[k],lift["q"]))
                    for b,y in enumerate(row):wanted[b]-=a*y
                assert wanted==[x-y for x,y in zip(physical,reference)],(self.p,i)
        if not self.lifts:
            self.head_weights=dict(enumerate(self.b))
            self.output_pins=[]
            return self
        last=self.lifts[-1]; nh=last["t"]+1
        self.head_weights=dict(zip(last["indices"][:nh],last["w"][:nh]))
        self.output_pins=[]
        for i,x,w in zip(last["indices"][nh:],last["c"][nh:],last["w"][nh:]):
            hi=self.pins[i][2][x]
            self.head_weights[hi]+=w
            self.output_pins.append((i,hi,w))
        ac=[F(0)]*len(self.A)
        for i,w in self.head_weights.items(): ac[i]+=w
        for i,j,w in self.output_pins: ac[i]+=w;ac[j]-=w
        assert ac==self.b and sum(self.head_weights.values())==1
        for i,(x,D) in self.literal.items():
            assert [sum(row) for row in D]==[1]+[0]*(len(D)-1)
            feed=self.feed(x,D)
            assert self.A[i]==feed+[0]*(i-len(feed))+[1]
        return self

def from_stored(M,z, mode, bits=None, output="split", output_bits=None, rounded=None):
    st=[]
    @lru_cache(None)
    def f(kind,a):
        return round_binary(a,bits) if bits is not None and (rounded is None or kind in rounded) else a
    @lru_cache(None)
    def w(a):
        return round_binary(a,output_bits) if output_bits is not None else a
    dcache={}
    for i,row in enumerate(M.A):
        if mode in ("pin","full") and i in M.pins:
            lift,j,heads=M.pins[i]
            ident=id(lift)
            if ident not in dcache:
                dcache[ident]=mv([[f("decoder",c) for c in v] for v in lift["Dpad"]],st)
            dc=dcache[ident]
            K=lift["correction"][j-lift["t"]-1]
            cp=lift["c"]; ids=lift["indices"]
            terms=F(0)
            for k,a in enumerate(lift["S"][j]):
                if not a:continue
                # Keep references and actual pin differences separate.
                v=st[heads[cp[k]]]
                diff=st[ids[k]]-v
                terms+=f("strict",a)*(v-dot([f("eval",x) for x in ev(cp[k],lift["q"])],dc)+diff)
            st.append(st[heads[cp[j]]]+z*(dot([f("correction",x) for x in K],st)+terms)/(1-z))
        elif mode=="full" and i in M.literal:
            x,D=M.literal[i]
            d=mv([[f("decoder",c) for c in row] for row in D],st)
            jf=[F(x**(j+1),j+1)-x**j for j in range(len(D))]
            st.append(z*(x+dot([f("head-eval",a) for a in jf],d))/(1-z))
        else:
            st.append(z*(M.c[i]+dot([f("flat-head",a) for a in row[:-1]],st))/(1-z))
    if output=="split":
        # Output anchored at the constant RHS. RHS differences are scalar Y deviations.
        v=sum(w(a)*st[i] for i,a in M.head_weights.items())+sum(w(a)*(st[i]-st[j]) for i,j,a in M.output_pins)
    else:
        v=dot([w(a) for a in M.b],st)
    return 1+z*(1+v),st

def linear_test(orders):
    for p in orders:
        M=Capture(p).build_captured()
        print("p",p,"s",len(M.A),"generated pin/decoder rows",len(M.pins),len(M.literal),"unsplit alpha l1",float(sum(map(abs,M.head_weights.values()))),flush=True)
        for z in [F(-1,i) for i in [128,8,2,1]]:
            exact=amplification(M.A,M.b,z)
            solved=[from_stored(M,z,k) for k in ("flat","pin","full")]
            assert all(a==exact for a,b in solved)
            assert solved[0][1]==solved[1][1]==solved[2][1]
            modes=("flat","pin","full")
            with localcontext() as ctx:
                ctx.prec=100
                for q in (24,53,113):
                    a0=[[round_binary(v,q) for v in row] for row in M.A]
                    b0=[round_binary(v,q) for v in M.b]
                    A=amplification(a0,M.b,z)
                    AB=amplification(a0,b0,z)
                    out=[]
                    for k in modes:
                        only,_=from_stored(M,z,k,q)
                        allstore,_=from_stored(M,z,k,q,output_bits=q)
                        out.extend([only-exact,allstore-only])
                    rhs_constant_rows=max(abs(sum(row)-x) for row,x in zip(a0,M.c))
                    print("z",str(z),"bits",q,"old_A",f"{decimal(A-exact):.8e}","old_b_on_A",f"{decimal(AB-A):.8e}",
                          "anchored-flat_A/out pin_A/out full_A/out",*(f"{decimal(e):.8e}" for e in out),flush=True)
                    if q==53 and z==F(-1,128):
                        print("raw constant-RHS unscaled row/output errors",f"{decimal(rhs_constant_rows):.6e}",f"{decimal(sum(b0)-1):.6e}",flush=True)
                if z==F(-1,128):
                    for mode,cats in [("pin", ("decoder","strict","eval","correction","flat-head")),("full",("decoder","strict","eval","correction","head-eval"))]:
                        for b in (53,64,80,96):
                            both=from_stored(M,z,mode,b)[0]-exact
                            print("selective",mode,b,"all",f"{decimal(both):.8e}",*(f"{k}={decimal(from_stored(M,z,mode,b,rounded={k})[0]-exact):.8e}" for k in cats),flush=True)


def solve(M, hf, mode, bits=None):
    @lru_cache(None)
    def d(a):
        a=F(a)
        return D(a.numerator)/D(a.denominator)
    @lru_cache(None)
    def f(a):
        return d(round_binary(a,bits) if bits is not None else a)
    h=d(hf)
    u=[]; rhs=[]; deltas={}; dcache={}
    def near(beta,B):
        disc=beta*beta-4*h*B
        if disc<0:
            raise ArithmeticError("negative discriminant",len(u)+1,disc)
        denom=beta+disc.sqrt()
        if not denom:
            raise ArithmeticError("zero local branch denominator",len(u)+1,disc)
        return 2*B/denom
    for i,row in enumerate(M.A):
        if mode in ("pin","full") and i in M.pins:
            lift,j,heads=M.pins[i]; key=id(lift)
            if key not in dcache:
                dcache[key]=mv([[f(a) for a in r] for r in lift["Dpad"]],rhs)
            dc=dcache[key]
            K=lift["correction"][j-lift["t"]-1]; cp=lift["c"]; ids=lift["indices"]
            forcing=dot([f(a) for a in K],rhs)
            for k,a in enumerate(lift["S"][j]):
                if not a: continue
                ref=heads[cp[k]]
                forcing+=f(a)*(rhs[ref]-dot([f(a) for a in ev(cp[k],lift["q"])],dc)+deltas.get(ids[k],D(0)))
            hi=heads[cp[j]]
            delta=near(1-2*h*(1+u[hi]),h*forcing)
            # Evaluate difference of squares from the actual difference.
            resid=delta*(2*(1+u[hi])+delta)
            yy=u[hi]+delta
            d_rhs=rhs[hi]+resid
            deltas[i]=resid
        elif mode=="full" and i in M.literal:
            x,V=M.literal[i]
            Dval=mv([[f(a) for a in r] for r in V],rhs)
            jf=[F(x**(j+1),j+1)-x**j for j in range(len(V))]
            yy=near(1-2*h,h*(d(x)+dot([f(a) for a in jf],Dval)))
            d_rhs=yy*(2+yy)
        elif mode=="raw":
            # Standard Butcher form stores A itself. Solve its quadratic in Y,
            # and only subtract one afterwards for matched diagnostics.
            H=1+h*sum(f(a)*(1+r) for a,r in zip(row[:-1],rhs) if a)
            yy=near(D(1),H)-1
            d_rhs=yy*(2+yy)
        else:
            yy=near(1-2*h,h*(d(M.c[i])+dot([f(a) for a in row[:-1]],rhs)))
            d_rhs=yy*(2+yy)
        u.append(yy);rhs.append(d_rhs)
    if mode=="raw":
        out=1+h*sum(f(b)*(1+r) for b,r in zip(M.b,rhs) if b)
    else:
        out=1+h*(1+sum(f(a)*rhs[i] for i,a in M.head_weights.items())+
                 sum(f(a)*deltas.get(i,rhs[i]-rhs[j]) for i,j,a in M.output_pins))
    return out

def evaluate(M,h,mode,bits):
    try:return solve(M,h,mode,bits)
    except ArithmeticError as exc:
        return (exc.args[0],exc.args[1],f"{exc.args[2]:.6e}")


def fast(M,h,mode,stable=True):
    hr=float(h)
    @lru_cache(None)
    def cv(a):return float(round_binary(a,53))
    def dot(a,b):return fsum(x*y for x,y in zip(a,b) if x and y)
    qs=[]; rhs=[]; differences={}; dd={}
    def root(beta,B):
        discr=beta*beta-4*hr*B
        if discr<0:raise ArithmeticError("negative discriminant",len(qs)+1)
        return 2*B/(beta+sqrt(discr))
    for i,row in enumerate(M.A):
        if mode in ("pin","full") and i in M.pins:
            lift,j,heads=M.pins[i]; key=id(lift)
            if key not in dd:
                dd[key]=[dot([cv(a) for a in r],rhs) for r in lift["Dpad"]]
            Dcache=dd[key]; K=lift["correction"][j-lift["t"]-1]; cp=lift["c"]; ids=lift["indices"]
            corrections=[]
            for k,a in enumerate(lift["S"][j]):
                if not a:continue
                r=heads[cp[k]]
                diff=differences.get(ids[k],0.0)
                corrections.append(cv(a)*(rhs[r]-dot([cv(b) for b in ev(cp[k],lift["q"])],Dcache)+diff))
            hi=heads[cp[j]]
            delta=root(1-2*hr*(1+qs[hi]), hr*fsum([dot([cv(a) for a in K],rhs),*corrections]))
            y=1+qs[hi]
            rd=delta*(2*y+delta) if stable else (y+delta)**2-y*y
            u=qs[hi]+delta; r=rhs[hi]+rd
            differences[i]=rd
        elif mode=="full" and i in M.literal:
            x,V=M.literal[i]
            Q=[dot([cv(a) for a in r],rhs) for r in V]
            jf=[F(x**(j+1),j+1)-x**j for j in range(len(V))]
            u=root(1-2*hr,hr*(float(x)+dot([cv(a) for a in jf],Q)))
            r=u*(2+u) if stable else (1+u)**2-1
        elif mode=="raw":
            H=1+hr*fsum(cv(a)*(1+r) for a,r in zip(row[:-1],rhs) if a)
            u=root(1,H)-1
            r=u*(2+u)
        else:
            H=hr*(float(M.c[i])+dot([cv(a) for a in row[:-1]],rhs))
            u=root(1-2*hr,H)
            r=u*(2+u) if stable else (1+u)**2-1
        qs.append(u);rhs.append(r)
    if mode=="raw":
        return 1+hr*fsum(cv(b)*(1+r) for b,r in zip(M.b,rhs) if b)
    return 1+hr*(1+fsum([fsum(cv(w)*rhs[i] for i,w in M.head_weights.items()),
                       fsum(cv(w)*differences.get(i,rhs[i]-rhs[j]) for i,j,w in M.output_pins)]))


def nonlinear_test(orders):
    for p in orders:
        M=Capture(p).build_captured()
        steps=[F(-1,1024),F(-1,128),F(1,128)]
        if p==15:
            steps+=[F(-1,2**k) for k in (20,16,14,12,11)]
        for h in steps:
            out={}
            for prec in (90,140):
                with localcontext() as ctx:
                    ctx.prec=prec
                    reference=evaluate(M,h,"raw",None)
                    for mode in ("flat","pin","full"):
                        check=evaluate(M,h,mode,None)
                        if isinstance(reference,D):
                            assert isinstance(check,D) and abs(check-reference)<D("1e-50")
                        else:
                            assert not isinstance(check,D) and check[:2]==reference[:2]
                    out[prec]=[evaluate(M,h,mode,53) for mode in ("raw","flat","pin","full")]
                    if prec==140:
                        fmt=f"{reference:.15e}" if isinstance(reference,D) else reference
                        print("quadratic",p,h,"exact coefficients",fmt,"stored minus exact or failure",
                              *[f"{v-reference:.8e}" if isinstance(v,D) and isinstance(reference,D) else v for v in out[prec]],flush=True)
                        executed=[]
                        for i,(mode,stable) in enumerate((("raw",True),("flat",True),("pin",True),("full",True),("full",False))):
                            rounded=out[prec][min(i,3)]
                            try:
                                value=fast(M,h,mode,stable)
                                total=f"{D(value)-reference:.8e}" if isinstance(reference,D) else None
                                arith=f"{D(value)-rounded:.8e}" if isinstance(rounded,D) else None
                                executed.append((total,arith))
                            except ArithmeticError as ex:
                                executed.append(ex.args)
                        print("binary64 (same-method perturbation, arithmetic-only); raw, anchor, pin, full stable, full plain",executed,flush=True)
            for lo,hi in zip(out[90],out[140]):
                assert ((isinstance(lo,D) and isinstance(hi,D) and abs(lo-hi)<D("1e-45"))
                        or (not isinstance(lo,D) and not isinstance(hi,D) and lo[:2]==hi[:2]))

def raw_quadratic_interval(M, h, round_weight=lambda x: x, bits=512):
    """Return (status, first stage or total stages, rational lower/upper bounds).

    Failure bounds enclose the discriminant, other final bounds the output.
    Round only interval endpoints outward; all weighted computations are exact.
    """
    h = F(h)
    assert h and bits > 0 and round_weight(F(1)) == 1 and len(M.A) == len(M.b)
    scale = 1 << bits
    def down(x):
        return F(scale*x.numerator // x.denominator, scale)
    def sqrt_down(x):
        return F(isqrt(scale*scale*x.numerator // x.denominator), scale)
    def times(c, lo, hi):
        return (c*lo,c*hi) if c >= 0 else (c*hi,c*lo)
    def square(lo, hi):
        a,b = lo*lo,hi*hi
        return (0 if lo <= 0 <= hi else min(a,b), max(a,b))
    def response(row, squares):
        lo = hi = F(1)
        for weight, (a,b) in zip(row, squares):
            u,v = times(h*round_weight(weight),a,b)
            lo += u
            hi += v
        return lo,hi

    squares = []
    for i,row in enumerate(M.A,1):
        assert row[-1] == 1 and len(row) == i
        lo,hi = times(-4*h,*response(row[:-1],squares))
        lo,hi = 1+lo,1+hi
        if hi < 0:
            return "negative",i,lo,hi
        if lo <= 0:
            return "unresolved",i,lo,hi
        u,v = times(-1/(2*h),sqrt_down(lo),sqrt_down(hi)+F(1,scale))
        # Smaller h-scaled root Y=(1-sqrt(discriminant))/(2h).
        origin = 1/(2*h)
        squares.append(square(down(origin+u),-down(-origin-v)))
    return "real",len(M.A),*response(M.b,squares)


def interval_test(orders):
    common = (F(-1,1024),F(-1,128),F(1,128))
    for p in orders:
        M = Method(p).build_block_reuse(centered=True)
        hs = common + tuple(F(-1,2**k) for k in (20,16,14,12,11)) if p==15 else common
        for h in hs:
            for label, rounding in (("exact-coefficients",lambda x:x),("stored-binary53",round_binary)):
                status,i,lo,hi = raw_quadratic_interval(M,h,rounding)
                assert status != "unresolved"
                with localcontext() as ctx:
                    ctx.prec = 70
                    quantity = "D" if status=="negative" else "step"
                    print(p,h,label,status,i,quantity,f"{decimal((lo+hi)/2):.16e}",
                          "width",f"{decimal(hi-lo):.5e}",flush=True)


if __name__=="__main__":
    choices=[k for k in argv[1:] if not k.startswith("--")]
    orders=list(map(int,choices)) or [10,12,15]
    if any(p<1 for p in orders): raise SystemExit("orders must be positive")
    if "--interval-only" in argv:
        interval_test(orders if choices else (12,15))
    else:
        if "--quadratic-only" not in argv: linear_test(orders)
        if "--linear-only" not in argv: nonlinear_test(orders)
