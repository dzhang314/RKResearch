#!/usr/bin/env python3
"""Held exact checker: only the moving weighted-origin regular DIRK14 scalar hull."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, gcd, lcm
from pathlib import Path
from flint import ctx, fmpq as Q, fmpq_poly as AP

ROOT = "ai-generated/research/dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular"
PINS = {
    ROOT+"-moving-weighted-origin-finite-mask-projection/README.md": "adbdb2c34aa278ec9c4016665c325b684233d59e6dcefd13da2d2d6ec2fb4d87",
    ROOT+"-moving-weighted-origin-guarded-resultant-cap/README.md": "5cdc37f6930aeb7d6d9a233da23d4eccb82216b07310be68232744cd061f5515",
    ROOT+"-moving-all-proper-finite-mask-projection/README.md": "23d6aec184dc85c301957fa38a03ff342a2033efbaebf136a5c883d9237dfa08",
    ROOT+"-eighth-clean-tie/README.md": "a026558affbc93468eacae64011868855c4aa6a04868063bbdaee31ec778af6b",
}
ctx.threads=1
ZERO, ONE, A = AP(), AP([1]), AP([0,1])
CNT = dict(determinants=0, bareiss_updates=0, xgcd=0, sturm_variations=0,
           sturm_polynomial_signs=0, subdivisions=0, split_endpoint_tests=0,
           max_determinant_register_bits=0, max_rational_coefficient_bits=0,
           max_endpoint_bits=0, max_homogeneous_evaluation_bits=0)
CAP = dict(determinants=21, bareiss_updates=1211, xgcd=24, sturm_variations=8192,
           sturm_polynomial_signs=500000, subdivisions=4096, split_endpoint_tests=8192,
           max_determinant_register_bits=1536, max_rational_coefficient_bits=32768,
           max_endpoint_bits=4096, max_homogeneous_evaluation_bits=524288)


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def tick(name, quantity=1, peak=False):
    CNT[name] = max(CNT[name],quantity) if peak else CNT[name]+quantity
    need(CNT[name] <= CAP[name],name+" cap")


def check_pins(repo):
    for name,digest in PINS.items():
        p=repo/name
        need(0<p.stat().st_size<=65536,"pinned bytes cap: "+name)
        need(sha256(p.read_bytes()).hexdigest()==digest,"pinned source mismatch: "+name)


def coeff(p,i):
    return p[i] if 0<=i<len(p) else ZERO


def cbit(c):
    return max(abs(int(c.numerator)).bit_length(),int(c.denominator).bit_length())


def checked(p, lab, dg=180, detbits=None):
    need(p.degree()<=dg,lab+" degree cap")
    for c in p.coeffs():
        if detbits is not None:
            need(int(c.denominator)==1,lab+" noninteger determinant register")
            b=abs(int(c.numerator)).bit_length()
            tick("max_determinant_register_bits",b,True)
            need(b<=detbits,lab+" local register cap")
        else:
            tick("max_rational_coefficient_bits",cbit(c),True)
    return p


def exact(f,g,lab):
    need(bool(g),lab+" zero divisor")
    q,r=divmod(f,g)
    need(not r and q*g==f,lab+" exact quotient multiply-back")
    return q


def monic(f):
    need(bool(f),"zero monic request")
    return checked(f*(Q(1)/f.leading_coefficient()),"monic",96)


def xgcd(f,g,lab):
    tick("xgcd")
    need(f or g,lab+" zero pair")
    if not g:
        d,u,v=monic(f),AP([Q(1)/f.leading_coefficient()]),ZERO
    elif not f:
        d,u,v=monic(g),ZERO,AP([Q(1)/g.leading_coefficient()])
    else:
        d,u,v=f.xgcd(g)
        z=Q(1)/d.leading_coefficient()
        d,u,v=d*z,u*z,v*z
    for p in (d,u,v):
        checked(p,lab,96)
    need(u*f+v*g==d,lab+" Bezout")
    exact(f,d,lab+" left")
    exact(g,d,lab+" right")
    return d,u,v


def legendre(n):
    return AP([(-1)**(n-i)*comb(n,i)*comb(n+i,i) for i in range(n+1)])


def make_inputs():
    L6,L7=legendre(6),legendre(7)
    H=exact(L6+L7,A,"shifted H")
    need(H==AP([14,-336,2520,-8400,13860,-11088,3432]) and L7[0]==-1
         and L7[7]==3432,"Legendre normalization")
    N=[L7*(H[i] if i<len(H) else 0)-H*L7[i] for i in range(8)]
    K=[ZERO]*7
    K[6]=N[7]
    for i in range(6,0,-1):
        K[i-1]=N[i]+A*K[i]
    need(all(coeff(K,i-1)-A*coeff(K,i)==N[i] for i in range(8)),"K multiply-back")
    need(K[6]==-H*L7[7] and all(p.degree()<=6 for p in K),"K leaders")
    P=[]
    for j in range(6):
        z=ZERO
        for i in range(j+1,7):
            d=i-j+1
            need(420%d==0,"exact P scale")
            z=z+K[i]*A**(i-j-1)*(420//d)
        P.append(z)
        need(z.degree()<=11-j,"P triangular degree")
    need(P[5]==210*K[6],"P leader")
    delta=H+14*L7
    need(-A*K[0]==delta,"exact literal-origin guard sign")
    for p in K+P:
        checked(p,"integer inputs",11,65)
    return K,P,H,L7,delta


def shifted(K,P,j,i):
    need(0<=i<=j<=5,"shifted rows scope")
    rows=[(K,s) for s in reversed(range(5-j))]+[(P,s) for s in reversed(range(6-j))]
    powers=list(range(10-j,j,-1))+[i]
    need(len(rows)==len(powers)==11-2*j,"square chosen minor")
    return [[coeff(f,n-s) for n in powers] for f,s in rows]


def determinant(M):
    tick("determinants")
    n=len(M); T=[r[:] for r in M]
    need(1<=n<=11 and all(len(row)==n for row in T),"determinant width")
    prev,sgn=ONE,1
    for k in range(n-1):
        r=next((i for i in range(k,n) if T[i][k]),None)
        if r is None:
            return ZERO
        if r!=k:
            T[r],T[k]=T[k],T[r]
            sgn=-sgn
        piv=T[k][k]
        for i in range(k+1,n):
            u=T[i][k]
            for j in range(k+1,n):
                tick("bareiss_updates")
                left=checked(piv*T[i][j],"Bareiss left",192,1536)
                right=checked(u*T[k][j],"Bareiss right",192,1536)
                num=checked(left-right,"Bareiss numerator",192,1536)
                T[i][j]=checked(exact(num,prev,"Bareiss"),"Bareiss minor",96,768)
            T[i][k]=ZERO
        prev=piv
    return sgn*T[-1][-1]


def scalar_det(M,x):
    T=[[p(x) for p in row] for row in M]
    n=len(T)
    result=Q(1)
    for k in range(n):
        r=next((i for i in range(k,n) if T[i][k]),None)
        if r is None:
            return Q(0)
        if r!=k:
            T[r],T[k]=T[k],T[r]
            result=-result
        p=T[k][k]
        result*=p
        for i in range(k+1,n):
            z=T[i][k]/p
            for j in range(k+1,n):
                T[i][j]=T[i][j]-z*T[k][j]
            T[i][k]=Q(0)
    return result


def projection(K,P,H,L7,delta):
    raw=shifted(K,P,0,0)
    need([r[0] for r in raw]==[K[6]]+[ZERO]*4+[210*K[6]]+[ZERO]*5,
         "exact first column")
    deflated=[r[:] for r in raw]
    deflated[0][0],deflated[5][0]=ONE,AP([210])
    R=determinant(deflated)
    kappa=K[6][6]
    need(R.degree()==90 and R[90]==60**6*kappa**10,"exact resultant degree and sign")
    for x in (0,1):
        need(scalar_det(raw,x)==K[6](x)*R(x),"independent fixed scalar determinant")
    d,_,_=xgcd(R,R.derivative(),"projection squarefree")
    rad=monic(exact(R,d,"projection radical"))
    need(rad.gcd(rad.derivative())==ONE,"squarefree support")
    guard=A*H*L7*delta
    bad,_,_=xgcd(rad,guard,"exact a guards")
    allowed=exact(rad,bad,"surviving a support")
    need(allowed.gcd(guard)==ONE,"kept guard coprimality")
    return R,rad,bad,allowed


def modulo_exact(f,h,block,lab):
    n=len(h)-1
    need(n>=1 and h[-1]==ONE,lab+" monic t gcd")
    r=[p%block for p in f]
    for j in range(len(r)-1,n-1,-1):
        q=r[j]
        if q:
            for i in range(n+1):
                k=j-n+i
                r[k]=checked((r[k]-q*h[i])%block,lab,89)
    need(all(not z for z in r),lab+" exact t division")


def joint_blocks(K,P,allowed):
    pending=allowed
    entries=[]
    for j in range(1,6):
        if pending==ONE:
            break
        dj=determinant(shifted(K,P,j,j))
        need(dj.degree()<=96-17*j,"principal minor degree")
        zero,_,_=xgcd(pending,dj,"principal t minor zero")
        block=exact(pending,zero,"nonzero principal t minor block")
        need(block.gcd(zero)==ONE,"coprime t-minor blocks")
        if block!=ONE:
            unit,inv,_=xgcd(dj,block,"principal t minor unit")
            need(unit==ONE,"true principal t unit")
            g=[]
            for i in range(j):
                dr=determinant(shifted(K,P,j,i))
                need(dr.degree()<=96-17*j,"joint t coefficient degree")
                c=checked((dr*inv)%block,"joint t coefficient reduce",89)
                need((dj*c-dr)%block==ZERO,"joint t Cramer multiply-back")
                g.append(c)
            g.append(ONE)
            modulo_exact(K,g,block,"K modulo t gcd")
            modulo_exact(P,g,block,"P modulo t gcd")
            entries.append((j,block,g))
        pending=zero
    need(pending==ONE,"complete t gcd support partition")
    prod=ONE
    for _,block,_ in entries:
        prod=prod*block
    need(prod==allowed,"block product")
    return entries


def int_primitive(p):
    checked(p,"Sturm primitive input",90)
    need(bool(p),"zero Sturm normalization")
    D=1
    for c in p.coeffs():
        D=lcm(D,int(c.denominator))
        tick("max_rational_coefficient_bits",D.bit_length(),True)
    a=[int(c.numerator)*(D//int(c.denominator)) for c in p.coeffs()]
    content=0
    for z in a:
        content=gcd(content,abs(z))
    return checked(AP([z//content for z in a]),"Sturm positive normalization",90)


def sturm(p):
    f=int_primitive(p)
    need(f.degree()>=1,"constant Sturm input")
    S=[f,int_primitive(f.derivative())]
    while S[-1].degree()>0:
        r=-(S[-2]%S[-1])
        need(r and r.degree()<S[-1].degree(),"squarefree Sturm step")
        S.append(int_primitive(r))
    need(len(S)<=91,"Sturm chain cap")
    return [tuple(int(c.numerator) for c in q.coeffs()) for q in S]


def sign(x):
    return (x>0)-(x<0)


def change(seq):
    seq=[s for s in seq if s]
    return sum(a!=b for a,b in zip(seq,seq[1:]))


def psign(p,x):
    tick("sturm_polynomial_signs")
    n,d=x.numerator,x.denominator
    tick("max_endpoint_bits",max(abs(n).bit_length(),d.bit_length()),True)
    v,dd=p[-1],1
    for c in reversed(p[:-1]):
        dd*=d
        v=v*n+c*dd
        tick("max_homogeneous_evaluation_bits",max(dd.bit_length(),abs(v).bit_length()),True)
    return sign(v)


def var(S,x):
    tick("sturm_variations")
    return change(psign(p,x) for p in S)


def infin(S,side):
    return change(sign(p[-1])*(side**(len(p)-1)) for p in S)


def isolate(S):
    f=S[0]
    lead=abs(f[-1])
    bound=2+max((abs(c)+lead-1)//lead for c in f[:-1])
    lo,hi=Fraction(-bound),Fraction(bound)
    need(psign(f,lo) and psign(f,hi),"Cauchy endpoints off projection")
    left,right=var(S,lo),var(S,hi)
    need((left,right)==(infin(S,-1),infin(S,1)),"Cauchy bound signs")
    total=left-right
    need(0<=total<=len(f)-1,"real a count cap")
    stack=[(lo,hi,left,right)]
    out=[]
    while stack:
        lo,hi,left,right=stack.pop()
        n=left-right
        need(n>=0,"negative Sturm count")
        if n==0:
            continue
        if n==1:
            need(lo<hi and psign(f,lo) and psign(f,hi),"isolator endpoints off projection")
            out.append((lo,hi))
            continue
        tick("subdivisions")
        # Central dyadic cut, avoiding all rational roots exactly.
        for k in (128,*range(64,128),*range(129,193)):
            tick("split_endpoint_tests")
            m=lo+(hi-lo)*Fraction(k,256)
            if psign(f,m):
                break
        else:
            raise ArithmeticError("no nonroot central cut")
        mid=var(S,m)
        need(left>=mid>=right,"Sturm split conservation")
        stack.extend(((m,hi,mid,right),(lo,m,left,mid)))
    need(len(out)==total and all(u[1]<=v[0] for u,v in zip(out,out[1:])),
         "complete disjoint a intervals")
    return out


def scalar_enc(c):
    return [hex(int(c.numerator)),hex(int(c.denominator))]


def poly_enc(p):
    return [scalar_enc(c) for c in p.coeffs()]


def dig(obj):
    return sha256(json.dumps(obj,sort_keys=True,separators=(",",":")).encode("ascii")).hexdigest()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",type=Path,required=True)
    args=parser.parse_args()
    check_pins(args.repo)
    K,P,H,L7,delta=make_inputs()
    R,rad,bad,allowed=projection(K,P,H,L7,delta)
    blocks=joint_blocks(K,P,allowed)
    intervals=[] if allowed==ONE else isolate(sturm(allowed))
    SB=[sturm(q) for _,q,_ in blocks]
    exact_counts=[infin(s,-1)-infin(s,1) for s in SB]
    counts=[0]*len(blocks)
    support=[]
    for lo,hi in intervals:
        row=[var(s,lo)-var(s,hi) for s in SB]
        need(sum(row)==1 and all(i in (0,1) for i in row),"unique real a block")
        part=row.index(1)
        counts[part]+=1
        support.append({"a_open_interval":[scalar_enc(lo),scalar_enc(hi)],
                        "block":part,"real_t_fiber_count":blocks[part][0]})
    need(counts==exact_counts,"complete real block counts")
    receipt=dict(
        scope="moving regular weighted literal-origin DIRK14 scalar hull only",
        status="REAL_SCALAR_SUPPORT" if support else "NO_REAL_SCALAR_SUPPORT",
        coefficient_encoding="ascending powers, hex numerator and positive denominator",
        exact_projection_degree=R.degree(), projection_sha256=dig(poly_enc(R)),
        projection_leader=scalar_enc(R[90]), squarefree_degree=rad.degree(),
        discarded_a_guard=poly_enc(bad), surviving_a_projection=poly_enc(allowed),
        joint_blocks=[dict(a_polynomial=poly_enc(q),t_gcd=[poly_enc(x) for x in g],
                           gcd_degree=j,real_a_count=counts[k])
                      for k,(j,q,g) in enumerate(blocks)],
        real_first_clock_count=len(support),
        real_ordered_a_t_count=sum(r["real_t_fiber_count"] for r in support),
        real_first_clock_isolators=support,
        lambda_read="H(a)/L7(a); distinct lambda coincidences not adjudicated",
        generator_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        inputs=PINS,counters=CNT,caps=CAP)
    out=json.dumps(receipt,sort_keys=True,separators=(",",":"))
    need(len(out)<=8*1024**2,"final receipt byte cap")
    print(out)


if __name__=="__main__":
    main()
