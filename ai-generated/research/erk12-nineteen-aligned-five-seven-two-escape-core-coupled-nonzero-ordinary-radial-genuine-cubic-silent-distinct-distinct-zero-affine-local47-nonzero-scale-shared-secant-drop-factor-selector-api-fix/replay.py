from collections import Counter
from hashlib import sha256
from pathlib import Path
import signal
import sys

def stop(sig,frame):
    raise SystemExit("static 10 s factor-support cap")
signal.signal(signal.SIGALRM,stop)
signal.setitimer(signal.ITIMER_REAL,10)
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
assert len(sys.argv)<=2
src=base/"erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-shared-secant-drop-small-locus"
m=(src/"SHA256SUMS").read_bytes()
assert sha256(m).hexdigest()=="9d3e0d8d402e229904b04a1e4e619a6fbbfdefe7364a33926241979435703513"
for line in m.decode().splitlines():
    h,name=line.split("  ",1)
    assert sha256((src/name).read_bytes()).hexdigest()==h,name

p=47
C=fmpz_mod_mpoly_ctx.get(('t','r'),p,'lex')
t,r=C.gens()
D5=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
A,B=D5(2*t),D5(t)
h2=-2*(4752*t**5-5280*t**4+1800*t**3-240*t**2+1)
h3=-528*t**5
H0=2+(3-40*t)*r+h2*r**2+h3*r**3
f=r*r*(2-r)
Knum=h3*f+H0
pd=(r-1)*(4*H0-3*A*f)-8*(A-2*B)*f
pl=(4*r-2)*Knum+(4*h2+12*h3+3*A)*f-3*r*(2-r)
assert pd.degrees()[1]==4 and pl.degrees()[1]==3
assert pd.degrees()[0]<=5 and pl.degrees()[0]<=5
G=pd.resultant(pl,1)
assert G!=C.constant(0) and G.degrees()[1]==0 and G.degrees()[0]<=35
P0=fmpz_mod_poly_ctx(p)
def residue_list(d,n):
    return [int(d.get((i,0),0))%p for i in range(n+1)]
G0=P0(residue_list(G.to_dict(),G.degrees()[0]))
scale,fact=G0.factor()
fact=sorted(fact,key=lambda z:(z[0].degree(),tuple(int(x) for x in z[0].coeffs())))
g=P0(int(scale))
for ft,e in fact:
    assert ft.degree()>=1 and ft.leading_coefficient()==1
    g*=ft**e
assert g==G0
print("projection degree",G0.degree(),"factors",[(tuple(int(x) for x in ft.coeffs()),e) for ft,e in fact])

def collect(P):
    cols={}
    for (i,j),value in P.to_dict().items():
        cols.setdefault(int(j),{})[int(i)]=int(value)%p
    return cols
PD,PL,KN,AA=map(collect,(pd,pl,Knum,A))
def specialize(cols,u,ring,wrap):
    out=[]
    for j in range(max(cols,default=-1)+1):
        D=cols.get(j,{})
        c=wrap(0)
        for i in range(max(D,default=-1),-1,-1):
            c=wrap(c*u+D.get(i,0)) if isinstance(u,int) else c*u+wrap(D.get(i,0))
        out.append(c)
    return ring(out)

counts=Counter()
for ft,e in fact:
    n=ft.degree()
    if n==1:
        u=(-int(ft[0]))%p; R=P0; wrap=lambda x:x%p
        if u==0:
            counts["removed t=0"]+=1
            continue
    else:
        K=fq_default_ctx(modulus=ft,var='b',fq_type='FQ_NMOD')
        R=fq_default_poly_ctx(K); u=K.gen(); wrap=K
    x=R.gen()
    if specialize(AA,u,R,wrap)==R(0):
        counts["removed A=0"]+=1
        continue
    pdp=specialize(PD,u,R,wrap); plp=specialize(PL,u,R,wrap)
    assert pdp!=R(0) and pdp[0]==wrap(-8)
    g=pdp.gcd(plp)
    raw=g.degree()
    for forbidden in (x,x-2,x-1,specialize(KN,u,R,wrap)):
        if forbidden==R(0):
            g=R(1)
            break
        while g.degree()>0:
            d=g.gcd(forbidden)
            if d.degree()<=0:break
            g=g//d
    left=g.degree()
    counts[(n,left>0)]+=1
    print("t factor",tuple(int(x) for x in ft.coeffs()),"old r gcd degree",raw,"remaining after named guards",left)
print("support classes",sorted([(str(k),v) for k,v in counts.items()]))
