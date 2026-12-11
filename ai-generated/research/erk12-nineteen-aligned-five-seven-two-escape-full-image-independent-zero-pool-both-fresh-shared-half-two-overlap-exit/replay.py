
import flint,itertools,math
C=flint.fmpq_mpoly_ctx.get(['t','a','X']);t,a,X=C.gens();u=1-t
D=lambda x:132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
DD=D(X)
J=(X-t)*(X-2*t)*(X-(2*t-1))*(X-a)
K=(42*X*X*(1-X)**2*DD.derivative('X'))%DD
def cx(p,j):return C.from_dict({(*k[:-1],0):v for k,v in p.to_dict().items()if k[-1]==j})
def det(A):
    n=len(A);ans=C.constant(0)
    for p in itertools.permutations(range(n)):
        q=C.constant((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
        for i,j in enumerate(p):q*=A[i][j]
        ans+=q
    return ans
cols=[(J*X**j)%DD for j in range(5)]
NQ=[]
for j in range(5):
    m=[[cx(K if h==j else cols[h],i)for h in range(5)]for i in range(5)]
    NQ.append(det(m))
ZC=flint.fmpz_mpoly_ctx.get(['t','a','X']);tz,az,Xz=ZC.gens()
def ints(ps):
    den=math.lcm(*(int(c.q)for h in ps for c in h.to_dict().values()))
    ds=[{k:int(c.p)*(den//int(c.q))for k,c in h.to_dict().items()}for h in ps]
    g=math.gcd(*(c for d in ds for c in d.values()))
    return [ZC.from_dict({k:v//g for k,v in d.items()})for d in ds]
Ns=ints(NQ);Nnum=sum((n*Xz**i for i,n in enumerate(Ns)),ZC.constant(0))
assert all(n.degrees()==(12,4,0) and len(n.to_dict())==65 for n in Ns)
def GK(t,a,b):
    S=a+b;P=a*b
    return t*(660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20)*P**2-(4*t*t-2*t*S+P)*((20*t-2)*P-t*S)
A=GK(tz,az,Xz);B=GK(1-tz,1-az,1-Xz)
F0=Nnum.resultant(A,'X');G0=Nnum.resultant(B,'X')
TZ=flint.fmpz_mpoly_ctx.get(['t','a']);tt,aa=TZ.gens()
def prim(f):
    d={k[:2]:int(v)for k,v in f.to_dict().items()};g=math.gcd(*d.values());return TZ.from_dict({k:v//g for k,v in d.items()})
F,G=prim(F0),prim(G0)
BB=lambda x:x*x*(2*tz-x)*(1-x)**2*(x-(2*tz-1))
etaN=tz*BB(az)*D(tz)-az*BB(tz)*D(az);etaD=BB(az)*D(tz)-BB(tz)*D(az)
h=etaN.gcd(etaD);nn,rr=divmod(etaN,h);assert not rr;dd,rr=divmod(etaD,h);assert not rr
E=prim(sum((n*nn**i*dd**(4-i)for i,n in enumerate(Ns)),ZC.constant(0)))
assert [m.degrees() for m in (F,G,E)]==[(44,16),(44,16),(40,24)]
assert nn.degrees()==(7,5,0) and dd.degrees()==(6,5,0) and h.degrees()==(1,1,0)
print('shared-half four-known Cramer degrees(12,4); two marker gates(44,16), silent gate(40,24)')
# transform by centered variables, reflection parity.
SC=flint.fmpz_mpoly_ctx.get(['z','w']);z,w=SC.gens()
def center(h):
    ds=h.to_dict();dt,da=h.degrees()
    return sum((int(c)*2**(dt+da-i-j)*(1+z)**i*(1+w)**j for (i,j),c in ds.items()),SC.constant(0))
Fc,Gc,Ec=map(center,[F,G,E])
# possible sign normalizations: primitive gens sign based on leading coeff
sgn=1 if Fc==SC.from_dict({(i,j):int(c)*(-1)**(i+j)for (i,j),c in Gc.to_dict().items()})else -1
assert Fc==sgn*SC.from_dict({(i,j):int(c)*(-1)**(i+j)for (i,j),c in Gc.to_dict().items()})
even=Fc+sgn*Gc;odd=Fc-sgn*Gc
assert all((i+j)%2==0 for i,j in even.to_dict()) and all((i+j)%2==1 for i,j in odd.to_dict())
assert all((i+j)%2==0 for i,j in Ec.to_dict()) or all((i+j)%2==1 for i,j in Ec.to_dict())
PC=flint.fmpz_mpoly_ctx.get(['s','v']);s,v=PC.gens()
def conv(h):
    d=h.to_dict();par=next(iter(d))[0]+next(iter(d))[1];par%=2
    assert all((i+j)%2==par for i,j in d)
    # h/z^par, z^2=s, zw=v
    es=[(i-j-par)//2 for i,j in d]
    mn=min(es)
    a=PC.from_dict({((i-j-par)//2-mn,j):int(c)for (i,j),c in d.items()})
    g=math.gcd(*(int(c)for c in a.to_dict().values()))
    return PC.from_dict({k:int(c)//g for k,c in a.to_dict().items()})
S0,A0,E0=map(conv,[even,odd,Ec])

assert [m.degrees() for m in (S0,A0,E0)]==[(30,16),(29,16),(32,24)]
R=S0.resultant(A0,'v');Q=S0.resultant(E0,'v')
assert R.degrees()==(824,0) and Q.degrees()==(1040,0)
G=R.gcd(Q)
g1=4*s-1;g2=4356*s**4-6336*s**3+2436*s**2-156*s+1;g3=33*s*s-30*s+5
gg=s**128*g1**8*g2**8*g3**16
q0,rr=divmod(G,gg);assert not rr and q0.degrees()==(0,0) and q0
print('invariant resultants degrees824,1040; exact primitive gcd s^128 g1^8 g2^8 g3^16')
# Return the factor guards to the physical centered half z.
z,w=SC.gens()
# Avoid rational/float division in an integer context: multiply D((1+z)/2) by 32.
Dscaled=132*(1+z)**5-660*(1+z)**4+1200*(1+z)**3-960*(1+z)**2+320*(1+z)-32
assert Dscaled==4*z*(33*z**4-30*z*z+5)
assert D(1+z)*D(z)==(4*z*z-1)*(4356*z**8-6336*z**6+2436*z**4-156*z*z+1)
print('all four gcd factors excluded by nonzero D(t)D(p)D(q)')
print('both-fresh shared physical half with exactly two singleton overlaps excluded')
