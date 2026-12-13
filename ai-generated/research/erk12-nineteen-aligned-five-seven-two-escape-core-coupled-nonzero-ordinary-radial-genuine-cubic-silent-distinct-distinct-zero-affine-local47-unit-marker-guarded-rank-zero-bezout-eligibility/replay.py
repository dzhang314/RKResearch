from hashlib import sha256
from pathlib import Path
import resource
import signal
import sys

PINS = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing",
    "43d30e72169ff80a5be6d9e07dc14257f357de6c7b06856ae967be466169b26c"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-finite-algebra",
    "63b550fe244fc708498f3213513aaf24dba2f39b08f831e421d0f61d6931b274"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-binary-cubic-rank-criterion",
    "ac61b2158950e5a13273fad6a9c279809ed7bb61f305022c3da4ca5999740493"
  ]
]
FILES = [
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
    "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
  ],
  [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/replay.py",
    "7c46f064d61ab67748479cb9fc4260e4dc3f5c41b746e0fef0a43716ca848c10"
  ]
]
TRI = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing"
P = 47
TH2 = 41
EXPECTED = ((1642,1),(5,2),(12,3),(4,4),(1,5))
LEDGER = '96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3'
PRODUCT_CAP = 160_000
SPLIT_CAP = 24
OUT = sys.stdout
SIZE = 0

def say(*parts):
    global SIZE
    line=' '.join(map(str,parts))+'\n'
    SIZE+=len(line.encode('utf-8'))
    if SIZE>64*1024:
        raise SystemExit('OPEN eligibility receipt byte cap')
    print(line,end='',file=OUT,flush=True)

def stop(why):
    say('OPEN no completed Bezout eligibility ledger:',why)
    raise SystemExit(2)

def need(ok,why):
    if not ok:
        stop(why)

def deadline(_s,_f):
    stop('time cap')

def hard(kind,value):
    _,old=resource.getrlimit(kind)
    cap=value if old==resource.RLIM_INFINITY else min(old,value)
    resource.setrlimit(kind,(cap,cap))

if not __debug__:
    raise SystemExit('assertions must be enabled')
assert len(sys.argv)<=2
hard(resource.RLIMIT_AS,3*1024**3)
hard(resource.RLIMIT_FSIZE,128*1024)
signal.signal(signal.SIGALRM,deadline)
signal.setitimer(signal.ITIMER_REAL,40)
base=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent

def checked(path,h):
    d=path.read_bytes()
    assert sha256(d).hexdigest()==h,path
    return d

for n,h in PINS:
    d=base/n
    for line in checked(d/'SHA256SUMS',h).decode().splitlines():
        hx,f=line.split('  ',1)
        checked(d/f,hx)
data={n:checked(base/n,h) for n,h in FILES}
observed=data[TRI+'/receipt.txt'].decode().splitlines()
assert observed[-1]=='READY guarded triangular preprocessing only '+LEDGER
records=[s for s in observed if s.startswith(('BASE ','TRIPLES ','TRI '))]
assert len(records)==7
assert sha256((''.join(s+'\n' for s in records)).encode('ascii')).hexdigest()==LEDGER

from flint import fmpz_mod_poly_ctx
U=fmpz_mod_poly_ctx(P)
zero,one=U(0),U(1)

def unhex(token,n):
    d=bytes.fromhex(token)
    assert len(d)==n and all(a<P for a in d)
    return d

def ubytes(f):
    return bytes(int(a)%P for a in f.coeffs())

def unpack(d,n):
    assert n>0 and len(d)%n==0
    return [U(list(d[i:i+n])) for i in range(0,len(d),n)]

tag,d0,pq=records[0].split()
assert tag=='BASE' and int(d0)==1921
pb=U(list(unhex(pq,1922)))
assert pb.is_monic() and pb.degree()==1921 and pb.gcd(pb.derivative()).is_one()
tag,hx=records[1].split()
assert tag=='TRIPLES'
td=unhex(hx,324)
blocks=[]
covered=one
for line,(n,m) in zip(records[2:],EXPECTED):
    tag,dt,dr,qx,jx=line.split()
    assert tag=='TRI' and (int(dt),int(dr))==(n,m)
    q=U(list(unhex(qx,n+1)))
    assert q.degree()==n and q.is_monic() and q.gcd(q.derivative()).is_one()
    assert (pb%q).is_zero() and q.gcd(covered).is_one()
    covered=covered*q
    J=unpack(unhex(jx,n*m),n)+[one]
    assert len(J)==m+1 and all(a.degree()<n for a in J)
    blocks.append((q,J))
assert covered.degree()==1664 and sum((len(j)-1)*q.degree() for q,j in blocks)==1709
assert sum((len(j)-1)*q.degree() for q,j in blocks if len(j)>2)==67
trips=[[unpack(td[i*108+j*36:i*108+(j+1)*36],12) for j in range(3)] for i in range(3)]
say('PAID original READY ledger and five triangular blocks',LEDGER)

raw=data[TRI+'/replay.py'].decode()
lo='\nproducts=0\n'
hi='\ndef one_block(h):'
assert raw.count(lo)==raw.count(hi)==1
tail=raw.split(lo,1)[1]
assert hi in tail
env={'P':P,'U':U,'zero':zero,'one':one,'PRODUCT_CAP':PRODUCT_CAP,'need':need,'stop':stop}
exec(compile(lo+tail.split(hi,1)[0],str(base/TRI/'replay.py')+' [monic algebra helpers only]','exec'),env)
Cut=env['Cut']
cmul,in_block,trim=(env[k] for k in ('cmul','in_block','trim'))
rdiv,rgcd,rmul,rpow=(env[k] for k in ('rdiv','rgcd','rmul','rpow'))

def uq(f,g):
    h,r=divmod(f,g)
    assert r.is_zero() and h*g==f
    return h

def plus(a,b):
    return trim([(a[i] if i<len(a) else zero)+(b[i] if i<len(b) else zero)
                 for i in range(max(len(a),len(b)))])

def scale(a,n):
    n%=P
    return trim([n*v for v in a]) if n else []

def minus(a,b):
    return plus(a,scale(b,-1))

def reduce_to(a,J,q):
    return rdiv(in_block(a,q),J,q)[1]

def multiply(a,b,J,q):
    return rdiv(rmul(a,b,q),J,q)[1]

def fm(a,b):
    return ((a[0]*b[0]+TH2*a[1]*b[1])%P,(a[0]*b[1]+a[1]*b[0])%P)

def fs(a,b):
    return ((a[0]-b[0])%P,(a[1]-b[1])%P)

def fi(a):
    n=(a[0]*a[0]-TH2*a[1]*a[1])%P
    assert n
    v=pow(n,-1,P)
    b=(a[0]*v%P,-a[1]*v%P)
    assert fm(a,b)==(1,0)
    return b

assert pow(TH2,(P-1)//2,P)==P-1
inv2,inv4=pow(2,-1,P),pow(4,-1,P)
z=[(inv2,0),(-4%P,inv4),(-4%P,-inv4%P),(5,inv4),(5,-inv4%P)]
assert len(set(z))==5
for x in z:
    y=(0,0)
    for c in (132,-330,300,-120,20,-1):
        a,b=fm(x,y)
        y=((a+c)%P,b)
    assert y==(0,0)
perm=(0,2,1,4,3)
assert [(a,-b%P) for a,b in z]==[z[i] for i in perm]
d1=20*pow(132,-1,P)%P

def calc(q,J):
    def mul(a,b):
        return multiply(a,b,J,q)
    t=[[reduce_to(a,J,q) for a in row] for row in trips]
    D=mul(mul(t[0][0],t[1][0]),t[2][0])
    cols=[[],[]]
    for i in range(3):
        scale2=mul(t[(i+1)%3][0],t[(i+2)%3][0])
        for j in range(2):
            cols[j].append(mul(t[i][j+1],scale2))
    cols[0]+= [D,[]]
    cols[1]+= [[],D]
    for col in cols:
        col[0]=plus(col[0],scale(col[4],d1))
    ep_zero=([],[])
    ep_one=([one],[])

    def eplus(a,b):
        return (plus(a[0],b[0]),plus(a[1],b[1]))
    def eneg(a):
        return (scale(a[0],-1),scale(a[1],-1))
    def ebar(a):
        return (a[0],scale(a[1],-1))
    def emul(a,b):
        return (plus(mul(a[0],b[0]),scale(mul(a[1],b[1]),TH2)),
                plus(mul(a[0],b[1]),mul(a[1],b[0])))
    def escale(a,b):
        return (plus(scale(a[0],b[0]),scale(a[1],TH2*b[1])),
                plus(scale(a[0],b[1]),scale(a[1],b[0])))
    def ev(c,x):
        a=ep_zero
        for u in reversed(c):
            a=eplus(escale(a,x),(u,[]))
        return a
    L=[[ev(cols[1],x),ev(cols[0],x)] for x in z]
    for i,k in enumerate(perm):
        assert [ebar(a) for a in L[i]]==L[k]

    def pm(a,b):
        out=[ep_zero]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                out[i+j]=eplus(out[i+j],emul(u,v))
        return out

    def cubic(k):
        I=(0,1,2,k)
        out=[ep_zero]*4
        for i in I:
            a=[ep_one]
            den=(1,0)
            for j in I:
                if j!=i:
                    a=pm(a,L[j])
                    den=fm(den,fs(z[i],z[j]))
            s=fi(den)
            out=[eplus(x,escale(y,s)) for x,y in zip(out,a)]
        return out

    c4,c5=cubic(3),cubic(4)
    assert [ebar(a) for a in c4]==c5
    cp=[scale(a,2) for a,b in c4]
    cm=[scale(b,2) for a,b in c4]
    delta=[ep_one]
    for a in L:
        delta=pm(delta,a)
    pairnorm=pm(L[0],pm(pm(L[1],L[2]),pm(L[3],L[4])))
    assert len(delta)==6 and delta==pairnorm and all(not b for a,b in delta)
    d=[a for a,b in delta]

    B=[[[] for _ in range(3)] for _ in range(3)]
    for i in range(1,4):
        for j in range(i):
            co=minus(mul(cp[i],cm[j]),mul(cm[i],cp[j]))
            for k in range(i-j):
                B[i-1-k][j+k]=plus(B[i-1-k][j+k],co)
    assert all(B[i][j]==B[j][i] for i in range(3) for j in range(3))
    a,b,c=B
    minor0=minus(mul(b[1],c[2]),mul(b[2],c[1]))
    minor1=minus(mul(b[0],c[2]),mul(b[2],c[0]))
    minor2=minus(mul(b[0],c[1]),mul(b[1],c[0]))
    Z=plus(minus(mul(a[0],minor0),mul(a[1],minor1)),mul(a[2],minor2))

    col=ep_one
    for i,j in ((0,1),(0,2),(1,2),(3,4)):
        b=eplus(emul(L[i][1],L[j][0]),eneg(emul(L[i][0],L[j][1])))
        col=emul(col,b)
    assert not col[1]
    return cp+cm+d,D,Z,col[0]

def encode(a,q,J):
    n=q.degree()
    m=len(J)-1
    assert len(a)<=m and all(v.degree()<n for v in a)
    return (b''.join(ubytes(v).ljust(n,b'\x00') for v in a)).ljust(n*m,b'\x00')

def coeff_payload(a,q,J):
    assert len(a)==14
    return b''.join(encode(reduce_to(z,J,q),q,J) for z in a)

def divide(a,b,q):
    z,rem=rdiv(a,b,q)
    need(not rem and bool(z) and z[-1]==one and rmul(z,b,q)==a,
         'nonmonic/incomplete triangular division')
    return z

def vanish(J,a,n,q):
    if len(J)==1:
        return J
    G=rgcd(J,rpow(a,n,J,q),q)
    assert G and G[-1]==one
    return G

def separate(J,G,q):
    h=divide(J,G,q)
    need(rgcd(h,G,q)==[one],'separation lost inherited multiplicity')
    return h

def roots(J,q):
    if len(J)==1:
        return 0
    der=trim([i*J[i] for i in range(1,len(J))])
    assert der
    return len(J)-len(rgcd(J,der,q))

classes=('DET-UNIT','QUINTIC-ZERO','GEOMETRIC','OPEN-POLES')
stat={s:[0,0] for s in classes}
kept=[]
cuts=0
terminal=0
root_ledger=sha256()
for q0,J0 in blocks:
    coeff,dstar,det,xi=calc(q0,J0)
    packed=coeff_payload(coeff,q0,J0)
    assert len(packed)==14*q0.degree()*(len(J0)-1)
    cert='BOUND-COEFFS '+str(q0.degree())+' '+str(len(J0)-1)+' '+sha256(packed).hexdigest()
    root_ledger.update((cert+'\n').encode('ascii'))
    say(cert)
    dR=len(J0)-1
    todo=[q0]
    covered=one
    while todo:
        q=todo.pop()
        J=in_block(J0,q)
        assert len(J)==dR+1 and J[-1]==one
        try:
            need(rgcd(J,in_block(dstar,q),q)==[one],'TRI lost its unit pivot guard')
            JS=vanish(J,in_block(det,q),dR,q)
            Jgood=separate(J,JS,q)
            Jdead=JS
            for d in coeff[8:]:
                Jdead=vanish(Jdead,in_block(d,q),dR,q)
                if len(Jdead)==1:
                    break
            JR=separate(JS,Jdead,q)
            JO=vanish(JR,in_block(xi,q),dR,q)
            JP=separate(JR,JO,q)
            gs=(Jgood,Jdead,JP,JO)
            product=[one]
            for G in gs:
                product=rmul(product,G,q)
            need(product==J,'classes fail to recombine monic parent')
            rr=[roots(G,q) for G in gs]
            need(sum(rr)==roots(J,q),'geometric partition does not recombine')
        except Cut as ex:
            h=ex.factor
            g=uq(q,h)
            need(h.is_monic() and g.is_monic() and 0<h.degree()<q.degree()
                 and 0<g.degree()<q.degree() and h.gcd(g).is_one()
                 and h*g==q,'unexpected coefficient zero-divisor split')
            cuts+=1
            need(cuts<=SPLIT_CAP,'coefficient split cap')
            todo.extend([g,h])
            continue
        need(covered.gcd(q).is_one(),'terminal base overlap')
        covered=covered*q
        terminal+=1
        for label,G,rn in zip(classes,gs,rr):
            mass=(len(G)-1)*q.degree()
            stat[label][0]+=mass
            stat[label][1]+=rn*q.degree()
            if mass and label in ('GEOMETRIC','OPEN-POLES'):
                gg=b''.join(ubytes(a).ljust(q.degree(),b'\x00') for a in G[:-1])
                assert len(gg)==mass
                v=coeff_payload(coeff,q,G).hex() if label=='OPEN-POLES' else '-'
                kept.append((label,q.degree(),len(G)-1,ubytes(q).hex(),gg.hex(),v))
    need(covered==q0,'partial scale decomposition')

need(sum(m for m,n in stat.values())==1709 and terminal==cuts+5,
     'global inherited mass/terminal count')
summary='eligibility classes (unreduced dimension, geometric count) '+str([(c,tuple(stat[c])) for c in classes])
root_ledger.update((summary+'\n').encode('ascii'))
say(summary)
say('bounded coefficient operations',env['products'],'strict scale splits',cuts)
for line in sorted(kept):
    s=' '.join(map(str,line))
    root_ledger.update((s+'\n').encode('ascii'))
    say(s)
say('READY Bezout eligibility only, no rank membership',root_ledger.hexdigest())
signal.setitimer(signal.ITIMER_REAL,0)
