"""Uniform reduction of the full diagonal scalar algebra, no splitting field or irreducibility."""
from flint import nmod_poly as F
from os import environ
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import sys,json,runpy
sys.dont_write_bytecode=True
R=Path(environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
E=R/'sdirk-eight-depth-nine-no-vertical-ends'
H=R/'sdirk-eight-nine-chain-single-vertical-unique-parameters'
inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in (E/'pencil.py',E/'controls.json',H/'minors.json')}
assert inputs['pencil.py']=='55f68b3cececd462a680ab6800828cdb8a428539418758d9fc47085654b3cea7'
assert inputs['minors.json']=='338f4802109382a26fba7493131be6edabbea21311dd87d96c43a56e018143cc'
assert inputs['controls.json']=='3d451c1ea3e0c156b0bd76afa383e65923b0d1c2ac1aec658c42ebb747f8f037'
m=runpy.run_path(str(E/'pencil.py'))
class Q:
    p=0;f=None; record={}
    def __init__(self,v):
        if isinstance(v,Q):self.v=v.v
        else:self.v=(v if isinstance(v,F) else F([int(v)],Q.p))%Q.f
    def __add__(self,z):return Q(self.v+Q(z).v)
    __radd__=__add__
    def __sub__(self,z):return Q(self.v-Q(z).v)
    def __rsub__(self,z):return Q(Q(z).v-self.v)
    def __mul__(self,z):return Q(self.v*Q(z).v)
    __rmul__=__mul__
    def __neg__(self):return Q(-self.v)
    def __pow__(self,n):return Q(self.v.pow_mod(n,Q.f))
    def __eq__(self,z):return self.v==Q(z).v
    def __bool__(self):return bool(self.v)
    def inv(self,key):
        f,a,b=self.v.xgcd(Q.f)
        if not f.is_one():raise ArithmeticError((key,int(f.degree())))
        val=Q(a);assert self*val==1
        Q.record[key]=(self.v,val.v);return val
def flist(p):return [int(c) for c in p]
def det(A):
    n=len(A);tab=[Q(0) for i in range(2**n)]; tab[0]=Q(1)
    for mask in range(1,2**n):
        j=mask.bit_count()-1
        tab[mask]=sum(((-1)**((mask>>(i+1)).bit_count())*tab[mask^(1<<i)]*A[j][i] for i in range(n) if mask>>i&1),Q(0))
    return tab[-1]
def solve(A,b,label):
    n=len(A);D=det(A);di=D.inv(label+' determinant');r=[]
    for j in range(n):
        B=[a[:j]+[v]+a[j+1:] for a,v in zip(A,b)];r.append(det(B)*di)
    assert all(sum(x*z for x,z in zip(row,r))==v for row,v in zip(A,b))
    return r
def phase(u,prime):
    X=F([0,1],prime);h=json.loads((H/'minors.json').read_text())[u-1]
    d=next(d for d in json.loads((E/'controls.json').read_text())if d['kind']=='single' and d['u']==u)
    Q.p=prime;Q.f=F([int(x)%prime for x in d['field']],prime);Q.record={}
    assert Q.f.degree()==len(d['field'])-1
    G=Q(X); zeros=[Q(0)]*3
    C=[[Q(F([x%prime for x in f],prime))for f in h0]for h0 in h['sextics']]
    M=[zeros[:j]+c+zeros[j:] for c in C for j in range(4)];n=9
    I=h['minors'][0]['rows']
    T=[[M[i][k] for k in range(1,10)] for i in I]
    Xs=solve(T,[-M[i][0]for i in I],'nine original coefficient rows')
    v=Xs[0];assert all(x==v**i for i,x in enumerate([1]+Xs))
    assert all(sum(a*v**i for i,a in enumerate(row))==0 for row in C)
    for name,p in [('g',G),('v',v),('v-1',v-1),('v-2',v-2)]:p.inv(name)
    A0,_=m['build'](G,u,v,Q(0));A1,_=m['build'](G,u,v,Q(1))
    a=-A0[0]*(A1[0]-A0[0]).inv('strict original slope')
    gates,(B,K,T)=m['build'](G,u,v,a); assert all(z==0 for z in gates)
    z=(B[0][0]*B[1][1]-B[0][1]*B[1][0]).inv('mass determinant')
    wi=T[0][0].inv('first strictly transferred head pair');rho=T[1][0]*wi;sigma=T[0][1]*wi
    c4=1-(K[0][1]-sigma*K[0][0])*(B[0][1]-sigma*B[0][0]).inv('first middle clock divisor')
    c5=1-(K[1][0]-rho*K[0][0])*(B[1][0]-rho*B[0][0]).inv('second middle clock divisor')
    t=G*v;beta=1+2*v-v*v;s=3*v-2;k=4*v-beta*(2-v)
    ss=2*t*s*k.inv('second strict tap divisor')
    for name,val in [('opening source s',s),('normalized second strict tap',ss)]:val.inv(name)
    half=Q(pow(2,-1,prime));off=G*G*half
    h=[Q(0),t,2*t];nh=[Q(0),Q(0),t*ss];ns=[[],[t],[2*t-ss,ss]]
    def advance(c,isfour):
        ds=[off+G*z-half*z*z+y for z,y in zip(h,nh)];z=c-G
        rows=[[Q(1)]*len(h),[2*x*x-y-z*x for x,y in zip(h,nh)],[z*x-beta*y for x,y in zip(h,ds)]]
        rhs=[z,Q(0),-z*(off+G*z-half*z*z)]
        if isfour:
            V3=2*s*(h[-1]-t)*h[-1]-2*k*nh[-1];V3.inv('third-row normalized head')
            dx=c-a;rows.append([2*k*dx*x+(rho*V3 if i==3 else 0)for i,x in enumerate(h)]);rhs.append(2*s*dx*(z-t)*z)
        row=solve(rows,rhs,'strict row '+str(len(h)));row[-1].inv('physical subdiagonal '+str(len(h)))
        ns.append(row);nh.append(sum(x*y for x,y in zip(row,h)));h.append(z)
    advance(a,False);advance(c4,True)
    c=[G+x for x in h];ones=[Q(1)]*5
    def N(x):return [sum((a*b for a,b in zip(row,x)),Q(0))for row in ns]
    def A(x):return [n+G*b for n,b in zip(N(x),x)]
    def diag(x):return [a*b for a,b in zip(c,x)]
    def commut(x):return [a-b-d for a,b,d in zip(diag(A(x)),A(diag(x)),A(A(x)))]
    rows=list(map(list,zip(*(commut(z)for z in (ones,c,diag(c),N(N(ones)))))))
    def res(z):return sum(x*y for x,y in zip(rows[-1],solve(rows[:4],z[:4],'prefix fourth rank')))-z[-1]
    d=[a-half*z*z for a,z in zip(A(c),c)];square=res([a*a for a in d]);square.inv('ordinary/signed square obstruction')
    assert res([1-20*x+90*x**2-140*x**3+70*x**4 for x in c])==res(N(N(d)))==res(diag(N(d)))==0
    clocks=[2*G if u==1 else G,1-c5,1-c4,1-a,1-G*(1+2*v),1-G*(1+v),1-G]
    pol=[Q(1)]
    for z in clocks:pol=[b-z*d for b,d in zip([Q(0)]+pol,pol+[Q(0)])]
    nod=sum(x*pow(j+1,-1,prime)for j,x in enumerate(pol));nod.inv('silent weighted endpoint nodal obstruction')
    return dict(phase=u,p=prime,degree=int(Q.f.degree()),rows=I,
        values={k:flist(z.v)for k,z in [('v',v),('a',a),('c4',c4),('c5',c5),('square',square),('nodal',nod)]},
        units={k:dict(p=flist(t),inv=flist(ti))for k,(t,ti) in Q.record.items()})
if __name__=='__main__':
    p=int(sys.argv[1])if len(sys.argv)>1 else 1009
    for u in [1,2]:
        r=phase(u,p);print(u,p,r['degree'],len(r['units']),sha256(json.dumps(r,sort_keys=True).encode()).hexdigest())
