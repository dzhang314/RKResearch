"""Build three original integer Bezout combinations; verify before serializing any coefficient."""
from math import comb,factorial,gcd
from functools import reduce
from hashlib import sha256
import json
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z,fmpq_poly as Q

C=MC.get(('g','x'));g,x=C.gens()
def spin(f):
    return [-g*f[0]]+[f[i-1]-g*f[i] for i in range(1,len(f))]+[f[-1]]
def mass(f):return sum((40320//factorial(j+1))*a for j,a in enumerate(f))
H=[2*g*g*x*x*(x-1),-2*g*x*(2*x-1)*(x-2),2*(x-1)**2*(x-2)]
def tall():
    f=H;out=[]
    for _ in range(5):f=spin(f);out.append(mass(f))
    return out
a,b,c,d,e=tall()
s=a*d*d-2*b*c*d+c**3
r=-c*d*d+2*g*c*c*d+2*g*g*c**3-3*g*g*b*c*d-4*g*b*d*d
assert [u.content() for u in [e,s,r]]==[2,28672,28672]
L=e//2;S=s//28672;R=r//28672

def coeff(p):
    ds=p.to_dict()
    return [Z([ds.get((i,j),0) for i in range(int(p.degrees()[0])+1)]) for j in range(int(p.degrees()[1])+1)]
def lift(v):
    return C.from_dict({(i,j):int(a) for j,q in enumerate(v) for i,a in enumerate(q) if a})
def spec(c,k):return Z([p(k) for p in c])
def xrow(A,B):
    k,u,v=Q(A).xgcd(Q(B));assert k==1
    return u,v
def reconstruct(vals):
    # Forward differences for p(1),p(2),... on consecutive integers.
    curr=vals[:];out=Q([]);base=Q([1])
    for i in range(len(vals)):
        out+=base*curr[0]
        curr=[b-a for a,b in zip(curr,curr[1:])]
        if not any(curr):break
        base*=Q([-1-i,1]);base/=i+1
    assert out.denom()==1
    return out.numer()
def normalize(lst):
    c=abs(reduce(gcd,(int(p.content()) for p in lst),0));assert c>0
    return [p//c for p in lst],c
def one(P):
    l=coeff(L);s=coeff(P); rr=L.resultant(P,1)
    assert int(rr.degrees()[1])==0
    native=coeff(rr)[0]
    # The recovery need not assume a sharp g degree: the resulting
    # two-variable equality is subsequently rechecked coefficient by coefficient.
    rows=[]
    for point in range(1,118):
        a,b=spec(l,point),spec(s,point)
        assert a.degree()==3 and b.degree()==9 and native(point)==a.resultant(b)!=0
        u,v=xrow(a,b);u*=native(point);v*=native(point)
        assert u.denom()==v.denom()==1
        rows.append([int(u[i]) for i in range(9)]+[int(v[i]) for i in range(3)])
    parts=[reconstruct(list(column)) for column in zip(*rows)]+[native]
    parts,common=normalize(parts)
    u,v,result=parts[:9],parts[9:12],parts[12]
    assert lift(u)*L+lift(v)*P==lift([result])
    assert result*common==native
    return {'u':u,'v':v,'result':result,'raw':native,'common':common}
def digest(ts):
    return sha256(json.dumps(ts,separators=(',',':')).encode()).hexdigest()
def tree(v):
    if isinstance(v,(Z,Q)):return list(map(int,v))
    if isinstance(v,dict):return {k:tree(x) for k,x in v.items()}
    if isinstance(v,list):return list(map(tree,v))
    return int(v)

def work():
    su,ru=one(S),one(R);left,right=su['result'],ru['result']
    G=Z([0]*12+[1]);sa,ra=left//G,right//G
    assert sa*G==left and ra*G==right
    assert sa.degree()==63 and ra.degree()==72 and sa.gcd(ra).degree()==0
    a,b=xrow(sa,ra);m=int((a.denom()*b.denom())//gcd(int(a.denom()),int(b.denom())))
    assert m>0 and (a*m).denom()==(b*m).denom()==1
    a,b=(a*m).numer(),(b*m).numer()
    assert a*left+b*right==m*G
    bank={'L':coeff(L),'S':coeff(S),'R':coeff(R),'s':su,'r':ru,'Sa':a,'Ra':b,'M':m,'GT':m*G}
    print('original primitive bidegrees',*[tuple(a.degrees()) for a in (L,S,R)])
    print('full original variable-x resultants in g',su['raw'].degree(),ru['raw'].degree(),'; primitive gcd g^12')
    for n,dct in [('S',su),('R',ru)]:print(n,'integer combination; length of x coefficient lists',len(dct['u']),len(dct['v']),'; max g degree',max(p.degree() for p in dct['u']+dct['v']),'; full resultant degree',dct['result'].degree())
    print('last exact integer combination multiplier degrees',a.degree(),b.degree(),'; positive constant bit length',m.bit_length())
    print('complete original cofactor archive SHA256:',digest(tree(bank)))
    return bank
if __name__=='__main__':work()
