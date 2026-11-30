from sparse_int import P as Poly,var,sylvester
from itertools import permutations
from math import isqrt, prod
try:
 from flint import fmpz_mpoly_ctx, nmod_poly
except ImportError:
 fmpz_mpoly_ctx=nmod_poly=None
D=[1,-27,225,-825,1485,-1287,429]
s,t,a,b=map(var,range(4))
Z=Poly(0)
def q(f,x):
 out=[]
 for c in reversed(f[1:]):
  out.append(c+x*(out[-1] if out else Z))
 return out[::-1]
P=q(q([Poly(i) for i in D],a),b)
p0,p1,p2,p3,p4=P
Pt=p0+p1*t+p2*t**2+p3*t**3+p4*t**4
def Pn(x,d):
 return p4*x**4+p3*x**3*d+p2*x*x*d*d+p1*x*d**3+p0*d**4
d=(s-7)*(s-6)*(s-5);q2=12*(s-6)*(s-5)*t;q1=36*(s-5)*t*t;q0=24*t*t*t
def qa(x):
 return d*x**3+q2*x*x+q1*x+q0
E=-s*(s-7)*(s-2)*(s-1)
f0=6*t*t;f1=6*(s-4)*t;f2=(s-4)*(s-5)
R=(p0*d*d-p3*q0*d+p4*q2*q0, p1*d*d-p3*q1*d+p4*(q2*q1-q0*d),
   p2*d*d-p3*q2*d+p4*(q2*q2-q1*d))
def R2(x):
 L1=x*d+q2; L0=x*x*d+q2*x+q1
 R0=p0*d**3-p2*L0*d*d+p3*L1*L0*d+p4*(L0*L0*d-L1*L1*L0)
 R1=p1*d**3-p2*L1*d*d+p3*(L1*L1-L0*d)*d+p4*(2*L1*L0*d-L1**3)
 F0=f0*d-f2*L0
 F1=f1*d-f2*L1
 return (R0,R1,F0,F1)
def divd(a):
 for j in (5,6,7):
  a,r=a.linear_div(0,j)
  assert not r
 return a
def roots_exp(f,roots):
 ex=[]
 for k in roots:
  j=0
  while True:
   q,r=f.linear_div(0,k)
   if r:break
   assert q
   f=q;j+=1
  ex.append(j)
 return ex,f
G=[divd(t*t*E*Z-12*d*d*Pt*Y).monomial_div(1,2-i) for i,(Z,Y) in enumerate(zip(R,(f0,f1,f2)))]
RA=R2(a)
GA=[divd(t*t*E*RA[j]-12*RA[j+2]*d*d*Pt) for j in range(2)]
c=-q2-(a+b)*d
Fn=f0*d*d+f1*c*d+f2*c*c
GE=divd(t*t*E*Pn(c,d)-12*Pt*Fn*d*d)

def check_jacobi():
    from math import factorial
    from sparse_int import det
    m=[factorial(j+1)*prod(k-s for k in range(j+2,8)) for j in range(7)]
    N=[m[j+1]-m[j] for j in range(6)]
    H=[[N[i+j] for j in range(3)] for i in range(3)]
    assert det(H)==-24*s**3*(s-7)**3*(s-6)**2*(s-5)*(s-2)*(s-1)**2
    qbar=[24,36*(s-5),12*(s-6)*(s-5),d]
    assert all(not sum(qbar[j]*N[i+j] for j in range(4)) for i in range(3))
    Q=sum(c*t**j for j,c in enumerate(qbar))
    U=sum(c*(60//(j+2))*t**(j+1) for j,c in enumerate(qbar))
    F=6+6*(s-4)*t+(s-4)*(s-5)*t*t
    assert (s-7)*U+144*F==12*((s-7)*t+3)*Q
    assert ((s-7)*U+12*E).subvar(1,2).linear_div(2,1)[1]==0
    print("Exact symbolic Jacobi determinant, null cubic and primitive amplitude relations checked.")

def constants():
    ck=fmpz_mpoly_ctx.get(('s','t','a','b')) if fmpz_mpoly_ctx is not None else None
    def cert_resultant(f,g):
        h=sylvester(f,g,1)
        if ck is not None:
            assert h.d==ck.from_dict(f.d).resultant(ck.from_dict(g.d),1).to_dict()
        return h
    raw={
      "regular":[cert_resultant(G[0],G[1]),cert_resultant(G[0],G[2]),cert_resultant(G[1],G[2])],
      "one_inside":[cert_resultant(qa(a),f) for f in GA],
      "both_inside":[cert_resultant(qa(a),qa(b)),cert_resultant(qa(a),GE)],
      "one_at_end":[(R[0]*f1-R[1]*f0).subvar(1,2),(R[0]*f2-R[2]*f0).subvar(1,2)],
    }
    RB=R2(b)
    raw["end_and_inside"]=[qa(b).subvar(1,2),(RB[0]*RB[3]-RB[1]*RB[2]).subvar(1,2)]
    out={}
    records={}
    for name,arr in raw.items():
        outs=[]
        rows=[]
        for f in arr:
            assert f and f.deg(1)==0
            ex,h=roots_exp(f,range(8))
            rows.append((f.deg(0),tuple(ex),h.deg(0),len(f.d)))
            outs.append(h)
        records[name]=rows
        out[name]=outs
        print(name,rows,flush=True)
    assert records=={
        'regular':[(44,(4,4,4,0,1,3,3,8),17,6273),(48,(4,4,4,0,1,6,3,8),18,6885),(48,(4,4,4,0,1,6,3,8),18,6885)],
        'one_inside':[(36,(0,0,1,0,0,8,5,5),17,3367),(36,(0,0,1,0,0,7,5,4),19,3060)],
        'both_inside':[(9,(0,0,0,0,0,3,2,1),3,100),(45,(0,0,0,0,0,10,9,3),23,7173)],
        'one_at_end':[(7,(0,0,0,0,0,1,1,1),4,120),(8,(0,0,0,0,0,2,1,1),4,135)],
        'end_and_inside':[(3,(0,0,0,0,0,0,0,0),3,10),(14,(0,0,0,0,0,4,2,1),7,229)],
    }
    return out,records

def trim(f):
    while f and f[-1]==0:f.pop()
    return f
def rem(f,g,p):
    f=f[:]
    i=pow(g[-1],-1,p)
    for k in range(len(f)-len(g),-1,-1):
        q=f[k+len(g)-1]*i%p
        for j,c in enumerate(g):
            f[k+j]=(f[k+j]-q*c)%p
    return trim(f[:len(g)-1])
def gcd(f,g,p):
    while g:f,g=g,rem(f,g,p)
    assert f
    return [(x*pow(f[-1],-1,p))%p for x in f]
def eval_int(f,t):
    v=0
    for c in reversed(f):v=v*t+c
    return v

def finite(out,p):
    assert p>7 and 429%p and all(p%k for k in range(2,isqrt(p)+1))
    roots=[x for x in range(p) if eval_int(D,x)%p==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    products={key:[1]*len(polys) for key,polys in out.items()}
    for aa,bb in permutations(roots,2):
        for key,polys in out.items():
            ls=[f.specialize(aa,bb,p) for f in polys]
            assert all(f[-1]!=0 for f in ls),(p,key,aa,bb)
            prods=products[key]
            for j,f in enumerate(ls):prods[j]=prods[j]*f[-1]%p
            g=ls[0]
            for f in ls[1:]:g=gcd(g,f,p)
            assert g==[1],(p,key,aa,bb,g)
            if nmod_poly is not None:
                g=nmod_poly(ls[0],p)
                for f in ls[1:]:g=g.gcd(nmod_poly(f,p))
                assert g.degree()==0 and not g.is_zero()
    print(p,roots,"30 ordered pairs in 5 templates; reduced leading products",products,flush=True)
    return products

if __name__=="__main__":
    check_jacobi()
    out,records=constants()
    for p in (1237,1361,202751,202987):finite(out,p)
    print("Exact sparse integer Sylvester and finite Euclid replay"
          + (" agrees with FLINT exact resultants and finite gcds." if nmod_poly is not None else "."))
