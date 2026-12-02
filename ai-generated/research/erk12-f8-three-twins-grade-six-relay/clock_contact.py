"""Clock-only candidate for a genuine delayed third twin, before any tableau solve."""
import sympy as S

X,B=S.symbols("X b")
Q=S.Rational
K=lambda x:x*(x-1)
J=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
A=(24-45*B+20*B**2)/(30*(1-B)**2)
O=(2*A/B)**3*(3*(2*A/B)**2-15*(2*A/B)+20)/16
def basis(b):
 a,o=S.cancel(A.subs(B,b)),S.cancel(O.subs(B,b))
 P=[K(X)*(X-a)*(X-b),K(X)*X*(X-a)*(X-b),K(X)*(K(a)*(X-a)-o*K(b)*(X-b))]
 C=[]
 for H in P:
  I=S.integrate(H,X);T=I-I.subs(X,0)
  C.append(S.cancel((T-X*J(X)*T.subs(X,1))/K(X)))
 return a,o,P,C

from pathlib import Path
from hashlib import sha256
import json,os
from flint import arb, arb_mat, fmpq, ctx
ctx.prec=240

def AB(x):
    x=Q(x)
    return arb(fmpq(int(x.p),int(x.q)))

def eval_poly(p,t):
    ans=arb(0)
    for h in S.Poly(p,X).all_coeffs():
        ans=ans*t+AB(h)
    return ans

def endpoints():
    repo=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
    src=repo/"erk11-fourteen-joint-positive-shifts"/"opening.json"
    assert sha256(src.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    d=json.loads(src.read_text())
    th=Q(8,3)
    def ev(t):
        return sum(Q(v)*th**i for i,v in enumerate(t[0]))/sum(Q(v)*th**i for i,v in enumerate(t[1]))
    assert all(ev(x)for x in d["pivots"])
    F=[[ev(x)/th for x in x]for x in d["A"]]
    DF=[[ev(x)*th**j for x in row]for j,row in enumerate(d["Pi"])]
    assert DF[0]==[1]+[0]*7 and list(map(sum,zip(*DF)))==[0]*7+[1]
    assert [sum(v/Q(j+1)for j,v in enumerate(a))for a in zip(*DF)]==F[-1]+[0]
    print('guarded physical theta=8/3 and all literal forward endpoint identities')

def cert():
    b=Q(3,4)
    a,o,H,p=basis(b)
    assert a==Q(4,5)
    q0,q1,q2=p
    zA=q1-a*q0; zB=q1-b*q0
    N=S.Poly(q2*zA*zB-q0**2*(K(a)*zA-o*K(b)*zB),X)
    assert N.degree()==12 and N.gcd(N.diff()).degree()==0
    l,r=Q('0.08493957382966149'),Q('0.08493957382966156')
    assert N.eval(l)*N.eval(r)<0
    re=AB((l+r)/2)+arb(0,AB((r-l)/2))
    assert 0 not in eval_poly(N.diff().as_expr(),re)
    G=eval_poly(q0,re)
    assert 0 not in G
    z=eval_poly(q1,re)/G
    assert AB('0.05500203122171') < z < AB('0.05500203122176')
    assert 0 not in z and 0 not in z-1 and 0 not in z-re
    assert 0 not in z-AB(a) and 0 not in z-AB(b)
    zr=[eval_poly(h,z)for h in H]
    rr=[eval_poly(h,re)for h in H]
    cc=[zr[1]*rr[2]-zr[2]*rr[1],zr[2]*rr[0]-zr[0]*rr[2],zr[0]*rr[1]-zr[1]*rr[0]]
    assert 0 not in cc[2]
    def E(w):return sum((x*eval_poly(q,w)for x,q in zip(cc,p)),arb(0))
    lo,hi=AB('0.25081376062'),AB('0.25081376067')
    assert (E(lo)>0 and E(hi)<0)or(E(lo)<0 and E(hi)>0)
    we=AB("0.250813760645")+arb(0,AB("0.000000000025"))
    assert 0 not in sum((x*eval_poly(S.diff(q,X),we)for x,q in zip(cc,p)),arb(0))
    assert z<re<lo<hi<1
    print('simple algebraic degree-12 projection: guarded real r,z and independent true source evaluations')
    print('interval sign and derivative certify distinct interior w satisfying the last source contact')
    def moment(j):
        return AB(Q(2,(j+2)*(j+3)*(j+4)))
    M=arb_mat([[moment(i+j+2)-(re+we)*moment(i+j+1)+re*we*moment(i+j)
                  for j in range(4)] for i in range(4)])
    determinant=M.det()
    assert 0 not in determinant
    print('exact continuous signed Gram guard on the complementary six real scalar columns')


if __name__=="__main__":
    endpoints()
    cert()
