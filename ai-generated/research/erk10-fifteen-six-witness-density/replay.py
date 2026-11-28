#!/usr/bin/env python3
"""Six fixed ERK10 witnesses: exact Galois/square-class and embedding counts."""
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from math import gcd
import json,runpy,sys,sympy as S
here=Path(sys.argv[1])
with redirect_stdout(StringIO()):
    old=runpy.run_path(str(here/"erk10-fifteen-prime-density"/"verify-third-witness.py"))
x=old["x"]
def P(r):
    return S.Poly(sum(F(a)*x**j for j,a in enumerate(r)),x,domain=S.QQ)
def fromlit(path):
    r=json.loads(path.read_text())["relations"]
    C=P(r["R"])
    U=P(r["g"][1])**2-4*P(r["g"][0])
    Hp=[P(z[0]) for z in r["a"]]
    assert all(not P(z[1]) for z in r["a"])
    Hd=(Hp[1]**2-4*Hp[0])%C
    return C, U%C, Hd
def red(z,p):
    a=F(z);return a.numerator*pow(a.denominator,-1,p)%p
def fp(A,p):
    return S.Poly(sum(red(a,p)*x**e[0] for e,a in A.terms()),x,modulus=p)
def nonsq(z,p):
    w=red(z,p)
    if not w:raise ArithmeticError
    return pow(w,(p-1)//2,p)==p-1
def val(z,p):
    def v(n):
        e=0
        while n%p==0 and n:n//=p;e+=1
        return e
    z=F(z);return v(z.numerator)-v(z.denominator)
def q_data(C,H):
    return (C.discriminant(), C.resultant(H))
def gcd_p(a,b,p):
    A,B=fp(a,p),fp(b,p)
    return A.gcd(B)
C,A,H=fromlit(Path(sys.argv[2]))
U2,_,H2=fromlit(Path(sys.argv[3]))
U3,_,H3=fromlit(here/"erk10-fifteen-q3"/"literal-q3.json")
assert C.degree()==3 and C.LC()==1
scr=[31,197,62057,131]
D=C.discriminant()
Na=C.resultant(A);Nh=C.resultant(H)
assert not any(int(fp(C,13).eval(i))%13==0 for i in range(13)) and nonsq(D,11)
for p,one,two in ((62057,A,H),(131,H,A)):
    assert val(D,p)==0
    gg=gcd_p(C,one,p).monic(); assert gg.degree()==1
    assert gcd_p(C,two,p).degree()==0
    G=A if one==A else H; I=A if one!=A else H
    assert val(C.resultant(G),p)==1 and val(C.resultant(I),p)==0
    print("independent odd valuation generator",p,"unique root",-int(gg.nth(0))%p,
          "both C and radicands integral, cubic disc unit",flush=True)
# Q2 normal group: one sign flip at a completely split good prime.
assert any(nonsq(U2.discriminant(),p) for p in (7,13,19,23,29) if red(U2.discriminant(),p))
assert all(int(fp(U2,17).eval(i))%17 for i in range(17))
found=None
for p in S.primerange(11,1000):
    try:
      A2=fp(U2,p);B2=fp(H2,p)
      roots=[i for i in range(p)if not int(A2.eval(i))%p]
      if len(roots)!=3:continue
      vs=[int(B2.eval(i))%p for i in roots]
      if not all(vs) or sum(pow(w,(p-1)//2,p)==p-1 for w in vs)!=1:continue
    except ValueError:continue
    found=p,roots,vs;break
assert found
print("Q2 normal closure one sign-flip prime",found,flush=True)
N9=old["N"].monic(); T9=old["T"]; D9=N9.discriminant(); Aq9=N9.resultant(T9)
D10=old["P"].monic().discriminant()
D3q,N3q=q_data(U3,H3)
D2q,N2q=q_data(U2,H2)
qchars=[D9,Aq9,None,D10,3,7,D3q,N3q,D2q,N2q,D,Na,Nh]
ranks={}
for p in S.primerange(11,250):
    try:
      cs=qchars.copy()
      C10,s,q,h=old["head"](p)
      cs[2]=old["norm"](C10,h,p)
      bits=''.join(str(int(nonsq(u,p)))for u in cs)
    except (ValueError, AssertionError, ArithmeticError):
      continue
    z=int(bits,2)
    while z and z.bit_length() in ranks:
       z^=ranks[z.bit_length()]
    if z:
       ranks[z.bit_length()]=z
       print("quadratic-character row",p,bits,[red(w,p) for w in cs],flush=True)
    if len(ranks)==len(qchars):break
assert len(ranks)==13,(ranks,len(ranks))
print("full independent square-class rank",len(ranks),flush=True)
def group(exponent,ordered):
    states=[(i,j,b)for i in range(3)for j in (range(3) if ordered else [None])
             if not ordered or i!=j for b in range(exponent)]
    fixed=Counter();mins=Counter()
    for perm in permutations(range(3)):
      for s in product(range(exponent),repeat=3):
        def act(t):return (perm[t[0]],perm[t[1]]if t[1] is not None else None,t[2]^s[t[0]])
        y=states
        for k in range(1,7):
           y=list(map(act,y))
           fixed[k]+=any(a==b for a,b in zip(states,y))
        seen=set();cycles=[]
        for t in states:
          if t in seen:continue
          j=0
          while t not in seen:seen.add(t);t=act(t);j+=1
          cycles.append(j)
        mins[min(cycles)]+=1
    return fixed,mins
Q,M=group(2,True)
T,N=group(4,False)
assert tuple(Q[k]for k in range(1,7))==(7,32,15,32,7,48)
assert tuple(T[k]for k in range(1,7))==(85,256,117,256,85,384)
print("non-origin embedding fixed counts k=1..6",[T[k]for k in range(1,7)],"minimum cycle counts",dict(N),flush=True)
Dens=[]
for k in range(1,5):
    U=old["complement"](lambda j:k%j==0)*F(48-Q[k],48)**2
    S5=1-U*F(384-T[k],384)
    Dens.append(S5)
    print("six fixed witnesses, specified residue degree",k,S5,f"{100*float(S5):.10f}%",flush=True)
def survival(k):
    w=old["complement"](lambda j:j<=k)
    return w*F(sum(v for j,v in M.items()if j>k),48)**2*F(sum(v for j,v in N.items()if j>k),384)
for k in range(1,5):
    q=survival(k-1)-survival(k)
    print("least residue degree",k,q,f"{100*float(q):.10f}%",flush=True)
