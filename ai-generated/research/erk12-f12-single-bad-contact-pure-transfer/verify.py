"""Exact contact-repair transfer, without pooling outgoing raw taps."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S

p=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",p.parent))
for line in (p/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    q=p.parent/n
    if not q.is_dir():q=R/n
    m=(q/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for r in m.decode().splitlines():
        g,f=r.split()
        assert sha256((q/f).read_bytes()).hexdigest()==g

m,q,u,b,e,f=map(lambda s:S.symbols(s+"0:3"),("m","q","u","b","e","f"))
I,A,g,z,w,l=S.symbols("I A nominal z b_z lambda_z")
mQ=sum(x*y for x,y in zip(m,q,strict=True))
uQ=sum(x*y for x,y in zip(u,q,strict=True))
BE=sum(x*y for x,y in zip(b,e,strict=True))
BF=sum(x*y for x,y in zip(b,f,strict=True))
repair=dict(zip(u,[-v for v in m],strict=True))
assert S.expand((I-BE+uQ).subs(I,A+mQ).subs(repair)-(A-BE))==0
assert S.expand((I+BF-g+uQ).subs(I,A+mQ).subs(repair)-(A+BF-g))==0
assert S.expand((A-BE).subs(dict(zip(b,[0]*3,strict=True)))-A)==0
for j in range(6):
    assert S.expand((w*z**j*m[0]-l*z**j*u[0]).subs(repair)-(w+l)*z**j*m[0])==0
print("three actual contact coefficient repairs; exact unary receiver read; scalar pooled mass only after repair")
print("literal incoming equality needs zero receiver coefficients; no equality inferred beyond earned rooted grades")
