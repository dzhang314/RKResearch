"""Check the exact scale from the Lean centered fit coefficients to the existing parity rows."""
from pathlib import Path
from hashlib import sha256
import argparse,json
from flint import fmpz_mpoly_ctx

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("witness",type=Path)
p.add_argument("--lean-data",type=Path)
a=p.parse_args()
data=a.witness.read_bytes()
assert sha256(data).hexdigest()=="9f8c2fcbbb53ebe03d6f14182478ccc6824c792820793a0d727bd531a0eb1616"
data=json.loads(data)
zz=fmpz_mpoly_ctx.get(("g","u"))
g,u=zz.gens()
one=0*g+1
pol=lambda c:zz.from_dict({(i,j):c for i,j,c in c})
D,E,K=map(pol,data["rows"])
M=list(map(pol,data["multipliers"]))
beta=1+2*u-u*u
feed=4*u-beta*(2-u)
J=4*u**3-12*u**2+3*u+2
s=feed*beta*(-beta*J)
t=g*u
c=(g,g+t,g+2*t)
L=lambda x:1-20*x+90*x*x-140*x**3+70*x**4
v=[s*L(c[0]),feed*(-beta*J)*L(c[1]),feed**2*beta*L(c[2])]
w=[s,s*beta,beta*(-beta*J)**2]

def quad(y):
    q=4*y[1]-3*y[0]-y[2]
    r=y[2]-2*y[1]+y[0]
    return (2*y[0]*t**2-q*t*g+r*g**2,q*t-2*r*g,r)

p,d=quad(v),quad(w)
mid=lambda p:4*p[0]+2*p[1]+p[2]
odd=lambda p:p[1]+p[2]
raw_e=mid(p)*d[2]-mid(d)*p[2]
raw_k=odd(p)*d[2]+odd(d)*p[2]
sf=feed*beta**3*J
scale_e=sf*16*g*u**4
scale_k=sf*8*u**4*(u-2)
assert raw_e==scale_e*E and raw_k==scale_k*K
assert sum(m*r for m,r in zip(M,(D,E,K)))==data["constant"]*(u-2)**2

def asc(p):
    g,u=p.degrees();r=p.to_dict()
    return str([[int(r.get((i,j),0))for i in range(g+1)]for j in range(u+1)]).replace(" ","")

def show(p): return dict(degrees=p.degrees(),terms=len(p.to_dict()),L1_bits=sum(abs(int(c))for c in p.coeffs()).bit_length())
print("primitive rows",show(D),show(E),show(K))
print("full centered rows",show(raw_e),show(raw_k))
print("two exact full-to-primitive scales verified")
print("multipliers",*[show(m)for m in M])
if a.lean_data:
    body="module\n\npublic import RKCert.ReviewedNative.SDIRK8Split337SaturationData\n\n@[expose] public section\n\n"
    body+="namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic\n\n"
    body+="open IntegerPolyRootReplay\n\n"
    for name,z in zip(("evenData","oddData","carrierMult","evenMult","oddMult"),(E,K,*M)):
        body+=f"def {name} : List ZP := {asc(z)}\n\n"
    body+=f"def parityCertificateConstant : ℤ := {data['constant']}\n\n"
    body+="end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic\n"
    a.lean_data.write_text(body)
    print("Lean data SHA256",sha256(body.encode()).hexdigest())
