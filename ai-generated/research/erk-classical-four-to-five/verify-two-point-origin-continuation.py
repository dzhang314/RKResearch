"""Read-only actual R1=0 witness; reuse the existing affine checker through git show."""
from hashlib import sha256
from subprocess import check_output

revision = "87d4ffd7d75bc3ce7f941d5c15d33d978d1eb8d0"
path = "ai-generated/research/erk-classical-four-to-five/verify-six-clock-splitting-surface.py"
raw = check_output(["git", "show", f"{revision}:{path}"])
assert sha256(raw).hexdigest() == "0a63dfe411d8724fbf05e4fd4d521250659d61ec33c0e22f2210b12f1c764671"
src = raw.decode()
rows = ["", "1/5", "3/10 -3/10", "5/32 3/32 0",
        "103/250 -447/50 22/25 1056/125", "-13/5 392/5 -9 -3744/55 25/11"]
weights = "1/9 -125/144 5/144 128/99 625/1584 5/144"
prelude = (src[:src.index("rows=")] + f"rows={rows!r}\n"
           + src[src.index("A=s.Matrix"):src.index("b=s.Matrix")]
           + f"b=s.Matrix([[Q(v) for v in {weights!r}.split()]])\n"
           + src[src.index("@cache\ndef extend"):src.index("assert (b*C**5")])
exec(prelude, globals())

X = s.Symbol("X")
old = list(c)
sites = list(dict.fromkeys(old))
N4 = prod(X-v for v in sites if v)
N = X*N4
J = -(10*X**2-12*X+3)/50
assert g[0]==0 and all(g[i]==J.subs(X,v) for i,v in enumerate(old) if i)
R0 = (b*C**5*one)[0] - Q(1,6)
R1 = (b*C**3*g)[0]
lam = b[2]*g[2]*s.diff(N,X).subs(X,0)
j2 = s.expand(J).coeff(X,2)
K = R1-R0*j2
M0 = lam+R1*X
assert (R0,R1,lam,K) == (-Q(1,600),0,-Q(1,12000),-Q(1,3000))
a, t = Q(1,2), Q(3,5)
L = j2*(a+t-Q(6,5))*X
U,V = [(K*N4/M0).subs(X,q) for q in (a,t)]
r,u = U/V,(t-a)**3/V
ratios = (r*(u+1)/(r-u), (r-u)/(r+1), (r+1)/(u+1))
assert prod(ratios)==r and prod(1-v for v in ratios)==u
new = [(a-t*v)/(1-v) for v in ratios]
assert new == [Q(1255,449),Q(185,458),Q(1549,2200)]
assert len(set(sites+new))==8
freshQ = prod(X-v for v in new)
phi = s.Poly(s.cancel((K*N4-M0*freshQ)/(J-L)),X)
assert phi.degree()==2 and phi.nth(2)==-R0
totals = {v:sum(b[i] for i,x in enumerate(old) if x==v)
             + phi.eval(v)/prod(v-w for w in sites+new if w!=v)
          for v in sites+new}
nodes = old+new
beta = [0 if i==2 else totals[v] for i,v in enumerate(nodes)]
assert all(beta[6:]) and all(sum(w*v**j for w,v in zip(beta,nodes))==Q(1,j+1) for j in range(6))
exec(src[src.index("gnew=[L.subs"):].replace("Conic doubling:", "Shared AF1 replay:"), globals())
assert sum(w*v**6 for w,v in zip(beta,nodes))*7-1==Q(1102517621,45241240000)
print("R1=0 two-point split, same 37-condition AF1 replay; exact order six.")
