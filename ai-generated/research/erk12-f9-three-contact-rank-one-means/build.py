"""Build the actual nine forward rows with all old spectral and fold guards."""
from hashlib import sha256
from pathlib import Path
import json,os,sys
from field import K,T,Z,O,p

here=Path(__file__).resolve().parent
root=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
src=root/"erk11-fourteen-joint-positive-shifts"/"opening.json"
b=src.read_bytes()
assert sha256(b).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
old=json.loads(b)

def hor(f,x):
    u=Z
    for a in reversed(f):u=u*x+a
    return u
def at_num(f,x=T):return hor([K(a)for a in f],x)
def val(pair):
    a,b=map(at_num,pair);assert b
    return a/b
def integ(f):return [Z]+[a/(i+1)for i,a in enumerate(f)]
def deriv(f):return [i*a for i,a in enumerate(f)if i]
def pad(f,n):return list(f)+[Z]*(n-len(f))
def pmul(f,g):
    h=[Z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):h[i+j]+=a*b
    return h
def diff(f,g,z=O):
    n=max(len(f),len(g))
    return [a-z*b for a,b in zip(pad(f,n),pad(g,n),strict=True)]
def dot(a,b):return sum((u*v for u,v in zip(a,b,strict=True)),Z)
def rank(B):
    M=[list(row)for row in B]; i=0
    for j in range(len(M[0])):
        k=next((k for k in range(i,len(M))if M[k][j]),None)
        if k is None:continue
        M[i],M[k]=M[k],M[i]
        q=M[i][j].inv()
        for l in range(i+1,len(M)):
            if M[l][j]:M[l]=diff(M[l],M[i],M[l][j]*q)
        i+=1
        if i==len(M):break
    return i

vfun=lambda t:t*(12*t*t-45*t+40)/(15*(t-2)**2)
sf=lambda t: vfun(t)/t
v=vfun(T); a=sf(T);b0=2/T
w=v**3*(3*v*v-15*v+20)/16
La=lambda f:hor(f,a)-w*hor(f,b0)
B=pmul([Z,Z,O],[O,-2*O,O])
g=[deriv([Z]*j+B)for j in range(3)]
k0,k1,k2=map(La,g)
assert k0 and k1*k1==k0*k2
sig=k1/k0
assert T and T!=2 and v and v!=2 and sig and sig!=1
assert all(val(t)for t in old["pivots"])
# All original rational opening denominators read through val().
A=[[val(a)/T for a in row]for row in old["A"]]
D=[[T**j*val(a)for a in row]for j,row in enumerate(old["Pi"])]
assert len(A)==8 and len(D)==5
Pstar=diff(g[1],g[0],sig)
ps=hor(Pstar,sig)
assert ps==sig*sig*(sig-1)**2 and ps
assert all(hor(Pstar,c)==0 and hor(integ(Pstar),c)==0 for c in (Z,O))
assert hor(integ(Pstar),sig)==0
cols=list(zip(*D,strict=True))
A.append([hor(integ(c),sig)for c in cols])
D=[diff(c,Pstar,hor(c,sig)/ps)for c in cols]+[[u/ps for u in Pstar]]
D=list(map(list,zip(*D,strict=True)))
C=[sum(r,Z)for r in A];ids=(0,7,8)
assert [len(r)for r in A]==list(range(9))
assert len({str([q.pack()for q in pad(r,9)])for r in A})==9
assert [C[j]for j in ids]==[Z,O,sig]
cols=list(zip(*D,strict=True))
for i in ids:
    assert [hor(list(c),C[i])for c in cols]==[K(j==i and 1 or 0)for j in range(9)]
    assert [hor(integ(c),C[i])for c in cols]==pad(A[i],9)
K3=pmul(pmul([Z,O],[-O,O]),[-sig,O])
defect=deriv(pmul(K3,K3))
assert La(defect)==0 and all(not hor(integ(defect),c)for c in (Z,O,sig))
a0=La(K3)
if a0:
    mean=diff([Z]+K3,K3,La([Z]+K3)/a0)
else:
    mean=K3
assert La(mean)==0 and hor(integ(mean),O)
mean=[x/hor(integ(mean),O)for x in mean]
mu=hor(integ(mean),sig)
Ts=T*sig
assert Ts!=T and not at_num(p.coeffs(),Ts) and vfun(Ts)==v
assert sig*at_num(sig.pack(),Ts)==1 and mu*at_num(mu.pack(),Ts)==1
print("Exact three literal F9 folds on all inputs, all eight original live pivots, two actual spectral conjugates")

def pack():
    return json.dumps({"A":[[a.pack()for a in row]for row in A],
      "D":[[a.pack()for a in row]for row in D],"c":[a.pack()for a in C],
      "sigma":sig.pack(),"defect":[a.pack()for a in defect],
      "mean":[a.pack()for a in mean],"meanRatio":mu.pack()},
      separators=(",",":"))+"\n"
if __name__=="__main__":
    V=pack()
    if "--emit" in sys.argv:(here/"literal.json").write_text(V)
    else:assert (here/"literal.json").read_text()==V
