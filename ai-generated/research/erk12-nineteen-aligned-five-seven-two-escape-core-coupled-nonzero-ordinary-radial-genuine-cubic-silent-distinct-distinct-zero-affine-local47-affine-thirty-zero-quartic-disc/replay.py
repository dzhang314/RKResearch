from pathlib import Path
from flint import fmpz_poly,fmpz_mod_poly_ctx
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
pins=[["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree","9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b"],["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc","1b6d0193de4b5c36d2f9ccedca03e364f145e4354a826e3a167a23f78434363a"]]
for name,sum0 in pins:
 assert sha256((base/name/'SHA256SUMS').read_bytes()).hexdigest()==sum0
f=base/pins[1][0]/'replay.py'
assert sha256(f.read_bytes()).hexdigest()=='1db0aeaa4f234b382e7166268b24601aa20a5f1510e1da68c9a7c7b05524d660'
src=f.read_text().split('from flint import fmpq_poly,fmpz_poly',1)[0]
u={'__file__':str(f)}
exec(compile(src,str(f),'exec'),u)
F,Ms=u['F'],u['Ms']
p=47
poly=lambda d,k=0:fmpz_poly([d.get((i,k),0)for i in range(131)])
a0=poly(F)
good=[(h,e)for h,e in a0.factor()[1]if int(h(30))%p==0]
print('F axis total degree and factors t=30:',a0.degree(),[(h.degree(),e,int(h.leading_coefficient())%p,int(h.derivative()(30))%p)for h,e in good])
def ev(q,t=30,r=0):return sum(c*pow(t,i,p)*pow(r,j,p)for (i,j),c in q.items())%p
def der(q,a,b):return {(i-a,j-b):c if a+b==0 else c*(i if a else j) for (i,j),c in q.items()if i>=a and j>=b}
print('F,F_t,F_r,matrix entries at affine(30,0)',ev(F),ev(der(F,1,0)),ev(der(F,0,1)),[ev(m)for m in Ms])

assert a0.degree()==60 and len(good)==1
h,e=good[0]
quartic=fmpz_poly([1,-72,960,-4224,5808])
assert (h,e)==(quartic,1)
assert int(h(30))%47==0 and int(h.derivative()(30))%47==11
assert ev(der(F,1,0))==31 and ev(der(F,0,1))==21
assert sum(c*pow(30,i,47) for (i,j),c in F.items() if j==36)%47==0
assert all(poly(m)%h==0 for m in Ms)
def mul(a,b,k):
 v=[0]*(k+1)
 for i,e in enumerate(a[:k+1]):
    for j,c in enumerate(b[:k-i+1]):v[i+j]=(v[i+j]+e*c)%47
 return v
def aux(t,n):
 A=[[1]+[0]*n]
 for _ in range(126):A.append(mul(A[-1],t,n))
 return A
def tay(a,P,n):
 U=[0]*(n+1)
 for (i,k),c in a.items():
    if k<=n:
       for j in range(n+1-k): U[j+k]=(U[j+k]+c*P[i][j])%47
 return U
T=[30]
for j in range(1,5):
 v=tay(F,aux(T,j),j)[j]
 T.append(-v*pow(31,-1,47)%47)
P=aux(T,4)
assert tay(F,P,4)==[0]*5
jets=[tay(g,P,4)for g in Ms]
assert all(all(c==0 for c in row[:4])for row in jets)
rows=u['reshape']([g[4]for g in jets])
mins=[c%47 for c in u['mins'](rows,3)]
assert T==[30,16,16,0,45]
assert mins==[24,14,13,5]
print('old quartic, F_t unit at the new place; T reductions',T)
print('quartic-jet residue matrix',rows,'minors',mins)
