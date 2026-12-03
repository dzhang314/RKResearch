"""Full original integral M,L comparison in Q[g,x,y]. No interpolation or fibre sampling."""
import hashlib,json
from pathlib import Path
from flint import fmpq_mpoly_ctx as Ctx

R=Path(__file__).resolve().parent
table=R.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json'
C=Ctx.get(('g','x','y'));g,x,y=C.gens();one=C.constant(1)
def model(w,n):
    if not w:return one/n
    hop,z=w[0]
    a,b=model(w[1:],n+1),model(w[1:],n)
    return (a/n if hop else a)-z*b
def signed(w):return (-1)**sum(not k for k,z in w)
def mirror(w):return [(k,z if k else 1-z)for k,z in reversed(w)]
def parts(t):
    slope=g*g*(3*t-2*g);feed=4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
    return [(slope,[(True,g),(False,g+t)]),(-feed,[(True,g)]*2)]
def one_read(t,w):return sum(a*model(prefix+w,1)for a,prefix in parts(t))
def coupling(t,u):
    return sum(a*b*signed(q)*model(p+[(True,g)]*3+mirror(q),1)for a,p in parts(t)for b,q in parts(u))
def short(t,u):
    h=(True,g);e,f=(False,g+u),(False,g+2*u);v=(False,C.constant(0))
    T=[[signed(w)*one_read(t,p+mirror(w))for p in [[h],[h,h],[h,v]]]for w in [[h,h,h],[h,e,h],[h,e,f]]]
    a,b,c=T
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])for i in range(3))
def unpack(q):return C.from_dict({tuple(v):k for v,k in q})
d=json.loads(table.read_text())
M,J,L=d['forms'];assert M[1:]==[-4,0]and L[1:]==[7168,5]
m,l=unpack(M[0]),unpack(L[0]);rawM=coupling(g*x,g*y);rawL=short(g*x,g*y)
assert 40320*rawM==-g**6*m
assert 40320**3*rawL==896*g**14*l
assert rawM==coupling(g*y,g*x)
print('Full exact rational polynomial comparison, no substitutions or modular reduction.')
print(f'8! rawM(g,gx,gy) = -g^6 M(g,x,y); all {len(m.to_dict())} original nonzero coefficients.')
print(f'(8!)^3 shortL(g,gx,gy) = 896 g^14 L(g,x,y); all {len(l.to_dict())} original nonzero coefficients.')
print('Complete chronological/reversed M equality. Original integer table SHA256:',hashlib.sha256(table.read_bytes()).hexdigest())
