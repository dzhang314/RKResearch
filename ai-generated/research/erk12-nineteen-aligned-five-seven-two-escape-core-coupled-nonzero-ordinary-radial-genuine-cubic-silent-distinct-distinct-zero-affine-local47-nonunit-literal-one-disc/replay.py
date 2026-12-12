from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO

base=Path(__file__).resolve().parent.parent
src=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-virtual-old-clock-discs'/'replay.py'
assert sha256((src.parent/'SHA256SUMS').read_bytes()).hexdigest()=='911357b31bee96d89d47e4b1432b2d89ef57b76de4e6c99f3b4e1b66588e2c25'
assert sha256(src.read_bytes()).hexdigest()=='54d1e4449c5cf72b54fa9eb76e44728e0abe8423befcbbb91f1bff0d2ec6fa59'
u={'__file__':str(src)}
with redirect_stdout(StringIO()):
 exec(compile(src.read_text().split('for t,r,G in [(37,15,G1[0])',1)[0],str(src),'exec'),u)
globals().update((k,u[k])for k in ('primitive','rd','G2','ev','F','Ms','z','all_old_coeffs',
    'g','j0','j1','n1','x0','reshape','mins','p','P'))

t0,r0=36,42
[GG],_=primitive([rd(G2[0]).n])
assert ev(F,t0,r0)==ev(GG,t0,r0)==0
ft,fr=ev(F,t0,r0,dx=1),ev(F,t0,r0,dy=1)
gt,gr=ev(GG,t0,r0,dx=1),ev(GG,t0,r0,dy=1)
jac=(ft*gr-fr*gt)%p
assert jac==21
ij=pow(jac,-1,p)
def mod(d,t,r,y):
 return sum(c*pow(t,i,y)*pow(r,j,y)for (i,j),c in d.items())%y
t,r,pk=t0,r0,p
for dig in range(1,8):
 f,h=mod(F,t,r,pk*p),mod(GG,t,r,pk*p)
 assert f%pk==h%pk==0
 a=(-ij*(gr*(f//pk)-fr*(h//pk)))%p
 b=(-ij*(-gt*(f//pk)+ft*(h//pk)))%p
 t,r,pk=t+a*pk,r+b*pk,pk*p
assert mod(F,t,r,pk)==mod(GG,t,r,pk)==0
def divp(q):
 if q==0:return None,None
 v=0
 while q%p==0:q//=p;v+=1
 return v,q%p
def q_eval(q):
 d=q.to_dict()
 assert all(getattr(w,'denominator',1)==1 for w in d.values())
 return mod(d,t,r,pk)
def get_R(u):
 a,v=divp(q_eval(u.n)); b,w=divp(q_eval(u.d))
 if b is None:return None,None
 if a is None:return float("inf"),0
 return a-b,v*pow(w,-1,p)%p
def vprim(q):
 [d],_=primitive([q])
 return divp(mod(d,t,r,pk))[0]
cats=[c.a.d for c in all_old_coeffs]
assert all(c.b==0 for c in all_old_coeffs)
olds=[vprim(c)for c in cats]
print('Hensel to',pk,'centre digits',t,r,'den valuation range', sorted(set(-1 if c is None else c for c in olds)),flush=True)
assert len(olds)==87 and set(olds)=={0,1}
sh=[vprim(z[s])for s in ('d','gg','j_1','dd')]
assert sh==[2,0,0,1]
print('d,gg,J1,Jdenom valuations',sh,flush=True)
pivotdens=[divp(q_eval(poly.d))[0]for poly in g['Dg'].a+g['Hg'].a]
assert None not in pivotdens
print('Dg/Hg coefficient denominator valuations:',pivotdens,flush=True)
v=[divp(q_eval(w))[0]for w in (g['sqs'][0].d,j0.d,j1.d,j1.n,n1.d)]
assert v==[2,1,1,0,0]
print('first norm and divide den valuations',v,flush=True)
cs=[get_R(w)for w in g['B10'].a]
assert cs==[(0,43),(0,24),(0,27)] and get_R(x0)==(0,1)
B=P([c for v,c in cs])
assert B(1)==0 and B.derivative()(1)==31
print('B10 coeff valuations/reductions, recovered clock and simple derivative:',cs,get_R(x0),int(B.derivative()(1)),flush=True)
D=reshape([(ev(d,t0,r0,dx=1)-ft*pow(fr,-1,p)*ev(d,t0,r0,dy=1))%p for d in Ms])
mi=[a%p for a in mins(D,3)]
assert fr==26 and mi==[26,6,46,17]
print('F_r and tangent minors',fr,mi,flush=True)
