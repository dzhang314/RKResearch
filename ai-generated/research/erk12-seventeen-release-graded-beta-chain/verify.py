"""Strict fourth and third Beta releases, plus the fixed-host scalar obstruction."""
from hashlib import sha256
from pathlib import Path
from os import environ,pathsep
import importlib.util
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
extra=[Path(x) for x in environ.get('RK_PRIOR_RESEARCH_DIR','').split(pathsep) if x]
n='erk12-seventeen-host-early-release-beta-five'
p=next(a/n for a in [here.parent,repo]+extra if (a/n).is_dir())
mb=(p/'MANIFEST.sha256').read_bytes()
assert sha256(mb).hexdigest()=='754caa747b24f344973b100ef889e09ad047245485423068f76ef64f57f31a52'
for l in mb.decode().splitlines():
    q,r=l.split();assert sha256((p/r).read_bytes()).hexdigest()==q
spec=importlib.util.spec_from_file_location('beta_release_14',p/'verify.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
A0,b,G,s,th=v.clip()
A,q5,p6=v.released(A0,G,s)
Z,O=v.Z,v.O
idx=[0,6,7,8,9,10,11,12,13]
c=[sum(A[i],Z)for i in idx];u=c[7];x=c[8]
def exact(q,F,k,m):
    for d,t in v.T:
        if d>k:break
        v.ck(v.ev(q,F(t))-v.beta(d-1,m))
def add(A,m,reference,shift,y):
    q=[(1-y)*w-v.rational(m+1)*b for w,b in zip(reference,shift,strict=True)]
    c=[sum(w,Z)for w in A]
    old=[w/(t-y) for w,t in zip(q,c,strict=True)]
    mass=v.beta(0,m)-sum(old,Z)
    assert 0 not in mass
    row=[(shift[j]-sum((old[i]*A[i][j]for i in range(j+1,len(A))),Z))/mass for j in range(len(A))]
    v.ck(sum(row,Z)-y)
    B=A+[row];z=old+[mass]
    for j in range(len(A)):
        v.ck(sum((z[i]*B[i][j]for i in range(j+1,len(B))),Z)-shift[j])
    return B,z
r4=[Z]*14;r4[12]=-v.fun(G,4)/s
for j,i in enumerate(idx[:7]):
    P=v.nodes(c[:j]+c[j+1:7]);P=P*(1/P(c[j]))
    r4[i]=v.fun(P,4)-r4[12]*P(u)
F14,_=v.engine(A)
exact(r4,F14,7,4)
A15,q4=add(A,4,r4,q5,v.rational(3,5))
F15,_=v.engine(A15)
exact(q4,F15,8,4)
print('true fourth Beta through eight on 15 strict rows, clock 3/5, weight',q4[-1].str(13))
A16,q3=add(A15,3,[Z]*15,q4,O)
F16,_=v.engine(A16)
exact(q3,F16,9,3)
print('true third Beta through nine on 16 strict rows, real unit clock, weight',q3[-1].str(13))
# Pool at u is uniquely forced by degree-seven scalar exactness on the original
# eight active clocks. Test its compatibility with the compensated H mark.
P=v.nodes(c[:7]);P=P*(1/P(u))
for m in (2,3):
    delta=s*v.fun(P,m)+v.fun(G,m)
    assert 0 not in delta
    print('fixed old degree-seven scalar + H incompatibility at Beta',m,delta.str(12))
P=(v.arb_poly([-u,1])*G)
for m in range(1,5):v.ck(v.fun(P,m))
for m in (2,3):
    k=6-m
    t=v.fun(P*v.arb_poly([0]*max(0,k-1)+[1]),m)
    expect=v.rational((-1)**(k-1)*v.factorial(5),v.factorial(m))*v.fun(P,5)
    v.ck(t-expect)
    assert 0 not in t
print('all 200 and 486 original Beta tests and both last monic H moments checked')
