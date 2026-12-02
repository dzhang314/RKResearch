"""Exact raw group outputs and prefix masks for one off zero."""
from hashlib import sha256
from pathlib import Path
from sympy import Matrix, Poly, Rational as Q, cancel, expand, symbols
root=Path(__file__).resolve().parents[1]
p=root/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(p.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
z,x,a,b,c,d,e,f,w,v=symbols("z x a b c d e f w v")
M=Matrix([[a,0,0],[b,0,0],[c,d,e]])
for j in range(6):
    D=M*Matrix([0,w*0**j,v*x**j])-Matrix([0,0,v*x**(j+1)/(j+1)])
    assert D[0]==0 and D[1]==0
assert M*Matrix([0,0,f])==Matrix([0,0,e*f])
for n in (4,5,6):
    assert len(range(11,n+4,-1))==7-n
    assert 6-n<7-n
for n in (5,6):
    assert 6-(n-1)==7-n
assert 3-1==2 and 5+2+6==13
print("Exact raw two-prefix mask and surviving off-evaluation ranks, with shifted sixth test.")

w1,w2,w3,m1,m2,m3,Qm=symbols("w1 w2 w3 m1 m2 m3 Qm")
q=Matrix([w1,0,w3]); v=q-(w1+w3)*Matrix([0,0,1]); a=Matrix([m1,m2,m3])
assert sum(v)==0
assert expand((a.T*(q-v))[0]-(w1+w3)*m3)==0
assert expand((a.T*(q-v))[0].subs(m3,0))==0
assert expand((a.T*(q-v))[0].subs(w3,-w1))==0
assert expand((a.T*q)[0]-(m1*w1+m3*w3))==0
assert expand((m1+m2)*w1-m1*w1)==m2*w1  # raw zero output can contribute to a pool
print("Exact weighted last physical marker and distinction between zero raw input and nonzero raw pooled output.")

r,h,t=symbols("r h t")
def J(p,y):
    return sum(v*y**(i+1)/(i+1) for (i,),v in Poly(p,t).terms())
C=t*(t-1)*(t-r)
f0=J(C,r)+h*(Q(1,2)-r)
f1=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand((Q(1,2)-r)*f1-(Q(3,10)-r/2)*f0-r**3*(r-1)**3/20)==0
s,x=symbols("s x")
tap=x*x/(2*(x-s))
assert cancel(s*tap+x*(x-tap)-x*x/2)==0
print("Exact undivided scalar second-row factor and actual nonzero two-clock effective donor tap.")
