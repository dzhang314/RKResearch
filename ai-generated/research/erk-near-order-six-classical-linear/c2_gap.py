"""Support and polynomial-mask identities for the C2 six-stage linear rate barrier."""
from pathlib import Path
import json,sympy as S
B=Path(__file__).resolve().parent
q=S.Rational
v,w,x,y,z=S.symbols('v w x y z')
F=lambda e:S.factor(S.cancel(e))
def eq(a,b=0):assert S.cancel(a-b)==0,(a,b)
def main():
 H=lambda a,b:3-5*(a+b)+10*a*b
 I=lambda a,b,d:q(1,5)-(a+b+d)/4+(a*b+a*d+b*d)/3-a*b*d/2
 J=lambda a,b,d:(10*a*b*d-5*a*b-5*a*d+3*a-5*b*d+3*b+3*d-2)/60
 eq(I(v,w,y),S.integrate(z*(z-v)*(z-w)*(z-y),(z,0,1)))
 eq(J(v,w,x),S.integrate(z*(z-v)*(z-w)*(z-x)*(z-1),(z,0,1)))
 E=2*(v+w)-5*v*w-1;D=10*v*v-8*v+2
 eq(60*J(v,w,x),-E+(x-1)*H(v,w))
 eq(H(v,w)*(10*y-8-20*v*y+15*v)+60*I(v,w,y)*(2-5*v),-5*(y-1)*(D*w-v))
 eq((D*w-v).subs({v:q(1,3),w:1}),q(1,9))
 eq(H(q(1,3),1),q(-1,3));eq(I(q(1,3),1,1),q(1,180))
 eq(E.subs(v,q(2,5)),q(-1,5))
 # Exact weighted-column identities in an arbitrary four-stage tail block.
 aa=S.symbols('a0:6');T=S.zeros(4);j=0
 for i in range(1,4):
  for k in range(i):T[i,k]=aa[j];j+=1
 b=S.Matrix([S.symbols('b0:4')]);c=S.Matrix([v,w,x,y]);C=S.diag(*c);u=S.Symbol('u')
 L=b*T;X=y*L-b*C*T;Xi=L*T
 eq(L[2]*X[1],(y-x)*b[2]*Xi[1]);eq(X[2],0);eq(Xi[2],0);eq(Xi[3],0)
 eq((b*T**3*c)[0],2*(Xi[1]*T[1,0]*v**2/2)/v)
 K=c.applyfunc(lambda a:a*a)/2-T*c
 eq((b*T*T*K)[0],(Xi*c.applyfunc(lambda a:a*a))[0]/2-(b*T**3*c)[0])
 # Stronger non-terminal-endpoint exclusion (only asymptotic nondegeneracy is divided out).
 X1=(w*(y/6-q(1,8))-(y/12-q(1,15)))/(v*(w-v))
 nu=(w/24-q(1,60))/(v*(w-v))
 den=(H(v,x)*I(v,w,y)-H(v,w)*I(v,x,y))/60
 num=(H(v,w)*X1/60+I(v,w,y)*nu)*w*(w-v)*(w-x)
 eq(den,(x-w)*(y-1)*(10*v*v-12*v+3)/720)
 eq(num,-w*(x-w)*(y-1)*(10*v*w*w-8*v*w+2*v-w)/(1440*v))
 a43=-w*(10*v*w*w-8*v*w+2*v-w)/(2*v*(10*v*v-12*v+3))
 eq(num,den*a43)
 R=F((3*v*v*(2-5*v)*a43/(w*(w-v))-1).subs(w,v/D))
 eq(R,-(25*v*v-14*v+2)/D)
 numE=S.numer(F(E.subs(w,v/D)));numH=S.numer(F(H(v,v/D)))
 assert S.gcd(numE,numH)==1
 assert S.discriminant(S.Poly(25*v*v-14*v+2-D/20,v))<0
 out=dict(scope='exact5, b2=0, C2 except stage2; no D1 or node distinctness needed',
    linear_rate_obstruction='delta6*M >= K > 0',nonterminal_clock='c6=1 eventually on any near6 sequence in C2 class',
    generic_nonterminal_chain_residual=str(R),quadrature_limit='1/180',support_checks='passed')
 (B/'c2-gap.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print('exact identities passed')
if __name__=='__main__':main()
