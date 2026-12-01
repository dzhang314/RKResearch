from flint import fmpz_mpoly_ctx as M,nmod_mpoly_ctx as MM,fmpz_mod_mpoly_ctx as PM,nmod_poly as F,fmpz_poly as Z
from math import prod,gcd,comb,factorial
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
import json,sys
R=Path(__file__).resolve().parent.parent
old=SourceFileLoader('sCleanOld',str(R/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module();op=old.op
B=M.get(('g','v','x','h'));g,v,x,h=B.gens();I=B.constant(1);O=B.constant(0);J=g*(1+h);P=70*J**4-140*J**3+90*J**2-20*J+1;Q=h*h-2*h-1;rm=P%Q;cal=rm.coefficient(3,0)if False else None
def coeff(t,k):
 return B.from_dict({(*ind[:3],0):n for ind,n in t.to_dict().items()if ind[3]==k})
def ev(t,a):return sum((coeff(t,i)*a**i for i in range(t.degrees()[3]+1)),O)
w=coeff(rm,0);u=coeff(rm,1)-2*w;assert ((u+w*h)*h-P)%Q==0
f=4*h+(4-x)*Q;Y=ev(Q,x);A4=4*ev(P,x)-(u+w*x)*ev(f,x);Pk=2*P-70*g**4*Q*(h-x)*(2*h-3*x);assert Pk.degrees()[3]==3
def reading(pol,j,b,tot):
 return old.mix([factorial(i)*sum((coeff(pol,k)*comb(k,i)*(-g)**(k-i)*g**(tot-j-k)for k in range(i,pol.degrees()[3]+1)),O) for i in range(pol.degrees()[3]+1)],'N'*j,b,g)
def leg(b,j):
 A=4*Y*reading(Pk,j,b,j+3);C=w*Y*reading((2*h-3*x)*f,j,b,j+3);D=A4*reading(f,j+1,b,j+3);return A-C-D
def prep():
 H=op.head(g,v);C=[(O,I),(O,I),(2-g*(2+3*x),2*I),(1-g*(1+x),I)]
 for i,j in ((0,2),(1,3)):
  cut=old.cuts(g,H,5,C);l=cut([i],[j]);C[i]=(I,O);r=cut([i],[j]);C[i]=(-l,r)
 e=[cut([0],[2,3]),cut([0,1],[3])];n2=op.spin([I],'NN',g);U=[a-g*(1+x)*b for a,b in zip(op.spin(n2,'C',g),n2+[O])];V=op.spin(n2,'N',g);L=old.mix(V,'NN',H,g);S=old.mix(U,'NN',H,g);W=[L*a-S*b for a,b in zip(U,V)];ds=[(C[i][1]-C[i][0],C[i][1])for i in (1,0)]+[(1-g*(1+2*v),I),(1-g*(1+v),I)];e.append(old.cuts(g,W,4,ds)([0],[2,3]));Z=[a*C[0][1]-b*C[0][0]for a,b in zip(op.spin(H,'C',g),H+[O])];return H,Z,C,e
def down(q):
 K=M.get(('g','v','x'));return K.from_dict({ind[:3]:int(n)for ind,n in q.to_dict().items()if ind[3]==0})
