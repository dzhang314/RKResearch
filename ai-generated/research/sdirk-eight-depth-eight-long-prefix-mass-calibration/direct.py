"""Independent literal rooted reads and joint unsquared moment calibrations on every complete reference field."""
from prefix import D,C,SourceFileLoader,data
from flint import fq_default_ctx as FF,fmpz_mod_poly_ctx as MP
from math import prod
import json,sys
lit=SourceFileLoader('properPrefixLiteral',str(C/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module()
def enc(a):return list(map(int,a.to_list()))
def compute():
 p=1009;pack=json.loads((C/'sdirk-eight-depth-eight-all-finite-diagonals/control.json').read_text())['D42'];r=[];c,_,_,_,_,frames=data()
 for sec in pack:
  f=sec['v'];K=FF(p,1)if len(f)==2 else FF(modulus=MP(p)(f),var='v');v=K(-f[0]*pow(f[1],-1,p)%p)if len(f)==2 else K.gen();g=K(3);P,Cc,t0,X=lit.pegs(K,v,g,False);x=-X[0]/X[1];T=P.gen();tframe=[(code,j(x))for code,j in t0]
  cut=lit.cuts(g,lit.front(g,v),5);cc=[(K(0),K(1)),(K(0),K(1)),(2-g*(2+3*x),K(2)),(1-g*(1+x),K(1))]
  for i,j in ((0,2),(1,3)):
   z=lit.marked(cut,cc,[i],[j]);cc[i]=(K(1),K(0));cc[i]=(-z,lit.marked(cut,cc,[i],[j]))
  q=cc[0][1]/g;sol=[a/b for a,b in cc[:2]];yy=[g,g*(1+v),g*(1+2*v),*sol,1-g*(1+3*x/2),1-g*(1+x)]
  eta=1+2*v-v*v;ka=4*v-eta*(2-v);d=[ka,ka*eta,ka*(1+4*v-4*v*v)+4*v*v*(3*v-2)]
  def field(z):
   return sum((K(int(t.numerator))*g**int(i)*v**int(j)*x**int(k)/int(t.denominator)for(i,j,k),t in z.to_dict().items()),K(0))
  for j,words,n in [(5,tframe,5),(6,[('NNN',K(1))],5),(7,[('NN',K(1))],6)]:
   moments=[sum((a*lit.rd(g,'C'*k+code)for code,a in words),K(0))for k in range(n)];E=prod((T-y for y in yy[:j]),start=P.one());A=P([sum((E[k]*moments[k-h-1]for k in range(h+1,j+1)if k-h-1<n),K(0))for h in range(j)])
   cs=yy[:2]if j==5 else yy[:3];ld=[prod((T-y for i,y in enumerate(cs) if i!=k),start=P.one())for k in range(len(cs))]
   def num(A):return sum((u*d[k]*A(y)/u(y)for k,(y,u)in enumerate(zip(cs,ld))),P.zero())
   if j==5:first=E,A,num(A);continue
   e0,a0,k0=first;z=(A*k0-num(A)*a0)%e0;w=((A+1)*k0-num(A+1)*a0)%e0-z;ix=next(i for i,a in enumerate(w)if not a.is_zero());m=-z[ix]/w[ix];assert (z+w*m).is_zero()
   full=frames[j-5][2];mactual=field(frames[j-5][3]);assert mactual==q*q*m and P([field(y)for y in full])==q*q*(A+m)
   r.append([p,f,enc(w[ix]),enc(mactual),enc(-z[ix]*q*q)])
 print('12 literal five/six/seven-site cross calibrations: actual signed and ordinary moment polynomials agree coefficientwise on all six reference fields')
 return r
if __name__=='__main__':
 z=json.dumps(compute(),separators=(',',':'))+'\n';p=D/'controls.json'
 if '--emit'in sys.argv:p.write_text(z)
 else:assert p.read_text()==z
