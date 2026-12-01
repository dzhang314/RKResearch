"""Literal ordinary/reflected rooted words, whole diagonal interpolation, and an independent original-field root witness."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z,nmod_poly as F
import json,hashlib
D=Path(__file__).resolve().parent
op=SourceFileLoader('d9directLiteralCovariances',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();q=op.raw
S=MC.get(('g','v'));g,v=S.gens();I=S.constant(1);O=S.constant(0)
def factor(n):
 raw=op.fs['factors'][n];return S.from_dict({(i,j):int(c)for i,j,c in raw})
def hh(p):return hashlib.sha256(repr(sorted((int(i),int(j),int(n))for(i,j),n in p.to_dict().items())).encode()).hexdigest()
def determinantsets():
 fr=op.front(g,v);rr=op.tail(g,v);d9=factor('D9');F0=op.cuts(g,fr,5)
 def mark(a,b,i,j):return F0([(i,*a)],[(j-1,*b)])
 def coefs(i,j):return [[mark((I if a else O,O if a else I),(I if b else O,O if b else I),i,j)for b in (0,1)]for a in (0,1)]
 aa=coefs(0,2);bb=coefs(1,3);checks=[];ns=[]
 for a0,a1 in aa:
  U=2*a0+(g-1)*a1;W=3*a1;v1=W*bb[1][0]-U*bb[1][1];r0=W*bb[0][0]-U*bb[0][1];assert (v1%d9).is_zero();checks.append(r0%d9);ns.append((-U,W))
 dn,dd=ns[1];cn,cd=3*dn+(g-1)*dd,2*dd
 def rd(a,w,b):return sum(c*h*op.rd(g,k+w+j) for k,c in a for j,h in b)
 un=[('NNC',dd),('NNI',dn-dd)];L=rd([('',I)],'NNNNN',rr);s=rd(un,'NN',rr);wt=[('CNN',-dd*L),('INN',dn*L),('NNN',-s)]
 # Reflected (Y_short - (1-d)) operator is d-Y_long, giving dn*I-dd*Y_long.
 E=[];C=[]
 for aa,ab in ((O,I),(I,O)):
  E.append(F0([(0,aa,ab)],[(1,cn,cd),(2,dn,dd)])%d9)
  cr=[(w+'C',k*ab)for w,k in fr]+[(w+'I',-k*aa)for w,k in fr]
  C.append((L*rd(cr,'',wt)-rd(cr,'NNNN',[('',I)])*rd(fr,'N',wt))%d9)
 checks.append((E[0]*C[1]-E[1]*C[0])%d9);return d9,factor('L'),checks
def coeffs(p):
 d=p.to_dict();a,b=p.degrees();return [Z([int(d.get((i,j),0))for i in range(a+1)])for j in range(b+1)]
def prim(t):return (t if t.leading_coefficient()>0 else -t)//t.content()
def section(d,h,m,n):
 i,j=d.degree(),h.degree()
 if min(i,j)<0 or (i<m and j<n):return 0
 return d.resultant(h)*(d[i]**(n-j)if i==m else (-1)**(n*(m-i))*h[j]**(m-i))
def interp(rows):
 c=Z([]);prod=Z([1]);fac=1;lo=-len(rows)//2
 while rows:
  h,r=divmod(rows[0],fac);assert not r;c+=h*prod;rows=[b-a for a,b in zip(rows,rows[1:])];prod*=Z([-lo,1]);lo+=1;fac*=prod.degree()
 return prim(c)
def run():
 out=json.loads((D/'controls.json').read_text());d,L,cs=determinantsets();assert [hh(z)for z in cs]==out['hashes'];dr=coeffs(d);F42=Z(out['f42'])
 for c,res in zip(cs,out['R']):
  b=coeffs(c);cap=int(d.degrees()[0])*int(c.degrees()[1])+int(c.degrees()[0])*int(d.degrees()[1]);lo=-(cap+1)//2;rs=[section(Z([z(t)for z in dr]),Z([z(t)for z in b]),3,len(b)-1)for t in range(lo,lo+cap+1)];f=interp(rs);assert list(map(int,f))==res
  print('literal whole characteristic-zero ratio input',c.degrees(),';',len(rs),'complete integer diagonal sections gave exact degree',f.degree())
 w=[Z(l)for l in out['R']];assert list(map(int,prim(w[0].gcd(w[1]).gcd(w[2]))))==out['gcd']
 num0,den=out['ratio'];num=Z(num0);assert den and F42.factor()[1]==[(F42,1)]
 for poly in (d,cs[0],L):
  a=coeffs(poly);test=sum(z*num**i*den**(len(a)-1-i)for i,z in enumerate(a));assert (test%F42).is_zero()
 for p,st in [(1009,840),(1013,872)]:
  ff=F(list(map(int,F42)),p);assert ff.degree()==42 and not int(ff(st))and int(ff.derivative()(st))and den%p
  a,b=[F([int(z(st))%p for z in coeffs(poly)],p)for poly in (d,cs[0])];assert [a.degree(),b.degree()]==[3,11];h=a.gcd(b);assert h.degree()==1 and not int(h(int(num(st))*pow(den,-1,p)%p))
  print('simple F42 place',p,st,'preserves v degrees 3/11 and common gcd one linear factor; exact original shared point annihilates L')
if __name__=='__main__':run()
