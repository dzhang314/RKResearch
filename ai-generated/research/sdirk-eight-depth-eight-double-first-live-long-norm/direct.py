"""Rooted-factorial initial words, raw four evaluations per two-mark, and 115 original scalar diagonals."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from functools import lru_cache
from flint import fmpz_poly as Z,fmpq_poly as Q
import hashlib
R=Path(__file__).resolve().parent;t=SourceFileLoader('literal',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module();V=Z([0,1]);
def at(g):
 s=2*(3*V-2);k=-2*(4*V-(1+2*V-V*V)*(2-V));terms=[('NC',s),('NI',-s*g*(1+V)),('NN',k)]
 @lru_cache(None)
 def W(w):return sum(a*t.hor(t.raw((p+w).replace('N','A')),g) for p,a in terms)
 n=W('NNNNN');out=[]
 for i,j in [(0,1),(1,2)]:
  def read(ci,cj):
   w=list('NNNNN');w[i]=ci;w[j]=cj;return W(''.join(w))
  di,dj=read('I','N'),read('N','I');q=-read('C','N');r=-read('N','C');p=di*dj*read('C','C')+q*dj*read('I','C')+di*r*read('C','I')+q*r*read('I','I')
  assert n.degree()==3 and p.degree()==9;out.append(n.resultant(p))
 return out
def interp(rows):
 w=Q([1]);p=Q([]);i=0;rows=list(rows)
 while rows:p+=w*rows[0];rows=[b-a for a,b in zip(rows,rows[1:])];w=w*Q([-i-2,1])/(i+1);i+=1
 assert p.denom()==1;q=p.numer();return (q if q.leading_coefficient()>0 else -q)//q.content()
def sha(P):return hashlib.sha256((';'.join(map(str,P))+';').encode()).hexdigest()
if __name__=='__main__':
 a,b=map(interp,zip(*(at(g) for g in range(2,117))));assert (sha(a),sha(b))==('f07c63974cdb9ff4716babf3877d7d94bf93110d1724aee52fbd630d38f13e0c','0bc5cd80e6a0fa2aaa83ca9c8db57e9c1cb71813575fd47b6b54746c745a8ce3');q=a.gcd(b);assert q//q.content()==Z([0,1])**18
 print('literal initial signed/ordinary scalar model, both distinct two-mark equations and 115 full-degree 3x9-by-diagonal integer resultants checked')
 print('both complete degree 90 coefficients matched; original field gcd g^18, no physical norm or one-mark division')
