"""Literal original degree-42 field reconstruction of the five-row prefix and its paid defect square."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpq_poly as Q
import hashlib
R=Path(__file__).resolve().parent;old=SourceFileLoader('s',str(R.parent/'sdirk-eight-depth-seven-single-first-level/certify.py')).load_module();m=old.m;P=Q(old.D['d42']);g=Q([0,1]);zero=Q([]);one=Q([1]);F=lambda x:Q(x)%P
def inv(x):
 d,h,_=F(x).xgcd(P);assert d==1 and F(h*x)==1;return F(h)
def fld(x):return hashlib.sha256((';'.join(map(str,x))+';').encode()).hexdigest()
def run():
 S=(1,2,3,4);f,h,_=m.projection(S);p=old.qgcd(old.qgcd(f,h,P),old.rowcubic(),P);assert len(p)==2 and p[1]==1;x=F(-p[0])
 def nxt(i):
  r=m.covariance(S,[0],[i]);a,b,c,d=[Q(r[v]) for v in (0,1,1<<i,1+(1<<i))]
  return F(-(a+b*x)*inv(c+d*x))
 cs=[g,x,F(2*x-g),nxt(2),nxt(3)];ns=[];ps=[]
 for j in range(5):
  # Integrate each true Lagrange cardinal on the first j+1 singletons against the exact row bN^(7-j).
  moments=[Q(m.stack('C'*i+'N'*(7-j))) for i in range(j+1)];row=[]
  for k in range(j+1):
   v=[one]
   for l in range(j+1):
    if l!=k:
     w=[zero]*(len(v)+1);r=inv(cs[k]-cs[l])
     for i,z in enumerate(v):w[i]=F(w[i]-cs[l]*z*r);w[i+1]=F(w[i+1]+z*r)
     v=w
   row.append(F(sum((a*b for a,b in zip(v,moments)),zero)))
  assert all(F(sum((r*c**i for r,c in zip(row,cs)),zero))==F(moments[i]) for i in range(j+1))
  n=[F((ps[-1][k]-sum((row[i]*ns[i][k] for i in range(k+1,j)),zero))*inv(row[j])) for k in range(j)] if j else []
  assert F(sum(n,zero)+g-cs[j]).is_zero();ns.append(n);ps.append(row)
 d=[F(g*c+sum((a*z for a,z in zip(n,cs)),zero)-c*c/2) for c,n in zip(cs,ns)]
 val=F(sum((r*e**2 for r,e in zip(ps[4],d)),zero));assert not val.is_zero()
 print('first-clock',fld(x),'and four Lagrange supports with five live endpoint pivots in original degree-42 field')
 print('actual paid 8! b^T N^3 d^2 nonzero: original remainder degree',val.degree(),'ascending rational checksum',fld(val))
 for pp,gg in [(101,17),(103,3)]:
  def sp(x):
   v=0
   for c in reversed(x):v=(gg*v+(int(c.p)%pp)*pow(int(c.q)%pp,-1,pp))%pp
   return v
  assert sp(P)==0 and sp(val)!=0
  print('reduction',pp,gg,'clocks',list(map(sp,cs)),'last row',list(map(sp,ps[-1])),'defects',list(map(sp,d)),'moment',sp(val))
 return cs,ns,ps,d,val
if __name__=='__main__':run()
