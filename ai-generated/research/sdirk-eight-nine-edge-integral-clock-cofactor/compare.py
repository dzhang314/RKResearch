"""Recover all normalized integral table entries from the independent divided-power integral."""
from pathlib import Path
from math import factorial
import ast,itertools,sys,re
from flint import fmpz_mpoly_ctx
sources=list(map(Path,sys.argv[1:])) or [Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative']
R=fmpz_mpoly_ctx.get(('g','u','v'));g,u,v=R.gens()
def table(w):
 name=('SDIRK8MarkedCell'+w if 'N'in w else 'SDIRK8RegularWordCell'+(w or 'Empty'))+'Data.lean'
 s=next((d/name).read_text() for d in sources if (d/name).is_file());rows={}
 for j,i,q in re.findall(r'^  \| (\d),(\d)=>(\[[^\n]*\])$',s,re.M):
  i,j=int(i),int(j);assert (i,j)not in rows;rows[i,j]=ast.literal_eval(q)
 assert len(rows)==16
 return R.from_dict({(k,i,j):x for (i,j),r in rows.items()for k,x in enumerate(r)if x})
def head(U):return [2*g**2*U**2*(U-1),-2*g*U*(2*U-1)*(U-2),2*(U-1)**2*(U-2)]
def ordinary(w):
 x=head(u);y=head(v)
 for t in w:
  p=[R.constant(0)]*(len(x)+1)
  for i,z in enumerate(x):
   if t=='N':p[i]-=g*z;p[i+1]+=z
   else:p[i+1]+=(i+1)*z
  x=p
 return sum(z*t*(40320//factorial(i+j+1)) for i,z in enumerate(x)for j,t in enumerate(y))
def main():
 data={}
 for n in range(4):
  for a in itertools.product('NC',repeat=n):
   q=''.join(a);data[q]=table(q);assert 4*data[q]==ordinary(q)
 assert len(data)==15
 slots=['N','C','']
 for m in ['','C','N']:
  chunks=[[data[x+m+y]for x in slots]for y in slots]
  assert all(4*chunks[i][j]==ordinary(x+m+y)for j,x in enumerate(slots)for i,y in enumerate(slots))
  assert all(4*(chunks[2][j]-chunks[1][j])==ordinary(x+m)-ordinary(x+m+'C') for j,x in enumerate(slots))
 print('All 15 complete normalized word polynomials, including empty, C, CC, CCC, match independent divided-power coefficients after the common factor 4.')
 print('All 27 mass/clock/strict stencil entries and the three signed reflected rows agree, without using an actual-tableau scalar denominator.')
 return data
if __name__=='__main__':main()
