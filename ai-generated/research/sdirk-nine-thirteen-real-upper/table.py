"""Outward rational enclosures, including all square roots, for an ordinary decimal Butcher table."""
from pathlib import Path
from math import isqrt
import sys
from real import vals,Box
d=Path(__file__).resolve().parent
def sqr(v):
 assert v.a>0
 n=180;den=1<<n;ind=lambda x:isqrt((x.numerator<<(2*n))//x.denominator)
 return Box(ind(v.a),ind(v.b)+1)/den
def fmt(b):
 unit=10**18;x=round(unit*b.a);assert x==round(unit*b.b),(float(b.a),float(b.b))
 return ('-'if x<0 else '')+str(abs(x)//unit)+'.'+str(abs(x)%unit).rjust(18,'0')
def main():
 ga,dv,coeff,j=vals();bs=[[coeff(x)for x in r]for r in j['clock_blocks']];bn=[[coeff(x)for x in r]for r in j['b']];N=[[coeff(x)for x in r]for r in j['N']];roots=[];raw=[]
 for bl in bs:
  if len(bl)==1:roots.append(bl)
  else:
   p,s=bl;v=sqr(s*s-4*p);roots.append([(s-v)/2,(s+v)/2])
 shift=0
 for k,b in enumerate(roots):
  for h in b:
   bb=bn[k][0]+(bn[k][1]*h if len(b)==2 else 0);a=[];r=[]
   for col in range(13):r.append(N[shift][col]+(h*N[shift+1][col]if len(b)==2 else 0))
   s0=0
   for old in roots:
    if len(old)==1:a.append(r[s0])
    else:
     x,y=old;g=r[s0];f=r[s0+1];a.extend(((y*g-f)/(y-x),(f-x*g)/(y-x)))
    s0+=len(old)
   i=len(raw);a=[ga*(v+(1 if i==k0 else 0))for k0,v in enumerate(a)];c=ga*(1+h);test=c-sum(a,Box(0));assert test.a<=0<=test.b
   assert all(fmt(v)=='0.000000000000000000'for v in a[i+1:]);raw.append([str(i+1),str(k),fmt(c),fmt(bb)]+list(map(fmt,a)))
  shift+=len(b)
 out=','.join(['stage','height','c','b']+['a'+str(j)for j in range(1,14)])+'\n'+''.join(','.join(l)+'\n'for l in raw)
 p=d/'real-tableau.csv'
 if '--emit'in sys.argv:p.write_text(out)
 else:assert p.read_text()==out
 print('13 physical rows, every entry and weight rounded to 18 decimals by outward exact rational enclosures; increasing roots within a layer')
if __name__=='__main__':main()
