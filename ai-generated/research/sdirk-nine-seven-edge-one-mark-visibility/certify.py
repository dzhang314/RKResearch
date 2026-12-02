from fractions import Fraction as F
from math import comb
def run():
 n=checks=bud=0
 for k in range(1,7):
  for ell in range(1,k+1):
   rows=[(j,7-j,False)for j in range(8)]+[(j,6-j if ell<=j<k else 7-j,ell<=j<k)for j in range(1,7)if j!=k]
   assert len(rows)==13
   for m in range(ell,k+1):
    live=set(v for v in rows if v[0]>=m) # two indistinct (j,7-j,False) entries merged; census below uses multiplicity from rows
    on=(m,7-m,False);assert sum(r==on for r in rows)==1;assert {v for v in live if v[1]>=7-m}=={on};live.remove(on)
    for j in range(m,k):
     a=(j,6-j,True);b=(j+1,6-j,False);assert {v for v in live if v[1]>=6-j}=={a,b};live-={a,b};assert m+1+6-j+1<=8;bud+=1
    for j in range(k+1,8):
     w={v for v in live if v[1]>=7-j};assert w=={(j,7-j,False)} and sum(r in w for r in rows)in(1,2);live-=w;assert m+1+7-j+1<=8;bud+=1
    assert not live;n+=1
 def N(f):return [(F(0)if i==0 else f[i-1]/i)-(f[i]if i<len(f)else F(0))for i in range(len(f)+1)]
 def H(f):return [(F(0)if i==0 else f[i-1])-(f[i]if i<len(f)else F(0))for i in range(len(f)+1)]
 def powN(f,k):
  for _ in range(k):f=N(f)
  return f
 for m in range(1,7):
  e=powN([F(1)],m+1);l=H(powN([F(1)],m))
  for i in range(m+1):
   w=powN(H(powN([F(1)],i)),m-i);assert all(m*x==(m-i)*y+i*z for x,y,z in zip(w,e,l));checks+=1
 assert n==56 and checks==27
 print('56 original profile/height sweeps;',bud,'distinct-pair / single-hidden-site budget checks;',checks,'exact strict-word scalar interpolation identities')
if __name__=='__main__':run()
