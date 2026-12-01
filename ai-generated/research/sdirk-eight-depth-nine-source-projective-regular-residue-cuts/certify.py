from places import *
import geometry
from collections import Counter
def field_values(x):return list(map(int,x.to_list()))
def solve(alg):
 result=[]
 for phase in json.loads((D/'places.json').read_text()):
  counts=Counter();receipts=[]
  for p,u,f,K,g,v,q,P,M in points(phase):
   vert=any(v==i for i in [0,1,2])
   if not any(not h.is_zero()for h in q):counts['zero cofactor vector']+=f.degree();continue
   if vert:counts['nonzero cofactor vector, vertical']+=f.degree();continue
   q0,q1,q2,q3=q;A=next(a for a in [(q1,q0),(q3,q2)]if any(not h.is_zero()for h in a));R=next(a for a in [(q2,q0),(q3,q1)]if any(not h.is_zero()for h in a));op=alg.result(p,g,u,v,A,R)
   assert op is not None and any(not h.is_zero()for h in op)
   j=next(i for i,z in enumerate(op)if not z.is_zero());w=F(field_values(op[j]),p);assert w.gcd(f).is_one();counts['nonvertical nonzero cofactor vector excluded']+=f.degree();receipts.append(dict(f=list(map(int,f)),v=field_values(v),w=list(map(int,w)),j=j,aInf=A[1].is_zero(),dInf=R[1].is_zero()))
  assert counts['nonvertical nonzero cofactor vector excluded']==328 and sum(counts.values())==len(phase['radical'])-1 and counts['nonzero cofactor vector, vertical']==(85 if phase['p']==1009 else 87)
  print('place',phase['p'],phase['u'],'rank-three nonvertical exclusions',328,'vertical left',counts['nonzero cofactor vector, vertical'],'whole-zero cofactor vector left',counts['zero cofactor vector'],'residue fields tested',len(receipts))
  result.append(dict(p=phase['p'],u=phase['u'],counts=counts,ph=receipts))
 return result
if __name__=='__main__':
 xs=json.dumps(solve(geometry),sort_keys=True,separators=(',',':'))+'\n'
 if os.getenv('RK8_EMIT')=='1':(D/'controls.json').write_text(xs)
 else:assert (D/'controls.json').read_text()==xs
