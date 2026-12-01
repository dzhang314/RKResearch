"""Each whole cubic field: actual u-axis resultants, only paid ratio factors removed."""
from cover import *
from flint import fmpq_poly as QP
def kform(x,f):
 f=QP(f);d=x.to_dict();n,m=x.degrees()
 return [QP([d.get((i,j),0)for i in range(n+1)])%f for j in range(m+1)]
def strip(a):
 while a and a[-1].is_zero():a.pop()
 assert a;r=[]
 for c in (0,1,2):
  n=0
  while True:
   q=a[1:]
   for i in reversed(range(len(q)-1)):q[i]+=c*q[i+1]
   if not(a[0]+c*q[0]if q else a[0]).is_zero():break
   a=q;n+=1
  r.append(n)
 return a,r
def red(z,r,p):
 return NP([sum(int(h.numerator)*pow(int(h.denominator),-1,p)*pow(r,i,p)for i,h in enumerate(a))%p for a in z],p)
places=[[(1009,1006),(1061,782)],[(1009,974),(1019,487)],[(1009,855),(1013,982)],[(1019,992),(1021,765)]]
def run():
 h=physical();P=[elim.inner(h[0],q)for q in h[1:]];assert [q.degrees()for q in P]==[(90,54),(90,54),(90,54),(121,72)]
 data={'original':[sha(q)for q in P],'masks':[],'units':[]}
 for f,place in zip(fields,places):
  l=[strip(kform(q,f))for q in P];degrees=[len(h)-1 for h,r in l];ex=[r for h,r in l];data['masks'].append(ex);assert degrees[0]==36
  print('field',f,'u orders at 0,1,2:',ex,'strict u degrees',degrees)
  for p,r in place:
   x=NP(f,p);assert int(x(r))==0 and int(x.derivative()(r))!=0
   w=[red(h,r,p)for h,_ in l]
   assert w[0].degree()==36
   for k in range(1,60):
    t=sum((k**i*b for i,b in enumerate(w[1:])),NP([],p))%w[0]
    if t.gcd(w[0]).is_one():break
   else:raise AssertionError('no separator')
   data['units'].append([p,list(map(int,w[0])),list(map(int,t))]);print('split simple place',p,r,'strict degree preserved; simultaneous gcd 1, ell',k)
 ff=D/'fibres.json'
 if '--emit'in sys.argv:ff.write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert data==json.loads(ff.read_text())
if __name__=='__main__':run()
