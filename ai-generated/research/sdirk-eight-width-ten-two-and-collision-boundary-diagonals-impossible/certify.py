from source2 import *
def run(direct=False):
 w=make(direct);ps=json.loads((D2/'places.json').read_text());n=0
 for ax in('2','same'):
  z,r=original2(w,ax)
  if direct:assert direct2(ax)==r
  for d,f in sorted(z.items()):
   print('full integer irreducible',ax,d,irreduc(f),hashlib.sha256(repr(list(map(int,f))).encode()).hexdigest(),flush=True);u,depth=number_real(f);n+=sum(map(sum,u));print('exact real roots (negative,positive; abs below/above one)',u,depth,flush=True)
   a=ps[ax+':'+str(d)];assert len(set(x['p']for x in a))==2
   for row in a:control(w,f,ax,row,direct)
 assert n==544;print('whole 1900 nonrational diagonals excluded, exactly 544 real, besides already forbidden one sixth',flush=True)
if __name__=='__main__':run()
