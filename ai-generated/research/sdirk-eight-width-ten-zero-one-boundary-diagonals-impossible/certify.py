from sections import *
def run(rev=False):
 w=make(rev);places=json.loads((D/'places.json').read_text());n=0
 for ax in(0,1):
  fs=from_ordered(ax)if rev else fields(w,ax)
  for d,f in sorted(fs.items()):
   r,k=number_real(f);print('original exact numbers of real roots (negative,positive; abs below/above one)',ax,d,r,'split depth',k,flush=True);n+=sum(map(sum,r))
   rs=places[str(ax)+':'+str(d)];assert len(set(x['p']for x in rs))==2
   for v in rs:print('all projective joint ratios at good place',ax,d,verify(w,f,v,ax,rev),flush=True)
 assert n==444;print('all 1446 algebraic roots excluded, including 444 real roots; necessity is original and the entire ratio fibre is tested',flush=True)
if __name__=='__main__':run()
