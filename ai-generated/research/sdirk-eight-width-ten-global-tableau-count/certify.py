from sections import *
from hull import mixed
def run():
 z=source();print('complete original S,G,alternating H primitive hashes',*[so.digest(t)for t in z],flush=True);x=relations(z);v=json.loads((D/'vertices.json').read_text());n,k=mixed(z,v);assert k==v and n==56862;print('seven full integer-polytope normalized volumes',[t['volume6']for t in v],'; mixed volume',n,'; global ordered bound',2*n,flush=True);return x
if __name__=='__main__':
 x=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(x)
 else:assert x==f.read_text()
