from heads import *
from direct import roots
from hashlib import sha256
import json
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
def un(p,v,f,j):
 a={}
 for (ey,es,eg,er,ev),c in f.to_dict().items():
  assert not (ey or er or (eg if j==1 else es));d=es if j==1 else eg;a[d]=(a.get(d,0)+int(c.p)*pow(int(c.q),-1,p)*pow(v,ev,p))%p
 return nmod_poly([a.get(i,0) for i in range(max(a,default=-1)+1)],p)
def pair(p,v,rows):
 u=rows[0];vs=rows[1:]
 for t0 in range(1,129):
  v0=sum((tf*pow(t0,i,p) for i,tf in enumerate(vs)),nmod_poly([],p))
  if u.gcd(v0)==1:return u,v0
 assert False
def main():
 rec={}
 for fr,j in itertools.product((True,False),(0,1)):
  D,K=phase(fr,j);lab=('star' if fr else 'arithmetic')+('Second' if j==0 else 'Third')
  for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
   for v in vs:
    for nm,f,i,jj in [('Fourth',D,1,2),('Fifth',K,0,1)]:
     rows=[un(p,v,d,jj) for d in co(f,i)];z=pair(p,v,rows);rec[lab+nm+'V'+str(v)+'At'+str(p)]=(p,vec(*z))
 a,b,J,H=roots()
 for p in (20353,28921):
  for nm,f,k in [('StarPole',a,b),('ArithmeticPole',J,H)]:
   to=lambda f:nmod_poly([int(c.p)*pow(int(c.q),-1,p) for c in f.coeffs()],p);rec[nm+'At'+str(p)]=(p,vec(to(f),to(k)))
 assert len(rec)==36;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 from stockgen import emit_lean
 emit_lean(rec)
if __name__=='__main__':main()
