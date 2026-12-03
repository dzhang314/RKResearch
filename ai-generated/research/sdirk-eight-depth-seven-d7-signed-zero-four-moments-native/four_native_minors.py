"""Generate exact row-minor/Bézout native certificates from a single original phase."""
from four_field_circuit import *
import argparse
def ssum(f):
 it=iter(f);v=next(it)
 for q in it:v+=q
 return v
def native(C,row,de,folder):
 C.ns+='Core';C.prefix+='Core'
 R=[[[C.stored(f'n_{k}{i}{j}',de(e)) for j,e in enumerate(pair)] for i,pair in enumerate(line)] for k,line in enumerate(row['rows'])]
 ab=[];uv=[];cols=lambda k,j:[R[k][i][j] for i in range(3)]
 for which in ['A','B','U','V']:
  xs=[C.stored(which.lower()+str(i),de(q)) for i,q in enumerate(row[which])]
  size=4 if which in ['A','B'] else 3
  z=xs+[C.stored(which.lower()+str(i),C.E()) for i in range(len(xs),size)];(ab if size==4 else uv).append(z)
 def cross(f,r,j):return f[(j+1)%3]*r[(j+2)%3]-f[(j+2)%3]*r[(j+1)%3]
 cr=[]
 for k in range(3):
  out=[]
  for j in range(3):
   pp=[cross(cols(0,i),cols(1,k-i),j) for i in range(2) if 0<=k-i<2]
   if len(pp)==2:raw=C.integer(1)*pp[0]+pp[1]
   else:raw=pp[0]
   out.append(C.pay('cross'+str(k)+str(j),raw))
  cr.append(out)
 def dot(p,q):return ssum(p[i]*q[i] for i in range(3))
 orig=[]
 for j in range(2):
  det=[]
  for k in range(4):
   ds=[dot(cr[t],cols(j+2,k-t)) for t in range(2,-1,-1) if 0<=k-t<2]
   det.append(C.pay(('minorA' if j==0 else 'minorB')+str(k),ssum(ds),ab[j][k]))
  orig.append(det)
 for k in range(6):
  ss=ssum(orig[s][k-t]*uv[s][t] for s in range(2) for t in range(3) if 0<=k-t<4)
  C.pay('bez'+str(k),ss,C.integer(int(k==0)))
 def val(x):return 'val '+x.raw+' g z'
 def triple(t):return '⟨'+','.join(val(x) for x in t)+'⟩'
 def bank(name,side):return 'def '+name+' (g z : K) : ℕ→Triple K\n'+''.join(f'  | {k}=>{triple(cols(k,side))}\n' for k in range(4))+'  | _=>⟨0,0,0⟩\n'
 text=bank('opening',0)+'\n'+bank('closing',1)+'\ndef UM (g z : K) : Triple K:='+triple(uv[0])+'\ndef VM (g z : K) : Triple K:='+triple(uv[1])+'\n'
 text+='''\ntheorem original_minors (g z : K) (p : Point cs g z) (W : ℕ→Triple K) :
    let R:FourRows K:=⟨W,opening g z,closing g z⟩
    Bezout (coeffMinor R 2) (coeffMinor R 3) (UM g z) (VM g z) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩\n'''
 for k in range(6):
  num=int(k==0)
  text+=f'  · change s_bez{k} g z={num}\n    simpa only [Int.cast_one,Int.cast_zero] using (h_bez{k} g z p).symm.trans (int_val {num} g z)\n'
 C.sems.append(('Minors',text));last=C.emit(folder,per=4)
 return last
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--sources',type=Path);ap.add_argument('--emit',type=Path,required=True);ap.add_argument('--degree',type=int,required=True);ap.add_argument('--zero',type=int,choices=[0,1],required=True);a=ap.parse_args()
 C,row,de=archive(a.repo,a.sources or a.repo/'ai-generated/lean/RKCert/ReviewedNative',a.degree,bool(a.zero));last=native(C,row,de,a.emit);print(last,len(C.decls),len(C.stats),max(C.stats))
