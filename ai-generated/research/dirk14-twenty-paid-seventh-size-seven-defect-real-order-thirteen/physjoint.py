from pathlib import Path
import hashlib,sys
previous=Path(__file__).resolve().parents[1]/'dirk14-seventh-rough-pearson-reduction-and-real-contact'
assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()=='efc68a6a6de43791227d21db48b45cd7c71ae8491c33339dc823041c53074c3f'
for line in (previous/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((previous/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(previous))
from ninegate import *
import ninejoint as jn
import ninegate as ng
seeds2=['''-0.3008655537201936 -0.133207940145862 0.023040369015316642 0.1332869086063708 0.3111117025909629 0.5256653313464021 0.9111715143626886 0.7389734622614621 1.1576162655369884 0.4442525856049918 0.6419646486130859 -0.02912408520040731 0.018885305531494093 0.07255253688016783 0.27455191662009654 0.4620750295155391 1.4422225201573466 1.3582123612350097''','''0.09683387087380822 0.013922233925505817 0.05040173838799761 0.15797529399438343 0.30345508606507615 0.4733524240955672 0.8204777379851742 0.6540774055499207 0.9434264430480725 0.43113577371428136 0.5612045507793592 -0.9118122583652324 0.07244528515442489 0.17230412028576791 0.07042474071511037 0.5083935661626354 1.325298272715302 1.2650412602654755''']
def eq2(Y,ret=False):
 q=jn.model(Y[0],Y[1:],True);d=ng.dual(q);t7=1-q['d']*d['t'];g5=hull(q['old'][:-1]);K=q['kr'];dp=q['pder'];eta=q['eb'];zeta=q['zeta'];w,u=q['q'],q['e'];sg=sum(((z-eta)*(z-zeta)*value(K,y)/(om*value(dp,z)**2*value(g5,z)*(z-t7)*y*(y-w)*(y-u))for z,y,om in zip(q['vs'],q['zb'],q['om'])),D(Z));return(q,d,t7)if ret else q['out'][:-1]+[d['F'],sg]
def result(case):
 n=18;xs=list(map(nn,seeds2[case].split()));ax.WIDTH=n
 def fj(x):
  F=eq2([D(z,[O if j==i else Z for j in range(n)])for i,z in enumerate(x)]);return M([[z.v]for z in F]),M([z.d for z in F])
 for i in range(6):
  f,j=fj(xs);hj=j.solve(f).entries();xs=[(z-h).mid()for z,h in zip(xs,hj)]
 f,j=fj(xs);I=M([[r.mid()for r in row]for row in j.tolist()]).inv();rad=A('1e-193');bx=[z+A(0,rad)for z in xs];fb,jb=fj(bx);K=M([[int(i==j)for j in range(n)]for i in range(n)])-I*jb;lip=max(sum(abs(z).upper()for z in row)for row in K.tolist());off=max(abs(z).upper()for z in(I*f).entries());assert off+lip*rad<rad;return bx,(off,lip,jb.det())
if __name__=='__main__':
 for j in range(2):
  v,ce=result(j);q,d,t7=eq2(list(map(D,v)),True);print(j,'physical match',t7.v.str(14),'early sixth',q['old'][-1].v.str(13),'a,b',v[0].str(12),v[1].str(12),'eighteen-dimensional contraction',*[z.str(9)for z in ce])
