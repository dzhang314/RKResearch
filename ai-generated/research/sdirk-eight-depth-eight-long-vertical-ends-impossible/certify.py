"""Original integer singleton products: two linear equations and one homogeneous quadratic."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as M,fmpz_poly as Z,nmod_poly as F
from math import factorial
import json,sys
D=Path(__file__).resolve().parent
q=SourceFileLoader('strictLongVerticalOperations',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/place.py')).load_module()
T=M.get(('g','x'));g,x=T.gens();I=T.constant(1);O=T.constant(0)
def primitive(a):
 a=a//a.content()
 return -a if int(a.leading_coefficient())<0 else a
def raw(v):
 H=q.op.head(g,I*v);step=lambda z,s:q.op.spin(z,s,g);pair=lambda a,b:q.mix(a,'',b,g)
 NH=step(H,'N');n2=step([I],'NN');n3=step(n2,'N');n4=step(n3,'N');u=[a-g*(1+x)*b for a,b in zip(step(n2,'C'),n2+[O])];L=pair(NH,n4);s=pair(step(H,'NN'),u);W=[L*a-s*b for a,b in zip(u,n3)]
 c0,c1,c2=g,g*(1+v),g*(1+2*v);P=[-c0*c1*c2,c0*c1+c1*c2+c0*c2,-c0-c1-c2,I];pp=[z*factorial(i)for i,z in enumerate(P)]
 one=pair(pp,step(W,'N'));two=L*pair(pp,W)-pair(pp,n4)*pair(NH,W)
 # With unknown b at long singleton 4 and 1-g(1+x) at long singleton 6.
 C=[(O,I),(O,I),(O,I),(1-g*(1+x),I)];cv=q.cuts(g,H,5,C);k=cv([1],[3]);C[1]=(I,O);slope=cv([1],[3]);num,den=-k,slope
 p4=[a*den-b*num for a,b in zip([O]+P,P+[O])];three=pair([a*factorial(i)for i,a in enumerate(p4)],W)
 return [primitive(a)for a in (one,two,three)],primitive(L)
def uf(m):return primitive(Z([m.to_dict().get((i,0),0)for i in range(m.degrees()[0]+1)]))
def run():
 dat=[];units=[];y=Z([0,1])
 for v in (1,2):
  a,L=raw(v);ds=[t.degrees()for t in a];assert ds==([(12,1),(17,1),(21,2)]if v==1 else [(12,1),(18,1),(23,2)])
  rs=[uf(a[0].resultant(w,1))for w in a[1:]];gg=primitive(rs[0].gcd(rs[1]));ell=uf(L)//y**v
  assert ell.degree()==5 and primitive(gg)==primitive(y**(6 if v==1 else 9)*ell);assert [r.degree()for r in rs]==([27,41]if v==1 else[28,43])
  for p in (1009,1013):
   z=[F(list(map(int,r//gg)),p)for r in rs];assert all(t.degree()==r.degree()-gg.degree()for t,r in zip(z,rs))and z[0].gcd(z[1]).is_one();units.append([p,*[list(map(int,t))for t in z]])
  dat.append(dict(v=v,input=[sorted([int(i),int(j),int(t)]for(i,j),t in w.to_dict().items())for w in a],results=[list(map(int,t))for t in rs],gcd=list(map(int,gg)),L=list(map(int,uf(L)))))
  print('long shift',v,'three original (gamma,x) degrees',ds,'; two full x-resultant gamma degrees',[r.degree()for r in rs],'; gcd gamma power',6 if v==1 else 9,'times the live quintic',list(map(int,ell)))
 out=dict(components=dat,units=units);f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(json.dumps(out,separators=(',',':'))+'\n')
 else:assert json.loads(f.read_text())==out
if __name__=='__main__':run()
