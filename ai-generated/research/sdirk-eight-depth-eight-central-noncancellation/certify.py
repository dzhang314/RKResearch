"""Full original strict cofactors, not specialized physical parameters."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from math import factorial
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z,nmod_poly as NP
import os,json,hashlib
R=Path(__file__).resolve().parent;old=SourceFileLoader('centralShapes',str(R.parent/'sdirk-eight-depth-eight-double-three-five-nonvertical-heads/words.py')).load_module();op=old.m.q
T=MC.get(('gamma','u','v'));g,u,v=T.gens();B=MC.get(('gamma','u'));gg,x=B.gens();X=Z([0,1])
def bi(f):
 di=f.to_dict();assert all(not k for i,j,k in di);return B.from_dict({(i,j):a for (i,j,k),a in di.items()})
def uni(f):
 di=f.to_dict();assert all(not j for i,j in di);return Z([di.get((i,0),0) for i in range(f.degrees()[0]+1)])
def rn(f):
 return (f if f.leading_coefficient()>0 else -f)//f.content()
def headread(w,g,u):return sum((40320//factorial(i+1))*a for i,a in enumerate(op.spin(op.head(g,u),w,g)))
def lost():
 def w(**m):return headread(''.join(m.get(str(j),'N')for j in range(5)),gg,x)
 L=w(); D=w(**{'1':'I'});P=[]
 for i,j in [(1,2),(2,3)]:
  w2=lambda a,b:w(**{str(i):a,str(j):b})
  a,b=w2('C','N'),w2('N','C');K=D**2*w2('C','C')-D*(a*w2('I','C')+b*w2('C','I'))+a*b*w2('I','I')
  assert (L.degrees(),K.degrees())==((7,3),(17,9));P.append(rn(uni(L.resultant(K,1))))
 assert [f.degree() for f in P]==[90,90];return P
def cancel():
 L=headread('NNNNN',g,u);V=headread('NNNNN',g,v);P=[]
 for word,bideg in [('NNN',(34,6)),('INN',(31,9))]:
  H=op.central(word,g,u,v);I=bi(H.resultant(V,2));assert I.degrees()==bideg
  assert H.degrees()[1:]==(3,3) and V.degrees()==(7,0,3);P.append(rn(uni(bi(L).resultant(I,1))))
 assert [f.degree() for f in P]==[138,150];return P
def vertical(v):
 w=lambda s:op.central(s,gg,x,v);W=w('NNN');D=w('INN');ax=w('CNN');ay=w('NNC');Q=old.raw(4,gg,x,v,[(ax,D),(ay,D)])[3]
 pp=[0*gg+1]
 for t in [gg,gg*(1+v),gg*(1+2*v)]:
  pp=[(i*pp[i-1] if i else 0)-(t*pp[i] if i<len(pp) else 0)for i in range(len(pp)+1)]
 V=op.spin(op.head(gg,x),'NN',gg)
 H=sum(a*b*(40320//factorial(i+j+1)) for i,a in enumerate(pp) for j,b in enumerate(V))
 assert (W.degrees(),Q.degrees(),H.degrees())==({1:(6,3),2:(7,3)}[v],{1:(17,9),2:(18,9)}[v],(7,3))
 P=[rn(uni(W.resultant(eq,1))) for eq in (Q,H)];assert [f.degree() for f in P]==[{1:84,2:93}[v],34];return P
def sha(f):return hashlib.sha256((';'.join(map(str,rn(f)))+';').encode()).hexdigest()
def main():
 z=[]
 for k,fs,e in [('lost',lost(),18),('cancel',cancel(),24),('vertical1',vertical(1),7),('vertical2',vertical(2),10)]:
  assert rn(fs[0].gcd(fs[1]))==X**e;ds=[f.degree() for f in fs];a,b=[rn(f//(X**e))for f in fs]
  p=1013;ar,br=[NP([int(c)%p for c in f],p)for f in (a,b)];assert (ar.degree(),br.degree())==(a.degree(),b.degree()) and ar.gcd(br).is_one()
  print(k,'original degrees',ds,'complete rational gcd gamma^'+str(e),'both strict cofactors degree preserving and coprime mod',p)
  z.append(dict(case=k,original=[sha(f)for f in fs],degree=ds,power=e,p=p,a=list(map(int,ar)),b=list(map(int,br))))
 s=json.dumps(z,sort_keys=True,separators=(',',':'))+'\n';j=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
 else:assert j.read_text()==s
if __name__=='__main__':main()
