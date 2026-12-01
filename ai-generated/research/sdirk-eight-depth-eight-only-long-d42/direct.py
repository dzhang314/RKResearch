"""Independent literal word model, exact guard clearing, 25 gamma-polynomial norm reconstructions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as MC,fmpz_poly as Z
from itertools import permutations
from math import prod
import json
D=Path(__file__).resolve().parent;op=SourceFileLoader('d42OnlyIndependentWords',str(D.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module()
S=MC.get(('g','v','d'));g,v,d=S.gens();I=S.constant(1);O=S.constant(0)
def readings():
 h=op.front(g,v);tail=op.tail(g,v);cv=op.cuts(g,h,5);c=3*d+g-1
 def cond(p):return cv([(0,*p)],[(1,c,2)])
 aa=(-cond((O,I)),cond((I,O)));e=cv([(0,*aa)],[(1,c,2),(2,d,I)])
 def rd(a,s,b):return sum(w*t*op.rd(g,p+s+q) for p,w in a for q,t in b)
 L=rd([('',I)],'NNNNN',tail);s=rd([('NNC',I),('NNI',d-1)],'NN',tail);row=[('CNN',-L),('INN',d*L),('NNN',-s)];b=[(p+'C',w*aa[1])for p,w in h]+[(p+'I',-w*aa[0])for p,w in h]
 return e,L*rd(b,'',row)-rd(b,'NNNN',[('',I)])*rd(h,'N',row)
def cols(P,k):
 d=P.to_dict();a,b,c=P.degrees();return [Z([sum(int(d.get((i,j,t),0))*k**j for j in range(b+1))for i in range(a+1)])for t in range(c+1)]
def syl3x2(a,b):
 z=Z([]);tab=[a+[z],[z]+a,b+[z,z],[z]+b+[z],[z,z]+b]
 return sum((-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))*prod(tab[i][t]for i,t in enumerate(p))for p in permutations(range(5)))
def run():
 data=json.loads((D/'controls.json').read_text());unpack=lambda a:S.from_dict({tuple(z[:-1])+(0,)*(4-len(z)):z[-1]for z in a})
 f=op.fs['factors']['L'];L=S.from_dict({(i,j,0):int(c)for i,j,c in f});guard=g*g*v**3*(v-1)**2*(v-2)*L;e,q=map(unpack,[data['e'],data['q']]);rw=readings()
 assert rw[0]==-43008*guard*e and rw[1]==86016*guard*q
 target=unpack(data['norm']);d9,d42=map(unpack,[data['D9'],data['D42']]);assert target==896*g**8*d9**2*d42
 for k in range(-12,13):
  z=syl3x2(cols(e,k),cols(q,k));assert z==cols(target,k)[0]
 print('literal chronological and reflected rooted words match both entire cleared integral inputs, without any d or map division')
 print('all 25 complete integer-v sections: separate five-by-five Sylvester permutation sums match every gamma coefficient of 896 gamma^8 D9^2 D42')
if __name__=='__main__':run()
