"""Independent physical words, quadratic multiplication norm, and one coupled 14-by-13 individual-amplitude experiment."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from flint import fmpz_mpoly_ctx as Multi,nmod_poly as NP,fq_default_ctx as Fq,fmpz_mod_poly_ctx as PC
import json
R=Path(__file__).resolve().parent;lit=SourceFileLoader('lit',str(R.parent/'sdirk-eight-depth-eight-long-ordinary-finite-diagonals/direct.py')).load_module();control=json.loads((R/'control.json').read_text())
def norms():
 B=Multi.get(('g','v'));S=Multi.get(('g','v','d'));g,v,d=S.gens();D=B.from_dict({(i,j):int(c) for i,j,c in lit.fs['factors']['D48']});O=S.constant(1);Z=S.constant(0);Q=lit.cuts(g,lit.front(g,v),5);C=[(Z,O),(Z,O),(3*d+g-1,2*O),(d,O)];
 for i,j in [(0,2),(1,3)]:q=lit.marked(Q,C,[i],[j]);C[i]=(O,Z);s=lit.marked(Q,C,[i],[j]);C[i]=(-q,s)
 E=C[1][0]*2-(3*d+g-1)*C[1][1];F=lit.marked(Q,C,[0],[2,3]);G=lit.marked(Q,C,[0,1],[3]);
 def coeff(q,n):return [B.from_dict({(int(i),int(j)):t for (i,j,k),t in q.to_dict().items() if k==h})%D for h in range(n)]
 e0,e1,e2=coeff(E,3);assert not e2.is_zero()
 def rem(q):
  a,b,c,h=coeff(q,4);return (e2*e2*a-e0*e2*c+e0*e1*h)%D,(e2*e2*b-e1*e2*c+(e1*e1-e0*e2)*h)%D
 a,b=rem(F);c,h=rem(G);assert all((p%D).is_zero() for p in [e2*a*a-e1*a*b+e0*b*b,e2*c*c-e1*c*h+e0*h*h,2*e2*a*c-e1*(a*h+b*c)+2*e0*b*h]);print('literal original complementary quadratic norm: all three coefficients vanish on D48, with nonzero true quadratic leader')

def solve(A,b,z,o,n):
 M=[list(t)+[y] for t,y in zip(A,b)];rank=0
 for col in range(n):
  j=next((j for j in range(rank,len(M)) if not M[j][col].is_zero()),None);assert j is not None;M[j],M[rank]=M[rank],M[j];u=M[rank][col];M[rank]=[a/u for a in M[rank]]
  for k in range(len(M)):
   if k!=rank:u=M[k][col];M[k]=[a-u*c for a,c in zip(M[k],M[rank])]
  rank+=1
 assert all(row[-1].is_zero() for row in M[rank:]);return [row[-1] for row in M[:rank]]
def replay(tag,tab,aa):
 d=NP(tab['v'],1009)
 if d.degree()==1:f=Fq(1009,1);v=f(-int(d[0])*pow(int(d[1]),-1,1009)%1009)
 else:f=Fq(modulus=PC(1009)(tab['v']),var='v');v=f.gen()
 P,C,T,G=lit.pegs(f,v,3,False);assert G.degree()==1;x=-G[0]/G[1];O=f(1);Z=f(0);g=f(3);clong=[g,g*(1+v),g*(1+2*v),C[0][0](x)/C[0][1](x),C[1][0](x)/C[1][1](x)];a=f(aa);c=[g*(1+a),g*(3-a),g*(1+x),g*(1+3*x/2),1-clong[4],1-clong[3],1-clong[2],1-clong[1],1-clong[0]];T=[(s,a(x)) for s,a in T];H=lit.tail(g,v);enc=lambda a:list(map(int,a.to_list()));
 def read(cols,k,j):return sum(w*lit.rd(g,'C'*k+'N'*j+s) for s,w in cols)/40320
 def p(cs):
  u=[O]
  for x in cs:u=[a-x*b for a,b in zip([Z]+u,u+[Z])]
  return u
 def integ(q,S):return sum((x*read(S,i,0) for i,x in enumerate(q)),Z)
 def vv(xs,j,S):return solve([[x**k for x in xs] for k in range(len(xs))],[read(S,k,j) for k in range(len(xs))],Z,O,len(xs))
 lin=integ(p(c[2:]),[('',O)]);assert enc(lin)==tab['residuals'][0] and not lin.is_zero();assert all(x!=g for x in c)
 if tag=='D48':
  assert c[3]==c[4];q=integ(p(c[:4]+[c[5]]),H);assert not q.is_zero() and enc(q)==tab['residuals'][1];return
 # The moment system for the 9 individual b_i and the 4 unknown early H entries is solved at once.
 ww=[vv(clong[:j+1],4-j,T) for j in range(5)];M=[[]]
 for j in range(1,5):
  z1=ww[j];z0=ww[j-1];M.append([(z0[k]-sum((z1[i]*M[i][k] for i in range(k+1,j)),Z))/z1[j] for k in range(j)])
 hl=[y-g for y in clong];hv=[2*(3*v-2)*(y-g*v)*y-2*(4*v-(1+2*v-v*v)*(2-v))*sum((aa*h for aa,h in zip(row,hl)),Z) for row,y in zip(M,hl)];A=[];b=[]
 for j in range(8):A.append([ci**j for ci in c]+[Z]*4);b.append(O/(j+1))
 for j in range(6):A.append([Z]*4+[hv[4]*c[4]**j,hv[3]*c[5]**j]+[Z]*3+[ci**j for ci in c[:4]]);b.append(read(H,j,0))
 weights=solve(A,b,Z,O,13)[:9];assert all(not w.is_zero() for w in weights);W={j:vv(c[:j+1],5-j,H) for j in (2,3,4,5)};h=[q-g for q in c];Y=(h[2]*h[2]-2*g*h[2]-g*g)/2;N=[[h[0]],[h[1],Z],solve([[O,O,O],[Z,h[0],h[1]],[Z,h[0]**2,h[1]**2]],[h[2],Y,h[2]*Y/2],Z,O,3)]
 for j in [3,4,5]:
  Q=[Z]+W[j];P0=[Z]+W[j-1];N.append([(P0[k]-sum((Q[i]*N[i-1][k] for i in range(k+1,j+1)),Z))/Q[-1] for k in range(j+1)])
 t0=[b*n[0] for b,n in zip(weights,N)];T1=solve([[ci**i for ci in c[6:]] for i in range(3)],[-sum((ci**i*y for ci,y in zip(c,t0)),Z) for i in range(3)],Z,O,3);t=t0+T1;assert all(sum((ci**i*y for ci,y in zip(c,t)),Z).is_zero() for i in range(5));q=[sum((ci**i*y*y/b for ci,y,b in zip(c,t,weights)),Z) for i in range(2)];assert list(map(enc,q))==tab['residuals'][1:] and all(not a.is_zero() for a in q)
 if aa==440:assert [[enc(y) for y in z] for z in (c,weights,t)]==tab['physical']
if __name__=='__main__':
 norms()
 for key,ps in sorted(control.items()):
  for tab in ps:
   for a in (440,571):replay(key,tab,a)
  print('literal',key,'all',len(ps),'place factors; both donor assignments; all retained nonzero values matched')
