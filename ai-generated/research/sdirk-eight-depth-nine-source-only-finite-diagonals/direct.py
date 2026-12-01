"""Literal rooted words, homogeneous prefix equations, cardinal reads, and a joint 14-by-14 mass/head solve."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,fq_default_ctx as Field,fmpz_mod_poly_ctx as PC
import json
R=Path(__file__).resolve().parent
pencil=SourceFileLoader('literalPencil',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def solve(M,bs):
 n=len(M[0]);M=[list(r)+[z]for r,z in zip(M,bs)];assert len(M)>=n
 for i in range(n):
  j=next(k for k in range(i,len(M))if not M[k][i].is_zero());M[i],M[j]=M[j],M[i];pivot=M[i][i];M[i]=[a/pivot for a in M[i]]
  for j in range(len(M)):
   if j!=i:h=M[j][i];M[j]=[a-h*b for a,b in zip(M[j],M[i])]
 assert all(q.is_zero()for r in M[n:]for q in r)
 return [M[i][-1]for i in range(n)]
def site(dat):
 p,gg,uu=(dat[k]for k in ['p','g','u']);v=F([0,1],p);q=pencil.qco(gg,uu,v);h=gg**4*uu**3*(uu-1)**2*(uu-2)*v**3*(v-1)**2*(v-2);S,r=divmod(q[0]*q[3]-q[1]*q[2],168955354770571264*h**3)
 assert r.is_zero()and S.degree()==18 and list(map(int,S))==dat['S']and q[0].gcd(S).is_one()
 fs=sorted(S.factor()[1],key=lambda y:y[0].degree());assert all(m==1 for f,m in fs)and [list(map(int,f))for f,m in fs]==[d['factor']for d in dat['parts']]
 for(f,e),w in zip(fs,dat['parts']):
  K=Field(modulus=PC(p)(list(map(int,f))),var='v');G,U,V=K(gg),K(uu),K.gen();z=K(0);I=K(1);enc=lambda e:list(map(int,e.to_list()));ec=lambda q:list(map(enc,q))
  co=pencil.qco(gg,U,V);a=co[1]/co[0];d=co[2]/co[0];B,M,T=pencil.coefficients(gg,U,V,a,d,True)
  c4=(M[1][0]*T[0][0]-T[1][0]*M[0][0])/(B[1][0]*T[0][0]-T[1][0]*B[0][0]);c5=(M[0][1]*T[0][0]-T[0][1]*M[0][0])/(B[0][1]*T[0][0]-T[0][1]*B[0][0])
  clocks=[G,G*(1+U),G*(1+2*U),a,c4,c5,1-d,1-G*(1+2*V),1-G*(1+V),1-G]
  assert ec(clocks)==w['clocks']and all(not (c-y).is_zero()for i,c in enumerate(clocks)for y in clocks[:i])
  def prefix(x,c,clean):
   times=[G,G*(1+x),G*(1+2*x),c];ns=[[]];V3=None
   def words(a,cl):
    H=lambda t:[r*(cc-G)for r,cc in zip(t,cl)];N=lambda t:[sum((r*s for r,s in zip(row,t)),z)for row in a];C=lambda t:[r*cc for r,cc in zip(t,cl)];one=[I]*len(cl)
    n1=N(one);y=N(n1);ss=2*(3*x-2);bb=1+2*x-x*x;kk=4*x-bb*(2-x);D=[t+G*cc-cc*cc/2 for t,cc in zip(N(cl),cl)];V3=[ss*(cc-G*(1+x))*t-2*kk*r for cc,t,r in zip(cl,n1,y)]
    e0=n1[-1]-H(one)[-1];e1=2*N(H(H(one)))[-1]-N(N(H(one)))[-1]-H(N(H(one)))[-1];e2=H(D)[-1]-bb*N(D)[-1]
    return e0,e1,e2,D[-1],V3[-1]
   for j in range(1,4):
    def eq(taps):
     a,b,c0,d0,vs=words(ns+[taps],times[:j+1]);return [a,b,c0]+([d0]if clean else [])+([vs]if j==2 else [])
    e0=eq([z]*j);unit=[[I if h==t else z for h in range(j)]for t in range(j)]
    M=list(zip(*[[u-v for u,v in zip(eq(t),e0)]for t in unit]));row=solve(M,[-t for t in e0]);assert not row[-1].is_zero()and all(x.is_zero()for x in eq(row));ns.append(row)
   V3=words(ns,times)[-1];assert not V3.is_zero();return ns,V3
  n,H=prefix(U,a,True);rear,V3=prefix(V,d,False);assert [ec(r)for r in rear]==w['rear']
  tail=pencil.B.tail(gg,V,True)
  def weighted(j,k):
   return sum((q*pencil.B.rawread(gg,'C'*k+'N'*(6-j)+s)for s,q in tail),z)/40320
  def lag(cs,i):
   a=[I]
   for j,t in enumerate(cs):
    if j!=i:a=[(q-t*r)/(cs[i]-t)for q,r in zip([z]+a,a+[z])]
   return a
  rows={}
  for j in [3,4,5,6]:
   cs=clocks[1:j+1];m0=[weighted(j,k)for k in range(j)];rows[j]=[z]+[sum((c*b for c,b in zip(lag(cs,i),m0)),z)for i in range(j)]
   assert ec(rows[j])==w['row'][str(j)]and not rows[j][-1].is_zero()
  for j in [4,5,6]:
   # Recover the entire row from (r_j N)(c^k), then independently check the literal triangular recursion.
   cs=clocks[:j];rh=[]
   for k in range(j):
    prev=sum((rows[j-1][i]*cs[i]**k for i in range(j)),z);known=sum((rows[j][t]*sum((l*q**k for l,q in zip(n[t],cs)),z)for t in range(j)),z);rh.append((prev-known)/rows[j][j])
   row=[sum((t*h for t,h in zip(lag(cs,i),rh)),z)for i in range(j)];n.append(row)
  assert [ec(r)for r in n]==w['early']
  # Nine actual b plus five unknown H entries (1..5), with H6=b6 times the normalized reverse value.
  M=[];rhs=[]
  for k in range(8):M.append([q**k for q in clocks[1:]]+[z]*5);rhs.append(I/(k+1))
  for k in range(6):
   M.append([V3*clocks[6]**k if j==6 else z for j in range(1,10)]+[clocks[j]**k for j in range(1,6)]);rhs.append(weighted(6,k))
  sol=solve(M,rhs);b=[z]+sol[:9];assert ec(b)==w['weights']and sol[9:]==rows[6][1:6] and b[6]*V3==rows[6][6]
  src=[z]+[n[i][0]for i in range(1,7)]
  # Reconstruct the last three source TAPS themselves, including all five linear equations, not weighted products.
  M=[[b[i]*clocks[i]**k for i in [7,8,9]]for k in range(5)];rhs=[-sum((b[i]*src[i]*clocks[i]**k for i in range(1,7)),z)for k in range(5)]
  src+=solve(M,rhs);norm=[sum((c**k*w0*a*a for c,w0,a in zip(clocks,b,src)),z)for k in range(2)]
  assert ec(src)==w['source']and ec(norm)==w['norms']and all(not t.is_zero()for t in norm)
 print('literal factorial calibration at',p,gg,uu,'all',len(fs),'factors; unnormalized prefixes, marked nodal row reads, 14 joint unknowns, 5 independent source-linear checks and both impossible nonzero squares')
if __name__=='__main__':
 for d in json.loads((R/'controls.json').read_text()):site(d)
