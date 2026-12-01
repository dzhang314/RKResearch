"""Original point-cardinal and 14-equation mass replay, applied after independently projecting the actual fourth clocks."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
P=Path(__file__).resolve().parent.parent
literal=SourceFileLoader('priorDirectPhysical',str(P/'sdirk-eight-depth-nine-source-only-finite-diagonals/direct.py')).load_module()
pencil=literal.pencil;solve=literal.solve
def verify(gg,uu,vv,K,a,d,w):
  G,U,V=K(gg),K(uu),K(vv);z=K(0);I=K(1);enc=lambda e:list(map(int,e.to_list()));ec=lambda q:list(map(enc,q))
  B,M,T=pencil.coefficients(gg,U,V,a,d,True)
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
