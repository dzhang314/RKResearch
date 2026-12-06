"""Exact order-twelve m-symmetry clock equations and sparse linear chart."""
from feagin import *
from mixed import Mixed,mixed_store,mixed_load

def third(f,x,y,z):
 s=f.add(x,y);d=f.mul(x,y);q=f.power(z,2)
 return f.mul(z,f.div(f.sum((f.scale(d,20),f.scale(f.mul(s,z),-15),f.scale(q,12))),
                      f.sum((f.scale(d,30),f.scale(f.mul(s,z),-20),f.scale(q,15)))))
def fourth(f,x,y,z,w):
 s=f.sum((x,y,z));t=f.sum((f.mul(x,y),f.mul(x,z),f.mul(y,z)));u=f.prod((x,y,z));v=f.power(w,2);z3=f.power(w,3)
 return f.mul(w,f.div(f.sum((f.scale(u,20),f.scale(f.mul(t,w),-15),f.scale(f.mul(s,v),12),f.scale(z3,-10))),
                      f.sum((f.scale(u,30),f.scale(f.mul(t,w),-20),f.scale(f.mul(s,v),15),f.scale(z3,-12)))))
def clockweight12():
 base,x=lobatto(12);poly=(170496000,-241301200,109018200,-16029369)
 # Exact primary m-symmetric equations 8.1--8.3, with known rational
 # choices alpha1=1/5, alpha5=1, alpha8=9/16, alpha9=5/6.
 r=Mixed(base.r,poly,('6718/10000','6719/10000'));f=F(r)
 x=tuple(lift(a,24)for a in x);a1=f.c(Q(1,5));a2=f.c(Q(5,9));a3=f.c(Q(5,6));a4=f.c(Q(1,3));a5=f.one
 a6=f.scale(r.generators['u'],Q(1,poly[0]));a8=f.c(Q(9,16));a9=f.c(Q(5,6))
 a7=third(f,a5,a6,a8)
 # Backward relation determines a10; forward next relation determines a11.
 a10=f.sub(f.one,third(f,f.sub(f.one,a7),f.sub(f.one,a9),x[1]))
 a11=fourth(f,a8,a9,a10,x[1])
 c=(f.zero,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,x[1],x[2],x[3],x[4],x[5],a10,a9,a7,a6,a4,a2,a1,f.one)
 quadr=tuple(f.pint(P,f.zero,f.one)for P in f.cardinal(x))
 b=[f.zero]*25
 for i,w in zip((0,12,13,14,15,16,24),quadr):b[i]=w
 pairs=[(1,23,Q(3,128)),(2,22,Q(1,32)),(4,21,Q(1,24)),(6,20,Q(1,20)),(7,19,Q(1,20)),(9,18,Q(1,10)),(10,17,Q(1,14))]
 for i,j,w in pairs:b[i]=f.c(w);b[j]=f.c(-w)
 b=tuple(b);assert all(f.dot(b,[f.power(a,k)for a in c])==f.c(Q(1,k+1))for k in range(12))
 return f,c,b,[(i,j)for i,j,_ in pairs]
def parse12(path):
 raw=path.read_text();src=raw.split('module procedure rkf1210\n')[1].split('end procedure rkf1210')[0]
 a={k:Q(v)for k,v in re.findall(r'parameter :: ([abc]\d+)\s*=\s*([+.eE\d-]+)_wp',src)}
 c=tuple(a.get('a'+str(i),Q(i in (5,24)))for i in range(25))
 b=tuple(a.get('c'+str(i),Q(0))for i in range(25))
 A=tuple(tuple(a.get('b'+str(i)+str(j),Q(0))for j in range(i))for i in range(25))
 return dict(c=list(map(str,c)),b=list(map(str,b)),A=[list(map(str,r))for r in A],sourceSha256=sha(path))
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--parse',type=Path);ap.add_argument('--clocks-only',action='store_true');a=ap.parse_args()
 if a.parse:dump('source-decimals12.json',parse12(a.parse))
 z=json.load(open('source-decimals12.json'));c0,b0,A0=tuple(map(Q,z['c'])),tuple(map(Q,z['b'])),tuple(tuple(map(Q,r))for r in z['A'])
 f,c,b,pairs=clockweight12();dc=discrepancy(f,c,c0);db=discrepancy(f,b,b0)
 print('clock/weight discrepancies12',dc,db,'dimension',f.d,flush=True);assert max(dc,db)<1e-54
 if a.clocks_only:sys.exit(0)
 keys,Eq,meta=identify(f,c,b,A0,c0,b0,pairs=pairs,p=12);print('constraints',meta,flush=True)
 rows,free=eliminate(f,Eq,len(keys));meta['rank']=len(rows);meta['freeLocations']=[list(keys[j])for j in free];dump('linear-chart12.json',meta)
 print('final rank',len(rows),'free',[keys[j]for j in free],flush=True)
 if free:
  dump('linear-solution12.json',{'pivots':[[i,[[j,list(map(str,a))]for j,a in R.items()],list(map(str,y))]for i,R,y in rows],'free':free,'keys':keys})
  for j in free:print('free',keys[j],str(A0[keys[j][0]][keys[j][1]]))
  sys.exit(2)
 V=solve(f,rows,{});A=[[f.zero]*i for i in range(25)]
 for k,(i,j)in enumerate(keys):A[i][j]=V[k]
 T=(tuple(map(tuple,A)),b);assert clocks(f.r,T)==c
 err=discrepancy(f,[a for row in T[0]for a in row],[a for row in A0 for a in row]);print('max coefficient discrepancy12',err,flush=True)
 dump('feagin12-exact-tables.json',{'Feagin12':dict(order=12,family='Feagin',**mixed_store(f.r,T))})
 dump('reconstruction12.json',dict(sourceClockDiscrepancy=dc,sourceWeightDiscrepancy=db,sourceADiscrepancy=err,linearRank=len(rows),variables=len(keys)))
