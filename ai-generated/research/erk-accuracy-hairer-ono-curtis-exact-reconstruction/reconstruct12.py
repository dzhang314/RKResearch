"""Recover exact Ono's published 25-stage order-twelve chart."""
from reconstruct import *
from feagin12 import fourth
def parse12(path,id='Ono12',s=25):
 raw=path.read_text();v=raw.split('function construct'+id+'(')[1].split('\nend\n')[0]
 d={}
 for k,x,y,val in re.findall(r'(A|c|α)\[(\d+)(?:,\s*(\d+))?\]\s*=\s*convert\(\s*T,\s*big"([^"]+)"\s*\)',v):
  d[k,int(x)-1,int(y)-1 if y else -1]=Q(val.replace('-.','-0.'))
 c=tuple(d.get(('c',i,-1),Q(0))for i in range(s));b=tuple(d.get(('α',i,-1),Q(0))for i in range(s));A=tuple(tuple(d.get(('A',i,j),Q(0))for j in range(i))for i in range(s))
 assert max(abs(sum(row)-x)for row,x in zip(A,c))<Q(1,10**70)
 assert abs(sum(b)-1)<Q(1,10**70)
 return dict(c=list(map(str,c)),b=list(map(str,b)),A=[list(map(str,r))for r in A],sourceSha256=sha(path))
def clocks12(z):
 r,x=lobatto(12);f=F(r.r)
 # Primary Ono 2006, §2; free rational clocks deduced directly from
 # archived high-precision mathematical entries.
 c1,c5,c8,c9=(f.c(Q(a))for a in ('1/4','1/6','1/5','1/3'))
 c2=f.scale(f.add(f.scale(c5,2),f.one),Q(1,3));c3=f.scale(c2,Q(3,2))
 c4=f.mul(c5,f.div(f.sub(f.scale(c3,4),f.scale(c5,3)),f.sub(f.scale(c3,6),f.scale(c5,4))))
 v=f.sub(f.one,c5);w=f.sub(f.one,c8)
 t=f.mul(w,f.div(f.sub(f.scale(v,4),f.scale(w,3)),f.sub(f.scale(v,6),f.scale(w,4))))
 c6=f.sub(f.one,t);c7=third(f,c5,c6,c8)
 c10=f.sub(f.one,third(f,f.sub(f.one,c8),f.sub(f.one,c9),x[1]))
 c11=fourth(f,c8,c9,c10,x[1])
 c=(f.zero,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,*x[1:6],c10,c9,c8,c6,c5,c2,c1,f.one)
 assert len(c)==25
 w=tuple(f.pint(P,f.zero,f.one)for P in f.cardinal(x));b=[f.zero]*25
 for i,j in zip((0,12,13,14,15,16,24),range(7)):b[i]=w[j]
 pairs=[(1,23),(2,22),(5,21),(6,20),(8,19),(9,18),(10,17)]
 for (i,j),v in zip(pairs,(-11,-17,-19,-21,-23,-27,-29)):b[i]=f.c(Q(v,100));b[j]=f.c(Q(-v,100))
 b=tuple(b)
 assert all(f.dot(b,[f.power(a,k)for a in c])==f.c(Q(1,k+1))for k in range(12))
 return f,c,b,pairs
def rec12(z):
 f,c,b,pairs=clocks12(z)
 c0,b0,T0=tuple(map(Q,z['c'])),tuple(map(Q,z['b'])),tuple(tuple(map(Q,r))for r in z['A'])
 dc,db=discrepancy(f,c,c0),discrepancy(f,b,b0);print('Ono12 clock/b discrepancies',dc,db,flush=True);assert max(dc,db)<1e-75
 keys,Eq,meta=identify(f,c,b,T0,c0,b0,pairs=pairs,p=12)
 print('Ono12 equations/vars',len(Eq),len(keys),flush=True)
 rows,free=eliminate(f,Eq,len(keys));print('Ono12 rank',len(rows),'free',[keys[j]for j in free],flush=True)
 freevalues={j:rational_near(T0[keys[j][0]][keys[j][1]])for j in free}
 V=solve(f,rows,{j:f.c(v)for j,v in freevalues.items()})
 A=[[f.zero]*i for i in range(25)]
 for k,(i,j)in enumerate(keys):A[i][j]=V[k]
 T=tuple(map(tuple,A)),b;assert clocks(f.r,T)==c
 e=discrepancy(f,[a for row in T[0]for a in row],[a for row in T0 for a in row]);print('Ono12 max A discrepancy',e,flush=True);assert e<1e-15
 outname='Ono12'if max(e,dc,db)<1e-75 else 'Ono12-nearby'
 data=dict(order=12,family='Hairer-Ono',**store(f.r,T))
 meta.update(rank=len(rows),freeLocations=[keys[j]for j in free])
 rep={'rank':len(rows),'variables':len(keys),'cDiscrepancy':dc,'bDiscrepancy':db,'aDiscrepancy':e,'freeRationalEntries':[[keys[j],str(v)]for j,v in freevalues.items()],'freeClocks':{'1':'1/4','5':'1/6','8':'1/5','9':'1/3'}}
 dump('exact-tables12.json',{outname:data});dump('linear-charts12.json',{outname:meta});dump('reconstruction12.json',{outname:rep})
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--parse',type=Path);a=ap.parse_args()
 if a.parse:dump('source-decimals12.json',parse12(a.parse))
 rec12(json.load(open('source-decimals12.json')))
