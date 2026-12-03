"""Generate original nine-clock affine mass/mark calibration inputs.  Every equality
is paired with an exact integer polynomial multiple in the full original algebra."""
from pathlib import Path
import argparse,importlib.util,math,sys
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
ck=r.parent/'sdirk-eight-nine-chain-lost-physical-clocks-native/generate.py'
spec=importlib.util.spec_from_file_location('nine_clock_source',ck)
clock=importlib.util.module_from_spec(spec);spec.loader.exec_module(clock)
def moments(C,data):
 x=C.x;A=list(map(C.cell,data['clock']));cs=A[:4]+A[5:];one=C.E(1);den=[math.prod((cs[i]-cs[j]for j in range(9)if i!=j),start=one)for i in range(9)]
 w=list(map(C.cell,data['mass']));H=[list(map(C.cell,q))for q in data['H']]
 b0=[m/d for m,d in zip(w,den)];b1=[one/d for d in den]
 h0=[v[0]/d for v,d in zip(H,den)];h1=[v[1]/d for v,d in zip(H,den)]
 return cs,[b0,b1,h0,h1]
def emit(data,out,force):
 C=clock.Chart(data);d=C.d;x=C.x;tag=C.tag
 cs,v=moments(C,data);legs=['wZero','wSlope','hZero','hSlope'];pre='SDIRK8NineFit'+tag
 one=C.integer(1);zero=C.integer(0);G=C.atom('(castP [0,1])',1,[0,1],0)
 ts=[[C.ext(f'({leg} {i})',vv)for i,vv in enumerate(vec)]for leg,vec in zip(legs,v)]
 sites=[C.ext(f'(sites {j})',vv)for j,vv in enumerate(cs)]
 stocks=[[C.ext(f'(cpow {j} {i})',v**j)for i,v in enumerate(cs)]for j in range(9)]
 sizes=[];stats=[];files=[]
 def write(name,s):
  fp=out/(name+'.lean');s=s.strip()+'\n'
  if force:out.mkdir(parents=True,exist_ok=True);fp.write_text(s)
  else:assert fp.read_text()==s,fp
  files.append(name);sizes.append(len(s.encode()))
 def ck(n,l,r,pairs,idx=''):
  s,bs=C.checks(n,l,r,pairs,idx);stats.append((n,*bs));return s
 def save(n,imports,text):write(pre+n,C.prefix(imports)+text+C.tail())
 dataN=pre+'Data';powN=pre+'Powers';earlyN=pre+'Early'
 save('Data',['SDIRK8NineClock'+tag+'Physical','SDIRK8NinePackedMomentReads'],
    '\n'.join(C.table(k,a)for k,a in zip(legs,ts)))
 save('Powers',[dataN],'\n'.join(C.table('cPow'+str(i),stocks[i])for i in range(2,9))+
    '\ndef cpow (k : ℕ) : Fin 9→Form:=\n  match k with\n  | 0=>fun _=>castP [1]\n  | 1=>sites\n'+
    ''.join(f'  | {i}=>cPow{i}\n'for i in range(2,8))+'  | _=>cPow8\n')
 for k in range(8):
  row=ck(f'power_step_{k}',f'(prod law (cpow {k} i) (sites i))',f'(cpow {k+1} i)',[(u*s,v)for u,s,v in zip(stocks[k],sites,stocks[k+1])],'(i : Fin 9) ')
  save('Step'+str(k),[powN],row)
 names=[]
 for k in range(9):
  rows=''
  for j,leg in enumerate(legs):
   if j>=2 and k>=6:continue
   # Right-associated nine-term rational sum, matching massSum.
   value=zero
   for a,b in reversed(list(zip(ts[j],stocks[k]))):value=(a*b)+value
   target=C.rational(1,k+1)if j==0 else C.integer(int(j==1 and k==8))
   tor=f'(integral {k})'if j==0 else f'(castP [{int(j==1 and k==8)}])'
   rows+=ck(f'{leg}_moment_{k}',f'(massSum 9 (fun i=>prod law ({leg} i) (cpow {k} i)))',tor,[(value,target)])+'\n'
  save('Moment'+str(k),[powN],rows)
 rep=2-x;early=[j for j in range(4)if j!=rep];fac=[(G*G).scale(1+j*x*(2-x))for j in range(9)]
 row=''
 for j in early:
  for b,h in [(0,2),(1,3)]:
   row+=ck(f'{legs[h]}_known_{j}',f'(prod law (openForm law {x} {j}) ({legs[b]} {j}))',f'({legs[h]} {j})',[(fac[j]*ts[b][j],ts[h][j])])+'\n'
 save('Early',[dataN],row)
 print('phase',x,'degree',d,': 36 affine representatives, 63 nontrivial stored powers, 72 transition, 30 moment and 6 original weighted-opening checks; bytes',sum(sizes),'max bits/slots',max(t[1]for t in stats),max(t[2]for t in stats))
 if force and len(sys.argv)>3 and '--details' in sys.argv:print('all bounds:',stats)
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);ap.add_argument('--details',action='store_true');a=ap.parse_args()
 for data in clock.inputs():emit(data,a.out or src,a.out is not None)
