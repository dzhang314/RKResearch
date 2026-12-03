"""Normalize the two original square quintics and their Bézout cofactors by
a product of actual clock gaps only. Generate exact seven- and ten-point
polynomial tests on the complete original two-coordinate algebra."""
from pathlib import Path
import argparse,importlib.util,math
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
sp=importlib.util.spec_from_file_location('native_affine_fit',r.parent/'sdirk-eight-nine-chain-nine-affine-calibration-native/generate.py')
fit=importlib.util.module_from_spec(sp);sp.loader.exec_module(fit)
def emit(data,out,force):
 C=fit.clock.Chart(data);cs,vec=fit.moments(C,data);tag=C.tag;x=C.x;rep=2-x;arr=list(range(4,9));pre='SDIRK8NineQuint'+tag
 gates=[];stats=[];sizes=[]
 def ck(n,l,r,pairs,idx=''):
  s,bs=C.checks(n,l,r,pairs,idx);stats.append((n,*bs));return s
 def save(name,parents,body):
  p=out/(pre+name+'.lean');a=(C.prefix(parents)+body+C.tail()).strip()+'\n';sizes.append(len(a.encode()))
  if force:out.mkdir(parents=True,exist_ok=True);p.write_text(a)
  else:assert p.read_text()==a,p
 def table(n,seq):return [C.ext('('+n+' '+str(i)+')',v)for i,v in enumerate(seq)]
 def powers(c,k):
  a=C.integer(1)
  for _ in range(k):a=a*c
  return a
 def vector(p,t):
  v=C.integer(0)
  for i in reversed(range(len(p))):v=p[i].scale(t**i)+v
  return v
 one=C.E(1);den=[math.prod((cs[i]-cs[j]for j in range(9)if i!=j),start=one)for i in range(9)];norm=math.prod([den[i]for i in arr],start=one)
 csx=table('sites',cs);g=C.atom('(castP [0,1])',1,[0,1],0);G=g.value()
 waves=[table(s,v)for s,v in zip(['wZero','wSlope','hZero','hSlope'],vec)]
 sq=[table('quint'+str(k),[C.cell(s)/norm for s in p])for k,p in enumerate(data['square'])]
 bz=[table('bez'+str(k),[C.cell(s)*norm for s in p])for k,p in enumerate(data['bez'])]
 em=[(g*g).scale(1+i*x*(2-x))for i in range(9)]
 fac=[table('mult'+str(k),[(ci-cs[rep])*ci**k*(1 if i in arr else (G*G*(1+i*x*(2-x)))**2)for i,ci in enumerate(cs)])for k in range(2)]
 head='SDIRK8NineFit'+tag+'Calibrated';nn=pre+'Data'
 save('Data',[head,'SDIRK8NineSquareSampleForms'],'\n'.join(C.table(n+str(k),t)for n,v in [('mult',fac),('quint',sq)]for k,t in enumerate(v)))
 for k in range(2):save('BezData'+str(k),[nn],C.table('bez'+str(k),bz[k]))
 for k,powk in enumerate(fac):
  originals=[((c-csx[rep])*powers(c,k))*(C.integer(1)if i in arr else powers(em[i],2))for i,c in enumerate(csx)]
  row=ck(f'mult_{k}',f'(multForm law {x} {rep} sites {k} i)',f'(mult{k} i)',list(zip(originals,powk)),'(i : Fin 9) ')
  save('Multiplier'+str(k),[nn],row)
  for t in range(7):
   w=[a+b.scale(t)for a,b in zip(*waves[:2])];h=[a+b.scale(t)for a,b in zip(*waves[2:])]
   terms=[]
   for i in range(9):
    r0=([w[i]]+[w[j]for j in arr])if i<4 else([h[i],h[i]]+[w[j]for j in arr if i!=j])
    terms.append(powk[i]*C.product(r0))
   val=C.integer(0)
   for v in reversed(terms):val=v+val
   tar=vector(sq[k],t);assert val.value()==tar.value()
   row=ck(f'square_{k}_{t}',f'(sampleSum law mult{k} wZero wSlope hZero hSlope {t})',f'(vectorSample quint{k} {t})',[(val,tar)])
   save(f'Sample{k}{t}',[nn],row)
 for t in range(10):
  sum2=vector(bz[0],t)*vector(sq[0],t)+vector(bz[1],t)*vector(sq[1],t);assert sum2.value()==one
  row=ck(f'unit_{t}',f'(twoProducts law bez0 bez1 quint0 quint1 {t})','(castP [1])',[(sum2,C.integer(1))])
  save('Unit'+str(t),[pre+'BezData0',pre+'BezData1'],row)
 # Separate direct coefficient-side convolution check, from the original archive
 # rather than any particular value of the free residual.
 for n in range(10):
  assert sum((bz[k][i].value()*sq[k][j].value()for k in (0,1)for i in range(5)for j in range(6)if i+j==n),C.E(0))==(1 if n==0 else 0)
 print('phase',x,'degree',C.d,': 18 literal multipliers, 14 complete six-factor sum samples and 10 uncompressed Bezout samples; normalized 10-term convolution = 1; native source bytes',sum(sizes),'max packed bits, quotient slots',max(t[1]for t in stats),max(t[2]for t in stats))
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path);a=ap.parse_args()
 for case in fit.clock.inputs():emit(case,a.out or src,a.out is not None)
