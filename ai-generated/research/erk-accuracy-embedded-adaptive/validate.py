"""Selected independent-precision same-grid replays of adaptive endpoints."""
from pair import *
from adaptive import execute,replay
def hpgrid(P,T,m,g,bits):
 r=T.cast(bits);unit=Q(m['T'])/2**20
 with G.context(precision=bits):
  y=tuple(G.mpfr(Q(a))for a in m['frozenStates'][0])
  for h in g:y=primary(P,r,y,G.mpfr(unit*h),T.fsal)
 return y
def main():
 out={};count=complete=0;maxrep=refrel=0.
 for m in MODELS:
  i=m['index'];d=m['physicalDimension'];P=Program(m);r=gzread(BASE/f'reference-{i:02d}.json.gz')['adaptiveEndpoint'];x=tuple(map(Q,r['endpoint']))
  F=gzread(BASE/f'adapt-{i:02d}.json.gz')['rows'];C={} 
  for q in DES['localPrecisions']:
   with G.context(precision=q):
    assert all(Q(G.mpfr(Q(a)))==Q(a)for z in m['frozenStates']for a in z)
    assert all(Q(G.mpfr(Q(h)))==Q(h)for h in m['localHs'])
  for v in F:
   if v['status']=='complete':
    e=v['errorLog2RMS']['truncation']
    assert e is not None
    refrel=max(refrel,r['radiusFloat']/2**e)
  for n in ('Dormand-Prince 54','DVERK 65','Fehlberg 87'):
   T=Pair(TABLES[n]);H=T.cast(HP)
   for q0,ks in DES['precisionToleranceExponents'].items():
    q=int(q0);k=max(ks);U=Pair(TABLES[n],q);A=U.cast(q);W=U.cast(HP)
    for e in DES['estimatorVariants']:
     count+=1;y,g,v=execute(P,U,A,m,q,2.**-k,e)
     z=next(v0 for v0 in F if (v0['method'],v0['precision'],v0['toleranceExponent'],v0['estimator'])==(n,q,k,e))
     for key,val in v.items():assert z[key]==val,(m['id'],n,q,k,e,key,z[key],val)
     if v['status']!='complete':continue
     complete+=1
     assert z['meshSHA256']==hashlib.sha256(','.join(map(str,g)).encode()).hexdigest()
     V=replay(P,T,H,m,g);a=hpgrid(P,T,m,g,576);B=replay(P,U,W,m,g);b=hpgrid(P,U,m,g,576)
     with G.context(precision=576):
      x0=tuple(map(G.mpfr,x));y0=tuple(map(G.mpfr,y));tr=norm(sub(a,x0),d)
      err=max(norm(sub(V,a),d),norm(sub(B,b),d))/tr
      maxrep=max(maxrep,float(err));assert err< G.exp2(-220),(m['id'],n,q,e,err)
      ch={'truncation':lognorm(sub(V,x0),d),'storage':lognorm(sub(B,V),d),'arithmetic':lognorm(sub(y0,B),d),'total':lognorm(sub(y0,x0),d)}
      assert ch==z['errorLog2RMS'],(m['id'],n,q,e,ch,z['errorLog2RMS'])
     C[n+':'+q0+':'+e]=float(err)
  out[m['id']]=C;print(m['id'],'selected completed',len(C),'max relative',max(C.values()),flush=True)
 assert refrel<1e-6
 dump(BASE/'validation.json',{'attemptReplays':count,'completed576BitReplays':complete,'max448Vs576OverIdealTruncation':maxrep,
     'maxCertifiedEndpointRadiusOverIdealTruncationAll':refrel,'byModel':out})
 print('adaptive replay',count,complete,'HP drift normalized by defect',maxrep,'reference ratio all',refrel)
if __name__=='__main__':main()
