"""All homogeneous original fourths and all normalized cross-cut directions; no inference from a residue-only rank."""
from pathlib import Path
import sys,json,os
from collections import Counter
D=Path(__file__).resolve().parent;REG=D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts';sys.path.insert(0,str(REG))
from places import points,F,PR
import geometry as primary
def det(L):return L[0][0]*L[1][1]-L[0][1]*L[1][0]
def biforms(alg,g,u,v,K):
 v4=[]
 for a,d in [(0,0),(1,0),(0,1),(1,1)]:
  b,k,t=alg.matrices(g,u,v,(K(a),K(1)),(K(d),K(1)))
  v4.append([det(t)]+[det([[M[i][j]+t[i][j]for j in [0,1]]for i in [0,1]])-det(M)-det(t)for M in [b,k]])
 return [[a,b-a,c-a,d-c-b+a]for a,b,c,d in zip(*v4)]
def all_pairs(K,B):
 P=PR(K);X=P.gen();one=P(1);rr=[(c0+c1*X,c2+c3*X)for c0,c1,c2,c3 in B];from functools import reduce
 H=reduce(lambda f,g:f.gcd(g),[a*d-b*c for i,(a,b)in enumerate(rr)for c,d in rr[i+1:]])
 assert not H.is_zero(),'a positive-dimensional solution set would need separate treatment'
 out=[]
 for ff in [f for f,m in H.factor()[1]]+[None]:
  m=(lambda z:z%ff)if ff is not None else(lambda z:z);A=(X,one)if ff is not None else(one,P(0));eq=[(m(c0*A[1]+c1*A[0]),m(c2*A[1]+c3*A[0]))for c0,c1,c2,c3 in B]
  if any(not m(a*h-b*z).is_zero()for i,(a,b)in enumerate(eq)for z,h in eq[i+1:]):continue
  r=next(((a,b)for a,b in eq if not a.is_zero()or not b.is_zero()),None);assert r is not None,'entire d-line would need separate treatment';D=(-r[0],r[1]);assert all(m(a*D[1]+b*D[0]).is_zero()for a,b in eq);out.append((A,D,ff))
 return out
def record(vec,ff,K,f,phase,gflag,label):
 assert vec is not None and any(not z.is_zero()for z in vec)
 j=next(i for i,z in enumerate(vec)if not z.is_zero());v=vec[j]
 assert ff is None or (ff.degree() in (1,2) and ff.leading_coefficient()==1 and v.degree()<ff.degree());w=v[0] if ff is None or ff.degree()==1 else v[0]**2-ff[1]*v[0]*v[1]+ff[0]*v[1]**2;assert not w.is_zero()
 phase.append(dict(f=list(map(int,f)),w=list(map(int,w.to_list())),i=j,extension=ff.degree()if ff is not None else 1,which=label))
def projective_T(alg,g,u,v,A,D,K):
 B,L,T=alg.matrices(g,u,v,A,D);assert all(z.is_zero()for row in T for z in row)
 # Unknown genuine projective T has order x=(x1:x0), y=(y1:y0).
 rows=[[M[1][1],-M[0][1],-M[1][0],M[0][0]]for M in [B,L]];dd=all_pairs(K,rows);assert dd;out=[];P=PR(K)
 for x,y,ff in dd:
  m=(lambda w:w%ff)if ff is not None else(lambda w:w);tt=[[m(a*b)for b in [y[1],y[0]]]for a in [x[1],x[0]]];bb=[[P(z)for z in r]for r in B];ll=[[P(z)for z in r]for r in L];a=tuple(P(w)for w in A);d=tuple(P(w)for w in D)
  vec=alg.result(pcur,P(g),u,P(v),a,d,red=m,custom=(bb,ll,tt));out.append((vec,ff))
 return out
def work(alg):
 global pcur
 out=[]
 for phase in json.loads((REG/'places.json').read_text()):
  cnt=Counter();proof=[];left=[]
  for p,u,f,K,g,v,co,M,ms in points(phase):
   pcur=p;P=PR(K);V=P.gen();vert=next((t for t in [0,1,2]if v==t),None);rank3=any(not a.is_zero()for a in co)
   if rank3 and vert is None:cnt['prior rank three']+=f.degree();continue
   if vert is not None:
    mult=[3,2,1][vert];vs=[]
    for z,e in zip(ms,[10,10,10,6]):
     qq,rr=divmod(z,(V-vert)**(mult*e));assert rr.is_zero();vs.append(P(qq(v)))
    if any(not z.is_zero()for z in vs):
     record(vs,None,K,f,proof,1,'vertical');cnt['vertical excluded']+=f.degree();continue
    assert not rank3;left.append(dict(f=list(map(int,f)),v=vert));cnt['vertical retained']+=f.degree();continue
   bb=biforms(alg,g,u,v,K);assert bb==M;fr=all_pairs(K,bb);assert fr;sc=False
   for A,D0,ff in fr:
    m=(lambda w:w%ff)if ff is not None else(lambda w:w);vec=alg.result(p,P(g),u,P(v),A,D0,red=m)
    if vec is not None and any(not z.is_zero()for z in vec):record(vec,ff,K,f,proof,1,'fourth');continue
    # No method is rejected because a pivot is zero. Here the complete unsolved
    # fourth fibre is a single rational point; the entire T vanishes before projectivizing.
    assert len(fr)==1 and ff is not None and ff.degree()==1;ac=tuple(m(a)[0]for a in A);dc=tuple(m(a)[0]for a in D0)
    for vec,ell in projective_T(alg,g,u,v,ac,dc,K):record(vec,ell,K,f,proof,1,'limiting T')
    sc=True
   cnt['limiting T'if sc else 'ordinary singular']+=f.degree()
  assert sum(cnt.values())==len(phase['radical'])-1 and cnt['prior rank three']==328 and cnt['limiting T']==42
  assert cnt['vertical retained']==(10 if phase['p']==1009 else 9)and cnt['ordinary singular']==(179 if phase['p']==1009 else 180)
  print('whole place',phase['p'],phase['u'],'prior/vertical/singular/limiting-T/remaining geometric sizes',*[cnt[k]for k in ['prior rank three','vertical excluded','ordinary singular','limiting T','vertical retained']])
  out.append(dict(p=phase['p'],u=phase['u'],counts=cnt,proof=proof,left=left))
 return out
if __name__=='__main__':
 z=json.dumps(work(primary),sort_keys=True,separators=(',',':'))+'\n'
 if os.getenv('RK8_EMIT')=='1':(D/'controls.json').write_text(z)
 else:assert (D/'controls.json').read_text()==z
