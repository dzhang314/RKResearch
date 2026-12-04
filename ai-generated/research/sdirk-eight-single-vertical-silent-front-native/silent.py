"""Eliminate all three middle clocks in the silent seven-site nodal integral."""
from pathlib import Path
from flint import nmod_poly as F
import os,json,re,ast,sys
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));L=Path(os.environ.get('RK_RATIO_LEAN',str(R.parent/'lean/RKCert/ReviewedNative')))
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-original-spectrum-native'))
from cells import mathdata,dense
m=mathdata(R/'sdirk-eight-nine-chain-one-sided-clock-eliminants-native',R/'sdirk-eight-nine-chain-single-vertical-unique-parameters')
P,g,v,a=(m[n]for n in ('P','G','V','A'));one=P(1);zero=P(0)
def raw(u):
 T,B,C=m['original'](u,True);t0=T[0][0]
 row=lambda b:t0*b[1][0]-T[1][0]*b[0][0]
 col=lambda b:t0*b[0][1]-T[0][1]*b[0][0]
 cy,dy=row(C),row(B);cx,dx=col(C),col(B)
 assert max((z[2] for z in cy.d),default=0)<=1 and max(z[2]for z in dy.d)<=1
 assert max(z[2]for z in cx.d)==max(z[2]for z in dx.d)==0
 nodal=[one]
 for n,d in ((g*(2 if u==1 else 1),one),(cy,dy),(cx,dx),(1-a,one),
             (1-g*(1+2*v),one),(1-g*(1+v),one),(1-g,one)):
  nodal=[d*x-n*y for x,y in zip([zero]+nodal,nodal+[zero])]
 H=sum((840//(k+1)*p for k,p in enumerate(nodal)),zero)
 assert max(q[2]for q in H.d)<=2
 S=T[0][0]*T[1][1]-T[0][1]*T[1][0]
 S0,S1=S.slice_a(0),S.slice_a(1)
 part=lambda k:P({(i,j,0):c for (i,j,z),c in H.d.items()if z==k})
 out=S1*S1*part(0)-S0*S1*part(1)+S0*S0*part(2)
 return out
def check(u,z,p):
 deg=max(j[1]for j in z.d);fp=lambda x:F([int(i)%p for i in x],p)
 D=fp(next(r['field']for r in json.loads((R/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())if r['kind']=='single'and r['u']==u))
 text=(L/f'SDIRK8SingleRatio{["One","Two"][u-1]}Relation.lean').read_text()
 get=lambda n:fp(ast.literal_eval(re.search('^def '+n+' : ZP := (.*)$',text,re.M)[1]))%D
 N=-get('ratioIntercept');W=get('ratioSlope');h=fp([])
 for j,ls in enumerate(reversed(dense(z)),1):h=(fp(ls)*W.pow_mod(j,D)+N*h)%D
 assert h.gcd(D)==1
 print('phase',u,'prime',p,'seven-site nodal resultant bidegrees',max(j[0]for j in z.d),deg,'gcd 1 on whole diagonal algebra')
if __name__=='__main__':
 for u in (1,2):
  z=raw(u)
  for p in (1009,1013,1033):check(u,z,p)

def components(u):
 T,B,C=m['original'](u,True);t0=T[0][0]
 row=lambda b:t0*b[1][0]-T[1][0]*b[0][0]
 col=lambda b:t0*b[0][1]-T[0][1]*b[0][0]
 cy,dy=row(C),row(B);cx,dx=col(C),col(B)
 def read(w,i):
  if not w:return P(840//i)
  (n,d),*tail=w
  return d*read(tail,i+1)-n*read(tail,i)
 tail=[(g*(2 if u==1 else 1),one),(cx,dx),(1-g*(1+2*v),one),(1-g*(1+v),one),(1-g,one)]
 t1,t2,t3=ts=[read(tail,i)for i in (1,2,3)]
 d0,d1=dy.slice_a(0),dy.slice_a(1)
 c0,c1=cy.slice_a(0),cy.slice_a(1)
 Hs=[d0*(t3-t2)-c0*(t2-t1),d1*(t3-t2)+d0*t2-c1*(t2-t1)-c0*t1,d1*t2-c1*t1]
 S=t0*T[1][1]-T[0][1]*T[1][0]
 s,l=S.slice_a(0),S.slice_a(1)
 U=l*l*Hs[0]-s*l*Hs[1]+s*s*Hs[2]
 assert U==raw(u)
 return ts,Hs,U,l,dy,dx
