"""Clock-free fifth-row gate: exact word model in both orientations, then complete residual algebra."""
from pathlib import Path
from flint import nmod_poly as F
import json,os,sys,re,ast
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));L=Path(os.environ.get('RK_RATIO_LEAN',str(R.parent/'lean/RKCert/ReviewedNative')))
sys.path.insert(0,str(R/'sdirk-eight-single-vertical-original-spectrum-native'))
from cells import mathdata,dense
m=mathdata(R/'sdirk-eight-nine-chain-one-sided-clock-eliminants-native',R/'sdirk-eight-nine-chain-single-vertical-unique-parameters')
P,g,v,a=(m[n]for n in ('P','G','V','A'));b=1+2*v-v**2;s=3*v-2;k=4*v-b*(2-v)
dq=4*(1+b)*s-2*(4+b)*k
q0=g*(b*(8*k-4*s-6*v*s)-dq)
def det(T):return T[0][0]*T[1][1]-T[0][1]*T[1][0]
def canonical(u,front):
 T,B,C=m['original'](u,front)
 if front:return T,B,C
 return tuple([[(1 if i==j else -1)*(Z[i][j] if jx!=2 else B[i][j]-Z[i][j])for j in (0,1)]for i in (0,1)]for jx,Z in enumerate((T,B,C)))
def obs(u,front):
 T,B,C=canonical(u,front);S=det(T);D=T[0][0]*B[0][1]-T[0][1]*B[0][0];N=D-(T[0][0]*C[0][1]-T[0][1]*C[0][0])
 assert all(k[2]==0 for z in (D,N)for k in z.d)
 G=-T[1][0]*(q0*D+dq*N)+6*b*k*T[0][0]*(N-a*D)
 assert max(j[2]for j in G.d)==max(j[2]for j in S.d)==1
 return G.slice_a(0)*S.slice_a(1)-G.slice_a(1)*S.slice_a(0),D
def phase(u,pr):
 z,den=obs(u,True);j,ld=obs(u,False);assert z==j and den==ld
 degree=max(j[1]for j in z.d);Pp=lambda x:F([int(i)%pr for i in x],pr)
 D=Pp(next(r['field'] for r in json.loads((R/'sdirk-eight-depth-nine-no-vertical-ends/controls.json').read_text())if r['kind']=='single'and r['u']==u))
 text=(L/f'SDIRK8SingleRatio{["One","Two"][u-1]}Relation.lean').read_text()
 def get(n):return Pp(ast.literal_eval(re.search('^def '+n+' : ZP := (.*)$',text,re.M)[1]))%D
 N=-get('ratioIntercept');W=get('ratioSlope')
 assert W.gcd(D)==1
 def value(f):
  # Literal-projective ratio evaluation, with no field root selection.
  z=Pp([]);arr=dense(f)
  for i,ls in enumerate(reversed(arr),1):z=(Pp(ls)*W.pow_mod(i,D)+N*z)%D
  return z
 assert value(z).gcd(D)==value(den).gcd(D)==1
 print('phase',u,'prime',pr,'S and gate affine in a, x numerator and denominator independent of a; eliminated gate degrees',max(j[0]for j in z.d),degree,'root-gcd',value(z).gcd(D))
if __name__=='__main__':
 for u in (1,2):
  for p in (1009,1013,1033):phase(u,p)
