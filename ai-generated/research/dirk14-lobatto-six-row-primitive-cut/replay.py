from pathlib import Path
import sys,os,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
p0=base/'dirk14-sixteen-mark-square-factor-and-lobatto-rigidity'
assert hashlib.sha256((p0/'SHA256SUMS').read_bytes()).hexdigest()=='25d4b5cbf820db53654ca530ac6a3574a02c1dac0d4f19a372acba7b1345c1e9'
for ent in (p0/'SHA256SUMS').read_text().splitlines():
 h,n=ent.split();assert hashlib.sha256((p0/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p0))
from curves import *
def zcheck(t,rad='1e-140'):
 assert 0 in t and abs(t)<A(rad),t
vals=[]
for sc in gl:
 pm,qm=curve(sc);k=(X-1)*pm;v=(X-1)*qm;ps=X*(X-sc);ip=ps.integral()
 cs=[Z,sc*u,sc*(1-u),sc*u,sc,sc]
 f=[w*sc**4 for w in oldmark];h=[Z,sc**3*h2,Z,Z,Z,Z]
 q=(X-sc)*fit0(cs[2:4],[-x/nz(z) for x,z in zip(cs[2:4],f[2:4])])
 a=-(ps(cs[1])+f[1]*q(cs[1]))/nz(h[1])
 for x,z,y in zip(cs,f,h):zcheck(ps(x)+z*q(x)+a*y)
 assert q.degree()<=2 and k.degree()==6 and v.degree()==3
 zcheck(ip(sc)+sc**3/6)
 for x in (c for c in gl if 0 not in c-sc):zcheck(k(x))
 zcheck(k(O));zcheck(ip(Z));nz(k(sc))
 wt=H_0(sc)/nz(T0.derivative()(sc));assert wt>A('0.105')
 direct=(k*ip).integral()(O);zcheck(direct-wt*k(sc)*ip(sc))
 assert abs(direct)>A('0.00089190');vals.append('+'if direct>0 else '-')
assert vals==['-','+','-','+','-','+']
print('size-seven formal input: physical coordinates 1-6 vanish on every one of the six possible Lobatto scales; exact primitive at s equals -s^3/6')
print('six scalar discrepancies, independently integrated and evaluated by the one surviving Lobatto weight: signs - + - + - +, magnitudes >0.00089190')
print('the causal contradiction requires no later clock, row formula, chronological case split, or restriction of a stage-seven/eight construction')
