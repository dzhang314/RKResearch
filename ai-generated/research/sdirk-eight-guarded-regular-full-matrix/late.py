"""Guarded fifth-row gates. Prior normalizations come from the certified
first-four-row input data, not from any numerical reconstruction."""
from pathlib import Path
import os,sys
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
sys.path.insert(0,os.environ.get('RK_EARLY_GUARD_SCRIPT',str(R/'sdirk-eight-guarded-regular-early-rows')))
import rows as G
nodes=[
 ('y','x-g',None),('diff','x-a',None),('r','0-(hop+a*mark)',None),
 ('cu','2*((1+beta)*y-beta*g)',None),('cv','(0-3)*beta',None),
 ('hu','r*(feed*y-slope*t)+w*feed*diff',None),('hv','r*(slope-2*feed)',None),
 ('det','cu*hv-cv*hu',None),('fy','y*(beta*(g*g)-g*g-2*g*y+y*y)',None),('rhsBase','w*diff*slope',None),('rhs','rhsBase*(y-t)*y',None),
 ('u5','fy*hv-cv*rhs','det'),('v5','cu*rhs-hu*fy','det'),
 ('head','(g*g*g)*(slope*(h-t)*h-feed*(t*m31+2*t*m32))',None),
 ('next','(g*g*g)*(slope*(v5-t*u5)-feed*(2*v5-y*u5))',None),
 ('m43','next','head'),('m42','v5-t*u5-h*(h-t)*m43','2*(t*t)'),
 ('m41','u5-2*t*m42-h*m43','t'),('m40','y-m41-m42-m43',None)]
def create(dest):
 G.generic(dest,nodes,'Late')
 for u in (1,2):
  nn=['One','Two'][u-1]
  extra={k:('RegularRows.'+k+'Res',G.guard/f'SDIRK8Guarded{nn}RegularData.lean',k+'Res') for k,_,_ in G.nodes0}
  G.generate(dest,u,nodes,section='Late',extra=extra)
if __name__=='__main__':create(Path(sys.argv[1]))
