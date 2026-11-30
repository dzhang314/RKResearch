"""Marked early double: only physical stage 2 is asserted by this entry point."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-seven-ordinary-separate-eighth-no-fourth-double'))
from marked import *
INDEX=0
DEGSPEG={'alternate':(211,0,0,211),'cubic':(355,0,20,275),'arithmetic':(1202,0,0,1202)}
def check(law,p,v,u):return verify4(law,p,v,u,i=INDEX,expected=DEGSPEG[law])
