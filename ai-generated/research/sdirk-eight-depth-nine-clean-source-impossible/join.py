"""Compare every residual base field to its original sextic section; retain the unproved 1009 crossing."""
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;inc=D.parent/'sdirk-eight-depth-nine-source-projective-singular-residue-cuts';full=json.loads((inc/'controls.json').read_text());sects=json.loads((D/'controls.json').read_text())
for q in full:
 p=q['p'];actual={(tuple(h['f']),h['v'])for h in q['left']};known={(tuple(h['f']),s['c'])for s in sects for h in s['sections']if h['p']==p};assert known<=actual and sum((len(f)-1)for f,c in known)==9
 if p==1031:assert known==actual;print('1031,u=559: all nine remaining geometric reductions are exactly the three original smooth sextic sections, hence no genuine lift')
 else:assert actual-known=={((413,1),1)};print('1009,u=440: nine smooth reductions checked; the additional (g=596,V=1) crossing is retained and never used to finish')
