from certify import *
import wordgeometry
r=solve(wordgeometry);assert r==json.loads((D/'controls.json').read_text())
print('independent literal rooted scalar words, ordinary-power homogeneous nodal products and ordered pivot residues agree on every excluded field')
