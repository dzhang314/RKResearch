from eightfull import tableau
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):c,b,*v=tableau()
A=v[-2]
print('# Numerical display of real 20-stage order-13 DIRK tableau; each entry is an outward Arb enclosure.')
print('# Columns: one-based row, c_i, b_i, then A_i1 through A_ii, separated by tabs.')
for i in range(20):print(str(i+1),*[z.str(16)for z in [c[i],b[i],*A[i][:i+1]]],sep='\t')
