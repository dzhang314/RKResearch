from qrepair import repaired
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):H=repaired()
c,b,a=map(H.get,('c','b','a'))
print('# Actual quintic 20-stage order-twelve DIRK. Outward enclosures: row, c_i, b_i, A_i1 through A_ii.')
for i in range(20):print(i+1,*[v.str(16)for v in (c[i],b[i],*a[i][:i+1])],sep='\t')
