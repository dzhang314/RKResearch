from full import full
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):H=full()
c,b,a=map(H.get,('c','b','a'))
print('# Full quintic real twenty-stage order-thirteen DIRK. Row, c_i, b_i, A_i1 through A_ii, all outward enclosures.')
for i in range(20):print(i+1,*[t.str(17)for t in (c[i],b[i],*a[i][:i+1])],sep='\t')
