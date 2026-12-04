from certificate import verify
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):c,b,A=verify()
print('# Twenty-stage DIRK, order eleven; outward enclosures. Row, c_i, b_i, then A_i1 through A_ii.')
for i in range(20):print(i+1,*[z.str(16)for z in (c[i],b[i],*A[i][:i+1])],sep='\t')
