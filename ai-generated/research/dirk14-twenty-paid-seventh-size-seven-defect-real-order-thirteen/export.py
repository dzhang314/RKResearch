from varfull import sol
from contextlib import redirect_stdout
from io import StringIO
for case in range(2):
 with redirect_stdout(StringIO()):c,b,f,g,h,A,Q,delta=sol(case)
 print('# Representative',case,'(outward enclosures, not a definition by rounded coefficients).')
 print('# Row number, c_i, b_i, and A_i1 through A_ii, tab-separated.')
 for i in range(20):print(str(i+1),*[z.str(17)for z in [c[i],b[i],*A[i][:i+1]]],sep='	')
