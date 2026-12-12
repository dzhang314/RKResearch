
from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('R','v','W','N','P','m','e','d','a'))
R,v,W,N,P,m,e,d,a=C.gens()
M=N*P+m
F=R*M+W*N
wN=F-e-a*d-v*M
assert wN-N*W-(R-v)*N*P==m*(R-v)-e-a*d
assert F.compose(R,v,W,N,P,C.constant(0),e,d,a)==N*(R*P+W)
print('Exact raw-marker subtraction and degree-five quotient identity.')
