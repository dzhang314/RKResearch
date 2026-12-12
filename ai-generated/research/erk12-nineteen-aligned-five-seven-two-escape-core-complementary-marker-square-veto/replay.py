
from flint import fmpq_poly
X=fmpq_poly([0,1])
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
F=X*D
assert F.degree()==6 and (X*F).degree()==7 and (X*F)[7]==132
assert F(0)==0 and F(1)==1
print('The fixed terminal polynomial has degree six and X*F has degree-seven coefficient 132.')
