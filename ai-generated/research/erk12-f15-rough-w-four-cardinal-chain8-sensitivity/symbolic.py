from sympy import Rational as Q,expand,symbols
h,e,z,k,byh,bye,byz,cz,cc,bc,rz,py0,py1,py2,py3=symbols(
    "h e z k byh bye byz cz cc bc rz py0 py1 py2 py3")
# Actual B mass at frequencies h,e,z, with B(L0)=B(L1)=0.
hh=byh; ee=bye; zz=byz
q=[py0,py1,py2,py3]
L=[q[i]-h**i*hh-e**i*ee-z**i*zz for i in range(4)]
R0=q[2]-(h+e)*q[1]+h*e*q[0]
R1=q[3]-(h+e)*q[2]+h*e*q[1]
assert expand(L[2]-(h+e)*L[1]+h*e*L[0]-R0+zz*(z-h)*(z-e))==0
assert expand(L[3]-(h+e)*L[2]+h*e*L[1]-R1+z*zz*(z-h)*(z-e))==0
assert expand((h+e+k)*(R0-zz*(z-h)*(z-e))+R1-z*zz*(z-h)*(z-e)
              -R1-(h+e+k)*R0+(z+h+e+k)*zz*(z-h)*(z-e))==0
# Actual chain8 source as opposed to the leading normalization:
p8,B_hi,Q0,Q1,t=symbols("p8 B_hi Q0 Q1 t")
assert expand((p8*B_hi+p8*(Q0/9-t*Q1))-p8*(B_hi+Q0/9-t*Q1))==0
print("exact tap-frequency annihilation identity for the original E2 read")
