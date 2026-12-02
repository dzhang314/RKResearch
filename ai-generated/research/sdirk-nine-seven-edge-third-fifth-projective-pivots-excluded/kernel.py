from places import run
from receipt import material
n='SDIRK9ThirdFifthProjectivePivots'
if __name__=='__main__':
 g=[(p,[z[7]for v,fr in f for z in fr])for p,q in ((65537,3669),(786433,744278))for j,deg,f in run(p,q,(10,13,9))]
 material(n,'projectiveUnit',g)
