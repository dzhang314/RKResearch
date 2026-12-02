from literal import run
if __name__=='__main__':
 for p,q in ((65537,3669),(786433,744278)):
  for j,f in run(p,q,(10,13,9)):
   assert all(x==['quotient-three','quotient-three']for _,x in f);print('independent fully split literal nodes and four-coordinate quotient',p,q,j,'all orbit degrees',[n for n,x in f],'both affine fifth tests rank three')
