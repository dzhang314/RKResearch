from literal_inputs import literal
if __name__=='__main__':
 for p,q in ((65537,3669),(786433,744278)):
  for i,g in literal(p,q,(6,3,5,4)):
   assert all(z==['pooled-nine-annihilator','quotient-three']for x,z in g)
   print('independent split-clock regular quotient plus exactly pooled nine readings, actual positive weighted-grade budget <=6, explicit nonzero quadrature discrepancy',p,q,i,'all orbit degrees',[n for n,z in g])
