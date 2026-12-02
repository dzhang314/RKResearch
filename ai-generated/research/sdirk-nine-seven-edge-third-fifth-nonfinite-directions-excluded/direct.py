from antecedents import literal
if __name__=='__main__':
 for p,q in ((65537,3669),(786433,744278)):
  for i,f in literal(p,q,(7,8)):
   assert all(z==['quotient-three','z01-infinity']for _,z in f)
   print('literal chart p01=1; exactly one finite fourth, fifth four-column rank 3, its unique omitted homogeneous fourth has p01=0',p,q,i,'complete residue orbit degrees',[n for n,z in f])
