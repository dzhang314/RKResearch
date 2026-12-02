from places import run
def certify(printed=True):
 out=[]
 for p,q in ((65537,3669),(786433,744278)):
  for j,deg,f in run(p,q,(10,13,9)):
   assert all(z[2]=='rank5'and z[3]==6 and z[6]=='minor_norm'and z[7]!=0 for _,fr in f for z in fr)
   if printed:print('complete homogeneous fourth pencil',p,q,'input factor',j,'degree',deg,'residue degrees',[v for v,fr in f],'all branches ordered labels/minor norms',[[z[0]+':'+str(z[7])for z in fr]for v,fr in f])
   out+= [(p,z[7])for v,fr in f for z in fr]
 return out
if __name__=='__main__':certify()
