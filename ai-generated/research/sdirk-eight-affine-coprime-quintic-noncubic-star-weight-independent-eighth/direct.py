from prime import *
from literal import grids
from affine_receipts import finish
def run():
 labels,_,ex=originals();t19,a9,cross=labels
 for p,v,u in places:
  rows=grids(p,v,u);raw=mixture(rows,lambda x:x);ctx=rows[0][0].context();g=ctx.gen(0);den=g*spec(cross,p,u)*spec(t19,p,u);assert reduce(lambda a,b:a.gcd(b),raw)==den
  cs=[]
  for a,ng in zip(raw,(0,0,0,0,3,0,0,0,0,1)):
   q,r=divmod(a,den*g**ng);assert r.is_zero();cs.append(q)
  heightset(p,u,cs,labels);local(p,v,u,rows,cs,labels,ex)
 finish()
if __name__=='__main__':run()
