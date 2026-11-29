from blowups import *
if __name__=='__main__':
 for n,x in zip((6471,6564,1585,3170),(mirror(4)[:2],universal()[:2],midrows()[:2],geom()[:2])):
  assert total(*map(dz,x),k=65)==n;print('independently known original control',n,flush=True)
