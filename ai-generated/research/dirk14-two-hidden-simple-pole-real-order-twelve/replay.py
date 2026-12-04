from twotable import *
from twoliteral import genexact,fifth
def run():
 E,d=genexact();out=[fifth(d,E(j))for j in range(2,63)];assert all(not a['disc']and not a['hp'][2]and not a['hw'][1]for a in out);print('cleared fifth-stage discriminant, exact tower:',len(out),'distinct rational inputs; polynomial degree <=46')
 h=table();g=h['h0'];q=g['U'](g['tau']);nz(q);print('genuine nonmultiple of f in the size-seven space, normalized residue numerator at the pole',q.str(12));original(h,12)
if __name__=='__main__':run()
