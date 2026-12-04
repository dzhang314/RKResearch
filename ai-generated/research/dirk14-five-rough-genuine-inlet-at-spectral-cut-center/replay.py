from fivegenuine import five_rows
from fivegeneric import real_square
from spectral9cert import get9,check,nz,dot,pp,pri,O,Z,add,mul
from pins import *
def replay():
    # Independently reapply the exact prior classifier to this new nine-dimensional center.
    d=pin('dirk14-three-rough-clock-classification-and-center-inlet-veto');sys.path.insert(0,str(d))
    import fixedroughveto as old
    old.center8=get9;old.fixed()
    p=five_rows();h=p['h12'];g=p['g0'];z=g['z'];pi=g['pi14'];v=g['v'];F=g['pc'];din=g['D'];pol=g['pure']
    for j,jj in enumerate(g['nodes']):
        nz(g['W'][j])
        for o in g['nodes'][:j]:nz(jj-o)
    for j in range(14):check([dot(g['W'],[t**j for t in g['nodes']])-O/(j+1)],'1e-80')
    K=pri(pi);K=add([pp(K,O)],K,-1);ks=g['se'][3]/nz(pp(F,v));nz(O+ks);d0=(K[-1]-ks*mul([v,-O],pi)[-1])/nz(pol[-1]);check(add(add(K,mul([v,-O],pi),-ks),pol,-d0),'1e-80')
    print('degree-thirteen scalar quadrature; spectral k, nonzero weights',ks.str(12),len(g['W']))
    real_square(h,pin('dirk14-eight-row-five-rough-moving-real-inlet'))
if __name__=='__main__':replay()
