from g_contact import certify,g_residual
from tail_algebra import exact

if __name__=="__main__":
    exact()
    C,r,x,T=certify()
    K,H,ordinary,data=T
    y,z=[(K.O+w)/2 for w in ordinary[-1:-3:-1]]
    assert (y*y+z*z-6*y*z).v>0
    raw=g_residual(K,ordinary,data)
    assert raw.v<0
    print("Original strict double-h obstruction on the four-root cube; the last two clocks also violate the universal regular width condition.",
          raw.v.str(15,radius=False),flush=True)
