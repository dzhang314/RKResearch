from bind_tie import build,moments,geometry
from interval import signs

if __name__=="__main__":
    geometry()
    r='9/16'
    moments(*build(r),r)
    assert signs()
    print("The same two true action functionals have uniform rank two on P2.")
    print("The last actual two contacts cannot be met by their common quadratic kernel.")
