"""Read the literal late-clock data; construct an original-field seven-site norm and its inverse."""
from ast import literal_eval
from pathlib import Path
import math,re,sys,hashlib
from flint import fmpq_poly as Q,fmpz_poly as Z
def polys(root):
    cp=(root/'SDIRK8FortyTwoClockData.lean').read_text();dp=(root/'SDIRK8DepthSevenRealDiagonals.lean').read_text()
    D=Z(literal_eval(re.search(r'def d42 : List Int := (\[[^\n]+\])',dp).group(1)));S=int(re.search(r'def carrierScale : ℤ := (\d+)',cp).group(1))
    clocks=[Z(literal_eval(x)) for x in re.findall(r'^  \| [0-3_] => (\[[^\n]+\])',cp,re.M)];assert len(clocks)==5
    return D,S,clocks
def primitive(ps):
    ps=list(map(Q,ps));d=math.lcm(*(int(p.denom()) for p in ps));ints=[(p*d).numer() for p in ps]
    n=math.gcd(*(abs(int(c)) for p in ints for c in p));assert n>0 and all(Q(x)==Q(y)*d for x,y in zip(ints,ps))
    return n,d,[(Q(p)/n).numer() for p in ints]
def qnorm(a,b,c):
    return a**3+6*a*a*b+30*a*a*c+3*a*b*b+30*a*b*c+57*a*c*c-4*b**3-24*b*b*c-12*b*c*c+16*c**3
def coefs(root):
    D,S,cs=polys(root);g=Z([0,1]);F=lambda x:Q(x)%Q(D)
    a=[Z([1])]
    for y in cs:
        c=Z([S])-y
        a=[x*S-q*c for x,q in zip([Z([])]+a,a+[Z([])])]
    m=[sum((p*(840//(i+j+1)) for i,p in enumerate(a)),Z([]))for j in range(3)]
    raw=[m[2]-8*g*m[1]+10*g*g*m[0],g*m[1]-7*g*g*m[0],g*g*m[0]]
    n,d,red=primitive(map(F,raw));assert all(F(d*a-n*b)==0 for a,b in zip(raw,red))
    norm=qnorm(*red); h,u,_=F(norm).xgcd(Q(D)); assert h==1
    inv=u.numer();unit=int(u.denom());assert not F(norm*inv-Z([unit]))
    normold=F(qnorm(*raw)/(Q([840*S**5])**3))
    from hashlib import sha256
    def fld(p):return sha256((';'.join(map(str,p))+';').encode()).hexdigest()
    assert fld(normold)=='928ef01ea704b62aa836c9ead98bfcfb3844e497c54e5d1dd7618e1d481bae2d'
    if __name__=='__main__':
        for title,vec in [('raw',raw),('reduced',red),('norm, inverse',[norm,inv])]:
            print(title,[(len(t)-1,sum(abs(int(i)) for i in t).bit_length()) for t in vec])
        print('scale',n.bit_length(),d,'unit bits',unit.bit_length(),'; normalized degree',normold.degree(),fld(normold))
    return D,S,cs,a,m,raw,n,d,red,norm,inv,unit
if __name__=='__main__':coefs(Path(sys.argv[1]))
