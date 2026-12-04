from fractions import Fraction as Q
from itertools import product
from sys import argv

mode=argv[1]
assert mode in ("fast","direct")
fams={"headless":0,"dependent":0,"independent":0,"G0":0}
for b,h,u,r,s in product((Q(-3),Q(2)),(Q(-2),Q(0),Q(5)),(Q(-7),Q(3)),(Q(-2),Q(0),Q(5)),(Q(-7),Q(0),Q(3))):
    if not r and not s:continue
    if not r:
        fams["headless"]+=1
        if not h:
            w=1/b;v=-u/(b*s)
            assert w*b==1 and w*h+v*r==0 and w*u+v*s==0
        continue
    if mode=="fast":dependent=h*s-u*r==0
    else:dependent=h/r*s==u
    if dependent:
        fams["dependent"]+=1
        w=1/b;v=-h/(b*r)
        assert w*b==1 and w*h+v*r==0 and w*u+v*s==0
    else:
        fams["independent"]+=1
        G=s/r; F=(u-G*h)/b
        assert F!=0 and F*b+G*h==u and G*r==s
        if G==0:fams["G0"]+=1
        # On the pair, kill U and take 1 on H; the ordinary comparison is -G/F.
        p=-G/(b*F); q=(1-p*h)/r
        assert p*h+q*r==1 and p*u+q*s==0 and p*b==-G/F
assert fams=={"headless":24,"dependent":8,"independent":64,"G0":24}
print("96 exact sign-flexible pair controls, with 24 independent zero-G pairs and all dependent cancellations.")

phase=("before-fourth","before-fifth","after-fifth")
kind=("unit","pure-U","pure-dependent","pure-independent","new-exterior")
ordinals=("first-two","third","fourth")
if mode=="fast":
    allowed={(p,k,d) for p,k,d in product(phase,kind,ordinals)
             if p!="after-fifth" and k=="pure-independent" and d=="first-two"}
else:
    allowed=set()
    for d in ordinals:
        for p in phase:
            if p=="after-fifth" or d in ("third","fourth"):continue
            for k in kind:
                if k not in ("unit","pure-U","pure-dependent","new-exterior"):allowed.add((p,k,d))
assert allowed=={("before-fourth","pure-independent","first-two"),("before-fifth","pure-independent","first-two")}
print("Two surviving first-two independent gap geometries; homogeneous, zero-head carrier, and consecutive-five branches covered.")
