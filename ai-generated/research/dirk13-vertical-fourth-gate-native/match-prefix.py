"""Compare the standalone native fourth-square inputs with the actual first vertical row."""
from pathlib import Path
import runpy
base=Path(__file__).resolve().parent.parent
w=runpy.run_path(str(base/'dirk13-real-seventeen-radau-scalar-support/free-third.py'))
t,u,x=(w[k] for k in ['t','u','x'])
a=t-3;b=3*t-1;e=u-1;f=x-u;D=12*a*b*e
hcore=3*t**2*x+t**2-14*t*x+t+3*x
pairs=[
 ('S',D*(x-t)*(x-1),w['S']),
 ('JS',2*a*b*e*x*(-3*t*x+6*t+2*x*x-3*x),w['S'].integ()),
 ('K',4*a*b*b*f,w['K']),
 ('H',-2*b*f*hcore,w['H']),
 ('C',a*b*e*x*x*(-2*t*x+6*t+x*x-2*x),w['C']),
 ('L',6*e*f*(t**3+2*t*t*x-t*t-12*t*x-t+2*x+1),w['L']),
 ('p',6*a*e*e*(t*t*x-t*t-2*t*x-t+x),w['pp']),
 ('Jp',3*a*e*e*x*(t*t*x-2*t*t-2*t*x-2*t+x),w['pp'].integ()),
]
for name,l,r in pairs:
 assert l==D*r(x),name
print('Q(t,u,x): all eight native fourth-square interpolation entries match the literal true prefix.')
