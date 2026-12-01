"""Arithmetic for the single-H, two-exterior exact chronological caps."""
from pathlib import Path
from runpy import run_path
from sympy import cancel, expand, integrate, symbols

t,u,v,sh,sy,a,b,h1,h2,s1,s2,J,K,L=symbols("t u v sh sy a b h1 h2 s1 s2 J K L")
beta=3*(u-2)*(u-1)
sigma=beta-6*(1-u)*(1-v)
assert expand(sigma-3*(u-1)*(u-2*v))==0
assert expand(integrate(t*(t-u)*(t-v),(t,0,v))-v**3*(2*u-v)/12)==0
su=u**3/(36*(u-1))
sv=v**3*(2*u-v)/(36*(u-1)*(2*v-u))
assert cancel(sv/su-(v/u)**3*(2*u-v)/(2*v-u))==0
assert integrate(t*t*(t-u)*(t-2*u),(t,0,2*u))==-4*u**5/15
# Two earlier y rows with differing h and the same effective s fix the h coefficient.
assert expand((J+h2*K+sh*L)-(J+h1*K+sh*L)-(h2-h1)*K)==0
assert expand((J+h1*K+s2*L)-(J+h1*K+s1*L)-(s2-s1)*L)==0
print("Exact exterior cubic pivot and same-label slope separation.")
base=Path(__file__).resolve().parent.parent
run_path(str(base/"dirk14-eight-old-one-local-axis-small-support-cap"/"replay.py"),run_name="__main__")
run_path(str(base/"dirk14-eight-old-vertical-d2-three-proper-cap"/"replay.py"),run_name="__main__")
