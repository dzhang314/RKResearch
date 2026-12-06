"""Exact short certificates plus rigorous interval principal norms at p10."""
from reconstruct import *
import importlib.util
Fdir=Path(__import__('feagin').__file__).parent
def mod(name,fn):
 s=importlib.util.spec_from_file_location(name,Fdir/fn);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
sym=mod('symmetry','symmetry-certificate.py');profile=mod('intervalprofile','interval-profile.py')
D=json.load(open('exact-tables.json'));M=json.load(open('linear-charts.json'))
C={};P={}
for k,z in D.items():
 c=sym.check(z,M[k]);C[k]=c
 p=profile.profile(z);p['family']=z['family'];p['group']='published-family-member'if 'nearby'in k else 'published';P[k]=p
 print(k,'relative norm',p['relativeNorms'],'conventional',p['conventionalNorms'],'nonzero',p['provenNonzeroPrincipalCount'],flush=True)
 dump('short-certificates10.json',C);gzwrite('interval-scores10.json.gz',P)
