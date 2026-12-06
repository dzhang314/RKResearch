"""Exact order certificate of Ono12 and rigorous principal magnitudes."""
from reconstruct import *
import importlib.util
Fdir=Path(__import__('feagin').__file__).parent
def mod(name,filename):
 s=importlib.util.spec_from_file_location(name,Fdir/filename);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
sym=mod('shortsym','symmetry-certificate.py')
profile=mod('principalprofile','interval-profile.py')
D=json.load(open('exact-tables12.json'));M=json.load(open('linear-charts12.json'))
C={};S={}
for k,z in D.items():
 C[k]=sym.check(z,M[k]);dump('symmetry-certificate12.json',C)
 s=profile.profile(z);s['family']=z['family'];s['group']='published' if 'nearby'not in k else 'published-family-member';S[k]=s;gzwrite('scores12.json.gz',S)
 print(k,'principal norm enclosure',s['normIntervals'],'nonzero',s['provenNonzeroPrincipalCount'],flush=True)
