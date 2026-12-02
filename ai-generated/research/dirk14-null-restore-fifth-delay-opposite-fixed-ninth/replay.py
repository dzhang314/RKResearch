#!/usr/bin/env python3
"""All three actual ninth tests at the fixed second exact scalar join."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from flint import arb as B,arb_poly as P,arb_mat as Mat

R=Path(__file__).resolve().parents[1]
def pin(name,expected):
    p=R/name
    m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==expected
    for l in m.read_text().splitlines():
        h,f=l.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h
    return p/"replay.py"

p=pin("dirk14-null-restore-fifth-delay-opposite-moved-ingress",
      "5ff4b9df33f1d66b5063ae18a7be2e0b87fafdd23a6354e0db1a649de2ffbbaf")
sp=spec_from_file_location("exact_second_join",p)
old=module_from_spec(sp);sp.loader.exec_module(old)
old.Z=old.C.Z
p=pin("dirk14-null-restore-fifth-delay-moving-ninth",
      "528e588ca83e8821e41b2845c527bfdf9a57befff9e0f15546e8640b3bf1730a")
key="Z,I=B(0),B(1)"
s=key+p.read_text().split(key,1)[1]

def change(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)

change('B("-.000128")<den<B("-.000126")','B("-.0000140")<den<B("-.0000137")')
change('(-.000128,-.000126)','(-.0000140,-.0000137)')
change('((".115",".117"),(".65",".66"),("1.24","1.26"))',
       '(("2.53","2.55"),("7.58","7.60"),("7.43","7.45"))')
change('((".375",".378"),("1.67","1.68"),("3.30","3.33"))',
       '(("-.005","-.003"),("-.0181","-.0180"),("-.0320","-.0318"))')
change('(("-.0067","-.0065"),("-.0292","-.0289"),("-.058","-.057"))',
       '((".0026",".0030"),(".0104",".0106"),(".0170",".0172"))')
change('B(".6414")<X9<B(".6416")','B(".6096")<X9<B(".6098")')
change('(.6414,.6416)','(.6096,.6098)')
exec(compile(s,str(p),"exec"))
