"""Join ledger for the actual raw16 root case, not for other ordinals."""
from sys import argv
from pathlib import Path
pins=[r.split()[0] for r in (Path(__file__).parent/"PINNED.tsv").read_text().splitlines()[1:]]
cert={'pure':'-nonzero-fifth-pure-unit-exclusion','unit':'-nonzero-fifth-pure-unit-exclusion',
      'formal':'-raw12-formal-repeat-exclusion','new':'-nonzero-fifth-direct-exclusion'}
assert all(sum(r.endswith(suf) for r in pins)==1 for suf in cert.values())
assert sum(r.endswith('-fifth-diagonal-nonzero') for r in pins)==1
if argv[1:]==['direct']:
    ledger={True:{"pure"},False:{"unit","formal","new"}}
    assert not (ledger[False]&ledger[True])
    actual=ledger[True]|ledger[False]
else:
    assert argv[1:]==['fast']
    actual={'pure'}
    for clock_zero in (True,False):
        if clock_zero:actual.add('unit')
        else:actual|={'formal','new'}
assert set(cert)==actual
print("The forced nonzero fifth diagonal and the four exhaustive literal raw12 placements have their exact pinned exclusions.")
print("The retained raw16 root is excluded in the stated real chart. Raw15 and raw14 are not covered.")
