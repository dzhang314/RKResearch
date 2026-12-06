#!/usr/bin/env python3
"""Verify all deterministic receipts following regeneration."""
from analytic_run import BASE,read,compact
import hashlib,gzip
def sha(b):return hashlib.sha256(b).hexdigest()
def raw(name):return gzip.decompress((BASE/name).read_bytes())
def plain(name):return (BASE/name).read_bytes()
assert sha(plain('references.json.gz'))=='62dca40ec0c9d9b9937db5cce6ddb66f1f972e9de74d9facda0dab774ae92dd0'
assert sha(raw('local-observations.json.gz'))=='22dd49e8e4104547f79473ebed76b9d831b4680017c95322707eb8cd49aba48b'
assert sha(raw('global-observations.json.gz'))=='a06ca002fa7507bb11f9098c6a095cad7afacf0e77df641a208fce7fe024d3d0'
assert sha(plain('expected-summary.json'))=='28406ce27dc25bfd525657f04b3624959f50f6f716a8a654cf4b53ebd703c5b9'
assert compact(read(BASE/'summary.json.gz'))==read(BASE/'expected-summary.json')
for k,v in read(BASE/'expected-audits.json').items():assert read(BASE/(k+'.json'))==v,k
print('All analytic reference, structural, guard, raw observation and compact summary receipts match.')
