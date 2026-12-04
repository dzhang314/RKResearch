"""Compare the new honest/raw conclusions with both source orientation transcripts."""
from pathlib import Path

here=Path(__file__).resolve().parent
base=here.parent
prefix='erk12-nineteen-protected-four-four-neutral-complementary-'

def original(chart):
    lines=(base/(prefix+chart)/'check.expected.txt').read_text().splitlines()
    assert len(lines)==15 and all(line.startswith('PASS ') for line in lines)
    ids=[line.split()[1] for line in lines]
    assert len(set(ids))==15 and all(sorted(i)==list('01234') for i in ids)
    return ids

source=original('one-accessory-nonliteral-three-exterior-prefix')
assert source==original('one-accessory-literal-complete')
rows=(here/'check.expected.txt').read_text().splitlines()
assert len(rows)==31 and rows[-1].startswith('PASS paired honest/raw outputs')
for status in ('HONEST','RAW'):
    cols=[row.split() for row in rows if row.startswith(status+' ')]
    assert [r[1] for r in cols]==source
    assert all(r[2:7]==['q','0','1','2','3'] for r in cols)
print('PASS: both prior 15-order lists equal both new lists; all 60 defective-clock roles checked in each alternative.')
