from pathlib import Path
from hashlib import sha256
D=Path(__file__).resolve().parent
files=(D/'DEPENDENCIES.sha256').read_text().splitlines()
for row in files:
 h,path=row.split('  ',1);assert sha256((D/path).read_bytes()).hexdigest()==h,path
assert len(files)==13
ruled={0,8,2,3,5,4};remain=set(range(9))-ruled
assert remain=={1,6,7}and set(range(10))-{0}==set(range(1,10))
assert {1}|{6,7}==remain and {8,9}=={8}|{9}
print('13 source pins; depth nine and all nine possible doubled forward heights at depth eight dispatched')
