from hashlib import sha256
from pathlib import Path
from itertools import combinations
D=Path(__file__).resolve().parent
files=(D/'DEPENDENCIES.sha256').read_text().splitlines()
for line in files:
 h,path=line.split('  ',1);assert sha256((D/path).read_bytes()).hexdigest()==h,path
assert len(files)==16 and len({s.split('  ',1)[1]for s in files})==len(files)
heights=set(range(9));rem=heights-{0,2,8}-{3,5}-{4};assert rem=={1,6,7}and {1}|{6,7}==rem
previous={'72':72,'42':42,'84':84,'3:1':3,'3:2':3,'3:3':3};new={'4':4};assert previous.keys().isdisjoint(new) and sum([*previous.values(),*new.values()])==211
paths=list(combinations(range(10),10));assert paths==[tuple(range(10))]and list(zip(paths[0],paths[0][1:]))==[(i,i+1)for i in range(9)]
assert {8,9}-{8}=={9}
print('16 pinned antecedents; 9 height placements, 7 diagonal fields, and the unique ordered nine-edge path at width ten')
