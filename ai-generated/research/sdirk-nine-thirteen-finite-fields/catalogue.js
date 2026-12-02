'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const {make, rootedTrees, toPhysical, verify} = require('./replay');
const Q = [9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543];
const Z = [4,3,-6,1];
const pos = (x,p) => (x % p + p) % p;
const ev = (poly,x,p) => poly.reduceRight((y,a)=>pos(y*x+a,p),0);
const deriv = poly => poly.slice(1).map((a,i)=>a*(i+1));
const treeList = rootedTrees(9);
assert.equal(treeList.length, 486);
const rows = fs.readFileSync(path.join(__dirname,'verified-primes-under-8000.csv'),'utf8')
  .trim().split(/\r?\n/).slice(1).map(row=>row.split(',').map(Number));
const seen = new Set(), totals = [0,0];
for (const [p,q,z,degree,chain] of rows) {
  assert(!seen.has(p) && Number.isInteger(p) && p>=11 && p<8000);
  for(let d=2;d*d<=p;++d) assert.notEqual(p%d, 0);
  seen.add(p);
  assert(degree===1 || degree===2);
  assert.equal(ev(Q,q,p),0); assert.equal(ev(Z,z,p),0);
  assert(ev(deriv(Q),q,p) && ev(deriv(Z),z,p), 'simple generators');
  const actual = toPhysical(p, make(p,q,z), degree===2);
  const receipt = verify(p,actual,treeList);
  assert(chain>0 && chain<p);
  assert.deepEqual(receipt.orderTenResidual,[chain,0]);
  if(p===193) {
    const physical = fs.readFileSync(path.join(__dirname,'tableau-F193.csv'),'utf8')
      .trim().split(/\r?\n/).slice(1).map(row=>row.split(',').map(Number));
    assert.deepEqual(physical,actual.A.map((r,i)=>[i+1,actual.clocks[i][0],actual.b[i][0],...r.map(x=>x[0])]));
  }
  ++totals[degree-1];
}
assert.deepEqual(totals,[29,401]);
console.log('All 430 rows: actual strict tableau, all 486 order equations, nonzero order-ten chain.');
console.log('29 prime fields; 401 additional quadratic extensions.');
