// Certified rank lower endpoints for the old clock-multiplied kernels.
const {certify}=require('./certify.cjs');
const bytes=require('node:fs').readFileSync(process.argv[2]);
const sha=require('node:crypto').createHash('sha256').update(bytes).digest('hex');
if(sha!=='9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879')throw Error('unexpected coefficient file');
const x=bytes.toString('utf8').trim().split(/\s+/);
const rows=certify(x,11,0,[3,4,5,6,7,8,9]);
const expected=[4,6,9,12,14,15,16];
if(rows.some((r,i)=>r.rank<expected[i]))throw Error('rank lower endpoint failed');
console.log(JSON.stringify(rows.map(r=>({order:r.k,rankLower:r.rank,kernelDimensionUpper:16-r.rank,minPivot:r.minPivot})),null,2));
