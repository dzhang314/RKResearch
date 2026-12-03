const fs = require("node:fs");
const vm = require("node:vm");
const source = fs.readFileSync(process.argv[2], "utf8");
const end = source.indexOf('if(process.argv.includes("--scan"))');
if (end < 0) throw Error("missing reconstruction marker");
const reconstruction = vm.runInNewContext(source.slice(0, end) + `
  ({t,r,root:[tau,s,x,z1,v,w]}) => {
    const p = 37, {core,mod,power,dot} = arithmetic(p);
    const data = core(tau,s,t,r,x,z1,v,w);
    const table = literal(p,data);
    const c = table.A.map(row => mod(row.reduce((a,b)=>a+b,0)));
    return {sites:data.T,...verifyTrees(p,table,12),
      bush:mod(13*dot(table.b,c.map(x=>power(x,12)))-1)};
  }
`);
const { hits } = JSON.parse(fs.readFileSync(process.argv[3], "utf8"));
let bush = 0;
for (const row of hits) {
  const actual = reconstruction(row);
  for (const key of ["sites","trees","chainResidual"])
    if (JSON.stringify(actual[key]) !== JSON.stringify(row[key])) throw Error(key);
  if (!actual.chainResidual) {
    if (actual.bush !== 23) throw Error("expected order-13 bush defect");
    bush++;
  }
}
if (hits.length !== 96 || bush !== 4) throw Error("unexpected census coverage");
console.log("96 literal entries independently reconstructed; 92 chain defects and 4 bush defects");
