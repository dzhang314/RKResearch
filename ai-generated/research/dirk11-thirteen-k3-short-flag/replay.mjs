/* Run the smaller proof on either a prime-field literal or the unramified reconstruction. */
import { readFileSync } from "node:fs";
import { checkFixedDefects } from "./padded-defect-certificate.mjs";

const parent = new URL("../dirk11-thirteen-k3-unramified-9049/replay.mjs", import.meta.url);
const mode = process.argv[2] ?? "331";
if (mode==="331") {
  const t = JSON.parse(readFileSync(new URL("../dirk11-thirteen-f331-k3/tableau.json",import.meta.url)));
  if(t.field!==331)throw Error("wrong field");
  const p=331, f=v=>((v%p)+p)%p;
  function inv(x){if(x===0)throw Error("not a unit");let u=1;for(let j=0;j<p-2;j++)u=f(u*x);return u;}
  const R={zero:0,one:1,add:(x,y)=>f(x+y),sub:(x,y)=>f(x-y),mul:(x,y)=>f(x*y),inv,isZero:x=>x===0,isUnit:x=>x!==0,scalar:f};
  const {A,b,c:cc}=t;
  console.log(JSON.stringify({characteristic:331,...checkFixedDefects({A,b,cc},R)}));
} else if (mode==="9049") {
  const s=readFileSync(parent,"utf8");
  process.argv[2]=new URL("../dirk11-thirteen-k3-clock-field/seed-9049.json",import.meta.url).pathname;
  process.env.RK_MODULUS=new URL("../dirk11-thirteen-k3-unramified-9049/d360.json",import.meta.url).pathname;
  const env=s.slice(s.indexOf("const d="),s.indexOf("function check(model)"));
  const ghost=readFileSync(new URL("./ghost-linear-remainder.js",import.meta.url),"utf8");
  // Both strings are from the adjacent tracked research packet.
  const replay=new Function("readFileSync","checkFixedDefects",env.replaceAll("import.meta.url",JSON.stringify(parent.href))+ghost+`
   const norms=recoverGhostByLinearRemainder();
   if(norms.quadLeaderNorm!==143||norms.linearLeaderNorm!==970||norms.secondLeaderNorm!==3508||norms.gammaLeaderNorm!==3400)
     throw Error("ghost norm receipt");
   if(!rrCheck)throw Error("Gamma roots");
   console.log(JSON.stringify({e, ...norms}));
   const R={zero,one,add,sub,mul,inv:inverse,isZero:x=>!x.length,isUnit:x=>!!asPrime(x).length,scalar:c};
   const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
   const ids=process.argv[3]===undefined?perm.map((_,i)=>i):[Number(process.argv[3])];
   for(const i of ids)for(let orient=0;orient<2;orient++){
     const result=checkFixedDefects(make(perm[i],orient),R);
     if(result.nActions!==27||result.nProducts!==7||result.terminalChecks!==26)
        throw Error("expected fixed certificate");
     console.log(JSON.stringify({e,order:perm[i],orient,...result}));
   }`);
  replay(readFileSync,checkFixedDefects);
} else throw Error("expected 331 or 9049");
