/* Residue-only certificate. No lifting beyond the already known first digit. */
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
const previous=new URL("../dirk11-thirteen-k3-unramified-9049/replay.mjs",import.meta.url);
const source=readFileSync(previous,"utf8");
if(createHash("sha256").update(source).digest("hex")!=="6e13fe9524da539f173c92cc958c185855f55a57ae0cb8bbba21b0fd76fb3a94")throw Error("changed source");
const expected=readFileSync(new URL("./exponent-1.txt",previous),"utf8").trim().split("\n").map(JSON.parse);
const seed=new URL("../dirk11-thirteen-k3-clock-field/seed-9049.json",import.meta.url);
process.argv[2]=seed.pathname;
process.env.RK_EXPONENT="1";
process.env.RK_MODULUS=new URL("./d360.json",previous).pathname;
const pre=source.slice(source.indexOf("const d="),source.indexOf("function check(model)")).replaceAll("import.meta.url",JSON.stringify(previous.href));
const extra=String.raw`
if(e!==1||p!==9049||!rrCheck)throw Error("bad residue context");
const ds=S.slice(1).map((v,i)=>scale(v,i+1));
for(let i=0;i<3;i++){
 if(peval(S,roots[i]).length || !resultant(F,peval(ds,roots[i])))throw Error("old roots not simple");
 for(let j=0;j<i;j++)if(!resultant(F,sub(roots[i],roots[j])))throw Error("old roots not separated");
}
if(radau.length!==2||radau[0]===radau[1]||radau.some(v=>red(20*v-12)===0||red(10*v*v-12*v+3)!==0))throw Error("Radau splitting");
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(let i=0;i<perm.length;i++)for(let j=0;j<2;j++){
 const model=make(perm[i],j); // invokes the guarded square-solve construction over the residue field
 let t=Array(13).fill(one);
 for(let u=0;u<11;u++)t=model.A.map(row=>sum(row.map((v,k)=>mul(v,t[k]))));
 const dot=sum(model.b.map((b,k)=>mul(b,t[k])));
 const val=resultant(F,sub(scale(dot,479001600%p),one));
 const diag=resultant(F,model.A[1][1]);
 const ref=expected[2*i+j];
 if(!diag||!val||!eq(model.cc[1],model.cc[4])||ref.exponent!==1||
    ref.order.toString()!==perm[i].toString()||ref.orientation!==j||
    ref.secondDiagonalNorm!==diag||ref.tallDefectNorm!==val) throw Error("wrong local receipt");
 console.log(perm[i].join("")+" "+j+" "+diag+" "+val);
}
`;
new Function("readFileSync","expected",pre+extra)(readFileSync,expected);
