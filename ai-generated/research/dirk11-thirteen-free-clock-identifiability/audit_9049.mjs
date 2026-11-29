/* Residue-only certificate. No lifting beyond the already known first digit. */
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
const previous=new URL("../dirk11-thirteen-k3-unramified-9049/replay.mjs",import.meta.url);
const source=readFileSync(previous,"utf8");
if(createHash("sha256").update(source).digest("hex")!=="6e13fe9524da539f173c92cc958c185855f55a57ae0cb8bbba21b0fd76fb3a94")throw Error("changed source");

const seed=new URL("../dirk11-thirteen-k3-clock-field/seed-9049.json",import.meta.url);
process.argv[2]=seed.pathname;
process.env.RK_EXPONENT="1";
process.env.RK_MODULUS=new URL("./d360.json",previous).pathname;
const pre=source.slice(source.indexOf("const d="),source.indexOf("function check(model)")).replaceAll("import.meta.url",JSON.stringify(previous.href));
const extra=String.raw`
if(e!==1||p!==9049||!rrCheck)throw Error("bad residue context");
console.log("# old-order orientation Norm(Q) Norm(M) Norm(T*) Norm(T*-y)");
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(let i=0;i<perm.length;i++)for(let j=0;j<2;j++){
 const model=make(perm[i],j), {A,b,cc}=model, g=cc[4], y=divide(cc[2],g);
 const tap=A[2][1], ghost=new Set([2,3,5,6,7]);
 const qcol=A.map((row,k)=>ghost.has(k)?divide(row[1],tap):zero);
 const rowTimes=v=>A.map(row=>sum(row.map((a,k)=>mul(a,v[k]))));
 const read=v=>sum(b.map((w,k)=>mul(w,v[k])));
 let tq=qcol; for(let n=0;n<7;n++){
     if(read(tq).length)throw Error("early q visible");
     tq=rowTimes(tq);
 }
 const Qv=read(tq), slope=scale(product([pow(g,4n),pow(y,3n),Qv]),-scalarInv(6));
 let v=cc.map(c=>pow(c,3n));for(let n=0;n<8;n++)v=rowTimes(v);
 const b1=read(v), opt=add(one,divide(sub(c(6*scalarInv(479001600%p)),b1),slope));
 const norms=[Qv,slope,opt,sub(opt,y)].map(v=>resultant(F,v));
 if(norms.some(v=>!v))throw Error("bad unit");
 console.log(perm[i].join("")+" "+j+" "+norms.join(" "));
}
`;
new Function("readFileSync",pre+extra)(readFileSync);
