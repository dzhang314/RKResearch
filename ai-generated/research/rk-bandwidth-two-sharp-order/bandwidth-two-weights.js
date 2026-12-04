// Run with Node.js. Keep both source files in the same directory.
// Default output is a summary. Pass --tableau to emit every exact coefficient.
const {rows,outputMatrix:original,outputRightHandSide:right} = require("./bandwidth-two-rank.js");
const n=rows.length;

const prime=1048573;
const mod=x=>((x%prime)+prime)%prime;
function inv(x) {
  let y=1;
  for(let n=prime-2;n;n>>=1,x=mod(x*x)) if(n&1) y=mod(y*x);
  return y;
}

function solve() {
const lu=original.map(v=>Int32Array.from(v,mod));
const permutation=Array.from({length:n},(_,i)=>i), diagonalInverses=[];
for(let j=0;j<n;j++) {
  let k=j;
  while(k<n && !lu[k][j]) k++;
  if(k===n) throw new Error("Singular modulo independent prime at "+j);
  [lu[j],lu[k]]=[lu[k],lu[j]];
  [permutation[j],permutation[k]]=[permutation[k],permutation[j]];
  const invD=inv(lu[j][j]);
  diagonalInverses.push(invD);
  for(let i=j+1;i<n;i++) {
    const f=mod(lu[i][j]*invD);
    if(!f) continue;
    lu[i][j]=f;
    for(let k=j+1;k<n;k++) lu[i][k]=mod(lu[i][k]-f*lu[j][k]);
  }
}
function modSolve(rhs) {
  const x=permutation.map(i=>mod(rhs[i]));
  for(let i=0;i<n;i++){
    let y=x[i];
    for(let j=0;j<i;j++) y-=lu[i][j]*x[j];
    x[i]=mod(y);
  }
  for(let i=n-1;i>=0;i--){
    let y=x[i];
    for(let j=i+1;j<n;j++) y-=lu[i][j]*x[j];
    x[i]=mod(mod(y)*diagonalInverses[i]);
  }
  return x;
}
function gcd(a,b) {while(b) [a,b]=[b,a%b]; return a<0n?-a:a;}
function reconstruct(r,m,bound) {
  let a=m,b=r,da=0n,db=1n;
  while(b>bound) {
    const q=a/b;
    [a,b]=[b,a-q*b];
    [da,db]=[db,da-q*db];
  }
  if(db<0n) db=-db;
  return db<=bound && gcd(b,db)===1n ? db : null;
}
const residues=Array(n).fill(0n);
let residual=right, modulus=1n;
const primeBig=BigInt(prime);
const originalBig=original.map(v=>v.map(BigInt));
for(let k=1;k<=400;k++){
  const digit=modSolve(residual);
  residual=original.map((row,i)=>{
    let y=residual[i];
    for(let j=0;j<n;j++) y-=row[j]*digit[j];
    if(!Number.isSafeInteger(y) || y%prime) throw new Error("Invalid lift");
    return y/prime;
  });
  for(let j=0;j<n;j++) residues[j]+=BigInt(digit[j])*modulus;
  modulus*=primeBig;
  if(k!==400) continue;
  const bits=modulus.toString(2).length;
  const bound=1n << BigInt(Math.floor((bits-2)/2));
  let denominator=1n;
  for(let j=0;j<n;j++) {
    const z=residues[j]*denominator%modulus;
    if(z<=bound || modulus-z<=bound) continue;
    const d=reconstruct(residues[j],modulus,bound);
    if(d===null) {denominator=null; break;}
    denominator=denominator/gcd(denominator,d)*d;
  }
  if(denominator===null) continue;
  const values=residues.map(r=>{const t=r*denominator%modulus;return t>modulus/2n?t-modulus:t;});
  if(originalBig[0].reduce((a,b,i)=>a+b*values[i],0n)!==BigInt(right[0])*denominator) continue;
  for(let i=0;i<n;i++) {
    if(originalBig[i].reduce((a,b,j)=>a+b*values[j],0n)!==BigInt(right[i])*denominator)
      throw new Error("Invalid reconstruction at tree "+i);
  }
  denominator*=362880n;
  const divisor=values.reduce(gcd,denominator);
  const simple=values.map(v=>v/divisor);
  const out={numerators:simple.map(String),denominator:String(denominator/divisor)};
  const summary = {lifts:k,denominatorDigits:out.denominator.length,negative:simple.filter(x=>x<0n).length,zero:simple.filter(x=>!x).length};
  return {rows,...out,summary};
}

  throw new Error("No rational reconstruction passed exact verification");
}

const result=solve();
if(require.main===module) {
  console.log(JSON.stringify(process.argv.includes("--tableau") ? result : result.summary));
}
module.exports=result;
