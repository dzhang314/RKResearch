const dims = 6;
const basis = i => Array.from({length:dims}, (_, j) => i===j ? 1n : 0n);
const integer = a => basis(0).map(v => a*v);
const s = basis(1), t = basis(3);
const add = (a,b) => a.map((x,i) => x+b[i]);
const scale = (a,c) => a.map(x => x*c);
const sub = (a,b) => add(a,scale(b,-1n));
const mul = (a,b) => {
  const p = Array.from({length:3}, () => Array(5).fill(0n));
  for(let i=0;i<dims;i++) for(let j=0;j<dims;j++)
    p[Math.floor(i/3)+Math.floor(j/3)][i%3+j%3] += a[i]*b[j];
  for(let i=0;i<5;i++) {
    p[0][i+1] = (p[0][i+1] ?? 0n) - p[2][i];
    p[1][i] += 3n*p[2][i];
    p[1][i+1] = (p[1][i+1] ?? 0n) + p[2][i];
  }
  for(const r of p.slice(0,2)) for(let i=5;i>=3;i--){
    r[i-1] += 9n*r[i]; r[i-2] -= 18n*r[i]; r[i-3] += 6n*r[i];
  }
  return [...p[0].slice(0,3),...p[1].slice(0,3)];
};
const power = (a,n) => Array(n).fill(a).reduce(mul,basis(0));
const det = M => M.length ? M[0].reduce((v,c,i) => v+(i%2?-1n:1n)*c*
  det(M.slice(1).map(r => r.filter((_,j)=>i!==j))),0n) : 1n;
const norm = (a,n=dims) => det(Array.from({length:n},(_,i)=>mul(a,basis(i)).slice(0,n)));
const normal = roots => roots.reduce((v,r) => {
  const out = Array.from({length:v.length+1},()=>integer(0n));
  v.forEach((c,i)=>{out[i]=sub(out[i],mul(c,r));out[i+1]=add(out[i+1],c);});
  return out;
},[basis(0)]);
const firstDisc = add(add(mul(s,s),scale(s,2n)),integer(9n));
const z=add(integer(1n),scale(s,3n));
const poly=normal([add(integer(1n),s),scale(s,2n),scale(t,2n),integer(2n)]);
const mu=Array.from({length:4},(_,j)=>poly.reduce((v,c,i)=>
  add(v,scale(mul(c,power(z,i+j)),840n/BigInt(i+j+1))),integer(0n)));
const [a,b,c,d]=mu;
const determinant=sub(mul(a,c),mul(b,b));
const lin=sub(mul(b,c),mul(a,d));
const constant=sub(mul(b,d),mul(c,c));
const disc=sub(mul(lin,lin),scale(mul(constant,determinant),4n));
const result={firstDisc,firstNorm:norm(firstDisc,3),determinant,detNorm:norm(determinant),disc,discNorm:norm(disc)};
const toJSON = x => JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
console.log(toJSON(result));
const S3 = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const histogram = {};
let smallest = {};
for(const cubic of S3) for(let flipT=0;flipT<8;flipT++) for(let flipC=0;flipC<64;flipC++) {
 const permutation=Array.from({length:12}, (_,i) => {
   const s=Math.floor(i/4), t=Math.floor(i/2)%2, c=i%2;
   return 4*cubic[s]+2*(t^((flipT>>s)&1))+(c^((flipC>>(2*s+t))&1));
 });
 const seen=new Set(), lengths=[];
 for(let i=0;i<12;i++) if(!seen.has(i)){
   let state=i, length=0;
   do{seen.add(state); state=permutation[state];length++;}while(state!==i);
   lengths.push(length);
 }
 lengths.sort((a,b)=>a-b);
 const structure=lengths.join(",");
 histogram[structure]=(histogram[structure]??0)+1;
 smallest[lengths[0]]=(smallest[lengths[0]]??0)+1;
}
console.log(JSON.stringify({smallest,histogram}));
if(result.firstNorm!==11532n || result.discNorm%39601n!==3582n || result.detNorm%199n!==64n) throw Error("norm verification");
if(Object.values(smallest).join(",")!=="963,837,384,248,384,256")throw Error("cycle verification");
