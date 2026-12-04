// Run with Node.js. Add --tableau to emit exact output weights as polynomials in gamma.
// The implicit block has diagonal gamma and first subdiagonal one.
// The explicit block follows it with zero coupling in either direction.
const result=(function(){
function gcd(a,b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b) [a,b] = [b,a%b];
  return a;
}
function fraction(n,d=1n) {
  if (!d) throw new Error("zero denominator");
  if (d<0n) [n,d]=[-n,-d];
  const g=gcd(n,d);
  return [n/g,d/g];
}
const add=(a,b)=>fraction(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>fraction(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>fraction(a[0]*b[1],a[1]*b[0]);
const zero=[0n,1n], one=[1n,1n];


function rootedTrees(maxOrder) {
  const leaf={id:0,order:1,children:[],factorial:1};
  const all=[leaf], byOrder=[[],[leaf]];
  for (let order=2;order<=maxOrder;order++) {
    const layer=[];
    function addForest(left,start,children) {
      if(!left) {
        const factorial=children.reduce((f,t)=>f*t.factorial,order);
        layer.push({id:all.length+layer.length,order,children,factorial});
        return;
      }
      for(let i=start;i<all.length && all[i].order<=left;i++) {
        addForest(left-all[i].order,i,[...children,all[i]]);
      }
    }
    addForest(order-1,0,[]);
    byOrder.push(layer);
    all.push(...layer);
  }
  return byOrder;
}


const rows="|1|0|4|3|31323|01211|24213|32230|02242|04142|42410|30140|40430|44001|11341|31043|31002|30300|0111404143102111320|4012103323443332444|2324431441200402224|4102344001343002342|0300224104211140110|1101320340141310423|0240240133011332402|3042143422103101424|3434322031102133422|1323204441303401024|1234224022332111040|4220130040113133331|0011403014412304202004241443441|2444221033030342220044044320423|2120041403004421443400224222112|1142232222113313102341102013044|4324030042014001144333001224004|440011440132203203011030331420414214".split("|").map(s=>[...s].map(d=>Number(d)-2));
const trees=rootedTrees(6).flat(), count=trees.length;
const F=n=>fraction(BigInt(n));
function assert(ok,msg){if(!ok)throw new Error(msg);}
function fact(k){let n=1n;for(let i=2;i<=k;i++)n*=BigInt(i);return n;}
function comb(n,k){return fact(n)/(fact(k)*fact(n-k));}
const stock=[], depths=[];
for(const coefficients of rows){
  depths.push(coefficients.reduce((d,a,j)=>a?Math.max(d,depths[j]+1):d,0));
  const phi=[],applied=[];
  for(const t of trees){
    phi[t.id]=t.children.reduce((h,u)=>h*applied[u.id],1);
    applied[t.id]=coefficients.reduce((v,a,j)=>v+a*stock[j][t.id],0);
    assert(Number.isSafeInteger(applied[t.id])&&Number.isSafeInteger(phi[t.id]),"Inexact stock profile");
  }
  stock.push(phi);
}
assert(Math.max(...depths)===5,"Explicit block may change higher chain terms");
function trim(a){while(a.length&&!a.at(-1)[0])a.pop();return a;}
function plus(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]??zero,b[i]??zero)));}
function scale(a,b){return trim(a.map(c=>mul(c,b)));}
function times(a,b){
  let result=[];
  for(const [i,c] of a.entries())result=plus(result,[...Array(i).fill(zero),...scale(b,c)]);
  return result;
}
function power(j){return [...Array(j).fill(zero),one];}
function value(a,t){return a.reduceRight((s,v)=>add(v,mul(s,t)),zero);}
function tailCoefficient(k,n){
  return Array.from({length:Math.min(k,n)+1},(_,j)=>fraction((-1n)**BigInt(j)*comb(k,j),fact(n-j)));
}
function intervalValue(a,lo,hi){
  const compare=(a,b)=>sub(a,b)[0]<0n?-1:sub(a,b)[0]>0n?1:0;
  return a.reduceRight(([l,h],v)=>{
    const ends=[mul(l,lo),mul(l,hi),mul(h,lo),mul(h,hi)].sort(compare);
    return [add(ends[0],v),add(ends[3],v)];
  },[zero,zero]);
}
function verify(k,m,loText,hiText){
  const lo=fraction(BigInt(loText),10n**12n),hi=fraction(BigInt(hiText),10n**12n);
  const relation=tailCoefficient(k,6),degree=relation.length-1;
  assert(value(relation,lo)[0]*value(relation,hi)[0]<0n,"Root bracket");
  function reduce(a){
    let f=a.slice();
    while(f.length>degree){
      const q=div(f.at(-1),relation.at(-1)), d=f.length-relation.length;
      f=plus(f,[...Array(d).fill(zero),...scale(relation,sub(zero,q))]);
    }
    return f;
  }
  const multiply=(a,b)=>reduce(times(a,b));
  const sum=(xs)=>xs.reduce(plus,[]);
  const P=Array.from({length:m+1},(_,j)=>tailCoefficient(k,j));
  const Q=Array.from({length:k+1},(_,j)=>scale(power(j),F((-1n)**BigInt(j)*comb(k,j))));
  const imag=(pol,j)=>sum(pol.flatMap((a,i)=>{
    const b=pol[2*j-i];return b?[scale(times(a,b),F((i+j)%2?-1:1))]:[];
  }));
  const positive=[];
  for(let j=0;j<=k;j++){
    const diff=plus(imag(Q,j),scale(imag(P,j),F(-1)));
    if(j<=3){assert(!reduce(diff).length,"Low imaginary coefficient");continue;}
    const bound=intervalValue(diff,lo,hi);
    assert(bound[0][0]>0n,"Imaginary coefficient not positive");
    positive.push(j);
  }

  // The implicit part is a k-stage Jordan block with subdiagonal one.
  const u=[];
  for(let j=0;j<k;j++){
    const old=sum(u.map((v,l)=>scale(times(power(j-l),v),F(comb(j,l)))));
    u.push(plus([fraction(1n,fact(j+1))],scale(old,F(-1))));
  }
  const baseWeights=u.map((v,i)=>plus(v,scale(u[i+1]??[],F(-1))));
  const base=[];
  for(let i=0;i<k;i++){
    const phi=[],applied=[];
    for(const t of trees){
      phi[t.id]=t.children.reduce((h,child)=>multiply(h,applied[child.id]),[one]);
      applied[t.id]=plus(multiply(power(1),phi[t.id]),base[i-1]?.[t.id]??[]);
    }
    base.push(phi);
  }
  const residual=trees.map(t=>plus([fraction(1n,BigInt(t.factorial))],scale(sum(
    base.map((v,i)=>multiply(baseWeights[i],v[t.id]))),F(-1))));
  for(const t of trees){
    let chain=t;
    while(chain.children.length===1)chain=chain.children[0];
    if(!chain.children.length)assert(!residual[t.id].length,"Nonzero chain correction");
  }
  const A=trees.map(t=>stock.map(v=>F(v[t.id])));
  for(let j=0;j<count;j++){
    let k=j;
    while(k<count&&!A[k][j][0])k++;
    assert(k<count,"Singular explicit stock");
    [A[j],A[k]]=[A[k],A[j]];[residual[j],residual[k]]=[residual[k],residual[j]];
    const pivot=A[j][j];
    for(let i=j;i<count;i++)A[j][i]=div(A[j][i],pivot);
    residual[j]=scale(residual[j],div(one,pivot));
    for(let i=0;i<count;i++){
      if(i===j||!A[i][j][0])continue;
      const factor=A[i][j];
      for(let l=j;l<count;l++)A[i][l]=sub(A[i][l],mul(factor,A[j][l]));
      residual[i]=plus(residual[i],scale(residual[j],sub(zero,factor)));
    }
  }
  for(const t of trees){
    const total=sum([...base.map((v,i)=>multiply(v[t.id],baseWeights[i])),
      ...stock.map((v,i)=>scale(residual[i],F(v[t.id])))]);
    assert(!reduce(plus(total,[fraction(-1n,BigInt(t.factorial))])).length,"Failed tree weight");
  }
  return {implicit:k,explicit:count,total:k+count,conditions:count,positiveEvenPowers:positive.map(j=>2*j),
    polynomial:relation.map(a=>a.map(String)),interval:[loText,hiText],baseWeights,explicitWeights:residual};
}
const witnesses=[verify(5,5,"473268391258","473268391259"),verify(6,5,"334142367068","334142367069")];
return {rows,witnesses};

})();
const emit=typeof process!=="undefined"&&process.argv.includes("--tableau");
const out=emit?result:result.witnesses.map(({baseWeights,explicitWeights,...summary})=>summary);
console.log(JSON.stringify(out,(_,x)=>typeof x==="bigint"?String(x):x,2));
