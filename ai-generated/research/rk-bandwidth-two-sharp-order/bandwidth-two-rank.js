// Run with Node.js. Digits 0..4 encode integer coefficients -2..2.
const encoded = [
  "221200400330140042041033200321423211200002023311413243021344004131122310134204433",
  "034441411210214441203443303241023232340421120301132240232411314330430441441130403",
  "433442130413304124230040304123122044331300420044444100120213240033443300301230203",
  "311101443320314201312322104144304043311333244143304304124214241204040303410120000",
  "440033311121003441112320030420013214023044312431124304230143322021021443421232431",
  "104210312323434211130144330100230011400143300031011430411244200000012432034313343",
  "422334114334313043434112003323441300330211003143123021020211234432022143424434124",
  "034200243004302334013433200421033044444310041244142030431413414233200101143230430",
  "101121241114042014332100213210241001132023101310310130012313214030230024420413442",
  "303213304340300012304132114004302031340314210320024044041344343024133310333021133",
  "311333113104320202213232112440444110001041321211032133324242132321111000103312300",
  "100320442100143431211020400340100130013304302342131044431034212140402032133413413",
].join("");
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

const trees = rootedTrees(9).flat();
const rows = Array.from({length: encoded.length/2}, (_,i) =>
  [Number(encoded[2*i])-2, Number(encoded[2*i+1])-2]);
if (rows.length!==486 || rows[0].some(Boolean) || rows[1][1]) throw new Error("Invalid tableau");

const profiles = [];
for (const [i,[a,b]] of rows.entries()) {
  const current = [], applied = [];
  for (const tree of trees) {
    current[tree.id] = tree.children.reduce((p,child) => p*applied[child.id],1);
    const previous = i>0 ? profiles[i-1][tree.id] : 0;
    const older = i>1 ? profiles[i-2][tree.id] : 0;
    applied[tree.id] = a*previous+b*older;
    if (![current[tree.id],applied[tree.id]].every(Number.isSafeInteger)) {
      throw new Error("Inexact integer tree weight");
    }
  }
  profiles.push(current);
}

function determinantMod(prime) {
  for(let d=2; d*d<=prime; d++) if(prime%d===0) throw new Error("Composite modulus");
  const mod = x => ((x%prime)+prime)%prime;
  function inverse(x) {
    let y=1;
    for(let n=prime-2;n;n>>=1,x=mod(x*x)) if(n&1) y=mod(y*x);
    return y;
  }
  const a = profiles.map(row=>Int32Array.from(row,mod));
  let determinant=1;
  for(let j=0;j<a.length;j++) {
    let k=j;
    while(k<a.length && a[k][j]===0) k++;
    if(k===a.length) return 0;
    if(k!==j) {
      [a[j],a[k]]=[a[k],a[j]];
      determinant=mod(-determinant);
    }
    const pivot=a[j][j], scale=inverse(pivot);
    determinant=mod(determinant*pivot);
    for(let i=j+1;i<a.length;i++) {
      const factor=mod(a[i][j]*scale);
      if(!factor) continue;
      for(let k=j+1;k<a.length;k++) a[i][k]=mod(a[i][k]-factor*a[j][k]);
    }
  }
  return determinant;
}

const residues = Object.fromEntries([1009,2027,1048573].map(p=>[p,determinantMod(p)]));
if(Object.values(residues).some(x=>x===0)) throw new Error("Unexpected zero determinant");
const outputRightHandSide = trees.map(tree=>362880/tree.factorial);
const outputMatrix = trees.map(tree=>profiles.map(v=>v[tree.id]));
// Output weights b are exactly solve(outputMatrix, outputRightHandSide) / 9!.
const summary={stages:rows.length,conditions:trees.length,residues,maxAbsA:Math.max(...rows.flat().map(Math.abs))};
if(typeof module!=="undefined") module.exports={rows,outputMatrix,outputRightHandSide,summary};
if(typeof require==="undefined" || require.main===module) console.log(JSON.stringify(summary));
