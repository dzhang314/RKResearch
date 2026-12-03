const fs=require("node:fs");
const {arithmetic,rootGates,tableau,verify}=require("./reconstruct.js");
function lift(witness){
 const {p,s,t,c}=witness, root=[s,t,c], mod2=p*p, F=arithmetic(p);
 const gates=x=>rootGates(mod2,...x).gates;
 const base=gates(root);
 if(base.some(u=>u%p!==0))throw Error("residue check");
 const columns=root.map((_,j)=>gates(root.map((u,i)=>u+(i===j?p:0)))
   .map((v,i)=>F.mod((v-base[i])/p)));
 if(columns.some((col,i)=>col.slice(0,i).some(Boolean)))throw Error("Jacobian not lower triangular");
 const correction=[];
 for(let i=0;i<3;i++){
   const previous=correction.reduce((total,u,j)=>total+u*columns[j][i],0);
   correction.push(F.div(-base[i]/p-previous,columns[i][i]));
 }
 const lifted=root.map((x,i)=>x+p*correction[i]);
 if(gates(lifted).some(Boolean))throw Error("first lift failed");
 const baseTable=tableau(p,...root), highTable=tableau(mod2,...lifted);
 const first=verify(p,baseTable), second=verify(mod2,highTable);
 if(!first.chainDefect||second.chainDefect%p!==first.chainDefect)throw Error("chain failures disagree");
 if(baseTable.A.some((row,i)=>row.some((u,j)=>highTable.A[i][j]%p!==u))||
    baseTable.b.some((u,i)=>highTable.b[i]%p!==u))throw Error("lift mismatch");
 return {p,root,correction,lifted,diagonal:columns.map((v,i)=>v[i]),first,second,
         fixtures:[{modulus:p,...baseTable},{modulus:mod2,...highTable}]};
}
function independent({modulus,A,b,g}){
 const p=BigInt(modulus), matrix=A.map(r=>r.map(BigInt)), weights=b.map(BigInt);
 const red=x=>((x%p)+p)%p;
 const dot=(row,v)=>red(row.reduce((u,x,j)=>u+x*v[j],0n));
 const apply=v=>matrix.map(row=>dot(row,v));
 const n=b.length;
 if(n!==11||A.length!==n||A.some((row,i)=>row.length!==n||row[i]!==g||row.slice(i+1).some(Boolean)))throw Error("literal shape");
 const one=b.map(()=>1n), trees=[];
 for(let size=1;size<=8;size++){
   const known=trees.length;
   function enumerate(cost,start,branches){
      if(cost===0){
        const vector=branches.reduce((v,j)=>v.map((x,i)=>red(x*trees[j].advanced[i])),one);
        const density=branches.reduce((x,j)=>red(x*trees[j].density),BigInt(size));
        if(red(density*dot(weights,vector))!==1n)throw Error("literal tree failure");
        trees.push({size,density,advanced:apply(vector)});
        return;
      }
      for(let j=start;j<known&&trees[j].size<=cost;j++)enumerate(cost-trees[j].size,j,[...branches,j]);
   }
   enumerate(size-1,0,[]);
 }
 let vector=one;
 for(let i=1;i<9;i++)vector=apply(vector);
 const defect=red(362880n*dot(weights,vector)-1n);
 if(trees.length!==200)throw Error("wrong tree count");
 return {checks:trees.length,chainDefect:Number(defect)};
}
const expected=JSON.parse(fs.readFileSync(process.argv[2]??"catalogue.json","utf8"));
for(const entry of expected){
 const [s,t,c]=entry.root;
 const {fixtures,...data}=lift({p:entry.p,s,t,c});
 if(JSON.stringify(data)!==JSON.stringify(entry))throw Error("catalogue mismatch");
 for(const [i,fixture] of fixtures.entries()){
   const answer=independent(fixture);
   if(JSON.stringify(answer)!==JSON.stringify([entry.first,entry.second][i]))throw Error("literal verification mismatch");
 }
 if(entry.p===43){
   const named=JSON.parse(fs.readFileSync(process.argv[3]??"fixture-43.json","utf8"));
   if(JSON.stringify(named)!==JSON.stringify(fixtures))throw Error("literal F43 data mismatch");
 }
 console.log(JSON.stringify(data));
}
