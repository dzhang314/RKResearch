function checkFixedDefects({A,b,cc},R){
 const {zero,one,add,sub,mul,inv,isZero,isUnit,scalar}=R;
 const n=A.length;
 const sum=items=>items.reduce(add,zero), dot=(x,y)=>sum(x.map((v,i)=>mul(v,y[i])));
 const pointwise=(x,y)=>x.map((v,i)=>mul(v,y[i]));
 const action=x=>A.map(row=>dot(row,x));
 if(A.some((row,i)=>!isZero(sub(sum(row),cc[i]))))throw Error("row sums");
 const cp=[Array(n).fill(one)];
 for(let m=1;m<=10;m++)cp.push(pointwise(cp[m-1],cc));
 const generators=[],ranks=[],pivotReceipt=[];
 let nActions=0,nProducts=0,nPrimitives=0,nSilence=0,terminalChecks=0;
 function at(entry,m){return pointwise(cp[m-entry.birth],entry.v);}
 function checkZero(v,label){if(v.some(x=>!isZero(x)))throw Error(label);}
 for(let m=0;m<=10;m++){
  if(!isZero(sub(mul(scalar(m+1),dot(b,cp[m])),one)))throw Error("moment "+m);
  if(!m){ranks.push(0);pivotReceipt.push([]);continue;}
  const earlier=generators.slice();
  const primitive=action(cp[m-1]).map((x,i)=>sub(mul(scalar(m),x),cp[m][i]));

  if(m===10){
   const ends=[primitive,...earlier.map(g=>at(g,m)),...earlier.map(g=>action(at(g,m-1)))];
   for(let i=0;i<earlier.length;i++)for(let j=i;j<earlier.length;j++){
    const u=earlier[i],v=earlier[j];
    if(u.birth+v.birth===m)ends.push(pointwise(u.v,v.v));
   }
   for(const v of ends) if(!isZero(dot(b,v)))throw Error("terminal silence");
   terminalChecks=ends.length;
   break;
  }
  if(m>=3)generators.push({birth:m,v:primitive});
  if(m>=6&&m<=8)generators.push({birth:m,v:action(at(generators[0],m-1))});
  const E=[],pivots=[];
  function remainder(v){
   for(let j=0;j<E.length;j++){
    const a=v[pivots[j]];
    if(!isZero(a))v=v.map((x,i)=>sub(x,mul(a,E[j][i])));
   }
   return v;
  }
  for(const g of generators){
   const v=at(g,m);
   if(!isZero(dot(b,v)))throw Error("silence "+m);
   ++nSilence;
   const rem=remainder(v),pivot=rem.findIndex(isUnit);
   if(pivot<0)throw Error("rank failure "+m);
   const u=inv(rem[pivot]);
   E.push(rem.map(x=>mul(x,u)));
   pivots.push(pivot);
  }
  if(m<3){checkZero(remainder(primitive),"primitive "+m);++nPrimitives;}
  for(const g of earlier){
   checkZero(remainder(action(at(g,m-1))),"action "+m);
   ++nActions;
  }
  for(let i=0;i<earlier.length;i++)for(let j=i;j<earlier.length;j++){
   const u=earlier[i],v=earlier[j];
   if(u.birth+v.birth!==m)continue;
   checkZero(remainder(pointwise(u.v,v.v)),"product "+m);
   ++nProducts;
  }
  ranks.push(E.length);pivotReceipt.push(pivots);
 }
 return {ranks,pivotReceipt,nPrimitives,nActions,nProducts,nSilence,terminalChecks};
}

export {checkFixedDefects};
