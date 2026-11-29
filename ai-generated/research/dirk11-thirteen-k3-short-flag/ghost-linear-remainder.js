// Run after the published replay prelude. The current quotient's finite code checks the residue against both Hensel roots.

function recoverGhostByLinearRemainder(){
 const rho=psub(O,K);
 const w=(i,j)=>sub(mul(AA[i]||zero,rho[j]||zero),mul(AA[j]||zero,rho[i]||zero));
 const bx=pmul(xm,BP);
 const l=Array.from({length:3},(_,i)=>psub(scPol(BP,sub(bx[i]||zero,CP[i]||zero)),scPol(xm,CP[i]||zero)));
 const [l0,l1,l2]=l;
 const six=[pmul(l2,l2),pmul(l1,l2),pmul(l1,l1),pmul(l0,l2),pmul(l0,l1),pmul(l0,l0)];
 const coef=[w(0,1),sub(zero,w(0,2)),w(0,3),sub(w(1,2),w(0,3)),sub(zero,w(1,3)),w(2,3)];
 const quad=six.map((v,i)=>scPol(v,coef[i])).reduce(padd,[]);
 const p2=quad[2], a3=first[3];
 const part0=sub(mul(first[2],p2),mul(a3,quad[1]));
 const lrem=psub(scPol(first,mul(p2,p2)),pmul([part0,mul(a3,p2)],quad));
 if(lrem.slice(2).some(x=>x.length))throw Error("pseudoremainder degree");
 const rval=divide(sub(zero,lrem[0]),lrem[1]);
 const sval=sub(divide(sub(zero,peval(l1,rval)),peval(l2,rval)),rval);
 if(!eq(rval,rr)||!eq(sval,ss)||peval(first,rval).length||peval(quad,rval).length)throw Error("r/s coefficient check");
 const tval=sub(sub(divide(sub(zero,Gamma[2]),Gamma[3]),rval),sval);
 if(!eq(tval,tau))throw Error("tau coefficient check");
 return {quadLeaderNorm:resultant(F,p2),linearLeaderNorm:resultant(F,lrem[1]),secondLeaderNorm:resultant(F,peval(l2,rval)), gammaLeaderNorm:resultant(F,Gamma[3])};
}
