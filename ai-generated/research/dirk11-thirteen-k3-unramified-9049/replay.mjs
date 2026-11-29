import {readFileSync, writeFileSync} from "node:fs";

const d=JSON.parse(readFileSync(process.argv[2],"utf8"));
const e=Number(process.env.RK_EXPONENT||"4");
if(!Number.isInteger(e)||e<1||e>4||d.prime!==9049||d.modulus.length!==361) throw Error("unexpected seed or precision");

const p=9049,n=360,bigMod=9049n**BigInt(e),m=Number(bigMod);
const res=(x,q)=>{const r=x%q;return r<0?r+q:r;};
const red=x=>res(x,p);
const mod=x=>res(x,m);
function plus(x,y){return x<m-y?x+y:x-(m-y);}
function neg(x){return x?m-x:0;}
function times(x,y){if(!x||!y)return 0; if(x===1)return y; if(y===1)return x;return Number((BigInt(x)*BigInt(y))%bigMod);}
function scalarInv(x,q=m){
 const Q=BigInt(q);let a=Q,b=(BigInt(x)%Q+Q)%Q,u=0n,v=1n;
 while(b){const k=a/b;[a,b]=[b,a-k*b];[u,v]=[v,u-k*v];}
 if(a!==1n) throw Error("nonunit scalar");
 return Number((u%Q+Q)%Q);
}
const trim=A=>{while(A.length&&A[A.length-1]===0)A.pop();return A;};
const c=i=>mod(i)===0?[]:[mod(i)];
const dc=JSON.parse(readFileSync(process.env.RK_MODULUS||new URL("./d360.json",import.meta.url),"utf8")).map(v=>Number((BigInt(v)%bigMod+bigMod)%bigMod));
const iLead=scalarInv(dc.at(-1));
const F=dc.map(v=>times(v,iLead));
if(F.length!==361||F.at(-1)!==1||F.some((v,i)=>red(v)!==d.modulus[i]))throw Error("wrong modulus");
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>plus(a[i]||0,b[i]||0)));
const scale=(a,u)=>trim(a.map(v=>times(v,mod(u))));
const sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>plus(a[i]||0,neg(b[i]||0))));
const asPrime=a=>trim(a.map(red));
const rev=F.slice().reverse(),finv=[1],packCache=new WeakMap();
const width=Math.ceil((2*bigMod.toString(2).length+10)/4);
for(let i=1;i<n;i++){let v=0n;for(let j=1;j<=i;j++)v+=BigInt(rev[j])*BigInt(finv[i-j]);finv.push(Number((bigMod-v%bigMod)%bigMod));}
function pack(a){if(!packCache.has(a))packCache.set(a,BigInt("0x"+a.slice().reverse().map(x=>x.toString(16).padStart(width,"0")).join("")));return packCache.get(a);}
function conv(a,b){
 if(!a.length||!b.length)return [];
 const h=(pack(a)*pack(b)).toString(16).padStart((a.length+b.length-1)*width,"0"),out=[];
 for(let i=h.length;i>0;i-=width)out.push(Number(BigInt("0x"+h.slice(i-width,i))%bigMod));
 return out;
}
function mul(a,b){
 if(!a.length||!b.length)return [];
 if(a.length===1)return scale(b,a[0]);
 if(b.length===1)return scale(a,b[0]);
 const h=conv(a,b);
 if(h.length<=n)return trim(h);
 const high=h.slice(n).reverse();
 const q=conv(high,finv).slice(0,high.length).reverse();
 const u=conv(q,F);
 return trim(h.slice(0,n).map((x,i)=>plus(x,neg(u[i]))));
}
function pow(a,k){let v=[1];for(;k;k>>=1n){if(k&1n)v=mul(v,a);if(k>1n)a=mul(a,a);}return v;}
function spow(a,k){let v=1;for(;k;k>>=1){if(k&1)v=red(v*a);a=red(a*a);}return v;}
function divmod(a,b){
 const r=a.slice(),qd=a.length-b.length+1,q=Array(Math.max(0,qd)).fill(0),u=spow(b.at(-1),p-2);
 for(let j=qd-1;j>=0;j--){q[j]=red(r[j+b.length-1]*u);for(let i=0;i<b.length;i++)r[i+j]=red(r[i+j]-q[j]*b[i]);}
 return [trim(q),trim(r)];
}
function primeStep(s,q,t){
 const r=Array(Math.max(s.length,q.length+t.length-1)).fill(0);
 for(let i=0;i<s.length;i++)r[i]=s[i];
 for(let i=0;i<q.length;i++)for(let j=0;j<t.length;j++)r[i+j]-=q[i]*t[j];
 for(let i=r.length-1;i>=n;i--){const k=red(r[i]);for(let j=0;j<n;j++)r[i-n+j]-=k*d.modulus[j];}
 return trim(r.slice(0,n).map(red));
}
function inv(a){
 let x=d.modulus,y=asPrime(a),s=[],t=[1];
 while(y.length){const [q,r]=divmod(x,y);[x,y]=[y,r];[s,t]=[t,primeStep(s,q,t)];}
 if(x.length!==1)throw Error("nonunit");
 let u=s.map(v=>red(v*spow(x[0],p-2)));
 for(let k=1;k<e;k*=2)u=mul(u,sub([2],mul(a,u)));
 if(sub(mul(a,u),[1]).length)throw Error("inverse check");
 return u;
}
function resultant(a,b){a=asPrime(a);b=asPrime(b);let r=1;while(b.length>1){if((a.length&1)===0&&(b.length&1)===0)r=red(-r);const k=divmod(a,b)[1];if(!k.length)return 0;r=red(r*spow(b.at(-1),a.length-k.length));[a,b]=[b,k];}return b.length?red(r*spow(b[0],a.length-1)):0;}

const z=[0,1], J4=[1,-14,56,-84,42].map(mod),J5=[-1,20,-120,300,-330,132].map(mod);
const eva=(P,x)=>P.reduceRight((v,k)=>add(mul(v,x),c(k)),[]);
const j4z=eva(J4,z), j5z=eva(J5,z);
const h=Array.from({length:6},(_,i)=>mul(sub(scale(j4z,J5[i]),scale(j5z,J4[i]||0)),pow(z,BigInt(i))));
function divlin(co,r){co=co.slice();for(let k=co.length-1;k>0;k--)co[k-1]=add(co[k-1],mul(r,co[k]));if(co[0].length)throw Error("not a root");return co.slice(1);}
const ia=inv(h[5]), Q=divlin(h,[1]).map(v=>mul(ia,v));
const one=[1], zero=[], con=k=>c(k), sum=xs=>xs.reduce(add,[]), product=xs=>xs.reduce(mul,[1]);
const inveCache=new WeakMap();
function inverse(x){if(!inveCache.has(x))inveCache.set(x,inv(x));return inveCache.get(x);}
const divide=(x,y)=>mul(x,inverse(y)), eq=(x,y)=>!sub(x,y).length, scPol=(P,t)=>P.map(a=>mul(a,t));
const peval=(P,x)=>P.reduceRight((v,k)=>add(mul(v,x),k),[]);
function pmul(P,Q){const R=Array.from({length:P.length+Q.length-1},()=>[]);for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)R[i+j]=add(R[i+j],mul(P[i],Q[j]));return R;}
const padd=(P,Q)=>Array.from({length:Math.max(P.length,Q.length)},(_,i)=>add(P[i]||[],Q[i]||[]));
const psub=(P,Q)=>padd(P,scPol(Q,c(-1)));
const ip=(P,j=1)=>[...Array.from({length:j},()=>[]),...P.map((e,i)=>scale(e,scalarInv(Array.from({length:j},(_,k)=>i+k+1).reduce((a,b)=>a*b,1))))];
const orig=d.roots, oo=inverse(z);
function lift(P,initial){
 const dP=P.slice(1).map((v,i)=>scale(v,i+1));
 const y0=peval(P,initial);
 if(asPrime(y0).length)throw Error("not a residue root");
 let r=initial;
 for(let k=1;k<e;k*=2)r=sub(r,divide(peval(P,r),peval(dP,r)));
 if(peval(P,r).length)throw Error("not a lifted root");
 return r;
}
const aa=lift(Q,orig.a), S=divlin(Q,aa);
const pp=lift([scale(S[0],-9),scale(sub(scale(S[1],6),scale(S[0],9)),scalarInv(2)),
               scale(sub(sub(S[1],scale(S[2],3)),S[0]),scalarInv(2)),one],orig.p0);
let rr,ss,tau;
const roots = [
  [2513,1285,1834,5815,8779,7726,5840,1948,6086,6873,5449,7382,8889,2555,4976,3929,2571,494,8728,6409,1667,8442,5441,1555,6592,4985,723,8697,2781,9023,588,3872,3618,1876,6701,9047,3692,2659,5452,3485,224,1446,8437,8724,1321,3377,5423,1657,8143,281,1582,4912,1348,3751,6464,1102,2094,6360,2138,6347,3982,1403,2269,2073,912,8400,8255,8118,3791,1495,1687,265,3207,2063,7467,1412,2386,4778,299,7486,803,4159,8349,2402,3287,7270,5543,3523,4342,2368,916,2488,3438,7689,5411,5077,3908,6099,3612,5871,5741,3523,6611,2320,8314,8872,4502,5852,2197,8958,5972,356,3411,5157,1563,2886,7322,798,2806,8792,4893,7087,6731,2170,6968,5035,5947,8736,3581,7569,75,7867,7819,5143,5643,3907,5169,5383,5371,3029,1734,164,3052,8011,1834,5873,5876,6524,3706,5765,4056,2450,8259,958,6130,4087,132,929,4059,8837,8665,3855,156,8750,3774,8348,2563,19,7319,7040,2458,5639,1012,5733,2757,2811,6606,985,898,3639,3339,7268,5755,2321,3500,7746,558,910,6314,502,4661,4520,7331,5778,6969,207,899,7764,2221,5337,4973,2511,1330,8161,6698,1416,936,2721,6764,3715,4441,5114,4933,5556,8844,7679,1431,7569,4916,6914,4598,3202,6181,9025,6939,6704,5059,1,2832,6909,4904,564,4707,704,5634,5556,1724,3274,1073,4264,8077,1586,5742,4522,1598,8624,2950,3489,173,618,8398,7230,3451,6478,7843,3138,4681,1037,6653,6441,7313,2989,7334,43,8975,8806,6202,3852,2015,6922,7403,4496,6896,1225,2530,6412,3344,3602,4319,2677,3298,5440,6536,4152,3657,6172,5047,6861,656,6762,4093,1420,414,5976,5370,6119,7525,6674,6726,2868,6452,5058,3829,3165,7109,3385,5419,5492,4141,8284,2191,2687,4935,7565,4246,268,4892,8157,8514,1560,2320,8568,3360,1690,6044,4761,7615,6010,4610,3509,6778,1015,1145,6989,795,565,6965,8634,5807,8979,7393,6527,8671,2428,7378,2013,8858,4803,4413,342,969,4752,4568,5692,8424,2766,6575,5118,754,5621],

  [1608,2938,2086,3787,7383,1249,633,6267,2357,5455,7443,7135,5638,8273,5936,1097,3863,6570,5255,5746,766,8496,6743,3769,8423,8848,8799,7249,1777,239,4091,8993,308,3874,1243,7152,8688,1199,2767,8737,3124,3129,8675,1616,3984,4808,5976,1300,8772,3843,4703,5043,3635,5370,6496,9032,7202,4728,4816,336,2145,7599,6844,1296,2775,1278,4378,775,2819,5261,6953,1145,427,705,5835,2969,3494,8269,6316,8301,3077,6304,991,7251,201,1398,5321,2413,4027,8191,8845,257,7677,3067,2144,7257,6662,1007,6473,8622,1293,1101,545,3745,2418,2097,4814,3873,6743,5125,7935,7379,6559,243,8783,4522,6116,6616,4129,3128,2503,2521,7505,3890,2032,4058,4757,4086,8291,6696,4741,5010,7382,7867,589,4726,4941,4022,1292,8233,3475,8517,273,5518,1332,4513,5845,1722,6575,7026,8558,8699,3027,5114,8518,1365,3415,422,6830,5563,3887,2333,4421,3146,6906,9044,354,5455,1664,302,1114,2286,4009,4090,5635,635,4971,2744,6463,734,3702,8001,2023,319,8528,7447,4740,8325,6470,8374,6565,7260,4750,2943,2162,546,5849,8070,7702,4658,4156,2488,298,6449,8349,5641,5770,4982,6208,6337,7877,6840,16,8453,3058,3871,4323,6345,6910,3913,1275,5915,8208,6780,6374,681,4219,8250,787,4602,4614,4135,6936,738,7858,2699,536,4400,1082,413,6823,5380,4555,7814,8240,7155,6980,6525,6851,5883,1353,575,7699,8508,7412,515,1203,5634,4977,5754,2054,6950,7599,3522,1955,3611,4047,6110,3890,4248,4098,3459,5914,6038,6513,1150,8955,6797,8502,193,1993,6370,1753,4054,5470,371,4508,1269,9023,5582,5047,8457,1076,6275,5575,7095,8614,408,1972,574,3886,2479,2145,5098,1084,8708,2673,153,4848,1479,703,4842,7883,4812,5057,6127,484,6798,2693,662,6904,4793,1769,3573,2442,8699,3838,7053,4589,3363,8719,7210,7812,75,3046,8799,7483,6850,8083,1541,8643,6788,3401,6938,8563,7283,7003,6122,7060,1307,8963,8786,4814,3220,6574,1888,2064,783,7376,5562],
  [78,1220,7106,7935,5966,939,7234,6436,5784,2331,8578,3318,8150,4244,7330,1890,2981,2759,7852,2579,3740,5715,2235,2563,2968,8861,4538,4627,2044,67,796,1166,4338,507,7467,995,5877,587,5457,887,3900,5740,145,1567,5669,6295,6911,1884,2757,6132,2866,407,6011,7956,7364,3701,6037,3246,3688,220,4746,5615,8930,8073,6933,130,654,8383,5664,8159,3114,5702,4696,4066,7031,7047,521,8001,4457,841,8923,2511,7315,6107,7442,8171,3172,7875,1685,2798,26,4804,8835,7080,4231,3219,4252,7987,508,7638,4184,7753,6202,6606,5013,3931,2618,457,3373,1423,3929,7670,5273,8822,8778,7353,1929,5167,1274,8836,6980,3010,7612,6082,3741,5067,1551,7141,19,4425,7399,4307,8959,3660,2552,6802,8529,6741,1319,5650,1762,7808,1024,2467,7183,223,337,5611,4389,5489,1682,7404,1346,6037,6272,802,5325,7891,986,7469,705,6913,5028,3308,1267,900,1804,5187,7951,986,5499,6644,1172,1715,953,3595,360,6949,1762,4506,2352,3849,3855,4724,2630,848,5796,7804,8252,8731,6462,2269,6073,8723,2233,4759,6171,5637,7154,4722,1910,7864,8840,1267,8036,2932,8362,2275,2986,7603,3022,6592,8376,3342,8006,5882,1108,8015,5072,4929,1941,8461,634,7948,1274,2901,3374,3234,3342,4074,6923,8079,3375,671,4399,5586,5924,8823,3941,6355,2107,3318,4479,8848,8061,7970,7538,8693,7784,5460,8021,712,2258,3361,3927,3802,8530,1621,8973,601,1808,8218,3752,3227,2350,2584,7142,4418,3393,3051,697,8519,6081,5592,318,1863,3472,7754,7600,6931,4301,4956,1376,5103,4044,6098,2166,7802,5660,8751,6081,4801,282,1724,5670,7646,6908,7506,3708,1427,8277,3983,5348,7263,3525,6480,6424,5681,5975,5230,7223,1347,8779,932,5961,9041,6857,4701,8877,3839,5856,2033,3906,6002,2442,2692,5678,6572,7411,3904,2179,3774,973,2221,78,5013,1426,4662,3856,7910,1170,1568,79,3724,550,2461,3951,2900,7229,2599,8092,3542,3367,4120,8737,896,2430,1735,2662,684]
];
for(let i=0;i<roots.length;i++)roots[i]=lift(S,roots[i]);
const radau=[7375,3485].map(v=>lift([c(3),c(-12),c(10)],c(v))[0]);
const revRad=radau.map(v=>mul(oo,sub([1],scale(sub([1],mul(z,aa)),v))));
const byOrd=[...roots,one], Pp=[[],divide(mul(pp,pp),add(pp,c(6))),pp,one];
const Px=x=>peval(Pp,x);
const Lp=scale(sub(mul(mul(pp,pp),sub(S[2],pp)),mul(add(pp,c(6)),S[0])),12);
const lambda=divide(pow(pp,3n),Lp), ell=sub(c(scalarInv(4)),lambda), mu=divide(mul(mul(pp,add(pp,c(6))),S[0]),Lp);
const BB=x=>sub(mul(ell,x),mu);
const CC=x=>divide(sub(mul(sub(mul(add(scale(pp,8),c(6)),x),scale(pp,2)),BB(x)),mul(pp,mul(x,sub(x,one)))),scale(add(scale(pp,2),c(3)),10));
const kap=divide(lambda,BB(one));
const Pgx=x=>add(Px(x),mul(kap,peval(S,x)));
const IR=ip([[],...S]), JR=ip([[],[],...S]), MM=ip([[],[],...Pp]), IP=ip(Pp), II=ip(Pp,2);
const IRx=x=>peval(IR,x), JRx=x=>peval(JR,x), MMx=x=>peval(MM,x);
const Hcx=x=>mul(x,eva(J4,mul(z,x)));
const poly=nodes=>nodes.reduce((Q,x)=>pmul(Q,[scale(x,-1),one]),[one]);
const basis=nodes=>nodes.map((x,i)=>{const P=poly(nodes.filter((_,j)=>i!==j));return scPol(P,inverse(peval(P,x)));});
const interpolate=(nn,vals)=>basis(nn).map((P,i)=>scPol(P,vals[i])).reduce(padd,[]);
const ordBasis=basis(byOrd), invPg=byOrd.map(x=>inverse(Pgx(x)));
const reduced=f=>ordBasis.map((P,i)=>scPol(P,mul(f(byOrd[i]),invPg[i]))).reduce(padd,[]);
const K=reduced(x=>scale(IRx(x),-1)), O=reduced(x=>scale(JRx(x),-1)), M=reduced(MMx), AA=reduced(Hcx);
const Kx=x=>peval(K,x), Ox=x=>peval(O,x), Ax=x=>peval(AA,x);
const BP=[scale(mu,-1),ell];
const CP=[CC(zero),sub(sub(CC(one),CC(zero)),scale(sub(add(CC(one),CC(c(-1))),scale(CC(zero),2)),scalarInv(2))),
          scale(sub(add(CC(one),CC(c(-1))),scale(CC(zero),2)),scalarInv(2))];
const xm=[c(-1),one];
const first=psub(pmul(CP,padd(BP,xm)),pmul(xm,pmul(BP,BP)));
rr=lift(first,orig.r);
ss=lift(psub(pmul(xm,BP),scPol(CP,add(one,divide(sub(rr,one),BB(rr))))),orig.s);
const ep=divide(sub(Ox(rr),Kx(rr)),Ax(rr));
const nu=divide(sub(sub(peval(M,rr),BB(rr)),divide(mul(sub(mul(rr,rr),one),CC(rr)),BB(rr))),Ax(rr));
const Gamma=psub(psub(O,K),scPol(AA,ep)), L=psub(M,scPol(AA,nu));
tau=lift(Gamma,orig.tau);
const Gx=x=>peval(Gamma,x), Lx=x=>peval(L,x);
const ga=divide(sub(sub(IRx(aa),JRx(aa)),mul(ep,Hcx(aa))),Gx(aa));
const ca=sub(one,mul(z,aa)), za=mul(ca,oo);
const all=[[],...roots,one,aa,oo], weights=basis(all).map(P=>mul(z,peval(ip(P),oo)));
const fixed=[...byOrd,aa], gfix=[...byOrd.map((x,i)=>mul(weights[1+i],Pgx(x))),mul(weights[5],ga)];
const ghosts=[rr,ss,tau,...revRad], allUnknown=[...ghosts,oo];
const extras=basis(allUnknown).map(P=>scale(sum(fixed.map((x,i)=>mul(gfix[i],peval(P,x)))),-1));
const rrCheck=Gx(rr).length===0&&Gx(ss).length===0&&Gx(tau).length===0&&!(K[3]||[]).length;
function make(order,orientation){
 const j=roots[order[0]], k=roots[order[1]], l=roots[order[2]];
 const x=c(radau[orientation]), y=c(radau[1-orientation]), Xx=revRad[orientation], Xy=revRad[1-orientation];
 const xs=[[],j,k,l,one,rr,ss,tau,aa,Xx,Xy,aa,oo];
 const w=[weights[0],...order.map(i=>weights[i+1]),weights[4],[],[],[],weights[5],[],[],[],weights[6]];
 const g=[[],...order.map(i=>gfix[i]),gfix[3],...extras.slice(0,3),gfix[4],extras[3+orientation],extras[4-orientation],[],extras[5]];
 const V=xs.map((t,i)=>sub(g[i],mul(w[i],Px(t))));
 function MOM(i,j){return scale(mul(w[i],xp[i][j+1]),scalarInv(j+1));}

 const xp=xs.map(x=>[1,2,3,4,5].reduce(a=>[...a,mul(a.at(-1),x)],[one]));
 const N=Array.from({length:13},()=>Array.from({length:13},()=>[]));
 function solve(t,v,start){
  return basis(t).map((Q,i)=>{const s=sum(Q.map((x,k)=>mul(x,v[k])));return start?divide(s,t[i]):s;});
 }
 const two=scalarInv(2), three=scalarInv(3), six=scalarInv(6);
 N[1][1]=scale(j,two);
 const alpha=scale(divide(xp[1][3],Px(j)),six);
 const linear=(i,idx,v)=>solve(idx.map(a=>xs[a]),v,1).forEach((x,k)=>{N[i][idx[k]]=divide(x,w[idx[k]]);});
 linear(2,[1,2],[MOM(2,1),add(MOM(2,2),mul(alpha,g[2]))]);
 function wm(i,k){return sum(N[i].map((x,a)=>product([x,w[a],xp[a][k]])));}
 const err=(i,k)=>divide(sub(wm(i,k),MOM(i,k)),g[i]);
 const phi=interpolate([j,k],[err(1,3),err(2,3)]);
 linear(3,[1,2,3],[MOM(3,1),add(MOM(3,2),mul(alpha,g[3])),add(MOM(3,3),mul(peval(phi,l),g[3]))]);
 const psi=interpolate([j,k,l],[err(1,4),err(2,4),err(3,4)]);
 const small=(x,y)=>divide(mul(za,sub(c(three),scale(y,two))),mul(x,sub(x,y)));
 N[9][8]=small(x,y);N[10][8]=small(y,x);N[12][8]=scale(za,scalarInv(9));
 for(let i=4;i<13;i++){
  const own=mul(N[i][8],w[8]);
  const gets=[[],alpha,peval(phi,xs[i]),peval(psi,xs[i])];
  linear(i,[1,2,3,4],gets.map((d,k)=>sub(add(MOM(i,k+1),mul(d,g[i])),mul(own,xp[8][k+1]))));
 }
 if(N[4][4].length)throw Error("fourth diagonal");
 for(let i=0;i<13;i++)N[i][0]=divide(sub(mul(w[i],xs[i]),sum(N[i].slice(1).map((x,j)=>mul(x,w[j+1])))),w[0]);
 const idx=[5,6,7,9,10];
 const Gnorm=Object.fromEntries(idx.map(i=>[i,mul(g[i],product(idx.filter(j=>i!==j).map(j=>sub(xs[i],xs[j]))))]));
 const rel=i=>divide(Gnorm[10],Gnorm[i]);
 const y2=mul(y,y), oneY=sub(one,y), dx=sub(one,x);
 const dy=add(scale(y,two),scale(divide(y2,oneY),six));
 const lam=scale(divide(mul(y,y2),oneY),-six);
 const axy=add(divide(sub(scale(mul(x,x),two),mul(dx,x)),y),scale(divide(mul(rel(9),y2),oneY),six));
 N[9][9]=mul(za,dx);N[10][9]=mul(za,axy);N[10][10]=mul(za,dy);
 for(let i=5;i<=10;i++){
  const t=xs[i], u=sub(mul(BB(t),g[i]),mul(w[i],peval(IP,t)));
  const v=add(sub(mul(t,u),mul(CC(t),g[i])),mul(w[i],peval(II,t)));
  const v2=sub(add(mul(Lx(t),g[i]),i===8?product([nu,w[8],Hcx(aa)]):[]),mul(w[i],MMx(t)));
  const rhs=[u,v,v2].map((a,k)=>sub(a,sum([4,8,9,10].filter(j=>j<=i).map(j=>product([N[i][j],V[j],xp[j][k]])))));
  const ids=[5,6,7].filter(j=>j<=i), coeffs=solve(ids.map(j=>xs[j]),rhs.slice(0,ids.length),0);
  for(let k=ids.length;k<3;k++)if(!eq(sum(coeffs.map((a,j)=>mul(a,xp[ids[j]][k]))),rhs[k]))throw Error("V moment "+i+" "+k);
  ids.forEach((j,k)=>N[i][j]=divide(coeffs[k],g[j]));
 }
 for(const i of idx)N[11][i]=product([za,rel(i),lam]);
 N[11][11]=scale(za,two);N[12][11]=N[11][11];
 for(const i of idx)N[12][i]=sub(sub(oo,xs[i]),sum(N.slice(0,12).map(row=>row[i])));
 const A=Array.from({length:13},(_,i)=>Array.from({length:13},(_,j)=>mul(z,N[12-j][12-i])));
 const cc=xs.slice().reverse().map(x=>sub(one,mul(z,x)));
 if(A.some((row,i)=>!eq(sum(row),cc[i])))throw Error("row sum");
 if(A.some((row,i)=>row.slice(i+1).some(x=>x.length)))throw Error("not triangular");
 return {A,b:w.slice().reverse(),cc};
}

function check(model){
 const mm=model.A, bb=model.b;
 const mv=xs=>mm.map(row=>sum(row.map((x,i)=>mul(x,xs[i]))));
 const dot=(b,x)=>sum(b.map((v,i)=>mul(v,x[i])));
 const forests=[ [Array(14).fill([1])] ], trees=[[]];
 for(let M=0;M<=10;M++){
  const rhs=scalarInv(M+1);
  for(const vec of forests[M]){
   const disc=sub(dot(bb,vec),scale(vec[13],rhs));
   if(disc.length)return {order:M+1,defectNorm:resultant(F,disc),ranks:forests.map(x=>x.length)};
  }
  if(M===10)break;
  const B=M+1;
  trees[B]=forests[M].map(vec=>[...mv(vec),scale(vec[13],rhs)]);
  const basis=[], pivots=[];
  function adjoin(v){
   for(let i=0;i<pivots.length;i++){
    const q=v[pivots[i]];
    if(q.length)v=v.map((w,k)=>sub(w,mul(q,basis[i][k])));
   }
   const j=v.findIndex(x=>asPrime(x).length);
   if(j<0){if(v.some(x=>x.length))throw Error("nonzero nonunit forest remainder");return;}
   const invV=inverse(v[j]);basis.push(v.map(x=>mul(x,invV)));pivots.push(j);
  }
  for(let t=1;t<=B;t++)for(const v of trees[t])for(const u of forests[B-t])adjoin(v.map((x,i)=>mul(x,u[i])));
  forests.push(basis);
 }
 let tall=Array(13).fill([1]);for(let n=1;n<=11;n++)tall=mv(tall);
 const tallDefect=sub(scale(dot(bb,tall),479001600%m),[1]);
 return {through:11,ranks:forests.map(x=>x.length),tallDefectNorm:resultant(F,tallDefect)};
}

const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const indices=process.argv[3]===undefined?orders.map((_,i)=>i):[Number(process.argv[3])];
for(const i of indices)for(let orientation=0;orientation<2;orientation++){
 const order=orders[i];
 const model=make(order,orientation);
 if(model.A[0][0].length||!asPrime(model.A[1][1]).length||!eq(model.cc[1],model.cc[4]))throw Error("DIRK or tied clock");
 if(process.env.RK_LITERAL&&i===0&&orientation===0)writeFileSync(process.env.RK_LITERAL,JSON.stringify({prime:p,exponent:e,modulus:F,A:model.A,b:model.b,c:model.cc})+"\n");
 const result=check(model);
 if(!rrCheck||result.through!==11||!result.tallDefectNorm)throw Error(JSON.stringify({order,orientation,rrCheck,result}));
 console.log(JSON.stringify({exponent:e,order,orientation,secondDiagonalNorm:resultant(F,model.A[1][1]),...result}));
}
