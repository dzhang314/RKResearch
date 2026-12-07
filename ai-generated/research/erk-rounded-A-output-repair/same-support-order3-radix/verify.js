"use strict";
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
class Q {
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);this.n=n/g;this.d=d/g}
 add(b){return new Q(this.n*b.d+b.n*this.d,this.d*b.d)}
 neg(){return new Q(-this.n,this.d)}
 sub(b){return this.add(b.neg())}
 mul(b){return new Q(this.n*b.n,this.d*b.d)}
 div(b){return new Q(this.n*b.d,this.d*b.n)}
 abs(){return new Q(abs(this.n),this.d)}
 eq(b){return this.n===b.n&&this.d===b.d}
 lt(b){return this.n*b.d<b.n*this.d}
 le(b){return !b.lt(this)}
 pow(n){if(n<0)return new Q(this.d**BigInt(-n),this.n**BigInt(-n));return new Q(this.n**BigInt(n),this.d**BigInt(n))}
 str(){return this.d===1n?String(this.n):String(this.n)+"/"+String(this.d)}
}
const q=(n,d=1)=>new Q(n,d), Z=q(0), O=q(1);
const max=(a,b)=>a.lt(b)?b:a;
const assert=(s,msg="assertion")=>{if(!s)throw Error(msg)};
function strip23(n){n=abs(n);if(!n)return {m:0,n:0,rest:0n};let m=0,k=0;while(n%2n===0n){n/=2n;m++}while(n%3n===0n){n/=3n;k++}return {m,n:k,rest:n}}
const in6=x=>strip23(x.d).rest===1n;
const unit6=x=>strip23(x.n).rest===1n&&in6(x);
function format6(x,p){if(!x.n)return true;const f=strip23(x.d);if(f.rest!==1n)return false;const N=Math.max(f.m,f.n);let k=abs(x.n)*2n**BigInt(N-f.m)*3n**BigInt(N-f.n);while(k%6n===0n)k/=6n;return k<6n**BigInt(p)}
const up=(m,n,s=1)=>q(s).mul(q(2).pow(m)).mul(q(3).pow(n));
function sqrti(x){assert(x>=0n);if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){const b=(a+x/a)>>1n;if(b>=a)return a;a=b}}
function sqrtq(x){if(x.n<0n)return null;const a=sqrti(x.n),b=sqrti(x.d);return a*a===x.n&&b*b===x.d?new Q(a,b):null}
function tab3(a,e,c){const b3=q(1,6).div(a.mul(e)),b2=q(1,2).sub(b3.mul(c)).div(a),b1=O.sub(b2).sub(b3),d=c.sub(e);return {a,e,c,d,b1,b2,b3}}
function paid3(t){const {a,e,c,d,b1,b2,b3}=t;assert(c.eq(d.add(e))&&b1.add(b2).add(b3).eq(O));assert(b2.mul(a).add(b3.mul(c)).eq(q(1,2)));assert(b2.mul(a.pow(2)).add(b3.mul(c.pow(2))).eq(q(1,3)));assert(b3.mul(e).mul(a).eq(q(1,6)));return t}
function check3(t){paid3(t);assert(unit6(t.a)&&unit6(t.e)&&unit6(t.b3));assert(Object.values(t).every(in6));return t}
function witness(p){const a0=q(5,12),e0=q(8,15),d0=q(2,15),r0=q(4,45);let best=r0,bestA=q(1,2),hits=0;for(let m=-p;m<=p+1;m++){for(let n=-p;n<=p-2;n++){const a=up(m,n);if(a0.sub(a).abs().lt(r0)||a0.sub(a).abs().eq(r0)){const e=q(2,9).div(a),d=q(2,3).sub(e),r=max(a.sub(a0).abs(),e.sub(e0).abs());if(!r.le(r0)||!Z.lt(d)||!format6(a,p)||!format6(e,p)||!format6(d,p))continue;hits++;if(r.lt(best)){best=r;bestA=a}}}}assert(hits);const t=check3(tab3(bestA,q(2,9).div(bestA),q(2,3)));assert(t.b2.eq(Z)&&t.b1.eq(q(1,4))&&t.b3.eq(q(3,4)));assert(Object.values(t).every(x=>format6(x,p)));assert(q(1,72).mul(q(2).pow(-p)).le(best));return {p,units:hits,a:bestA.str(),delta:best.str()}}

const cmp=(a,b)=>a.lt(b)?-1:b.lt(a)?1:0;
function orbit(x){const y=O.sub(x);return [x,y,O.div(x),O.div(y),x.div(x.sub(O)),x.sub(O).div(x)]}
function serial(a){const e=q(3).mul(a).mul(O.sub(a));return tab3(a,e,e)}
function firstZero(t){const a=O.add(t).div(q(2)),c=q(1,2).sub(O.div(q(6).mul(t))),b3=q(3).mul(t.pow(2)).div(O.add(q(3).mul(t.pow(2)))),e=O.div(q(6).mul(a).mul(b3));return tab3(a,e,c)}
function middleZero(a){return tab3(a,q(2,9).div(a),q(2,3))}
function dist(x,y){return ["a","e","d","b1","b2","b3"].map(k=>x[k].sub(y[k]).abs()).reduce(max,Z)}
function formatB(x,B,p){if(!x.n)return true;B=BigInt(B);let d=x.d,N=0;while(d>1n){const g=gcd(d,B);if(g===1n)return false;d/=g;N++}let k=abs(x.n)*(B**BigInt(N)/x.d);while(k%B===0n)k/=B;return k<B**BigInt(p)}
function Qrad(powers,r){const B=powers.reduce((x,y)=>x*y,1n);let Qr=1n;for(let m=0;m<1<<powers.length;m++){let U=1n;for(let i=0;i<powers.length;i++)if(m>>i&1)U*=powers[i];const V=(B/U)**BigInt(r-1),v=U<V?U:V;if(v>Qr)Qr=v}assert(Qr**BigInt(r)<=B**BigInt(r-1)&&Qr<B);return Qr}
function main(){
 const vals=new Map();for(const v of [q(1,2),q(1,3),q(1,4),q(1,9)])for(const a of orbit(v))vals.set(a.str(),a);
 const as=[...vals.values()].sort(cmp);assert(as.length===21);
 const serialTables=as.map(a=>{assert(unit6(a)&&unit6(O.sub(a)));return check3(serial(a))});
 assert(serialTables.every(t=>t.b1.n!==0n));
 const nonnegative=serialTables.filter(t=>Object.values(t).every(v=>Z.le(v))).map(t=>t.a.str());
 assert(JSON.stringify(nonnegative)===JSON.stringify(["1/3","1/2","2/3","3/4","8/9"]));
 let unitTests=0, hits=0;
 for(const s of [-1,1])for(let m=-64;m<=64;m++)for(let n=-64;n<=64;n++){
   const a=up(m,n,s);unitTests++;if(unit6(O.sub(a))){assert(vals.has(a.str()));hits++}
 }
 assert(hits===21);
 const ts=as.map(a=>a.neg()).filter(t=>unit6(O.add(q(3).mul(t.pow(2))))).sort(cmp);
 assert(JSON.stringify(ts.map(t=>t.str()))===JSON.stringify(["-1/3","1/3","1"]));
 const first=ts.map(t=>{const x=check3(firstZero(t));assert(x.b1.eq(Z)&&x.d.n!==0n);return ["a","c","e","d","b2","b3"].map(k=>x[k].str())});
 assert(JSON.stringify(first)===JSON.stringify([["1/3","1","2","-1","3/4","1/4"],["2/3","0","1","-1","3/4","1/4"],["1","1/3","2/9","1/9","1/4","3/4"]]));
 let middleTests=0;
 for(const s of [-1,1])for(let m=-10;m<=10;m++)for(let n=-10;n<=10;n++){
   const x=check3(middleZero(up(m,n,s)));assert(x.b2.eq(Z)&&x.b1.eq(q(1,4))&&x.b3.eq(q(3,4)));assert(x.d.eq(Z)===x.a.eq(q(1,3)));middleTests++
 }
 const pool=[];for(const s of [-1,1])for(let m=-4;m<=4;m++)for(let n=-4;n<=4;n++)pool.push(up(m,n,s));
 let pairs=0,roots=0,full=0,serialHits=0,firstHits=0,middleHits=0;
 for(const a of pool)for(const e of pool){
   pairs++;const D=a.pow(2).add(q(4).mul(a).mul(e).mul(q(2).sub(q(3).mul(a)))),s=sqrtq(D);
   if(s===null)continue;
   for(const c of s.n===0n?[a.div(q(2))]:[a.add(s).div(q(2)),a.sub(s).div(q(2))]){
     const x=check3(tab3(a,e,c));roots++;
     let sparse=false;
     if(x.d.eq(Z)){assert(vals.has(a.str()));serialHits++;sparse=true}
     if(x.b1.eq(Z)){assert(ts.some(t=>t.eq(q(2).mul(a).sub(O))));firstHits++;sparse=true}
     if(x.b2.eq(Z)){assert(x.c.eq(q(2,3))&&x.a.mul(x.e).eq(q(2,9)));middleHits++;sparse=true}
     if(!sparse)full++;
   }
 }
 const tar=paid3(serial(q(3,5))),winner=check3(serial(q(2,3)));
 assert(tar.e.eq(q(18,25))&&tar.b1.eq(q(79,324))&&tar.b2.eq(q(10,27))&&tar.b3.eq(q(125,324)));
 assert(dist(tar,winner).eq(q(1,15))&&Object.values(winner).every(x=>format6(x,3)));
 assert(serialTables.every(t=>q(1,15).le(dist(tar,t))));
 const tar2=paid3(middleZero(q(5,12)));assert(tar2.e.eq(q(8,15))&&tar2.d.eq(q(2,15)));
 const minima=[2,3,4,5,6,8,12,16,24,32,48,64,96,128].map(witness);
 assert(minima.map(x=>x.delta).join(",")==="1/30,1/30,7/240,7/240,8/1215,8/1215,37/61440,37/61440,37/61440,37/61440,37/61440,37/61440,22669238058443520664/44314690598262505479645,22669238058443520664/44314690598262505479645");
 // General fixed-product unit denominator test. L=1, factors in [1/B,B].
 const radixCases=[[[2n,3n],[2,3]],[[4n,3n],[2,3]],[[2n,9n],[2,3]],[[2n,3n,5n],[2,3,5]],[[4n,3n,5n],[2,3,5]],[[8n,9n],[2,3]],[[2n,3n,5n,7n],[2,3,5,7]]];
 const radixResults=[];
 for(const [powers,primes] of radixCases){
   const B=powers.reduce((x,y)=>x*y,1n),Q2=Qrad(powers,2),Q3=Qrad(powers,3),L=new Q(1n,B),U=new Q(B);
   const inBox=x=>L.le(x.abs())&&x.abs().le(U);
   function gen(i,x,out){if(i===primes.length){if(inBox(x))out.push(x);return}for(let e=-3;e<=3;e++)gen(i+1,x.mul(q(primes[i]).pow(e)),out)}
   let units=[];gen(0,O,units);units.sort(cmp);let r2=0,r3=0;
   for(let p=1;p<=8;p++){
     const allowed=units.filter(x=>formatB(x,B,p));
     for(const x of allowed){
       const y=O.div(x);
       if(formatB(y,B,p)){
         assert(inBox(y)&&x.mul(y).eq(O));
         const cap=B*Q2**BigInt(p);assert(x.d<=cap&&y.d<=cap);r2++;
       }
     }
     // Deterministically cap the sample size, while taking dispersed pairs.
     for(let i=0;i<allowed.length;i++)for(let j=0;j<allowed.length;j+=Math.max(1,Math.floor(allowed.length/32))){
       const x=allowed[i],y=allowed[j],z=O.div(x.mul(y));
       if(inBox(z)&&formatB(z,B,p)){
         assert(x.mul(y).mul(z).eq(O));const cap=B*Q3**BigInt(p);
         assert(x.d<=cap&&y.d<=cap&&z.d<=cap);r3++;
       }
     }
   }
   radixResults.push({B:String(B),Q2:String(Q2),Q3:String(Q3),pairChecks:r2,tripleChecks:r3});
 }
 assert(radixResults[0].Q2==="2"&&radixResults[0].Q3==="3");
 return {status:"PASS",unitEquationChecks:unitTests,unitEquationSolutions:hits,serialA:as.map(a=>a.str()),nonnegativeSerial:nonnegative,firstZeroTables:first,middleChartChecks:middleTests,unitPairQuadratics:pairs,rationalRoots:roots,fullSupportRoots:full,serialRoots:serialHits,firstZeroRoots:firstHits,middleZeroRoots:middleHits,serialExampleMinimum:"1/15",radixProductDenominator:radixResults,denseChartFiniteMinima:minima};
}

console.log(JSON.stringify(main(),null,2));
