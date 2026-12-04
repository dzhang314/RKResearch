"use strict";
const fact = n => { let q=1n; for(let j=2;j<=n;j++) q*=BigInt(j); return q; };
const choose = (n,k) => k<0||k>n?0n:fact(n)/(fact(k)*fact(n-k));
const sign = k => k%2?-1n:1n;
const scale = 10n**10n*fact(10);
const numerator = Array.from({length:11},(_,k)=>{
  if(k===10)return 3n*scale;
  let w=0n;
  for(let j=0;j<=k;j++) w+=sign(k-j)*choose(11,k-j)*83n**BigInt(j)*(scale/(10n**BigInt(j)*fact(j)));
  return w;
});
function coefficient(k){
  return numerator.reduce((sum,p,j)=>sum+p*choose(11-j,k-j),0n);
}
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a;}
function reduced(n,d){const g=gcd(n,d)*(d<0n?-1n:1n);return [String(n/g),String(d/g)];}
const z8=coefficient(9),z9=coefficient(10),z10=coefficient(11);
const muNum=Array.from({length:9},(_,j)=>choose(8,j)*(-10n)**BigInt(8-j)*83n**BigInt(j)*(fact(9)/fact(j+1))).reduce((a,b)=>a+b,0n);
const muDen=83n**8n*fact(9);
if(z8*10n**9n*muDen!==muNum*scale*83n**9n||!muNum) throw Error("order-nine moment");
const alpha=reduced(10n*z9,83n*z8), beta=reduced(100n*z10,83n**2n*z8);
console.log(JSON.stringify({alpha,beta,mu8:reduced(muNum,muDen)}));
