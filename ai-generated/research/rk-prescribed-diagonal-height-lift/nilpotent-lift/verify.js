"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const base=fs.readFileSync(path.join(__dirname,"../verify.js"),"utf8");
if(crypto.createHash("sha256").update(base).digest("hex")!=="13f39902f1489b0d810ee48edcaf800de840fd17cc672110e985be47e29700d4")throw Error("parent helper SHA256 mismatch");
const cut=base.indexOf("let stageCoordinates=0,outputCoordinates=0");
if(cut<0)throw Error("parent helper prefix missing");
const body=fs.readFileSync(path.join(__dirname,"supplement.js"),"utf8");
const result=new Function(base.slice(0,cut)+body+"\nreturn receipt;")();
console.log(JSON.stringify(result,null,2));
