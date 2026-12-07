"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const base=fs.readFileSync(path.join(__dirname,"../same-support-order3-radix/verify.js"),"utf8");
if(crypto.createHash("sha256").update(base).digest("hex")!=="525de51e80133631175c2d97a5c6199d89886d59f0fe043abf66112f3b6474e8")throw Error("pinned helper SHA256 mismatch");
const cut=base.indexOf("function main()");if(cut<0)throw Error("helper prefix missing");
const supplement=fs.readFileSync(path.join(__dirname,"supplement.js"),"utf8");
console.log(JSON.stringify(new Function(base.slice(0,cut)+supplement+"\nreturn main();")(),null,2));
