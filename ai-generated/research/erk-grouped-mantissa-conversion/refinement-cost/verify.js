"use strict";
// Reuse pinned exact arithmetic and tree recursion from the parent packet, without duplicating it.
const fs=require("fs"), path=require("path"), crypto=require("crypto");
const source=fs.readFileSync(path.join(__dirname,"../verify.js"),"utf8");
const hash=crypto.createHash("sha256").update(source).digest("hex");
if(hash!== "1343218081ce73feaebbc0ce517ecc3c9fd770d7e03d49c9de515922a225046d")throw Error("parent verifier hash mismatch");
const split=source.indexOf("const receipt=");
if(split<0)throw Error("missing exact-helper boundary");
const supplement=fs.readFileSync(path.join(__dirname,"supplement.js"),"utf8");
new Function("console",source.slice(0,split)+"\n"+supplement)(console);
