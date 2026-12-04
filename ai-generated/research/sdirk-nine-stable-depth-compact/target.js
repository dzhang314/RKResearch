"use strict";
const fs=require("node:fs");
const path=require("node:path");
const old=JSON.parse(fs.readFileSync(path.join(__dirname,"../sdirk-nine-stable-depth/upper.expected.txt"),"utf8"));
const current=fs.readFileSync(path.join(__dirname,"exact.expected.txt"),"utf8").trim().split("\n").map(JSON.parse);
if(current.length!==2)throw Error("missing implementation");
for(const method of current){
  if(method.numeratorScale!==old.numeratorScale||
     JSON.stringify(method.numerator)!==JSON.stringify([...old.numerator,"0"])){
    throw Error("stability numerator differs from the established L-stable target");
  }
}
console.log("Both exact numerators reproduce the previously certified L-stable function.");
