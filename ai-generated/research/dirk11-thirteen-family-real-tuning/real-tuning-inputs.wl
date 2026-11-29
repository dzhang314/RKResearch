co=ToExpression /@ Import[$ScriptCommandLine[[2]],"RawJSON"]; fn=FromDigits[Reverse[co],x]; pr=Import[$ScriptCommandLine[[3]],"RawJSON"]; na=ToExpression/@pr["a_numerator"]; np=ToExpression/@pr["p0_numerator"];
den=10^400; T=49898940326153745887083539334598098849623833636168814344480370;
mm[u_,v_]:=With[{l=Flatten[Outer[Times,u,v]]},{Floor[Min[l]/den],Ceiling[Max[l]/den]}];
aa[u_,v_]:=u+v; sc[u_,k_]:=Sort[k u];
ev[P_,z_]:=Fold[aa[mm[#1,z],{#2 den,#2 den}]&, {0,0},Reverse[P]];
sg[u_]:=If[u[[1]]>0,1,If[u[[2]]<0,-1,0]];
dv[u_,v_]:=If[sg[v]==0,Throw["zero denominator"],With[{q=Flatten[Outer[(#1 den/#2)&,u,v]]},{Floor[Min[q]],Ceiling[Max[q]]}]];
roots=Table[Root[Function[x,Evaluate[fn]],k],{k,1,10}];
isl={{4/9,5/11},{5/11,17/35},{17/35,1/2},{1/2,3/5},{3/5,5/8},{5/8,2/3},{13/19,11/16},{4/5,5/6},{8/9,9/10},{9/10,1}};
rc=Table[Module[{z,za,pa,safe,a0,ii=isl[[i]],gap=10^30},a0=Floor[N[roots[[i]],440]den];z={a0-gap,a0+gap};safe=sg[ev[co,{First[z],First[z]}]]*sg[ev[co,{Last[z],Last[z]}]];If[!(safe==-1&&ii[[1]]<z[[1]]/den<z[[2]]/den<ii[[2]]),Throw[{"bad enclosure",i,safe}]];
ell=sc[mm[ev[{0,0,0,0,0,1},z],ev[{1,-14,56,-84,42},z]],132];
ellp=mm[ell,ell];ellp=mm[ellp,ellp];
fp=ev[Table[k co[[k+1]],{k,1,360}],z];
za=dv[ev[na,z],sc[mm[ell,fp],T^9]];
pa=dv[ev[np,z],sc[mm[ellp,fp],2T^36]];
{Floor[z/10^338] /. {x_Integer,y_Integer}:>{x,y+1}, {Floor[za[[1]]/10^338],Ceiling[za[[2]]/10^338]}, {Floor[pa[[1]]/10^338],Ceiling[pa[[2]]/10^338]}}],{i,10}];
Export[$ScriptCommandLine[[4]],Map[ToString,rc,{3}],"RawJSON"]
