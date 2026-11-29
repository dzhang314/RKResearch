"""Emit exact native ingress from the frozen algebraic literal, not a floating refit."""
import gzip,json,sys
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
src=Path(sys.argv[1])
with gzip.open(src,'rt')as f:D=json.load(f)
pfx='52393576689567345477809458474543221614514244939614654251976445165271358770602000'
den=10**len(pfx);lo=int(pfx);hi=lo+1
def integer(cs):
    a=list(map(Fraction,cs));m=lcm(*(c.denominator for c in a))
    return [int(t*m)for t in a],m
P,_=integer(D['vpoly']);T,dT=integer(D['t']);S,dS=integer(D['s2'])
assert len(P)==29 and gcd(*P)==1
assert D['bush'][1]==[]
Bu,dB=integer(D['bush'][0])
pol=lambda p:'['+', '.join('('+str(a)+')'if a<0 else str(a)for a in p)+']'
code=['import Congruence','namespace ERK12Native.Root','open ERK12Native Lean.Grind',
      'set_option maxRecDepth 8192','set_option maxHeartbeats 0']
for n,c in (('rootPoly',P),('tNum',T),('s2Num',S),('bushNum',Bu),('basePoly',[11,0,-154,0,231]),
            ('sumPoly',[10,0,-116,0,154]),('productPoly',[5,0,-30,0,33])):
    code.append(f'def {n} : List Int := {pol(c)}')
for n,c in (('tDen',dT),('s2Den',dS),('bushDen',dB),('bracketDen',den),('bracketLo',lo),('bracketHi',hi),('leading',P[-1])):
    code.append(f'def {n} : Int := {c}')
sgn=lambda cs,num,d:sum(a*num**j*d**(len(cs)-j)for j,a in enumerate(cs))
sg=sgn(P,lo,den)
assert sg*sgn(P,hi,den)<0
a,b=('0 < hnum bracketLo bracketDen rootPoly','hnum bracketHi bracketDen rootPoly < 0')if sg>0 else(
     'hnum bracketLo bracketDen rootPoly < 0','0 < hnum bracketHi bracketDen rootPoly')
code+=[f'theorem bracketSigns : ({a}) ∧ ({b}) := by decide +kernel',
       'theorem scales : 0 < bracketDen ∧ 0 < tDen ∧ 0 < s2Den ∧ 0 < bushDen := by decide +kernel',
       'theorem bracketGuards : 0 < bracketLo ∧ bracketLo < bracketHi ∧ bracketDen < 2*bracketLo ∧ 5*bracketHi < 3*bracketDen := by decide +kernel',
       'theorem leadingIdentity : rootPoly.getLastD 0 = leading := by decide +kernel',
       'theorem leadingPos : 0 < leading := by decide +kernel',
       'def tLow := add (smul 5 tNum) [-(4*tDen)]',
       'def tHigh := add [-1] []  -- replaced below']
code[-1]='def tHigh := add [9*tDen] (smul (-10) tNum)'
code+=['def sHigh := add [s2Den] (smul (-25) s2Num)',
       'def bushLow := add (smul 10000000000 bushNum) [-(7873*bushDen)]',
       'def bushHigh := add [7874*bushDen] (smul (-10000000000) bushNum)',
       'theorem tLowSign : 0 < lowerNum tLow bracketLo bracketHi bracketDen := by decide +kernel',
       'theorem tHighSign : 0 < lowerNum tHigh bracketLo bracketHi bracketDen := by decide +kernel',
       'theorem sLowSign : 0 < lowerNum s2Num bracketLo bracketHi bracketDen := by decide +kernel',
       'theorem sHighSign : 0 < lowerNum sHigh bracketLo bracketHi bracketDen := by decide +kernel',
       'theorem bushLowSign : 0 < lowerNum bushLow bracketLo bracketHi bracketDen := by decide +kernel',
       'theorem bushHighSign : 0 < lowerNum bushHigh bracketLo bracketHi bracketDen := by decide +kernel',
       'def sumNumerator := add (mul basePoly (add (smul (tDen^2) s2Num) (smul s2Den (mul tNum tNum))))',
       '  (smul (-(s2Den*tDen^2)) sumPoly)',
       'def productNumerator := add (smul 3 (mul basePoly (mul s2Num (mul tNum tNum))))',
       '  (smul (-(s2Den*tDen^2)) productPoly)',
       'theorem sumCertificate : check rootPoly sumNumerator = true := by decide +kernel',
       'theorem productCertificate : check rootPoly productNumerator = true := by decide +kernel',
       'attribute [local instance] Lean.Grind.Ring.intCast',
       'theorem meshIdentities {K : Type} [Field K] (v : K) (hv : ev v rootPoly=0) (hl : (Int.cast leading : K)≠0) :',
       '    ev v sumNumerator=0 ∧ ev v productNumerator=0 :=',
       '  ⟨check_sound v hv (by rw [leadingIdentity]; exact hl) sumCertificate,',
       '   check_sound v hv (by rw [leadingIdentity]; exact hl) productCertificate⟩',
       'end ERK12Native.Root',
       '#print axioms ERK12Native.Root.bracketSigns',
       '#print axioms ERK12Native.Root.tLowSign',
       '#print axioms ERK12Native.Root.bushHighSign',
       '#print axioms ERK12Native.Root.meshIdentities']
Path(sys.argv[2]).write_text('\n'.join(code)+'\n')
