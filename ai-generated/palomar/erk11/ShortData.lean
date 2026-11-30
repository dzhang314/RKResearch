module

public import ShortData00
public import ShortData01
public import ShortData02
public import ShortData03
public import ShortData04
public import ShortData05
public import ShortData06
public import ShortData07
public import ShortData08
public import ShortData09
public import ShortData10
public import ShortData11
public import ShortData12
public import ShortData13
public import ShortData14
public import ShortData15
public import ShortData16
public import ShortData17
public import ShortData18
public import ShortData19
public import ShortData20
public import ShortData21
public import ShortData22
public import ShortData23
public import ShortData24
public import ShortData25
public import ShortData26
public import ShortData27
public import ShortData28
public import ShortData29
public import ShortData30
public import ShortData31
public import ShortData32
public import ShortData33
public import ShortData34
public import ShortData35
public import ShortData36
public import ShortData37
public import ShortData38
public import ShortData39
public import ShortData40
public import ShortData41
public import ShortData42
public import ShortData43
public import ShortData44
public import ShortData45
public import ShortData46
public import ShortData47
public import ShortData48
public import ShortData49
public import ShortData50
public import ShortData51
public import ShortData52
public import ShortData53
public import ShortData54

@[expose] public section
namespace ERKShort
def lookup (i : Nat) : Array Int := match i/24 with
 | 0 => tab0 (i%24)
 | 1 => tab1 (i%24)
 | 2 => tab2 (i%24)
 | 3 => tab3 (i%24)
 | 4 => tab4 (i%24)
 | 5 => tab5 (i%24)
 | 6 => tab6 (i%24)
 | 7 => tab7 (i%24)
 | 8 => tab8 (i%24)
 | 9 => tab9 (i%24)
 | 10 => tab10 (i%24)
 | 11 => tab11 (i%24)
 | 12 => tab12 (i%24)
 | 13 => tab13 (i%24)
 | 14 => tab14 (i%24)
 | 15 => tab15 (i%24)
 | 16 => tab16 (i%24)
 | 17 => tab17 (i%24)
 | 18 => tab18 (i%24)
 | 19 => tab19 (i%24)
 | 20 => tab20 (i%24)
 | 21 => tab21 (i%24)
 | 22 => tab22 (i%24)
 | 23 => tab23 (i%24)
 | 24 => tab24 (i%24)
 | 25 => tab25 (i%24)
 | 26 => tab26 (i%24)
 | 27 => tab27 (i%24)
 | 28 => tab28 (i%24)
 | 29 => tab29 (i%24)
 | 30 => tab30 (i%24)
 | 31 => tab31 (i%24)
 | 32 => tab32 (i%24)
 | 33 => tab33 (i%24)
 | 34 => tab34 (i%24)
 | 35 => tab35 (i%24)
 | 36 => tab36 (i%24)
 | 37 => tab37 (i%24)
 | 38 => tab38 (i%24)
 | 39 => tab39 (i%24)
 | 40 => tab40 (i%24)
 | 41 => tab41 (i%24)
 | 42 => tab42 (i%24)
 | 43 => tab43 (i%24)
 | 44 => tab44 (i%24)
 | 45 => tab45 (i%24)
 | 46 => tab46 (i%24)
 | 47 => tab47 (i%24)
 | 48 => tab48 (i%24)
 | 49 => tab49 (i%24)
 | 50 => tab50 (i%24)
 | 51 => tab51 (i%24)
 | 52 => tab52 (i%24)
 | 53 => tab53 (i%24)
 | 54 => tab54 (i%24)
 | _ => #[]
end ERKShort
