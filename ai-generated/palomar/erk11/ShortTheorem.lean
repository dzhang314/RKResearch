module

public import ShortChecked00
public import ShortChecked01
public import ShortChecked02
public import ShortChecked03
public import ShortChecked04
public import ShortChecked05
public import ShortChecked06
public import ShortChecked07
public import ShortChecked08
public import ShortChecked09
public import ShortChecked10
public import ShortChecked11
public import ShortChecked12
public import ShortChecked13
public import ShortChecked14
public import ShortChecked15
public import ShortChecked16
public import ShortChecked17
public import ShortChecked18
public import ShortChecked19
public import ShortChecked20
public import ShortChecked21
public import ShortChecked22
public import ShortChecked23
public import ShortChecked24
public import ShortChecked25
public import ShortChecked26
public import ShortChecked27
public import ShortChecked28
public import ShortChecked29
public import ShortChecked30
public import ShortChecked31
public import ShortChecked32
public import ShortChecked33
public import ShortChecked34
public import ShortChecked35
public import ShortChecked36
public import ShortChecked37
public import ShortChecked38
public import ShortChecked39
public import ShortChecked40
public import ShortChecked41
public import ShortChecked42
public import ShortChecked43
public import ShortChecked44
public import ShortChecked45
public import ShortChecked46
public import ShortChecked47
public import ShortChecked48
public import ShortChecked49
public import ShortChecked50
public import ShortChecked51
public import ShortChecked52
public import ShortChecked53
public import ShortChecked54
public import ShortFinal0
public import ShortFinal1
public import ShortFinal2
public import ShortFinal3
public import ShortFinal4
public import ShortFinal5
public import ShortFinal6
public import ShortFinal7

@[expose] public section
namespace ERKShort
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem of_page {a n i : Nat} (h : pageOK a n=true) (lo : a≤i) (hi : i<a+n) :
    line i = some (logged i) := by
  have hp:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change lineOK (a+(i-a))=true at hp
  have hh : a+(i-a)=i := by omega
  rw [hh] at hp
  exact of_decide_eq_true hp

theorem all_registers (i : Nat) (hi : i<1304) : line i=some (logged i) := by
  by_cases h0 : i<24
  · exact of_page page00 (by omega) (by omega)
  by_cases h1 : i<48
  · exact of_page page01 (by omega) (by omega)
  by_cases h2 : i<72
  · exact of_page page02 (by omega) (by omega)
  by_cases h3 : i<96
  · exact of_page page03 (by omega) (by omega)
  by_cases h4 : i<120
  · exact of_page page04 (by omega) (by omega)
  by_cases h5 : i<144
  · exact of_page page05 (by omega) (by omega)
  by_cases h6 : i<168
  · exact of_page page06 (by omega) (by omega)
  by_cases h7 : i<192
  · exact of_page page07 (by omega) (by omega)
  by_cases h8 : i<216
  · exact of_page page08 (by omega) (by omega)
  by_cases h9 : i<240
  · exact of_page page09 (by omega) (by omega)
  by_cases h10 : i<264
  · exact of_page page10 (by omega) (by omega)
  by_cases h11 : i<288
  · exact of_page page11 (by omega) (by omega)
  by_cases h12 : i<312
  · exact of_page page12 (by omega) (by omega)
  by_cases h13 : i<336
  · exact of_page page13 (by omega) (by omega)
  by_cases h14 : i<360
  · exact of_page page14 (by omega) (by omega)
  by_cases h15 : i<384
  · exact of_page page15 (by omega) (by omega)
  by_cases h16 : i<408
  · exact of_page page16 (by omega) (by omega)
  by_cases h17 : i<432
  · exact of_page page17 (by omega) (by omega)
  by_cases h18 : i<456
  · exact of_page page18 (by omega) (by omega)
  by_cases h19 : i<480
  · exact of_page page19 (by omega) (by omega)
  by_cases h20 : i<504
  · exact of_page page20 (by omega) (by omega)
  by_cases h21 : i<528
  · exact of_page page21 (by omega) (by omega)
  by_cases h22 : i<552
  · exact of_page page22 (by omega) (by omega)
  by_cases h23 : i<576
  · exact of_page page23 (by omega) (by omega)
  by_cases h24 : i<600
  · exact of_page page24 (by omega) (by omega)
  by_cases h25 : i<624
  · exact of_page page25 (by omega) (by omega)
  by_cases h26 : i<648
  · exact of_page page26 (by omega) (by omega)
  by_cases h27 : i<672
  · exact of_page page27 (by omega) (by omega)
  by_cases h28 : i<696
  · exact of_page page28 (by omega) (by omega)
  by_cases h29 : i<720
  · exact of_page page29 (by omega) (by omega)
  by_cases h30 : i<744
  · exact of_page page30 (by omega) (by omega)
  by_cases h31 : i<768
  · exact of_page page31 (by omega) (by omega)
  by_cases h32 : i<792
  · exact of_page page32 (by omega) (by omega)
  by_cases h33 : i<816
  · exact of_page page33 (by omega) (by omega)
  by_cases h34 : i<840
  · exact of_page page34 (by omega) (by omega)
  by_cases h35 : i<864
  · exact of_page page35 (by omega) (by omega)
  by_cases h36 : i<888
  · exact of_page page36 (by omega) (by omega)
  by_cases h37 : i<912
  · exact of_page page37 (by omega) (by omega)
  by_cases h38 : i<936
  · exact of_page page38 (by omega) (by omega)
  by_cases h39 : i<960
  · exact of_page page39 (by omega) (by omega)
  by_cases h40 : i<984
  · exact of_page page40 (by omega) (by omega)
  by_cases h41 : i<1008
  · exact of_page page41 (by omega) (by omega)
  by_cases h42 : i<1032
  · exact of_page page42 (by omega) (by omega)
  by_cases h43 : i<1056
  · exact of_page page43 (by omega) (by omega)
  by_cases h44 : i<1080
  · exact of_page page44 (by omega) (by omega)
  by_cases h45 : i<1104
  · exact of_page page45 (by omega) (by omega)
  by_cases h46 : i<1128
  · exact of_page page46 (by omega) (by omega)
  by_cases h47 : i<1152
  · exact of_page page47 (by omega) (by omega)
  by_cases h48 : i<1176
  · exact of_page page48 (by omega) (by omega)
  by_cases h49 : i<1200
  · exact of_page page49 (by omega) (by omega)
  by_cases h50 : i<1224
  · exact of_page page50 (by omega) (by omega)
  by_cases h51 : i<1248
  · exact of_page page51 (by omega) (by omega)
  by_cases h52 : i<1272
  · exact of_page page52 (by omega) (by omega)
  by_cases h53 : i<1296
  · exact of_page page53 (by omega) (by omega)
  exact of_page page54 (by omega) (by omega)
theorem every_norm (i : Nat) (hi : i<8) : 2^40*off i<rad.natAbs ∧ 2^20*lip i<U.natAbs := by
  by_cases h0 : i=0
  · subst i; exact norm0
  by_cases h1 : i=1
  · subst i; exact norm1
  by_cases h2 : i=2
  · subst i; exact norm2
  by_cases h3 : i=3
  · subst i; exact norm3
  by_cases h4 : i=4
  · subst i; exact norm4
  by_cases h5 : i=5
  · subst i; exact norm5
  by_cases h6 : i=6
  · subst i; exact norm6
  have h : i=7 := by omega
  subst i; exact norm7
#print axioms all_registers
#print axioms every_norm
end ERKShort
