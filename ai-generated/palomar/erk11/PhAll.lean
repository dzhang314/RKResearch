module

public import PhChecked00
public import PhChecked01
public import PhChecked02
public import PhChecked03
public import PhChecked04
public import PhChecked05
public import PhChecked06
public import PhChecked07
public import PhChecked08
public import PhChecked09
public import PhChecked10
public import PhChecked11
public import PhChecked12
public import PhChecked13
public import PhChecked14
public import PhChecked15
public import PhChecked16
public import PhChecked17
public import PhChecked18
public import PhChecked19
public import PhChecked20
public import PhChecked21
public import PhChecked22
public import PhChecked23
public import PhChecked24
public import PhChecked25
public import PhChecked26
public import PhChecked27
public import PhChecked28
public import PhChecked29
public import PhChecked30
public import PhChecked31
public import PhChecked32
public import PhChecked33
public import PhChecked34
public import PhChecked35
public import PhChecked36
public import PhChecked37
public import PhChecked38
public import PhChecked39
public import PhChecked40
public import PhChecked41
public import PhChecked42
public import PhChecked43
public import PhChecked44
public import PhChecked45
public import PhChecked46
public import PhChecked47
public import PhChecked48
public import PhChecked49
public import PhChecked50
public import PhChecked51
public import PhChecked52
public import PhChecked53
public import PhChecked54
public import PhChecked55
public import PhChecked56
public import PhChecked57
public import PhChecked58
public import PhChecked59

@[expose] public section
namespace ERKPhysical
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem lookup_ok {a n i : Nat} (h:pageOK a n=true) (lo:a≤i) (hi:i<a+n) : line i=some (dbox i) := by
  have q:=List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  change lineOK (a+(i-a))=true at q
  rw [show a+(i-a)=i by omega] at q;exact of_decide_eq_true q

theorem all_guard (i : Nat) (hi : i<5993) : line i=some (dbox i) := by
  by_cases h0 : i<100
  · exact lookup_ok g0 (by omega) (by omega)
  by_cases h1 : i<200
  · exact lookup_ok g1 (by omega) (by omega)
  by_cases h2 : i<300
  · exact lookup_ok g2 (by omega) (by omega)
  by_cases h3 : i<400
  · exact lookup_ok g3 (by omega) (by omega)
  by_cases h4 : i<500
  · exact lookup_ok g4 (by omega) (by omega)
  by_cases h5 : i<600
  · exact lookup_ok g5 (by omega) (by omega)
  by_cases h6 : i<700
  · exact lookup_ok g6 (by omega) (by omega)
  by_cases h7 : i<800
  · exact lookup_ok g7 (by omega) (by omega)
  by_cases h8 : i<900
  · exact lookup_ok g8 (by omega) (by omega)
  by_cases h9 : i<1000
  · exact lookup_ok g9 (by omega) (by omega)
  by_cases h10 : i<1100
  · exact lookup_ok g10 (by omega) (by omega)
  by_cases h11 : i<1200
  · exact lookup_ok g11 (by omega) (by omega)
  by_cases h12 : i<1300
  · exact lookup_ok g12 (by omega) (by omega)
  by_cases h13 : i<1400
  · exact lookup_ok g13 (by omega) (by omega)
  by_cases h14 : i<1500
  · exact lookup_ok g14 (by omega) (by omega)
  by_cases h15 : i<1600
  · exact lookup_ok g15 (by omega) (by omega)
  by_cases h16 : i<1700
  · exact lookup_ok g16 (by omega) (by omega)
  by_cases h17 : i<1800
  · exact lookup_ok g17 (by omega) (by omega)
  by_cases h18 : i<1900
  · exact lookup_ok g18 (by omega) (by omega)
  by_cases h19 : i<2000
  · exact lookup_ok g19 (by omega) (by omega)
  by_cases h20 : i<2100
  · exact lookup_ok g20 (by omega) (by omega)
  by_cases h21 : i<2200
  · exact lookup_ok g21 (by omega) (by omega)
  by_cases h22 : i<2300
  · exact lookup_ok g22 (by omega) (by omega)
  by_cases h23 : i<2400
  · exact lookup_ok g23 (by omega) (by omega)
  by_cases h24 : i<2500
  · exact lookup_ok g24 (by omega) (by omega)
  by_cases h25 : i<2600
  · exact lookup_ok g25 (by omega) (by omega)
  by_cases h26 : i<2700
  · exact lookup_ok g26 (by omega) (by omega)
  by_cases h27 : i<2800
  · exact lookup_ok g27 (by omega) (by omega)
  by_cases h28 : i<2900
  · exact lookup_ok g28 (by omega) (by omega)
  by_cases h29 : i<3000
  · exact lookup_ok g29 (by omega) (by omega)
  by_cases h30 : i<3100
  · exact lookup_ok g30 (by omega) (by omega)
  by_cases h31 : i<3200
  · exact lookup_ok g31 (by omega) (by omega)
  by_cases h32 : i<3300
  · exact lookup_ok g32 (by omega) (by omega)
  by_cases h33 : i<3400
  · exact lookup_ok g33 (by omega) (by omega)
  by_cases h34 : i<3500
  · exact lookup_ok g34 (by omega) (by omega)
  by_cases h35 : i<3600
  · exact lookup_ok g35 (by omega) (by omega)
  by_cases h36 : i<3700
  · exact lookup_ok g36 (by omega) (by omega)
  by_cases h37 : i<3800
  · exact lookup_ok g37 (by omega) (by omega)
  by_cases h38 : i<3900
  · exact lookup_ok g38 (by omega) (by omega)
  by_cases h39 : i<4000
  · exact lookup_ok g39 (by omega) (by omega)
  by_cases h40 : i<4100
  · exact lookup_ok g40 (by omega) (by omega)
  by_cases h41 : i<4200
  · exact lookup_ok g41 (by omega) (by omega)
  by_cases h42 : i<4300
  · exact lookup_ok g42 (by omega) (by omega)
  by_cases h43 : i<4400
  · exact lookup_ok g43 (by omega) (by omega)
  by_cases h44 : i<4500
  · exact lookup_ok g44 (by omega) (by omega)
  by_cases h45 : i<4600
  · exact lookup_ok g45 (by omega) (by omega)
  by_cases h46 : i<4700
  · exact lookup_ok g46 (by omega) (by omega)
  by_cases h47 : i<4800
  · exact lookup_ok g47 (by omega) (by omega)
  by_cases h48 : i<4900
  · exact lookup_ok g48 (by omega) (by omega)
  by_cases h49 : i<5000
  · exact lookup_ok g49 (by omega) (by omega)
  by_cases h50 : i<5100
  · exact lookup_ok g50 (by omega) (by omega)
  by_cases h51 : i<5200
  · exact lookup_ok g51 (by omega) (by omega)
  by_cases h52 : i<5300
  · exact lookup_ok g52 (by omega) (by omega)
  by_cases h53 : i<5400
  · exact lookup_ok g53 (by omega) (by omega)
  by_cases h54 : i<5500
  · exact lookup_ok g54 (by omega) (by omega)
  by_cases h55 : i<5600
  · exact lookup_ok g55 (by omega) (by omega)
  by_cases h56 : i<5700
  · exact lookup_ok g56 (by omega) (by omega)
  by_cases h57 : i<5800
  · exact lookup_ok g57 (by omega) (by omega)
  by_cases h58 : i<5900
  · exact lookup_ok g58 (by omega) (by omega)
  exact lookup_ok g59 (by omega) (by omega)
theorem raw_bush_guard : (dbox idBush).lo*10^8 > (-521:Int)*ERKShort.U ∧
    (dbox idBush).hi*10^8 < (-520:Int)*ERKShort.U := by decide +kernel
#print axioms all_guard
#print axioms raw_bush_guard
end ERKPhysical
