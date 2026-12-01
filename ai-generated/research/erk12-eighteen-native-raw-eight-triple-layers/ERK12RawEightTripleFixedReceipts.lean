module
public import ERK12RawEightTripleArithmetic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare

/-- Exact named pieces of the already fixed cardinal Horner sequence. -/
def cachedCardS (g : Nat) : Interval :=
  Interval.mul (Interval.ofInt (132)) (fineBox g)

def cachedCardQ3 (g : Nat) : Interval :=
  sub Interval.ops (cachedCardS g) (Interval.ofInt (330))

def cachedCardQ2 (g : Nat) : Interval :=
  Interval.add (Interval.mul (cachedCardS g) (cachedCardQ3 g)) (Interval.ofInt (39600))

def cachedCardQ1 (g : Nat) : Interval :=
  sub Interval.ops (Interval.mul (cachedCardS g) (cachedCardQ2 g)) (Interval.ofInt (2090880))

def cachedCardQ0 (g : Nat) : Interval :=
  Interval.add (Interval.mul (cachedCardS g) (cachedCardQ1 g)) (Interval.ofInt (45999360))

def cachedCardCoeff (g : Nat) : Nat → Interval
  | 0 => cachedCardQ0 g
  | 1 => Interval.mul (Interval.ofInt (132)) (cachedCardQ1 g)
  | 2 => Interval.mul (Interval.ofInt (17424)) (cachedCardQ2 g)
  | 3 => Interval.mul (Interval.ofInt (2299968)) (cachedCardQ3 g)
  | _ => Interval.ofInt (303595776)

theorem box_pow_0_0 : power Interval.ops (fineBox 0) 0 = ⟨10000000000000000000000000000000000000000000000000000000, 10000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_0_1 : power Interval.ops (fineBox 0) 1 = ⟨848880518607165350639838930162674302064148175640019542, 848880518607165350639838930162674302064148175640019543⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 0) = _
  rw [box_pow_0_0] <;> decide

theorem box_pow_0_2 : power Interval.ops (fineBox 0) 2 = ⟨72059813487076999909424596796371212796409040078139364, 72059813487076999909424596796371212796409040078139365⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 1) = _
  rw [box_pow_0_1] <;> decide

theorem box_pow_0_3 : power Interval.ops (fineBox 0) 3 = ⟨6117017184364553191192080590669368556692081411141723, 6117017184364553191192080590669368556692081411141724⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 2) = _
  rw [box_pow_0_2] <;> decide

theorem box_pow_0_4 : power Interval.ops (fineBox 0) 4 = ⟨519261671979232429739231060625942602116099109505343, 519261671979232429739231060625942602116099109505344⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 3) = _
  rw [box_pow_0_3] <;> decide

theorem box_pow_0_5 : power Interval.ops (fineBox 0) 5 = ⟨44079111740255460534053675127348378612193783110448, 44079111740255460534053675127348378612193783110449⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 4) = _
  rw [box_pow_0_4] <;> decide

theorem box_pow_0_6 : power Interval.ops (fineBox 0) 6 = ⟨3741789923381124612614088786488312471298174159726, 3741789923381124612614088786488312471298174159727⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 5) = _
  rw [box_pow_0_5] <;> decide

theorem box_pow_0_7 : power Interval.ops (fineBox 0) 7 = ⟨317633257067883456342871359345329154314905572132, 317633257067883456342871359345329154314905572133⟩ := by
  change Interval.mul (fineBox 0) (power Interval.ops (fineBox 0) 6) = _
  rw [box_pow_0_6] <;> decide

theorem box_j420_0_1 : j420 Interval.ops (fineBox 0) 1 = ⟨15132560832286169980979165327237954687245898416409266440, 15132560832286169980979165327237954687245898416409266650⟩ := by
  change Interval.mul (Interval.ofInt (210)) (power Interval.ops (fineBox 0) 2) = _
  rw [box_pow_0_2] <;> decide

theorem box_j420_0_2 : j420 Interval.ops (fineBox 0) 2 = ⟨856382405811037446766891282693711597936891397559841220, 856382405811037446766891282693711597936891397559841360⟩ := by
  change Interval.mul (Interval.ofInt (140)) (power Interval.ops (fineBox 0) 3) = _
  rw [box_pow_0_3] <;> decide

theorem box_j420_0_3 : j420 Interval.ops (fineBox 0) 3 = ⟨54522475557819405122619261365723973222190406498061015, 54522475557819405122619261365723973222190406498061120⟩ := by
  change Interval.mul (Interval.ofInt (105)) (power Interval.ops (fineBox 0) 4) = _
  rw [box_pow_0_4] <;> decide

theorem box_j420_0_4 : j420 Interval.ops (fineBox 0) 4 = ⟨3702645386181458684860508710697263803424277781277632, 3702645386181458684860508710697263803424277781277716⟩ := by
  change Interval.mul (Interval.ofInt (84)) (power Interval.ops (fineBox 0) 5) = _
  rw [box_pow_0_5] <;> decide

theorem box_j420_0_5 : j420 Interval.ops (fineBox 0) 5 = ⟨261925294636678722882986215054181872990872191180820, 261925294636678722882986215054181872990872191180890⟩ := by
  change Interval.mul (Interval.ofInt (70)) (power Interval.ops (fineBox 0) 6) = _
  rw [box_pow_0_6] <;> decide

theorem box_j420_0_6 : j420 Interval.ops (fineBox 0) 6 = ⟨19057995424073007380572281560719749258894334327920, 19057995424073007380572281560719749258894334327980⟩ := by
  change Interval.mul (Interval.ofInt (60)) (power Interval.ops (fineBox 0) 7) = _
  rw [box_pow_0_7] <;> decide

theorem box_alias_term_0_0 : Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 0) 1) = ⟨-15132560832286169980979165327237954687245898416409266650, -15132560832286169980979165327237954687245898416409266440⟩ := by
  rw [box_j420_0_1] <;> decide

theorem box_alias_term_0_1 : Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 0) 2) = ⟨17127648116220748935337825653874231958737827951196824400, 17127648116220748935337825653874231958737827951196827200⟩ := by
  rw [box_j420_0_2] <;> decide

theorem box_alias_term_0_2 : Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 0) 3) = ⟨-6542697066938328614714311363886876786662848779767334400, -6542697066938328614714311363886876786662848779767321800⟩ := by
  rw [box_j420_0_3] <;> decide

theorem box_alias_term_0_3 : Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 0) 4) = ⟨1110793615854437605458152613209179141027283334383289600, 1110793615854437605458152613209179141027283334383314800⟩ := by
  rw [box_j420_0_4] <;> decide

theorem box_alias_term_0_4 : Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 0) 5) = ⟨-86435347230103978551385450967880018086987823089693700, -86435347230103978551385450967880018086987823089670600⟩ := by
  rw [box_j420_0_5] <;> decide

theorem box_alias_term_0_5 : Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 0) 6) = ⟨2515655395977636974235541166015006902174052131285440, 2515655395977636974235541166015006902174052131293360⟩ := by
  rw [box_j420_0_6] <;> decide

theorem box_alias_0 : jXD Interval.ops (fineBox 0) = ⟨-3520735858983438396474648333843285385328449681554895310, -3520735858983438396474648333843285385328449681554823480⟩ := by
  change Interval.add (Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 0) 1)) (Interval.add (Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 0) 2)) (Interval.add (Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 0) 3)) (Interval.add (Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 0) 4)) (Interval.add (Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 0) 5)) (Interval.add (Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 0) 6)) (Interval.ofInt (0))))))) = _
  rw [box_alias_term_0_0, box_alias_term_0_1, box_alias_term_0_2, box_alias_term_0_3, box_alias_term_0_4, box_alias_term_0_5] <;> decide

theorem box_card_s_0 : cachedCardS 0 = ⟨112052228456145826284458738781473007872467559184482579544, 112052228456145826284458738781473007872467559184482579676⟩ := by
  decide

theorem box_card_q3_0 : cachedCardQ3 0 = ⟨-3187947771543854173715541261218526992127532440815517420456, -3187947771543854173715541261218526992127532440815517420324⟩ := by
  change sub Interval.ops (cachedCardS 0) (Interval.ofInt (330)) = _
  rw [box_card_s_0] <;> decide

theorem box_card_q2_0 : cachedCardQ2 0 = ⟨360278334799670706972550430376693879413850336583442248991062, 360278334799670706972550430376693879413850336583442249034623⟩ := by
  change Interval.add (Interval.mul (cachedCardS 0) (cachedCardQ3 0)) (Interval.ofInt (39600)) = _
  rw [box_card_s_0, box_card_q3_0] <;> decide

theorem box_card_q1_0 : cachedCardQ1 0 = ⟨-16871800972122750489780592954653099005872014950921564136017585, -16871800972122750489780592954653099005872014950921564130773799⟩ := by
  change sub Interval.ops (Interval.mul (cachedCardS 0) (cachedCardQ2 0)) (Interval.ofInt (2090880)) = _
  rw [box_card_s_0, box_card_q2_0] <;> decide

theorem box_card_q0_0 : cachedCardQ0 0 = ⟨270941310300507832279612710721507631789517987208046792242451038, 270941310300507832279612710721507631789517987208046792523916602⟩ := by
  change Interval.add (Interval.mul (cachedCardS 0) (cachedCardQ1 0)) (Interval.ofInt (45999360)) = _
  rw [box_card_s_0, box_card_q1_0] <;> decide

theorem box_card_coeff_0_0 : cachedCardCoeff 0 0 = ⟨270941310300507832279612710721507631789517987208046792242451038, 270941310300507832279612710721507631789517987208046792523916602⟩ := by
  change cachedCardQ0 0 = _
  rw [box_card_q0_0] <;> decide

theorem box_card_coeff_0_1 : cachedCardCoeff 0 1 = ⟨-2227077728320203064651038270014209068775105973521646465954321220, -2227077728320203064651038270014209068775105973521646465262141468⟩ := by
  change Interval.mul (Interval.ofInt (132)) (cachedCardQ1 0) = _
  rw [box_card_q1_0] <;> decide

theorem box_card_coeff_0_2 : cachedCardCoeff 0 2 = ⟨6277489705549462398289718698883514154906928264629897746420264288, 6277489705549462398289718698883514154906928264629897747179271152⟩ := by
  change Interval.mul (Interval.ofInt (17424)) (cachedCardQ2 0) = _
  rw [box_card_q2_0] <;> decide

theorem box_card_coeff_0_3 : cachedCardCoeff 0 3 = ⟨-7332177860222175196212186003482253089029576532837583970491345408, -7332177860222175196212186003482253089029576532837583970187749632⟩ := by
  change Interval.mul (Interval.ofInt (2299968)) (cachedCardQ3 0) = _
  rw [box_card_q3_0] <;> decide

theorem box_card_coeff_0_4 : cachedCardCoeff 0 4 = ⟨3035957760000000000000000000000000000000000000000000000000000000, 3035957760000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_1_0 : power Interval.ops (fineBox 1) 0 = ⟨10000000000000000000000000000000000000000000000000000000, 10000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_1_1 : power Interval.ops (fineBox 1) 1 = ⟨2655756032646428930981140590456168352972012641640776214, 2655756032646428930981140590456168352972012641640776215⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 0) = _
  rw [box_pow_1_0] <;> decide

theorem box_pow_1_2 : power Interval.ops (fineBox 1) 2 = ⟨705304010493790008984282196549744169512479049929929119, 705304010493790008984282196549744169512479049929929120⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 1) = _
  rw [box_pow_1_1] <;> decide

theorem box_pow_1_3 : power Interval.ops (fineBox 1) 3 = ⟨187311538071860303242155347713657328293574879547836862, 187311538071860303242155347713657328293574879547836863⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 2) = _
  rw [box_pow_1_2] <;> decide

theorem box_pow_1_4 : power Interval.ops (fineBox 1) 4 = ⟨49745374721862424711292909336898294684846537208096843, 49745374721862424711292909336898294684846537208096845⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 3) = _
  rw [box_pow_1_3] <;> decide

theorem box_pow_1_5 : power Interval.ops (fineBox 1) 5 = ⟨13211157901384330610387178363069485151394898281036891, 13211157901384330610387178363069485151394898281036893⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 4) = _
  rw [box_pow_1_4] <;> decide

theorem box_pow_1_6 : power Interval.ops (fineBox 1) 6 = ⟨3508561229484597184803291241239439791346761053755594, 3508561229484597184803291241239439791346761053755596⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 5) = _
  rw [box_pow_1_5] <;> decide

theorem box_pow_1_7 : power Interval.ops (fineBox 1) 7 = ⟨931788265111309070948916389337595087488845358887059, 931788265111309070948916389337595087488845358887060⟩ := by
  change Interval.mul (fineBox 1) (power Interval.ops (fineBox 1) 6) = _
  rw [box_pow_1_6] <;> decide

theorem box_j420_1_1 : j420 Interval.ops (fineBox 1) 1 = ⟨148113842203695901886699261275446275597620600485285114990, 148113842203695901886699261275446275597620600485285115200⟩ := by
  change Interval.mul (Interval.ofInt (210)) (power Interval.ops (fineBox 1) 2) = _
  rw [box_pow_1_2] <;> decide

theorem box_j420_1_2 : j420 Interval.ops (fineBox 1) 2 = ⟨26223615330060442453901748679912025961100483136697160680, 26223615330060442453901748679912025961100483136697160820⟩ := by
  change Interval.mul (Interval.ofInt (140)) (power Interval.ops (fineBox 1) 3) = _
  rw [box_pow_1_3] <;> decide

theorem box_j420_1_3 : j420 Interval.ops (fineBox 1) 3 = ⟨5223264345795554594685755480374320941908886406850168515, 5223264345795554594685755480374320941908886406850168725⟩ := by
  change Interval.mul (Interval.ofInt (105)) (power Interval.ops (fineBox 1) 4) = _
  rw [box_pow_1_4] <;> decide

theorem box_j420_1_4 : j420 Interval.ops (fineBox 1) 4 = ⟨1109737263716283771272522982497836752717171455607098844, 1109737263716283771272522982497836752717171455607099012⟩ := by
  change Interval.mul (Interval.ofInt (84)) (power Interval.ops (fineBox 1) 5) = _
  rw [box_pow_1_5] <;> decide

theorem box_j420_1_5 : j420 Interval.ops (fineBox 1) 5 = ⟨245599286063921802936230386886760785394273273762891580, 245599286063921802936230386886760785394273273762891720⟩ := by
  change Interval.mul (Interval.ofInt (70)) (power Interval.ops (fineBox 1) 6) = _
  rw [box_pow_1_6] <;> decide

theorem box_j420_1_6 : j420 Interval.ops (fineBox 1) 6 = ⟨55907295906678544256934983360255705249330721533223540, 55907295906678544256934983360255705249330721533223600⟩ := by
  change Interval.mul (Interval.ofInt (60)) (power Interval.ops (fineBox 1) 7) = _
  rw [box_pow_1_7] <;> decide

theorem box_alias_term_1_0 : Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 1) 1) = ⟨-148113842203695901886699261275446275597620600485285115200, -148113842203695901886699261275446275597620600485285114990⟩ := by
  rw [box_j420_1_1] <;> decide

theorem box_alias_term_1_1 : Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 1) 2) = ⟨524472306601208849078034973598240519222009662733943213600, 524472306601208849078034973598240519222009662733943216400⟩ := by
  rw [box_j420_1_2] <;> decide

theorem box_alias_term_1_2 : Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 1) 3) = ⟨-626791721495466551362290657644918513029066368822020247000, -626791721495466551362290657644918513029066368822020221800⟩ := by
  rw [box_j420_1_3] <;> decide

theorem box_alias_term_1_3 : Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 1) 4) = ⟨332921179114885131381756894749351025815151436682129653200, 332921179114885131381756894749351025815151436682129703600⟩ := by
  rw [box_j420_1_4] <;> decide

theorem box_alias_term_1_4 : Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 1) 5) = ⟨-81047764401094194968956027672631059180110180341754267600, -81047764401094194968956027672631059180110180341754221400⟩ := by
  rw [box_j420_1_5] <;> decide

theorem box_alias_term_1_5 : Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 1) 6) = ⟨7379763059681567841915417803553753092911655242385507280, 7379763059681567841915417803553753092911655242385515200⟩ := by
  rw [box_j420_1_6] <;> decide

theorem box_alias_1 : jXD Interval.ops (fineBox 1) = ⟨8819920675518900083761339558149450323275605009398744280, 8819920675518900083761339558149450323275605009398877010⟩ := by
  change Interval.add (Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 1) 1)) (Interval.add (Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 1) 2)) (Interval.add (Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 1) 3)) (Interval.add (Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 1) 4)) (Interval.add (Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 1) 5)) (Interval.add (Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 1) 6)) (Interval.ofInt (0))))))) = _
  rw [box_alias_term_1_0, box_alias_term_1_1, box_alias_term_1_2, box_alias_term_1_3, box_alias_term_1_4, box_alias_term_1_5] <;> decide

theorem box_card_s_1 : cachedCardS 1 = ⟨350559796309328618889510557940214222592305668696582460248, 350559796309328618889510557940214222592305668696582460380⟩ := by
  decide

theorem box_card_q3_1 : cachedCardQ3 1 = ⟨-2949440203690671381110489442059785777407694331303417539752, -2949440203690671381110489442059785777407694331303417539620⟩ := by
  change sub Interval.ops (cachedCardS 1) (Interval.ofInt (330)) = _
  rw [box_card_s_1] <;> decide

theorem box_card_q2_1 : cachedCardQ2 1 = ⟨292604484296765352883003648872412048954124564296106873053747, 292604484296765352883003648872412048954124564296106873097308⟩ := by
  change Interval.add (Interval.mul (cachedCardS 1) (cachedCardQ3 1)) (Interval.ofInt (39600)) = _
  rw [box_card_s_1, box_card_q3_1] <;> decide

theorem box_card_q1_1 : cachedCardQ1 1 = ⟨-10651263158572979342507032242382536762467172229824553363842170, -10651263158572979342507032242382536762467172229824553358452717⟩ := by
  change sub Interval.ops (Interval.mul (cachedCardS 1) (cachedCardQ2 1)) (Interval.ofInt (2090880)) = _
  rw [box_card_s_1, box_card_q2_1] <;> decide

theorem box_card_q0_1 : cachedCardQ0 1 = ⟨86603135669360018830841506143440712940269254566986311543755977, 86603135669360018830841506143440712940269254566986311873285206⟩ := by
  change Interval.add (Interval.mul (cachedCardS 1) (cachedCardQ1 1)) (Interval.ofInt (45999360)) = _
  rw [box_card_s_1, box_card_q1_1] <;> decide

theorem box_card_coeff_1_0 : cachedCardCoeff 1 0 = ⟨86603135669360018830841506143440712940269254566986311543755977, 86603135669360018830841506143440712940269254566986311873285206⟩ := by
  change cachedCardQ0 1 = _
  rw [box_card_q0_1] <;> decide

theorem box_card_coeff_1_1 : cachedCardCoeff 1 1 = ⟨-1405966736931633273210928255994494852645666734336841044027166440, -1405966736931633273210928255994494852645666734336841043315758644⟩ := by
  change Interval.mul (Interval.ofInt (132)) (cachedCardQ1 1) = _
  rw [box_card_q1_1] <;> decide

theorem box_card_coeff_1_2 : cachedCardCoeff 1 2 = ⟨5098340534386839508633455577952907540976666408295366156088487728, 5098340534386839508633455577952907540976666408295366156847494592⟩ := by
  change Interval.mul (Interval.ofInt (17424)) (cachedCardQ2 1) = _
  rw [box_card_q2_1] <;> decide

theorem box_card_coeff_1_3 : cachedCardCoeff 1 3 = ⟨-6783618086402026075069930181075361374892819915779258632068327936, -6783618086402026075069930181075361374892819915779258631764732160⟩ := by
  change Interval.mul (Interval.ofInt (2299968)) (cachedCardQ3 1) = _
  rw [box_card_q3_1] <;> decide

theorem box_card_coeff_1_4 : cachedCardCoeff 1 4 = ⟨3035957760000000000000000000000000000000000000000000000000000000, 3035957760000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_2_0 : power Interval.ops (fineBox 2) 0 = ⟨10000000000000000000000000000000000000000000000000000000, 10000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_2_1 : power Interval.ops (fineBox 2) 1 = ⟨4999999999999999999999999999999999999999999999999999999, 5000000000000000000000000000000000000000000000000000001⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 0) = _
  rw [box_pow_2_0] <;> decide

theorem box_pow_2_2 : power Interval.ops (fineBox 2) 2 = ⟨2499999999999999999999999999999999999999999999999999999, 2500000000000000000000000000000000000000000000000000002⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 1) = _
  rw [box_pow_2_1] <;> decide

theorem box_pow_2_3 : power Interval.ops (fineBox 2) 3 = ⟨1249999999999999999999999999999999999999999999999999999, 1250000000000000000000000000000000000000000000000000002⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 2) = _
  rw [box_pow_2_2] <;> decide

theorem box_pow_2_4 : power Interval.ops (fineBox 2) 4 = ⟨624999999999999999999999999999999999999999999999999999, 625000000000000000000000000000000000000000000000000002⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 3) = _
  rw [box_pow_2_3] <;> decide

theorem box_pow_2_5 : power Interval.ops (fineBox 2) 5 = ⟨312499999999999999999999999999999999999999999999999999, 312500000000000000000000000000000000000000000000000002⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 4) = _
  rw [box_pow_2_4] <;> decide

theorem box_pow_2_6 : power Interval.ops (fineBox 2) 6 = ⟨156249999999999999999999999999999999999999999999999999, 156250000000000000000000000000000000000000000000000002⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 5) = _
  rw [box_pow_2_5] <;> decide

theorem box_pow_2_7 : power Interval.ops (fineBox 2) 7 = ⟨78124999999999999999999999999999999999999999999999999, 78125000000000000000000000000000000000000000000000002⟩ := by
  change Interval.mul (fineBox 2) (power Interval.ops (fineBox 2) 6) = _
  rw [box_pow_2_6] <;> decide

theorem box_j420_2_1 : j420 Interval.ops (fineBox 2) 1 = ⟨524999999999999999999999999999999999999999999999999999790, 525000000000000000000000000000000000000000000000000000420⟩ := by
  change Interval.mul (Interval.ofInt (210)) (power Interval.ops (fineBox 2) 2) = _
  rw [box_pow_2_2] <;> decide

theorem box_j420_2_2 : j420 Interval.ops (fineBox 2) 2 = ⟨174999999999999999999999999999999999999999999999999999860, 175000000000000000000000000000000000000000000000000000280⟩ := by
  change Interval.mul (Interval.ofInt (140)) (power Interval.ops (fineBox 2) 3) = _
  rw [box_pow_2_3] <;> decide

theorem box_j420_2_3 : j420 Interval.ops (fineBox 2) 3 = ⟨65624999999999999999999999999999999999999999999999999895, 65625000000000000000000000000000000000000000000000000210⟩ := by
  change Interval.mul (Interval.ofInt (105)) (power Interval.ops (fineBox 2) 4) = _
  rw [box_pow_2_4] <;> decide

theorem box_j420_2_4 : j420 Interval.ops (fineBox 2) 4 = ⟨26249999999999999999999999999999999999999999999999999916, 26250000000000000000000000000000000000000000000000000168⟩ := by
  change Interval.mul (Interval.ofInt (84)) (power Interval.ops (fineBox 2) 5) = _
  rw [box_pow_2_5] <;> decide

theorem box_j420_2_5 : j420 Interval.ops (fineBox 2) 5 = ⟨10937499999999999999999999999999999999999999999999999930, 10937500000000000000000000000000000000000000000000000140⟩ := by
  change Interval.mul (Interval.ofInt (70)) (power Interval.ops (fineBox 2) 6) = _
  rw [box_pow_2_6] <;> decide

theorem box_j420_2_6 : j420 Interval.ops (fineBox 2) 6 = ⟨4687499999999999999999999999999999999999999999999999940, 4687500000000000000000000000000000000000000000000000120⟩ := by
  change Interval.mul (Interval.ofInt (60)) (power Interval.ops (fineBox 2) 7) = _
  rw [box_pow_2_7] <;> decide

theorem box_alias_term_2_0 : Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 2) 1) = ⟨-525000000000000000000000000000000000000000000000000000420, -524999999999999999999999999999999999999999999999999999790⟩ := by
  rw [box_j420_2_1] <;> decide

theorem box_alias_term_2_1 : Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 2) 2) = ⟨3499999999999999999999999999999999999999999999999999997200, 3500000000000000000000000000000000000000000000000000005600⟩ := by
  rw [box_j420_2_2] <;> decide

theorem box_alias_term_2_2 : Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 2) 3) = ⟨-7875000000000000000000000000000000000000000000000000025200, -7874999999999999999999999999999999999999999999999999987400⟩ := by
  rw [box_j420_2_3] <;> decide

theorem box_alias_term_2_3 : Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 2) 4) = ⟨7874999999999999999999999999999999999999999999999999974800, 7875000000000000000000000000000000000000000000000000050400⟩ := by
  rw [box_j420_2_4] <;> decide

theorem box_alias_term_2_4 : Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 2) 5) = ⟨-3609375000000000000000000000000000000000000000000000046200, -3609374999999999999999999999999999999999999999999999976900⟩ := by
  rw [box_j420_2_5] <;> decide

theorem box_alias_term_2_5 : Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 2) 6) = ⟨618749999999999999999999999999999999999999999999999992080, 618750000000000000000000000000000000000000000000000015840⟩ := by
  rw [box_j420_2_6] <;> decide

theorem box_alias_2 : jXD Interval.ops (fineBox 2) = ⟨-15625000000000000000000000000000000000000000000000107740, -15624999999999999999999999999999999999999999999999892250⟩ := by
  change Interval.add (Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 2) 1)) (Interval.add (Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 2) 2)) (Interval.add (Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 2) 3)) (Interval.add (Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 2) 4)) (Interval.add (Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 2) 5)) (Interval.add (Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 2) 6)) (Interval.ofInt (0))))))) = _
  rw [box_alias_term_2_0, box_alias_term_2_1, box_alias_term_2_2, box_alias_term_2_3, box_alias_term_2_4, box_alias_term_2_5] <;> decide

theorem box_card_s_2 : cachedCardS 2 = ⟨659999999999999999999999999999999999999999999999999999868, 660000000000000000000000000000000000000000000000000000132⟩ := by
  decide

theorem box_card_q3_2 : cachedCardQ3 2 = ⟨-2640000000000000000000000000000000000000000000000000000132, -2639999999999999999999999999999999999999999999999999999868⟩ := by
  change sub Interval.ops (cachedCardS 2) (Interval.ofInt (330)) = _
  rw [box_card_s_2] <;> decide

theorem box_card_q2_2 : cachedCardQ2 2 = ⟨221759999999999999999999999999999999999999999999999999956439, 221760000000000000000000000000000000000000000000000000043560⟩ := by
  change Interval.add (Interval.mul (cachedCardS 2) (cachedCardQ3 2)) (Interval.ofInt (39600)) = _
  rw [box_card_s_2, box_card_q3_2] <;> decide

theorem box_card_q1_2 : cachedCardQ1 2 = ⟨-6272640000000000000000000000000000000000000000000000005802258, -6272639999999999999999999999999999999999999999999999994197807⟩ := by
  change sub Interval.ops (Interval.mul (cachedCardS 2) (cachedCardQ2 2)) (Interval.ofInt (2090880)) = _
  rw [box_card_s_2, box_card_q2_2] <;> decide

theorem box_card_q0_2 : cachedCardQ0 2 = ⟨45999359999999999999999999999999999999999999999999999534252123, 45999360000000000000000000000000000000000000000000000465743586⟩ := by
  change Interval.add (Interval.mul (cachedCardS 2) (cachedCardQ1 2)) (Interval.ofInt (45999360)) = _
  rw [box_card_s_2, box_card_q1_2] <;> decide

theorem box_card_coeff_2_0 : cachedCardCoeff 2 0 = ⟨45999359999999999999999999999999999999999999999999999534252123, 45999360000000000000000000000000000000000000000000000465743586⟩ := by
  change cachedCardQ0 2 = _
  rw [box_card_q0_2] <;> decide

theorem box_card_coeff_2_1 : cachedCardCoeff 2 1 = ⟨-827988480000000000000000000000000000000000000000000000765898056, -827988479999999999999999999999999999999999999999999999234110524⟩ := by
  change Interval.mul (Interval.ofInt (132)) (cachedCardQ1 2) = _
  rw [box_card_q1_2] <;> decide

theorem box_card_coeff_2_2 : cachedCardCoeff 2 2 = ⟨3863946239999999999999999999999999999999999999999999999240993136, 3863946240000000000000000000000000000000000000000000000758989440⟩ := by
  change Interval.mul (Interval.ofInt (17424)) (cachedCardQ2 2) = _
  rw [box_card_q2_2] <;> decide

theorem box_card_coeff_2_3 : cachedCardCoeff 2 3 = ⟨-6071915520000000000000000000000000000000000000000000000303595776, -6071915519999999999999999999999999999999999999999999999696404224⟩ := by
  change Interval.mul (Interval.ofInt (2299968)) (cachedCardQ3 2) = _
  rw [box_card_q3_2] <;> decide

theorem box_card_coeff_2_4 : cachedCardCoeff 2 4 = ⟨3035957760000000000000000000000000000000000000000000000000000000, 3035957760000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_3_0 : power Interval.ops (fineBox 3) 0 = ⟨10000000000000000000000000000000000000000000000000000000, 10000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_3_1 : power Interval.ops (fineBox 3) 1 = ⟨7344243967353571069018859409543831647027987358359223785, 7344243967353571069018859409543831647027987358359223786⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 0) = _
  rw [box_pow_3_0] <;> decide

theorem box_pow_3_2 : power Interval.ops (fineBox 3) 2 = ⟨5393791945200932147022001015637407463568453766648376689, 5393791945200932147022001015637407463568453766648376692⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 1) = _
  rw [box_pow_3_1] <;> decide

theorem box_pow_3_3 : power Interval.ops (fineBox 3) 3 = ⟨3961332395470222930767269470567070121327824345319621851, 3961332395470222930767269470567070121327824345319621854⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 2) = _
  rw [box_pow_3_2] <;> decide

theorem box_pow_3_4 : power Interval.ops (fineBox 3) 4 = ⟨2909299154811445541723802335956060586697370752033219251, 2909299154811445541723802335956060586697370752033219254⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 3) = _
  rw [box_pow_3_3] <;> decide

theorem box_pow_3_5 : power Interval.ops (fineBox 3) 5 = ⟨2136660276695080195461642904401448635601816283376488822, 2136660276695080195461642904401448635601816283376488825⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 4) = _
  rw [box_pow_3_4] <;> decide

theorem box_pow_3_6 : power Interval.ops (fineBox 3) 6 = ⟨1569215434740185468226156312352302808139287737636529152, 1569215434740185468226156312352302808139287737636529156⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 5) = _
  rw [box_pow_3_5] <;> decide

theorem box_pow_3_7 : power Interval.ops (fineBox 3) 7 = ⟨1152470099006871851626300027839762207925125193267804723, 1152470099006871851626300027839762207925125193267804727⟩ := by
  change Interval.mul (fineBox 3) (power Interval.ops (fineBox 3) 6) = _
  rw [box_pow_3_6] <;> decide

theorem box_j420_3_1 : j420 Interval.ops (fineBox 3) 1 = ⟨1132696308492195750874620213283855567349375290996159104690, 1132696308492195750874620213283855567349375290996159105320⟩ := by
  change Interval.mul (Interval.ofInt (210)) (power Interval.ops (fineBox 3) 2) = _
  rw [box_pow_3_2] <;> decide

theorem box_j420_3_2 : j420 Interval.ops (fineBox 3) 2 = ⟨554586535365831210307417725879389816985895408344747059140, 554586535365831210307417725879389816985895408344747059560⟩ := by
  change Interval.mul (Interval.ofInt (140)) (power Interval.ops (fineBox 3) 3) = _
  rw [box_pow_3_3] <;> decide

theorem box_j420_3_3 : j420 Interval.ops (fineBox 3) 3 = ⟨305476411255201781880999245275386361603223928963488021355, 305476411255201781880999245275386361603223928963488021670⟩ := by
  change Interval.mul (Interval.ofInt (105)) (power Interval.ops (fineBox 3) 4) = _
  rw [box_pow_3_4] <;> decide

theorem box_j420_3_4 : j420 Interval.ops (fineBox 3) 4 = ⟨179479463242386736418778003969721685390552567803625061048, 179479463242386736418778003969721685390552567803625061300⟩ := by
  change Interval.mul (Interval.ofInt (84)) (power Interval.ops (fineBox 3) 5) = _
  rw [box_pow_3_5] <;> decide

theorem box_j420_3_5 : j420 Interval.ops (fineBox 3) 5 = ⟨109845080431812982775830941864661196569750141634557040640, 109845080431812982775830941864661196569750141634557040920⟩ := by
  change Interval.mul (Interval.ofInt (70)) (power Interval.ops (fineBox 3) 6) = _
  rw [box_pow_3_6] <;> decide

theorem box_j420_3_6 : j420 Interval.ops (fineBox 3) 6 = ⟨69148205940412311097578001670385732475507511596068283380, 69148205940412311097578001670385732475507511596068283620⟩ := by
  change Interval.mul (Interval.ofInt (60)) (power Interval.ops (fineBox 3) 7) = _
  rw [box_pow_3_7] <;> decide

theorem box_alias_term_3_0 : Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 3) 1) = ⟨-1132696308492195750874620213283855567349375290996159105320, -1132696308492195750874620213283855567349375290996159104690⟩ := by
  rw [box_j420_3_1] <;> decide

theorem box_alias_term_3_1 : Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 3) 2) = ⟨11091730707316624206148354517587796339717908166894941182800, 11091730707316624206148354517587796339717908166894941191200⟩ := by
  rw [box_j420_3_2] <;> decide

theorem box_alias_term_3_2 : Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 3) 3) = ⟨-36657169350624213825719909433046363392386871475618562600400, -36657169350624213825719909433046363392386871475618562562600⟩ := by
  rw [box_j420_3_3] <;> decide

theorem box_alias_term_3_3 : Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 3) 4) = ⟨53843838972716020925633401190916505617165770341087518314400, 53843838972716020925633401190916505617165770341087518390000⟩ := by
  rw [box_j420_3_4] <;> decide

theorem box_alias_term_3_4 : Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 3) 5) = ⟨-36248876542498284316024210815338194868017546739403823503600, -36248876542498284316024210815338194868017546739403823411200⟩ := by
  rw [box_j420_3_5] <;> decide

theorem box_alias_term_3_5 : Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 3) 6) = ⟨9127563184134425064880296220490916686766991530681013406160, 9127563184134425064880296220490916686766991530681013437840⟩ := by
  rw [box_j420_3_6] <;> decide

theorem box_alias_3 : jXD Interval.ops (fineBox 3) = ⟨24390662552376304043311467326804815896876532644927694040, 24390662552376304043311467326804815896876532644927940550⟩ := by
  change Interval.add (Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 3) 1)) (Interval.add (Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 3) 2)) (Interval.add (Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 3) 3)) (Interval.add (Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 3) 4)) (Interval.add (Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 3) 5)) (Interval.add (Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 3) 6)) (Interval.ofInt (0))))))) = _
  rw [box_alias_term_3_0, box_alias_term_3_1, box_alias_term_3_2, box_alias_term_3_3, box_alias_term_3_4, box_alias_term_3_5] <;> decide

theorem box_card_s_3 : cachedCardS 3 = ⟨969440203690671381110489442059785777407694331303417539620, 969440203690671381110489442059785777407694331303417539752⟩ := by
  decide

theorem box_card_q3_3 : cachedCardQ3 3 = ⟨-2330559796309328618889510557940214222592305668696582460380, -2330559796309328618889510557940214222592305668696582460248⟩ := by
  change sub Interval.ops (cachedCardS 3) (Interval.ofInt (330)) = _
  rw [box_card_s_3] <;> decide

theorem box_card_q2_3 : cachedCardQ2 3 = ⟨170066163635259485963249829816736881100677609099953527338091, 170066163635259485963249829816736881100677609099953527381652⟩ := by
  change Interval.add (Interval.mul (cachedCardS 3) (cachedCardQ3 3)) (Interval.ofInt (39600)) = _
  rw [box_card_s_3, box_card_q3_3] <;> decide

theorem box_card_q1_3 : cachedCardQ1 3 = ⟨-4421902368454299385198426944585122004766714658455419499559257, -4421902368454299385198426944585122004766714658455419493091404⟩ := by
  change sub Interval.ops (Interval.mul (cachedCardS 3) (cachedCardQ2 3)) (Interval.ofInt (2090880)) = _
  rw [box_card_s_3, box_card_q2_3] <;> decide

theorem box_card_q0_3 : cachedCardQ0 3 = ⟨31316606722540179183438647026492026378449012746252792245828515, 31316606722540179183438647026492026378449012746252792931217300⟩ := by
  change Interval.add (Interval.mul (cachedCardS 3) (cachedCardQ1 3)) (Interval.ofInt (45999360)) = _
  rw [box_card_s_3, box_card_q1_3] <;> decide

theorem box_card_coeff_3_0 : cachedCardCoeff 3 0 = ⟨31316606722540179183438647026492026378449012746252792245828515, 31316606722540179183438647026492026378449012746252792931217300⟩ := by
  change cachedCardQ0 3 = _
  rw [box_card_q0_3] <;> decide

theorem box_card_coeff_3_1 : cachedCardCoeff 3 1 = ⟨-583691112635967518846192356685236104629206334916115373941821924, -583691112635967518846192356685236104629206334916115373088065328⟩ := by
  change Interval.mul (Interval.ofInt (132)) (cachedCardQ1 3) = _
  rw [box_card_q1_3] <;> decide

theorem box_card_coeff_3_2 : cachedCardCoeff 3 2 = ⟨2963232835180761283423665034726823416298206660957590260338897584, 2963232835180761283423665034726823416298206660957590261097904448⟩ := by
  change Interval.mul (Interval.ofInt (17424)) (cachedCardQ2 3) = _
  rw [box_card_q2_3] <;> decide

theorem box_card_coeff_3_3 : cachedCardCoeff 3 3 = ⟨-5360212953597973924930069818924638625107180084220741368235267840, -5360212953597973924930069818924638625107180084220741367931672064⟩ := by
  change Interval.mul (Interval.ofInt (2299968)) (cachedCardQ3 3) = _
  rw [box_card_q3_3] <;> decide

theorem box_card_coeff_3_4 : cachedCardCoeff 3 4 = ⟨3035957760000000000000000000000000000000000000000000000000000000, 3035957760000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_4_0 : power Interval.ops (fineBox 4) 0 = ⟨10000000000000000000000000000000000000000000000000000000, 10000000000000000000000000000000000000000000000000000000⟩ := by
  decide

theorem box_pow_4_1 : power Interval.ops (fineBox 4) 1 = ⟨9151119481392834649360161069837325697935851824359980457, 9151119481392834649360161069837325697935851824359980458⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 0) = _
  rw [box_pow_4_0] <;> decide

theorem box_pow_4_2 : power Interval.ops (fineBox 4) 2 = ⟨8374298776272746298629746736471022608668112688798100278, 8374298776272746298629746736471022608668112688798100281⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 1) = _
  rw [box_pow_4_1] <;> decide

theorem box_pow_4_3 : power Interval.ops (fineBox 4) 3 = ⟨7663420867455370394617564919310421363640090511903217740, 7663420867455370394617564919310421363640090511903217744⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 2) = _
  rw [box_pow_4_2] <;> decide

theorem box_pow_4_4 : power Interval.ops (fineBox 4) 4 = ⟨7012887999428321616562162768825478536897209311373696462, 7012887999428321616562162768825478536897209311373696468⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 3) = _
  rw [box_pow_4_3] <;> decide

theorem box_pow_4_5 : power Interval.ops (fineBox 4) 5 = ⟨6417577599239453620671292612871649296708397010234294961, 6417577599239453620671292612871649296708397010234294968⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 4) = _
  rw [box_pow_4_4] <;> decide

theorem box_pow_4_6 : power Interval.ops (fineBox 4) 6 = ⟨5872801939175042165785990517103546545499944541227215925, 5872801939175042165785990517103546545499944541227215933⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 5) = _
  rw [box_pow_4_5] <;> decide

theorem box_pow_4_7 : power Interval.ops (fineBox 4) 7 = ⟨5374271223594634552285811116606027202772681934471743090, 5374271223594634552285811116606027202772681934471743099⟩ := by
  change Interval.mul (fineBox 4) (power Interval.ops (fineBox 4) 6) = _
  rw [box_pow_4_6] <;> decide

theorem box_j420_4_1 : j420 Interval.ops (fineBox 4) 1 = ⟨1758602743017276722712246814658914747820303664647601058380, 1758602743017276722712246814658914747820303664647601059010⟩ := by
  change Interval.mul (Interval.ofInt (210)) (power Interval.ops (fineBox 4) 2) = _
  rw [box_pow_4_2] <;> decide

theorem box_j420_4_2 : j420 Interval.ops (fineBox 4) 2 = ⟨1072878921443751855246459088703458990909612671666450483600, 1072878921443751855246459088703458990909612671666450484160⟩ := by
  change Interval.mul (Interval.ofInt (140)) (power Interval.ops (fineBox 4) 3) = _
  rw [box_pow_4_3] <;> decide

theorem box_j420_4_3 : j420 Interval.ops (fineBox 4) 3 = ⟨736353239939973769739027090726675246374206977694238128510, 736353239939973769739027090726675246374206977694238129140⟩ := by
  change Interval.mul (Interval.ofInt (105)) (power Interval.ops (fineBox 4) 4) = _
  rw [box_pow_4_4] <;> decide

theorem box_j420_4_4 : j420 Interval.ops (fineBox 4) 4 = ⟨539076518336114104136388579481218540923505348859680776724, 539076518336114104136388579481218540923505348859680777312⟩ := by
  change Interval.mul (Interval.ofInt (84)) (power Interval.ops (fineBox 4) 5) = _
  rw [box_pow_4_5] <;> decide

theorem box_j420_4_5 : j420 Interval.ops (fineBox 4) 5 = ⟨411096135742252951605019336197248258184996117885905114750, 411096135742252951605019336197248258184996117885905115310⟩ := by
  change Interval.mul (Interval.ofInt (70)) (power Interval.ops (fineBox 4) 6) = _
  rw [box_pow_4_6] <;> decide

theorem box_j420_4_6 : j420 Interval.ops (fineBox 4) 6 = ⟨322456273415678073137148666996361632166360916068304585400, 322456273415678073137148666996361632166360916068304585940⟩ := by
  change Interval.mul (Interval.ofInt (60)) (power Interval.ops (fineBox 4) 7) = _
  rw [box_pow_4_7] <;> decide

theorem box_alias_term_4_0 : Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 4) 1) = ⟨-1758602743017276722712246814658914747820303664647601059010, -1758602743017276722712246814658914747820303664647601058380⟩ := by
  rw [box_j420_4_1] <;> decide

theorem box_alias_term_4_1 : Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 4) 2) = ⟨21457578428875037104929181774069179818192253433329009672000, 21457578428875037104929181774069179818192253433329009683200⟩ := by
  rw [box_j420_4_2] <;> decide

theorem box_alias_term_4_2 : Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 4) 3) = ⟨-88362388792796852368683250887201029564904837323308575496800, -88362388792796852368683250887201029564904837323308575421200⟩ := by
  rw [box_j420_4_3] <;> decide

theorem box_alias_term_4_3 : Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 4) 4) = ⟨161722955500834231240916573844365562277051604657904233017200, 161722955500834231240916573844365562277051604657904233193600⟩ := by
  rw [box_j420_4_4] <;> decide

theorem box_alias_term_4_4 : Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 4) 5) = ⟨-135661724794943474029656380945091925201048718902348688052300, -135661724794943474029656380945091925201048718902348687867500⟩ := by
  rw [box_j420_4_5] <;> decide

theorem box_alias_term_4_5 : Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 4) 6) = ⟨42564228090869505654103624043519735445959640921016205272800, 42564228090869505654103624043519735445959640921016205344080⟩ := by
  rw [box_j420_4_6] <;> decide

theorem box_alias_4 : jXD Interval.ops (fineBox 4) = ⟨-37954310178829121102498984997391972570360878055416646110, -37954310178829121102498984997391972570360878055416126200⟩ := by
  change Interval.add (Interval.mul (Interval.ofInt (-1)) (j420 Interval.ops (fineBox 4) 1)) (Interval.add (Interval.mul (Interval.ofInt (20)) (j420 Interval.ops (fineBox 4) 2)) (Interval.add (Interval.mul (Interval.ofInt (-120)) (j420 Interval.ops (fineBox 4) 3)) (Interval.add (Interval.mul (Interval.ofInt (300)) (j420 Interval.ops (fineBox 4) 4)) (Interval.add (Interval.mul (Interval.ofInt (-330)) (j420 Interval.ops (fineBox 4) 5)) (Interval.add (Interval.mul (Interval.ofInt (132)) (j420 Interval.ops (fineBox 4) 6)) (Interval.ofInt (0))))))) = _
  rw [box_alias_term_4_0, box_alias_term_4_1, box_alias_term_4_2, box_alias_term_4_3, box_alias_term_4_4, box_alias_term_4_5] <;> decide

theorem box_card_s_4 : cachedCardS 4 = ⟨1207947771543854173715541261218526992127532440815517420324, 1207947771543854173715541261218526992127532440815517420456⟩ := by
  decide

theorem box_card_q3_4 : cachedCardQ3 4 = ⟨-2092052228456145826284458738781473007872467559184482579676, -2092052228456145826284458738781473007872467559184482579544⟩ := by
  change sub Interval.ops (cachedCardS 4) (Interval.ofInt (330)) = _
  rw [box_card_s_4] <;> decide

theorem box_card_q2_4 : cachedCardQ2 4 = ⟨143291017268304454181196090934157190531347490020497350516622, 143291017268304454181196090934157190531347490020497350560183⟩ := by
  change Interval.add (Interval.mul (cachedCardS 4) (cachedCardQ3 4)) (Interval.ofInt (39600)) = _
  rw [box_card_s_4, box_card_q3_4] <;> decide

theorem box_card_q1_4 : cachedCardQ1 4 = ⟨-3599993500849970782513947858379242226894098160798463010945441, -3599993500849970782513947858379242226894098160798463003792058⟩ := by
  change sub Interval.ops (Interval.mul (cachedCardS 4) (cachedCardQ2 4)) (Interval.ofInt (2090880)) = _
  rw [box_card_s_4, box_card_q2_4] <;> decide

theorem box_card_q0_4 : cachedCardQ0 4 = ⟨25133187307591969706107136108559628891763745478714102779368179, 25133187307591969706107136108559628891763745478714103690979399⟩ := by
  change Interval.add (Interval.mul (cachedCardS 4) (cachedCardQ1 4)) (Interval.ofInt (45999360)) = _
  rw [box_card_s_4, box_card_q1_4] <;> decide

theorem box_card_coeff_4_0 : cachedCardCoeff 4 0 = ⟨25133187307591969706107136108559628891763745478714102779368179, 25133187307591969706107136108559628891763745478714103690979399⟩ := by
  change cachedCardQ0 4 = _
  rw [box_card_q0_4] <;> decide

theorem box_card_coeff_4_1 : cachedCardCoeff 4 1 = ⟨-475199142112196143291841117306059973950020957225397117444798212, -475199142112196143291841117306059973950020957225397116500551656⟩ := by
  change Interval.mul (Interval.ofInt (132)) (cachedCardQ1 4) = _
  rw [box_card_q1_4] <;> decide

theorem box_card_coeff_4_2 : cachedCardCoeff 4 2 = ⟨2496702684882936809653160688436754887818198666117145835401621728, 2496702684882936809653160688436754887818198666117145836160628592⟩ := by
  change Interval.mul (Interval.ofInt (17424)) (cachedCardQ2 4) = _
  rw [box_card_q2_4] <;> decide

theorem box_card_coeff_4_3 : cachedCardCoeff 4 3 = ⟨-4811653179777824803787813996517746910970423467162416029812250368, -4811653179777824803787813996517746910970423467162416029508654592⟩ := by
  change Interval.mul (Interval.ofInt (2299968)) (cachedCardQ3 4) = _
  rw [box_card_q3_4] <;> decide

theorem box_card_coeff_4_4 : cachedCardCoeff 4 4 = ⟨3035957760000000000000000000000000000000000000000000000000000000, 3035957760000000000000000000000000000000000000000000000000000000⟩ := by
  decide


end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
