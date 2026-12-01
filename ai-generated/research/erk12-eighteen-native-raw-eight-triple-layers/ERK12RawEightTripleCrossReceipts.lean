module
public import ERK12RawEightTripleCardinalReceipts

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare

theorem box_cross_0_1_0 : rowCross Interval.ops fineBox 0 1 0 = ⟨-472152877127678597336744524108416597988620776210160083501595849, -472152877127678597336744524108416597988620776210151350972708698⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_0, box_cprim_0_0, box_alias_0, box_alias_1] <;> decide

theorem box_cross_0_1_1 : rowCross Interval.ops fineBox 0 1 1 = ⟨115925419770628008461218962258610297586888553150022845968056916, 115925419770628008461218962258610297586888553150026575681237513⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_1, box_cprim_0_1, box_alias_0, box_alias_1] <;> decide

theorem box_cross_0_1_2 : rowCross Interval.ops fineBox 0 1 2 = ⟨9470746295109928394008411296228868322654763748830811728395541, 9470746295109928394008411296228868322654763748831757649052982⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_2, box_cprim_0_2, box_alias_0, box_alias_1] <;> decide

theorem box_cross_0_1_3 : rowCross Interval.ops fineBox 0 1 3 = ⟨3561175594569545925116768047675538217851440207511057101499060, 3561175594569545925116768047675538217851440207511665042954793⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_3, box_cprim_0_3, box_alias_0, box_alias_1] <;> decide

theorem box_cross_0_1_4 : rowCross Interval.ops fineBox 0 1 4 = ⟨2122567899144500034073899908096518705998368226450846689878826, 2122567899144500034073899908096518705998368226451334492758126⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_4, box_cprim_0_4, box_alias_0, box_alias_1] <;> decide

theorem box_cross_0_2_0 : rowCross Interval.ops fineBox 0 2 0 = ⟨208839482111314725351362967292535992884164774314194273183421298, 208839482111314725351362967292535992884164774314203914154641103⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_0, box_cprim_0_0, box_alias_0, box_alias_2] <;> decide

theorem box_cross_0_2_1 : rowCross Interval.ops fineBox 0 2 1 = ⟨438732774891577356061578951665214147918099425059673245284367367, 438732774891577356061578951665214147918099425059682239075506756⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_1, box_cprim_0_1, box_alias_0, box_alias_2] <;> decide

theorem box_cross_0_2_2 : rowCross Interval.ops fineBox 0 2 2 = ⟨-206317881835348244800707339192248096150221992430243733539663845, -206317881835348244800707339192248096150221992430238222444424102⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_2, box_cprim_0_2, box_alias_0, box_alias_2] <;> decide

theorem box_cross_0_2_3 : rowCross Interval.ops fineBox 0 2 3 = ⟨-26066980309198167262525211650528894636930727006960318608119781, -26066980309198167262525211650528894636930727006958864237100897⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_3, box_cprim_0_3, box_alias_0, box_alias_2] <;> decide

theorem box_cross_0_2_4 : rowCross Interval.ops fineBox 0 2 4 = ⟨-13049256946260447827699749238106966889491479661394388009578536, -13049256946260447827699749238106966889491479661393351727918623⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_4, box_cprim_0_4, box_alias_0, box_alias_2] <;> decide

theorem box_cross_0_3_0 : rowCross Interval.ops fineBox 0 3 0 = ⟨-855584059372975638509154754822762259240807684699387360566903519, -855584059372975638509154754822762259240807684699375512232139357⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_0, box_cprim_0_0, box_alias_0, box_alias_3] <;> decide

theorem box_cross_0_3_1 : rowCross Interval.ops fineBox 0 3 1 = ⟨202533899282637352012472260079959593206720172469042390130971573, 202533899282637352012472260079959593206720172469049783772236094⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_1, box_cprim_0_1, box_alias_0, box_alias_3] <;> decide

theorem box_cross_0_3_2 : rowCross Interval.ops fineBox 0 3 2 = ⟨-639950987667944442744040446834246945809224705089160919288174344, -639950987667944442744040446834246945809224705089147768226722452⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_2, box_cprim_0_2, box_alias_0, box_alias_3] <;> decide

theorem box_cross_0_3_3 : rowCross Interval.ops fineBox 0 3 3 = ⟨379992952066006299253131393888968224983059146918328918582396111, 379992952066006299253131393888968224983059146918337974021137942⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_3, box_cprim_0_3, box_alias_0, box_alias_3] <;> decide

theorem box_cross_0_3_4 : rowCross Interval.ops fineBox 0 3 4 = ⟨65281849822207855831844250263391400073494357177853702419451183, 65281849822207855831844250263391400073494357177856130699743846⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_4, box_cprim_0_4, box_alias_0, box_alias_3] <;> decide

theorem box_cross_0_4_0 : rowCross Interval.ops fineBox 0 4 0 = ⟨775817582071879935209949324194392994408046637860772752015568372, 775817582071879935209949324194392994408046637860790569144967108⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_0, box_cprim_0_0, box_alias_0, box_alias_4] <;> decide

theorem box_cross_0_4_1 : rowCross Interval.ops fineBox 0 4 1 = ⟨515894639753305020232089256585957685968830812839662606354547018, 515894639753305020232089256585957685968830812839673214921264909⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_1, box_cprim_0_1, box_alias_0, box_alias_4] <;> decide

theorem box_cross_0_4_2 : rowCross Interval.ops fineBox 0 4 2 = ⟨-378080230629480392938265842043073630486229414131750129617807600, -378080230629480392938265842043073630486229414131739201376026306⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_2, box_cprim_0_2, box_alias_0, box_alias_4] <;> decide

theorem box_cross_0_4_3 : rowCross Interval.ops fineBox 0 4 3 = ⟨1123860276207007845324041079258383374446074026714377934587950663, 1123860276207007845324041079258383374446074026714401323291577171⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_3, box_cprim_0_3, box_alias_0, box_alias_4] <;> decide

theorem box_cross_0_4_4 : rowCross Interval.ops fineBox 0 4 4 = ⟨-917064808381831379136649138006806653838350209616885292466625134, -917064808381831379136649138006806653838350209616864676863040505⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 0))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_4, box_cprim_0_4, box_alias_0, box_alias_4] <;> decide

theorem box_cross_1_0_0 : rowCross Interval.ops fineBox 1 0 0 = ⟨472152877127678597336744524108416597988620776210151350972708698, 472152877127678597336744524108416597988620776210160083501595849⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_0, box_cprim_1_0, box_alias_1, box_alias_0] <;> decide

theorem box_cross_1_0_1 : rowCross Interval.ops fineBox 1 0 1 = ⟨-115925419770628008461218962258610297586888553150026575681237513, -115925419770628008461218962258610297586888553150022845968056916⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_1, box_cprim_1_1, box_alias_1, box_alias_0] <;> decide

theorem box_cross_1_0_2 : rowCross Interval.ops fineBox 1 0 2 = ⟨-9470746295109928394008411296228868322654763748831757649052982, -9470746295109928394008411296228868322654763748830811728395541⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_2, box_cprim_1_2, box_alias_1, box_alias_0] <;> decide

theorem box_cross_1_0_3 : rowCross Interval.ops fineBox 1 0 3 = ⟨-3561175594569545925116768047675538217851440207511665042954793, -3561175594569545925116768047675538217851440207511057101499060⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_3, box_cprim_1_3, box_alias_1, box_alias_0] <;> decide

theorem box_cross_1_0_4 : rowCross Interval.ops fineBox 1 0 4 = ⟨-2122567899144500034073899908096518705998368226451334492758126, -2122567899144500034073899908096518705998368226450846689878826⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_4, box_cprim_1_4, box_alias_1, box_alias_0] <;> decide

theorem box_cross_1_2_0 : rowCross Interval.ops fineBox 1 2 0 = ⟨1572239798920902993326336598379976994224836324036669960730469496, 1572239798920902993326336598379976994224836324036693273483239738⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_0, box_cprim_1_0, box_alias_1, box_alias_2] <;> decide

theorem box_cross_1_2_1 : rowCross Interval.ops fineBox 1 2 1 = ⟨-1613561250758058721392684002085086625379372120590049112186401216, -1613561250758058721392684002085086625379372120590024760658627156⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_1, box_cprim_1_1, box_alias_1, box_alias_2] <;> decide

theorem box_cross_1_2_2 : rowCross Interval.ops fineBox 1 2 2 = ⟨474823164197966178110342165350357855298658053698668929387178721, 474823164197966178110342165350357855298658053698680084074091224⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_2, box_cprim_1_2, box_alias_1, box_alias_2] <;> decide

theorem box_cross_1_2_3 : rowCross Interval.ops fineBox 1 2 3 = ⟨49496848639650123346466336380533359978358989946993796999307234, 49496848639650123346466336380533359978358989946996982623011648⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_3, box_cprim_1_3, box_alias_1, box_alias_2] <;> decide

theorem box_cross_1_2_4 : rowCross Interval.ops fineBox 1 2 4 = ⟨23270217078995509878587614020780378226904566286453363558798162, 23270217078995509878587614020780378226904566286455654373729245⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_4, box_cprim_1_4, box_alias_1, box_alias_2] <;> decide

theorem box_cross_1_3_0 : rowCross Interval.ops fineBox 1 3 0 = ⟨-1127587562161781978541329294226173668684987047156234764588942906, -1127587562161781978541329294226173668684987047156206582996616305⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_0, box_cprim_1_0, box_alias_1, box_alias_3] <;> decide

theorem box_cross_1_3_1 : rowCross Interval.ops fineBox 1 3 1 = ⟨295723652893456711524243003042913112552718692712723906086090189, 295723652893456711524243003042913112552718692712746423672958238⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_1, box_cprim_1_1, box_alias_1, box_alias_3] <;> decide

theorem box_cross_1_3_2 : rowCross Interval.ops fineBox 1 3 2 = ⟨1668774642512048723886723947612732331663344553642643642129382591, 1668774642512048723886723947612732331663344553642669095171374921⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_2, box_cprim_1_2, box_alias_1, box_alias_3] <;> decide

theorem box_cross_1_3_3 : rowCross Interval.ops fineBox 1 3 3 = ⟨-927263047561922883220067625664978148291793550718704452805031053, -927263047561922883220067625664978148291793550718687123313882987⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_3, box_cprim_1_3, box_alias_1, box_alias_3] <;> decide

theorem box_cross_1_3_4 : rowCross Interval.ops fineBox 1 3 4 = ⟨-148835334600128560863233864076644011441727796024774493296190338, -148835334600128560863233864076644011441727796024769543020294030⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_4, box_cprim_1_4, box_alias_1, box_alias_3] <;> decide

theorem box_cross_1_4_0 : rowCross Interval.ops fineBox 1 4 0 = ⟨3146384068977598721624323321188628233893060705229433023853090750, 3146384068977598721624323321188628233893060705229479191076602625⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_0, box_cprim_1_0, box_alias_1, box_alias_4] <;> decide

theorem box_cross_1_4_1 : rowCross Interval.ops fineBox 1 4 1 = ⟨-2542087648040464919722694538553940214825050065910506910905841394, -2542087648040464919722694538553940214825050065910468655056896172⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_1, box_cprim_1_1, box_alias_1, box_alias_4] <;> decide

theorem box_cross_1_4_2 : rowCross Interval.ops fineBox 1 4 2 = ⟨845045501789887217893601843245658042581744781304913777826234017, 845045501789887217893601843245658042581744781304936355266401583⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_2, box_cprim_1_2, box_alias_1, box_alias_4] <;> decide

theorem box_cross_1_4_3 : rowCross Interval.ops fineBox 1 4 3 = ⟨-2853812626696515475189818957823021540635419241037904721331909658, -2853812626696515475189818957823021540635419241037860280695727633⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_3, box_cprim_1_3, box_alias_1, box_alias_4] <;> decide

theorem box_cross_1_4_4 : rowCross Interval.ops fineBox 1 4 4 = ⟨2274489931809339418153548824629475367595522541921594071055619501, 2274489931809339418153548824629475367595522541921633099447380974⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 1))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_4, box_cprim_1_4, box_alias_1, box_alias_4] <;> decide

theorem box_cross_2_0_0 : rowCross Interval.ops fineBox 2 0 0 = ⟨-208839482111314725351362967292535992884164774314203914154641103, -208839482111314725351362967292535992884164774314194273183421298⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_0, box_cprim_2_0, box_alias_2, box_alias_0] <;> decide

theorem box_cross_2_0_1 : rowCross Interval.ops fineBox 2 0 1 = ⟨-438732774891577356061578951665214147918099425059682239075506756, -438732774891577356061578951665214147918099425059673245284367367⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_1, box_cprim_2_1, box_alias_2, box_alias_0] <;> decide

theorem box_cross_2_0_2 : rowCross Interval.ops fineBox 2 0 2 = ⟨206317881835348244800707339192248096150221992430238222444424102, 206317881835348244800707339192248096150221992430243733539663845⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_2, box_cprim_2_2, box_alias_2, box_alias_0] <;> decide

theorem box_cross_2_0_3 : rowCross Interval.ops fineBox 2 0 3 = ⟨26066980309198167262525211650528894636930727006958864237100897, 26066980309198167262525211650528894636930727006960318608119781⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_3, box_cprim_2_3, box_alias_2, box_alias_0] <;> decide

theorem box_cross_2_0_4 : rowCross Interval.ops fineBox 2 0 4 = ⟨13049256946260447827699749238106966889491479661393351727918623, 13049256946260447827699749238106966889491479661394388009578536⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_4, box_cprim_2_4, box_alias_2, box_alias_0] <;> decide

theorem box_cross_2_1_0 : rowCross Interval.ops fineBox 2 1 0 = ⟨-1572239798920902993326336598379976994224836324036693273483239738, -1572239798920902993326336598379976994224836324036669960730469496⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_0, box_cprim_2_0, box_alias_2, box_alias_1] <;> decide

theorem box_cross_2_1_1 : rowCross Interval.ops fineBox 2 1 1 = ⟨1613561250758058721392684002085086625379372120590024760658627156, 1613561250758058721392684002085086625379372120590049112186401216⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_1, box_cprim_2_1, box_alias_2, box_alias_1] <;> decide

theorem box_cross_2_1_2 : rowCross Interval.ops fineBox 2 1 2 = ⟨-474823164197966178110342165350357855298658053698680084074091224, -474823164197966178110342165350357855298658053698668929387178721⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_2, box_cprim_2_2, box_alias_2, box_alias_1] <;> decide

theorem box_cross_2_1_3 : rowCross Interval.ops fineBox 2 1 3 = ⟨-49496848639650123346466336380533359978358989946996982623011648, -49496848639650123346466336380533359978358989946993796999307234⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_3, box_cprim_2_3, box_alias_2, box_alias_1] <;> decide

theorem box_cross_2_1_4 : rowCross Interval.ops fineBox 2 1 4 = ⟨-23270217078995509878587614020780378226904566286455654373729245, -23270217078995509878587614020780378226904566286453363558798162⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_4, box_cprim_2_4, box_alias_2, box_alias_1] <;> decide

theorem box_cross_2_3_0 : rowCross Interval.ops fineBox 2 3 0 = ⟨-2350294916558113738246790086651452723094660406405525897385477135, -2350294916558113738246790086651452723094660406405495662862397868⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_0, box_cprim_2_0, box_alias_2, box_alias_3] <;> decide

theorem box_cross_2_3_1 : rowCross Interval.ops fineBox 2 3 1 = ⟨3938260578100520074061081797405134825131966360830508121031181203, 3938260578100520074061081797405134825131966360830554796785411039⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_1, box_cprim_2_1, box_alias_2, box_alias_3] <;> decide

theorem box_cross_2_3_2 : rowCross Interval.ops fineBox 2 3 2 = ⟨-4269409753737895480953190298828025945335929841870834864545265144, -4269409753737895480953190298828025945335929841870779813674776216⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_2, box_cprim_2_2, box_alias_2, box_alias_3] <;> decide

theorem box_cross_2_3_3 : rowCross Interval.ops fineBox 2 3 3 = ⟨1505821273704133625339636204525435736395982210279029703077568512, 1505821273704133625339636204525435736395982210279059487664691552⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_3, box_cprim_2_3, box_alias_2, box_alias_3] <;> decide

theorem box_cross_2_3_4 : rowCross Interval.ops fineBox 2 3 4 = ⟨199318809715854834610957200539725131553718773180043557312547441, 199318809715854834610957200539725131553718773180052492499325304⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_4, box_cprim_2_4, box_alias_2, box_alias_3] <;> decide

theorem box_cross_2_4_0 : rowCross Interval.ops fineBox 2 4 0 = ⟨1191737013592869601457684789737291567956901149455048664768764111, 1191737013592869601457684789737291567956901149455090826504684777⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_0, box_cprim_2_0, box_alias_2, box_alias_4] <;> decide

theorem box_cross_2_4_1 : rowCross Interval.ops fineBox 2 4 1 = ⟨-2440099576282459454531102804219460752611667457029978821823446711, -2440099576282459454531102804219460752611667457029895408542645131⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_1, box_cprim_2_1, box_alias_2, box_alias_4] <;> decide

theorem box_cross_2_4_2 : rowCross Interval.ops fineBox 2 4 2 = ⟨546235036100513414262825124986135704484365903139207429002490059, 546235036100513414262825124986135704484365903139272964556924741⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_2, box_cprim_2_2, box_alias_2, box_alias_4] <;> decide

theorem box_cross_2_4_3 : rowCross Interval.ops fineBox 2 4 3 = ⟨5268691493706996050170913642746630969885518678631218248245547093, 5268691493706996050170913642746630969885518678631293839238853114⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_3, box_cprim_2_3, box_alias_2, box_alias_4] <;> decide

theorem box_cross_2_4_4 : rowCross Interval.ops fineBox 2 4 4 = ⟨-3929253042350877621380957239317986368891189556554916136189235281, -3929253042350877621380957239317986368891189556554850929080575489⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 2))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_4, box_cprim_2_4, box_alias_2, box_alias_4] <;> decide

theorem box_cross_3_0_0 : rowCross Interval.ops fineBox 3 0 0 = ⟨855584059372975638509154754822762259240807684699375512232139357, 855584059372975638509154754822762259240807684699387360566903519⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_0, box_cprim_3_0, box_alias_3, box_alias_0] <;> decide

theorem box_cross_3_0_1 : rowCross Interval.ops fineBox 3 0 1 = ⟨-202533899282637352012472260079959593206720172469049783772236094, -202533899282637352012472260079959593206720172469042390130971573⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_1, box_cprim_3_1, box_alias_3, box_alias_0] <;> decide

theorem box_cross_3_0_2 : rowCross Interval.ops fineBox 3 0 2 = ⟨639950987667944442744040446834246945809224705089147768226722452, 639950987667944442744040446834246945809224705089160919288174344⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_2, box_cprim_3_2, box_alias_3, box_alias_0] <;> decide

theorem box_cross_3_0_3 : rowCross Interval.ops fineBox 3 0 3 = ⟨-379992952066006299253131393888968224983059146918337974021137942, -379992952066006299253131393888968224983059146918328918582396111⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_3, box_cprim_3_3, box_alias_3, box_alias_0] <;> decide

theorem box_cross_3_0_4 : rowCross Interval.ops fineBox 3 0 4 = ⟨-65281849822207855831844250263391400073494357177856130699743846, -65281849822207855831844250263391400073494357177853702419451183⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_4, box_cprim_3_4, box_alias_3, box_alias_0] <;> decide

theorem box_cross_3_1_0 : rowCross Interval.ops fineBox 3 1 0 = ⟨1127587562161781978541329294226173668684987047156206582996616305, 1127587562161781978541329294226173668684987047156234764588942906⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_0, box_cprim_3_0, box_alias_3, box_alias_1] <;> decide

theorem box_cross_3_1_1 : rowCross Interval.ops fineBox 3 1 1 = ⟨-295723652893456711524243003042913112552718692712746423672958238, -295723652893456711524243003042913112552718692712723906086090189⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_1, box_cprim_3_1, box_alias_3, box_alias_1] <;> decide

theorem box_cross_3_1_2 : rowCross Interval.ops fineBox 3 1 2 = ⟨-1668774642512048723886723947612732331663344553642669095171374921, -1668774642512048723886723947612732331663344553642643642129382591⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_2, box_cprim_3_2, box_alias_3, box_alias_1] <;> decide

theorem box_cross_3_1_3 : rowCross Interval.ops fineBox 3 1 3 = ⟨927263047561922883220067625664978148291793550718687123313882987, 927263047561922883220067625664978148291793550718704452805031053⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_3, box_cprim_3_3, box_alias_3, box_alias_1] <;> decide

theorem box_cross_3_1_4 : rowCross Interval.ops fineBox 3 1 4 = ⟨148835334600128560863233864076644011441727796024769543020294030, 148835334600128560863233864076644011441727796024774493296190338⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_4, box_cprim_3_4, box_alias_3, box_alias_1] <;> decide

theorem box_cross_3_2_0 : rowCross Interval.ops fineBox 3 2 0 = ⟨2350294916558113738246790086651452723094660406405495662862397868, 2350294916558113738246790086651452723094660406405525897385477135⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_0, box_cprim_3_0, box_alias_3, box_alias_2] <;> decide

theorem box_cross_3_2_1 : rowCross Interval.ops fineBox 3 2 1 = ⟨-3938260578100520074061081797405134825131966360830554796785411039, -3938260578100520074061081797405134825131966360830508121031181203⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_1, box_cprim_3_1, box_alias_3, box_alias_2] <;> decide

theorem box_cross_3_2_2 : rowCross Interval.ops fineBox 3 2 2 = ⟨4269409753737895480953190298828025945335929841870779813674776216, 4269409753737895480953190298828025945335929841870834864545265144⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_2, box_cprim_3_2, box_alias_3, box_alias_2] <;> decide

theorem box_cross_3_2_3 : rowCross Interval.ops fineBox 3 2 3 = ⟨-1505821273704133625339636204525435736395982210279059487664691552, -1505821273704133625339636204525435736395982210279029703077568512⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_3, box_cprim_3_3, box_alias_3, box_alias_2] <;> decide

theorem box_cross_3_2_4 : rowCross Interval.ops fineBox 3 2 4 = ⟨-199318809715854834610957200539725131553718773180052492499325304, -199318809715854834610957200539725131553718773180043557312547441⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_4, box_cprim_3_4, box_alias_3, box_alias_2] <;> decide

theorem box_cross_3_4_0 : rowCross Interval.ops fineBox 3 4 0 = ⟨3848740283203301188938505544421540253418292431072813109488384955, 3848740283203301188938505544421540253418292431072867267312810817⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_0, box_cprim_3_0, box_alias_3, box_alias_4] <;> decide

theorem box_cross_3_4_1 : rowCross Interval.ops fineBox 3 4 1 = ⟨-5757332363966730072175681298610662759408148735387604179988129344, -5757332363966730072175681298610662759408148735387529643505384674⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_1, box_cprim_3_1, box_alias_3, box_alias_4] <;> decide

theorem box_cross_3_4_2 : rowCross Interval.ops fineBox 3 4 2 = ⟨9518045928580724904010495977929859082470036859632614838388664741, 9518045928580724904010495977929859082470036859632739751152304304⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_2, box_cprim_3_2, box_alias_3, box_alias_4] <;> decide

theorem box_cross_3_4_3 : rowCross Interval.ops fineBox 3 4 3 = ⟨-11882194176744258108472222958982439557009421001327249291238098287, -11882194176744258108472222958982439557009421001327109097745819115⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_3, box_cprim_3_3, box_alias_3, box_alias_4] <;> decide

theorem box_cross_3_4_4 : rowCross Interval.ops fineBox 3 4 4 = ⟨5649412935068649010091284042755387480770630229862775277411125082, 5649412935068649010091284042755387480770630229862859150088719743⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 3))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 4))) = _
  rw [box_cprim_4_4, box_cprim_3_4, box_alias_3, box_alias_4] <;> decide

theorem box_cross_4_0_0 : rowCross Interval.ops fineBox 4 0 0 = ⟨-775817582071879935209949324194392994408046637860790569144967108, -775817582071879935209949324194392994408046637860772752015568372⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 0)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_0, box_cprim_4_0, box_alias_4, box_alias_0] <;> decide

theorem box_cross_4_0_1 : rowCross Interval.ops fineBox 4 0 1 = ⟨-515894639753305020232089256585957685968830812839673214921264909, -515894639753305020232089256585957685968830812839662606354547018⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 0)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_1, box_cprim_4_1, box_alias_4, box_alias_0] <;> decide

theorem box_cross_4_0_2 : rowCross Interval.ops fineBox 4 0 2 = ⟨378080230629480392938265842043073630486229414131739201376026306, 378080230629480392938265842043073630486229414131750129617807600⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 0)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_2, box_cprim_4_2, box_alias_4, box_alias_0] <;> decide

theorem box_cross_4_0_3 : rowCross Interval.ops fineBox 4 0 3 = ⟨-1123860276207007845324041079258383374446074026714401323291577171, -1123860276207007845324041079258383374446074026714377934587950663⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 0)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_3, box_cprim_4_3, box_alias_4, box_alias_0] <;> decide

theorem box_cross_4_0_4 : rowCross Interval.ops fineBox 4 0 4 = ⟨917064808381831379136649138006806653838350209616864676863040505, 917064808381831379136649138006806653838350209616885292466625134⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 0)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 0))) = _
  rw [box_cprim_0_4, box_cprim_4_4, box_alias_4, box_alias_0] <;> decide

theorem box_cross_4_1_0 : rowCross Interval.ops fineBox 4 1 0 = ⟨-3146384068977598721624323321188628233893060705229479191076602625, -3146384068977598721624323321188628233893060705229433023853090750⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 1)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_0, box_cprim_4_0, box_alias_4, box_alias_1] <;> decide

theorem box_cross_4_1_1 : rowCross Interval.ops fineBox 4 1 1 = ⟨2542087648040464919722694538553940214825050065910468655056896172, 2542087648040464919722694538553940214825050065910506910905841394⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 1)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_1, box_cprim_4_1, box_alias_4, box_alias_1] <;> decide

theorem box_cross_4_1_2 : rowCross Interval.ops fineBox 4 1 2 = ⟨-845045501789887217893601843245658042581744781304936355266401583, -845045501789887217893601843245658042581744781304913777826234017⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 1)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_2, box_cprim_4_2, box_alias_4, box_alias_1] <;> decide

theorem box_cross_4_1_3 : rowCross Interval.ops fineBox 4 1 3 = ⟨2853812626696515475189818957823021540635419241037860280695727633, 2853812626696515475189818957823021540635419241037904721331909658⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 1)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_3, box_cprim_4_3, box_alias_4, box_alias_1] <;> decide

theorem box_cross_4_1_4 : rowCross Interval.ops fineBox 4 1 4 = ⟨-2274489931809339418153548824629475367595522541921633099447380974, -2274489931809339418153548824629475367595522541921594071055619501⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 1)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 1))) = _
  rw [box_cprim_1_4, box_cprim_4_4, box_alias_4, box_alias_1] <;> decide

theorem box_cross_4_2_0 : rowCross Interval.ops fineBox 4 2 0 = ⟨-1191737013592869601457684789737291567956901149455090826504684777, -1191737013592869601457684789737291567956901149455048664768764111⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 2)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_0, box_cprim_4_0, box_alias_4, box_alias_2] <;> decide

theorem box_cross_4_2_1 : rowCross Interval.ops fineBox 4 2 1 = ⟨2440099576282459454531102804219460752611667457029895408542645131, 2440099576282459454531102804219460752611667457029978821823446711⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 2)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_1, box_cprim_4_1, box_alias_4, box_alias_2] <;> decide

theorem box_cross_4_2_2 : rowCross Interval.ops fineBox 4 2 2 = ⟨-546235036100513414262825124986135704484365903139272964556924741, -546235036100513414262825124986135704484365903139207429002490059⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 2)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_2, box_cprim_4_2, box_alias_4, box_alias_2] <;> decide

theorem box_cross_4_2_3 : rowCross Interval.ops fineBox 4 2 3 = ⟨-5268691493706996050170913642746630969885518678631293839238853114, -5268691493706996050170913642746630969885518678631218248245547093⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 2)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_3, box_cprim_4_3, box_alias_4, box_alias_2] <;> decide

theorem box_cross_4_2_4 : rowCross Interval.ops fineBox 4 2 4 = ⟨3929253042350877621380957239317986368891189556554850929080575489, 3929253042350877621380957239317986368891189556554916136189235281⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 2)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 2))) = _
  rw [box_cprim_2_4, box_cprim_4_4, box_alias_4, box_alias_2] <;> decide

theorem box_cross_4_3_0 : rowCross Interval.ops fineBox 4 3 0 = ⟨-3848740283203301188938505544421540253418292431072867267312810817, -3848740283203301188938505544421540253418292431072813109488384955⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 3)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 0) (fineBox 4)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_0, box_cprim_4_0, box_alias_4, box_alias_3] <;> decide

theorem box_cross_4_3_1 : rowCross Interval.ops fineBox 4 3 1 = ⟨5757332363966730072175681298610662759408148735387529643505384674, 5757332363966730072175681298610662759408148735387604179988129344⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 3)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 1) (fineBox 4)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_1, box_cprim_4_1, box_alias_4, box_alias_3] <;> decide

theorem box_cross_4_3_2 : rowCross Interval.ops fineBox 4 3 2 = ⟨-9518045928580724904010495977929859082470036859632739751152304304, -9518045928580724904010495977929859082470036859632614838388664741⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 3)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 2) (fineBox 4)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_2, box_cprim_4_2, box_alias_4, box_alias_3] <;> decide

theorem box_cross_4_3_3 : rowCross Interval.ops fineBox 4 3 3 = ⟨11882194176744258108472222958982439557009421001327109097745819115, 11882194176744258108472222958982439557009421001327249291238098287⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 3)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 3) (fineBox 4)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_3, box_cprim_4_3, box_alias_4, box_alias_3] <;> decide

theorem box_cross_4_3_4 : rowCross Interval.ops fineBox 4 3 4 = ⟨-5649412935068649010091284042755387480770630229862859150088719743, -5649412935068649010091284042755387480770630229862775277411125082⟩ := by
  change sub Interval.ops (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 3)) (jXD Interval.ops (fineBox 4))) (Interval.mul (cPrim Interval.ops (fineBox 4) (fineBox 4)) (jXD Interval.ops (fineBox 3))) = _
  rw [box_cprim_3_4, box_cprim_4_4, box_alias_4, box_alias_3] <;> decide


end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
