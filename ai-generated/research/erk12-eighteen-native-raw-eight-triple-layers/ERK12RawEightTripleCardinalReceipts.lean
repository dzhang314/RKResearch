module
public import ERK12RawEightTripleFixedReceipts

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.RawEightTriple

open QZeroSquare

theorem box_cprim_term_0_0_0 : Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 0) 1) = ⟨410003586010175824207885903550960994725673697758389136086423450, 410003586010175824207885903550960994725673697758389142202120444⟩ := by
  rw [box_card_coeff_0_0, box_j420_0_1] <;> decide

theorem box_cprim_term_0_0_1 : Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 0) 2) = ⟨-190723018290703554512245249890783659064425194680967091099977894, -190723018290703554512245249890783659064425194680967059861612641⟩ := by
  rw [box_card_coeff_0_1, box_j420_0_2] <;> decide

theorem box_cprim_term_0_0_2 : Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 0) 3) = ⟨34226427903528349808715869452616398585215565036936829520682651, 34226427903528349808715869452616398585215565036936895438462853⟩ := by
  rw [box_card_coeff_0_2, box_j420_0_3] <;> decide

theorem box_cprim_term_0_0_3 : Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 0) 4) = ⟨-2714845452481347727681794995859225590362305935058360445759071, -2714845452481347727681794995859225590362305935058298855352633⟩ := by
  rw [box_card_coeff_0_3, box_j420_0_4] <;> decide

theorem box_cprim_term_0_0_4 : Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 0) 5) = ⟨79519413079251114936349157156677227775797283798361404216320, 79519413079251114936349157156677227775797283798382655920640⟩ := by
  rw [box_card_coeff_0_4, box_j420_0_5] <;> decide

theorem box_cprim_0_0 : cPrim Interval.ops (fineBox 0) (fineBox 0) = ⟨250871669583598522891611077274091185883877559463098875465585456, 250871669583598522891611077274091185883877559463099061579538663⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 0) 1)) (Interval.add (Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 0) 2)) (Interval.add (Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 0) 3)) (Interval.add (Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 0) 4)) (Interval.add (Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 0) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_0_0_0, box_cprim_term_0_0_1, box_cprim_term_0_0_2, box_cprim_term_0_0_3, box_cprim_term_0_0_4] <;> decide

theorem box_cprim_term_0_1_0 : Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 0) 1) = ⟨131052721878332274115361144034526173233225613688401088864595351, 131052721878332274115361144034526173233225613688401091181923311⟩ := by
  rw [box_card_coeff_1_0, box_j420_0_1] <;> decide

theorem box_cprim_term_0_1_1 : Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 0) 2) = ⟨-120404517666380609565060617297482505966937135164342832632544710, -120404517666380609565060617297482505966937135164342812888086680⟩ := by
  rw [box_card_coeff_1_1, box_j420_0_2] <;> decide

theorem box_cprim_term_0_1_2 : Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 0) 3) = ⟨27797414717154638144268347096639921191777163501390315163628317, 27797414717154638144268347096639921191777163501390368700342223⟩ := by
  rw [box_card_coeff_1_2, box_j420_0_3] <;> decide

theorem box_cprim_term_0_1_3 : Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 0) 4) = ⟨-2511733220923355760446383901220915339880651918425114812750673, -2511733220923355760446383901220915339880651918425057830246336⟩ := by
  rw [box_card_coeff_1_3, box_j420_0_4] <;> decide

theorem box_cprim_term_0_1_4 : Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 0) 5) = ⟨79519413079251114936349157156677227775797283798361404216320, 79519413079251114936349157156677227775797283798382655920640⟩ := by
  rw [box_card_coeff_1_4, box_j420_0_5] <;> decide

theorem box_cprim_0_1 : cPrim Interval.ops (fineBox 1) (fineBox 0) = ⟨36013405121262198049058839089619350345960787390821817987144605, 36013405121262198049058839089619350345960787390821971819853158⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 0) 1)) (Interval.add (Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 0) 2)) (Interval.add (Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 0) 3)) (Interval.add (Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 0) 4)) (Interval.add (Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 0) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_0_1_0, box_cprim_term_0_1_1, box_cprim_term_0_1_2, box_cprim_term_0_1_3, box_cprim_term_0_1_4] <;> decide

theorem box_cprim_term_0_2_0 : Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 0) 1) = ⟨69608811344623115597625377838713648332231148977983974726152031, 69608811344623115597625377838713648332231148977983977101723715⟩ := by
  rw [box_card_coeff_2_0, box_j420_0_1] <;> decide

theorem box_cprim_term_0_2_1 : Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 0) 2) = ⟨-70907476648622406277159922748281657153413784419064875736343442, -70907476648622406277159922748281657153413784419064864013325132⟩ := by
  rw [box_card_coeff_2_1, box_j420_0_2] <;> decide

theorem box_cprim_term_0_2_2 : Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 0) 3) = ⟨21067191442712819302258143390566641120974330575225442615845066, 21067191442712819302258143390566641120974330575225483195557079⟩ := by
  rw [box_card_coeff_2_2, box_j420_0_3] <;> decide

theorem box_cprim_term_0_2_3 : Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 0) 4) = ⟨-2248214998541159252484331187557790610954610140493132921167643, -2248214998541159252484331187557790610954610140493081916852453⟩ := by
  rw [box_card_coeff_2_3, box_j420_0_4] <;> decide

theorem box_cprim_term_0_2_4 : Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 0) 5) = ⟨79519413079251114936349157156677227775797283798361404216320, 79519413079251114936349157156677227775797283798382655920640⟩ := by
  rw [box_card_coeff_2_4, box_j420_0_5] <;> decide

theorem box_cprim_0_2 : cPrim Interval.ops (fineBox 2) (fineBox 0) = ⟨17599830553251620485175616450597518916612882277449770088702332, 17599830553251620485175616450597518916612882277449897023023849⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 0) 1)) (Interval.add (Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 0) 2)) (Interval.add (Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 0) 3)) (Interval.add (Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 0) 4)) (Interval.add (Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 0) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_0_2_0, box_cprim_term_0_2_1, box_cprim_term_0_2_2, box_cprim_term_0_2_3, box_cprim_term_0_2_4] <;> decide

theorem box_cprim_term_0_3_0 : Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 0) 1) = ⟨47390045628962127980768673716374594486468176583493010433088967, 47390045628962127980768673716374594486468176583493012127906458⟩ := by
  rw [box_card_coeff_3_0, box_j420_0_1] <;> decide

theorem box_cprim_term_0_3_1 : Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 0) 2) = ⟨-49986279928971110298418608580100986335248097717879071144471180, -49986279928971110298418608580100986335248097717879062899681390⟩ := by
  rw [box_card_coeff_3_1, box_j420_0_2] <;> decide

theorem box_cprim_term_0_3_2 : Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 0) 3) = ⟨16156278982827095491677943933521759019073999524166606264187192, 16156278982827095491677943933521759019073999524166637382270256⟩ := by
  rw [box_card_coeff_3_2, box_j420_0_3] <;> decide

theorem box_cprim_term_0_3_3 : Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 0) 4) = ⟨-1984696776158962744522278473894665882028568362561151029472202, -1984696776158962744522278473894665882028568362561106003570981⟩ := by
  rw [box_card_coeff_3_3, box_j420_0_4] <;> decide

theorem box_cprim_term_0_3_4 : Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 0) 5) = ⟨79519413079251114936349157156677227775797283798361404216320, 79519413079251114936349157156677227775797283798382655920640⟩ := by
  rw [box_card_coeff_3_4, box_j420_0_5] <;> decide

theorem box_cprim_0_3 : cPrim Interval.ops (fineBox 3) (fineBox 0) = ⟨11654867319738401544442079753057378516041307311017755927549097, 11654867319738401544442079753057378516041307311017863262844983⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 0) 1)) (Interval.add (Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 0) 2)) (Interval.add (Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 0) 3)) (Interval.add (Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 0) 4)) (Interval.add (Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 0) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_0_3_0, box_cprim_term_0_3_1, box_cprim_term_0_3_2, box_cprim_term_0_3_3, box_cprim_term_0_3_4] <;> decide

theorem box_cprim_term_0_4_0 : Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 0) 1) = ⟨38032948584137814074612679246561072544712852771572541695772222, 38032948584137814074612679246561072544712852771572543603070381⟩ := by
  rw [box_card_coeff_4_0, box_j420_0_1] <;> decide

theorem box_cprim_term_0_4_1 : Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 0) 2) = ⟨-40695218456138361194848419805228905836067684144845300707770482, -40695218456138361194848419805228905836067684144845293974118878⟩ := by
  rw [box_card_coeff_4_1, box_j420_0_2] <;> decide

theorem box_cprim_term_0_4_2 : Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 0) 3) = ⟨13612641111167200658034035718976571802464283729559963314741072, 13612641111167200658034035718976571802464283729559989534257557⟩ := by
  rw [box_card_coeff_4_2, box_j420_0_3] <;> decide

theorem box_cprim_term_0_4_3 : Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 0) 4) = ⟨-1781584544600970777286867379256355631546914345927905396463805, -1781584544600970777286867379256355631546914345927864978464683⟩ := by
  rw [box_card_coeff_4_3, box_j420_0_4] <;> decide

theorem box_cprim_term_0_4_4 : Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 0) 5) = ⟨79519413079251114936349157156677227775797283798361404216320, 79519413079251114936349157156677227775797283798382655920640⟩ := by
  rw [box_card_coeff_4_4, box_j420_0_5] <;> decide

theorem box_cprim_0_4 : cPrim Interval.ops (fineBox 4) (fineBox 0) = ⟨9248306107644933875447776938209060107338335294157660310495327, 9248306107644933875447776938209060107338335294157756840665017⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 0) 1)) (Interval.add (Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 0) 2)) (Interval.add (Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 0) 3)) (Interval.add (Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 0) 4)) (Interval.add (Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 0) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_0_4_0, box_cprim_term_0_4_1, box_cprim_term_0_4_2, box_cprim_term_0_4_3, box_cprim_term_0_4_4] <;> decide

theorem box_cprim_term_1_0_0 : Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 1) 1) = ⟨4013015848031202415005104020321144005299535908000390195573706168, 4013015848031202415005104020321144005299535908000390205432368299⟩ := by
  rw [box_card_coeff_0_0, box_j420_1_1] <;> decide

theorem box_cprim_term_1_0_1 : Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 1) 2) = ⟨-5840202965761386227782555332222113530396996769811570346004231792, -5840202965761386227782555332222113530396996769811570313009998039⟩ := by
  rw [box_card_coeff_0_1, box_j420_1_2] <;> decide

theorem box_cprim_term_1_0_2 : Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 1) 3) = ⟨3278898816009514135724728173372162035757837752981984118591240499, 3278898816009514135724728173372162035757837752981984250814973666⟩ := by
  rw [box_card_coeff_0_2, box_j420_1_3] <;> decide

theorem box_cprim_term_1_0_3 : Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 1) 4) = ⟨-813679099568407328351183678878918750209659136303727919059582624, -813679099568407328351183678878918750209659136303727795845303416⟩ := by
  rw [box_card_coeff_0_3, box_j420_1_4] <;> decide

theorem box_cprim_term_1_0_4 : Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 1) 5) = ⟨74562905837622325365743942821666364768143860504105509233966080, 74562905837622325365743942821666364768143860504105551737374720⟩ := by
  rw [box_card_coeff_0_4, box_j420_1_5] <;> decide

theorem box_cprim_1_0 : cPrim Interval.ops (fineBox 0) (fineBox 1) = ⟨712595504548545319961837125413940125218861615371181558335098331, 712595504548545319961837125413940125218861615371181899129415230⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 1) 1)) (Interval.add (Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 1) 2)) (Interval.add (Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 1) 3)) (Interval.add (Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 1) 4)) (Interval.add (Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 1) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_1_0_0, box_cprim_term_1_0_1, box_cprim_term_1_0_2, box_cprim_term_1_0_3, box_cprim_term_1_0_4] <;> decide

theorem box_cprim_term_1_1_0 : Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 1) 1) = ⟨1282712317087685789661474711925561449034150133987543082132428244, 1282712317087685789661474711925561449034150133987543088831878116⟩ := by
  rw [box_card_coeff_1_0, box_j420_1_1] <;> decide

theorem box_cprim_term_1_1_1 : Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 1) 2) = ⟨-3686953087615543554499655879478500628560010007434174423829494821, -3686953087615543554499655879478500628560010007434174402280392064⟩ := by
  rw [box_card_coeff_1_1, box_j420_1_2] <;> decide

theorem box_cprim_term_1_1_2 : Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 1) 3) = ⟨2662998033598703348008652830096715755893024534329247729970529880, 2662998033598703348008652830096715755893024534329247837432130452⟩ := by
  rw [box_card_coeff_1_2, box_j420_1_3] <;> decide

theorem box_cprim_term_1_1_3 : Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 1) 4) = ⟨-752803377330007748000327574487163280434451808870290301269148276, -752803377330007748000327574487163280434451808870290187270673269⟩ := by
  rw [box_card_coeff_1_3, box_j420_1_4] <;> decide

theorem box_cprim_term_1_1_4 : Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 1) 5) = ⟨74562905837622325365743942821666364768143860504105509233966080, 74562905837622325365743942821666364768143860504105551737374720⟩ := by
  rw [box_card_coeff_1_4, box_j420_1_5] <;> decide

theorem box_cprim_1_1 : cPrim Interval.ops (fineBox 1) (fineBox 1) = ⟨-419483208421539839464111969121720339299143287483568403761718893, -419483208421539839464111969121720339299143287483568111549682045⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 1) 1)) (Interval.add (Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 1) 2)) (Interval.add (Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 1) 3)) (Interval.add (Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 1) 4)) (Interval.add (Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 1) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_1_1_0, box_cprim_term_1_1_1, box_cprim_term_1_1_2, box_cprim_term_1_1_3, box_cprim_term_1_1_4] <;> decide

theorem box_cprim_term_1_2_0 : Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 1) 1) = ⟨681314194851100112141095853114331239187416514513880463808269883, 681314194851100112141095853114331239187416514513880478570934401⟩ := by
  rw [box_card_coeff_2_0, box_j420_1_1] <;> decide

theorem box_cprim_term_1_2_1 : Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 1) 2) = ⟨-2171285139724144405553357895882236490925212815961951442775196961, -2171285139724144405553357895882236490925212815961951427166457539⟩ := by
  rw [box_card_coeff_2_1, box_j420_1_2] <;> decide

theorem box_cprim_term_1_2_2 : Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 1) 3) = ⟨2018241262946279298485074886995175119604210005433581887293614010, 2018241262946279298485074886995175119604210005433581969229374649⟩ := by
  rw [box_card_coeff_2_2, box_j420_1_3] <;> decide

theorem box_cprim_term_1_2_3 : Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 1) 4) = ⟨-673823091468123630751376244698530334524979553180173551347637779, -673823091468123630751376244698530334524979553180173449272074733⟩ := by
  rw [box_card_coeff_2_3, box_j420_1_4] <;> decide

theorem box_cprim_term_1_2_4 : Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 1) 5) = ⟨74562905837622325365743942821666364768143860504105509233966080, 74562905837622325365743942821666364768143860504105551737374720⟩ := by
  rw [box_card_coeff_2_4, box_j420_1_5] <;> decide

theorem box_cprim_1_2 : cPrim Interval.ops (fineBox 2) (fineBox 1) = ⟨-70989867557266300312819457649594101890421988690557133786984767, -70989867557266300312819457649594101890421988690556876900848502⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 1) 1)) (Interval.add (Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 1) 2)) (Interval.add (Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 1) 3)) (Interval.add (Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 1) 4)) (Interval.add (Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 1) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_1_2_0, box_cprim_term_1_2_1, box_cprim_term_1_2_2, box_cprim_term_1_2_3, box_cprim_term_1_2_4] <;> decide

theorem box_cprim_term_1_3_0 : Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 1) 1) = ⟨463842294645751838860641163637764090440142542725543352547484981, 463842294645751838860641163637764090440142542725543363356690358⟩ := by
  rw [box_card_coeff_3_0, box_j420_1_1] <;> decide

theorem box_cprim_term_1_3_1 : Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 1) 2) = ⟨-1530649120934059425976543366006303845976593602430852175932392132, -1530649120934059425976543366006303845976593602430852165521858098⟩ := by
  rw [box_card_coeff_3_1, box_j420_1_2] <;> decide

theorem box_cprim_term_1_3_2 : Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 1) 3) = ⟨1547774841629034553881502172090718027879542261566780074753995135, 1547774841629034553881502172090718027879542261566780137378334024⟩ := by
  rw [box_card_coeff_3_2, box_j420_1_3] <;> decide

theorem box_cprim_term_1_3_3 : Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 1) 4) = ⟨-594842805606239513502424914909897388615507297490056801392436127, -594842805606239513502424914909897388615507297490056711307167351⟩ := by
  rw [box_card_coeff_3_3, box_j420_1_4] <;> decide

theorem box_cprim_term_1_3_4 : Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 1) 5) = ⟨74562905837622325365743942821666364768143860504105509233966080, 74562905837622325365743942821666364768143860504105551737374720⟩ := by
  rw [box_card_coeff_3_4, box_j420_1_5] <;> decide

theorem box_cprim_1_3 : cPrim Interval.ops (fineBox 3) (fineBox 1) = ⟨-39311884427890221371081002366052751504272235124480040789382063, -39311884427890221371081002366052751504272235124479824356626347⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 1) 1)) (Interval.add (Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 1) 2)) (Interval.add (Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 1) 3)) (Interval.add (Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 1) 4)) (Interval.add (Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 1) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_1_3_0, box_cprim_term_1_3_1, box_cprim_term_1_3_2, box_cprim_term_1_3_3, box_cprim_term_1_3_4] <;> decide

theorem box_cprim_term_1_4_0 : Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 1) 1) = ⟨372257293895260965742642782144511607912920045911447588501390017, 372257293895260965742642782144511607912920045911447602531410990⟩ := by
  rw [box_card_coeff_4_0, box_j420_1_1] <;> decide

theorem box_cprim_term_1_4_1 : Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 1) 2) = ⟨-1246143950792495756543606832292422110309272244107794555499721554, -1246143950792495756543606832292422110309272244107794546370777718⟩ := by
  rw [box_card_coeff_4_1, box_j420_1_2] <;> decide

theorem box_cprim_term_1_4_2 : Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 1) 3) = ⟨1304093811600107762927228832062238630173653331939737729276487258, 1304093811600107762927228832062238630173653331939737782103692991⟩ := by
  rw [box_card_coeff_4_2, box_j420_1_3] <;> decide

theorem box_cprim_term_1_4_3 : Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 1) 4) = ⟨-533967083367839933151568810518141918840299970056619183602001780, -533967083367839933151568810518141918840299970056619102732537204⟩ := by
  rw [box_card_coeff_4_3, box_j420_1_4] <;> decide

theorem box_cprim_term_1_4_4 : Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 1) 5) = ⟨74562905837622325365743942821666364768143860504105509233966080, 74562905837622325365743942821666364768143860504105551737374720⟩ := by
  rw [box_card_coeff_4_4, box_j420_1_5] <;> decide

theorem box_cprim_1_4 : cPrim Interval.ops (fineBox 4) (fineBox 1) = ⟨-29197022827344635659560085782147426294854975809122912089879979, -29197022827344635659560085782147426294854975809122712730836221⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 1) 1)) (Interval.add (Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 1) 2)) (Interval.add (Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 1) 3)) (Interval.add (Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 1) 4)) (Interval.add (Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 1) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_1_4_0, box_cprim_term_1_4_1, box_cprim_term_1_4_2, box_cprim_term_1_4_3, box_cprim_term_1_4_4] <;> decide

theorem box_cprim_term_2_0_0 : Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 2) 1) = ⟨14224418790776661194679667312879150668949694328422456587038911978, 14224418790776661194679667312879150668949694328422456618885156638⟩ := by
  rw [box_card_coeff_0_0, box_j420_2_1] <;> decide

theorem box_cprim_term_2_0_1 : Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 2) 2) = ⟨-38973860245603553631393169725248658703564354536628813216558797743, -38973860245603553631393169725248658703564354536628813110908387493⟩ := by
  rw [box_card_coeff_0_1, box_j420_2_2] <;> decide

theorem box_cprim_term_2_0_2 : Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 2) 3) = ⟨41196026192668346988776278961423061641576716736633703894969342481, 41196026192668346988776278961423061641576716736633704097691250752⟩ := by
  rw [box_card_coeff_0_2, box_j420_2_3] <;> decide

theorem box_cprim_term_2_0_3 : Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 2) 4) = ⟨-19246966883083209890056988259140914358702638398698658045720369748, -19246966883083209890056988259140914358702638398698657860152548758⟩ := by
  rw [box_card_coeff_0_3, box_j420_2_4] <;> decide

theorem box_cprim_term_2_0_4 : Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 2) 5) = ⟨3320578799999999999999999999999999999999999999999999978748295680, 3320578800000000000000000000000000000000000000000000042503408640⟩ := by
  rw [box_card_coeff_0_4, box_j420_2_5] <;> decide

theorem box_cprim_2_0 : cPrim Interval.ops (fineBox 0) (fineBox 2) = ⟨520196654758244662005788289912639248259418129728689198477382648, 520196654758244662005788289912639248259418129728689788018879779⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 2) 1)) (Interval.add (Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 2) 2)) (Interval.add (Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 2) 3)) (Interval.add (Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 2) 4)) (Interval.add (Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 2) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_2_0_0, box_cprim_term_2_0_1, box_cprim_term_2_0_2, box_cprim_term_2_0_3, box_cprim_term_2_0_4] <;> decide

theorem box_cprim_term_2_1_0 : Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 2) 1) = ⟨4546664622641400988619179072530637429364135864766781354228522943, 4546664622641400988619179072530637429364135864766781376984805014⟩ := by
  rw [box_card_coeff_1_0, box_j420_2_1] <;> decide

theorem box_cprim_term_2_1_1 : Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 2) 2) = ⟨-24604417896303582281191244479903659921299167850894718309842481335, -24604417896303582281191244479903659921299167850894718238342241952⟩ := by
  rw [box_card_coeff_1_1, box_j420_2_2] <;> decide

theorem box_cprim_term_2_1_2 : Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 2) 3) = ⟨33457859756913634275407052230315955737659373304438340345798125103, 33457859756913634275407052230315955737659373304438340511376834483⟩ := by
  rw [box_card_coeff_1_2, box_j420_2_3] <;> decide

theorem box_cprim_term_2_1_3 : Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 2) 4) = ⟨-17806997476805318447058566725322823609093652278920554023144144684, -17806997476805318447058566725322823609093652278920553851400029994⟩ := by
  rw [box_card_coeff_1_3, box_j420_2_4] <;> decide

theorem box_cprim_term_2_1_4 : Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 2) 5) = ⟨3320578799999999999999999999999999999999999999999999978748295680, 3320578800000000000000000000000000000000000000000000042503408640⟩ := by
  rw [box_card_coeff_1_4, box_j420_2_5] <;> decide

theorem box_cprim_2_1 : cPrim Interval.ops (fineBox 1) (fineBox 2) = ⟨-1086312193553865464223579902379890363369310960610150654211682293, -1086312193553865464223579902379890363369310960610150158877223809⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 2) 1)) (Interval.add (Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 2) 2)) (Interval.add (Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 2) 3)) (Interval.add (Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 2) 4)) (Interval.add (Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 2) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_2_1_0, box_cprim_term_2_1_1, box_cprim_term_2_1_2, box_cprim_term_2_1_3, box_cprim_term_2_1_4] <;> decide

theorem box_cprim_term_2_2_0 : Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 2) 1) = ⟨2414966399999999999999999999999999999999999999999999974582249897, 2414966400000000000000000000000000000000000000000000026383511386⟩ := by
  rw [box_card_coeff_2_0, box_j420_2_1] <;> decide

theorem box_cprim_term_2_2_1 : Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 2) 2) = ⟨-14489798400000000000000000000000000000000000000000000036586893421, -14489798399999999999999999999999999999999999999999999975005095450⟩ := by
  rw [box_card_coeff_2_1, box_j420_2_2] <;> decide

theorem box_cprim_term_2_2_2 : Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 2) 3) = ⟨25357147199999999999999999999999999999999999999999999954447581935, 25357147200000000000000000000000000000000000000000000086123739241⟩ := by
  rw [box_card_coeff_2_2, box_j420_2_3] <;> decide

theorem box_cprim_term_2_2_3 : Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 2) 4) = ⟨-15938778240000000000000000000000000000000000000000000102805119649, -15938778239999999999999999999999999999999999999999999948198970720⟩ := by
  rw [box_card_coeff_2_3, box_j420_2_4] <;> decide

theorem box_cprim_term_2_2_4 : Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 2) 5) = ⟨3320578799999999999999999999999999999999999999999999978748295680, 3320578800000000000000000000000000000000000000000000042503408640⟩ := by
  rw [box_card_coeff_2_4, box_j420_2_5] <;> decide

theorem box_cprim_2_2 : cPrim Interval.ops (fineBox 2) (fineBox 2) = ⟨664115759999999999999999999999999999999999999999999768386114442, 664115760000000000000000000000000000000000000000000231806593097⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 2) 1)) (Interval.add (Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 2) 2)) (Interval.add (Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 2) 3)) (Interval.add (Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 2) 4)) (Interval.add (Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 2) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_2_2_0, box_cprim_term_2_2_1, box_cprim_term_2_2_2, box_cprim_term_2_2_3, box_cprim_term_2_2_4] <;> decide

theorem box_cprim_term_2_3_0 : Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 2) 1) = ⟨1644121852933359407130528968890831384868573169178271592248348296, 1644121852933359407130528968890831384868573169178271630204205733⟩ := by
  rw [box_card_coeff_3_0, box_j420_2_1] <;> decide

theorem box_cprim_term_2_3_1 : Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 2) 2) = ⟨-10214594471129431579808366241991631831011110861032019060325234824, -10214594471129431579808366241991631831011110861032019020869467663⟩ := by
  rw [box_card_coeff_3_1, box_j420_2_2] <;> decide

theorem box_cprim_term_2_3_2 : Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 2) 3) = ⟨19446215480873745922467801790394778669456981212534186052360070625, 19446215480873745922467801790394778669456981212534186150682887479⟩ := by
  rw [box_card_coeff_3_2, box_j420_2_3] <;> decide

theorem box_cprim_term_2_3_3 : Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 2) 4) = ⟨-14070559003194681552941433274677176390906347721079446181669155701, -14070559003194681552941433274677176390906347721079446045794850357⟩ := by
  rw [box_card_coeff_3_3, box_j420_2_4] <;> decide

theorem box_cprim_term_2_3_4 : Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 2) 5) = ⟨3320578799999999999999999999999999999999999999999999978748295680, 3320578800000000000000000000000000000000000000000000042503408640⟩ := by
  rw [box_card_coeff_3_4, box_j420_2_5] <;> decide

theorem box_cprim_2_3 : cPrim Interval.ops (fineBox 3) (fineBox 2) = ⟨125762659482992196848531242616801832408095799600992381362324076, 125762659482992196848531242616801832408095799600992756726183832⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 2) 1)) (Interval.add (Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 2) 2)) (Interval.add (Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 2) 3)) (Interval.add (Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 2) 4)) (Interval.add (Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 2) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_2_3_0, box_cprim_term_2_3_1, box_cprim_term_2_3_2, box_cprim_term_2_3_3, box_cprim_term_2_3_4] <;> decide

theorem box_cprim_term_2_4_0 : Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 2) 1) = ⟨1319492333648578409570624645699380516817596637632490395389032464, 1319492333648578409570624645699380516817596637632490444832012315⟩ := by
  rw [box_card_coeff_4_0, box_j420_2_1] <;> decide

theorem box_cprim_term_2_4_1 : Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 2) 2) = ⟨-8315984986963432507607219552856049544125366751444449568589544690, -8315984986963432507607219552856049544125366751444449532106865990⟩ := by
  rw [box_card_coeff_4_1, box_j420_2_2] <;> decide

theorem box_cprim_term_2_4_2 : Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 2) 3) = ⟨16384611369544272813348867017866203951306928746393769518607764398, 16384611369544272813348867017866203951306928746393769602234881518⟩ := by
  rw [box_card_coeff_4_2, box_j420_2_3] <;> decide

theorem box_cprim_term_2_4_3 : Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 2) 4) = ⟨-12630589596916790109943011740859085641297361601301342159092930637, -12630589596916790109943011740859085641297361601301342037042331593⟩ := by
  rw [box_card_coeff_4_3, box_j420_2_4] <;> decide

theorem box_cprim_term_2_4_4 : Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 2) 5) = ⟨3320578799999999999999999999999999999999999999999999978748295680, 3320578800000000000000000000000000000000000000000000042503408640⟩ := by
  rw [box_card_coeff_4_4, box_j420_2_5] <;> decide

theorem box_cprim_2_4 : cPrim Interval.ops (fineBox 4) (fineBox 2) = ⟨78107919312628605369260369850449282701797031280468165062617215, 78107919312628605369260369850449282701797031280468520421104890⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 2) 1)) (Interval.add (Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 2) 2)) (Interval.add (Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 2) 3)) (Interval.add (Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 2) 4)) (Interval.add (Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 2) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_2_4_0, box_cprim_term_2_4_1, box_cprim_term_2_4_2, box_cprim_term_2_4_3, box_cprim_term_2_4_4] <;> decide

theorem box_cprim_term_3_0_0 : Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 3) 1) = ⟨30689422199542375381451246559629935221521288202705479859820705856, 30689422199542375381451246559629935221521288202705479908771508937⟩ := by
  rw [box_card_coeff_0_0, box_j420_3_1] <;> decide

theorem box_cprim_term_3_0_1 : Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 3) 2) = ⟨-123510732133950732892127462350340653988708470927569666861115990442, -123510732133950732892127462350340653988708470927569666729191368801⟩ := by
  rw [box_card_coeff_0_1, box_j420_3_2] <;> decide

theorem box_cprim_term_3_0_2 : Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 3) 3) = ⟨191762502694272311500484788678367691011483343374405020052609990029, 191762502694272311500484788678367691011483343374405020273536785048⟩ := by
  rw [box_card_coeff_0_2, box_j420_3_3] <;> decide

theorem box_cprim_term_3_0_3 : Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 3) 4) = ⟨-131597534675038772728935486764596978044188306274848311948045321218, -131597534675038772728935486764596978044188306274848311757825518447⟩ := by
  rw [box_card_coeff_0_3, box_j420_3_4] <;> decide

theorem box_cprim_term_3_0_4 : Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 3) 5) = ⟨33348502433478677592703028840212702949681832375653253169364336640, 33348502433478677592703028840212702949681832375653253254371153920⟩ := by
  rw [box_card_coeff_0_4, box_j420_3_5] <;> decide

theorem box_cprim_3_0 : cPrim Interval.ops (fineBox 0) (fineBox 3) = ⟨692160518303858853576114963272697149789686750345774272633720865, 692160518303858853576114963272697149789686750345774949662560657⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 3) 1)) (Interval.add (Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 3) 2)) (Interval.add (Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 3) 3)) (Interval.add (Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 3) 4)) (Interval.add (Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 3) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_3_0_0, box_cprim_term_3_0_1, box_cprim_term_3_0_2, box_cprim_term_3_0_3, box_cprim_term_3_0_4] <;> decide

theorem box_cprim_term_3_1_0 : Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 3) 1) = ⟨9809505207653289744138191002048111166490693593054668522902641943, 9809505207653289744138191002048111166490693593054668565684293614⟩ := by
  rw [box_card_coeff_1_0, box_j420_3_1] <;> decide

theorem box_cprim_term_3_1_1 : Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 3) 2) = ⟨-77973022147451754190442721017018336138112425077359546087975682330, -77973022147451754190442721017018336138112425077359545989471360896⟩ := by
  rw [box_card_coeff_1_1, box_j420_3_2] <;> decide

theorem box_cprim_term_3_1_2 : Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 3) 3) = ⟨155742276980141940774199887299712325733162728057368886532931267432, 155742276980141940774199887299712325733162728057368886716714863559⟩ := by
  rw [box_card_coeff_1_2, box_j420_3_3] <;> decide

theorem box_cprim_term_3_1_3 : Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 3) 4) = ⟨-121752013298878229113993188238633346909877203687485153028908431916, -121752013298878229113993188238633346909877203687485152852512335446⟩ := by
  rw [box_card_coeff_1_3, box_j420_3_4] <;> decide

theorem box_cprim_term_3_1_4 : Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 3) 5) = ⟨33348502433478677592703028840212702949681832375653253169364336640, 33348502433478677592703028840212702949681832375653253254371153920⟩ := by
  rw [box_card_coeff_1_4, box_j420_3_5] <;> decide

theorem box_cprim_3_1 : cPrim Interval.ops (fineBox 1) (fineBox 3) = ⟨-824750825056075193394802113678543198654374738767890891685868231, -824750825056075193394802113678543198654374738767890305213385249⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 3) 1)) (Interval.add (Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 3) 2)) (Interval.add (Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 3) 3)) (Interval.add (Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 3) 4)) (Interval.add (Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 3) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_3_1_0, box_cprim_term_3_1_1, box_cprim_term_3_1_2, box_cprim_term_3_1_3, box_cprim_term_3_1_4] <;> decide

theorem box_cprim_term_3_2_0 : Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 3) 1) = ⟨5210330526500356953495197005412085443050815978563708074636209743, 5210330526500356953495197005412085443050815978563708183043863577⟩ := by
  rw [box_card_coeff_2_0, box_j420_3_1] <;> decide

theorem box_cprim_term_3_2_1 : Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 3) 2) = ⟨-45919126244602082775899913557593263789362972059434643425431061813, -45919126244602082775899913557593263789362972059434643305704671623⟩ := by
  rw [box_card_coeff_2_1, box_j420_3_2] <;> decide

theorem box_cprim_term_3_2_2 : Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 3) 3) = ⟨118034443067823060554038716122466689646405747219649663716783326226, 118034443067823060554038716122466689646405747219649663884868839112⟩ := by
  rw [box_card_coeff_2_2, box_j420_3_3] <;> decide

theorem box_cprim_term_3_2_3 : Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 3) 4) = ⟨-108978413838271754670332738173837471160345339782268332202291058292, -108978413838271754670332738173837471160345339782268332038380945804⟩ := by
  rw [box_card_coeff_2_3, box_j420_3_4] <;> decide

theorem box_cprim_term_3_2_4 : Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 3) 5) = ⟨33348502433478677592703028840212702949681832375653253169364336640, 33348502433478677592703028840212702949681832375653253254371153920⟩ := by
  rw [box_card_coeff_2_4, box_j420_3_5] <;> decide

theorem box_cprim_3_2 : cPrim Interval.ops (fineBox 2) (fineBox 3) = ⟨1695735944928257654004290236660743089430083732163649333061752504, 1695735944928257654004290236660743089430083732163649978198239182⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 3) 1)) (Interval.add (Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 3) 2)) (Interval.add (Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 3) 3)) (Interval.add (Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 3) 4)) (Interval.add (Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 3) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_3_2_0, box_cprim_term_3_2_1, box_cprim_term_3_2_2, box_cprim_term_3_2_3, box_cprim_term_3_2_4] <;> decide

theorem box_cprim_term_3_3_0 : Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 3) 1) = ⟨3547220482912314210338525288074438550965849866012456874580119305, 3547220482912314210338525288074438550965849866012456954186800195⟩ := by
  rw [box_card_coeff_3_0, box_j420_3_1] <;> decide

theorem box_cprim_term_3_3_1 : Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 3) 2) = ⟨-32370723188060836883075629844030943919694873279749749619582984173, -32370723188060836883075629844030943919694873279749749547719766179⟩ := by
  rw [box_card_coeff_3_1, box_j420_3_2] <;> decide

theorem box_cprim_term_3_3_2 : Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 3) 3) = ⟨90519773220459579277443061510959951533636275188774296172234460355, 90519773220459579277443061510959951533636275188774296288762163958⟩ := by
  rw [box_card_coeff_3_2, box_j420_3_3] <;> decide

theorem box_cprim_term_3_3_3 : Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 3) 4) = ⟨-96204814377665280226672288109041595410813475877051511370224763977, -96204814377665280226672288109041595410813475877051511229698476853⟩ := by
  rw [box_card_coeff_3_3, box_j420_3_4] <;> decide

theorem box_cprim_term_3_3_4 : Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 3) 5) = ⟨33348502433478677592703028840212702949681832375653253169364336640, 33348502433478677592703028840212702949681832375653253254371153920⟩ := by
  rw [box_card_coeff_3_4, box_j420_3_5] <;> decide

theorem box_cprim_3_3 : cPrim Interval.ops (fineBox 3) (fineBox 3) = ⟨-1160041428875546029263302313825446296224391726361254773628831850, -1160041428875546029263302313825446296224391726361254280098124959⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 3) 1)) (Interval.add (Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 3) 2)) (Interval.add (Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 3) 3)) (Interval.add (Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 3) 4)) (Interval.add (Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 3) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_3_3_0, box_cprim_term_3_3_1, box_cprim_term_3_3_2, box_cprim_term_3_3_3, box_cprim_term_3_3_4] <;> decide

theorem box_cprim_term_3_4_0 : Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 3) 1) = ⟨2846826848395233245528810198956284048479512145300767754586368343, 2846826848395233245528810198956284048479512145300767859427625512⟩ := by
  rw [box_card_coeff_4_0, box_j420_3_1] <;> decide

theorem box_cprim_term_3_4_1 : Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 3) 2) = ⟨-26353904583281811764453696948305227426541072385450683343945951636, -26353904583281811764453696948305227426541072385450683271620945064⟩ := by
  rw [box_card_coeff_4_1, box_j420_3_2] <;> decide

theorem box_cprim_term_3_4_2 : Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 3) 3) = ⟨76268377614926646576183811330279179466771266265068189198609431482, 76268377614926646576183811330279179466771266265068189300441435350⟩ := by
  rw [box_card_coeff_4_2, box_j420_3_3] <;> decide

theorem box_cprim_term_3_4_3 : Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 3) 4) = ⟨-86359293001504736611729989583077964276502373289688352451087874675, -86359293001504736611729989583077964276502373289688352324385293852⟩ := by
  rw [box_card_coeff_4_3, box_j420_3_4] <;> decide

theorem box_cprim_term_3_4_4 : Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 3) 5) = ⟨33348502433478677592703028840212702949681832375653253169364336640, 33348502433478677592703028840212702949681832375653253254371153920⟩ := by
  rw [box_card_coeff_4_4, box_j420_3_5] <;> decide

theorem box_cprim_3_4 : cPrim Interval.ops (fineBox 4) (fineBox 3) = ⟨-249490687985990961768036161935025238110834889116825672473689846, -249490687985990961768036161935025238110834889116825181766024134⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 3) 1)) (Interval.add (Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 3) 2)) (Interval.add (Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 3) 3)) (Interval.add (Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 3) 4)) (Interval.add (Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 3) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_3_4_0, box_cprim_term_3_4_1, box_cprim_term_3_4_2, box_cprim_term_3_4_3, box_cprim_term_3_4_4] <;> decide

theorem box_cprim_term_4_0_0 : Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 4) 1) = ⟨47647813149116820602926555155067563670524451011448215503987083784, 47647813149116820602926555155067563670524451011448215570554997626⟩ := by
  rw [box_card_coeff_0_0, box_j420_4_1] <;> decide

theorem box_cprim_term_4_0_1 : Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 4) 2) = ⟨-238938475113158048022385887197170131110074913636064756531610045989, -238938475113158048022385887197170131110074913636064756332631186625⟩ := by
  rw [box_card_coeff_0_1, box_j420_4_2] <;> decide

theorem box_cprim_term_4_0_2 : Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 4) 3) = ⟨462244988337117857471260576492477979667155265397334772954942596971, 462244988337117857471260576492477979667155265397334773406314164766⟩ := by
  rw [box_card_coeff_0_2, box_j420_4_3] <;> decide

theorem box_cprim_term_4_0_3 : Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 4) 4) = ⟨-395260491270970930401727099979077499345875742100678862567502909984, -395260491270970930401727099979077499345875742100678862120004716411⟩ := by
  rw [box_card_coeff_0_3, box_j420_4_4] <;> decide

theorem box_cprim_term_4_0_4 : Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 4) 5) = ⟨124807050341270620830816290867808474008322247966558842774895296000, 124807050341270620830816290867808474008322247966558842944908930560⟩ := by
  rw [box_card_coeff_0_4, box_j420_4_5] <;> decide

theorem box_cprim_4_0 : cPrim Interval.ops (fineBox 0) (fineBox 4) = ⟨500885443376320480890435339106386890051308638598212134712020782, 500885443376320480890435339106386890051308638598213469142189916⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 0 0) (j420 Interval.ops (fineBox 4) 1)) (Interval.add (Interval.mul (cachedCardCoeff 0 1) (j420 Interval.ops (fineBox 4) 2)) (Interval.add (Interval.mul (cachedCardCoeff 0 2) (j420 Interval.ops (fineBox 4) 3)) (Interval.add (Interval.mul (cachedCardCoeff 0 3) (j420 Interval.ops (fineBox 4) 4)) (Interval.add (Interval.mul (cachedCardCoeff 0 4) (j420 Interval.ops (fineBox 4) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_4_0_0, box_cprim_term_4_0_1, box_cprim_term_4_0_2, box_cprim_term_4_0_3, box_cprim_term_4_0_4] <;> decide

theorem box_cprim_term_4_1_0 : Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 4) 1) = ⟨15230051194203388853142015018533691709360539327003387914835497212, 15230051194203388853142015018533691709360539327003387978242595363⟩ := by
  rw [box_card_coeff_1_0, box_j420_4_1] <;> decide

theorem box_cprim_term_4_1_1 : Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 4) 2) = ⟨-150843207630500190485846146659840283619643669279410182184504698314, -150843207630500190485846146659840283619643669279410182029445118157⟩ := by
  rw [box_card_coeff_1_1, box_j420_4_2] <;> decide

theorem box_cprim_term_4_1_2 : Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 4) 3) = ⟨375417957081304652267629688817832653665573655311761542778315207121, 375417957081304652267629688817832653665573655311761543155400377132⟩ := by
  rw [box_card_coeff_1_2, box_j420_4_3] <;> decide

theorem box_cprim_term_4_1_3 : Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 4) 4) = ⟨-365688921973949708060832418107145598254403635972435091936284310490, -365688921973949708060832418107145598254403635972435091521041431618⟩ := by
  rw [box_card_coeff_1_3, box_j420_4_4] <;> decide

theorem box_cprim_term_4_1_4 : Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 4) 5) = ⟨124807050341270620830816290867808474008322247966558842774895296000, 124807050341270620830816290867808474008322247966558842944908930560⟩ := by
  rw [box_card_coeff_1_4, box_j420_4_5] <;> decide

theorem box_cprim_4_1 : cPrim Interval.ops (fineBox 1) (fineBox 4) = ⟨-1077070987671236595090570062811062490790862646521500652743008471, -1077070987671236595090570062811062490790862646521499471934646720⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 1 0) (j420 Interval.ops (fineBox 4) 1)) (Interval.add (Interval.mul (cachedCardCoeff 1 1) (j420 Interval.ops (fineBox 4) 2)) (Interval.add (Interval.mul (cachedCardCoeff 1 2) (j420 Interval.ops (fineBox 4) 3)) (Interval.add (Interval.mul (cachedCardCoeff 1 3) (j420 Interval.ops (fineBox 4) 4)) (Interval.add (Interval.mul (cachedCardCoeff 1 4) (j420 Interval.ops (fineBox 4) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_4_1_0, box_cprim_term_4_1_1, box_cprim_term_4_1_2, box_cprim_term_4_1_3, box_cprim_term_4_1_4] <;> decide

theorem box_cprim_term_4_2_0 : Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 4) 1) = ⟨8089460067303919818766081763634869669429536357944427340173714275, 8089460067303919818766081763634869669429536357944427506884018149⟩ := by
  rw [box_card_coeff_2_0, box_j420_4_1] <;> decide

theorem box_cprim_term_4_2_1 : Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 4) 2) = ⟨-88833138739025150412269568623776218062558401340184340419661835706, -88833138739025150412269568623776218062558401340184340208952225304⟩ := by
  rw [box_card_coeff_2_1, box_j420_4_2] <;> decide

theorem box_cprim_term_4_2_2 : Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 4) 3) = ⟨284522933277787947328173950847147568592869068444341528576195413895, 284522933277787947328173950847147568592869068444341528931402176683⟩ := by
  rw [box_card_coeff_2_2, box_j420_4_3] <;> decide

theorem box_cprim_term_4_2_3 : Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 4) 4) = ⟨-327322707815261580539663401250276440714518726054411001417005803615, -327322707815261580539663401250276440714518726054411001027244900257⟩ := by
  rw [box_card_coeff_2_3, box_j420_4_4] <;> decide

theorem box_cprim_term_4_2_4 : Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 4) 5) = ⟨124807050341270620830816290867808474008322247966558842774895296000, 124807050341270620830816290867808474008322247966558842944908930560⟩ := by
  rw [box_card_coeff_2_4, box_j420_4_5] <;> decide

theorem box_cprim_4_2 : cPrim Interval.ops (fineBox 2) (fineBox 4) = ⟨1263597132075757025823353604538253493543725374249456854596784849, 1263597132075757025823353604538253493543725374249458146997999831⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 2 0) (j420 Interval.ops (fineBox 4) 1)) (Interval.add (Interval.mul (cachedCardCoeff 2 1) (j420 Interval.ops (fineBox 4) 2)) (Interval.add (Interval.mul (cachedCardCoeff 2 2) (j420 Interval.ops (fineBox 4) 3)) (Interval.add (Interval.mul (cachedCardCoeff 2 3) (j420 Interval.ops (fineBox 4) 4)) (Interval.add (Interval.mul (cachedCardCoeff 2 4) (j420 Interval.ops (fineBox 4) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_4_2_0, box_cprim_term_4_2_1, box_cprim_term_4_2_2, box_cprim_term_4_2_3, box_cprim_term_4_2_4] <;> decide

theorem box_cprim_term_4_3_0 : Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 4) 1) = ⟨5507347048425244737034051602663532639706510580806632390903067958, 5507347048425244737034051602663532639706510580806632513408673916⟩ := by
  rw [box_card_coeff_3_0, box_j420_4_1] <;> decide

theorem box_cprim_term_4_3_1 : Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 4) 2) = ⟨-62622989138118031153383052651121715832098333160767881029715111323, -62622989138118031153383052651121715832098333160767880905430663425⟩ := by
  rw [box_card_coeff_3_1, box_j420_4_2] <;> decide

theorem box_cprim_term_4_3_2 : Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 4) 3) = ⟨218198609888186786023413807877055913510029392800817968476292983340, 218198609888186786023413807877055913510029392800817968718866368302⟩ := by
  rw [box_card_coeff_3_2, box_j420_4_3] <;> decide

theorem box_cprim_term_4_3_3 : Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 4) 4) = ⟨-288956493656573453018494384393407283174633816136386910881361161350, -288956493656573453018494384393407283174633816136386910549814504286⟩ := by
  rw [box_card_coeff_3_3, box_j420_4_4] <;> decide

theorem box_cprim_term_4_3_4 : Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 4) 5) = ⟨124807050341270620830816290867808474008322247966558842774895296000, 124807050341270620830816290867808474008322247966558842944908930560⟩ := by
  rw [box_card_coeff_3_4, box_j420_4_5] <;> decide

theorem box_cprim_4_3 : cPrim Interval.ops (fineBox 3) (fineBox 4) = ⟨-3066475516808832580613286697001078848673997948971348268984925375, -3066475516808832580613286697001078848673997948971347278061194933⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 3 0) (j420 Interval.ops (fineBox 4) 1)) (Interval.add (Interval.mul (cachedCardCoeff 3 1) (j420 Interval.ops (fineBox 4) 2)) (Interval.add (Interval.mul (cachedCardCoeff 3 2) (j420 Interval.ops (fineBox 4) 3)) (Interval.add (Interval.mul (cachedCardCoeff 3 3) (j420 Interval.ops (fineBox 4) 4)) (Interval.add (Interval.mul (cachedCardCoeff 3 4) (j420 Interval.ops (fineBox 4) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_4_3_0, box_cprim_term_4_3_1, box_cprim_term_4_3_2, box_cprim_term_4_3_3, box_cprim_term_4_3_4] <;> decide

theorem box_cprim_term_4_4_0 : Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 4) 1) = ⟨4419929213989824175792114096449039005274326302241610779969854394, 4419929213989824175792114096449039005274326302241610941869444401⟩ := by
  rw [box_card_coeff_4_0, box_j420_4_1] <;> decide

theorem box_cprim_term_4_4_1 : Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 4) 2) = ⟨-50983114306032916007912469026599771792680691518135108980062949555, -50983114306032916007912469026599771792680691518135108852145574938⟩ := by
  rw [box_card_coeff_4_1, box_j420_4_2] <;> decide

theorem box_cprim_term_4_4_2 : Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 4) 3) = ⟨183845511118038189024739569789490716311885484711859518987047521338, 183845511118038189024739569789490716311885484711859519200229506831⟩ := by
  rw [box_card_coeff_4_2, box_j420_4_3] <;> decide

theorem box_cprim_term_4_4_3 : Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 4) 4) = ⟨-259384924359552230677599702521475382083161710008143140250142561856, -259384924359552230677599702521475382083161710008143139950851219493⟩ := by
  rw [box_card_coeff_4_3, box_j420_4_4] <;> decide

theorem box_cprim_term_4_4_4 : Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 4) 5) = ⟨124807050341270620830816290867808474008322247966558842774895296000, 124807050341270620830816290867808474008322247966558842944908930560⟩ := by
  rw [box_card_coeff_4_4, box_j420_4_5] <;> decide

theorem box_cprim_4_4 : cPrim Interval.ops (fineBox 4) (fineBox 4) = ⟨2704452007713487345835803205673075449639657454381723311707160321, 2704452007713487345835803205673075449639657454381724284011087361⟩ := by
  change Interval.add (Interval.mul (cachedCardCoeff 4 0) (j420 Interval.ops (fineBox 4) 1)) (Interval.add (Interval.mul (cachedCardCoeff 4 1) (j420 Interval.ops (fineBox 4) 2)) (Interval.add (Interval.mul (cachedCardCoeff 4 2) (j420 Interval.ops (fineBox 4) 3)) (Interval.add (Interval.mul (cachedCardCoeff 4 3) (j420 Interval.ops (fineBox 4) 4)) (Interval.add (Interval.mul (cachedCardCoeff 4 4) (j420 Interval.ops (fineBox 4) 5)) (Interval.ofInt (0)))))) = _
  rw [box_cprim_term_4_4_0, box_cprim_term_4_4_1, box_cprim_term_4_4_2, box_cprim_term_4_4_3, box_cprim_term_4_4_4] <;> decide


end RKResearch.Certified.Graded.ERK12.RawEightTriple
end
