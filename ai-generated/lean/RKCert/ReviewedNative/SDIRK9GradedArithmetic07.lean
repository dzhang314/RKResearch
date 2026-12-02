module

public import RKCert.ReviewedNative.SDIRK9GradedPrimitiveWindows
public import RKCert.ReviewedNative.SDIRK9GradedCanonicalTerms

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded
open CubicTowerProductGate IndexedBilinearReceipts

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def w108 : Receipt := ⟨0xa02e4000,194,195,192,s108⟩
def w109 : Receipt := ⟨0xa02e4000,195,192,2,s109⟩
def w110 : Receipt := ⟨0x1ea8da4000,188,2,2,s110⟩
def w111 : Receipt := ⟨0x117708181040a3107b51cca43b13808d7caeed84697094e80461c04ccdb7bcb52c000,429,428,427,s111⟩
def w112 : Receipt := ⟨0x117708181040a3107b51cca43b13808d7caeed84697094e80461c04ccdb7bcb52c000,428,430,428,s112⟩
def w113 : Receipt := ⟨0xb1aa2eff5135b0088eeb4c1cd3f6133b378edf9fb59a55a97906863ff1059b21c5271da432646585ed456e8000,521,512,509,s113⟩
def w114 : Receipt := ⟨0xb1aa2eff5135b0088eeb4c1cd3f6133b378edf9fb59a55a97906863ff1059b21c5271da432646585ed456e8000,521,511,508,s114⟩
def w115 : Receipt := ⟨0x32f4cdbfd60c0c351020ae5ce64531a4341869e2574e5f43e31115aecf1d6488978ad86ff5084a4368e2962361bf2c67c28381acf0294d9c6f98947ea608658fd50288871fe14f4b31b052ac03dc7d1f9633afc95d648f25fe22e603760083ede946acce4193bbe00307bfaf123b15bff51ffe85464d984edc4697a7f8717872854118a6971f88dfb4c024fa24b7ea939f549b893bd54ee26b354de503595968021847a97bd3fb4a54f73aa2b6d32a2d1e581efb25bb32bb08eddbee98824b9c75769e5cc1b22595e3539a8ddf388f39818e4f34082b4bd8ef83cb9c3b8c926f426cbf51136ff5b34a6c54d3ed048e388a35c6a000,2119,2114,2112,s115⟩
def w116 : Receipt := ⟨0x32f4cdbfd60c0c351020ae5ce64531a4341869e2574e5f43e31115aecf1d6488978ad86ff5084a4368e2962361bf2c67c28381acf0294d9c6f98947ea608658fd50288871fe14f4b31b052ac03dc7d1f9633afc95d648f25fe22e603760083ede946acce4193bbe00307bfaf123b15bff51ffe85464d984edc4697a7f8717872854118a6971f88dfb4c024fa24b7ea939f549b893bd54ee26b354de503595968021847a97bd3fb4a54f73aa2b6d32a2d1e581efb25bb32bb08eddbee98824b9c75769e5cc1b22595e3539a8ddf388f39818e4f34082b4bd8ef83cb9c3b8c926f426cbf51136ff5b34a6c54d3ed048e388a35c6a000,2119,2114,2111,s116⟩
def w117 : Receipt := ⟨0xa02e4000,188,2,2,s117⟩
def w118 : Receipt := ⟨0xa02e4000,194,195,193,s118⟩
def w119 : Receipt := ⟨0xa02e4000,195,193,189,s119⟩
def w120 : Receipt := ⟨0x3465184830c1e93171f565ecb13a81a8760cc88d3c51beb80d2540e66927361f84000,430,430,429,s120⟩
def w121 : Receipt := ⟨0x3465184830c1e93171f565ecb13a81a8760cc88d3c51beb80d2540e66927361f84000,431,431,431,s121⟩

theorem hit108 : w108.good=true := by
  change (⟨0xa02e4000,194,195,192,[⟨1,SDIRK9DualFitPilot.a0,b199⟩,⟨1,SDIRK9DualFitPilot.a1,b180⟩,⟨1,SDIRK9DualFitPilot.a1,b190⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit109 : w109.good=true := by
  change (⟨0xa02e4000,195,192,2,[⟨1,SDIRK9DualFitPilot.a0,b200⟩,⟨1,SDIRK9DualFitPilot.a1,b181⟩,⟨1,SDIRK9DualFitPilot.a1,b191⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit110 : w110.good=true := by
  change (⟨0x1ea8da4000,188,2,2,[⟨1,SDIRK9DualFitPilot.a0,b218⟩,⟨1,b178,b182⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit111 : w111.good=true := by
  change (⟨0x117708181040a3107b51cca43b13808d7caeed84697094e80461c04ccdb7bcb52c000,429,428,427,[⟨1,SDIRK9DualFitPilot.a0,b202⟩,⟨1,SDIRK9DualFitPilot.a1,b183⟩,⟨1,SDIRK9DualFitPilot.a1,b192⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit112 : w112.good=true := by
  change (⟨0x117708181040a3107b51cca43b13808d7caeed84697094e80461c04ccdb7bcb52c000,428,430,428,[⟨1,SDIRK9DualFitPilot.a0,b203⟩,⟨1,SDIRK9DualFitPilot.a1,b184⟩,⟨1,SDIRK9DualFitPilot.a1,b193⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit113 : w113.good=true := by
  change (⟨0xb1aa2eff5135b0088eeb4c1cd3f6133b378edf9fb59a55a97906863ff1059b21c5271da432646585ed456e8000,521,512,509,[⟨1,SDIRK9DualFitPilot.a0,b204⟩,⟨1,SDIRK9DualFitPilot.a1,b185⟩,⟨1,SDIRK9DualFitPilot.a1,b194⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit114 : w114.good=true := by
  change (⟨0xb1aa2eff5135b0088eeb4c1cd3f6133b378edf9fb59a55a97906863ff1059b21c5271da432646585ed456e8000,521,511,508,[⟨1,SDIRK9DualFitPilot.a0,b205⟩,⟨1,SDIRK9DualFitPilot.a1,b186⟩,⟨1,SDIRK9DualFitPilot.a1,b195⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit115 : w115.good=true := by
  change (⟨0x32f4cdbfd60c0c351020ae5ce64531a4341869e2574e5f43e31115aecf1d6488978ad86ff5084a4368e2962361bf2c67c28381acf0294d9c6f98947ea608658fd50288871fe14f4b31b052ac03dc7d1f9633afc95d648f25fe22e603760083ede946acce4193bbe00307bfaf123b15bff51ffe85464d984edc4697a7f8717872854118a6971f88dfb4c024fa24b7ea939f549b893bd54ee26b354de503595968021847a97bd3fb4a54f73aa2b6d32a2d1e581efb25bb32bb08eddbee98824b9c75769e5cc1b22595e3539a8ddf388f39818e4f34082b4bd8ef83cb9c3b8c926f426cbf51136ff5b34a6c54d3ed048e388a35c6a000,2119,2114,2112,[⟨1,SDIRK9DualFitPilot.a0,b206⟩,⟨1,SDIRK9DualFitPilot.a1,b187⟩,⟨1,SDIRK9DualFitPilot.a1,b196⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit116 : w116.good=true := by
  change (⟨0x32f4cdbfd60c0c351020ae5ce64531a4341869e2574e5f43e31115aecf1d6488978ad86ff5084a4368e2962361bf2c67c28381acf0294d9c6f98947ea608658fd50288871fe14f4b31b052ac03dc7d1f9633afc95d648f25fe22e603760083ede946acce4193bbe00307bfaf123b15bff51ffe85464d984edc4697a7f8717872854118a6971f88dfb4c024fa24b7ea939f549b893bd54ee26b354de503595968021847a97bd3fb4a54f73aa2b6d32a2d1e581efb25bb32bb08eddbee98824b9c75769e5cc1b22595e3539a8ddf388f39818e4f34082b4bd8ef83cb9c3b8c926f426cbf51136ff5b34a6c54d3ed048e388a35c6a000,2119,2114,2111,[⟨1,SDIRK9DualFitPilot.a0,b207⟩,⟨1,SDIRK9DualFitPilot.a1,b188⟩,⟨1,SDIRK9DualFitPilot.a1,b197⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit117 : w117.good=true := by
  change (⟨0xa02e4000,188,2,2,[⟨1,SDIRK9DualFitPilot.a0,b208⟩,⟨1,SDIRK9DualFitPilot.a38,b189⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit118 : w118.good=true := by
  change (⟨0xa02e4000,194,195,193,[⟨1,SDIRK9DualFitPilot.a0,b199⟩,⟨1,SDIRK9DualFitPilot.a1,b180⟩,⟨1,SDIRK9DualFitPilot.a6,b181⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit119 : w119.good=true := by
  change (⟨0xa02e4000,195,193,189,[⟨1,SDIRK9DualFitPilot.a0,b200⟩,⟨1,SDIRK9DualFitPilot.a1,b180⟩,⟨1,SDIRK9DualFitPilot.a8,b181⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit120 : w120.good=true := by
  change (⟨0x3465184830c1e93171f565ecb13a81a8760cc88d3c51beb80d2540e66927361f84000,430,430,429,[⟨1,SDIRK9DualFitPilot.a0,b202⟩,⟨1,SDIRK9DualFitPilot.a1,b183⟩,⟨1,SDIRK9DualFitPilot.a10,b184⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

theorem hit121 : w121.good=true := by
  change (⟨0x3465184830c1e93171f565ecb13a81a8760cc88d3c51beb80d2540e66927361f84000,431,431,431,[⟨1,SDIRK9DualFitPilot.a0,b203⟩,⟨1,SDIRK9DualFitPilot.a1,b183⟩,⟨1,SDIRK9DualFitPilot.a12,b184⟩]⟩ : SDIRK9DualFitPilot.Window).ok=true
  decide +kernel

def slice07 : List Receipt := [w108,w109,w110,w111,w112,w113,w114,w115,w116,w117,w118,w119,w120,w121]
theorem paid07 : slice07.all Receipt.good=true := by
  simp only [slice07,List.all_cons,List.all_nil,Bool.true_and,hit108,hit109,hit110,hit111,hit112,hit113,hit114,hit115,hit116,hit117,hit118,hit119,hit120,hit121]

end RKResearch.Certified.SDIRK9Graded
