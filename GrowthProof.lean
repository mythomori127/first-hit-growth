import GrowthProof.Upper
import GrowthProof.Lower
import GrowthProof.Balls

open FirstHit

theorem FirstHit.firstHit_growth_rate : FirstHitGrowthRate :=
  Direct.growth_of_blocks Finite.middle_upper Direct.worstMiddle
    (fun a ha hr => Finite.lower a ha hr (Ternary.balls _ (sub_pos.mpr hr)))

#check FirstHit.firstHit_growth_rate
#print axioms FirstHit.firstHit_growth_rate
