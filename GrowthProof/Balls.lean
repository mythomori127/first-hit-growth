import GrowthProof.Core
import GrowthProof.Truncation

namespace FirstHit.Ternary
open Finset Filter Real Projection Mass ReturnWords Source
open scoped Classical
noncomputable section

private theorem few (P : Source) (m l : ℕ) (hl : l+1 ≤ m+2)
    (T : Finset (ZMod (3^(m+2)))) (η : ℝ)
    (h : P.deficit (m+2) - P.deficit (l+1) ≤ η)
    (ht : ∑ u ∈ T, P.lawAt (m+2) u ≤ η)
    (B : Finset (Fin (3^(m+1))))
    (hb : ∀ b ∈ B, ∀ j < period l, probe m j b.val ∈ T) :
    (B.card:ℝ) ≤ 8*η*3^(m+1) := by
  let ν := P.liftLaw (l+1) (m+2)
  have small : ∑ u ∈ T, ν u ≤ 4*η := by
    have z := P.lift_error hl T
    unfold ν
    linarith only [z,h,ht]
  have cover (b : Fin (3^(m+1))) :
      ((3:ℝ)^(m+2-(l+1)))⁻¹ ≤ ∑ j ∈ range (period l), ν (probe m j b.val) :=
    P.orbit_mass _ _ hl (1+3*b.val) (by omega)
  have z : (B.card:ℝ) * ((3:ℝ)^(m+2-(l+1)))⁻¹ ≤ (period l:ℝ)*(4*η) := by
    calc
      _ = ∑ _b ∈ B, ((3:ℝ)^(m+2-(l+1)))⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ b ∈ B, ∑ j ∈ range (period l), ν (probe m j b.val) :=
        sum_le_sum fun b _ => cover b
      _ ≤ ∑ _j ∈ range (period l), 4*η := by
        rw [sum_comm]
        apply sum_le_sum
        intro j hj
        have sub : B.image (fun b => probe m j b.val) ⊆ T := by
          intro u hu
          obtain ⟨b,hb',rfl⟩ := mem_image.mp hu
          exact hb b hb' j (mem_range.mp hj)
        rw [← sum_image (probe_inj m j).injOn]
        exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => P.lift_nonneg _ _ _)).trans small
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at z
  refine z.trans_eq ?_
  unfold period
  push_cast
  have t : (3:ℝ)^l * 3^(m+1-l) = 3^(m+1) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  linear_combination 8*η*t

theorem balls (ε : ℝ) (he : 0 < ε) : BallInput ε := by
  obtain ⟨P,hM,hd⟩ := truncate_source (ε/4) (by positivity) (period 9999)
  intro ρ hρ
  let η := ρ/8
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨l,hl⟩ := P.small_increment hM η hp
  have hR := log_pos rate_gt
  have big : ∀ᶠ m : ℕ in atTop, 9/η ≤ (m:ℝ)*(ε/2) ∧
      period l * log rate ≤ (m:ℝ)*(ε/4) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (9/η/(ε/2))),
      tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (period l*log rate/(ε/4)))] with m a b
    exact ⟨(div_le_iff₀ (by positivity)).mp a,(div_le_iff₀ (by positivity)).mp b⟩
  apply Eventually.frequently
  filter_upwards [big,eventually_gt_atTop l] with m hm hml
  let T := univ.filter (fun u => P.lawAt (m+2) u ≤ floorMass m (ε/2))
  have sm : ∑ u ∈ T, P.lawAt (m+2) u ≤ η := by
    calc
      _ ≤ ∑ _u ∈ T, floorMass m (ε/2) := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ (3:ℝ)^(m+2)*floorMass m (ε/2) := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact_mod_cast (card_le_univ T).trans_eq (ZMod.card _)
      _ = 9/exp ((m:ℝ)*(ε/2)) := by
        unfold floorMass
        rw [show -(m:ℝ)*(log 3+ε/2) = -((m:ℝ)*log 3) + -((m:ℝ)*(ε/2)) by ring,
          exp_add,exp_neg,exp_neg,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 3),pow_add]
        field_simp
        ring
      _ ≤ _ := by
        rw [div_le_iff₀ (exp_pos _)]
        have e := (div_le_iff₀ hp).mp hm.1
        linarith only [e,mul_le_mul_of_nonneg_left (add_one_le_exp ((m:ℝ)*(ε/2))) hp.le,hp]
  let B := univ.filter (fun b : Fin (3^(m+1)) => ∀ j < period l, probe m j b.val ∈ T)
  have small : (B.card:ℝ) ≤ 8*η*3^(m+1) :=
    few P m l (by omega) T η (hl _) sm B (fun _ hb => (mem_filter.mp hb).2)
  refine ⟨univ \ B,?_,?_⟩
  · have c : ((univ \ B).card:ℝ) + B.card = (3:ℝ)^(m+1) := by
      exact_mod_cast (show (univ \ B).card + B.card = 3^(m+1) by
        rw [card_sdiff_add_card_eq_card (subset_univ B),card_univ,Fintype.card_fin])
    unfold η at small
    linarith only [c,small]
  · intro b hb
    have e : ¬ ∀ j < period l, probe m j b.val ∈ T :=
      fun t => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,t⟩)
    push Not at e
    obtain ⟨j,hj,good⟩ := e
    have z : floorMass m (ε/2) < P.lawAt (m+2) (probe m j b.val) :=
      lt_of_not_ge (fun u => good (mem_filter.mpr ⟨mem_univ _,u⟩))
    obtain ⟨n,hn⟩ := P.probe_mass m j b.val (by omega)
    refine ⟨n,(half_le_self (exp_pos _).le).trans ?_⟩
    apply le_of_mul_le_mul_left _ (exp_pos (m*P.d+j*log rate))
    refine le_trans ?_ (z.le.trans hn)
    unfold floorMass
    rw [← exp_add,exp_le_exp]
    linarith only [hm.2,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hR.le,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)]

end
end FirstHit.Ternary
