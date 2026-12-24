import GrowthProof.Bound

namespace FirstHit.Ternary.Source
open Finset Real Projection Window Words FirstHit.Finite
open scoped Classical
noncomputable section
variable (P : Source)

def down (l : ℕ) {n : ℕ} (u : ZMod (3^n)) : ZMod (3^l) := u.val

theorem down_cast {l n : ℕ} (h : l ≤ n) (y : ℤ) :
    down l (lo n y) = lo l y := by
  let z := (lo n y).val
  have e : lo n (z:ℤ) = lo n y := by
    change ((z:ℤ) : ZMod (3^n)) = _
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  have t := ((lo_iff _ _ _).mp e).of_dvd (pow_dvd_pow 3 h)
  simpa only [lo,Int.cast_natCast] using! (lo_iff _ _ _).mpr t

def liftLaw (l n : ℕ) (u : ZMod (3^n)) := P.lawAt l (down l u) / (3:ℝ)^(n-l)

theorem lift_nonneg (l n : ℕ) (u : ZMod (3^n)) : 0 ≤ P.liftLaw l n u :=
  div_nonneg (P.law_nonneg _ _) (by positivity)

private theorem lift_sum {l n : ℕ} (h : l ≤ n) :
    ∑ u, P.liftLaw l n u = 1 := by
  let f : ℕ → ℝ := fun i => P.lawAt l i
  have e (j : ℕ) : ∑ i ∈ range (3^l), f (j*3^l+i) = 1 := by
    rw [← sum_val]
    have t (i : ZMod (3^l)) : f (j*3^l+i.val) = P.lawAt l i := by
      unfold f
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,ZMod.natCast_zmod_val,mul_zero,zero_add]
    simp_rw [t,P.law_mass]
  change (∑ u : ZMod (3^n), f u.val / (3:ℝ)^(n-l)) = _
  rw [← sum_div,sum_val,show (3:ℕ)^n = 3^(n-l)*3^l by rw [← pow_add,Nat.sub_add_cancel h],
    ← Finite.group_sum]
  simp only [e,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  exact div_self (by positivity)

private theorem lift_support {l n : ℕ} (h : l ≤ n) (u : ZMod (3^n))
    (hu : P.lawAt n u ≠ 0) : 0 < P.liftLaw l n u := by
  obtain ⟨x,e⟩ : ∃ x : P.Ω n, P.obs n x = u := by
    by_contra! bad
    exact hu (sum_eq_zero fun x _ => ite_eq_right (bad x))
  subst u
  unfold liftLaw
  rw [← P.consistent h,obs,down_cast h]
  exact div_pos (mass_pos (P.pos n) (P.obs l) x) (by positivity)

theorem lift_error {l n : ℕ} (h : l ≤ n) (T : Finset (ZMod (3^n))) :
    (∑ u ∈ T,P.liftLaw l n u)/2 ≤
      P.deficit n - P.deficit l + ∑ u ∈ T, P.lawAt n u := by
  let μ := P.lawAt n
  let ν := P.liftLaw l n
  have e₁ : (∑ u, μ u * log (ν u)) =
      -Mix.H (P.lawAt l) - ((n:ℝ)-l)*log 3 := by
    have e (x : P.Ω n) : log (ν (P.obs n x)) =
        log (P.lawAt l (P.obs l x)) - ((n:ℝ)-l)*log 3 := by
      have t : 0 < P.lawAt l (P.obs l x) := by
        rw [← P.consistent h]
        exact mass_pos (P.pos n) (P.obs l) x
      unfold obs at t
      unfold ν liftLaw obs
      rw [down_cast h,log_div t.ne' (by positivity),log_pow,Nat.cast_sub h]
    have z : ∑ x, P.prob n x * log (P.lawAt l (P.obs l x)) = -Mix.H (P.lawAt l) := by
      rw [← law_expect (P.prob n) (P.obs l) (fun y => log (P.lawAt l y)),
        P.consistent h,Mix.H,sum_neg_distrib,neg_neg]
    change (∑ u, law (P.prob n) (P.obs n) u * log (ν u)) = _
    rw [law_expect]
    simp_rw [e,mul_sub,sum_sub_distrib,z,← sum_mul,P.mass,one_mul]
  have e₂ : ∑ u,pen (ν u) (μ u) = P.deficit n - P.deficit l := by
    have s : ∑ u, μ u = 1 := P.law_mass n
    have t : ∑ u, ν u = 1 := P.lift_sum h
    simp only [pen,mul_sub,sum_sub_distrib,sum_add_distrib,s,t,e₁]
    unfold deficit Mix.H μ
    simp only [sum_neg_distrib]
    ring
  have both (u : ZMod (3^n)) : 0 ≤ pen (ν u) (μ u) ∧ ν u / 2 - μ u ≤ pen (ν u) (μ u) := by
    by_cases s : μ u = 0
    · have hn : 0 ≤ ν u := P.lift_nonneg l n u
      simp only [s,pen,zero_mul,zero_add,sub_zero]
      constructor <;> linarith
    · exact ⟨pen_nonneg (P.lift_support h u s) (P.law_nonneg n u),
        pen_half (P.lift_support h u s) (P.law_nonneg n u)⟩
  rw [← e₂,← sub_le_iff_le_add,Finset.sum_div,← sum_sub_distrib]
  exact (sum_le_sum (fun u _ => (both u).2)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => (both u).1))

theorem unit_start {w : List ℕ} {y z : ℕ} (h : walk y w z) (hw : 0 < w.length) :
    ¬ 3 ∣ y := by
  induction w generalizing z with
  | nil => simp at hw
  | cons j w ih =>
    obtain ⟨v,hv,e⟩ := h
    cases w with
    | nil =>
      change y = v at hv
      subst v
      intro a
      have t := dvd_mul_of_dvd_right a (2^j)
      rw [e] at t
      omega
    | cons i w => exact ih hv (by simp)

theorem orbit_mass (l n : ℕ) (h : l+1 ≤ n) (y : ℤ) (hy : ¬ (3:ℤ) ∣ y) :
    ((3:ℝ)^(n-(l+1)))⁻¹ ≤
      ∑ j ∈ range (period l), P.liftLaw (l+1) n (lo n (2^j*y)) := by
  unfold liftLaw
  simp_rw [down_cast h]
  rw [← sum_div,← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold lawAt law
  rw [sum_comm,← P.mass (l+1)]
  apply sum_le_sum
  intro x _
  have hu : ¬ (3:ℤ) ∣ P.Y x := by
    obtain ⟨z,hz⟩ := Book.digit_walk (P.word x)
    have t := unit_start hz (by rw [P.len]; omega)
    unfold Y
    exact_mod_cast t
  obtain ⟨j,hj,he⟩ := cover l y (P.Y x) hy hu
  refine le_trans ?_ (single_le_sum (f := fun j =>
    @ite ℝ (P.obs (l+1) x = lo (l+1) (2^j*y)) (Classical.propDecidable _) (P.prob (l+1) x) 0)
    (fun _ _ => by split <;> [exact P.nn _ _; exact le_rfl]) (mem_range.mpr hj))
  rw [obs,ite_eq_left ((lo_iff _ _ _).mpr he.symm)]

end
end FirstHit.Ternary.Source
