import GrowthProof.Finite

/-! A finite-window estimate. All bounds are uniform over the sample and its labels. -/
namespace FirstHit.Finite
open Finset Real Projection Mix Window
open scoped Classical
noncomputable section

variable {Ω A B : Type*} [Fintype Ω]

def flatFlag (a : ℕ) (δ : ℝ) (r : ZMod (3^a) × ZMod (3^a) → ℝ) : ℝ :=
  if a * log 3 - δ < H (marg1 r) then 1 else 0

def flatMass [Fintype A] (p : Ω → ℝ) (g : Ω → A) (X Y : Ω → ℤ) (a : ℕ) (δ : ℝ)
    (i : ℕ) : ℝ :=
  ∑ j, law p (labels g X Y i) j * flatFlag a δ (probAt p g X Y i a j)

private theorem flat_gain (a : ℕ) (ha : 0 < a) (δ θ : ℝ) (hd : 0 < δ) (ht : 0 < θ) :
    ∃ k C : ℝ, 0 ≤ k ∧ 0 ≤ C ∧
      ∀ r : ZMod (3^a) × ZMod (3^a) → ℝ, r ∈ simplex _ →
        H (digitLaw (reduction a ha) (marg2 r)) ≤ θ + log 3 * flatFlag a δ r +
          k * (H (sumLaw r) - H (marg1 r) + C * mi r) := by
  have hL : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨κ,hκ,h⟩ := gainWithDependence a ha δ (θ/2) hd (by positivity)
  obtain ⟨C,hC,hg⟩ := h (κ*θ/(2*log 3)) (by positivity)
  refine ⟨log 3 / κ,C,by positivity,hC,?_⟩
  intro r hr
  let D := H (digitLaw (reduction a ha) (marg2 r))
  have bd : D ≤ log 3 := by
    have t : D ≤ log ((3:ℕ):ℝ) :=
      by
        have eq : digitLaw (reduction a ha) (marg2 r) = law (marg2 r) (reduction a ha) := by
          funext z
          apply sum_congr rfl
          intro j _
          by_cases h : reduction a ha j = z <;> simp [h]
        unfold D
        rw [eq]
        exact H_cap (law (marg2 r) (reduction a ha))
          (obsNonneg _ (marg2_nonneg r hr.1.1) _)
          ((obsMass _ _).trans (marg2_sum r hr.2)) (ZMod.card _) (by decide)
    simpa using t
  have e := hg r hr (goodFlag ha δ (θ/2) r)
    (flagBounds ha δ _ r).1 (flagBounds ha δ _ r).2 (flagGood ha δ _ r)
  have t : D ≤ θ/2 + log 3 * flatFlag a δ r + log 3 * goodFlag ha δ (θ/2) r := by
    change H (digitLaw (reduction a ha) (marg2 r)) ≤ _
    unfold D at bd
    unfold flatFlag goodFlag
    split_ifs <;> grind
  have q := mul_le_mul_of_nonneg_left e (div_nonneg hL.le hκ.le)
  have b : log 3 / κ * (κ * goodFlag ha δ (θ/2) r - (κ*θ/(2*log 3) + C*mi r)) =
      log 3 * goodFlag ha δ (θ/2) r - θ/2 - (log 3 / κ)*(C * mi r) := by
    field_simp
    ring
  rw [b] at q
  unfold D at t
  linarith only [t,q]

private theorem digit_entropy [Fintype A] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : Ω → A) (X Y : Ω → ℤ) (i a : ℕ) (ha : 0 < a) :
    cond p (fun x => lo (i+1) (Y x)) (labels g X Y i) =
      ∑ j, law p (labels g X Y i) j *
        H (digitLaw (reduction a ha) (marg2 (probAt p g X Y i a j))) := by
  rw [replaceNull p g X Y i a (fun r => H (digitLaw (reduction a ha) (marg2 r)))]
  have e (q : Ω → ℝ) :
      digitLaw (reduction a ha) (marg2 (law q (pair X Y i a))) =
        law q (fun x => reduction a ha (part i a (Y x))) := by
    unfold pair
    rw [sndLaw]
    funext z
    have t := law_expect q (fun x => part i a (Y x))
      (fun u => if reduction a ha u = z then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at t
    unfold digitLaw
    rw [t]
    unfold law
    apply sum_congr rfl
    intro x _
    by_cases h : reduction a ha (part i a (Y x)) = z <;> simp [h]
  have eq : cond p (fun x => lo (i+1) (Y x)) (labels g X Y i) =
      cond p (fun x => reduction a ha (part i a (Y x))) (labels g X Y i) := by
    apply sameCond
    intro x z h
    have hy := (Prod.mk.inj (Prod.mk.inj h).2).1
    rw [splitDigits i 1 _ _ hy]
    simp only [part, map_intCast]
  rw [eq, condAverage p hp]
  simp only [lawAt,e]

private theorem read_digits (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (y : Ω → B)
    (X Y : Ω → ℤ) (hy : ∀ x z, y x = y z → Y x = Y z) (l a : ℕ) :
    cond p (fun x => lo l (Y x)) g ≤ levels p g y X (l+a) +
      ∑ i ∈ range l, cond p (fun x => lo (i+1) (Y x)) (labels g X Y i) := by
  let u := fun x => lo (l+a) (X x)
  let v := fun i x => lo i (Y x)
  let b := fun x => (u x, g x)
  have e : cond p (v l) g ≤ levels p g y X (l+a) + cond p (v l) b := by
    have t := refineAny p hp u (fun x => (v l x,g x)) (fun x => (y x,g x)) (by
      intro x z h
      exact Prod.ext (congrArg (lo l) (hy x z (congrArg Prod.fst h))) (Prod.mk.inj h).2)
    have r := sameCond p g (fun x => (u x,v l x)) (fun x => (v l x,u x))
      (by intro x z _; simp only [Prod.mk.injEq,and_comm])
    rw [chain, chain] at r
    change _ ≤ cond p u g - cond p u (fun x => (y x,g x)) + cond p (v l) (fun x => (u x,g x))
    linarith only [t,r]
  apply e.trans
  refine add_le_add (le_refl _) ?_
  have zero : cond p (v 0) b = 0 := by
    unfold Projection.cond
    rw [samePartition p (fun x => (v 0 x,b x)) b (by
      intro x z
      have u0 : v 0 x = v 0 z := by
        change lo 0 _ = lo 0 _
        rw [lo_iff]
        simp [Int.ModEq]
      simp only [Prod.mk.injEq,u0,true_and]),sub_self]
  calc
    cond p (v l) b = ∑ i ∈ range l, (cond p (v (i+1)) b - cond p (v i) b) := by
      rw [sum_range_sub (fun i => cond p (v i) b),zero,sub_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [diff p b (v i) (v (i+1)) (fun _ _ h => truncate i 1 _ _ h)]
      apply refineAny p hp
      intro x z h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₂
      have hi' := mem_range.mp hi
      have hx : lo i (X x) = lo i (X z) := by
        apply truncate i (l+a-i)
        rw [Nat.add_sub_of_le (show i ≤ l+a by omega)]
        exact h₃
      exact Prod.ext hx (Prod.ext h₁ h₄)

/-- Linear information in the offset must be accounted for by flat windows
or by dependence at one end of the block. -/
theorem window_estimate (a : ℕ) (ha : 0 < a) (δ θ : ℝ) (hd : 0 < δ) (ht : 0 < θ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
      (p : Ω → ℝ), (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
      ∀ (g : Ω → A) (y : Ω → B) (X Y : Ω → ℤ), (∀ x z, y x = y z → Y x = Y z) →
      ∀ l : ℕ, cond p (fun x => lo l (Y x)) g ≤
        θ*l + log 3 * (∑ i ∈ range l, flatMass p g X Y a δ i) +
        K * (levels p g y (X+Y) (l+a) + levels p g y X (l+a)) := by
  obtain ⟨k,C,hk,hC,h⟩ := flat_gain a ha δ θ hd ht
  refine ⟨1+k*a*(1+C),by positivity,?_⟩
  intro Ω A B _ _ _ p hp sp g y X Y hy l
  let G := levels p g y (X+Y)
  let V := levels p g y X
  let I := fun i => ∑ j, law p (labels g X Y i) j * mi (probAt p g X Y i a j)
  have step (i : ℕ) : cond p (fun x => lo (i+1) (Y x)) (labels g X Y i) ≤
      θ + log 3 * flatMass p g X Y a δ i + k * (G (i+a) - G i + C * I i) := by
    rw [digit_entropy p hp g X Y i a ha]
    let q := law p (labels g X Y i)
    let r := probAt p g X Y i a
    have mass : (∑ j, q j) = 1 := (obsMass _ _).trans sp
    have t := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
      (h (r j) (probAt_mem p hp g X Y i a j)) (obsNonneg p hp (labels g X Y i) j))
    refine t.trans ?_
    have v : ∑ j, q j * (θ + log 3 * flatFlag a δ (r j) +
        k * (H (sumLaw (r j)) - H (marg1 (r j)) + C * mi (r j))) =
        θ + log 3 * flatMass p g X Y a δ i +
        k * (∑ j, q j * (H (sumLaw (r j)) - H (marg1 (r j))) + C * I i) := by
      change _ = θ + log 3 * (∑ j, q j * flatFlag a δ (r j)) +
        k * (∑ j, q j * (H (sumLaw (r j)) - H (marg1 (r j))) + C * ∑ j, q j * mi (r j))
      conv_rhs => lhs; lhs; rw [← one_mul θ, ← mass, sum_mul]
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    refine v.trans_le ?_
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (add_le_add (incProb p hp g y X Y hy i a) (le_refl _)) hk)
  have hG := levelDiff p hp g y (X+Y)
  have hV := levelDiff p hp g y X
  have t := sum_le_sum (s := range l) (fun i _ => step i)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum] at t
  have hi : (∑ i ∈ range l, I i) ≤ a * V (l+a) := weakProb p hp g y X Y hy l a
  have hg : ∑ i ∈ range l, (G (i+a)-G i) ≤ a * G (l+a) :=
    windowBound G hG.1 (hG.2 0) l a
  refine (read_digits p hp g y X Y hy l a).trans ?_
  have r := mul_le_mul_of_nonneg_left
    (add_le_add hg (mul_le_mul_of_nonneg_left hi hC)) hk
  have gn : 0 ≤ G (l+a) := hG.2 _
  have vn : 0 ≤ V (l+a) := hV.2 _
  change V (l+a) + _ ≤ _ + _ * (G (l+a) + V (l+a))
  linarith only [t,r,gn,mul_nonneg (mul_nonneg (mul_nonneg hk (Nat.cast_nonneg a)) hC) gn,
    mul_nonneg (mul_nonneg hk (Nat.cast_nonneg a)) vn]

end
end FirstHit.Finite
