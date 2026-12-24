import FirstHit

/-! Information inequalities for a finite sample. Observation spaces need not be finite. -/

namespace FirstHit.Finite
open Finset Real Projection
open scoped Classical
noncomputable section

variable {Ω A B C D : Type*} [Fintype Ω]

theorem sameCondOn (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) (h : Ω → C)
    (e : ∀ x y, g x = g y ↔ h x = h y) : cond p f g = cond p f h := by
  unfold Projection.cond
  rw [samePartition p g h e]
  exact congrArg (· - ent p h) (samePartition p _ _ fun x y => by
    simp only [Prod.mk.injEq, e x y])

theorem chain (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    cond p (fun x => (f x,g x)) h =
      cond p f h + cond p g (fun x => (f x,h x)) := by
  have e := samePartition p (fun x => ((f x,g x),h x)) (fun x => (g x,f x,h x))
    (by intro x y; simp only [Prod.mk.injEq]; tauto)
  unfold Projection.cond
  rw [e]
  ring

theorem ent_chain (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) :
    ent p (fun x => (f x,g x)) = ent p f + cond p g f := by
  rw [samePartition p (fun x => (f x,g x)) (fun x => (g x,f x))
      (by intro x y; simp only [Prod.mk.injEq, and_comm])]
  unfold Projection.cond
  ring

theorem cond_le (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (f : Ω → A) (g : Ω → B) : cond p f g ≤ ent p f := by
  have e : ent p (fun _ => ()) = 0 := by simp [ent,law,sp]
  have q := refineAny p hp f (fun _ => ()) g (fun _ _ _ => rfl)
  rwa [determined p f (fun _ => ()) (fun _ _ _ => rfl), e, sub_zero] at q

theorem cond_nonneg (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (f : Ω → A) (g : Ω → B) :
    0 ≤ cond p f g := by
  have q := refineAny p hp f g (fun x => (f x,g x)) (fun _ _ h => congrArg Prod.snd h)
  rw [Projection.cond, samePartition p (fun x => (f x, f x, g x)) (fun x => (f x,g x))
    (by intro x y; simp only [Prod.mk.injEq]; tauto), sub_self] at q
  exact q

theorem average [Fintype B] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (f : Ω → A) (g : Ω → B) :
    cond p f g = ∑ b, law p g b * ent (restricted p g b) f := by
  let := Fintype.ofFinite (Set.range f)
  have e (q : Ω → ℝ) : ent q f = Mix.H (law q (label f)) := by
    rw [← ent_eq_H]
    exact samePartition q _ _ (by intro i j; exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  rw [Window.sameCond p g f (label f) (by intro i j _; exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)]
  simp_rw [e]
  exact condAverage p hp _ _

theorem cond_average [Fintype B] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    cond p f (fun x => (h x,g x)) =
      ∑ b, law p g b * cond (restricted p g b) f h := by
  have e := chain p h f g
  rw [average p hp _ g, average p hp h g] at e
  rw [← (sub_eq_iff_eq_add'.mpr e), ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [← mul_sub, Projection.cond, samePartition (restricted p g b)
    (fun x => (h x,f x)) (fun x => (f x,h x)) (by intro x y; simp only [Prod.mk.injEq, and_comm])]

theorem law_expect [Fintype A] (p : Ω → ℝ) (f : Ω → A) (g : A → ℝ) :
    ∑ a, law p f a * g a = ∑ x, p x * g (f x) := by
  unfold law
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem average_sum [Fintype B] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : Ω → B) (v : Ω → ℝ) :
    ∑ b, law p g b * (∑ x, restricted p g b x * v x) = ∑ x, p x * v x := by
  have t (b : B) (x : Ω) : law p g b * (restricted p g b x * v x) =
      if g x = b then p x * v x else 0 := by
    unfold restricted
    split
    next he =>
      by_cases h : p x = 0
      · simp [h]
      have u : p x ≤ law p g b := by
        unfold law
        exact le_trans (by simp [he] : p x ≤ if g x = b then p x else 0)
          (single_le_sum (f := fun i => if g i = b then p i else 0)
            (fun i _ => by split <;> [exact hp i; exact le_rfl]) (mem_univ x))
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt ((lt_of_le_of_ne (hp x) (Ne.symm h)).trans_le u))]
    next => simp
  simp_rw [mul_sum, t]
  rw [sum_comm]
  simp

theorem H_cap {n : ℕ} {I : Type*} [Fintype I] (q : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1) (hc : Fintype.card I = n) (hn : 0 < n) :
    Mix.H q ≤ log n := by
  have h : (0 : ℝ) < n := by positivity
  have e := Deficit.compareEntropy q (fun _ => (n:ℝ)⁻¹) hq (fun _ => by positivity) sq
    (by simp [hc,h.ne'])
  rw [sum_neg_distrib, ← sum_mul,sq,one_mul,log_inv,neg_neg] at e
  exact e

theorem group_sum (f : ℕ → ℝ) (d m : ℕ) :
    (∑ j ∈ range m, ∑ i ∈ range d, f (j*d+i)) = ∑ i ∈ range (m*d), f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

end
end FirstHit.Finite
