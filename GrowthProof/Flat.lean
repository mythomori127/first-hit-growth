import GrowthProof.Pressure
import GrowthProof.Windows

namespace FirstHit.Finite
open Finset Real Projection Window
open scoped Classical
noncomputable section

variable {Ω J U V : Type} [Fintype Ω]

/-- Conditioning on a single fibre allows its label to be freely adjoined. -/
private theorem restrict_pair (p : Ω → ℝ) (g : Ω → J) (j : J) (f : Ω → U) :
    ent (restricted p g j) (fun x => (f x,g x)) = ent (restricted p g j) f := by
  apply sum_congr rfl
  intro x _
  by_cases h : g x = j
  · have e : law (restricted p g j) (fun x => (f x,g x)) (f x,g x) =
        law (restricted p g j) f (f x) := by
      apply sum_congr rfl
      intro y _
      by_cases t : g y = j
      · simp [h,t]
      · simp [restricted,t]
    rw [e]
  · simp [restricted,h]

private theorem restrict_le (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → J) (j : J)
    (f : Ω → U) (h : Ω → V) (he : ∀ x y, g x = g y → h x = h y → f x = f y) :
    ent (restricted p g j) f ≤ ent (restricted p g j) h := by
  rw [← restrict_pair p g j f, ← restrict_pair p g j h]
  have t := cond_nonneg _ (restNonneg p hp g j) (fun x => (h x,g x)) (fun x => (f x,g x))
  rw [determined (restricted p g j) (fun x => (h x,g x)) (fun x => (f x,g x)) (by
    intro x y hxy
    obtain ⟨u,v⟩ := Prod.mk.inj hxy
    exact Prod.ext (he x y v u) v)] at t
  exact sub_nonneg.mp t

namespace Book
variable (A : Book) [Fintype J]

private theorem split_labels (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (u v : Ω → List A.L)
    {n : ℕ} (hu : ∀ x, (u x).length = n) (g : Ω → J)
    (hg : ∀ x y, u x = u y → g x = g y) :
    A.score p (A.join u v) - A.score p u ≤
      ∑ j, law p g j * (cond (restricted p g j) v u -
        cond (restricted p g j) (A.residue (A.join u v)) (A.residue u) -
        A.bill (restricted p g j) v) := by
  let z := A.residue (A.join u v)
  let r := A.residue u
  have ht : ent p z - ent p r = cond p z r := (determined p z r (A.left_det u v hu)).symm
  have q := refineAny p hp z r (fun x => (r x,g x)) (fun _ _ h => congrArg Prod.fst h)
  have e : cond p v u = cond p v (fun x => (u x,g x)) := by
    apply sameCondOn
    intro x y
    rw [Prod.mk.injEq]
    exact ⟨fun h => ⟨h,hg _ _ h⟩,And.left⟩
  have cv := average_sum p hp g (fun x => A.price (v x))
  have bt : A.bill p (A.join u v) = A.bill p u + A.bill p v := A.bill_add p u v
  rw [score,score,A.residue_chain,A.residue_chain,A.joined p u v hu,bt]
  calc
    _ ≤ cond p v (fun x => (u x,g x)) - cond p z (fun x => (r x,g x)) - A.bill p v := by
      change ent p u + cond p v u - ent p z - (A.bill p u + A.bill p v) -
        (ent p u - ent p r - A.bill p u) ≤ _
      linarith only [ht,q,e]
    _ = _ := by
      simp only [mul_sub,sum_sub_distrib]
      rw [cond_average p hp,cond_average p hp,bill,← cv]
      rfl

/-- When a window is flat, the corresponding block cannot retain a positive
score. The d-digit allowance covers a window that starts inside a letter. -/
theorem flat_charge (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (u v : Ω → List A.L) {m k : ℕ} (hu : ∀ x, (u x).length = m)
    (hv : ∀ x, (v x).length = k) (δ : ℝ) (hd : A.d * log 3 ≤ δ)
    (hb : 4 * δ ≤ A.best 0 k)
    (g : Ω → J) (z : Ω → ZMod (3^(k*A.d))) (D : Ω → ZMod (3^A.d))
    (hg : ∀ x y, u x = u y → g x = g y)
    (hz : ∀ x y, g x = g y → A.residue (A.join u v) x = A.residue (A.join u v) y → z x = z y)
    (hD : ∀ x y, g x = g y → D x = D y → A.residue u x = A.residue u y) :
    A.score p (A.join u v) - A.score p u +
      2 * δ * (∑ j, law p g j *
        (if (↑(k*A.d):ℝ) * log 3 - δ < ent (restricted p g j) z then (1:ℝ) else 0))
      ≤ A.best 0 k := by
  have eq : A.best 0 k = ∑ j, law p g j * A.best 0 k := by
    rw [← sum_mul,obsMass,sp,one_mul]
  refine (add_le_add (A.split_labels p hp u v hu g hg) (le_refl _)).trans ?_
  conv_rhs => rw [eq]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : law p g j = 0
  · simp [h]
  let q := restricted p g j
  have hq : ∀ x, 0 ≤ q x := restNonneg p hp _ _
  have sq : ∑ x, q x = 1 := restMass _ _ _ h
  rw [mul_left_comm (2*δ), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (obsNonneg p hp _ _)
  split
  next hflat =>
    have u' := restrict_le p hp g j (A.residue u) D hD
    have z' := restrict_le p hp g j z (A.residue (A.join u v)) hz
    have cap : ent q D ≤ A.d * log 3 := by
      rw [ent_eq_H]
      have a := H_cap (law q D) (obsNonneg q hq D) ((obsMass q D).trans sq)
        (ZMod.card _) (by positivity)
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
      exact a
    rw [determined q _ _ (A.left_det u v hu),mul_one]
    dsimp only [q] at cap
    linarith only [cond_le q hq sq v u,A.free q hq sq v hv,hd,hb,u',z',cap,hflat]
  next =>
    rw [mul_zero,add_zero]
    have t := refineAny q hq (A.residue (A.join u v)) (A.residue u) u
      (fun _ _ e => congrArg A.ball e)
    exact (sub_le_sub (sub_le_sub_left t _) (le_refl _)).trans
      ((A.inside q hq u v hv).trans (A.score_le q hq sq v hv))

end Book
end
end FirstHit.Finite
