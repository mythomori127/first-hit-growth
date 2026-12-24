import GrowthProof.Code

/-! A letter is a block of d positive inverse exponents. Lists of letters
are read in time order. Only their expansion into exponents is reversed. -/
namespace FirstHit.Finite
open Real Finset Projection Words
open scoped Classical
noncomputable section

structure Book where
  L : Type
  d : ℕ
  hd : 0 < d
  spell : L → List ℕ
  inj : Function.Injective spell
  len : ∀ x, (spell x).length = d
  adm : ∀ x, admissible (spell x)
  cost : L → ℝ
  b : ℝ
  hb : 0 < b
  lower : ∀ x, b * (1 + ((spell x).sum : ℝ)) ≤ cost x
  total : ∀ S : Finset L, ∑ x ∈ S, exp (-cost x) ≤ (3:ℝ)^d

namespace Book
variable (A : Book)

def expand : List A.L → List ℕ
  | [] => []
  | x :: w => expand w ++ A.spell x

def price (w : List A.L) := (w.map A.cost).sum

theorem price_add (u v : List A.L) : A.price (u ++ v) = A.price u + A.price v := by
  simp [price]

theorem expand_add (u v : List A.L) : A.expand (u ++ v) = A.expand v ++ A.expand u := by
  induction u with
  | nil => simp [expand]
  | cons x u ih => simp [expand,ih,List.append_assoc]

theorem length (w : List A.L) : (A.expand w).length = w.length * A.d := by
  induction w with
  | nil => simp [expand]
  | cons x w ih => simp [expand,A.len,ih,Nat.succ_mul]

theorem admiss (w : List A.L) : admissible (A.expand w) := by
  induction w with
  | nil => trivial
  | cons x w ih => exact admissibleAppend _ _ (A.adm x) ih

theorem injective : Function.Injective A.expand := by
  intro u
  induction u with
  | nil =>
    intro v e
    have h := congrArg List.length e
    rw [A.length,A.length,List.length_nil,zero_mul] at h
    exact (List.length_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right A.hd.ne')).symm
  | cons x u ih =>
    intro v e
    have h := congrArg List.length e
    rw [A.length,A.length] at h
    have hl := mul_right_cancel₀ A.hd.ne' h
    cases v with
    | nil => simp at hl
    | cons y v =>
      have t : (A.expand u).length = (A.expand v).length := by
        rw [A.length,A.length,Nat.succ.inj hl]
      rw [expand,expand] at e
      have p : A.expand u = A.expand v := by
        have s := congrArg (List.take (A.expand u).length) e
        rw [List.take_left, t, List.take_left] at s
        exact s
      rw [p] at e
      exact congrArg₂ List.cons (A.inj (List.append_cancel_left e)) (ih p)

theorem price_lower (w : List A.L) :
    A.b * (w.length + ((A.expand w).sum : ℝ)) ≤ A.price w := by
  induction w with
  | nil => simp [expand,price]
  | cons x w ih =>
    have t : A.price (x::w) = A.cost x + A.price w := by simp [price]
    rw [t,expand,List.length_cons,List.sum_append]
    simp only [Nat.cast_succ,Nat.cast_add]
    linarith only [A.lower x,ih]

theorem price_mass (n : ℕ) (S : Finset (List A.L)) (hs : ∀ w ∈ S, w.length = n) :
    ∑ w ∈ S, exp (-A.price w) ≤ exp (↑(n*A.d)*log 3) := by
  let c := fun x => A.cost x + A.d * log 3
  have h (s : Finset A.L) : ∑ x ∈ s, exp (-c x) ≤ 1 := by
    simp only [c,neg_add,exp_add,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (A.total s) (exp_pos _).le).trans_eq (by
      rw [exp_neg,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 3),mul_inv_cancel₀ (by positivity)])
  have t := list_weight c (fun _ => True) (fun s _ => h s) n S
    (fun w hw => ⟨hs w hw,fun _ _ => trivial⟩)
  have e (w : List A.L) : (w.map c).sum = A.price w + ↑(w.length*A.d)*log 3 := by
    induction w with
    | nil => simp [price]
    | cons x w ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons]
      have eq : A.price (x::w) = A.cost x + A.price w := by simp [price]
      rw [eq]
      unfold c
      push_cast
      ring
  have z : ∑ w ∈ S, exp (-(w.map c).sum) =
      (∑ w ∈ S, exp (-A.price w)) / exp (↑(n*A.d)*log 3) := by
    rw [sum_div]
    exact sum_congr rfl fun w hw => by
      rw [e,hs w hw,neg_add,exp_add,exp_neg (↑(n*A.d)*log 3),div_eq_mul_inv]
  rw [z, div_le_iff₀ (exp_pos _),one_mul] at t
  exact t

/-- The residue of a whole word is a legal starting value. -/
def ball (w : List A.L) := digitCode (A.expand w)

theorem digit_walk (u : List ℕ) : ∃ z, walk (digitCode u) u z := by
  let a : (ZMod (3^u.length))ˣ :=
    ZMod.unitOfCoprime (2^u.sum) (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
  let r : ZMod (3^u.length) := (a⁻¹ : (ZMod (3^u.length))ˣ) * (offset u : ZMod (3^u.length))
  have h : legal r.val u := by
    unfold legal
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,ZMod.natCast_zmod_val]
    change (a : ZMod (3^u.length)) * r = _
    simp [r,← mul_assoc]
  obtain ⟨z,hz⟩ := (legal_iff _ _).mp h
  have e : digitCode u = r.val :=
    (digitCode_walk _ _ _ hz).trans (Nat.mod_eq_of_lt r.val_lt)
  rw [e]
  exact ⟨z,hz⟩

theorem ball_walk (w : List A.L) : ∃ z, walk (A.ball w) (A.expand w) z :=
  digit_walk (A.expand w)

theorem ball_of_walk (w : List A.L) (y z : ℕ) (h : walk y (A.expand w) z) :
    A.ball w = y % 3^(w.length*A.d) := by
  rw [ball,digitCode_walk _ y z h,A.length]

theorem prefix_mod (u v : List A.L) :
    A.ball u = A.ball (u++v) % 3^(u.length*A.d) := by
  obtain ⟨z,hz⟩ := A.ball_walk (u++v)
  rw [A.expand_add,walkAppend] at hz
  obtain ⟨t,ht,_⟩ := hz
  exact A.ball_of_walk _ _ _ ht

theorem suffix_iff (u v w : List A.L) (h : v.length = w.length) :
    A.ball (u++v) = A.ball (u++w) ↔ A.ball v = A.ball w := by
  obtain ⟨z,hz⟩ := A.ball_walk (u++v)
  obtain ⟨t,ht⟩ := A.ball_walk (u++w)
  have e := A.ball_of_walk _ _ _ hz
  have f := A.ball_of_walk _ _ _ ht
  rw [A.expand_add,walkAppend] at hz ht
  obtain ⟨x,hx,hv⟩ := hz
  obtain ⟨y,hy,hw⟩ := ht
  rw [A.ball_of_walk _ _ _ hv,A.ball_of_walk _ _ _ hw,h]
  have d := digits (A.expand u) _ _ _ _ (w.length*A.d) hx hy
  rw [A.length,← Nat.add_mul] at d
  rw [List.length_append,h] at e
  rw [List.length_append] at f
  unfold Nat.ModEq at d
  rw [← e,← f] at d
  exact d

variable {Ω : Type} [Fintype Ω]

def bill (p : Ω → ℝ) (w : Ω → List A.L) := ∑ x, p x * A.price (w x)
def residue (w : Ω → List A.L) := fun x => A.ball (w x)
def score (p : Ω → ℝ) (w : Ω → List A.L) := cond p w (A.residue w) - A.bill p w

theorem bill_add (p : Ω → ℝ) (u v : Ω → List A.L) :
    A.bill p (fun x => u x ++ v x) = A.bill p u + A.bill p v := by
  simp only [bill,A.price_add,mul_add,sum_add_distrib]

theorem free (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (w : Ω → List A.L) {n : ℕ} (hw : ∀ x, (w x).length = n) :
    ent p w - A.bill p w ≤ ↑(n*A.d)*log 3 := by
  let C := ↑(n*A.d) * log (3:ℝ)
  have m := A.price_mass n (univ.image w) (by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact hw x)
  have t := entropy_cost p hp sp w (fun v => A.price v + C) (univ.image w)
    (fun x _ => mem_image_of_mem w (mem_univ x)) (by
      simp only [neg_add,exp_add,← sum_mul]
      exact (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans_eq
        (by change exp C * exp (-C) = 1; rw [← exp_add]; simp))
  simp only [mul_add,sum_add_distrib,← sum_mul,sp,one_mul] at t
  exact sub_le_iff_le_add'.mpr t

theorem word_bound (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (w : Ω → List A.L) {n : ℕ} (hw : ∀ x, (w x).length = n) :
    A.b * (n + meanCost p (fun x => A.expand (w x))) ≤ A.bill p w ∧
    ent p w ≤ A.bill p w / 2 + (fee (A.b/2)*A.d) * n := by
  have t := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (A.price_lower (w x)) (hp x))
  simp only [hw, mul_add,sum_add_distrib,← sum_mul,sp,one_mul] at t
  have e : (∑ x, p x * (A.b * ((A.expand (w x)).sum : ℝ))) =
      A.b * meanCost p (fun x => A.expand (w x)) := by
    rw [meanCost,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,← mul_add] at t
  change _ ≤ A.bill p w at t
  refine ⟨t,?_⟩
  have b := A.hb
  have h := word_cap (show 0 < A.b/2 by positivity) p hp sp
    (fun x => A.expand (w x)) (n*A.d) (by intro x; rw [A.length,hw])
  rw [← samePartition p w (fun x => A.expand (w x)) (by
    intro x y; exact A.injective.eq_iff.symm),Nat.cast_mul] at h
  linarith only [t,h,mul_nonneg b.le (Nat.cast_nonneg n)]

end Book
end
end FirstHit.Finite
