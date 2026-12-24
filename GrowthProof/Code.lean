import GrowthProof.Finite

namespace FirstHit.Finite
open Real Finset Projection Words
open scoped Classical
noncomputable section

variable {Ω A B : Type} [Fintype Ω]

/-- The entropy bound uses only the labels that have positive mass. -/
theorem entropy_cost (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (f : Ω → A) (c : A → ℝ) (S : Finset A)
    (hs : ∀ x, p x ≠ 0 → f x ∈ S) (hc : ∑ u ∈ S, exp (-c u) ≤ 1) :
    ent p f ≤ ∑ x, p x * c (f x) := by
  have lift (v : A → ℝ) : ∑ u ∈ S, law p f u * v u = ∑ x, p x * v (f x) := by
    unfold law
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases h : p x = 0
    · simp [h]
    · simp [hs x h]
  have m : ∑ u ∈ S, law p f u = 1 := by simpa [sp] using lift (fun _ => 1)
  have e := sum_le_sum (s := S) (fun u _ =>
    Deficit.tangent (law p f u) (exp (-c u)) (obsNonneg p hp _ _) (exp_pos _))
  simp only [log_exp, mul_neg, neg_neg, sum_add_distrib, sum_sub_distrib, m,
    sum_neg_distrib] at e
  rw [lift (fun u => log (law p f u)), lift c] at e
  unfold ent
  rw [sum_neg_distrib]
  linarith only [e,hc]

theorem conditional_code (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (f : Ω → A) (g : Ω → B) (c : A → ℝ) (L : ℝ)
    (bound : ∀ b : B, ∀ S : Finset A,
      (∀ u ∈ S, ∃ x, f x = u ∧ g x = b) → ∑ u ∈ S, exp (-c u) ≤ exp L) :
    cond p f g ≤ L + ∑ x, p x * c (f x) := by
  let := Fintype.ofFinite (Set.range g)
  let G := label g
  have eq : cond p f g = cond p f G :=
    sameCondOn p f g G (by intro x y; exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
  have cv : L + ∑ x, p x * c (f x) = ∑ x, p x * (L + c (f x)) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul,sp,one_mul]
  rw [eq, average p hp,cv, ← average_sum p hp G (fun x => L + c (f x))]
  apply sum_le_sum
  intro b _
  by_cases hb : law p G b = 0
  · simp [hb]
  apply mul_le_mul_of_nonneg_left _ (obsNonneg p hp _ _)
  let S := (univ.filter (fun x => G x = b)).image f
  refine entropy_cost _ (restNonneg p hp G b) (restMass p G b hb) f (fun u => L + c u) S ?_ ?_
  · intro x h
    have z : G x = b := by
      by_contra e
      simp [restricted,e] at h
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,z⟩,rfl⟩
  · have e := bound b.val S (by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact ⟨x,rfl,congrArg Subtype.val (mem_filter.mp hx).2⟩)
    simp_rw [neg_add,exp_add,← mul_sum]
    exact (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans_eq (by rw [← exp_add]; simp)

/-- Tensorization on an arbitrary finite collection of fixed-length lists. -/
theorem list_weight {α : Type} (v : α → ℝ) (P : α → Prop)
    (h : ∀ s : Finset α, (∀ x ∈ s, P x) → ∑ x ∈ s, exp (-v x) ≤ 1)
    (n : ℕ) (S : Finset (List α)) (hs : ∀ w ∈ S, w.length = n ∧ ∀ x ∈ w, P x) :
    ∑ w ∈ S, exp (-(w.map v).sum) ≤ 1 := by
  induction n generalizing S with
  | zero =>
    have sub : S ⊆ {[]} := by
      intro w hw
      simp [(List.length_eq_zero_iff.mp (hs w hw).1)]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (exp_pos _).le)).trans_eq
      (by simp)
  | succ n ih =>
    let T := S.image List.tail
    have t : ∀ w ∈ T, w.length = n ∧ ∀ x ∈ w, P x := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      have e := hs u hu
      cases u with
      | nil => simp at e
      | cons x u => simpa using And.intro (Nat.succ.inj e.1) (fun y hy =>
          e.2 y (List.mem_cons_of_mem _ (show y ∈ u from hy)))
    rw [← sum_fiberwise_of_maps_to (g := List.tail) (t := T)
      (fun _ hw => mem_image_of_mem List.tail hw)]
    apply le_trans _ (ih T t)
    apply sum_le_sum
    intro w hw
    let U := S.filter (fun z => z.tail = w)
    let I := U.biUnion (fun z => z.toFinset)
    have hI (x) (hx : x ∈ I) : P x := by
      obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
      exact (hs z (mem_filter.mp hz).1).2 x (List.mem_toFinset.mp hx)
    have sub : U ⊆ I.image (fun x => x :: w) := by
      intro z hz
      have hz' := mem_filter.mp hz
      have e := (hs z hz'.1).1
      cases z with
      | nil => simp at e
      | cons x z =>
        have u : z = w := hz'.2
        subst z
        exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨x::w,hz,by simp⟩,rfl⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)).trans ?_
    rw [sum_image (by intro x _ y _ e; simpa using e)]
    simp only [List.map_cons,List.sum_cons,neg_add,exp_add,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (h I hI) (exp_pos _).le).trans_eq (one_mul _)

theorem exp_mass {t : ℝ} (ht : 0 < t) (s : Finset ℕ) :
    ∑ x ∈ s, exp (-t * x) ≤ (1 - exp (-t))⁻¹ := by
  have h : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have a := (summable_geometric_of_lt_one (exp_pos _).le h).sum_le_tsum s
    (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (exp_pos _).le h] at a
  simp_rw [mul_comm (-t), exp_natCast_mul]
  exact a

def fee (t : ℝ) := log ((1 - exp (-t))⁻¹)

theorem free_mass {t : ℝ} (ht : 0 < t) (n : ℕ) (S : Finset (List ℕ))
    (hs : ∀ w ∈ S, w.length = n) :
    ∑ w ∈ S, exp (-(t * w.sum + fee t * n)) ≤ 1 := by
  have h : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  let c := fun i : ℕ => t * i + fee t
  have b (s : Finset ℕ) : ∑ x ∈ s, exp (-c x) ≤ 1 := by
    simp only [c,neg_add,exp_add,← sum_mul,← neg_mul]
    exact (mul_le_mul_of_nonneg_right (exp_mass ht s) (exp_pos _).le).trans_eq (by
      rw [exp_neg (fee t),fee,exp_log (inv_pos.mpr h),mul_inv_cancel₀ (inv_pos.mpr h).ne'])
  have e (w : List ℕ) : (w.map c).sum = t*w.sum + fee t*w.length := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.sum_cons,ih,List.sum_cons,List.length_cons]
      simp only [c,Nat.cast_add,Nat.cast_succ]
      ring
  refine Eq.trans_le ?_ (list_weight c (fun _ => True) (fun s _ => b s) n S
    (fun w hw => ⟨hs w hw,fun _ _ => trivial⟩))
  exact sum_congr rfl fun w hw => by rw [e,hs w hw]

def meanCost (p : Ω → ℝ) (w : Ω → List ℕ) : ℝ := ∑ x, p x * (w x).sum

theorem word_cap {t : ℝ} (ht : 0 < t) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (sp : ∑ x, p x = 1) (w : Ω → List ℕ) (n : ℕ) (hw : ∀ x, (w x).length = n) :
    ent p w ≤ t * meanCost p w + fee t * n := by
  have e := entropy_cost p hp sp w (fun z => t * z.sum + fee t * n) (univ.image w)
    (fun x _ => mem_image_of_mem _ (mem_univ _)) (free_mass ht n _ (by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact hw x))
  refine e.trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,sp,one_mul,meanCost]
  rw [mul_sum]
  exact congrArg (· + fee t*n) (sum_congr rfl fun _ _ => by ring)

end
end FirstHit.Finite
