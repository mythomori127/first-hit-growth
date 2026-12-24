import GrowthProof.Book

namespace FirstHit.Finite.Book
open Real Finset Projection Words Filter Topology
open scoped Classical
noncomputable section

variable (A : Book) {Ω : Type} [Fintype Ω]

def join (u v : Ω → List A.L) := fun x => u x ++ v x

theorem joined (p : Ω → ℝ) (u v : Ω → List A.L)
    {n : ℕ} (hu : ∀ x, (u x).length = n) :
    ent p (A.join u v) = ent p u + cond p v u := by
  rw [← ent_chain]
  apply samePartition
  intro x y
  rw [Prod.mk.injEq]
  constructor
  · intro e
    have t := congrArg (List.take n) e
    unfold join at e t
    rw [List.take_left' (hu x),List.take_left' (hu y)] at t
    rw [t] at e
    exact ⟨t,List.append_cancel_left e⟩
  · exact fun e => congrArg₂ (· ++ ·) e.1 e.2

theorem residue_chain (p : Ω → ℝ) (w : Ω → List A.L) :
    cond p w (A.residue w) = ent p w - ent p (A.residue w) :=
  determined p _ _ fun _ _ e => congrArg A.ball e

omit [Fintype Ω] in
theorem left_low (u v : Ω → List A.L) {n : ℕ} (hu : ∀ x, (u x).length = n)
    (x : Ω) : A.residue u x = A.residue (A.join u v) x % 3^(n*A.d) := by
  simpa only [residue,join,hu x] using A.prefix_mod (u x) (v x)

omit [Fintype Ω] in
theorem left_det (u v : Ω → List A.L) {n : ℕ} (hu : ∀ x, (u x).length = n)
    (x y : Ω) (h : A.residue (A.join u v) x = A.residue (A.join u v) y) :
    A.residue u x = A.residue u y := by
  rw [A.left_low u v hu x,A.left_low u v hu y,h]

theorem right_entropy (p : Ω → ℝ) (u v : Ω → List A.L) {m : ℕ}
    (hv : ∀ x, (v x).length = m) :
    cond p (A.residue (A.join u v)) u = cond p (A.residue v) u := by
  apply Window.sameCond
  intro x y h
  unfold residue join
  rw [h]
  exact A.suffix_iff _ _ _ ((hv x).trans (hv y).symm)

theorem cond_swap (p : Ω → ℝ) {α β : Type} (f : Ω → α) (g : Ω → β) :
    ent p f + cond p g f = ent p g + cond p f g := by
  rw [← ent_chain,← ent_chain]
  exact samePartition p _ _ (fun x y => by simp only [Prod.mk.injEq,and_comm])

theorem inside (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (u v : Ω → List A.L) {m : ℕ}
    (hv : ∀ x, (v x).length = m) :
    cond p v u - cond p (A.residue (A.join u v)) u - A.bill p v ≤ A.score p v := by
  have e := chain p (A.residue v) v u
  rw [Window.sameCond p u (fun x => (A.residue v x,v x)) v
    (by intro x y _; exact ⟨fun h => congrArg Prod.snd h,
      fun h => Prod.ext (congrArg A.ball h) h⟩)] at e
  rw [A.right_entropy p u v hv,score]
  have t := refineAny p hp v (A.residue v) (fun x => (A.residue v x,u x))
    (fun _ _ h => congrArg Prod.fst h)
  linarith only [t,e]

/-- The slack in splitting one score pays for all dependence on the unread digits. -/
theorem split_score (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (u v : Ω → List A.L) {n m : ℕ} (hu : ∀ x, (u x).length = n)
    (hv : ∀ x, (v x).length = m) :
    A.score p (A.join u v) + loss p u (A.residue (A.join u v)) (A.residue u) ≤
      A.score p u + A.score p v := by
  have q := A.inside p hp u v hv
  have e := cond_swap p u (A.residue (A.join u v))
  have t : A.bill p (A.join u v) = A.bill p u + A.bill p v := A.bill_add _ _ _
  rw [score,A.residue_chain,A.joined p u v hu,t,loss,score]
  linarith only [e,q]

def value (s : ℝ) (p : Ω → ℝ) (w : Ω → List A.L) :=
  A.score p w + s * ent p w

theorem split_value (s : ℝ) (hs : 0 ≤ s) (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (u v : Ω → List A.L) {n m : ℕ} (hu : ∀ x, (u x).length = n)
    (hv : ∀ x, (v x).length = m) :
    A.value s p (A.join u v) ≤ A.value s p u + A.value s p v := by
  have l : 0 ≤ loss p u (A.residue (A.join u v)) (A.residue u) :=
    sub_nonneg.mpr (refineAny p hp _ _ _ (A.left_det u v hu))
  have e := mul_le_mul_of_nonneg_left (cond_le p hp sp v u) hs
  unfold value
  rw [A.joined p u v hu]
  linarith only [e,l,A.split_score p hp u v hu hv]

def values (s : ℝ) (n : ℕ) : Set ℝ :=
  {r | r = 0 ∨ ∃ (X : Type) (f : Fintype X), letI := f
      ∃ (p : X → ℝ) (w : X → List A.L),
        (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, (w x).length = n) ∧ A.value s p w = r}

def best (s : ℝ) (n : ℕ) := sSup (A.values s n)

theorem bounded {s : ℝ} (hs' : s ≤ 1) (n : ℕ) :
    BddAbove (A.values s n) := by
  refine ⟨max 0 (2*(fee (A.b/2)*A.d)*n),?_⟩
  rintro r (rfl|⟨X,f,p,w,hp,sp,hw,rfl⟩)
  · exact le_max_left _ _
  let := f
  apply le_max_of_le_right
  have t := (A.word_bound p hp sp w hw).2
  have z : 0 ≤ ent p w := (cond_nonneg p hp w w).trans (cond_le p hp sp w w)
  rw [value,score]
  linarith only [t,cond_le p hp sp w (A.residue w),mul_le_mul_of_nonneg_right hs' z]

theorem best_nonneg {s : ℝ} (hs' : s ≤ 1) (n : ℕ) :
    0 ≤ A.best s n := le_csSup (A.bounded hs' n) (Or.inl rfl)

theorem le_best {s : ℝ} (hs' : s ≤ 1)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (w : Ω → List A.L) {n : ℕ} (hw : ∀ x, (w x).length = n) :
    A.value s p w ≤ A.best s n :=
  le_csSup (A.bounded hs' n) (Or.inr ⟨Ω,inferInstance,p,w,hp,sp,hw,rfl⟩)

theorem score_le (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (w : Ω → List A.L) {n : ℕ} (hw : ∀ x, (w x).length = n) :
    A.score p w ≤ A.best 0 n := by
  simpa only [value,zero_mul,add_zero] using A.le_best zero_le_one p hp sp w hw

theorem subadd {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : Subadditive (A.best s) := by
  intro n m
  apply csSup_le (show (A.values s (n+m)).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro r (rfl|⟨X,f,p,w,hp,sp,hw,rfl⟩)
  · exact add_nonneg (A.best_nonneg hs' _) (A.best_nonneg hs' _)
  let := f
  let u := fun x => (w x).take n
  let v := fun x => (w x).drop n
  have hu (x) : (u x).length = n := by simp [u,hw]
  have hv (x) : (v x).length = m := by simp [v,hw]
  have join' : A.join u v = w := by funext x; simp [join,u,v]
  rw [← join']
  exact (A.split_value s hs p hp sp u v hu hv).trans
    (add_le_add (A.le_best hs' p hp sp _ hu) (A.le_best hs' p hp sp _ hv))

theorem limits {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ n : ℕ, c*n ≤ A.best s n) ∧
      Tendsto (fun n : ℕ => A.best s n / n) atTop (𝓝 c) := by
  have h := A.subadd hs hs'
  have p : ∀ n : ℕ, 0 ≤ A.best s n / n :=
    fun n => div_nonneg (A.best_nonneg hs' n) (Nat.cast_nonneg n)
  have b : BddBelow (Set.range (fun n : ℕ => A.best s n / n)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact p n
  have t := h.tendsto_lim b
  refine ⟨h.lim,ge_of_tendsto t (Eventually.of_forall p),?_,t⟩
  intro n
  by_cases hn : n = 0
  · subst n; simpa using A.best_nonneg hs' 0
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp (h.lim_le_div b hn)

theorem monotone_best {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    A.best 0 n ≤ A.best s n := by
  apply csSup_le (show (A.values 0 n).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro r (rfl|⟨X,f,p,w,hp,sp,hw,rfl⟩)
  · exact A.best_nonneg hs' _
  let := f
  have z : 0 ≤ ent p w := (cond_nonneg p hp w w).trans (cond_le p hp sp w w)
  refine le_trans ?_ (A.le_best hs' p hp sp w hw)
  rw [value,value,zero_mul]
  exact add_le_add (le_refl _) (mul_nonneg hs z)

end
end FirstHit.Finite.Book
