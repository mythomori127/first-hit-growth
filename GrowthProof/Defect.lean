import GrowthProof.Energy

namespace FirstHit.Ternary
open Real Finset Projection Window FirstHit.Finite
open scoped Classical
noncomputable section

def pen (u x : ℝ) := x*(log x-log u)+u-x

theorem pen_nonneg {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) : 0 ≤ pen u x := by
  rcases hx.eq_or_lt with h|h
  · simp [pen,← h,hu.le]
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu h)) h.le
  rw [log_div hu.ne' h.ne',mul_sub x (u/x) 1,mul_div_cancel₀ _ h.ne'] at b
  unfold pen
  linarith only [b]

theorem pen_half {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) : u/2 - x ≤ pen u x := by
  have h := pen_nonneg (half_pos hu) hx
  unfold pen at *
  rw [log_div hu.ne' (by norm_num)] at h
  have t := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_left t hx]

variable {X A : Type} [Fintype X]

/-- A small parent is charged against the information deficit of the parent
distribution. This avoids any lower bound on the individual transition masses. -/
private theorem charge (r : X × Fin 3 → ℝ) (hr : ∀ z, 0 ≤ r z)
    (sr : ∑ z, r z = 1) {a : ℕ} (card : Fintype.card X = 3^a)
    (lam : ℝ) (hl : 0 < lam) (h1 : lam ≤ 1) :
    log 3 - (Mix.H r - Mix.H (Mix.marg1 r)) ≤
      (16 * (3:ℝ)^a/lam) * Budget.energy r +
      lam * (a*log 3 - Mix.H (Mix.marg1 r)) := by
  let u : ℝ := (3^a)⁻¹
  let w := Mix.marg1 r
  let C : ℝ := 16 * 3^a/lam
  have hu : 0 < u := by unfold u; positivity
  have sw : ∑ b, w b = 1 := Mix.marg1_sum _ sr
  have p : ∑ b, pen u (w b) = a*log 3 - Mix.H w := by
    unfold pen Mix.H
    simp only [mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,sum_neg_distrib,
      sum_const,card_univ,card,nsmul_eq_mul,sw]
    unfold u
    rw [log_inv,log_pow,Nat.cast_pow,Nat.cast_ofNat,mul_inv_cancel₀ (by positivity)]
    ring
  have one (b : X) : w b*(log 3 - Mix.H (Mix.rowLaw r b)) ≤
      C * (w b ^ 2 * Chi.k (Mix.rowLaw r b)) + lam * pen u (w b) := by
    have hb : 0 ≤ w b := Mix.marg1_nonneg _ hr _
    have he := pen_nonneg hu hb
    have hn := Chi.k_nonneg (Mix.rowLaw r b)
    have hc : 0 ≤ C := by unfold C; positivity
    by_cases hz : w b = 0
    · rw [hz,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_add]
      exact mul_nonneg hl.le (pen_nonneg hu le_rfl)
    have sm : ∑ j, Mix.rowLaw r b j = 1 := by
      unfold Mix.rowLaw
      rw [← sum_div]
      exact div_self hz
    have nn := Mix.rowLaw_nonneg r hr b
    have h := Chi.digitDeficit _ nn sm
    change log 3 - Mix.H (Mix.rowLaw r b) ≤ _ at h
    refine (mul_le_mul_of_nonneg_left h hb).trans ?_
    by_cases small : w b ≤ lam*u/8
    · have a' := mul_le_mul_of_nonneg_left (pen_half hu hb) hl.le
      have b' := mul_le_mul_of_nonneg_left (Budget.digitBound _ nn sm) hb
      linarith only [a',b',small,hb,mul_le_mul_of_nonneg_right h1 hb,
        mul_nonneg hc (mul_nonneg (sq_nonneg (w b)) hn)]
    · have b' : 2 ≤ C * w b := by
        unfold u at small
        unfold C
        push Not at small
        field_simp at small ⊢
        linarith only [small]
      have h' := mul_le_mul_of_nonneg_right b' (mul_nonneg hb hn)
      linarith only [h',mul_nonneg hl.le he]
  have s := sum_le_sum (s := univ) (fun b _ => one b)
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sw,one_mul,p] at s
  rw [Mix.jointEntropy r hr,add_sub_cancel_left]
  rw [mul_sub lam]
  exact s

def D (p : X → ℝ) (g : X → A) (f : X → ℤ) (i : ℕ) :=
  i * log 3 - cond p (fun x => lo i (f x)) g

private theorem deficit_increment (p : X → ℝ) (g : X → A) (f : X → ℤ) (i a : ℕ) :
    D p g f (i+a) - D p g f i =
      a * log 3 - cond p (fun x => part i a (f x)) (side g f i) := by
  have e : ent p (side g f (i+a)) =
      ent p (fun x => (part i a (f x),side g f i x)) := by
    apply samePartition
    intro x y
    simp only [side,Prod.mk.injEq]
    constructor
    · rintro ⟨h,hg⟩
      have h' := truncate _ _ _ _ h
      exact ⟨(splitDigits _ _ _ _ h').mp h,h',hg⟩
    · rintro ⟨h,u,v⟩
      exact ⟨(splitDigits _ _ _ _ u).mpr h,v⟩
  unfold D Projection.cond
  unfold side at *
  rw [e,Nat.cast_add]
  ring

theorem D_mono (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (g : X → A) (f : X → ℤ) : Monotone (D p g f) := by
  intro i j hij
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [← sub_nonneg,deficit_increment,sub_nonneg]
  refine (cond_le p hp sp _ _).trans ?_
  rw [ent_eq_H]
  have t := H_cap (law p (fun x => part i a (f x))) (obsNonneg p hp _)
    ((obsMass _ _).trans sp) (ZMod.card _) (by positivity)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow] using t

theorem D_zero (p : X → ℝ) (g : X → A) (f : X → ℤ) : D p g f 0 = 0 := by
  have h (x y : X) : lo 0 (f x) = lo 0 (f y) := by rw [lo_iff,pow_zero]; exact Int.modEq_one
  unfold D Projection.cond
  rw [samePartition p (fun x => (lo 0 (f x),g x)) g
    (fun x y => by simp only [Prod.mk.injEq,h x y,true_and])]
  simp

theorem window_defect [Fintype A] (p : X → ℝ) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (g : X → A) (f : X → ℤ) (i a : ℕ) (lam : ℝ) (hl : 0 < lam) (h1 : lam ≤ 1) :
    let J := E p (side g f i) f (i+a)
    let d := D p g f
    ((a+1:ℕ):ℝ)*log 3*J - log 6 ≤ d (i+(a+1)) - d i ∧
    d (i+a+1) - d (i+a) ≤ (16*3^a/lam) * J + lam*(d (i+a)-d i) := by
  intro J d
  let c := side g f i
  let r := fun b => law (restricted p c b) (block f i a)
  let v := law p c
  have hn := fun x => (hp x).le
  have sn : ∑ b,v b = 1 := (obsMass _ _).trans sp
  have vp := obsNonneg _ hn c
  have t : d (i+a+1) - d i = ((a+1:ℕ):ℝ)*log 3 - ∑ b,v b*Mix.H (r b) := by
    have e : cond p (fun x => part i (a+1) (f x)) c = cond p (block f i a) c := by
      apply Window.sameCond
      intro x y h
      have h' : lo i (f x) = lo i (f y) := congrArg Prod.fst h
      rw [← splitDigits i (a+1) _ _ h',← Nat.add_assoc]
      simp only [block,Prod.mk.injEq,← splitDigits i a _ _ h']
      exact ⟨fun u => by
        have z := truncate (i+a) 1 _ _ u
        exact ⟨z,(digit_iff _ _ _ z).mp u⟩,fun u => (digit_iff _ _ _ u.1).mpr u.2⟩
    unfold d
    rw [Nat.add_assoc i a 1,deficit_increment,e,condAverage p hn]
  have t' : d (i+a)-d i = a*log 3 - ∑ b,v b*Mix.H (Mix.marg1 (r b)) := by
    unfold d r block
    simp only [fstLaw]
    rw [deficit_increment,condAverage p hn]
  have ej : J = ∑ b,v b*Budget.energy (r b) := E_rows p hp g f i a
  have aa : ∀ b, 0 ≤ v b := vp
  have base (b) : ∀ z, 0 ≤ r b z := obsNonneg _ (restNonneg p hn c b) _
  have prob (b) (hb : v b ≠ 0) : ∑ z, r b z = 1 :=
    (obsMass _ _).trans (restMass p c b hb)
  have card : Fintype.card (ZMod (3^a)) = 3^a := ZMod.card _
  constructor
  · have e (b) : v b * Mix.H (r b) ≤ v b *
        (log 6+(1-Budget.energy (r b))*(((a+1:ℕ):ℝ)*log 3)) := by
      by_cases hb : v b = 0
      · simp [hb]
      exact mul_le_mul_of_nonneg_left (Budget.blockBound (a+1)
        (by rw [Fintype.card_prod,card,Fintype.card_fin,pow_succ])
        (r b) (base b) (prob b hb)) (aa b)
    have u := sum_le_sum (s := univ) (fun b _ => e b)
    simp only [mul_add,← mul_assoc,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,sn] at u
    rw [← Nat.add_assoc i a 1,ej]
    linarith only [u,t]
  · let C := 16 * (3:ℝ)^a/lam
    have e (b) : v b * (log 3 - (Mix.H (r b)-Mix.H (Mix.marg1 (r b)))) ≤
        v b * (C*Budget.energy (r b)+lam*(a*log 3-Mix.H (Mix.marg1 (r b)))) := by
      by_cases hb : v b = 0
      · simp [hb]
      exact mul_le_mul_of_nonneg_left (charge (r b) (base b) (prob b hb) card lam hl h1) (aa b)
    have u := sum_le_sum (s := univ) (fun b _ => e b)
    simp only [mul_add,mul_sub,mul_left_comm (v _) C,mul_left_comm (v _) lam,
      sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sn] at u
    unfold C at u
    rw [ej]
    rw [Nat.cast_succ] at t
    linarith only [u,t,t',congrArg (lam * ·) t']

end
end FirstHit.Ternary
