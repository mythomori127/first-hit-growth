import GrowthProof.Rotation
import GrowthProof.Finite

namespace FirstHit.Ternary
open Real Finset Projection Window FirstHit.Finite
open scoped Classical
noncomputable section
variable {X Y A B : Type} [Fintype X] [Fintype Y]

/-- Conditional expectation over two independent samples with the same label. -/
def link (p : X → ℝ) (g : X → A) (x y : X) := p x * restricted p g (g x) y

def E (p : X → ℝ) (g : X → A) (f : X → ℤ) (j : ℕ) :=
  ∑ x, ∑ y, link p g x y * k j (f x - f y)

theorem mass_pos {p : X → ℝ} (hp : ∀ i, 0 < p i) (g : X → A) (x : X) :
    0 < law p g (g x) := by
  unfold law
  exact lt_of_lt_of_le (by simpa using hp x : 0 < if g x = g x then p x else 0)
    (single_le_sum (f := fun i => if g i = g x then p i else 0)
      (fun i _ => by split <;> [exact (hp i).le; exact le_rfl]) (mem_univ x))

private def Q (j : ℕ) (f : X → ℤ) (p q : X → ℝ) :=
  ∑ x, p x * ∑ y, q y * k j (f x - f y)

private def tri {I : Type} (x y : I × Fin 3) : ℝ :=
  if x.1 = y.1 then (if x.2 = y.2 then 1 else -1/2) else 0

private theorem Q_rows {I : Type} [Fintype I] (p : X → ℝ) (j : ℕ) (f : X → ℤ)
    (u : X → I × Fin 3) (h : ∀ x y, p x ≠ 0 → p y ≠ 0 →
      k j (f x-f y) = tri (u x) (u y)) :
    Q j f p p = ∑ i, Chi.k (fun d => law p u (i,d)) := by
  let q := law p u
  calc
    _ = ∑ x, p x * ∑ y, p y * tri (u x) (u y) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : p x = 0
      · simp [hx]
      congr 1
      apply sum_congr rfl
      intro y _
      by_cases hy : p y = 0
      · simp [hy]
      rw [h x y hx hy]
    _ = ∑ x, q x * ∑ y, q y * tri x y := by
      unfold q
      rw [law_expect]
      exact sum_congr rfl fun x _ => by rw [law_expect]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      have t (d : Fin 3) : ∑ y, q y * tri (i,d) y =
          ∑ e : Fin 3, q (i,e) * (if d=e then 1 else -1/2) := by
        rw [Fintype.sum_prod_type,sum_comm]
        simp [tri]
      simp only [t,Chi.fourier_coordinates,Fin.sum_univ_three]
      norm_num [q]
      ring

def digit (j : ℕ) (x : ℤ) : Fin 3 := ⟨(part j 1 x).val,by
  simpa using (part j 1 x).val_lt⟩

theorem digit_iff (j : ℕ) (x y : ℤ) (h : lo j x = lo j y) :
    lo (j+1) x = lo (j+1) y ↔ digit j x = digit j y := by
  rw [splitDigits _ _ _ _ h,Fin.ext_iff]
  exact ⟨fun e => congrArg ZMod.val e,fun e => ZMod.val_injective _ e⟩

private theorem tri_eq {I : Type} (j : ℕ) (x y : ℤ) (b c : I)
    (e : lo j x = lo j y ↔ b = c) :
    k j (x-y) = tri (b,digit j x) (c,digit j y) := by
  have h (s : ℕ) : (3:ℤ)^s ∣ x-y ↔ lo s x = lo s y := by
    rw [lo_iff,Int.modEq_comm,Int.modEq_iff_dvd]
  by_cases t : lo j x = lo j y
  · simp only [k,tri,h,digit_iff j x y t,t,e.mp t,ite_true]
  · have u : lo (j+1) x ≠ lo (j+1) y := fun z => t (truncate j 1 x y z)
    simp [k,tri,h,t,u,mt e.mpr t]

private theorem Q_pos (j : ℕ) (f : X → ℤ) (q : X → ℝ) : 0 ≤ Q j f q q := by
  rw [Q_rows q j f (fun x => (lo j (f x),digit j (f x)))
    (fun x y _ _ => tri_eq j (f x) (f y) _ _ Iff.rfl)]
  exact sum_nonneg fun _ _ => Chi.k_nonneg _

private theorem Q_symm (j : ℕ) (f : X → ℤ) (p q : X → ℝ) : Q j f p q = Q j f q p := by
  unfold Q
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have z : k j (f y-f x) = k j (f x-f y) := by
    rw [← neg_sub (f x) (f y)]
    simp only [k,dvd_neg]
  rw [z,mul_left_comm]

private theorem contract (p : X → ℝ) (hp : ∀ i, 0 < p i)
    (g : X → A) (H : X → X → ℝ) (hg : ∀ x y, g x = g y → H x y = H y y) :
    (∑ x, p x * ∑ y, restricted p g (g x) y * H x y) = ∑ y, p y * H y y := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ x, restricted p g (g y) x * (p y * H y y) := by
      apply sum_congr rfl
      intro x _
      by_cases e : g x = g y
      · simp only [restricted,e,hg x y e,ite_true]
        ring
      · simp [restricted,e,Ne.symm e]
    _ = _ := by rw [← sum_mul,restMass _ _ _ (mass_pos hp g y).ne',one_mul]

private theorem cross (p : X → ℝ) (hp : ∀ x, 0 < p x) (g : X → A) (h : X → B)
    (le : ∀ x y, h x = h y → g x = g y) (f : X → ℤ) (j : ℕ) :
    (∑ x, p x * Q j f (restricted p h (h x)) (restricted p g (g x))) = E p g f j := by
  let H := fun x y => ∑ z, restricted p g (g x) z * k j (f y-f z)
  rw [show E p g f j = ∑ x, p x * H x x by simp only [E,H,link,mul_sum,mul_assoc]]
  exact contract p hp h H (fun x y e => by unfold H; rw [le x y e])

theorem E_pos (p : X → ℝ) (hp : ∀ x, 0 < p x) (g : X → A) (f : X → ℤ) (j : ℕ) :
    0 ≤ E p g f j := by
  rw [← cross p hp g g (fun _ _ e => e)]
  exact sum_nonneg fun x _ => mul_nonneg (hp x).le (Q_pos _ _ _)

theorem E_refine (p : X → ℝ) (hp : ∀ x, 0 < p x) (g : X → A) (h : X → B)
    (le : ∀ x y, h x = h y → g x = g y) (f : X → ℤ) (j : ℕ) :
    E p g f j ≤ E p h f j := by
  let u x := restricted p g (g x)
  let v x := restricted p h (h x)
  have b (x : X) : 2 * Q j f (v x) (u x) ≤ Q j f (v x) (v x) + Q j f (u x) (u x) := by
    have t := Q_pos j f (fun i => v x i - u x i)
    have d := Q_symm j f (v x) (u x)
    unfold Q at *
    simp only [sub_mul,sum_sub_distrib,mul_sub] at t
    linarith only [t,d]
  have t := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (b x) (hp x).le
  simp only [mul_left_comm (p _) (2:ℝ),← mul_sum,mul_add,sum_add_distrib] at t
  unfold u v at t
  rw [cross p hp g h le,cross p hp h h (fun _ _ e => e),
    cross p hp g g (fun _ _ e => e)] at t
  linarith

theorem E_congr (p : X → ℝ) (g : X → A) (f t : X → ℤ) (i j : ℕ)
    (e : ∀ x y, g x = g y → k i (f x-f y) = k j (t x-t y)) :
    E p g f i = E p g t j := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases s : g x = g y
  · rw [e x y s]
  simp [link,restricted,Ne.symm s]

theorem E_equiv (p : X → ℝ) (e : Y ≃ X) (g : X → A) (f : X → ℤ) (j : ℕ) :
    E p g f j = E (p ∘ e) (g ∘ e) (f ∘ e) j := by
  have t (a : A) : law (p ∘ e) (g ∘ e) a = law p g a :=
    Equiv.sum_comp e (fun x => if g x = a then p x else 0)
  unfold E link restricted
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp e]
  simp only [Function.comp_apply,t]

theorem link_prod (p : X → ℝ) (q : Y → ℝ) (g : X → A) (h : Y → B) (x y : X × Y) :
    link (fun z : X × Y => p z.1 * q z.2) (fun z => (g z.1,h z.2)) x y =
      link p g x.1 y.1 * link q h x.2 y.2 := by
  have t : law (fun z : X × Y => p z.1*q z.2) (fun z => (g z.1,h z.2)) (g x.1,h x.2) =
      law p g (g x.1) * law q h (h x.2) := by
    unfold law
    rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases a : g i = g x.1 <;> by_cases b : h j = h x.2 <;> simp [a,b]
  unfold link restricted
  rw [t]
  by_cases a : g y.1 = g x.1 <;> by_cases b : h y.2 = h x.2 <;>
    simp [a,b,div_eq_mul_inv]
  ring

theorem E_split (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (q : Y → ℝ) (g : Y → A) (f : X → Y → ℤ) (j : ℕ) :
    E (fun z : X × Y => p z.1*q z.2) (fun z => (z.1,g z.2)) (fun z => f z.1 z.2) j =
      ∑ x, p x * E q g (f x) j := by
  have z (x y : X) : link p id x y = if y=x then p x else 0 := by
    by_cases h : y = x
    · simp [link,restricted,law,h,(hp x).ne']
    · simp [link,restricted,h]
  unfold E
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type,sum_eq_single x]
  · rw [mul_sum]
    apply sum_congr rfl
    intro t _
    erw [link_prod p q id g,z,ite_eq_left rfl,mul_assoc]
  · intro t _ ht
    apply sum_eq_zero
    intro v _
    erw [link_prod p q id g,z,ite_eq_right ht,zero_mul,zero_mul]
  · simp


def block (f : X → ℤ) (i a : ℕ) (x : X) :=
  (part i a (f x),digit (i+a) (f x))

def side (g : X → A) (f : X → ℤ) (i : ℕ) (x : X) := (lo i (f x),g x)

theorem E_rows [Fintype A] (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (g : X → A) (f : X → ℤ) (i a : ℕ) :
    E p (side g f i) f (i+a) = ∑ b, law p (side g f i) b *
      Budget.energy (law (restricted p (side g f i) b) (block f i a)) := by
  let u := side g f i
  rw [← cross p hp (side g f i) (side g f i) (fun _ _ e => e),law_expect]
  apply sum_congr rfl
  intro x _
  let q := restricted p u (u x)
  let r := law q (block f i a)
  have rn : ∀ z, 0 ≤ r z := obsNonneg _ (restNonneg p (fun i => (hp i).le) _ _) _
  have e (z : X) (hz : q z ≠ 0) : u z = u x := by
    by_contra h
    exact hz (ite_eq_right h)
  have k' (z t : X) (hz : q z ≠ 0) (ht : q t ≠ 0) :
      k (i+a) (f z - f t) = tri (block f i a z) (block f i a t) :=
    tri_eq _ _ _ _ _ (splitDigits i a _ _ (congrArg Prod.fst ((e z hz).trans (e t ht).symm)))
  change p x * Q (i+a) f q q = p x * Budget.energy r
  rw [Q_rows q _ _ _ k']
  congr 1
  apply sum_congr rfl
  intro b _
  let m := Mix.marg1 r b
  change Chi.k (fun d => r (b,d)) = m^2 * Chi.k (fun d => r (b,d) / m)
  by_cases h : m = 0
  · have zero (d : Fin 3) : r (b,d) = 0 :=
      le_antisymm ((single_le_sum (f := fun j => r (b,j))
        (fun _ _ => rn _) (mem_univ d)).trans_eq h) (rn _)
    simp [Chi.fourier_coordinates,zero,h]
  rw [Chi.fourier_coordinates,Chi.fourier_coordinates]
  field_simp

end
end FirstHit.Ternary
