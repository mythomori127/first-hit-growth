import FirstHit

namespace FirstHit.Ternary
open Finset
open scoped Classical
noncomputable section

def period (a : ℕ) := 2*3^a

theorem period_pos (a : ℕ) : 0 < period a := by unfold period; positivity

theorem period_step (a : ℕ) : period (a+1) = period a + period a + period a := by
  unfold period
  rw [pow_succ]
  ring

private theorem lift (a : ℕ) :
    ∃ z : ℤ, (2:ℤ)^period a = 1 + 3^(a+1)*(1+3*z) := by
  induction a with
  | zero => exact ⟨0,by norm_num [period]⟩
  | succ a ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+3^a*(1+3*z)^2 + (3^a)^2*(1+3*z)^3,?_⟩
    rw [period_step,pow_add,pow_add,h,pow_succ (3:ℤ) (a+1),pow_succ (3:ℤ) a]
    ring

theorem period_mod (a : ℕ) : (2:ℤ)^period a ≡ 1 [ZMOD 3^(a+1)] := by
  obtain ⟨z,h⟩ := lift a
  rw [h]
  exact Int.modEq_add_fac_self

/-- The three lifts of a unit have coordinates x, x+p*x and x+2*p*x. -/
private theorem three (a : ℕ) (x : ℤ) :
    let p := (3:ℤ)^(a+1)
    let T := (2:ℤ)^period a
    T*x ≡ x+p*x [ZMOD p*3] ∧ T*T*x ≡ x+p*(2*x) [ZMOD p*3] := by
  intro p T
  obtain ⟨z,h⟩ := lift a
  have he : T = 1 + p*(1+3*z) := h
  rw [he]
  constructor
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-z*x,by ring⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-2*z*x-3^a*(1+3*z)^2*x,?_⟩
    unfold p
    rw [pow_succ]
    ring

theorem cover (a : ℕ) (x y : ℤ) (hx : ¬ (3:ℤ) ∣ x) (hy : ¬ (3:ℤ) ∣ y) :
    ∃ j < period a, 2^j*x ≡ y [ZMOD 3^(a+1)] := by
  induction a with
  | zero =>
    by_cases h : x % 3 = y % 3
    · exact ⟨0,by decide,by simpa [Int.ModEq] using h⟩
    · exact ⟨1,by decide,by simp only [pow_one,Int.ModEq]; omega⟩
  | succ a ih =>
    obtain ⟨j,hj,h⟩ := ih
    let p := (3:ℤ)^(a+1)
    let u := (2:ℤ)^j*x
    have hu : ¬ (3:ℤ) ∣ u := fun t =>
      hy ((h.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a))).dvd_iff.mp t)
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h
    change y = u + p*k at hk
    have A := three a u
    dsimp only at A
    rw [period_step,pow_succ,hk]
    have r : 0 ≡ k [ZMOD 3] ∨ u ≡ k [ZMOD 3] ∨ 2*u ≡ k [ZMOD 3] := by
      unfold Int.ModEq
      omega
    rcases r with r|r|r
    · refine ⟨j,by omega,?_⟩
      have e := (Int.ModEq.mul_left' (c := p) r).add_left u
      simpa only [mul_zero,add_zero] using e
    · refine ⟨period a+j,by omega,?_⟩
      rw [pow_add (2:ℤ),mul_assoc]
      exact A.1.trans ((Int.ModEq.mul_left' (c := p) r).add_left u)
    · refine ⟨period a+period a+j,by omega,?_⟩
      rw [pow_add (2:ℤ),pow_add (2:ℤ),mul_assoc (2^period a*2^period a : ℤ)]
      exact A.2.trans ((Int.ModEq.mul_left' (c := p) r).add_left u)

/-- Normalized primitive character sum at conductor 3^(a+1). -/
def k (a : ℕ) (x : ℤ) : ℝ :=
  if (3:ℤ)^(a+1) ∣ x then 1 else if (3:ℤ)^a ∣ x then -1/2 else 0

theorem k_congr {a : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD 3^(a+1)]) : k a x = k a y := by
  unfold k
  simp only [h.dvd_iff,(h.of_dvd (pow_dvd_pow 3 (Nat.le_succ a))).dvd_iff]

theorem k_scale (a b : ℕ) (x : ℤ) : k (b+a) (3^b*x) = k a x := by
  unfold k
  rw [Nat.add_assoc,pow_add (3:ℤ) b (a+1),pow_add (3:ℤ) b a]
  simp only [mul_dvd_mul_iff_left (show (3:ℤ)^b ≠ 0 by positivity)]

theorem k_unit (a n : ℕ) (x : ℤ) : k a (2^n*x) = k a x := by
  have e (m : ℕ) : (3:ℤ)^m ∣ 2^n*x ↔ (3:ℤ)^m ∣ x := by
    have c : IsCoprime ((3:ℤ)^m) ((2:ℤ)^n) := by
      apply IsCoprime.pow
      exact ⟨1,-1,by norm_num⟩
    exact ⟨c.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  simp only [k,e]

theorem k_zero (x : ℤ) : k 0 x = if 3 ∣ x then 1 else -1/2 := by
  simp [k]

private theorem cancel (a : ℕ) (x y : ℤ) (hx : ¬ (3:ℤ) ∣ x) :
    let T := (2:ℤ)^period a
    k (a+1) (x+y) + k (a+1) (T*x+y) + k (a+1) (T*T*x+y) = 0 := by
  intro T
  let p := (3:ℤ)^(a+1)
  have h := three a x
  have h₁ : k (a+1) (T*x+y) = k (a+1) (x+y+p*x) := by
    apply k_congr
    rw [pow_succ,show x+y+p*x = x+p*x+y by ring]
    exact h.1.add_right y
  have h₂ : k (a+1) (T*T*x+y) = k (a+1) (x+y+p*(2*x)) := by
    apply k_congr
    rw [pow_succ,show x+y+p*(2*x) = x+p*(2*x)+y by ring]
    exact h.2.add_right y
  rw [h₁,h₂]
  by_cases hp : p ∣ x+y
  · obtain ⟨t,ht⟩ := hp
    rw [ht,← mul_add,← mul_add]
    have e (z : ℤ) : k (a+1) (p*z) = if 3 ∣ z then 1 else -1/2 :=
      (k_scale 0 (a+1) z).trans (k_zero z)
    simp only [e]
    have casesX : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases casesX with hx0|hx0|hx0 <;> split_ifs <;> norm_num <;> omega
  · have e (z : ℤ) (hz : ¬ p ∣ z) : k (a+1) z = 0 := by
      have u : ¬ (3:ℤ)^(a+1+1) ∣ z :=
        fun v => hz ((pow_dvd_pow _ (Nat.le_succ _)).trans v)
      unfold k
      rw [ite_eq_right u,ite_eq_right hz]
    rw [e _ hp,e _ (fun t => hp ((dvd_add_left (dvd_mul_right p x)).mp t)),
      e _ (fun t => hp ((dvd_add_left (dvd_mul_right p (2*x))).mp t)),add_zero,add_zero]

theorem rotate (a : ℕ) (x y : ℤ) :
    (∑ j ∈ range (period a), k a (2^j*x+y)) = (period a:ℝ) * (k a x * k a y) := by
  induction a generalizing x y with
  | zero =>
    simp only [period,pow_zero,mul_one,sum_range_succ,sum_range_zero,zero_add,
      k_zero,pow_one]
    push_cast
    have casesX : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases casesX with hx0|hx0|hx0 <;> split_ifs <;> norm_num <;> omega
  | succ a ih =>
    have e : (∑ j ∈ range (period (a+1)), k (a+1) (2^j*x+y)) =
        ∑ j ∈ range (period a), (k (a+1) (2^j*x+y) +
          k (a+1) (2^period a*(2^j*x)+y) +
          k (a+1) (2^period a*2^period a*(2^j*x)+y)) := by
      rw [period_step,sum_range_add,sum_range_add]
      simp only [pow_add,mul_assoc,sum_add_distrib]
    by_cases hx : (3:ℤ) ∣ x
    · obtain ⟨u,rfl⟩ := hx
      by_cases hy : (3:ℤ) ∣ y
      · obtain ⟨v,rfl⟩ := hy
        have sc (z : ℤ) : k (a+1) (3*z) = k a z := by
          simpa only [pow_one,Nat.add_comm 1] using k_scale a 1 z
        have t (j : ℕ) : k (a+1) (2^j*(3*u)+3*v) = k a (2^j*u+v) := by
          rw [show 2^j*(3*u)+3*v = 3*(2^j*u+v) by ring,sc]
        simp_rw [t,sc,period_step,sum_range_add]
        have shift (j : ℕ) : k a (2^(period a+j)*u+v) = k a (2^j*u+v) := by
          apply k_congr
          rw [pow_add (2:ℤ)]
          simpa using (((period_mod a).mul_right ((2:ℤ)^j)).mul_right u).add_right v
        simp_rw [Nat.add_assoc (period a) (period a),shift,ih]
        push_cast
        ring
      · have nn (z : ℤ) (hz : ¬ (3:ℤ) ∣ z) : k (a+1) z = 0 := by
          have t : ¬ (3:ℤ)^(a+1) ∣ z := fun h =>
            hz ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)
          have s : ¬ (3:ℤ)^(a+1+1) ∣ z := fun h =>
            hz ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)
          simp [k,t,s]
        rw [nn y hy,mul_zero,mul_zero]
        apply sum_eq_zero
        intro j _
        exact nn _ fun t => hy ((dvd_add_right
          (dvd_mul_of_dvd_right (dvd_mul_right 3 u) ((2:ℤ)^j))).mp t)
    · have z : k (a+1) x = 0 := by
        unfold k
        split_ifs with h h'
        · exact (hx ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)).elim
        · exact (hx ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h')).elim
        · rfl
      rw [e,z,zero_mul,mul_zero]
      apply sum_eq_zero
      intro j _
      apply cancel a (2^j*x) y
      have c : IsCoprime (3:ℤ) ((2:ℤ)^j) :=
        (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_right
      exact fun h => hx (c.dvd_of_dvd_mul_left h)

theorem sum_val (m : ℕ) [NeZero m] (f : ℕ → ℝ) :
    ∑ z : ZMod m, f z.val = ∑ j ∈ range m, f j := by
  refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.mpr z.val_lt)
    (fun _ _ _ _ e => ZMod.val_injective _ e) ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨j,mem_univ _,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩

end
end FirstHit.Ternary
