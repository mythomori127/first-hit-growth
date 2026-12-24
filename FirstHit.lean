import Mathlib

open Filter Topology
namespace FirstHit

def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3*x+1

def run (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => step (run x n)

theorem bound (x n : ℕ) : x ≤ run x n * 2^n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h : run x n ≤ step (run x n) * 2 := by
      unfold step
      split <;> omega
    rw [run, pow_succ]
    exact ih.trans ((Nat.mul_le_mul_right (2^n) h).trans_eq (by ring))

theorem cycle (x j k : ℕ) (h : run x j = 1) :
    run x (j+k) = 1 ∨ run x (j+k) = 4 ∨ run x (j+k) = 2 := by
  induction k with
  | zero => exact Or.inl h
  | succ k ih =>
    rw [← Nat.add_assoc, run]
    rcases ih with a | a | a <;> rw [a] <;> decide

def First (x n : ℕ) : Prop :=
  0 < x ∧ run x n = 1 ∧ ∀ j < n, run x j ≠ 1

theorem viaFive (x n : ℕ) (pos : 0 < x) (h : run x n = 5) :
    First x (n+5) := by
  refine ⟨pos, ?_, ?_⟩
  · change step (step (step (step (step (run x n))))) = 1
    rw [h]
    decide
  · intro j hj hit
    by_cases e : j ≤ n
    · have a := cycle x j (n-j) hit
      rw [Nat.add_sub_of_le e, h] at a
      omega
    · have cases' : j = n+1 ∨ j = n+2 ∨ j = n+3 ∨ j = n+4 := by omega
      rcases cases' with rfl | rfl | rfl | rfl <;>
        simp [run, h, step] at hit

noncomputable section
open scoped Classical

def hits (n y : ℕ) : Finset ℕ :=
  (Finset.range (y * 2^n + 1)).filter fun x => 0 < x ∧ run x n = y

def firsts (n : ℕ) : Finset ℕ :=
  (hits n 1).filter fun x => First x n

theorem mem_hits (x n y : ℕ) : x ∈ hits n y ↔ 0 < x ∧ run x n = y := by
  rw [hits, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have b := bound x n
  rw [h.2] at b
  omega

theorem mem_firsts (x n : ℕ) : x ∈ firsts n ↔ First x n := by
  rw [firsts, Finset.mem_filter, mem_hits]
  exact ⟨And.right, fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

theorem sandwich (n : ℕ) :
    (hits n 5).card ≤ (firsts (n+5)).card ∧
    (firsts (n+5)).card ≤ (hits (n+5) 1).card := by
  constructor
  · apply Finset.card_le_card
    intro x hx
    rw [mem_hits] at hx
    exact (mem_firsts _ _).2 (viaFive x n hx.1 hx.2)
  · exact Finset.card_le_card (Finset.filter_subset _ _)

def root (n a : ℕ) : ℝ := (a : ℝ) ^ (1 / (n : ℝ))
def rate : ℝ := (3 + Real.sqrt 21) / 6
def FirstHitGrowthRate : Prop :=
  Tendsto (fun n => root n (firsts n).card) atTop (𝓝 rate)

-- The two asymptotic estimates are explicit hypotheses.
theorem firstHit_growth_rate_of_sandwich
    (lower : Tendsto (fun n => root n (hits (n-5) 5).card) atTop (𝓝 rate))
    (upper : Tendsto (fun n => root n (hits n 1).card) atTop (𝓝 rate)) :
    FirstHitGrowthRate := by
  unfold FirstHitGrowthRate
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
    have h := (sandwich (n-5)).1
    rw [Nat.sub_add_cancel hn] at h
    unfold root
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
  · filter_upwards with n
    have h : (firsts n).card ≤ (hits n 1).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    unfold root
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

theorem repeat3 (x n : ℕ) (h : run x n = 1) : run x (n+3) = 1 := by
  change step (step (step (run x n))) = 1
  rw [h]
  decide

theorem firsts_exact (n : ℕ) :
    firsts (n+3) = hits (n+3) 1 \ hits n 1 := by
  ext x
  rw [mem_firsts, Finset.mem_sdiff, mem_hits, mem_hits]
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.1⟩, fun e => h.2.2 n (by omega) e.2⟩
  · rintro ⟨⟨pos,last⟩,miss⟩
    refine ⟨pos,last,?_⟩
    intro j hj hit
    by_cases e : j ≤ n
    · have a := cycle x j (n-j) hit
      rw [Nat.add_sub_of_le e] at a
      change step (step (step (run x n))) = 1 at last
      rcases a with a | a | a
      · exact miss ⟨pos,a⟩
      · rw [a] at last
        exact (by decide : step (step (step 4)) ≠ 1) last
      · rw [a] at last
        exact (by decide : step (step (step 2)) ≠ 1) last
    · have a : j = n+1 ∨ j = n+2 := by omega
      rcases a with rfl | rfl
      · change step (step (run x (n+1))) = 1 at last
        rw [hit] at last
        exact (by decide : step (step 1) ≠ 1) last
      · change step (run x (n+2)) = 1 at last
        rw [hit] at last
        exact (by decide : step 1 ≠ 1) last

theorem firsts_count (n : ℕ) :
    (firsts (n+3)).card = (hits (n+3) 1).card - (hits n 1).card := by
  rw [firsts_exact]
  apply Finset.card_sdiff_of_subset
  intro x hx
  rw [mem_hits] at hx ⊢
  exact ⟨hx.1, repeat3 x n hx.2⟩

-- Exact recursion on targets. The odd predecessor must be positive and odd.
theorem hits_succ (n y : ℕ) :
    hits (n+1) y = hits n (2*y) ∪
      (if y % 6 = 4 then hits n (y/3) else ∅) := by
  ext x
  rw [mem_hits, Finset.mem_union, mem_hits, run]
  by_cases e : y % 6 = 4
  · rw [ite_eq_left e, mem_hits]
    unfold step
    split <;> omega
  · simp only [ite_eq_right e, Finset.notMem_empty, or_false]
    unfold step
    split <;> omega

theorem hits_count (n y : ℕ) :
    (hits (n+1) y).card = (hits n (2*y)).card +
      (if y % 6 = 4 then (hits n (y/3)).card else 0) := by
  rw [hits_succ]
  by_cases e : y % 6 = 4
  · rw [ite_eq_left e, ite_eq_left e]
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_hits] at hx hy
    omega
  · simp [e]

theorem shift_root (a : ℕ → ℕ) (k : ℕ)
    (ha : Tendsto (fun n => root n (a n)) atTop (𝓝 rate)) :
    Tendsto (fun n => root n (a (n-k))) atTop (𝓝 rate) := by
  have hr : Tendsto (fun n : ℕ => 1 - (k : ℝ) / n) atTop (𝓝 (1 : ℝ)) := by
    have z : Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub z
  have h := (ha.comp (tendsto_sub_atTop_nat k)).rpow hr (Or.inr zero_lt_one)
  rw [Real.rpow_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  change (root (n-k) (a (n-k))) ^ (1 - (k : ℝ) / n) = root n (a (n-k))
  unfold root
  rw [← Real.rpow_mul (by positivity)]
  have h₁ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₂ : (n : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  congr 1
  rw [Nat.cast_sub hn.le]
  field_simp

def ArrivalRate (y : ℕ) : Prop :=
  Tendsto (fun n => root n (hits n y).card) atTop (𝓝 rate)

theorem firstHit_growth_rate_of_arrival_rates (h₁ : ArrivalRate 1) (h₅ : ArrivalRate 5) : FirstHitGrowthRate :=
  firstHit_growth_rate_of_sandwich (shift_root (fun n => (hits n 5).card) 5 h₅) h₁

#print axioms firsts_count
#print axioms hits_count
#print axioms firstHit_growth_rate_of_arrival_rates

end
end FirstHit
namespace FirstHit

def count : ℕ → ℕ → ℕ
  | 0, y => if 0 < y then 1 else 0
  | n+1, y => count n (2*y) + if y % 6 = 4 then count n (y/3) else 0

theorem count_eq (n y : ℕ) : count n y = (hits n y).card := by
  induction n generalizing y with
  | zero =>
    by_cases h : 0 < y
    · have e : hits 0 y = {y} := by
        ext x
        rw [mem_hits, Finset.mem_singleton, run]
        exact ⟨And.right, fun a => ⟨a.symm ▸ h, a⟩⟩
      simp [count, h, e]
    · have e : hits 0 y = ∅ := by
        ext x
        rw [mem_hits, run]
        simp only [Finset.notMem_empty, iff_false]
        omega
      simp [count, h, e]
  | succ n ih => rw [count, hits_count, ih, ih]

theorem exact_count (n : ℕ) : (firsts (n+3)).card = count (n+3) 1 - count n 1 := by
  rw [firsts_count, count_eq, count_eq]

#print axioms exact_count
end FirstHit
namespace FirstHit
open Real
noncomputable section

def entropy (s : ℝ) := s * log s - (s-1) * log (s-1)
def optimum : ℝ := (5 + sqrt 21) / 2

theorem optimum_gt : 4 < optimum := by
  unfold optimum
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num), Real.sqrt_nonneg 21]

theorem rate_id : rate = optimum / (optimum - 1) := by
  have h := optimum_gt
  apply (eq_div_iff (by linarith : optimum - 1 ≠ 0)).2
  unfold optimum rate
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]

theorem entropy_line (s : ℝ) (hs : 1 < s) :
    entropy s - log 3 ≤ (1+s) * log rate := by
  have ht := optimum_gt
  have ht1 : 0 < optimum - 1 := by linarith
  have ht0 : 0 < optimum := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have he : (optimum - 1)^2 = 3 * optimum := by
    unfold optimum
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]
  have hl := congrArg Real.log he
  rw [Real.log_pow, Real.log_mul (by norm_num) ht0.ne'] at hl
  norm_num at hl
  have a := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
  have b := Real.log_le_sub_one_of_pos (div_pos (mul_pos hs0 ht1) (mul_pos ht0 hs1))
  rw [Real.log_div hs0.ne' ht0.ne'] at a
  rw [Real.log_div (mul_pos hs0 ht1).ne' (mul_pos ht0 hs1).ne',
    Real.log_mul hs0.ne' ht1.ne', Real.log_mul ht0.ne' hs1.ne'] at b
  have v := mul_le_mul_of_nonneg_left b hs1.le
  have z : s / optimum - 1 + (s-1)*(s*(optimum-1)/(optimum*(s-1))-1) = 0 := by
    field_simp
    ; ring
  unfold entropy
  rw [rate_id, Real.log_div ht0.ne' ht1.ne']
  linarith only [a,v,z,hl]

theorem entropy_attained : entropy optimum - log 3 = (1+optimum)*log rate := by
  have ht := optimum_gt
  have he : (optimum - 1)^2 = 3 * optimum := by
    unfold optimum
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]
  have hl := congrArg Real.log he
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hl
  norm_num at hl
  unfold entropy
  rw [rate_id, Real.log_div (by linarith) (by linarith)]
  linarith only [hl]
#print axioms entropy_line
#print axioms entropy_attained
end
end FirstHit

namespace FirstHit
open Finset

def oddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => oddSteps x n + run x n % 2

theorem noAdjacent (x n : ℕ) :
    2 * oddSteps x n + run x n % 2 ≤ n + 1 := by
  induction n with
  | zero => simp [oddSteps, run]; omega
  | succ n ih =>
    rw [oddSteps, run]
    unfold step
    split <;> omega

noncomputable def layer (n y k : ℕ) :=
  ((hits n y).filter fun x => oddSteps x n = k).card

theorem splitLayers (n y : ℕ) (hy : y % 2 = 1) :
    count n y = ∑ k ∈ range (n/2+1), layer n y k := by
  rw [count_eq]
  unfold layer
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  have h := noAdjacent x n
  rw [((mem_hits x n y).mp hx).2, hy] at h
  exact mem_range.mpr (by change oddSteps x n < n/2+1; omega)

theorem layerLower (n y k : ℕ) : layer n y k ≤ count n y := by
  rw [count_eq]
  exact card_le_card (filter_subset _ _)

theorem layerUpper (n y m : ℕ) (hy : y % 2 = 1)
    (h : ∀ k ≤ n/2, layer n y k ≤ m) :
    count n y ≤ (n/2+1)*m := by
  rw [splitLayers n y hy]
  calc
    _ ≤ ∑ _k ∈ range (n/2+1), m :=
      sum_le_sum fun k hk => h k (by have := mem_range.mp hk; omega)
    _ = _ := by simp

theorem doubleBranch (n y : ℕ) : count n (2*y) ≤ count (n+1) y := by
  rw [count]; omega

theorem monoTime (n y : ℕ) : count n y ≤ count (n+1) y := by
  induction n generalizing y with
  | zero =>
    have h := doubleBranch 0 y
    simp only [count] at h ⊢
    split_ifs at * <;> omega
  | succ n ih =>
    conv_lhs => rw [count]
    conv_rhs => rw [count]
    split <;> first | exact Nat.add_le_add (ih _) (ih _) | simpa using ih (2*y)

theorem twoSteps (n m : ℕ) (h : ∀ y, count n y ≤ m) (y : ℕ) :
    count (n+2) y ≤ 2*m := by
  simp only [count]
  split_ifs <;>
    have a := h (2*(2*y)) <;>
    have b := h (2*y/3) <;>
    have c := h (2*(y/3)) <;>
    have d := h (y/3/3) <;> omega

theorem countUpper (n y : ℕ) : count n y ≤ 2^((n+1)/2) := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    match n with
    | 0 => simp [count]; split <;> omega
    | 1 => simp only [count]; norm_num; split_ifs <;> omega
    | n+2 =>
      rw [show (n+2+1)/2 = (n+1)/2+1 by omega, pow_succ, Nat.mul_comm]
      exact twoSteps n _ (ih n (by omega)) y

def good (y : ℕ) : Prop := y % 6 = 4 ∧ (y/3)%3 ≠ 0

theorem branchWithin (y : ℕ) (h : y%3 ≠ 0) :
    good (2*y) ∨ good (4*y) ∨ good (8*y) ∨ good (16*y) := by
  unfold good
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r < 9 ∧ y = r + 9*q :=
    ⟨y/9, y%9, Nat.mod_lt _ (by decide), (Nat.mod_add_div y 9).symm⟩
  interval_cases r <;> omega

theorem gain (n m y : ℕ) (h : ∀ z, z%3 ≠ 0 → m ≤ count n z)
    (e : good y) : 2*m ≤ count (n+1) y := by
  obtain ⟨a,b⟩ := e
  rw [count, ite_eq_left a]
  have := h (2*y) (by omega)
  have := h (y/3) b
  omega

theorem fiveSteps (n m : ℕ) (h : ∀ z, z%3 ≠ 0 → m ≤ count n z)
    (y : ℕ) (hy : y%3 ≠ 0) : 2*m ≤ count (n+5) y := by
  have lift : ∀ z, 2*m ≤ count (n+1) z → 2*m ≤ count (n+2) z :=
    fun z hz => hz.trans (monoTime _ _)
  have a := doubleBranch (n+4) y
  have b := doubleBranch (n+3) (2*y)
  have c := doubleBranch (n+2) (4*y)
  have d := doubleBranch (n+1) (8*y)
  rw [show 2*(2*y) = 4*y by omega] at b
  rw [show 2*(4*y) = 8*y by omega] at c
  rw [show 2*(8*y) = 16*y by omega] at d
  rcases branchWithin y hy with e|e|e|e
  · exact (((lift _ (gain _ _ _ h e)).trans (monoTime _ _)).trans (monoTime _ _)).trans a
  · exact ((lift _ (gain _ _ _ h e)).trans (monoTime _ _)).trans (b.trans a)
  · exact (lift _ (gain _ _ _ h e)).trans (c.trans (b.trans a))
  · exact (gain _ _ _ h e).trans (d.trans (c.trans (b.trans a)))

theorem countLower (n y : ℕ) (hy : y%3 ≠ 0) : 2^(n/5) ≤ count n y := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases e : n < 5
    · rw [Nat.div_eq_of_lt e, pow_zero]
      have h0 : 1 ≤ count 0 y := by simp [count, show 0 < y by omega]
      exact h0.trans (monotone_nat_of_le_succ (fun i => monoTime i y) (Nat.zero_le n))
    · obtain ⟨j,rfl⟩ : ∃ j, n = j + 5 := ⟨n-5, by omega⟩
      rw [show (j+5)/5 = j/5+1 by omega, pow_succ, Nat.mul_comm]
      exact fiveSteps j _ (ih j (by omega)) y hy

theorem firstBounds (n : ℕ) :
    2^(n/5) ≤ (firsts (n+5)).card ∧
    (firsts (n+5)).card ≤ 2^((n+6)/2) := by
  have a := sandwich n
  rw [← count_eq, ← count_eq] at a
  exact ⟨(countLower n 5 (by decide)).trans a.1, a.2.trans (countUpper _ _)⟩

#print axioms splitLayers
#print axioms layerUpper
#print axioms firstBounds
end FirstHit

namespace FirstHit
open Real Finset
noncomputable section

def psi (s : ℝ) : ℝ :=
  if s ≤ 3 then (s-1)*log (3/2) else entropy s - log 3

theorem rate_gt : 1 < rate := by
  rw [rate_id]
  have := optimum_gt
  exact (lt_div_iff₀ (by linarith : 0 < optimum-1)).2 (by linarith)

theorem sharpEnvelope (s : ℝ) (hs : 1 ≤ s) :
    psi s ≤ (1+s)*log rate := by
  unfold psi
  split
  · rename_i h
    have a := entropy_line 3 (by norm_num)
    unfold entropy at a
    rw [show (3:ℝ)-1 = 2 by norm_num] at a
    rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (log_pos rate_gt).le,
      mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hs)]
  · exact entropy_line s (by linarith)

def cost (n k : ℕ) : ℝ :=
  if k = 0 then 0 else k * psi ((n : ℝ)/k - 1)

theorem cost_le (n k : ℕ) (hk : k ≤ n/2) : cost n k ≤ n * log rate := by
  unfold cost
  split
  · exact mul_nonneg (by positivity) (log_pos rate_gt).le
  · rename_i h
    have kp : (0:ℝ) < k := by positivity
    have ht : (2:ℝ)*k ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
    have hs : 1 ≤ (n:ℝ)/k - 1 := by linarith [(le_div_iff₀ kp).2 ht]
    refine (mul_le_mul_of_nonneg_left (sharpEnvelope _ hs) kp.le).trans_eq ?_
    field_simp
    ; ring

def best (n : ℕ) := ⌊(n:ℝ)/(1+optimum)⌋₊

theorem bestCost (n : ℕ) :
    (n:ℝ)*log rate - (1+optimum)*log rate ≤
      best n * (entropy optimum - log 3) := by
  rw [entropy_attained, ← mul_assoc, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (log_pos rate_gt).le
  have hp : 0 < 1+optimum := by linarith [optimum_gt]
  have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((n:ℝ)/(1+optimum)))
  unfold best
  linarith

def UpperInput (e : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ k ≤ n/2, (layer n 1 k : ℝ) ≤ exp (cost n k + e n * n)

def LowerInput (e : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, exp ((best n : ℝ)*(entropy optimum - log 3) - e n*n)
    ≤ (layer n 5 (best n) : ℝ)

def GlobalLayers (e : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ k ≤ n/2, (layer n 1 k : ℝ) ≤ exp (n * log rate + e n*n)

theorem globalUpper {e : ℕ → ℝ} (h : GlobalLayers e) :
    ∀ᶠ n : ℕ in atTop, log (count n 1) ≤
      log n + n * log rate + e n*n := by
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have hp : 0 < count n 1 := lt_of_lt_of_le (by positivity) (countLower n 1 (by decide))
  have hc : (count n 1 : ℝ) ≤ (n:ℝ)*exp (n*log rate + e n*n) := by
    rw [splitLayers n 1 (by decide), Nat.cast_sum]
    calc
      _ ≤ ∑ _k ∈ range (n/2+1), exp (n*log rate + e n*n) := by
        apply sum_le_sum
        intro k hk
        have a := Nat.le_of_lt_succ (mem_range.mp hk)
        exact hn k a
      _ = ((n/2+1 : ℕ) : ℝ)*exp (n*log rate + e n*n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show n/2+1 ≤ n by omega))
        (exp_pos _).le
  have t := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at t
  linarith

theorem upperToGlobal {e : ℕ → ℝ} (h : UpperInput e) : GlobalLayers e := by
  filter_upwards [h] with n hn
  intro k a
  exact (hn k a).trans (exp_le_exp.mpr (add_le_add_left (cost_le n k a) _))

theorem sharpUpper {e : ℕ → ℝ} (h : UpperInput e) :
    ∀ᶠ n : ℕ in atTop, log (count n 1) ≤ log n + n * log rate + e n*n :=
  globalUpper (upperToGlobal h)

theorem sharpLower {e : ℕ → ℝ} (h : LowerInput e) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*log rate - (1+optimum)*log rate - e n*n ≤
      log (count n 5) := by
  filter_upwards [h] with n hn
  have a : (layer n 5 (best n) : ℝ) ≤ count n 5 := by exact_mod_cast layerLower n 5 (best n)
  have b := log_le_log (exp_pos _) (hn.trans a)
  rw [log_exp] at b
  linarith [bestCost n]

end
end FirstHit
#print axioms FirstHit.sharpUpper
#print axioms FirstHit.sharpLower

namespace FirstHit
open Real
theorem firstHit_growth_rate_of_global_bounds {u l : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 0)) (U : GlobalLayers u) (L : LowerInput l) : FirstHitGrowthRate := by
  let C := (6+optimum)*log rate
  have hz : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have low : Tendsto (fun n : ℕ => log rate - C/n - |l (n-5)|) atTop (𝓝 (log rate)) := by
    simpa using ((tendsto_const_nhds (x := log rate)).sub hz).sub
      (hl.comp (tendsto_sub_atTop_nat 5)).abs
  have high : Tendsto (fun n : ℕ => log (n:ℝ)/n + log rate + u n) atTop (𝓝 (log rate)) := by
    simpa using (ha.add (tendsto_const_nhds (x := log rate))).add hu
  have pos : ∀ᶠ n : ℕ in atTop, 0 < (firsts n).card := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    obtain ⟨j,rfl⟩ : ∃ j, n = j+5 := ⟨n-5,by omega⟩
    exact lt_of_lt_of_le (by positivity) (firstBounds j).1
  have t : Tendsto (fun n : ℕ => log ((firsts n).card : ℝ) / n) atTop (𝓝 (log rate)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
    · filter_upwards [(tendsto_sub_atTop_nat 5).eventually (sharpLower L),
        eventually_ge_atTop 5] with n hn hn5
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have a := (sandwich (n-5)).1
      rw [Nat.sub_add_cancel hn5, ← count_eq] at a
      have b : 0 < count (n-5) 5 :=
        lt_of_lt_of_le (by positivity) (countLower _ 5 (by decide))
      have z := log_le_log (by positivity : (0:ℝ) < count (n-5) 5)
        (show (count (n-5) 5 : ℝ) ≤ (firsts n).card by exact_mod_cast a)
      have w := mul_le_mul_of_nonneg_right (le_abs_self (l (n-5)))
        (Nat.cast_nonneg (α := ℝ) (n-5))
      rw [Nat.cast_sub hn5] at hn w
      apply (le_div_iff₀ hp).2
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne']
      unfold C
      push_cast at hn w
      nlinarith only [hn,w,z,abs_nonneg (l (n-5))]
    · filter_upwards [globalUpper U, pos, eventually_ge_atTop 5] with n hn hpos hn5
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have a := (sandwich (n-5)).2
      rw [Nat.sub_add_cancel hn5, ← count_eq] at a
      have z := log_le_log (by positivity : (0:ℝ) < (firsts n).card)
        (show ((firsts n).card : ℝ) ≤ count n 1 by exact_mod_cast a)
      apply (div_le_iff₀ hp).2
      rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
      linarith
  have h := (Real.continuous_exp.tendsto _).comp t
  rw [exp_log (by linarith [rate_gt] : 0 < rate)] at h
  apply h.congr'
  filter_upwards [pos] with n hn
  change exp (log ((firsts n).card : ℝ) / n) = root n (firsts n).card
  rw [root, Real.rpow_def_of_pos (by positivity), one_div, div_eq_mul_inv]

theorem firstHit_growth_rate_of_layer_bounds {u l : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 0)) (U : UpperInput u) (L : LowerInput l) : FirstHitGrowthRate :=
  firstHit_growth_rate_of_global_bounds hu hl (upperToGlobal U) L
#print axioms firstHit_growth_rate_of_layer_bounds
end FirstHit
-- Inverse layer estimates

namespace FirstHit
open Finset
noncomputable section

def layerSet (n y k : ℕ) : Finset ℕ :=
  (hits n y).filter fun x => oddSteps x n = k

theorem layerSet_mem (x n y k : ℕ) :
    x ∈ layerSet n y k ↔ (0 < x ∧ run x n = y) ∧ oddSteps x n = k := by
  rw [layerSet, mem_filter, mem_hits]

theorem evenTail (x a e y : ℕ) (h : run x a = 2^e*y) :
    run x (a+e) = y ∧ oddSteps x (a+e) = oddSteps x a := by
  induction e generalizing y with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, Nat.mul_assoc] at h
    obtain ⟨p,q⟩ := ih (2*y) h
    rw [← Nat.add_assoc, run, oddSteps, p, q]
    simp [step]

def canFollow (y e z : ℕ) : Prop :=
  z % 2 = 1 ∧ z % 3 ≠ 0 ∧ 3*z+1 = 2^e*y

theorem twoChoices (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ e f z w : ℕ, e ≤ 4 ∧ e < f ∧ f ≤ 6 ∧ canFollow y e z ∧ canFollow y f w := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r < 9 ∧ y = r + 9*q :=
    ⟨y/9, y%9, Nat.mod_lt _ (by decide), (Nat.mod_add_div y 9).symm⟩
  interval_cases r
  · omega
  · exact ⟨2,4,1+12*q,5+48*q,by unfold canFollow; norm_num; omega⟩
  · exact ⟨1,3,1+6*q,5+24*q,by unfold canFollow; norm_num; omega⟩
  · omega
  · exact ⟨2,6,5+12*q,85+192*q,by unfold canFollow; norm_num; omega⟩
  · exact ⟨3,5,13+24*q,53+96*q,by unfold canFollow; norm_num; omega⟩
  · omega
  · exact ⟨4,6,37+48*q,149+192*q,by unfold canFollow; norm_num; omega⟩
  · exact ⟨1,5,5+6*q,85+96*q,by unfold canFollow; norm_num; omega⟩

theorem liftLayer (n k y e z : ℕ) (he : e < n) (hz : canFollow y e z) :
    layerSet (n-e-1) z k ⊆ layerSet n y (k+1) := by
  intro x hx
  rw [layerSet_mem] at hx ⊢
  obtain ⟨⟨hp,hr⟩,hk⟩ := hx
  obtain ⟨ho,_,hz'⟩ := hz
  have h : run x (n-e-1+1) = 2^e*y := by
    simpa [run,hr,step,ho] using hz'
  obtain ⟨a,b⟩ := evenTail _ _ _ _ h
  rw [show n-e-1+1+e = n by omega] at a b
  rw [oddSteps,hr,hk,ho] at b
  exact ⟨⟨hp,a⟩,b⟩

theorem layerBranch (n k y e f z w : ℕ) (hef : e < f) (hf : f < n)
    (hz : canFollow y e z) (hw : canFollow y f w) :
    layer (n-e-1) z k + layer (n-f-1) w k ≤ layer n y (k+1) := by
  have d : Disjoint (layerSet (n-e-1) z k) (layerSet (n-f-1) w k) := by
    rw [disjoint_left]
    intro x hx hy
    rw [layerSet_mem] at hx hy
    have hm : Monotone (oddSteps x) := monotone_nat_of_le_succ fun i => by
      rw [oddSteps]
      omega
    have a := hm (show n-f-1+1 ≤ n-e-1 by omega)
    rw [oddSteps,hy.1.2,hw.1,hy.2,hx.2] at a
    omega
  have t := card_le_card (union_subset (liftLayer n k y e z (by omega) hz)
    (liftLayer n k y f w hf hw))
  rw [card_union_of_disjoint d] at t
  exact t

theorem layerChoose (n y k m : ℕ) (hy : y % 3 ≠ 0) (h : 5*k + 2*m ≤ n) :
    k.choose m ≤ layer n y k := by
  induction k generalizing n y m with
  | zero =>
    cases m with
    | zero =>
      change 0 < (layerSet n y 0).card
      apply card_pos.mpr
      refine ⟨2^n*y,(layerSet_mem _ _ _ _).mpr ?_⟩
      have yp : 0 < y := by omega
      obtain ⟨a,b⟩ := evenTail (2^n*y) 0 n y rfl
      rw [Nat.zero_add] at a b
      exact ⟨⟨by positivity,a⟩,b⟩
    | succ m => rw [Nat.choose_eq_zero_of_lt (by omega : 0 < m+1)]; omega
  | succ k ih =>
    obtain ⟨e,f,z,w,he,hef,hf,hz,hw⟩ := twoChoices y hy
    cases m with
    | zero =>
      have a := ih (n-e-1) z 0 hz.2.1 (by omega)
      rw [show (k+1).choose 0 = 1 by simp]
      rw [show k.choose 0 = 1 by simp] at a
      exact a.trans (card_le_card (liftLayer n k y e z (by omega) hz))
    | succ m =>
      have a := ih (n-e-1) z (m+1) hz.2.1 (by omega)
      have b := ih (n-f-1) w m hw.2.1 (by omega)
      have c := layerBranch n k y e f z w hef (by omega) hz hw
      rw [Nat.choose_succ_succ]
      simpa only [Nat.succ_eq_add_one, Nat.add_comm] using (Nat.add_le_add a b).trans c

theorem bestChoose (n : ℕ) :
    (best n).choose (best n / 3) ≤ layer n 5 (best n) := by
  apply layerChoose _ _ _ _ (by decide)
  have hs : (14:ℝ)/3 ≤ optimum := by
    unfold optimum
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num), Real.sqrt_nonneg 21]
  have ht : (0:ℝ) < 1+optimum := by linarith
  have h := (le_div_iff₀ ht).mp (Nat.floor_le (show 0 ≤ (n:ℝ)/(1+optimum) by positivity))
  change (best n : ℝ)*(1+optimum) ≤ n at h
  have hb : (17:ℝ)*best n ≤ 3*n := by
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (best n))]
  have hn : 17*best n ≤ 3*n := by exact_mod_cast hb
  omega

end
end FirstHit
#print axioms FirstHit.layerChoose
#print axioms FirstHit.bestChoose



namespace FirstHit
open Filter Topology

theorem bestRounding (n : ℕ) :
    (best n : ℝ) * (1 + optimum) ≤ n ∧
    (n : ℝ) < ((best n : ℝ) + 1) * (1 + optimum) := by
  have hp : 0 < 1 + optimum := by linarith [optimum_gt]
  unfold best
  exact ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hp.le)),
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩

theorem bestAdmissible (n : ℕ) : best n ≤ n / 2 := by
  have h : (2 : ℝ) * best n ≤ n := by
    nlinarith [(bestRounding n).1, optimum_gt, Nat.cast_nonneg (α := ℝ) (best n)]
  have h' : 2 * best n ≤ n := by exact_mod_cast h
  omega

theorem bestAtTop : Tendsto best atTop atTop := by
  apply tendsto_atTop.2
  intro k
  obtain ⟨m, hm⟩ := exists_nat_gt ((k : ℝ) * (1 + optimum))
  filter_upwards [eventually_ge_atTop m] with n hn
  by_contra h
  have h₁ : (best n : ℝ) + 1 ≤ k := by
    exact_mod_cast (show best n + 1 ≤ k by omega)
  have h₂ : (m : ℝ) ≤ n := by exact_mod_cast hn
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by linarith [optimum_gt] : 0 ≤ 1 + optimum)
  exact (not_lt_of_ge (h₃.trans (hm.le.trans h₂))) (bestRounding n).2

theorem bestRatioError (n : ℕ) (hn : 0 < best n) :
    0 ≤ ((n - best n : ℕ) : ℝ) / best n - optimum ∧
    ((n - best n : ℕ) : ℝ) / best n - optimum < (1 + optimum) / best n := by
  have hp : (0 : ℝ) < best n := by exact_mod_cast hn
  have hb := bestAdmissible n
  rw [Nat.cast_sub (show best n ≤ n by omega)]
  obtain ⟨h₀,h₁⟩ := bestRounding n
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith

theorem bestRatio :
    Tendsto (fun n : ℕ => ((n - best n : ℕ) : ℝ) / best n) atTop (𝓝 optimum) := by
  have hz : Tendsto (fun n : ℕ => (1 + optimum) / (best n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp bestAtTop)
  have hu : Tendsto (fun n : ℕ => (1 + optimum) / (best n : ℝ) + optimum)
      atTop (𝓝 optimum) := by
    simpa only [zero_add] using hz.add (tendsto_const_nhds (x := optimum))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [bestAtTop.eventually (eventually_gt_atTop 0)] with n hn
    exact sub_nonneg.mp (bestRatioError n hn).1
  · filter_upwards [bestAtTop.eventually (eventually_gt_atTop 0)] with n hn
    exact (sub_lt_iff_lt_add.mp (bestRatioError n hn).2).le

#print axioms bestRatio
end FirstHit

namespace FirstHit.Edge
open Finset
noncomputable section

def fiber (n y k : ℕ) := (hits n y).filter fun x => oddSteps x n = k

theorem evenOnly (n y : ℕ) : layer (n+1) y 0 ≤ layer n (2*y) 0 := by
  apply card_le_card
  intro x hx
  rw [mem_filter, mem_hits, run, oddSteps] at hx
  rw [mem_filter, mem_hits]
  unfold step at hx
  split at hx <;> omega

theorem twoParents (n y k : ℕ) :
    layer (n+1) y (k+1) ≤ layer n (2*y) (k+1) + layer n (y/3) k := by
  refine le_trans ?_ (card_union_le (fiber n (2*y) (k+1)) (fiber n (y/3) k))
  apply card_le_card
  intro x hx
  rw [mem_filter, mem_hits, run, oddSteps] at hx
  simp only [fiber, mem_union, mem_filter, mem_hits]
  unfold step at hx
  split at hx <;> omega

theorem sparseWeight (n y k a : ℕ) :
    layer n y k * a^n ≤ (a+1)^n * a^k := by
  induction n generalizing y k with
  | zero =>
    cases k with
    | zero =>
      have h := layerLower 0 y 0
      simp only [count] at h
      simp only [pow_zero, mul_one]
      split at h <;> omega
    | succ k =>
      have h : layer 0 y (k+1) = 0 := by simp [layer, oddSteps]
      rw [h, zero_mul]; omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_succ, pow_succ (a+1), ← mul_assoc]
      calc
        _ ≤ (layer n (2*y) 0 * a^n) * a := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (evenOnly n y))
        _ ≤ ((a+1)^n * a^0) * a := Nat.mul_le_mul_right _ (ih _ _)
        _ ≤ _ := by simp only [pow_zero, mul_one]; exact Nat.mul_le_mul_left _ (by omega)
    | succ k =>
      rw [pow_succ a n, pow_succ (a+1) n, ← mul_assoc]
      calc
        _ ≤ ((layer n (2*y) (k+1) + layer n (y/3) k) * a^n) * a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (twoParents n y k))
        _ ≤ ((a+1)^n * a^(k+1) + (a+1)^n * a^k) * a := by
          rw [add_mul]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add (ih _ _) (ih _ _))
        _ = _ := by ring

theorem scale (x n : ℕ) : x * 6^(oddSteps x n) ≤ run x n * 2^n := by
  induction n with
  | zero => simp [oddSteps, run]
  | succ n ih =>
    have h : run x n * 6^(run x n % 2) ≤ step (run x n) * 2 := by
      rcases (show run x n % 2 = 0 ∨ run x n % 2 = 1 by omega) with e|e
      · rw [step, ite_eq_left e, e, pow_zero, mul_one]; omega
      · rw [step, ite_eq_right (by omega), e, pow_one]; omega
    rw [oddSteps, run, pow_add, ← mul_assoc]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    calc
      _ = (run x n * 6^(run x n % 2)) * 2^n := by ring
      _ ≤ step (run x n) * 2 * 2^n := Nat.mul_le_mul_right _ h
      _ = _ := by ring

theorem denseWeight (n y k : ℕ) : layer n y k * 6^k ≤ y * 2^n := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 6^k)).mp
  have h : fiber n y k ⊆ Icc 1 (y * 2^n / 6^k) := by
    intro x hx
    rw [fiber, mem_filter, mem_hits] at hx
    have b := scale x n
    rw [hx.2, hx.1.2] at b
    exact mem_Icc.mpr ⟨hx.1.1, (Nat.le_div_iff_mul_le (by positivity)).mpr b⟩
  change (fiber n y k).card ≤ _
  simpa [Nat.card_Icc] using card_le_card h

def edgeRate : ℝ := 12637 / 10000

theorem edgeRate_lt : edgeRate < rate := by
  unfold edgeRate rate
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
  have b := Real.sqrt_nonneg (21 : ℝ)
  nlinarith

theorem comparePower (a b : ℝ) (hb : 0 ≤ b) (m : ℕ) (hm : m ≠ 0)
    (h : a^m ≤ b^m) : a ≤ b := by
  by_contra! h'
  exact (not_lt.mpr h) (pow_lt_pow_left₀ h' hb hm)

theorem sparse (n y k : ℕ) (hk : 16*k ≤ n) : (layer n y k : ℝ) ≤ edgeRate^n := by
  have h : (layer n y k : ℝ) * 15^n ≤ (16:ℝ)^n * 15^k := by
    exact_mod_cast sparseWeight n y k 15
  have b : (layer n y k : ℝ) ≤ (16/15:ℝ)^n * 15^k := by
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr h
  have e : 0 < edgeRate := by unfold edgeRate; norm_num
  refine b.trans ?_
  refine comparePower _ _ (pow_nonneg e.le n) 16 (by decide) ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k 16,
    Nat.mul_comm n 16, pow_mul (16/15:ℝ) 16 n, pow_mul edgeRate 16 n]
  calc
    _ ≤ ((16/15:ℝ)^16)^n * 15^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = ((16/15:ℝ)^16 * 15)^n := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by unfold edgeRate; norm_num) _

theorem dense (n k : ℕ) (hk : 9*n ≤ 35*k) : (layer n 1 k : ℝ) ≤ edgeRate^n := by
  have h : (layer n 1 k : ℝ) * 6^k ≤ (2:ℝ)^n := by
    exact_mod_cast (show layer n 1 k * 6^k ≤ 2^n by simpa using denseWeight n 1 k)
  have e : 0 < edgeRate := by unfold edgeRate; norm_num
  refine ((le_div_iff₀ (by positivity)).mpr h).trans ?_
  refine comparePower _ _ (pow_nonneg e.le n) 35 (by decide) ?_
  rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k 35,
    Nat.mul_comm n 35, pow_mul (2:ℝ) 35 n, pow_mul edgeRate 35 n, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (edgeRate^35 * 6^9)^n :=
      pow_le_pow_left₀ (by positivity) (by unfold edgeRate; norm_num) _
    _ = (edgeRate^35)^n * 6^(9*n) := by rw [mul_pow, pow_mul (6:ℝ) 9 n]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)

theorem outside (n k : ℕ) (hk : 16*k ≤ n ∨ 9*n ≤ 35*k) :
    (layer n 1 k : ℝ) ≤ edgeRate^n := by
  exact hk.elim (sparse n 1 k) (dense n k)

end
end FirstHit.Edge
#print axioms FirstHit.Edge.outside

namespace FirstHit.Edge
open Finset
noncomputable section

theorem pairParents (n y k : ℕ) :
    ∃ z, layer (n+2) y (k+1) ≤ layer n (4*y) (k+1) + layer n z k := by
  let z := if y % 6 = 4 then 2*(y/3) else (2*y)/3
  refine ⟨z, le_trans ?_ (card_union_le (fiber n (4*y) (k+1)) (fiber n z k))⟩
  apply card_le_card
  intro x hx
  rw [mem_filter, mem_hits, run, run, oddSteps, oddSteps, run] at hx
  have modOdd (t : ℕ) (ht : t % 2 = 1) : (3*t+1) % 6 = 4 := by omega
  have h1 := modOdd (run x n)
  have h2 := modOdd (step (run x n))
  unfold step at hx h2
  simp only [fiber, mem_union, mem_filter, mem_hits, z]
  split_ifs at hx h2 ⊢ <;> omega

theorem lastEven (n y k : ℕ) (hy : y % 6 ≠ 4) :
    layer (n+1) y k ≤ layer n (2*y) k := by
  apply card_le_card
  intro x hx
  rw [mem_filter, mem_hits, run, oddSteps] at hx
  rw [mem_filter, mem_hits]
  unfold step at hx
  split at hx <;> omega

theorem pairChoose (m y k : ℕ) : layer (2*m) y k ≤ m.choose k := by
  induction m generalizing y k with
  | zero =>
    cases k with
    | zero =>
      have h := layerLower 0 y 0
      simp only [count] at h
      rw [Nat.mul_zero, Nat.choose_zero_right]
      split at h <;> omega
    | succ k => simp [layer, oddSteps]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m + 2 by omega]
    cases k with
    | zero =>
      rw [Nat.choose_zero_right]
      have h := ih (2*(2*y)) 0
      rw [Nat.choose_zero_right] at h
      exact (evenOnly _ _).trans ((evenOnly _ _).trans h)
    | succ k =>
      obtain ⟨z,h⟩ := pairParents (2*m) y k
      rw [Nat.choose_succ_succ]
      have v := Nat.add_le_add (ih (4*y) (k+1)) (ih z k)
      exact h.trans (by simpa only [Nat.add_comm] using v)

theorem targetChoose (n k : ℕ) : layer n 1 k ≤ (n/2).choose k := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · exact (congrArg (fun j => layer j 1 k) e).le.trans (pairChoose _ _ _)
  · exact (congrArg (fun j => layer j 1 k) e).le.trans
      ((lastEven _ 1 _ (by decide)).trans (pairChoose _ _ _))

theorem chooseWeight (m k : ℕ) : m.choose k * 5^m ≤ 6^m * 5^k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, pow_zero, mul_one]
      exact Nat.pow_le_pow_left (by decide) _
    | succ k =>
      rw [Nat.choose_succ_succ, pow_succ 5 m, ← mul_assoc, add_mul]
      refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (ih _) (ih _))) ?_
      exact le_of_eq (by simp only [Nat.succ_eq_add_one, pow_succ]; ring)

theorem sparse12 (n k : ℕ) (hk : 12*k ≤ n) : (layer n 1 k : ℝ) ≤ edgeRate^n := by
  have t : layer n 1 k * 5^(n/2) ≤ 6^(n/2) * 5^k :=
    (Nat.mul_le_mul_right _ (targetChoose n k)).trans (chooseWeight _ _)
  have h : (layer n 1 k : ℝ) * 5^(n/2) ≤ (6:ℝ)^(n/2) * 5^k := by
    exact_mod_cast t
  have b : (layer n 1 k : ℝ) ≤ (6/5:ℝ)^(n/2) * 5^k := by
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr h
  have e : 0 < edgeRate := by unfold edgeRate; norm_num
  refine b.trans ?_
  refine comparePower _ _ (pow_nonneg e.le n) 12 (by decide) ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k 12,
    Nat.mul_comm n 12, pow_mul edgeRate 12 n]
  calc
    _ ≤ (6/5:ℝ)^(6*n) * 5^n :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by norm_num) hk) (by positivity) (by positivity)
    _ = ((6/5:ℝ)^6 * 5)^n := by rw [mul_pow, pow_mul (6/5:ℝ) 6 n]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by unfold edgeRate; norm_num) _

end
end FirstHit.Edge
#print axioms FirstHit.Edge.targetChoose
#print axioms FirstHit.Edge.sparse12

namespace FirstHit.Edge
open Real

theorem slope : 17 * log (4/3) ≤ 5 * log (8/3) := by
  have h := log_le_log (by positivity : (0:ℝ) < (4/3)^17)
    (show (4/3:ℝ)^17 ≤ (8/3:ℝ)^5 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  exact h

theorem exactTail (n k : ℕ) (h : 5*n ≤ 17*k) :
    (layer n 1 k : ℝ) ≤ exp (cost n k) := by
  by_cases h0 : k = 0
  · have hn : n = 0 := by omega
    subst n
    subst k
    have t := denseWeight 0 1 0
    simp only [pow_zero, mul_one] at t
    rw [cost, ite_eq_left rfl, exp_zero]
    exact_mod_cast t
  have hk : (0:ℝ) < k := by positivity
  have h' : 5 * (n:ℝ) ≤ 17 * k := by exact_mod_cast h
  have s : (n:ℝ)/k - 1 ≤ 3 := by linarith [(div_le_iff₀ hk).mpr (show (n:ℝ) ≤ 4*k by linarith)]
  have hc : cost n k = ((n:ℝ) - 2*k) * log (3/2) := by
    rw [cost, ite_eq_right h0, psi, ite_eq_left s]
    field_simp
    ; ring
  have a := mul_le_mul_of_nonneg_right h'
    (log_pos (by norm_num : (1:ℝ) < 4/3)).le
  have b := mul_le_mul_of_nonneg_right slope hk.le
  rw [show (4:ℝ)=2^2 by norm_num, log_div (by norm_num) (by norm_num),
    log_pow] at a b
  rw [show (8:ℝ)=2^3 by norm_num, log_div (by norm_num) (by norm_num),
    log_pow] at b
  have d : (layer n 1 k : ℝ) * 6^k ≤ (2:ℝ)^n := by
    exact_mod_cast (show layer n 1 k * 6^k ≤ 2^n by simpa using denseWeight n 1 k)
  refine ((le_div_iff₀ (by positivity : (0:ℝ) < 6^k)).mpr d).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, hc,
    log_div (by positivity) (by positivity), log_pow, log_pow,
    show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num)]
  push_cast at a b
  linarith only [a,b]

end FirstHit.Edge
#print axioms FirstHit.Edge.exactTail


namespace FirstHit

def stepCredit (y : ℕ) := if y % 3 = 2 then 1 else 0

theorem twoCosts (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ e f z w : ℕ, e+stepCredit y ≤ 4 ∧ e < f ∧ f+stepCredit y ≤ 6 ∧
      stepCredit z + stepCredit w = 1 ∧ canFollow y e z ∧ canFollow y f w := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r < 9 ∧ y = r + 9*q :=
    ⟨y/9, y%9, Nat.mod_lt _ (by decide), (Nat.mod_add_div y 9).symm⟩
  interval_cases r
  · omega
  · exact ⟨2,4,1+12*q,5+48*q,by unfold canFollow stepCredit; split_ifs <;> norm_num <;> omega⟩
  · exact ⟨1,3,1+6*q,5+24*q,by unfold canFollow stepCredit; split_ifs <;> norm_num <;> omega⟩
  · omega
  · exact ⟨2,6,5+12*q,85+192*q,by unfold canFollow stepCredit; split_ifs <;> norm_num <;> omega⟩
  · exact ⟨3,5,13+24*q,53+96*q,by unfold canFollow stepCredit; split_ifs <;> norm_num <;> omega⟩
  · omega
  · exact ⟨4,6,37+48*q,149+192*q,by unfold canFollow stepCredit; split_ifs <;> norm_num <;> omega⟩
  · exact ⟨1,5,5+6*q,85+96*q,by unfold canFollow stepCredit; split_ifs <;> norm_num <;> omega⟩


def stepBudget (n y : ℕ) := n + stepCredit y - 1

theorem layerMean (n y k : ℕ) (hy : y % 3 ≠ 0) :
    2*stepBudget n y*2^k ≤ 2*stepBudget n y*layer n y k + 11*k*2^k := by
  induction k generalizing n y with
  | zero =>
    have h := layerChoose n y 0 0 hy (by omega)
    change 1 ≤ layer n y 0 at h
    simpa using Nat.mul_le_mul_left (2*stepBudget n y) h
  | succ k ih =>
    by_cases h : 2*stepBudget n y ≤ 11*(k+1)
    · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
    obtain ⟨e,f,z,w,he,hef,hf,hs,hz,hw⟩ := twoCosts y hy
    have hfy : f < n := by unfold stepBudget at h; omega
    have c := layerBranch n k y e f z w hef hfy hz hw
    have a := ih (n-e-1) z hz.2.1
    have b := ih (n-f-1) w hw.2.1
    have d : 4*stepBudget n y ≤
        2*stepBudget (n-e-1) z + 2*stepBudget (n-f-1) w + 22 := by
      unfold stepBudget
      omega
    have u : stepBudget (n-e-1) z ≤ stepBudget n y := by unfold stepBudget; omega
    have v : stepBudget (n-f-1) w ≤ stepBudget n y := by unfold stepBudget; omega
    rw [pow_succ]
    linarith only [a,b,Nat.mul_le_mul_right (2^k) d,
      Nat.mul_le_mul_right (layer (n-e-1) z k) u,
      Nat.mul_le_mul_right (layer (n-f-1) w k) v,
      Nat.mul_le_mul_left (stepBudget n y) c]

theorem bestPower (n : ℕ) : 2^(best n) ≤ 34*layer n 5 (best n) := by
  have hs : (14:ℝ)/3 ≤ optimum := by
    unfold optimum
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 21 by norm_num), Real.sqrt_nonneg 21]
  have ht : (0:ℝ) < 1+optimum := by linarith
  have h := (le_div_iff₀ ht).mp (Nat.floor_le (show 0 ≤ (n:ℝ)/(1+optimum) by positivity))
  change (best n : ℝ)*(1+optimum) ≤ n at h
  have hb : (17:ℝ)*best n ≤ 3*n := by
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (best n))]
  have hn : 17*best n ≤ 3*n := by exact_mod_cast hb
  by_cases hp : n = 0
  · have ha := bestChoose n
    rw [show best n = 0 by omega] at ha ⊢
    change 1 ≤ layer n 5 0 at ha
    rw [pow_zero]
    omega
  have hm := layerMean n 5 (best n) (by decide)
  rw [show stepBudget n 5 = n by simp [stepBudget,stepCredit]] at hm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  linarith only [hm,Nat.mul_le_mul_right (2^best n) hn]

end FirstHit
#print axioms FirstHit.bestPower


namespace FirstHit
open Finset
theorem zeroLayer (n y : ℕ) (hy : 0 < y) : layer n y 0 = 1 := by
  induction n generalizing y with
  | zero =>
    have a : layerSet 0 y 0 = {y} := by
      ext x
      rw [layerSet_mem, mem_singleton, run, oddSteps]
      omega
    change (layerSet 0 y 0).card = _
    rw [a, card_singleton]
  | succ n ih =>
    have a : layerSet (n+1) y 0 = layerSet n (2*y) 0 := by
      ext x
      rw [layerSet_mem, layerSet_mem, run, oddSteps]
      unfold step
      split <;> omega
    change (layerSet (n+1) y 0).card = _
    rw [a]
    exact ih _ (by omega)

theorem layerRec (n y k : ℕ) :
    layer (n+1) y (k+1) = layer n (2*y) (k+1) +
      if y%6 = 4 then layer n (y/3) k else 0 := by
  have a : layerSet (n+1) y (k+1) =
      layerSet n (2*y) (k+1) ∪ (if y%6 = 4 then layerSet n (y/3) k else ∅) := by
    ext x
    rw [mem_union, layerSet, mem_filter, hits_succ, mem_union, oddSteps, layerSet_mem]
    by_cases h : y%6 = 4
    · rw [ite_eq_left h, ite_eq_left h, mem_hits, mem_hits, layerSet_mem]
      omega
    · rw [ite_eq_right h, ite_eq_right h, mem_hits]
      simp only [notMem_empty, or_false]
      omega
  change (layerSet (n+1) y (k+1)).card = _
  rw [a, card_union_of_disjoint]
  · split <;> rfl
  · rw [disjoint_left]
    intro x hx hz
    split at hz
    · rw [layerSet_mem] at hx hz
      omega
    · exact notMem_empty _ hz

theorem layerPeriod (n y k t : ℕ) (hy : 0 < y) :
    layer n (y + 2 * 3^k * t) k = layer n y k := by
  induction n generalizing y k t with
  | zero =>
    cases k with
    | zero => rw [zeroLayer _ _ (by omega), zeroLayer _ _ hy]
    | succ k => simp [layer, oddSteps]
  | succ n ih =>
    cases k with
    | zero => rw [zeroLayer _ _ (by omega), zeroLayer _ _ hy]
    | succ k =>
      rw [layerRec, layerRec,
        show 2*(y+2*3^(k+1)*t) = 2*y+2*3^(k+1)*(2*t) by ring,
        ih (2*y) (k+1) (2*t) (by omega)]
      have e : y+2*3^(k+1)*t = y+6*(3^k*t) := by ring
      rw [e, show (y+6*(3^k*t))%6 = y%6 by omega]
      by_cases h : y%6 = 4
      · have d : (y+6*(3^k*t))/3 = y/3+2*3^k*t := by
          rw [mul_assoc 2]; omega
        rw [ite_eq_left h, ite_eq_left h, d, ih (y/3) k t (by omega)]
      · rw [ite_eq_right h, ite_eq_right h]
#print axioms layerPeriod
end FirstHit

namespace FirstHit
open Real
theorem outsideMiddle (n k : ℕ) (h : 12*k ≤ n ∨ 9*n ≤ 35*k) :
    (layer n 1 k : ℝ) ≤ rate^n := by
  have a : (layer n 1 k : ℝ) ≤ Edge.edgeRate^n := by
    rcases h with h|h
    · exact Edge.sparse12 n k h
    · exact Edge.dense n k h
  exact a.trans (pow_le_pow_left₀ (by unfold Edge.edgeRate; norm_num) Edge.edgeRate_lt.le n)
#print axioms outsideMiddle
end FirstHit

namespace FirstHit
open Real
def Middle (e : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n < 12*k → 35*k < 9*n →
    (layer n 1 k : ℝ) ≤ exp (n * log rate + e n * n)

theorem firstHit_growth_rate_of_middle_bounds {u l : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 0)) (U : Middle u) (L : LowerInput l) : FirstHitGrowthRate := by
  have ha : Tendsto (fun n => |u n|) atTop (𝓝 0) := by simpa using hu.abs
  refine firstHit_growth_rate_of_global_bounds ha hl ?_ L
  filter_upwards [U] with n hn
  intro k _
  by_cases a : 12*k ≤ n ∨ 9*n ≤ 35*k
  · refine (outsideMiddle n k a).trans ?_
    rw [exp_add, exp_natCast_mul, exp_log (by linarith [rate_gt] : 0 < rate)]
    exact le_mul_of_one_le_right (pow_nonneg (by linarith [rate_gt]) _)
      (one_le_exp (by positivity))
  · exact (hn k (by omega) (by omega)).trans (exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) _))
#print axioms firstHit_growth_rate_of_middle_bounds
end FirstHit

namespace FirstHit.Geometric
open Real
noncomputable section

/-- A law on the positive integers indexed by i = outcome - 1. -/
def info (p : ℕ → ℝ) (i : ℕ) := -(p i * log (p i))

theorem tangent (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q) :
    -(x * log x) ≤ q - x - x * log q := by
  rcases hx.eq_or_lt with e|h
  · subst x
    simpa using hq.le
  have a := log_le_sub_one_of_pos (div_pos hq h)
  rw [log_div hq.ne' h.ne'] at a
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at b
  linarith

theorem bound_law {p : ℕ → ℝ} {u : ℝ} (hu : 1 < u)
    (hp : ∀ i, 0 ≤ p i) (mass : HasSum p 1)
    (mean : HasSum (fun i => p i * (i : ℝ)) (u-1)) :
    Summable (info p) ∧ ∑' i, info p i ≤ entropy u := by
  have up : 0 < u := by linarith
  have vp : 0 < u-1 := by linarith
  let r := (u-1)/u
  have rp : 0 < r := div_pos vp up
  have rl : r < 1 := (div_lt_iff₀ up).mpr (by linarith)
  let q : ℕ → ℝ := fun i => r^i / u
  have qm : HasSum q 1 := by
    have g := (hasSum_geometric_of_lt_one rp.le rl).div_const u
    have e : (1-r)⁻¹/u = 1 := by
      unfold r
      field_simp
      ; ring
    rw [e] at g
    exact g
  let f := fun i => q i - p i + p i * log u - p i * (i:ℝ) * log r
  have fm : HasSum f (entropy u) := by
    have g := ((qm.sub mass).add (mass.mul_right (log u))).sub (mean.mul_right (log r))
    have e : (1:ℝ) - 1 + 1 * log u - (u-1)*log r = entropy u := by
      unfold r entropy
      rw [log_div vp.ne' up.ne']
      ring
    rw [e] at g
    exact g
  have hle : ∀ i, info p i ≤ f i := by
    intro i
    have h := tangent (p i) (r^i/u) (hp i) (by positivity)
    rw [log_div (by positivity) up.ne', log_pow] at h
    unfold info f q
    linarith
  have hpos : ∀ i, 0 ≤ info p i := by
    intro i
    have h : p i ≤ 1 := by
      rw [← mass.tsum_eq]
      exact mass.summable.le_tsum i (fun j _ => hp j)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp i) (log_nonpos (hp i) h))
  have sm := Summable.of_nonneg_of_le hpos hle fm.summable
  exact ⟨sm, (sm.tsum_le_tsum hle fm.summable).trans_eq fm.tsum_eq⟩

theorem pressure {p : ℕ → ℝ} {u : ℝ} (hu : 1 < u)
    (hp : ∀ i, 0 ≤ p i) (mass : HasSum p 1)
    (mean : HasSum (fun i => p i * (i : ℝ)) (u-1)) :
    (∑' i, info p i) - log 3 ≤ (1+u)*log rate := by
  linarith only [(bound_law hu hp mass mean).2, entropy_line u hu]

theorem zero_mean {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (mass : HasSum p 1)
    (mean : HasSum (fun i => p i * (i : ℝ)) 0) :
    ∀ i, info p i = 0 := by
  have hz : ∀ i : ℕ, p (i+1) = 0 := by
    intro i
    have a : p (i+1) * ((i+1 : ℕ) : ℝ) ≤ 0 := by
      rw [← mean.tsum_eq]
      exact mean.summable.le_tsum (i+1) (fun j _ => mul_nonneg (hp j) (by positivity))
    exact le_antisymm (nonpos_of_mul_nonpos_left a (by positivity)) (hp _)
  have one : p 0 = 1 := by
    rw [← mass.tsum_eq, tsum_eq_single 0]
    intro i hi
    cases i with
    | zero => contradiction
    | succ i => exact hz i
  intro i
  cases i with
  | zero => simp [info, one]
  | succ i => simp [info, hz]

theorem fullPressure {p : ℕ → ℝ} {u : ℝ} (hu : 1 ≤ u)
    (hp : ∀ i, 0 ≤ p i) (mass : HasSum p 1)
    (mean : HasSum (fun i => p i * (i : ℝ)) (u-1)) :
    max 0 ((∑' i, info p i) - log 3) ≤ (1+u)*log rate := by
  have h : 0 ≤ (1+u)*log rate :=
    mul_nonneg (by linarith) (log_pos rate_gt).le
  refine max_le h ?_
  rcases hu.eq_or_lt with e|e
  · subst u
    rw [sub_self] at mean
    simp only [zero_mean hp mass mean, tsum_zero]
    linarith [log_pos (by norm_num : (1:ℝ) < 3)]
  · exact pressure e hp mass mean

end
#print axioms fullPressure
#print axioms bound_law
#print axioms pressure
end FirstHit.Geometric


namespace FirstHit.Mix
open Real Finset
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

def H (p : A → ℝ) : ℝ := ∑ i, -(p i * Real.log (p i))
def blend (w : I → ℝ) (p : I → A → ℝ) (x : A) : ℝ := ∑ i, w i * p i x

private theorem entropyTangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    -(x * log x) ≤ -(x * log m) + (m - x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa using hm.le
  have a := Real.log_le_sub_one_of_pos (div_pos hm h)
  rw [Real.log_div hm.ne' h.ne'] at a
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub x (m/x), show x * (m/x) = m by field_simp] at b
  linarith

private theorem entropyConcave (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, w i * (-(p i * log (p i))) ≤
      -((∑ i, w i * p i) * log (∑ i, w i * p i)) := by
  let m := ∑ i, w i * p i
  have h : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hw i) (hp i)
  have term (i : I) : w i * (-(p i * log (p i))) ≤
      -(w i * p i * log m) + (w i * m - w i * p i) := by
    rcases h.eq_or_lt with hm|hm
    · have hi : w i * p i ≤ m :=
        single_le_sum (f := fun j => w j * p j)
          (fun j _ => mul_nonneg (hw j) (hp j)) (mem_univ i)
      have hz := le_antisymm (hi.trans_eq hm.symm) (mul_nonneg (hw i) (hp i))
      rw [mul_neg, ← mul_assoc, hz, ← hm]
      simp
    · have a := mul_le_mul_of_nonneg_left (entropyTangent (hp i) hm) (hw i)
      linarith only [a]
  have b := sum_le_sum (s := univ) (fun i _ => term i)
  rw [sum_add_distrib, sum_neg_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sw] at b
  change _ ≤ -(m * log m)
  change _ ≤ -(m * log m) + (1*m - m) at b
  simpa using b

private theorem entropyMul (a b : ℝ) :
    -(a*b * log (a*b)) = a * (-(b * log b)) + (-(a * log a)) * b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.log_mul ha hb]
  ring

private theorem entropyRefine (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    -((∑ i, q i) * log (∑ i, q i)) ≤ ∑ i, -(q i * log (q i)) := by
  rw [sum_mul, ← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  rcases (hq i).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.log_le_log h (single_le_sum (f := q) (fun j _ => hq j) (mem_univ i))) h.le)

theorem lower (w : I → ℝ) (p : I → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ p i x) :
    ∑ i, w i * H (p i) ≤ H (blend w p) := by
  unfold H blend
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun x _ => entropyConcave w (fun i => p i x) hw sw (fun i => hp i x)

theorem upper (w : I → ℝ) (p : I → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i x, 0 ≤ p i x) (sp : ∀ i, ∑ x, p i x = 1) :
    H (blend w p) ≤ (∑ i, w i * H (p i)) + H w := by
  calc
    _ ≤ ∑ x, ∑ i, -(w i * p i x * log (w i * p i x)) := by
      unfold H blend
      exact sum_le_sum fun x _ => entropyRefine (fun i => w i * p i x)
        (fun i => mul_nonneg (hw i) (hp i x))
    _ = _ := by
      rw [sum_comm]
      unfold H
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [entropyMul, sum_add_distrib, ← mul_sum, sp i, mul_one]

/- Use the joint law p and its conditioning marginal q.
   The estimate also holds for any two families of probability vectors. -/
theorem gap {B : Type*} [Fintype B] (w : I → ℝ) (p : I → A → ℝ) (q : I → B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hp : ∀ i x, 0 ≤ p i x) (sp : ∀ i, ∑ x, p i x = 1)
    (hq : ∀ i y, 0 ≤ q i y) (sq : ∀ i, ∑ y, q i y = 1) :
    |(H (blend w p) - H (blend w q)) - (∑ i, w i * (H (p i) - H (q i)))| ≤ H w := by
  simp only [mul_sub, sum_sub_distrib]
  apply abs_le.mpr
  constructor
  · linarith only [lower w p hw sw hp, upper w q hw hq sq]
  · linarith only [upper w p hw hp sp, lower w q hw sw hq]

end
#print axioms lower
#print axioms upper
#print axioms gap
end FirstHit.Mix



namespace FirstHit.Deficit
open Finset Real
noncomputable section

variable {ι : Type*} [Fintype ι]

def H (p : ι → ℝ) : ℝ := ∑ i, -(p i * log (p i))

theorem tangent (p w : ℝ) (hp : 0 ≤ p) (hw : 0 < w) :
    -(p * log p) ≤ -(p * log w) + (w-p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using hw.le
  have t := Real.log_le_sub_one_of_pos (div_pos hw h)
  rw [Real.log_div hw.ne' h.ne'] at t
  have u := mul_le_mul_of_nonneg_right t h.le
  rw [sub_mul (w / p), div_mul_cancel₀ _ h.ne'] at u
  linarith

theorem compareEntropy (p w : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 < w i)
    (hm : ∑ i, p i = 1) (hs : ∑ i, w i ≤ 1) :
    H p ≤ ∑ i, -(p i * log (w i)) := by
  have t := sum_le_sum (s := (univ : Finset ι))
    (fun i _ => tangent (p i) (w i) (hp i) (hw i))
  rw [sum_add_distrib, sum_sub_distrib, hm] at t
  unfold H
  linarith only [hs,t]

/-- A set with uniform mass at most 1/16 carrying half the probability
forces an entropy deficit of at least log 2. -/
theorem deficit [DecidableEq ι] (p : ι → ℝ) (E : Finset ι)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (ht : 16 * E.card ≤ Fintype.card ι) (hE : 1/2 ≤ ∑ i ∈ E, p i) :
    H p ≤ log (Fintype.card ι : ℝ) - log 2 := by
  let N : ℝ := Fintype.card ι
  have ht' : (16:ℝ) * E.card ≤ N := by unfold N; exact_mod_cast ht
  have hne : 0 < E.card := by
    by_contra! he
    have a := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    rw [a, sum_empty] at hE
    norm_num at hE
  have hn : 0 < N := by
    have h' : (0:ℝ) < E.card := by exact_mod_cast hne
    linarith
  let w : ι → ℝ := fun i => (1 + (if i ∈ E then 15 else 0)) / (2*N)
  have hw : ∀ i, 0 < w i := by
    intro i
    unfold w
    split <;> positivity
  have hfilter : (univ.filter (fun i => i ∈ E)) = E := by ext; simp
  have hs : ∑ i, w i ≤ 1 := by
    unfold w
    rw [← Finset.sum_div, sum_add_distrib, ← Finset.sum_filter]
    simp only [hfilter, sum_const, card_univ, nsmul_eq_mul]
    apply (div_le_iff₀ (by positivity : 0 < 2*N)).2
    change N*1 + (E.card : ℝ)*15 ≤ 1*(2*N)
    linarith [Nat.cast_nonneg (α := ℝ) E.card]
  have lt16 : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    norm_num
  have hc : ∀ i, -(p i * log (w i)) =
      p i * (log 2 + log N) - (if i ∈ E then p i else 0) * (4 * log 2) := by
    intro i
    unfold w
    by_cases hi : i ∈ E
    · rw [ite_eq_left hi, ite_eq_left hi, show (1:ℝ)+15=16 by norm_num,
        log_div (by norm_num) (by positivity), log_mul (by norm_num) hn.ne', lt16]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi, add_zero, log_div (by norm_num) (by positivity),
        log_mul (by norm_num) hn.ne', log_one]
      ring
  have a := compareEntropy p w hp hw hm hs
  simp_rw [hc] at a
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hm, ← sum_filter,
    hfilter] at a
  change H p ≤ log N - log 2
  linarith only [a, mul_le_mul_of_nonneg_right hE (log_pos (by norm_num : (1:ℝ) < 2)).le]

end
#print axioms deficit
end FirstHit.Deficit





namespace FirstHit.Deficit
open Finset Real

/-- Finite conditional entropy event after pulling back small sections.
No independence hypothesis on the conditioning variable is needed. -/
theorem rareFlat {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (w : β → ℝ) (p : β → ι → ℝ) (E : β → Finset ι) (δ : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hp : ∀ j i, 0 ≤ p j i) (hm : ∀ j, ∑ i, p j i = 1)
    (ht : ∀ j, 16 * (E j).card ≤ Fintype.card ι)
    (hc : 1 - δ < ∑ j, w j * ∑ i ∈ E j, p j i)
    (B : Finset β)
    (hB : ∀ j ∈ B, log (Fintype.card ι : ℝ) - log 2 < H (p j)) :
    ∑ j ∈ B, w j < 2*δ := by
  classical
  have hbound : ∀ j, (if j ∈ B then w j else 0) ≤
      2*(w j - w j * ∑ i ∈ E j, p j i) := by
    intro j
    by_cases hj : j ∈ B
    · rw [ite_eq_left hj]
      have h : (∑ i ∈ E j, p j i) < 1/2 := by
        by_contra! hx
        exact (hB j hj).not_ge (deficit (p j) (E j) (hp j) (hm j) (ht j) hx)
      linarith only [mul_le_mul_of_nonneg_left h.le (hw j)]
    · rw [ite_eq_right hj]
      have h : (∑ i ∈ E j, p j i) ≤ 1 := by
        rw [← hm j]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp j i)
      linarith only [mul_le_mul_of_nonneg_left h (hw j)]
  have a := sum_le_sum (s := (univ : Finset β)) (fun j _ => hbound j)
  have hfilter : (univ.filter (fun j => j ∈ B)) = B := by ext; simp
  rw [← sum_filter, hfilter, ← mul_sum, sum_sub_distrib, hw1] at a
  linarith only [hc,a]

#print axioms rareFlat
end FirstHit.Deficit



namespace FirstHit.Words

-- The last exponent is at the head, so e :: w applies w first and e last.
def admissible : List ℕ → Prop
  | [] => True
  | e :: w => 0 < e ∧ admissible w

def offset : List ℕ → ℕ
  | [] => 0
  | e :: w => 2^e * offset w + 3^w.length

def walk (y : ℕ) : List ℕ → ℕ → Prop
  | [], x => y = x
  | e :: w, x => ∃ z, walk y w z ∧ 2^e*z = 3*x+1

def legal (y : ℕ) (w : List ℕ) : Prop :=
  2^w.sum * y ≡ offset w [MOD 3^w.length]

theorem affine (y x : ℕ) (w : List ℕ) (h : walk y w x) :
    2^w.sum*y = offset w + 3^w.length*x := by
  induction w generalizing x with
  | nil =>
    rw [walk] at h
    simpa [offset] using h
  | cons e w ih =>
    rw [walk] at h
    obtain ⟨z,hz,eq⟩ := h
    rw [List.sum_cons, List.length_cons, pow_add 2 e w.sum, mul_assoc, ih z hz, offset, pow_succ]
    calc
      _ = 2^e * offset w + 3^w.length*(2^e*z) := by ring
      _ = _ := by rw [eq]; ring

theorem prefixLegal (y e : ℕ) (w : List ℕ) (h : legal y (e::w)) :
    legal y w := by
  unfold legal at *
  rw [List.sum_cons, List.length_cons, pow_add 2 e w.sum, mul_assoc, offset, pow_succ] at h
  have a := Nat.ModEq.of_dvd (dvd_mul_right (3^w.length) 3) h
  have b : 2^e * (2^w.sum*y) ≡ 2^e * offset w [MOD 3^w.length] :=
    a.trans Nat.add_modEq_right
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)) b

theorem legal_iff (y : ℕ) (w : List ℕ) :
    legal y w ↔ ∃ x, walk y w x := by
  constructor
  · induction w with
    | nil => exact fun _ => ⟨y,rfl⟩
    | cons e w ih =>
      intro h
      obtain ⟨z,hz⟩ := ih (prefixLegal y e w h)
      unfold legal at h
      rw [List.sum_cons, List.length_cons, pow_add 2 e w.sum, mul_assoc, affine y z w hz,
        offset, pow_succ, mul_add,
        show 2^e*(3^w.length*z) = 3^w.length*(2^e*z) by ring] at h
      have a := Nat.ModEq.add_left_cancel' _ h
      have b : 3^w.length * (2^e*z) ≡ 3^w.length * 1 [MOD 3^w.length * 3] := by
        rw [mul_one]
        exact a
      have c : 2^e*z ≡ 1 [MOD 3] := Nat.ModEq.mul_left_cancel' (by positivity) b
      change 2^e*z % 3 = 1 % 3 at c
      exact ⟨(2^e*z)/3,z,hz,by omega⟩
  · rintro ⟨x,h⟩
    unfold legal
    rw [affine y x w h]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem walkPositive (y : ℕ) (w : List ℕ) (x : ℕ)
    (hw : admissible w) (hy : 0 < y) (h : walk y w x) :
    0 < x ∧ (w ≠ [] → x % 2 = 1) := by
  cases w with
  | nil =>
    rw [walk] at h
    exact ⟨by omega, fun hn => (hn rfl).elim⟩
  | cons e w =>
    rw [admissible] at hw
    rw [walk] at h
    obtain ⟨z,_,a⟩ := h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.1.ne'
    rw [pow_succ', mul_assoc] at a
    exact ⟨by omega, fun _ => by omega⟩

theorem offsetOdd (e : ℕ) (w : List ℕ) (he : 0 < e) :
    offset (e::w) % 2 = 1 := by
  have a : 3^w.length % 2 = 1 := by
    generalize w.length = n
    induction n with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [offset, pow_succ', mul_assoc]
  omega

theorem recoverPow (e f a b : ℕ) (ha : a%2 = 1) (hb : b%2 = 1)
    (h : 2^e*a = 2^f*b) : e = f := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => rfl
    | succ j =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at h
      omega
  | succ i ih =>
    cases f with
    | zero =>
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at h
      omega
    | succ j =>
      rw [pow_succ', pow_succ' 2 j, mul_assoc, mul_assoc 2 (2^j)] at h
      exact congrArg Nat.succ (ih j (by omega))

theorem offsetInjective (w v : List ℕ) (hw : admissible w) (hv : admissible v)
    (hl : w.length = v.length) (hs : w.sum = v.sum) (hc : offset w = offset v) :
    w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons f v => simp at hl
  | cons e w ih =>
    cases v with
    | nil => simp at hl
    | cons f v =>
      rw [admissible] at hw hv
      rw [List.length_cons,List.length_cons] at hl
      have hlen := Nat.succ.inj hl
      rw [List.sum_cons,List.sum_cons] at hs
      rw [offset,offset,hlen] at hc
      have hm := Nat.add_right_cancel hc
      have he : e = f := by
        cases w with
        | nil =>
          cases v with
          | nil => simpa using hs
          | cons g t => simp at hlen
        | cons g t =>
          cases v with
          | nil => simp at hlen
          | cons j r =>
            exact recoverPow e f _ _ (offsetOdd g t hw.2.1) (offsetOdd j r hv.2.1) hm
      subst f
      have h' := ih v hw.2 hv.2 hlen (Nat.add_left_cancel hs)
        (Nat.eq_of_mul_eq_mul_left (by positivity) hm)
      rw [h']

#print axioms legal_iff
#print axioms offsetInjective
end FirstHit.Words


namespace FirstHit.Words
open Finset

theorem composeRun (x a b : ℕ) :
    run x (a+b) = run (run x a) b ∧
    oddSteps x (a+b) = oddSteps x a + oddSteps (run x a) b := by
  induction b with
  | zero => simp [run, oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc, run, oddSteps, ih.1, ih.2, run, oddSteps, Nat.add_assoc]
    exact ⟨rfl, rfl⟩

theorem realized (y x : ℕ) (w : List ℕ) (hy : 0 < y)
    (hw : admissible w) (h : walk y w x) :
    run x (w.sum+w.length) = y ∧ oddSteps x (w.sum+w.length) = w.length := by
  induction w generalizing x with
  | nil =>
    rw [walk] at h
    simp [run, oddSteps, h]
  | cons e w ih =>
    have ho := (walkPositive _ _ _ hw hy h).2 (by simp)
    rw [admissible] at hw
    rw [walk] at h
    obtain ⟨z,hz,eq⟩ := h
    obtain ⟨u,v⟩ := ih z hw.2 hz
    have hx : run x 1 = 2^e*z := by simpa [run,step,ho] using eq.symm
    obtain ⟨r,s⟩ := evenTail x 1 e z hx
    have one : oddSteps x 1 = 1 := by simp [oddSteps, run, ho]
    obtain ⟨a,b⟩ := composeRun x (1+e) (w.sum+w.length)
    rw [r,u] at a
    rw [r,v,s,one] at b
    rw [List.sum_cons,List.length_cons,
      show e+w.sum+w.length.succ = 1+e+(w.sum+w.length) by omega]
    exact ⟨a,by omega⟩

theorem padded (y x l k : ℕ) (w : List ℕ) (hy : 0 < y)
    (hw : admissible w) (h : walk y w x) (hs : w.sum ≤ l) (hk : w.length = k) :
    2^(l-w.sum)*x ∈ layerSet (l+k) y k := by
  have hp := (walkPositive _ _ _ hw hy h).1
  obtain ⟨u,v⟩ := realized y x w hy hw h
  obtain ⟨r,s⟩ := evenTail (2^(l-w.sum)*x) 0 (l-w.sum) x rfl
  rw [zero_add] at r s
  obtain ⟨a,b⟩ := composeRun (2^(l-w.sum)*x) (l-w.sum) (w.sum+w.length)
  rw [r,u,show l-w.sum+(w.sum+w.length) = l+k by omega] at a
  rw [r,v,s,oddSteps,show l-w.sum+(w.sum+w.length) = l+k by omega] at b
  exact (layerSet_mem _ _ _ _).mpr ⟨⟨by positivity,a⟩,by omega⟩

theorem oddEndpoint (y x : ℕ) (w : List ℕ) (hy : y%2=1)
    (hw : admissible w) (h : walk y w x) : x%2 = 1 := by
  by_cases e : w = []
  · subst w
    rw [walk] at h
    omega
  · exact (walkPositive _ _ _ hw (by omega) h).2 e

theorem decode (x n y : ℕ) (hx : 0 < x) (hy : y%2 = 1) (h : run x n = y) :
    ∃ (w : List ℕ) (z d : ℕ), admissible w ∧ walk y w z ∧
      w.length = oddSteps x n ∧ n = w.sum+w.length+d ∧ x = 2^d*z := by
  induction n generalizing x with
  | zero =>
    rw [run] at h
    exact ⟨[],x,0,trivial,h.symm,rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := composeRun x 1 n
    rw [Nat.add_comm 1,show run x 1 = step x by rfl] at a b
    rw [show oddSteps x 1 = x % 2 by simp [oddSteps,run]] at b
    have hs : 0 < step x := by unfold step; split <;> omega
    obtain ⟨w,z,d,hw,hz,hk,hn,he⟩ := ih (step x) hs (a.symm.trans h)
    unfold step at he
    split at he
    · rename_i ex
      refine ⟨w,z,d+1,hw,hz,by omega,by omega,?_⟩
      rw [pow_succ',mul_assoc]
      omega
    · rename_i ex
      have ho := oddEndpoint y z w hy hw hz
      have hd : 0 < d := by
        by_contra! hnz
        rw [show d=0 by omega,pow_zero,one_mul] at he
        omega
      refine ⟨d::w,x,0,⟨hd,hw⟩,⟨z,hz,he.symm⟩,?_,?_,by simp⟩
      · rw [List.length_cons]; omega
      · rw [List.sum_cons,List.length_cons]; omega

theorem padded_unique (y l x z : ℕ) (w v : List ℕ) (hy : y%2 = 1)
    (hw : admissible w) (hv : admissible v)
    (hx : walk y w x) (hz : walk y v z)
    (ha : w.sum ≤ l) (hb : v.sum ≤ l) (hc : w.length = v.length)
    (he : 2^(l-w.sum)*x = 2^(l-v.sum)*z) : w = v := by
  have hd := recoverPow _ _ _ _ (oddEndpoint _ _ _ hy hw hx) (oddEndpoint _ _ _ hy hv hz) he
  rw [hd] at he
  have h := Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hs : w.sum = v.sum := by omega
  have a := affine _ _ _ hx
  rw [hs,hc,h] at a
  have b := affine _ _ _ hz
  exact offsetInjective w v hw hv hc hs (Nat.add_right_cancel (a.symm.trans b))

#print axioms realized
#print axioms padded
#print axioms decode
#print axioms padded_unique
end FirstHit.Words


namespace FirstHit.Words
open Finset
open scoped Classical

def candidates (l : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (range (l+1)).biUnion fun e => (candidates l k).image (List.cons e)

theorem candidates_mem (l k : ℕ) (w : List ℕ) (hs : w.sum ≤ l) (hk : w.length = k) :
    w ∈ candidates l k := by
  induction w generalizing k with
  | nil =>
    rw [← hk]
    simp [candidates]
  | cons e w ih =>
    rw [List.sum_cons] at hs
    rw [← hk,List.length_cons,candidates]
    exact mem_biUnion.mpr ⟨e,mem_range.mpr (by omega),
      mem_image.mpr ⟨w,ih _ (by omega) rfl,rfl⟩⟩

noncomputable def words (l k y : ℕ) :=
  (candidates l k).filter (fun w => admissible w ∧ legal y w ∧ w.sum ≤ l ∧ w.length = k)

theorem words_mem (l k y : ℕ) (w : List ℕ) :
    w ∈ words l k y ↔ admissible w ∧ legal y w ∧ w.sum ≤ l ∧ w.length = k := by
  rw [words,mem_filter]
  exact ⟨And.right,fun h => ⟨candidates_mem l k w h.2.2.1 h.2.2.2,h⟩⟩

theorem words_card (l k y : ℕ) (hy : y%2 = 1) :
    (words l k y).card = layer (l+k) y k := by
  have ex : ∀ w ∈ words l k y, ∃ x, walk y w x :=
    fun w hw => (legal_iff y w).mp ((words_mem l k y w).mp hw).2.1
  let f := fun w hw => Classical.choose (ex w hw)
  have hf : ∀ w (hw : w ∈ words l k y), walk y w (f w hw) :=
    fun w hw => Classical.choose_spec (ex w hw)
  change (words l k y).card = (layerSet (l+k) y k).card
  refine card_bij (fun w hw => 2^(l-w.sum)*f w hw) ?_ ?_ ?_
  · intro w hw
    obtain ⟨a,_,s,h⟩ := (words_mem l k y w).mp hw
    exact padded y _ l k w (by omega) a (hf w hw) s h
  · intro w hw v hv eq
    obtain ⟨aw,_,sw,kw⟩ := (words_mem l k y w).mp hw
    obtain ⟨av,_,sv,kv⟩ := (words_mem l k y v).mp hv
    exact padded_unique y l _ _ w v hy aw av (hf w hw) (hf v hv) sw sv (kw.trans kv.symm) eq
  · intro x hx
    obtain ⟨⟨hp,h⟩,hk⟩ := (layerSet_mem _ _ _ _).mp hx
    obtain ⟨w,z,d,hw,hz,hl,hn,he⟩ := decode x (l+k) y hp hy h
    have hm : w ∈ words l k y := (words_mem _ _ _ _).mpr
      ⟨hw,(legal_iff _ _).mpr ⟨z,hz⟩,by omega,by omega⟩
    have ha := (affine _ _ _ (hf w hm)).symm.trans (affine _ _ _ hz)
    have hb : f w hm = z := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel ha)
    refine ⟨w,hm,?_⟩
    rw [hb,show l-w.sum = d by omega,← he]

#print axioms words_card
end FirstHit.Words


namespace FirstHit.Words
open Real

theorem firstHit_growth_rate_of_word_bounds {u l : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 0))
    (U : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n < 12*k → 35*k < 9*n →
      ((words (n-k) k 1).card : ℝ) ≤ exp (n * log rate + u n * n))
    (L : ∀ᶠ n : ℕ in atTop,
      exp ((best n : ℝ)*(entropy optimum - log 3) - l n*n) ≤
        ((words (n-best n) (best n) 5).card : ℝ)) : FirstHitGrowthRate := by
  apply firstHit_growth_rate_of_middle_bounds hu hl
  · filter_upwards [U] with n hn
    intro k a b
    have t := hn k a b
    rw [words_card _ _ 1 (by decide), Nat.sub_add_cancel (by omega : k ≤ n)] at t
    exact t
  · filter_upwards [L] with n hn
    have a := bestAdmissible n
    rw [words_card _ _ 5 (by decide), Nat.sub_add_cancel (by omega : best n ≤ n)] at hn
    exact hn

#print axioms firstHit_growth_rate_of_word_bounds
end FirstHit.Words


namespace FirstHit.Mix
open Real Finset
noncomputable section
variable {I A : Type*} [Fintype I] [Fintype A]

private theorem strictTangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) (hne : x ≠ m) :
    -(x * log x) < -(x * log m) + (m - x) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa using hm
  let t := (m+x)/2
  have ht : 0 < t := by unfold t; positivity
  have a := Deficit.tangent x t h.le ht
  have b := mul_le_mul_of_nonneg_left (Deficit.tangent t m ht.le hm) h.le
  have c := mul_le_mul_of_nonneg_left a ht.le
  have d : 0 < (t-x)^2 := sq_pos_of_ne_zero (by unfold t; intro e; apply hne; linarith)
  apply lt_of_mul_lt_mul_left _ ht.le
  have u : m = 2*t-x := by unfold t; ring
  have v := congrArg (fun z : ℝ => z * (t-x)) u
  change m * (t-x) = (2*t-x) * (t-x) at v
  linarith only [b,c,d,v]

private theorem strictCoordinate (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ p i) (j : I) (hj : 0 < w j)
    (hd : p j ≠ ∑ i, w i * p i) :
    ∑ i, w i * (-(p i * log (p i))) <
      -((∑ i, w i * p i) * log (∑ i, w i * p i)) := by
  let m := ∑ i, w i * p i
  have hm : 0 < m := by
    have h : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hw i) (hp i)
    rcases h.eq_or_lt with e|e
    · have z : w j * p j ≤ m :=
        single_le_sum (f := fun i => w i * p i)
          (fun i _ => mul_nonneg (hw i) (hp i)) (mem_univ j)
      have t := le_antisymm (z.trans_eq e.symm) (mul_nonneg (hw j) (hp j))
      exact (hd (((mul_eq_zero.mp t).resolve_left hj.ne').trans e)).elim
    · exact e
  have a : (∑ i, w i * (-(p i * log (p i)))) <
      ∑ i, (-(w i * p i * log m) + (w i * m - w i * p i)) := by
    apply sum_lt_sum
    · intro i _
      linarith only [mul_le_mul_of_nonneg_left (Deficit.tangent (p i) m (hp i) hm) (hw i)]
    · refine ⟨j, mem_univ j, ?_⟩
      linarith only [mul_lt_mul_of_pos_left (strictTangent (hp j) hm hd) hj]
  rw [sum_add_distrib, sum_neg_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sw] at a
  change _ < -(m * log m)
  change _ < -(m * log m) + (1*m - m) at a
  simpa using a

theorem equalityComponent (w : I → ℝ) (p : I → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ p i x)
    (he : H (blend w p) = ∑ i, w i * H (p i)) (j : I) (hj : 0 < w j) :
    p j = blend w p := by
  funext y
  by_contra h
  have t : ∑ i, w i * H (p i) < H (blend w p) := by
    unfold H blend
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_lt_sum
    · intro x _
      exact entropyConcave w (fun i => p i x) hw sw (fun i => hp i x)
    · exact ⟨y, mem_univ y, strictCoordinate w (fun i => p i y) hw sw
        (fun i => hp i y) j hj h⟩
  exact (ne_of_lt t) he.symm

variable {G : Type*} [AddCommGroup G] [Fintype G]

def shiftLaw (p : G → ℝ) (y x : G) := p (x-y)
def conv (p q : G → ℝ) : G → ℝ := blend q (shiftLaw p)

theorem shiftH (p : G → ℝ) (y : G) : H (shiftLaw p y) = H p := by
  let f : G ≃ G := ⟨fun x => x-y, fun x => x+y, fun x => sub_add_cancel x y,
    fun x => add_sub_cancel_right x y⟩
  exact Equiv.sum_comp f (fun x => -(p x * log (p x)))

theorem conv_ge (p q : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sq : ∑ i, q i = 1) : H p ≤ H (conv p q) := by
  have a := lower q (shiftLaw p) hq sq (fun i x => hp (x-i))
  simp only [shiftH, ← sum_mul, sq, one_mul] at a
  exact a

theorem conv_eq_iff (p q : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sq : ∑ i, q i = 1) :
    H (conv p q) = H p ↔
      ∀ i j, 0 < q i → 0 < q j → shiftLaw p i = shiftLaw p j := by
  constructor
  · intro he i j hi hj
    have a : H (blend q (shiftLaw p)) = ∑ r, q r * H (shiftLaw p r) := by
      simp only [shiftH, ← sum_mul, sq, one_mul]
      exact he
    have t := equalityComponent q (shiftLaw p) hq sq (fun r x => hp (x-r)) a
    exact (t i hi).trans (t j hj).symm
  · intro he
    obtain ⟨i,hi⟩ : ∃ i, 0 < q i := by
      by_contra! h
      have a : ∑ i, q i ≤ 0 := sum_nonpos fun j _ => h j
      linarith
    have a : conv p q = shiftLaw p i := by
      funext x
      calc
        _ = ∑ j, q j * shiftLaw p i x := by
          unfold conv blend
          apply sum_congr rfl
          intro j _
          rcases (hq j).eq_or_lt with h|h
          · simp [← h]
          · rw [he j i h hi]
        _ = _ := by rw [← sum_mul, sq, one_mul]
    rw [a, shiftH]

end
#print axioms equalityComponent
#print axioms conv_ge
#print axioms conv_eq_iff
end FirstHit.Mix



namespace FirstHit.Chi
open Finset Real
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Pearson divergence from the uniform distribution in second-moment form. -/
def chi (p : ι → ℝ) : ℝ := (Fintype.card ι : ℝ) * (∑ i, (p i)^2) - 1

theorem chi_form [Nonempty ι] (p : ι → ℝ) (hm : ∑ i, p i = 1) :
    chi p = ∑ i, (p i - 1 / (Fintype.card ι : ℝ))^2 / (1 / (Fintype.card ι : ℝ)) := by
  let N : ℝ := Fintype.card ι
  have hn : 0 < N := by unfold N; positivity
  have hx : ∀ i, (p i - 1 / N)^2 / (1 / N) = N * (p i)^2 - 2 * p i + 1/N := by
    intro i
    field_simp
    ring
  change N * (∑ i, (p i)^2) - 1 = ∑ i, (p i - 1 / N)^2 / (1 / N)
  simp_rw [hx]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm,
    sum_const, card_univ, nsmul_eq_mul]
  rw [mul_one_div, show (Fintype.card ι : ℝ) / N = 1 from div_self hn.ne']
  ring

theorem pointwise (N p : ℝ) (hn : 0 < N) (hp : 0 ≤ p) :
    p * log N + p * log p ≤ N * p^2 - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (mul_pos hn h)) h.le
  rw [log_mul hn.ne' h.ne'] at a
  linarith only [a]

theorem entropy_le_chi [Nonempty ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, p i = 1) : log (Fintype.card ι : ℝ) - Deficit.H p ≤ chi p := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have a := sum_le_sum (s := (univ : Finset ι))
    (fun i _ => pointwise _ (p i) hn (hp i))
  rw [sum_add_distrib, ← sum_mul, hm, sum_sub_distrib, ← mul_sum, hm] at a
  unfold Deficit.H chi
  rw [sum_neg_distrib]
  linarith only [a]

/-- exp(2πi/3) in Cartesian coordinates. -/
def root3 : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem root3_sq : root3^2 = (⟨-1/2, -(Real.sqrt 3 / 2)⟩ : ℂ) := by
  rw [pow_two]
  apply Complex.ext
  · rw [Complex.mul_re]
    change (-1/2:ℝ) * (-1/2) - (√3 / 2) * (√3 / 2) = -1/2
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · rw [Complex.mul_im]
    change (-1/2:ℝ) * (√3/2) + (√3/2) * (-1/2) = -(√3/2)
    ring

def k (p : Fin 3 → ℝ) : ℝ :=
  Complex.normSq ((p 0 : ℂ) + (p 1 : ℂ) * root3 + (p 2 : ℂ) * root3^2)

theorem k_nonneg (p : Fin 3 → ℝ) : 0 ≤ k p := Complex.normSq_nonneg _

theorem fourier_coordinates (p : Fin 3 → ℝ) :
    k p = (p 0 - (p 1 + p 2)/2)^2 + (3/4)*(p 1 - p 2)^2 := by
  unfold k
  rw [root3_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, root3]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linear_combination ((p 1 - p 2)^2 / 4) * hs

theorem chi_eq_two_k (p : Fin 3 → ℝ) (hm : ∑ i, p i = 1) :
    chi p = 2 * k p := by
  rw [chi, fourier_coordinates, Fintype.card_fin, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hm
  push_cast
  linear_combination (p 0 + p 1 + p 2 + 1) * hm

theorem digitDeficit (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, p i = 1) : log 3 - Deficit.H p ≤ 2 * k p := by
  have h := entropy_le_chi p hp hm
  rw [chi_eq_two_k p hm, Fintype.card_fin] at h
  push_cast at h
  exact h

/-- Transfer from squared parent masses to the mean one-digit deficit. -/
theorem weightedDeficit (w : ι → ℝ) (p : ι → Fin 3 → ℝ) {c : ℝ} (hc : 0 < c)
    (hw : ∀ i, c ≤ w i) (hp : ∀ i j, 0 ≤ p i j) (hm : ∀ i, ∑ j, p i j = 1) :
    (∑ i, w i * (log 3 - Deficit.H (p i))) ≤
      (2/c) * ∑ i, (w i)^2 * k (p i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hn := hc.le.trans (hw i)
  refine (mul_le_mul_of_nonneg_left (digitDeficit (p i) (hp i) (hm i)) hn).trans ?_
  have h := mul_le_mul_of_nonneg_right (hw i) (mul_nonneg hn (k_nonneg (p i)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [h]

end
#print axioms chi_form
#print axioms entropy_le_chi
#print axioms chi_eq_two_k
#print axioms weightedDeficit
end FirstHit.Chi




namespace FirstHit.Chi
open Finset

/-- Three injective shifts with mass ratio at least q^4 cover the parent.
The shift may depend on the parent word. -/
theorem threeShiftMass {α : Type*} (S T : Finset α) (w : α → ℝ)
    (q : ℝ) (hw : ∀ x, 0 ≤ w x) (shift : Fin 3 → α → α)
    (hi : ∀ j, Function.Injective (shift j))
    (h : ∀ x ∈ S, ∃ j, shift j x ∈ T ∧ q^4 * w x ≤ w (shift j x)) :
    q^4 / 3 * (∑ x ∈ S, w x) ≤ ∑ y ∈ T, w y := by
  classical
  have hx : ∀ x, ∃ j, x ∈ S → shift j x ∈ T ∧ q^4 * w x ≤ w (shift j x) := by
    intro x
    by_cases hs : x ∈ S
    · obtain ⟨j, hj⟩ := h x hs
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun a => (hs a).elim⟩
  choose index hindex using hx
  let f : α → Fin 3 × α := fun x => (index x, shift (index x) x)
  have hf : Set.InjOn f S := by
    intro x _ y _ he
    have hj : index x = index y := congrArg Prod.fst he
    have e : shift (index x) x = shift (index y) y := congrArg Prod.snd he
    rw [hj] at e
    exact hi _ e
  have he : S.image f ⊆ (univ : Finset (Fin 3)) ×ˢ T := by
    intro z hz
    obtain ⟨x, hs, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _, (hindex x hs).1⟩
  have a : (∑ x ∈ S, q^4 * w x) ≤
      ∑ z ∈ (univ : Finset (Fin 3)) ×ˢ T, w z.2 :=
    sum_le_sum_of_injOn f hf he (fun x hs => (hindex x hs).2) (fun z _ _ => hw z.2)
  rw [← mul_sum, sum_product] at a
  have a : q^4 * (∑ i ∈ S, w i) ≤ ∑ _x : Fin 3, ∑ y ∈ T, w y := a
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  push_cast at a
  linarith only [a]

#print axioms threeShiftMass
end FirstHit.Chi



namespace FirstHit.Words

theorem offsetBound (w : List ℕ) : offset w < 2^w.sum * 3^w.length := by
  induction w with
  | nil => simp [offset]
  | cons e w ih =>
    rw [offset, List.length_cons, List.sum_cons, pow_succ, pow_add]
    have a := Nat.mul_lt_mul_of_pos_left ih (show 0 < (2:ℕ)^e by positivity)
    have b : 3^w.length ≤ 2^(e+w.sum) * 3^w.length :=
      Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_add, mul_assoc] at b
    rw [← mul_assoc (2^e * 2^w.sum) (3^w.length) 3,
      mul_assoc (2^e) (2^w.sum) (3^w.length)]
    omega

-- Twelve ternary digits distinguish nineteen binary places.
theorem bitBudget (a l : ℕ) (h : 12*a ≤ 19*l) : 2^a ≤ (3:ℕ)^l := by
  have p : ((2:ℕ)^a)^12 ≤ (3^l)^12 := by
    calc
      _ = 2^(12*a) := by rw [← pow_mul,Nat.mul_comm a]
      _ ≤ 2^(19*l) := Nat.pow_le_pow_right (by decide) h
      _ = (2^19)^l := pow_mul _ _ _
      _ ≤ (3^12)^l := Nat.pow_le_pow_left (by decide) _
      _ = (3^l)^12 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 12]
  by_contra! h'
  exact (not_lt.mpr p) (pow_lt_pow_left₀ h' (Nat.zero_le _) (by decide))

theorem offsetModInjective (w v : List ℕ) (l : ℕ)
    (hw : admissible w) (hv : admissible v)
    (hl : w.length = v.length) (hs : w.sum = v.sum)
    (hsize : 2^w.sum ≤ (3:ℕ)^l)
    (he : offset w ≡ offset v [MOD 3^(w.length+l)]) : w = v := by
  have a : 2^w.sum * 3^w.length ≤ 3^(w.length+l) := by
    rw [pow_add,Nat.mul_comm (3^w.length)]
    exact Nat.mul_le_mul_right _ hsize
  have b := offsetBound v
  rw [← hs,← hl] at b
  exact offsetInjective w v hw hv hl hs
    (he.eq_of_lt_of_lt ((offsetBound w).trans_le a) (b.trans_le a))

-- The quotient may be negative. Work over the integers, with the same base
-- term on the two branches after conditioning on the low digits and cost.
theorem quotientDecode (w v : List ℕ) (d l : ℕ) (B Y Z : ℤ)
    (hw : admissible w) (hv : admissible v)
    (hl : w.length = v.length) (hs : w.sum = v.sum)
    (hd : w.length ≤ d) (hsize : 12*w.sum ≤ 19*l)
    (a : (offset w : ℤ) + 3^d*Y = B)
    (b : (offset v : ℤ) + 3^d*Z = B)
    (hc : Y ≡ Z [ZMOD 3^l]) : w = v := by
  have hm : (3:ℤ)^d * Y ≡ 3^d * Z [ZMOD 3^d * 3^l] := hc.mul_left'
  have he : (offset w : ℤ) ≡ (offset v : ℤ) [ZMOD 3^d * 3^l] :=
    hm.add_right_cancel (by rw [a,b])
  rw [← pow_add] at he
  have hn : offset w ≡ offset v [MOD 3^(d+l)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact he
  exact offsetModInjective w v l hw hv hl hs (bitBudget _ _ hsize)
    (hn.of_dvd (pow_dvd_pow 3 (Nat.add_le_add_right hd l)))

theorem linearDecode (w v : List ℕ) (M : ℕ) (hw : admissible w) (hv : admissible v)
    (hl : w.length = v.length) (hs : w.sum = v.sum)
    (hcost : w.sum ≤ M*w.length)
    (he : offset w ≡ offset v [MOD 3^((M+1)*w.length)]) : w = v := by
  have hsize : 2^w.sum ≤ (3:ℕ)^(M*w.length) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) hcost)
  rw [Nat.add_mul,one_mul,Nat.add_comm (M*w.length)] at he
  exact offsetModInjective w v _ hw hv hl hs hsize he

#print axioms quotientDecode
#print axioms linearDecode
end FirstHit.Words


namespace FirstHit.Mix
open Finset Real
noncomputable section
variable {G : Type*} [Fintype G]

def digitLaw (d : G → ZMod 3) (q : G → ℝ) (z : ZMod 3) :=
  ∑ i, if d i = z then q i else 0

theorem distinctDigits (d : G → ZMod 3) (q : G → ℝ)
    (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1) (h : 0 < H (digitLaw d q)) :
    ∃ i j, 0 < q i ∧ 0 < q j ∧ d i ≠ d j := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < q i := by
    by_contra! a
    have hz : ∀ i, q i = 0 := fun i => le_antisymm (a i) (hq i)
    simp [hz] at sq
  by_contra! a
  have e (z : ZMod 3) : digitLaw d q z = if d i = z then 1 else 0 := by
    unfold digitLaw
    by_cases he : d i = z
    · rw [ite_eq_left he, ← sq]
      apply sum_congr rfl
      intro j _
      by_cases hj : 0 < q j
      · rw [ite_eq_left ((a i j hi hj).symm.trans he)]
      · simp [le_antisymm (not_lt.mp hj) (hq j)]
    · rw [ite_eq_right he]
      apply sum_eq_zero
      intro j _
      by_cases hj : 0 < q j
      · exact ite_eq_right (fun hz => he ((a i j hi hj).trans hz))
      · simp [le_antisymm (not_lt.mp hj) (hq j)]
  have z : H (digitLaw d q) = 0 := by
    unfold H
    apply sum_eq_zero
    intro j _
    rw [e]
    split <;> simp
  linarith

def reduction (a : ℕ) (ha : 0 < a) : ZMod (3^a) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 ha.ne') _

theorem unitDiff {a : ℕ} (ha : 0 < a) (x : ZMod (3^a))
    (h : reduction a ha x ≠ 0) : IsUnit x := by
  have nd : ¬ 3 ∣ x.val := by
    rintro ⟨k,hk⟩
    apply h
    rw [← ZMod.natCast_zmod_val x, map_natCast, hk, Nat.cast_mul, show ((3:ℕ) : ZMod 3) = 0 by decide, zero_mul]
  have c := (show Nat.Prime 3 by decide).coprime_pow_of_not_dvd (m := a) nd
  simpa using (ZMod.isUnit_iff_coprime x.val (3^a)).mpr c

theorem flat {m : ℕ} [NeZero m] (p : ZMod m → ℝ) (sp : ∑ i, p i = 1)
    (i j : ZMod m) (hu : IsUnit (i-j)) (hs : shiftLaw p i = shiftLaw p j) :
    H p = log (Fintype.card (ZMod m) : ℝ) := by
  have step (x : ZMod m) : p x = p (x+(i-j)) := by
    have t := congrFun hs (x+i)
    simpa [shiftLaw, ← add_sub_assoc] using t
  have key (n : ℕ) : p ((n : ZMod m)*(i-j)) = p 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← step, ih]
  have pc (x : ZMod m) : p x = p 0 := by
    obtain ⟨u,hu⟩ := hu
    have e := key (x*(↑(u⁻¹) : ZMod m)).val
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one] at e
    exact e
  have t : (Fintype.card (ZMod m) : ℝ) * p 0 = 1 := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (show ∑ _x : ZMod m, p 0 = 1 from (sum_congr rfl (fun x _ => (pc x).symm)).trans sp)
  have v : p 0 = (Fintype.card (ZMod m) : ℝ)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm, t]
  unfold H
  calc
    _ = ∑ _x : ZMod m, -(p 0 * log (p 0)) := sum_congr rfl fun x _ => by rw [pc x]
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_neg, ← mul_assoc, t, one_mul,
        v, log_inv, neg_neg]

theorem contH : Continuous (H (A := G)) := by
  unfold H
  apply continuous_finsetSum
  intro i _
  exact (Real.continuous_mul_log.comp (continuous_apply i)).neg

theorem contDigit (d : G → ZMod 3) : Continuous (digitLaw d) := by
  apply continuous_pi
  intro z
  unfold digitLaw
  apply continuous_finsetSum
  intro i _
  by_cases e : d i = z
  · simp only [ite_eq_left e]
    exact continuous_apply i
  · simp only [ite_eq_right e]
    exact continuous_const

def simplex (G : Type*) [Fintype G] : Set (G → ℝ) :=
  Set.Icc 0 (fun _ => 1) ∩ {p | ∑ i, p i = 1}

theorem compactSimplex : IsCompact (simplex G) := by
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem memSimplex (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    p ∈ simplex G := by
  refine ⟨⟨hp,fun i => ?_⟩,sp⟩
  change p i ≤ 1
  rw [← sp]
  exact single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)

theorem uniformGain (a : ℕ) (ha : 0 < a) (δ α : ℝ) (hd : 0 < δ) (ht : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ p q : ZMod (3^a) → ℝ,
      p ∈ simplex _ → q ∈ simplex _ →
      H p ≤ a * log 3 - δ → α ≤ H (digitLaw (reduction a ha) q) →
      H p + κ ≤ H (conv p q) := by
  let S := simplex (ZMod (3^a)) ∩ {p | H p ≤ a * log 3 - δ}
  let T := simplex (ZMod (3^a)) ∩ {q | α ≤ H (digitLaw (reduction a ha) q)}
  have cs : IsCompact S := compactSimplex.inter_right (isClosed_le contH continuous_const)
  have ct : IsCompact T := compactSimplex.inter_right
    (isClosed_le continuous_const (contH.comp (contDigit _)))
  let f := fun z : (ZMod (3^a) → ℝ) × (ZMod (3^a) → ℝ) =>
    H (conv z.1 z.2) - H z.1
  have cf : Continuous f := by
    apply Continuous.sub _ (contH.comp continuous_fst)
    apply Continuous.comp contH
    unfold conv blend shiftLaw
    fun_prop
  by_cases ne : (S ×ˢ T).Nonempty
  · obtain ⟨⟨p,q⟩,⟨⟨hp,h⟩,⟨hq,k⟩⟩,hm⟩ := (cs.prod ct).exists_isMinOn ne cf.continuousOn
    have pp : ∀ i, 0 ≤ p i := hp.1.1
    have pq : ∀ i, 0 ≤ q i := hq.1.1
    refine ⟨f (p,q), ?_, ?_⟩
    · apply sub_pos.mpr
      refine (conv_ge p q pp pq hq.2).lt_of_ne ?_
      intro eq
      obtain ⟨i,j,hi,hj,d⟩ := distinctDigits _ q pq hq.2 (ht.trans_le k)
      have un := unitDiff ha (i-j) (by rw [map_sub]; exact sub_ne_zero.mpr d)
      have b := flat p hp.2 i j un ((conv_eq_iff p q pp pq hq.2).mp eq.symm i j hi hj)
      rw [ZMod.card, Nat.cast_pow, log_pow] at b
      norm_num at b
      change H p ≤ a * log 3 - δ at h
      linarith only [hd,h,b]
    · intro x y hx hy h1 h2
      have t := hm (show (x,y) ∈ S ×ˢ T from ⟨⟨hx,h1⟩,⟨hy,h2⟩⟩)
      change f (p,q) ≤ H (conv x y) - H x at t
      linarith
  · exact ⟨1,one_pos,fun p q hp hq h k => (ne ⟨(p,q),⟨hp,h⟩,⟨hq,k⟩⟩).elim⟩
end
#print axioms uniformGain
end FirstHit.Mix

namespace FirstHit.Mix
open Finset

/-- Each increment is used by at most a windows. -/
theorem windowBound (G : ℕ → ℝ) (hg : Monotone G) (h0 : 0 ≤ G 0) (l a : ℕ) :
    ∑ i ∈ range l, (G (i+a) - G i) ≤ a * G (l+a) := by
  have e : ∑ i ∈ range l, (G (i+a) - G i) =
      ∑ i ∈ range a, (G (i+l) - G i) := by
    have u := sum_range_add G a l
    have v := sum_range_add G l a
    rw [Nat.add_comm a l] at u
    rw [sum_sub_distrib, sum_sub_distrib]
    have ea : (fun i => G (i+a)) = (fun i => G (a+i)) := by funext i; rw [Nat.add_comm]
    have el : (fun i => G (i+l)) = (fun i => G (l+i)) := by funext i; rw [Nat.add_comm]
    rw [ea, el]
    linarith
  rw [e]
  calc
    _ ≤ ∑ _i ∈ range a, G (l+a) := by
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      exact (sub_le_self _ (h0.trans (hg (Nat.zero_le i)))).trans (hg (by omega))
    _ = _ := by simp

theorem windowGain (G w err : ℕ → ℝ) (hg : Monotone G) (h0 : 0 ≤ G 0)
    (l a : ℕ) (κ : ℝ)
    (h : ∀ i < l, κ*w i - err i ≤ G (i+a) - G i) :
    κ * ∑ i ∈ range l, w i ≤ a * G (l+a) + ∑ i ∈ range l, err i := by
  apply sub_le_iff_le_add.mp
  rw [mul_sum, ← sum_sub_distrib]
  exact (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans (windowBound G hg h0 l a)

#print axioms windowGain
end FirstHit.Mix


namespace FirstHit.Mix
open Real Finset
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

def marg1 (r : A × B → ℝ) (x : A) := ∑ y, r (x,y)
def marg2 (r : A × B → ℝ) (y : B) := ∑ x, r (x,y)
def mi (r : A × B → ℝ) := H (marg1 r) + H (marg2 r) - H r
def rowLaw (r : A × B → ℝ) (x : A) (y : B) := r (x,y) / marg1 r x

omit [Fintype A] in
theorem marg1_nonneg (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) (x : A) :
    0 ≤ marg1 r x := sum_nonneg fun _ _ => hr _

omit [Fintype B] in
theorem marg2_nonneg (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) (y : B) :
    0 ≤ marg2 r y := sum_nonneg fun _ _ => hr _

theorem marg1_sum (r : A × B → ℝ) (sr : ∑ z, r z = 1) :
    ∑ x, marg1 r x = 1 := by
  rw [Fintype.sum_prod_type] at sr
  exact sr

theorem marg2_sum (r : A × B → ℝ) (sr : ∑ z, r z = 1) :
    ∑ y, marg2 r y = 1 := by
  unfold marg2
  rw [sum_comm]
  exact marg1_sum r sr

omit [Fintype A] in
theorem rowLaw_nonneg (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) (x : A) (y : B) :
    0 ≤ rowLaw r x y := div_nonneg (hr _) (marg1_nonneg r hr x)

omit [Fintype A] in
theorem rowLaw_mul (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) (x : A) (y : B) :
    marg1 r x * rowLaw r x y = r (x,y) := by
  by_cases h : marg1 r x = 0
  · have hle : r (x,y) ≤ marg1 r x :=
      single_le_sum (f := fun z => r (x,z)) (fun _ _ => hr _) (mem_univ y)
    rw [h, zero_mul]
    exact le_antisymm (hr _) (hle.trans_eq h)
  unfold rowLaw
  field_simp

theorem blend_rows (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) :
    blend (marg1 r) (rowLaw r) = marg2 r := by
  funext y
  unfold blend marg2
  exact sum_congr rfl fun x _ => rowLaw_mul r hr x y

theorem jointEntropy (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) :
    H r = H (marg1 r) + ∑ x, marg1 r x * H (rowLaw r x) := by
  unfold H
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have e (y : B) :
      -(r (x,y) * log (r (x,y))) =
      -(r (x,y) * log (marg1 r x)) + marg1 r x * (-(rowLaw r x y * log (rowLaw r x y))) := by
    rw [← rowLaw_mul r hr x y, entropyMul]
    ring
  simp only [e, sum_add_distrib, sum_neg_distrib, ← sum_mul, ← mul_sum, marg1]

theorem mi_nonneg (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) (sr : ∑ z, r z = 1) :
    0 ≤ mi r := by
  have a := lower (marg1 r) (rowLaw r) (marg1_nonneg r hr) (marg1_sum r sr)
    (rowLaw_nonneg r hr)
  rw [blend_rows r hr] at a
  rw [mi, jointEntropy r hr]
  linarith only [a]

theorem mi_zero (r : A × B → ℝ) (hr : ∀ z, 0 ≤ r z) (sr : ∑ z, r z = 1)
    (hz : mi r = 0) : ∀ x y, r (x,y) = marg1 r x * marg2 r y := by
  rw [mi, jointEntropy r hr] at hz
  have he : H (blend (marg1 r) (rowLaw r)) = ∑ x, marg1 r x * H (rowLaw r x) := by
    rw [blend_rows r hr]
    linarith only [hz]
  intro x y
  rw [← rowLaw_mul r hr x y]
  rcases (marg1_nonneg r hr x).eq_or_lt with h|h
  · simp [← h]
  · have a := equalityComponent (marg1 r) (rowLaw r) (marg1_nonneg r hr)
      (marg1_sum r sr) (rowLaw_nonneg r hr) he x h
    rw [blend_rows r hr] at a
    rw [a]

end
#print axioms jointEntropy
#print axioms mi_nonneg
#print axioms mi_zero
end FirstHit.Mix


namespace FirstHit.Mix
open Finset Filter Topology

/-- The width is fixed, but the length, information profile, weights and errors
may all change with the row. No positivity assumption on the errors is needed. -/
theorem windowLimit (G w err : ℕ → ℕ → ℝ) (l : ℕ → ℕ) (a : ℕ)
    (κ : ℝ) (hk : 0 < κ)
    (hg : ∀ᶠ n in atTop, Monotone (G n) ∧ 0 ≤ G n 0)
    (hi : ∀ᶠ n in atTop, ∀ i < l n,
      κ*w n i - err n i ≤ G n (i+a) - G n i)
    (ht : Tendsto (fun n => G n (l n+a) / (n:ℝ)) atTop (𝓝 0))
    (he : Tendsto (fun n => (∑ i ∈ range (l n), err n i) / (n:ℝ)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, (∑ i ∈ range (l n), w n i) < c * (n:ℝ) := by
  have h : Tendsto (fun n => (a:ℝ) * (G n (l n+a) / (n:ℝ)) +
      (∑ i ∈ range (l n), err n i) / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (a:ℝ))).mul ht).add he
  filter_upwards [hg,hi,(tendsto_order.mp h).2 _ (mul_pos hk hc),
    eventually_gt_atTop (0:ℕ)] with n hn hstep hsmall hn0
  have hgain := windowGain (G n) (w n) (err n) hn.1 hn.2 (l n) a κ hstep
  have hp : (0:ℝ) < n := by exact_mod_cast hn0
  change (a:ℝ) * (G n (l n+a) / (n:ℝ)) +
    (∑ i ∈ range (l n), err n i) / (n:ℝ) < κ*c at hsmall
  rw [← mul_div_assoc, ← add_div] at hsmall
  have hlt := hgain.trans_lt ((div_lt_iff₀ hp).mp hsmall)
  rw [mul_assoc κ c] at hlt
  exact lt_of_mul_lt_mul_left hlt hk.le

/-- Positive linear mass of good windows contradicts both normalized limits. -/
theorem windowContradiction (G w err : ℕ → ℕ → ℝ) (l : ℕ → ℕ) (a : ℕ)
    (κ c : ℝ) (hk : 0 < κ) (hc : 0 < c)
    (hg : ∀ᶠ n in atTop, Monotone (G n) ∧ 0 ≤ G n 0)
    (hi : ∀ᶠ n in atTop, ∀ i < l n,
      κ*w n i - err n i ≤ G n (i+a) - G n i)
    (hm : ∃ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ ∑ i ∈ range (l n), w n i)
    (ht : Tendsto (fun n => G n (l n+a) / (n:ℝ)) atTop (𝓝 0))
    (he : Tendsto (fun n => (∑ i ∈ range (l n), err n i) / (n:ℝ)) atTop (𝓝 0)) :
    False := by
  apply hm
  filter_upwards [windowLimit G w err l a κ hk hg hi ht he c hc] with n hn
  exact not_le_of_gt hn

#print axioms windowLimit
#print axioms windowContradiction
end FirstHit.Mix



namespace FirstHit.Transfer
open Finset Filter Asymptotics

/-- Uniform control of the error on a compact family of finite laws. -/
theorem threshold {X : Type*} [TopologicalSpace X] {S : Set X} (hs : IsCompact S)
    (I E : X → ℝ) (hi : Continuous I) (he : Continuous E)
    (hn : ∀ x ∈ S, 0 ≤ I x) (hz : ∀ x ∈ S, I x = 0 → E x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, I x < δ → |E x| ≤ ε := by
  let T := S ∩ {x | ε ≤ |E x|}
  have ht : IsCompact T := hs.inter_right (isClosed_le continuous_const he.abs)
  by_cases h : T.Nonempty
  · obtain ⟨x, hx, hmin⟩ := ht.exists_isMinOn h hi.continuousOn
    refine ⟨I x, ?_, ?_⟩
    · refine (hn x hx.1).lt_of_ne ?_
      intro a
      have b : ε ≤ |E x| := hx.2
      rw [hz x hx.1 a.symm, abs_zero] at b
      exact hε.not_ge b
    · intro y hy hyi
      exact le_of_not_gt (fun a => hyi.not_ge (hmin (show y ∈ T from ⟨hy,a.le⟩)))
  · exact ⟨1,one_pos,fun x hx _ => le_of_not_gt (fun a => h ⟨x,hx,a.le⟩)⟩

theorem weighted {ι : Type*} (S : Finset ι) (w I E : ι → ℝ)
    {M ε δ : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hi : ∀ i ∈ S, 0 ≤ I i)
    (hb : ∀ i ∈ S, |E i| ≤ M) (hs : ∀ i ∈ S, I i < δ → |E i| ≤ ε) :
    ∑ i ∈ S, w i * |E i| ≤ ε * (∑ i ∈ S, w i) + M/δ * ∑ i ∈ S, w i * I i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i h
  have a : |E i| ≤ ε + M/δ * I i := by
    by_cases b : I i < δ
    · exact (hs i h b).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hM hδ.le) (hi i h)))
    · have t := mul_le_mul_of_nonneg_left (le_of_not_gt b) (div_nonneg hM hδ.le)
      rw [div_mul_cancel₀ _ hδ.ne'] at t
      exact (hb i h).trans (t.trans (le_add_of_nonneg_left hε))
  exact (mul_le_mul_of_nonneg_left a (hw i h)).trans_eq (by ring)

/-- The index type may vary with the depth. Bounds on total mass and the
per-letter error can always be enlarged to positive constants. -/
theorem sublinear {ι : ℕ → Type*} (S : ∀ n, Finset (ι n)) (w I E : ∀ n, ι n → ℝ)
    {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hw : ∀ n i, i ∈ S n → 0 ≤ w n i)
    (hi : ∀ n i, i ∈ S n → 0 ≤ I n i)
    (hb : ∀ n i, i ∈ S n → |E n i| ≤ M)
    (ht : ∀ᶠ n in atTop, (∑ i ∈ S n, w n i) ≤ C * n)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n i, i ∈ S n → I n i < δ → |E n i| ≤ ε)
    (hI : (fun n => ∑ i ∈ S n, w n i * I n i) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n => ∑ i ∈ S n, w n i * |E n i|) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  have hε : 0 < c / (2*C) := by positivity
  obtain ⟨δ,hδ,hd⟩ := hs _ hε
  have hη : 0 < c*δ/(2*M) := by positivity
  filter_upwards [ht, hI.bound hη] with n htn hin
  have hnn : (0:ℝ) ≤ n := by positivity
  have hp : 0 ≤ ∑ i ∈ S n, w n i * |E n i| :=
    sum_nonneg (fun i h => mul_nonneg (hw n i h) (abs_nonneg _))
  have hq : 0 ≤ ∑ i ∈ S n, w n i * I n i :=
    sum_nonneg (fun i h => mul_nonneg (hw n i h) (hi n i h))
  rw [Real.norm_eq_abs, abs_of_nonneg hq, Real.norm_eq_abs, abs_of_nonneg hnn] at hin
  rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs, abs_of_nonneg hnn]
  refine (weighted (S n) (w n) (I n) (E n) hM.le hε.le hδ (hw n) (hi n)
    (hb n) (hd n)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left htn hε.le)
    (mul_le_mul_of_nonneg_left hin (div_nonneg hM.le hδ.le))).trans_eq ?_
  field_simp
  ring

#print axioms threshold
#print axioms weighted
#print axioms sublinear
end FirstHit.Transfer



namespace FirstHit.Mix
open Finset Real
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def sumLaw (r : G × G → ℝ) (z : G) := ∑ y, r (z-y,y)
def defect (r : G × G → ℝ) :=
  |H (sumLaw r) - H (conv (marg1 r) (marg2 r))|

theorem defect_zero (r : G × G → ℝ) (hr : r ∈ simplex _) (hz : mi r = 0) :
    defect r = 0 := by
  have eq : sumLaw r = conv (marg1 r) (marg2 r) := by
    funext z
    unfold sumLaw conv blend shiftLaw
    exact sum_congr rfl fun y _ =>
      (mi_zero r hr.1.1 hr.2 hz (z-y) y).trans (mul_comm _ _)
  rw [defect,eq,sub_self,abs_zero]

theorem contMI {A B : Type*} [Fintype A] [Fintype B] :
    Continuous (mi (A := A) (B := B)) := by
  have a : Continuous (marg1 (A := A) (B := B)) := by unfold marg1; fun_prop
  have b : Continuous (marg2 (A := A) (B := B)) := by unfold marg2; fun_prop
  exact ((contH.comp a).add (contH.comp b)).sub contH

theorem contDefect : Continuous (defect (G := G)) := by
  have a : Continuous (sumLaw (G := G)) := by unfold sumLaw; fun_prop
  have b : Continuous (fun r : G × G → ℝ => conv (marg1 r) (marg2 r)) := by
    unfold conv blend shiftLaw marg1 marg2
    fun_prop
  exact ((contH.comp a).sub (contH.comp b)).abs

theorem defect_control (G : Type*) [AddCommGroup G] [Fintype G] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : G × G → ℝ, r ∈ simplex _ →
      defect r ≤ ε + C * mi r := by
  let S := simplex (G × G) ∩ {r | ε ≤ defect r}
  have cs : IsCompact S := compactSimplex.inter_right (isClosed_le continuous_const contDefect)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := cs.exists_isMinOn h contMI.continuousOn
    obtain ⟨y,_,hmax⟩ := cs.exists_isMaxOn h contDefect.continuousOn
    have hx0 : 0 < mi x := by
      refine (mi_nonneg x hx.1.1.1 hx.1.2).lt_of_ne ?_
      intro e
      exact he.not_ge ((show ε ≤ defect x from hx.2).trans_eq (defect_zero x hx.1 e.symm))
    have cp : 0 ≤ defect y / mi x := div_nonneg (abs_nonneg _) hx0.le
    refine ⟨_,cp,?_⟩
    intro r hr
    by_cases a : ε ≤ defect r
    · have b : r ∈ S := ⟨hr,a⟩
      have c := mul_le_mul_of_nonneg_left (show mi x ≤ mi r from hmin b) cp
      rw [div_mul_cancel₀ _ hx0.ne'] at c
      exact (show defect r ≤ defect y from hmax b).trans
        (c.trans (le_add_of_nonneg_left he.le))
    · exact (not_le.mp a).le.trans (le_add_of_nonneg_right
        (mul_nonneg cp (mi_nonneg r hr.1.1 hr.2)))
  · refine ⟨0, le_rfl, fun r hr => ?_⟩
    rw [zero_mul,add_zero]
    exact (not_le.mp (show ¬ ε ≤ defect r from fun a => h ⟨r,hr,a⟩)).le

theorem gainWithDependence (a : ℕ) (ha : 0 < a) (δ α : ℝ) (hd : 0 < δ) (ht : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ZMod (3^a) × ZMod (3^a) → ℝ, r ∈ simplex _ →
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      (0 < w → H (marg1 r) ≤ a * log 3 - δ ∧
        α ≤ H (digitLaw (reduction a ha) (marg2 r))) →
      κ*w - (ε + C * mi r) ≤ H (sumLaw r) - H (marg1 r) := by
  obtain ⟨κ,hk,h⟩ := uniformGain a ha δ α hd ht
  refine ⟨κ,hk,?_⟩
  intro ε he
  obtain ⟨C,hC,b⟩ := defect_control (ZMod (3^a)) ε he
  refine ⟨C,hC,?_⟩
  intro r hr w hw hw1 good
  have p := memSimplex _ (marg1_nonneg r hr.1.1) (marg1_sum r hr.2)
  have q := memSimplex _ (marg2_nonneg r hr.1.1) (marg2_sum r hr.2)
  have t := (abs_le.mp (b r hr)).1
  rcases hw.eq_or_lt with e|e
  · subst w
    linarith only [t,conv_ge (marg1 r) (marg2 r) p.1.1 q.1.1 q.2]
  · obtain ⟨d,z⟩ := good e
    linarith only [t,h _ _ p q d z,mul_le_mul_of_nonneg_left hw1 hk.le]

end
#print axioms defect_control
#print axioms gainWithDependence
end FirstHit.Mix

namespace FirstHit.Mix
open Finset Real

/-- The same gain applies after conditioning on a finite label. -/
theorem conditionedGain (a : ℕ) (ha : 0 < a) (δ α : ℝ) (hd : 0 < δ) (ht : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (r : Fin m → ZMod (3^a) × ZMod (3^a) → ℝ) (p w : Fin m → ℝ),
    (∀ j, r j ∈ simplex _) → (∀ j, 0 ≤ p j) → (∑ j, p j = 1) →
    (∀ j, 0 ≤ w j) → (∀ j, w j ≤ 1) →
    (∀ j, 0 < w j → H (marg1 (r j)) ≤ a * log 3 - δ ∧
        α ≤ H (digitLaw (reduction a ha) (marg2 (r j)))) →
    κ * (∑ j, p j * w j) - (ε + C * ∑ j, p j * mi (r j)) ≤
      ∑ j, p j * (H (sumLaw (r j)) - H (marg1 (r j))) := by
  obtain ⟨κ,hk,h⟩ := gainWithDependence a ha δ α hd ht
  refine ⟨κ,hk,?_⟩
  intro ε he
  obtain ⟨C,hC,b⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro m r p w hr hp sp hw hw1 hg
  have z : ε = ∑ j, p j * ε := by rw [← sum_mul,sp,one_mul]
  rw [mul_sum, mul_sum, z, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  linarith only [mul_le_mul_of_nonneg_left
    (b (r j) (hr j) (w j) (hw j) (hw1 j) (hg j)) (hp j)]
#print axioms conditionedGain
end FirstHit.Mix

namespace FirstHit.Mix
open Finset Filter Topology

/-- A positive density of good conditional laws is incompatible with
sublinear total dependence and a sublinear final information profile. -/
theorem noLinearGain (G w I : ℕ → ℕ → ℝ) (l : ℕ → ℕ) (a : ℕ)
    (B κ c : ℝ) (hb : 0 < B) (hk : 0 < κ) (hc : 0 < c)
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ B * n)
    (hg : ∀ᶠ n in atTop, Monotone (G n) ∧ 0 ≤ G n 0)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i < l n,
      κ*w n i - (ε + C*I n i) ≤ G n (i+a) - G n i)
    (hm : ∃ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ ∑ i ∈ range (l n), w n i)
    (ht : Tendsto (fun n => G n (l n+a) / (n:ℝ)) atTop (𝓝 0))
    (he : Tendsto (fun n => (∑ i ∈ range (l n), I n i) / (n:ℝ)) atTop (𝓝 0)) :
    False := by
  let ε := κ*c/(2*B)
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC⟩ := hi ε ep
  have z : Tendsto (fun n => (a:ℝ)*(G n (l n+a)/(n:ℝ)) +
      C*((∑ i ∈ range (l n), I n i)/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (ht.const_mul (a:ℝ)).add (he.const_mul C)
  have u : ε*B = κ*c/2 := by unfold ε; field_simp
  apply hm
  filter_upwards [hg, hl, hC, (tendsto_order.mp z).2 _ (show 0 < κ*c/2 by positivity),
      eventually_gt_atTop (0:ℕ)] with n g hn h t hn0
  have v := windowGain (G n) (w n) (fun i => ε+C*I n i) g.1 g.2 (l n) a κ h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at v
  have hp : (0:ℝ) < n := by exact_mod_cast hn0
  change (a:ℝ)*(G n (l n+a)/(n:ℝ)) + C*((∑ i ∈ range (l n), I n i)/(n:ℝ)) < κ*c/2 at t
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] at t
  intro b
  linarith only [v, (div_lt_iff₀ hp).mp t, mul_le_mul_of_nonneg_left hn ep.le,
    mul_le_mul_of_nonneg_left b hk.le, congrArg (fun x : ℝ => x * n) u]

#print axioms noLinearGain
end FirstHit.Mix

namespace FirstHit.Mix
open Finset Filter Real Topology

/-- Common finite-law contradiction for the projection and stationary-law arguments.
The number of possible conditioning labels may vary with the row and position. -/
theorem conditionalWindowContradiction
    (a : ℕ) (ha : 0 < a) (δ α : ℝ) (hd : 0 < δ) (ht : 0 < α)
    (l : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    (r : ∀ n i, Fin (m n i) → ZMod (3^a) × ZMod (3^a) → ℝ)
    (p w : ∀ n i, Fin (m n i) → ℝ)
    (G : ℕ → ℕ → ℝ) (B c : ℝ) (hb : 0 < B) (hc : 0 < c)
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ B * n)
    (hg : ∀ᶠ n in atTop, Monotone (G n) ∧ 0 ≤ G n 0)
    (hr : ∀ n i, i < l n → ∀ j, r n i j ∈ simplex _)
    (hp : ∀ n i, i < l n → ∀ j, 0 ≤ p n i j)
    (sp : ∀ n i, i < l n → ∑ j, p n i j = 1)
    (hw : ∀ n i, i < l n → ∀ j, 0 ≤ w n i j ∧ w n i j ≤ 1)
    (good : ∀ n i, i < l n → ∀ j, 0 < w n i j →
      H (marg1 (r n i j)) ≤ a * log 3 - δ ∧
      α ≤ H (digitLaw (reduction a ha) (marg2 (r n i j))))
    (inc : ∀ᶠ n in atTop, ∀ i < l n,
      ∑ j, p n i j * (H (sumLaw (r n i j)) - H (marg1 (r n i j))) ≤
        G n (i+a) - G n i)
    (many : ∃ᶠ n : ℕ in atTop, c*(n:ℝ) ≤
      ∑ i ∈ range (l n), ∑ j, p n i j * w n i j)
    (small : Tendsto (fun n => G n (l n+a) / (n:ℝ)) atTop (𝓝 0))
    (weak : Tendsto (fun n =>
      (∑ i ∈ range (l n), ∑ j, p n i j * mi (r n i j)) / (n:ℝ)) atTop (𝓝 0)) :
    False := by
  obtain ⟨κ,hk,h⟩ := conditionedGain a ha δ α hd ht
  refine noLinearGain G (fun n i => ∑ j, p n i j * w n i j)
    (fun n i => ∑ j, p n i j * mi (r n i j)) l a B κ c hb hk hc hl hg ?_ many small weak
  intro ε he
  obtain ⟨C,_,b⟩ := h ε he
  refine ⟨C,?_⟩
  filter_upwards [inc] with n hn
  intro i hi
  exact (b (m n i) (r n i) (p n i) (w n i) (hr n i hi) (hp n i hi) (sp n i hi)
    (fun j => (hw n i hi j).1) (fun j => (hw n i hi j).2) (good n i hi)).trans (hn i hi)

#print axioms conditionalWindowContradiction
end FirstHit.Mix

namespace FirstHit.Stationary
open Finset Filter Topology
noncomputable section

/-- Cylinder probabilities. Letter i represents the positive exponent i+1. -/
abbrev Law := List ℕ → ℝ

def cylinder (p : Law) (w : List ℕ) (b : Bool) (i : ℕ) :=
  p (if b then i :: w else w ++ [i])

def truncated (p : Law) (w : List ℕ) (b : Bool) (k : ℕ) :=
  ∑ i ∈ range k, cylinder p w b i

def moment (p : Law) (k : ℕ) :=
  ∑ i ∈ range k, p [i] * ((i:ℝ) + 1)

/-- Finite inequalities only. Both ends of each word have the same marginal. -/
structure Tight (M : ℝ) (p : Law) : Prop where
  bounds : p ∈ Set.Icc 0 (fun _ => 1)
  empty : p [] = 1
  cost : ∀ k, moment p k ≤ M
  upper : ∀ w b k, truncated p w b k ≤ p w
  lower : ∀ w b k, p w ≤ truncated p w b k + M / ((k:ℝ)+1)

theorem trunc_cont (w : List ℕ) (b : Bool) (k : ℕ) :
    Continuous (fun p => truncated p w b k) := by
  unfold truncated cylinder
  fun_prop

theorem moment_cont (k : ℕ) : Continuous (fun p => moment p k) := by
  unfold moment
  fun_prop

theorem tight_limit {M : ℕ → ℝ} {m : ℝ} {p : ℕ → Law} {q : Law}
    (h : ∀ n, Tight (M n) (p n)) (hm : Tendsto M atTop (𝓝 m))
    (ht : Tendsto p atTop (𝓝 q)) : Tight m q := by
  have coord := tendsto_pi_nhds.mp ht
  constructor
  · exact isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun n => (h n).bounds)
  · exact tendsto_nhds_unique (coord [])
      (tendsto_const_nhds.congr (fun n => (h n).empty.symm))
  · intro k
    exact le_of_tendsto_of_tendsto' (((moment_cont k).tendsto _).comp ht) hm
      (fun n => (h n).cost k)
  · intro w b k
    exact le_of_tendsto_of_tendsto' (((trunc_cont w b k).tendsto _).comp ht) (coord w)
      (fun n => (h n).upper w b k)
  · intro w b k
    exact le_of_tendsto_of_tendsto' (coord w)
      ((((trunc_cont w b k).tendsto _).comp ht).add (hm.div_const _))
      (fun n => (h n).lower w b k)

theorem extract {M : ℕ → ℝ} {m : ℝ} (p : ℕ → Law)
    (h : ∀ n, Tight (M n) (p n)) (hm : Tendsto M atTop (𝓝 m)) :
    ∃ q : Law, Tight m q ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (p ∘ φ) atTop (𝓝 q) := by
  have c : IsCompact (Set.Icc (0 : Law) (fun _ => 1)) := isCompact_Icc
  obtain ⟨q,_,φ,hφ,t⟩ := c.tendsto_subseq (fun n => (h n).bounds)
  exact ⟨q,tight_limit (fun n => h (φ n)) (hm.comp hφ.tendsto_atTop) t,φ,hφ,t⟩

theorem Tight.consistent {M : ℝ} {p : Law} (h : Tight M p) (w : List ℕ) (b : Bool) :
    HasSum (cylinder p w b) (p w) := by
  have hp : ∀ i, 0 ≤ cylinder p w b i := fun i => h.bounds.1 _
  have hz : Tendsto (fun k : ℕ => M / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun k => le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  rw [hasSum_iff_tendsto_nat_of_nonneg hp]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun k => sub_le_iff_le_add.mpr (h.lower w b k)) (h.upper w b)
  simpa using (tendsto_const_nhds (x := p w)).sub hz

theorem Tight.letterMass {M : ℝ} {p : Law} (h : Tight M p) :
    HasSum (fun i : ℕ => p [i]) 1 := by
  have t := h.consistent [] true
  rw [h.empty] at t
  exact t
end
#print axioms extract
#print axioms Tight.consistent
end FirstHit.Stationary

namespace FirstHit.Stationary
open Finset Real
theorem Tight.pressure {M : ℝ} {p : Law} (h : Tight M p) :
    max 0 ((∑' i, Geometric.info (fun j => p [j]) i) - log 3) ≤ (1+M)*log rate := by
  let f := fun i : ℕ => p [i] * ((i:ℝ)+1)
  have hp : ∀ i, 0 ≤ p [i] := fun i => h.bounds.1 _
  have hf : ∀ i, 0 ≤ f i := fun i => mul_nonneg (hp i) (by positivity)
  have hs : Summable f := summable_of_sum_range_le hf h.cost
  let u := ∑' i, f i
  have hu : u ≤ M := by
    exact le_of_tendsto' hs.hasSum.tendsto_sum_nat h.cost
  have hl : 1 ≤ u := by
    rw [← h.letterMass.tsum_eq]
    exact h.letterMass.summable.tsum_le_tsum (fun i =>
      le_mul_of_one_le_right (hp i) (by simp)) hs
  have mean : HasSum (fun i : ℕ => p [i] * (i:ℝ)) (u-1) := by
    have t := hs.hasSum.sub h.letterMass
    convert t using 1
    funext i
    simp [f, mul_add]
  exact (Geometric.fullPressure hl hp h.letterMass mean).trans
    (mul_le_mul_of_nonneg_right (by linarith) (log_pos rate_gt).le)

#print axioms Tight.pressure
end FirstHit.Stationary


namespace FirstHit.Projection
open Real Finset Words
noncomputable section
open scoped Classical
variable {Ω A B C : Type*} [Fintype Ω]

/-- Probability assigned to an observation, including unobserved values of mass zero. -/
def law (p : Ω → ℝ) (f : Ω → A) (a : A) : ℝ :=
  ∑ i, if f i = a then p i else 0

/-- Entropy of the partition, allowing a word or a natural number as its label. -/
def ent (p : Ω → ℝ) (f : Ω → A) : ℝ :=
  ∑ i, -(p i * log (law p f (f i)))

def cond (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) : ℝ :=
  ent p (fun i => (f i, g i)) - ent p g

def loss (p : Ω → ℝ) (f : Ω → A) (z : Ω → B) (b : Ω → C) : ℝ :=
  cond p f b - cond p f z

theorem ent_eq_H [Fintype A] (p : Ω → ℝ) (f : Ω → A) :
    ent p f = Mix.H (law p f) := by
  have a (x : A) : -(law p f x * log (law p f x)) =
      ∑ i, if f i = x then -(p i * log (law p f x)) else 0 := by
    change -((∑ i, if f i = x then p i else 0) * log (law p f x)) = _
    rw [sum_mul, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  unfold Mix.H
  simp only [a]
  rw [sum_comm]
  simp [ent]

theorem samePartition (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (h : ∀ i j, f i = f j ↔ g i = g j) : ent p f = ent p g := by
  have hz (i : Ω) : law p f (f i) = law p g (g i) := by
    unfold law
    apply sum_congr rfl
    intro j _
    simp only [h j i]
  unfold ent
  simp only [hz]

theorem determined (p : Ω → ℝ) (f : Ω → A) (g : Ω → B)
    (h : ∀ i j, f i = f j → g i = g j) :
    cond p f g = ent p f - ent p g := by
  unfold cond
  congr 1
  apply samePartition
  intro i j
  simp only [Prod.mk.injEq]
  exact ⟨And.left, fun a => ⟨a, h i j a⟩⟩

/-- The two digit records determine each other once the word is given. -/
theorem digits (w : List ℕ) (a b x y l : ℕ)
    (ha : walk a w x) (hb : walk b w y) :
    a ≡ b [MOD 3^(w.length+l)] ↔ x ≡ y [MOD 3^l] := by
  constructor
  · intro h
    have t := Nat.ModEq.mul_left (2^w.sum) h
    rw [affine _ _ _ ha, affine _ _ _ hb, pow_add] at t
    have u : 3^w.length*x ≡ 3^w.length*y [MOD 3^w.length*3^l] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) t
    unfold Nat.ModEq at u
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at u
    exact mul_left_cancel₀ (show (3:ℕ)^w.length ≠ 0 by positivity) u
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow (w.length+l) w.sum (by decide : Nat.Coprime 3 2))
    rw [affine _ _ _ ha, affine _ _ _ hb, pow_add]
    apply Nat.ModEq.add_left
    unfold Nat.ModEq at h ⊢
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

variable (p : Ω → ℝ) (w : Ω → List ℕ) (a x : Ω → ℕ) (n l : ℕ)

def low (j : ℕ) (f : Ω → ℕ) (i : Ω) : ℕ := f i % 3^j

theorem blockPartition (hn : ∀ i, (w i).length = n)
    (hw : ∀ i, walk (a i) (w i) (x i)) :
    ent p (fun i => (w i, low (n+l) a i)) =
      ent p (fun i => (w i, low l x i)) := by
  apply samePartition
  intro i j
  simp only [Prod.mk.injEq]
  by_cases h : w i = w j
  · have hj := hw j
    rw [← h] at hj
    have d := digits (w i) _ _ _ _ l (hw i) hj
    rw [hn i] at d
    exact ⟨fun t => ⟨h, d.mp t.2⟩, fun t => ⟨h, d.mpr t.2⟩⟩
  · simp [h]

/-- Finite version of the entropy increment, including the one-letter case. -/
theorem increment (hn : ∀ i, (w i).length = n)
    (hw : ∀ i, walk (a i) (w i) (x i)) :
    ent p (low (n+l) a) - ent p (low l x) =
      cond p w (low l x) - cond p w (low (n+l) a) := by
  unfold cond
  rw [blockPartition p w a x n l hn hw]
  ring

theorem wordDeterminesLow (hn : ∀ i, (w i).length = n)
    (hw : ∀ i, walk (a i) (w i) (x i)) :
    cond p w (low n a) = ent p w - ent p (low n a) := by
  apply determined
  intro i j h
  have hj := hw j
  rw [← h] at hj
  have d := digits (w i) _ _ _ _ 0 (hw i) hj
  rw [hn i, Nat.add_zero] at d
  exact d.mpr (by unfold Nat.ModEq; rw [pow_zero]; omega)

/-- I(Z₀^[n+l];Wₙ | Z₀^[n]) for finite laws. -/
theorem informationLoss (hn : ∀ i, (w i).length = n)
    (hw : ∀ i, walk (a i) (w i) (x i)) :
    loss p w (low (n+l) a) (low n a) =
      ent p w - ent p (low n a) - cond p w (low (n+l) a) := by
  rw [loss, wordDeterminesLow p w a x n hn hw]

theorem lossFromIncrement (hn : ∀ i, (w i).length = n)
    (hw : ∀ i, walk (a i) (w i) (x i)) :
    loss p w (low (n+l) a) (low n a) =
      ent p w - cond p w (low l x) +
        (ent p (low (n+l) a) - ent p (low l x) - ent p (low n a)) := by
  rw [informationLoss p w a x n l hn hw, increment p w a x n l hn hw]
  ring

/-- With the three normalized entropy limits, the information loss is sublinear.
The initial law and both the word and digit depths may vary with n. -/
theorem sublinear {Ω' : ℕ → Type*} [∀ j, Fintype (Ω' j)]
    (P : ∀ j, Ω' j → ℝ) (W : ∀ j, Ω' j → List ℕ)
    (A₀ X : ∀ j, Ω' j → ℕ) (L : ℕ → ℕ) (h D : ℝ)
    (hlen : ∀ j i, (W j i).length = j)
    (hwalk : ∀ j i, walk (A₀ j i) (W j i) (X j i))
    (hW : Tendsto (fun j => ent (P j) (W j) / j) atTop (𝓝 h))
    (hA : Tendsto (fun j => ent (P j) (low j (A₀ j)) / j) atTop (𝓝 D))
    (hC : Tendsto (fun j => cond (P j) (W j) (low (j + L j) (A₀ j)) / j)
      atTop (𝓝 (h-D))) :
    Tendsto (fun j => loss (P j) (W j) (low (j + L j) (A₀ j)) (low j (A₀ j)) / j)
      atTop (𝓝 0) := by
  have t := (hW.sub hA).sub hC
  rw [sub_self] at t
  refine t.congr' ?_
  filter_upwards with j
  rw [informationLoss (P j) (W j) (A₀ j) (X j) j (L j) (hlen j) (hwalk j),
    sub_div, sub_div]

end
#print axioms ent_eq_H
#print axioms increment
#print axioms informationLoss
#print axioms lossFromIncrement
#print axioms sublinear
end FirstHit.Projection



namespace FirstHit.Mix
open Filter Topology Finset Real

/-- Control every moving average, including those that meet an exceptional prefix. -/
theorem movingUpper (F : ℕ → ℝ) (D : ℝ)
    (h : Tendsto (fun j => F (j+1) - F j) atTop (𝓝 D)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ j : ℕ, F (j+a) - F j ≤ (a:ℝ) * (D+ε) := by
  let s := D + ε/2
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp h).2 s (by unfold s; linarith))
  have hs (j b : ℕ) (hj : N ≤ j) : F (j+b) - F j ≤ (b:ℝ)*s := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      have t : F (j+b+1) - F (j+b) < s := hN (j+b) (by omega)
      linarith
  let f := fun j : ℕ => F N - F j + ((j:ℝ) - N)*s
  let C := ∑ j ∈ range N, |f j|
  have hc : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  have hv : Tendsto (fun a : ℕ => C / (a:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0:ℕ),
    (tendsto_order.mp hv).2 (ε/2) (by linarith)] with a ha ha0 hb
  intro j
  have hk : C < ε/2 * (a:ℝ) := (div_lt_iff₀ (by positivity : 0 < (a:ℝ))).mp hb
  have hu : F (j+a) - F j ≤ (a:ℝ)*s + C := by
    by_cases hj : N ≤ j
    · exact (hs j a hj).trans (le_add_of_nonneg_right hc)
    have hm : f j ≤ C := (le_abs_self _).trans
      (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))
    have ht := hs N (j+a-N) le_rfl
    rw [Nat.add_sub_of_le (by omega : N ≤ j+a), Nat.cast_sub (by omega : N ≤ j+a),
      Nat.cast_add] at ht
    unfold f at hm
    linarith
  unfold s at hu
  linarith

/-- Conditional entropy is the mean of the observed negative log likelihood. -/
theorem infoDeviation {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) (t : ℝ) :
    |H p - t| ≤ ∑ x, p x * |-log (p x) - t| := by
  have h : H p - t = ∑ x, p x * (-log (p x) - t) := by
    simp only [mul_sub, mul_neg, sum_sub_distrib, ← sum_mul, sp, one_mul, H]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (hp x)]

/-- Compare the absolute entropy deviation under coarse and fine conditioning.
Only the lower bound for mixture entropy is needed. -/
theorem coarseDeviation {I A : Type*} [Fintype I] [Fintype A]
    (w : I → ℝ) (p : I → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ p i x) (t : ℝ) :
    |H (blend w p) - t| ≤ H (blend w p) - t + 2 * ∑ i, w i * |H (p i)-t| := by
  have h := lower w p hw sw hp
  have hn : 0 ≤ ∑ i, w i * |H (p i)-t| :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
  have hb : ∑ i, w i * (t - H (p i)) ≤ ∑ i, w i * |H (p i)-t| := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [← abs_sub_comm]
    exact le_abs_self _
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sw,one_mul] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- No independence of the coarse observation and its refinement is assumed. -/
theorem coarseDeviationMean {C I A : Type*} [Fintype C] [Fintype I] [Fintype A]
    (μ : C → ℝ) (w : C → I → ℝ) (p : C → I → A → ℝ)
    (hm : ∀ x, 0 ≤ μ x) (sm : ∑ x, μ x = 1)
    (hw : ∀ x i, 0 ≤ w x i) (sw : ∀ x, ∑ i, w x i = 1)
    (hp : ∀ x i b, 0 ≤ p x i b) (t : ℝ) :
    ∑ x, μ x * |H (blend (w x) (p x)) - t| ≤
      (∑ x, μ x * H (blend (w x) (p x))) - t +
        2 * ∑ x, μ x * ∑ i, w x i * |H (p x i)-t| := by
  have ht : ∑ x, μ x * |H (blend (w x) (p x)) - t| ≤
      ∑ x, μ x * (H (blend (w x) (p x)) - t +
        2 * ∑ i, w x i * |H (p x i)-t|) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (coarseDeviation (w x) (p x) (hw x) (sw x) (hp x) t) (hm x)
  refine ht.trans_eq ?_
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,sm,one_mul]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- Uniform in the starting depth and the conditioning partition, whose three
finite alphabets may have arbitrary cardinalities. -/
theorem coarseConcentration
    (F : ℕ → ℝ) (D : ℝ)
    (h : Tendsto (fun j => F (j+1)-F j) atTop (𝓝 D)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ {C I A : Type*} [Fintype C] [Fintype I] [Fintype A], ∀ (j : ℕ) (μ : C → ℝ) (w : C → I → ℝ) (p : C → I → A → ℝ),
      (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ x i, 0 ≤ w x i) → (∀ x, ∑ i, w x i = 1) →
      (∀ x i b, 0 ≤ p x i b) →
      (∑ x, μ x * H (blend (w x) (p x))) ≤ F (j+a) - F j →
      (∑ x, μ x * ∑ i, w x i * |H (p x i)-(a:ℝ)*D|) ≤ (a:ℝ)*(ε/4) →
      (∑ x, μ x * |H (blend (w x) (p x)) - (a:ℝ)*D|) ≤ (a:ℝ)*ε := by
  filter_upwards [movingUpper F D h (ε/2) (by linarith)] with a ha
  intro C I A _ _ _ j μ w p hm sm hw sw hp hu hf
  have b := coarseDeviationMean μ w p hm sm hw sw hp ((a:ℝ)*D)
  linarith only [b,hu,hf,ha j]


/-- Positions are indexed backwards from the final digit, so δ i bounds the
expected error of replacing the observation with i+1 revealed digits.
The averaging law and the integrands may change with the row. -/
theorem timeConcentration (δ : ℕ → ℝ) (hz : Tendsto δ atTop (𝓝 0))
    (D ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ {Ω : Type*} [Fintype Ω], ∀ (μ : Ω → ℝ) (f g : ℕ → Ω → ℝ),
      (∀ x, 0 ≤ μ x) →
      (∀ i < a, (∑ x, μ x * |g i x - f i x|) ≤ δ i) →
      (∑ x, μ x * |(∑ i ∈ range a, f i x) - (a:ℝ)*D|) ≤ (a:ℝ)*(ε/2) →
      (∑ x, μ x * |(∑ i ∈ range a, g i x) - (a:ℝ)*D|) ≤ (a:ℝ)*ε := by
  let F := fun n : ℕ => ∑ i ∈ range n, δ i
  have hi : Tendsto (fun j => F (j+1)-F j) atTop (𝓝 0) := by
    simpa only [F,sum_range_succ,add_sub_cancel_left] using hz
  filter_upwards [movingUpper F 0 hi (ε/2) (by linarith)] with a ha
  intro Ω _ μ f g hm hδ hf
  have hs : ∑ i ∈ range a, δ i ≤ (a:ℝ)*(ε/2) := by
    simpa [F] using ha 0
  have ht (x : Ω) : |(∑ i ∈ range a, g i x) - (a:ℝ)*D| ≤
      (∑ i ∈ range a, |g i x - f i x|) + |(∑ i ∈ range a, f i x) - (a:ℝ)*D| := by
    have hb : |∑ i ∈ range a, (g i x - f i x)| ≤ ∑ i ∈ range a, |g i x - f i x| := abs_sum_le_sum_abs _ _
    rw [sum_sub_distrib] at hb
    exact (abs_sub_le _ (∑ i ∈ range a, f i x) _).trans (add_le_add_left hb _)
  calc
    _ ≤ ∑ x, μ x * ((∑ i ∈ range a, |g i x - f i x|) +
        |(∑ i ∈ range a, f i x) - (a:ℝ)*D|) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ht x) (hm x)
    _ = (∑ i ∈ range a, ∑ x, μ x * |g i x - f i x|) +
        ∑ x, μ x * |(∑ i ∈ range a, f i x) - (a:ℝ)*D| := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm]
    _ ≤ (∑ i ∈ range a, δ i) + (a:ℝ)*(ε/2) :=
      add_le_add (sum_le_sum fun i hi => hδ i (mem_range.mp hi)) hf
    _ ≤ _ := by linarith

/-- L¹ concentration rules out a linear expected cost on the upper tail.
The event is a full unit above the limiting mean as in A4. -/
theorem excessTail {Ω : Type*} [Fintype Ω] (μ A : Ω → ℝ) (s : ℝ) (n : ℕ)
    (hm : ∀ x, 0 ≤ μ x) (hs : 0 ≤ s) :
    (∑ x, μ x * (if (s+1)*(n:ℝ) < A x then A x else 0)) ≤
      (s+1) * ∑ x, μ x * |A x - s*(n:ℝ)| := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm (s+1) (μ x)]
  apply mul_le_mul_of_nonneg_left _ (hm x)
  split
  · rename_i h
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 ≤ A x - s*n)]
    linarith only [mul_nonneg hs (sub_nonneg.mpr h.le)]
  · exact mul_nonneg (by linarith) (abs_nonneg _)

#print axioms timeConcentration
#print axioms excessTail
#print axioms movingUpper
#print axioms coarseConcentration
end FirstHit.Mix



namespace FirstHit.Central
open Finset Filter Topology
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Law of a sum of b independent steps with common law p. -/
def walk (p : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | b+1 => Mix.conv (walk p b) p

theorem walk_mass (p : G → ℝ) (hp : ∑ i, p i = 1) (b : ℕ) :
    ∑ x, walk p b x = 1 := by
  induction b with
  | zero => simp [walk]
  | succ b ih =>
    simp only [walk, Mix.conv, Mix.blend, Mix.shiftLaw]
    rw [sum_comm]
    have a (i : G) : ∑ x, walk p b (x-i) = 1 := by
      let e : G ≃ G := ⟨fun x => x-i, fun x => x+i, fun x => sub_add_cancel x i,
        fun x => add_sub_cancel_right x i⟩
      exact (Equiv.sum_comp e (walk p b)).trans ih
    simp_rw [← mul_sum, a, mul_one]
    exact hp

theorem walk_upper (p : G → ℝ) (hp : ∑ i, p i = 1)
    (pos : ∀ i, 0 < p i) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ b x, (Fintype.card G : ℝ) * walk p b x ≤ 1 + Fintype.card G * ρ^b := by
  obtain ⟨z,_,hz⟩ := exists_min_image univ p univ_nonempty
  let N : ℝ := Fintype.card G
  let ρ := 1 - N*p z
  have hn : 0 < N := by unfold N; positivity
  have he (i : G) : 0 ≤ p i - p z := sub_nonneg.mpr (hz i (mem_univ i))
  have hr : ∑ i, (p i - p z) = ρ := by
    rw [sum_sub_distrib, hp, sum_const, card_univ, nsmul_eq_mul]
  have hρ : 0 ≤ ρ := by rw [← hr]; exact sum_nonneg (fun i _ => he i)
  refine ⟨ρ,hρ,sub_lt_self _ (mul_pos hn (pos z)),?_⟩
  intro b
  induction b with
  | zero =>
    intro x
    change N * (if x = 0 then (1:ℝ) else 0) ≤ 1 + N * ρ^0
    rw [pow_zero]
    split <;> linarith
  | succ b ih =>
    intro x
    let e : G ≃ G := ⟨fun y => x-y, fun y => x-y,
      fun y => sub_sub_cancel x y, fun y => sub_sub_cancel x y⟩
    have a : ∑ y, walk p b (x-y) = 1 :=
      (Equiv.sum_comp e (walk p b)).trans (walk_mass p hp b)
    change N * (∑ y, p y * walk p b (x-y)) ≤ 1 + N * ρ^(b+1)
    calc
      _ = ∑ y, ((p y - p z) * (N * walk p b (x-y)) + (N*p z)*walk p b (x-y)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        ring
      _ ≤ ∑ y, ((p y - p z) * (1 + N*ρ^b) + (N*p z)*walk p b (x-y)) := by
        apply sum_le_sum
        intro y _
        exact add_le_add_left (mul_le_mul_of_nonneg_left (ih (x-y)) (he y)) _
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, a, hr, pow_succ]
        have h : ρ + N * p z = 1 := by unfold ρ; ring
        linarith only [h]

variable {M : ℕ} [NeZero M]

/-- A step costs i+1 and has probability (1-q) q^i. -/
def term (q : ℝ) (x : ZMod M) (i : ℕ) : ℝ :=
  if (i : ZMod M) + 1 = x then (1-q)*q^i else 0

def residue (q : ℝ) (x : ZMod M) := ∑' i, term q x i

omit [NeZero M] in
theorem term_nonneg {q : ℝ} (h : 0 < q) (hq : q < 1)
    (x : ZMod M) (i : ℕ) : 0 ≤ term q x i := by
  unfold term
  split
  · exact mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg h.le _)
  · exact le_rfl

omit [NeZero M] in
theorem term_sum {q : ℝ} (h : 0 < q) (hq : q < 1) (x : ZMod M) :
    Summable (term q x) := by
  refine Summable.of_nonneg_of_le (term_nonneg h hq x) ?_
    ((summable_geometric_of_lt_one h.le hq).mul_left (1-q))
  intro i
  unfold term
  split
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg h.le _)

theorem residue_pos {q : ℝ} (h : 0 < q) (hq : q < 1) (x : ZMod M) :
    0 < residue q x := by
  apply (term_sum h hq x).tsum_pos (term_nonneg h hq x) (x-1).val
  rw [term, ite_eq_left (by rw [ZMod.natCast_zmod_val, sub_add_cancel])]
  exact mul_pos (sub_pos.mpr hq) (pow_pos h _)

theorem residue_mass (M : ℕ) [NeZero M] {q : ℝ} (h : 0 < q) (hq : q < 1) :
    ∑ x : ZMod M, residue q x = 1 := by
  have e (i : ℕ) : ∑ x : ZMod M, term q x i = (1-q)*q^i := by simp [term]
  unfold residue
  rw [← Summable.tsum_finsetSum (f := term (M := M) q) (s := univ)
    (fun x _ => term_sum h hq x)]
  simp_rw [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h.le hq, mul_inv_cancel₀ (sub_pos.mpr hq).ne']

/-- A common multiplicative envelope converging to one, uniform in the residue. -/
theorem geometric_mixing (M : ℕ) [NeZero M] {q : ℝ} (h : 0 < q) (hq : q < 1) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ (b : ℕ) (x : ZMod M),
      walk (residue q) b x ≤ c b / M := by
  obtain ⟨ρ,hρ,hlt,hw⟩ := walk_upper (residue q) (residue_mass M h hq) (residue_pos h hq)
  rw [ZMod.card] at hw
  refine ⟨fun b => 1 + (M : ℝ)*ρ^b, ?_, ?_⟩
  · have a := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).const_mul (M : ℝ)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add a
  · intro b x
    apply (le_div_iff₀ (by exact_mod_cast (NeZero.pos M) : (0:ℝ) < M)).mpr
    rw [mul_comm]
    exact hw b x

end
#print axioms geometric_mixing
end FirstHit.Central




namespace FirstHit.Stationary
open Finset
noncomputable section
variable {Ω : Type*} (σ : Ω ≃ Ω) (e : Ω → ℕ)

/-- Zero-based labels encode the actual costs e x + 1. -/
def path (x : Ω) : ℕ → List ℕ
  | 0 => []
  | n+1 => e x :: path (σ x) n

def advance : ℕ → Ω ≃ Ω
  | 0 => Equiv.refl Ω
  | n+1 => σ.trans (advance n)

theorem path_append (x : Ω) (n : ℕ) :
    path σ e x (n+1) = path σ e x n ++ [e (advance σ n x)] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change e x :: path σ e (σ x) (n+1) =
      e x :: (path σ e (σ x) n ++ [e (advance σ n (σ x))])
    rw [ih]

def event (w : List ℕ) (x : Ω) : ℝ :=
  if path σ e x w.length = w then 1 else 0

def rotation (b : Bool) : Ω ≃ Ω := if b then σ else Equiv.refl Ω
def probe (b : Bool) (n : ℕ) : Ω ≃ Ω := if b then Equiv.refl Ω else advance σ n

theorem event_extend (w : List ℕ) (b : Bool) (i : ℕ) (x : Ω) :
    event σ e (if b then i :: w else w ++ [i]) x =
      if e (probe σ b w.length x) = i then event σ e w (rotation σ b x) else 0 := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, event, List.length_append,
      List.length_singleton, path_append, rotation, probe, Equiv.refl_apply]
    by_cases h : e (advance σ w.length x) = i
    · simp [h]
    · have a : path σ e x w.length ++ [e (advance σ w.length x)] ≠ w ++ [i] := by
        intro t
        have v := congrArg List.reverse t
        simp at v
        exact h v.1
      simp [a,h]
  | true =>
    by_cases h : e x = i <;> simp [event, path, rotation, probe, h]

variable [Fintype Ω]

def rotLaw (w : List ℕ) : ℝ := (∑ x, event σ e w x) / Fintype.card Ω
def rotMean (e : Ω → ℕ) : ℝ := (∑ x, ((e x : ℝ)+1)) / Fintype.card Ω

theorem truncated_rot (w : List ℕ) (b : Bool) (k : ℕ) :
    truncated (rotLaw σ e) w b k =
      (∑ x, if e (probe σ b w.length x) < k then event σ e w (rotation σ b x) else 0)
        / (Fintype.card Ω : ℝ) := by
  unfold truncated cylinder rotLaw
  rw [← sum_div, sum_comm]
  simp [event_extend]

theorem moment_rot (k : ℕ) :
    moment (rotLaw σ e) k ≤ rotMean e := by
  unfold moment rotLaw rotMean
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases h : e x < k <;> simp [event, path, ite_mul, h]
  positivity

theorem rot_upper (w : List ℕ) (b : Bool) (k : ℕ) :
    truncated (rotLaw σ e) w b k ≤ rotLaw σ e w := by
  rw [truncated_rot, rotLaw, ← Equiv.sum_comp (rotation σ b) (event σ e w)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold event
  split_ifs <;> norm_num

theorem rot_lower (w : List ℕ) (b : Bool) (k : ℕ) :
    rotLaw σ e w ≤ truncated (rotLaw σ e) w b k + rotMean e / ((k:ℝ)+1) := by
  let f := fun x => (e x : ℝ) + 1
  have ht : (∑ x, event σ e w (rotation σ b x)) ≤
      (∑ x, if e (probe σ b w.length x) < k then event σ e w (rotation σ b x) else 0)
        + (∑ x, f (probe σ b w.length x)) / ((k:ℝ)+1) := by
    rw [sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hz : 0 < (k:ℝ)+1 := by positivity
    by_cases h : e (probe σ b w.length x) < k
    · rw [ite_eq_left h]
      apply le_add_of_nonneg_right
      unfold f
      positivity
    · rw [ite_eq_right h, zero_add]
      have a : (k:ℝ) ≤ e (probe σ b w.length x) := by exact_mod_cast le_of_not_gt h
      have v : event σ e w (rotation σ b x) ≤ 1 := by unfold event; split <;> norm_num
      apply v.trans
      rw [le_div_iff₀ hz, one_mul]
      exact add_le_add_left a 1
  rw [Equiv.sum_comp (rotation σ b) (event σ e w), Equiv.sum_comp (probe σ b w.length) f] at ht
  rw [truncated_rot, rotLaw, rotMean, div_right_comm (∑ x, ((e x : ℝ)+1)),
    ← add_div]
  exact div_le_div_of_nonneg_right ht (by positivity)

theorem rotTight [Nonempty Ω] : Tight (rotMean e) (rotLaw σ e) := by
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨?_,?_⟩, ?_, moment_rot σ e, rot_upper σ e, rot_lower σ e⟩
  · intro w
    change 0 ≤ rotLaw σ e w
    apply div_nonneg _ hp.le
    apply sum_nonneg
    intro x _
    unfold event
    split <;> norm_num
  · intro w
    change rotLaw σ e w ≤ 1
    rw [rotLaw, div_le_iff₀ hp, one_mul]
    calc
      _ ≤ ∑ _x : Ω, (1:ℝ) := by
        apply sum_le_sum
        intro x _
        unfold event
        split <;> norm_num
      _ = _ := by simp
  · simp [rotLaw, event, path, hp.ne']

end
#print axioms rotTight
end FirstHit.Stationary


namespace FirstHit.Words
open Finset
noncomputable section

abbrev SampleWord (l k y : ℕ) := {w // w ∈ words l k y}
abbrev Ω (l k y : ℕ) := SampleWord l k y × Fin k

def rotation (l k y : ℕ) : Equiv.Perm (Ω l k y) :=
  Equiv.prodCongr (Equiv.refl _) (finRotate k)

variable {l k y : ℕ}

def reading (w : SampleWord l k y) : Fin k ≃ Fin w.val.reverse.length :=
  finCongr (by rw [List.length_reverse,((words_mem l k y w.val).mp w.property).2.2.2])

/-- Symbols are stored last-first, while the observation starts at the first
inverse step. The geometric law uses the nonnegative label exponent minus one. -/
def e (x : Ω l k y) : ℕ := x.1.val.reverse.get (reading x.1 x.2) - 1

theorem admissible_positive (w : List ℕ) (h : admissible w) (a : ℕ) (ha : a ∈ w) :
    0 < a := by
  induction w with
  | nil => simp at ha
  | cons i w ih =>
    rw [admissible] at h
    rcases List.mem_cons.mp ha with rfl | h'
    · exact h.1
    · exact ih h.2 h'

theorem read_exponent (w : SampleWord l k y) (i : Fin k) :
    e (w,i) + 1 = w.val.reverse.get (reading w i) := by
  have ha := ((words_mem l k y w.val).mp w.property).1
  have hp := admissible_positive w.val ha _ (List.mem_reverse.mp
    (List.get_mem w.val.reverse (reading w i)))
  change w.val.reverse.get (reading w i) - 1 + 1 = _
  omega

theorem read_sum (w : SampleWord l k y) : (∑ i : Fin k, (e (w,i)+1)) = w.val.sum := by
  simp_rw [read_exponent]
  rw [Equiv.sum_comp (reading w) w.val.reverse.get, ← List.sum_ofFn,
    List.ofFn_get, List.sum_reverse]

theorem cost_sum (l k y : ℕ) :
    (∑ x : Ω l k y, ((e x : ℝ)+1)) ≤ (Fintype.card (SampleWord l k y) : ℝ)*l := by
  have ht : (∑ x : Ω l k y, (e x+1)) ≤ Fintype.card (SampleWord l k y)*l := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _w : SampleWord l k y, l := by
        apply sum_le_sum
        intro w _
        rw [read_sum]
        exact ((words_mem l k y w.val).mp w.property).2.2.1
      _ = _ := by simp
  exact_mod_cast ht

theorem rotatingMean (l k y : ℕ) (hk : 0 < k) (hw : (words l k y).Nonempty) :
    (∑ x : Ω l k y, ((e x : ℝ)+1)) / (Fintype.card (Ω l k y) : ℝ) ≤ (l:ℝ)/k := by
  obtain ⟨w,hw⟩ := hw
  let : Nonempty (SampleWord l k y) := ⟨⟨w,hw⟩⟩
  have hp : 0 < (Fintype.card (SampleWord l k y):ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact (mul_le_mul_of_nonneg_right (cost_sum l k y) (Nat.cast_nonneg (α := ℝ) k)).trans_eq
    (by ring)

theorem rotationInvariant {α : Type*} [AddCommMonoid α] (f : Ω l k y → α) :
    (∑ x, f (rotation l k y x)) = ∑ x, f x :=
  Equiv.sum_comp (rotation l k y) f

end
#print axioms rotatingMean
#print axioms rotationInvariant
end FirstHit.Words


namespace FirstHit.Stationary
open Filter Topology Real Words
noncomputable section

def empirical (l k y : ℕ) : Law := rotLaw (Words.rotation l k y) Words.e

theorem empiricalTight (l k y : ℕ) (hk : 0 < k) (hw : (words l k y).Nonempty) :
    Tight ((l:ℝ)/k) (empirical l k y) := by
  obtain ⟨w,h⟩ := hw
  let : Nonempty (Words.Ω l k y) := ⟨(⟨w,h⟩,⟨0,hk⟩)⟩
  have u := rotTight (Words.rotation l k y) Words.e
  have v : rotMean (Words.e (l := l) (k := k) (y := y)) ≤ (l:ℝ)/k :=
    rotatingMean l k y hk ⟨w,h⟩
  exact ⟨u.bounds,u.empty,fun j => (u.cost j).trans v,u.upper,
    fun z b j => (u.lower z b j).trans (add_le_add_right
      (div_le_div_of_nonneg_right v (by positivity)) _)⟩

theorem wordLimit (l k y : ℕ → ℕ) (s : ℝ)
    (hk : ∀ n, 0 < k n) (hw : ∀ n, (words (l n) (k n) (y n)).Nonempty)
    (ht : Tendsto (fun n => (l n : ℝ)/k n) atTop (𝓝 s)) :
    ∃ p : Law, Tight s p ∧
      (∀ w b, HasSum (cylinder p w b) (p w)) ∧
      max 0 ((∑' i, Geometric.info (fun j => p [j]) i) - log 3) ≤ (1+s)*log rate ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => empirical (l (φ n)) (k (φ n)) (y (φ n))) atTop (𝓝 p) := by
  obtain ⟨p,h,φ,hφ,t⟩ := extract (fun n => empirical (l n) (k n) (y n))
    (fun n => empiricalTight _ _ _ (hk n) (hw n)) ht
  exact ⟨p,h,h.consistent,h.pressure,φ,hφ,t⟩

end
#print axioms wordLimit
end FirstHit.Stationary

namespace FirstHit.Words

/-- The suffix in storage order is evaluated first. -/
theorem walkAppend (w v : List ℕ) (y x : ℕ) :
    walk y (v ++ w) x ↔ ∃ z, walk y w z ∧ walk z v x := by
  induction v generalizing x with
  | nil => simp [walk]
  | cons j v ih =>
    rw [List.cons_append,walk]
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨z,hz,hv⟩ := (ih u).mp hu
      exact ⟨z,hz,u,hv,he⟩
    · rintro ⟨z,hz,u,hv,he⟩
      exact ⟨u,(ih u).mpr ⟨z,hz,hv⟩,he⟩

theorem admissibleAppend (w v : List ℕ) (hw : admissible w) (hv : admissible v) :
    admissible (v ++ w) := by
  induction v with
  | nil => exact hw
  | cons j v ih => exact ⟨hv.1,ih hv.2⟩

/-- Return to the section of units congruent to one modulo three. -/
theorem resetUnit (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ j z : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ z % 3 = 1 ∧ 2^j*y = 3*z+1 := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r < 9 ∧ y = r + 9*q :=
    ⟨y/9, y%9, Nat.mod_lt _ (by decide), (Nat.mod_add_div y 9).symm⟩
  interval_cases r
  · omega
  · exact ⟨2,1+12*q,by norm_num; omega⟩
  · exact ⟨1,1+6*q,by norm_num; omega⟩
  · omega
  · exact ⟨6,85+192*q,by norm_num; omega⟩
  · exact ⟨3,13+24*q,by norm_num; omega⟩
  · omega
  · exact ⟨4,37+48*q,by norm_num; omega⟩
  · exact ⟨5,85+96*q,by norm_num; omega⟩

theorem padding (y k : ℕ) (hy : y % 3 ≠ 0) :
    ∃ (w : List ℕ) (z : ℕ), admissible w ∧ walk y w z ∧ w.length = k ∧
      w.sum ≤ 6*k ∧ z%3 ≠ 0 ∧ (0 < k → z%3 = 1) := by
  induction k with
  | zero => exact ⟨[], y, trivial, rfl, rfl, le_rfl, hy, by omega⟩
  | succ k ih =>
    obtain ⟨w,x,hw,hx,hl,hs,hu,_⟩ := ih
    obtain ⟨j,z,hj,h6,hz,he⟩ := resetUnit x hu
    refine ⟨j::w,z,⟨hj,hw⟩,⟨x,hx,he⟩,?_,?_,by omega,fun _ => hz⟩
    · rw [List.length_cons,hl]
    · rw [List.sum_cons]; omega

/-- Transfer any finite block family through a fixed initial word and an
endpoint-dependent extension of fixed length. Dropping the extension and
taking the next k symbols recovers the block. -/
theorem padCard (y z l k m : ℕ) (u : List ℕ) (S : Finset (List ℕ))
    (hu : admissible u) (hstart : walk y u z)
    (hS : ∀ w ∈ S, admissible w ∧ w.length = k ∧ w.sum + u.sum + 6*m ≤ l ∧
        ∃ x, walk z w x ∧ x%3 ≠ 0) :
    S.card ≤ (words l (u.length+k+m) y).card := by
  apply Finset.card_le_card_of_surjOn (fun v : List ℕ => (v.drop m).take k)
  intro w hw
  obtain ⟨ha,hk,hs,x,hx,hx3⟩ := hS w hw
  obtain ⟨v,t,hv,ht,hvm,hvs,_,_⟩ := padding x m hx3
  have h1 := (walkAppend u w y x).mpr ⟨z,hstart,hx⟩
  have h2 := (walkAppend (w++u) v y t).mpr ⟨x,h1,ht⟩
  refine ⟨v ++ (w ++ u),?_,?_⟩
  · apply (words_mem _ _ _ _).mpr
    refine ⟨admissibleAppend _ _ (admissibleAppend _ _ hu ha) hv,
      (legal_iff _ _).mpr ⟨t,h2⟩,?_,?_⟩
    · rw [List.sum_append,List.sum_append]; omega
    · rw [List.length_append,List.length_append]; omega
  · change ((v ++ (w ++ u)).drop m).take k = w
    rw [← hvm,← hk]
    simp

#print axioms walkAppend
#print axioms resetUnit
#print axioms padding
#print axioms padCard
end FirstHit.Words



namespace FirstHit.Mass
open Finset Real
noncomputable section

def geom (t : ℝ) (m s : ℕ) : ℝ :=
  (1/t)^m * ((t-1)/t)^(s-m)

theorem geom_log {t : ℝ} {m s : ℕ} (ht : 1 < t) (hs : m ≤ s) :
    log (geom t m s) =
      -(m:ℝ) * entropy t + (t*m - s) * log (t/(t-1)) := by
  have hp : 0 < t := by linarith
  have hq : 0 < t-1 := by linarith
  unfold geom entropy
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    Nat.cast_sub hs, log_div one_ne_zero hp.ne', log_one,
    log_div hq.ne' hp.ne', log_div hp.ne' hq.ne']
  ring

theorem typical_weight {t ε η : ℝ} {m s : ℕ} (ht : 1 < t) (hs : m ≤ s)
    (hs' : (t-η)*(m:ℝ) ≤ s) (he : η * log (t/(t-1)) ≤ ε) :
    geom t m s ≤ exp (-(m:ℝ) * (entropy t-ε)) := by
  have hp : 0 < t := by linarith
  have hq : 0 < t-1 := by linarith
  have hg : 0 < geom t m s := by unfold geom; positivity
  rw [← log_le_log_iff hg (exp_pos _), log_exp, geom_log ht hs]
  have ha := log_pos ((lt_div_iff₀ hq).2 (by linarith) : 1 < t/(t-1))
  linarith only [mul_le_mul_of_nonneg_right hs' ha.le,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]

def threshold (m : ℕ) (h ε : ℝ) := (1/2:ℝ) * exp ((m:ℝ)*(h-log 3-2*ε))
def floorMass (m : ℕ) (ε : ℝ) := exp (-(m:ℝ)*(log 3+ε))

theorem balance (m : ℕ) (h ε : ℝ) :
    threshold m h ε * exp (-(m:ℝ)*(h-ε)) = floorMass m ε / 2 := by
  unfold threshold floorMass
  rw [mul_assoc, ← exp_add, show (m:ℝ)*(h-log 3-2*ε) + -(m:ℝ)*(h-ε) =
      -(m:ℝ)*(log 3+ε) by ring]
  ring

theorem ballScale (m : ℕ) (ε : ℝ) :
    (3:ℝ)^(m+1) * floorMass m ε = 3*exp (-(m:ℝ)*ε) := by
  unfold floorMass
  rw [pow_succ, mul_comm ((3:ℝ)^m), mul_assoc,
    show (3:ℝ)^m = exp ((m:ℝ)*log 3) by rw [exp_natCast_mul, exp_log (by norm_num)],
    ← exp_add, show (m:ℝ)*log 3 + -(m:ℝ)*(log 3+ε) = -(m:ℝ)*ε by ring]

variable {B W : Type*}

/-- The sum is over the distinct typical words compatible with this ball. -/
theorem eq6 (m : ℕ) (h ε μ : ℝ) (S : Finset W) (r : W → ℝ)
    (hw : ∀ w ∈ S, r w ≤ exp (-(m:ℝ)*(h-ε)))
    (hb : floorMass m ε ≤ μ) (hg : μ / 2 ≤ ∑ w ∈ S, r w) :
    threshold m h ε ≤ (S.card : ℝ) := by
  apply le_of_mul_le_mul_right _ (exp_pos (-(m:ℝ)*(h-ε)))
  rw [balance]
  calc
    _ ≤ μ / 2 := by linarith only [hb]
    _ ≤ _ := hg
    _ ≤ ∑ _w ∈ S, exp (-(m:ℝ)*(h-ε)) := sum_le_sum hw
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem eq6_geometric (m : ℕ) (t η ε μ : ℝ) (S : Finset W) (r : W → ℝ)
    (s : W → ℕ) (ht : 1 < t) (he : η * log (t/(t-1)) ≤ ε)
    (hs : ∀ w ∈ S, m ≤ s w ∧ (t-η)*(m:ℝ) ≤ s w)
    (hr : ∀ w ∈ S, r w ≤ geom t m (s w))
    (hb : floorMass m ε ≤ μ) (hg : μ / 2 ≤ ∑ w ∈ S, r w) :
    threshold m (entropy t) ε ≤ (S.card : ℝ) := by
  exact eq6 m (entropy t) ε μ S r
    (fun w hw => (hr w hw).trans (typical_weight ht (hs w hw).1 (hs w hw).2 he)) hb hg

theorem smallBalls (m : ℕ) (ε : ℝ) (T : Finset B) (μ : B → ℝ)
    (hc : T.card ≤ 3^(m+1)) (ht : ∀ b ∈ T, μ b ≤ floorMass m ε) :
    ∑ b ∈ T, μ b ≤ 3*exp (-(m:ℝ)*ε) := by
  calc
    _ ≤ ∑ _b ∈ T, floorMass m ε := sum_le_sum ht
    _ = (T.card : ℝ) * floorMass m ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3:ℝ)^(m+1) * floorMass m ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (exp_pos _).le
    _ = _ := ballScale m ε

/-- If the atypical mass is at most δ, the balls for which fewer than half
the words are typical (by mass) have total mass at most 2δ. -/
theorem lowFraction (D T : Finset B) (μ g : B → ℝ) (δ : ℝ)
    (hsub : T ⊆ D) (hle : ∀ b ∈ D, g b ≤ μ b)
    (hbad : ∀ b ∈ T, g b ≤ μ b / 2)
    (hδ : ∑ b ∈ D, (μ b - g b) ≤ δ) :
    ∑ b ∈ T, μ b ≤ 2 * δ := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun b => μ b - g b) hsub
    (fun b hb _ => sub_nonneg.mpr (hle b hb))
  calc
    _ ≤ ∑ b ∈ T, 2 * (μ b - g b) :=
      sum_le_sum fun b hb => by linarith only [hbad b hb]
    _ = 2 * ∑ b ∈ T, (μ b - g b) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans hδ) (by norm_num)

/-- Direct estimate on the total mass of the balls with too few words.
No conditioning on a zero-mass ball is required. -/
theorem fewWords (m : ℕ) (h ε δ : ℝ) (D T : Finset B) (μ : B → ℝ)
    (S : B → Finset W) (r : B → W → ℝ)
    (hc : D.card ≤ 3^(m+1)) (hsub : T ⊆ D)
    (hw : ∀ b ∈ T, ∀ w ∈ S b, r b w ≤ exp (-(m:ℝ)*(h-ε)))
    (hle : ∀ b ∈ D, ∑ w ∈ S b, r b w ≤ μ b)
    (hδ : ∑ b ∈ D, (μ b - ∑ w ∈ S b, r b w) ≤ δ)
    (hfew : ∀ b ∈ T, ((S b).card : ℝ) ≤ threshold m h ε) :
    ∑ b ∈ T, μ b ≤ δ + 3*exp (-(m:ℝ)*ε)/2 := by
  let g := fun b => ∑ w ∈ S b, r b w
  have hg : ∀ b ∈ T, 2*g b ≤ floorMass m ε := by
    intro b hb
    have t : g b ≤ floorMass m ε / 2 := by
      calc
        _ ≤ ∑ _w ∈ S b, exp (-(m:ℝ)*(h-ε)) := sum_le_sum (hw b hb)
        _ = ((S b).card : ℝ) * exp (-(m:ℝ)*(h-ε)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ threshold m h ε * exp (-(m:ℝ)*(h-ε)) :=
          mul_le_mul_of_nonneg_right (hfew b hb) (exp_pos _).le
        _ = _ := balance m h ε
    linarith only [t]
  have a := smallBalls m ε T (fun b => 2*g b) ((card_le_card hsub).trans hc) hg
  rw [← mul_sum] at a
  have c : ∑ b ∈ T, (μ b - g b) ≤ δ :=
    (sum_le_sum_of_subset_of_nonneg (f := fun b => μ b - g b) hsub
      (fun b hb _ => sub_nonneg.mpr (hle b hb))).trans hδ
  rw [sum_sub_distrib] at c
  linarith only [a,c]

end
#print axioms eq6_geometric
#print axioms fewWords
end FirstHit.Mass



namespace FirstHit.Words
open Finset

/-- A complete block both starts and ends at a number equal to 1 modulo 3. -/
def ballStep (w : List ℕ) (z t : ℕ) : Prop :=
  walk (1+3*z) w (1+3*t)

theorem walk_of_affine (w : List ℕ) (y x : ℕ)
    (h : 2^w.sum*y = offset w + 3^w.length*x) : walk y w x := by
  have a : legal y w := by
    rw [legal, h]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := (legal_iff y w).mp a
  have e : v = x := Nat.eq_of_mul_eq_mul_left (by positivity)
    (Nat.add_left_cancel ((affine _ _ _ hv).symm.trans h))
  exact e ▸ hv

theorem ballTest (w : List ℕ) (z : ℕ) :
    (∃ t, ballStep w z t) ↔
      2^w.sum*(1+3*z) ≡ offset w + 3^w.length [MOD 3^(w.length+1)] := by
  constructor
  · rintro ⟨t,ht⟩
    have a := affine (1+3*z) (1+3*t) w ht
    rw [a, show offset w + 3^w.length*(1+3*t) =
      (offset w + 3^w.length) + 3^(w.length+1)*t by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  · intro h
    rw [pow_succ] at h
    have a : legal (1+3*z) w :=
      (h.of_dvd (dvd_mul_right (3^w.length) 3)).trans Nat.add_modEq_right
    obtain ⟨x,hx⟩ := (legal_iff _ _).mp a
    rw [affine _ _ _ hx] at h
    have b : 3^w.length * x ≡ 3^w.length * 1 [MOD 3^w.length * 3] := by
      rw [mul_one]
      exact Nat.ModEq.add_left_cancel' _ h
    have c : x ≡ 1 [MOD 3] := Nat.ModEq.mul_left_cancel' (by positivity) b
    change x % 3 = 1 % 3 at c
    refine ⟨x/3, ?_⟩
    unfold ballStep
    rw [show 1+3*(x/3) = x by omega]
    exact hx

/-- Whenever the word is used once, its full domain is exactly one ball. -/
theorem ballDomain {w : List ℕ} {b t : ℕ} (hb : ballStep w b t) (z : ℕ) :
    (∃ u, ballStep w z u) ↔ z ≡ b [MOD 3^w.length] := by
  have a := (ballTest w b).mp ⟨t,hb⟩
  rw [ballTest, pow_succ']
  rw [pow_succ'] at a
  constructor
  · intro hz
    have h : 1+3*z ≡ 1+3*b [MOD 3*3^w.length] := Nat.ModEq.cancel_left_of_coprime
      (by rw [← pow_succ']; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2))
      (hz.trans a.symm)
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' 1 h)
  · intro hz
    exact (((hz.mul_left' 3).add_left 1).mul_left (2^w.sum)).trans a

theorem uniqueBall {w : List ℕ} {z t : ℕ} (h : ballStep w z t) :
    ∃! b : ℕ, b < 3^w.length ∧ ∃ u, ballStep w b u := by
  have e := Nat.mod_modEq z (3^w.length)
  have l : z % 3^w.length < 3^w.length := Nat.mod_lt _ (by positivity)
  refine ⟨z % 3^w.length, ⟨l,(ballDomain h _).mpr e⟩, ?_⟩
  intro b hb
  exact (((ballDomain h b).mp hb.2).trans e.symm).eq_of_lt_of_lt hb.1 l

theorem ballAffine {w : List ℕ} {b t : ℕ} (hb : ballStep w b t) (Z u : ℕ) :
    ballStep w (b+3^w.length*Z) u ↔ u = t+2^w.sum*Z := by
  have a := affine (1+3*b) (1+3*t) w hb
  have e : 2^w.sum*(1+3*(b+3^w.length*Z)) =
      offset w + 3^w.length*(1+3*(t+2^w.sum*Z)) := by
    linarith only [a]
  constructor
  · intro h
    have c := affine (1+3*(b+3^w.length*Z)) (1+3*u) w h
    have d : 1+3*u = 1+3*(t+2^w.sum*Z) :=
      Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel (c.symm.trans e))
    omega
  · intro h
    subst u
    exact walk_of_affine _ _ _ e

/-- At every finite precision the remaining coordinates are permuted. -/
noncomputable def branchPerm (w : List ℕ) (t l : ℕ) : ZMod (3^l) ≃ ZMod (3^l) :=
  let a : (ZMod (3^l))ˣ :=
    ZMod.unitOfCoprime (2^w.sum) (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
  { toFun := fun x => t + (a : ZMod (3^l))*x
    invFun := fun y => (↑a⁻¹ : ZMod (3^l))*(y-t)
    left_inv := by intro x; simp [← mul_assoc]
    right_inv := by intro x; simp [← mul_assoc] }

theorem branchAction {w : List ℕ} {b t : ℕ} (hb : ballStep w b t) {Z u : ℕ}
    (hu : ballStep w (b+3^w.length*Z) u) (l : ℕ) :
    (u : ZMod (3^l)) = branchPerm w t l Z := by
  rw [(ballAffine hb _ _).mp hu, Nat.cast_add, Nat.cast_mul]
  rfl

theorem branchUniform (w : List ℕ) (t l : ℕ) (g : ZMod (3^l) → ℝ) :
    ∑ x, g (branchPerm w t l x) = ∑ x, g x :=
  Equiv.sum_comp (branchPerm w t l) g

#print axioms uniqueBall
#print axioms branchAction
#print axioms branchUniform
end FirstHit.Words




namespace FirstHit.Mass
open Real Finset Words Filter Topology
noncomputable section

/-- At the optimizing parameter the geometric weight is a fixed exponential
discount in ordinary time, times the mass of one ternary cylinder. -/
theorem optimalWeight {k s : ℕ} (hs : k ≤ s) :
    (3:ℝ)^k * geom optimum k s = exp (-((k:ℝ)+s)*log rate) := by
  have ht : 1 < optimum := by linarith [optimum_gt]
  have ht' : 0 < optimum := by linarith
  have ht'' : 0 < optimum-1 := by linarith
  have hg : 0 < geom optimum k s := by unfold geom; positivity
  have hh : entropy optimum = (1+optimum)*log rate + log 3 :=
    sub_eq_iff_eq_add.mp entropy_attained
  rw [← exp_log (by positivity : 0 < (3:ℝ)^k * geom optimum k s),
    log_mul (by positivity) hg.ne', log_pow, geom_log ht hs, ← rate_id, hh]
  congr 1
  ring

theorem length_le_sum (w : List ℕ) (ha : admissible w) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [admissible] at ha
    rw [List.length_cons, List.sum_cons]
    have h := ih ha.2
    omega

def ballWeight (l k y : ℕ) : ℝ :=
  (3:ℝ)^k * ∑ w ∈ words l k y, geom optimum k w.sum

theorem ballWeight_eq (l k y : ℕ) :
    ballWeight l k y =
      ∑ w ∈ words l k y, exp (-((k:ℝ)+w.sum)*log rate) := by
  rw [ballWeight, mul_sum]
  apply sum_congr rfl
  intro w hw
  obtain ⟨a,_,_,h⟩ := (words_mem l k y w).mp hw
  exact optimalWeight (h ▸ length_le_sum w a)

theorem card_of_ballWeight (l k y : ℕ) :
    ((words l k y).card : ℝ) ≤ exp (((l:ℝ)+k)*log rate) * ballWeight l k y := by
  rw [ballWeight_eq, mul_sum]
  calc
    _ = ∑ _w ∈ words l k y, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro w hw
      have h : (w.sum:ℝ) ≤ l := by exact_mod_cast ((words_mem l k y w).mp hw).2.2.1
      rw [← exp_add]
      exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_right h (log_pos rate_gt).le])

theorem middle_of_ballWeight {u : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n < 12*k → 35*k < 9*n →
      ballWeight (n-k) k 1 ≤ exp (u n*n)) : Middle u := by
  filter_upwards [h] with n hn
  intro k hk hk'
  have a := card_of_ballWeight (n-k) k 1
  have b : k ≤ n := by omega
  rw [words_card _ _ 1 (by decide), Nat.sub_add_cancel b, Nat.cast_sub b,
    sub_add_cancel] at a
  rw [exp_add]
  exact a.trans (mul_le_mul_of_nonneg_left (hn k hk hk') (exp_pos _).le)

theorem growth_of_ballWeight {u l : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n < 12*k → 35*k < 9*n →
      ballWeight (n-k) k 1 ≤ exp (u n*n)) (L : LowerInput l) : FirstHitGrowthRate :=
  firstHit_growth_rate_of_middle_bounds hu hl (middle_of_ballWeight h) L

end
#print axioms optimalWeight
#print axioms card_of_ballWeight
#print axioms middle_of_ballWeight
#print axioms growth_of_ballWeight
end FirstHit.Mass



namespace FirstHit.Budget
open Finset Real
noncomputable section

theorem digitBound (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    Chi.k p ≤ 1 := by
  have a : ∑ i, (p i)^2 ≤ 1 := by
    refine le_trans ?_ sp.le
    apply sum_le_sum
    intro i hi
    have b : p i ≤ 1 := (single_le_sum (f := p) (fun j _ => hp j) hi).trans_eq sp
    rw [pow_two]
    exact mul_le_of_le_one_right (hp i) b
  have h := Chi.chi_eq_two_k p sp
  rw [Chi.chi, Fintype.card_fin] at h
  push_cast at h
  linarith

variable {A : Type*} [Fintype A]

/-- Mean square at primitive frequencies, expressed in the last digit. -/
def energy (p : A × Fin 3 → ℝ) :=
  ∑ x, (Mix.marg1 p x)^2 * Chi.k (Mix.rowLaw p x)

theorem energyLe (p : A × Fin 3 → ℝ) (hp : ∀ z, 0 ≤ p z) (sp : ∑ z, p z = 1)
    (b : A) (hb : ∀ x, Mix.marg1 p x ≤ Mix.marg1 p b) :
    energy p ≤ Mix.marg1 p b := by
  calc
    _ ≤ ∑ x, Mix.marg1 p x * Mix.marg1 p b := by
      unfold energy
      apply sum_le_sum
      intro x _
      by_cases hx : Mix.marg1 p x = 0
      · simp [hx]
      have a : ∑ j, Mix.rowLaw p x j = 1 := by
        unfold Mix.rowLaw
        rw [← sum_div]
        exact div_self hx
      have h := digitBound _ (Mix.rowLaw_nonneg p hp x) a
      refine (mul_le_of_le_one_right (sq_nonneg _) h).trans ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hb x) (Mix.marg1_nonneg p hp x)
    _ = _ := by rw [← sum_mul, Mix.marg1_sum p sp, one_mul]

/-- The reference subprobability puts 1/6 on each of the three
children of the heaviest parent and 1/(6·3^m) on other leaves. -/
theorem blockBound [Nonempty A] (m : ℕ) (hc : Fintype.card (A × Fin 3) = 3^m)
    (p : A × Fin 3 → ℝ) (hp : ∀ z, 0 ≤ p z) (sp : ∑ z, p z = 1) :
    Mix.H p ≤ log 6 + (1-energy p) * (m * log 3) := by
  classical
  obtain ⟨b,_,hb⟩ := exists_max_image univ (Mix.marg1 p) univ_nonempty
  have ek := energyLe p hp sp b (fun x => hb x (mem_univ x))
  let w : A × Fin 3 → ℝ := fun z => if z.1 = b then 1/6 else 1/(6*3^m)
  have hw : ∀ z, 0 < w z := by
    intro z
    unfold w
    split <;> positivity
  have sw : ∑ z, w z ≤ 1 := by
    calc
      _ ≤ ∑ z : A × Fin 3, ((if z.1 = b then (1:ℝ)/6 else 0) + 1/(6*3^m)) := by
        apply sum_le_sum
        intro z _
        unfold w
        split
        · exact le_add_of_nonneg_right (by positivity)
        · rw [zero_add]
      _ ≤ 1 := by
        rw [sum_add_distrib, sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, Fintype.sum_prod_type]
        have h : (3:ℝ)^m * (1/(6*3^m)) = 1/6 := by field_simp
        rw [h]
        rw [sum_comm]
        have hs : (∑ x : A, if x = b then (1:ℝ)/6 else 0) = 1/6 := by simp
        change (∑ _ : Fin 3, ∑ x : A, if x = b then (1:ℝ)/6 else 0) + 1/6 ≤ 1
        rw [sum_const, card_univ, hs, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have e (z : A × Fin 3) : -(p z * log (w z)) =
      p z * log 6 + p z * (m * log 3) - (if z.1 = b then p z else 0) * (m * log 3) := by
    unfold w
    by_cases he : z.1 = b
    · rw [ite_eq_left he, ite_eq_left he, one_div, log_inv]
      ring
    · rw [ite_eq_right he, ite_eq_right he, one_div, log_inv, log_mul (by norm_num)
        (by positivity), log_pow]
      ring
  have sm : ∑ z : A × Fin 3, (if z.1 = b then p z else 0) = Mix.marg1 p b := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [Mix.marg1]
  have t := Deficit.compareEntropy p w hp hw sp sw
  simp_rw [e] at t
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, sp, sm] at t
  change Deficit.H p ≤ _
  have a : 0 ≤ (m:ℝ) * log 3 := mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num)).le
  linarith only [t, mul_le_mul_of_nonneg_right ek a]

/-- Adding the overlapping m-digit inequalities counts each deficit at
most m times. D(t) is t*log(3) minus the entropy of the first t digits. -/
theorem windowBudget (D K : ℕ → ℝ) (m l r : ℕ)
    (hd : Monotone D) (h0 : 0 ≤ D 0)
    (h : ∀ i < l, (m:ℝ)*log 3*K (r+i) - log 6 ≤ D (r+i+m) - D (r+i)) :
    (m:ℝ)*log 3 * (∑ i ∈ range l, K (r+i)) ≤ (m:ℝ)*D (r+l+m) + l*log 6 := by
  have v := Mix.windowGain (fun i => D (r+i)) (fun i => K (r+i)) (fun _ => log 6)
    (fun _ _ hij => hd (Nat.add_le_add_left hij r))
    (h0.trans (hd (Nat.zero_le _))) l m ((m:ℝ)*log 3)
    (fun i hi => by simpa only [Nat.add_assoc] using h i hi)
  simpa only [Nat.add_assoc, sum_const, card_range, nsmul_eq_mul] using v

end
#print axioms blockBound
#print axioms windowBudget
end FirstHit.Budget



namespace FirstHit.Stationary
open Filter Real Words
open scoped Topology
theorem excessLimit (n k : ℕ → ℕ) (δ : ℝ)
    (h : ∀ i, n i < 12*k i ∧ 35*k i < 9*n i ∧
      exp (n i * log rate + δ*n i) < (layer (n i) 1 (k i) : ℝ)) :
    ∃ s ∈ Set.Icc (26/9 : ℝ) 11, ∃ p : Law, Tight s p ∧
      (∀ w b, HasSum (cylinder p w b) (p w)) ∧
      max 0 ((∑' i, Geometric.info (fun j => p [j]) i) - log 3) ≤ (1+s)*log rate ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i => ((n (φ i) - k (φ i) : ℕ) : ℝ)/k (φ i)) atTop (𝓝 s) ∧
        Tendsto (fun i => empirical (n (φ i)-k (φ i)) (k (φ i)) 1) atTop (𝓝 p) := by
  let l := fun i => n i - k i
  have hk (i) : 0 < k i := by have := (h i).1; omega
  have hw (i) : (words (l i) (k i) 1).Nonempty := by
    rw [← Finset.card_pos, words_card _ _ 1 (by decide), show l i + k i = n i by
      dsimp [l]; have := (h i).2.1; omega]
    exact_mod_cast (exp_pos _).trans (h i).2.2
  have hb (i) : (l i : ℝ)/k i ∈ Set.Icc (26/9 : ℝ) 11 := by
    have a : (n i : ℝ) < 12*k i := by exact_mod_cast (h i).1
    have b : 35*(k i : ℝ) < 9*n i := by exact_mod_cast (h i).2.1
    have c : 0 < (k i : ℝ) := by exact_mod_cast hk i
    have d : k i ≤ n i := by have := (h i).2.1; omega
    dsimp [l]
    rw [Nat.cast_sub d]
    exact ⟨(le_div_iff₀ c).mpr (by linarith), (div_le_iff₀ c).mpr (by linarith)⟩
  obtain ⟨s,hs,f,hf,t⟩ := isCompact_Icc.tendsto_subseq hb
  obtain ⟨p,hp,hc,hb',g,hg,tg⟩ := wordLimit (l ∘ f) (k ∘ f) (fun _ => 1) s
    (fun i => hk (f i)) (fun i => hw (f i)) t
  exact ⟨s,hs,p,hp,hc,hb',f ∘ g,hf.comp hg,t.comp hg.tendsto_atTop,tg⟩
#print axioms excessLimit
end FirstHit.Stationary

namespace FirstHit.Words
open Finset

theorem oddStepsMono (x : ℕ) : Monotone (oddSteps x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [oddSteps]
  omega

/-- Equal odd-step counters cannot recur at two distinct odd observations. -/
theorem sameOddTime (x a b : ℕ) (ha : run x a % 2 = 1) (hb : run x b % 2 = 1)
    (he : oddSteps x a = oddSteps x b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have ht := oddStepsMono x (show a+1 ≤ b by omega)
    rw [oddSteps,ha] at ht
    omega
  · exact h
  · have ht := oddStepsMono x (show b+1 ≤ a by omega)
    rw [oddSteps,hb] at ht
    omega

theorem treeSuffix (x n y d z : ℕ) (w : List ℕ) (hy : y%2 = 1)
    (hw : admissible w) (hd : w.length = d) (hz : walk y w z)
    (ht : w.sum+d ≤ n) (hx : x ∈ hits (n-(w.sum+d)) z) :
    x ∈ hits n y ∧ oddSteps x n = oddSteps x (n-(w.sum+d)) + d := by
  obtain ⟨hp,he⟩ := (mem_hits _ _ _).mp hx
  obtain ⟨a,b⟩ := realized y z w (by omega) hw hz
  rw [hd] at a b
  obtain ⟨p,q⟩ := composeRun x (n-(w.sum+d)) (w.sum+d)
  rw [Nat.sub_add_cancel ht,he,a] at p
  rw [Nat.sub_add_cancel ht,he,b] at q
  exact ⟨(mem_hits _ _ _).mpr ⟨hp,p⟩,q⟩

/-- At a fixed total time two words of the same odd depth have disjoint
preimage sets even when their elapsed times differ. -/
theorem treeDisjoint (n y d z t : ℕ) (w v : List ℕ) (hy : y%2 = 1)
    (hw : admissible w) (hv : admissible v) (hd : w.length = d) (hd' : v.length = d)
    (hz : walk y w z) (ht : walk y v t) (ha : w.sum+d ≤ n) (hb : v.sum+d ≤ n)
    (hne : w ≠ v) :
    Disjoint (hits (n-(w.sum+d)) z) (hits (n-(v.sum+d)) t) := by
  rw [disjoint_left]
  intro x hx hx'
  have l := (treeSuffix x n y d z w hy hw hd hz ha hx).2
  have r := (treeSuffix x n y d t v hy hv hd' ht hb hx').2
  have a := ((mem_hits _ _ _).mp hx).2
  have b := ((mem_hits _ _ _).mp hx').2
  have eq := sameOddTime x (n-(w.sum+d)) (n-(v.sum+d))
    (by rw [a]; exact oddEndpoint y z w hy hw hz)
    (by rw [b]; exact oddEndpoint y t v hy hv ht)
    (Nat.add_right_cancel (l.symm.trans r))
  have hs : w.sum = v.sum := by omega
  rw [eq] at a
  have he := a.symm.trans b
  have hlen := hd.trans hd'.symm
  have h := affine y z w hz
  rw [hs,he,hlen] at h
  exact hne (offsetInjective w v hw hv hlen hs
    (Nat.add_right_cancel (h.symm.trans (affine y t v ht))))

theorem countTree (n y d : ℕ) (S : Finset (List ℕ)) (z : List ℕ → ℕ)
    (hy : y%2 = 1)
    (hS : ∀ w ∈ S, admissible w ∧ w.length = d ∧ walk y w (z w) ∧ w.sum+d ≤ n) :
    ∑ w ∈ S, count (n-(w.sum+d)) (z w) ≤ count n y := by
  let f := fun w : List ℕ => hits (n-(w.sum+d)) (z w)
  have dis : (S : Set (List ℕ)).PairwiseDisjoint f := by
    intro w hw v hv hne
    obtain ⟨a,b,c,e⟩ := hS w hw
    obtain ⟨a',b',c',e'⟩ := hS v hv
    exact treeDisjoint n y d _ _ w v hy a a' b b' c c' e e' hne
  have sub : S.biUnion f ⊆ hits n y := by
    intro x hx
    obtain ⟨w,hw,ha⟩ := mem_biUnion.mp hx
    obtain ⟨a,b,c,e⟩ := hS w hw
    exact (treeSuffix x n y d _ w hy a b c e ha).1
  simp only [count_eq]
  exact (card_biUnion dis).symm.le.trans (card_le_card sub)

theorem countFive (n : ℕ) : count n 13 ≤ count (n+4) 5 := by
  rw [count_eq,count_eq]
  apply card_le_card
  intro x hx
  obtain ⟨hp,h⟩ := (mem_hits _ _ _).mp hx
  apply (mem_hits _ _ _).mpr
  refine ⟨hp,?_⟩
  rw [(composeRun x n 4).1,h]
  decide

#print axioms treeDisjoint
#print axioms countTree
#print axioms countFive
end FirstHit.Words

namespace FirstHit.Direct
open Real
noncomputable section
theorem treeBound {X W : Type} (y : X → ℕ) (S : X → Finset W)
    (z : X → W → X) (τ : W → ℕ) (T : ℕ) (a B : ℝ) (V : X → ℝ)
    (ha : 0 < a) (hv : ∀ x, V x ≤ B) (hy : ∀ x, y x % 3 ≠ 0)
    (ht : ∀ x, ∀ w ∈ S x, 0 < τ w ∧ τ w ≤ T)
    (hs : ∀ x n, T ≤ n → ∑ w ∈ S x, count (n-τ w) (y (z x w)) ≤ count n (y x))
    (h : ∀ x, 1 ≤ ∑ w ∈ S x, exp (-a * τ w + V (z x w) - V x)) :
    ∀ (n : ℕ) (x : X), exp (a*n + V x - (a*T+B)) ≤ (count n (y x) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    by_cases hn : T ≤ n
    · let r := exp (a*n + V x - (a*T+B))
      refine (le_mul_of_one_le_right (show 0 ≤ r from (exp_pos _).le) (h x)).trans ?_
      rw [Finset.mul_sum]
      have u := (Nat.cast_le (α := ℝ)).mpr (hs x n hn)
      rw [Nat.cast_sum] at u
      refine le_trans (Finset.sum_le_sum ?_) u
      intro w hw
      obtain ⟨hp,hb⟩ := ht x w hw
      dsimp [r]
      rw [← exp_add, show a*n + V x - (a*T+B) + (-a * τ w + V (z x w) - V x) =
        a*((n-τ w : ℕ):ℝ) + V (z x w) - (a*T+B) by
          rw [Nat.cast_sub (hb.trans hn)]; ring]
      exact ih (n-τ w) (by omega) (z x w)
    · have u : (0:ℕ) < count n (y x) :=
        lt_of_lt_of_le (by positivity) (countLower n _ (hy x))
      have u' : 1 ≤ count n (y x) := u
      refine le_trans (exp_le_one_iff.mpr ?_) (by exact_mod_cast u')
      linarith [hv x, mul_le_mul_of_nonneg_left
        (show (n:ℝ) ≤ T by exact_mod_cast (lt_of_not_ge hn).le) ha.le]

def FromThirteen : Prop := ∀ a : ℝ, 0 < a → a < log rate →
  ∃ C : ℝ, ∀ n : ℕ, exp (a*n-C) ≤ (count n 13 : ℝ)

theorem growth {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (U : GlobalLayers u) (L : FromThirteen) : FirstHitGrowthRate := by
  have ha : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have high : Tendsto (fun n : ℕ => log (n:ℝ)/n + log rate + u n) atTop (𝓝 (log rate)) := by
    simpa using (ha.add (tendsto_const_nhds (x := log rate))).add hu
  have pos : ∀ᶠ n : ℕ in atTop, 0 < (firsts n).card := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    obtain ⟨j,rfl⟩ : ∃ j, n = j+5 := ⟨n-5,by omega⟩
    exact lt_of_lt_of_le (by positivity) (firstBounds j).1
  have t : Tendsto (fun n : ℕ => log ((firsts n).card : ℝ) / n) atTop (𝓝 (log rate)) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      obtain ⟨a,hba,ha'⟩ := exists_between (max_lt hb (log_pos rate_gt))
      obtain ⟨C,hC⟩ := L a (max_lt_iff.mp hba).2 ha'
      have hpos := sub_pos.mpr (max_lt_iff.mp hba).1
      filter_upwards [eventually_ge_atTop (9 : ℕ),
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((9*a+C)/(a-b)))]
        with n hn hbig
      have hj := (sandwich (n-9+4)).1
      rw [← count_eq, show n-9+4+5 = n by omega] at hj
      have e := log_le_log (exp_pos _) ((hC (n-9)).trans
        (show (count (n-9) 13 : ℝ) ≤ (firsts n).card by
          exact_mod_cast (Words.countFive (n-9)).trans hj))
      rw [log_exp,Nat.cast_sub hn] at e
      push_cast at e
      apply (lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)).2
      linarith [(div_lt_iff₀ hpos).mp hbig]
    · intro b hb
      filter_upwards [globalUpper U, pos, eventually_ge_atTop 5, high.eventually
        (gt_mem_nhds hb)] with n hn hpos hn5 htop
      refine lt_of_le_of_lt ?_ htop
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have a := (sandwich (n-5)).2
      rw [Nat.sub_add_cancel hn5, ← count_eq] at a
      have z := log_le_log (by positivity : (0:ℝ) < (firsts n).card)
        (show ((firsts n).card : ℝ) ≤ count n 1 by exact_mod_cast a)
      apply (div_le_iff₀ hp).2
      rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
      linarith
  have h := (Real.continuous_exp.tendsto _).comp t
  rw [exp_log (by linarith [rate_gt] : 0 < rate)] at h
  apply h.congr'
  filter_upwards [pos] with n hn
  change exp (log ((firsts n).card : ℝ) / n) = root n (firsts n).card
  rw [root, Real.rpow_def_of_pos (by positivity), one_div, div_eq_mul_inv]


theorem middle {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (U : Middle u) (L : FromThirteen) : FirstHitGrowthRate := by
  have ha : Tendsto (fun n => |u n|) atTop (𝓝 0) := by simpa using hu.abs
  refine growth ha ?_ L
  filter_upwards [U] with n hn
  intro k _
  by_cases a : 12*k ≤ n ∨ 9*n ≤ 35*k
  · refine (outsideMiddle n k a).trans ?_
    rw [exp_add, exp_natCast_mul, exp_log (by linarith [rate_gt] : 0 < rate)]
    exact le_mul_of_one_le_right (pow_nonneg (by linarith [rate_gt]) _)
      (one_le_exp (by positivity))
  · exact (hn k (by omega) (by omega)).trans (exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) _))

end
#print axioms treeBound
#print axioms middle
end FirstHit.Direct


namespace FirstHit.Potential
open Finset Real
noncomputable section
variable {X W : Type*} (S : X → Finset W) (p : X → W → ℝ) (T : X → W → X)

def P (f : X → ℝ) (x : X) := ∑ w ∈ S x, p x w * f (T x w)

def prefixSum (r : X → ℝ) (j : ℕ) (x : X) :=
  ∑ i ∈ range j, ((P S p T)^[i] r) x

/-- Averaging the partial sums gives the triangular weights
(M-1-i)/M without truncated subtraction. -/
def V (r : X → ℝ) (M : ℕ) (x : X) :=
  (∑ j ∈ range M, prefixSum S p T r j x) / M

theorem shiftPrefix (r : X → ℝ) (j : ℕ) (x : X) :
    r x + P S p T (prefixSum S p T r j) x - prefixSum S p T r j x =
      ((P S p T)^[j] r) x := by
  have h : P S p T (prefixSum S p T r j) x =
      ∑ i ∈ range j, ((P S p T)^[i+1] r) x := by
    rw [P]
    simp only [prefixSum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Function.iterate_succ_apply']
    rfl
  rw [h, prefixSum]
  have e := sum_range_succ' (fun i => ((P S p T)^[i] r) x) j
  rw [sum_range_succ] at e
  simp only [Function.iterate_zero_apply] at e
  linarith only [e]

theorem drift (r : X → ℝ) (M : ℕ) (hM : 0 < M) (x : X) :
    r x + P S p T (V S p T r M) x - V S p T r M x =
      prefixSum S p T r M x / M := by
  have hp : P S p T (V S p T r M) x =
      (∑ j ∈ range M, P S p T (prefixSum S p T r j) x) / M := by
    simp only [P, V, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  have e := sum_congr (s₁ := range M) rfl (fun j _ => shiftPrefix S p T r j x)
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at e
  rw [hp, V]
  change _ = (∑ i ∈ range M, ((P S p T)^[i] r) x) / M
  have h : (0:ℝ) < M := by exact_mod_cast hM
  field_simp
  linarith only [e]

theorem bounded (r : X → ℝ) (M : ℕ) (hM : 0 < M) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ x w, w ∈ S x → 0 ≤ p x w) (sp : ∀ x, ∑ w ∈ S x, p x w = 1)
    (hr : ∀ x, r x ≤ B) (x : X) :
    V S p T r M x ≤ (M:ℝ)*B := by
  have h (j : ℕ) (y : X) : ((P S p T)^[j] r) y ≤ B := by
    induction j generalizing y with
    | zero => exact hr y
    | succ j ih =>
      rw [Function.iterate_succ_apply', P]
      calc
        _ ≤ ∑ w ∈ S y, p y w * B := sum_le_sum (fun w hw =>
          mul_le_mul_of_nonneg_left (ih (T y w)) (hp y w hw))
        _ = _ := by rw [← sum_mul, sp, one_mul]
  rw [V, div_le_iff₀ (by positivity : (0:ℝ) < M)]
  calc
    _ ≤ ∑ _j ∈ range M, (M:ℝ)*B := by
      apply sum_le_sum
      intro j hj
      rw [prefixSum]
      calc
        _ ≤ ∑ _i ∈ range j, B := sum_le_sum (fun i _ => h i x)
        _ = (j:ℝ)*B := by rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) hB
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm (M:ℝ)]

def reward (τ : W → ℕ) (a : ℝ) (x : X) :=
  ∑ w ∈ S x, p x w * (-a * (τ w : ℝ) - log (p x w))

theorem entropyPoint (q b : ℝ) (hq : 0 ≤ q) :
    q * (b - log q) ≤ exp b - q := by
  rcases hq.eq_or_lt with h | h
  · rw [← h,zero_mul,sub_zero]
    exact (exp_pos b).le
  have t := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (exp_pos b) h)) h.le
  rw [log_div (exp_pos b).ne' h.ne', log_exp, sub_mul (exp b / q),
    div_mul_cancel₀ _ h.ne'] at t
  linarith only [t]

theorem rewardBound (τ : W → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hp : ∀ x w, w ∈ S x → 0 ≤ p x w) (x : X) :
    reward S p τ a x ≤ (S x).card := by
  calc
    _ ≤ ∑ _w ∈ S x, (1:ℝ) := by
      rw [reward]
      apply sum_le_sum
      intro w hw
      have e := hp x w hw
      refine (entropyPoint _ _ e).trans ((sub_le_self _ e).trans ?_)
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
        (Nat.cast_nonneg _))
    _ = _ := by simp

theorem weightSum (τ : W → ℕ) (a : ℝ) (v : X → ℝ) (x : X)
    (hp : ∀ w ∈ S x, 0 ≤ p x w) (sp : ∑ w ∈ S x, p x w = 1)
    (h : 0 ≤ reward S p τ a x + P S p T v x - v x) :
    1 ≤ ∑ w ∈ S x, exp (-a * (τ w : ℝ) + v (T x w) - v x) := by
  have t : reward S p τ a x + P S p T v x - (∑ w ∈ S x, p x w)*v x ≤
      ∑ w ∈ S x, (exp (-a * (τ w : ℝ) + v (T x w) - v x) - p x w) := by
    rw [reward, P, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro w hw
    have e := entropyPoint (p x w) (-a * (τ w : ℝ) + v (T x w) - v x) (hp w hw)
    linarith only [e]
  rw [sum_sub_distrib, sp, one_mul] at t
  exact sub_nonneg.mp (h.trans t)

/-- A single uniform Cesàro lower bound yields a bounded-above potential
and a pointwise weighted branching estimate. -/
theorem fromCesaro (τ : W → ℕ) (a : ℝ) (ha : 0 ≤ a) (M L : ℕ) (hM : 0 < M)
    (hp : ∀ x w, w ∈ S x → 0 ≤ p x w) (sp : ∀ x, ∑ w ∈ S x, p x w = 1)
    (hL : ∀ x, (S x).card ≤ L)
    (h : ∀ x, 0 ≤ prefixSum S p T (reward S p τ a) M x) :
    ∃ v : X → ℝ, (∀ x, v x ≤ (M:ℝ)*L) ∧
      ∀ x, 1 ≤ ∑ w ∈ S x, exp (-a * (τ w : ℝ) + v (T x w) - v x) := by
  refine ⟨V S p T (reward S p τ a) M, ?_, ?_⟩
  · exact bounded S p T _ M hM L (by positivity) hp sp
      (fun x => (rewardBound S p τ a ha hp x).trans (by exact_mod_cast hL x))
  · intro x
    apply weightSum S p T τ a _ x (hp x) (sp x)
    rw [drift S p T _ M hM]
    exact div_nonneg (h x) (Nat.cast_nonneg _)
end
#print axioms drift
#print axioms fromCesaro
end FirstHit.Potential


namespace FirstHit.Direct
open Words Potential Real
abbrev State := {y : ℕ // y%2 = 1 ∧ y%3 = 1}
def Blocks (a : ℝ) : Prop :=
  ∃ (S : State → Finset (List ℕ)) (p : State → List ℕ → ℝ)
    (z : State → List ℕ → State) (d T M L : ℕ),
    0 < d ∧ 0 < M ∧ (∀ x, (S x).card ≤ L) ∧
    (∀ x w, w ∈ S x → 0 ≤ p x w) ∧ (∀ x, ∑ w ∈ S x, p x w = 1) ∧
    (∀ x, ∀ w ∈ S x, admissible w ∧ w.length = d ∧ walk x.val w (z x w).val ∧ w.sum+d ≤ T) ∧
    ∀ x, 0 ≤ prefixSum S p z (reward S p (fun w => w.sum+d) a) M x

theorem lowerOfBlocks (H : ∀ a, 0 < a → a < log rate → Blocks a) : FromThirteen := by
  intro a ha hb
  obtain ⟨S,p,z,d,T,M,L,hd,hm,hl,hp,sp,hw,hr⟩ := H a ha hb
  obtain ⟨v,hv,hs⟩ := fromCesaro S p z (fun w => w.sum+d) a ha.le M L hm hp sp hl hr
  let i : State := ⟨13,by decide⟩
  refine ⟨a*T+(M:ℝ)*L-v i, ?_⟩
  intro n
  rw [show a*n-(a*T+(M:ℝ)*L-v i) = a*n+v i-(a*T+(M:ℝ)*L) by ring]
  refine treeBound Subtype.val S z (fun w => w.sum+d) T a ((M:ℝ)*L) v ha hv
    (fun x => by have := x.property.2; omega) ?_ ?_ hs n i
  · exact fun x w h => ⟨by omega,(hw x w h).2.2.2⟩
  · intro x m ht
    apply countTree m x.val d (S x) (fun w => (z x w).val) x.property.1
    intro w h
    obtain ⟨u,b,c,e⟩ := hw x w h
    exact ⟨u,b,c,e.trans ht⟩

theorem growth_of_blocks {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (U : Middle u) (H : ∀ a, 0 < a → a < log rate → Blocks a) : FirstHitGrowthRate :=
  middle hu U (lowerOfBlocks H)
#print axioms growth_of_blocks
end FirstHit.Direct

namespace FirstHit.Direct
open Real Stationary Finset
noncomputable section
def excess (n k : ℕ) : ℝ :=
  if n < 12*k ∧ 35*k < 9*n then
    max 0 ((log (layer n 1 k : ℝ) - n*log rate) / n)
  else 0

def worst (n : ℕ) : ℕ :=
  Classical.choose (Finset.exists_max_image (range (n+1)) (excess n)
    (by exact ⟨0,by simp⟩))

theorem worst_spec (n k : ℕ) (hk : k ≤ n) : excess n k ≤ excess n (worst n) := by
  have h := Classical.choose_spec (Finset.exists_max_image (range (n+1)) (excess n)
    (by exact ⟨0,by simp⟩))
  exact h.2 k (mem_range.mpr (by omega))

theorem worstMiddle : Middle (fun n => excess n (worst n)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro k hk hk'
  have e := worst_spec n k (by omega)
  rw [excess, ite_eq_left ⟨hk,hk'⟩] at e
  have b := (div_le_iff₀ (show (0:ℝ) < n by positivity)).mp (le_trans (le_max_right _ _) e)
  by_cases hp : layer n 1 k = 0
  · rw [hp,Nat.cast_zero]; exact (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity : (0:ℝ) < layer n 1 k)).mp (by linarith)

structure Violation (δ : ℝ) (n k : ℕ → ℕ) (s : ℝ) (p : Law) : Prop where
  positive : 0 < δ
  growing : Tendsto n atTop atTop
  letters : Tendsto k atTop atTop
  bad : ∀ i, n i < 12*k i ∧ 35*k i < 9*n i ∧
    exp (n i * log rate + δ*n i) < (layer (n i) 1 (k i) : ℝ)
  interval : s ∈ Set.Icc (26/9 : ℝ) 11
  tight : Tight s p
  consistent : ∀ w b, HasSum (cylinder p w b) (p w)
  pressure : max 0 ((∑' i, Geometric.info (fun j => p [j]) i) - log 3) ≤ (1+s)*log rate
  ratio : Tendsto (fun i => ((n i - k i : ℕ) : ℝ)/k i) atTop (𝓝 s)
  law : Tendsto (fun i => empirical (n i-k i) (k i) 1) atTop (𝓝 p)

theorem worstLimit (U : ∀ δ n k s p, Violation δ n k s p → False) :
    Tendsto (fun n => excess n (worst n)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (by unfold excess; split <;> simp)
  intro b hb
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose n h using hn
  let k := fun i => worst (n i)
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => (h i).1) tendsto_id
  have bad (i) : n i < 12*k i ∧ 35*k i < 9*n i ∧
      exp (n i * log rate + b/2*n i) < (layer (n i) 1 (k i) : ℝ) := by
    have he : b ≤ excess (n i) (k i) := (h i).2
    unfold excess at he
    split at he
    next hc =>
      have a : 0 < n i := by omega
      have e : (0:ℝ) < n i := by positivity
      have w := (le_div_iff₀ e).mp ((le_max_iff.mp he).resolve_left (not_le.mpr hb))
      have hp : layer (n i) 1 (k i) ≠ 0 := by
        intro hz
        rw [hz,Nat.cast_zero,log_zero] at w
        nlinarith [mul_pos e (log_pos rate_gt)]
      refine ⟨hc.1,hc.2, (lt_log_iff_exp_lt (by positivity :
        (0:ℝ) < layer (n i) 1 (k i))).mp ?_⟩
      nlinarith
    next => exact False.elim (hb.not_ge he)
  have tk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [tn.eventually (eventually_ge_atTop (12*m))] with i hi
    have := (bad i).1
    omega
  obtain ⟨s,hs,p,hp,hc,hb',f,hf,t,r⟩ := excessLimit n k (b/2) bad
  exact U (b/2) (n ∘ f) (k ∘ f) s p ⟨by positivity,tn.comp hf.tendsto_atTop,
    tk.comp hf.tendsto_atTop,fun i => bad (f i),hs,hp,hc,hb',t,r⟩
end
#print axioms worstLimit
end FirstHit.Direct

namespace FirstHit.Direct
open Potential Words Real Finset
noncomputable section

structure Kernel where
  S : State → Finset (List ℕ)
  p : State → List ℕ → ℝ
  z : State → List ℕ → State
  d : ℕ
  T : ℕ
  L : ℕ
  hd : 0 < d
  hl : ∀ x, (S x).card ≤ L
  hp : ∀ x w, w ∈ S x → 0 ≤ p x w
  sp : ∀ x, ∑ w ∈ S x, p x w = 1
  legal : ∀ x, ∀ w ∈ S x, admissible w ∧ w.length = d ∧ walk x.val w (z x w).val ∧ w.sum+d ≤ T

namespace Kernel
variable (K : Kernel)
def stepOp := P K.S K.p K.z
def pay (a : ℝ) := reward K.S K.p (fun w => w.sum+K.d) a

def avg (f : State → ℝ) (n : ℕ) (x : State) : ℝ :=
  prefixSum K.S K.p K.z f (n+1) x / ((n:ℝ)+1)

theorem keep {f : State → ℝ} {B : ℝ} (h : ∀ x, f x ≤ B) (i : ℕ) (x : State) :
    (K.stepOp^[i] f) x ≤ B := by
  induction i generalizing x with
  | zero => exact h x
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change ∑ w ∈ K.S x, K.p x w * (K.stepOp^[i] f) (K.z x w) ≤ B
    calc
      _ ≤ ∑ w ∈ K.S x, K.p x w * B := sum_le_sum fun w hw =>
        mul_le_mul_of_nonneg_left (ih _) (K.hp x w hw)
      _ = B := by rw [← sum_mul,K.sp,one_mul]

theorem keepLow {f : State → ℝ} {B : ℝ} (h : ∀ x, B ≤ f x) (i : ℕ) (x : State) :
    B ≤ (K.stepOp^[i] f) x := by
  induction i generalizing x with
  | zero => exact h x
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change B ≤ ∑ w ∈ K.S x, K.p x w * (K.stepOp^[i] f) (K.z x w)
    calc
      B = ∑ w ∈ K.S x, K.p x w * B := by rw [← sum_mul,K.sp,one_mul]
      _ ≤ _ := sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (ih _) (K.hp x w hw)

theorem avgBound {f : State → ℝ} {B : ℝ} (h : ∀ x, |f x| ≤ B) (n : ℕ) (x : State) :
    |K.avg f n x| ≤ B := by
  rw [avg, abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).2
  unfold prefixSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), B := by
      apply sum_le_sum
      intro i _
      exact abs_le.mpr ⟨K.keepLow (fun y => (abs_le.mp (h y)).1) i x,
        K.keep (fun y => (abs_le.mp (h y)).2) i x⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

theorem diff (f : State → ℝ) (n : ℕ) (x : State) :
    K.avg (K.stepOp f) n x - K.avg f n x =
      ((K.stepOp^[n+1] f) x - f x) / ((n:ℝ)+1) := by
  rw [avg,avg,← sub_div]
  congr 1
  change (∑ i ∈ range (n+1), (K.stepOp^[i] (K.stepOp f)) x) -
    (∑ i ∈ range (n+1), (K.stepOp^[i] f) x) = _
  rw [← sum_sub_distrib]
  exact sum_range_sub (fun i => (K.stepOp^[i] f) x) (n+1)

def TestLimit (f : ℕ → State → ℝ) (v : ℕ → ℝ) : Prop :=
  ∃ (x : ℕ → State) (φ : ℕ → ℕ), StrictMono φ ∧
    ∀ j, Tendsto (fun i => K.avg (f j) (φ i) (x i)) atTop (𝓝 (v j))

theorem invariant {f : ℕ → State → ℝ} {v : ℕ → ℝ} (h : K.TestLimit f v)
    (i j : ℕ) (e : f j = K.stepOp (f i)) (B : ℝ) (b : ∀ x, |f i x| ≤ B) :
    v j = v i := by
  obtain ⟨x,φ,hφ,t⟩ := h
  have d := (t j).sub (t i)
  have tt : Tendsto (fun m => ((φ m:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (f := fun m => (φ m:ℝ)) (fun m => by linarith)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have z : Tendsto (fun m => (B+B)/((φ m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tt
  have q := squeeze_zero (fun m => abs_nonneg
    (K.avg (f j) (φ m) (x m) - K.avg (f i) (φ m) (x m))) (fun m => by
      rw [e,K.diff,abs_div,abs_of_pos (by positivity : (0:ℝ) < φ m+1)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (abs_sub _ _).trans (add_le_add
        (abs_le.mpr ⟨K.keepLow (fun y => (abs_le.mp (b y)).1) _ _,
          K.keep (fun y => (abs_le.mp (b y)).2) _ _⟩) (b _))) z
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique d.abs q))

def Positive (a : ℝ) : Prop :=
  ∃ (f : ℕ → State → ℝ) (B : ℕ → ℝ), f 0 = K.pay a ∧
    (∀ j x, |f j x| ≤ B j) ∧
    ∀ v, K.TestLimit f v → (∀ i j, f j = K.stepOp (f i) → v j = v i) → 0 < v 0

theorem blocks {a : ℝ} (h : K.Positive a) : Blocks a := by
  obtain ⟨f,B,e,b,pos⟩ := h
  suffices ∃ n : ℕ, ∀ x, 0 ≤ K.avg (f 0) n x by
    obtain ⟨n,hn⟩ := this
    refine ⟨K.S,K.p,K.z,K.d,K.T,n+1,K.L,K.hd,by omega,K.hl,K.hp,K.sp,K.legal,?_⟩
    intro x
    have l := hn x
    rw [e,avg,le_div_iff₀ (by positivity : (0:ℝ) < n+1),zero_mul] at l
    exact l
  by_contra! bad
  choose x hx using bad
  let F := fun (n j : ℕ) => K.avg (f j) n (x n)
  have c : IsCompact (Set.Icc (-B) B) := isCompact_Icc
  have m (n) : F n ∈ Set.Icc (-B) B :=
    ⟨fun j => (abs_le.mp (K.avgBound (b j) n (x n))).1,
     fun j => (abs_le.mp (K.avgBound (b j) n (x n))).2⟩
  obtain ⟨v,_,φ,hφ,t⟩ := c.tendsto_subseq m
  have u : K.TestLimit f v := ⟨x ∘ φ,φ,hφ,fun j => tendsto_pi_nhds.mp t j⟩
  have l := pos v u (fun i j hi => K.invariant u i j hi (B i) (b i))
  exact l.not_ge (le_of_tendsto (tendsto_pi_nhds.mp t 0)
    (Eventually.of_forall fun n => (hx (φ n)).le))

end Kernel

theorem growth_of_stationary
    (U : ∀ δ n k s p, Violation δ n k s p → False)
    (D : ∀ a, 0 < a → a < log rate → ∃ K : Kernel, K.Positive a) : FirstHitGrowthRate := by
  apply growth_of_blocks (worstLimit U) worstMiddle
  intro a ha hb
  obtain ⟨K,h⟩ := D a ha hb
  exact K.blocks h
end
#print axioms growth_of_stationary
end FirstHit.Direct

namespace FirstHit.ReturnWords
open Words Mass Real Finset Filter
noncomputable section
open scoped Classical

def family (m l b : ℕ) : Finset (List ℕ) :=
  (words (l+6*(m+1)) (m+1) (1+3*b)).filter (fun w => ∃ t, ballStep w b t)

theorem family_mem (m l b : ℕ) (w : List ℕ) :
    w ∈ family m l b ↔ admissible w ∧ w.length = m+1 ∧ w.sum ≤ l+6*(m+1) ∧
      ∃ t, ballStep w b t := by
  rw [family,mem_filter,words_mem]
  constructor
  · rintro ⟨⟨ha,_,hs,hk⟩,h⟩
    exact ⟨ha,hk,hs,h⟩
  · rintro ⟨ha,hk,hs,t,ht⟩
    exact ⟨⟨ha,(legal_iff _ _).mpr ⟨1+3*t,ht⟩,hs,hk⟩,t,ht⟩

theorem firstPair (b : ℕ) :
    ∃ e f z t : ℕ, 0 < e ∧ e < f ∧ f ≤ 6 ∧
      canFollow (1+3*b) e z ∧ canFollow (1+3*b) f t := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r < 3 ∧ b = r+3*q :=
    ⟨b/3,b%3,Nat.mod_lt _ (by decide),(Nat.mod_add_div b 3).symm⟩
  interval_cases r
  · exact ⟨2,4,1+12*q,5+48*q,by unfold canFollow; norm_num; omega⟩
  · exact ⟨2,6,5+12*q,85+192*q,by unfold canFollow; norm_num; omega⟩
  · exact ⟨4,6,37+48*q,149+192*q,by unfold canFollow; norm_num; omega⟩

theorem rescue (m l b j z : ℕ) (hm : 0 < m) (hj : 0 < j) (h6 : j ≤ 6)
    (h : canFollow (1+3*b) j z) :
    ∃ w : List ℕ, w ++ [j] ∈ family m l b ∧ (w ++ [j]).sum ≤ 6*(m+1) := by
  obtain ⟨_,hz,he⟩ := h
  obtain ⟨w,x,hw,hx,hl,hs,_,hr⟩ := padding z m hz
  have hu := hr hm
  have h1 : walk (1+3*b) [j] z := ⟨1+3*b,rfl,he.symm⟩
  have h2 := (walkAppend [j] w _ _).mpr ⟨z,h1,hx⟩
  have h3 : (w ++ [j]).sum ≤ 6*(m+1) := by
    rw [List.sum_append,List.sum_cons,List.sum_nil]
    omega
  refine ⟨w,(family_mem _ _ _ _).mpr ⟨admissibleAppend _ _ ⟨hj,trivial⟩ hw,
    by simp [hl],by omega,x/3,?_⟩,h3⟩
  unfold ballStep
  rw [show 1+3*(x/3) = x by omega]
  exact h2

theorem rescuePair (m l b : ℕ) (hm : 0 < m) :
    ∃ v w : List ℕ, v ∈ family m l b ∧ w ∈ family m l b ∧ v ≠ w ∧ v.sum ≤ 6*(m+1) ∧ w.sum ≤ 6*(m+1) := by
  obtain ⟨i,j,z,t,hi,hij,h6,hz,ht⟩ := firstPair b
  obtain ⟨v,hv,sv⟩ := rescue m l b i z hm hi (by omega) hz
  obtain ⟨w,hw,sw⟩ := rescue m l b j t hm (by omega) h6 ht
  refine ⟨v ++ [i],w ++ [j],hv,hw,?_,sv,sw⟩
  intro e
  have eq := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at eq
  exact hij.ne (List.cons.inj eq).1

def weight (a : ℝ) (m : ℕ) (w : List ℕ) := exp (-a * ((w.sum+(m+1) : ℕ):ℝ))
def Z (a : ℝ) (m l b : ℕ) := ∑ w ∈ family m l b, weight a m w
def prob (a : ℝ) (m l b : ℕ) (w : List ℕ) := weight a m w / Z a m l b

theorem rescueWeight (a : ℝ) (ha : 0 < a) (m l b : ℕ) (hm : 0 < m) :
    2 * exp (-7*a*((m:ℝ)+1)) ≤ Z a m l b := by
  obtain ⟨v,w,hv,hw,hne,sv,sw⟩ := rescuePair m l b hm
  have lb (u : List ℕ) (hu : u.sum ≤ 6*(m+1)) :
      exp (-7*a*((m:ℝ)+1)) ≤ weight a m u := by
    have h : (u.sum:ℝ) ≤ 6*((m:ℝ)+1) := by exact_mod_cast hu
    unfold weight
    apply exp_le_exp.mpr
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  have sub : ({v,w} : Finset (List ℕ)) ⊆ family m l b := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hv
    · exact hw
  calc
    _ ≤ ∑ u ∈ ({v,w} : Finset (List ℕ)), weight a m u := by
      rw [sum_insert (by simpa using hne),sum_singleton,two_mul]
      exact add_le_add (lb v sv) (lb w sw)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => (exp_pos _).le)

theorem Zpos (a : ℝ) (ha : 0 < a) (m l b : ℕ) (hm : 0 < m) :
    0 < Z a m l b := lt_of_lt_of_le (by positivity) (rescueWeight a ha m l b hm)

theorem probPos (a : ℝ) (ha : 0 < a) (m l b : ℕ) (hm : 0 < m) (w : List ℕ) :
    0 < prob a m l b w := div_pos (exp_pos _) (Zpos a ha m l b hm)

theorem probSum (a : ℝ) (ha : 0 < a) (m l b : ℕ) (hm : 0 < m) :
    ∑ w ∈ family m l b, prob a m l b w = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (Zpos a ha m l b hm).ne'

theorem rewardLog (a : ℝ) (ha : 0 < a) (m l b : ℕ) (hm : 0 < m) :
    Potential.reward (family m l) (prob a m l) (fun w => w.sum+(m+1)) a b =
      log (Z a m l b) := by
  have h (w : List ℕ) : -a * ((w.sum+(m+1) : ℕ):ℝ) - log (prob a m l b w) =
      log (Z a m l b) := by
    rw [prob,weight,log_div (exp_pos _).ne' (Zpos a ha m l b hm).ne', log_exp]
    ring
  unfold Potential.reward
  simp_rw [h]
  rw [← sum_mul,probSum a ha m l b hm,one_mul]

theorem rescueLog (a : ℝ) (ha : 0 < a) (m l b : ℕ) (hm : 0 < m) :
    log 2 - 7*a*((m:ℝ)+1) ≤ log (Z a m l b) := by
  have t := log_le_log (by positivity) (rescueWeight a ha m l b hm)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at t
  linarith

def core (m l b : ℕ) : Finset (List ℕ) :=
  (words l m (1+3*b)).filter (fun w => ∃ x, walk (1+3*b) w x ∧ x%3 ≠ 0)

def coreMass (m l b : ℕ) := ∑ w ∈ core m l b, geom optimum m w.sum

theorem coreExtension (m l b : ℕ) (w : List ℕ) (hw : w ∈ core m l b) :
    ∃ j : ℕ, j ≤ 6 ∧ j::w ∈ family m l b := by
  rw [core,mem_filter,words_mem] at hw
  obtain ⟨⟨ha,_,hs,hl⟩,x,hx,hu⟩ := hw
  obtain ⟨j,z,hj,h6,hz,he⟩ := resetUnit _ hu
  refine ⟨j,h6,(family_mem _ _ _ _).mpr ⟨⟨hj,ha⟩,by simp [hl],
    by rw [List.sum_cons]; omega,z/3,?_⟩⟩
  unfold ballStep
  rw [show 1+3*(z/3)=z by omega]
  exact ⟨x,hx,he⟩

theorem coreWeight (a : ℝ) (ha : 0 < a) (hr : a < log rate) (m l b : ℕ) :
    exp (2*(log rate-a)*m-7*a) * ((3:ℝ)^m * coreMass m l b) ≤ Z a m l b := by
  choose! j hj using coreExtension m l b
  let f := fun w => j w :: w
  have inj : Set.InjOn f (core m l b : Set (List ℕ)) := by
    intro w _ v _ h
    exact (List.cons.inj h).2
  have sub : (core m l b).image f ⊆ family m l b := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    exact (hj w hw).2
  unfold coreMass
  rw [mul_sum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := weight a m) sub
    (fun u _ _ => (exp_pos _).le))
  rw [sum_image inj]
  apply sum_le_sum
  intro w hw
  have h6 : (j w : ℝ) ≤ 6 := by exact_mod_cast (hj w hw).1
  have h := (words_mem _ _ _ _).mp (mem_filter.mp hw).1
  have hs := length_le_sum w h.1
  rw [h.2.2.2] at hs
  have hms : (m:ℝ) ≤ w.sum := by exact_mod_cast hs
  rw [optimalWeight hs,← exp_add]
  apply exp_le_exp.mpr
  unfold f
  rw [List.sum_cons]
  simp only [Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left h6 ha.le,
    mul_le_mul_of_nonneg_left hms (sub_nonneg.mpr hr.le)]

theorem goodLog (a : ℝ) (ha : 0 < a) (hr : a < log rate) (m l b : ℕ)
    (hg : floorMass m (log rate-a)/2 ≤ coreMass m l b) :
    (log rate-a)*m - 7*a - log 2 ≤ log (Z a m l b) := by
  have h := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (3:ℝ)^m))
    (exp_pos (2*(log rate-a)*m-7*a)).le).trans (coreWeight a ha hr m l b)
  unfold floorMass at h
  have u := log_le_log (by positivity) h
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_pow,
    log_div (exp_pos _).ne' (by norm_num),log_exp] at u
  linarith

/-- Enough good cylinders give a positive uniform average of the actual
normalized reward. The two rescue words are included in the same finite set. -/
theorem haarReward (a ρ : ℝ) (ha : 0 < a) (hr : a < log rate)
    (m l : ℕ) (hm : 0 < m) (S : Finset (Fin (3^(m+1))))
    (hg : ∀ b ∈ S, floorMass m (log rate-a)/2 ≤ coreMass m l b.val)
    (hs : (1-ρ)*((3:ℝ)^(m+1)) ≤ S.card)
    (hlarge : 7*a + log 2 < ((1-ρ)*(log rate-a) - 7*a*ρ)*m) :
    0 < (∑ b : Fin (3^(m+1)), Potential.reward (family m l) (prob a m l)
      (fun w => w.sum+(m+1)) a b.val) / (3:ℝ)^(m+1) := by
  let D := (log rate-a+7*a)*m
  let B := -7*a*((m:ℝ)+1)-log 2
  have hd : 0 ≤ D := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hbase (b : Fin (3^(m+1))) :
      B + (if b ∈ S then D else 0) ≤
        Potential.reward (family m l) (prob a m l) (fun w => w.sum+(m+1)) a b.val := by
    rw [rewardLog a ha m l b.val hm]
    unfold B D
    split
    · rename_i hb
      linarith only [goodLog a ha hr m l b.val (hg b hb)]
    · linarith only [rescueLog a ha m l b.val hm, log_pos (by norm_num : (1:ℝ)<2)]
  apply div_pos _ (by positivity)
  refine lt_of_lt_of_le ?_ (sum_le_sum (fun b _ => hbase b))
  rw [sum_add_distrib,← sum_filter]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    filter_mem_eq_inter,univ_inter]
  have p := mul_lt_mul_of_pos_right hlarge (by positivity : 0 < (3:ℝ)^(m+1))
  have q := mul_le_mul_of_nonneg_right hs hd
  unfold D at q
  unfold B D
  linarith only [p,q]

#print axioms rescuePair
#print axioms probSum
#print axioms rewardLog
#print axioms coreWeight
#print axioms haarReward
end
end FirstHit.ReturnWords

namespace FirstHit.ReturnWords
open Words Mass Real Finset Filter

theorem coreMassMono (m b : ℕ) : Monotone (fun l => coreMass m l b) := by
  intro l r hl
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    classical
    rw [core,mem_filter,words_mem] at hw ⊢
    exact ⟨⟨hw.1.1,hw.1.2.1,hw.1.2.2.1.trans hl,hw.1.2.2.2⟩,hw.2⟩
  · intro w _ _
    have h : 0 < optimum := by linarith [optimum_gt]
    have h' : 0 < optimum-1 := by linarith [optimum_gt]
    unfold geom
    positivity

/-- Each good cylinder is allowed its own finite cutoff, and the depth
can be taken on a subsequence. -/
def BallInput (ε : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ᶠ m : ℕ in atTop, ∃ S : Finset (Fin (3^(m+1))),
    (1-ρ)*((3:ℝ)^(m+1)) ≤ S.card ∧
    ∀ b ∈ S, ∃ l, floorMass m ε / 2 ≤ coreMass m l b.val

theorem positiveReward (a : ℝ) (ha : 0 < a) (hr : a < log rate)
    (h : BallInput (log rate-a)) :
    ∃ m l : ℕ, 0 < m ∧ 0 < (∑ b : Fin (3^(m+1)),
      Potential.reward (family m l) (prob a m l) (fun w => w.sum+(m+1)) a b.val) /
        (3:ℝ)^(m+1) := by
  let d := log rate - a
  have hd : 0 < d := sub_pos.mpr hr
  let ρ := d / (2*(d+7*a))
  have hp : 0 < ρ := by unfold ρ; positivity
  have E : (1-ρ)*d - 7*a*ρ = d/2 := by
    have he : ρ * (2*(d+7*a)) = d := div_mul_cancel₀ _ (by positivity)
    linarith
  have hlarge : ∀ᶠ m : ℕ in atTop,
      7*a+log 2 < ((1-ρ)*(log rate-a) - 7*a*ρ) * m := by
    change ∀ᶠ m : ℕ in atTop, 7*a+log 2 < ((1-ρ)*d - 7*a*ρ)*m
    rw [E]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((7*a+log 2)/(d/2)))] with m hm
    rw [mul_comm (d/2)]
    exact (div_lt_iff₀ (by positivity : 0 < d/2)).mp hm
  obtain ⟨m,⟨S,hs,hS⟩,hm,hb⟩ :=
    ((h ρ hp).and_eventually ((eventually_gt_atTop (0:ℕ)).and hlarge)).exists
  choose! L hL using hS
  refine ⟨m,S.sup L,hm,haarReward a ρ ha hr m _ hm S ?_ hs hb⟩
  intro b hmem
  exact (hL b hmem).trans (coreMassMono m b.val (Finset.le_sup (f := L) hmem))

#print axioms positiveReward
end FirstHit.ReturnWords



namespace FirstHit.Projection
open Finset Mix
open scoped Classical
noncomputable section
variable {Ω A B C : Type*} [Fintype Ω]

def restricted (p : Ω → ℝ) (g : Ω → B) (b : B) (i : Ω) : ℝ :=
  if g i = b then p i / law p g b else 0

theorem obsNonneg (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (f : Ω → A) (a : A) :
    0 ≤ law p f a := by
  unfold law
  exact sum_nonneg fun i _ => by split <;> [exact hp i; exact le_rfl]

theorem obsMass [Fintype A] (p : Ω → ℝ) (f : Ω → A) :
    ∑ a, law p f a = ∑ i, p i := by
  unfold law
  rw [sum_comm]
  simp

theorem restNonneg (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (g : Ω → B) (b : B) (i : Ω) :
    0 ≤ restricted p g b i := by
  unfold restricted
  split
  · exact div_nonneg (hp i) (obsNonneg p hp g b)
  · exact le_rfl

theorem restMass (p : Ω → ℝ) (g : Ω → B) (b : B) (h : law p g b ≠ 0) :
    ∑ i, restricted p g b i = 1 := by
  have e : ∑ i, restricted p g b i = law p g b / law p g b := by
    unfold restricted law
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    split <;> simp
  exact e.trans (div_self h)

theorem fstLaw [Fintype B] (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) :
    marg1 (law p (fun i => (f i,g i))) = law p f := by
  funext a
  unfold marg1 law
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases e : f i = a <;> simp [e]

theorem sndLaw [Fintype A] (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) :
    marg2 (law p (fun i => (f i,g i))) = law p g := by
  funext b
  unfold marg2 law
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases e : g i = b <;> simp [e]

theorem rowObs [Fintype A] (p : Ω → ℝ) (f : Ω → A) (g : Ω → B) (b : B) :
    rowLaw (law p (fun i => (g i,f i))) b = law (restricted p g b) f := by
  funext a
  rw [rowLaw, fstLaw]
  unfold law
  rw [sum_div]
  unfold restricted law
  apply sum_congr rfl
  intro i _
  by_cases h : g i = b <;> by_cases k : f i = a <;> simp [h,k]

theorem condAverage [Fintype A] [Fintype B] (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f : Ω → A) (g : Ω → B) :
    cond p f g = ∑ b, law p g b * H (law (restricted p g b) f) := by
  have e := samePartition p (fun i => (f i,g i)) (fun i => (g i,f i))
    (by intro i j; simp only [Prod.mk.injEq, and_comm])
  rw [cond, e, ent_eq_H, ent_eq_H, jointEntropy _ (obsNonneg p hp _), fstLaw,
    add_sub_cancel_left]
  simp_rw [rowObs]

theorem condDifference [Fintype A] [Fintype B] [Fintype C] (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    cond p f g - cond p f (fun i => (h i,g i)) =
      ∑ b, law p g b * mi (law (restricted p g b) (fun i => (f i,h i))) := by
  have e : cond p f (fun i => (h i,g i)) =
      cond p (fun i => (f i,h i)) g - cond p h g := by
    have a := samePartition p (fun i => (f i,h i,g i)) (fun i => ((f i,h i),g i))
      (by intro i j; simp only [Prod.mk.injEq, and_assoc])
    unfold cond
    rw [a]
    ring
  rw [e, condAverage p hp f g, condAverage p hp _ g, condAverage p hp h g,
      ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [mi, fstLaw, sndLaw]
  ring

theorem refineCond [Fintype A] [Fintype B] [Fintype C] (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (f : Ω → A) (g : Ω → B) (h : Ω → C)
    (hh : ∀ i j, h i = h j → g i = g j) : cond p f h ≤ cond p f g := by
  have e : cond p f h = cond p f (fun i => (h i,g i)) := by
    unfold cond
    congr 1
    · apply samePartition
      intro i j
      simp only [Prod.mk.injEq]
      exact ⟨fun a => ⟨a.1,a.2,hh i j a.2⟩,fun a => ⟨a.1,a.2.1⟩⟩
    · apply samePartition
      intro i j
      simp only [Prod.mk.injEq]
      exact ⟨fun a => ⟨a,hh i j a⟩,And.left⟩
  rw [e, ← sub_nonneg, condDifference p hp]
  apply sum_nonneg
  intro b _
  by_cases hb : law p g b = 0
  · rw [hb,zero_mul]
  exact mul_nonneg (obsNonneg p hp g b)
    (mi_nonneg _ (obsNonneg _ (restNonneg p hp g b) _)
      ((obsMass _ _).trans (restMass p g b hb)))
end
#print axioms refineCond
end FirstHit.Projection

namespace FirstHit.Window
open Finset Mix Projection
open scoped Classical
noncomputable section
variable {Ω A B C D E F J K : Type*} [Fintype Ω]
variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem pushSum (p : Ω → ℝ) (u v : Ω → G) :
    sumLaw (law p (fun i => (u i,v i))) = law p (fun i => u i + v i) := by
  funext z
  unfold sumLaw law
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e (y : G) : (u i,v i) = (z-y,y) ↔ v i = y ∧ u i + v i = z := by
    rw [Prod.mk.injEq, eq_sub_iff_add_eq]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨h,rfl⟩
  simp only [e, ite_and]
  simp

theorem sumGain [Fintype J] (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (L : Ω → J) (u v : Ω → G) :
    (∑ b, law p L b * (H (sumLaw (law (restricted p L b) (fun i => (u i,v i)))) -
      H (marg1 (law (restricted p L b) (fun i => (u i,v i)))))) =
      cond p (fun i => u i + v i) L - cond p u L := by
  rw [condAverage p hp, condAverage p hp u, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [fstLaw, pushSum,mul_sub]

def profile (p : Ω → ℝ) (g : Ω → A) (Y : Ω → B) (x : Ω → C) :=
  cond p x g - cond p x (fun i => (Y i,g i))

theorem diff (p : Ω → ℝ) (g : Ω → A) (x : Ω → C) (z : Ω → D)
    (h : ∀ i j, z i = z j → x i = x j) :
    cond p z g - cond p x g = cond p z (fun i => (x i,g i)) := by
  have a := samePartition p (fun i => (z i,x i,g i)) (fun i => (z i,g i))
    (by
      intro i j
      simp only [Prod.mk.injEq]
      exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,h i j t.1,t.2⟩⟩)
  unfold Projection.cond
  rw [a]
  ring

theorem sameCond (p : Ω → ℝ) (g : Ω → A) (f : Ω → C) (k : Ω → D)
    (h : ∀ i j, g i = g j → (f i = f j ↔ k i = k j)) : cond p f g = cond p k g := by
  unfold Projection.cond
  congr 1
  apply samePartition
  intro i j
  simp only [Prod.mk.injEq]
  exact ⟨fun a => ⟨(h i j a.2).mp a.1,a.2⟩,fun a => ⟨(h i j a.2).mpr a.1,a.2⟩⟩

theorem compareWindow [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype J] [Fintype K] [Fintype F] (p : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (g : Ω → A) (Y : Ω → B) (x : Ω → C) (z : Ω → D)
    (L : Ω → J) (R : Ω → K) (u : Ω → E) (v : Ω → F)
    (h : ∀ i j, z i = z j → x i = x j)
    (hl : ∀ i j, L i = L j → x i = x j ∧ g i = g j)
    (hr : ∀ i j, x i = x j → Y i = Y j → g i = g j → R i = R j)
    (hu : ∀ i j, L i = L j → (z i = z j ↔ u i = u j))
    (hv : ∀ i j, x i = x j → Y i = Y j → g i = g j → (z i = z j ↔ v i = v j)) :
    cond p u L - cond p v R ≤ profile p g Y z - profile p g Y x := by
  have a := refineCond p hp z (fun i => (x i,g i)) L
    (fun i j e => Prod.ext (hl i j e).1 (hl i j e).2)
  have b := refineCond p hp v R (fun i => (x i,Y i,g i)) (by
    intro i j e
    simp only [Prod.mk.injEq] at e
    exact hr i j e.1 e.2.1 e.2.2)
  have c := sameCond p (fun i => (x i,Y i,g i)) z v (by
    intro i j e
    simp only [Prod.mk.injEq] at e
    exact hv i j e.1 e.2.1 e.2.2)
  rw [sameCond p L z u hu, ← diff p g x z h] at a
  rw [← c, ← diff p (fun i => (Y i,g i)) x z h] at b
  unfold profile
  linarith only [a,b]

def lo (i : ℕ) (x : ℤ) : ZMod (3^i) := x
def part (i a : ℕ) (x : ℤ) : ZMod (3^a) := (x / (3:ℤ)^i : ℤ)

theorem lo_iff (i : ℕ) (x y : ℤ) :
    lo i x = lo i y ↔ x ≡ y [ZMOD 3^i] := by
  unfold lo
  rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow, Nat.cast_ofNat]

theorem truncate (i a : ℕ) (x y : ℤ) (h : lo (i+a) x = lo (i+a) y) :
    lo i x = lo i y :=
  (lo_iff _ _ _).mpr (((lo_iff _ _ _).mp h).of_dvd (pow_dvd_pow 3 (Nat.le_add_right i a)))

theorem splitDigits (i a : ℕ) (x y : ℤ) (h : lo i x = lo i y) :
    lo (i+a) x = lo (i+a) y ↔ part i a x = part i a y := by
  have e : x % 3^i = y % 3^i := (lo_iff _ _ _).mp h
  change _ ↔ lo a (x / 3^i) = lo a (y / 3^i)
  rw [lo_iff, lo_iff, pow_add]
  constructor
  · intro eq
    apply Int.ModEq.mul_left_cancel' (show (3:ℤ)^i ≠ 0 by positivity)
    apply Int.ModEq.add_left_cancel (show x % 3^i ≡ y % 3^i [ZMOD (3:ℤ)^i * 3^a] by rw [e])
    rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
    exact eq
  · intro eq
    have t : 3^i * (x / 3^i) ≡ 3^i * (y / 3^i) [ZMOD (3:ℤ)^i * 3^a] := eq.mul_left'
    have u := t.add_left (x % 3^i)
    rw [Int.emod_add_mul_ediv,e,Int.emod_add_mul_ediv] at u
    exact u

theorem splitSum (i a : ℕ) (x y s t : ℤ) (hx : lo i x = lo i s) (hy : lo i y = lo i t) :
    lo (i+a) (x+y) = lo (i+a) (s+t) ↔ part i a x + part i a y = part i a s + part i a t := by
  have ex : x % 3^i = s % 3^i := (lo_iff _ _ _).mp hx
  have ey : y % 3^i = t % 3^i := (lo_iff _ _ _).mp hy
  have dec (u v : ℤ) : u%3^i + v%3^i + 3^i*(u/3^i + v/3^i) = u+v := by
    linarith only [Int.emod_add_mul_ediv u ((3:ℤ)^i),Int.emod_add_mul_ediv v ((3:ℤ)^i)]
  unfold part
  rw [← Int.cast_add, ← Int.cast_add, lo_iff, pow_add, ZMod.intCast_eq_intCast_iff]
  push_cast
  constructor
  · intro eq
    apply Int.ModEq.mul_left_cancel' (show (3:ℤ)^i ≠ 0 by positivity)
    apply Int.ModEq.add_left_cancel' (x%3^i + y%3^i)
    rw [dec, ex, ey, dec]
    exact eq
  · intro eq
    have u := (Int.ModEq.mul_left' (c := (3:ℤ)^i) eq).add_left (x%3^i + y%3^i)
    rw [dec, ex, ey, dec] at u
    exact u

variable [Fintype A] [Fintype B]

def labels (g : Ω → A) (X Y : Ω → ℤ) (i : ℕ) (x : Ω) :=
  (lo i (X x), lo i (Y x), g x)

def pair (X Y : Ω → ℤ) (i a : ℕ) (x : Ω) := (part i a (X x),part i a (Y x))

def levels (p : Ω → ℝ) (g : Ω → A) (y : Ω → B) (X : Ω → ℤ) (i : ℕ) :=
  profile p g y (fun x => lo i (X x))

def lawAt (p : Ω → ℝ) (g : Ω → A) (X Y : Ω → ℤ) (i a : ℕ)
    (j : ZMod (3^i) × ZMod (3^i) × A) :=
  law (restricted p (labels g X Y i) j) (pair X Y i a)

theorem inc (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (y : Ω → B)
    (X Y : Ω → ℤ) (hy : ∀ x z, y x = y z → Y x = Y z) (i a : ℕ) :
    (∑ j, law p (labels g X Y i) j *
      (H (sumLaw (lawAt p g X Y i a j)) - H (marg1 (lawAt p g X Y i a j)))) ≤
      levels p g y (X+Y) (i+a) - levels p g y (X+Y) i := by
  let u := fun x => part i a (X x)
  let v := fun x => part i a (Y x)
  let L := labels g X Y i
  have aux (r : ℕ) (x z : Ω) (e : y x = y z) :
      lo r ((X+Y) x) = lo r ((X+Y) z) ↔ lo r (X x) = lo r (X z) := by
    simp only [Pi.add_apply, lo, Int.cast_add, hy x z e, add_left_inj]
  unfold lawAt pair
  rw [sumGain p hp (labels g X Y i) (fun x => part i a (X x)) (fun x => part i a (Y x))]
  refine compareWindow p hp g y (fun x => lo i ((X+Y) x))
    (fun x => lo (i+a) ((X+Y) x)) L L (fun x => u x + v x) u
    (fun _ _ e => truncate _ _ _ _ e) ?_ ?_ ?_ ?_
  · intro x z e
    simp only [L,labels,Prod.mk.injEq] at e
    refine ⟨?_,e.2.2⟩
    simp only [Pi.add_apply, lo, Int.cast_add]
    exact congrArg₂ (· + ·) e.1 e.2.1
  · intro x z h k m
    simp only [L,labels,Prod.mk.injEq]
    exact ⟨(aux i x z k).mp h,congrArg (lo i) (hy x z k),m⟩
  · intro x z e
    simp only [L,labels,Prod.mk.injEq] at e
    exact splitSum i a _ _ _ _ e.1 e.2.1
  · intro x z h k _
    exact (aux (i+a) x z k).trans (splitDigits i a _ _ ((aux i x z k).mp h))

theorem weakStep (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (y : Ω → B)
    (X Y : Ω → ℤ) (hy : ∀ x z, y x = y z → Y x = Y z) (i a : ℕ) :
    (∑ j, law p (labels g X Y i) j * mi (lawAt p g X Y i a j)) ≤
      levels p g y X (i+a) - levels p g y X i := by
  let u := fun x => part i a (X x)
  let v := fun x => part i a (Y x)
  let L := labels g X Y i
  unfold lawAt pair
  rw [← condDifference p hp (fun x => part i a (X x)) (labels g X Y i) (fun x => part i a (Y x))]
  refine compareWindow p hp g y (fun x => lo i (X x))
    (fun x => lo (i+a) (X x)) L (fun x => (v x,L x)) u u
    (fun _ _ e => truncate _ _ _ _ e) ?_ ?_ ?_ ?_
  · intro x z e
    simp only [L,labels,Prod.mk.injEq] at e
    exact ⟨e.1,e.2.2⟩
  · intro x z h k m
    simp only [L,labels,Prod.mk.injEq,v]
    exact ⟨congrArg (part i a) (hy x z k),h,congrArg (lo i) (hy x z k),m⟩
  · intro x z e
    exact splitDigits i a _ _ (congrArg Prod.fst e)
  · intro x z h _ _
    exact splitDigits i a _ _ h

theorem levelDiff (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (g : Ω → A) (y : Ω → B) (X : Ω → ℤ) :
    Monotone (levels p g y X) ∧ ∀ i, 0 ≤ levels p g y X i := by
  constructor
  · intro i j e
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e
    let f := fun x => lo i (X x)
    let h := fun x => lo (i+a) (X x)
    have t : ∀ x z, h x = h z → f x = f z := fun _ _ b => truncate i a _ _ b
    have b := refineCond p hp h (fun x => (f x,g x)) (fun x => (f x,y x,g x)) (by
      intro x z b
      simp only [Prod.mk.injEq] at b ⊢
      exact ⟨b.1,b.2.2⟩)
    rw [← diff p g f h t, ← diff p (fun x => (y x,g x)) f h t] at b
    change cond p f g - cond p f (fun x => (y x,g x)) ≤
      cond p h g - cond p h (fun x => (y x,g x))
    linarith only [b]
  · intro i
    exact sub_nonneg.mpr (refineCond p hp _ g (fun x => (y x,g x))
      (fun _ _ h => congrArg Prod.snd h))

theorem weak (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (y : Ω → B)
    (X Y : Ω → ℤ) (hy : ∀ x z, y x = y z → Y x = Y z) (l a : ℕ) :
    (∑ i ∈ range l, ∑ j, law p (labels g X Y i) j * mi (lawAt p g X Y i a j)) ≤
      a * levels p g y X (l+a) := by
  have t := levelDiff p hp g y X
  refine le_trans ?_ (windowBound _ t.1 (t.2 0) l a)
  exact sum_le_sum fun i _ => weakStep p hp g y X Y hy i a

end
#print axioms inc
#print axioms weak
end FirstHit.Window




namespace FirstHit.Projection
open Finset Real
open scoped Classical
noncomputable section
variable {X A B C : Type*} [Fintype X]

def label (f : X → A) (x : X) : Set.range f := ⟨f x, x, rfl⟩

theorem cond_label (p : X → ℝ) (f : X → A) (g : X → B) :
    cond p (label f) (label g) = cond p f g := by
  unfold cond
  congr 1
  · apply samePartition
    intro i j
    simp only [Prod.mk.injEq, Subtype.ext_iff, label]
  · apply samePartition
    intro i j
    simp only [Subtype.ext_iff, label]

theorem refineAny (p : X → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f : X → A) (g : X → B) (h : X → C)
    (hh : ∀ i j, h i = h j → g i = g j) :
    cond p f h ≤ cond p f g := by
  let := Fintype.ofFinite (Set.range f)
  let := Fintype.ofFinite (Set.range g)
  let := Fintype.ofFinite (Set.range h)
  rw [← cond_label p f h, ← cond_label p f g]
  apply refineCond p hp
  intro i j t
  exact Subtype.ext (hh i j (congrArg Subtype.val t))

def uniform (X : Type*) [Fintype X] (_ : X) := (Fintype.card X : ℝ)⁻¹

theorem uniform_sum [Nonempty X] : ∑ x : X, uniform X x = 1 := by
  have h : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [uniform, h.ne']

theorem ent_constant [Nonempty X] (a : A) :
    ent (uniform X) (fun _ : X => a) = 0 := by
  have h : law (uniform X) (fun _ : X => a) a = 1 := by simp [law, uniform_sum]
  simp [ent,h]

theorem ent_injective [Nonempty X] (f : X → A) (hf : Function.Injective f) :
    ent (uniform X) f = log (Fintype.card X) := by
  have h (i : X) : law (uniform X) f (f i) = (Fintype.card X : ℝ)⁻¹ := by
    simp [law, hf.eq_iff, uniform]
  unfold ent
  simp only [h, log_inv, mul_neg, neg_neg, ← sum_mul, uniform_sum, one_mul]

theorem cond_alphabet [Nonempty X] {m : ℕ} (f : X → ℕ) (g : X → B)
    (hf : ∀ x, f x < m) :
    cond (uniform X) f g ≤ log m := by
  let z : X → Fin m := fun x => ⟨f x,hf x⟩
  have hm : 0 < (m:ℝ) := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact_mod_cast Nat.zero_lt_of_lt (hf x)
  have h := refineAny (uniform X) (by intro i; unfold uniform; positivity)
    f (fun _ => ()) g (fun _ _ _ => rfl)
  rw [determined (uniform X) f (fun _ => ()) (fun _ _ _ => rfl), ent_constant, sub_zero,
    samePartition (uniform X) f z (by intro i j; simp only [z, Fin.mk.injEq]),
    ent_eq_H] at h
  let q := law (uniform X) z
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    unfold q law
    apply sum_nonneg
    intro x _
    unfold uniform
    split <;> positivity
  have hs : ∑ i, q i = 1 := by
    exact (obsMass _ _).trans uniform_sum
  have e := Deficit.compareEntropy q (fun _ => (m:ℝ)⁻¹) hq
    (fun _ => inv_pos.mpr hm) hs (by simp [hm.ne'])
  rw [sum_neg_distrib, ← sum_mul, hs, log_inv, one_mul, neg_neg] at e
  exact h.trans e

variable {J : Type*} [Fintype J]

theorem ent_position (p : X → ℝ) (f : X × J → A) :
    ent (fun x : X × J => p x.1) (fun x => (f x,x.2)) =
      ∑ j : J, ent p (fun x => f (x,j)) := by
  have h (x : X) (j : J) :
      law (fun a : X × J => p a.1) (fun a => (f a,a.2)) (f (x,j),j) =
        law p (fun y => f (y,j)) (f (x,j)) := by
    unfold law
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    rw [sum_eq_single j]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  unfold ent
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [h]

theorem cond_position (p : X → ℝ) (f : X × J → A) (g : X × J → B) :
    cond (fun x : X × J => p x.1) f (fun x => (g x,x.2)) =
      ∑ j : J, cond p (fun x => f (x,j)) (fun x => g (x,j)) := by
  have h := samePartition (fun x : X × J => p x.1)
    (fun x => (f x,(g x,x.2))) (fun x => ((f x,g x),x.2))
    (by intro i j; simp only [Prod.mk.injEq, and_assoc])
  unfold cond
  rw [h, ent_position p (fun x => (f x,g x)), ent_position, sum_sub_distrib]

theorem scaleEntropy (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (c : ℝ) {Y : Type*} (z : X → Y) :


      ent (fun x => c * p x) z = c * ent p z - c * log c * ∑ x, p x := by
    have a (i : X) : law (fun x => c * p x) z (z i) = c * law p z (z i) := by
      simp [law, mul_sum, mul_ite]
    unfold ent
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [a]
    by_cases hc : c = 0
    · simp [hc]
    by_cases he : law p z (z i) = 0
    · have hi : p i ≤ law p z (z i) := by
        unfold law
        have u := single_le_sum (f := fun x => if z x = z i then p x else 0)
          (s := univ) (fun x _ => by split; exact hp _; exact le_rfl) (mem_univ i)
        simpa only [ite_true] using u
      have hz := le_antisymm (hi.trans_eq he) (hp i)
      simp [hz]
    rw [log_mul hc he]
    ring
theorem cond_scale (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (f : X → A) (g : X → B) (c : ℝ) :
    cond (fun x => c * p x) f g = c * cond p f g := by
  rw [cond, scaleEntropy p hp, scaleEntropy p hp, cond]
  ring

theorem uniform_position (k : ℕ) (f : X × Fin k → A) (g : X × Fin k → B) :
    cond (uniform (X × Fin k)) f (fun x => (g x,x.2)) =
      (k:ℝ)⁻¹ * ∑ j : Fin k, cond (uniform X) (fun x => f (x,j)) (fun x => g (x,j)) := by
  have t : uniform (X × Fin k) = fun x => (k:ℝ)⁻¹ * uniform X x.1 := by
    funext x
    simp [uniform, Fintype.card_prod, mul_comm]
  rw [t, cond_scale (fun x : X × Fin k => uniform X x.1)
    (by intro i; unfold uniform; positivity), cond_position]

end
#print axioms uniform_position
#print axioms cond_alphabet
end FirstHit.Projection

namespace FirstHit.Words
open Finset Real Projection
noncomputable section
variable {l k y : ℕ}

def letterAt (w : SampleWord l k y) (i : ℕ) : ℕ :=
  if h : i < k then e (w,⟨i,h⟩) else 0

def history (w : SampleWord l k y) : ℕ → List ℕ
  | 0 => []
  | i+1 => letterAt w i :: history w i

theorem history_eq {w v : SampleWord l k y} (i : ℕ) (h : history w i = history v i) :
    ∀ j < i, letterAt w j = letterAt v j := by
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    rw [history, history, List.cons.injEq] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|a
    · exact h.1
    · exact ih h.2 _ a

theorem history_unique :
    Function.Injective (fun w : SampleWord l k y => history w k) := by
  intro w v h
  have hw := ((words_mem l k y w.val).mp w.property).2.2.2
  have hv := ((words_mem l k y v.val).mp v.property).2.2.2
  apply Subtype.ext
  apply List.reverse_injective
  apply List.ext_getElem
  · simp [hw,hv]
  · intro i hi _
    have a : i < k := by simpa [hw] using hi
    have u := history_eq k h i a
    simp [letterAt, a] at u
    have t := congrArg (fun n : ℕ => n+1) u
    change e (w,⟨i,a⟩)+1 = e (v,⟨i,a⟩)+1 at t
    rw [read_exponent, read_exponent] at t
    exact t

def partH (l k y i : ℕ) := ent (uniform (SampleWord l k y)) (fun w => history w i)

theorem history_step (i : Fin k) :
    cond (uniform (SampleWord l k y)) (fun w => e (w,i)) (fun w => history w i.val)
      = partH l k y (i.val+1) - partH l k y i.val := by
  unfold Projection.cond partH
  congr 1
  apply samePartition
  intro w v
  simp [history, letterAt, i.isLt]

theorem history_sum [Nonempty (SampleWord l k y)] :
    ∑ i : Fin k, cond (uniform (SampleWord l k y)) (fun w => e (w,i))
      (fun w => history w i.val) = log ((words l k y).card : ℝ) := by
  simp_rw [history_step]
  have a := Finset.sum_range_sub (partH l k y) k
  rw [← Fin.sum_univ_eq_sum_range] at a
  rw [a]
  unfold partH
  rw [ent_injective _ history_unique]
  have z : ent (uniform (SampleWord l k y)) (fun w => history w 0) = 0 :=
    ent_constant ([] : List ℕ)
  rw [z, sub_zero, Fintype.card_coe]

theorem letter_bound (w : SampleWord l k y) (i : Fin k) : e (w,i) < l+1 := by
  have a : e (w,i)+1 ≤ ∑ j : Fin k, (e (w,j)+1) :=
    single_le_sum (f := fun j => e (w,j)+1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [read_sum] at a
  have b := ((words_mem l k y w.val).mp w.property).2.2.1
  omega

def boundary (k r d : ℕ) : Finset (Fin k) :=
  univ.filter fun i => i.val < r ∨ k < i.val + d

theorem boundary_size (k r d : ℕ) : (boundary k r d).card ≤ r+d := by
  let f := fun i : Fin k => if i.val < r then i.val else r + (k - 1 - i.val)
  rw [← card_range (r+d)]
  apply card_le_card_of_injOn f
  · intro i hi
    have h := (mem_filter.mp hi).2
    rw [mem_coe, mem_range]
    unfold f
    split <;> omega
  · intro i _ j _ hij
    apply Fin.ext
    unfold f at hij
    split_ifs at hij <;> omega

def reveal (r d : ℕ) (x : Ω l k y) :=
  (history x.1 x.2.val, if x.2 ∈ boundary k r d then some x.1 else none)

theorem finiteChain {C : Type*} (g : Ω l k y → C) (r d : ℕ) (hk : 0 < k)
    (hw : (words l k y).Nonempty)
    (hg : ∀ i : Fin k, r ≤ i.val → i.val+d ≤ k → ∀ w v : SampleWord l k y,
      history w i.val = history v i.val → g (w,i) = g (v,i)) :
    (log ((words l k y).card : ℝ) - ((r:ℝ)+d) * log ((l:ℝ)+1)) / k ≤
      cond (uniform (Ω l k y)) e g := by
  obtain ⟨w,hw⟩ := hw
  let : Nonempty (SampleWord l k y) := ⟨⟨w,hw⟩⟩
  let D := boundary k r d
  let R := reveal (l := l) (k := k) (y := y) r d
  let F := fun i : Fin k => cond (uniform (SampleWord l k y))
    (fun v => e (v,i)) (fun v => R (v,i))
  let A := fun i : Fin k => cond (uniform (SampleWord l k y))
    (fun v => e (v,i)) (fun v => history v i.val)
  have hR : ∀ i j : Ω l k y, (R i,i.2) = (R j,j.2) → g i = g j := by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    change (R (u,i),i) = (R (v,j),j) at h
    obtain ⟨a,rfl⟩ := Prod.mk.inj h
    by_cases b : i ∈ boundary k r d
    · have t := (Prod.mk.inj a).2
      have ueq : u = v := by simpa [R,reveal,b] using t
      rw [ueq]
    · have t := (Prod.mk.inj a).1
      simp [boundary] at b
      exact hg i b.1 b.2 u v t
  have hF (i : Fin k) : A i ≤ F i + if i ∈ D then log ((l:ℝ)+1) else 0 := by
    by_cases b : i ∈ D
    · have hz : F i = 0 := by
        unfold F Projection.cond
        apply sub_eq_zero.mpr
        apply samePartition
        intro u v
        change i ∈ boundary k r d at b
        simp [R,reveal,b]
        grind
      rw [hz, zero_add, ite_eq_left b]
      simpa only [Nat.cast_add, Nat.cast_one] using
        cond_alphabet (fun v : SampleWord l k y => e (v,i))
          (fun v => history v i.val) (fun v => letter_bound v i)
    · rw [ite_eq_right b, add_zero]
      apply refineAny _ (by intro x; unfold uniform; positivity)
      intro u v h
      change i ∉ boundary k r d at b
      simp [R,reveal,b,h]
  have a := sum_le_sum (s := univ) (fun i _ => hF i)
  have dd : univ.filter (fun i => i ∈ D) = D := by ext; simp
  rw [sum_add_distrib, ← sum_filter, dd, sum_const, nsmul_eq_mul] at a
  have b : (D.card:ℝ) ≤ (r:ℝ)+d := by exact_mod_cast boundary_size k r d
  have c : 0 ≤ log ((l:ℝ)+1) := log_nonneg (by simp)
  have t := refineAny (uniform (Ω l k y)) (by intro x; unfold uniform; positivity)
    e g (fun x => (R x,x.2)) hR
  rw [uniform_position k e R] at t
  refine le_trans ?_ t
  rw [div_eq_mul_inv, mul_comm _ (k:ℝ)⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by exact_mod_cast hk.le))
  have hsum : ∑ i, A i = log ((words l k y).card : ℝ) := history_sum
  rw [hsum] at a
  change _ ≤ ∑ i, F i
  linarith only [a, mul_le_mul_of_nonneg_right b c]

end
#print axioms history_sum
#print axioms finiteChain
end FirstHit.Words


namespace FirstHit.ReturnWords
open Words Mass Direct Real Finset
noncomputable section

def code (d : ℕ) (x : State) : Fin (3^d) :=
  ⟨(x.val/3) % 3^d, Nat.mod_lt _ (by positivity)⟩

theorem codeOnto (d : ℕ) (b : Fin (3^d)) : ∃ x : State, code d x = b := by
  have hodd (n : ℕ) : 3^n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hp := hodd d
  obtain ⟨u,hu,hb⟩ : ∃ u : ℕ, u%2 = 0 ∧ u%3^d = b.val := by
    by_cases h : b.val%2 = 0
    · exact ⟨b.val,h,Nat.mod_eq_of_lt b.isLt⟩
    · refine ⟨b.val+3^d,by omega,?_⟩
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]
  refine ⟨⟨1+3*u,by omega,by omega⟩,?_⟩
  apply Fin.ext
  change ((1+3*u)/3)%3^d = b.val
  rw [show (1+3*u)/3=u by omega,hb]

def representative (d : ℕ) (b : Fin (3^d)) : State := Classical.choose (codeOnto d b)

theorem codeRep (d : ℕ) (b : Fin (3^d)) :
    code d (representative d b) = b := Classical.choose_spec (codeOnto d b)

def choices (m l : ℕ) (x : State) := family m l (code (m+1) x).val

theorem endpoint (m l : ℕ) (x : State) (w : List ℕ) (hw : w ∈ choices m l x) :
    ∃ v : State, walk x.val w v.val := by
  obtain ⟨ha,hl,_,t,ht⟩ := (family_mem m l (code (m+1) x).val w).mp hw
  have he : x.val/3 ≡ (code (m+1) x).val [MOD 3^w.length] := by
    rw [hl]
    exact (Nat.mod_modEq _ _).symm
  obtain ⟨z,hz⟩ := (ballDomain ht _).mpr he
  have hx := x.property.2
  unfold ballStep at hz
  rw [show 1+3*(x.val/3) = x.val by omega] at hz
  have ho := oddEndpoint _ _ _ x.property.1 ha hz
  exact ⟨⟨1+3*z,ho,by omega⟩,hz⟩

def target (m l : ℕ) (x : State) (w : List ℕ) : State :=
  if hw : w ∈ choices m l x then Classical.choose (endpoint m l x w hw) else x

theorem targetWalk (m l : ℕ) (x : State) (w : List ℕ) (hw : w ∈ choices m l x) :
    walk x.val w (target m l x w).val := by
  rw [target,dite_eq_left hw]
  exact Classical.choose_spec (endpoint m l x w hw)

def kernel (a : ℝ) (ha : 0 < a) (m l : ℕ) (hm : 0 < m) : Direct.Kernel where
  S := choices m l
  p := fun x => prob a m l (code (m+1) x).val
  z := target m l
  d := m+1
  T := l+6*(m+1)+(m+1)
  L := (candidates (l+6*(m+1)) (m+1)).card
  hd := Nat.succ_pos _
  hl := by
    intro x
    apply card_le_card
    intro w hw
    obtain ⟨_,hl,hs,_⟩ := (family_mem m l (code (m+1) x).val w).mp hw
    exact candidates_mem _ _ _ hs hl
  hp := fun x w _ => (probPos a ha m l (code (m+1) x).val hm w).le
  sp := fun x => probSum a ha m l (code (m+1) x).val hm
  legal := by
    intro x w hw
    obtain ⟨ha',hl,hs,_⟩ := (family_mem m l (code (m+1) x).val w).mp hw
    exact ⟨ha',hl,targetWalk m l x w hw,by omega⟩

theorem payCode (a : ℝ) (ha : 0 < a) (m l : ℕ) (hm : 0 < m) (x : State) :
    (kernel a ha m l hm).pay a x =
      Potential.reward (family m l) (prob a m l) (fun w => w.sum+(m+1)) a
        (code (m+1) x).val := rfl

theorem payLog (a : ℝ) (ha : 0 < a) (m l : ℕ) (hm : 0 < m) (x : State) :
    (kernel a ha m l hm).pay a x = log (Z a m l (code (m+1) x).val) :=
  (payCode a ha m l hm x).trans (rewardLog a ha m l _ hm)

theorem kernelHaar (a : ℝ) (ha : 0 < a) (hr : a < log rate)
    (h : BallInput (log rate-a)) :
    ∃ (m l : ℕ) (hm : 0 < m),
      0 < (∑ b : Fin (3^(m+1)),
        (kernel a ha m l hm).pay a (representative (m+1) b)) / (3:ℝ)^(m+1) := by
  obtain ⟨m,l,hm,hp⟩ := positiveReward a ha hr h
  refine ⟨m,l,hm,?_⟩
  simp_rw [payCode,codeRep]
  exact hp

#print axioms targetWalk
#print axioms kernelHaar
#print axioms payLog
end
end FirstHit.ReturnWords



namespace FirstHit.Window
open Finset Mix Projection
open scoped Classical
noncomputable section
variable {Ω A B : Type*} [Fintype Ω]

/-- A zero-mass label contributes nothing, and can carry a point mass. -/
def probAt (p : Ω → ℝ) (g : Ω → A) (X Y : Ω → ℤ) (i a : ℕ)
    (j : ZMod (3^i) × ZMod (3^i) × A) (z : ZMod (3^a) × ZMod (3^a)) : ℝ :=
  if law p (labels g X Y i) j = 0 then (if z = 0 then 1 else 0)
  else lawAt p g X Y i a j z

theorem probAt_mem (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (X Y : Ω → ℤ)
    (i a : ℕ) (j : ZMod (3^i) × ZMod (3^i) × A) :
    probAt p g X Y i a j ∈ simplex _ := by
  by_cases h : law p (labels g X Y i) j = 0
  · apply memSimplex
    · intro z
      simp only [probAt, h, ite_true]
      split <;> norm_num
    · simp [probAt, h]
  · have e : probAt p g X Y i a j = lawAt p g X Y i a j := by
      funext z
      exact ite_eq_right h
    rw [e,lawAt]
    exact memSimplex _ (obsNonneg _ (restNonneg p hp _ _) _)
      ((obsMass _ _).trans (restMass p _ _ h))

theorem replaceNull [Fintype A] (p : Ω → ℝ) (g : Ω → A) (X Y : Ω → ℤ)
    (i a : ℕ) (F : (ZMod (3^a) × ZMod (3^a) → ℝ) → ℝ) :
    ∑ j, law p (labels g X Y i) j * F (probAt p g X Y i a j) =
      ∑ j, law p (labels g X Y i) j * F (lawAt p g X Y i a j) := by
  apply sum_congr rfl
  intro j _
  by_cases h : law p (labels g X Y i) j = 0
  · rw [h, zero_mul, zero_mul]
  · have e : probAt p g X Y i a j = lawAt p g X Y i a j := by
      funext z
      exact ite_eq_right h
    rw [e]

variable [Fintype A] [Fintype B]

theorem incProb (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (y : Ω → B)
    (X Y : Ω → ℤ) (hy : ∀ x z, y x = y z → Y x = Y z) (i a : ℕ) :
    (∑ j, law p (labels g X Y i) j *
      (H (sumLaw (probAt p g X Y i a j)) - H (marg1 (probAt p g X Y i a j)))) ≤
      levels p g y (X+Y) (i+a) - levels p g y (X+Y) i :=
  (replaceNull p g X Y i a (fun r => H (sumLaw r) - H (marg1 r))).trans_le
    (inc p hp g y X Y hy i a)

theorem weakProb (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (g : Ω → A) (y : Ω → B)
    (X Y : Ω → ℤ) (hy : ∀ x z, y x = y z → Y x = Y z) (l a : ℕ) :
    (∑ i ∈ range l, ∑ j, law p (labels g X Y i) j * mi (probAt p g X Y i a j)) ≤
      a * levels p g y X (l+a) := by
  refine Eq.trans_le ?_ (weak p hp g y X Y hy l a)
  exact sum_congr rfl (fun i _ => replaceNull p g X Y i a mi)

end
#print axioms probAt_mem
#print axioms incProb
#print axioms weakProb
end FirstHit.Window




namespace FirstHit.Words
open Finset Real Projection
noncomputable section
open scoped Classical
variable {l k y : ℕ}

def pastBlock (w : SampleWord l k y) (i : ℕ) :=
  (w.val.reverse.take i).reverse

def nextBlock (w : SampleWord l k y) (i d : ℕ) :=
  ((w.val.reverse.drop i).take d).reverse

/-- A function only of the forthcoming word. Illegal words get a dummy value. -/
def digitCode (v : List ℕ) : ℕ :=
  if h : ∃ a, legal a v then Classical.choose h % 3^v.length else 0

theorem digitCode_walk (v : List ℕ) (z x : ℕ) (hz : walk z v x) :
    digitCode v = z % 3^v.length := by
  have h : ∃ a, legal a v := ⟨z, (legal_iff z v).mpr ⟨x,hz⟩⟩
  have a := Classical.choose_spec h
  have b := (legal_iff z v).mpr ⟨x,hz⟩
  unfold legal at a b
  have t := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow v.length v.sum (by decide : Nat.Coprime 3 2)) (a.trans b.symm)
  simpa [digitCode,h] using (show Classical.choose h % 3^v.length = z % 3^v.length from t)

theorem past_eq {w v : SampleWord l k y} (i : Fin k)
    (h : history w i.val = history v i.val) : pastBlock w i.val = pastBlock v i.val := by
  unfold pastBlock
  congr 1
  have hw := ((words_mem l k y w.val).mp w.property).2.2.2
  have hv := ((words_mem l k y v.val).mp v.property).2.2.2
  apply List.ext_getElem
  · simp [hw,hv]
  · intro j hj _
    have a : j < i.val := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (min_le_left _ _)
    have b := a.trans i.isLt
    have t := history_eq i.val h j a
    simp [letterAt,b] at t
    have u := congrArg (fun n : ℕ => n+1) t
    change e (w,⟨j,b⟩)+1 = e (v,⟨j,b⟩)+1 at u
    rw [read_exponent,read_exponent] at u
    rw [List.getElem_take, List.getElem_take]
    exact u

theorem code_at_cut (w : SampleWord l k y) (i d : ℕ) (h : i+d ≤ k) :
    ∃ z, walk y (pastBlock w i) z ∧ digitCode (nextBlock w i d) = z % 3^d := by
  obtain ⟨_,hw,_,hk⟩ := (words_mem l k y w.val).mp w.property
  obtain ⟨a,ha⟩ := (legal_iff y w.val).mp hw
  let v := w.val.reverse.drop i
  have t : (v.drop d).reverse ++ (nextBlock w i d ++ pastBlock w i) = w.val := by
    unfold nextBlock pastBlock v
    rw [← List.append_assoc, ← List.reverse_append, List.take_append_drop,
      ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  rw [← t, walkAppend] at ha
  obtain ⟨b,hb,_⟩ := ha
  obtain ⟨z,hz,hh⟩ := (walkAppend _ _ _ _).mp hb
  have hd : (nextBlock w i d).length = d := by
    rw [nextBlock,List.length_reverse,List.length_take,List.length_drop,List.length_reverse,hk]
    omega
  exact ⟨z,hz,by rw [digitCode_walk _ z b hh,hd]⟩

def localContext (r d : ℕ) (x : Ω l k y) :=
  ((pastBlock x.1 x.2.val).take r, digitCode (nextBlock x.1 x.2.val d))

theorem legalChain (l k y r d : ℕ) (hk : 0 < k) (hw : (words l k y).Nonempty) :
    (log ((words l k y).card : ℝ) - ((r:ℝ)+d) * log ((l:ℝ)+1)) / k ≤
      cond (uniform (Ω l k y)) e (localContext r d) := by
  apply finiteChain _ r d hk hw
  intro i _ hi w v h
  have t := past_eq i h
  obtain ⟨z,hz,hc⟩ := code_at_cut w i.val d hi
  obtain ⟨a,ha,hb⟩ := code_at_cut v i.val d hi
  rw [t] at hz
  have u : z = a := by
    have c := affine _ _ _ hz
    rw [affine _ _ _ ha] at c
    exact mul_left_cancel₀ (show (3:ℕ)^(pastBlock v i.val).length ≠ 0 by positivity)
      (Nat.add_left_cancel c.symm)
  change ((pastBlock w i.val).take r,digitCode (nextBlock w i.val d)) =
    ((pastBlock v i.val).take r,digitCode (nextBlock v i.val d))
  rw [t,hc,hb,u]

end
#print axioms legalChain
end FirstHit.Words


namespace FirstHit.Direct
open Words Projection Real
noncomputable section
def observed (n k r d : ℕ) :=
  Projection.cond (uniform (Ω (n-k) k 1)) e (localContext r d)

theorem Violation.surplus {δ s : ℝ} {n k : ℕ → ℕ} {p : Stationary.Law}
    (h : Violation δ n k s p) (r d : ℕ) :
    ∀ᶠ i in atTop, (1+s)*(log rate+δ/2) < observed (n i) (k i) r d := by
  have t : Tendsto (fun i => (n i : ℝ)/k i) atTop (𝓝 (1+s)) := by
    apply ((tendsto_const_nhds (x := (1:ℝ))).add h.ratio).congr'
    filter_upwards with i
    obtain ⟨u,v,_⟩ := h.bad i
    have hk : 0 < k i := by omega
    rw [Nat.cast_sub (show k i ≤ n i by omega)]
    field_simp
    ring
  have z : Tendsto (fun i => log (n i : ℝ)/(n i : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp h.growing)
  have e' := ((z.mul t).const_mul ((r:ℝ)+d))
  have b := (t.mul_const (log rate+δ)).sub e'
  have hp := h.positive
  have hs := h.interval.1
  have hl : (1+s)*(log rate+δ/2) < (1+s)*(log rate+δ)-((r:ℝ)+d)*(0*(1+s)) := by
    nlinarith
  filter_upwards [b.eventually (lt_mem_nhds hl)] with i hi
  obtain ⟨u,v,w⟩ := h.bad i
  have hk : 0 < k i := by omega
  have hn : 0 < n i := by omega
  have he : (words (n i-k i) (k i) 1).card = layer (n i) 1 (k i) := by
    rw [words_card _ _ _ (by decide),Nat.sub_add_cancel (by omega)]
  have hw : (words (n i-k i) (k i) 1).Nonempty := by
    rw [← Finset.card_pos,he]
    exact_mod_cast (exp_pos _).trans w
  have q := legalChain _ _ _ r d hk hw
  rw [he] at q
  refine lt_of_lt_of_le (lt_of_lt_of_le hi ?_) q
  have j := log_lt_log (exp_pos _) w
  rw [log_exp] at j
  have y := log_le_log (by positivity : (0:ℝ) < ((n i-k i : ℕ):ℝ)+1)
    (show ((n i-k i : ℕ):ℝ)+1 ≤ (n i:ℝ) by exact_mod_cast (show n i-k i+1 ≤ n i by omega))
  have hmul := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (r:ℝ)+d)
  field_simp
  nlinarith
end
#print axioms Violation.surplus
end FirstHit.Direct
namespace FirstHit.Direct
open Real Stationary ReturnWords
noncomputable section

def NoSurplus : Prop :=
  ∀ (δ : ℝ) (n k : ℕ → ℕ) (s : ℝ) (p : Law), Violation δ n k s p →
    ∀ ε : ℝ, 0 < ε → ∃ r d : ℕ, ∃ᶠ i in atTop,
      observed (n i) (k i) r d ≤ (1+s)*log rate + ε

def TransferHaar : Prop :=
  ∀ (a : ℝ) (ha : 0 < a), a < log rate → ∀ (m l : ℕ) (hm : 0 < m),
    0 < (∑ b : Fin (3^(m+1)), (kernel a ha m l hm).pay a (representative (m+1) b)) /
      (3:ℝ)^(m+1) → (kernel a ha m l hm).Positive a

theorem growth_reduction (U : NoSurplus)
    (C : ∀ ε : ℝ, 0 < ε → BallInput ε) (D : TransferHaar) : FirstHitGrowthRate := by
  apply growth_of_stationary
  · intro δ n k s p h
    have hp := h.positive
    have hs := h.interval.1
    obtain ⟨r,d,hf⟩ := U δ n k s p h (δ/2) (by positivity)
    obtain ⟨i,hi,hj⟩ := (hf.and_eventually (h.surplus r d)).exists
    nlinarith
  · intro a ha hb
    obtain ⟨m,l,hm,u⟩ := kernelHaar a ha hb (C _ (sub_pos.mpr hb))
    exact ⟨_, D a ha hb m l hm u⟩
end
#print axioms growth_reduction
end FirstHit.Direct

namespace FirstHit.Direct
open ReturnWords Real Finset
noncomputable section
def flag (d : ℕ) (b : Fin (3^d)) (x : State) : ℝ :=
  if code d x = b then 1 else 0

theorem Kernel.expand (K : Kernel) (d : ℕ) (g : Fin (3^d) → ℝ)
    (n : ℕ) (x : State) :
    K.avg (fun y => g (code d y)) n x =
      ∑ b, g b * K.avg (flag d b) n x := by
  have h (i : ℕ) (y : State) :
      (K.stepOp^[i] (fun z => g (code d z))) y =
        ∑ b, g b * (K.stepOp^[i] (flag d b)) y := by
    induction i generalizing y with
    | zero => simp [flag]
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      change (∑ w ∈ K.S y, K.p y w * (K.stepOp^[i] (fun z => g (code d z))) (K.z y w)) =
        ∑ b, g b * ∑ w ∈ K.S y, K.p y w * (K.stepOp^[i] (flag d b)) (K.z y w)
      simp_rw [ih,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro w _
      ring
  change (∑ i ∈ range (n+1), (K.stepOp^[i] (fun z => g (code d z))) x) / ((n:ℝ)+1) =
    ∑ b, g b * ((∑ i ∈ range (n+1), (K.stepOp^[i] (flag d b)) x) / ((n:ℝ)+1))
  simp_rw [h,← mul_div_assoc, mul_sum]
  rw [sum_comm, sum_div]

def tests (K : Kernel) (a : ℝ) : ℕ → State → ℝ
  | 0 => K.pay a
  | n+1 => fun x => if (code n.unpair.1 x).val = n.unpair.2 then 1 else 0

theorem testFlag (K : Kernel) (a : ℝ) (d : ℕ) (b : Fin (3^d)) :
    tests K a (Nat.pair d b.val + 1) = flag d b := by
  funext x
  rw [tests, Nat.unpair_pair]
  simp [flag,Fin.ext_iff]

def UniformDigits : Prop :=
  ∀ (a : ℝ) (ha : 0 < a), a < log rate → ∀ (m l : ℕ) (hm : 0 < m),
    let K := kernel a ha m l hm
    ∀ v, K.TestLimit (tests K a) v → ∀ b : Fin (3^(m+1)),
      v (Nat.pair (m+1) b.val + 1) = ((3:ℝ)^(m+1))⁻¹

theorem transferDigits (D : UniformDigits) : TransferHaar := by
  intro a ha hr m l hm hpos
  let K := kernel a ha m l hm
  let g := fun b : Fin (3^(m+1)) => K.pay a (representative (m+1) b)
  have eg : K.pay a = fun x => g (code (m+1) x) := by
    funext x
    dsimp [g,K]
    rw [payCode,payCode,codeRep]
  let B := ∑ b, |g b|
  refine ⟨tests K a,fun j => if j = 0 then B else 1,rfl,?_,?_⟩
  · intro j x
    cases j with
    | zero =>
      simp only [tests,eg,ite_true]
      exact single_le_sum (f := fun b => |g b|) (fun b _ => abs_nonneg _) (mem_univ _)
    | succ j =>
      simp only [tests,Nat.succ_ne_zero,ite_false]
      split <;> norm_num
  intro v hv _
  have u := D a ha hr m l hm v hv
  obtain ⟨x,φ,_,t⟩ := hv
  have tb (b : Fin (3^(m+1))) : Tendsto (fun i => g b * K.avg (flag (m+1) b) (φ i) (x i))
      atTop (𝓝 (g b * ((3:ℝ)^(m+1))⁻¹)) := by
    have e := t (Nat.pair (m+1) b.val+1)
    rw [testFlag,u b] at e
    exact e.const_mul _
  have v0 := t 0
  change Tendsto (fun i => K.avg (K.pay a) (φ i) (x i)) atTop (𝓝 (v 0)) at v0
  simp_rw [eg,K.expand] at v0
  have eq := tendsto_nhds_unique v0 (tendsto_finsetSum _ (fun b _ => tb b))
  rw [eq,← sum_mul,← div_eq_mul_inv]
  exact hpos
end
#print axioms transferDigits
end FirstHit.Direct


namespace FirstHit.Window
open Finset Mix Projection Filter Real Topology
open scoped Classical
noncomputable section

/-- Indicator of the two entropy conditions at a single window label. -/
def goodFlag {a : ℕ} (ha : 0 < a) (δ α : ℝ)
    (r : ZMod (3^a) × ZMod (3^a) → ℝ) : ℝ :=
  if H (marg1 r) ≤ a * log 3 - δ ∧
      α ≤ H (digitLaw (reduction a ha) (marg2 r)) then 1 else 0

theorem flagBounds {a : ℕ} (ha : 0 < a) (δ α : ℝ)
    (r : ZMod (3^a) × ZMod (3^a) → ℝ) :
    0 ≤ goodFlag ha δ α r ∧ goodFlag ha δ α r ≤ 1 := by
  unfold goodFlag
  split <;> norm_num

theorem flagGood {a : ℕ} (ha : 0 < a) (δ α : ℝ)
    (r : ZMod (3^a) × ZMod (3^a) → ℝ) (h : 0 < goodFlag ha δ α r) :
    H (marg1 r) ≤ a * log 3 - δ ∧
      α ≤ H (digitLaw (reduction a ha) (marg2 r)) := by
  unfold goodFlag at h
  split at h
  · assumption
  · exact (lt_irrefl _ h).elim

/-- Finite integer-valued variables with additional finite conditioning data.
The sample and label types may change with the scale n. -/
theorem finiteWindowContradiction
    {Ω A B : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (a : ℕ) (ha : 0 < a) (δ α : ℝ) (hd : 0 < δ) (ht : 0 < α)
    (l : ℕ → ℕ) (p : ∀ n, Ω n → ℝ) (g : ∀ n, Ω n → A n) (y : ∀ n, Ω n → B n)
    (X Y : ∀ n, Ω n → ℤ) (hp : ∀ n x, 0 ≤ p n x) (sp : ∀ n, ∑ x, p n x = 1)
    (hy : ∀ n x z, y n x = y n z → Y n x = Y n z)
    (D c : ℝ) (hb : 0 < D) (hc : 0 < c)
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ D * n)
    (many : ∃ᶠ n : ℕ in atTop, c*(n:ℝ) ≤
      ∑ i ∈ range (l n), ∑ j, law (p n) (labels (g n) (X n) (Y n) i) j *
        goodFlag ha δ α (probAt (p n) (g n) (X n) (Y n) i a j))
    (small : Tendsto (fun n =>
      levels (p n) (g n) (y n) (X n + Y n) (l n+a) / (n:ℝ)) atTop (𝓝 0))
    (dep : Tendsto (fun n =>
      levels (p n) (g n) (y n) (X n) (l n+a) / (n:ℝ)) atTop (𝓝 0)) : False := by
  let J := fun (n i : ℕ) => ZMod (3^i) × ZMod (3^i) × A n
  let m := fun n i => Fintype.card (J n i)
  let e : ∀ n i, Fin (m n i) ≃ J n i := fun n i => (Fintype.equivFin (J n i)).symm
  let r := fun n i => probAt (p n) (g n) (X n) (Y n) i a
  let q := fun n i => law (p n) (labels (g n) (X n) (Y n) i)
  let G := fun n => levels (p n) (g n) (y n) (X n+Y n)
  have hr (n i) (j : J n i) : r n i j ∈ simplex _ :=
    probAt_mem (p n) (hp n) (g n) (X n) (Y n) i a j
  have hq (n i) (j : J n i) : 0 ≤ q n i j := obsNonneg (p n) (hp n) (labels (g n) (X n) (Y n) i) j
  have hg (n) : Monotone (G n) ∧ 0 ≤ G n 0 := by
    have t := levelDiff _ (hp n) (g n) (y n) (X n + Y n)
    exact ⟨t.1,t.2 0⟩
  have index (n i) (f : J n i → ℝ) :
      ∑ j, f (e n i j) = ∑ j, f j := Equiv.sum_comp (e n i) f
  refine conditionalWindowContradiction a ha δ α hd ht l m
    (fun n i j => r n i (e n i j)) (fun n i j => q n i (e n i j))
    (fun n i j => goodFlag ha δ α (r n i (e n i j))) G D c hb hc hl
    (Eventually.of_forall hg) (fun n i _ j => hr n i (e n i j)) (fun n i _ j => hq n i (e n i j))
    ?_ (fun n i _ j => flagBounds ha δ α (r n i (e n i j)))
    (fun n i _ j => flagGood ha δ α (r n i (e n i j)))
    ?_ ?_ small ?_
  · intro n i _
    exact (index n i (q n i)).trans ((obsMass (p n) (labels (g n) (X n) (Y n) i)).trans (sp n))
  · refine Eventually.of_forall ?_
    intro n i _
    exact (index n i (fun j =>
      q n i j * (H (sumLaw (r n i j)) - H (marg1 (r n i j))))).trans_le
      (incProb _ (hp n) (g n) (y n) (X n) (Y n) (hy n) i a)
  · refine many.mono ?_
    intro n hn
    exact hn.trans_eq (sum_congr rfl (fun i _ =>
      (index n i (fun j => q n i j * goodFlag ha δ α (r n i j))).symm))
  · have upper : Tendsto (fun n => (a:ℝ) *
        (levels (p n) (g n) (y n) (X n) (l n+a) / (n:ℝ))) atTop (𝓝 0) := by
      simpa using dep.const_mul (a:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper ?_ ?_
    · intro n
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      have t := hr n i (e n i j)
      exact mul_nonneg (hq n i (e n i j)) (mi_nonneg (r n i (e n i j)) t.1.1 t.2)
    · intro n
      dsimp only
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine Eq.trans_le ?_ (weakProb _ (hp n) (g n) (y n) (X n) (Y n) (hy n) (l n) a)
      exact sum_congr rfl fun i _ => index n i (fun j => q n i j * mi (r n i j))

end
#print axioms finiteWindowContradiction
end FirstHit.Window




namespace FirstHit.Projection
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {X A : Type*} [Fintype X]

/-- Keep the tail only. The retained coarse alphabet is 0,...,J. -/
def erased (J x : ℕ) : ℕ := if x < J then 0 else x

theorem clipLoss (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (f : X → ℕ) (g : X → A) (J : ℕ) :
    cond p f g - cond p (fun x => min J (f x)) g ≤ ent p (fun x => erased J (f x)) := by
  let u := fun x => erased J (f x)
  let v := fun x => (min J (f x),g x)
  have a := refineAny p hp u (fun _ => ()) v (fun _ _ _ => rfl)
  have b : ent p (fun _ => ()) = 0 := by
    have e : law p (fun _ => ()) () = 1 := by simp [law,sp]
    simp [ent,e]
  rw [determined p u (fun _ => ()) (fun _ _ _ => rfl), b, sub_zero] at a
  have d : ent p (fun x => (u x,v x)) = ent p (fun x => (f x,g x)) := by
    apply samePartition
    intro i j
    simp only [Prod.mk.injEq,u,v,erased]
    split_ifs <;> grind
  unfold cond at a ⊢
  rw [d] at a
  change _ - (ent p v - ent p g) ≤ ent p u
  linarith only [a]

private theorem lawImage (p : X → ℝ) (f : X → ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ univ.image f, law p f i * g i = ∑ x, p x * g (f x) := by
  unfold law
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h : f x ∈ univ.image f := mem_image_of_mem f (mem_univ x)
  simp [h]

private theorem expTail (S : Finset ℕ) (J : ℕ) (q : ℝ) (hq : 0 < q) (hl : q < 1)
    (hs : ∀ i ∈ S, i = 0 ∨ J ≤ i) :
    ∑ i ∈ S, q^(2*i) ≤ 1 + q^J * (1-q)⁻¹ := by
  calc
    _ ≤ ∑ i ∈ S, ((if i = 0 then (1:ℝ) else 0) + q^J * q^i) := by
      apply sum_le_sum
      intro i hi
      by_cases h : i = 0
      · subst i
        simp only [mul_zero, pow_zero, ite_true, mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · rw [ite_eq_right h, zero_add, two_mul, pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hq.le hl.le ((hs i hi).resolve_left h)) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have u : (∑ i ∈ S, if i = 0 then (1:ℝ) else 0) ≤ 1 := by
        by_cases h : 0 ∈ S <;> simp [h]
      have t := (summable_geometric_of_lt_one hq.le hl).sum_le_tsum S
        (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one hq.le hl] at t
      exact add_le_add u (mul_le_mul_of_nonneg_left t (by positivity))

theorem eraseBound (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (f : X → ℕ) (J : ℕ) (t : ℝ) (ht : 0 < t) :
    ent p (fun x => erased J (f x)) ≤
      exp (-t)^J * (1-exp (-t))⁻¹ + 2*t * ∑ x, p x * (f x : ℝ) := by
  let u := fun x => erased J (f x)
  let S := univ.image u
  let q := exp (-t)
  have hq : 0 < q := exp_pos _
  have hl : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs : ∀ i ∈ S, i = 0 ∨ J ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    unfold u erased
    split <;> omega
  have a := expTail S J q hq hl hs
  have b := sum_le_sum (s := S) (fun i _ =>
    Geometric.tangent (law p u i) (q^(2*i)) (obsNonneg p hp u i) (by positivity))
  have mass : ∑ i ∈ S, law p u i = 1 := by
    simpa only [mul_one,sp] using lawImage p u (fun _ => 1)
  have loss : ∑ i ∈ S, -(law p u i * log (law p u i)) = ent p u := by
    unfold ent
    rw [sum_neg_distrib, sum_neg_distrib]
    exact congrArg Neg.neg (lawImage p u (fun i => log (law p u i)))
  have weight : ∑ i ∈ S, law p u i * log (q^(2*i)) =
      -(2*t) * ∑ x, p x * (u x : ℝ) := by
    rw [lawImage p u (fun i => log (q^(2*i))), mul_sum]
    apply sum_congr rfl
    intro x _
    unfold q
    rw [log_pow, log_exp]
    push_cast
    ring
  have c : ∑ x, p x * (u x : ℝ) ≤ ∑ x, p x * (f x : ℝ) := by
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hp x)
    have z : u x ≤ f x := by unfold u erased; split <;> omega
    exact_mod_cast z
  rw [loss, sum_sub_distrib, sum_sub_distrib, mass, weight] at b
  change ent p u ≤ q^J * (1-q)⁻¹ + _
  linarith only [a,b,mul_le_mul_of_nonneg_left c (show 0 ≤ 2*t by positivity)]

/-- The cutoff is independent of the finite probability space, the size of
the conditioning alphabet, and the law, given one common moment bound. -/
theorem uniformClip (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ {Ω B : Type*} [Fintype Ω] (p : Ω → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → ∀ (f : Ω → ℕ) (g : Ω → B),
      (∑ x, p x * (f x : ℝ)) ≤ C →
      cond p f g ≤ cond p (fun x => min J (f x)) g + ε := by
  let t := ε / (4*(C+1))
  have ht : 0 < t := by unfold t; positivity
  have e : t * (4*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have h : 2*t*C ≤ ε/2 := by linarith
  have hq : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have l : Tendsto (fun J : ℕ => exp (-t)^J * (1-exp (-t))⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hq).mul_const (1-exp (-t))⁻¹
  filter_upwards [l.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))] with J hJ
  intro Ω B inst p hp sp f g hf
  change exp (-t)^J * (1-exp (-t))⁻¹ < ε/2 at hJ
  have a := clipLoss p hp sp f g J
  have b := eraseBound p hp sp f J t ht
  linarith only [a,b,hJ,h,mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*t by positivity)]

end
#print axioms clipLoss
#print axioms eraseBound
#print axioms uniformClip
end FirstHit.Projection

namespace FirstHit.Words
open Finset Real Filter Projection

theorem uniformClipWords (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ l k y : ℕ, 0 < k → (words l k y).Nonempty →
      (l:ℝ)/k ≤ C → ∀ {B : Type*} (g : Ω l k y → B),
      cond (uniform (Ω l k y)) e g ≤
        cond (uniform (Ω l k y)) (fun x => min J (e x)) g + ε := by
  filter_upwards [uniformClip C ε hC he] with J hJ
  intro l k y hk hw hmean B g
  have hm := (rotatingMean l k y hk hw).trans hmean
  obtain ⟨w,h⟩ := hw
  let : Nonempty (Ω l k y) := ⟨(⟨w,h⟩,⟨0,hk⟩)⟩
  apply hJ (uniform (Ω l k y)) (by intro x; unfold uniform; positivity) uniform_sum e g
  unfold uniform
  rw [← mul_sum, mul_comm ((Fintype.card (Ω l k y) : ℝ)⁻¹), ← div_eq_mul_inv]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hm
  exact sum_le_sum fun x _ => le_add_of_nonneg_right zero_le_one

#print axioms uniformClipWords
end FirstHit.Words


namespace FirstHit.BallTransfer
open Words Mass ReturnWords Real Finset Filter
noncomputable section
open scoped Classical

abbrev UnitBall (m : ℕ) := Fin 2 × Fin (3^(m+1))
abbrev Law := ∀ m : ℕ, UnitBall m → ℝ

def Transfer (μ : Law) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ E : Finset (UnitBall m), (E.card:ℝ) / (2 * (3:ℝ)^(m+1)) ≤
      C * (∑ b ∈ E, μ m b) + δ

def Cutoff (μ : Law) : Prop :=
  ∀ m (b : Fin (3^(m+1))) (t : ℝ), t < μ m (0,b) →
    ∃ l, t ≤ coreMass m l b.val

def event (m b : ℕ) (w : List ℕ) : Prop :=
  admissible w ∧ w.length = m ∧ ∃ x, walk (1+3*b) w x ∧ x%3 ≠ 0

def term (m b : ℕ) (w : List ℕ) : ℝ :=
  if event m b w then geom optimum m w.sum else 0

theorem finiteBound (m b : ℕ) (S : Finset (List ℕ)) :
    ∑ w ∈ S, term m b w ≤ coreMass m (S.sup List.sum) b := by
  unfold term coreMass
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨hs,ha,hl,hx⟩ := mem_filter.mp hw
    rw [core,mem_filter,words_mem]
    refine ⟨⟨ha,?_,Finset.le_sup (f := List.sum) hs,hl⟩,hx⟩
    obtain ⟨x,hx,_⟩ := hx
    exact (legal_iff _ _).mpr ⟨x,hx⟩
  · intro w _ _
    have h : 0 < optimum := by linarith [optimum_gt]
    have h' : 0 < optimum-1 := by linarith [optimum_gt]
    unfold geom
    positivity

theorem cutoffOfSeries {μ : Law}
    (hs : ∀ m (b : Fin (3^(m+1))), ∃ z : ℝ,
      μ m (0,b) ≤ z ∧ HasSum (term m b.val) z) : Cutoff μ := by
  intro m b t ht
  obtain ⟨z,hz,h⟩ := hs m b
  have h' : ∀ᶠ S : Finset (List ℕ) in atTop, t < ∑ w ∈ S, term m b.val w :=
    (tendsto_order.mp h).1 t (ht.trans_le hz)
  obtain ⟨S,hS⟩ := h'.exists
  exact ⟨_,hS.le.trans (finiteBound m b.val S)⟩

theorem balls {μ : Law} (hμ : Transfer μ) (hc : Cutoff μ)
    {ε : ℝ} (he : 0 < ε) : BallInput ε := by
  intro ρ hρ
  obtain ⟨C,hC,hg⟩ := hμ (ρ/4) (by positivity)
  apply Eventually.frequently
  have hlarge : ∀ᶠ m : ℕ in atTop, 12*C/(ρ*ε) < (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hg,hlarge] with m hm hM
  have htiny : C*(3*exp (-(m:ℝ)*ε)) ≤ ρ/4 := by
    rw [neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have u := (div_lt_iff₀ (by positivity : 0 < ρ*ε)).mp hM
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp ((m:ℝ)*ε)) hρ.le
    linarith only [u,v,hρ]
  let T := univ.filter (fun b : Fin (3^(m+1)) => μ m (0,b) ≤ floorMass m ε)
  let f : Fin (3^(m+1)) → UnitBall m := fun b => (0,b)
  have hi : Set.InjOn f (T : Set _) := fun _ _ _ _ e => congrArg Prod.snd e
  have hT := hm (T.image f)
  rw [card_image_of_injOn hi,sum_image hi] at hT
  have hs := smallBalls m ε T (fun b => μ m (0,b))
    (by simpa using card_le_univ T) (fun _ hb => (mem_filter.mp hb).2)
  have hratio : (T.card:ℝ) / (2*(3:ℝ)^(m+1)) ≤ ρ/2 := by
    exact hT.trans (by
      have u : C * (∑ b ∈ T, μ m (f b)) ≤ ρ/4 :=
        (mul_le_mul_of_nonneg_left hs hC).trans htiny
      linarith only [u])
  have hbad := (div_le_iff₀ (by positivity : 0 < 2*(3:ℝ)^(m+1))).mp hratio
  refine ⟨univ \ T,?_,?_⟩
  · have hcard : ((univ \ T).card:ℝ) + T.card = (3:ℝ)^(m+1) := by
      exact_mod_cast (show (univ \ T).card + T.card = 3^(m+1) by
        rw [card_sdiff_add_card_eq_card (subset_univ T),card_univ,Fintype.card_fin])
    linarith only [hcard,hbad]
  · intro b hb
    have hnb := (mem_sdiff.mp hb).2
    have hv : floorMass m ε < μ m (0,b) :=
      lt_of_not_ge (fun h => hnb (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact hc m b _ ((half_lt_self (show 0 < floorMass m ε from exp_pos _)).trans hv)

#print axioms balls
#print axioms cutoffOfSeries
end
end FirstHit.BallTransfer


namespace FirstHit.BallTransfer
open Finset Filter
noncomputable section

def shiftMass {m : ℕ} (T : Equiv.Perm (UnitBall m)) (ν : UnitBall m → ℝ)
    (E : Finset (UnitBall m)) (i : ℕ) : ℝ :=
  ∑ x ∈ E, ν (T^[i] x)

theorem shift_bound {m : ℕ} (T : Equiv.Perm (UnitBall m)) (ν : UnitBall m → ℝ)
    {r : ℝ} (hr : 1 ≤ r) (hs : ∀ x, ν (T x) ≤ r * ν x)
    (E : Finset (UnitBall m)) (i : ℕ) :
    shiftMass T ν E i ≤ r^i * ∑ x ∈ E, ν x := by
  unfold shiftMass
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (hs _).trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem transferOfCycles (μ : Law) (T : ∀ m, Equiv.Perm (UnitBall m))
    {r : ℝ} (hr : 1 ≤ r) (hp : ∀ m x, 0 ≤ μ m x)
    (hs : ∀ m x, μ m (T m x) ≤ r * μ m x)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, 0 < M ∧ ∀ᶠ m : ℕ in atTop,
      ∃ ν : UnitBall m → ℝ,
        (∀ A : Finset (UnitBall m), (∑ x ∈ A, ν x) ≤ (∑ x ∈ A, μ m x) + δ) ∧
        ∀ E : Finset (UnitBall m), (∑ i ∈ range M, shiftMass (T m) ν E i) =
          (M:ℝ) * ((E.card:ℝ) / (2*(3:ℝ)^(m+1)))) : Transfer μ := by
  intro δ hδ
  obtain ⟨M,hM,hm⟩ := ha δ hδ
  have hr0 : 0 ≤ r := by linarith
  refine ⟨r^(M-1),pow_nonneg hr0 _,?_⟩
  filter_upwards [hm] with m h
  obtain ⟨ν,hn,hu⟩ := h
  intro E
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by exact_mod_cast hM)
  rw [← hu]
  have hv : 0 ≤ ∑ x ∈ E, μ m x := sum_nonneg (fun x _ => hp m x)
  calc
    _ ≤ ∑ _i ∈ range M, (r^(M-1) * (∑ x ∈ E, μ m x) + δ) := by
      apply sum_le_sum
      intro i hi
      have hinj : Set.InjOn ((T m)^[i]) (E : Set _) := ((T m).injective.iterate i).injOn
      have z := hn (E.image ((T m)^[i]))
      rw [sum_image hinj,sum_image hinj] at z
      have hi' := mem_range.mp hi
      exact z.trans (add_le_add
        ((shift_bound (T m) (μ m) hr (hs m) E i).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (show i ≤ M-1 by omega)) hv))
        (le_refl δ))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

#print axioms transferOfCycles
end
end FirstHit.BallTransfer


namespace FirstHit.Direct
open Real Projection Words
noncomputable section

def FiniteUpper : Prop :=
  ∀ δ n k s p, Violation δ n k s p → ∀ ε : ℝ, 0 < ε → ∀ J : ℕ,
    ∃ r d : ℕ, ∃ᶠ i in atTop,
      Projection.cond (uniform (Ω (n i-k i) (k i) 1)) (fun x => min J (e x))
        (localContext r d) ≤ (1+s)*log rate + ε

theorem finiteToUpper (U : FiniteUpper) : NoSurplus := by
  intro δ n k s p h ε he
  obtain ⟨J,hJ⟩ := (uniformClipWords 11 (ε/2) (by norm_num) (by positivity)).exists
  obtain ⟨r,d,hf⟩ := U δ n k s p h (ε/2) (by positivity) J
  refine ⟨r,d,hf.mono ?_⟩
  intro i hi
  obtain ⟨hu,hv,hw⟩ := h.bad i
  have hk : 0 < k i := by omega
  have hy : (words (n i-k i) (k i) 1).Nonempty := by
    rw [← Finset.card_pos,words_card _ _ _ (by decide),Nat.sub_add_cancel (by omega)]
    exact_mod_cast (exp_pos _).trans hw
  have hm : ((n i-k i:ℕ):ℝ)/k i ≤ 11 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k i)).mpr
    exact_mod_cast (show n i-k i ≤ 11*k i by omega)
  refine (hJ _ _ _ hk hy hm (localContext r d)).trans ?_
  linarith only [hi]

theorem growth_reduction_finite (U : FiniteUpper) (D : UniformDigits)
    (μ : BallTransfer.Law) (hμ : BallTransfer.Transfer μ) (hc : BallTransfer.Cutoff μ) : FirstHitGrowthRate :=
  growth_reduction (finiteToUpper U) (fun _ he => BallTransfer.balls hμ hc he) (transferDigits D)

end
#print axioms growth_reduction_finite
end FirstHit.Direct

namespace FirstHit.BallTransfer
open Finset ReturnWords
noncomputable section

def envelope : Law := fun m x =>
  if x.1 = 0 then ⨆ l : ℕ, min 1 (coreMass m l x.2.val) else 1

theorem envelopeCutoff : Cutoff envelope := by
  intro m b t ht
  simp only [envelope,ite_true] at ht
  by_contra! h
  apply ht.not_ge
  exact ciSup_le fun i => (min_le_right _ _).trans (h i).le

theorem envelopeTransfer (μ : Law) (ht : Transfer μ) (hc : Cutoff μ)
    (bound : ∀ m x, μ m x ≤ 1) : Transfer envelope := by
  have dom (m : ℕ) (x : UnitBall m) : μ m x ≤ envelope m x := by
    unfold envelope
    split
    next e =>
      obtain ⟨j,b⟩ := x
      change j = 0 at e
      subst j
      by_contra! h
      have hb : BddAbove (Set.range fun l : ℕ => min (1:ℝ) (coreMass m l b.val)) := by
        exact ⟨1, by rintro _ ⟨i,rfl⟩; exact min_le_left _ _⟩
      obtain ⟨u,h1,h2⟩ := exists_between h
      obtain ⟨k,hk⟩ := hc m b u h2
      have e' := le_ciSup hb k
      exact h1.not_ge ((le_min (h2.le.trans (bound _ _)) hk).trans e')
    next => exact bound _ _
  intro δ hd
  obtain ⟨C,hC,h⟩ := ht δ hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with m hm
  intro E
  exact (hm E).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => dom m x) hC) δ)
end
end FirstHit.BallTransfer

namespace FirstHit.Direct
theorem growth_of_envelope (U : FiniteUpper) (D : UniformDigits)
    (C : BallTransfer.Transfer BallTransfer.envelope) : FirstHitGrowthRate :=
  growth_reduction_finite U D BallTransfer.envelope C BallTransfer.envelopeCutoff
#print axioms growth_of_envelope
end FirstHit.Direct
