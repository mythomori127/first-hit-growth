import GrowthProof.Finite

/-! A discrete alternative to averaging rescaled step functions in an integral.
Every index in each of the 2399 intervals contributes, with the variation of
the logarithm over the whole interval charged to its two endpoints. -/
namespace FirstHit.Decay
open Real Finset Filter
open scoped Classical
noncomputable section

private def w (i : ℕ) := ((i:ℝ)+1)/(i+1003)
private def L (i : ℕ) := log (((i:ℝ)+1003)/(i+1))

private theorem wpos (i : ℕ) : 0 < w i := by unfold w; positivity

private theorem margin : 1172 ≤ ∑ i ∈ range 2399, w i := by
  have c : log (17/5) < 1.224 := by
    apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 17/5)).mpr
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.224) 10)
    norm_num [sum_range_succ,Nat.factorial]
  let f : ℕ → ℝ := fun i => log (i+1002 : ℝ)
  have z (i : ℕ) : 1 - 1002*(f (i+1)-f i) ≤ w i := by
    have t := log_le_sub_one_of_pos
      (by positivity : 0 < ((i:ℝ)+1002)/(i+1003))
    rw [log_div (by positivity) (by positivity)] at t
    have e : w i = 1 + 1002 * (((i:ℝ)+1002)/(i+1003)-1) := by
      unfold w
      field_simp
      ring
    rw [e]
    unfold f
    rw [Nat.cast_succ,show (i:ℝ)+1+1002 = i+1003 by ring]
    linarith only [t]
  refine le_trans ?_ (sum_le_sum (s := range 2399) (fun i _ => z i))
  rw [sum_sub_distrib,← mul_sum,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
  have t : f 2399 - f 0 ≤ log (17/5) := by
    unfold f
    rw [← log_div (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    norm_num
  push_cast
  linarith only [t,c]

private def gap (F : ℕ → ℝ) (q i : ℕ) :=
  F ((i+1002)*q) - F ((i+1)*q)

private theorem tangent (J F : ℕ → ℝ) (pos : ∀ t, 0 < J t)
    (mono : Monotone F) (eq : ∀ t, F t = log (J 0) - log (J t))
    (q : ℕ) (hq : 0 < q)
    (budget : (∑ t ∈ range (2400*q), J (1000*q+t)/J t) ≤ 1170*q) :
    2 + (∑ i ∈ range 2399, w i * L i) ≤ ∑ i ∈ range 2399, w i * gap F q i := by
  let f := fun t => J (1000*q+t) / J t
  have one (i j : ℕ) (hj : j < q) :
      w i + w i * L i - w i * gap F q i ≤ f ((i+1)*q+j) := by
    let t := (i+1)*q+j
    have d : F (1000*q+t) - F t ≤ gap F q i := by
      unfold gap
      apply sub_le_sub
      · apply mono
        unfold t
        simp only [Nat.add_mul,one_mul]
        omega
      · exact mono (Nat.le_add_right _ _)
    have x := mul_le_mul_of_nonneg_left
      (add_one_le_exp (L i - (F (1000*q+t)-F t))) (wpos i).le
    have ef : w i * exp (L i - (F (1000*q+t)-F t)) = f t := by
      rw [eq,eq,show L i - (log (J 0) - log (J (1000*q+t)) - (log (J 0) - log (J t))) =
        L i + (log (J (1000*q+t))-log (J t)) by ring,exp_add,exp_sub,
        exp_log (pos _),exp_log (pos _),← mul_assoc]
      unfold L w f
      rw [exp_log (by positivity),div_mul_div_cancel₀ (by positivity),div_self (by positivity),
        one_mul]
    rw [ef] at x
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left d (wpos i).le]) x
  have s : (∑ i ∈ range 2399, ∑ _j ∈ range q,
      (w i + w i * L i - w i * gap F q i)) ≤ 1170*q := by
    have a : (∑ i ∈ range 2399, ∑ j ∈ range q, f ((i+1)*q+j)) ≤
        ∑ k ∈ range (2400*q), f k := by
      rw [← Finite.group_sum f q 2400]
      conv_rhs => rw [show 2400 = 2399+1 from rfl, sum_range_succ']
      exact le_add_of_nonneg_right
        (sum_nonneg fun j _ => div_nonneg (pos _).le (pos _).le)
    exact (sum_le_sum (fun i _ => sum_le_sum (fun j h => one i j (mem_range.mp h)))).trans
      (a.trans budget)
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_add_distrib] at s
  rw [mul_comm (1170:ℝ)] at s
  have t := le_of_mul_le_mul_left s (by positivity : (0:ℝ) < q)
  linarith only [margin,t]

private def weight (q : ℕ) : ℝ := log ((q+1:ℕ):ℝ) - log q

private theorem sum_weight {m n : ℕ} (h : m ≤ n) :
    ∑ q ∈ Ico m n, weight q = log n - log m := by
  rw [sum_Ico_eq_sub _ h]
  unfold weight
  rw [sum_range_sub (fun i : ℕ => log i),sum_range_sub (fun i : ℕ => log i)]
  ring

private theorem weight_pos {q : ℕ} (h : 0 < q) : 0 ≤ weight q :=
  sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr (by omega)))

/-- The logarithmic weight of the scales crossing any fixed digit. -/
private theorem crossing (i : ℕ) (hi : i < 2399) (u Q N : ℕ) (hQ : 3400 ≤ Q) :
    ∑ q ∈ (Ico Q N).filter (fun q => (i+1)*q ≤ u ∧ u < (i+1002)*q),
      weight q ≤ L i := by
  let S := (Ico Q N).filter (fun q => (i+1)*q ≤ u ∧ u < (i+1002)*q)
  change ∑ q ∈ S, weight q ≤ _
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]
    apply log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := S.min'_mem _
  have hb : b ∈ S := S.max'_mem _
  have ab : a ≤ b := S.le_max' _ ha
  obtain ⟨hqa,_,hua⟩ := mem_filter.mp ha
  have lo := (mem_Ico.mp hqa).1
  have hu := (mem_filter.mp hb).2.1
  have ap : 0 < a := by omega
  have ratio : (b+1)*(i+1) ≤ (i+1003)*a := by
    rw [Nat.add_mul b 1 (i+1),one_mul,Nat.mul_comm b,
      show i+1003=i+1002+1 by omega,Nat.add_mul (i+1002) 1 a,one_mul]
    omega
  refine le_trans (b := ∑ q ∈ Ico a (b+1), weight q) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun q h => mem_Ico.mpr ⟨S.min'_le _ h,Nat.lt_succ_of_le (S.le_max' _ h)⟩
    · intro q h _
      exact weight_pos (ap.trans_le (mem_Ico.mp h).1)
  · rw [sum_weight (by omega),← log_div (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast ratio

private theorem average (F : ℕ → ℝ) (mono : Monotone F) (h0 : F 0 = 0)
    (i : ℕ) (hi : i < 2399) (Q N : ℕ) (hQ : 3400 ≤ Q) :
    ∑ q ∈ Ico Q N, weight q * gap F q i ≤ L i * F (3400*N) := by
  let Δ := fun u => F (u+1)-F u
  have eq (q : ℕ) (hq : q ∈ Ico Q N) :
      gap F q i = ∑ u ∈ range (3400*N),
        if (i+1)*q ≤ u ∧ u < (i+1002)*q then Δ u else 0 := by
    have e : (i+1002)*q ≤ 3400*N := Nat.mul_le_mul (by omega) (mem_Ico.mp hq).2.le
    have b : (i+1)*q ≤ (i+1002)*q := Nat.mul_le_mul_right _ (by omega)
    rw [← sum_filter,show (range (3400*N)).filter
      (fun u => (i+1)*q ≤ u ∧ u < (i+1002)*q) = Ico ((i+1)*q) ((i+1002)*q) by
        ext u; simp only [mem_filter,mem_range,mem_Ico]; omega,
      sum_Ico_eq_sub _ b]
    unfold Δ gap
    rw [sum_range_sub F,sum_range_sub F]
    ring
  calc
    _ = ∑ q ∈ Ico Q N, ∑ u ∈ range (3400*N),
         (if (i+1)*q ≤ u ∧ u < (i+1002)*q then weight q else 0) * Δ u := by
      apply sum_congr rfl
      intro q hq
      rw [eq q hq,mul_sum]
      exact sum_congr rfl fun u _ => by split <;> simp
    _ ≤ ∑ u ∈ range (3400*N), L i * Δ u := by
      rw [sum_comm]
      apply sum_le_sum
      intro u _
      rw [← sum_mul,← sum_filter]
      exact mul_le_mul_of_nonneg_right (crossing i hi u Q N hQ)
        (sub_nonneg.mpr (mono (Nat.le_succ u)))
    _ = _ := by
      unfold Δ
      rw [← mul_sum,sum_range_sub F,h0,sub_zero]

set_option maxRecDepth 8192 in
theorem summable (J : ℕ → ℝ) (nn : ∀ n, 0 ≤ J n) (anti : Antitone J)
    (h : ∀ᶠ q : ℕ in atTop, ∑ t ∈ range (2400*q), J (1000*q+t)/J t ≤ 1170*q) :
    Summable J := by
  by_cases pos : ∀ t, 0 < J t
  case neg =>
    push Not at pos
    obtain ⟨t,ht⟩ := pos
    apply summable_of_ne_finset_zero (s := range t)
    intro n hn
    exact le_antisymm ((anti (by simpa using hn : t ≤ n)).trans ht) (nn n)
  let F := fun t => log (J 0)-log (J t)
  have h0 : F 0 = 0 := sub_self _
  have mono : Monotone F := fun _ _ he => sub_le_sub_left (log_le_log (pos _) (anti he)) _
  let A := ∑ i ∈ range 2399, w i * L i
  have a : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (wpos i).le (by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith)
  obtain ⟨Q,H⟩ := eventually_atTop.1 ((eventually_ge_atTop 3400).and h)
  have hQ := (H Q le_rfl).1
  have qp : 0 < Q := by omega
  have main (N : ℕ) (hn : Q ≤ N) : (log N - log Q)*(2+A) ≤ A*F (3400*N) := by
    calc
      _ = ∑ q ∈ Ico Q N, weight q * (2+A) := by rw [← sum_mul,sum_weight hn]
      _ ≤ ∑ q ∈ Ico Q N, weight q * (∑ i ∈ range 2399, w i * gap F q i) := by
        apply sum_le_sum
        intro q hq
        have q0 := qp.trans_le (mem_Ico.mp hq).1
        exact mul_le_mul_of_nonneg_left (tangent J F pos mono (fun _ => rfl) q q0
          (H q (mem_Ico.mp hq).1).2) (weight_pos q0)
      _ ≤ _ := by
        unfold A
        simp_rw [mul_sum]
        rw [sum_comm,sum_mul]
        apply sum_le_sum
        intro i hi
        simp_rw [mul_left_comm (weight _) (w i),← mul_sum,mul_assoc]
        exact mul_le_mul_of_nonneg_left (average F mono h0 i (mem_range.mp hi) Q N hQ) (wpos i).le
  clear_value A
  let α := (2+A)/(1+A)
  have ha : 1 < α := by unfold α; rw [lt_div_iff₀ (by positivity)]; linarith only
  let C := log (J 0) + α * (log 6800 + log Q)
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => exp C * (1/(n:ℝ)^α) +
    if n < 3400*Q then J n else 0) nn ?_ ?_
  · intro n
    by_cases small : n < 3400*Q
    · rw [ite_eq_left small]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right small,add_zero]
    let N := n/3400
    have hn : Q ≤ N := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have np : 0 < N := qp.trans_le hn
    have lp : 0 < n := by omega
    have b : F (3400*N) ≤ F n := mono (by omega)
    have c : 0 ≤ F n := h0 ▸ mono (Nat.zero_le n)
    have d : α * (log N - log Q) ≤ F n := by
      unfold α
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [main N hn,c,mul_le_mul_of_nonneg_left b a]
    have u : log n ≤ log 6800 + log N := by
      rw [← log_mul (by positivity) (by positivity)]
      apply log_le_log (by positivity)
      exact_mod_cast (show n ≤ 6800*N by omega)
    rw [one_div,← div_eq_mul_inv,Real.rpow_def_of_pos (by positivity),← exp_sub,← log_le_iff_le_exp
      (pos n)]
    unfold C
    unfold F at d
    linarith only [d,mul_le_mul_of_nonneg_left u (zero_le_one.trans ha.le)]
  · refine ((summable_one_div_nat_rpow.mpr ha).mul_left (exp C)).add ?_
    apply summable_of_ne_finset_zero (s := range (3400*Q))
    intro n h'
    simp [show ¬n < 3400*Q by simpa using h']

end
end FirstHit.Decay
