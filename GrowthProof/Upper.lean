import GrowthProof.Weighted

namespace FirstHit.Finite
open Finset Real Filter Words Mass Projection Direct
open scoped Classical Topology
noncomputable section

private theorem upper_mass (S : Finset ℕ) :
    ∑ x ∈ S, exp (-(log rate * (1+((x+1:ℕ):ℝ)))) ≤ (3:ℝ)^1 := by
  let t := log rate
  have ht := log_pos rate_gt
  have r : 0 < rate := by linarith [rate_gt]
  have h : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have e : rate^2 - rate = 1/3 := by
    unfold rate
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  have z : exp (-2*t) * (1 - exp (-t))⁻¹ = 3 := by
    rw [show -2*t = -(t+t) by ring,← div_eq_mul_inv]
    apply (div_eq_iff h.ne').mpr
    unfold t
    rw [exp_neg,exp_add,exp_neg,exp_log r]
    field_simp
    linarith only [e]
  rw [pow_one,← z]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_mass ht S) (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [← exp_add]
  apply exp_le_exp.mpr
  unfold t
  push_cast
  exact le_of_eq (by ring)

abbrev ordinary : Book where
  L := ℕ
  d := 1
  hd := by decide
  spell x := [x+1]
  inj := by intro x y h; simpa using h
  len _ := rfl
  adm _ := ⟨Nat.succ_pos _,trivial⟩
  cost x := log rate * (1+((x+1:ℕ):ℝ))
  b := log rate
  hb := log_pos rate_gt
  lower x := by simp
  total := upper_mass

private def encode (w : List ℕ) : List ordinary.L := (w.map (· - 1)).reverse

private theorem encode_eq (w : List ℕ) (hw : admissible w) :
    ordinary.expand (encode w) = w ∧
    ordinary.price (encode w) = ((w.length:ℝ)+w.sum)*log rate := by
  induction w with
  | nil => simp [encode,Book.expand,Book.price]
  | cons x w ih =>
    rw [admissible] at hw
    obtain ⟨hx,h⟩ := hw
    obtain ⟨a,b⟩ := ih h
    have e : encode (x::w) = encode w ++ [x-1] := by simp [encode]
    rw [e,Book.expand_add,Book.price_add,a,b]
    have eq : ordinary.expand [x-1] = [x] := by
      change [x-1+1] = [x]
      rw [Nat.sub_add_cancel hx]
    have t : ordinary.price [x-1] = log rate * (1+(x:ℝ)) := by
      change log rate * (1+((x-1+1:ℕ):ℝ)) + 0 = _
      rw [Nat.sub_add_cancel hx,add_zero]
    rw [eq,t,List.length_cons,List.sum_cons]
    push_cast
    exact ⟨rfl,by ring⟩

theorem ordinary_weight (l k y : ℕ) : ballWeight l k y ≤ exp (ordinary.best 0 k) := by
  let S := words l k y
  have inj : Set.InjOn encode (S : Set _) := by
    intro u hu v hv h
    have a := (encode_eq u ((words_mem _ _ _ u).mp hu).1).1
    have b := (encode_eq v ((words_mem _ _ _ v).mp hv).1).1
    exact a.symm.trans ((congrArg ordinary.expand h).trans b)
  have t := ordinary.weighted (S.image encode) k y (by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb,_,hc⟩ := (words_mem l k y v).mp hv
    rw [(encode_eq v ha).1]
    exact ⟨by simp [encode,hc],hb⟩)
  rw [sum_image inj] at t
  rw [ballWeight_eq]
  refine Eq.trans_le (sum_congr rfl ?_) t
  intro w hw
  obtain ⟨ha,_,_,hl⟩ := (words_mem _ _ _ w).mp hw
  rw [(encode_eq w ha).2,hl,neg_mul]

theorem middle_upper : Tendsto (fun n => excess n (worst n)) atTop (𝓝 0) := by
  apply worstLimit
  intro δ n k s p h
  have ep := h.positive
  obtain ⟨i,hi⟩ := (h.letters.eventually (Book.linear_bound ordinary.zero ep)).exists
  obtain ⟨u,v,t⟩ := h.bad i
  have z := (card_of_ballWeight (n i-k i) (k i) 1).trans
    (mul_le_mul_of_nonneg_left (ordinary_weight _ _ _) (exp_pos _).le)
  have a : k i ≤ n i := by omega
  rw [words_card _ _ _ (by decide),Nat.sub_add_cancel a,Nat.cast_sub a,sub_add_cancel,
    ← exp_add] at z
  have b := hi (k i) le_rfl
  linarith only [exp_lt_exp.mp (t.trans_le z),b,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) ep.le]

end
end FirstHit.Finite
