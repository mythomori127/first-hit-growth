import GrowthProof.Lift

namespace FirstHit.Ternary.Source
open Finset Real Projection Window Words Mass ReturnWords FirstHit.Finite
open scoped Classical
noncomputable section

private def bump (j : ℕ) (w : List ℕ) :=
  (match w.reverse with
   | [] => []
   | e :: v => (e+j) :: v).reverse

private theorem bump_spec {j : ℕ} {w : List ℕ} (hw : 0 < w.length) :
    (bump j w).length = w.length ∧ (bump j w).sum = w.sum + j ∧
    (admissible w → admissible (bump j w)) ∧
    ∀ y z, walk (2^j*y) w z → walk y (bump j w) z := by
  rcases List.eq_nil_or_concat' w with rfl | ⟨v,e,rfl⟩
  · simp at hw
  have t : bump j (v++[e]) = v++[e+j] := by simp [bump]
  rw [t]
  refine ⟨by simp,by simp [add_assoc],?_,?_⟩
  · clear hw t
    induction v with
    | nil => exact fun h => ⟨Nat.add_pos_left h.1 _,trivial⟩
    | cons a v ih => exact fun h => ⟨h.1,ih h.2⟩
  · intro y z h
    rw [walkAppend] at h ⊢
    obtain ⟨u,⟨b,hb,hb'⟩,hh⟩ := h
    change 2^j*y=b at hb
    subst b
    exact ⟨u,⟨y,rfl,by rw [pow_add,mul_assoc]; exact hb'⟩,hh⟩

private theorem bump_inj (j : ℕ) : Function.Injective (bump j) := by
  intro w v e
  apply List.reverse_injective
  unfold bump at e
  have t := List.reverse_injective e
  cases hw : w.reverse <;> cases hv : v.reverse <;> simp [hw,hv] at t ⊢
  tauto

variable (P : Source)

def probe (m j b : ℕ) : ZMod (3^(m+2)) :=
  lo (m+2) ((2:ℤ)^j * (1+3*b))

theorem probe_inj (m j : ℕ) :
    Function.Injective (fun b : Fin (3^(m+1)) => probe m j b.val) := by
  intro u v e
  have t : 2^j*(1+3*u.val) ≡ 2^j*(1+3*v.val) [MOD 3^(m+2)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (lo_iff _ _ _).mp e
  have q := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow (m+2) j (by decide : Nat.Coprime 3 2)) t
  rw [show 3^(m+2) = 3 * 3^(m+1) from pow_succ' _ _] at q
  exact Fin.ext ((Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    (Nat.ModEq.add_left_cancel' 1 q)).eq_of_lt_of_lt u.isLt v.isLt)

private theorem admissible_probe (m j b : ℕ) (hm : 0 < m) (x : P.Ω m) (y : P.Ω 2)
    (hx : P.obs (m+2) (P.join m 2 (x,y)) = probe m j b) :
    BallTransfer.event m b (bump j (P.word x)) := by
  let w := P.word (P.join m 2 (x,y))
  have e : digitCode w ≡ 2^j*(1+3*b) [MOD 3^(m+2)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (lo_iff _ _ _).mp hx
  obtain ⟨z,hz⟩ := Book.digit_walk w
  have le : legal (2^j*(1+3*b)) w := by
    have t := (legal_iff _ _).mpr ⟨z,hz⟩
    have l : w.length = m+2 := P.len _
    unfold legal at t ⊢
    rw [l] at t ⊢
    exact (e.symm.mul_left _).trans t
  obtain ⟨u,hu⟩ := (legal_iff _ _).mp le
  unfold w at hu
  rw [P.word_join,walkAppend] at hu
  obtain ⟨v,hv,ht⟩ := hu
  obtain ⟨l,_,a,q⟩ := bump_spec (j := j) (w := P.word x) (by rwa [P.len])
  have nd := unit_start ht (by rw [P.len]; decide)
  exact ⟨a (P.adm x),l.trans (P.len _),v,q _ _ hv,by omega⟩

theorem probe_mass (m j b : ℕ) (hm : 0 < m) :
    ∃ l, P.lawAt (m+2) (probe m j b) ≤
      exp (m*P.d + j*log rate) * coreMass m l b := by
  let T := fun x : P.Ω m => bump j (P.word x)
  let c := exp (m*P.d + j*log rate)
  have eq (x : P.Ω m) : P.prob m x = c * geom optimum m (T x).sum := by
    have hs : m ≤ (T x).sum := by
      obtain ⟨l,_,a,_⟩ := bump_spec (j := j) (w := P.word x) (by rwa [P.len])
      exact (l.trans (P.len _)).symm.le.trans (length_le_sum _ (a (P.adm _)))
    have s : (T x).sum = P.S x + j :=
      (bump_spec (j := j) (w := P.word x) (by rwa [P.len])).2.1
    apply mul_left_cancel₀ (show (3:ℝ)^m ≠ 0 by positivity)
    rw [mul_left_comm ((3:ℝ)^m) c,optimalWeight hs,s,
      ← exp_log (show (0:ℝ) < 3^m*P.prob m x from mul_pos (by positivity) (P.pos _ _)),
      log_mul (by positivity) (P.pos _ _).ne',P.log_prob,log_pow,Nat.cast_add]
    unfold c
    rw [← exp_add]
    congr 1
    ring
  let S := univ.image T
  refine ⟨S.sup List.sum,le_trans ?_
    (mul_le_mul_of_nonneg_left (BallTransfer.finiteBound m b S) (exp_pos _).le)⟩
  have inj : Function.Injective T := (bump_inj j).comp (P.word_injective m)
  unfold S
  rw [sum_image inj.injOn,mul_sum]
  let I := fun z : P.Ω (m+2) =>
    if P.obs (m+2) z = probe m j b then (1:ℝ) else 0
  rw [show P.lawAt (m+2) (probe m j b) = ∑ z, P.prob (m+2) z * I z by
      unfold lawAt law I
      apply sum_congr rfl
      intro x _
      by_cases h : P.obs (m+2) x = probe m j b <;> simp [h],
    P.prob_split]
  apply sum_le_sum
  intro x _
  have v (y : P.Ω 2) : P.prob m x * I (P.join m 2 (x,y)) ≤ c * BallTransfer.term m b (T x) := by
    unfold I BallTransfer.term
    split
    next h =>
      have hit : BallTransfer.event m b (T x) := P.admissible_probe m j b hm x y h
      rw [ite_eq_left hit,mul_one,eq]
    next =>
      rw [mul_zero]
      split
      · rw [← eq]; exact P.nn m x
      · rw [mul_zero]
  calc
    _ ≤ ∑ y, P.prob 2 y * (c * BallTransfer.term m b (T x)) := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (v y) (P.nn _ _)
    _ = _ := by rw [← sum_mul,P.mass,one_mul]

end
end FirstHit.Ternary.Source
