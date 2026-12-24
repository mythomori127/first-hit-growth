import GrowthProof.Weighted

namespace FirstHit.Finite
open Finset Real Filter Words Potential Direct
open scoped Classical Topology
noncomputable section

/-- A small exponential tilt has total weight at most the original total.
The finite alphabet also gives a common strictly positive cost per exponent. -/
theorem tilt {I : Type} [Fintype I] (p r : I → ℝ) (s : I → ℕ)
    (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1)
    (mass : 0 < ∑ i, p i) (pay : 0 < ∑ i, p i * r i) :
    ∃ t δ b : ℝ, 0 < t ∧ 0 < δ ∧ 0 < b ∧
      (∀ i, b * (1+(s i : ℝ)) ≤ -log (p i) + t*(r i-δ)) ∧
      (∑ i, exp (-(-log (p i) + t*(r i-δ)))) ≤ ∑ i, p i := by
  let δ := (∑ i, p i * r i) / (2 * ∑ i, p i)
  have hd : 0 < δ := div_pos pay (by positivity)
  have eq : 2 * δ * (∑ i, p i) = ∑ i, p i*r i := by
    unfold δ
    field_simp
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < -log (p i) + t*(r i-δ) ∧
      0 < 1+t*(2*δ-r i) ∧ t*(δ-r i)*(2*δ-r i) < δ := by
    apply eventually_all.mpr
    intro i
    have a : Continuous (fun t : ℝ => -log (p i) + t*(r i-δ)) := by fun_prop
    have b : Continuous (fun t : ℝ => 1+t*(2*δ-r i)) := by fun_prop
    have c : Continuous (fun t : ℝ => t*(δ-r i)*(2*δ-r i)) := by fun_prop
    have x := log_neg (hp i) (hu i)
    exact ((a.continuousWithinAt.tendsto).eventually
      (lt_mem_nhds (by simpa using neg_pos.mpr x))).and
        (((b.continuousWithinAt.tendsto).eventually (lt_mem_nhds (by simp))).and
          ((c.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simpa using hd))))
  obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and h).exists
  change 0 < t at ht
  have small : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ i, b*(1+(s i : ℝ)) < -log (p i) + t*(r i-δ) := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun b : ℝ => b*(1+(s i : ℝ))) := by fun_prop
    exact c.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using (ht' i).1))
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨t,δ,b,ht,hd,hb,fun i => (hb' i).le,?_⟩
  calc
    _ ≤ ∑ i, p i * (1 + t*(2*δ-r i)) := by
      apply sum_le_sum
      intro i _
      obtain ⟨_,pos,l⟩ := ht' i
      rw [neg_add,neg_neg,exp_add,exp_log (hp i)]
      apply mul_le_mul_of_nonneg_left _ (hp i).le
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have e := mul_le_mul_of_nonneg_right (add_one_le_exp (t*(r i-δ))) pos.le
      linarith only [e, mul_le_mul_of_nonneg_left l.le ht.le]
    _ = _ := by
      simp only [mul_add,mul_one,sum_add_distrib]
      suffices ∑ i, p i * (t*(2*δ-r i)) = 0 by rw [this,add_zero]
      calc
        _ = t * (2*δ*(∑ i,p i) - ∑ i,p i*r i) := by
          rw [mul_sum,← sum_sub_distrib,mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [eq,sub_self,mul_zero]

/-- The exponential moment of a finite-horizon reward is bounded by a
single-root partition sum of tilted letters. -/
private theorem moment (A : Book) (K : Kernel) (a t δ : ℝ)
    (pick : ∀ x : State, ↥(K.S x) → A.L)
    (spell : ∀ x i, A.spell (pick x i) = i.val)
    (cost : ∀ x i, exp (-A.cost (pick x i)) =
      K.p x i.val * exp (t*(δ-K.pay a x)))
    (n : ℕ) (x : State) :
    ∃ S : Finset (List A.L), (∀ w ∈ S, w.length = n ∧ legal x.val (A.expand w)) ∧
    exp (t*(δ*n - prefixSum K.S K.p K.z (K.pay a) n x)) ≤ ∑ w ∈ S, exp (-A.price w) := by
  let R := prefixSum K.S K.p K.z (K.pay a)
  induction n generalizing x with
  | zero =>
    refine ⟨{[]},?_,?_⟩
    · intro w hw
      obtain rfl := mem_singleton.mp hw
      exact ⟨rfl,(legal_iff _ _).mpr ⟨x.val,rfl⟩⟩
    · simp [prefixSum,Book.price]
  | succ n ih =>
    choose T law' bd using ih
    let U := fun i : ↥(K.S x) => (T (K.z x i.val)).image (List.cons (pick x i))
    have dis : ((univ : Finset ↥(K.S x)) : Set _).PairwiseDisjoint U := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro w hw hv
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      obtain ⟨z,_,e⟩ := mem_image.mp hv
      apply hij
      exact Subtype.ext (((spell x i).symm.trans
        (congrArg A.spell (List.cons.inj e).1.symm)).trans (spell x j))
    refine ⟨univ.biUnion U,?_,?_⟩
    · intro w hw
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨hl,hv'⟩ := law' _ v hv
      obtain ⟨z,hz⟩ := (legal_iff _ _).mp hv'
      refine ⟨by simp [hl], (legal_iff _ _).mpr ⟨z,?_⟩⟩
      rw [Book.expand,spell,walkAppend]
      exact ⟨_,(K.legal x i.val i.property).2.2.1,hz⟩
    · have step : R (n+1) x = K.pay a x + P K.S K.p K.z (R n) x := by
        have e := shiftPrefix K.S K.p K.z (K.pay a) n x
        have q : R (n+1) x = R n x + (K.stepOp^[n] (K.pay a)) x := sum_range_succ _ _
        change K.pay a x + P K.S K.p K.z (R n) x - R n x =
          (K.stepOp^[n] (K.pay a)) x at e
        linarith only [e,q]
      let u := t*(δ*((n+1:ℕ):ℝ) - R (n+1) x)
      let z := fun w => t*(δ-K.pay a x) + t*(δ*n - R n (K.z x w))
      have avg : (∑ w ∈ K.S x, K.p x w * z w) = u := by
        unfold u z
        rw [step,P]
        calc
          _ = (t*(δ-K.pay a x)+t*(δ*n)) * (∑ w ∈ K.S x,K.p x w) -
              t*(∑ w ∈ K.S x,K.p x w * R n (K.z x w)) := by
            rw [mul_sum,mul_sum,← sum_sub_distrib]
            exact sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [K.sp,Nat.cast_succ]; ring
      have conv : exp u ≤ ∑ w ∈ K.S x, K.p x w * exp (z w) := by
        calc
          _ = ∑ w ∈ K.S x, K.p x w * ((z w - u + 1) * exp u) := by
            simp only [← mul_assoc,← sum_mul]
            conv_rhs => lhs; arg 2; ext; rw [mul_add,mul_one,mul_sub]
            rw [sum_add_distrib,sum_sub_distrib,avg,← sum_mul,K.sp]
            ring
          _ ≤ _ := by
            apply sum_le_sum
            intro w hw
            apply mul_le_mul_of_nonneg_left _ (K.hp x w hw)
            exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq
              (by rw [← exp_add,sub_add_cancel])
      rw [sum_biUnion dis]
      refine conv.trans ?_
      rw [← Finset.sum_coe_sort]
      apply sum_le_sum
      intro i _
      unfold U
      rw [sum_image (by intro a _ b _ e; exact (List.cons.inj e).2)]
      have hc (w : List A.L) : exp (-A.price (pick x i :: w)) =
          exp (-A.cost (pick x i)) * exp (-A.price w) := by
        simp only [Book.price,List.map_cons,List.sum_cons,neg_add,exp_add]
      simp_rw [hc]
      rw [← mul_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (bd (K.z x i.val)) (exp_pos _).le)
      unfold z
      rw [cost,exp_add,← mul_assoc]

theorem blocks_of_tilt (A : Book) (K : Kernel) (a t δ : ℝ) (ht : 0 < t) (hd : 0 < δ)
    (pick : ∀ x : State, ↥(K.S x) → A.L)
    (spell : ∀ x i, A.spell (pick x i) = i.val)
    (cost : ∀ x i, exp (-A.cost (pick x i)) =
      K.p x i.val * exp (t*(δ-K.pay a x))) : Blocks a := by
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (A.zero.eventually (gt_mem_nhds (mul_pos ht hd)))).exists
  refine ⟨K.S,K.p,K.z,K.d,K.T,n,K.L,K.hd,hn,K.hl,K.hp,K.sp,K.legal,?_⟩
  intro x
  obtain ⟨S,hS,b⟩ := moment A K a t δ pick spell cost n x
  have e := exp_le_exp.mp (b.trans (A.weighted S _ _ hS))
  change 0 ≤ prefixSum K.S K.p K.z (K.pay a) n x
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [e,(div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp small]

end
end FirstHit.Finite
