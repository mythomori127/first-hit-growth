import GrowthProof.Sample

namespace FirstHit.Ternary
open Real Finset Filter Mass
open scoped Classical Topology
noncomputable section

/-- Only a finite restriction of the optimal geometric law is needed.
Its log normalizing factor can be made smaller than any prescribed error. -/
theorem truncate_source (ε : ℝ) (he : 0 < ε) (m : ℕ) :
    ∃ P : Source, m ≤ P.M ∧ P.d ≤ ε := by
  have hs : 4.789 < optimum ∧ optimum < 4.8 := by
    unfold optimum
    constructor <;> nlinarith [Real.sqrt_nonneg 21,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  have ht : 0 < optimum := by linarith [optimum_gt]
  let q := (optimum - 1)/optimum
  have hq : 0 < q := div_pos (by linarith [optimum_gt]) ht
  have hq' : q < 1 := (div_lt_iff₀ ht).mpr (by linarith)
  let w : ℕ → ℝ := fun j => q^j/optimum
  have hw : ∀ j, 0 < w j := fun _ => by unfold w; positivity
  have inv : 1-q = 1/optimum := by unfold q; field_simp; ring
  have a : HasSum w 1 := by
    have e : (1-q)⁻¹/optimum = 1 := by rw [inv,one_div,inv_inv,div_self ht.ne']
    simpa only [e] using (hasSum_geometric_of_lt_one hq.le hq').div_const optimum
  have b : HasSum (fun j : ℕ => w j * ((j+1:ℕ):ℝ)) optimum := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
      (by rwa [Real.norm_eq_abs,abs_of_pos hq])
    have t := ((h.add (hasSum_geometric_of_lt_one hq.le hq')).div_const optimum)
    have e : (q/(1-q)^2+(1-q)⁻¹)/optimum = optimum := by
      rw [inv]
      unfold q
      field_simp
      ring
    rw [e] at t
    convert t using 1
    ext j
    unfold w
    push_cast
    ring
  let Z := fun M => ∑ j ∈ range M, w j
  let H := fun M => (∑ j ∈ range M, w j * ((j+1:ℕ):ℝ))/Z M
  have l : Tendsto Z atTop (𝓝 1) := a.tendsto_sum_nat
  have r : Tendsto H atTop (𝓝 optimum) := by
    simpa only [div_one] using! b.tendsto_sum_nat.div l one_ne_zero
  have d : Tendsto (fun M => -log (Z M)) atTop (𝓝 0) := by
    simpa using (l.log one_ne_zero).neg
  obtain ⟨M,hm,hz,h₁,h₂,hd,hε⟩ := ((eventually_ge_atTop m).and
    ((l.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
    ((r.eventually (lt_mem_nhds hs.1)).and
    ((r.eventually (gt_mem_nhds hs.2)).and
    ((d.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0001))).and
      (d.eventually (gt_mem_nhds he))))))).exists
  let p : Fin M → ℝ := fun j => w j.val / Z M
  have sp : ∑ j, p j = 1 := by
    unfold p
    rw [← sum_div,Fin.sum_univ_eq_sum_range]
    exact div_self hz.ne'
  have mean : ∑ j, p j * ((j.val+1:ℕ):ℝ) = H M := by
    unfold p H
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div,← Fin.sum_univ_eq_sum_range]
  have info (j : Fin M) :
      log (p j) = -log (Z M) - log 3 - (1+((j.val+1:ℕ):ℝ))*log rate := by
    have e : w j.val = geom optimum 1 (j.val+1) := by
      simp [geom,w,q,div_eq_mul_inv,mul_comm]
    have u : 3 * w j.val = exp (-(1+((j.val+1:ℕ):ℝ))*log rate) := by
      rw [e]
      simpa using optimalWeight (show 1 ≤ j.val+1 by omega)
    have t := congrArg log u
    rw [log_mul (by norm_num) (hw _).ne',log_exp] at t
    unfold p
    rw [log_div (hw _).ne' hz.ne']
    linarith only [t]
  exact ⟨⟨M,p,fun j => div_pos (hw _) hz,sp,-log (Z M),info,
    h₁.le.trans_eq mean.symm,mean.trans_lt h₂,hd.le⟩,hm,hε.le⟩

end
end FirstHit.Ternary
