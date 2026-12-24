import GrowthProof.Factors

namespace FirstHit.Ternary.Source
open Real Finset Projection Window Filter
open scoped Classical
noncomputable section
variable (P : Source)

/-- Sum the one-digit defects. Each defect can occur as a parent at most a
times, with coefficient 1/20000. -/
theorem bounded (hM : period 9999 ≤ P.M) : BddAbove (Set.range P.deficit) := by
  let a : ℕ := 9999
  let lam : ℝ := 1/20000
  have cost : lam*(a:ℝ) ≤ 1/2 := by norm_num [lam,a]
  have summ : Summable (P.J a) := P.J_sum hM
  clear_value a
  let C := 16*(3:ℝ)^a/lam
  have hl : 0 < lam := by norm_num [lam]
  have hc : 0 ≤ C := by unfold C; positivity
  have m := P.deficit_mono
  have nn (i : ℕ) : 0 ≤ P.deficit i := P.deficit_zero ▸ m (Nat.zero_le i)
  have step (i : ℕ) :
      P.deficit (i+a+1)-P.deficit (i+a) ≤
        C * P.J a i + lam*(P.deficit (i+a)-P.deficit i) := by
    have z := (window_defect _ (P.pos (i+a+1)) (P.mass _) (fun _ => ()) P.Y i a
      lam hl (by norm_num [lam])).2
    rw [P.D_eq (le_refl _),P.D_eq (Nat.le_succ _),P.D_eq (show i ≤ i+a+1 by omega)] at z
    exact z
  refine ⟨2*(P.deficit a+C*(∑' i,P.J a i)),?_⟩
  rintro _ ⟨n,rfl⟩
  have prev := Mix.windowBound P.deficit m (nn 0) n a
  have u := sum_le_sum (s := range n) (fun i _ => step i)
  have t : (∑ i ∈ range n, (P.deficit (i+a+1)-P.deficit (i+a))) =
      P.deficit (n+a) - P.deficit a := by
    simpa only [Nat.add_right_comm _ a 1,Nat.zero_add] using
      sum_range_sub (fun i => P.deficit (i+a)) n
  rw [t,sum_add_distrib,← mul_sum,← mul_sum] at u
  have s := summ.sum_le_tsum (range n) (fun i _ => P.J_pos _ i)
  have t' : (∑ i ∈ range n, P.J a i) ≤ ∑' i, P.J a i := s
  have v := mul_le_mul_of_nonneg_left prev hl.le
  rw [← mul_assoc lam] at v
  have z := u.trans (add_le_add (mul_le_mul_of_nonneg_left t' hc)
    (v.trans (mul_le_mul_of_nonneg_right cost (nn (n+a)))))
  refine (m (Nat.le_add_right n a)).trans ?_
  linarith only [z]

/-- Choose a fixed number of low digits, before choosing the horizon. -/
theorem small_increment (hM : period 9999 ≤ P.M) (η : ℝ) (hη : 0 < η) :
    ∃ l : ℕ, ∀ n, P.deficit n - P.deficit (l+1) ≤ η := by
  let b := sSup (Set.range P.deficit)
  obtain ⟨z,⟨l,rfl⟩,h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty P.deficit)
    (show b - η < sSup (Set.range P.deficit) from sub_lt_self _ hη)
  refine ⟨l,?_⟩
  intro n
  have hn : P.deficit n ≤ b := le_csSup (P.bounded hM) (Set.mem_range_self _)
  linarith only [h,hn,P.deficit_mono (Nat.le_succ l)]

end
end FirstHit.Ternary.Source
