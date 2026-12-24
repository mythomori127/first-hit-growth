import GrowthProof.Overlap

namespace FirstHit.Finite.Book
open Real Finset Projection Words Window Filter Topology
open scoped Classical
noncomputable section

variable (A : Book) {Ω : Type} [Fintype Ω]

theorem split_bounds {w : Ω → List A.L} {N : ℕ} (hw : ∀ x, (w x).length = N)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    {s : ℝ} (hs' : s ≤ 1) (m : ℕ) (hm : m ≤ N) :
    let u := A.pre w m
    let v := A.tail w m
    A.value s p w + loss p u (A.residue w) (A.residue u) +
      s * (ent p v - cond p v u) ≤ A.best s m + A.best s (N-m) := by
  intro u v
  have hu : ∀ x, (u x).length = m := A.pre_len hw hm
  have hv : ∀ x, (v x).length = N-m := by intro x; simp [v,tail,hw]
  have q := A.split_score p hp u v hu hv
  have r := A.joined p u v hu
  have e : A.join u v = w := A.cut w m
  rw [e] at q r
  refine le_trans ?_ (add_le_add (A.le_best hs' p hp sp u hu)
    (A.le_best hs' p hp sp v hv))
  unfold value
  rw [r]
  linarith only [q]

theorem linear_bound {f : ℕ → ℝ} {c ε : ℝ} (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 c))
    (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ j ≥ n, f j ≤ (c+ε)*j := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((h.eventually (gt_mem_nhds
    (show c < c+ε by linarith))).and (eventually_gt_atTop (0:ℕ)))
  filter_upwards [eventually_ge_atTop n] with m hm
  intro j hj
  obtain ⟨q,hj'⟩ := hn j (hm.trans hj)
  exact (div_le_iff₀ (show (0:ℝ) < j by positivity)).mp q.le

def factor := |fee (A.b/2) * A.d| + 1

theorem factor_pos : 0 < A.factor := by unfold factor; positivity

theorem entropy_bound {w : Ω → List A.L} {N : ℕ} (hw : ∀ x, (w x).length = N)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    {s : ℝ} (hs : s ≤ 1/2) (pos : 0 ≤ A.value s p w) :
    ent p w ≤ 4*A.factor*N ∧ A.bill p w ≤ 6*A.factor*N := by
  have h := (A.word_bound p hp sp w hw).2
  have he : 0 ≤ ent p w := (cond_nonneg p hp w w).trans (cond_le p hp sp w w)
  have t : fee (A.b/2) * A.d * N ≤ A.factor * N := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold factor
    linarith only [le_abs_self (fee (A.b/2)*A.d)]
  rw [value,score] at pos
  constructor <;> linarith only [h,t,pos,cond_le p hp sp w (A.residue w),
    mul_le_mul_of_nonneg_right hs he]

/-- A small bonus for the unconditional word entropy chooses a near optimizer
whose two adjacent pieces share little information. -/
theorem near_optimal {c : ℝ} (hc : 0 < c) (base : ∀ n : ℕ, c*n ≤ A.best 0 n)
    (lim : Tendsto (fun n : ℕ => A.best 0 n / n) atTop (𝓝 c))
    (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (X : Type) (f : Fintype X), letI := f
        ∃ (p : X → ℝ) (w : X → List A.L),
          (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, (w x).length = r*n) ∧
          (∀ m, n ≤ m → m+n ≤ r*n → |A.initial p w m - c*m| ≤ η*n) ∧
          (let u := A.pre w n
           let v := A.tail w n
           (ent p v - cond p v u) + loss p u (A.residue w) (A.residue u) ≤ η*n) := by
  have hF := A.factor_pos
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨s,hs,h⟩ := exists_between (show (0:ℝ) < min (1/2) (η/(16*A.factor*r)) by positivity)
  obtain ⟨hhalf,sm⟩ := lt_min_iff.mp h
  have s1 : s ≤ 1 := by linarith
  have sm' := (lt_div_iff₀ (by positivity)).mp sm
  obtain ⟨d,_,lb,ld⟩ := A.limits hs.le s1
  obtain ⟨ε,he,H⟩ := exists_between
    (show (0:ℝ) < min (c/2) (s*η/(4*r)) by positivity)
  obtain ⟨ec,e⟩ := lt_min_iff.mp H
  have e' := (lt_div_iff₀ (by positivity)).mp e
  have eη : 4*ε*r ≤ η := by linarith only [e',mul_le_mul_of_nonneg_right s1 hη.le]
  filter_upwards [linear_bound lim he,linear_bound ld he,eventually_gt_atTop (0:ℕ)]
    with n b₀ b₁ hn
  let N := r*n
  have nh : n+n ≤ N := by
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ hr
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have tl : A.best s N - ε*N < A.best s N := sub_lt_self _ (by positivity)
  obtain ⟨v,hv,gt⟩ := exists_lt_of_lt_csSup
    (show (A.values s N).Nonempty from ⟨0,Or.inl rfl⟩) tl
  have q := (base N).trans (A.monotone_best hs.le s1 N)
  have pos : 0 < v := by
    linarith only [q,gt,mul_lt_mul_of_pos_right (ec.trans (half_lt_self hc)) np]
  rcases hv with eq|⟨X,f,p,w,hp,sp,hw,rfl⟩
  · exact (pos.ne' eq).elim
  let := f
  refine ⟨X,f,p,w,hp,sp,hw,?_,?_⟩
  · intro m hm hmn
    have hn' : m ≤ N := by omega
    let u := A.pre w m
    let v := A.tail w m
    have hu : ∀ x, (u x).length = m := A.pre_len hw hn'
    have hv : ∀ x, (v x).length = N-m := by intro x; simp [v,tail,hw]
    have t := A.split_value 0 le_rfl p hp sp u v hu hv
    rw [show A.join u v = w from A.cut w m] at t
    simp only [value,zero_mul,add_zero] at t
    have u₀ := (A.score_le p hp sp u hu).trans (b₀ m hm)
    have v₀ := (A.score_le p hp sp v hv).trans (b₀ (N-m) (by omega))
    rw [Nat.cast_sub hn'] at v₀
    have z := (A.entropy_bound hw p hp sp hhalf.le pos.le).1
    have se : s * ent p w ≤ η*n/4 := by
      have a := mul_le_mul_of_nonneg_left z hs.le
      unfold N at a
      rw [Nat.cast_mul] at a
      linarith only [a,mul_le_mul_of_nonneg_right sm'.le (Nat.cast_nonneg n)]
    have en : ε*N ≤ η*n/4 := by
      unfold N
      rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right eη (Nat.cast_nonneg n)]
    have em : ε*m ≤ ε*N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn') he.le
    rw [value] at gt
    change |A.score p u - c*m| ≤ η*n
    rw [abs_le]
    constructor <;> linarith only [t,u₀,v₀,gt,se,en,em,q,mul_nonneg he.le (Nat.cast_nonneg m),
      mul_nonneg hη.le (Nat.cast_nonneg n)]
  · intro u v
    have t := A.split_bounds hw p hp sp s1 n (by omega)
    have z := add_le_add (b₁ n le_rfl) (b₁ (N-n) (by omega))
    rw [Nat.cast_sub (show n ≤ N by omega)] at z
    have low : 0 ≤ loss p u (A.residue w) (A.residue u) := by
      apply sub_nonneg.mpr
      apply refineAny p hp
      intro x y e
      change A.residue (A.pre w n) x = A.residue (A.pre w n) y
      rw [A.pre_res hw (show n ≤ N by omega),A.pre_res hw (show n ≤ N by omega),e]
    have ts := mul_le_mul_of_nonneg_right s1 low
    have en : 2*ε*N ≤ s*η*n := by
      unfold N
      rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right e'.le (Nat.cast_nonneg n),
        mul_nonneg (mul_nonneg he.le rp.le) (Nat.cast_nonneg n)]
    apply le_of_mul_le_mul_left _ hs
    change A.value s p w + loss p u (A.residue w) (A.residue u) +
      s * (ent p v - cond p v u) ≤ _ at t
    linarith only [t,z,ts,en,gt,lb N]

end
end FirstHit.Finite.Book
