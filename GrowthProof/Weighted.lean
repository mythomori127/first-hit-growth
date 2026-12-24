import GrowthProof.Select

namespace FirstHit.Finite.Book
open Finset Real Projection Words Window Filter Topology
open scoped Classical
noncomputable section

variable (A : Book)

private theorem impossible {c : ℝ} (hc : 0 < c) (base : ∀ n : ℕ, c*n ≤ A.best 0 n)
    (lim : Tendsto (fun n : ℕ => A.best 0 n / n) atTop (𝓝 c)) : False := by
  have b := A.hb
  have f := A.factor_pos
  have d := A.hd
  have L : 0 < log 3 := log_pos (by norm_num)
  let t := A.b^2/(96*A.factor)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨D,hD⟩ := exists_nat_gt (max 0 (fee t / t))
  have dD := (max_lt_iff.mp hD).1
  have Dpos : 0 < D := by exact_mod_cast dD
  have big := (div_lt_iff₀ ht).mp (max_lt_iff.mp hD).2
  let θ := A.b/(16*D*A.d)
  have hθ : 0 < θ := by unfold θ; positivity
  let ε := A.b*c/(32*A.d*log 3*(D+2))
  have he : 0 < ε := by unfold ε; positivity
  have eb : 2*log 3*A.d*ε*(D+2) ≤ A.b*c/8 := by
    have eq : 2*log 3*A.d*ε*(D+2) = A.b*c/16 := by
      unfold ε
      field_simp; ring
    linarith only [eq,mul_pos b hc]
  obtain ⟨k,hk,bk,kbig⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((linear_bound lim he).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*A.d*log 3/c))))).exists
  let δ := c*k/4
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : A.d * log 3 ≤ δ := by
    unfold δ
    linarith only [(div_le_iff₀ hc).mp kbig]
  have hb : 4*δ ≤ A.best 0 k := by unfold δ; linarith only [base k]
  obtain ⟨K,hK,win⟩ := window_estimate (k*A.d) (by positivity) δ θ hd hθ
  let η := min ε (min c (A.b/(16*(K+1))))
  have hη : 0 < η := by unfold η; positivity
  have ηε : η ≤ ε := min_le_left _ _
  have ηc : η ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
  have ηK : K*η ≤ A.b/8 := by
    have e : η ≤ A.b/(16*(K+1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp e,hη,b]
  obtain ⟨n,hn,hn',hn'',trial⟩ := ((eventually_ge_atTop k).and
    ((eventually_gt_atTop (0:ℕ)).and
      ((tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (4*(1-exp (-t))⁻¹/A.b))).and
        (A.near_optimal hc base lim (D+4) (by omega) η hη)))).exists
  obtain ⟨Ω,F,p,w,hp,sp,hw,near,dep⟩ := trial
  let := F
  let r := D*n
  let l := r*A.d
  let N := (D+4)*n
  have Ndef : N = r+4*n := Nat.add_mul D 4 n
  have nv : n ≤ (D+4)*n := by rw [Nat.add_mul]; omega
  have sz : fee t * ↑(n*A.d) ≤ t*l := by
    unfold l r
    push_cast
    linarith only [mul_le_mul_of_nonneg_right big.le
      (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg A.d))]
  have low := A.read_offset hw nv p hp sp t ht sz
  have high := win p hp sp (label (A.side w n)) (label (A.pre w n))
    (A.X w n) (A.Y w n) (fun x y e => A.y_eq hw nv x y (congrArg Subtype.val e)) l
  have hsize : l + k*A.d ≤ ((D+4)*n-n)*A.d := by
    unfold l
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    change r+k ≤ N-n
    omega
  obtain ⟨e₁,e₂⟩ := A.ends hw nv hsize p hp sp
  let u := A.pre w n
  have start : 0 ≤ A.score p u := by
    have a := (abs_le.mp (near n le_rfl (by rw [Nat.add_mul]; omega))).1
    change -_ ≤ A.score p u - _ at a
    linarith only [a,mul_le_mul_of_nonneg_right ηc (Nat.cast_nonneg n)]
  have q := (A.word_bound p hp sp u (A.pre_len hw nv)).1
  have q' := (A.entropy_bound (A.pre_len hw nv) p hp sp
    (show (0:ℝ) ≤ 1/2 by norm_num) (by simpa only [value,zero_mul,add_zero] using start)).2
  have hm : 0 ≤ meanCost p (A.printed w n) :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (Nat.cast_nonneg _)
  change A.b * (n + meanCost p (A.printed w n)) ≤ A.bill p u at q
  have y : 4*t * meanCost p (A.printed w n) ≤ A.b*n/4 := by
    have z : 4*t * (6*A.factor) = A.b/4*A.b := by unfold t; field_simp; ring
    have v := mul_le_mul_of_nonneg_left (q.trans q') (show 0 ≤ 4*t by positivity)
    rw [← mul_assoc (4*t) (6*A.factor),z] at v
    apply le_of_mul_le_mul_left _ b
    linarith only [v,mul_nonneg (mul_nonneg (show 0 ≤ 4*t by positivity) b.le)
      (Nat.cast_nonneg n)]
  have overlapBound := A.overlap (n := n) (r := r) hw
    (by change n+1+r+k+n ≤ N; omega) p hp sp c δ ε η hd' hb (bk k le_rfl) near
  let S := ∑ i ∈ range l, A.mass p w n k δ i
  have sparse : log 3 * S ≤ A.b*n/8 := by
    change 2*δ*S ≤ _ at overlapBound
    unfold δ r at overlapBound
    rw [Nat.cast_mul] at overlapBound
    have h : c*S ≤ 2*A.d*ε*(D+2)*n := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by positivity)
      linarith only [overlapBound,mul_le_mul_of_nonneg_right ηε
        (show 0 ≤ (A.d:ℝ)*k*n by positivity)]
    apply le_of_mul_le_mul_left _ hc
    linarith only [mul_le_mul_of_nonneg_left h L.le,
      mul_le_mul_of_nonneg_right eb (Nat.cast_nonneg n)]
  have small : θ*l = A.b*n/16 := by
    unfold θ l r
    push_cast
    field_simp
  have edge := mul_le_mul_of_nonneg_left ((add_le_add e₁ e₂).trans dep) hK
  have endb := edge.trans (show K*(η*n) ≤ A.b*n/8 by
    linarith only [mul_le_mul_of_nonneg_right ηK (Nat.cast_nonneg n)])
  have init : A.b*n ≤ cond p u (A.residue u) := by
    rw [score] at start
    linarith only [start,q,mul_nonneg b.le hm]
  change cond p u (A.residue u) ≤ _ at low
  change _ ≤ θ*l + log 3*S + _ at high
  linarith only [init,low,high,endb,sparse,small,y,(div_le_iff₀ b).mp hn'',
    mul_pos b (show (0:ℝ) < n by positivity)]

theorem zero :
    Tendsto (fun n : ℕ => A.best 0 n / n) atTop (𝓝 0) := by
  obtain ⟨c,hc,low,t⟩ := A.limits le_rfl zero_le_one
  rcases hc.eq_or_lt with e|h
  · rwa [← e] at t
  · exact (A.impossible h low t).elim

/-- The actual weighted sum in a single starting residue. -/
theorem weighted (S : Finset (List A.L)) (n y : ℕ)
    (hw : ∀ w ∈ S, w.length = n ∧ legal y (A.expand w)) :
    ∑ w ∈ S, exp (-A.price w) ≤ exp (A.best 0 n) := by
  by_cases h : S.Nonempty
  · let W := fun x : ↥S => x.val
    let Z := ∑ w ∈ S, exp (-A.price w)
    have hZ : 0 < Z := sum_pos (fun _ _ => exp_pos _) h
    let p := fun x => exp (-A.price (W x)) / Z
    have hp (x) : 0 ≤ p x := (div_pos (exp_pos _) hZ).le
    have sp : ∑ x, p x = 1 := by
      unfold p W
      rw [← sum_div,Finset.sum_coe_sort S (fun w => exp (-A.price w))]
      exact div_self hZ.ne'
    have e (x) : A.residue W x = y % 3^(n*A.d) := by
      obtain ⟨len,hx⟩ := hw x.val x.property
      obtain ⟨z,hz⟩ := (legal_iff _ _).mp hx
      exact (A.ball_of_walk _ _ _ hz).trans (by rw [len])
    have eq : ent p (A.residue W) = 0 := by
      unfold ent law
      simp only [e,ite_true,sp,log_one,mul_zero,neg_zero,sum_const_zero]
    have ht : ent p W = A.bill p W + log Z := by
      have l (x) : law p W (W x) = p x := by simp [law,W]
      have k (x) : log (p x) = -A.price (W x) - log Z := by
        rw [show p x = exp (-A.price (W x)) / Z from rfl, log_div (exp_pos _).ne' hZ.ne',log_exp]
      unfold ent bill
      simp_rw [l,k]
      conv_rhs => rhs; rw [← one_mul (log Z),← sp,sum_mul]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have bound := A.score_le p hp sp W (n := n) (fun x => (hw _ x.property).1)
    rw [score,A.residue_chain,eq,ht] at bound
    exact (log_le_iff_le_exp hZ).mp (by linarith only [bound])
  · simp only [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact (exp_pos _).le

end
end FirstHit.Finite.Book
