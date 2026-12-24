import GrowthProof.Sample
import GrowthProof.Defect

namespace FirstHit.Ternary.Source
open Finset Real Projection Window Words FirstHit.Finite Mass
open scoped Classical
noncomputable section

private theorem sharp (w : List ℕ) (hw : admissible w) :
    offset w + 2^w.sum ≤ 2^(w.sum-w.length) * 3^w.length := by
  induction w with
  | nil => simp [offset]
  | cons e w ih =>
    obtain ⟨he,h⟩ := hw
    have l := length_le_sum w h
    have t := Nat.mul_le_mul_left (2^e) (ih h)
    let b := e-1+(w.sum-w.length)
    have a : 3^w.length ≤ 2^b * 3^w.length :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have q : e + (w.sum-w.length) = b+1 := by unfold b; omega
    rw [Nat.mul_add,← Nat.mul_assoc,← pow_add 2 e (w.sum-w.length),q,pow_succ] at t
    rw [offset,List.sum_cons,List.length_cons,show e+w.sum-(w.length+1)=b by unfold b; omega,
      pow_add,pow_succ]
    linarith only [a,t]

variable (P : Source)

private theorem decode {n l : ℕ} (hl : 17*n ≤ 5*l) (x y : P.Ω n)
    (e : P.S x = P.S y) (r : lo l (P.C x) = lo l (P.C y)) (h : 5*P.S x ≤ 24*n) :
    x = y := by
  have lim (z : P.Ω n) (hz : 5*P.S z ≤ 24*n) : offset (P.word z) < 3^l := by
    have u := sharp (P.word z) (P.adm z)
    rw [P.len] at u
    unfold S at hz
    have b := bitBudget ((P.word z).sum-n) (l-n) (by omega)
    have p : 0 < 2^(P.word z).sum := by positivity
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right p) u)
      ((Nat.mul_le_mul_right _ b).trans_eq (by rw [← pow_add,Nat.sub_add_cancel (by omega)]))
  have a : offset (P.word x) ≡ offset (P.word y) [MOD 3^l] := by
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (lo_iff _ _ _).mp r
  apply P.word_injective n
  exact offsetInjective _ _ (P.adm x) (P.adm y) (by rw [P.len,P.len]) e
    (a.eq_of_lt_of_lt (lim x h) (lim y (by rwa [← e])))

private theorem entropy_word (n : ℕ) : 2.453*n ≤ ent (P.prob n) id := by
  have hR : 0.234 < log rate := by
    rw [lt_log_iff_exp_lt (by linarith [rate_gt])]
    refine (Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.234) (by norm_num)
      (by decide : 0 < 7)).trans_lt ?_
    have h : (4.5825:ℝ) < √21 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21), Real.sqrt_nonneg 21]
    unfold rate
    norm_num [sum_range_succ,Nat.factorial]
    linarith
  have b : 2.453 ≤ log 3 - P.d + (1+P.μ)*log rate := by
    have l : 4.789 ≤ P.μ := P.large
    have t := mul_le_mul (show (5.789:ℝ) ≤ 1+P.μ by linarith only [l]) hR.le
      (by norm_num) (by linarith only [l])
    linarith only [t,P.hd,log_three_gt_d9]
  refine (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n)).trans_eq ?_
  have e (x : P.Ω n) : law (P.prob n) id (id x) = P.prob n x := by
    unfold law
    rw [sum_eq_single x]
    · simp
    · intro y _ h; simp [h]
    · simp
  let c := (n:ℝ)*(log 3 - P.d + log rate)
  have term (x : P.Ω n) : -(P.prob n x * log (law (P.prob n) id (id x))) =
      P.prob n x * c + (P.prob n x * (P.S x:ℝ)) * log rate := by
    rw [e,P.log_prob]
    unfold c
    ring
  unfold ent
  simp_rw [term]
  rw [sum_add_distrib,← sum_mul,P.mass,← sum_mul,P.mean]
  unfold c
  ring

def total (n : ℕ) := label (fun x : P.Ω n => P.S x)

private theorem decode_loss :
    ∃ B : ℝ, ∀ n l : ℕ, 17*n ≤ 5*l →
      2.452*n - B ≤ cond (P.prob n) (fun x => lo l (P.C x)) (P.total n) := by
  let t := (0.00005:ℝ)
  let v := 4.8 - P.μ
  let A := log P.M/v^2
  let V := ∑ j, P.p j * (((j.val+1:ℕ):ℝ)-P.μ)^2
  have ht : 0 < t := by norm_num [t]
  have hv : 0 < v := sub_pos.mpr P.small
  have hm₁ : 1 ≤ P.M := by
    by_contra! h
    have e : ∑ j, P.p j = 0 := sum_eq_zero fun j _ => by have := j.isLt; omega
    exact zero_ne_one (e.symm.trans P.sp)
  have hM : (0:ℝ) < P.M := by exact_mod_cast (show 0 < P.M from hm₁)
  have hm : 0 ≤ log P.M := log_nonneg (by exact_mod_cast hm₁)
  have hA : 0 ≤ A := div_nonneg hm (sq_nonneg _)
  refine ⟨A*V + (1-exp (-t))⁻¹,?_⟩
  intro n l hl
  let c := fun x : P.Ω n => if 5*P.S x ≤ 24*n then (0:ℝ) else n * log P.M
  let g := fun x : P.Ω n => (lo l (P.C x),P.total n x)
  have cc : cond (P.prob n) id g ≤ 0 + ∑ x, P.prob n x * c x := by
    apply conditional_code _ (P.nn _) (P.mass _)
    intro b T hT
    rw [exp_zero]
    by_cases good : ∃ x ∈ T, 5*P.S x ≤ 24*n
    · obtain ⟨x,hx,h⟩ := good
      have sub : T ⊆ {x} := by
        intro y hy
        obtain ⟨x',ex,ux⟩ := hT x hx
        obtain ⟨y',ey,uy⟩ := hT y hy
        change x'=x at ex
        change y'=y at ey
        subst x'
        subst y'
        have e := ux.trans uy.symm
        rw [mem_singleton]
        exact (P.decode hl x y (congrArg Subtype.val (congrArg Prod.snd e))
          (congrArg Prod.fst e) h).symm
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)).trans_eq
        (by simp [c,h])
    · push Not at good
      have e : ∑ x ∈ T, exp (-c x) = ∑ _x ∈ T, ((P.M:ℝ)^n)⁻¹ := by
        apply sum_congr rfl
        intro x hx
        rw [show c x = n*log P.M from ite_eq_right (not_le.mpr (good x hx)),
          exp_neg,exp_natCast_mul,exp_log hM]
      rw [e]
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => by positivity)).trans_eq ?_
      simp [hM.ne']
  have tail : (∑ x, P.prob n x * c x) ≤ A*V := by
    rcases n.eq_zero_or_pos with hn|hn
    · subst n
      have hz : 0 ≤ V := sum_nonneg fun j _ => mul_nonneg (P.hp _).le (sq_nonneg _)
      simpa [c] using mul_nonneg hA hz
    have b (x : P.Ω n) : (n:ℝ)*c x ≤ A*((P.S x:ℝ) - n*P.μ)^2 := by
      unfold c
      split
      · rw [mul_zero]; exact mul_nonneg hA (sq_nonneg _)
      next g' =>
        have z : (n:ℝ)*v ≤ (P.S x:ℝ) - n*P.μ := by
          have b' : (24:ℝ)*n < 5*P.S x := by exact_mod_cast not_le.mp g'
          unfold v
          linarith
        refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity : 0 ≤ (n:ℝ)*v) z 2) hA)
        unfold A
        field_simp
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
    calc
      _ ≤ A * ∑ x, P.prob n x * ((P.S x:ℝ)-n*P.μ)^2 := by
        rw [mul_sum,mul_sum]
        exact sum_le_sum fun x _ => by
          rw [mul_left_comm (n:ℝ),mul_left_comm A]
          exact mul_le_mul_of_nonneg_left (b x) (P.nn n x)
      _ = _ := by rw [P.variance]; unfold V; ring
  have s := eraseBound (P.prob n) (P.nn n) (P.mass n) P.S 0 t ht
  simp only [erased,Nat.not_lt_zero,ite_false,pow_zero,one_mul,P.mean] at s
  have e : ent (P.prob n) (P.total n) = ent (P.prob n) P.S :=
    samePartition _ _ _ (by intro x y; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)
  rw [determined _ id g (fun _ _ h => congrArg g h)] at cc
  change _ - ent (P.prob n) g ≤ _ at cc
  change _ ≤ ent (P.prob n) g - ent (P.prob n) (P.total n)
  rw [e]
  unfold t at *
  have b : (n:ℝ)*P.μ ≤ n*4.8 := mul_le_mul_of_nonneg_left P.small.le (Nat.cast_nonneg n)
  linarith only [P.entropy_word n,s,b,cc,tail,Nat.cast_nonneg (α := ℝ) n]

def K (n a i : ℕ) := E (P.prob n) (side (P.total n) P.C i) P.C (i+a)

/-- A budget with a fixed error, independent of the block length. -/
theorem budget (b : ℕ) :
    ∀ᶠ q : ℕ in Filter.atTop,
      (∑ t ∈ range (2400*q), P.K (1000*q-b) 9999 (1000*q+t)) ≤ 1169*q := by
  obtain ⟨B,hB⟩ := P.decode_loss
  have log6 : log 6 ≤ 1.8 := by
    rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9,log_three_lt_d9]
  filter_upwards [Filter.eventually_ge_atTop b,tendsto_natCast_atTop_atTop.eventually
    (Filter.eventually_ge_atTop (10^6*(|B|+(b:ℝ)+10000)))] with q hq hq'
  let n := 1000*q-b
  let l := 1000*q+2400*q+10000
  let d := D (P.prob n) (P.total n) P.C
  let := Fintype.ofFinite (Set.range (fun x : P.Ω n => P.S x))
  have mono := D_mono (P.prob n) (P.nn n) (P.mass n) (P.total n) P.C
  have t := Budget.windowBudget d (P.K n 9999) 10000 (2400*q) (1000*q)
    mono (D_zero _ _ _).ge (fun i _ =>
      (window_defect _ (P.pos n) (P.mass n) (P.total n) P.C (1000*q+i) 9999 1
        one_pos le_rfl).1)
  have z : d l ≤ l*log 3 - (2.452*n-B) :=
    sub_le_sub_left (hB n l (by unfold l n; omega)) _
  have ne : (n:ℝ) = 1000*q-b := by
    unfold n
    rw [Nat.cast_sub (by omega)]
    norm_num
  have le : (l:ℝ) = 3400*q+10000 := by unfold l; push_cast; ring
  change (q:ℝ) ≥ 10^6*(|B|+(b:ℝ)+10000) at hq'
  change ((10000:ℕ):ℝ)*log 3*(∑ i ∈ range (2400*q), P.K n 9999 (1000*q+i)) ≤
    ((10000:ℕ):ℝ)*d l + ((2400*q:ℕ):ℝ)*log 6 at t
  rw [le,ne] at z
  push_cast at t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 10000*log 3)
  have p := Nat.cast_nonneg (α := ℝ) q
  linarith only [t,z,hq',le_abs_self B,abs_nonneg B,Nat.cast_nonneg (α := ℝ) b,p,
    mul_le_mul_of_nonneg_right log6 p,log_three_lt_d9,mul_le_mul_of_nonneg_right log_three_lt_d9.le p]

end
end FirstHit.Ternary.Source
