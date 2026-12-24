import GrowthProof.Sample
import GrowthProof.Energy

namespace FirstHit.Ternary
open Finset Projection Filter Real FirstHit.Finite
open scoped Classical Topology
noncomputable section
namespace Source
variable (P : Source)

def mixed (m b : ℕ) : Prop := ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) →
    (∀ i, f (i+m) = f i) →
    (∑ x, P.prob b x * f (P.S x)) ≤ 1.0005 / m * ∑ j ∈ range m, f j

theorem buffer (m : ℕ) (hm : 0 < m) (hM : m ≤ P.M) : ∃ b, P.mixed m b := by
  let : NeZero m := ⟨hm.ne'⟩
  let e := fun j : Fin P.M => ((j.val+1:ℕ) : ZMod m)
  let p := law P.p e
  have sp : ∑ z,p z = 1 := (obsMass _ _).trans P.sp
  have hp (z : ZMod m) : 0 < p z := by
    let j : Fin P.M := ⟨(z-1).val,(z-1).val_lt.trans_le hM⟩
    have t : e j = z := by simp [e,j]
    rw [← t]
    exact mass_pos P.hp e j
  have eq (n : ℕ) : law (P.prob n) (fun x => (P.S x : ZMod m)) = Central.walk p n := by
    induction n with
    | zero =>
      funext z
      simp [law,prob,S,word,Central.walk,eq_comm]
    | succ n ih =>
      funext z
      have idt {X : Type} [Fintype X] (q : X → ℝ) (g : X → ZMod m) (t : ZMod m) :
          law q g t = ∑ x, q x * (if g x = t then 1 else 0) := by
        unfold law
        apply sum_congr rfl
        intro x _
        by_cases h : g x = t <;> simp [h]
      rw [idt,P.sum_succ,Central.walk,Mix.conv,Mix.blend]
      change _ = ∑ v, law P.p e v * Central.walk p n (z-v)
      rw [law_expect,← ih]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [idt,mul_sum]
      apply sum_congr rfl
      intro x _
      rw [P.S_join,P.S_letter,Nat.cast_add,mul_left_comm]
      simp only [← eq_sub_iff_add_eq,e]
  obtain ⟨ρ,hρ,lt,h⟩ := Central.walk_upper p sp hp
  rw [ZMod.card] at h
  have tl := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ lt).const_mul (m:ℝ)
  obtain ⟨b,hb⟩ := (tl.eventually
    (gt_mem_nhds (show (m:ℝ)*0 < 0.0005 by norm_num))).exists
  refine ⟨b,?_⟩
  intro f hf per
  have ef (k : ℕ) : f (k % m) = f k := by
    have t (n u : ℕ) : f (u+m*n) = f u := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
    exact (t (k/m) (k%m)).symm.trans (congrArg f (Nat.mod_add_div k m))
  have ev : (∑ x, P.prob b x * f (P.S x)) =
      ∑ z : ZMod m, Central.walk p b z * f z.val := by
    rw [← eq b,law_expect]
    simp only [ZMod.val_natCast,ef]
  rw [ev,← sum_val m f,mul_sum]
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_right _ (hf _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hb,h b z]

end Source

variable {X Y A B : Type} [Fintype X] [Fintype Y]

/-- Uniformly rotating one summand makes the primitive energy of the
convolution exactly multiplicative. The two records determine the low h digits. -/
theorem rotation_bound (P : Source) {a b : ℕ} (mix : P.mixed (period a) b)
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (q : Y → ℝ) (hq : ∀ y, 0 < q y)
    (g : X → A) (t : Y → B) (u : X → ℤ) (v : Y → ℤ) (h : ℕ)
    (ug : ∀ x y, g x = g y → (3:ℤ)^h ∣ u x-u y)
    (vt : ∀ x y, t x = t y → (3:ℤ)^h ∣ v x-v y) :
    let f := fun (s : ℕ) (z : X × Y) => 2^s*u z.1 + v z.2
    let r := fun z : X × Y => p z.1*q z.2
    let c := fun z : X × Y => (g z.1,t z.2)
    (∑ w, P.prob b w * E r c (f (P.S w)) (h+a)) ≤
       1.0005 * (E p g u (h+a) * E q t v (h+a)) := by
  intro f r c
  let R s := E r c (f s) (h+a)
  have pos (s : ℕ) : 0 ≤ R s := E_pos _ (fun z => mul_pos (hp _) (hq _)) _ _ _
  have parts (x y : X × Y) (he : c x = c y) :
      ∃ d e : ℤ, u x.1-u y.1 = 3^h*d ∧ v x.2-v y.2 = 3^h*e ∧
        ∀ s, k (h+a) (f s x-f s y) = k a (2^s*d+e) := by
    obtain ⟨d,hd⟩ := ug _ _ (congrArg Prod.fst he)
    obtain ⟨e,he'⟩ := vt _ _ (congrArg Prod.snd he)
    refine ⟨d,e,hd,he',?_⟩
    intro s
    rw [show f s x-f s y = 3^h*(2^s*d+e) by
      unfold f
      linear_combination (2:ℤ)^s * hd + he',k_scale]
  have per (s : ℕ) : R (s+period a) = R s := by
    apply E_congr
    intro x y hxy
    obtain ⟨d,e,_,_,hf⟩ := parts x y hxy
    rw [hf,hf,pow_add]
    apply k_congr
    simpa using (((period_mod a).mul_left ((2:ℤ)^s)).mul_right d).add_right e
  have sep (x y : X × Y) :
      (∑ s ∈ range (period a), link r c x y * k (h+a) (f s x-f s y)) =
        (period a:ℝ) * ((link p g x.1 y.1*k (h+a) (u x.1-u y.1)) *
          (link q t x.2 y.2*k (h+a) (v x.2-v y.2))) := by
    rw [← mul_sum]
    by_cases he : c x = c y
    · obtain ⟨d,e,hd,he',hf⟩ := parts x y he
      simp_rw [hf,rotate,hd,he',k_scale]
      unfold r c
      rw [link_prod]
      ring
    · have z : link r c x y = 0 := by simp [link,restricted,Ne.symm he]
      rw [z,zero_mul]
      have eq : link p g x.1 y.1 * link q t x.2 y.2 = 0 := (link_prod _ _ _ _ _ _).symm.trans z
      linear_combination -(period a:ℝ) * k (h+a) (u x.1-u y.1) * k (h+a) (v x.2-v y.2) * eq
  have ev : ∑ s ∈ range (period a), R s =
      (period a:ℝ) * (E p g u (h+a) * E q t v (h+a)) := by
    unfold R E
    rw [sum_comm]
    simp_rw [sum_comm (s := range (period a)) (t := univ),sep]
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
  refine (mix R pos per).trans_eq ?_
  rw [ev]
  have hm : (0:ℝ) < period a := by exact_mod_cast period_pos a
  field_simp

end
end FirstHit.Ternary
