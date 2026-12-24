import GrowthProof.Tilt

namespace FirstHit.Finite
open Finset Real Words Potential Direct ReturnWords
open scoped Classical
noncomputable section

/-- The initial ball is encoded by the list of exponents. A letter therefore
carries no extra multiplicity from its starting state. -/
theorem lower (a : ℝ) (ha : 0 < a) (hr : a < log rate)
    (h : BallInput (log rate-a)) : Blocks a := by
  obtain ⟨m,l,hm,hR⟩ := positiveReward a ha hr h
  let B := Fin (3^(m+1))
  let I := Σ j : B, ↥(family m l j.val)
  let W : I → List ℕ := fun i => i.2.val
  let p : I → ℝ := fun i => prob a m l i.1.val (W i)
  let R : B → ℝ := fun j =>
    Potential.reward (family m l) (prob a m l) (fun w => w.sum+(m+1)) a j.val
  let r : I → ℝ := fun i => R i.1
  have spell : Function.Injective W := by
    rintro ⟨j,⟨u,hu⟩⟩ ⟨k,⟨v,hv⟩⟩ he
    change u = v at he
    subst v
    obtain ⟨_,hl,_,z,hz⟩ := (family_mem _ _ _ _).mp hu
    have e : j = k := by
      apply Fin.ext
      apply (uniqueBall hz).unique
      · exact ⟨by rw [hl]; exact j.isLt, z, hz⟩
      · exact ⟨by rw [hl]; exact k.isLt, ((family_mem _ _ _ _).mp hv).2.2.2⟩
    subst k
    rfl
  have hp : ∀ i, 0 < p i := fun i => probPos a ha m l _ hm _
  have hu : ∀ i, p i < 1 := by
    intro i
    let j := i.1.val
    obtain ⟨v,w,hv,hw,ne,_,_⟩ := rescuePair m l j hm
    obtain ⟨u,hi,hn⟩ : ∃ u ∈ family m l j, W i ≠ u := by
      by_cases e : W i = v
      · exact ⟨w,hw,by rwa [e]⟩
      · exact ⟨v,hv,e⟩
    have sub : ({W i,u} : Finset (List ℕ)) ⊆ family m l j :=
      insert_subset i.2.property (singleton_subset_iff.mpr hi)
    have s := sum_le_sum_of_subset_of_nonneg (f := prob a m l j) sub
      (fun w _ _ => (probPos a ha m l j hm w).le)
    rw [sum_insert (by simpa using hn),sum_singleton,probSum a ha m l j hm] at s
    exact (lt_add_of_pos_right _ (probPos a ha m l j hm u)).trans_le s
  have sp (j : B) : (∑ w : ↥(family m l j.val), prob a m l j.val w.val) = 1 := by
    rw [Finset.sum_coe_sort]
    exact probSum a ha m l _ hm
  have mass : (∑ i : I, p i) = (3:ℝ)^(m+1) := by
    change (∑ i : Σ j : B, ↥(family m l j.val), prob a m l i.1.val i.2.val) = _
    rw [Fintype.sum_sigma]
    simp only [sp,sum_const,card_univ,B,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  have pay : 0 < ∑ i, p i * r i := by
    have mean : 0 < ∑ j : B, R j :=
      (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 3^(m+1))).mp hR
    refine mean.trans_eq ?_
    change _ = ∑ i : Σ j : B, ↥(family m l j.val), prob a m l i.1.val i.2.val * R i.1
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    change R j = ∑ w : ↥(family m l j.val), prob a m l j.val w.val * R j
    rw [← sum_mul,sp,one_mul]
  obtain ⟨t,δ,b,ht,hd,hb,low,total⟩ :=
    tilt p r (fun i => (W i).sum) hp hu (by rw [mass]; positivity) pay
  let A : Book := {
    L := I
    d := m+1
    hd := Nat.succ_pos _
    spell := W
    inj := spell
    len := fun i => ((family_mem m l i.1.val (W i)).mp i.2.property).2.1
    adm := fun i => ((family_mem m l i.1.val (W i)).mp i.2.property).1
    cost := fun i => -log (p i) + t*(r i-δ)
    b := b
    hb := hb
    lower := low
    total := fun S => (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => (exp_pos _).le)).trans (total.trans_eq mass) }
  let K := kernel a ha m l hm
  let pick : ∀ x, ↥(K.S x) → A.L := fun x i => ⟨ReturnWords.code (m+1) x,i⟩
  refine blocks_of_tilt A K a t δ ht hd pick (fun _ _ => rfl) ?_
  intro x i
  let j : I := ⟨ReturnWords.code (m+1) x,i⟩
  change exp (-(-log (p j) + t*(r j-δ))) = p j * exp (t*(δ-r j))
  rw [neg_add,neg_neg,exp_add,exp_log (hp j),show -(t*(r j-δ)) = t*(δ-r j) by ring]

end
end FirstHit.Finite
