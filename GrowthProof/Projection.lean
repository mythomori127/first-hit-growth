import GrowthProof.Sample
import GrowthProof.Defect

namespace FirstHit.Ternary.Source
open Real Finset Projection Window Words FirstHit.Finite
open scoped Classical
noncomputable section
variable (P : Source)

def obs (i : ℕ) {n : ℕ} (x : P.Ω n) := lo i (P.Y x)
def lawAt (n : ℕ) := law (P.prob n) (P.obs n)
def deficit (n : ℕ) := n*log 3 - Mix.H (P.lawAt n)

theorem law_nonneg (n : ℕ) (u : ZMod (3^n)) : 0 ≤ P.lawAt n u :=
  obsNonneg _ (P.nn n) _ _

theorem law_mass (n : ℕ) : ∑ u, P.lawAt n u = 1 := (obsMass _ _).trans (P.mass _)

theorem obs_join {i j : ℕ} (x : P.Ω i) (y : P.Ω j) :
    P.obs i (P.join i j (x,y)) = P.obs i x := by
  obtain ⟨z,hz⟩ := Book.digit_walk (P.word (P.join i j (x,y)))
  rw [P.word_join,walkAppend] at hz
  obtain ⟨t,ht,_⟩ := hz
  have e := digitCode_walk _ _ _ ht
  rw [P.len] at e
  apply (lo_iff _ _ _).mpr
  unfold Y
  rw [e,← P.word_join]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq (digitCode (P.word (P.join i j (x,y)))) (3^i)).symm

theorem consistent {i n : ℕ} (h : i ≤ n) : law (P.prob n) (P.obs i) = P.lawAt i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  funext b
  unfold lawAt law
  rw [← Equiv.sum_comp (P.join i j),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [P.obs_join,P.prob_join]
  by_cases e : P.obs i x = b
  · simp [e,← mul_sum,P.mass]
  · simp [e]

theorem D_eq {i n : ℕ} (h : i ≤ n) :
    D (P.prob n) (fun _ => ()) P.Y i = P.deficit i := by
  have e : ent (P.prob n) (fun _ => ()) = 0 := by simp [ent,law,P.mass]
  unfold D
  rw [determined _ _ _ (fun _ _ _ => rfl),e,sub_zero,ent_eq_H]
  change _ - Mix.H (law (P.prob n) (P.obs i)) = _
  rw [P.consistent h]
  rfl

theorem deficit_mono : Monotone P.deficit := by
  intro i n h
  rw [← P.D_eq h,← P.D_eq (le_refl n)]
  exact D_mono _ (P.nn _) (P.mass _) _ _ h

theorem deficit_zero : P.deficit 0 = 0 := (P.D_eq (le_refl 0)).symm.trans (D_zero _ _ _)

def context (i : ℕ) {n : ℕ} := side (fun _ : P.Ω n => ()) P.Y i

def J (a i : ℕ) := E (P.prob (i+a+1)) (P.context i) P.Y (i+a)

theorem J_pos (a i : ℕ) : 0 ≤ P.J a i := E_pos _ (P.pos _) _ _ _

theorem same_context {n i : ℕ} (x y : P.Ω n) :
    P.context i x = P.context i y ↔ P.Y x ≡ P.Y y [ZMOD 3^i] := by
  simp [context,side,lo_iff]

theorem J_anti (a : ℕ) : Antitone (P.J a) := by
  intro i j h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  let m := i+a+1
  let e := P.join n m
  let g := fun z : P.Ω n × P.Ω m => (z.1,P.context i z.2)
  have step (x : P.Ω n) (y z : P.Ω m) :
      2^(P.S x) * (P.Y (e (x,y))-P.Y (e (x,z))) ≡
      3^n*(P.Y y-P.Y z) [ZMOD 3^(n+m)] := by
    rw [mul_sub,mul_sub]
    simpa only [add_sub_add_left_eq_sub] using (P.shift x y).sub (P.shift x z)
  have ref : ∀ x y, g x = g y → P.context (n+i) (e x) = P.context (n+i) (e y) := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    obtain ⟨e',hu⟩ := Prod.mk.inj he
    change x = y at e'
    subst y
    rw [P.same_context] at hu ⊢
    have t := (step x u v).of_dvd (pow_dvd_pow 3 (show n+i ≤ n+m by unfold m; omega))
    have s : (3:ℤ)^(n+i) ∣ (3:ℤ)^n*(P.Y u-P.Y v) := by
      rw [pow_add]
      exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp hu.symm)
    have c : IsCoprime ((3:ℤ)^(n+i)) ((2:ℤ)^P.S x) :=
      (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow
    exact (Int.modEq_iff_dvd.mpr (c.dvd_of_dvd_mul_left (t.dvd_iff.mpr s))).symm
  let q := fun z : P.Ω n × P.Ω m => P.prob n z.1 * P.prob m z.2
  have pe : P.prob (n+m) ∘ e = q := funext fun z => P.prob_join _ _
  have eq (x : P.Ω n) :
      E (P.prob m) (P.context i) (fun u => P.Y (e (x,u))) (n+(i+a)) = P.J a i := by
    apply E_congr
    intro u v _
    rw [← k_unit (n+(i+a)) (P.S x)]
    exact (k_congr (by rw [Nat.add_assoc n (i+a)]; exact step x u v)).trans (k_scale _ _ _)
  change E (P.prob (n+i+a+1)) (P.context (n+i)) P.Y (n+i+a) ≤ _
  rw [Nat.add_assoc n i a,Nat.add_assoc n (i+a)]
  change E (P.prob (n+m)) (P.context (n+i)) P.Y (n+(i+a)) ≤ _
  rw [E_equiv _ e,pe]
  refine (E_refine q (fun z => mul_pos (P.pos n z.1) (P.pos m z.2)) _ g ref _ _).trans_eq ?_
  erw [E_split (P.prob n) (P.pos n) (P.prob m) (P.context i)
    (fun x y => P.Y (e (x,y)))]
  simp_rw [eq,← sum_mul,P.mass,one_mul]

end
end FirstHit.Ternary.Source
