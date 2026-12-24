import GrowthProof.Ends

namespace FirstHit.Finite.Book
open Finset Real Projection Words Window
open scoped Classical
noncomputable section

variable (A : Book) {Ω : Type} [Fintype Ω]

def mass (p : Ω → ℝ) (w : Ω → List A.L) (n k : ℕ) (δ : ℝ) :=
  flatMass p (label (A.side w n)) (A.X w n) (A.Y w n) (k*A.d) δ

def initial (p : Ω → ℝ) (w : Ω → List A.L) (n : ℕ) := A.score p (A.pre w n)

theorem one_window {w : Ω → List A.L} {N n k i m : ℕ}
    (hw : ∀ x, (w x).length = N) (hm : m+k ≤ N) (hn : n ≤ m)
    (h₀ : n*A.d+i ≤ m*A.d) (h₁ : m*A.d ≤ n*A.d+i+A.d)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (δ : ℝ) (hd : A.d * log 3 ≤ δ) (hb : 4*δ ≤ A.best 0 k) :
    A.initial p w (m+k) - A.initial p w m + 2*δ*A.mass p w n k δ i ≤ A.best 0 k := by
  let g := A.context w n i
  let z := fun x => part i (k*A.d) (A.X w n x)
  let D := fun x => part (n*A.d+i) A.d (A.residue w x)
  let u := A.pre w m
  let v := A.tail (A.pre w (m+k)) m
  have eq : A.join u v = A.pre w (m+k) := by
    have e := A.cut (A.pre w (m+k)) m
    rwa [A.pre_pre w (Nat.le_add_right _ _)] at e
  have nv : n ≤ N := by omega
  have mv : m ≤ N := by omega
  have hu : ∀ x, (u x).length = m := A.pre_len hw mv
  have hv : ∀ x, (v x).length = k := by
    intro x
    simp only [v,tail,List.length_drop,A.pre_len hw hm,Nat.add_sub_cancel_left]
  have same (x y) (h : g x = g y) :
      A.side w n x = A.side w n y ∧ A.residue w x ≡ A.residue w y [MOD 3^(n*A.d+i)] := by
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj h
    have es : A.side w n x = A.side w n y := congrArg Subtype.val (Prod.mk.inj e₂).2
    exact ⟨es,(A.x_digits hw nv i x y es).mp e₁⟩
  have hg (x y) (h : u x = u y) : g x = g y := by
    have e : A.pre w n x = A.pre w n y := by
      rw [← A.pre_pre w hn]
      unfold pre
      exact congrArg (List.take n) h
    have hs := A.side_eq w n x y e
    have hh : A.residue w x ≡ A.residue w y [MOD 3^(m*A.d)] := by
      unfold Nat.ModEq
      rw [← A.pre_res hw mv,← A.pre_res hw mv]
      exact congrArg A.ball h
    exact Prod.ext ((A.x_digits hw nv i x y hs).mpr (hh.of_dvd (pow_dvd_pow 3 h₀)))
      (Prod.ext (congrArg (lo i) (A.y_eq hw nv x y e)) (Subtype.ext hs))
  have hz (x y) (h : g x = g y)
      (e : A.residue (A.join u v) x = A.residue (A.join u v) y) : z x = z y := by
    rw [eq,A.pre_res hw hm,A.pre_res hw hm] at e
    apply (splitDigits i (k*A.d) _ _ (congrArg Prod.fst h)).mp
    apply (A.x_digits hw nv (i+k*A.d) x y (same x y h).1).mpr
    have he : A.residue w x ≡ A.residue w y [MOD 3^((m+k)*A.d)] := e
    exact he.of_dvd (pow_dvd_pow 3 (by rw [Nat.add_mul]; omega))
  have hD (x y) (h : g x = g y) (e : D x = D y) : A.residue u x = A.residue u y := by
    have a : lo (n*A.d+i) (A.residue w x) = lo (n*A.d+i) (A.residue w y) := by
      rw [lo,lo,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_eq_natCast_iff]
      exact (same x y h).2
    have b := (splitDigits _ A.d _ _ a).mpr e
    rw [lo,lo,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_eq_natCast_iff] at b
    unfold u
    rw [A.pre_res hw mv,A.pre_res hw mv]
    exact b.of_dvd (pow_dvd_pow 3 h₁)
  have t := A.flat_charge p hp sp u v hu hv δ hd hb g z D hg hz hD
  rw [eq] at t
  rw [mass,flatMass,replaceNull _ _ _ _ _ _ (flatFlag (k*A.d) δ)]
  unfold lawAt pair flatFlag
  simp only [fstLaw]
  simp only [ent_eq_H] at t
  exact t


theorem overlap {w : Ω → List A.L} {N n k r : ℕ}
    (hw : ∀ x, (w x).length = N) (hm : n+1+r+k+n ≤ N)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (c δ ε η : ℝ) (hd : A.d * log 3 ≤ δ) (hb : 4*δ ≤ A.best 0 k)
    (hk : A.best 0 k ≤ (c+ε)*k)
    (near : ∀ j, n ≤ j → j+n ≤ N → |A.initial p w j - c*j| ≤ η*n) :
    2*δ*(∑ i ∈ range (r*A.d), A.mass p w n k δ i) ≤
      (A.d:ℝ)*k*(ε*r+2*η*n) := by
  let P := fun j => A.initial p w (n+1+j)
  have h (j) (hj : j ∈ range r) :
      2*δ*(∑ t ∈ range A.d, A.mass p w n k δ (j*A.d+t)) ≤
        (A.d:ℝ)*((c+ε)*k - (P (j+k) - P j)) := by
    have jl := mem_range.mp hj
    rw [mul_sum]
    conv_rhs => rw [← nsmul_eq_mul, ← card_range A.d, ← sum_const]
    apply sum_le_sum
    intro t ht
    have tl := mem_range.mp ht
    have u := A.one_window (n := n) (i := j*A.d+t) (m := n+1+j) hw
      (show n+1+j+k ≤ N by omega) (by omega)
      (by simp only [Nat.add_mul,one_mul]; omega) (by simp only [Nat.add_mul,one_mul]; omega)
      p hp sp δ hd hb
    unfold P
    rw [← Nat.add_assoc]
    linarith only [u,hk]
  have telescope :
      ∑ j ∈ range r, (P (j+k)-P j) = ∑ i ∈ range k, (P (i+r)-P i) := by
    have a := sum_range_add P k r
    have b := sum_range_add P r k
    rw [Nat.add_comm k r] at a
    simp only [sum_sub_distrib]
    have a' : ∑ j ∈ range r, P (k+j) = ∑ j ∈ range r, P (j+k) :=
      sum_congr rfl fun j _ => by rw [Nat.add_comm]
    rw [a'] at a
    have b' : ∑ i ∈ range k, P (r+i) = ∑ i ∈ range k, P (i+r) :=
      sum_congr rfl fun i _ => by rw [Nat.add_comm]
    rw [b'] at b
    linarith
  have edge : (k:ℝ)*(c*r-2*η*n) ≤ ∑ i ∈ range k, (P (i+r)-P i) := by
    conv_lhs => rw [← nsmul_eq_mul,← card_range k,← sum_const]
    apply sum_le_sum
    intro i hi
    have e := mem_range.mp hi
    have a := (abs_le.mp (near (n+1+i) (by omega) (by omega))).2
    have b := (abs_le.mp (near (n+1+(i+r)) (by omega) (by omega))).1
    push_cast at a b
    unfold P
    linarith only [a,b]
  have t := sum_le_sum h
  rw [← mul_sum,← mul_sum,sum_sub_distrib,telescope,sum_const,card_range,nsmul_eq_mul] at t
  rw [← group_sum]
  exact t.trans (by linarith only [mul_le_mul_of_nonneg_left edge (Nat.cast_nonneg A.d)])

end
end FirstHit.Finite.Book
