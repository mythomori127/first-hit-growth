import GrowthProof.Book

namespace FirstHit.Ternary
open Real Finset Projection Window Words Mass Filter
open scoped Classical Topology
noncomputable section

structure Source where
  M : ℕ
  p : Fin M → ℝ
  hp : ∀ j, 0 < p j
  sp : ∑ j, p j = 1
  d : ℝ
  info : ∀ j, log (p j) = d - log 3 - (1+((j.val+1:ℕ):ℝ))*log rate
  large : 4.789 ≤ ∑ j, p j * ((j.val+1:ℕ):ℝ)
  small : (∑ j, p j * ((j.val+1:ℕ):ℝ)) < 4.8
  hd : d ≤ 0.0001

namespace Source
variable (P : Source)

abbrev Ω (n : ℕ) := Fin n → Fin P.M
def prob (n : ℕ) (x : P.Ω n) := ∏ i, P.p (x i)
def word {n : ℕ} (x : P.Ω n) :=
  ((List.ofFn x).map (fun j => j.val+1)).reverse
def S {n : ℕ} (x : P.Ω n) := (P.word x).sum
def Y {n : ℕ} (x : P.Ω n) : ℤ := digitCode (P.word x)
def C {n : ℕ} (x : P.Ω n) : ℤ := offset (P.word x)
def μ := ∑ j, P.p j * ((j.val+1:ℕ):ℝ)

theorem pos (n : ℕ) (x : P.Ω n) : 0 < P.prob n x :=
  prod_pos fun _ _ => P.hp _

theorem nn (n : ℕ) (x : P.Ω n) : 0 ≤ P.prob n x := (P.pos n x).le

theorem len {n : ℕ} (x : P.Ω n) : (P.word x).length = n := by simp [word]

theorem adm {n : ℕ} (x : P.Ω n) : admissible (P.word x) := by
  have e : ∀ j ∈ P.word x, 0 < j := by
    intro j hj
    rw [word,List.mem_reverse,List.mem_map] at hj
    obtain ⟨i,_,rfl⟩ := hj
    omega
  generalize P.word x = w at e ⊢
  induction w with
  | nil => trivial
  | cons i w ih => exact ⟨e i (by simp),ih (fun j h => e _ (List.mem_cons_of_mem _ h))⟩

theorem word_injective (n : ℕ) : Function.Injective (fun x : P.Ω n => P.word x) := by
  intro x y e
  apply List.ofFn_injective
  apply (List.map_injective_iff (f := fun j : Fin P.M => j.val+1)).mpr
    (fun i j h => Fin.ext (Nat.succ.inj h))
  exact List.reverse_injective e

def join (n m : ℕ) : P.Ω n × P.Ω m ≃ P.Ω (n+m) := Fin.appendEquiv n m

theorem prob_join {n m : ℕ} (x : P.Ω n) (y : P.Ω m) :
    P.prob (n+m) (P.join n m (x,y)) = P.prob n x * P.prob m y := by
  unfold prob
  rw [Fin.prod_univ_add]
  simp [join,Fin.appendEquiv]

theorem word_join {n m : ℕ} (x : P.Ω n) (y : P.Ω m) :
    P.word (P.join n m (x,y)) = P.word y ++ P.word x := by
  simp [word,join,Fin.appendEquiv]

theorem S_join {n m : ℕ} (x : P.Ω n) (y : P.Ω m) :
    P.S (P.join n m (x,y)) = P.S x + P.S y := by
  simp only [S,word_join,List.sum_append,add_comm]

theorem prob_split (n m : ℕ) (f : P.Ω (n+m) → ℝ) :
    ∑ z, P.prob (n+m) z * f z =
      ∑ x, P.prob n x * ∑ y, P.prob m y * f (P.join n m (x,y)) := by
  rw [← Equiv.sum_comp (P.join n m),Fintype.sum_prod_type]
  simp only [prob_join,mul_sum,mul_assoc]

def letter : Fin P.M ≃ P.Ω 1 where
  toFun i := fun _ => i
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun _ => congrArg x (Subsingleton.elim _ _)

theorem word_letter (j : Fin P.M) : P.word (P.letter j) = [j.val+1] := by
  simp [word,letter,List.ofFn_succ]

theorem prob_letter (j : Fin P.M) : P.prob 1 (P.letter j) = P.p j := by
  simp [prob,letter]

theorem sum_succ (n : ℕ) (f : P.Ω (n+1) → ℝ) :
    ∑ z, P.prob (n+1) z * f z =
      ∑ x, P.prob n x * ∑ j, P.p j * f (P.join n 1 (x,P.letter j)) := by
  rw [P.prob_split]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp P.letter]
  simp only [P.prob_letter]

theorem mass (n : ℕ) : ∑ x, P.prob n x = 1 := by
  induction n with
  | zero => simp [prob]
  | succ n ih =>
    simpa only [mul_one,P.sp,ih] using P.sum_succ n (fun _ => (1:ℝ))

theorem S_letter (j : Fin P.M) : P.S (P.letter j) = j.val+1 := by
  simp [S,P.word_letter]

theorem mean (n : ℕ) : ∑ x, P.prob n x * (P.S x:ℝ) = n * P.μ := by
  induction n with
  | zero => simp [S,word]
  | succ n ih =>
    rw [P.sum_succ]
    simp only [P.S_join,P.S_letter,Nat.cast_add,mul_add,sum_add_distrib,← sum_mul,
      P.sp,one_mul,P.mass]
    unfold μ at *
    push_cast at *
    simp only [mul_add,mul_one,sum_add_distrib,P.sp] at ih ⊢
    linarith

theorem variance (n : ℕ) :
    (∑ x, P.prob n x * ((P.S x:ℝ) - n*P.μ)^2) =
      n * ∑ j, P.p j * (((j.val+1:ℕ):ℝ) - P.μ)^2 := by
  let V := ∑ j, P.p j * (((j.val+1:ℕ):ℝ) - P.μ)^2
  induction n with
  | zero => simp [S,word]
  | succ n ih =>
    have t : ∑ j, P.p j * (((j.val+1:ℕ):ℝ) - P.μ) = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,P.sp,one_mul]
      exact sub_self _
    rw [P.sum_succ]
    have eq (x : P.Ω n) :
        (∑ j, P.p j * ((P.S (P.join n 1 (x,P.letter j)):ℝ) - ((n+1:ℕ):ℝ)*P.μ)^2) =
          ((P.S x:ℝ)-n*P.μ)^2 + V := by
      let z := (P.S x:ℝ)-n*P.μ
      calc
        _ = ∑ j, (P.p j*z^2 + 2*z*(P.p j*(((j.val+1:ℕ):ℝ)-P.μ)) +
            P.p j*(((j.val+1:ℕ):ℝ)-P.μ)^2) := by
          apply sum_congr rfl
          intro j _
          rw [S_join,S_letter,Nat.cast_add,Nat.cast_succ n]
          unfold z
          ring
        _ = _ := by rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,t,P.sp]; unfold z V; ring
    simp_rw [eq,mul_add]
    rw [sum_add_distrib,ih,← sum_mul,P.mass,Nat.cast_succ]
    unfold V
    ring

theorem log_prob {n : ℕ} (x : P.Ω n) :
    log (P.prob n x) = n*(P.d-log 3) - ((n:ℝ)+P.S x)*log rate := by
  induction n with
  | zero => simp [prob,S,word]
  | succ n ih =>
    obtain ⟨⟨u,v⟩,rfl⟩ := (P.join n 1).surjective x
    obtain ⟨j,rfl⟩ := P.letter.surjective v
    rw [P.prob_join,P.prob_letter,P.S_join,P.S_letter,log_mul (P.pos n u).ne'
      (P.hp j).ne',ih,P.info]
    push_cast
    ring

theorem shift {n m : ℕ} (x : P.Ω n) (y : P.Ω m) :
    (2:ℤ)^P.S x * P.Y (P.join n m (x,y)) ≡
      P.C x + (3:ℤ)^n * P.Y y [ZMOD 3^(n+m)] := by
  obtain ⟨z,hz⟩ := Finite.Book.digit_walk (P.word (P.join n m (x,y)))
  have hw := hz
  rw [word_join,walkAppend] at hw
  obtain ⟨t,ht,hu⟩ := hw
  have a := affine _ _ _ ht
  rw [P.len] at a
  have b := digitCode_walk _ _ _ hu
  rw [P.len] at b
  have e : t ≡ digitCode (P.word y) [MOD 3^m] := by rw [b]; exact (Nat.mod_modEq _ _).symm
  have t' : 2^(P.word x).sum * digitCode (P.word (P.join n m (x,y))) ≡
      offset (P.word x) + 3^n * digitCode (P.word y) [MOD 3^(n+m)] := by
    rw [P.word_join,a,pow_add]
    exact (Nat.ModEq.mul_left' (c := 3^n) e).add_left _
  unfold S Y C
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    using Int.natCast_modEq_iff.mpr t'

end Source
end
end FirstHit.Ternary
