import GrowthProof.Flat

namespace FirstHit.Finite.Book
open Real Finset Projection Words Window
open scoped Classical
noncomputable section

variable (A : Book) {Ω : Type}

def pre (w : Ω → List A.L) (n : ℕ) := fun x => (w x).take n
def tail (w : Ω → List A.L) (n : ℕ) := fun x => (w x).drop n

theorem cut (w : Ω → List A.L) (n : ℕ) :
    A.join (A.pre w n) (A.tail w n) = w := by
  funext x
  simp [join,pre,tail]

theorem pre_len {w : Ω → List A.L} {N n : ℕ} (hw : ∀ x, (w x).length = N) (h : n ≤ N)
    (x : Ω) : (A.pre w n x).length = n := by
  simp [pre,hw,h]

theorem pre_pre (w : Ω → List A.L) {n m : ℕ} (h : n ≤ m) :
    A.pre (A.pre w m) n = A.pre w n := by
  funext x
  simp [pre,List.take_take,h]

theorem pre_res {w : Ω → List A.L} {N n : ℕ} (hw : ∀ x, (w x).length = N) (h : n ≤ N)
    (x : Ω) : A.residue (A.pre w n) x = A.residue w x % 3^(n*A.d) := by
  have t := A.left_low (A.pre w n) (A.tail w n) (A.pre_len hw h) x
  rwa [A.cut] at t

def printed (w : Ω → List A.L) (n : ℕ) := fun x => A.expand (A.pre w n x)
def amount (w : Ω → List A.L) (n : ℕ) := fun x => (A.printed w n x).sum
def side (w : Ω → List A.L) (n : ℕ) :=
  fun x => (A.residue (A.pre w n) x, A.amount w n x)

theorem reach (w : Ω → List A.L) (n : ℕ) (x : Ω) :
    ∃ y, walk (A.residue w x) (A.printed w n x) y ∧
      ∃ z, walk y (A.expand (A.tail w n x)) z := by
  obtain ⟨z,hz⟩ := A.ball_walk (w x)
  have e : A.expand (w x) = A.expand (A.tail w n x) ++ A.printed w n x := by
    unfold printed
    rw [← A.expand_add (A.pre w n x) (A.tail w n x)]
    simp [pre,tail]
  rw [e,walkAppend] at hz
  obtain ⟨y,hy,h⟩ := hz
  exact ⟨y,hy,z,h⟩

def endAt (w : Ω → List A.L) (n : ℕ) (x : Ω) := Classical.choose (A.reach w n x)

def X (w : Ω → List A.L) (n : ℕ) (x : Ω) : ℤ :=
  ((2^(A.amount w n x) * (A.residue w x / 3^(n*A.d)) : ℕ) : ℤ)

def Y (w : Ω → List A.L) (n : ℕ) (x : Ω) : ℤ :=
  (A.endAt w n x : ℤ) - A.X w n x

def context (w : Ω → List A.L) (n i : ℕ) :=
  labels (label (A.side w n)) (A.X w n) (A.Y w n) i

theorem offset_eq {w : Ω → List A.L} {N n : ℕ} (hw : ∀ x, (w x).length = N) (h : n ≤ N)
    (x : Ω) : (offset (A.printed w n x) : ℤ) + 3^(n*A.d)*A.Y w n x =
      2^(A.amount w n x)*(A.residue (A.pre w n) x : ℤ) := by
  have e := affine _ _ _ (Classical.choose_spec (A.reach w n x)).1
  have hl : (A.printed w n x).length = n*A.d :=
    (A.length _).trans (by rw [A.pre_len hw h])
  rw [hl] at e
  have b : (2:ℤ)^(A.amount w n x)*A.residue w x =
      offset (A.printed w n x) + (3:ℤ)^(n*A.d)*A.endAt w n x := by
    unfold amount endAt
    exact_mod_cast e
  have t : (A.residue (A.pre w n) x : ℤ) +
      3^(n*A.d)*((A.residue w x / 3^(n*A.d) : ℕ) : ℤ) = A.residue w x := by
    rw [A.pre_res hw h]
    exact_mod_cast Nat.mod_add_div (A.residue w x) (3^(n*A.d))
  rw [Y,X]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination -(2:ℤ)^(A.amount w n x) * t - b

theorem side_eq (w : Ω → List A.L) (n : ℕ) (x y : Ω)
    (h : A.pre w n x = A.pre w n y) : A.side w n x = A.side w n y := by
  unfold side amount printed residue
  rw [h]

theorem y_eq {w : Ω → List A.L} {N n : ℕ} (hw : ∀ x, (w x).length = N) (hn : n ≤ N)
    (x y : Ω) (h : A.pre w n x = A.pre w n y) : A.Y w n x = A.Y w n y := by
  have a := A.offset_eq hw hn x
  have b := A.offset_eq hw hn y
  have e := Prod.mk.inj (A.side_eq w n x y h)
  have u : A.printed w n x = A.printed w n y := congrArg A.expand h
  rw [u,e.1,e.2] at a
  exact mul_left_cancel₀ (show (3:ℤ)^(n*A.d) ≠ 0 by positivity)
    (add_left_cancel (a.trans b.symm))

theorem x_digits {w : Ω → List A.L} {N n : ℕ} (hw : ∀ x, (w x).length = N) (hn : n ≤ N)
    (i : ℕ) (x y : Ω) (h : A.side w n x = A.side w n y) :
    lo i (A.X w n x) = lo i (A.X w n y) ↔
      A.residue w x ≡ A.residue w y [MOD 3^(n*A.d+i)] := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [A.pre_res hw hn,A.pre_res hw hn] at h₁
  have d : lo (n*A.d) (A.residue w x) = lo (n*A.d) (A.residue w y) := by
    simpa only [lo,Int.cast_natCast,ZMod.natCast_eq_natCast_iff'] using h₁
  have u := splitDigits (n*A.d) i (A.residue w x) (A.residue w y) d
  have eq (z : ℕ) : part (n*A.d) i z = ((z / 3^(n*A.d) : ℕ) : ZMod (3^i)) := by
    rw [part]
    conv_rhs => rw [← Int.cast_natCast,Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat]
  simp only [eq,lo,Int.cast_natCast,ZMod.natCast_eq_natCast_iff] at u
  unfold X lo
  rw [h₂,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_eq_natCast_iff,u]
  exact ⟨Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)),Nat.ModEq.mul_left _⟩

theorem y_decode {w : Ω → List A.L} {N n l : ℕ} (hw : ∀ x, (w x).length = N) (hn : n ≤ N)
    (x y : Ω) (hs : A.side w n x = A.side w n y)
    (hc : A.amount w n x ≤ l) (he : lo l (A.Y w n x) = lo l (A.Y w n y)) :
    A.printed w n x = A.printed w n y := by
  have a := A.offset_eq hw hn x
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hs
  rw [h₁,h₂] at a
  have hu (z : Ω) : (A.printed w n z).length = n*A.d :=
    (A.length _).trans (by rw [A.pre_len hw hn])
  exact quotientDecode _ _ (n*A.d) l _ _ _ (A.admiss _) (A.admiss _)
    ((hu x).trans (hu y).symm) h₂ (hu x).le
    (by change 12*A.amount w n x ≤ 19*l; omega)
    a (A.offset_eq hw hn y) ((lo_iff l _ _).mp he)

end
end FirstHit.Finite.Book
