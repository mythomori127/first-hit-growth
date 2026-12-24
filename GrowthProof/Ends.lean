import GrowthProof.Affine

namespace FirstHit.Finite.Book
open Finset Real Projection Words Window
open scoped Classical
noncomputable section

variable (A : Book) {Ω : Type} [Fintype Ω]

theorem read_offset {w : Ω → List A.L} {N n l : ℕ}
    (hw : ∀ x, (w x).length = N) (hn : n ≤ N)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (t : ℝ) (ht : 0 < t) (size : fee t * ↑(n*A.d) ≤ t*l) :
    cond p (A.pre w n) (A.residue (A.pre w n)) ≤
      cond p (fun x => lo l (A.Y w n x)) (label (A.side w n)) +
      (1 - exp (-t))⁻¹ + 4*t * meanCost p (A.printed w n) := by
  let f := A.printed w n
  let g := A.side w n
  let z := fun x => lo l (A.Y w n x)
  let a := A.amount w n
  let b := A.residue (A.pre w n)
  let h := fun x => (z x,g x)
  have he : cond p f h ≤ 2*t * meanCost p f := by
    let c := fun v : List ℕ => 2*t*v.sum
    have code' := conditional_code p hp sp f h c 0
    have bound : ∀ j, ∀ S : Finset (List ℕ),
        (∀ v ∈ S, ∃ x, f x = v ∧ h x = j) → ∑ v ∈ S, exp (-c v) ≤ exp 0 := by
      intro j S hS
      rw [exp_zero]
      by_cases e : j.2.2 ≤ l
      · by_cases non : S.Nonempty
        · obtain ⟨u,hu⟩ := non
          obtain ⟨x,rfl,hx⟩ := hS u hu
          have u : S = {f x} := by
            apply eq_singleton_iff_unique_mem.mpr
            refine ⟨hu,?_⟩
            intro v hv
            obtain ⟨y,rfl,hy⟩ := hS v hv
            have hxy := Prod.mk.inj (hy.trans hx.symm)
            exact A.y_decode hw hn y x hxy.2
              (show A.amount w n y ≤ l by rw [← hy] at e; exact e) hxy.1
          rw [u,sum_singleton]
          exact exp_le_one_iff.mpr (by unfold c; exact neg_nonpos.mpr (by positivity))
        · simp [not_nonempty_iff_eq_empty.mp non]
      · have len (v) (h : v ∈ S) : v.length = n*A.d := by
          obtain ⟨x,rfl,_⟩ := hS v h
          exact (A.length _).trans (by rw [A.pre_len hw hn])
        refine le_trans ?_ (free_mass ht _ S len)
        apply sum_le_sum
        intro v hv
        obtain ⟨x,rfl,hx⟩ := hS v hv
        rw [← hx] at e
        have large : (l:ℝ) ≤ (f x).sum := by
          exact_mod_cast (le_of_lt (lt_of_not_ge (show ¬ (f x).sum ≤ l from e)))
        apply exp_le_exp.mpr
        unfold c
        linarith only [mul_le_mul_of_nonneg_left large ht.le,size]
    refine (code' bound).trans_eq ?_
    rw [zero_add,meanCost,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold c; ring
  have ta : ent p a ≤ (1-exp (-t))⁻¹ + 2*t * meanCost p f := by
    have u := eraseBound p hp sp a 0 t ht
    simp only [erased,Nat.not_lt_zero,ite_false,pow_zero,one_mul] at u
    exact u
  have zf := chain p z f g
  have e : cond p (A.pre w n) b = cond p f b :=
    sameCond p b _ _ (fun _ _ _ => A.injective.eq_iff.symm)
  have cg : cond p z (label g) = cond p z g :=
    sameCondOn _ _ _ _ (by intro x y; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)
  have ch : cond p (fun x => (z x,f x)) g = cond p f g + cond p z (fun x => (f x,g x)) := by
    rw [sameCond p g _ (fun x => (f x,z x)) (by intro x y _; simp only [Prod.mk.injEq,and_comm])]
    exact chain p f z g
  have c₁ := cond_nonneg p hp z (fun x => (f x,g x))
  have c₂ := cond_nonneg p hp a (fun x => (f x,b x))
  have q : cond p f b + cond p a (fun x => (f x,b x)) = cond p a b + cond p f g := by
    rw [← chain,sameCond p b _ (fun x => (a x,f x))
      (by intro x y _; simp only [Prod.mk.injEq,and_comm]),chain]
    rw [sameCondOn p f (fun x => (a x,b x)) g
      (by intro x y; simp only [g,side,a,b,Prod.mk.injEq,and_comm])]
  change cond p (A.pre w n) b ≤ cond p z (label g) + _ + _ * meanCost p f
  rw [e,cg]
  change cond p f (fun x => (z x,g x)) ≤ _ at he
  linarith only [he,ta,zf,ch,c₁,c₂,q,cond_le p hp sp a b]

private theorem levels_swap {I J : Type} (p : Ω → ℝ)
    (g : Ω → I) (f : Ω → J) (x : Ω → ℤ) (l : ℕ) :
    levels p g f x l =
      cond p f g - cond p f (fun i => (lo l (x i),g i)) := by
  let v := fun i => lo l (x i)
  have e := sameCond p g (fun i => (v i,f i)) (fun i => (f i,v i))
    (fun _ _ _ => by simp only [Prod.mk.injEq,and_comm])
  rw [chain,chain] at e
  change cond p v g - cond p v (fun i => (f i,g i)) = cond p f g - cond p f (fun i => (v i,g i))
  linarith only [e]

theorem ends {w : Ω → List A.L} {N n j : ℕ}
    (hw : ∀ x, (w x).length = N) (hn : n ≤ N) (hj : j ≤ (N-n)*A.d)
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1) :
    let g := label (A.side w n)
    let u := A.pre w n
    let v := A.tail w n
    levels p g (label u) (A.X w n + A.Y w n) j ≤ ent p v - cond p v u ∧
    levels p g (label u) (A.X w n) j ≤ loss p u (A.residue w) (A.residue u) := by
  intro g u v
  have fg (x y : Ω) (h : u x = u y) : g x = g y := Subtype.ext (A.side_eq w n x y h)
  constructor
  · let T := A.X w n + A.Y w n
    let r := fun x => (lo j (T x),g x)
    have rt (x y : Ω) (h : v x = v y) : lo j (T x) = lo j (T y) := by
      have code (a) : A.ball (v a) = A.endAt w n a % 3^((N-n)*A.d) := by
        obtain ⟨z,hz⟩ := (Classical.choose_spec (A.reach w n a)).2
        have e := A.ball_of_walk _ _ _ hz
        simpa only [v,tail,List.length_drop,hw,endAt] using e
      have q : A.endAt w n x ≡ A.endAt w n y [MOD 3^((N-n)*A.d)] := by
        unfold Nat.ModEq
        rw [← code,← code,h]
      have a (x) : T x = (A.endAt w n x : ℤ) := by simp [T,Y]
      rw [a,a,lo,lo,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_eq_natCast_iff]
      exact q.of_dvd (pow_dvd_pow 3 hj)
    have low := refineAny p hp u r (fun x => (v x,g x)) (by
      intro x y e
      exact Prod.ext (rt x y (congrArg Prod.fst e)) (Prod.mk.inj e).2)
    have e := sameCond p g (fun x => (u x,v x)) (fun x => (v x,u x))
      (by intro x y _; simp only [Prod.mk.injEq,and_comm])
    rw [chain,chain,sameCondOn p v (fun x => (u x,g x)) u (by
      intro x y
      rw [Prod.mk.injEq]
      exact ⟨And.left,fun h => ⟨h,fg _ _ h⟩⟩)] at e
    rw [levels_swap, sameCond p g (label u) u (by intro x y _; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩),
      sameCond p _ (label u) u (by intro x y _; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩)]
    change cond p u g - cond p u r ≤ _
    linarith only [e,low,cond_le p hp sp v g]
  · have small := refineAny p hp u (fun x => (lo j (A.X w n x),g x))
      (fun x => (A.residue w x,g x)) (by
        intro x y e
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
        exact Prod.ext ((A.x_digits hw hn j x y (congrArg Subtype.val e₂)).mpr
          (by rw [e₁])) e₂)
    have r := chain p g u (A.residue w)
    rw [sameCond p _ (fun x => (g x,u x)) u (fun x y _ =>
        ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext (fg x y h) h⟩),
      sameCondOn p u (fun x => (g x,A.residue w x)) (fun x => (A.residue w x,g x))
        (by intro x y; simp only [Prod.mk.injEq,and_comm])] at r
    have f := chain p g u (A.residue u)
    rw [sameCond p _ (fun x => (g x,u x)) u (fun x y _ =>
        ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext (fg x y h) h⟩),
      sameCondOn p u (fun x => (g x,A.residue u x)) g (by
        intro x y
        rw [Prod.mk.injEq]
        exact ⟨And.left, fun h => ⟨h,congrArg Prod.fst (congrArg Subtype.val h)⟩⟩)] at f
    have a := refineAny p hp g (A.residue u) (A.residue w) (by
      intro x y h
      unfold u
      rw [A.pre_res hw hn,A.pre_res hw hn,h])
    rw [levels_swap, sameCond p g (label u) u (by intro x y _; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩),
      sameCond p _ (label u) u (by intro x y _; exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩),loss]
    linarith only [small,r,f,a]

end
end FirstHit.Finite.Book
