import GrowthProof.Buffer
import GrowthProof.Projection
import GrowthProof.Decode
import GrowthProof.Harmonic

namespace FirstHit.Ternary.Source
open Real Finset Projection Window Words Filter FirstHit.Finite
open scoped Classical
noncomputable section

private theorem offset_join (x y : List ℕ) :
    offset (y++x) = 2^y.sum * offset x + 3^x.length * offset y := by
  induction y with
  | nil => simp [offset]
  | cons e y ih =>
    rw [List.cons_append,offset,List.length_append,ih,offset,List.sum_cons,pow_add,pow_add]
    ring

variable (P : Source)

private def assemble (r b m : ℕ) :
    P.Ω b × (P.Ω r × P.Ω m) ≃ P.Ω (r+b+m) :=
  let reorder : P.Ω b × (P.Ω r × P.Ω m) ≃ (P.Ω r × P.Ω b) × P.Ω m :=
    ⟨fun z => ((z.2.1,z.1),z.2.2),fun z => (z.1.2,z.1.1,z.2),fun _ => rfl,fun _ => rfl⟩
  reorder.trans ((Equiv.prodCongr (P.join r b) (Equiv.refl _)).trans (P.join (r+b) m))

private theorem assemble_eq {r b m : ℕ} (w : P.Ω b) (x : P.Ω r) (y : P.Ω m) :
    (2:ℤ)^(P.S x+P.S w) * P.Y (P.assemble r b m (w,x,y)) ≡
      (2^P.S w * P.C x + 3^(r+b)*P.Y y) + 3^r*P.C w [ZMOD 3^(r+b+m)] := by
  have e := P.shift (P.join r b (x,w)) y
  rw [P.S_join] at e
  have c : P.C (P.join r b (x,w)) = 2^P.S w*P.C x + 3^r*P.C w := by
    unfold C S
    rw [P.word_join,offset_join,P.len]
    push_cast; rfl
  rw [c,add_right_comm (2^P.S w * P.C x) (3^r*P.C w)] at e
  exact e

/-- Split into prefix, fixed-length mixing buffer and independent tail. -/
theorem factor {a b : ℕ} (mix : P.mixed (period a) b) (r t : ℕ) :
    P.J a (r+b+t) ≤ 1.0005 * (P.K r a (r+b+t) * P.J a t) := by
  let m := t+a+1
  let h := r+b+t
  let e := P.assemble r b m
  let p := P.prob r
  let q := P.prob m
  let g := side (P.total r) P.C h
  let d := P.context t (n := m)
  let V := fun y : P.Ω m => 3^(r+b) * P.Y y
  let c := fun z : P.Ω r × P.Ω m => (g z.1,d z.2)
  let W := fun z : P.Ω r × P.Ω m => p z.1 * q z.2
  let F := fun (s : ℕ) (z : P.Ω r × P.Ω m) => 2^s*P.C z.1 + V z.2
  let B := fun z : P.Ω b × (P.Ω r × P.Ω m) => (z.1,c z.2)
  let A := fun z : P.Ω b × (P.Ω r × P.Ω m) => P.prob b z.1 * W z.2
  have c0 (x y : P.Ω r) (t' : g x = g y) : (3:ℤ)^h ∣ P.C x-P.C y :=
    Int.modEq_iff_dvd.mp ((lo_iff _ _ _).mp (congrArg Prod.fst t')).symm
  have v0 (x y : P.Ω m) (t' : d x = d y) : (3:ℤ)^h ∣ V x-V y := by
    unfold V h
    rw [← mul_sub,pow_add]
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp ((P.same_context _ _).mp t').symm)
  have fact := rotation_bound P mix p (P.pos r) q (P.pos m) g d P.C V h c0 v0
  have red : E q d V (h+a) = P.J a t := by
    apply E_congr
    intro x y _
    unfold V h
    rw [← mul_sub,Nat.add_assoc (r+b) t a,k_scale]
  dsimp only at fact
  rw [red] at fact
  have step (w : P.Ω b) (x y : P.Ω r × P.Ω m) (ex : c x = c y) :
      (2:ℤ)^(P.S x.1+P.S w) * (P.Y (e (w,x))-P.Y (e (w,y))) ≡
      F (P.S w) x-F (P.S w) y [ZMOD 3^(h+a+1)] := by
    have eq : P.S x.1 = P.S y.1 := congrArg Subtype.val
      (congrArg Prod.snd (congrArg Prod.fst ex))
    have z := P.assemble_eq w y.1 y.2
    rw [← eq] at z
    rw [mul_sub,show h+a+1 = r+b+m by unfold h m; omega]
    simpa only [add_sub_add_right_eq_sub] using (P.assemble_eq w x.1 x.2).sub z
  have ref : ∀ x y, B x = B y → P.context h (e x) = P.context h (e y) := by
    rintro ⟨w,x⟩ ⟨w',y⟩ hx
    obtain ⟨ew,ex⟩ := Prod.mk.inj hx
    change w = w' at ew
    subst w'
    have z : (3:ℤ)^h ∣ F (P.S w) x - F (P.S w) y := by
      unfold F
      rw [add_sub_add_comm,← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_right (c0 _ _ (congrArg Prod.fst ex)) _)
        (v0 _ _ (congrArg Prod.snd ex))
    have u := (step w x y ex).of_dvd (pow_dvd_pow 3 (show h ≤ h+a+1 by omega))
    have co : IsCoprime ((3:ℤ)^h) ((2:ℤ)^(P.S x.1+P.S w)) :=
      (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow
    rw [P.same_context]
    exact (Int.modEq_iff_dvd.mpr (co.dvd_of_dvd_mul_left (u.dvd_iff.mpr z))).symm
  have pe : P.prob (r+b+m) ∘ e = A := by
    funext z
    change P.prob _ (P.join (r+b) m (P.join r b (z.2.1,z.1),z.2.2)) = _
    rw [P.prob_join,P.prob_join]
    unfold A W p q
    ring
  have eq (w : P.Ω b) : E W c (fun x => P.Y (e (w,x))) (h+a) =
      E W c (F (P.S w)) (h+a) := by
    apply E_congr
    intro x y ex
    rw [← k_unit (h+a) (P.S x.1+P.S w)]
    exact k_congr (step w x y ex)
  unfold J
  rw [show r+b+t+a+1 = r+b+m by unfold m; omega]
  change E (P.prob (r+b+m)) (P.context h) P.Y (h+a) ≤ _
  rw [E_equiv _ e,pe]
  refine (E_refine A (fun z => mul_pos (P.pos _ _) (mul_pos (P.pos _ _) (P.pos _ _)))
    _ B ref _ _).trans ?_
  erw [E_split (P.prob b) (P.pos b) W c (fun w x => P.Y (e (w,x)))]
  simp_rw [eq]
  exact fact

theorem J_sum (hM : period 9999 ≤ P.M) : Summable (P.J 9999) := by
  obtain ⟨b,hb⟩ := P.buffer _ (period_pos 9999) hM
  apply Decay.summable _ (P.J_pos _) (P.J_anti _)
  filter_upwards [eventually_ge_atTop b,P.budget b] with q hq bd
  generalize (9999:ℕ) = a at hb bd ⊢
  have hn : 1000*q-b+b = 1000*q := by omega
  calc
    _ ≤ ∑ t ∈ range (2400*q), 1.0005 * P.K (1000*q-b) a (1000*q+t) := by
      apply sum_le_sum
      intro t _
      have pos : 0 ≤ P.K (1000*q-b) a (1000*q+t) := E_pos _ (P.pos _) _ _ _
      rcases (P.J_pos a t).eq_or_lt with e|e
      · rw [← e,div_zero]
        positivity
      apply (div_le_iff₀ e).mpr
      simpa only [hn,mul_assoc] using P.factor hb (1000*q-b) t
    _ ≤ _ := by rw [← mul_sum]; linarith only [bd,Nat.cast_nonneg (α := ℝ) q]

end
end FirstHit.Ternary.Source
