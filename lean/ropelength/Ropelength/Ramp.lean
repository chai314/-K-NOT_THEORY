/- The field `cno` is moved, through fields that are never tangent to the lift, to a field that equals `nor` except on one short window,
where it makes all the turns. -/
import Ropelength.GoodCells
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

/-- `E` is orthogonal to a good direction -/
def Trans (g : ℝ → E3) (x : ℝ) (E : E3) : Prop := E ≠ 0 ∧ ∃ l, Good g x l ∧ ⟪l, E⟫ = 0

theorem trans_per {P : ℝ} (P0 : 0 < P) {g E : ℝ → E3} (per : Function.Periodic g P) (pE : Function.Periodic E P)
    (h : ∀ x ∈ Icc 0 P, Trans g x (E x)) : ∀ x, Trans g x (E x) := fun x => by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
  rw [zsmul_eq_mul, zero_add] at hm
  obtain ⟨n0, l, a, b⟩ := h _ (Ico_subset_Icc_self hm)
  have e : E (x + m * P) = E x := pE.int_mul m x
  rw [e] at n0 b
  refine ⟨n0, l, ?_, b⟩
  have := a.per (P := -(m * P)) (per.int_mul m).neg
  rwa [add_neg_cancel_right] at this

/-- the ramp from 0 to 1 on `[α, α + 1/2]` -/
noncomputable def ramp (α x : ℝ) : ℝ := max 0 (min 1 (2 * (x - α)))
theorem ramp_cont (α : ℝ) : Continuous (ramp α) := by unfold ramp; fun_prop
theorem ramp_lo {α x : ℝ} (h : x ≤ α) : ramp α x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
theorem ramp_hi {α x : ℝ} (h : α + 1/2 ≤ x) : ramp α x = 1 := by unfold ramp; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one
theorem ramp_mid {α x : ℝ} (h : x ∈ Icc α (α + 1/2)) : ramp α x = 2 * (x - α) := by
  unfold ramp; rw [min_eq_right (by linarith [h.2])]; exact max_eq_right (by linarith [h.1])

namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s) {e1 e2 v : E3}

set_option maxHeartbeats 1600000 in
theorem to_ramp (F : Frame e1 e2 v) (i) (rg : ∃ a', Curve (D.P i) (D.fam e1 e2 v 1 i) a') {Φ : ℝ → ℝ} (cΦ : ContinuousOn Φ (Icc 0 (D.P i : ℝ))) {W : ℤ}
    (s0 : sin (Φ 0) = 0) (tot : Φ (D.P i) = Φ 0 + 2 * π * W) (A : ∀ x ∈ Icc 0 (D.P i : ℝ), D.Ang e1 e2 v i x (Φ x))
    {α : ℝ} (α0 : 0 < α) (α1 : α + 1/2 < D.P i) (nc : ∃ y, D.fam e1 e2 v 1 i y ≠ D.fam e1 e2 v 1 i 0) {w : ℝ → E3} (cw : Continuous w) (pw : Function.Periodic w (D.P i))
    (hw : W ≠ 0 → ∀ x ∈ Ioo α (α + 1/2), ∃ (A B : ℝ) (T : ℝ → E3), x ∈ Ioo A B ∧ (∀ y ∈ Ioo A B, HasDerivAt (D.fam e1 e2 v 1 i) (T y) y) ∧ ContinuousAt T x ∧
      0 < det3 (T x) (D.nor e1 e2 v i x) (w x)) :
    ∃ C S : ℝ → ℝ, Continuous C ∧ Continuous S ∧ Function.Periodic C (D.P i) ∧ Function.Periodic S (D.P i) ∧
      (∀ x ∈ Icc 0 (D.P i : ℝ), C x = cos (2 * π * W * ramp α x) ∧ S x = sin (2 * π * W * ramp α x)) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), (∃ b', Curve (D.P i) (fun x => D.fam e1 e2 v 1 i x + ε • D.cno e1 e2 v i x) b') →
        (∃ b', Curve (D.P i) (fun x => D.fam e1 e2 v 1 i x + ε • (C x • D.nor e1 e2 v i x + S x • w x)) b') →
        gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.cno e1 e2 v i x)
          = gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • (C x • D.nor e1 e2 v i x + S x • w x)) := by
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  set P : ℝ := ((D.P i : ℕ) : ℝ) with hP
  set g := D.fam e1 e2 v 1 i with hg
  set ν := D.nor e1 e2 v i with hν
  have cg : Continuous g := D.cont_one i
  have per : Function.Periodic g P := D.fam_per 1 i
  have cν : Continuous ν := D.cont_nor i
  have pν : Function.Periodic ν P := D.per_nor i
  have cn : Continuous (D.cno e1 e2 v i) := D.cont_cno i
  have pn : Function.Periodic (D.cno e1 e2 v i) P := D.per_cno i
  have n0 : ∀ x, ν x ≠ 0 := D.nor_ne F i
  have simple : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x := fun x y e => (D.fam_simple F ⟨zero_le_one, le_rfl⟩ i i x y e).2
  obtain ⟨l, cl, pl, hl⟩ := exists_direction P0 cg per cν pν n0 (D.good F i)
  set m : ℝ → E3 := fun x => cross (l x) (ν x) with hm
  have cm : Continuous m := by
    have a := fun j : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cl
    have b := fun j : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cν
    simp only [hm, cross_coord]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
    · exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
    · exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))
  have pm : Function.Periodic m P := fun x => by simp only [hm]; rw [pl, pν]
  have lm : ∀ x, ⟪l x, m x⟫ = 0 := fun x => by
    simp only [hm, cross_coord, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have νm : ∀ x, ⟪ν x, m x⟫ = 0 := fun x => by
    simp only [hm, cross_coord, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  -- a field in the plane of `ν` and `m`
  have plane : ∀ x a b : ℝ, b * ‖m x‖ ≠ 0 ∨ a ≠ 0 → Trans g x (a • ν x + b • m x) := fun x a b h => by
    refine ⟨fun e => ?_, l x, (hl x).1, by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (hl x).2, lm]; ring⟩
    have e1 : ⟪a • ν x + b • m x, ν x⟫ = 0 := by rw [e, inner_zero_left]
    have e2 : ⟪a • ν x + b • m x, m x⟫ = 0 := by rw [e, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (ν x) (m x), νm, mul_zero, add_zero] at e1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, νm, mul_zero, zero_add, real_inner_self_eq_norm_sq] at e2
    rcases h with h | h
    · refine h ?_
      have : (b * ‖m x‖) * ‖m x‖ = 0 := by linarith
      rcases mul_eq_zero.1 this with k | k
      · exact k
      · rw [k, mul_zero]
    · exact mul_ne_zero h (inner_self_ne_zero.2 (n0 x) : ⟪ν x, ν x⟫ ≠ 0) (by simpa using e1)
  have posm : ∀ {x A B : ℝ} {T : ℝ → E3} {μ : E3}, x ∈ Ioo A B → (∀ y ∈ Ioo A B, HasDerivAt g (T y) y) → 0 < det3 (T x) (ν x) μ → 0 < det3 (T x) (ν x) (m x) := fun {x A B T μ} hx d p => by
    simp only [hm]; rw [det_cross (hl x).2]
    refine mul_pos ((hl x).1.pos cg (d x hx) fun e => ?_) (by have := norm_pos_iff.2 (n0 x); positivity)
    rw [e] at p; simp [det3_coord] at p
  have l0 : ∀ x, l x ≠ 0 := fun x => by
    obtain ⟨y, hy⟩ := nc
    obtain ⟨y', hy'⟩ : ∃ y', g y' ≠ g x := by
      by_contra k; push_neg at k; exact hy ((k y).trans (k 0).symm)
    obtain ⟨k, hk⟩ := exists_int_gt ((x - y') / P)
    rw [div_lt_iff₀ P0] at hk
    exact good_ne cg (x := x) (y := y' + k * P) (by linarith) (by rwa [per.int_mul k y']) (hl x).1
  have m0 : ∀ x, ‖m x‖ ≠ 0 := fun x h => by
    have := det_cross (T := l x) (hl x).2
    change det3 (l x) (ν x) (m x) = _ at this
    rw [norm_eq_zero.1 h] at this
    have z : det3 (l x) (ν x) 0 = 0 := by simp [det3_coord]
    rw [z, real_inner_self_eq_norm_sq] at this
    have a := norm_pos_iff.2 (n0 x)
    have b := norm_pos_iff.2 (l0 x)
    have : 0 < ‖l x‖^2 * ‖ν x‖^2 := by positivity
    linarith
  have plane' : ∀ x a b : ℝ, a^2 + b^2 = 1 → Trans g x (a • ν x + b • m x) := fun x a b h => plane x a b (by
    by_cases k : a = 0
    · left; refine mul_ne_zero (fun e => ?_) (m0 x); rw [k, e] at h; norm_num at h
    · exact Or.inr k)
  set Θ : ℝ → ℝ := fun x => 2 * π * W * ramp α x with hΘ
  have cΘ : Continuous Θ := continuous_const.mul (ramp_cont α)
  have Θ0 : Θ 0 = 0 := by simp only [hΘ]; rw [ramp_lo α0.le, mul_zero]
  have ΘP : Θ P = W * (2 * π) := by simp only [hΘ]; rw [ramp_hi α1.le]; ring
  have cf : ContinuousOn Θ (Icc 0 P) := cΘ.continuousOn
  have tot' : Φ P = Φ 0 + W * (2 * π) := by rw [tot]; ring
  obtain ⟨C, cC, pC, eC⟩ := perExt P0 (f := fun x => cos (Θ x)) (continuous_cos.comp_continuousOn cf) (by beta_reduce; rw [Θ0, ΘP, cos_int_mul_two_pi, cos_zero])
  obtain ⟨S, cS, pS, eS⟩ := perExt P0 (f := fun x => sin (Θ x)) (continuous_sin.comp_continuousOn cf) (by
    beta_reduce; rw [Θ0, ΘP, show (W:ℝ) * (2 * π) = 0 + W * (2 * π) by ring, sin_add_int_mul_two_pi])
  obtain ⟨C1, cC1, pC1, eC1⟩ := perExt P0 (f := fun x => cos (Φ x)) (continuous_cos.comp_continuousOn cΦ) (by beta_reduce; rw [tot', cos_add_int_mul_two_pi])
  obtain ⟨S1, cS1, pS1, eS1⟩ := perExt P0 (f := fun x => sin (Φ x)) (continuous_sin.comp_continuousOn cΦ) (by beta_reduce; rw [tot', sin_add_int_mul_two_pi])
  obtain ⟨Z, cZ, pZ, eZ⟩ := perExt P0 (f := fun x => Φ x - Θ x) (cΦ.sub cf) (by beta_reduce; rw [tot', ΘP, Θ0]; ring)
  refine ⟨C, S, cC, cS, pC, pS, fun x hx => ⟨eC x hx, eS x hx⟩, ?_⟩
  let E1 : ℝ → ℝ → E3 := fun t x => (1 - t) • D.cno e1 e2 v i x + t • (C1 x • ν x + S1 x • m x)
  let E2 : ℝ → ℝ → E3 := fun t x => (C1 x * cos (t * Z x) + S1 x * sin (t * Z x)) • ν x + (S1 x * cos (t * Z x) - C1 x * sin (t * Z x)) • m x
  let E3' : ℝ → ℝ → E3 := fun t x => C x • ν x + S x • ((1 - t) • m x + t • w x)
  have t1 : ∀ t ∈ I01, ∀ x, Trans g x (E1 t x) := fun t ht => trans_per P0 per (fun x => by simp only [E1]; rw [pn, pC1, pS1, pν, pm]) fun x hx => by
    simp only [E1]; rw [eC1 x hx, eS1 x hx]
    beta_reduce
    rcases A x hx with ⟨h1, h2⟩ | ⟨a, b, T, μ, r, hab, d, cT, dp, h2⟩
    · rw [h2, h1]
      have : (1 - t) • cos (Φ x) • ν x + t • (cos (Φ x) • ν x + (0:ℝ) • m x) = cos (Φ x) • ν x + (0:ℝ) • m x := by module
      rw [this]
      exact plane' x _ _ (by have := sin_sq_add_cos_sq (Φ x); rw [h1] at this; linarith)
    · rw [h2]
      have : (1 - t) • (cos (Φ x) • ν x + sin (Φ x) • μ + r • T x) + t • (cos (Φ x) • ν x + sin (Φ x) • m x)
          = cos (Φ x) • ν x + sin (Φ x) • ((1 - t) • μ + t • m x) + ((1 - t) * r) • T x := by module
      rw [this]
      have dm := posm hab d dp
      have pos : 0 < det3 (T x) (ν x) ((1 - t) • μ + t • m x) := by
        have : det3 (T x) (ν x) ((1 - t) • μ + t • m x) = (1 - t) * det3 (T x) (ν x) μ + t * det3 (T x) (ν x) (m x) := by
          simp only [det3_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]
        rcases ht.1.eq_or_lt with e | e
        · rw [← e]; simpa using dp
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) dp.le) (mul_pos e dm)
      obtain ⟨z, hz⟩ := det_turn (r := (1 - t) * r) (cos_sq_add_sin_sq (Φ x)) pos
      exact good_of_det hab d cT hz
  have t2 : ∀ t ∈ I01, ∀ x, Trans g x (E2 t x) := fun t _ => trans_per P0 per (fun x => by simp only [E2]; rw [pC1, pS1, pZ, pν, pm]) fun x hx => by
    simp only [E2]; rw [eC1 x hx, eS1 x hx]
    exact plane' x _ _ (by
      have a := sin_sq_add_cos_sq (Φ x)
      have b := sin_sq_add_cos_sq (t * Z x)
      linear_combination a * (sin (t * Z x)^2 + cos (t * Z x)^2) + b)
  have t3 : ∀ t ∈ I01, ∀ x, Trans g x (E3' t x) := fun t ht => trans_per P0 per (fun x => by simp only [E3']; rw [pC, pS, pν, pm, pw]) fun x hx => by
    simp only [E3']; rw [eC x hx, eS x hx]
    beta_reduce
    by_cases z : sin (Θ x) = 0
    · rw [z, zero_smul, ← zero_smul ℝ (m x)]
      exact plane' x _ _ (by have := sin_sq_add_cos_sq (Θ x); rw [z] at this; linarith)
    · have W0 : W ≠ 0 := fun e => z (by simp only [hΘ]; rw [e]; simp)
      have x1 : x ∈ Ioo α (α + 1/2) := by
        constructor
        · by_contra k; push_neg at k; exact z (by simp only [hΘ]; rw [ramp_lo k]; simp)
        · by_contra k; push_neg at k; exact z (by
            simp only [hΘ]; rw [ramp_hi k, show 2 * π * (W:ℝ) * 1 = 0 + W * (2 * π) by ring, sin_add_int_mul_two_pi, sin_zero])
      obtain ⟨a, b, T, hab, d, cT, dp⟩ := hw W0 x x1
      have dm := posm hab d dp
      have pos : 0 < det3 (T x) (ν x) ((1 - t) • m x + t • w x) := by
        have : det3 (T x) (ν x) ((1 - t) • m x + t • w x) = (1 - t) * det3 (T x) (ν x) (m x) + t * det3 (T x) (ν x) (w x) := by
          simp only [det3_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]
        rcases ht.1.eq_or_lt with e | e
        · rw [← e]; simpa using dm
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) dm.le) (mul_pos e dp)
      obtain ⟨z, hz⟩ := det_turn (r := 0) (cos_sq_add_sin_sq (Θ x)) pos
      rw [zero_smul, add_zero] at hz
      exact good_of_det hab d cT hz
  have x2 : Continuous fun q : ℝ × ℝ => q.2 := continuous_snd
  have k1 : Continuous fun q : ℝ × ℝ => E1 q.1 q.2 :=
    ((continuous_const.sub continuous_fst).smul (cn.comp x2)).add (continuous_fst.smul (((cC1.comp x2).smul (cν.comp x2)).add ((cS1.comp x2).smul (cm.comp x2))))
  have tz : Continuous fun q : ℝ × ℝ => q.1 * Z q.2 := continuous_fst.mul (cZ.comp x2)
  have k2 : Continuous fun q : ℝ × ℝ => E2 q.1 q.2 :=
    ((((cC1.comp x2).mul (continuous_cos.comp tz)).add ((cS1.comp x2).mul (continuous_sin.comp tz))).smul (cν.comp x2)).add
      ((((cS1.comp x2).mul (continuous_cos.comp tz)).sub ((cC1.comp x2).mul (continuous_sin.comp tz))).smul (cm.comp x2))
  have k3 : Continuous fun q : ℝ × ℝ => E3' q.1 q.2 :=
    ((cC.comp x2).smul (cν.comp x2)).add ((cS.comp x2).smul (((continuous_const.sub continuous_fst).smul (cm.comp x2)).add (continuous_fst.smul (cw.comp x2))))
  have j1 : ∀ x, E1 1 x = E2 0 x := fun x => by simp [E1, E2]
  have j2 : ∀ x, E2 1 x = E3' 0 x := by
    have a : ∀ x, C x = C1 x * cos (1 * Z x) + S1 x * sin (1 * Z x) ∧ S x = S1 x * cos (1 * Z x) - C1 x * sin (1 * Z x) := fun x => by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
      rw [zsmul_eq_mul, zero_add] at hk
      rw [← pC.int_mul k x, ← pS.int_mul k x, ← pC1.int_mul k x, ← pS1.int_mul k x, ← pZ.int_mul k x]
      set y := x + k * P
      have hy := Ico_subset_Icc_self hk
      rw [eC y hy, eS y hy, eC1 y hy, eS1 y hy, eZ y hy]
      have e : Θ y = Φ y - (Φ y - Θ y) := by ring
      constructor
      · rw [one_mul, ← cos_sub, ← e]
      · rw [one_mul, mul_comm (cos (Φ y)) (sin _), mul_comm (sin (Φ y))]; conv_lhs => rw [e, sin_sub]
        ring
    intro x; simp only [E2, E3']; rw [(a x).1, (a x).2]; simp
  obtain ⟨E, cE, pE, tE, s1, s2⟩ := concat3 (P := P) (G := Trans g) k1 k2 k3 (fun t x => by simp only [E1]; rw [pn, pC1, pS1, pν, pm])
    (fun t x => by simp only [E2]; rw [pC1, pS1, pZ, pν, pm]) (fun t x => by simp only [E3']; rw [pC, pS, pν, pm, pw]) j1 j2 t1 t2 t3
  have b1 : ∀ x, E 0 x = D.cno e1 e2 v i x := fun x => by rw [s1]; simp [E1]
  have b2 : ∀ x, E 1 x = C x • ν x + S x • w x := fun x => by rw [s2]; simp [E3']
  have := push_gauss P0 cg per rg simple cE pE tE
  simp only [b1, b2] at this
  exact this
end Cells
end Ropelength
