/- The family of push-offs that make more and more turns on a window. -/
import Ropelength.LocalTurn
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

variable (g g' ν ν' w w' : ℝ → E3) (α κ ε : ℝ)
noncomputable def tB (t y : ℝ) : E3 := g (α + y) + ε • (cos (κ * t * y) • ν (α + y) + sin (κ * t * y) • w (α + y))
noncomputable def tBy (t y : ℝ) : E3 := g' (α + y) + ε • ((cos (κ * t * y) • ν' (α + y) + (-sin (κ * t * y) * (κ * t)) • ν (α + y))
  + (sin (κ * t * y) • w' (α + y) + (cos (κ * t * y) * (κ * t)) • w (α + y)))
noncomputable def tBt (t y : ℝ) : E3 := ε • ((-sin (κ * t * y) * (κ * y)) • ν (α + y) + (cos (κ * t * y) * (κ * y)) • w (α + y))
noncomputable def tBty (t y : ℝ) : E3 := ε • (((-sin (κ * t * y) * (κ * y)) • ν' (α + y) + (-(cos (κ * t * y) * (κ * y)) * (κ * t) + -sin (κ * t * y) * κ) • ν (α + y))
  + ((cos (κ * t * y) * (κ * y)) • w' (α + y) + (-sin (κ * t * y) * (κ * y) * (κ * t) + cos (κ * t * y) * κ) • w (α + y)))

variable {g g' ν ν' w w' α κ ε}
theorem moving_turn {P Q : ℝ} (Q0 : 0 < Q) (hg : Curve P g g') (hν : Curve P ν ν') (hw : Curve P w w') (nν : ∀ x, ‖ν x‖ ≤ 1) (nw : ∀ x, ‖w x‖ ≤ 1) :
    Moving Q (tB g ν w α κ ε) (tBy g' ν ν' w w' α κ ε) (tBt ν w α κ ε) (tBty ν ν' w w' α κ ε) := by
  obtain ⟨G, G0, bg⟩ := hg.bdd
  obtain ⟨N, N0, bν⟩ := hν.bdd
  obtain ⟨U, U0, bw⟩ := hw.bdd
  obtain ⟨S1, c1, d1⟩ := hg.der
  obtain ⟨S2, c2, d2⟩ := hν.der
  obtain ⟨S3, c3, d3⟩ := hw.der
  have sh : Measurable fun q : ℝ × ℝ => α + q.2 := measurable_const.add measurable_snd
  have mg := hg.cont.measurable.comp sh
  have mν := hν.cont.measurable.comp sh
  have mw := hw.cont.measurable.comp sh
  have mg' := hg.meas.comp sh
  have mν' := hν.meas.comp sh
  have mw' := hw.meas.comp sh
  have mc : Measurable fun q : ℝ × ℝ => cos (κ * q.1 * q.2) := by fun_prop
  have ms : Measurable fun q : ℝ × ℝ => sin (κ * q.1 * q.2) := by fun_prop
  have mt : Measurable fun q : ℝ × ℝ => κ * q.1 := by fun_prop
  have my : Measurable fun q : ℝ × ℝ => κ * q.2 := by fun_prop
  have cs : Continuous fun y : ℝ => α + y := by fun_prop
  have cν := hν.cont.comp cs
  have cw := hw.cont.comp cs
  have b1 : ∀ (r : ℝ) (E : E3) {R K : ℝ}, |r| ≤ R → ‖E‖ ≤ K → ‖r • E‖ ≤ R * K := fun r E R K h1 h2 => by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul h1 h2 (norm_nonneg _) ((abs_nonneg _).trans h1)
  have sb : ∀ (x r : ℝ) {R : ℝ}, |r| ≤ R → |-sin x * r| ≤ R := fun x r R h => by
    rw [abs_mul, abs_neg]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one x)).trans h
  have cb : ∀ (x r : ℝ) {R : ℝ}, |r| ≤ R → |cos x * r| ≤ R := fun x r R h => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x)).trans h
  have K0 := abs_nonneg κ
  exact
  { mB := mg.add ((mc.smul mν).add (ms.smul mw) |>.const_smul ε)
    my := mg'.add (((mc.smul mν').add ((ms.neg.mul mt).smul mν)).add ((ms.smul mw').add ((mc.mul mt).smul mw)) |>.const_smul ε)
    mt := (((ms.neg.mul my).smul mν).add ((mc.mul my).smul mw)).const_smul ε
    mty := ((((ms.neg.mul my).smul mν').add ((((mc.mul my).neg.mul mt).add (ms.neg.mul measurable_const)).smul mν)).add
      (((mc.mul my).smul mw').add ((((ms.neg.mul my).mul mt).add (mc.mul measurable_const)).smul mw))).const_smul ε
    bd := by
      refine ⟨G + |ε| * ((1 * N + |κ| * 1) + (1 * U + |κ| * 1)) + |ε| * (|κ| * Q * 1 + |κ| * Q * 1)
        + |ε| * ((|κ| * Q * N + (|κ| * Q * |κ| + |κ|) * 1) + (|κ| * Q * U + (|κ| * Q * |κ| + |κ|) * 1)), by positivity, fun t ht y hy => ?_⟩
      have kt : |κ * t| ≤ |κ| := by rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right K0 ht.2
      have ky : |κ * y| ≤ |κ| * Q := by rw [abs_mul, abs_of_nonneg hy.1]; exact mul_le_mul_of_nonneg_left hy.2 K0
      have KQ : 0 ≤ |κ| * Q := by positivity
      have p1 : 0 ≤ |ε| * ((1 * N + |κ| * 1) + (1 * U + |κ| * 1)) := by positivity
      have p2 : 0 ≤ |ε| * (|κ| * Q * 1 + |κ| * Q * 1) := by positivity
      have p3 : 0 ≤ |ε| * ((|κ| * Q * N + (|κ| * Q * |κ| + |κ|) * 1) + (|κ| * Q * U + (|κ| * Q * |κ| + |κ|) * 1)) := by positivity
      have two : ∀ r1 r2 : ℝ, |r1| ≤ |κ| * Q * |κ| → |r2| ≤ |κ| → |r1 + r2| ≤ |κ| * Q * |κ| + |κ| := fun r1 r2 h1 h2 => (abs_add_le _ _).trans (add_le_add h1 h2)
      have pr : ∀ r1 r2 : ℝ, |r1| ≤ |κ| * Q → |r2| ≤ |κ| → |r1 * r2| ≤ |κ| * Q * |κ| := fun r1 r2 h1 h2 => by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) KQ
      have four : ∀ (A B C D : E3) {a b c d : ℝ}, ‖A‖ ≤ a → ‖B‖ ≤ b → ‖C‖ ≤ c → ‖D‖ ≤ d → ‖ε • ((A + B) + (C + D))‖ ≤ |ε| * ((a + b) + (c + d)) := fun A B C D a b c d h1 h2 h3 h4 => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) ((norm_add_le _ _).trans (add_le_add h3 h4)))) (abs_nonneg _)
      refine ⟨?_, ?_, ?_⟩
      · have := four _ _ _ _ (b1 (cos (κ * t * y)) (ν' (α+y)) (abs_cos_le_one _) (bν _)) (b1 (-sin (κ * t * y) * (κ * t)) (ν (α+y)) (sb _ _ kt) (nν _))
          (b1 (sin (κ * t * y)) (w' (α+y)) (abs_sin_le_one _) (bw _)) (b1 (cos (κ * t * y) * (κ * t)) (w (α+y)) (cb _ _ kt) (nw _))
        unfold tBy; linarith [norm_add_le (g' (α + y)) (ε • ((cos (κ * t * y) • ν' (α + y) + (-sin (κ * t * y) * (κ * t)) • ν (α + y))
          + (sin (κ * t * y) • w' (α + y) + (cos (κ * t * y) * (κ * t)) • w (α + y)))), bg (α+y)]
      · have : ‖tBt ν w α κ ε t y‖ ≤ |ε| * (|κ| * Q * 1 + |κ| * Q * 1) := by
          unfold tBt; rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (b1 _ _ (sb _ _ ky) (nν _)) (b1 _ _ (cb _ _ ky) (nw _)))) (abs_nonneg _)
        linarith
      · have := four _ _ _ _ (b1 (-sin (κ * t * y) * (κ * y)) (ν' (α+y)) (sb _ _ ky) (bν _))
          (b1 (-(cos (κ * t * y) * (κ * y)) * (κ * t) + -sin (κ * t * y) * κ) (ν (α+y)) (two _ _ (pr _ _ (by rw [abs_neg]; exact cb _ _ ky) kt) (sb _ _ le_rfl)) (nν _))
          (b1 (cos (κ * t * y) * (κ * y)) (w' (α+y)) (cb _ _ ky) (bw _))
          (b1 (-sin (κ * t * y) * (κ * y) * (κ * t) + cos (κ * t * y) * κ) (w (α+y)) (two _ _ (pr _ _ (sb _ _ ky) kt) (cb _ _ le_rfl)) (nw _))
        unfold tBty; linarith
    cy := fun t => (hg.cont.comp cs).add ((((by fun_prop : Continuous fun y => cos (κ * t * y)).smul cν).add ((by fun_prop : Continuous fun y => sin (κ * t * y)).smul cw)).const_smul ε)
    cty := fun t => (((by fun_prop : Continuous fun y => -sin (κ * t * y) * (κ * y)).smul cν).add ((by fun_prop : Continuous fun y => cos (κ * t * y) * (κ * y)).smul cw)).const_smul ε
    dt := fun y t => by
      have a : HasDerivAt (fun t => κ * t * y) (κ * y) t := by simpa using ((hasDerivAt_id t).const_mul κ).mul_const y
      exact (((a.cos.smul_const (ν (α+y))).add (a.sin.smul_const (w (α+y)))).const_smul ε).const_add (g (α+y))
    dyt := fun y t => by
      have a : HasDerivAt (fun t => κ * t * y) (κ * y) t := by simpa using ((hasDerivAt_id t).const_mul κ).mul_const y
      have b : HasDerivAt (fun t => κ * t) κ t := by simpa using (hasDerivAt_id t).const_mul κ
      have := ((((a.cos.smul_const (ν' (α+y))).add ((a.sin.neg.mul b).smul_const (ν (α+y)))).add
        ((a.sin.smul_const (w' (α+y))).add ((a.cos.mul b).smul_const (w (α+y))))).const_smul ε).const_add (g' (α+y))
      refine this.congr_deriv ?_
      unfold tBty; congr 1 <;> module
    dy := ⟨(fun y => α + y) ⁻¹' (S1 ∪ S2 ∪ S3), ((c1.union c2).union c3).preimage (add_right_injective α), fun y hy t => by
      have a : HasDerivAt (fun y => κ * t * y) (κ * t) y := by simpa using (hasDerivAt_id y).const_mul (κ * t)
      have b : HasDerivAt (fun y => κ * y) κ y := by simpa using (hasDerivAt_id y).const_mul κ
      have e1 := (d1 _ fun h => hy (Or.inl (Or.inl h))).comp_const_add α y
      have e2 := (d2 _ fun h => hy (Or.inl (Or.inr h))).comp_const_add α y
      have e3 := (d3 _ fun h => hy (Or.inr h)).comp_const_add α y
      constructor
      · exact e1.add (((a.cos.smul e2).add (a.sin.smul e3)).const_smul ε)
      · refine ((((a.sin.neg.mul b).smul e2).add ((a.cos.mul b).smul e3)).const_smul ε).congr_deriv ?_
        unfold tBty; simp only [Pi.mul_apply, Pi.neg_apply]; congr 1; module⟩ }
end Ropelength
