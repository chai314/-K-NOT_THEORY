/- Short arcs (Lemma 3.1 of ropelength.tex).
`T` is the unit tangent of an arc with curvature at most 1: the angle between `T u` and `T w` is at most `|u - w|`,
which for `|u - w| ≤ π` says that their inner product is at least `cos (u - w)`. -/
import Mathlib
open Real MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace Ropelength
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem inner_chord_ge (T : ℝ → E) (hT : Continuous T) (s u : ℝ) (hs : 0 ≤ s)
    (hc : ∀ w ∈ Set.Icc 0 s, cos (u - w) ≤ ⟪T u, T w⟫) :
    sin u + sin (s - u) ≤ ⟪T u, ∫ w in (0:ℝ)..s, T w⟫ := by
  have h1 : ⟪T u, ∫ w in (0:ℝ)..s, T w⟫ = ∫ w in (0:ℝ)..s, ⟪T u, T w⟫ := by
    have := (innerSL ℝ (T u)).intervalIntegral_comp_comm (hT.intervalIntegrable (μ := volume) 0 s)
    simpa using this.symm
  have h2 : ∫ w in (0:ℝ)..s, cos (u - w) = sin u + sin (s - u) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => cos x) u, integral_cos, sub_zero,
      ← neg_sub s u, sin_neg]; ring
  rw [h1, ← h2]
  exact integral_mono_on hs (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hc

/-- An arc of length less than `π` runs strictly upwards in the direction of its chord. -/
theorem arc_monotone (T : ℝ → E) (hT : Continuous T) (s u : ℝ) (hs : 0 < s) (hπ : s < π)
    (hu : u ∈ Set.Icc 0 s) (hc : ∀ w ∈ Set.Icc 0 s, cos (u - w) ≤ ⟪T u, T w⟫) :
    0 < ⟪T u, ∫ w in (0:ℝ)..s, T w⟫ := by
  refine lt_of_lt_of_le ?_ (inner_chord_ge T hT s u hs.le hc)
  obtain ⟨h0, h1⟩ := hu
  rcases h0.eq_or_lt with h | h
  · subst h; simpa using sin_pos_of_pos_of_lt_pi hs hπ
  · have := sin_pos_of_pos_of_lt_pi h (h1.trans_lt hπ)
    have := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h1) (by linarith)
    linarith

/-- An arc of length `π` has end points at distance at least 2. -/
theorem two_le_chord (T : ℝ → E) (hT : Continuous T) (hn : ‖T (π/2)‖ = 1)
    (hc : ∀ w ∈ Set.Icc 0 π, cos (π/2 - w) ≤ ⟪T (π/2), T w⟫) :
    2 ≤ ‖∫ w in (0:ℝ)..π, T w‖ := by
  have h := inner_chord_ge T hT π (π/2) pi_pos.le hc
  have h2 := real_inner_le_norm (T (π/2)) (∫ w in (0:ℝ)..π, T w)
  have h3 : π - π/2 = π/2 := by ring
  rw [h3, sin_pi_div_two] at h
  rw [hn] at h2; linarith
end Ropelength
