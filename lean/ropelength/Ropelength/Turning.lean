/- Turning of a plane curve (A2 of PLAN.md) and the norm inequality (A4). -/
import Mathlib
open Real Set MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Ropelength

/-- the rate of turning, in radians, of a curve `u` without zeros with derivative `u'` -/
noncomputable def turnRate (u u' : ℂ) : ℝ := (conj u * u').im / ‖u‖^2

/-- The integral of the turning rate is the change of the argument. -/
theorem turning (u u' : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u')
    (h0 : ∀ x, u x ≠ 0) :
    u b = (‖u b‖ / ‖u a‖ : ℝ) * Complex.exp ((∫ x in a..b, turnRate (u x) (u' x) : ℝ) * Complex.I) * u a := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have n0 : ∀ x, ‖u x‖^2 ≠ 0 := fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 x))
  have ct : Continuous fun x => turnRate (u x) (u' x) := by
    unfold turnRate
    exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp cu).mul hc)).div (cu.norm.pow 2) n0
  set Θ : ℝ → ℝ := fun x => ∫ y in a..x, turnRate (u y) (u' y) with hΘ
  have dΘ : ∀ x, HasDerivAt Θ (turnRate (u x) (u' x)) x := fun x =>
    integral_hasDerivAt_right (ct.intervalIntegrable _ _) (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt
  -- `q = u e^{-iΘ}/‖u‖` is constant
  set q : ℝ → ℂ := fun x => u x * Complex.exp (-(Θ x * Complex.I)) * ((‖u x‖)⁻¹ : ℝ) with hq
  have dq : ∀ x, HasDerivAt q 0 x := by
    intro x
    have m : ‖u x‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
    have dn : HasDerivAt (fun y => ‖u y‖) ((conj (u x) * u' x).re / ‖u x‖) x := by
      have s := ((hu x).norm_sq).sqrt (n0 x)
      have e : (fun y => √(‖u y‖^2)) = fun y => ‖u y‖ := by funext y; rw [sqrt_sq (norm_nonneg _)]
      rw [e, sqrt_sq (norm_nonneg _)] at s
      refine s.congr_deriv ?_
      rw [Complex.inner, mul_comm (u' x)]; field_simp
    have de := (((dΘ x).ofReal_comp.mul_const Complex.I).neg).cexp
    have dni := (dn.inv m).ofReal_comp
    have d := ((hu x).mul de).mul dni
    refine d.congr_deriv ?_
    have key : u' x = u x * (((conj (u x) * u' x).re / ‖u x‖^2 : ℝ) + (turnRate (u x) (u' x) : ℝ) * Complex.I) := by
      have e : (((conj (u x) * u' x).re / ‖u x‖^2 : ℝ) : ℂ) + (turnRate (u x) (u' x) : ℝ) * Complex.I
          = conj (u x) * u' x / (‖u x‖^2 : ℝ) := by
        unfold turnRate
        push_cast
        rw [div_mul_eq_mul_div, div_add_div_same, Complex.re_add_im]
      rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      have : conj (u x) ≠ 0 := by simpa using h0 x
      field_simp [h0 x]
    have m' : (‖u x‖ : ℂ) ≠ 0 := by exact_mod_cast m
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply]
    generalize turnRate (u x) (u' x) = R at key ⊢
    generalize (conj (u x) * u' x).re = P at key ⊢
    rw [key]
    push_cast
    field_simp
    ring
  have const : q b = q a :=
    is_const_of_deriv_eq_zero (fun x => (dq x).differentiableAt) (fun x => (dq x).deriv) b a
  have Θa : Θ a = 0 := integral_same
  simp only [hq, Θa, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at const
  have m : (‖u b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h0 b)
  have m2 : (‖u a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (h0 a)
  show u b = (‖u b‖ / ‖u a‖ : ℝ) * Complex.exp ((Θ b : ℝ) * Complex.I) * u a
  have e : Complex.exp ((Θ b : ℝ) * Complex.I) * Complex.exp (-((Θ b : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  push_cast at const ⊢
  field_simp at const ⊢
  linear_combination (Complex.exp ((Θ b : ℝ) * Complex.I)) * const - (u b * (‖u a‖:ℂ)) * e

/-- The principal turn from the start to the end is at most the total turning. -/
theorem abs_arg_le (u u' : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u')
    (h0 : ∀ x, u x ≠ 0) : |Complex.arg (u b / u a)| ≤ |∫ x in a..b, turnRate (u x) (u' x)| := by
  set θ := ∫ x in a..b, turnRate (u x) (u' x) with hθ
  have r0 : 0 < ‖u b‖ / ‖u a‖ := div_pos (norm_pos_iff.2 (h0 b)) (norm_pos_iff.2 (h0 a))
  have e : u b / u a = (‖u b‖ / ‖u a‖ : ℝ) * Complex.exp (θ * Complex.I) := by
    rw [div_eq_iff (h0 a)]; exact turning u u' a b hab hu hc h0
  rw [e, Complex.arg_real_mul _ r0]
  by_cases h : π ≤ |θ|
  · exact (Complex.abs_arg_le_pi _).trans h
  push_neg at h
  rw [abs_lt] at h
  rw [Complex.arg_exp_mul_I, (toIocMod_eq_self two_pi_pos).2 ⟨h.1, by linarith [h.2]⟩]

/-- `max (|∫f|) (|∫g|) ≤ ∫ max |f| |g|` -/
theorem max_abs_integral_le (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    max |∫ x in a..b, f x| |∫ x in a..b, g x| ≤ ∫ x in a..b, max |f x| |g x| := by
  have m : IntervalIntegrable (fun x => max |f x| |g x|) volume a b :=
    ⟨hf.abs.1.sup hg.abs.1, hf.abs.2.sup hg.abs.2⟩
  exact max_le
    ((abs_integral_le_integral_abs hab).trans (integral_mono_on hab hf.abs m fun x _ => le_max_left _ _))
    ((abs_integral_le_integral_abs hab).trans (integral_mono_on hab hg.abs m fun x _ => le_max_right _ _))
end Ropelength
