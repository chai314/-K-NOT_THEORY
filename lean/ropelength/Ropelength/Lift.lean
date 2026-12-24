/- Two parts of `TwistBound` (PLAN.md 3a, steps 1 and 3): the lifted pieces are Legendrian and keep the order at crossings. -/
import Ropelength.Window
import Ropelength.Reduce
open Real Set MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace Ropelength

/-- height on the piece that starts at `a` with value `h0`: it turns with the projected direction `u` -/
noncomputable def liftHeight (u u' : ℝ → ℂ) (a h0 x : ℝ) : ℝ :=
  h0 + (∫ y in a..x, turnRate (u y) (u' y)) / π

/-- **Legendrian.** If the start value satisfies the contact condition, so does the whole piece:
the projected tangent has direction `h` half-turns (up to sign), at every point. -/
theorem lift_legendrian (u u' : ℝ → ℂ) (a x h0 : ℝ) (hax : a ≤ x) (hu : ∀ y, HasDerivAt u (u' y) y) (hc : Continuous u')
    (h0ne : ∀ y, u y ≠ 0) (hstart : (u a * Complex.exp (-(π * h0 : ℝ) * Complex.I)).im = 0) :
    (u x * Complex.exp (-(π * liftHeight u u' a h0 x : ℝ) * Complex.I)).im = 0 := by
  set I := ∫ y in a..x, turnRate (u y) (u' y) with hI
  have T := turning u u' a x hax hu hc h0ne
  have e : (-(π * liftHeight u u' a h0 x : ℝ) : ℂ) * Complex.I
      = -(π * h0 : ℝ) * Complex.I - (I : ℝ) * Complex.I := by
    unfold liftHeight
    rw [← hI]
    have p : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    push_cast
    field_simp
    ring
  have key : u x * Complex.exp (-(π * liftHeight u u' a h0 x : ℝ) * Complex.I)
      = (‖u x‖ / ‖u a‖ : ℝ) * (u a * Complex.exp (-(π * h0 : ℝ) * Complex.I)) := by
    rw [e, T, ← hI, Complex.exp_sub]
    have : Complex.exp ((I:ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have n : ‖u x‖ = ‖(‖u x‖ / ‖u a‖ : ℝ) * Complex.exp ((I:ℝ) * Complex.I) * u a‖ := by rw [← T]
    rw [← n]
    field_simp
  rw [key, Complex.im_ofReal_mul, hstart, mul_zero]

/-- The window height satisfies the contact condition for a direction of `θ` half-turns. -/
theorem window_legendrian (z : ℂ) (θ κ c : ℝ) (hz : z = ‖z‖ * Complex.exp ((π * θ : ℝ) * Complex.I)) :
    (z * Complex.exp (-(π * H θ κ c : ℝ) * Complex.I)).im = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, H θ κ c - θ = n := ⟨_, H_sub θ κ c⟩
  have hH : H θ κ c = θ + n := by linarith
  have key : z * Complex.exp (-(π * H θ κ c : ℝ) * Complex.I)
      = (‖z‖ : ℂ) * Complex.exp (-((n:ℝ) * π : ℝ) * Complex.I) := by
    conv_lhs => rw [hz]
    rw [mul_assoc, ← Complex.exp_add, hH]
    congr 2; push_cast; ring
  rw [key, Complex.im_ofReal_mul]
  have : (Complex.exp (-((n:ℝ) * π : ℝ) * Complex.I)).im = 0 := by
    rw [show (-((n:ℝ) * π : ℝ) : ℂ) = ((-((n:ℝ) * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
  rw [this, mul_zero]

/-- **Order.** `lo` and `hi` are the pressed heights of the two strands at a crossing, at least about `2 μ > 1` apart.
`κ`, `κ'` are the pressed heights at the division points that start the two pieces, within `δ` of them, and `d`, `d'` are how far
the lifted height has moved from its start value, at most `ε`. Then the lifted strands keep their order. -/
theorem lift_order (θ θ' κ κ' lo hi c d d' δ ε : ℝ) (gap : 1 + 2 * ε + 2 * δ ≤ hi - lo) (k : |κ - lo| ≤ δ)
    (k' : |κ' - hi| ≤ δ) (hd : |d| ≤ ε) (hd' : |d'| ≤ ε) : H θ κ c + d < H θ' κ' c + d' := by
  have a := (H_mem θ κ c).2
  have b := (H_mem θ' κ' c).1
  rw [abs_le] at k k' hd hd'
  linarith
end Ropelength
