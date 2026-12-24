/- Heights in windows and their mean (Section 4 of ropelength.tex).
A step has direction `θ` (in half-turns) and pressed height `κ`. `H θ κ c` is the number `h` in `[c+κ, c+κ+1)` with `h - θ ∈ ℤ`.
The heights in the left-handed structure are `H (-θ) κ c`. -/
import Mathlib
open MeasureTheory intervalIntegral

namespace Ropelength
noncomputable def H (θ κ c : ℝ) : ℝ := c + κ + Int.fract (θ - (c + κ))

theorem H_mem (θ κ c : ℝ) : c + κ ≤ H θ κ c ∧ H θ κ c < c + κ + 1 := by
  unfold H; constructor
  · linarith [Int.fract_nonneg (θ - (c + κ))]
  · linarith [Int.fract_lt_one (θ - (c + κ))]

theorem H_sub (θ κ c : ℝ) : H θ κ c - θ = ((-⌊θ - (c + κ)⌋ : ℤ) : ℝ) := by
  unfold H Int.fract; push_cast; ring

/-- Strands at pressed distance at least 1 keep their order. -/
theorem H_lt (θ θ' κ κ' c : ℝ) (h : κ + 1 ≤ κ') : H θ κ c < H θ' κ' c := by
  linarith [(H_mem θ κ c).2, (H_mem θ' κ' c).1]

/-- The number of half-twists at a joint has the sign that the framing count needs. -/
theorem sign_joint (D t : ℝ) (n : ℤ) (ht : |t| < 1) (hn : D - t = n) :
    SignType.sign D * (D - t) = |D - t| := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rcases lt_trichotomy D 0 with h | h | h
  · have : (n:ℝ) < 1 := by linarith
    have : n ≤ 0 := by have : n < 1 := by exact_mod_cast this
                       omega
    have : D - t ≤ 0 := by rw [hn]; exact_mod_cast this
    simp [sign_neg h, abs_of_nonpos this]
  · have a : (n:ℝ) < 1 := by linarith
    have b : (-1:ℝ) < n := by linarith
    have : n = 0 := by have : n < 1 := by exact_mod_cast a
                       have : -1 < n := by exact_mod_cast b
                       omega
    rw [hn, this]; simp
  · have : (-1:ℝ) < n := by linarith
    have : 0 ≤ n := by have : -1 < n := by exact_mod_cast this
                       omega
    have : 0 ≤ D - t := by rw [hn]; exact_mod_cast this
    simp [sign_pos h, abs_of_nonneg this]

theorem intervalIntegrable_fract (a : ℝ) :
    IntervalIntegrable (fun c => Int.fract (a - c)) volume 0 1 := by
  refine (_root_.intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ ?_
  · exact (measurable_fract.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, abs_one, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

/-- The mean of the fractional part does not depend on the shift. -/
theorem integral_fract_shift (a : ℝ) :
    ∫ c in (0:ℝ)..1, Int.fract (a - c) = ∫ c in (0:ℝ)..1, Int.fract c := by
  have hp : Function.Periodic (fun x : ℝ => Int.fract x) 1 := fun x => by simp
  rw [intervalIntegral.integral_comp_sub_left (fun x => Int.fract x) a]
  have := hp.intervalIntegral_add_eq (a - 1) 0
  simpa using this

theorem H_form (θ κ c : ℝ) : H θ κ c = c + κ + Int.fract ((θ - κ) - c) := by
  unfold H; congr 2; ring

theorem intervalIntegrable_H (θ κ : ℝ) : IntervalIntegrable (H θ κ) volume 0 1 := by
  have : H θ κ = fun c => (c + κ) + Int.fract ((θ - κ) - c) := funext (H_form θ κ)
  rw [this]
  exact (Continuous.intervalIntegrable (by fun_prop) _ _).add (intervalIntegrable_fract _)

theorem integral_H_sub (θ θ' κ κ' : ℝ) :
    ∫ c in (0:ℝ)..1, (H θ' κ' c - H θ κ c) = κ' - κ := by
  have : ∀ c, H θ' κ' c - H θ κ c
      = (κ' - κ) + (Int.fract ((θ' - κ') - c) - Int.fract ((θ - κ) - c)) := fun c => by
    rw [H_form, H_form]; ring
  simp_rw [this]
  rw [integral_add (by simp) ((intervalIntegrable_fract _).sub (intervalIntegrable_fract _)),
    integral_sub (intervalIntegrable_fract _) (intervalIntegrable_fract _),
    integral_fract_shift, integral_fract_shift]
  simp

/-- The mean number of half-twists at a joint. `t` is the turn, equal to `θ' - θ` up to an integer. -/
theorem mean_joint (θ θ' κ κ' t : ℝ) (m : ℤ) (ht : θ' - θ = t + m) :
    ∫ c in (0:ℝ)..1, |H θ' κ' c - H θ κ c - t| = |κ' - κ - t| := by
  set lam := κ' - κ
  have hint : ∀ c, ∃ n : ℤ, H θ' κ' c - H θ κ c - t = n := fun c =>
    ⟨-⌊θ' - (c + κ')⌋ + ⌊θ - (c + κ)⌋ + m, by
      have h1 := H_sub θ' κ' c
      have h2 := H_sub θ κ c
      push_cast at *; linarith⟩
  have hb : ∀ c, lam - t - 1 < H θ' κ' c - H θ κ c - t ∧ H θ' κ' c - H θ κ c - t < lam - t + 1 := fun c => by
    have := H_mem θ' κ' c; have := H_mem θ κ c
    constructor <;> simp only [lam] <;> linarith
  have hI : ∫ c in (0:ℝ)..1, (H θ' κ' c - H θ κ c - t) = lam - t := by
    rw [integral_sub ((intervalIntegrable_H _ _).sub (intervalIntegrable_H _ _)) (by simp), integral_H_sub]
    simp [lam]
  rcases le_total 0 (lam - t) with h | h
  · have : ∀ c, |H θ' κ' c - H θ κ c - t| = H θ' κ' c - H θ κ c - t := fun c => by
      obtain ⟨n, hn⟩ := hint c
      apply abs_of_nonneg
      have h1 : (-1:ℝ) < n := by rw [← hn]; linarith [(hb c).1]
      have h2 : -1 < n := by exact_mod_cast h1
      rw [hn]; exact_mod_cast (by omega : 0 ≤ n)
    simp_rw [this]; rw [hI, abs_of_nonneg h]
  · have : ∀ c, |H θ' κ' c - H θ κ c - t| = -(H θ' κ' c - H θ κ c - t) := fun c => by
      obtain ⟨n, hn⟩ := hint c
      apply abs_of_nonpos
      have h1 : (n:ℝ) < 1 := by rw [← hn]; linarith [(hb c).2]
      have h2 : n < 1 := by exact_mod_cast h1
      rw [hn]; exact_mod_cast (by omega : n ≤ 0)
    simp_rw [this]; rw [intervalIntegral.integral_neg, hI, abs_of_nonpos h]

theorem half_abs_add (x t : ℝ) : (|x - t| + |x + t|) / 2 = max |x| |t| := by
  rcases abs_cases (x - t) with h | h <;> rcases abs_cases (x + t) with h' | h' <;>
  rcases abs_cases x with h1 | h1 <;> rcases abs_cases t with h2 | h2 <;>
  rcases max_cases |x| |t| with h3 | h3 <;> linarith

theorem intervalIntegrable_joint (θ θ' κ κ' t : ℝ) :
    IntervalIntegrable (fun c => |H θ' κ' c - H θ κ c - t|) volume 0 1 :=
  (((intervalIntegrable_H _ _).sub (intervalIntegrable_H _ _)).sub (by simp)).abs

/-- Lemma 4.4: if `A` is at most the number of half-twists for every `c`, it is at most the sum of the joint costs.
Joint `i` goes from a step with `(θ i, κ i)` to one with `(θ' i, κ' i)`. -/
theorem le_sum_max {ι : Type*} (s : Finset ι) (θ θ' κ κ' t : ι → ℝ) (m : ι → ℤ) (A : ℝ)
    (ht : ∀ i ∈ s, θ' i - θ i = t i + m i)
    (hA : ∀ c, A ≤ (1/2) * ∑ i ∈ s, (|H (θ' i) (κ' i) c - H (θ i) (κ i) c - t i|
        + |H (-θ' i) (κ' i) c - H (-θ i) (κ i) c + t i|)) :
    A ≤ ∑ i ∈ s, max |κ' i - κ i| |t i| := by
  have e : ∀ i c, |H (-θ' i) (κ' i) c - H (-θ i) (κ i) c + t i|
      = |H (-θ' i) (κ' i) c - H (-θ i) (κ i) c - (-t i)| := fun i c => by rw [sub_neg_eq_add]
  simp_rw [e] at hA
  have I : ∀ i ∈ s, IntervalIntegrable (fun c => |H (θ' i) (κ' i) c - H (θ i) (κ i) c - t i|
        + |H (-θ' i) (κ' i) c - H (-θ i) (κ i) c - (-t i)|) volume 0 1 := fun i _ =>
    (intervalIntegrable_joint _ _ _ _ _).add (intervalIntegrable_joint _ _ _ _ _)
  have h1 : ∫ _c in (0:ℝ)..1, A ≤ ∫ c in (0:ℝ)..1, (1/2) * ∑ i ∈ s, (|H (θ' i) (κ' i) c - H (θ i) (κ i) c - t i|
        + |H (-θ' i) (κ' i) c - H (-θ i) (κ i) c - (-t i)|) := by
    refine integral_mono_on zero_le_one (by simp) ?_ (fun c _ => hA c)
    have := (IntervalIntegrable.sum s I).const_mul (1/2)
    simpa [Finset.sum_apply] using this
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum I] at h1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_add (intervalIntegrable_joint _ _ _ _ _) (intervalIntegrable_joint _ _ _ _ _),
    mean_joint _ _ _ _ _ (m i) (ht i hi),
    mean_joint _ _ _ _ _ (-m i) (by push_cast; linarith [ht i hi]), ← half_abs_add, sub_neg_eq_add]
  ring
end Ropelength
