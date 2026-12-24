/- The constant (Lemma 6.1 of ropelength.tex), without numerical integration.
With `a = sin t` the constant is `c = (2/π) ∫₀^{π/2} ∫₀^{π/2} max (sin t cos t / 2, cos β / π) dβ dt`. -/
import Mathlib
open Real MeasureTheory intervalIntegral

namespace Ropelength

theorem inner_eq (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) :
    ∫ β in (0:ℝ)..(π/2), max g (cos β) = √(1 - g^2) + g * arcsin g := by
  have hb0 := arccos_nonneg g
  have hb1 : arccos g ≤ π/2 := arccos_le_pi_div_two.2 h0
  have hc : Continuous fun β => max g (cos β) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (arccos g)) (hc.intervalIntegrable _ _)]
  have e1 : ∫ β in (0:ℝ)..(arccos g), max g (cos β) = ∫ β in (0:ℝ)..(arccos g), cos β := by
    refine integral_congr fun β hβ => ?_
    rw [Set.uIcc_of_le hb0] at hβ
    apply max_eq_right
    have := cos_le_cos_of_nonneg_of_le_pi hβ.1 (arccos_le_pi g) hβ.2
    rwa [cos_arccos (by linarith) h1] at this
  have e2 : ∫ β in (arccos g)..(π/2), max g (cos β) = ∫ β in (arccos g)..(π/2), g := by
    refine integral_congr fun β hβ => ?_
    rw [Set.uIcc_of_le hb1] at hβ
    apply max_eq_left
    have := cos_le_cos_of_nonneg_of_le_pi hb0 (by linarith [hβ.2, pi_pos]) hβ.1
    rwa [cos_arccos (by linarith) h1] at this
  rw [e1, e2, integral_cos, sin_arccos, sin_zero, intervalIntegral.integral_const, smul_eq_mul, arccos_eq_pi_div_two_sub_arcsin]
  ring

theorem arcsin_le (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 4/5) :
    arcsin g ≤ g + g^3/6 + 0.174 * g^5 := by
  have key : MonotoneOn (fun x : ℝ => x + x^3/6 + 0.174 * x^5 - arcsin x) (Set.Icc 0 (4/5)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (by fun_prop : Continuous fun x : ℝ => x + x^3/6 + 0.174 * x^5).continuousOn.sub continuous_arcsin.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x + x^3/6 + 0.174 * x^5) x).sub
        (hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun x : ℝ => x + x^3/6 + 0.174 * x^5 - arcsin x)
          (1 + (3 * x^2)/6 + 0.174 * (5 * x^4) - 1/√(1 - x^2)) x := by
        have a := hasDerivAt_id x
        have b := (hasDerivAt_pow 3 x).div_const 6
        have c := (hasDerivAt_pow 5 x).const_mul (0.174:ℝ)
        have d := hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])
        simpa using ((a.add b).add c).sub d
      rw [hd.deriv]
      have hu0 : 0 < x^2 := by have := hx.1; positivity
      have hu1 : x^2 < 16/25 := by nlinarith [hx.1, hx.2]
      have hs : 0 < √(1 - x^2) := sqrt_pos.2 (by linarith)
      have hq : 0 < 1 + (3 * x^2)/6 + 0.174 * (5 * x^4) := by positivity
      rw [sub_nonneg, div_le_iff₀ hs]
      have : (1:ℝ) ≤ √((1 + (3 * x^2)/6 + 0.174 * (5 * x^4))^2 * (1 - x^2)) := by
        rw [one_le_sqrt]
        set u := x^2 with hu
        have e : x^4 = u^2 := by rw [hu]; ring
        rw [e]
        have f : (1 + (3 * u)/6 + 0.174 * (5 * u^2))^2 * (1 - u) - 1
            = u^2 * (0.99 - 1.12*u - 0.1131*u^2 - 0.7569*u^3) := by ring
        have g2 : u^2 ≤ (16/25)^2 := by gcongr
        have g3 : u^3 ≤ (16/25)^3 := by gcongr
        have : 0 ≤ u^2 * (0.99 - 1.12*u - 0.1131*u^2 - 0.7569*u^3) := by
          apply mul_nonneg (by positivity); norm_num at g2 g3 ⊢; linarith
        linarith
      rwa [sqrt_mul (by positivity), sqrt_sq hq.le] at this
  have := key (Set.left_mem_Icc.2 (by norm_num)) ⟨h0, h1⟩ h0
  simp at this; linarith

theorem phi_le (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 4/5) :
    √(1 - g^2) + g * arcsin g ≤ 1 + g^2/2 + g^4/24 + 0.029 * g^6 := by
  have key : MonotoneOn (fun x : ℝ => 1 + x^2/2 + x^4/24 + 0.029 * x^6 - (√(1 - x^2) + x * arcsin x)) (Set.Icc 0 (4/5)) := by
    have hd : ∀ x ∈ Set.Ioo (0:ℝ) (4/5), HasDerivAt
        (fun x : ℝ => 1 + x^2/2 + x^4/24 + 0.029 * x^6 - (√(1 - x^2) + x * arcsin x))
        (x + x^3/6 + 0.174 * x^5 - arcsin x) x := fun x hx => by
      have hp : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
      have a := (hasDerivAt_pow 2 x).div_const 2
      have b := (hasDerivAt_pow 4 x).div_const 24
      have c := (hasDerivAt_pow 6 x).const_mul (0.029:ℝ)
      have d := hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      have e := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne'
      have h := (((a.const_add 1).add b).add c).sub (e.add ((hasDerivAt_id x).mul d))
      refine h.congr_deriv ?_
      have : √(1 - x^2) ≠ 0 := (sqrt_pos.2 hp).ne'
      simp only [id]
      field_simp
      push_cast
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (by fun_prop : Continuous fun x : ℝ => 1 + x^2/2 + x^4/24 + 0.029 * x^6 - (√(1 - x^2) + x * arcsin x)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      linarith [arcsin_le x hx.1.le hx.2.le]
  have := key (Set.left_mem_Icc.2 (by norm_num)) ⟨h0, h1⟩ h0
  simp at this; linarith

/-- The constant `c` of the paper. -/
noncomputable def ropeConst : ℝ :=
  (2/π) * ∫ t in (0:ℝ)..(π/2), ∫ β in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π)

theorem integral_sin_two_mul_pow (n : ℕ) :
    ∫ t in (0:ℝ)..(π/2), sin (2*t)^(2*n) = π/2 * ∏ i ∈ Finset.range n, (2*(i:ℝ)+1)/(2*i+2) := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x^(2*n)) two_ne_zero]
  have : (2:ℝ) * (π/2) = π := by ring
  rw [mul_zero, this, integral_sin_pow_even, smul_eq_mul]; ring

theorem ropeConst_lt : ropeConst < 1/2.7 := by
  have hpi := pi_pos
  have hl := pi_gt_d4
  have hu := pi_lt_d4
  have hin : ∀ t ∈ Set.Icc (0:ℝ) (π/2), ∫ β in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π)
      ≤ (1/π) * (1 + (π/4)^2/2 * sin (2*t)^(2*1) + (π/4)^4/24 * sin (2*t)^(2*2) + 0.029*(π/4)^6 * sin (2*t)^(2*3)) := by
    intro t ht
    set g := π/4 * sin (2*t) with hg
    have s0 : 0 ≤ sin (2*t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    have g0 : 0 ≤ g := by positivity
    have g1 : g ≤ 4/5 := by nlinarith [sin_le_one (2*t)]
    have e : ∀ β, max (sin t * cos t / 2) (cos β / π) = (1/π) * max g (cos β) := fun β => by
      rw [mul_max_of_nonneg _ _ (by positivity)]
      congr 1
      · rw [hg, sin_two_mul]; field_simp; ring
      · ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, inner_eq g g0 (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (phi_le g g0 g1).trans (le_of_eq ?_)
    rw [hg]; ring
  have hcont : Continuous fun t : ℝ => ∫ β in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t β => max (sin t * cos t / 2) (cos β / π)) (by unfold Function.uncurry; fun_prop) 0 (π/2)
  have I : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => sin (2*t)^(2*n)) volume 0 (π/2) := fun n =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := integral_mono_on (μ := volume) (by positivity) (hcont.intervalIntegrable 0 (π/2))
    (Continuous.intervalIntegrable (by fun_prop) _ _) hin
  have hR : ∫ t in (0:ℝ)..(π/2), (1/π) * (1 + (π/4)^2/2 * sin (2*t)^(2*1) + (π/4)^4/24 * sin (2*t)^(2*2) + 0.029*(π/4)^6 * sin (2*t)^(2*3))
      = (1/π) * (π/2 + (π/4)^2/2 * (π/4) + (π/4)^4/24 * (3*π/16) + 0.029*(π/4)^6 * (5*π/32)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_two_mul_pow, integral_sin_two_mul_pow, integral_sin_two_mul_pow]
    · simp [Finset.prod_range_succ]; ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hR] at h
  have hc : ropeConst ≤ 1/π + π/64 + π^3/16384 + 0.29*π^5/131072 := by
    unfold ropeConst
    calc _ ≤ (2/π) * ((1/π) * (π/2 + (π/4)^2/2 * (π/4) + (π/4)^4/24 * (3*π/16) + 0.029*(π/4)^6 * (5*π/32))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; ring
  have p1 : 1/π ≤ 1/3.1415 := one_div_le_one_div_of_le (by norm_num) hl.le
  have p3 : π^3 ≤ 3.1416^3 := by gcongr
  have p5 : π^5 ≤ 3.1416^5 := by gcongr
  refine hc.trans_lt ?_
  norm_num at p1 p3 p5 hu ⊢
  linarith
end Ropelength
