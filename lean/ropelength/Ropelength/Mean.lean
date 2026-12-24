/- The mean over all directions of the joint cost (A1 of PLAN.md; Section 6 of ropelength.tex).
A direction is `w/‖w‖` with `w` in the unit ball. The mean is at most `ropeConst`. -/
import Ropelength.Constant
open Real MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Ropelength

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cost in the direction `w` for a curve with tangent `T`, normal `B` and curvature `k`. -/
noncomputable def viewCost (T B : E3) (k : ℝ) (w : E3) : ℝ :=
  max (|⟪T, w⟫| / (2 * ‖w‖)) (k * |⟪B, w⟫| * ‖w‖ / (π * (‖w‖^2 - ⟪T, w⟫^2)))

/-- the cost for `k = 1` in coordinates `x = ⟨B,w⟩`, `z = ⟨T,w⟩` -/
private noncomputable def g (x y z : ℝ) : ℝ≥0∞ :=
  if x^2 + y^2 + z^2 < 1 then
    ENNReal.ofReal (max (|z| / (2 * √(x^2+y^2+z^2))) (|x| * √(x^2+y^2+z^2) / (π * (x^2 + y^2))))
  else 0

private theorem g_meas : Measurable fun p : ℝ × ℝ × ℝ => g p.2.1 p.2.2 p.1 := by
  unfold g
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
  exact (Measurable.max (by fun_prop) (by fun_prop)).ennreal_ofReal

/-- the function of the two angles -/
private noncomputable def h (β t : ℝ) : ℝ := max (|sin t| * cos t / 2) (|cos β| / π)

private theorem h_cont : Continuous fun p : ℝ × ℝ => h p.1 p.2 := by
  unfold h; fun_prop

private theorem h_nonneg (β t : ℝ) : 0 ≤ h β t :=
  le_max_of_le_right (div_nonneg (abs_nonneg _) pi_pos.le)

/-- after the second polar change of variables -/
private theorem polar_point (β r t : ℝ) (hr : 0 < r) (ht : 0 < cos t) :
    ENNReal.ofReal r * (ENNReal.ofReal (r * cos t) *
        g (r * cos t * cos β) (r * cos t * sin β) (r * sin t))
      = (if r < 1 then ENNReal.ofReal (r^2) else 0) * ENNReal.ofReal (h β t) := by
  have e : (r * cos t * cos β)^2 + (r * cos t * sin β)^2 + (r * sin t)^2 = r^2 := by
    linear_combination (r^2 * cos t^2) * sin_sq_add_cos_sq β + r^2 * sin_sq_add_cos_sq t
  have e2 : (r * cos t * cos β)^2 + (r * cos t * sin β)^2 = (r * cos t)^2 := by
    linear_combination (r^2 * cos t^2) * sin_sq_add_cos_sq β
  have hr1 : r^2 < 1 ↔ r < 1 := by
    constructor
    · intro H; nlinarith
    · intro H; nlinarith
  unfold g
  rw [e, e2, sqrt_sq hr.le]
  by_cases hlt : r < 1
  · rw [if_pos (hr1.2 hlt), if_pos hlt, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have a : |r * sin t| / (2 * r) = |sin t| / 2 := by
      rw [abs_mul, abs_of_pos hr]; field_simp
    have b : |r * cos t * cos β| * r / (π * (r * cos t)^2) = |cos β| / (π * cos t) := by
      rw [abs_mul, abs_of_pos (mul_pos hr ht)]; field_simp
    rw [a, b]
    have c : r * (r * cos t * max (|sin t| / 2) (|cos β| / (π * cos t)))
        = r^2 * (cos t * max (|sin t| / 2) (|cos β| / (π * cos t))) := by ring
    rw [c]; congr 1
    rw [mul_max_of_nonneg _ _ ht.le, h]
    congr 1
    · ring
    · field_simp
  · rw [if_neg (fun H => hlt (hr1.1 H)), if_neg hlt]; simp

private theorem cos_pos_iff (t : ℝ) (ht : t ∈ Ioo (-π) π) : 0 < cos t ↔ t ∈ Ioo (-(π/2)) (π/2) := by
  have hp := pi_pos
  constructor
  · intro H
    constructor
    · by_contra c; push_neg at c
      have : cos (-t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [ht.1])
      rw [cos_neg] at this; linarith
    · by_contra c; push_neg at c
      have := cos_nonpos_of_pi_div_two_le_of_le c (by linarith [ht.2])
      linarith
  · exact fun H => cos_pos_of_mem_Ioo H

/-- the integral over a half plane, in polar coordinates -/
private theorem half_plane (β : ℝ) :
    ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * g (ρ * cos β) (ρ * sin β) z
      = ENNReal.ofReal (1/3) * ∫⁻ t in Ioo (-(π/2)) (π/2), ENNReal.ofReal (h β t) := by
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => (Ioi (0:ℝ)).indicator
    (fun ρ => ENNReal.ofReal ρ * g (ρ * cos β) (ρ * sin β) q.2) q.1 with hF
  have mg : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * g (q.1 * cos β) (q.1 * sin β) q.2 := by
    have := g_meas.comp (show Measurable fun q : ℝ × ℝ => (q.2, q.1 * cos β, q.1 * sin β) by fun_prop)
    exact (measurable_fst.ennreal_ofReal).mul this
  have mF : Measurable F := by
    have : F = (Prod.fst ⁻¹' Ioi (0:ℝ)).indicator fun q => ENNReal.ofReal q.1 * g (q.1 * cos β) (q.1 * sin β) q.2 := by
      funext q; simp only [hF, indicator, mem_preimage]
    rw [this]; exact mg.indicator (measurable_fst measurableSet_Ioi)
  have step1 : ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * g (ρ * cos β) (ρ * sin β) z
      = ∫⁻ q : ℝ × ℝ, F q := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ mF.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
  rw [step1, ← lintegral_comp_polarCoord_symm]
  have step2 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (polarCoord.symm p)
      = ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
          (if p.1 < 1 then ENNReal.ofReal (p.1^2) else 0) *
          (Ioo (-(π/2)) (π/2)).indicator (fun t => ENNReal.ofReal (h β t)) p.2 := by
    rw [polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    obtain ⟨hr, ht⟩ := hp
    have hr' : 0 < p.1 := hr
    simp only [polarCoord_symm_apply, smul_eq_mul, hF]
    by_cases hc : 0 < cos p.2
    · rw [indicator_of_mem ((cos_pos_iff _ ht).1 hc), indicator_of_mem (show p.1 * cos p.2 ∈ Ioi (0:ℝ) from mul_pos hr' hc)]
      exact polar_point β p.1 p.2 hr' hc
    · rw [indicator_of_notMem (fun H => hc ((cos_pos_iff _ ht).2 H)),
        indicator_of_notMem (show p.1 * cos p.2 ∉ Ioi (0:ℝ) from fun H => hc (pos_of_mul_pos_right H hr'.le)), mul_zero, mul_zero]
  have mr : Measurable fun r : ℝ => if r < 1 then ENNReal.ofReal (r^2) else 0 :=
    Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have mt : Measurable ((Ioo (-(π/2)) (π/2)).indicator fun t => ENNReal.ofReal (h β t)) := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact ((by unfold h; fun_prop : Continuous fun t => h β t)).measurable.ennreal_ofReal
  rw [step2, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul mr.aemeasurable mt.aemeasurable]
  congr 1
  · have : (fun r : ℝ => if r < 1 then ENNReal.ofReal (r^2) else 0)
        = (Iio (1:ℝ)).indicator fun r => ENNReal.ofReal (r^2) := by
      funext r; simp [indicator]
    rw [this, setLIntegral_indicator measurableSet_Iio, show Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 from by
      ext x; simp [and_comm]]
    have i : IntegrableOn (fun r : ℝ => r^2) (Ioo 0 1) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun r => sq_nonneg r), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  · rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo (by linarith [pi_pos]) (by linarith [pi_pos]))]

/-- the double integral over one period of the two angles -/
private theorem angles :
    ∫⁻ β in Ioo (-π) π, ∫⁻ t in Ioo (-(π/2)) (π/2), ENNReal.ofReal (h β t)
      = ENNReal.ofReal (8 * ∫ t in (0:ℝ)..(π/2), ∫ β in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π)) := by
  have hp := pi_pos
  set J : ℝ → ℝ := fun β => ∫ t in (-(π/2))..(π/2), h β t with hJ
  have Jc : Continuous J := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := h) h_cont _ _
  have J0 : ∀ β, 0 ≤ J β := fun β => intervalIntegral.integral_nonneg (by linarith) fun t _ => h_nonneg β t
  have inner : ∀ β, ∫⁻ t in Ioo (-(π/2)) (π/2), ENNReal.ofReal (h β t) = ENNReal.ofReal (J β) := fun β => by
    have c : Continuous (h β) := (by unfold h; fun_prop : Continuous fun t => h β t)
    have i : IntegrableOn (h β) (Ioo (-(π/2)) (π/2)) volume := c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (h_nonneg β)), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [inner]
  have i : IntegrableOn J (Ioo (-π) π) volume := Jc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ J0), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  set I : ℝ → ℝ := fun β => ∫ t in (0:ℝ)..(π/2), max (sin t * cos t / 2) (|cos β| / π) with hI
  have JI : ∀ β, J β = 2 * I β := fun β => by
    have c : Continuous (h β) := (by unfold h; fun_prop : Continuous fun t => h β t)
    have e : ∀ t, h β (-t) = h β t := fun t => by simp [h]
    have s := intervalIntegral.integral_comp_neg (a := 0) (b := π/2) (h β)
    simp_rw [e, neg_zero] at s
    have p : ∫ t in (0:ℝ)..(π/2), h β t = I β := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [h]
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))]
    rw [hJ]
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-(π/2)) 0) (c.intervalIntegrable 0 (π/2)),
      ← s, p]
    ring
  have Ic : Continuous I := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun β t => max (sin t * cos t / 2) (|cos β| / π)) (by unfold Function.uncurry; fun_prop) _ _
  have Ie : ∀ β, I (-β) = I β := fun β => by simp [hI]
  have Ip : ∀ β, I (π - β) = I β := fun β => by simp [hI, cos_pi_sub]
  have whole : ∫ β in (-π)..π, I β = 4 * ∫ β in (0:ℝ)..(π/2), I β := by
    have s1 := intervalIntegral.integral_comp_neg (a := 0) (b := π) I
    simp_rw [Ie, neg_zero] at s1
    have s2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) I π
    simp_rw [Ip, sub_zero] at s2
    rw [show π - π/2 = π/2 by ring] at s2
    rw [← intervalIntegral.integral_add_adjacent_intervals (Ic.intervalIntegrable (-π) 0) (Ic.intervalIntegrable 0 π), ← s1,
      ← intervalIntegral.integral_add_adjacent_intervals (Ic.intervalIntegrable 0 (π/2)) (Ic.intervalIntegrable (π/2) π), ← s2]
    ring
  have last : ∫ β in (0:ℝ)..(π/2), I β
      = ∫ t in (0:ℝ)..(π/2), ∫ β in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π) := by
    have e : ∫ β in (0:ℝ)..(π/2), I β = ∫ β in (0:ℝ)..(π/2), ∫ t in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π) := by
      refine intervalIntegral.integral_congr fun β hβ => ?_
      rw [uIcc_of_le (by linarith)] at hβ
      simp only [hI]
      rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1], hβ.2⟩)]
    rw [e]
    simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ π/2 by linarith)]
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict]
    have c : Continuous fun p : ℝ × ℝ => max (sin p.2 * cos p.2 / 2) (cos p.1 / π) := by fun_prop
    exact (c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [JI]
  rw [intervalIntegral.integral_const_mul, whole, last]; ring

/-- The integral in coordinates. -/
private theorem coords : ∫⁻ p : ℝ × ℝ × ℝ, g p.2.1 p.2.2 p.1
    = ENNReal.ofReal (8/3 * ∫ t in (0:ℝ)..(π/2), ∫ β in (0:ℝ)..(π/2), max (sin t * cos t / 2) (cos β / π)) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ g_meas.aemeasurable]
  have polar1 : ∀ z, ∫⁻ q : ℝ × ℝ, g q.1 q.2 z
      = ∫⁻ β in Ioo (-π) π, ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * g (ρ * cos β) (ρ * sin β) z := fun z => by
    have m : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (p.1 * cos p.2) (p.1 * sin p.2) z := by
      have := g_meas.comp (show Measurable fun p : ℝ × ℝ => (z, p.1 * cos p.2, p.1 * sin p.2) by fun_prop)
      exact (measurable_fst.ennreal_ofReal).mul this
    rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ m.aemeasurable]
  simp_rw [polar1]
  have m3 : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal p.2.2 * g (p.2.2 * cos p.2.1) (p.2.2 * sin p.2.1) p.1 := by
    have := g_meas.comp (show Measurable fun p : ℝ × ℝ × ℝ =>
      (p.1, p.2.2 * cos p.2.1, p.2.2 * sin p.2.1) by fun_prop)
    exact ((measurable_snd.comp measurable_snd).ennreal_ofReal).mul this
  have m2 : Measurable fun p : ℝ × ℝ => ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * g (ρ * cos p.2) (ρ * sin p.2) p.1 := by
    have m' : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal q.2 * g (q.2 * cos q.1.2) (q.2 * sin q.1.2) q.1.1 :=
      m3.comp (show Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2) by fun_prop)
    exact m'.lintegral_prod_right'
  rw [lintegral_lintegral_swap m2.aemeasurable]
  simp_rw [half_plane]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, angles, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

theorem mean_viewCost (T B : E3) (hT : ‖T‖ = 1) (hB : ‖B‖ = 1) (hTB : ⟪T, B⟫ = 0) (k : ℝ) (k1 : k ≤ 1) :
    ∫⁻ w in Metric.ball (0:E3) 1, ENNReal.ofReal (viewCost T B k w)
      ≤ ENNReal.ofReal ropeConst * volume (Metric.ball (0:E3) 1) := by
  have hp := pi_pos
  -- an orthonormal basis with B first and T last
  have on : Orthonormal ℝ (({0, 2} : Set (Fin 3)).restrict ![B, 0, T]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hBT : ⟪B, T⟫ = 0 := by rw [real_inner_comm]; exact hTB
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [hT, hB, hTB, hBT]
  obtain ⟨b, hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : b 0 = B := by simpa using hb 0 (by simp)
  have b2 : b 2 = T := by simpa using hb 2 (by simp)
  set G : E3 → ℝ≥0∞ := fun w => g (w 0) (w 1) (w 2) with hG
  have eqn : ∀ w : E3, (Metric.ball (0:E3) 1).indicator (fun w => ENNReal.ofReal (viewCost T B 1 w)) w = G (b.repr w) := by
    intro w
    have x : b.repr w 0 = ⟪B, w⟫ := by rw [b.repr_apply_apply, b0]
    have z : b.repr w 2 = ⟪T, w⟫ := by rw [b.repr_apply_apply, b2]
    have n : (b.repr w 0)^2 + (b.repr w 1)^2 + (b.repr w 2)^2 = ‖w‖^2 := by
      rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    have s : √((b.repr w 0)^2 + (b.repr w 1)^2 + (b.repr w 2)^2) = ‖w‖ := by
      rw [n, sqrt_sq (norm_nonneg _)]
    have d : (b.repr w 0)^2 + (b.repr w 1)^2 = ‖w‖^2 - ⟪T, w⟫^2 := by rw [← n, ← z]; ring
    have cond : (b.repr w 0)^2 + (b.repr w 1)^2 + (b.repr w 2)^2 < 1 ↔ w ∈ Metric.ball (0:E3) 1 := by
      rw [n, mem_ball_zero_iff]
      constructor
      · intro H; nlinarith [norm_nonneg w]
      · intro H; nlinarith [norm_nonneg w]
    simp only [hG, g]
    by_cases hw : w ∈ Metric.ball (0:E3) 1
    · rw [indicator_of_mem hw, if_pos (cond.2 hw), s, d, x, z, viewCost, one_mul]
    · rw [indicator_of_notMem hw, if_neg (fun H => hw (cond.1 H))]
  have mG : Measurable G := by
    have := g_meas.comp (show Measurable fun w : E3 => (w 2, w 0, w 1) by fun_prop)
    exact this
  have value : ∫⁻ w : E3, G w = ∫⁻ p : ℝ × ℝ × ℝ, g p.2.1 p.2.2 p.1 := by
    have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have h3 := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    have h4 : MeasurePreserving (Prod.map id (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ))
        (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × ℝ × ℝ)) :=
      (MeasurePreserving.id volume).prod h3
    have H := (h4.comp (h2.comp h1))
    rw [← H.lintegral_comp g_meas]
    refine lintegral_congr fun w => ?_
    simp [hG, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.piFinTwo, Fin.removeNth, Fin.succAbove]
  calc ∫⁻ w in Metric.ball (0:E3) 1, ENNReal.ofReal (viewCost T B k w)
      ≤ ∫⁻ w in Metric.ball (0:E3) 1, ENNReal.ofReal (viewCost T B 1 w) := by
        refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal (max_le_max le_rfl ?_)
        have d : 0 ≤ ‖w‖^2 - ⟪T, w⟫^2 := by
          have := abs_real_inner_le_norm T w
          rw [hT, one_mul] at this
          nlinarith [sq_abs ⟪T, w⟫, abs_nonneg ⟪T, w⟫, norm_nonneg w]
        exact div_le_div_of_nonneg_right (by gcongr) (mul_nonneg hp.le d)
    _ = ∫⁻ w : E3, G (b.repr w) := by
        rw [← lintegral_indicator measurableSet_ball]; exact lintegral_congr eqn
    _ = ∫⁻ w : E3, G w := (b.repr.measurePreserving).lintegral_comp mG
    _ = ENNReal.ofReal ropeConst * volume (Metric.ball (0:E3) 1) := by
        rw [value, coords, EuclideanSpace.volume_ball_fin_three]
        have c0 : 0 ≤ ropeConst := by
          unfold ropeConst
          refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun t _ => ?_)
          refine intervalIntegral.integral_nonneg (by positivity) fun β hβ => le_max_of_le_right ?_
          exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1], hβ.2⟩) hp.le
        rw [← ENNReal.ofReal_pow zero_le_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul c0]
        congr 1
        unfold ropeConst
        field_simp
        ring
end Ropelength
