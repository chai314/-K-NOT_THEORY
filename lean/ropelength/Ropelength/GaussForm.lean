/- The Gauss form is closed, so the Gauss integral does not change under a straight homotopy that avoids the other curve. -/
import Ropelength.Published
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

/-- a closed curve with derivative `a'` off a countable set, `a'` measurable and bounded -/
structure Curve (P : ℝ) (a a' : ℝ → E3) : Prop where
  cont : Continuous a
  per : Function.Periodic a P
  meas : Measurable a'
  bdd : ∃ C, 0 ≤ C ∧ ∀ x, ‖a' x‖ ≤ C
  der : ∃ S : Set ℝ, S.Countable ∧ ∀ x ∉ S, HasDerivAt a (a' x) x

/-- the field of a unit charge -/
noncomputable def field (r : E3) : E3 := (‖r‖^3)⁻¹ • r
/-- its derivative in direction `h` -/
noncomputable def dfield (r h : E3) : E3 := (‖r‖^3)⁻¹ • h - (3 * ⟪r, h⟫ * (‖r‖^5)⁻¹) • r

theorem field_deriv {r : ℝ → E3} {r' : E3} {t : ℝ} (h : HasDerivAt r r' t) (h0 : r t ≠ 0) :
    HasDerivAt (fun t => field (r t)) (dfield (r t) r') t := by
  have n0 : ‖r t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hn : HasDerivAt (fun t => ‖r t‖) (⟪r t, r'⟫ / ‖r t‖) t := by
    have a := h.norm_sq.sqrt (pow_ne_zero 2 n0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at a
    convert a using 1; field_simp
  have := ((hn.pow 3).inv (pow_ne_zero 3 n0)).smul h
  unfold field dfield
  refine this.congr_deriv ?_
  have e : -(↑(3:ℕ) * ‖r t‖ ^ (3 - 1) * (⟪r t, r'⟫ / ‖r t‖)) / ((fun t => ‖r t‖) ^ 3) t ^ 2 = -(3 * ⟪r t, r'⟫ * (‖r t‖^5)⁻¹) := by
    simp only [Pi.pow_apply]; push_cast; field_simp
  rw [e, neg_smul, ← sub_eq_add_neg]; rfl

theorem coord_deriv {r : ℝ → E3} {r' : E3} {t : ℝ} (h : HasDerivAt r r' t) (i : Fin 3) : HasDerivAt (fun t => r t i) (r' i) t :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem det3_deriv {a b c : ℝ → E3} {a' b' c' : E3} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => det3 (a t) (b t) (c t)) (det3 a' (b t) (c t) + det3 (a t) b' (c t) + det3 (a t) (b t) c') t := by
  simp only [det3_coord]
  have a := coord_deriv ha; have b := coord_deriv hb; have c := coord_deriv hc
  convert (((a 0).mul (((b 1).mul (c 2)).sub ((b 2).mul (c 1)))).add ((a 1).mul (((b 2).mul (c 0)).sub ((b 0).mul (c 2))))).add
    ((a 2).mul (((b 0).mul (c 1)).sub ((b 1).mul (c 0)))) using 1
  simp only [Pi.sub_apply, Pi.mul_apply]; ring

/-- the divergence of `field` vanishes -/
theorem closed_form (p q w r : E3) (h0 : r ≠ 0) :
    det3 p q (dfield r w) = det3 w q (dfield r p) - det3 p w (dfield r (-q)) := by
  have n0 : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have n2 : ‖r‖^2 = r 0^2 + r 1^2 + r 2^2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have e : (‖r‖^3)⁻¹ = (r 0^2 + r 1^2 + r 2^2) * (‖r‖^5)⁻¹ := by rw [← n2]; field_simp
  simp only [det3_coord, dfield, e, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  ring

theorem det3_bound (a b c : E3) : |det3 a b c| ≤ 6 * (‖a‖ * ‖b‖ * ‖c‖) := by
  have m : ∀ (x : E3) i, |x i| ≤ ‖x‖ := fun x i => by simpa using PiLp.norm_apply_le x i
  have t : ∀ i j k, |a i * (b j * c k)| ≤ ‖a‖ * ‖b‖ * ‖c‖ := fun i j k => by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul (m a i) (mul_le_mul (m b j) (m c k) (abs_nonneg _) (norm_nonneg _)) (by positivity) (norm_nonneg _)
  rw [det3_coord]
  have h1 := abs_le.1 (t 0 1 2); have h2 := abs_le.1 (t 0 2 1); have h3 := abs_le.1 (t 1 2 0)
  have h4 := abs_le.1 (t 1 0 2); have h5 := abs_le.1 (t 2 0 1); have h6 := abs_le.1 (t 2 1 0)
  rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

theorem field_bound {r : E3} {d : ℝ} (d0 : 0 < d) (h : d ≤ ‖r‖) : ‖field r‖ ≤ (d^2)⁻¹ := by
  have r0 := d0.trans_le h
  have : ‖field r‖ = (‖r‖^2)⁻¹ := by
    unfold field; rw [norm_smul, norm_inv, norm_pow, norm_norm]; field_simp
  rw [this]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ d0.le h 2)

theorem dfield_bound {r : E3} {d : ℝ} (d0 : 0 < d) (h : d ≤ ‖r‖) (w : E3) : ‖dfield r w‖ ≤ 4 * (d^3)⁻¹ * ‖w‖ := by
  have r0 := d0.trans_le h
  have i : (‖r‖^3)⁻¹ ≤ (d^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ d0.le h 3)
  have a : ‖(‖r‖^3)⁻¹ • w‖ = (‖r‖^3)⁻¹ * ‖w‖ := by rw [norm_smul, norm_inv, norm_pow, norm_norm]
  have b : ‖(3 * ⟪r, w⟫ * (‖r‖^5)⁻¹) • r‖ ≤ 3 * ((‖r‖^3)⁻¹ * ‖w‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num), abs_of_pos (show 0 < (‖r‖^5)⁻¹ by positivity)]
    calc _ ≤ 3 * (‖r‖ * ‖w‖) * (‖r‖^5)⁻¹ * ‖r‖ := by gcongr; exact abs_real_inner_le_norm r w
      _ = _ := by field_simp
  have c : (‖r‖^3)⁻¹ * ‖w‖ ≤ (d^3)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right i (norm_nonneg _)
  unfold dfield
  exact (norm_sub_le _ _).trans (by rw [a]; linarith)

section
variable {X : Type*} [MeasurableSpace X] {f g h : X → E3}
theorem m1 (hf : Measurable f) (i : Fin 3) : Measurable fun x => f x i := by
  have c : Measurable fun r : E3 => r i := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.measurable
  exact Measurable.comp (g := fun r : E3 => r i) c hf
theorem meas_det3 (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) : Measurable fun x => det3 (f x) (g x) (h x) := by
  simp only [det3_coord]
  have a := m1 hf; have b := m1 hg; have c := m1 hh
  exact (((a 0).mul (((b 1).mul (c 2)).sub ((b 2).mul (c 1)))).add ((a 1).mul (((b 2).mul (c 0)).sub ((b 0).mul (c 2))))).add
    ((a 2).mul (((b 0).mul (c 1)).sub ((b 1).mul (c 0))))
theorem meas_field (hf : Measurable f) : Measurable fun x => field (f x) := by
  unfold field; exact ((hf.norm.pow_const 3).inv).smul hf
theorem meas_dfield (hf : Measurable f) (hg : Measurable g) : Measurable fun x => dfield (f x) (g x) := by
  have a : Measurable fun x => (‖f x‖^3)⁻¹ := (hf.norm.pow_const 3).inv
  have b : Measurable fun x => (‖f x‖^5)⁻¹ := (hf.norm.pow_const 5).inv
  have c : Measurable fun x => ⟪f x, g x⟫ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    exact (((m1 hg 0).mul (m1 hf 0)).add ((m1 hg 1).mul (m1 hf 1))).add ((m1 hg 2).mul (m1 hf 2))
  have d : Measurable fun x => 3 * ⟪f x, g x⟫ * (‖f x‖^5)⁻¹ := (c.const_mul 3).mul b
  unfold dfield
  exact (a.smul hg).sub (d.smul hf)
end

theorem cont_det3 {X : Type*} [TopologicalSpace X] {f g h : X → E3} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => det3 (f x) (g x) (h x) := by
  have c : ∀ {k : X → E3}, Continuous k → ∀ i, Continuous fun x => k x i := fun {k} hk i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hk
  have a := c hf; have b := c hg; have d := c hh
  simp only [det3_coord]
  exact (((a 0).mul (((b 1).mul (d 2)).sub ((b 2).mul (d 1)))).add ((a 1).mul (((b 2).mul (d 0)).sub ((b 0).mul (d 2))))).add
    ((a 2).mul (((b 0).mul (d 1)).sub ((b 1).mul (d 0))))

/-- Fubini for bounded measurable functions on a box -/
theorem swap_box {f : ℝ → ℝ → ℝ} (m : Measurable fun p : ℝ × ℝ => f p.1 p.2) {a b c d C : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hC : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |f x y| ≤ C) : (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  refine Measure.integrableOn_of_bounded (M := C) ?_ m.aestronglyMeasurable ?_
  · rw [Measure.prod_prod]; simp [ENNReal.mul_eq_top]
  · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
    exact hC _ (Ioc_subset_Icc_self hp.1) _ (Ioc_subset_Icc_self hp.2)

theorem integrable_box {f : ℝ → ℝ} (m : Measurable f) {a b C : ℝ} (hab : a ≤ b) (hC : ∀ x ∈ Icc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) m.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx))

theorem integral_box_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : ∀ x ∈ Icc a b, |f x| ≤ C) : |∫ x in a..b, f x| ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f) (C := C) fun x hx => by
    rw [uIoc_of_le hab] at hx; exact hC x (Ioc_subset_Icc_self hx)
  rwa [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this

theorem ae_int {f g : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (h : ∀ x ∉ S, f x = g x) (a b : ℝ) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)] with x hx _ using h x hx

/-- a function with equal end values and derivative off a countable set has mean derivative 0 -/
theorem int_zero {f f' : ℝ → ℝ} (c : Continuous f) {S : Set ℝ} (hS : S.Countable) (h : ∀ x ∉ S, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a ≤ b)
    (i : IntervalIntegrable f' volume a b) : (∫ x in a..b, f' x) = f b - f a :=
  MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f f' hab hS c.continuousOn (fun x hx => h x hx.2) i

theorem field_cont : ContinuousOn field {r | r ≠ 0} := by
  unfold field
  exact ((continuous_norm.pow 3).continuousOn.inv₀ fun r hr => pow_ne_zero 3 (norm_ne_zero_iff.2 hr)).smul continuousOn_id

/-- the Gauss integral with given derivatives, without the factor `1/4π` -/
noncomputable def gi (P Q : ℝ) (a a' b b' : ℝ → E3) : ℝ := ∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, det3 (a' x) (b' y) (field (a x - b y))

theorem gauss_eq {P Q : ℝ} {a a' b b' : ℝ → E3} (ha : Curve P a a') (hb : Curve Q b b') : gauss P Q a b = (4 * π)⁻¹ * gi P Q a a' b b' := by
  obtain ⟨S, hS, dS⟩ := ha.der
  obtain ⟨R, hR, dR⟩ := hb.der
  unfold gauss gi
  congr 1
  refine ae_int hS (fun x hx => ae_int hR (fun y hy => ?_) _ _) _ _
  rw [(dS x hx).deriv, (dR y hy).deriv]
  simp only [field, det3_coord, PiLp.smul_apply, smul_eq_mul]; ring

/-- a moving curve `B t y`, `t ∈ [0,1]`, `y ∈ [0,Q]`, with its derivatives; it need not be closed -/
structure Moving (Q : ℝ) (B By Bt Bty : ℝ → ℝ → E3) : Prop where
  mB : Measurable fun q : ℝ × ℝ => B q.1 q.2
  my : Measurable fun q : ℝ × ℝ => By q.1 q.2
  mt : Measurable fun q : ℝ × ℝ => Bt q.1 q.2
  mty : Measurable fun q : ℝ × ℝ => Bty q.1 q.2
  bd : ∃ C, 0 ≤ C ∧ ∀ t ∈ I01, ∀ y ∈ Icc 0 Q, ‖By t y‖ ≤ C ∧ ‖Bt t y‖ ≤ C ∧ ‖Bty t y‖ ≤ C
  cy : ∀ t, Continuous (B t)
  cty : ∀ t, Continuous (Bt t)
  dt : ∀ y t, HasDerivAt (fun t => B t y) (Bt t y) t
  dyt : ∀ y t, HasDerivAt (fun t => By t y) (Bty t y) t
  dy : ∃ S : Set ℝ, S.Countable ∧ ∀ y ∉ S, ∀ t, HasDerivAt (B t) (By t y) y ∧ HasDerivAt (Bt t) (Bty t y) y

section moving
variable (a a' : ℝ → E3) (B By Bt Bty : ℝ → ℝ → E3)
noncomputable def Ux (x y t : ℝ) : ℝ := det3 (Bt t y) (By t y) (dfield (a x - B t y) (a' x))
noncomputable def Vy (x y t : ℝ) : ℝ := det3 (a' x) (Bty t y) (field (a x - B t y)) + det3 (a' x) (Bt t y) (dfield (a x - B t y) (-(By t y)))
/-- the flux through `a` of the path of the point `y` -/
noncomputable def Fl (x y t : ℝ) : ℝ := det3 (a' x) (Bt t y) (field (a x - B t y))
/-- the integrand of the Gauss integral -/
noncomputable def Om (x y t : ℝ) : ℝ := det3 (a' x) (By t y) (field (a x - B t y))
end moving

variable {P Q d : ℝ} {a a' : ℝ → E3} {B By Bt Bty : ℝ → ℝ → E3}

theorem Om_dt (H : Moving Q B By Bt Bty) (x y t : ℝ) (h0 : a x - B t y ≠ 0) :
    HasDerivAt (fun t => Om a a' B By x y t) (Vy a a' B By Bt Bty x y t - Ux a a' B By Bt x y t) t := by
  have h2 : HasDerivAt (fun t => a x - B t y) (-(Bt t y)) t := (H.dt y t).const_sub _
  refine (det3_deriv (hasDerivAt_const t (a' x)) (H.dyt y t) (field_deriv h2 h0)).congr_deriv ?_
  rw [closed_form _ _ _ _ h0]
  unfold Vy Ux
  have z : det3 0 (By t y) (field (a x - B t y)) = 0 := by simp [det3_coord]
  have z1 : ∀ p q r, det3 (-p) q r = -det3 p q r := fun p q r => by simp only [det3_coord, PiLp.neg_apply]; ring
  have z2 : ∀ p q r, det3 p (-q) r = -det3 p q r := fun p q r => by simp only [det3_coord, PiLp.neg_apply]; ring
  rw [z, z1, z2]; ring

theorem int_Ux (ha : Curve P a a') (P0 : 0 < P) (y t : ℝ) (h0 : ∀ x, a x - B t y ≠ 0) {C : ℝ} (hC : ∀ x ∈ Icc 0 P, |Ux a a' B By Bt x y t| ≤ C)
    (m : Measurable fun x => Ux a a' B By Bt x y t) : (∫ x in (0:ℝ)..P, Ux a a' B By Bt x y t) = 0 := by
  obtain ⟨S, hS, dS⟩ := ha.der
  have cf : Continuous fun x => field (a x - B t y) := field_cont.comp_continuous (ha.cont.sub continuous_const) h0
  have c : Continuous fun x => det3 (Bt t y) (By t y) (field (a x - B t y)) := cont_det3 continuous_const continuous_const cf
  have D : ∀ x ∉ S, HasDerivAt (fun x => det3 (Bt t y) (By t y) (field (a x - B t y))) (Ux a a' B By Bt x y t) x := fun x hx => by
    refine (det3_deriv (hasDerivAt_const x _) (hasDerivAt_const x _) (field_deriv ((dS x hx).sub_const (B t y)) (h0 x))).congr_deriv ?_
    simp [Ux, det3_coord]
  rw [int_zero c hS D P0.le (integrable_box m P0.le hC)]
  have e := ha.per 0
  rw [zero_add] at e
  rw [e, sub_self]

theorem int_Vy (H : Moving Q B By Bt Bty) (Q0 : 0 < Q) (x t : ℝ) (h0 : ∀ y ∈ Icc 0 Q, a x - B t y ≠ 0) {C : ℝ} (hC : ∀ y ∈ Icc 0 Q, |Vy a a' B By Bt Bty x y t| ≤ C)
    (m : Measurable fun y => Vy a a' B By Bt Bty x y t) : (∫ y in (0:ℝ)..Q, Vy a a' B By Bt Bty x y t) = Fl a a' B Bt x Q t - Fl a a' B Bt x 0 t := by
  obtain ⟨S, hS, dS⟩ := H.dy
  have cf : ContinuousOn (fun y => field (a x - B t y)) (Icc 0 Q) := field_cont.comp (continuous_const.sub (H.cy t)).continuousOn h0
  have ct := H.cty t
  have c : ContinuousOn (fun y => Fl a a' B Bt x y t) (Icc 0 Q) := by
    have co : ∀ {f : ℝ → E3}, ContinuousOn f (Icc 0 Q) → ∀ j, ContinuousOn (fun y => f y j) (Icc 0 Q) := fun h j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn h
    have b := co ct.continuousOn
    have d := co cf
    unfold Fl
    simp only [det3_coord]
    exact ((continuousOn_const.mul (((b 1).mul (d 2)).sub ((b 2).mul (d 1)))).add (continuousOn_const.mul (((b 2).mul (d 0)).sub ((b 0).mul (d 2))))).add
      (continuousOn_const.mul (((b 0).mul (d 1)).sub ((b 1).mul (d 0))))
  have D : ∀ y ∈ Icc 0 Q, y ∉ S → HasDerivAt (fun y => Fl a a' B Bt x y t) (Vy a a' B By Bt Bty x y t) y := fun y hy' hy => by
    refine (det3_deriv (hasDerivAt_const y (a' x)) (dS y hy t).2 (field_deriv ((dS y hy t).1.const_sub (a x)) (h0 y hy'))).congr_deriv ?_
    have z : ∀ q r, det3 0 q r = 0 := fun q r => by simp [det3_coord]
    rw [z]; unfold Vy; ring
  exact MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _ _ Q0.le hS c (fun y hy => D y (Ioo_subset_Icc_self hy.1) hy.2) (integrable_box m Q0.le hC)

theorem meas3 {f : ℝ → ℝ → ℝ → ℝ} (m : Measurable fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) :
    (∀ x y, Measurable (f x y)) ∧ (∀ x, Measurable fun q : ℝ × ℝ => f x q.1 q.2) ∧ (∀ y, Measurable fun q : ℝ × ℝ => f q.1 y q.2) ∧
    (∀ x t, Measurable fun y => f x y t) ∧ (∀ y t, Measurable fun x => f x y t) ∧ Measurable fun q : ℝ × ℝ => ∫ t in (0:ℝ)..1, f q.1 q.2 t := by
  refine ⟨fun x y => m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
    fun x => m.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)),
    fun y => m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)),
    fun x t => m.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)),
    fun y t => m.comp (measurable_id.prodMk (measurable_const (a := (y, t)))), ?_⟩
  simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
  have : StronglyMeasurable fun s : (ℝ × ℝ) × ℝ => f s.1.1 s.1.2 s.2 :=
    (m.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem meas_moving (ha : Curve P a a') (H : Moving Q B By Bt Bty) :
    (Measurable fun q : ℝ × ℝ × ℝ => Ux a a' B By Bt q.1 q.2.1 q.2.2) ∧ (Measurable fun q : ℝ × ℝ × ℝ => Vy a a' B By Bt Bty q.1 q.2.1 q.2.2) ∧
    (Measurable fun q : ℝ × ℝ × ℝ => Om a a' B By q.1 q.2.1 q.2.2) := by
  have s : Measurable fun q : ℝ × ℝ × ℝ => (q.2.2, q.2.1) := (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have r : Measurable fun q : ℝ × ℝ × ℝ => a q.1 - B q.2.2 q.2.1 := (ha.cont.measurable.comp measurable_fst).sub (H.mB.comp s)
  have a1 : Measurable fun q : ℝ × ℝ × ℝ => a' q.1 := ha.meas.comp measurable_fst
  have by1 : Measurable fun q : ℝ × ℝ × ℝ => By q.2.2 q.2.1 := H.my.comp s
  have bt1 : Measurable fun q : ℝ × ℝ × ℝ => Bt q.2.2 q.2.1 := H.mt.comp s
  have bty1 : Measurable fun q : ℝ × ℝ × ℝ => Bty q.2.2 q.2.1 := H.mty.comp s
  have f1 := meas_field r
  refine ⟨?_, ?_, ?_⟩
  · unfold Ux; exact meas_det3 bt1 by1 (meas_dfield r a1)
  · unfold Vy; exact (meas_det3 a1 bty1 f1).add (meas_det3 a1 bt1 (meas_dfield r by1.neg))
  · unfold Om; exact meas_det3 a1 by1 f1

theorem bound_moving (ha : Curve P a a') (H : Moving Q B By Bt Bty) (d0 : 0 < d) (far : ∀ t ∈ I01, ∀ x, ∀ y ∈ Icc 0 Q, d ≤ ‖a x - B t y‖) :
    ∃ C, ∀ x, ∀ y ∈ Icc 0 Q, ∀ t ∈ I01, |Ux a a' B By Bt x y t| ≤ C ∧ |Vy a a' B By Bt Bty x y t| ≤ C ∧ |Om a a' B By x y t| ≤ C := by
  obtain ⟨A, A0, hA⟩ := ha.bdd
  obtain ⟨C, C0, hC⟩ := H.bd
  have i2 : 0 ≤ (d^2)⁻¹ := by positivity
  have i3 : 0 ≤ (d^3)⁻¹ := by positivity
  have key : ∀ (p q r : E3) (α β γ : ℝ), 0 ≤ α → 0 ≤ β → ‖p‖ ≤ α → ‖q‖ ≤ β → ‖r‖ ≤ γ → |det3 p q r| ≤ 6 * (α * β * γ) := fun p q r α β γ α0 β0 h1 h2 h3 =>
    (det3_bound _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) α0) h3 (norm_nonneg _) (mul_nonneg α0 β0)) (by norm_num))
  refine ⟨6 * (C * C * (4 * (d^3)⁻¹ * A)) + (6 * (A * C * (d^2)⁻¹) + 6 * (A * C * (4 * (d^3)⁻¹ * C))), fun x y hy t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC t ht y hy
  have f1 := field_bound d0 (far t ht x y hy)
  have g1 : ‖dfield (a x - B t y) (a' x)‖ ≤ 4 * (d^3)⁻¹ * A := (dfield_bound d0 (far t ht x y hy) _).trans (mul_le_mul_of_nonneg_left (hA x) (by positivity))
  have g2 : ‖dfield (a x - B t y) (-(By t y))‖ ≤ 4 * (d^3)⁻¹ * C :=
    (dfield_bound d0 (far t ht x y hy) _).trans (mul_le_mul_of_nonneg_left (by rw [norm_neg]; exact h1) (by positivity))
  have k1 := key _ _ _ _ _ _ C0 C0 h2 h1 g1
  have k2 := key _ _ _ _ _ _ A0 C0 (hA x) h3 f1
  have k3 := key _ _ _ _ _ _ A0 C0 (hA x) h2 g2
  have k4 := key _ _ _ _ _ _ A0 C0 (hA x) h1 f1
  have p1 : 0 ≤ 6 * (C * C * (4 * (d^3)⁻¹ * A)) := by positivity
  have p2 : 0 ≤ 6 * (A * C * (d^2)⁻¹) := by positivity
  have p3 : 0 ≤ 6 * (A * C * (4 * (d^3)⁻¹ * C)) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold Ux; linarith
  · unfold Vy; exact (abs_add_le _ _).trans (by linarith)
  · unfold Om; linarith

theorem zero_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun x hx => h x (by rwa [uIcc_of_le hab] at hx)]; simp

/-- the bookkeeping of `stokes`, for real functions -/
theorem stokes_aux {P Q C : ℝ} {U V O : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} (P0 : 0 < P) (Q0 : 0 < Q)
    (mU : Measurable fun q : ℝ × ℝ × ℝ => U q.1 q.2.1 q.2.2) (mV : Measurable fun q : ℝ × ℝ × ℝ => V q.1 q.2.1 q.2.2)
    (mO : Measurable fun q : ℝ × ℝ × ℝ => O q.1 q.2.1 q.2.2)
    (hU : ∀ x, ∀ y ∈ Icc 0 Q, ∀ t ∈ I01, |U x y t| ≤ C) (hV : ∀ x, ∀ y ∈ Icc 0 Q, ∀ t ∈ I01, |V x y t| ≤ C)
    (hO : ∀ x, ∀ y ∈ Icc 0 Q, ∀ t ∈ I01, |O x y t| ≤ C)
    (dO : ∀ x, ∀ y ∈ Icc 0 Q, ∀ t ∈ I01, HasDerivAt (fun t => O x y t) (V x y t - U x y t) t)
    (IU : ∀ y ∈ Icc 0 Q, ∀ t ∈ I01, (∫ x in (0:ℝ)..P, U x y t) = 0) (IV : ∀ x, ∀ t ∈ I01, (∫ y in (0:ℝ)..Q, V x y t) = F x t) :
    (∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, O x y 1) - (∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, O x y 0) = ∫ x in (0:ℝ)..P, ∫ t in (0:ℝ)..1, F x t := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := meas3 mU
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := meas3 mV
  have I1 : (∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, ∫ t in (0:ℝ)..1, U x y t) = 0 := by
    rw [swap_box u6 P0.le Q0.le (C := C * (1 - 0)) fun x _ y hy => integral_box_bound zero_le_one fun t ht => hU x y hy t ht]
    refine zero_int Q0.le fun y hy => ?_
    rw [swap_box (u3 y) P0.le zero_le_one fun x _ t ht => hU x y hy t ht]
    exact zero_int zero_le_one fun t ht => IU y hy t ht
  have I2 : (∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, ∫ t in (0:ℝ)..1, V x y t) = ∫ x in (0:ℝ)..P, ∫ t in (0:ℝ)..1, F x t := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [swap_box (v2 x) Q0.le zero_le_one fun y hy t ht => hV x y hy t ht]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact IV x t ht
  have T : ∀ x, ∀ y ∈ Icc 0 Q, O x y 1 - O x y 0 = (∫ t in (0:ℝ)..1, V x y t) - ∫ t in (0:ℝ)..1, U x y t := fun x y hy => by
    have i1 := integrable_box (v1 x y) zero_le_one fun t ht => hV x y hy t ht
    have i2 := integrable_box (u1 x y) zero_le_one fun t ht => hU x y hy t ht
    rw [← intervalIntegral.integral_sub i1 i2]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dO x y hy t (by rwa [uIcc_of_le zero_le_one] at ht)) (i1.sub i2)).symm
  have inner : ∀ {f : ℝ → ℝ → ℝ}, (Measurable fun q : ℝ × ℝ => f q.1 q.2) → ∀ {C}, (∀ x, ∀ y ∈ Icc 0 Q, |f x y| ≤ C) →
      (∀ x, IntervalIntegrable (f x) volume 0 Q) ∧ IntervalIntegrable (fun x => ∫ y in (0:ℝ)..Q, f x y) volume 0 P := fun {f} hf {C} hC => by
    refine ⟨fun x => integrable_box (hf.comp (measurable_const.prodMk measurable_id)) Q0.le fun y hy => hC x y hy,
      integrable_box ?_ P0.le fun x _ => integral_box_bound Q0.le fun y hy => hC x y hy⟩
    simp only [intervalIntegral.integral_of_le Q0.le]
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have mO' : ∀ t, Measurable fun q : ℝ × ℝ => O q.1 q.2 t := fun t => mO.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  obtain ⟨p1, p2⟩ := inner (mO' 1) fun x y hy => hO x y hy 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨q1, q2⟩ := inner (mO' 0) fun x y hy => hO x y hy 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨w1, w2⟩ := inner u6 (C := C * (1 - 0)) fun x y hy => integral_box_bound zero_le_one fun t ht => hU x y hy t ht
  obtain ⟨z1, z2⟩ := inner v6 (C := C * (1 - 0)) fun x y hy => integral_box_bound zero_le_one fun t ht => hV x y hy t ht
  have J := intervalIntegral.integral_sub z2 w2
  rw [I1, I2, sub_zero] at J
  rw [← J, ← intervalIntegral.integral_sub p2 q2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce
  rw [← intervalIntegral.integral_sub (p1 x) (q1 x), ← intervalIntegral.integral_sub (z1 x) (w1 x)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le Q0.le] at hy
  exact T x y hy

/-- **Stokes for the Gauss form**: the Gauss integral changes by the flux through `a` of the paths of the two end points. -/
theorem stokes (ha : Curve P a a') (H : Moving Q B By Bt Bty) (P0 : 0 < P) (Q0 : 0 < Q) (d0 : 0 < d) (far : ∀ t ∈ I01, ∀ x, ∀ y ∈ Icc 0 Q, d ≤ ‖a x - B t y‖) :
    (∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, Om a a' B By x y 1) - (∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, Om a a' B By x y 0)
      = ∫ x in (0:ℝ)..P, ∫ t in (0:ℝ)..1, (Fl a a' B Bt x Q t - Fl a a' B Bt x 0 t) := by
  obtain ⟨mU, mV, mO⟩ := meas_moving ha H
  obtain ⟨C, hC⟩ := bound_moving ha H d0 far
  have r0 : ∀ t ∈ I01, ∀ x, ∀ y ∈ Icc 0 Q, a x - B t y ≠ 0 := fun t ht x y hy => norm_pos_iff.1 (d0.trans_le (far t ht x y hy))
  have u5 := (meas3 mU).2.2.2.2.1
  have v4 := (meas3 mV).2.2.2.1
  exact stokes_aux (U := Ux a a' B By Bt) (V := Vy a a' B By Bt Bty) (O := Om a a' B By) (F := fun x t => Fl a a' B Bt x Q t - Fl a a' B Bt x 0 t) P0 Q0 mU mV mO
    (fun x y hy t ht => (hC x y hy t ht).1) (fun x y hy t ht => (hC x y hy t ht).2.1) (fun x y hy t ht => (hC x y hy t ht).2.2)
    (fun x y hy t ht => Om_dt H x y t (r0 t ht x y hy))
    (fun y hy t ht => int_Ux ha P0 y t (fun x => r0 t ht x y hy) (fun x _ => (hC x y hy t ht).1) (u5 y t))
    (fun x t ht => int_Vy H Q0 x t (fun y hy => r0 t ht x y hy) (fun y hy => (hC x y hy t ht).2.1) (v4 x t))

/-- a straight homotopy between closed curves -/
theorem straight {b b' c c' : ℝ → E3} (ha : Curve P a a') (hb : Curve Q b b') (hc : Curve Q c c') (P0 : 0 < P) (Q0 : 0 < Q)
    (d0 : 0 < d) (far : ∀ t ∈ I01, ∀ x y, d ≤ ‖a x - (b y + t • (c y - b y))‖) : gi P Q a a' b b' = gi P Q a a' c c' := by
  obtain ⟨Cb, Cb0, bCb⟩ := hb.bdd
  obtain ⟨Cc, Cc0, bCc⟩ := hc.bdd
  obtain ⟨Sb, hSb, dSb⟩ := hb.der
  obtain ⟨Sc, hSc, dSc⟩ := hc.der
  have cw : Continuous fun y => c y - b y := hc.cont.sub hb.cont
  obtain ⟨W, hW⟩ : ∃ W, ∀ y ∈ Icc 0 Q, ‖c y - b y‖ ≤ W := isCompact_Icc.exists_bound_of_continuousOn cw.continuousOn
  have W0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 ⟨le_rfl, Q0.le⟩)
  have bw' : ∀ y, ‖c' y - b' y‖ ≤ Cc + Cb := fun y => (norm_sub_le _ _).trans (add_le_add (bCc y) (bCb y))
  have mw' : Measurable fun q : ℝ × ℝ => c' q.2 - b' q.2 := (hc.meas.comp measurable_snd).sub (hb.meas.comp measurable_snd)
  have H : Moving Q (fun t y => b y + t • (c y - b y)) (fun t y => b' y + t • (c' y - b' y)) (fun _ y => c y - b y) (fun _ y => c' y - b' y) :=
    { mB := ((hb.cont.comp continuous_snd).add (continuous_fst.smul (cw.comp continuous_snd))).measurable
      my := (hb.meas.comp measurable_snd).add (measurable_fst.smul mw')
      mt := (cw.comp continuous_snd).measurable
      mty := mw'
      bd := ⟨Cb + (Cc + Cb) + W, by positivity, fun t ht y hy => by
        have k := bw' y
        have : ‖t • (c' y - b' y)‖ ≤ Cc + Cb := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg (c' y - b' y)]
        exact ⟨by linarith [norm_add_le (b' y) (t • (c' y - b' y)), bCb y], by linarith [hW y hy], by linarith⟩⟩
      cy := fun t => hb.cont.add (cw.const_smul t)
      cty := fun _ => cw
      dt := fun y t => by simpa using ((hasDerivAt_id t).smul_const (c y - b y)).const_add (b y)
      dyt := fun y t => by simpa using ((hasDerivAt_id t).smul_const (c' y - b' y)).const_add (b' y)
      dy := ⟨Sb ∪ Sc, hSb.union hSc, fun y hy t => by
        have e1 := dSb y fun h => hy (Or.inl h)
        have e2 := (dSc y fun h => hy (Or.inr h)).sub e1
        exact ⟨e1.add (e2.const_smul t), e2⟩⟩ }
  have S := stokes ha H P0 Q0 d0 fun t ht x y _ => far t ht x y
  have e1 := hb.per 0; have e2 := hc.per 0
  rw [zero_add] at e1 e2
  have z : (∫ x in (0:ℝ)..P, ∫ t in (0:ℝ)..1, (Fl a a' (fun t y => b y + t • (c y - b y)) (fun _ y => c y - b y) x Q t
      - Fl a a' (fun t y => b y + t • (c y - b y)) (fun _ y => c y - b y) x 0 t)) = 0 := by
    simp only [Fl, e1, e2, sub_self]; simp
  rw [z] at S
  unfold gi
  simp only [Om, zero_smul, add_zero, one_smul, add_sub_cancel] at S
  linarith
end Ropelength
