/- If two push-offs differ only on a short window, the difference of the Gauss integrals is a flux through the curve. -/
import Ropelength.LinkingInv
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

theorem int_congr_off {f g : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, x ∉ S → f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((hS.union (countable_singleton b)).measure_zero volume)] with x hx hx'
  rw [uIoc_of_le hab] at hx'
  exact h x ⟨hx'.1, lt_of_le_of_ne hx'.2 fun e => hx (Or.inr e)⟩ fun k => hx (Or.inl k)

theorem integrable_any {f : ℝ → ℝ} (m : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rcases le_total a b with l | l
  · exact integrable_box m l fun x _ => h x
  · exact (integrable_box m l fun x _ => h x).symm

variable {P Q d α : ℝ} {a a' b0 b0' b1 b1' : ℝ → E3} {B By Bt Bty : ℝ → ℝ → E3}

/-- the integrand of the Gauss integral is bounded and measurable -/
theorem gauss_integrand {R : ℝ} {b b' : ℝ → E3} (ha : Curve P a a') (hb : Curve R b b') (d0 : 0 < d) (far : ∀ x y, d ≤ ‖a x - b y‖) :
    (Measurable fun q : ℝ × ℝ => det3 (a' q.1) (b' q.2) (field (a q.1 - b q.2))) ∧ ∃ C, ∀ x y, |det3 (a' x) (b' y) (field (a x - b y))| ≤ C := by
  obtain ⟨A, A0, hA⟩ := ha.bdd
  obtain ⟨C, C0, hC⟩ := hb.bdd
  refine ⟨meas_det3 (ha.meas.comp measurable_fst) (hb.meas.comp measurable_snd)
      (meas_field ((ha.cont.measurable.comp measurable_fst).sub (hb.cont.measurable.comp measurable_snd))), 6 * (A * C * (d^2)⁻¹), fun x y => ?_⟩
  refine (det3_bound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact mul_le_mul (mul_le_mul (hA x) (hC y) (norm_nonneg _) A0) (field_bound d0 (far x y)) (norm_nonneg _) (mul_nonneg A0 C0)

theorem line_integrable {R C : ℝ} {b b' : ℝ → E3} (hb : Curve R b b') (x : ℝ) (h : ∀ y, |det3 (a' x) (b' y) (field (a x - b y))| ≤ C) (u v : ℝ) :
    IntervalIntegrable (fun y => det3 (a' x) (b' y) (field (a x - b y))) volume u v :=
  integrable_any (meas_det3 measurable_const hb.meas (meas_field (measurable_const.sub hb.cont.measurable))) h u v

theorem inner_integrable {f : ℝ → ℝ → ℝ} (m : Measurable fun q : ℝ × ℝ => f q.1 q.2) {C : ℝ} (h : ∀ x y, |f x y| ≤ C) (R0 : 0 < Q) (u v : ℝ) :
    IntervalIntegrable (fun x => ∫ y in (0:ℝ)..Q, f x y) volume u v := by
  refine integrable_any ?_ (C := C * (Q - 0)) (fun x => integral_box_bound R0.le fun y _ => h x y) u v
  simp only [intervalIntegral.integral_of_le R0.le]
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem window (P0 : 0 < P) (Q0 : 0 < Q) (α0 : 0 ≤ α) (αQ : α + Q ≤ P) (ha : Curve P a a') (h0 : Curve P b0 b0') (h1 : Curve P b1 b1')
    (H : Moving Q B By Bt Bty) (e0 : ∀ y ∈ Icc 0 Q, B 0 y = b0 (α + y)) (e1 : ∀ y ∈ Icc 0 Q, B 1 y = b1 (α + y))
    (off : ∀ y ∈ Icc 0 P, y ≤ α ∨ α + Q ≤ y → b1 y = b0 y) (d0 : 0 < d) (f0 : ∀ x y, d ≤ ‖a x - b0 y‖) (f1 : ∀ x y, d ≤ ‖a x - b1 y‖)
    (far : ∀ t ∈ I01, ∀ x, ∀ y ∈ Icc 0 Q, d ≤ ‖a x - B t y‖) :
    gi P P a a' b1 b1' - gi P P a a' b0 b0' = ∫ x in (0:ℝ)..P, ∫ t in (0:ℝ)..1, (Fl a a' B Bt x Q t - Fl a a' B Bt x 0 t) := by
  rw [← stokes ha H P0 Q0 d0 far]
  obtain ⟨m0, C0, k0⟩ := gauss_integrand ha h0 d0 f0
  obtain ⟨m1', C1, k1⟩ := gauss_integrand ha h1 d0 f1
  obtain ⟨S0, hS0, D0⟩ := h0.der
  obtain ⟨S1, hS1, D1⟩ := h1.der
  obtain ⟨R, hR, DR⟩ := H.dy
  -- the part in the window
  have win : ∀ (k : ℝ) (b b' : ℝ → E3) (U : Set ℝ), U.Countable → (∀ x ∉ U, HasDerivAt b (b' x) x) → (∀ y ∈ Icc 0 Q, B k y = b (α + y)) → ∀ x,
      (∫ y in (0:ℝ)..Q, Om a a' B By x y k) = ∫ y in α..α+Q, det3 (a' x) (b' y) (field (a x - b y)) := fun k b b' U hU Db e x => by
    have s := intervalIntegral.integral_comp_add_left (a := 0) (b := Q) (fun y => det3 (a' x) (b' y) (field (a x - b y))) α
    rw [add_zero] at s
    rw [← s]
    refine int_congr_off (S := R ∪ (fun y => α + y) ⁻¹' U) (hR.union (hU.preimage (add_right_injective α))) Q0.le fun y hy ny => ?_
    have d1 := (DR y (fun h => ny (Or.inl h)) k).1
    have d2 := (Db (α + y) fun h => ny (Or.inr h)).comp_const_add α y
    have ev : (fun y => b (α + y)) =ᶠ[𝓝 y] B k := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using (e z (Ioo_subset_Icc_self hz)).symm
    have := (d2.congr_of_eventuallyEq ev.symm).unique d1
    unfold Om; rw [e y (Ioo_subset_Icc_self hy), this]
  -- the part outside
  have out : ∀ u w, 0 ≤ u → u ≤ w → w ≤ P → (w ≤ α ∨ α + Q ≤ u) → ∀ x,
      (∫ y in u..w, det3 (a' x) (b1' y) (field (a x - b1 y))) = ∫ y in u..w, det3 (a' x) (b0' y) (field (a x - b0 y)) := fun u w u0 uw wP h x => by
    refine int_congr_off (hS0.union hS1) uw fun y hy ny => ?_
    have same : ∀ z ∈ Ioo u w, b1 z = b0 z := fun z hz => off z ⟨by linarith [hz.1], by linarith [hz.2]⟩ (h.imp (fun k => by linarith [hz.2]) fun k => by linarith [hz.1])
    have ev : b0 =ᶠ[𝓝 y] b1 := by filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using (same z hz).symm
    have := ((D1 y fun h => ny (Or.inr h)).congr_of_eventuallyEq ev).unique (D0 y fun h => ny (Or.inl h))
    rw [same y hy, this]
  have line : ∀ x, (∫ y in (0:ℝ)..P, det3 (a' x) (b1' y) (field (a x - b1 y))) - (∫ y in (0:ℝ)..P, det3 (a' x) (b0' y) (field (a x - b0 y)))
      = (∫ y in (0:ℝ)..Q, Om a a' B By x y 1) - ∫ y in (0:ℝ)..Q, Om a a' B By x y 0 := fun x => by
    have i0 := line_integrable h0 x (k0 x)
    have i1 := line_integrable h1 x (k1 x)
    rw [win 1 b1 b1' S1 hS1 D1 e1 x, win 0 b0 b0' S0 hS0 D0 e0 x]
    rw [← intervalIntegral.integral_add_adjacent_intervals (i0 0 α) (i0 α P), ← intervalIntegral.integral_add_adjacent_intervals (i0 α (α+Q)) (i0 (α+Q) P),
      ← intervalIntegral.integral_add_adjacent_intervals (i1 0 α) (i1 α P), ← intervalIntegral.integral_add_adjacent_intervals (i1 α (α+Q)) (i1 (α+Q) P),
      out 0 α le_rfl α0 (by linarith) (Or.inl le_rfl) x, out (α+Q) P (by linarith) αQ le_rfl (Or.inr le_rfl) x]
    ring
  have j0 := inner_integrable m0 k0 P0 0 P
  have j1 := inner_integrable m1' k1 P0 0 P
  have mO := (meas_moving ha H).2.2
  obtain ⟨C, hC⟩ := bound_moving ha H d0 far
  have o : ∀ t ∈ I01, IntervalIntegrable (fun x => ∫ y in (0:ℝ)..Q, Om a a' B By x y t) volume 0 P := fun t ht => by
    refine integrable_any ?_ (C := C * (Q - 0)) (fun x => integral_box_bound Q0.le fun y hy => (hC x y hy t ht).2.2) 0 P
    simp only [intervalIntegral.integral_of_le Q0.le]
    exact (mO.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := t))))).stronglyMeasurable.integral_prod_right'.measurable
  unfold gi
  rw [← intervalIntegral.integral_sub j1 j0, ← intervalIntegral.integral_sub (o 1 ⟨zero_le_one, le_rfl⟩) (o 0 ⟨le_rfl, zero_le_one⟩)]
  exact intervalIntegral.integral_congr fun x _ => line x
end Ropelength
