import Ropelength.LinkingInv
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Ropelength

/-- the circle of radius `ε` around `p` in the plane of `ν`, `w`, run through `W` times -/
noncomputable def mer (p ν w : E3) (W : ℤ) (ε t : ℝ) : E3 := p + ε • (cos (2 * π * W * t) • ν + sin (2 * π * W * t) • w)
noncomputable def mer' (ν w : E3) (W : ℤ) (ε t : ℝ) : E3 := (ε * (2 * π * W)) • (-sin (2 * π * W * t) • ν + cos (2 * π * W * t) • w)

theorem mr_cont (p ν w : E3) (W : ℤ) (ε : ℝ) : Continuous (mer p ν w W ε) := by
  unfold mer; fun_prop

theorem mr'_cont (ν w : E3) (W : ℤ) (ε : ℝ) : Continuous (mer' ν w W ε) := by
  unfold mer'; fun_prop

theorem mr_per (p ν w : E3) (W : ℤ) (ε : ℝ) : Function.Periodic (mer p ν w W ε) 1 := by
  intro t
  have e : ∀ s : ℝ, 2 * π * W * (s + 1) = 2 * π * W * s + (W : ℝ) * (2 * π) := fun s => by ring
  unfold mer
  simp only [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem mr'_bd (ν w : E3) (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (W : ℤ) (ε t : ℝ) :
    ‖mer' ν w W ε t‖ ≤ 2 * |ε * (2 * π * W)| := by
  unfold mer'
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖(-sin (2 * π * W * t)) • ν + cos (2 * π * W * t) • w‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hν, hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    linarith [Real.abs_sin_le_one (2 * π * W * t), Real.abs_cos_le_one (2 * π * W * t)]
  calc |ε * (2 * π * W)| * ‖(-sin (2 * π * W * t)) • ν + cos (2 * π * W * t) • w‖
      ≤ |ε * (2 * π * W)| * 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * |ε * (2 * π * W)| := mul_comm _ _

theorem mr_deriv (p ν w : E3) (W : ℤ) (ε t : ℝ) : HasDerivAt (mer p ν w W ε) (mer' ν w W ε t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * π * W * s) (2 * π * W) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π * (W : ℝ))
  have h2 := ((((h1.cos).smul_const ν).add ((h1.sin).smul_const w)).const_smul ε).const_add p
  refine h2.congr_deriv ?_
  unfold mer'
  beta_reduce
  module

theorem mr_curve (p ν w : E3) (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (W : ℤ) (ε : ℝ) :
    Curve 1 (mer p ν w W ε) (mer' ν w W ε) :=
  { cont := mr_cont p ν w W ε
    per := mr_per p ν w W ε
    meas := (mr'_cont ν w W ε).measurable
    bdd := ⟨2 * |ε * (2 * π * W)|, by positivity, fun t => mr'_bd ν w hν hw W ε t⟩
    der := ⟨∅, countable_empty, fun x _ => mr_deriv p ν w W ε x⟩ }

theorem mr_unit {v ν w : E3} (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (vν : ⟪v, ν⟫ = 0) (vw : ⟪v, w⟫ = 0)
    (νw : ⟪ν, w⟫ = 0) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖a • ν + b • w‖ = 1 ∧ ⟪v, a • ν + b • w⟫ = 0 := by
  refine ⟨?_, ?_⟩
  · have h2 : ‖a • ν + b • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, νw, hν, hw]
      simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero] <;> linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, vν, vw]; ring

theorem mr_dist_sq {v u : E3} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (vu : ⟪v, u⟫ = 0) (H ρ : ℝ) :
    ‖H • v - ρ • u‖ ^ 2 = H ^ 2 + ρ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, vu, hv, hu]
  simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, sub_zero] <;> ring

theorem mr_line {g : ℝ → E3} {p v u : E3} {r ε e ρ : ℝ} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (vu : ⟪v, u⟫ = 0)
    (hr : 0 < r) (hε : ε ≤ r / 2) (he : 0 < e) (hρ1 : e ≤ ρ) (hρ2 : ρ ≤ ε) (x : ℝ)
    (hs : (∃ h0 : ℝ, g x = p + h0 • v) ∨ r ≤ ‖g x - p‖) : min e (r / 2) ≤ ‖g x - (p + ρ • u)‖ := by
  have ρ0 : 0 ≤ ρ := (he.trans_le hρ1).le
  rcases hs with ⟨h0, hx⟩ | hx
  · have h2 := mr_dist_sq hv hu vu h0 ρ
    have hd : ρ ≤ ‖h0 • v - ρ • u‖ := by
      nlinarith [norm_nonneg (h0 • v - ρ • u), sq_nonneg h0]
    have e2 : g x - (p + ρ • u) = h0 • v - ρ • u := by rw [hx]; abel
    rw [e2]; exact (min_le_left _ _).trans (hρ1.trans hd)
  · have n1 := norm_sub_norm_le (g x - p) (ρ • u)
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ρ0] at n1
    have e2 : g x - (p + ρ • u) = (g x - p) - ρ • u := by abel
    rw [e2]; exact (min_le_right _ _).trans (by linarith)

theorem mr_split {P A B : ℝ} {g : ℝ → E3} {p v : E3} {H : ℝ → ℝ} {r : ℝ} (P0 : 0 < P)
    (per : Function.Periodic g P) (h3 : B < A + P) (gH : ∀ x ∈ Icc A B, g x = p + H x • v)
    (hr : ∀ x ∈ Icc B (A + P), r ≤ ‖g x - p‖) (x : ℝ) :
    (∃ h0 : ℝ, g x = p + h0 • v) ∨ r ≤ ‖g x - p‖ := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x A
  rw [zsmul_eq_mul] at hm
  rw [← per.int_mul m x]
  by_cases hy : x + m * P ≤ B
  · exact Or.inl ⟨H _, gH _ ⟨hm.1, hy⟩⟩
  · exact Or.inr (hr _ ⟨(not_le.1 hy).le, hm.2.le⟩)

theorem mr_exists_r {A B P : ℝ} {g : ℝ → E3} {p : E3} (hg : Continuous g) (hBA : B < A + P)
    (ne : ∀ x ∈ Icc B (A + P), g x ≠ p) : ∃ r > 0, ∀ x ∈ Icc B (A + P), r ≤ ‖g x - p‖ := by
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := B) (b := A + P)).exists_isMinOn ⟨B, left_mem_Icc.2 hBA.le⟩
    (by fun_prop : Continuous fun x => ‖g x - p‖).continuousOn
  exact ⟨‖g x0 - p‖, norm_pos_iff.2 (sub_ne_zero.2 (ne x0 hx0)), fun x hx => hmin hx⟩

theorem mr_lower {g : ℝ → E3} {p v ν w : E3} (hv : ‖v‖ = 1) (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1)
    (vν : ⟪v, ν⟫ = 0) (vw : ⟪v, w⟫ = 0) (νw : ⟪ν, w⟫ = 0) {r : ℝ} (r0 : 0 < r)
    (hs : ∀ x, (∃ h0 : ℝ, g x = p + h0 • v) ∨ r ≤ ‖g x - p‖) (W : ℤ) {ε : ℝ} (hε : ε ≤ r / 2)
    (ε0 : 0 < ε) (x y : ℝ) : ε ≤ ‖g x - mer p ν w W ε y‖ := by
  obtain ⟨hu1, hu2⟩ := mr_unit (v := v) hν hw vν vw νw (Real.cos_sq_add_sin_sq (2 * π * W * y))
  have := mr_line hv hu1 hu2 r0 hε ε0 le_rfl le_rfl x (hs x)
  rw [min_eq_left hε] at this
  exact this

theorem mr_far {g : ℝ → E3} {p v ν w : E3} (hv : ‖v‖ = 1) (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1)
    (vν : ⟪v, ν⟫ = 0) (vw : ⟪v, w⟫ = 0) (νw : ⟪ν, w⟫ = 0) {r ε : ℝ} (hε : ε ≤ r / 2) (ε0 : 0 ≤ ε)
    (x : ℝ) (hx : r ≤ ‖g x - p‖) (W : ℤ) (y : ℝ) : r / 2 ≤ ‖g x - mer p ν w W ε y‖ := by
  obtain ⟨hu1, -⟩ := mr_unit (v := v) hν hw vν vw νw (Real.cos_sq_add_sin_sq (2 * π * W * y))
  have n1 := norm_sub_norm_le (g x - p) (ε • (cos (2 * π * W * y) • ν + sin (2 * π * W * y) • w))
  rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_nonneg ε0] at n1
  have e : g x - mer p ν w W ε y = (g x - p) - ε • (cos (2 * π * W * y) • ν + sin (2 * π * W * y) • w) := by
    unfold mer; abel
  rw [e]; linarith

theorem mr_lin (p ν w : E3) (W : ℤ) (e1 e2 t y : ℝ) :
    mer p ν w W e1 y + t • (mer p ν w W e2 y - mer p ν w W e1 y) =
      p + (e1 + t * (e2 - e1)) • (cos (2 * π * W * y) • ν + sin (2 * π * W * y) • w) := by
  unfold mer; module

theorem mr_gi_const {P : ℝ} {g g' : ℝ → E3} (hg : Curve P g g') (P0 : 0 < P) {p ν w v : E3}
    (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (vν : ⟪v, ν⟫ = 0) (vw : ⟪v, w⟫ = 0) (νw : ⟪ν, w⟫ = 0)
    {r : ℝ} (r0 : 0 < r) (hs : ∀ x, (∃ h0 : ℝ, g x = p + h0 • v) ∨ r ≤ ‖g x - p‖) (W : ℤ) {e1 e2 : ℝ}
    (h1 : 0 < e1) (h2 : e1 ≤ e2) (h3 : e2 ≤ r / 2) :
    gi P 1 g g' (mer p ν w W e1) (mer' ν w W e1) = gi P 1 g g' (mer p ν w W e2) (mer' ν w W e2) := by
  refine straight hg (mr_curve p ν w hν hw W e1) (mr_curve p ν w hν hw W e2) P0 one_pos
    (lt_min h1 (half_pos r0)) ?_
  intro t ht x y
  obtain ⟨hu1, hu2⟩ := mr_unit (v := v) hν hw vν vw νw (Real.cos_sq_add_sin_sq (2 * π * W * y))
  rw [mr_lin]
  exact mr_line hv hu1 hu2 r0 h3 h1 (le_add_of_nonneg_right (mul_nonneg ht.1 (by linarith)))
    (by nlinarith [ht.2]) x (hs x)

theorem mr_det_smul (a b c : E3) (t : ℝ) : det3 a b (t • c) = t * det3 a b c := by
  simp only [det3_coord, PiLp.smul_apply, smul_eq_mul]; ring

theorem mr_det_key {v ν w : E3} (W : ℤ) (ε H H' y : ℝ) :
    det3 (H' • v) (mer' ν w W ε y) (H • v - ε • (cos (2 * π * W * y) • ν + sin (2 * π * W * y) • w)) =
      2 * π * W * H' * ε ^ 2 * det3 v ν w * (cos (2 * π * W * y) ^ 2 + sin (2 * π * W * y) ^ 2) := by
  unfold mer'
  simp only [det3_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- the inner integral of the Gauss integrand, as a function of the outer parameter -/
noncomputable def mrGf (p ν w : E3) (W : ℤ) (ε : ℝ) (g g' : ℝ → E3) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, det3 (g' x) (mer' ν w W ε y) (field (g x - mer p ν w W ε y))

theorem mrGf_gi {P : ℝ} (p ν w : E3) (W : ℤ) (ε : ℝ) (g g' : ℝ → E3) :
    gi P 1 g g' (mer p ν w W ε) (mer' ν w W ε) = ∫ x in (0:ℝ)..P, mrGf p ν w W ε g g' x := rfl

theorem mrGf_meas {P : ℝ} {g g' : ℝ → E3} (hg : Curve P g g') (p ν w : E3) (W : ℤ) (ε : ℝ) :
    Measurable (mrGf p ν w W ε g g') := by
  unfold mrGf
  have mΦ : Measurable fun q : ℝ × ℝ × ℝ => det3 (g' q.1) (mer' ν w W ε q.2.2) (field (g q.1 - mer p ν w W ε q.2.2)) :=
    meas_det3 (hg.meas.comp measurable_fst) ((mr'_cont ν w W ε).measurable.comp (measurable_snd.comp measurable_snd))
      (meas_field ((hg.cont.measurable.comp measurable_fst).sub
        ((mr_cont p ν w W ε).measurable.comp (measurable_snd.comp measurable_snd))))
  have h := (meas3 (f := fun x _ t => det3 (g' x) (mer' ν w W ε t) (field (g x - mer p ν w W ε t))) mΦ).2.2.2.2.2
  have hm2 : Measurable fun x : ℝ => ((x, (0:ℝ)) : ℝ × ℝ) := measurable_id.prodMk measurable_const
  have h2 := h.comp hm2
  exact h2

theorem mrGf_le {g g' : ℝ → E3} {p ν w : E3} (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (W : ℤ) {ε : ℝ} (x : ℝ)
    {C d : ℝ} (C0 : 0 ≤ C) (hC : ‖g' x‖ ≤ C) (d0 : 0 < d)
    (hd : ∀ y ∈ Icc (0:ℝ) 1, d ≤ ‖g x - mer p ν w W ε y‖) :
    |mrGf p ν w W ε g g' x| ≤ 6 * (C * (2 * |ε * (2 * π * W)|) * (d ^ 2)⁻¹) := by
  have hbd : ∀ y ∈ Icc (0:ℝ) 1, |det3 (g' x) (mer' ν w W ε y) (field (g x - mer p ν w W ε y))| ≤
      6 * (C * (2 * |ε * (2 * π * W)|) * (d ^ 2)⁻¹) := by
    intro y hy
    have b1 := det3_bound (g' x) (mer' ν w W ε y) (field (g x - mer p ν w W ε y))
    have b2 := mr'_bd ν w hν hw W ε y
    have b3 := field_bound d0 (hd y hy)
    have b4 : ‖g' x‖ * ‖mer' ν w W ε y‖ * ‖field (g x - mer p ν w W ε y)‖ ≤
        C * (2 * |ε * (2 * π * W)|) * (d ^ 2)⁻¹ :=
      mul_le_mul (mul_le_mul hC b2 (norm_nonneg _) C0) b3 (norm_nonneg _) (mul_nonneg C0 (by positivity))
    exact b1.trans (mul_le_mul_of_nonneg_left b4 (by norm_num))
  have hb := integral_box_bound (f := fun y => det3 (g' x) (mer' ν w W ε y) (field (g x - mer p ν w W ε y)))
    zero_le_one hbd
  unfold mrGf
  rw [sub_zero, mul_one] at hb
  exact hb

theorem mrGf_per {P : ℝ} {g g' : ℝ → E3} (hg : Curve P g g') (p ν w : E3) (W : ℤ) (ε : ℝ) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ x ∉ S, mrGf p ν w W ε g g' (x + P) = mrGf p ν w W ε g g' x := by
  obtain ⟨S, hS, dS⟩ := hg.der
  refine ⟨S ∪ (fun x => x + P) ⁻¹' S, hS.union (hS.preimage (add_left_injective P)), fun x hx => ?_⟩
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hx
  have d1 := dS x hx.1
  have d2 := dS (x + P) hx.2
  have e : g' (x + P) = g' x := by
    have h3 : HasDerivAt (fun t => g (t + P)) (g' (x + P)) x := d2.comp_add_const x P
    have h4 : (fun t => g (t + P)) = g := funext fun t => hg.per t
    rw [h4] at h3
    exact (d1.unique h3).symm
  unfold mrGf
  rw [e, hg.per x]

theorem mr_ii {f : ℝ → ℝ} (m : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rcases le_total a b with hab | hab
  · exact integrable_box m hab (fun x _ => hC x)
  · exact (integrable_box m hab (fun x _ => hC x)).symm

theorem mr_shift {P : ℝ} {F : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (hF : ∀ x ∉ S, F (x + P) = F x)
    (m : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) (a : ℝ) :
    ∫ x in a..a + P, F x = ∫ x in (0:ℝ)..P, F x := by
  have i := fun a b => mr_ii m hC a b
  have e1 := intervalIntegral.integral_add_adjacent_intervals (i 0 P) (i P (a + P))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (i 0 a) (i a (a + P))
  have e3 : ∫ x in (0:ℝ)..a, F (x + P) = ∫ x in P..a + P, F x := by
    rw [intervalIntegral.integral_comp_add_right]; simp
  have e4 : ∫ x in (0:ℝ)..a, F (x + P) = ∫ x in (0:ℝ)..a, F x := ae_int hS hF 0 a
  linarith

theorem mr_F1 {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    HasDerivAt (fun h : ℝ => h / √(h ^ 2 + ε ^ 2)) (ε ^ 2 / (√(h ^ 2 + ε ^ 2)) ^ 3) h := by
  have hp : 0 < h ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg h) (pow_pos hε 2)
  have hs : 0 < √(h ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hp
  have d1 : HasDerivAt (fun h : ℝ => h ^ 2 + ε ^ 2) (2 * h) h := by
    simpa using (hasDerivAt_pow 2 h).add_const (ε ^ 2)
  have d3 := (hasDerivAt_id' h).div (d1.sqrt hp.ne') hs.ne'
  refine HasDerivAt.congr_deriv d3 ?_
  have hsq : √(h ^ 2 + ε ^ 2) ^ 2 = h ^ 2 + ε ^ 2 := Real.sq_sqrt hp.le
  generalize √(h ^ 2 + ε ^ 2) = s at hsq hs ⊢
  have hs0 : s ≠ 0 := hs.ne'
  have he : ε ^ 2 = s ^ 2 - h ^ 2 := by linarith
  rw [he]
  field_simp

theorem mr_near {A B : ℝ} {H H' : ℝ → ℝ} {ε : ℝ} (W : ℝ) (hε : 0 < ε)
    (dH : ∀ x ∈ Icc A B, HasDerivWithinAt H (H' x) (Icc A B) x)
    (cH : ContinuousOn H' (Icc A B)) (hAB : A ≤ B) :
    ∫ x in A..B, 2 * π * W * (ε ^ 2 / (√(H x ^ 2 + ε ^ 2)) ^ 3) * H' x =
      2 * π * W * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2)) := by
  have hHc : ContinuousOn H (Icc A B) := fun x hx => (dH x hx).continuousWithinAt
  have hF : ∀ x ∈ Ioo A B, HasDerivAt (fun x => 2 * π * W * (H x / √(H x ^ 2 + ε ^ 2)))
      (2 * π * W * (ε ^ 2 / (√(H x ^ 2 + ε ^ 2)) ^ 3) * H' x) x := by
    intro x hx
    have hH : HasDerivAt H (H' x) x := (dH x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact (((mr_F1 hε (H x)).comp x hH).const_mul (2 * π * W)).congr_deriv (by ring)
  have hc1 : Continuous (fun h : ℝ => h / √(h ^ 2 + ε ^ 2)) := by
    refine Continuous.div continuous_id (by fun_prop) (fun h => ?_)
    exact (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg h) (pow_pos hε 2))).ne'
  have hcont : ContinuousOn (fun x => 2 * π * W * (H x / √(H x ^ 2 + ε ^ 2))) (Icc A B) :=
    continuousOn_const.mul (hc1.comp_continuousOn hHc)
  have hc2 : Continuous (fun h : ℝ => ε ^ 2 / (√(h ^ 2 + ε ^ 2)) ^ 3) := by
    refine Continuous.div continuous_const (by fun_prop) (fun h => ?_)
    exact (pow_pos (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg h) (pow_pos hε 2))) 3).ne'
  have hint : IntervalIntegrable (fun x => 2 * π * W * (ε ^ 2 / (√(H x ^ 2 + ε ^ 2)) ^ 3) * H' x) volume A B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hAB]
    exact (continuousOn_const.mul (hc2.comp_continuousOn hHc)).mul cH
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hAB hcont hF hint]
  ring

theorem mrGf_near {g g' : ℝ → E3} {p ν w v : E3} (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (vν : ⟪v, ν⟫ = 0) (vw : ⟪v, w⟫ = 0) (νw : ⟪ν, w⟫ = 0) (D : det3 v ν w = 1) (W : ℤ) {ε H H' : ℝ}
    (x : ℝ) (hx : g x = p + H • v) (hx' : g' x = H' • v) :
    mrGf p ν w W ε g g' x = 2 * π * W * (ε ^ 2 / (√(H ^ 2 + ε ^ 2)) ^ 3) * H' := by
  have key : ∀ y : ℝ, det3 (g' x) (mer' ν w W ε y) (field (g x - mer p ν w W ε y)) =
      2 * π * W * H' * ε ^ 2 * ((√(H ^ 2 + ε ^ 2)) ^ 3)⁻¹ := by
    intro y
    obtain ⟨hu, hvu⟩ := mr_unit (v := v) hν hw vν vw νw (Real.cos_sq_add_sin_sq (2 * π * W * y))
    have hr : g x - mer p ν w W ε y =
        H • v - ε • (cos (2 * π * W * y) • ν + sin (2 * π * W * y) • w) := by
      rw [hx]; unfold mer; abel
    have hn : ‖g x - mer p ν w W ε y‖ = √(H ^ 2 + ε ^ 2) := by
      rw [hr, ← mr_dist_sq hv hu hvu H ε, Real.sqrt_sq (norm_nonneg _)]
    unfold field
    rw [hn, hx', mr_det_smul, hr, mr_det_key, D, Real.cos_sq_add_sin_sq]
    ring
  unfold mrGf
  simp only [key, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

theorem mr_H_mono {A B : ℝ} {H H' : ℝ → ℝ} (dH : ∀ x ∈ Icc A B, HasDerivWithinAt H (H' x) (Icc A B) x)
    (pH : ∀ x ∈ Icc A B, 0 < H' x) : StrictMonoOn H (Icc A B) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc A B) (fun x hx => (dH x hx).continuousWithinAt)
    (fun x hx => (dH x (interior_subset hx)).mono interior_subset) (fun x hx => pH x (interior_subset hx))

theorem mr_g'_eq {g g' : ℝ → E3} {S : Set ℝ} (dS : ∀ x ∉ S, HasDerivAt g (g' x) x) {p v : E3} {A B : ℝ}
    {H H' : ℝ → ℝ} (gH : ∀ x ∈ Icc A B, g x = p + H x • v)
    (dH : ∀ x ∈ Icc A B, HasDerivWithinAt H (H' x) (Icc A B) x) {x : ℝ} (hx : x ∈ Ioo A B) (hxS : x ∉ S) :
    g' x = H' x • v := by
  have hH : HasDerivAt H (H' x) x := (dH x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have h1 : HasDerivAt (fun t => p + H t • v) (H' x • v) x := (hH.smul_const v).const_add p
  have h2 : HasDerivAt g (H' x • v) x :=
    h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) gH)
  exact (dS x hxS).unique h2

theorem meridian {P : ℝ} (P0 : 0 < P) {g g' : ℝ → E3} (hg : Curve P g g') {v ν w : E3} (nv : ‖v‖ = 1) (nν : ‖ν‖ = 1) (nw : ‖w‖ = 1)
    (vν : ⟪v, ν⟫ = 0) (vw : ⟪v, w⟫ = 0) (νw : ⟪ν, w⟫ = 0) (or : det3 v ν w = 1) {A B x0 : ℝ} (h1 : A < x0) (h2 : x0 < B) (h3 : B < A + P)
    {H H' : ℝ → ℝ} (gH : ∀ x ∈ Icc A B, g x = g x0 + H x • v) (dH : ∀ x ∈ Icc A B, HasDerivWithinAt H (H' x) (Icc A B) x)
    (cH : ContinuousOn H' (Icc A B)) (pH : ∀ x ∈ Icc A B, 0 < H' x) (ne : ∀ x ∈ Icc B (A + P), g x ≠ g x0) (W : ℤ) :
    ∃ ε0 > 0, ∀ ε ∈ Ioo 0 ε0, (∀ x t, g x ≠ mer (g x0) ν w W ε t) ∧ gi P 1 g g' (mer (g x0) ν w W ε) (mer' ν w W ε) = 4 * π * W := by
  set p := g x0 with hp
  have hv0 : v ≠ 0 := by rintro rfl; simp at nv
  have hxI : x0 ∈ Icc A B := ⟨h1.le, h2.le⟩
  have hAI : A ∈ Icc A B := ⟨le_rfl, (h1.trans h2).le⟩
  have hBI : B ∈ Icc A B := ⟨(h1.trans h2).le, le_rfl⟩
  have hH0 : H x0 = 0 := by
    have e : p = p + H x0 • v := gH x0 hxI
    have h' : H x0 • v = 0 := by simpa using e.symm
    exact (smul_eq_zero.1 h').resolve_right hv0
  have mono := mr_H_mono dH pH
  have HA0 : H A < 0 := by have := mono hAI hxI h1; linarith
  have HB0 : 0 < H B := by have := mono hxI hBI h2; linarith
  obtain ⟨r, r0, hr⟩ := mr_exists_r hg.cont h3 ne
  have hs : ∀ x, (∃ h0 : ℝ, g x = p + h0 • v) ∨ r ≤ ‖g x - p‖ := fun x => mr_split P0 hg.per h3 gH hr x
  obtain ⟨S, hS, dS⟩ := hg.der
  obtain ⟨Cg, Cg0, hCg⟩ := hg.bdd
  obtain ⟨Kf, hKf⟩ : ∃ K : ℝ, K = 6 * (Cg * (2 * |2 * π * W|) * ((r / 2) ^ 2)⁻¹) * (A + P - B) := ⟨_, rfl⟩
  -- the near part, for every `ε > 0`
  have hnear : ∀ ε : ℝ, 0 < ε → ∫ x in A..B, mrGf p ν w W ε g g' x =
      2 * π * W * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2)) := by
    intro ε hε0
    rw [← mr_near (W := (W:ℝ)) hε0 dH cH (h1.trans h2).le]
    apply intervalIntegral.integral_congr_ae
    have hSB : (S ∪ {A, B}).Countable := hS.union (Set.toFinite _).countable
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hSB.measure_zero volume)] with x hx hxI'
    rw [uIoc_of_le (h1.trans h2).le] at hxI'
    have hx' : x ∉ S ∧ x ≠ A ∧ x ≠ B := by
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx; exact hx
    have hxo : x ∈ Ioo A B := ⟨hxI'.1, lt_of_le_of_ne hxI'.2 hx'.2.2⟩
    exact mrGf_near nν nw nv vν vw νw or W (ε := ε) x (gH x (Ioo_subset_Icc_self hxo))
      (mr_g'_eq dS gH dH hxo hx'.1)
  have decomp : ∀ ε : ℝ, 0 < ε → ε ≤ r / 2 → ∃ F : ℝ,
      gi P 1 g g' (mer p ν w W ε) (mer' ν w W ε) =
        2 * π * W * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2)) + F ∧ |F| ≤ ε * Kf := by
    intro ε hε0 hεr
    obtain ⟨SG, hSG, hper⟩ := mrGf_per hg p ν w W ε
    have bnd : ∀ x, |mrGf p ν w W ε g g' x| ≤ 6 * (Cg * (2 * |ε * (2 * π * W)|) * (ε ^ 2)⁻¹) :=
      fun x => mrGf_le (g := g) (g' := g') nν nw W (ε := ε) x Cg0 (hCg x) hε0
        (fun y _ => mr_lower nv nν nw vν vw νw r0 hs W hεr hε0 x y)
    have hii : ∀ a b : ℝ, IntervalIntegrable (mrGf p ν w W ε g g') volume a b := fun a b =>
      mr_ii (mrGf_meas hg p ν w W ε) bnd a b
    refine ⟨∫ x in B..(A + P), mrGf p ν w W ε g g' x, ?_, ?_⟩
    · rw [mrGf_gi, ← mr_shift (F := mrGf p ν w W ε g g') hSG hper (mrGf_meas hg p ν w W ε) bnd A,
        ← intervalIntegral.integral_add_adjacent_intervals (hii A B) (hii B (A + P)), hnear ε hε0]
    · have hfpt : ∀ x ∈ Icc B (A + P), |mrGf p ν w W ε g g' x| ≤
          6 * (Cg * (2 * |ε * (2 * π * W)|) * ((r / 2) ^ 2)⁻¹) := fun x hx =>
        mrGf_le (g := g) (g' := g') nν nw W (ε := ε) x Cg0 (hCg x) (half_pos r0)
          (fun y _ => mr_far nv nν nw vν vw νw hεr hε0.le x (hr x hx) W y)
      have Ib := integral_box_bound (f := mrGf p ν w W ε g g') h3.le hfpt
      have hM : 6 * (Cg * (2 * |ε * (2 * π * W)|) * ((r / 2) ^ 2)⁻¹) =
          ε * (6 * (Cg * (2 * |2 * π * W|) * ((r / 2) ^ 2)⁻¹)) := by
        rw [abs_mul, abs_of_pos hε0]; ring
      rw [hM] at Ib
      rw [hKf]
      calc _ ≤ _ := Ib
        _ = ε * (6 * (Cg * (2 * |2 * π * W|) * ((r / 2) ^ 2)⁻¹) * (A + P - B)) := by ring
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = gi P 1 g g' (mer p ν w W (r / 2)) (mer' ν w W (r / 2)) := ⟨_, rfl⟩
  have hconst : ∀ ε : ℝ, 0 < ε → ε ≤ r / 2 →
      gi P 1 g g' (mer p ν w W ε) (mer' ν w W ε) = c := fun ε h0 h1 => by
    rw [hc]; exact mr_gi_const hg P0 nν nw nv vν vw νw r0 hs W h0 h1 le_rfl
  have HB2 : 0 < H B ^ 2 := pow_pos HB0 2
  have HA2 : 0 < H A ^ 2 := by nlinarith
  have cN : Continuous (fun ε : ℝ => 2 * π * (W : ℝ) *
      (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2))) := by
    refine continuous_const.mul (Continuous.sub ?_ ?_)
    · exact continuous_const.div (by fun_prop)
        (fun e => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg HB2 (sq_nonneg e))).ne')
    · exact continuous_const.div (by fun_prop)
        (fun e => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg HA2 (sq_nonneg e))).ne')
  have h0val : 2 * π * (W : ℝ) * (H B / √(H B ^ 2 + 0 ^ 2) - H A / √(H A ^ 2 + 0 ^ 2)) = 4 * π * W := by
    have eB : √(H B ^ 2 + 0 ^ 2) = H B := by simp [Real.sqrt_sq HB0.le]
    have eA : √(H A ^ 2 + 0 ^ 2) = -H A := by simp [Real.sqrt_sq_eq_abs, abs_of_neg HA0]
    rw [eB, eA, div_self HB0.ne', div_neg, div_self HA0.ne]; ring
  have hlim : Tendsto (fun ε : ℝ => |2 * π * (W : ℝ) * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2))
      - 4 * π * W| + Kf * ε) (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (fun ε : ℝ => |2 * π * (W : ℝ) * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2))
        - 4 * π * W| + Kf * ε) (𝓝 0)
        (𝓝 (|2 * π * (W : ℝ) * (H B / √(H B ^ 2 + 0 ^ 2) - H A / √(H A ^ 2 + 0 ^ 2)) - 4 * π * W| + Kf * 0)) :=
      (((cN.sub continuous_const).abs).add (continuous_const.mul continuous_id)).tendsto 0
    rw [h0val] at t1
    simp only [sub_self, abs_zero, mul_zero, add_zero] at t1
    exact t1.mono_left nhdsWithin_le_nhds
  have hc4 : c = 4 * π * W := by
    have hle : ∀ᶠ ε in 𝓝[>] (0:ℝ), |c - 4 * π * W| ≤
        |2 * π * (W : ℝ) * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2)) - 4 * π * W| + Kf * ε := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos r0)] with ε hε
      obtain ⟨F, hF, hFb⟩ := decomp ε hε.1 hε.2.le
      have hcε := hconst ε hε.1 hε.2.le
      have e : c - 4 * π * W = (2 * π * (W : ℝ) * (H B / √(H B ^ 2 + ε ^ 2) - H A / √(H A ^ 2 + ε ^ 2))
          - 4 * π * W) + F := by
        linarith
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    have h0 := ge_of_tendsto hlim hle
    have h00 : |c - 4 * π * W| = 0 := le_antisymm h0 (abs_nonneg _)
    linarith [abs_eq_zero.1 h00]
  refine ⟨r / 2, half_pos r0, fun ε hε => ⟨?_, ?_⟩⟩
  · intro x t hxt
    have hlow := mr_lower nv nν nw vν vw νw r0 hs W hε.2.le hε.1 x t
    rw [← hxt, sub_self, norm_zero] at hlow
    exact absurd hlow (not_le.2 hε.1)
  · rw [hconst ε hε.1 hε.2.le, hc4]
end Ropelength
