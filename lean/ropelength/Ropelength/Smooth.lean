/- Every thick link is a limit of smooth thick links of the same type: average over a short window with a smooth weight, parametrise by arc length, scale a little.
So the link lemma holds for all links of thickness at least 1, not only for smooth links. -/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Ropelength.Robust
import Ropelength.Final
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace Ropelength

/-- a unit field on the line that is 1-Lipschitz and C¹ turns by at most the distance -/
theorem cos_le_inner (N : ℝ → E3) (hN : ContDiff ℝ 1 N) (hu : ∀ x, ‖N x‖ = 1) (hl : LipschitzWith 1 N) (a t : ℝ) (t0 : 0 ≤ t) (tπ : t ≤ π) :
    cos t ≤ ⟪N (a + t), N a⟫ := by
  have cs := abs_le.1 (abs_real_inner_le_norm (N (a+t)) (N a))
  rw [hu, hu, mul_one] at cs
  rcases eq_or_lt_of_le tπ with e | lt
  · rw [e, cos_pi, ← e]; exact cs.1
  have dN : ∀ x, HasDerivAt N (deriv N x) x := fun x => (hN.differentiable le_rfl x).hasDerivAt
  set f : ℝ → ℝ := fun x => -⟪N (a + x), N a⟫ with hf
  have df : ∀ x, HasDerivAt f (-⟪deriv N (a + x), N a⟫) x := fun x => by
    have := ((dN (a + x)).comp_const_add a x).inner ℝ (hasDerivAt_const x (N a))
    simp only [inner_zero_right, zero_add] at this
    exact this.neg
  have key : ∀ᶠ ε in 𝓝[>] (0:ℝ), cos ((1+ε) * t + ε) ≤ ⟪N (a + t), N a⟫ := by
    have c : Tendsto (fun ε : ℝ => (1+ε) * t + ε) (𝓝[>] 0) (𝓝 t) := by
      have : Continuous fun ε : ℝ => (1+ε) * t + ε := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    filter_upwards [c.eventually_lt_const lt, self_mem_nhdsWithin] with ε small ε0
    have ε0 : 0 < ε := ε0
    have dB : ∀ x, HasDerivAt (fun x => -cos ((1+ε) * x + ε)) ((1+ε) * sin ((1+ε) * x + ε)) x := fun x => by
      have h1 : HasDerivAt (fun x => (1+ε) * x + ε) (1+ε) x := by
        simpa using ((hasDerivAt_id x).const_mul (1+ε)).add_const ε
      have := h1.cos.neg
      convert this using 1; ring
    have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f := f) (f' := fun x => -⟪deriv N (a + x), N a⟫)
      (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => (df x).hasDerivWithinAt)
      (B := fun x => -cos ((1+ε) * x + ε)) (B' := fun x => (1+ε) * sin ((1+ε) * x + ε)) (by
        simp only [hf, add_zero, mul_zero, zero_add, real_inner_self_eq_norm_sq, hu]
        have := cos_le_one ε; norm_num; exact this) dB (fun x hx e => by
        have φ0 : 0 < (1+ε) * x + ε := by have := mul_nonneg (by linarith : 0 ≤ 1+ε) hx.1; linarith
        have φ1 : (1+ε) * x + ε < π := by have := mul_le_mul_of_nonneg_left hx.2.le (by linarith : 0 ≤ 1+ε); linarith
        have sp := sin_pos_of_pos_of_lt_pi φ0 φ1
        set φ := (1+ε) * x + ε
        have e : ⟪N (a+x), N a⟫ = cos φ := by simpa [hf] using e
        set D := deriv N (a + x)
        have nD : ‖D‖ ≤ 1 := by simpa using norm_deriv_le_of_lipschitz (x₀ := a + x) hl
        have pD : ⟪N (a+x), D⟫ = 0 := by
          have h := (dN (a+x)).norm_sq
          have c : (fun x => ‖N x‖^2) = fun _ => (1:ℝ) := by funext x; rw [hu]; norm_num
          rw [c] at h
          have := h.unique (hasDerivAt_const _ (1:ℝ))
          linarith
        have r : ⟪D, N a⟫ = ⟪D, N a - cos φ • N (a+x)⟫ := by
          have pD' : ⟪D, N (a+x)⟫ = 0 := by rw [real_inner_comm]; exact pD
          rw [inner_sub_right, real_inner_smul_right, pD', mul_zero, sub_zero]
        have nr : ‖N a - cos φ • N (a+x)‖^2 = sin φ^2 := by
          rw [@norm_sub_sq_real, hu, norm_smul, hu, real_inner_smul_right, real_inner_comm, e, Real.norm_eq_abs, mul_one, sq_abs]
          linarith [sin_sq_add_cos_sq φ]
        have nr' : ‖N a - cos φ • N (a+x)‖ = sin φ := by
          rw [← abs_of_pos sp, ← abs_of_nonneg (norm_nonneg (N a - cos φ • N (a+x)))]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 nr
        have b := abs_le.1 (abs_real_inner_le_norm D (N a - cos φ • N (a+x)))
        rw [nr', ← r] at b
        have : ‖D‖ * sin φ ≤ sin φ := by nlinarith
        nlinarith) (right_mem_Icc.2 t0)
    simp only [hf] at this
    linarith
  have c : Tendsto (fun ε : ℝ => cos ((1+ε) * t + ε)) (𝓝[>] 0) (𝓝 (cos t)) := by
    have : Continuous fun ε : ℝ => cos ((1+ε) * t + ε) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact le_of_tendsto c key

theorem curv_of_lipschitz (N : ℝ → E3) (hN : ContDiff ℝ 1 N) (hu : ∀ x, ‖N x‖ = 1) (hl : LipschitzWith 1 N) (s s' : ℝ) (h : |s - s'| ≤ π) :
    cos (s - s') ≤ ⟪N s, N s'⟫ := by
  rcases le_total s' s with g | g
  · have := cos_le_inner N hN hu hl s' (s - s') (by linarith) (le_of_abs_le h)
    rwa [add_sub_cancel] at this
  · have := cos_le_inner N hN hu hl s (s' - s) (by linarith) (by rw [abs_sub_comm] at h; exact le_of_abs_le h)
    rwa [add_sub_cancel, real_inner_comm, ← cos_neg, neg_sub] at this

/-- the mean over a short window -/
theorem avg_close (f : ℝ → E3) (hf : LipschitzWith 1 f) {δ : ℝ} (δ0 : 0 < δ) (s : ℝ) : ‖δ⁻¹ • (∫ u in s..s+δ, f u) - f s‖ ≤ δ := by
  have e : δ⁻¹ • (∫ u in s..s+δ, f u) - f s = δ⁻¹ • ∫ u in s..s+δ, (f u - f s) := by
    rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_sub, smul_smul, add_sub_cancel_left, inv_mul_cancel₀ δ0.ne', one_smul]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s+δ) (f := fun u => f u - f s) (C := δ) (fun u hu => by
    rw [uIoc_of_le (by linarith)] at hu
    have := hf.dist_le_mul u s
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])] at this
    linarith [hu.2])
  rw [add_sub_cancel_left, abs_of_pos δ0] at b
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ0]
  calc δ⁻¹ * _ ≤ δ⁻¹ * (δ * δ) := mul_le_mul_of_nonneg_left b (inv_nonneg.2 δ0.le)
    _ = δ := by field_simp

/-- arc length parameter, scaled by `lam` -/
theorem arc_param (q : ℝ → ℝ) (cq : Continuous q) (q0 : ∀ s, 0 < q s) (q1 : ∀ s, q s ≤ 1) {P lam : ℝ} (P0 : 0 < P) (l0 : 0 < lam) (pq : Function.Periodic q P) :
    ∃ r : ℝ → ℝ, ∃ Q : ℝ, 0 < Q ∧ Q ≤ lam * P ∧ StrictMono r ∧ (∀ x, r (x + Q) = r x + P) ∧ ∀ x, HasDerivAt r (lam * q (r x))⁻¹ x := by
  let σ : ℝ → ℝ := fun s => lam * ∫ u in (0:ℝ)..s, q u
  have dσ : ∀ s, HasDerivAt σ (lam * q s) s := fun s => (cq.integral_hasStrictDerivAt 0 s).hasDerivAt.const_mul lam
  have mσ : StrictMono σ := strictMono_of_hasDerivAt_pos dσ fun s => mul_pos l0 (q0 s)
  have Q0 : 0 < σ P := by have := mσ P0; simpa [σ] using this
  have pσ : ∀ s, σ (s + P) = σ s + σ P := fun s => by
    have a := intervalIntegral.integral_add_adjacent_intervals (cq.intervalIntegrable (μ := volume) 0 s) (cq.intervalIntegrable s (s + P))
    have b := pq.intervalIntegral_add_eq s 0
    rw [zero_add] at b
    simp only [σ]; rw [← a, b, mul_add]
  have cσ : Continuous σ := continuous_iff_continuousAt.2 fun s => (dσ s).continuousAt
  obtain ⟨r, cr, mr, pr, r1, r2⟩ := Link.inverse P0 Q0 cσ mσ pσ
  refine ⟨r, σ P, Q0, ?_, mr, pr, fun x => ?_⟩
  · have := intervalIntegral.integral_mono_on P0.le (cq.intervalIntegrable (μ := volume) 0 P) (intervalIntegral.intervalIntegrable_const (c := (1:ℝ))) fun u _ => q1 u
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at this
    exact mul_le_mul_of_nonneg_left this l0.le
  · exact HasDerivAt.of_local_left_inverse cr.continuousAt (dσ (r x)) (mul_pos l0 (q0 _)).ne' (Eventually.of_forall r1)

theorem normalize_lip (a b : E3) {c : ℝ} (c0 : 0 < c) (ha : c ≤ ‖a‖) (hb : c ≤ ‖b‖) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ c⁻¹ * ‖a - b‖ := by
  have a0 := c0.trans_le ha
  have b0 := c0.trans_le hb
  have ua : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ a0.ne']
  have ub : ‖‖b‖⁻¹ • b‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ b0.ne']
  have e : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖^2 = (‖a-b‖^2 - (‖a‖ - ‖b‖)^2) * (‖a‖⁻¹ * ‖b‖⁻¹) := by
    rw [@norm_sub_sq_real, ua, ub, @norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
    field_simp; ring
  have i1 : ‖a‖⁻¹ ≤ c⁻¹ := inv_anti₀ c0 ha
  have i2 : ‖b‖⁻¹ ≤ c⁻¹ := inv_anti₀ c0 hb
  have m : ‖a‖⁻¹ * ‖b‖⁻¹ ≤ c⁻¹ * c⁻¹ := mul_le_mul i1 i2 (inv_nonneg.2 b0.le) (inv_nonneg.2 c0.le)
  have p : 0 ≤ ‖a‖⁻¹ * ‖b‖⁻¹ := by positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [e]
  calc _ ≤ ‖a-b‖^2 * (‖a‖⁻¹ * ‖b‖⁻¹) := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (‖a‖ - ‖b‖)]) p
    _ ≤ ‖a-b‖^2 * (c⁻¹ * c⁻¹) := mul_le_mul_of_nonneg_left m (sq_nonneg _)
    _ = _ := by ring

namespace ThickLink
variable {n : ℕ} (K : ThickLink E3 (Fin n))

theorem lipschitz_γ (i) : LipschitzWith 1 (K.γ i) :=
  lipschitzWith_of_nnnorm_deriv_le (fun s => (K.hasDeriv i s).differentiableAt) fun s => by
    rw [(K.hasDeriv i s).deriv, ← NNReal.coe_le_coe, coe_nnnorm, K.unit]; simp

/-- the link averaged with a smooth weight -/
theorem averaged {δ : ℝ} (δ0 : 0 < δ) : ∃ g V, K.Close δ g V ∧ (∀ i, ContDiff ℝ ∞ (V i)) ∧ (∀ i s, ‖V i s‖ ≤ 1) ∧ ∀ i, LipschitzWith 1 (V i) := by
  let φ : ContDiffBump (0:ℝ) := ⟨δ/2, δ, by linarith, by linarith⟩
  let ρ : ℝ → ℝ := φ.normed volume
  have cρ : Continuous ρ := φ.continuous_normed
  have ρ0 : ∀ t, 0 ≤ ρ t := φ.nonneg_normed
  have ρ1 : ∫ t, ρ t = 1 := φ.integral_normed
  have ρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have iρ : Integrable ρ := cρ.integrable_of_hasCompactSupport ρc
  have int : ∀ f : ℝ → E3, Continuous f → Integrable fun t => ρ t • f t := fun f cf => (cρ.smul cf).integrable_of_hasCompactSupport ρc.smul_right
  have bd : ∀ f : ℝ → E3, ∀ C : ℝ, Continuous f → (∀ t, ‖f t‖ ≤ C) → ‖∫ t, ρ t • f t‖ ≤ C := fun f C cf h => by
    refine (norm_integral_le_of_norm_le (iρ.mul_const C) (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ0 t)]; exact mul_le_mul_of_nonneg_left (h t) (ρ0 t)
    · rw [integral_mul_const, ρ1, one_mul]
  let av : (ℝ → E3) → ℝ → E3 := fun f s => ∫ t, ρ t • f (s - t)
  have sh : ∀ (f : ℝ → E3), Continuous f → ∀ s, Continuous fun t => f (s - t) := fun f cf s => cf.comp (by fun_prop)
  have sm : ∀ f : ℝ → E3, Continuous f → ContDiff ℝ ∞ (av f) := fun f cf =>
    ρc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed cf.locallyIntegrable
  have close : ∀ f : ℝ → E3, LipschitzWith 1 f → ∀ s, ‖av f s - f s‖ ≤ δ := fun f hf s => by
    have := φ.dist_normed_convolution_le (μ := volume) (g := f) (x₀ := s) (ε := δ) hf.continuous.aestronglyMeasurable fun x hx => by
      have a := hf.dist_le_mul x s
      rw [NNReal.coe_one, one_mul] at a
      exact a.trans (Metric.mem_ball.1 hx).le
    rw [dist_eq_norm] at this; exact this
  have cT := K.cont
  have uT : ∀ i t, ‖K.T i t‖ ≤ 1 := fun i t => (K.unit i t).le
  refine ⟨fun i => av (K.γ i), fun i => av (K.T i), ⟨fun i s => ?_, fun i => (sm _ (cT i)).continuous, fun i s => ?_, fun i s => close _ (K.lipschitz_γ i) s,
    fun i s => close _ (K.lipschitz_T i) s⟩, fun i => sm _ (cT i), fun i s => bd _ 1 (sh _ (cT i) s) fun t => uT i _, fun i => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s t => ρ t • K.γ i (s - t)) (F' := fun s t => ρ t • K.T i (s - t)) (bound := ρ)
      (ε_pos := one_pos) (Eventually.of_forall fun x => (int _ (sh _ (K.γ_cont i) x)).aestronglyMeasurable) (int _ (sh _ (K.γ_cont i) s))
      (int _ (sh _ (cT i) s)).aestronglyMeasurable (Eventually.of_forall fun t x _ => ?_) iρ (Eventually.of_forall fun t x _ => ?_)).2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ0 t)]; exact mul_le_of_le_one_right (ρ0 t) (uT i _)
    · exact ((K.hasDeriv i (x - t)).comp_sub_const x t).const_smul (ρ t)
  · simp only [av]; congr 1; funext t
    rw [show s + K.ℓ i - t = s - t + K.ℓ i by ring, K.periodic i]
  · rw [NNReal.coe_one, one_mul, dist_eq_norm]
    simp only [av]
    rw [← integral_sub (int _ (sh _ (cT i) x)) (int _ (sh _ (cT i) y))]
    simp only [← smul_sub]
    refine bd _ _ ((sh _ (cT i) x).sub (sh _ (cT i) y)) fun t => ?_
    have := (K.lipschitz_T i).dist_le_mul (x - t) (y - t)
    rwa [NNReal.coe_one, one_mul, dist_sub_right, dist_eq_norm] at this

/-- **Smoothing.** -/
theorem smooth_approx (IE : IsotopyExtension) {lam : ℝ} (hl : 1 < lam) :
    ∃ K' : ThickLink E3 (Fin n), (∀ i, ContDiff ℝ ∞ (K'.T i)) ∧ K'.length ≤ lam * K.length ∧ K.toLink.Equiv K'.toLink := by
  have l0 : 0 < lam := by linarith
  have d2 : 2 / lam < 2 := by rw [div_lt_iff₀ l0]; linarith
  have c1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 1 < lam * (1 - δ)^2 := by
    have : Continuous fun δ : ℝ => lam * (1 - δ)^2 := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt (by simpa using hl)
  have c2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, rob, typ, c1, c2, δ0⟩ := ((K.robust _ d2).and ((K.close_type IE).and (c1.and (c2.and self_mem_nhdsWithin)))).exists
  have δ0 : 0 < δ := δ0
  obtain ⟨g, V, C, sV, V1, lV⟩ := K.averaged δ0
  have c0 : 0 < 1 - δ := by linarith
  have low : ∀ i s, 1 - δ ≤ ‖V i s‖ := fun i s => by
    have b := norm_sub_norm_le (K.T i s) (V i s)
    rw [norm_sub_rev, K.unit] at b
    linarith [C.c1 i s]
  have ne : ∀ i s, V i s ≠ 0 := fun i s => norm_pos_iff.1 (c0.trans_le (low i s))
  choose r Q Q0 Q1 mr pr dr using fun i => arc_param (fun s => ‖V i s‖) (C.cV i).norm (fun s => norm_pos_iff.2 (ne i s)) (V1 i) (K.ℓ_pos i) l0
    (fun s => by simp only [C.perV i s])
  have cr : ∀ i, Continuous (r i) := fun i => continuous_iff_continuousAt.2 fun x => (dr i x).continuousAt
  have per : ∀ i (m : ℤ) x, r i (x + m * Q i) = r i x + m * K.ℓ i := fun i m x => by
    have : Function.Periodic (fun x => r i x - x * (K.ℓ i / Q i)) (Q i) := fun x => by
      have := (Q0 i).ne'
      simp only [pr]; field_simp; ring
    have := this.int_mul m x
    have q := (Q0 i).ne'
    simp only at this
    have e : (x + m * Q i) * (K.ℓ i / Q i) = x * (K.ℓ i / Q i) + m * K.ℓ i := by field_simp
    rw [e] at this; linarith
  let N : Fin n → ℝ → E3 := fun i x => ‖V i (r i x)‖⁻¹ • V i (r i x)
  have uN : ∀ i x, ‖N i x‖ = 1 := fun i x => by
    simp only [N]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne i _))]
  have sr : ∀ i, ContDiff ℝ ∞ (r i) := fun i => by
    have d : deriv (r i) = fun x => (lam * ‖V i (r i x)‖)⁻¹ := funext fun x => (dr i x).deriv
    rw [contDiff_infty]
    intro m
    induction m with
    | zero => exact contDiff_zero.2 (cr i)
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (dr i x).differentiableAt, fun h => absurd h (by exact_mod_cast WithTop.coe_ne_top), ?_⟩
      rw [d]
      exact (contDiff_const.mul ((((sV i).of_le (by exact_mod_cast le_top)).comp ih).norm ℝ fun x => ne i _)).inv
        fun x => (mul_pos l0 (norm_pos_iff.2 (ne i _))).ne'
  have sN : ∀ i, ContDiff ℝ ∞ (N i) := fun i => by
    have a : ContDiff ℝ ∞ fun x => V i (r i x) := (sV i).comp (sr i)
    exact ((a.norm ℝ fun x => ne i _).inv fun x => norm_ne_zero_iff.2 (ne i _)).smul a
  have lr : ∀ i x y, |r i x - r i y| ≤ (lam * (1 - δ))⁻¹ * |x - y| := fun i x y => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := r i) (f' := fun x => (lam * ‖V i (r i x)‖)⁻¹) (C := (lam * (1 - δ))⁻¹)
      (s := univ) (x := y) (y := x) (fun u _ => (dr i u).hasDerivWithinAt) (fun u _ => by
        have p : 0 < lam * ‖V i (r i u)‖ := mul_pos l0 (norm_pos_iff.2 (ne i _))
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 p)]
        exact inv_anti₀ (mul_pos l0 c0) (mul_le_mul_of_nonneg_left (low i _) l0.le)) convex_univ (mem_univ _) (mem_univ _)
    simpa using this
  have lN : ∀ i, LipschitzWith 1 (N i) := fun i => LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    have a := normalize_lip _ _ c0 (low i (r i x)) (low i (r i y))
    have b := (lV i).dist_le_mul (r i x) (r i y)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at b
    have i0 : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.2 c0.le
    refine a.trans ((mul_le_mul_of_nonneg_left (b.trans (lr i x y)) i0).trans ?_)
    have : (1 - δ)⁻¹ * ((lam * (1 - δ))⁻¹ * |x - y|) = (lam * (1 - δ)^2)⁻¹ * |x - y| := by field_simp
    rw [this]
    have q : (lam * (1 - δ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ c1.le
    nlinarith [abs_nonneg (x - y)]
  have chord : ∀ i j x y, ⟪g j (r j y) - g i (r i x), N i x⟫ = 0 → ⟪g j (r j y) - g i (r i x), N j y⟫ = 0 → ‖g j (r j y) - g i (r i x)‖ ≤ 2 / lam →
      i = j ∧ ∃ m : ℤ, y = x + m * Q i := by
    intro i j x y h1 h2 h3
    have z : ∀ i x (D : E3), ⟪D, N i x⟫ = 0 → ⟪D, V i (r i x)⟫ = 0 := fun i x D h => by
      simp only [N] at h; rw [real_inner_smul_right] at h
      exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (ne i _)))
    obtain ⟨e, m, hm⟩ := rob g V C i j _ _ (z i x _ h1) (z j y _ h2) h3
    subst e
    refine ⟨rfl, m, (mr i).injective ?_⟩
    rw [hm, per]
  let K' : ThickLink E3 (Fin n) :=
    { γ := fun i x => lam • g i (r i x)
      T := N
      ℓ := Q
      ℓ_pos := Q0
      hasDeriv := fun i x => by
        have h := ((C.der i (r i x)).scomp x (dr i x)).const_smul lam
        have e : lam • (lam * ‖V i (r i x)‖)⁻¹ • V i (r i x) = N i x := by
          simp only [N]; rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ l0.ne', one_mul]
        rw [e] at h; exact h
      cont := fun i => (sN i).continuous
      unit := uN
      periodic := fun i x => by simp only [pr, C.per i _]
      simple := fun i j x y e => by
        have z : g j (r j y) - g i (r i x) = 0 := by rw [smul_right_injective E3 l0.ne' e, sub_self]
        exact chord i j x y (by rw [z, inner_zero_left]) (by rw [z, inner_zero_left]) (by rw [z, norm_zero]; positivity)
      curv := fun i => curv_of_lipschitz _ ((sN i).of_le (by exact_mod_cast le_top)) (uN i) (lN i)
      normal := fun i j x y h1 h2 h3 => by
        rw [← smul_sub, real_inner_smul_left] at h1 h2
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos l0] at h3
        obtain ⟨e, m, hm⟩ := chord i j x y ((mul_eq_zero.1 h1).resolve_left l0.ne') ((mul_eq_zero.1 h2).resolve_left l0.ne')
          (by rw [le_div_iff₀ l0]; linarith)
        subst e
        rw [hm, per, per_int (C.per i)] }
  refine ⟨K', sN, ?_, ?_⟩
  · unfold length; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => Q1 i
  -- the link type
  have t0 : HasType K.toLink K.ℓ K.γ := hasType_self K.toLink (fun _ => id) (fun _ => continuous_id) (fun _ => monotone_id) fun _ _ => rfl
  obtain ⟨L', eq, e, H⟩ := typ g V C K.toLink t0
  refine eq.trans (Link.Equiv.symm ?_)
  let c : ℝ → ℝ := fun t => exp (-(t * log lam))
  have cc : Continuous c := by fun_prop
  have c0' : ∀ t, c t ≠ 0 := fun t => (exp_pos _).ne'
  refine ⟨fun t => Homeomorph.smulOfNeZero (c t) (c0' t), ?_, ?_, ?_, e, fun i => ?_⟩
  · exact (cc.comp continuous_fst).smul continuous_snd
  · exact ((cc.comp continuous_fst).inv₀ fun p => c0' p.1).smul continuous_snd
  · ext x; simp [c]
  · obtain ⟨τ, a1, a2, a3, a4⟩ := H i
    have sτ : StrictMono τ := a2.strictMono_of_injective fun x y h => by
      have gg : g i x = g i y := by rw [a4, a4, h]
      have z : g i y - g i x = 0 := by rw [gg, sub_self]
      obtain ⟨-, m, hm⟩ := rob g V C i i x y (by rw [z, inner_zero_left]) (by rw [z, inner_zero_left]) (by rw [z, norm_zero]; positivity)
      have pτ : τ (x + m * K.ℓ i) = τ x + m * L'.ℓ (e i) := by
        have : Function.Periodic (fun x => τ x - x * (L'.ℓ (e i) / K.ℓ i)) (K.ℓ i) := fun x => by
          have := (K.ℓ_pos i).ne'
          simp only [a3]; field_simp; ring
        have := this.int_mul m x
        have q := (K.ℓ_pos i).ne'
        simp only at this
        have e : (x + m * K.ℓ i) * (L'.ℓ (e i) / K.ℓ i) = x * (L'.ℓ (e i) / K.ℓ i) + m * L'.ℓ (e i) := by field_simp
        rw [e] at this; linarith
      rw [hm, pτ] at h
      have m0 : (m:ℝ) = 0 := by
        have : (m:ℝ) * L'.ℓ (e i) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (L'.ℓ_pos _).ne'
      rw [hm, m0]; ring
    refine ⟨τ ∘ r i, a1.comp (cr i), sτ.comp (mr i), fun x => ?_, fun x => ?_⟩
    · change τ (r i (x + Q i)) = τ (r i x) + _
      rw [pr, a3]; rfl
    · change c 1 • lam • g i (r i x) = L'.γ (e i) (τ (r i x))
      have : c 1 * lam = 1 := by simp only [c, one_mul]; rw [exp_neg, exp_log l0, inv_mul_cancel₀ l0.ne']
      rw [smul_smul, this, one_smul, a4]
end ThickLink

/-- **The ropelength of alternating links.** A non-split alternating link of thickness at least 1 has length at least `2.7 (Cr + 2)`.
The tangent need only be continuous; the hypotheses are the published theorems of Published.lean and Defs.lean. -/
theorem ropelength_alternating_thick (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (MB : MortonBeltrami) (n : ℕ) (K : ThickLink E3 (Fin n)) (hn : 0 < n)
    (alt : K.toLink.Alternating) (ns : ¬K.toLink.Split) : 2.7 * ((K.toLink.crossingNumber : ℝ) + 2) ≤ K.length := by
  have key : ∀ᶠ lam in 𝓝[>] (1:ℝ), 2.7 * ((K.toLink.crossingNumber : ℝ) + 2) ≤ lam * K.length := by
    filter_upwards [self_mem_nhdsWithin] with lam hl
    obtain ⟨K', sm, len, eq⟩ := K.smooth_approx (isotopyExtension_of_thm IE) hl
    have := ropelength_alternating_link IE DP MB n K' sm hn (eq.alternating.1 alt) (fun s => ns (eq.split.2 s))
    rw [← eq.crossingNumber] at this
    exact this.trans len
  have c : Tendsto (fun lam : ℝ => lam * K.length) (𝓝[>] 1) (𝓝 K.length) := by
    have : Continuous fun lam : ℝ => lam * K.length := by fun_prop
    have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simpa using this
  exact ge_of_tendsto c key
/-- The ropelength of a link type: the greatest lower bound of the lengths of the links of this type with thickness at least 1.
It is taken in `EReal`, so that it would be `⊤` (and not 0) for a type without such links. -/
noncomputable def ropelength (L : Link) : EReal :=
  ⨅ (n : ℕ) (K : ThickLink E3 (Fin n)) (_ : L.Equiv K.toLink), (K.length : EReal)

/-- **R(L) ≥ 2.7 (Cr(L) + 2)** for every non-split alternating link type. -/
theorem ropelength_ge_of_alternating (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (MB : MortonBeltrami) (L : Link) (hn : 0 < L.n) (alt : L.Alternating) (ns : ¬L.Split) :
    ((2.7 * ((L.crossingNumber : ℝ) + 2) : ℝ) : EReal) ≤ ropelength L := by
  refine le_iInf fun n => le_iInf fun K => le_iInf fun eq => EReal.coe_le_coe_iff.2 ?_
  have hn' : 0 < n := by
    obtain ⟨_, _, _, _, σ, _⟩ := eq
    exact Fin.pos (σ ⟨0, hn⟩)
  have := ropelength_alternating_thick IE DP MB n K hn' (eq.alternating.1 alt) (fun s => ns (eq.split.2 s))
  rwa [← eq.crossingNumber] at this
end Ropelength
