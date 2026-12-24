/- From the inequality for one direction of view to the bound on the length (E2 of PLAN.md; proof of Theorem 1.2 in Section 6).
Here the links are C² (the tangent `T` is C¹). -/
import Ropelength.Mean
import Ropelength.Thick
open Real MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Matrix
set_option linter.unusedSectionVars false

namespace Ropelength

/-- cross product in `E3` -/
noncomputable def cross (a b : E3) : E3 := WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ))

theorem inner_cross_cross (a b c d : E3) : ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, crossProduct,
    LinearMap.mk₂_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

theorem cross_smul_right (a b : E3) (k : ℝ) : cross a (k • b) = k • cross a b := by
  unfold cross
  rw [← WithLp.toLp_smul]
  congr 1
  simp

/-- The cost of the direction `w` per unit length at a point with tangent `T` and derivative `T'` of the tangent.
The first term is half the height change, the second the turning of the projection in half-turns. -/
noncomputable def cost (T T' w : E3) : ℝ :=
  max (|⟪T, w⟫| / (2 * ‖w‖)) (|⟪cross T T', w⟫| * ‖w‖ / (π * (‖w‖^2 - ⟪T, w⟫^2)))

theorem mean_cost (T T' : E3) (hT : ‖T‖ = 1) (hperp : ⟪T, T'⟫ = 0) (hk : ‖T'‖ ≤ 1) :
    ∫⁻ w in Metric.ball (0:E3) 1, ENNReal.ofReal (cost T T' w)
      ≤ ENNReal.ofReal ropeConst * volume (Metric.ball (0:E3) 1) := by
  -- a unit vector `N` normal to `T` with `T' = ‖T'‖ N`
  obtain ⟨N, hN, hTN, hT'⟩ : ∃ N : E3, ‖N‖ = 1 ∧ ⟪T, N⟫ = 0 ∧ T' = ‖T'‖ • N := by
    by_cases h : T' = 0
    · have h2 : Module.finrank ℝ (ℝ ∙ T)ᗮ = 2 := by
        have : T ≠ 0 := by intro h; rw [h] at hT; simp at hT
        have h1 := (ℝ ∙ T).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton this, finrank_euclideanSpace_fin] at h1
        omega
      have : Nontrivial (ℝ ∙ T)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨v, hv⟩ := exists_ne (0 : (ℝ ∙ T)ᗮ)
      have hv' : (v:E3) ≠ 0 := by simpa using hv
      refine ⟨‖(v:E3)‖⁻¹ • (v:E3), ?_, ?_, by simp [h]⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv')]
      · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2, mul_zero]
    · have n0 : ‖T'‖ ≠ 0 := norm_ne_zero_iff.2 h
      refine ⟨‖T'‖⁻¹ • T', ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
      · rw [real_inner_smul_right, hperp, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ n0, one_smul]
  set B := cross T N with hBdef
  have TT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT]; norm_num
  have NN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN]; norm_num
  have hB : ‖B‖ = 1 := by
    have : ‖B‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hBdef, inner_cross_cross, TT, NN, hTN, real_inner_comm, hTN]; ring
    nlinarith [norm_nonneg B]
  have hTB : ⟪T, B⟫ = 0 := by
    simp only [hBdef, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, crossProduct,
      LinearMap.mk₂_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have e : ∀ w, cost T T' w = viewCost T B ‖T'‖ w := fun w => by
    have : cross T T' = ‖T'‖ • B := by
      conv_lhs => rw [hT']
      rw [cross_smul_right]
    unfold cost viewCost
    rw [this, real_inner_smul_left, abs_mul, abs_norm]
  simp_rw [e]
  exact mean_viewCost T B hT hB hTB _ hk

namespace ThickLink
variable {ι : Type*} [Fintype ι] (K : ThickLink E3 ι)

/-- total length -/
noncomputable def length : ℝ := ∑ i, K.ℓ i

theorem lipschitz_T (i : ι) : LipschitzWith 1 (K.T i) := by
  refine LipschitzWith.of_dist_le_mul fun s s' => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  by_cases h : |s - s'| ≤ π
  · have c := K.curv i s s' h
    have q := Real.one_sub_sq_div_two_le_cos (x := s - s')
    have e : ‖K.T i s - K.T i s'‖^2 = 2 - 2 * ⟪K.T i s, K.T i s'⟫ := by
      rw [norm_sub_sq_real, K.unit, K.unit]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; linarith)
  · push_neg at h
    have := norm_sub_le (K.T i s) (K.T i s')
    rw [K.unit, K.unit] at this
    linarith [pi_gt_three]

theorem norm_deriv_T_le (i : ι) (s : ℝ) : ‖deriv (K.T i) s‖ ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (K.lipschitz_T i)

theorem inner_T_deriv (i : ι) (s : ℝ) (hd : DifferentiableAt ℝ (K.T i) s) : ⟪K.T i s, deriv (K.T i) s⟫ = 0 := by
  have h := hd.hasDerivAt.norm_sq
  have c : (fun x => ‖K.T i x‖^2) = fun _ => (1:ℝ) := by funext x; rw [K.unit]; norm_num
  rw [c] at h
  have := h.unique (hasDerivAt_const s (1:ℝ))
  linarith

/-- The inequality for one direction (Theorem 1.3 of the paper) for the number `α`. -/
def ViewInequality (α : ℝ) : Prop :=
  ∀ᵐ w ∂(volume.restrict (Metric.ball (0:E3) 1)),
    ENNReal.ofReal α ≤ ∑ i, ∫⁻ s in Ioc 0 (K.ℓ i), ENNReal.ofReal (cost (K.T i s) (deriv (K.T i) s) w)

theorem le_const_mul_length (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (α : ℝ) (h : K.ViewInequality α) :
    α ≤ ropeConst * K.length := by
  have c0 : 0 ≤ ropeConst := by
    unfold ropeConst
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun t _ => ?_)
    refine intervalIntegral.integral_nonneg (by positivity) fun β hβ => le_max_of_le_right ?_
    exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1, pi_pos], hβ.2⟩) pi_pos.le
  have L0 : 0 ≤ K.length := Finset.sum_nonneg fun i _ => (K.ℓ_pos i).le
  set V := volume (Metric.ball (0:E3) 1) with hV
  have V0 : V ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have Vt : V ≠ ⊤ := measure_ball_lt_top.ne
  have m : ∀ i, Measurable fun p : E3 × ℝ => ENNReal.ofReal (cost (K.T i p.2) (deriv (K.T i) p.2) p.1) := by
    intro i
    have c1 : Continuous fun p : E3 × ℝ => K.T i p.2 := (K.cont i).comp continuous_snd
    have c2 : Continuous fun p : E3 × ℝ => deriv (K.T i) p.2 := (hC i).continuous_deriv_one.comp continuous_snd
    have c3 : Continuous fun p : E3 × ℝ => cross (K.T i p.2) (deriv (K.T i) p.2) := by
      unfold cross
      refine (PiLp.continuous_toLp 2 _).comp ?_
      have d1 : Continuous fun p : E3 × ℝ => WithLp.ofLp (K.T i p.2) := (PiLp.continuous_ofLp 2 _).comp c1
      have d2 : Continuous fun p : E3 × ℝ => WithLp.ofLp (deriv (K.T i) p.2) := (PiLp.continuous_ofLp 2 _).comp c2
      refine continuous_pi fun j => ?_
      fin_cases j <;> simp [crossProduct] <;> fun_prop
    refine Measurable.ennreal_ofReal ?_
    unfold cost
    exact Measurable.max (by fun_prop) (by fun_prop)
  have key : ENNReal.ofReal α * V ≤ ENNReal.ofReal (ropeConst * K.length) * V := by
    calc ENNReal.ofReal α * V = ∫⁻ _ in Metric.ball (0:E3) 1, ENNReal.ofReal α := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in Metric.ball (0:E3) 1, ∑ i, ∫⁻ s in Ioc 0 (K.ℓ i), ENNReal.ofReal (cost (K.T i s) (deriv (K.T i) s) w) :=
          lintegral_mono_ae h
      _ = ∑ i, ∫⁻ s in Ioc 0 (K.ℓ i), ∫⁻ w in Metric.ball (0:E3) 1, ENNReal.ofReal (cost (K.T i s) (deriv (K.T i) s) w) := by
          rw [lintegral_finset_sum' _ fun i _ => (m i).lintegral_prod_right'.aemeasurable]
          exact Finset.sum_congr rfl fun i _ => lintegral_lintegral_swap (m i).aemeasurable
      _ ≤ ∑ i, ∫⁻ _ in Ioc 0 (K.ℓ i), ENNReal.ofReal ropeConst * V := by
          refine Finset.sum_le_sum fun i _ => lintegral_mono fun s => ?_
          exact mean_cost _ _ (K.unit i s) (K.inner_T_deriv i s ((hC i).differentiable le_rfl s)) (K.norm_deriv_T_le i s)
      _ = ENNReal.ofReal (ropeConst * K.length) * V := by
          simp only [setLIntegral_const, Real.volume_Ioc, sub_zero]
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ => (K.ℓ_pos i).le, ENNReal.ofReal_mul c0, length]
          ring
  have := (ENNReal.mul_le_mul_right V0 Vt).1 key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg c0 L0)).1 this

/-- Theorem 1.2 of the paper, given the inequality for one direction. -/
theorem two_point_seven_le_length (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (α : ℝ) (h : K.ViewInequality α) :
    2.7 * α ≤ K.length := by
  have h1 := K.le_const_mul_length hC α h
  have L0 : 0 ≤ K.length := Finset.sum_nonneg fun i _ => (K.ℓ_pos i).le
  have h2 : ropeConst * K.length ≤ 1/2.7 * K.length := mul_le_mul_of_nonneg_right ropeConst_lt.le L0
  norm_num at h2 ⊢; linarith

/-- Theorem 1.1, given the inequality for one direction and the lower bound of the arc index (Morton–Beltrami and others). -/
theorem alternating_le_length (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (α : ℝ) (cr : ℕ) (hMB : (cr:ℝ) + 2 ≤ α)
    (h : K.ViewInequality α) : 2.7 * ((cr:ℝ) + 2) ≤ K.length := by
  have hcr : (0:ℝ) ≤ cr := cr.cast_nonneg
  linarith [K.two_point_seven_le_length hC α h]
end ThickLink
end Ropelength
