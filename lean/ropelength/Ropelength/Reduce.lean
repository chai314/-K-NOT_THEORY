/- The analysis of Theorem 1.3: all that is left to assume is a bound of `α` by a count of half-twists (`TwistBound`). -/
import Ropelength.ViewMean
import Ropelength.Window
import Ropelength.Turning
import Ropelength.Generic
open Real Set MeasureTheory intervalIntegral
open scoped ENNReal RealInnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false

namespace Ropelength

/-- the projection along `e1 × e2`, as a complex number -/
noncomputable def proj (e1 e2 x : E3) : ℂ := ⟪e1, x⟫ + ⟪e2, x⟫ * Complex.I

/-- `(e1, e2, v)` is a positively oriented orthonormal frame -/
structure Frame (e1 e2 v : E3) : Prop where
  n1 : ‖e1‖ = 1
  n2 : ‖e2‖ = 1
  nv : ‖v‖ = 1
  o12 : ⟪e1, e2⟫ = 0
  o1v : ⟪e1, v⟫ = 0
  o2v : ⟪e2, v⟫ = 0
  orient : cross e1 e2 = v

theorem Frame.norm_proj {e1 e2 v : E3} (F : Frame e1 e2 v) (T : E3) (hT : ‖T‖ = 1) : ‖proj e1 e2 T‖^2 = 1 - ⟪T, v⟫^2 := by
  have on : Orthonormal ℝ ![e1, e2, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o12
    have hv1 : ⟪v, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o1v
    have hv2 : ⟪v, e2⟫ = 0 := by rw [real_inner_comm]; exact F.o2v
    fin_cases i <;> fin_cases j <;>
      simp [F.n1, F.n2, F.nv, F.o12, F.o1v, F.o2v, h21, hv1, hv2]
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  set b := (basisOfOrthonormalOfCardEqFinrank on card).toOrthonormalBasis (by simpa using on) with hb
  have bv : ∀ i, b i = ![e1, e2, v] i := fun i => by simp [hb]
  have P := b.sum_sq_norm_inner T
  simp only [Fin.sum_univ_three, bv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.norm_eq_abs, sq_abs, hT] at P
  have e : ‖proj e1 e2 T‖^2 = ⟪e1, T⟫^2 + ⟪e2, T⟫^2 := by
    rw [← Complex.normSq_eq_norm_sq]; unfold proj; rw [Complex.normSq_add_mul_I]
  rw [e, real_inner_comm v T]; linarith

theorem Frame.turnRate_eq {e1 e2 v : E3} (F : Frame e1 e2 v) (T T' : E3) (hT : ‖T‖ = 1) :
    turnRate (proj e1 e2 T) (proj e1 e2 T') = ⟪cross T T', v⟫ / (1 - ⟪T, v⟫^2) := by
  unfold turnRate
  rw [F.norm_proj T hT]
  congr 1
  rw [real_inner_comm, ← F.orient, inner_cross_cross]
  simp [proj, Complex.mul_im]
  ring

theorem exists_frame (v : E3) (hv : ‖v‖ = 1) : ∃ e1 e2, Frame e1 e2 v := by
  have v0 : v ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have h2 : Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
    have h1 := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton v0, finrank_euclideanSpace_fin] at h1
    omega
  have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
  have hw' : (w:E3) ≠ 0 := by simpa using hw
  set e1 := ‖(w:E3)‖⁻¹ • (w:E3) with he1
  have n1 : ‖e1‖ = 1 := by rw [he1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw')]
  have o1v : ⟪e1, v⟫ = 0 := by
    rw [he1, real_inner_smul_left, real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2, mul_zero]
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have e11 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, n1]; norm_num
  have ov1 : ⟪v, e1⟫ = 0 := by rw [real_inner_comm]; exact o1v
  have coords : ∀ a b c : E3, ⟪a, cross b c⟫ = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2)
      + a 2 * (b 0 * c 1 - b 1 * c 0) := fun a b c => by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three, crossProduct]
    ring
  set e2 := cross v e1 with he2
  have n2 : ‖e2‖ = 1 := by
    have : ‖e2‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he2, inner_cross_cross, vv, e11, ov1, o1v]; ring
    nlinarith [norm_nonneg e2]
  have o12 : ⟪e1, e2⟫ = 0 := by rw [he2, coords]; ring
  have o2v : ⟪e2, v⟫ = 0 := by rw [real_inner_comm, he2, coords]; ring
  refine ⟨e1, e2, n1, n2, hv, o12, o1v, o2v, ?_⟩
  -- `e1 × (v × e1) = v`
  have h : ‖cross e1 e2 - v‖^2 = 0 := by
    have a : ⟪cross e1 e2, cross e1 e2⟫ = 1 := by
      rw [inner_cross_cross, e11, real_inner_self_eq_norm_sq, n2, o12]; simp
    have b : ⟪cross e1 e2, v⟫ = 1 := by
      have : ⟪cross e1 e2, v⟫ = ⟪e2, cross v e1⟫ := by
        rw [real_inner_comm, coords, coords]; ring
      rw [this, ← he2, real_inner_self_eq_norm_sq, n2]; norm_num
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, a, b, hv]; ring
  have := pow_eq_zero_iff two_ne_zero |>.1 h
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

namespace ThickLink
variable {ι : Type*} [Fintype ι] (K : ThickLink E3 ι)

/-- a division of each component into intervals; `arc` marks the intervals that are straightened -/
structure Division where
  n : ι → ℕ
  s : ι → ℕ → ℝ
  mono : ∀ i, Monotone (s i)
  closed : ∀ i, s i (n i) = s i 0 + K.ℓ i
  arc : ι → ℕ → Bool

variable {K}
/-- direction of the projected tangent at the division point `k`, in half-turns -/
noncomputable def dirAt (D : K.Division) (e1 e2 : E3) (i : ι) (k : ℕ) : ℝ :=
  Complex.arg (proj e1 e2 (K.T i (D.s i k))) / π

/-- the pressed height at the division point `k` -/
noncomputable def lvl (D : K.Division) (v : E3) (μ : ℝ) (i : ι) (k : ℕ) : ℝ := μ * ⟪K.γ i (D.s i k), v⟫

/-- the turn at the joint `k`, in half-turns: the principal turn on a straightened arc, else the total turning -/
noncomputable def turnAt (D : K.Division) (e1 e2 : E3) (i : ι) (k : ℕ) : ℝ :=
  if D.arc i k then Complex.arg (proj e1 e2 (K.T i (D.s i (k+1))) / proj e1 e2 (K.T i (D.s i k))) / π
  else (∫ x in (D.s i k)..(D.s i (k+1)),
    turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x))) / π

/-- the number of half-twists (times two) of the two lifts with window shift `c` -/
noncomputable def twists (D : K.Division) (e1 e2 v : E3) (μ c : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ Finset.range (D.n i),
    (|H (dirAt D e1 e2 i (k+1)) (lvl D v μ i (k+1)) c - H (dirAt D e1 e2 i k) (lvl D v μ i k) c - turnAt D e1 e2 i k|
      + |H (-dirAt D e1 e2 i (k+1)) (lvl D v μ i (k+1)) c - H (-dirAt D e1 e2 i k) (lvl D v μ i k) c + turnAt D e1 e2 i k|)

variable (K)
/-- Proved in Final.lean (`topological_step`). For almost every direction and every pressing factor `μ > 1/2` there is a division
whose lifts to the two contact structures have at least `α` for `f_R - f_L`, for every window shift.
This is the topological content of Sections 3 and 4 of the paper (straightening, lifting, Dynnikov–Prasolov). -/
def TwistBound (α : ℝ) : Prop :=
  ∀ᵐ w ∂(volume.restrict (Metric.ball (0:E3) 1)), ∀ μ : ℝ, 1/2 < μ → ∀ e1 e2, Frame e1 e2 (‖w‖⁻¹ • w) →
    ∃ D : K.Division, ∀ c, α ≤ (1/2) * twists D e1 e2 (‖w‖⁻¹ • w) μ c

variable {K}

set_option maxHeartbeats 1000000 in
/-- one component: the sum of the joint costs is at most the integral -/
theorem joints_le (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (D : K.Division) {e1 e2 v : E3} (F : Frame e1 e2 v)
    (nt : ∀ i s, proj e1 e2 (K.T i s) ≠ 0) (μ : ℝ) (μ0 : 0 ≤ μ) (i : ι) :
    ∑ k ∈ Finset.range (D.n i), max |lvl D v μ i (k+1) - lvl D v μ i k| |turnAt D e1 e2 i k|
      ≤ ∫ x in (0:ℝ)..(K.ℓ i), max |μ * ⟪K.T i x, v⟫|
          |turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π| := by
  set f : ℝ → ℝ := fun x => μ * ⟪K.T i x, v⟫ with hf
  set g : ℝ → ℝ := fun x => turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π with hg
  have cP : ∀ (h : ℝ → E3), Continuous h → Continuous fun x => proj e1 e2 (h x) := fun h ch => by
    unfold proj
    exact (Complex.continuous_ofReal.comp (continuous_const.inner ch)).add
      ((Complex.continuous_ofReal.comp (continuous_const.inner ch)).mul continuous_const)
  have cu := cP _ (K.cont i)
  have cu' := cP _ ((hC i).continuous_deriv_one)
  have cf : Continuous f := continuous_const.mul ((K.cont i).inner continuous_const)
  have ct : Continuous fun x => turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) := by
    unfold turnRate
    exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp cu).mul cu')).div (cu.norm.pow 2)
      fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (nt i x))
  have cg : Continuous g := ct.div_const _
  have du : ∀ x, HasDerivAt (fun y => proj e1 e2 (K.T i y)) (proj e1 e2 (deriv (K.T i) x)) x := fun x => by
    have h := ((hC i).differentiable le_rfl x).hasDerivAt
    have a : ∀ e : E3, HasDerivAt (fun y => ((⟪e, K.T i y⟫ : ℝ) : ℂ)) ((⟪e, deriv (K.T i) x⟫ : ℝ) : ℂ) x := fun e => by
      have := (hasDerivAt_const x e).inner ℝ h
      simpa using this.ofReal_comp
    exact (a e1).add ((a e2).mul_const Complex.I)
  set G : ℝ → ℝ := fun x => max |f x| |g x| with hG
  have cG : Continuous G := cf.abs.max cg.abs
  have step : ∀ k, max |lvl D v μ i (k+1) - lvl D v μ i k| |turnAt D e1 e2 i k|
      ≤ ∫ x in (D.s i k)..(D.s i (k+1)), G x := by
    intro k
    have ab : D.s i k ≤ D.s i (k+1) := D.mono i (Nat.le_succ k)
    have z : lvl D v μ i (k+1) - lvl D v μ i k = ∫ x in (D.s i k)..(D.s i (k+1)), f x := by
      have d : ∀ x, HasDerivAt (fun y => μ * ⟪K.γ i y, v⟫) (f x) x := fun x => by
        have := ((K.hasDeriv i x).inner ℝ (hasDerivAt_const x v)).const_mul μ
        simpa [hf] using this
      simp only [lvl]
      rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (cf.intervalIntegrable _ _)]
    have t : |turnAt D e1 e2 i k| ≤ |∫ x in (D.s i k)..(D.s i (k+1)), g x| := by
      have e : ∫ x in (D.s i k)..(D.s i (k+1)), g x
          = (∫ x in (D.s i k)..(D.s i (k+1)),
              turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x))) / π :=
        intervalIntegral.integral_div _ _
      unfold turnAt
      split
      · rw [e, abs_div, abs_div]
        exact div_le_div_of_nonneg_right
          (abs_arg_le (fun y => proj e1 e2 (K.T i y)) (fun x => proj e1 e2 (deriv (K.T i) x))
            (D.s i k) (D.s i (k+1)) ab du cu' (nt i)) (abs_nonneg _)
      · rw [e]
    rw [z]
    refine le_trans (max_le_max le_rfl t) ?_
    exact max_abs_integral_le f g _ _ ab (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)
  refine (Finset.sum_le_sum fun k _ => step k).trans (le_of_eq ?_)
  rw [sum_integral_adjacent_intervals fun k _ => cG.intervalIntegrable _ _, D.closed i]
  have per : Function.Periodic G (K.ℓ i) := fun x => by
    have p := K.T_periodic i
    have p' : deriv (K.T i) (x + K.ℓ i) = deriv (K.T i) x := by
      have h1 := ((hC i).differentiable le_rfl (x + K.ℓ i)).hasDerivAt.comp_add_const x (K.ℓ i)
      have e : (fun y => K.T i (y + K.ℓ i)) = K.T i := funext p
      rw [e] at h1
      exact h1.unique ((hC i).differentiable le_rfl x).hasDerivAt
    simp only [hG, hf, hg, p x, p']
  have := per.intervalIntegral_add_eq (D.s i 0) 0
  rwa [zero_add] at this

set_option maxHeartbeats 2000000 in
theorem viewInequality_of_twistBound (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (α : ℝ) (h : K.TwistBound α) :
    K.ViewInequality α := by
  classical
  have gen := ae_restrict_of_ae (s := Metric.ball (0:E3) 1) (K.ae_generic hC)
  have z : ∀ᵐ w ∂(volume.restrict (Metric.ball (0:E3) 1)), (w:E3) ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have : (volume : Measure E3) {0} = 0 := measure_singleton 0
    exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun w hw => by simpa using hw
  unfold ViewInequality
  filter_upwards [h, gen, z] with w h g w0
  set v := ‖w‖⁻¹ • w with hv
  have nw : 0 < ‖w‖ := norm_pos_iff.2 w0
  obtain ⟨e1, e2, F⟩ := exists_frame v g.unit
  have inner_v : ∀ x : E3, ⟪x, v⟫ = ‖w‖⁻¹ * ⟪x, w⟫ := fun x => by rw [hv, real_inner_smul_right]
  have small : ∀ i s, ⟪K.T i s, v⟫^2 < 1 := fun i s => by
    have le : |⟪K.T i s, v⟫| ≤ 1 := by
      have := abs_real_inner_le_norm (K.T i s) v
      rwa [K.unit, g.unit, one_mul] at this
    refine lt_of_le_of_ne (by nlinarith [abs_nonneg ⟪K.T i s, v⟫, sq_abs ⟪K.T i s, v⟫]) fun e => ?_
    -- equality would make `v` parallel to the tangent
    have : ‖v - ⟪K.T i s, v⟫ • K.T i s‖^2 = 0 := by
      have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, g.unit]; norm_num
      have tt : ⟪K.T i s, K.T i s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, K.unit]; norm_num
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [vv, tt, real_inner_comm (K.T i s) v]
      linear_combination (-1 : ℝ) * e
    have := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
    exact g.not_tangent i s _ this
  have nt : ∀ i s, proj e1 e2 (K.T i s) ≠ 0 := fun i s e => by
    have := F.norm_proj (K.T i s) (K.unit i s)
    rw [e, norm_zero] at this
    nlinarith [small i s]
  set G : ι → ℝ → ℝ := fun i x => cost (K.T i x) (deriv (K.T i) x) w with hG
  have cost_eq : ∀ i x, G i x = max |1/2 * ⟪K.T i x, v⟫|
      |turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π| := by
    intro i x
    have s := small i x
    rw [F.turnRate_eq _ _ (K.unit i x)]
    simp only [hG, cost]
    have d : 0 < 1 - ⟪K.T i x, v⟫^2 := by linarith
    have a : |1/2 * ⟪K.T i x, v⟫| = |⟪K.T i x, w⟫| / (2 * ‖w‖) := by
      rw [inner_v, abs_mul, abs_mul, abs_of_pos (inv_pos.2 nw), abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; field_simp
    have D0 : ‖w‖^2 - ⟪K.T i x, w⟫^2 = ‖w‖^2 * (1 - ⟪K.T i x, v⟫^2) := by
      rw [inner_v]; field_simp
    have b : |⟪cross (K.T i x) (deriv (K.T i) x), v⟫ / (1 - ⟪K.T i x, v⟫^2) / π|
        = |⟪cross (K.T i x) (deriv (K.T i) x), w⟫| * ‖w‖ / (π * (‖w‖^2 - ⟪K.T i x, w⟫^2)) := by
      rw [D0, abs_div, abs_div, abs_of_pos d, abs_of_pos pi_pos, inner_v (cross _ _), abs_mul,
        abs_of_pos (inv_pos.2 nw)]
      field_simp
    rw [a, b]
  have cG : ∀ i, Continuous (G i) := by
    intro i
    have e : G i = fun x => max |1/2 * ⟪K.T i x, v⟫|
        |turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π| := funext (cost_eq i)
    rw [e]
    have cP : ∀ (f : ℝ → E3), Continuous f → Continuous fun x => proj e1 e2 (f x) := fun f cf => by
      unfold proj
      exact (Complex.continuous_ofReal.comp (continuous_const.inner cf)).add
        ((Complex.continuous_ofReal.comp (continuous_const.inner cf)).mul continuous_const)
    have cu := cP _ (K.cont i)
    have cu' := cP _ ((hC i).continuous_deriv_one)
    refine ((continuous_const.mul ((K.cont i).inner continuous_const)).abs).max (Continuous.abs (Continuous.div_const ?_ _))
    unfold turnRate
    exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp cu).mul cu')).div (cu.norm.pow 2)
      fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (nt i x))
  have G0 : ∀ i x, 0 ≤ G i x := fun i x => by rw [cost_eq]; exact le_max_of_le_left (abs_nonneg _)
  set I := ∑ i, ∫ x in (0:ℝ)..(K.ℓ i), G i x with hI
  have bound : ∀ μ : ℝ, 1/2 < μ → α ≤ 2 * μ * I := by
    intro μ hμ
    obtain ⟨D, hD⟩ := h μ hμ e1 e2 F
    have μ0 : 0 ≤ μ := by linarith
    -- the mean over `c`
    set J := Finset.univ.sigma fun i => Finset.range (D.n i) with hJ
    have rot : ∀ p ∈ J, ∃ m : ℤ, dirAt D e1 e2 p.1 (p.2+1) - dirAt D e1 e2 p.1 p.2 = turnAt D e1 e2 p.1 p.2 + m := by
      rintro ⟨i, k⟩ -
      set ua := proj e1 e2 (K.T i (D.s i k))
      set ub := proj e1 e2 (K.T i (D.s i (k+1)))
      have key : ∃ m : ℤ, ub.arg - ua.arg - turnAt D e1 e2 i k * π = m * (2 * π) := by
        have angle : ((turnAt D e1 e2 i k * π : ℝ) : Real.Angle) = (ub.arg : Real.Angle) - (ua.arg : Real.Angle) := by
          have r0 : ub / ua ≠ 0 := div_ne_zero (nt _ _) (nt _ _)
          have q : ((ub / ua).arg : Real.Angle) = (ub.arg : Real.Angle) - ua.arg :=
            Complex.arg_div_coe_angle (nt _ _) (nt _ _)
          unfold turnAt
          split
          · rw [div_mul_cancel₀ _ pi_ne_zero]; exact q
          · rw [div_mul_cancel₀ _ pi_ne_zero, ← q]
            have du : ∀ x, HasDerivAt (fun y => proj e1 e2 (K.T i y)) (proj e1 e2 (deriv (K.T i) x)) x := fun x => by
              have h := ((hC i).differentiable le_rfl x).hasDerivAt
              have a : ∀ e : E3, HasDerivAt (fun y => ((⟪e, K.T i y⟫ : ℝ) : ℂ)) ((⟪e, deriv (K.T i) x⟫ : ℝ) : ℂ) x := fun e => by
                have := (hasDerivAt_const x e).inner ℝ h
                simpa using this.ofReal_comp
              exact (a e1).add ((a e2).mul_const Complex.I)
            have cu' : Continuous fun x => proj e1 e2 (deriv (K.T i) x) := by
              have c := (hC i).continuous_deriv_one
              unfold proj
              exact (Complex.continuous_ofReal.comp (continuous_const.inner c)).add
                ((Complex.continuous_ofReal.comp (continuous_const.inner c)).mul continuous_const)
            have T := turning (fun y => proj e1 e2 (K.T i y)) _ (D.s i k) (D.s i (k+1))
              (D.mono i (Nat.le_succ k)) du cu' (nt i)
            set th := ∫ x in (D.s i k)..(D.s i (k+1)), turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x))
            have r : 0 < ‖ub‖ / ‖ua‖ := div_pos (norm_pos_iff.2 (nt _ _)) (norm_pos_iff.2 (nt _ _))
            have e : ub / ua = (‖ub‖ / ‖ua‖ : ℝ) * Complex.exp (th * Complex.I) := by
              rw [div_eq_iff (show ua ≠ 0 from nt _ _)]; exact T
            rw [e, Complex.arg_real_mul _ r, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
        have := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (show ((ub.arg - ua.arg : ℝ) : Real.Angle)
          = ((turnAt D e1 e2 i k * π : ℝ) : Real.Angle) by rw [Real.Angle.coe_sub, angle])
        obtain ⟨m, hm⟩ := this
        exact ⟨m, by rw [hm]; ring⟩
      obtain ⟨m, hm⟩ := key
      refine ⟨2 * m, ?_⟩
      have p0 := pi_ne_zero
      unfold dirAt
      change ub.arg / π - ua.arg / π = turnAt D e1 e2 i k + ((2 * m : ℤ) : ℝ)
      push_cast
      field_simp
      linear_combination hm
    choose! m hm using rot
    have S := le_sum_max J (fun p => dirAt D e1 e2 p.1 p.2) (fun p => dirAt D e1 e2 p.1 (p.2+1))
      (fun p => lvl D v μ p.1 p.2) (fun p => lvl D v μ p.1 (p.2+1)) (fun p => turnAt D e1 e2 p.1 p.2) m α hm
      (fun c => by
        refine (hD c).trans (le_of_eq ?_)
        rw [twists, hJ, Finset.sum_sigma])
    rw [hJ, Finset.sum_sigma] at S
    refine S.trans ((Finset.sum_le_sum fun i _ => joints_le hC D F nt μ μ0 i).trans ?_)
    rw [hI, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    have l0 := (K.ℓ_pos i).le
    refine integral_mono_on l0 ?_ ((continuous_const.mul (cG i)).intervalIntegrable _ _) fun x _ => ?_
    · have e : (fun x => max |μ * ⟪K.T i x, v⟫| |turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π|)
          = fun x => max (2 * μ * |1/2 * ⟪K.T i x, v⟫|) |turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π| := by
        funext x
        congr 1
        rw [abs_mul, abs_mul, abs_of_nonneg μ0, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; ring
      rw [e]
      have c1 : Continuous fun x => |turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π| := by
        have cP : ∀ (f : ℝ → E3), Continuous f → Continuous fun x => proj e1 e2 (f x) := fun f cf => by
          unfold proj
          exact (Complex.continuous_ofReal.comp (continuous_const.inner cf)).add
            ((Complex.continuous_ofReal.comp (continuous_const.inner cf)).mul continuous_const)
        have cu := cP _ (K.cont i)
        have cu' := cP _ ((hC i).continuous_deriv_one)
        refine Continuous.abs (Continuous.div_const ?_ _)
        unfold turnRate
        exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp cu).mul cu')).div (cu.norm.pow 2)
          fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (nt i x))
      exact ((continuous_const.mul ((continuous_const.mul ((K.cont i).inner continuous_const)).abs)).max c1).intervalIntegrable _ _
    · rw [cost_eq]
      have m1 : |μ * ⟪K.T i x, v⟫| = 2 * μ * |1/2 * ⟪K.T i x, v⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg μ0, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; ring
      rw [m1, mul_max_of_nonneg _ _ (by linarith : (0:ℝ) ≤ 2 * μ)]
      exact max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by linarith))
  have αI : α ≤ I := by
    by_contra c
    push_neg at c
    have I0 : 0 ≤ I := Finset.sum_nonneg fun i _ => integral_nonneg (K.ℓ_pos i).le fun x _ => G0 i x
    have αp : 0 < α := lt_of_le_of_lt I0 c
    rcases I0.eq_or_lt with e | Ip
    · have := bound 1 (by norm_num)
      rw [← e] at this; linarith
    have := bound ((α + I) / (4 * I)) (by rw [lt_div_iff₀ (by positivity)]; linarith)
    have e : 2 * ((α + I) / (4 * I)) * I = (α + I) / 2 := by field_simp; ring
    rw [e] at this; linarith
  refine (ENNReal.ofReal_le_ofReal αI).trans (le_of_eq ?_)
  rw [hI, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg (K.ℓ_pos i).le fun x _ => G0 i x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_of_le (K.ℓ_pos i).le]
  exact ofReal_integral_eq_lintegral_ofReal
    ((cG i).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ (G0 i))

/-- Theorem 1.1 of the paper for C² links, assuming the Morton–Beltrami bound and `TwistBound`. -/
theorem alternating_le_length_of_twistBound (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (α : ℝ) (cr : ℕ) (hMB : (cr:ℝ) + 2 ≤ α)
    (h : K.TwistBound α) : 2.7 * ((cr:ℝ) + 2) ≤ K.length :=
  K.alternating_le_length hC α cr hMB (viewInequality_of_twistBound hC α h)
end ThickLink
end Ropelength
