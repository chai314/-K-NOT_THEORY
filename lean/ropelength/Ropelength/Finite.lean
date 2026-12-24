/- For a generic direction there are finitely many short arcs (A6 of PLAN.md). -/
import Ropelength.Straight
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
set_option linter.unusedSectionVars false

namespace Ropelength
namespace ThickLink
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [DecidableEq ι] [Fintype ι] (K : ThickLink E ι)

/-- the direction `v` is generic for `K` -/
structure Generic (v : E) : Prop where
  unit : ‖v‖ = 1
  not_tangent : ∀ i s (l : ℝ), v ≠ l • K.T i s
  transverse : ∀ i j s t (l : ℝ), l ≠ 0 → K.γ j t - K.γ i s = l • v → LinearIndependent ℝ ![K.T i s, K.T j t, v]

/-- the component normal to `v` -/
noncomputable def flat (v : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ v).smulRight v

theorem flat_apply (v x : E) : flat v x = x - ⟪v, x⟫ • v := rfl

theorem flat_eq_zero (v x : E) (h : flat v x = 0) : x = ⟪v, x⟫ • v := by rwa [flat_apply, sub_eq_zero] at h

theorem flat_smul_self {v : E} (hv : ‖v‖ = 1) (t : ℝ) : flat v (t • v) = 0 := by
  rw [flat_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; simp

variable {K} {v : E}

/-- short chords are never parallel to `v` -/
theorem no_small (g : K.Generic v) (i : ι) : ∃ δ > 0, ∀ s d, 0 < d → d < δ → flat v (K.γ i (s + d) - K.γ i s) ≠ 0 := by
  have c : Continuous fun s => ‖flat v (K.T i s)‖ := ((flat v).continuous.comp (K.cont i)).norm
  obtain ⟨s0, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (K.ℓ_pos i).le) c.continuousOn
  set m := ‖flat v (K.T i s0)‖ with hm
  have m0 : 0 < m := by
    refine norm_pos_iff.2 fun h => ?_
    have h' := flat_eq_zero v _ h
    have : ⟪v, K.T i s0⟫ ≠ 0 := fun e => by
      rw [e, zero_smul] at h'; have := K.unit i s0; rw [h'] at this; simp at this
    exact g.not_tangent i s0 (⟪v, K.T i s0⟫)⁻¹ (by
      conv_rhs => rw [h', real_inner_smul_right, real_inner_self_eq_norm_sq, g.unit]
      simp [smul_smul, this])
  have low : ∀ s, m ≤ ‖flat v (K.T i s)‖ := fun s => by
    obtain ⟨n, h0, h1⟩ := K.exists_rep i s
    have := hmin (a := s + n * K.ℓ i) ⟨h0, h1.le⟩
    have p : K.T i (s + n * K.ℓ i) = K.T i s := by simpa using (K.T_periodic i).int_mul n s
    simp only [mem_setOf_eq, p] at this; exact this
  set L := ‖flat v‖ + 1 with hL
  have L0 : 0 < L := by positivity
  refine ⟨min (m / (2 * L)) 1, lt_min (by positivity) one_pos, fun s d d0 dd h => ?_⟩
  have d1 : d < m / (2 * L) := dd.trans_le (min_le_left _ _)
  have hI : flat v (K.γ i (s + d) - K.γ i s) = ∫ w in (0:ℝ)..d, flat v (K.T i (s + w)) := by
    have cT : Continuous fun w => K.T i (s + w) := (K.cont i).comp (by fun_prop)
    rw [K.chord_eq, (flat v).intervalIntegral_comp_comm (cT.intervalIntegrable _ _)]
  have err : ‖(∫ w in (0:ℝ)..d, flat v (K.T i (s + w))) - d • flat v (K.T i s)‖ ≤ L * d * d := by
    have cT : Continuous fun w => flat v (K.T i (s + w)) := (flat v).continuous.comp ((K.cont i).comp (by fun_prop))
    have e : (∫ w in (0:ℝ)..d, flat v (K.T i (s + w))) - d • flat v (K.T i s)
        = ∫ w in (0:ℝ)..d, (flat v (K.T i (s + w)) - flat v (K.T i s)) := by
      rw [intervalIntegral.integral_sub (cT.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := d) (C := L * d)
      (f := fun w => flat v (K.T i (s + w)) - flat v (K.T i s)) fun w hw => by
      rw [uIoc_of_le d0.le] at hw
      show ‖flat v (K.T i (s + w)) - flat v (K.T i s)‖ ≤ L * d
      rw [← map_sub]
      refine ((flat v).le_opNorm _).trans ?_
      have lip : ‖K.T i (s + w) - K.T i s‖ ≤ w := by
        have : LipschitzWith 1 (K.T i) := by
          refine LipschitzWith.of_dist_le_mul fun a b => ?_
          rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
          by_cases h : |a - b| ≤ π
          · have c := K.curv i a b h
            have q := Real.one_sub_sq_div_two_le_cos (x := a - b)
            have e : ‖K.T i a - K.T i b‖^2 = 2 - 2 * ⟪K.T i a, K.T i b⟫ := by
              rw [norm_sub_sq_real, K.unit, K.unit]; ring
            exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; linarith)
          · push_neg at h
            have := norm_sub_le (K.T i a) (K.T i b)
            rw [K.unit, K.unit] at this
            linarith [pi_gt_three]
        have := this.dist_le_mul (s + w) s
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hw.1] at this
        exact this
      exact mul_le_mul (by rw [hL]; linarith) (lip.trans hw.2) (norm_nonneg _) L0.le
    rwa [sub_zero, abs_of_pos d0] at this
  rw [← hI, h, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos d0] at err
  have a : d * m ≤ L * d * d := (mul_le_mul_of_nonneg_left (low s) d0.le).trans err
  have b : m ≤ L * d := le_of_mul_le_mul_left (by linarith) d0
  have c' : d * (2 * L) < m := (lt_div_iff₀ (by positivity)).1 d1
  nlinarith

/-- pairs `(s, d)` with vertical chord are isolated -/
theorem isolated (g : K.Generic v) (i : ι) (p : ℝ × ℝ) (d0 : 0 < p.2) (dπ : p.2 ≤ π)
    (hp : flat v (K.γ i (p.1 + p.2) - K.γ i p.1) = 0) :
    ∀ᶠ q in 𝓝 p, flat v (K.γ i (q.1 + q.2) - K.γ i q.1) = 0 → q = p := by
  set s := p.1
  set d := p.2
  set f : ℝ × ℝ → E := fun q => flat v (K.γ i (q.1 + q.2) - K.γ i q.1) with hf
  set f' : ℝ × ℝ →L[ℝ] E := (flat v).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (K.T i (s + d))
      - (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (K.T i s)) with hf'
  have der : HasFDerivAt f f' p := by
    have a : HasFDerivAt (fun q : ℝ × ℝ => K.γ i (q.1 + q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (K.T i (s + d))) p := by
      have := (K.hasDeriv i (s + d)).hasFDerivAt.comp p
        ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
      refine this.congr_fderiv ?_
      ext <;> simp
    have b : HasFDerivAt (fun q : ℝ × ℝ => K.γ i q.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (K.T i s)) p := by
      have := (K.hasDeriv i s).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
      refine this.congr_fderiv ?_
      ext <;> simp
    exact (flat v).hasFDerivAt.comp p (a.sub b)
  -- the derivative is injective
  have l0 : ⟪v, K.γ i (s + d) - K.γ i s⟫ ≠ 0 := fun h => by
    have := flat_eq_zero v _ hp
    rw [h, zero_smul, sub_eq_zero] at this
    obtain ⟨-, n, hn⟩ := K.simple _ _ _ _ this.symm
    have hl := K.ℓ_pos i
    have l2 := K.two_pi_le i
    have pp := pi_pos
    have e : d = n * K.ℓ i := by linarith
    have n0 : (0:ℝ) < n := by by_contra h; push_neg at h; nlinarith
    have : (1:ℤ) ≤ n := by exact_mod_cast n0
    have : (1:ℝ) ≤ n := by exact_mod_cast this
    nlinarith
  have indep := g.transverse i i s (s + d) _ l0 (flat_eq_zero v _ hp)
  have inj : Function.Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : flat v ((q.1 + q.2) • K.T i (s + d) - q.1 • K.T i s) = 0 := by
      simpa [hf'] using hq
    have h := flat_eq_zero v _ hq'
    set c := ⟪v, (q.1 + q.2) • K.T i (s + d) - q.1 • K.T i s⟫
    have z : ∑ j : Fin 3, (![-q.1, q.1 + q.2, -c] j) • (![K.T i s, K.T i (s + d), v] j) = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, neg_smul]
      rw [← sub_eq_zero] at h
      rw [← h]; abel
    have k := Fintype.linearIndependent_iff.1 indep _ z
    have k0 := k 0
    have k1 := k 1
    simp at k0 k1
    refine Prod.ext k0 ?_
    rw [k0] at k1; simpa using k1
  obtain ⟨C, C0, hC⟩ := (f' : ℝ × ℝ →ₗ[ℝ] E).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 inj)
  have small := der.isLittleO.def (c := 1 / (2 * C)) (by positivity)
  filter_upwards [small] with q hq h
  have e : f q - f p - f' (q - p) = -(f' (q - p)) := by
    rw [show f p = 0 from hp, show f q = 0 from h, sub_zero, zero_sub]
  rw [e, norm_neg] at hq
  have low : ‖q - p‖ ≤ C * ‖f' (q - p)‖ := by
    have := hC.le_mul_dist (q - p) 0
    simpa [dist_eq_norm] using this
  have C0' : (0:ℝ) < C := C0
  have : ‖q - p‖ ≤ ‖q - p‖ / 2 := by
    refine low.trans ((mul_le_mul_of_nonneg_left hq C0'.le).trans (le_of_eq ?_))
    field_simp
  have : ‖q - p‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- A6: the short arcs of a generic direction can be listed. -/
theorem exists_listing (g : K.Generic v) : ∃ S, K.Listing v S := by
  classical
  have fin : ∀ i, {p : ℝ × ℝ | p.1 ∈ Ico 0 (K.ℓ i) ∧ p.2 ∈ Ioo 0 π ∧ flat v (K.γ i (p.1 + p.2) - K.γ i p.1) = 0}.Finite := by
    intro i
    obtain ⟨δ, δ0, hδ⟩ := no_small g i
    set Z := {p : ℝ × ℝ | p ∈ Icc 0 (K.ℓ i) ×ˢ Icc δ π ∧ flat v (K.γ i (p.1 + p.2) - K.γ i p.1) = 0} with hZ
    have cont : Continuous fun p : ℝ × ℝ => flat v (K.γ i (p.1 + p.2) - K.γ i p.1) :=
      (flat v).continuous.comp (((K.γ_cont i).comp (by fun_prop)).sub ((K.γ_cont i).comp continuous_fst))
    have comp : IsCompact Z :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq cont continuous_const)
    have nb : ∀ p ∈ Z, ∃ U ∈ 𝓝 p, ∀ q ∈ U, q ∈ Z → q = p := fun p hp => by
      have h := isolated g i p (lt_of_lt_of_le δ0 hp.1.2.1) hp.1.2.2 hp.2
      exact ⟨_, h, fun q qU hq => qU hq.2⟩
    choose! U hU hU' using nb
    have zf : Z.Finite := by
      obtain ⟨t, ht, cov⟩ := comp.elim_nhds_subcover U hU
      refine t.finite_toSet.subset fun q hq => ?_
      obtain ⟨x, hx, qx⟩ := mem_iUnion₂.1 (cov hq)
      rw [hU' x (ht x hx) q qx hq]; exact hx
    refine zf.subset fun p hp => ⟨⟨⟨hp.1.1, hp.1.2.le⟩, ⟨?_, hp.2.1.2.le⟩⟩, hp.2.2⟩
    by_contra h
    push_neg at h
    exact hδ p.1 p.2 hp.2.1.1 h hp.2.2
  set S : Finset (Seg ι) := Finset.univ.biUnion fun i => (fin i).toFinset.image fun p => (i, p.1, p.1 + p.2) with hS
  have mem : ∀ A, A ∈ S ↔ A.2.1 ∈ Ico 0 (K.ℓ A.1) ∧ K.IsShort v A.1 A.2.1 A.2.2 := by
    intro A
    simp only [hS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finite.mem_toFinset, mem_setOf_eq]
    constructor
    · rintro ⟨i, p, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, by simp only; linarith [h2.1], by simp only; linarith [h2.2], _, flat_eq_zero v _ h3⟩
    · rintro ⟨h1, h2, h3, t, ht⟩
      refine ⟨A.1, (A.2.1, A.2.2 - A.2.1), ⟨h1, ⟨by simp only; linarith, by simpa using h3⟩, ?_⟩, ?_⟩
      · simp only [add_sub_cancel]; rw [ht, flat_smul_self g.unit]
      · simp
  refine ⟨S, fun A hA => ((mem A).1 hA).2, ?_, ?_⟩
  · intro i a b h
    obtain ⟨n, h0, h1⟩ := K.exists_rep i a
    refine ⟨(i, a + n * K.ℓ i, b + n * K.ℓ i), (mem _).2 ⟨⟨h0, h1⟩, h.shift n⟩, rfl, -n, ?_, ?_⟩ <;>
      · push_cast; ring
  · rintro A hA B hB ⟨e, n, ha, hb⟩
    have a0 := ((mem A).1 hA).1
    have b0 := ((mem B).1 hB).1
    rw [e] at ha hb b0
    have hl := K.ℓ_pos A.1
    have : n = 0 := by
      have u : (n:ℝ) < 1 := by
        by_contra c; push_neg at c; nlinarith [a0.1, a0.2, b0.1, b0.2]
      have w : (-1:ℝ) < n := by
        by_contra c; push_neg at c; nlinarith [a0.1, a0.2, b0.1, b0.2]
      have : n < 1 := by exact_mod_cast u
      have : -1 < n := by exact_mod_cast w
      omega
    subst this
    simp at ha hb
    exact Prod.ext e (Prod.ext ha hb)
end ThickLink
end Ropelength
