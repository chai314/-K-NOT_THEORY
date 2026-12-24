/- `LinkingInvariance` is proved here: the Gauss integral does not change under a homotopy that keeps the two closed curves disjoint.
A continuous homotopy is cut into finitely many straight homotopies between averaged curves. -/
import Ropelength.GaussForm
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

theorem find_piece {k : ℕ} (b : Fin (k+1) → ℝ) {y : ℝ} (h0 : b 0 ≤ y) (h1 : y < b (Fin.last k)) :
    ∃ j : Fin k, b j.castSucc ≤ y ∧ y < b j.succ := by
  by_contra c
  push_neg at c
  have : ∀ i : Fin (k+1), b i ≤ y := fun i => Fin.induction h0 (fun j hj => c j hj) i
  exact absurd h1 (not_lt.2 (this _))

theorem PieceC1.curve {P : ℝ} {g : ℝ → E3} (P0 : 0 < P) (cg : Continuous g) (per : Function.Periodic g P) (h : PieceC1 P g) :
    ∃ g', Curve P g g' := by
  obtain ⟨k, b, mono, last, c⟩ := h
  have lt : ∀ j : Fin k, b j.castSucc < b j.succ := fun j => mono j.castSucc_lt_succ
  choose C hC using fun j => isCompact_Icc.exists_bound_of_continuousOn ((c j).continuousOn_derivWithin (uniqueDiffOn_Icc (lt j)) le_rfl)
  set D := ∑ j, |C j| with hD
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have inside : ∀ j : Fin k, ∀ x ∈ Ioo (b j.castSucc) (b j.succ), HasDerivAt g (deriv g x) x ∧ ‖deriv g x‖ ≤ D := fun j x hx => by
    have nb : Icc (b j.castSucc) (b j.succ) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have d := ((c j).differentiableOn le_rfl x (Ioo_subset_Icc_self hx)).differentiableAt nb
    refine ⟨d.hasDerivAt, ?_⟩
    rw [← derivWithin_of_mem_nhds nb]
    exact (hC j x (Ioo_subset_Icc_self hx)).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
  let S : Set ℝ := ⋃ (j : Fin (k+1)) (m : ℤ), {b j + m * P}
  have hS : S.Countable := countable_iUnion fun j => countable_iUnion fun m => countable_singleton _
  have off : ∀ x ∉ S, HasDerivAt g (deriv g x) x ∧ ‖deriv g x‖ ≤ D := fun x hx => by
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x (b 0)
    rw [zsmul_eq_mul] at hm
    obtain ⟨j, h1, h2⟩ := find_piece b hm.1 (by rw [last]; exact hm.2)
    have h1' : b j.castSucc < x + m * P := lt_of_le_of_ne h1 fun e => hx (by
      simp only [S, mem_iUnion, mem_singleton_iff]
      exact ⟨j.castSucc, -m, by push_cast; linarith⟩)
    obtain ⟨d, n⟩ := inside j _ ⟨h1', h2⟩
    have s := d.comp_add_const x (m * P)
    have e : (fun x => g (x + m * P)) = g := funext fun x => per.int_mul m x
    rw [e] at s
    rw [s.deriv]
    exact ⟨s, n⟩
  refine ⟨fun x => if ‖deriv g x‖ ≤ D then deriv g x else 0, cg, per, ?_, ⟨D, D0, fun x => ?_⟩, S, hS, fun x hx => ?_⟩
  · exact Measurable.ite (measurableSet_le (measurable_deriv g).norm measurable_const) (measurable_deriv g) measurable_const
  · beta_reduce; split_ifs with h
    · exact h
    · simpa using D0
  · obtain ⟨d, n⟩ := off x hx
    beta_reduce; rw [if_pos n]; exact d

/-- a continuous family of closed curves is uniformly continuous -/
theorem unif {P : ℝ} (P0 : 0 < P) {A : ℝ → ℝ → E3} (cA : Continuous fun q : ℝ × ℝ => A q.1 q.2) (per : ∀ t, Function.Periodic (A t) P) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ I01, ∀ t ∈ I01, ∀ x y, |s - t| < δ → |x - y| < δ → ‖A s x - A t y‖ < ε := by
  have K : IsCompact (I01 ×ˢ Icc (-1:ℝ) (P+1)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, δ0, h⟩ := Metric.uniformContinuousOn_iff.1 (K.uniformContinuousOn_of_continuous cA.continuousOn) ε ε0
  refine ⟨min δ 1, lt_min δ0 one_pos, fun s hs t ht x y h1 h2 => ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
  rw [zsmul_eq_mul, zero_add] at hm
  have h2' := abs_lt.1 (h2.trans_le (min_le_right _ _))
  have := h (s, x + m * P) ⟨hs, by linarith [hm.1], by linarith [hm.2]⟩ (t, y + m * P) ⟨ht, by linarith [hm.1], by linarith [hm.2]⟩ (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨h1.trans_le (min_le_left _ _), ?_⟩
    beta_reduce; rw [add_sub_add_right_eq_sub]; exact h2.trans_le (min_le_left _ _))
  rw [dist_eq_norm] at this
  simpa only [(per s).int_mul m x, (per t).int_mul m y] using this

/-- the average over a short window -/
theorem avg_curve {P δ : ℝ} (δ0 : 0 < δ) {a : ℝ → E3} (ca : Continuous a) (per : Function.Periodic a P) {ε : ℝ}
    (h : ∀ x y, |x - y| ≤ δ → ‖a x - a y‖ ≤ ε) : ∃ b b', Curve P b b' ∧ ∀ x, ‖b x - a x‖ ≤ ε := by
  have F : ∀ s, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, a u) (a s) s := fun s => (ca.integral_hasStrictDerivAt 0 s).hasDerivAt
  have D : ∀ s, HasDerivAt (fun s => ∫ u in s..s+δ, a u) (a (s+δ) - a s) s := fun s => by
    have e : (fun s => ∫ u in s..s+δ, a u) = fun s => (∫ u in (0:ℝ)..s+δ, a u) - ∫ u in (0:ℝ)..s, a u := by
      funext s
      rw [intervalIntegral.integral_interval_sub_left (ca.intervalIntegrable _ _) (ca.intervalIntegrable _ _)]
    rw [e]; exact ((F (s+δ)).comp_add_const s δ).sub (F s)
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (h 0 0 (by simpa using δ0.le))
  have cd : Continuous fun s => δ⁻¹ • (a (s + δ) - a s) := ((ca.comp (continuous_id.add continuous_const)).sub ca).const_smul _
  refine ⟨fun s => δ⁻¹ • ∫ u in s..s+δ, a u, fun s => δ⁻¹ • (a (s + δ) - a s), ⟨?_, fun s => ?_, cd.measurable, ⟨δ⁻¹ * ε, by positivity, fun s => ?_⟩, ∅, countable_empty, fun s _ => (D s).const_smul δ⁻¹⟩, fun s => ?_⟩
  · exact continuous_iff_continuousAt.2 fun s => ((D s).const_smul δ⁻¹).continuousAt
  · have := intervalIntegral.integral_comp_add_right (a := s) (b := s+δ) (fun u => a u) P
    simp only [per _] at this
    beta_reduce
    rw [this, show s + P + δ = s + δ + P by ring]
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ0]
    exact mul_le_mul_of_nonneg_left (h _ _ (by rw [add_sub_cancel_left, abs_of_pos δ0])) (inv_nonneg.2 δ0.le)
  · have e : δ⁻¹ • (∫ u in s..s+δ, a u) - a s = δ⁻¹ • ∫ u in s..s+δ, (a u - a s) := by
      rw [intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_sub, smul_smul, add_sub_cancel_left, inv_mul_cancel₀ δ0.ne', one_smul]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s+δ) (f := fun u => a u - a s) (C := ε) (fun u hu => by
      rw [uIoc_of_le (by linarith)] at hu
      exact h _ _ (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]))
    rw [add_sub_cancel_left, abs_of_pos δ0] at b
    beta_reduce
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ0]
    calc δ⁻¹ * _ ≤ δ⁻¹ * (ε * δ) := mul_le_mul_of_nonneg_left b (inv_nonneg.2 δ0.le)
      _ = ε := by field_simp

theorem far_pos {P Q : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) {A B : ℝ → ℝ → E3} (cA : Continuous fun q : ℝ × ℝ => A q.1 q.2) (cB : Continuous fun q : ℝ × ℝ => B q.1 q.2)
    (pA : ∀ t, Function.Periodic (A t) P) (pB : ∀ t, Function.Periodic (B t) Q) (dis : ∀ t ∈ I01, ∀ x y, A t x ≠ B t y) :
    ∃ d > 0, ∀ t ∈ I01, ∀ x y, d ≤ ‖A t x - B t y‖ := by
  have K : IsCompact (I01 ×ˢ Icc (0:ℝ) P ×ˢ Icc (0:ℝ) Q) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have c : Continuous fun q : ℝ × ℝ × ℝ => ‖A q.1 q.2.1 - B q.1 q.2.2‖ :=
    ((cA.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub (cB.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).norm
  obtain ⟨q, hq, hm⟩ := K.exists_isMinOn ⟨(0, 0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, P0.le⟩, ⟨le_rfl, Q0.le⟩⟩ c.continuousOn
  refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (dis q.1 hq.1 q.2.1 q.2.2)), fun t ht x y => ?_⟩
  obtain ⟨m, hm1, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
  obtain ⟨l, hl1, -⟩ := existsUnique_add_zsmul_mem_Ico Q0 y 0
  rw [zsmul_eq_mul, zero_add] at hm1 hl1
  have := hm (show (t, x + m * P, y + l * Q) ∈ _ from ⟨ht, Ico_subset_Icc_self hm1, Ico_subset_Icc_self hl1⟩)
  simpa only [mem_setOf_eq, (pA t).int_mul m x, (pB t).int_mul l y] using this

theorem gi_symm {P Q d : ℝ} {a a' b b' : ℝ → E3} (ha : Curve P a a') (hb : Curve Q b b') (P0 : 0 < P) (Q0 : 0 < Q) (d0 : 0 < d)
    (far : ∀ x y, d ≤ ‖a x - b y‖) : gi P Q a a' b b' = gi Q P b b' a a' := by
  obtain ⟨A, A0, hA⟩ := ha.bdd
  obtain ⟨C, C0, hC⟩ := hb.bdd
  have m : Measurable fun q : ℝ × ℝ => det3 (a' q.1) (b' q.2) (field (a q.1 - b q.2)) :=
    meas_det3 (ha.meas.comp measurable_fst) (hb.meas.comp measurable_snd)
      (meas_field ((ha.cont.measurable.comp measurable_fst).sub (hb.cont.measurable.comp measurable_snd)))
  unfold gi
  rw [swap_box (f := fun x y => det3 (a' x) (b' y) (field (a x - b y))) m P0.le Q0.le (C := 6 * (A * C * (d^2)⁻¹)) fun x _ y _ => by
    refine (det3_bound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact mul_le_mul (mul_le_mul (hA x) (hC y) (norm_nonneg _) A0) (field_bound d0 (far x y)) (norm_nonneg _) (mul_nonneg A0 C0)]
  refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce
  have : field (a x - b y) = -field (b y - a x) := by unfold field; rw [norm_sub_rev, ← smul_neg, neg_sub]
  rw [this]; simp only [det3_coord, PiLp.neg_apply]; ring

/-- two pairs of curves near the same disjoint pair have the same Gauss integral -/
theorem near_pair {P Q d : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) (d0 : 0 < d) {A B a a' b b' c c' e e' : ℝ → E3} (far : ∀ x y, d ≤ ‖A x - B y‖)
    (ha : Curve P a a') (hb : Curve Q b b') (hc : Curve P c c') (he : Curve Q e e') (na : ∀ x, ‖a x - A x‖ ≤ d/4) (nc : ∀ x, ‖c x - A x‖ ≤ d/4)
    (nb : ∀ x, ‖b x - B x‖ ≤ d/4) (ne : ∀ x, ‖e x - B x‖ ≤ d/4) : gi P Q a a' b b' = gi P Q c c' e e' := by
  have mix : ∀ (p q r : E3) (t : ℝ), t ∈ I01 → ‖p - r‖ ≤ d/4 → ‖q - r‖ ≤ d/4 → ‖p + t • (q - p) - r‖ ≤ d/4 := fun p q r t ht h1 h2 => by
    have : p + t • (q - p) - r = (1 - t) • (p - r) + t • (q - r) := by module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2])]
    nlinarith [ht.1, ht.2]
  have sep : ∀ (p q : E3) x y, ‖p - A x‖ ≤ d/4 → ‖q - B y‖ ≤ d/4 → d/2 ≤ ‖p - q‖ := fun p q x y h1 h2 => by
    have : A x - B y = (p - q) - (p - A x) + (q - B y) := by abel
    have h := far x y
    rw [this] at h
    linarith [norm_add_le ((p - q) - (p - A x)) (q - B y), norm_sub_le (p - q) (p - A x)]
  have h2 : 0 < d/2 := by linarith
  have s1 := straight ha hb he P0 Q0 h2 fun t ht x y => sep _ _ x y (na x) (mix _ _ _ t ht (nb y) (ne y))
  have s2 := straight he ha hc Q0 P0 h2 fun t ht y x => by
    rw [norm_sub_rev]; exact sep _ _ x y (mix _ _ _ t ht (na x) (nc x)) (ne y)
  rw [s1, gi_symm ha he P0 Q0 h2 fun x y => sep _ _ x y (na x) (ne y), s2, gi_symm hc he P0 Q0 h2 fun x y => sep _ _ x y (nc x) (ne y)]

theorem linking_curves {P Q : ℝ} {A B : ℝ → ℝ → E3} (P0 : 0 < P) (Q0 : 0 < Q) (cA : Continuous fun q : ℝ × ℝ => A q.1 q.2)
    (cB : Continuous fun q : ℝ × ℝ => B q.1 q.2) (pA : ∀ t, Function.Periodic (A t) P) (pB : ∀ t, Function.Periodic (B t) Q)
    (dis : ∀ t ∈ I01, ∀ x y, A t x ≠ B t y) (rA0 : ∃ a', Curve P (A 0) a') (rA1 : ∃ a', Curve P (A 1) a')
    (rB0 : ∃ b', Curve Q (B 0) b') (rB1 : ∃ b', Curve Q (B 1) b') : gauss P Q (A 0) (B 0) = gauss P Q (A 1) (B 1) := by
  obtain ⟨d, d0, far⟩ := far_pos P0 Q0 cA cB pA pB dis
  obtain ⟨δ1, δ10, uA⟩ := unif P0 cA pA (show 0 < d/8 by linarith)
  obtain ⟨δ2, δ20, uB⟩ := unif Q0 cB pB (show 0 < d/8 by linarith)
  set δ := min δ1 δ2 with hδ
  have δ0 : 0 < δ := lt_min δ10 δ20
  have sec : ∀ {A : ℝ → ℝ → E3}, (Continuous fun q : ℝ × ℝ => A q.1 q.2) → ∀ t, Continuous (A t) := fun cA t => cA.comp (Continuous.prodMk_right t)
  -- the common value near time `t`
  have ex : ∀ t ∈ I01, ∃ a a' b b', Curve P a a' ∧ Curve Q b b' ∧ (∀ x, ‖a x - A t x‖ ≤ d/8) ∧ ∀ x, ‖b x - B t x‖ ≤ d/8 := fun t ht => by
    have z : |t - t| < δ1 ∧ |t - t| < δ2 := by rw [sub_self, abs_zero]; exact ⟨δ10, δ20⟩
    obtain ⟨a, a', ha, na⟩ := avg_curve (half_pos δ0) (sec cA t) (pA t) (ε := d/8) fun x y h =>
      (uA t ht t ht x y z.1 (by linarith [min_le_left δ1 δ2])).le
    obtain ⟨b, b', hb, nb⟩ := avg_curve (half_pos δ0) (sec cB t) (pB t) (ε := d/8) fun x y h =>
      (uB t ht t ht x y z.2 (by linarith [min_le_right δ1 δ2])).le
    exact ⟨a, a', b, b', ha, hb, na, nb⟩
  obtain ⟨a0, ha0⟩ := rA0
  obtain ⟨a1, ha1⟩ := rA1
  obtain ⟨b0, hb0⟩ := rB0
  obtain ⟨b1, hb1⟩ := rB1
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have N0 : (0:ℝ) < N := (inv_pos.2 δ0).trans hN
  have mem : ∀ k : ℕ, k ≤ N → (k:ℝ) / N ∈ I01 := fun k hk => ⟨by positivity, (div_le_one N0).2 (by exact_mod_cast hk)⟩
  have ind : ∀ k : ℕ, k ≤ N → ∀ a a' b b', Curve P a a' → Curve Q b b' → (∀ x, ‖a x - A (k/N) x‖ ≤ d/8) → (∀ x, ‖b x - B (k/N) x‖ ≤ d/8) →
      gi P Q (A 0) a0 (B 0) b0 = gi P Q a a' b b' := by
    intro k
    induction k with
    | zero =>
      intro _ a a' b b' ha hb na nb
      have z : ((0:ℕ):ℝ) / N = 0 := by simp
      rw [z] at na nb
      exact near_pair P0 Q0 d0 (far 0 ⟨le_rfl, zero_le_one⟩) ha0 hb0 ha hb (fun x => by rw [sub_self, norm_zero]; linarith) (fun x => (na x).trans (by linarith))
        (fun x => by rw [sub_self, norm_zero]; linarith) (fun x => (nb x).trans (by linarith))
    | succ k ih =>
      intro hk a a' b b' ha hb na nb
      have mk := mem k (by omega)
      have mk1 := mem (k+1) hk
      obtain ⟨c, c', e, e', hc, he, nc, ne⟩ := ex _ mk
      rw [ih (by omega) c c' e e' hc he nc ne]
      have st : |((k+1:ℕ):ℝ)/N - k/N| < δ := by
        have : ((k+1:ℕ):ℝ)/N - k/N = (N:ℝ)⁻¹ := by push_cast; field_simp; ring
        rw [this, abs_of_pos (inv_pos.2 N0)]; exact inv_lt_of_inv_lt₀ δ0 hN
      have tri : ∀ p q r : E3, ‖p - q‖ ≤ d/8 → ‖q - r‖ < d/8 → ‖p - r‖ ≤ d/4 := fun p q r h1 h2 => by
        have := norm_sub_le_norm_sub_add_norm_sub p q r; linarith
      have z : ∀ x : ℝ, |x - x| < δ1 ∧ |x - x| < δ2 := fun x => by rw [sub_self, abs_zero]; exact ⟨δ10, δ20⟩
      exact near_pair P0 Q0 d0 (far _ mk) hc he ha hb (fun x => (nc x).trans (by linarith))
        (fun x => tri _ _ _ (na x) (uA _ mk1 _ mk x x (st.trans_le (min_le_left _ _)) (z x).1)) (fun x => (ne x).trans (by linarith))
        (fun x => tri _ _ _ (nb x) (uB _ mk1 _ mk x x (st.trans_le (min_le_right _ _)) (z x).2))
  rw [gauss_eq ha0 hb0, gauss_eq ha1 hb1]
  congr 1
  have o : ((N:ℕ):ℝ) / N = 1 := div_self N0.ne'
  exact ind N le_rfl _ _ _ _ ha1 hb1 (fun x => by rw [o, sub_self, norm_zero]; linarith) (fun x => by rw [o, sub_self, norm_zero]; linarith)

theorem linking_invariance : LinkingInvariance := by
  intro P Q A B P0 Q0 cA cB pA pB dis rA0 rA1 rB0 rB1
  have sec : ∀ {A : ℝ → ℝ → E3}, (Continuous fun q : ℝ × ℝ => A q.1 q.2) → ∀ t, Continuous (A t) := fun cA t => cA.comp (Continuous.prodMk_right t)
  exact linking_curves P0 Q0 cA cB pA pB dis (rA0.curve P0 (sec cA 0) (pA 0)) (rA1.curve P0 (sec cA 1) (pA 1)) (rB0.curve Q0 (sec cB 0) (pB 0)) (rB1.curve Q0 (sec cB 1) (pB 1))
end Ropelength
