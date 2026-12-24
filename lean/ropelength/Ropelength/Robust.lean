/- Curves that are C¹-close to a thick link: a chord that is normal at both ends and shorter than `d < 2` is trivial.
This gives embeddedness, the isotopy to the thick link, and thickness after a small scaling. -/
import Ropelength.LinkEquiv
import Ropelength.Published
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength
namespace ThickLink
variable {n : ℕ} (K : ThickLink E3 (Fin n))

/-- a family of closed curves `g` with derivative `V`, close to `K` -/
structure Close (η : ℝ) (g V : Fin n → ℝ → E3) : Prop where
  der : ∀ i s, HasDerivAt (g i) (V i s) s
  cV : ∀ i, Continuous (V i)
  per : ∀ i, Function.Periodic (g i) (K.ℓ i)
  c0 : ∀ i s, ‖g i s - K.γ i s‖ ≤ η
  c1 : ∀ i s, ‖V i s - K.T i s‖ ≤ η

variable {K}

theorem per_int {g : ℝ → E3} {P : ℝ} (p : Function.Periodic g P) (m : ℤ) (s : ℝ) : g (s + m * P) = g s := p.int_mul m s

theorem Close.perV {η g V} (C : K.Close η g V) (i) : Function.Periodic (V i) (K.ℓ i) := fun s => by
  have h2 := (C.der i (s + K.ℓ i)).comp_add_const s (K.ℓ i)
  have : (fun x => g i (x + K.ℓ i)) = g i := funext (C.per i)
  rw [this] at h2
  exact h2.unique (C.der i s)

/-- near `s` the curve runs in the direction of `K.T i s0` -/
theorem Close.forward {η g V} (C : K.Close η g V) (hη : η ≤ 1/8) (i) (s0 x y : ℝ) (hxy : x ≤ y) (h : ∀ u ∈ Icc x y, |u - s0| ≤ 1/2)
    (U : E3) (hU : ‖U - K.T i s0‖ ≤ η) : (1/4) * (y - x) ≤ ⟪U, g i y - g i x⟫ := by
  have e : g i y - g i x = ∫ u in x..y, V i u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => C.der i u) ((C.cV i).intervalIntegrable _ _)).symm
  have e2 : ⟪U, g i y - g i x⟫ = ∫ u in x..y, ⟪U, V i u⟫ := by
    rw [e]
    exact ((innerSL ℝ U).intervalIntegral_comp_comm ((C.cV i).intervalIntegrable _ _)).symm
  rw [e2]
  have b : ∀ u ∈ Icc x y, (1/4:ℝ) ≤ ⟪U, V i u⟫ := by
    intro u hu
    have l := (K.lipschitz_T i).dist_le_mul u s0
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at l
    have l2 := l.trans (h u hu)
    have a : ⟪U, V i u⟫ = 1 + ⟪U - K.T i s0, V i u⟫ + ⟪K.T i s0, V i u - K.T i u⟫ + ⟪K.T i s0, K.T i u - K.T i s0⟫ := by
      have : ⟪K.T i s0, K.T i s0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, K.unit]; norm_num
      simp only [inner_sub_left, inner_sub_right]; linarith
    have nV : ‖V i u‖ ≤ 1 + η := by
      have := norm_add_le (V i u - K.T i u) (K.T i u)
      rw [sub_add_cancel, K.unit] at this; linarith [C.c1 i u]
    have a1 := abs_le.1 (abs_real_inner_le_norm (U - K.T i s0) (V i u))
    have a2 := abs_le.1 (abs_real_inner_le_norm (K.T i s0) (V i u - K.T i u))
    -- the last term is quadratic in the distance
    have a3 : ⟪K.T i s0, K.T i u - K.T i s0⟫ = -(‖K.T i u - K.T i s0‖^2) / 2 := by
      have := @norm_sub_sq_real E3 _ _ (K.T i u) (K.T i s0)
      rw [K.unit, K.unit] at this
      have t : ⟪K.T i s0, K.T i s0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, K.unit]; norm_num
      rw [inner_sub_right, t, real_inner_comm, this]; ring
    have a4 : ‖K.T i u - K.T i s0‖^2 ≤ 1/4 := by nlinarith [norm_nonneg (K.T i u - K.T i s0)]
    have h0 : 0 ≤ η := (norm_nonneg _).trans hU
    have b1 : ‖U - K.T i s0‖ * ‖V i u‖ ≤ η * (1 + η) := mul_le_mul hU nV (norm_nonneg _) h0
    have b2 : ‖K.T i s0‖ * ‖V i u - K.T i u‖ ≤ η := by rw [K.unit, one_mul]; exact C.c1 i u
    rw [a, a3]; nlinarith
  have := intervalIntegral.integral_mono_on hxy (intervalIntegral.intervalIntegrable_const (c := (1/4:ℝ)))
    ((continuous_const.inner (C.cV i)).intervalIntegrable (μ := volume) x y) b
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

variable (K)

/-- the robust form of `normal` and `simple` -/
theorem robust (d : ℝ) (hd : d < 2) : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ g V, K.Close η g V → ∀ i j s s',
    ⟪g j s' - g i s, V i s⟫ = 0 → ⟪g j s' - g i s, V j s'⟫ = 0 → ‖g j s' - g i s‖ ≤ d → i = j ∧ ∃ m : ℤ, s' = s + m * K.ℓ i := by
  have main : ∀ i j, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ g V, K.Close η g V → ∀ s s',
      ⟪g j s' - g i s, V i s⟫ = 0 → ⟪g j s' - g i s, V j s'⟫ = 0 → ‖g j s' - g i s‖ ≤ d →
      i = j ∧ ∃ m : ℤ, |s' - s - m * K.ℓ i| < 1/2 := by
    intro i j
    let F : ℝ × ℝ → ℝ := fun p => |⟪K.γ j p.2 - K.γ i p.1, K.T i p.1⟫| + |⟪K.γ j p.2 - K.γ i p.1, K.T j p.2⟫|
      + max 0 (‖K.γ j p.2 - K.γ i p.1‖ - d)
    have cF : Continuous F := by
      have a := (K.γ_cont j).comp (continuous_snd (X := ℝ) (Y := ℝ))
      have b := (K.γ_cont i).comp (continuous_fst (X := ℝ) (Y := ℝ))
      have a' := (K.cont j).comp (continuous_snd (X := ℝ) (Y := ℝ))
      have b' := (K.cont i).comp (continuous_fst (X := ℝ) (Y := ℝ))
      exact (((a.sub b).inner b').abs.add ((a.sub b).inner a').abs).add (continuous_const.max ((a.sub b).norm.sub continuous_const))
    let Z : Set (ℝ × ℝ) := (Icc 0 (K.ℓ i) ×ˢ Icc 0 (K.ℓ j)) ∩ {p | i = j ∧ ∃ m : ℤ, |p.2 - p.1 - m * K.ℓ i| < 1/2}ᶜ
    have op : IsOpen {p : ℝ × ℝ | i = j ∧ ∃ m : ℤ, |p.2 - p.1 - m * K.ℓ i| < 1/2} := by
      by_cases e : i = j
      · simp only [e, true_and, setOf_exists]
        exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
      · simp [e]
    have cZ : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).inter_right op.isClosed_compl
    have pos : ∀ p ∈ Z, 0 < F p := by
      rintro p ⟨-, hp⟩
      by_contra c
      have h1 := abs_nonneg ⟪K.γ j p.2 - K.γ i p.1, K.T i p.1⟫
      have h2 := abs_nonneg ⟪K.γ j p.2 - K.γ i p.1, K.T j p.2⟫
      have h3 := le_max_left 0 (‖K.γ j p.2 - K.γ i p.1‖ - d)
      have h4 := le_max_right 0 (‖K.γ j p.2 - K.γ i p.1‖ - d)
      have c' : |⟪K.γ j p.2 - K.γ i p.1, K.T i p.1⟫| + |⟪K.γ j p.2 - K.γ i p.1, K.T j p.2⟫| + max 0 (‖K.γ j p.2 - K.γ i p.1‖ - d) ≤ 0 :=
        not_lt.1 c
      obtain ⟨e, m, hm⟩ := K.simple i j p.1 p.2 (K.normal i j p.1 p.2 (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith)) (by linarith))
      exact hp ⟨e, m, by rw [hm]; norm_num⟩
    obtain ⟨μ, μ0, hμ⟩ : ∃ μ > 0, ∀ p ∈ Z, μ ≤ F p := by
      rcases Z.eq_empty_or_nonempty with e | e
      · exact ⟨1, one_pos, by simp [e]⟩
      · obtain ⟨p, hp, m⟩ := cZ.exists_isMinOn e cF.continuousOn
        exact ⟨F p, pos p hp, fun q hq => m hq⟩
    have sm : ∀ᶠ η in 𝓝[>] (0:ℝ), η < μ / 12 := (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
    filter_upwards [sm, self_mem_nhdsWithin] with η hη η0 g V C s s' h1 h2 h3
    have η0 : 0 < η := η0
    by_contra con
    -- move the parameters into one period
    obtain ⟨a, ha, -⟩ := existsUnique_add_zsmul_mem_Ico (K.ℓ_pos i) s 0
    obtain ⟨b, hb, -⟩ := existsUnique_add_zsmul_mem_Ico (K.ℓ_pos j) s' 0
    rw [zsmul_eq_mul, zero_add] at ha hb
    have m := hμ (s + a * K.ℓ i, s' + b * K.ℓ j) ⟨⟨Ico_subset_Icc_self ha, Ico_subset_Icc_self hb⟩, by
      rintro ⟨e, m, hm⟩
      refine con ⟨e, m + a - b, ?_⟩
      subst e
      have hm' : |(s' + b * K.ℓ i) - (s + a * K.ℓ i) - m * K.ℓ i| < 1/2 := hm
      have q : s' - s - ((m + a - b : ℤ):ℝ) * K.ℓ i = (s' + b * K.ℓ i) - (s + a * K.ℓ i) - m * K.ℓ i := by push_cast; ring
      rw [q]; exact hm'⟩
    have m : μ ≤ |⟪K.γ j s' - K.γ i s, K.T i s⟫| + |⟪K.γ j s' - K.γ i s, K.T j s'⟫| + max 0 (‖K.γ j s' - K.γ i s‖ - d) := by
      simpa only [F, per_int (K.periodic i), per_int (K.periodic j), per_int (K.T_periodic i), per_int (K.T_periodic j)] using m
    set D := K.γ j s' - K.γ i s
    set D' := g j s' - g i s
    have q : ‖D - D'‖ ≤ 2 * η := by
      have : D - D' = (g i s - K.γ i s) - (g j s' - K.γ j s') := by simp only [D, D']; abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith [C.c0 i s, C.c0 j s'])
    have d0 : 0 ≤ d := (norm_nonneg _).trans h3
    have key : ∀ U W : E3, ‖W‖ = 1 → ‖U - W‖ ≤ η → ⟪D', U⟫ = 0 → |⟪D, W⟫| ≤ 4 * η := by
      intro U W hW hU z
      have : ⟪D, W⟫ = ⟪D - D', W⟫ - ⟪D', U - W⟫ := by
        rw [inner_sub_right, z, ← sub_add, sub_zero, ← inner_add_left, sub_add_cancel]
      rw [this]
      have a1 := abs_real_inner_le_norm (D - D') W
      have a2 := abs_real_inner_le_norm D' (U - W)
      rw [hW, mul_one] at a1
      have a3 : ‖D'‖ * ‖U - W‖ ≤ d * η := mul_le_mul h3 hU (norm_nonneg _) d0
      have a4 : d * η ≤ 2 * η := mul_le_mul_of_nonneg_right hd.le η0.le
      exact (abs_sub _ _).trans (by linarith)
    have k1 := key _ _ (K.unit i s) (C.c1 i s) h1
    have k2 := key _ _ (K.unit j s') (C.c1 j s') h2
    have k3 : max 0 (‖D‖ - d) ≤ 2 * η := max_le (by linarith) (by
      have := norm_add_le (D - D') D'
      rw [sub_add_cancel] at this; linarith)
    linarith
  have all : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i j, ∀ g V, K.Close η g V → ∀ s s',
      ⟪g j s' - g i s, V i s⟫ = 0 → ⟪g j s' - g i s, V j s'⟫ = 0 → ‖g j s' - g i s‖ ≤ d →
      i = j ∧ ∃ m : ℤ, |s' - s - m * K.ℓ i| < 1/2 := by
    simp only [eventually_all]; exact main
  have sm : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/8 := (eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [all, sm] with η all sm g V C i j s s' h1 h2 h3
  obtain ⟨e, m, hm⟩ := all i j g V C s s' h1 h2 h3
  subst e
  refine ⟨rfl, m, ?_⟩
  set r := s' - m * K.ℓ i with hr
  have gr : g i r = g i s' := by
    have := per_int (C.per i) m r
    rw [← this]; congr 1; simp [hr]
  rw [← gr] at h1
  have hm' := abs_lt.1 hm
  suffices r = s by linarith
  rcases le_total s r with h | h
  · have := C.forward sm.le i s s r h (fun u hu => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]) (V i s) (C.c1 i s)
    rw [real_inner_comm, h1] at this; linarith
  · have := C.forward sm.le i s r s h (fun u hu => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]) (V i s) (C.c1 i s)
    have e : ⟪g i s - g i r, V i s⟫ = -⟪g i r - g i s, V i s⟫ := by rw [← inner_neg_left, neg_sub]
    rw [real_inner_comm, e, h1] at this; linarith

/-- **C¹-close curves have the same link type.** -/
theorem close_type (IE : IsotopyExtension) : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ g V, K.Close η g V → ∀ L : Link, HasType L K.ℓ K.γ → HasType L K.ℓ g := by
  have sm : ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1/8 := (eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [K.robust 1 (by norm_num), sm, self_mem_nhdsWithin] with η rob sm η0 g V C L hL
  have η0 : 0 < η := η0
  let G : ℝ → Fin n → ℝ → E3 := fun t i s => K.γ i s + t • (g i s - K.γ i s)
  let W : ℝ → Fin n → ℝ → E3 := fun t i s => K.T i s + t • (V i s - K.T i s)
  have cl : ∀ t ∈ I01, K.Close η (G t) (W t) := fun t ht => by
    have b : ∀ x : E3, ‖x‖ ≤ η → ‖t • x‖ ≤ η := fun x hx => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg x]
    exact ⟨fun i s => (K.hasDeriv i s).add (((C.der i s).sub (K.hasDeriv i s)).const_smul t),
      fun i => (K.cont i).add (((C.cV i).sub (K.cont i)).const_smul t), fun i s => by simp only [G, C.per i s, K.periodic i s],
      fun i s => by simp only [G, add_sub_cancel_left]; exact b _ (C.c0 i s), fun i s => by simp only [W, add_sub_cancel_left]; exact b _ (C.c1 i s)⟩
  have cg : ∀ i, Continuous (g i) := fun i => continuous_iff_continuousAt.2 fun s => (C.der i s).continuousAt
  have nW : ∀ t ∈ I01, ∀ i s, ‖W t i s‖ ≤ 2 ∧ W t i s ≠ 0 := fun t ht i s => by
    have a := norm_add_le (W t i s - K.T i s) (K.T i s)
    have b := norm_sub_norm_le (K.T i s) (W t i s)
    rw [norm_sub_rev] at b
    rw [sub_add_cancel, K.unit] at a; rw [K.unit] at b
    have := (cl t ht).c1 i s
    have low : 0 < ‖W t i s‖ := by linarith
    exact ⟨by linarith, norm_pos_iff.1 low⟩
  have reg : RegularFamily K.ℓ G := by
    refine ⟨K.ℓ_pos, fun i => ?_, fun t i s => by simp only [G, C.per i s, K.periodic i s], fun t ht i j x y e => ?_, fun t0 ht0 d _ i x0 x1 h01 rest => ?_⟩
    · exact ((K.γ_cont i).comp continuous_snd).add (continuous_fst.smul (((cg i).comp continuous_snd).sub ((K.γ_cont i).comp continuous_snd)))
    · have z : G t j y - G t i x = 0 := by rw [e, sub_self]
      obtain ⟨e, m, hm⟩ := rob _ _ (cl t ht) i j x y (by rw [z, inner_zero_left]) (by rw [z, inner_zero_left]) (by rw [z, norm_zero]; norm_num)
      subst e
      refine ⟨rfl, -m, fun w hw => ?_⟩
      have : y + ((-m : ℤ):ℝ) * K.ℓ i = x := by rw [hm]; push_cast; ring
      rw [this, uIcc_self] at hw
      rw [mem_singleton_iff.1 hw]
    · have e : x0 = x1 := by
        by_contra ne
        have lt := lt_of_le_of_ne h01 ne
        have a := ((cl t0 ht0).der i x0).hasDerivWithinAt (s := Icc x0 x1)
        have b := (hasDerivWithinAt_const x0 (Icc x0 x1) (G t0 i x0)).congr rest rfl
        exact (nW t0 ht0 i x0).2 ((uniqueDiffOn_Icc lt x0 (left_mem_Icc.2 h01)).eq_deriv _ a b)
      subst e
      refine ⟨K.T i x0, 1/8, by norm_num, 1/2, by norm_num, fun t ht _ _ x y hx hxy hy => ?_⟩
      have f := (cl t ht).forward sm.le i x0 x y hxy (fun u hu => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]) (K.T i x0) (by rw [sub_self, norm_zero]; exact η0.le)
      have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G t i) (f' := W t i) (C := 2) (s := univ) (x := x) (y := y)
        (fun u _ => ((cl t ht).der i u).hasDerivWithinAt) (fun u _ => (nW t ht i u).1) convex_univ (mem_univ _) (mem_univ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y - x)] at l
      linarith
  have G0 : G 0 = K.γ := by funext i s; simp [G]
  have G1 : G 1 = g := by funext i s; simp [G]
  have := IE n K.ℓ G reg (fun i => by
    rw [G1]
    have lt := K.ℓ_pos i
    refine ⟨1, ![0, K.ℓ i], ?_, by simp, fun j => Or.inr ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
      exact lt
    have c : ContDiff ℝ 1 (g i) := by
      rw [contDiff_one_iff_deriv]
      have d : deriv (g i) = V i := funext fun s => (C.der i s).deriv
      exact ⟨fun s => (C.der i s).differentiableAt, d ▸ C.cV i⟩
    have j0 : j = 0 := Subsingleton.elim _ _
    subst j0
    have l : (![0, K.ℓ i] : Fin 2 → ℝ) (Fin.castSucc 0) < (![0, K.ℓ i] : Fin 2 → ℝ) (Fin.succ 0) := by simpa using lt
    refine ⟨c.contDiffOn, fun t ht => ?_⟩
    rw [(C.der i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc l t ht)]
    have := (nW 1 ⟨zero_le_one, le_rfl⟩ i t).2
    simpa [W] using this) L (by rw [G0]; exact hL)
  rwa [G1] at this
end ThickLink
end Ropelength
