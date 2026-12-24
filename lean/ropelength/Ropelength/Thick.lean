/- Links of thickness at least 1, and Lemmas 3.1 to 3.3 of ropelength.tex. -/
import Ropelength.Arc
open Real MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace Ropelength
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A link of thickness at least 1, the centre line of a rope of radius 1. The components are indexed by `ι`;
component `i` is parametrised by arc length with period `ℓ i`. -/
structure ThickLink (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ι : Type*) where
  γ : ι → ℝ → E
  T : ι → ℝ → E
  ℓ : ι → ℝ
  ℓ_pos : ∀ i, 0 < ℓ i
  hasDeriv : ∀ i s, HasDerivAt (γ i) (T i s) s
  cont : ∀ i, Continuous (T i)
  unit : ∀ i s, ‖T i s‖ = 1
  periodic : ∀ i, Function.Periodic (γ i) (ℓ i)
  /-- the components are simple and disjoint -/
  simple : ∀ i j s s', γ i s = γ j s' → i = j ∧ ∃ n : ℤ, s' = s + n * ℓ i
  /-- (T1): the angle between `T s` and `T s'` is at most `|s - s'|` -/
  curv : ∀ i s s', |s - s'| ≤ π → cos (s - s') ≤ ⟪T i s, T i s'⟫
  /-- a chord that is normal to the link at both ends has length at least 2.
  This follows from condition (T2) of the paper, see `normal_of_discs`, so the class of links is at least as large. -/
  normal : ∀ i j s s', ⟪γ j s' - γ i s, T i s⟫ = 0 → ⟪γ j s' - γ i s, T j s'⟫ = 0 → ‖γ j s' - γ i s‖ < 2 → γ i s = γ j s'

/-- Condition (T2) of the paper, that the open normal discs of radius 1 at different points are disjoint, gives `ThickLink.normal`. -/
theorem normal_of_discs {ι : Type*} {γ T : ι → ℝ → E} (discs : ∀ i j s s' p, ⟪p - γ i s, T i s⟫ = 0 → ‖p - γ i s‖ < 1 →
    ⟪p - γ j s', T j s'⟫ = 0 → ‖p - γ j s'‖ < 1 → γ i s = γ j s') (i j : ι) (s s' : ℝ) (h1 : ⟪γ j s' - γ i s, T i s⟫ = 0)
    (h2 : ⟪γ j s' - γ i s, T j s'⟫ = 0) (hd : ‖γ j s' - γ i s‖ < 2) : γ i s = γ j s' := by
  set x := γ i s
  set y := γ j s'
  have e1 : x + (1/2:ℝ) • (y - x) - x = (1/2:ℝ) • (y - x) := by abel
  have e2 : x + (1/2:ℝ) • (y - x) - y = (-(1/2):ℝ) • (y - x) := by
    have : x - y = (-1:ℝ) • (y - x) := by rw [neg_one_smul, neg_sub]
    rw [show x + (1/2:ℝ) • (y - x) - y = (x - y) + (1/2:ℝ) • (y - x) by abel, this, ← add_smul]; norm_num
  refine discs i j s s' (x + (1/2:ℝ) • (y - x)) ?_ ?_ ?_ ?_
  · rw [e1, inner_smul_left, h1, mul_zero]
  · rw [e1, norm_smul]; norm_num; linarith
  · rw [e2, inner_smul_left, h2, mul_zero]
  · rw [e2, norm_smul]; norm_num; linarith

namespace ThickLink
variable {ι : Type*} (K : ThickLink E ι)

theorem T_periodic (i : ι) : Function.Periodic (K.T i) (K.ℓ i) := fun s => by
  have h1 := K.hasDeriv i s
  have h2 := (K.hasDeriv i (s + K.ℓ i)).comp_add_const s (K.ℓ i)
  have : (fun x => K.γ i (x + K.ℓ i)) = K.γ i := funext (K.periodic i)
  rw [this] at h2
  exact h2.unique h1

theorem chord_eq (i : ι) (a s : ℝ) : K.γ i (a + s) - K.γ i a = ∫ w in (0:ℝ)..s, K.T i (a + w) := by
  have h : ∀ x ∈ Set.uIcc 0 s, HasDerivAt (fun w => K.γ i (a + w)) (K.T i (a + x)) x := fun x _ =>
    (K.hasDeriv i (a + x)).comp_const_add a x
  have hc : Continuous fun w => K.T i (a + w) := (K.cont i).comp (by fun_prop)
  rw [integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _), add_zero]

/-- Lemma 3.1 -/
theorem arc_up (i : ι) (a b u : ℝ) (hab : a < b) (hπ : b - a < π) (hu : u ∈ Set.Icc a b) :
    0 < ⟪K.T i u, K.γ i b - K.γ i a⟫ := by
  have h := arc_monotone (fun w => K.T i (a + w)) ((K.cont i).comp (by fun_prop)) (b - a) (u - a)
    (by linarith) hπ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (fun w hw => by
      have := K.curv i (a + (u - a)) (a + w) (by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2])
      rwa [show a + (u - a) - (a + w) = u - a - w by ring] at this)
  simp only at h
  rw [← K.chord_eq, show a + (u - a) = u by ring, show a + (b - a) = b by ring] at h
  exact h

theorem two_le_of_pi (i : ι) (a : ℝ) : 2 ≤ ‖K.γ i (a + π) - K.γ i a‖ := by
  rw [K.chord_eq]
  refine two_le_chord (fun w => K.T i (a + w)) ((K.cont i).comp (by fun_prop)) (K.unit _ _) fun w hw => ?_
  have := K.curv i (a + π/2) (a + w) (by rw [abs_le]; constructor <;> linarith [hw.1, hw.2, pi_pos])
  rwa [show a + π/2 - (a + w) = π/2 - w by ring] at this

/-- Every component has length at least `2π`. -/
theorem two_pi_le (i : ι) : 2 * π ≤ K.ℓ i := by
  by_contra h
  push_neg at h
  have h0 := K.ℓ_pos i
  have h1 := K.arc_up i 0 (K.ℓ i / 2) 0 (by linarith) (by linarith) ⟨le_rfl, by linarith⟩
  have h2 := K.arc_up i (K.ℓ i / 2) (K.ℓ i) (K.ℓ i) (by linarith) (by linarith) ⟨by linarith, le_rfl⟩
  have e1 : K.γ i (K.ℓ i) = K.γ i 0 := by simpa using K.periodic i 0
  have e2 : K.T i (K.ℓ i) = K.T i 0 := by simpa using K.T_periodic i 0
  rw [e1, e2, ← neg_sub, inner_neg_right] at h2
  linarith

/-- If the chord is normal to the link at both ends and shorter than 2, the ends are the same point. -/
theorem eq_of_normal (i j : ι) (s s' : ℝ) (h1 : ⟪K.γ j s' - K.γ i s, K.T i s⟫ = 0)
    (h2 : ⟪K.γ j s' - K.γ i s, K.T j s'⟫ = 0) (hd : ‖K.γ j s' - K.γ i s‖ < 2) : K.γ i s = K.γ j s' :=
  K.normal i j s s' h1 h2 hd

theorem γ_cont (i : ι) : Continuous (K.γ i) :=
  continuous_iff_continuousAt.2 fun s => (K.hasDeriv i s).continuousAt

/-- Move a parameter into `[0, ℓ)`. -/
theorem exists_rep (i : ι) (s : ℝ) : ∃ n : ℤ, 0 ≤ s + n * K.ℓ i ∧ s + n * K.ℓ i < K.ℓ i := by
  have h := K.ℓ_pos i
  refine ⟨-⌊s / K.ℓ i⌋, ?_, ?_⟩
  · have := (le_div_iff₀ h).1 (Int.floor_le (s / K.ℓ i)); push_cast; linarith
  · have := (div_lt_iff₀ h).1 (Int.lt_floor_add_one (s / K.ℓ i)); push_cast; linarith

theorem γ_shift (i : ι) (s : ℝ) (n : ℤ) : K.γ i (s + n * K.ℓ i) = K.γ i s := by
  simpa using (K.periodic i).int_mul n s

/-- Different components have distance at least 2. -/
theorem two_le_of_ne (i j : ι) (hij : i ≠ j) (s s' : ℝ) : 2 ≤ ‖K.γ j s' - K.γ i s‖ := by
  by_contra hlt
  push_neg at hlt
  have hc : Continuous fun p : ℝ × ℝ => ‖K.γ j p.2 - K.γ i p.1‖^2 :=
    ((((K.γ_cont j).comp continuous_snd).sub ((K.γ_cont i).comp continuous_fst)).norm).pow 2
  obtain ⟨p, -, hp⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 (K.ℓ i) ×ˢ Set.Icc 0 (K.ℓ j))).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, (K.ℓ_pos i).le⟩, ⟨le_rfl, (K.ℓ_pos j).le⟩⟩ hc.continuousOn
  have hmin : ∀ a b, ‖K.γ j p.2 - K.γ i p.1‖^2 ≤ ‖K.γ j b - K.γ i a‖^2 := fun a b => by
    obtain ⟨n, h1, h2⟩ := K.exists_rep i a
    obtain ⟨m, h3, h4⟩ := K.exists_rep j b
    have := hp (a := (a + n * K.ℓ i, b + m * K.ℓ j)) ⟨⟨h1, h2.le⟩, ⟨h3, h4.le⟩⟩
    simpa [K.γ_shift] using this
  have hlt' : ‖K.γ j p.2 - K.γ i p.1‖ < 2 := lt_of_le_of_lt (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (hmin s s')) hlt
  have d1 := (((K.hasDeriv i p.1).const_sub (K.γ j p.2)).norm_sq)
  have d2 := (((K.hasDeriv j p.2).sub_const (K.γ i p.1)).norm_sq)
  have z1 := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun a => hmin a p.2) d1
  have z2 := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun b => hmin p.1 b) d2
  rw [inner_neg_right] at z1
  exact hij (K.simple _ _ _ _ (K.eq_of_normal i j p.1 p.2 (by linarith) (by linarith) hlt')).1

/-- On one component, points whose two arcs both have length at least `π` have distance at least 2. -/
theorem two_le_of_far (i : ι) (s d : ℝ) (h1 : π ≤ d) (h2 : d ≤ K.ℓ i - π) : 2 ≤ ‖K.γ i (s + d) - K.γ i s‖ := by
  by_contra hlt
  push_neg at hlt
  have hc : Continuous fun p : ℝ × ℝ => ‖K.γ i (p.1 + p.2) - K.γ i p.1‖^2 :=
    ((((K.γ_cont i).comp (continuous_fst.add continuous_snd)).sub ((K.γ_cont i).comp continuous_fst)).norm).pow 2
  obtain ⟨⟨a, e⟩, ⟨-, he⟩, hp⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 (K.ℓ i) ×ˢ Set.Icc π (K.ℓ i - π))).exists_isMinOn
    ⟨(0, d), ⟨le_rfl, (K.ℓ_pos i).le⟩, ⟨h1, h2⟩⟩ hc.continuousOn
  simp only at he
  have hmin : ∀ x, ∀ y ∈ Set.Icc π (K.ℓ i - π), ‖K.γ i (a + e) - K.γ i a‖^2 ≤ ‖K.γ i (x + y) - K.γ i x‖^2 := fun x y hy => by
    obtain ⟨n, h1, h2⟩ := K.exists_rep i x
    have := hp (a := (x + n * K.ℓ i, y)) ⟨⟨h1, h2.le⟩, hy⟩
    simp only [Set.mem_setOf_eq] at this
    rwa [show x + n * K.ℓ i + y = (x + y) + n * K.ℓ i by ring, K.γ_shift, K.γ_shift] at this
  have hlt' : ‖K.γ i (a + e) - K.γ i a‖ < 2 := lt_of_le_of_lt (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (hmin s d ⟨h1, h2⟩)) hlt
  have he1 : π < e := by
    refine lt_of_le_of_ne he.1 fun h => ?_
    rw [← h] at hlt'; linarith [K.two_le_of_pi i a]
  have he2 : e < K.ℓ i - π := by
    refine lt_of_le_of_ne he.2 fun h => ?_
    have := K.two_le_of_pi i (a + e)
    rw [show a + e + π = a + K.ℓ i by rw [h]; ring, K.periodic i a, norm_sub_rev] at this
    linarith
  have d1 := (((K.hasDeriv i (a + e)).comp_add_const a e).sub (K.hasDeriv i a)).norm_sq
  have d2 := (((K.hasDeriv i (a + e)).comp_const_add a e).sub_const (K.γ i a)).norm_sq
  have z1 := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun x => hmin x e he) d1
  have z2 := IsLocalMin.hasDerivAt_eq_zero (Filter.eventually_of_mem (Icc_mem_nhds he1 he2) fun y hy => hmin a y hy) d2
  simp only [Pi.sub_apply] at z1
  rw [inner_sub_right] at z1
  have := K.eq_of_normal i i a (a + e) (by linarith) (by linarith) hlt'
  obtain ⟨-, n, hn⟩ := K.simple _ _ _ _ this
  have hn' : e = n * K.ℓ i := by linarith
  have hl := K.ℓ_pos i
  have hpi := pi_pos
  have n0 : (0:ℝ) < n := by by_contra h; push_neg at h; nlinarith
  have n1 : (n:ℝ) < 1 := by by_contra h; push_neg at h; nlinarith
  have : (0:ℤ) < n := by exact_mod_cast n0
  have : n < (1:ℤ) := by exact_mod_cast n1
  omega

/-- Lemma 3.2: points at distance less than 2 are on one component, joined by an arc of length less than `π`. -/
theorem near (i j : ι) (s s' : ℝ) (h : ‖K.γ j s' - K.γ i s‖ < 2) :
    i = j ∧ ∃ n : ℤ, |s' + n * K.ℓ i - s| < π := by
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    obtain ⟨n, h0, h1⟩ := K.exists_rep i (s' - s)
    by_cases c1 : s' - s + n * K.ℓ i < π
    · exact ⟨n, by rw [abs_lt]; constructor <;> linarith [pi_pos]⟩
    by_cases c2 : K.ℓ i - π < s' - s + n * K.ℓ i
    · refine ⟨n - 1, ?_⟩
      rw [abs_lt]; push_cast; constructor <;> linarith [pi_pos]
    push_neg at c1 c2
    have := K.two_le_of_far i s _ c1 c2
    rw [show s + (s' - s + n * K.ℓ i) = s' + n * K.ℓ i by ring, K.γ_shift] at this
    linarith
  · linarith [K.two_le_of_ne i j hij s s']

/-- A unit vector normal to `T u` has inner product at most `sin |r - u|` with `T r`. -/
theorem inner_le_sin (i : ι) (u r : ℝ) (e : E) (he : ‖e‖ = 1) (hu : ⟪K.T i u, e⟫ = 0) (hr : |r - u| ≤ π/2) :
    |⟪K.T i r, e⟫| ≤ sin |r - u| := by
  have hpi := pi_pos
  have h1 := K.curv i r u (by linarith)
  have hc : 0 ≤ cos (r - u) := cos_nonneg_of_mem_Icc (abs_le.1 hr |>.imp (by intro h; linarith) id)
  set A := ⟪K.T i r, K.T i u⟫
  set B := ⟪K.T i r, e⟫
  have key : A^2 + B^2 ≤ 1 := by
    have := real_inner_self_nonneg (x := K.T i r - A • K.T i u - B • e)
    have a1 : ⟪K.T i r, K.T i r⟫ = 1 := by rw [real_inner_self_eq_norm_sq, K.unit]; norm_num
    have a2 : ⟪K.T i u, K.T i u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, K.unit]; norm_num
    have a3 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at this
    rw [real_inner_comm (K.T i r) (K.T i u), real_inner_comm (K.T i r) e, real_inner_comm (K.T i u) e, a1, a2, a3, hu] at this
    change 0 ≤ _ at this
    have eA : ⟪K.T i r, K.T i u⟫ = A := rfl
    have eB : ⟪K.T i r, e⟫ = B := rfl
    rw [eA, eB] at this
    nlinarith
  have hs : 0 ≤ sin |r - u| := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  apply abs_le_of_sq_le_sq _ hs
  have : cos |r - u| = cos (r - u) := cos_abs _
  nlinarith [sin_sq_add_cos_sq |r - u|]

/-- If `u` is within `π/2` of the parameter `a` and `T u` is normal to `e`, the points differ by less than 1 in direction `e`. -/
theorem reach_lt_one (i : ι) (u a : ℝ) (e : E) (he : ‖e‖ = 1) (hu : ⟪K.T i u, e⟫ = 0) (ha : |a - u| < π/2) :
    ⟪K.γ i u - K.γ i a, e⟫ < 1 := by
  have hd : ∀ x, HasDerivAt (fun x => ⟪K.γ i x, e⟫) ⟪K.T i x, e⟫ x := fun x => by
    simpa using (K.hasDeriv i x).inner ℝ (hasDerivAt_const x e)
  have hcT : Continuous fun x => ⟪K.T i x, e⟫ := (K.cont i).inner continuous_const
  have hI : ∀ x y : ℝ, ∫ r in x..y, ⟪K.T i r, e⟫ = ⟪K.γ i y - K.γ i x, e⟫ := fun x y => by
    rw [integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hcT.intervalIntegrable _ _), inner_sub_left]
  have hcos : 0 < cos (a - u) := cos_pos_of_mem_Ioo (abs_lt.1 ha |>.imp (by intro h; linarith) id)
  rcases le_total a u with h | h
  · rw [abs_of_nonpos (by linarith)] at ha
    have hm : ∫ r in a..u, ⟪K.T i r, e⟫ ≤ ∫ r in a..u, sin (u - r) := by
      refine integral_mono_on h (hcT.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
      have hab : |r - u| = u - r := by rw [abs_of_nonpos (by linarith [hr.2])]; ring
      have := K.inner_le_sin i u r e he hu (by rw [hab]; linarith [hr.1])
      rw [hab] at this; exact (le_abs_self _).trans this
    rw [hI, intervalIntegral.integral_comp_sub_left (fun x => sin x) u, integral_sin, sub_self, cos_zero,
      ← neg_sub a u, cos_neg] at hm
    linarith
  · rw [abs_of_nonneg (by linarith)] at ha
    have hm : ∫ r in u..a, -⟪K.T i r, e⟫ ≤ ∫ r in u..a, sin (r - u) := by
      refine integral_mono_on h (hcT.neg.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
      have hab : |r - u| = r - u := abs_of_nonneg (by linarith [hr.1])
      have := K.inner_le_sin i u r e he hu (by rw [hab]; linarith [hr.2])
      rw [hab] at this; exact (neg_le_abs _).trans this
    rw [intervalIntegral.integral_neg, hI, intervalIntegral.integral_comp_sub_right (fun x => sin x) u, integral_sin, sub_self, cos_zero,
      ← inner_neg_left, neg_sub] at hm
    linarith

/-- Lemma 3.3. The ends `a < b` of a short arc lie on one vertical line, so `e ⟂ γ b - γ a` for horizontal `e`.
In every horizontal direction `e` the arc reaches less than 1 away from the line. -/
theorem width (i : ι) (a b : ℝ) (hab : a < b) (hπ : b - a < π) (e : E) (he : ‖e‖ = 1)
    (hv : ⟪K.γ i b - K.γ i a, e⟫ = 0) (r : ℝ) (hr : r ∈ Set.Icc a b) : ⟪K.γ i r - K.γ i a, e⟫ < 1 := by
  have hc : Continuous fun x => ⟪K.γ i x - K.γ i a, e⟫ := ((K.γ_cont i).sub continuous_const).inner continuous_const
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hc.continuousOn
  refine lt_of_le_of_lt (hmax hr) ?_
  simp only
  rcases eq_or_lt_of_le hu.1 with h | h1
  · rw [← h]; simp
  rcases eq_or_lt_of_le hu.2 with h | h2
  · rw [h, hv]; norm_num
  have hd : HasDerivAt (fun x => ⟪K.γ i x - K.γ i a, e⟫) ⟪K.T i u, e⟫ u := by
    simpa using ((K.hasDeriv i u).sub_const (K.γ i a)).inner ℝ (hasDerivAt_const u e)
  have h0 := (hmax.isLocalMax (Icc_mem_nhds h1 h2)).hasDerivAt_eq_zero hd
  by_cases hh : u - a < π/2
  · exact K.reach_lt_one i u a e he h0 (by rw [abs_lt]; constructor <;> linarith)
  · push_neg at hh
    have := K.reach_lt_one i u b e he h0 (by rw [abs_lt]; constructor <;> linarith [pi_pos])
    rw [show K.γ i u - K.γ i a = (K.γ i u - K.γ i b) + (K.γ i b - K.γ i a) by abel, inner_add_left, hv]
    linarith
end ThickLink
end Ropelength
