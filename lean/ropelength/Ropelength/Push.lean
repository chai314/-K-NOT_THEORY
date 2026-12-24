/- Push-offs of a closed curve along a field.

`Good g x l`: near the rest of the curve that contains `x`, the curve moves forward in the direction `l`. If at every point some good
direction is orthogonal to the field, then small push-offs along the field do not meet the curve. -/
import Ropelength.LinkingInv
import Mathlib.Analysis.Convex.PartitionOfUnity
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

/-- the curve between the parameters `x` and `u` stays near `g x` -/
def Near (g : ℝ → E3) (ρ x u : ℝ) : Prop := ∀ r ∈ uIcc x u, ‖g r - g x‖ < ρ

def Good (g : ℝ → E3) (x : ℝ) (l : E3) : Prop :=
  ∃ c > 0, ∃ ρ > 0, ∀ u w, u ≤ w → Near g ρ x u → Near g ρ x w → c * ‖g w - g u‖ ≤ ⟪l, g w - g u⟫

theorem Good.abs {g : ℝ → E3} {x : ℝ} {l : E3} (h : Good g x l) :
    ∃ c > 0, ∃ ρ > 0, ∀ u w, Near g ρ x u → Near g ρ x w → c * ‖g w - g u‖ ≤ |⟪l, g w - g u⟫| := by
  obtain ⟨c, c0, ρ, ρ0, k⟩ := h
  refine ⟨c, c0, ρ, ρ0, fun u w a b => ?_⟩
  rcases le_total u w with l' | l'
  · exact (k u w l' a b).trans (le_abs_self _)
  · have := k w u l' b a
    rw [norm_sub_rev, ← neg_sub (g u) (g w), inner_neg_right, abs_neg]
    exact this.trans (le_abs_self _)

theorem Good.convex (g : ℝ → E3) (x : ℝ) : Convex ℝ {l | Good g x l} := by
  rintro l ⟨c, c0, ρ, ρ0, h⟩ l' ⟨c', c0', ρ', ρ0', h'⟩ a b a0 b0 ab
  refine ⟨min c c', lt_min c0 c0', min ρ ρ', lt_min ρ0 ρ0', fun u w le n1 n2 => ?_⟩
  have k := h u w le (fun r hr => (n1 r hr).trans_le (min_le_left _ _)) fun r hr => (n2 r hr).trans_le (min_le_left _ _)
  have k' := h' u w le (fun r hr => (n1 r hr).trans_le (min_le_right _ _)) fun r hr => (n2 r hr).trans_le (min_le_right _ _)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have n0 := norm_nonneg (g w - g u)
  have m1 := mul_le_mul_of_nonneg_right (min_le_left c c') n0
  have m2 := mul_le_mul_of_nonneg_right (min_le_right c c') n0
  calc min c c' * ‖g w - g u‖ = a * (min c c' * ‖g w - g u‖) + b * (min c c' * ‖g w - g u‖) := by rw [← add_mul, ab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (m1.trans k) a0) (mul_le_mul_of_nonneg_left (m2.trans k') b0)

theorem near_shift {g : ℝ → E3} {ρ x y u : ℝ} (h : Near g (ρ/2) x y) (k : Near g (ρ/2) y u) : Near g ρ x u := fun r hr => by
  have hy := h y right_mem_uIcc
  rcases uIcc_subset_uIcc_union_uIcc (b := y) hr with q | q
  · have := h r q; have := norm_nonneg (g r - g x); linarith
  · have := k r q
    linarith [norm_sub_le_norm_sub_add_norm_sub (g r) (g y) (g x)]

theorem ev_near {g : ℝ → E3} (cg : Continuous g) (x : ℝ) {ρ : ℝ} (ρ0 : 0 < ρ) : ∀ᶠ y in 𝓝 x, Near g ρ x y := by
  obtain ⟨δ, δ0, h⟩ := Metric.continuousAt_iff.1 (cg.continuousAt (x := x)) ρ ρ0
  filter_upwards [Metric.ball_mem_nhds x δ0] with y hy r hr
  rw [← dist_eq_norm]
  refine h (lt_of_le_of_lt ?_ hy)
  rw [Real.dist_eq, Real.dist_eq]; exact abs_sub_left_of_mem_uIcc hr

/-- a good direction, corrected to be orthogonal to the field, stays good nearby -/
theorem good_local {g ν : ℝ → E3} (cg : Continuous g) (cν : Continuous ν) {x0 : ℝ} (n0 : ν x0 ≠ 0) {l : E3} (h : Good g x0 l) (o : ⟪l, ν x0⟫ = 0) :
    ∀ᶠ x in 𝓝 x0, ν x ≠ 0 ∧ Good g x (l - (⟪l, ν x⟫ / ⟪ν x, ν x⟫) • ν x) := by
  obtain ⟨c, c0, ρ, ρ0, k⟩ := h
  have nn : ⟪ν x0, ν x0⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have co : ContinuousAt (fun x => ‖(⟪l, ν x⟫ / ⟪ν x, ν x⟫) • ν x‖) x0 :=
    (((continuous_const.inner cν).continuousAt.div (cν.inner cν).continuousAt nn).smul cν.continuousAt).norm
  have small := co.eventually_lt (continuousAt_const (y := c/2)) (by beta_reduce; rw [o]; simpa using c0)
  filter_upwards [cν.continuousAt.eventually_ne n0, small, ev_near cg x0 (half_pos ρ0)] with x h1 h2 h3
  refine ⟨h1, c/2, by linarith, ρ/2, by linarith, fun u w le a b => ?_⟩
  have := k u w le (near_shift h3 a) (near_shift h3 b)
  rw [inner_sub_left]
  have q := (real_inner_le_norm ((⟪l, ν x⟫ / ⟪ν x, ν x⟫) • ν x) (g w - g u))
  have := mul_le_mul_of_nonneg_right h2.le (norm_nonneg (g w - g u))
  linarith

theorem per_near {P : ℝ} {g : ℝ → E3} (per : Function.Periodic g P) {ρ x u : ℝ} (h : Near g ρ (x + P) (u + P)) : Near g ρ x u := fun r hr => by
  have := h (r + P) (by rw [mem_uIcc] at hr ⊢; rcases hr with ⟨a, b⟩ | ⟨a, b⟩ <;> [left; right] <;> constructor <;> linarith)
  rwa [per, per] at this

theorem Good.per {P : ℝ} {g : ℝ → E3} (per : Function.Periodic g P) {x : ℝ} {l : E3} (h : Good g x l) : Good g (x + P) l := by
  obtain ⟨c, c0, ρ, ρ0, k⟩ := h
  refine ⟨c, c0, ρ, ρ0, fun u w le a b => ?_⟩
  have := k (u - P) (w - P) (by linarith) (per_near per (by rwa [sub_add_cancel])) (per_near per (by rwa [sub_add_cancel]))
  rwa [per.sub_eq, per.sub_eq] at this

/-- a continuous function on a period with equal end values extends periodically -/
theorem perExt {X : Type*} [TopologicalSpace X] {P : ℝ} (P0 : 0 < P) {f : ℝ → X} (cf : ContinuousOn f (Icc 0 P)) (e : f 0 = f P) :
    ∃ F : ℝ → X, Continuous F ∧ Function.Periodic F P ∧ ∀ x ∈ Icc 0 P, F x = f x := by
  haveI : Fact (0 < P) := ⟨P0⟩
  have c : Continuous (AddCircle.liftIco P 0 f) := AddCircle.liftIco_continuous (by rw [zero_add]; exact e) (by rw [zero_add]; exact cf)
  refine ⟨fun x => AddCircle.liftIco P 0 f x, c.comp (AddCircle.continuous_mk' P), fun x => by beta_reduce; rw [AddCircle.coe_add_period], fun x hx => ?_⟩
  beta_reduce
  rcases hx.2.eq_or_lt with h | h
  · rw [h, AddCircle.coe_period, ← e]
    exact AddCircle.liftIco_coe_apply (p := P) (a := 0) (x := 0) ⟨le_rfl, by linarith⟩
  · exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩

/-- **a continuous periodic good direction, orthogonal to the field** -/
theorem exists_direction {P : ℝ} (P0 : 0 < P) {g ν : ℝ → E3} (cg : Continuous g) (per : Function.Periodic g P) (cν : Continuous ν) (pν : Function.Periodic ν P)
    (n0 : ∀ x, ν x ≠ 0) (h : ∀ x, ∃ l, Good g x l ∧ ⟪l, ν x⟫ = 0) :
    ∃ l : ℝ → E3, Continuous l ∧ Function.Periodic l P ∧ ∀ x, Good g x (l x) ∧ ⟪l x, ν x⟫ = 0 := by
  have cv : ∀ x, Convex ℝ {l | Good g x l ∧ ⟪l, ν x⟫ = 0} := fun x => by
    refine (Good.convex g x).inter fun a ha b hb s t _ _ _ => ?_
    change ⟪a, ν x⟫ = 0 at ha
    change ⟪b, ν x⟫ = 0 at hb
    change ⟪s • a + t • b, ν x⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha, hb]; ring
  obtain ⟨l, hl⟩ := exists_continuous_forall_mem_convex_of_local (t := fun x => {l | Good g x l ∧ ⟪l, ν x⟫ = 0}) cv fun x0 => by
    obtain ⟨l, h1, h2⟩ := h x0
    refine ⟨_, good_local cg cν (n0 x0) h1 h2, fun x => l - (⟪l, ν x⟫ / ⟪ν x, ν x⟫) • ν x, ?_, fun y hy => ⟨hy.2, ?_⟩⟩
    · exact (continuous_const.sub (((continuous_const.inner cν).div (cν.inner cν) fun x => by rw [ne_eq, inner_self_eq_zero]; exact n0 x).smul cν)).continuousOn
    · rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀, sub_self]
      rw [ne_eq, inner_self_eq_zero]; exact n0 y
  have c := l.continuous
  obtain ⟨L, cL, pL, eL⟩ := perExt P0 (f := fun x => (1 - x/P) • l x + (x/P) • l (x - P)) (by fun_prop) (by
    beta_reduce; rw [div_self P0.ne', sub_self P]; simp)
  refine ⟨L, cL, pL, fun x => ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
  rw [zsmul_eq_mul, zero_add] at hm
  set y := x + m * P with hy
  have on : Good g y (L y) ∧ ⟪L y, ν y⟫ = 0 := by
    rw [eL y (Ico_subset_Icc_self hm)]
    have a := hl y
    have b := hl (y - P)
    have b' : Good g y (l (y - P)) ∧ ⟪l (y-P), ν y⟫ = 0 := ⟨by simpa using b.1.per per, by rw [← pν.sub_eq]; exact b.2⟩
    exact cv y a b' (by rw [sub_nonneg, div_le_one P0]; exact hm.2.le) (div_nonneg hm.1 P0.le) (by ring)
  have e1 : L y = L x := pL.int_mul m x
  have e2 : ν y = ν x := pν.int_mul m x
  rw [e1, e2] at on
  refine ⟨?_, on.2⟩
  have := on.1.per (P := -(m * P)) (g := g) (per.int_mul m).neg
  rwa [hy, add_neg_cancel_right] at this

/-- **Small push-offs along a transverse field do not meet the curve.** -/
theorem push_free {P : ℝ} (P0 : 0 < P) {g : ℝ → E3} (cg : Continuous g) (per : Function.Periodic g P)
    (simple : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x)
    {E : ℝ → ℝ → E3} (cE : Continuous fun q : ℝ × ℝ => E q.1 q.2) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (tr : ∀ q ∈ K, E q.1 q.2 ≠ 0 ∧ ∃ l, Good g q.2 l ∧ ⟪l, E q.1 q.2⟫ = 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q ∈ K, ∀ x, g x ≠ g q.2 + ε • E q.1 q.2 := by
  have KK : IsCompact (K ×ˢ Icc (0:ℝ) P) := hK.prod isCompact_Icc
  have main : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ q ∈ K ×ˢ Icc (0:ℝ) P, 0 < ε → g q.2 ≠ g q.1.2 + ε • E q.1.1 q.1.2 := by
    refine KK.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨⟨t0, y0⟩, x0⟩ := q
    obtain ⟨nE, l, gl, ol⟩ := tr _ hq.1
    have cx : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => g z.2.2 := cg.comp (by fun_prop)
    have cy : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => g z.2.1.2 := cg.comp (by fun_prop)
    have ce : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => E z.2.1.1 z.2.1.2 := cE.comp (by fun_prop : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => z.2.1)
    by_cases eq : g x0 = g y0
    · obtain ⟨c, c0, ρ, ρ0, k⟩ := gl.abs
      obtain ⟨m, hm⟩ := simple y0 x0 eq.symm
      have s1 : ∀ᶠ z : ℝ × ((ℝ × ℝ) × ℝ) in 𝓝 ((0:ℝ), ((t0, y0), x0)), |⟪l, E z.2.1.1 z.2.1.2⟫| < c * ‖E z.2.1.1 z.2.1.2‖ :=
        ((continuous_const.inner ce).abs.continuousAt).eventually_lt (continuous_const.mul ce.norm).continuousAt (by
          simp only at ol ⊢; rw [ol, abs_zero]; exact mul_pos c0 (norm_pos_iff.2 nE))
      have s2 : ∀ᶠ z : ℝ × ((ℝ × ℝ) × ℝ) in 𝓝 ((0:ℝ), ((t0, y0), x0)), Near g ρ y0 z.2.1.2 :=
        ((by fun_prop : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => z.2.1.2).tendsto _).eventually (ev_near cg y0 ρ0)
      have s3 : ∀ᶠ z : ℝ × ((ℝ × ℝ) × ℝ) in 𝓝 ((0:ℝ), ((t0, y0), x0)), Near g (ρ/2) (x0 + m * P) (z.2.2 + m * P) :=
        ((by fun_prop : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ) => z.2.2 + m * P).tendsto _).eventually (ev_near cg (x0 + m * P) (half_pos ρ0))
      filter_upwards [s1, s2, s3] with z z1 z2 z3 pos e
      have a : Near g ρ y0 (z.2.2 + m * P) := near_shift (fun r hr => by rw [hm r hr, sub_self, norm_zero]; linarith) z3
      have b := k _ _ z2 a
      have pm : g (z.2.2 + m * P) = g z.2.2 := per.int_mul m _
      rw [pm, e, add_sub_cancel_left, norm_smul, real_inner_smul_right, abs_mul, Real.norm_eq_abs] at b
      have p : 0 < |z.1| := abs_pos.2 pos.ne'
      nlinarith
    · have := (cx.continuousAt.ne_iff_eventually_ne (x := ((0:ℝ), ((t0, y0), x0))) (cy.add (continuous_fst.smul ce)).continuousAt).1 (by simpa using eq)
      exact this.mono fun z hz _ => hz
  filter_upwards [main.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h pos q hq x e
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
  rw [zsmul_eq_mul, zero_add] at hm
  exact h (q, x + m * P) ⟨hq, Ico_subset_Icc_self hm⟩ pos ((per.int_mul m x).trans e)

/-- For a periodic family of transverse fields the push-offs at the two ends have the same linking number with the curve. -/
theorem push_gauss {P : ℝ} (P0 : 0 < P) {g : ℝ → E3} (cg : Continuous g) (per : Function.Periodic g P) (rg : ∃ a', Curve P g a')
    (simple : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x)
    {E : ℝ → ℝ → E3} (cE : Continuous fun q : ℝ × ℝ => E q.1 q.2) (pE : ∀ t, Function.Periodic (E t) P)
    (tr : ∀ t ∈ I01, ∀ x, E t x ≠ 0 ∧ ∃ l, Good g x l ∧ ⟪l, E t x⟫ = 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (∃ b', Curve P (fun x => g x + ε • E 0 x) b') → (∃ b', Curve P (fun x => g x + ε • E 1 x) b') →
      gauss P P g (fun x => g x + ε • E 0 x) = gauss P P g (fun x => g x + ε • E 1 x) := by
  filter_upwards [push_free P0 cg per simple cE (isCompact_Icc.prod isCompact_Icc : IsCompact (I01 ×ˢ Icc 0 P)) fun q hq => tr q.1 hq.1 q.2] with ε h r0 r1
  refine linking_curves (A := fun _ => g) (B := fun t x => g x + ε • E t x) P0 P0 (cg.comp continuous_snd) ((cg.comp continuous_snd).add (cE.const_smul ε))
    (fun _ => per) (fun t x => by beta_reduce; rw [per, pE]) (fun t ht x y => ?_) rg rg r0 r1
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 y 0
  rw [zsmul_eq_mul, zero_add] at hm
  have := h (t, y + m * P) ⟨ht, Ico_subset_Icc_self hm⟩ x
  simpa only [per.int_mul m y, (pE t).int_mul m y] using this

/-- good directions from a bound near a rest -/
theorem good_of_block {g : ℝ → E3} {x x0 x1 δ c p1 p2 : ℝ} {l : E3} (c0 : 0 < c)
    (a1 : x0 - δ < p1) (b1 : p1 < x) (n1 : g p1 ≠ g x) (a2 : p2 < x1 + δ) (b2 : x < p2) (n2 : g p2 ≠ g x)
    (H : ∀ u w, x0 - δ < u → u ≤ w → w < x1 + δ → c * ‖g w - g u‖ ≤ ⟪l, g w - g u⟫) : Good g x l := by
  have m1 := norm_pos_iff.2 (sub_ne_zero.2 n1)
  have m2 := norm_pos_iff.2 (sub_ne_zero.2 n2)
  refine ⟨c, c0, min ‖g p1 - g x‖ ‖g p2 - g x‖, lt_min m1 m2, fun u w le a b => H u w ?_ le ?_⟩
  · by_contra k; push_neg at k
    exact absurd (a p1 (by rw [mem_uIcc]; right; constructor <;> linarith)) (not_lt.2 (min_le_left _ _))
  · by_contra k; push_neg at k
    exact absurd (b p2 (by rw [mem_uIcc]; left; constructor <;> linarith)) (not_lt.2 (min_le_right _ _))

/-- at a regular point every direction that makes an acute angle with the tangent is good -/
theorem good_of_deriv {g T : ℝ → E3} {A B x : ℝ} (hx : x ∈ Ioo A B) (d : ∀ y ∈ Ioo A B, HasDerivAt g (T y) y) (cT : ContinuousAt T x) {l : E3}
    (p : 0 < ⟪l, T x⟫) : Good g x l := by
  set c := ⟪l, T x⟫ / (2 * (‖T x‖ + 1)) with hc
  have q : 0 < 2 * (‖T x‖ + 1) := by positivity
  have c0 : 0 < c := div_pos p q
  have e : c * (2 * (‖T x‖ + 1)) = ⟪l, T x⟫ := div_mul_cancel₀ _ q.ne'
  have ev : ∀ᶠ y in 𝓝 x, c * ‖T y‖ < ⟪l, T y⟫ :=
    (continuousAt_const.mul cT.norm).eventually_lt (continuousAt_const.inner cT) (by nlinarith [norm_nonneg (T x)])
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 (ev.and (Ioo_mem_nhds hx.1 hx.2))
  have hh : ∀ y ∈ Ioo (x - δ) (x + δ), c * ‖T y‖ < ⟪l, T y⟫ ∧ y ∈ Ioo A B := fun y hy => h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have mono : ∀ e : E3, ‖e‖ ≤ 1 → ∀ u w, x - δ < u → u ≤ w → w < x + δ → c * ⟪e, g w - g u⟫ ≤ ⟪l, g w - g u⟫ := fun e he u w a b b' => by
    have : MonotoneOn (fun y => ⟪l, g y⟫ - c * ⟪e, g y⟫) (Icc u w) := by
      have D : ∀ y ∈ Icc u w, HasDerivAt (fun y => ⟪l, g y⟫ - c * ⟪e, g y⟫) (⟪l, T y⟫ - c * ⟪e, T y⟫) y := fun y hy => by
        have k := d y (hh y ⟨a.trans_le hy.1, hy.2.trans_lt b'⟩).2
        have s1 := (hasDerivAt_const y l).inner ℝ k
        have s2 := ((hasDerivAt_const y e).inner ℝ k).const_mul c
        simpa using s1.sub s2
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u w) (fun y hy => (D y hy).continuousAt.continuousWithinAt)
        (fun y hy => (D y (interior_subset hy)).hasDerivWithinAt) fun y hy => ?_
      have hy := interior_subset hy
      have k := (hh y ⟨a.trans_le hy.1, hy.2.trans_lt b'⟩).1
      have i := (real_inner_le_norm e (T y)).trans (mul_le_of_le_one_left (norm_nonneg _) he)
      nlinarith
    have := this ⟨le_rfl, b⟩ ⟨b, le_rfl⟩ b
    simp only [inner_sub_right] at this ⊢; linarith
  have H : ∀ u w, x - δ < u → u ≤ w → w < x + δ → c * ‖g w - g u‖ ≤ ⟪l, g w - g u⟫ := fun u w a b b' => by
    by_cases z : g w - g u = 0
    · rw [z]; simp
    have n0 := norm_pos_iff.2 z
    have := mono (‖g w - g u‖⁻¹ • (g w - g u)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) u w a b b'
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ n0.ne'] at this
  have T0 : T x ≠ 0 := fun z => by rw [z, inner_zero_right] at p; exact lt_irrefl _ p
  have ne := (d x hx).eventually_ne (c := g x) T0
  obtain ⟨δ', δ0', h'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ne)
  set r := min δ δ' / 2 with hr
  have r0 : 0 < r := half_pos (lt_min δ0 δ0')
  have r1 : r < δ := by linarith [min_le_left δ δ']
  have r2 : r < δ' := by linarith [min_le_right δ δ']
  refine good_of_block (x0 := x) (x1 := x) (δ := δ) (p1 := x - r) (p2 := x + r) c0 (by linarith) (by linarith) ?_ (by linarith) (by linarith) ?_ H
  · exact h' (by rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos r0]; exact r2) (by simp [r0.ne'])
  · exact h' (by rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos r0]; exact r2) (by simp [r0.ne'])

/-- a good direction makes an acute angle with the tangent -/
theorem Good.pos {g : ℝ → E3} {x : ℝ} {l T : E3} (h : Good g x l) (cg : Continuous g) (d : HasDerivAt g T x) (T0 : T ≠ 0) : 0 < ⟪l, T⟫ := by
  obtain ⟨c, c0, ρ, ρ0, k⟩ := h
  have s := hasDerivWithinAt_iff_tendsto_slope.1 (d.hasDerivWithinAt (s := Ioi x))
  rw [diff_singleton_eq_self (by simp)] at s
  have : c * ‖T‖ ≤ ⟪l, T⟫ := by
    refine le_of_tendsto_of_tendsto (s.norm.const_mul c) (tendsto_const_nhds.inner s) ?_
    filter_upwards [(ev_near cg x ρ0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw pw
    have pw' : 0 < w - x := sub_pos.2 pw
    have := k x w (le_of_lt pw) (fun r hr => by rw [uIcc_self, mem_singleton_iff] at hr; rw [hr, sub_self, norm_zero]; exact ρ0) hw
    simp only [slope, vsub_eq_sub, norm_smul, real_inner_smul_right, norm_inv, Real.norm_eq_abs, abs_of_pos pw']
    have := mul_le_mul_of_nonneg_left this (inv_nonneg.2 pw'.le)
    linarith
  exact (mul_pos c0 (norm_pos_iff.2 T0)).trans_le this

/-- a vector that is not parallel to the tangent is orthogonal to a good direction -/
theorem good_of_det {g T : ℝ → E3} {A B x : ℝ} (hx : x ∈ Ioo A B) (d : ∀ y ∈ Ioo A B, HasDerivAt g (T y) y) (cT : ContinuousAt T x) {E z : E3}
    (h : det3 (T x) E z ≠ 0) : E ≠ 0 ∧ ∃ l, Good g x l ∧ ⟪l, E⟫ = 0 := by
  have E0 : E ≠ 0 := fun e => h (by rw [e]; simp [det3_coord])
  have EE : ⟪E, E⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  set a := ⟪T x, E⟫ / ⟪E, E⟫ with ha
  have o : ⟪T x - a • E, E⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, ha, div_mul_cancel₀ _ EE, sub_self]
  refine ⟨E0, T x - a • E, good_of_deriv hx d cT ?_, o⟩
  have n : T x - a • E ≠ 0 := fun e => h (by
    rw [sub_eq_zero.1 e]; simp only [det3_coord, PiLp.smul_apply, smul_eq_mul]; ring)
  have : ⟪T x - a • E, T x⟫ = ⟪T x - a • E, T x - a • E⟫ := by rw [inner_sub_right _ (T x), real_inner_smul_right, o]; ring
  rw [this, real_inner_self_eq_norm_sq]; positivity

/-- a combination turned by the angle with cosine `c` and sine `s` is not parallel to the tangent -/
theorem det_turn {T ν μ : E3} {c s r : ℝ} (cs : c^2 + s^2 = 1) (h : 0 < det3 T ν μ) : ∃ z, det3 T (c • ν + s • μ + r • T) z ≠ 0 := by
  by_cases s0 : s = 0
  · refine ⟨μ, ?_⟩
    have : det3 T (c • ν + s • μ + r • T) μ = c * det3 T ν μ := by simp only [det3_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; refine mul_ne_zero (fun e => ?_) h.ne'
    rw [e, s0] at cs; norm_num at cs
  · refine ⟨ν, ?_⟩
    have : det3 T (c • ν + s • μ + r • T) ν = -(s * det3 T ν μ) := by simp only [det3_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero s0 h.ne')

theorem det_cross {T ν l : E3} (o : ⟪l, ν⟫ = 0) : det3 T ν (cross l ν) = ⟪l, T⟫ * ‖ν‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [det3_coord, cross_coord, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at o ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-(T 0 * ν 0 + T 1 * ν 1 + T 2 * ν 2)) * o

/-- three homotopies one after the other -/
theorem concat3 {P : ℝ} {A B C : ℝ → ℝ → E3} (cA : Continuous fun q : ℝ × ℝ => A q.1 q.2) (cB : Continuous fun q : ℝ × ℝ => B q.1 q.2)
    (cC : Continuous fun q : ℝ × ℝ => C q.1 q.2) (pA : ∀ t, Function.Periodic (A t) P) (pB : ∀ t, Function.Periodic (B t) P) (pC : ∀ t, Function.Periodic (C t) P)
    (e1 : ∀ x, A 1 x = B 0 x) (e2 : ∀ x, B 1 x = C 0 x) {G : ℝ → E3 → Prop} (hA : ∀ t ∈ I01, ∀ x, G x (A t x)) (hB : ∀ t ∈ I01, ∀ x, G x (B t x))
    (hC : ∀ t ∈ I01, ∀ x, G x (C t x)) : ∃ E : ℝ → ℝ → E3, (Continuous fun q : ℝ × ℝ => E q.1 q.2) ∧ (∀ t, Function.Periodic (E t) P) ∧
      (∀ t ∈ I01, ∀ x, G x (E t x)) ∧ (∀ x, E 0 x = A 0 x) ∧ ∀ x, E 1 x = C 1 x := by
  let k : ℝ → ℝ := fun t => max 0 (min 1 t)
  have ck : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have k0 : ∀ t ≤ 0, k t = 0 := fun t h => max_eq_left ((min_le_right _ _).trans h)
  have k1 : ∀ t, 1 ≤ t → k t = 1 := fun t h => by simp only [k]; rw [min_eq_left h]; exact max_eq_right zero_le_one
  have kI : ∀ t, k t ∈ I01 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cc : ∀ {A : ℝ → ℝ → E3}, (Continuous fun q : ℝ × ℝ => A q.1 q.2) → ∀ f : ℝ → ℝ, Continuous f → Continuous fun q : ℝ × ℝ => A (f q.1) q.2 := fun {A} cA f cf =>
    Continuous.comp (g := fun q : ℝ × ℝ => A q.1 q.2) (f := fun q : ℝ × ℝ => (f q.1, q.2)) cA ((cf.comp continuous_fst).prodMk continuous_snd)
  have d1 : Continuous fun t : ℝ => k (3*t) := ck.comp (by fun_prop)
  have d2 : Continuous fun t : ℝ => k (3*t-1) := ck.comp (by fun_prop)
  have d3 : Continuous fun t : ℝ => k (3*t-2) := ck.comp (by fun_prop)
  refine ⟨fun t x => A (k (3*t)) x + (B (k (3*t-1)) x - B 0 x) + (C (k (3*t-2)) x - C 0 x), ?_, fun t x => ?_, fun t ht x => ?_, fun x => ?_, fun x => ?_⟩
  · exact ((cc cA _ d1).add ((cc cB _ d2).sub (cc cB (fun _ => 0) continuous_const))).add ((cc cC _ d3).sub (cc cC (fun _ => 0) continuous_const))
  · beta_reduce; rw [pA, pB, pB, pC, pC]
  · beta_reduce
    by_cases a : 3 * t ≤ 1
    · rw [k0 (3*t-1) (by linarith), k0 (3*t-2) (by linarith), sub_self, sub_self, add_zero, add_zero]; exact hA _ (kI _) x
    push_neg at a
    by_cases b : 3 * t ≤ 2
    · rw [k1 (3*t) a.le, k0 (3*t-2) (by linarith), sub_self, add_zero, e1, add_sub_cancel]; exact hB _ (kI _) x
    push_neg at b
    rw [k1 (3*t) a.le, k1 (3*t-1) (by linarith), e1, add_sub_cancel, e2, add_sub_cancel]; exact hC _ (kI _) x
  · beta_reduce; rw [k0 (3*0) (by norm_num), k0 (3*0-1) (by norm_num), k0 (3*0-2) (by norm_num)]; abel
  · beta_reduce; rw [k1 (3*1) (by norm_num), k1 (3*1-1) (by norm_num), k1 (3*1-2) (by norm_num), e1, add_sub_cancel, e2, add_sub_cancel]
end Ropelength
