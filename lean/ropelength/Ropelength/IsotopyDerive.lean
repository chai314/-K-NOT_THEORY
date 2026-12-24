/- The isotopy extension theorem, as quoted in IsotopyThm.lean, implies that the link type does not change along a regular family. -/
import Ropelength.FlatChart
import Ropelength.ParamLemma
import Ropelength.InverseCont
import Ropelength.Collapse
import Ropelength.LinkEquiv
import Mathlib.Topology.Instances.AddCircle.Defs
open Real Set Filter
open scoped RealInnerProductSpace Topology unitInterval

namespace Ropelength

/-! ### Facts on closed curves -/

theorem per_const {P : ℝ} (P0 : 0 < P) {g : ℝ → E3} (per : Function.Periodic g P) {a : ℝ} (h : ∀ x ∈ Icc a (a + P), g x = g a) : ∀ x, g x = g a := fun x => by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x a
  rw [zsmul_eq_mul] at hm
  rw [← per.int_mul m x]; exact h _ (Ico_subset_Icc_self hm)

theorem shift_int {f : ℝ → ℝ} {P ℓ : ℝ} (h : ∀ x, f (x + P) = f x + ℓ) (m : ℤ) (x : ℝ) : f (x + m * P) = f x + m * ℓ := by
  have per : Function.Periodic (fun x => f x - x / P * ℓ) P := fun x => by
    by_cases p : P = 0
    · have := h x; rw [p, add_zero] at this ⊢
    · beta_reduce; rw [h]; field_simp; ring
  have k := per.int_mul m x
  beta_reduce at k
  by_cases p : P = 0
  · have := h x; rw [p, add_zero] at this
    have : ℓ = 0 := by linarith
    rw [p, this]; simp
  · rw [show (x + m * P) / P = x / P + m by field_simp] at k; linarith

theorem shift_surj {f : ℝ → ℝ} {P ℓ : ℝ} (P0 : 0 < P) (l0 : 0 < ℓ) (cf : Continuous f) (h : ∀ x, f (x + P) = f x + ℓ) (w : ℝ) :
    ∃ x ∈ Icc 0 P, ∃ m : ℤ, w = f x + m * ℓ := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico l0 w (f 0)
  rw [zsmul_eq_mul] at hm
  have e := h 0; rw [zero_add] at e
  obtain ⟨x, hx, k⟩ := intermediate_value_Icc P0.le cf.continuousOn (show w + m * ℓ ∈ Icc (f 0) (f P) from ⟨hm.1, by rw [e]; exact hm.2.le⟩)
  exact ⟨x, hx, -m, by rw [k]; push_cast; ring⟩

theorem shift_surjective {f : ℝ → ℝ} {P ℓ : ℝ} (P0 : 0 < P) (l0 : 0 < ℓ) (cf : Continuous f) (h : ∀ x, f (x + P) = f x + ℓ) : Function.Surjective f := fun w => by
  obtain ⟨x, -, m, e⟩ := shift_surj P0 l0 cf h w
  exact ⟨x + m * P, by rw [shift_int h, e]⟩

theorem addCircle_eq (x y : ℝ) : (x : AddCircle (1:ℝ)) = y ↔ ∃ m : ℤ, x = y + m := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, h⟩; exact ⟨m, by rw [zsmul_eq_mul, mul_one] at h; linarith⟩
  · rintro ⟨m, h⟩; exact ⟨m, by rw [zsmul_eq_mul, mul_one]; linarith⟩

theorem Link.not_const (L : Link) (i) {a b : ℝ} (ab : a < b) : ∃ w ∈ Icc a b, L.γ i w ≠ L.γ i a := by
  by_contra c; push_neg at c
  have l0 := L.ℓ_pos i
  have m0 : 0 < min (b - a) (L.ℓ i / 2) := lt_min (sub_pos.2 ab) (half_pos l0)
  obtain ⟨-, m, hm⟩ := L.simple i i a (a + min (b - a) (L.ℓ i / 2)) (c _ ⟨by linarith, by linarith [min_le_left (b - a) (L.ℓ i / 2)]⟩).symm
  have h1 : (m:ℝ) * L.ℓ i = min (b - a) (L.ℓ i / 2) := by linarith
  have h2 := min_le_right (b - a) (L.ℓ i / 2)
  have h3 : (0:ℝ) < m := by by_contra k; push_neg at k; nlinarith
  have h4 : (m:ℝ) < 1 := by by_contra k; push_neg at k; nlinarith
  have h5 : 0 < m := by exact_mod_cast h3
  have h6 : m < 1 := by exact_mod_cast h4
  omega

namespace RegularFamily
variable {n : ℕ} {P : Fin n → ℝ} {G : ℝ → Fin n → ℝ → E3} (R : RegularFamily P G)
include R

theorem cont_x (t i) : Continuous (G t i) := (R.cont i).comp (Continuous.prodMk_right t)

/-- no component shrinks to a point -/
theorem nonconst (nc : ∀ i, ∃ x, G 0 i x ≠ G 0 i 0) : ∀ t ∈ I01, ∀ i, ∃ x, G t i x ≠ G t i 0 := by
  intro t ht i
  by_contra c; push_neg at c
  let Z : ℝ → Prop := fun t => ∀ x, G t i x = G t i 0
  have near : ∀ t0 ∈ I01, Z t0 → ∀ᶠ t in 𝓝[I01] t0, Z t := fun t0 h0 z => by
    have one : ∀ d : ℝ, (d = 1 ∨ d = -1) → ∃ δ > 0, ∀ t ∈ I01, 0 ≤ d * (t - t0) → |t - t0| < δ → Z t := fun d hd => by
      obtain ⟨l, c, c0, δ, δ0, H⟩ := R.loc t0 h0 d hd i 0 (P i) (R.pos i).le fun w _ => z w
      refine ⟨δ, δ0, fun t h1 h2 h3 => per_const (R.pos i) (R.per t i) fun x hx => ?_⟩
      rw [zero_add] at hx
      have a := H t h1 h2 h3 0 x (by linarith) hx.1 (by linarith [hx.2])
      have b := H t h1 h2 h3 x (P i) (by linarith [hx.1]) hx.2 (by linarith)
      have e : G t i (P i) = G t i 0 := by have := R.per t i 0; rwa [zero_add] at this
      rw [e, ← neg_sub (G t i x), inner_neg_right, norm_neg] at b
      have : ‖G t i x - G t i 0‖ = 0 := le_antisymm (by by_contra k; push_neg at k; nlinarith) (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    obtain ⟨δ1, p1, H1⟩ := one 1 (Or.inl rfl)
    obtain ⟨δ2, p2, H2⟩ := one (-1) (Or.inr rfl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t0 (lt_min p1 p2))] with t h1 h2
    rw [Metric.mem_ball, Real.dist_eq] at h2
    rcases le_total t0 t with h | h
    · exact H1 t h1 (by linarith) (h2.trans_le (min_le_left _ _))
    · exact H2 t h1 (by linarith) (h2.trans_le (min_le_right _ _))
  have cl : ∀ t0 ∈ I01, ¬ Z t0 → ∀ᶠ t in 𝓝[I01] t0, ¬ Z t := fun t0 _ z => by
    simp only [Z] at z; push_neg at z
    obtain ⟨x, hx⟩ := z
    have c1 : ∀ x, Continuous fun t => G t i x := fun x => (R.cont i).comp (Continuous.prodMk_left x)
    have : ∀ᶠ t in 𝓝 t0, G t i x ≠ G t i 0 := (isOpen_ne_fun (c1 x) (c1 0)).mem_nhds hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with t h k using h (k x)
  have : Z 0 ↔ Z t := by
    refine (isPreconnected_Icc (a := (0:ℝ)) (b := 1)).induction₂ (fun a b => Z a ↔ Z b) (fun a ha => ?_) (fun a b c _ _ _ h k => h.trans k) (fun a b _ _ h => h.symm) ⟨le_rfl, zero_le_one⟩ ht
    by_cases z : Z a
    · filter_upwards [near a ha z] with b hb using ⟨fun _ => hb, fun _ => z⟩
    · filter_upwards [cl a ha z] with b hb using ⟨fun h => absurd h z, fun h => absurd h hb⟩
  obtain ⟨x, hx⟩ := nc i
  exact hx (this.2 c x)

/-- On `[a,b]` every point has a window on which the curves are graphs over one line. -/
def Charts (_ : RegularFamily P G) (a b : ℝ) : Prop :=
  ∀ i, ∀ ξ ∈ Icc 0 (P i), ∃ p1 p2 : ℝ, ∃ l : E3, ∃ c > 0, p1 < ξ ∧ ξ < p2 ∧ ∀ t ∈ Icc a b,
    (∀ y y', p1 ≤ y → y ≤ y' → y' ≤ p2 → c * ‖G t i y' - G t i y‖ ≤ ⟪l, G t i y' - G t i y⟫) ∧
      ⟪l, G t i p1⟫ < ⟪l, G t i ξ⟫ ∧ ⟪l, G t i ξ⟫ < ⟪l, G t i p2⟫

/-- the part of a curve that rests with `x` -/
theorem rest_max (nc : ∀ t ∈ I01, ∀ i, ∃ x, G t i x ≠ G t i 0) {t : ℝ} (ht : t ∈ I01) (i) (x : ℝ) :
    ∃ x0 x1, x0 ≤ x ∧ x ≤ x1 ∧ (∀ w ∈ Icc x0 x1, G t i w = G t i x0) ∧ (∀ y < x0, ∃ w ∈ Icc y x0, G t i w ≠ G t i x0) ∧
      ∀ y > x1, ∃ w ∈ Icc x1 y, G t i w ≠ G t i x1 := by
  have cg := R.cont_x t i
  have P0 := R.pos i
  let A : Set ℝ := {y | y ≤ x ∧ ∀ w ∈ Icc y x, G t i w = G t i x}
  let B : Set ℝ := {y | x ≤ y ∧ ∀ w ∈ Icc x y, G t i w = G t i x}
  have hx : ¬ ∀ z, G t i z = G t i x := fun h => by
    obtain ⟨z, hz⟩ := nc t ht i; exact hz ((h z).trans (h 0).symm)
  have bA : ∀ y ∈ A, x - P i ≤ y := fun y hy => by
    by_contra c; push_neg at c
    refine hx fun z => ?_
    have k := per_const P0 (R.per t i) (a := x - P i) fun w hw => (hy.2 w ⟨by linarith [hw.1], by linarith [hw.2]⟩).trans (hy.2 _ ⟨c.le, by linarith⟩).symm
    exact (k z).trans (k x).symm
  have bB : ∀ y ∈ B, y ≤ x + P i := fun y hy => by
    by_contra c; push_neg at c
    exact hx (per_const P0 (R.per t i) fun w hw => hy.2 w ⟨hw.1, by linarith [hw.2]⟩)
  have xA : x ∈ A := ⟨le_rfl, fun w hw => by rw [le_antisymm hw.2 hw.1]⟩
  have xB : x ∈ B := ⟨le_rfl, fun w hw => by rw [le_antisymm hw.2 hw.1]⟩
  have BA : BddBelow A := ⟨_, bA⟩
  have BB : BddAbove B := ⟨_, bB⟩
  have eq : IsClosed {w | G t i w = G t i x} := isClosed_eq cg continuous_const
  have h0 : ∀ w ∈ Icc (sInf A) x, G t i w = G t i x := by
    have o : ∀ w ∈ Ioc (sInf A) x, G t i w = G t i x := fun w hw => by
      obtain ⟨y, hy, k⟩ := exists_lt_of_csInf_lt ⟨x, xA⟩ hw.1
      exact hy.2 w ⟨k.le, hw.2⟩
    rcases (csInf_le BA xA).eq_or_lt with e | e
    · intro w hw; rw [e] at hw; rw [le_antisymm hw.2 hw.1]
    · intro w hw
      have := closure_minimal (s := Ioc (sInf A) x) o eq
      rw [closure_Ioc e.ne] at this; exact this hw
  have h1 : ∀ w ∈ Icc x (sSup B), G t i w = G t i x := by
    have o : ∀ w ∈ Ico x (sSup B), G t i w = G t i x := fun w hw => by
      obtain ⟨y, hy, k⟩ := exists_lt_of_lt_csSup ⟨x, xB⟩ hw.2
      exact hy.2 w ⟨hw.1, k.le⟩
    rcases (le_csSup BB xB).eq_or_lt with e | e
    · intro w hw; rw [← e] at hw; rw [le_antisymm hw.2 hw.1]
    · intro w hw
      have := closure_minimal (s := Ico x (sSup B)) o eq
      rw [closure_Ico e.ne] at this; exact this hw
  have l0 := csInf_le BA xA
  have l1 := le_csSup BB xB
  refine ⟨sInf A, sSup B, l0, l1, fun w hw => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [h0 _ ⟨le_rfl, l0⟩]
    rcases le_total w x with h | h
    · exact h0 w ⟨hw.1, h⟩
    · exact h1 w ⟨h, hw.2⟩
  · by_contra c; push_neg at c
    have : y ∈ A := ⟨by linarith, fun w hw => by
      rcases le_total w (sInf A) with h | h
      · rw [c w ⟨hw.1, h⟩]; exact h0 _ ⟨le_rfl, l0⟩
      · exact h0 w ⟨h, hw.2⟩⟩
    exact absurd (csInf_le BA this) (not_le.2 hy)
  · by_contra c; push_neg at c
    have : y ∈ B := ⟨by linarith, fun w hw => by
      rcases le_total (sSup B) w with h | h
      · rw [c w ⟨h, hw.2⟩]; exact h1 _ ⟨l1, le_rfl⟩
      · exact h1 w ⟨hw.1, h⟩⟩
    exact absurd (le_csSup BB this) (not_le.2 hy)

theorem charts_one (nc : ∀ t ∈ I01, ∀ i, ∃ x, G t i x ≠ G t i 0) {t0 : ℝ} (h0 : t0 ∈ I01) {d : ℝ} (hd : d = 1 ∨ d = -1) (i) (x : ℝ) :
    ∃ p1 p2 : ℝ, ∃ l : E3, ∃ c > 0, ∃ ρ > 0, ∀ ξ, |ξ - x| < ρ → p1 < ξ ∧ ξ < p2 ∧ ∀ t ∈ I01, 0 ≤ d * (t - t0) → |t - t0| < ρ →
      (∀ y y', p1 ≤ y → y ≤ y' → y' ≤ p2 → c * ‖G t i y' - G t i y‖ ≤ ⟪l, G t i y' - G t i y⟫) ∧
        ⟪l, G t i p1⟫ < ⟪l, G t i ξ⟫ ∧ ⟪l, G t i ξ⟫ < ⟪l, G t i p2⟫ := by
  obtain ⟨x0, x1, hx0, hx1, rest, m0, m1⟩ := R.rest_max nc h0 i x
  obtain ⟨l, c, c0, δ, δ0, H⟩ := R.loc t0 h0 d hd i x0 x1 (hx0.trans hx1) rest
  have H0 := H t0 h0 (by simp) (by simpa using δ0)
  have mono : ∀ y y', x0 - δ < y → y ≤ y' → y' < x1 + δ → ⟪l, G t0 i y⟫ ≤ ⟪l, G t0 i y'⟫ := fun y y' a b e => by
    have := (mul_nonneg c0.le (norm_nonneg _)).trans (H0 y y' a b e)
    rw [inner_sub_right] at this; linarith
  have str : ∀ y y', x0 - δ < y → y ≤ y' → y' < x1 + δ → G t0 i y' ≠ G t0 i y → ⟪l, G t0 i y⟫ < ⟪l, G t0 i y'⟫ := fun y y' a b e ne => by
    have := (mul_pos c0 (norm_pos_iff.2 (sub_ne_zero.2 ne))).trans_le (H0 y y' a b e)
    rw [inner_sub_right] at this; linarith
  have s1 : ⟪l, G t0 i (x0 - δ/2)⟫ < ⟪l, G t0 i x⟫ := by
    obtain ⟨w, hw, ne⟩ := m0 (x0 - δ/2) (by linarith)
    rw [show G t0 i x = G t0 i x0 from rest x ⟨hx0, hx1⟩]
    exact (mono _ w (by linarith) hw.1 (by linarith [hw.2])).trans_lt (str w x0 (by linarith [hw.1]) hw.2 (by linarith) ne.symm)
  have s2 : ⟪l, G t0 i x⟫ < ⟪l, G t0 i (x1 + δ/2)⟫ := by
    obtain ⟨w, hw, ne⟩ := m1 (x1 + δ/2) (by linarith)
    rw [show G t0 i x = G t0 i x1 from (rest x ⟨hx0, hx1⟩).trans (rest x1 ⟨hx0.trans hx1, le_rfl⟩).symm]
    exact (str x1 w (by linarith) hw.1 (by linarith [hw.2]) ne).trans_le (mono w _ (by linarith [hw.1]) hw.2 (by linarith))
  have ci : Continuous fun q : ℝ × ℝ => ⟪l, G q.1 i q.2⟫ := continuous_const.inner (R.cont i)
  have cp : ∀ p, Continuous fun q : ℝ × ℝ => ⟪l, G q.1 i p⟫ := fun p => ci.comp (continuous_fst.prodMk continuous_const)
  have ev := ((cp (x0 - δ/2)).continuousAt.eventually_lt ci.continuousAt (show ⟪l, G (t0, x).1 i (x0 - δ/2)⟫ < ⟪l, G (t0, x).1 i (t0, x).2⟫ from s1)).and
    (ci.continuousAt.eventually_lt (cp (x1 + δ/2)).continuousAt (show ⟪l, G (t0, x).1 i (t0, x).2⟫ < ⟪l, G (t0, x).1 i (x1 + δ/2)⟫ from s2))
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨x0 - δ/2, x1 + δ/2, l, c, c0, min ρ (δ/2), lt_min ρ0 (half_pos δ0), fun ξ hξ => ?_⟩
  have a := abs_lt.1 (hξ.trans_le (min_le_right _ _))
  refine ⟨by linarith, by linarith, fun t ht h1 h2 => ⟨fun y y' b1 b2 b3 => ?_, ?_⟩⟩
  · exact H t ht h1 (h2.trans_le ((min_le_right _ _).trans (by linarith))) y y' (by linarith) b2 (by linarith)
  · refine hρ (y := (t, ξ)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (h2.trans_le (min_le_left _ _)) (hξ.trans_le (min_le_left _ _))

theorem charts_near (nc : ∀ t ∈ I01, ∀ i, ∃ x, G t i x ≠ G t i 0) {t0 : ℝ} (h0 : t0 ∈ I01) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ ρ > 0, ∀ a b, (∀ t ∈ Icc a b, t ∈ I01 ∧ 0 ≤ d * (t - t0) ∧ |t - t0| < ρ) → R.Charts a b := by
  let Q : Fin n → ℝ → ℝ → Prop := fun i ρ ξ => ∃ p1 p2 : ℝ, ∃ l : E3, ∃ c > 0, p1 < ξ ∧ ξ < p2 ∧ ∀ t ∈ I01, 0 ≤ d * (t - t0) → |t - t0| < ρ →
      (∀ y y', p1 ≤ y → y ≤ y' → y' ≤ p2 → c * ‖G t i y' - G t i y‖ ≤ ⟪l, G t i y' - G t i y⟫) ∧
        ⟪l, G t i p1⟫ < ⟪l, G t i ξ⟫ ∧ ⟪l, G t i ξ⟫ < ⟪l, G t i p2⟫
  have anti : ∀ i ρ ρ' ξ, ρ' ≤ ρ → Q i ρ ξ → Q i ρ' ξ := fun i ρ ρ' ξ h ⟨p1, p2, l, c, c0, a, b, k⟩ => ⟨p1, p2, l, c, c0, a, b, fun t h1 h2 h3 => k t h1 h2 (h3.trans_le h)⟩
  have one : ∀ i, ∃ ρ > 0, ∀ ξ ∈ Icc 0 (P i), Q i ρ ξ := fun i => by
    refine (isCompact_Icc (a := (0:ℝ)) (b := P i)).induction_on (p := fun S => ∃ ρ > 0, ∀ ξ ∈ S, Q i ρ ξ) ⟨1, one_pos, fun _ h => absurd h (notMem_empty _)⟩
      (fun S T st ⟨ρ, a, b⟩ => ⟨ρ, a, fun ξ h => b ξ (st h)⟩) (fun S T ⟨ρ, a, b⟩ ⟨ρ', a', b'⟩ => ⟨min ρ ρ', lt_min a a', fun ξ h => ?_⟩) fun x _ => ?_
    · rcases h with h | h
      · exact anti _ _ _ _ (min_le_left _ _) (b ξ h)
      · exact anti _ _ _ _ (min_le_right _ _) (b' ξ h)
    · obtain ⟨p1, p2, l, c, c0, ρ, ρ0, k⟩ := R.charts_one nc h0 hd i x
      refine ⟨Metric.ball x ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x ρ0), ρ, ρ0, fun ξ hξ => ?_⟩
      obtain ⟨a, b, e⟩ := k ξ (by rwa [Metric.mem_ball, Real.dist_eq] at hξ)
      exact ⟨p1, p2, l, c, c0, a, b, e⟩
  choose ρ ρ0 hρ using one
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ i, r ≤ ρ i := by
    rcases isEmpty_or_nonempty (Fin n) with e | e
    · exact ⟨1, one_pos, fun i => e.elim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min ρ
      exact ⟨ρ j, ρ0 j, hj⟩
  refine ⟨r, r0, fun a b h i ξ hξ => ?_⟩
  obtain ⟨p1, p2, l, c, c0, x, y, k⟩ := anti _ _ _ _ (hr i) (hρ i ξ hξ)
  exact ⟨p1, p2, l, c, c0, x, y, fun t ht => k t (h t ht).1 (h t ht).2.1 (h t ht).2.2⟩

omit R in
/-- parameters without rests, of period 1, that depend continuously on the time (ParamLemma.lean) -/
def Par (_ : RegularFamily P G) (φ : Fin n → ℝ → ℝ → ℝ) : Prop :=
  ∀ i, ContinuousOn (fun q : ℝ × ℝ => φ i q.1 q.2) (I01 ×ˢ univ) ∧ ∀ t ∈ I01, Monotone (φ i t) ∧ (∀ x, φ i t (x + P i) = φ i t x + 1) ∧
    (∀ x y, φ i t x = φ i t y → G t i x = G t i y) ∧ ∀ x y, x ≤ y → (∀ w ∈ Icc x y, G t i w = G t i x) → φ i t x = φ i t y

theorem Par.cont {φ} (h : R.Par φ) {t} (ht : t ∈ I01) (i) : Continuous (φ i t) :=
  (h i).1.comp_continuous (Continuous.prodMk_right t) fun _ => ⟨ht, mem_univ _⟩

/-- an ambient isotopy carries the curves at time `a` to the curves at time `b`; points correspond when they have the same parameter `φ` -/
def Cov (_ : RegularFamily P G) (φ : Fin n → ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ H : I → E3 ≃ₜ E3, Continuous (fun p : E3 × I => H p.2 p.1) ∧ H 0 = Homeomorph.refl E3 ∧ ∀ i x y, φ i b x = φ i a y → G b i x = H 1 (G a i y)

theorem Cov.symm {φ a b} : R.Cov φ a b → R.Cov φ b a := fun ⟨H, c, h0, h1⟩ =>
  ⟨fun t => (H t).symm, inverse_continuous H c, by beta_reduce; rw [h0]; rfl, fun i x y e => by rw [h1 i y x e.symm, Homeomorph.symm_apply_apply]⟩

theorem Cov.trans {φ a b c} (hφ : R.Par φ) (hb : b ∈ I01) : R.Cov φ a b → R.Cov φ b c → R.Cov φ a c := fun ⟨H, c, h0, h1⟩ ⟨K, c', k0, k1⟩ =>
  ⟨fun t => (H t).trans (K t), Continuous.comp (g := fun p : E3 × I => K p.2 p.1) (f := fun p : E3 × I => (H p.2 p.1, p.2)) c' (c.prodMk continuous_snd),
    by beta_reduce; rw [h0, k0]; rfl, fun i x y e => by
      obtain ⟨z, hz⟩ := shift_surjective (R.pos i) one_pos (Par.cont R hφ hb i) ((hφ i).2 b hb).2.1 (φ i a y)
      rw [k1 i x z (e.trans hz.symm), h1 i z y hz]; rfl⟩

/-- **The quoted theorem on a short time interval.** -/
theorem cov_of_charts (IE : IsotopyExtensionThm) {φ} (par : R.Par φ) {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) (ab : a ≤ b)
    (C : R.Charts a b) : R.Cov φ a b := by
  let T : I → ℝ := fun u => a + u * (b - a)
  have cT : Continuous T := continuous_const.add (continuous_subtype_val.mul continuous_const)
  have Tab : ∀ u, T u ∈ Icc a b := fun u => ⟨by have := mul_nonneg u.2.1 (sub_nonneg.2 ab); simp only [T]; linarith,
    by have := mul_le_mul_of_nonneg_right u.2.2 (sub_nonneg.2 ab); simp only [T]; linarith⟩
  have T01 : ∀ u, T u ∈ I01 := fun u => ⟨ha.1.trans (Tab u).1, (Tab u).2.trans hb.2⟩
  have cφ := fun i => (par i).1
  have hφ := fun i => (par i).2
  have cφT : ∀ i, Continuous fun q : I × ℝ => φ i (T q.1) q.2 := fun i =>
    (cφ i).comp_continuous (f := fun q : I × ℝ => (T q.1, q.2)) ((cT.comp continuous_fst).prodMk continuous_snd) fun q => ⟨T01 q.1, mem_univ _⟩
  have cφx : ∀ i u, Continuous (φ i (T u)) := fun i u => (cφT i).comp (Continuous.prodMk_right u)
  let X := Fin n × AddCircle (1:ℝ)
  haveI : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  have ex : ∀ q : X × I, ∃ s ∈ Icc 0 (P q.1.1), ((φ q.1.1 (T q.2) s : ℝ) : AddCircle (1:ℝ)) = q.1.2 := fun ⟨⟨i, z⟩, u⟩ => by
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨x, hx, m, e⟩ := shift_surj (R.pos i) one_pos (cφx i u) (hφ i _ (T01 u)).2.1 w
    exact ⟨x, hx, ((addCircle_eq _ _).2 ⟨m, by rw [e, mul_one]⟩).symm⟩
  choose s hs es using ex
  let h : X × I → E3 := fun q => G (T q.2) q.1.1 (s q)
  have wd : ∀ i u x y, ((φ i (T u) x : ℝ) : AddCircle (1:ℝ)) = (φ i (T u) y : ℝ) → G (T u) i x = G (T u) i y := fun i u x y e => by
    obtain ⟨m, hm⟩ := (addCircle_eq _ _).1 e
    have k := shift_int (hφ i _ (T01 u)).2.1 m y
    rw [mul_one, ← hm] at k
    rw [← (hφ i _ (T01 u)).2.2.1 _ _ k]; exact (R.per _ i).int_mul m y
  have hh : ∀ i u x, h ((i, ((φ i (T u) x : ℝ) : AddCircle (1:ℝ))), u) = G (T u) i x := fun i u x => wd i u _ _ (es ((i, _), u))
  have ch : Continuous h := by
    let π' : (Fin n × Icc (0:ℝ) 1) × I → X × I := fun q => ((q.1.1, ((φ q.1.1 (T q.2) (P q.1.1 * q.1.2) : ℝ) : AddCircle (1:ℝ))), q.2)
    have aux : ∀ {Z : Type} [TopologicalSpace Z] (f : Fin n → I × ℝ → Z), (∀ i, Continuous (f i)) → Continuous fun q : (Fin n × Icc (0:ℝ) 1) × I => f q.1.1 (q.2, P q.1.1 * q.1.2) := by
      intro Z _ f cf
      have : Continuous fun q : Fin n × (Icc (0:ℝ) 1 × I) => f q.1 (q.2.2, P q.1 * q.2.1) :=
        continuous_prod_of_discrete_left.2 fun i => (cf i).comp (f := fun q : Icc (0:ℝ) 1 × I => (q.2, P i * (q.1:ℝ))) (by fun_prop)
      exact this.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have cπ : Continuous π' := ((continuous_fst.comp continuous_fst).prodMk
      (aux (fun i q => ((φ i (T q.1) q.2 : ℝ) : AddCircle (1:ℝ))) fun i => (AddCircle.continuous_mk' 1).comp (cφT i))).prodMk continuous_snd
    have sπ : Function.Surjective π' := fun q => by
      have P0 := R.pos q.1.1
      refine ⟨((q.1.1, ⟨s q / P q.1.1, div_nonneg (hs q).1 P0.le, (div_le_one P0).2 (hs q).2⟩), q.2), ?_⟩
      refine Prod.ext (Prod.ext rfl ?_) rfl
      simp only [π']; rw [mul_div_cancel₀ _ P0.ne']; exact es q
    rw [(cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff]
    have : h ∘ π' = fun q => G (T q.2) q.1.1 (P q.1.1 * q.1.2) := funext fun q => hh _ _ _
    rw [this]
    exact aux (fun i q => G (T q.1) i q.2) fun i => Continuous.comp (g := fun q : ℝ × ℝ => G q.1 i q.2) (R.cont i) ((cT.comp continuous_fst).prodMk continuous_snd)
  have inj : ∀ u, Function.Injective fun x => h (x, u) := fun u ⟨i, z⟩ ⟨j, z'⟩ e => by
    obtain ⟨ij, m, k⟩ := R.simple _ (T01 u) i j _ _ e
    subst ij
    refine Prod.ext rfl ?_
    change z = z'
    refine (es ((i, z), u)).symm.trans (Eq.trans ?_ (es ((i, z'), u)))
    rw [addCircle_eq]
    refine ⟨m, ?_⟩
    have q := shift_int (hφ i _ (T01 u)).2.1 m (s ((i, z'), u))
    rw [mul_one] at q; rw [← q]
    have r := (hφ i _ (T01 u)).2.2.2
    rcases le_total (s ((i, z), u)) (s ((i, z'), u) + m * P i) with c | c
    · rw [uIcc_of_le c] at k; exact r _ _ c k
    · rw [uIcc_of_ge c] at k
      exact (r _ _ c fun w hw => (k w hw).trans (k _ ⟨le_rfl, c⟩).symm).symm
  have flat : LocallyFlat h := by
    rintro ⟨i, z⟩ u0
    obtain ⟨ξ, hξ, eξ⟩ : ∃ ξ ∈ Icc 0 (P i), ((φ i (T u0) ξ : ℝ) : AddCircle (1:ℝ)) = z := ⟨_, hs ((i, z), u0), es ((i, z), u0)⟩
    subst eξ
    obtain ⟨p1, p2, l, c, c0, h1, h2, K⟩ := C i ξ hξ
    let Y : ℝ → I → X := fun y u => (i, ((φ i (T u) y : ℝ) : AddCircle (1:ℝ)))
    have cY : Continuous fun q : ℝ × I => Y q.1 q.2 := continuous_const.prodMk ((AddCircle.continuous_mk' 1).comp ((cφT i).comp continuous_swap))
    have hY : ∀ y u, h (Y y u, u) = G (T u) i y := fun y u => hh i u y
    obtain ⟨-, s1, s2⟩ := K _ (Tab u0)
    refine flat_of_graph ch inj (Y := Y) cY (p1 := p1) (p2 := p2) (ξ := ξ) (l := l) c0 h1.le h2.le u0 (fun u y y' a1 a2 a3 => ?_) ?_ ?_ ?_
    · rw [hY, hY]; exact (K _ (Tab u)).1 y y' a1 a2 a3
    · rw [hY, hY]; exact s1
    · rw [hY, hY]; exact s2
    · have M := (hφ i _ (T01 u0))
      have f1 : φ i (T u0) p1 < φ i (T u0) ξ := lt_of_le_of_ne (M.1 h1.le) fun e => by rw [M.2.2.1 _ _ e] at s1; exact lt_irrefl _ s1
      have f2 : φ i (T u0) ξ < φ i (T u0) p2 := lt_of_le_of_ne (M.1 h2.le) fun e => by rw [M.2.2.1 _ _ e] at s2; exact lt_irrefl _ s2
      obtain ⟨m1, a1, a2⟩ := exists_between f1
      obtain ⟨m2, b1, b2⟩ := exists_between f2
      have cu : ∀ y, Continuous fun u => φ i (T u) y := fun y => (cφT i).comp (Continuous.prodMk_left y)
      have e1 : ∀ᶠ q : X × I in 𝓝 (Y ξ u0, u0), q.1.1 = i :=
        ((continuous_fst.comp continuous_fst).continuousAt (x := (Y ξ u0, u0))).eventually (IsOpen.mem_nhds (isOpen_discrete {i}) rfl)
      have e2 : ∀ᶠ q : X × I in 𝓝 (Y ξ u0, u0), q.1.2 ∈ ((↑) : ℝ → AddCircle (1:ℝ)) '' Ioo m1 m2 :=
        ((continuous_snd.comp continuous_fst).continuousAt (x := (Y ξ u0, u0))).eventually
          ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).mem_nhds ⟨φ i (T u0) ξ, ⟨a2, b1⟩, rfl⟩)
      have e3 : ∀ᶠ q : X × I in 𝓝 (Y ξ u0, u0), φ i (T q.2) p1 < m1 ∧ m2 < φ i (T q.2) p2 :=
        (continuous_snd.continuousAt (x := (Y ξ u0, u0))).eventually
          (((cu p1).continuousAt.eventually_lt continuousAt_const a1).and (continuousAt_const.eventually_lt (cu p2).continuousAt b2))
      filter_upwards [e1, e2, e3] with q q1 ⟨w, hw, ew⟩ q3
      obtain ⟨y, hy, ey⟩ := intermediate_value_Icc (h1.trans h2).le (cφx i q.2).continuousOn (show w ∈ Icc _ _ from ⟨(q3.1.trans hw.1).le, (hw.2.trans q3.2).le⟩)
      exact ⟨y, hy, Prod.ext q1.symm (by change ((φ i (T q.2) y : ℝ) : AddCircle (1:ℝ)) = q.1.2; rw [ey, ew])⟩
  obtain ⟨H, cH, H0, H1⟩ := IE X h ch (fun u => ((ch.comp (Continuous.prodMk_left u)).isClosedEmbedding (inj u)).isEmbedding) flat
  have T0 : T 0 = a := by simp [T]
  have T1 : T 1 = b := by simp [T]
  refine ⟨H, cH, H0, fun i x y e => ?_⟩
  have u := hh i 1 x
  have w := hh i 0 y
  rw [T1] at u; rw [T0] at w
  rw [← u, ← w, H1, e]

theorem cov_all (IE : IsotopyExtensionThm) (nc : ∀ t ∈ I01, ∀ i, ∃ x, G t i x ≠ G t i 0) {φ} (par : R.Par φ) : R.Cov φ 0 1 := by
  refine (isPreconnected_Icc (a := (0:ℝ)) (b := 1)).induction₂ (R.Cov φ) (fun t0 h0 => ?_) (fun a b c _ hb _ h k => Cov.trans R par hb h k) (fun a b _ _ h => Cov.symm R h)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  obtain ⟨r1, p1, H1⟩ := R.charts_near nc h0 (d := 1) (Or.inl rfl)
  obtain ⟨r2, p2, H2⟩ := R.charts_near nc h0 (d := -1) (Or.inr rfl)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t0 (lt_min p1 p2))] with t h1 h2
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at h2
  rcases le_total t0 t with h | h
  · refine R.cov_of_charts IE par h0 h1 h (H1 _ _ fun u hu => ⟨⟨h0.1.trans hu.1, hu.2.trans h1.2⟩, by linarith [hu.1], ?_⟩)
    have := h2.1; rw [abs_of_nonneg (by linarith)] at this
    rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
  · refine Cov.symm R (R.cov_of_charts IE par h1 h0 h (H2 _ _ fun u hu => ⟨⟨h1.1.trans hu.1, hu.2.trans h0.2⟩, by linarith [hu.2], ?_⟩))
    have := h2.2; rw [abs_of_nonpos (by linarith)] at this
    rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1]
end RegularFamily

/-- two parameters with the same rests differ by an increasing bijection -/
theorem exists_change {f τ : ℝ → ℝ} {P ℓ c : ℝ} (P0 : 0 < P) (l0 : 0 < ℓ) (c0 : 0 < c) (cf : Continuous f) (mf : Monotone f) (pf : ∀ x, f (x + P) = f x + c)
    (cτ : Continuous τ) (mτ : Monotone τ) (pτ : ∀ x, τ (x + P) = τ x + ℓ) (same : ∀ x y, x ≤ y → (f x = f y ↔ τ x = τ y)) :
    ∃ α : ℝ ≃o ℝ, (∀ x, α (f x) = τ x) ∧ ∀ z, α (z + c) = α z + ℓ := by
  have sf := shift_surjective P0 c0 cf pf
  have sτ := shift_surjective P0 l0 cτ pτ
  have same' : ∀ x y, f x = f y ↔ τ x = τ y := fun x y => by
    rcases le_total x y with h | h
    · exact same x y h
    · rw [eq_comm, same y x h, eq_comm]
  let s := Function.surjInv sf
  have hs : ∀ z, f (s z) = z := Function.surjInv_eq sf
  have val : ∀ x, τ (s (f x)) = τ x := fun x => (same' _ _).1 (hs _)
  have mono : StrictMono fun z => τ (s z) := fun z z' h => by
    have : s z ≤ s z' := by
      by_contra q; push_neg at q
      have := mf q.le; rw [hs, hs] at this; exact absurd h (not_lt.2 this)
    refine lt_of_le_of_ne (mτ this) fun e => ?_
    have := (same' _ _).2 e; rw [hs, hs] at this; exact h.ne this
  refine ⟨mono.orderIsoOfSurjective _ fun w => ?_, val, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := sτ w; exact ⟨f x, val x⟩
  · change τ (s (z + c)) = τ (s z) + ℓ
    rw [← pτ, ← val (s z + P), pf, hs]

/-- **The link type does not change along a regular family**: a consequence of the isotopy extension theorem of Edwards and Kirby. -/
theorem isotopyExtension_of_thm (IE : IsotopyExtensionThm) : IsotopyExtension := by
  intro n P G R reg L ⟨L', eq, e, he⟩
  choose τ0 c0 m0 p0 g0 using he
  have surj0 := fun i => shift_surjective (R.pos i) (L'.ℓ_pos (e i)) (c0 i) (p0 i)
  have nc0 : ∀ i, ∃ x, G 0 i x ≠ G 0 i 0 := fun i => by
    by_contra c; push_neg at c
    obtain ⟨w, -, hw⟩ := L'.not_const (e i) (zero_lt_one)
    obtain ⟨x, rfl⟩ := surj0 i w
    obtain ⟨y, hy⟩ := surj0 i 0
    rw [← hy, ← g0, ← g0, c x, c y] at hw; exact hw rfl
  have nc := R.nonconst nc0
  have t0 : (0:ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
  have t1 : (1:ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
  choose φ cφ hφ using fun i => exists_param (R.pos i) (fun t => G t i) (R.cont i) (fun t => R.per t i)
    (fun t ht x y e => (R.simple t ht i i x y e).2) (fun t ht => nc t ht i)
  have par : R.Par φ := fun i => ⟨cφ i, hφ i⟩
  obtain ⟨H, cH, H0, H1⟩ := R.cov_all IE nc par
  choose γ ℓ τ1 l1 cγ pγ pieces c1 m1 p1 g1 r1 using fun i => exists_collapse (R.pos i) (G 1 i) (R.cont_x 1 i) (R.per 1 i) (reg i) (nc 1 t1 i)
  have surj1 := fun i => shift_surjective (R.pos i) (l1 i) (c1 i) (p1 i)
  -- a parameter that does not move keeps the curve at rest
  have still : ∀ {f : ℝ → ℝ}, Monotone f → ∀ {x y}, f x = f y → ∀ w ∈ Icc x y, f w = f x := fun mf x y e w hw =>
    le_antisymm ((mf hw.2).trans e.ge) (mf hw.1)
  choose α hα pα using fun i => exists_change (R.pos i) (L'.ℓ_pos (e i)) one_pos (RegularFamily.Par.cont R par t0 i) (hφ i 0 t0).1 (hφ i 0 t0).2.1 (c0 i) (m0 i) (p0 i) fun x y xy => by
    constructor
    · intro h
      by_contra ne
      obtain ⟨w, hw, k⟩ := L'.not_const (e i) (lt_of_le_of_ne (m0 i xy) ne)
      obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc xy (c0 i).continuousOn hw
      rw [← g0, ← g0] at k
      exact k ((hφ i 0 t0).2.2.1 _ _ (still (hφ i 0 t0).1 h z hz))
    · intro h
      exact (hφ i 0 t0).2.2.2 x y xy fun w hw => by rw [g0, g0, still (m0 i) h w hw]
  choose β hβ pβ using fun i => exists_change (R.pos i) (l1 i) one_pos (RegularFamily.Par.cont R par t1 i) (hφ i 1 t1).1 (hφ i 1 t1).2.1 (c1 i) (m1 i) (p1 i) fun x y xy =>
    ⟨fun h => r1 i x y xy fun w hw => (hφ i 1 t1).2.2.1 _ _ (still (hφ i 1 t1).1 h w hw),
     fun h => (hφ i 1 t1).2.2.2 x y xy fun w hw => by rw [g1, g1, still (m1 i) h w hw]⟩
  let L1 : Link :=
    { n := n, γ := γ, ℓ := ℓ, ℓ_pos := l1, cont := cγ, periodic := pγ, pieces := pieces
      simple := fun i j s s' h => by
        obtain ⟨x, rfl⟩ := surj1 i s
        obtain ⟨y, rfl⟩ := surj1 j s'
        rw [← g1, ← g1] at h
        obtain ⟨ij, m, k⟩ := R.simple 1 t1 i j x y h
        subst ij
        refine ⟨rfl, -m, ?_⟩
        have q : τ1 i x = τ1 i (y + m * P i) := by
          rcases le_total x (y + m * P i) with c | c
          · rw [uIcc_of_le c] at k; exact r1 i _ _ c k
          · rw [uIcc_of_ge c] at k
            exact (r1 i _ _ c fun w hw => (k w hw).trans (k _ ⟨le_rfl, c⟩).symm).symm
        rw [q, shift_int (p1 i)]; push_cast; ring }
  refine ⟨L1, eq.trans ?_, Equiv.refl _, fun i => ⟨τ1 i, c1 i, m1 i, p1 i, g1 i⟩⟩
  have cpr : Continuous (projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
  refine ⟨fun t => H (projIcc 0 1 zero_le_one t), Continuous.comp (g := fun p : E3 × I => H p.2 p.1) cH (continuous_snd.prodMk (cpr.comp continuous_fst)),
    Continuous.comp (g := fun p : E3 × I => (H p.2).symm p.1) (inverse_continuous H cH) (continuous_snd.prodMk (cpr.comp continuous_fst)),
    by beta_reduce; rw [projIcc_left]; exact H0, e.symm, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  refine ⟨fun s => β i ((α i).symm s), (β i).continuous.comp (α i).symm.continuous, (β i).strictMono.comp (α i).symm.strictMono, fun s => ?_, fun s => ?_⟩
  · beta_reduce
    rw [show (α i).symm (s + L'.ℓ (e i)) = (α i).symm s + 1 by rw [OrderIso.symm_apply_eq, pα, OrderIso.apply_symm_apply]]
    exact pβ i _
  · beta_reduce
    rw [projIcc_right]
    obtain ⟨y, rfl⟩ := surj0 i s
    obtain ⟨x, hx⟩ := shift_surjective (R.pos i) one_pos (RegularFamily.Par.cont R par t1 i) (hφ i 1 t1).2.1 (φ i 0 y)
    rw [← hα i y, OrderIso.symm_apply_apply, hα i y, ← g0 i y, ← hx, hβ i x]
    exact (H1 i x y hx).symm.trans (g1 i x)
end Ropelength
