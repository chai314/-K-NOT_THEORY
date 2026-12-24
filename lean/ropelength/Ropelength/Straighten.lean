/- The straightening of the chosen arcs is a regular family. -/
import Ropelength.Concrete
open Real Set Filter
open scoped RealInnerProductSpace Topology
set_option linter.unusedSectionVars false

namespace Ropelength
namespace ThickLink
variable {n : ℕ} {K : ThickLink E3 (Fin n)}

theorem γ_lip (i : Fin n) (x y : ℝ) : ‖K.γ i y - K.γ i x‖ ≤ |y - x| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := K.γ i) (f' := K.T i) (C := 1)
    (fun x _ => (K.hasDeriv i x).hasDerivWithinAt) (fun x _ => (K.unit i x).le) (mem_univ x) (mem_univ y)
  simpa using this

theorem toLine_lip {v : E3} (hv : ‖v‖ = 1) (i : Fin n) (a x y : ℝ) : ‖K.toLine v i a y - K.toLine v i a x‖ ≤ |y - x| := by
  refine le_trans ?_ (γ_lip (K := K) i x y)
  set d := K.γ i y - K.γ i x with hd
  have e : K.toLine v i a y - K.toLine v i a x = ⟪d, v⟫ • v - d := by
    have : d = (K.γ i y - K.γ i a) - (K.γ i x - K.γ i a) := by rw [hd]; abel
    unfold toLine; rw [this, inner_sub_left (K.γ i y - K.γ i a), sub_smul]; abel
  rw [e]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm]
  nlinarith [sq_nonneg ⟪v, d⟫]

variable (K) in
open Classical in
/-- the horizontal vector to the vertical line of the arc, zero outside the chosen arcs -/
noncomputable def wf (D : K.Division) (v : E3) (i : Fin n) (r : ℝ) : E3 :=
  if H : ∃ k, az D i k = true ∧ r ∈ Icc (sz D i k) (sz D i (k+1)) then K.toLine v i (sz D i H.choose) r else 0

section
variable {e1 e2 v : E3} (V : K.View e1 e2 v) {D : K.Division} {C : Finset (Seg (Fin n))} {ε : ℝ} (G : D.Good C ε) (hn : ∀ i, 0 < D.n i)
  (h : K.Choice v C)
include V G hn h

theorem View.one_arc {i : Fin n} {k k' : ℤ} {r : ℝ} (a : az D i k = true) (a' : az D i k' = true) (m : r ∈ Icc (sz D i k) (sz D i (k+1)))
    (m' : r ∈ Icc (sz D i k') (sz D i (k'+1))) : k = k' := by
  have key : ∀ k k', az D i k = true → az D i k' = true → r ∈ Icc (sz D i k) (sz D i (k+1)) → r ∈ Icc (sz D i k') (sz D i (k'+1)) → ¬k < k' := by
    intro k k' a a' m m' l
    have mo := sz_mono G (hn i)
    have : sz D i k' ≤ sz D i (k+1) := m'.1.trans m.2
    have := mo.le_iff_le.1 this
    have e : k' = k+1 := by omega
    subst e; exact V.noadj G (hn i) h k a a'
  rcases lt_trichotomy k k' with l | l | l
  · exact absurd l (key k k' a a' m m')
  · exact l
  · exact absurd l (key k' k a' a m' m)

theorem View.wf_arc {i : Fin n} {k : ℤ} {r : ℝ} (a : az D i k = true) (m : r ∈ Icc (sz D i k) (sz D i (k+1))) :
    wf K D v i r = K.toLine v i (sz D i k) r := by
  have H : ∃ k, az D i k = true ∧ r ∈ Icc (sz D i k) (sz D i (k+1)) := ⟨k, a, m⟩
  unfold wf
  rw [dif_pos H, V.one_arc G hn h H.choose_spec.1 a H.choose_spec.2 m]

omit V G hn h in
theorem wf_off {i : Fin n} {r : ℝ} (H : ¬∃ k, az D i k = true ∧ r ∈ Icc (sz D i k) (sz D i (k+1))) : wf K D v i r = 0 := by
  unfold wf; rw [dif_neg H]

omit V h in
theorem arc_mul {i : Fin n} {k : ℤ} {r : ℝ} (m : ℤ) : (az D i (k + m * D.n i) = true ∧ r + m * K.ℓ i ∈ Icc (sz D i (k + m * D.n i)) (sz D i (k + m * D.n i + 1))) ↔
    az D i k = true ∧ r ∈ Icc (sz D i k) (sz D i (k+1)) := by
  rw [az_mul G (hn i), show k + m * D.n i + 1 = k + 1 + m * D.n i by ring, sz_mul G (hn i), sz_mul G (hn i), mem_Icc, mem_Icc]
  simp

theorem View.wf_per (i : Fin n) (r : ℝ) : wf K D v i (r + K.ℓ i) = wf K D v i r := by
  by_cases H : ∃ k, az D i k = true ∧ r ∈ Icc (sz D i k) (sz D i (k+1))
  · obtain ⟨k, hk⟩ := H
    have hk' := (arc_mul G hn (i := i) (k := k) (r := r) 1).2 hk
    simp only [Int.cast_one, one_mul] at hk'
    rw [V.wf_arc G hn h hk.1 hk.2, V.wf_arc G hn h hk'.1 hk'.2]
    unfold toLine; rw [sz_per (hn i), K.periodic i, K.periodic i]
  · rw [wf_off H, wf_off]
    rintro ⟨k, hk⟩
    refine H ⟨k + (-1:ℤ) * D.n i, ?_⟩
    have := (arc_mul G hn (i := i) (k := k) (r := r + K.ℓ i) (-1)).2 hk
    simpa using this

theorem View.wf_lip (i : Fin n) (x y : ℝ) : ‖wf K D v i y - wf K D v i x‖ ≤ |y - x| := by
  have hv := V.F.nv
  have mo := sz_mono G (hn i)
  have key : ∀ x y, x ≤ y → ‖wf K D v i y - wf K D v i x‖ ≤ y - x := by
    intro x y xy
    by_cases same : ∃ k, az D i k = true ∧ x ∈ Icc (sz D i k) (sz D i (k+1)) ∧ y ∈ Icc (sz D i k) (sz D i (k+1))
    · obtain ⟨k, a, mx, my⟩ := same
      rw [V.wf_arc G hn h a mx, V.wf_arc G hn h a my]
      exact (toLine_lip hv i _ x y).trans (abs_of_nonneg (by linarith)).le
    -- pass through a point where the vector is zero
    obtain ⟨p, p1, p2⟩ : ∃ p, ‖wf K D v i x‖ ≤ p - x ∧ ‖wf K D v i y‖ ≤ y - p := by
      have endy : ∀ k, az D i k = true → y ∈ Icc (sz D i k) (sz D i (k+1)) → ‖wf K D v i y‖ ≤ y - sz D i k := fun k a m => by
        have := toLine_lip (K := K) hv i (sz D i k) (sz D i k) y
        rw [toLine_end hv (az_short G (hn i) h a) (Or.inl rfl), sub_zero, abs_of_nonneg (by linarith [m.1])] at this
        rwa [V.wf_arc G hn h a m]
      by_cases hx : ∃ k, az D i k = true ∧ x ∈ Icc (sz D i k) (sz D i (k+1))
      · obtain ⟨k, a, m⟩ := hx
        have ly : sz D i (k+1) < y := by
          by_contra c; push_neg at c
          exact same ⟨k, a, m, m.1.trans xy, c⟩
        refine ⟨sz D i (k+1), ?_, ?_⟩
        · have := toLine_lip (K := K) hv i (sz D i k) (sz D i (k+1)) x
          rw [toLine_end hv (az_short G (hn i) h a) (Or.inr rfl), sub_zero, abs_of_nonpos (by linarith [m.2])] at this
          rw [V.wf_arc G hn h a m]; linarith
        · by_cases hy : ∃ k, az D i k = true ∧ y ∈ Icc (sz D i k) (sz D i (k+1))
          · obtain ⟨k', a', m'⟩ := hy
            have : k + 1 ≤ k' := by
              have := mo.lt_iff_lt.1 (ly.trans_le m'.2); omega
            linarith [endy k' a' m', mo.monotone this]
          · rw [wf_off hy, norm_zero]; linarith
      · rw [wf_off hx, norm_zero]
        by_cases hy : ∃ k, az D i k = true ∧ y ∈ Icc (sz D i k) (sz D i (k+1))
        · obtain ⟨k', a', m'⟩ := hy
          refine ⟨sz D i k', ?_, endy k' a' m'⟩
          by_contra c; push_neg at c
          exact hx ⟨k', a', by linarith, xy.trans m'.2⟩
        · exact ⟨x, by simp, by rw [wf_off hy, norm_zero]; linarith⟩
    exact (norm_sub_le _ _).trans (by linarith)
  rcases le_total x y with l | l
  · rw [abs_of_nonneg (by linarith)]; exact key x y l
  · rw [abs_of_nonpos (by linarith), norm_sub_rev]; linarith [key y x l]

variable (K) in
omit V G hn h in
/-- the straightening at time `t` -/
noncomputable def str (D : K.Division) (v : E3) (t : ℝ) (i : Fin n) (r : ℝ) : E3 := K.γ i r + t • wf K D v i r

theorem View.str_cont (i : Fin n) : Continuous fun q : ℝ × ℝ => str K D v q.1 i q.2 := by
  have : Continuous (wf K D v i) := by
    have : LipschitzWith 1 (wf K D v i) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul]; exact V.wf_lip G hn h i y x
    exact this.continuous
  unfold str
  exact ((K.γ_cont i).comp continuous_snd).add (continuous_fst.smul (this.comp continuous_snd))

theorem View.str_per (t : ℝ) (i : Fin n) (r : ℝ) : str K D v t i (r + K.ℓ i) = str K D v t i r := by
  unfold str; rw [K.periodic i, V.wf_per G hn h]

theorem View.str_height (t : ℝ) (i : Fin n) (r : ℝ) : ⟪str K D v t i r, v⟫ = ⟪K.γ i r, v⟫ := by
  have : ⟪wf K D v i r, v⟫ = 0 := by
    by_cases H : ∃ k, az D i k = true ∧ r ∈ Icc (sz D i k) (sz D i (k+1))
    · obtain ⟨k, a, m⟩ := H
      rw [V.wf_arc G hn h a m, real_inner_comm]; exact toLine_horizontal V.F.nv i _ r
    · rw [wf_off H, inner_zero_left]
  unfold str; rw [inner_add_left, real_inner_smul_left, this, mul_zero, add_zero]

/-- the height is strictly monotone on an arc -/
theorem View.height_inj {i : Fin n} {k : ℤ} (a : az D i k = true) {x y : ℝ} (mx : x ∈ Icc (sz D i k) (sz D i (k+1)))
    (my : y ∈ Icc (sz D i k) (sz D i (k+1))) (e : ⟪K.γ i x, v⟫ = ⟪K.γ i y, v⟫) : x = y := by
  have S := az_short G (hn i) h a
  obtain ⟨l, hl⟩ := S.vert
  have mo := K.arc_strictMono i _ _ S.lt S.len
  refine mo.injOn mx my ?_
  beta_reduce
  rw [hl, real_inner_smul_right, real_inner_smul_right, e]

theorem View.arcs_apart {i j : Fin n} {k k' : ℤ} {x y : ℝ} (a : az D i k = true) (a' : az D j k' = true) (mx : x ∈ Icc (sz D i k) (sz D i (k+1)))
    (my : y ∈ Icc (sz D j k') (sz D j (k'+1))) (e : K.γ i x = K.γ j y) : i = j ∧ ∃ m : ℤ, k' = k + m * D.n i := by
  obtain ⟨rfl, m, hm⟩ := K.simple _ _ _ _ e
  subst hm
  have := (arc_mul G hn (i := i) (k := k) (r := x) m).2 ⟨a, mx⟩
  exact ⟨rfl, m, V.one_arc G hn h a' this.1 my this.2⟩

theorem View.str_simple {t : ℝ} (ht : t ∈ I01) (i j : Fin n) (x y : ℝ) (e : str K D v t i x = str K D v t j y) :
    i = j ∧ ∃ m : ℤ, y = x + m * K.ℓ i := by
  have hv := V.F.nv
  have eh : ⟪K.γ i x, v⟫ = ⟪K.γ j y, v⟫ := by rw [← V.str_height G hn h t, ← V.str_height G hn h t, e]
  have dsc : ∀ {i k x}, az D i k = true → x ∈ Icc (sz D i k) (sz D i (k+1)) → str K D v t i x ∈ K.disc v i (sz D i k) (sz D i (k+1)) :=
    fun a m => ⟨_, m, t, ht, by unfold str; rw [V.wf_arc G hn h a m]⟩
  -- an arc and a point outside all arcs
  have mixed : ∀ {i j x y k}, az D i k = true → x ∈ Icc (sz D i k) (sz D i (k+1)) → (¬∃ k, az D j k = true ∧ y ∈ Icc (sz D j k) (sz D j (k+1))) →
      str K D v t i x = str K D v t j y → False := by
    intro i j x y k a m H e
    have q := dsc a m
    rw [e] at q
    have : str K D v t j y = K.γ j y := by unfold str; rw [wf_off H, smul_zero, add_zero]
    rw [this] at q
    obtain ⟨r, hr, er⟩ := K.disc_inter_link hv (az_short G (hn i) h a) j y q
    obtain ⟨rfl, l, hl⟩ := K.simple _ _ _ _ er
    subst hl
    refine H ⟨k + (-l:ℤ) * D.n j, ?_⟩
    have := (arc_mul G hn (i := j) (k := k) (r := y + l * K.ℓ j) (-l)).2 ⟨a, hr⟩
    simpa using this
  by_cases hx : ∃ k, az D i k = true ∧ x ∈ Icc (sz D i k) (sz D i (k+1))
  · obtain ⟨k, a, mx⟩ := hx
    by_cases hy : ∃ k, az D j k = true ∧ y ∈ Icc (sz D j k) (sz D j (k+1))
    · obtain ⟨k', a', my⟩ := hy
      by_cases same : i = j ∧ ∃ m : ℤ, k' = k + m * D.n i
      · obtain ⟨rfl, m, rfl⟩ := same
        refine ⟨rfl, m, ?_⟩
        have back := (arc_mul G hn (i := i) (k := k) (r := y - m * K.ℓ i) m).1 (by rw [sub_add_cancel]; exact ⟨a', my⟩)
        have p : K.γ i (y - m * K.ℓ i) = K.γ i y := by
          have := K.γ_shift i (y - m * K.ℓ i) m; rw [sub_add_cancel] at this; exact this.symm
        have := V.height_inj G hn h a mx back.2 (by rw [p]; exact eh)
        linarith
      · exfalso
        have q := dsc a mx
        have q' := dsc a' my
        rw [← e] at q'
        have S := az_short G (hn i) h a
        have S' := az_short G (hn j) h a'
        obtain ⟨r, r', hr, hr', e1, e2⟩ := K.disc_inter_disc hv S S'
          (fun r hr r' hr' e => absurd (V.arcs_apart G hn h a a' hr hr' e) same) _ q q'
        refine same (V.arcs_apart G hn h a a' (x := r) (y := r') ?_ ?_ (e1.symm.trans e2))
        · rcases hr with e | e <;> rw [e]
          · exact ⟨le_rfl, S.lt.le⟩
          · exact ⟨S.lt.le, le_rfl⟩
        · rcases hr' with e | e <;> rw [e]
          · exact ⟨le_rfl, S'.lt.le⟩
          · exact ⟨S'.lt.le, le_rfl⟩
    · exact (mixed a mx hy e).elim
  · by_cases hy : ∃ k, az D j k = true ∧ y ∈ Icc (sz D j k) (sz D j (k+1))
    · obtain ⟨k', a', my⟩ := hy
      exact (mixed a' my hx e.symm).elim
    · unfold str at e
      rw [wf_off hx, wf_off hy, smul_zero, add_zero, add_zero] at e
      exact K.simple _ _ _ _ e

omit V G hn h in
/-- growth in the direction `l` near a point where the tangent has a positive component -/
theorem grow (i : Fin n) (l : E3) (r0 : ℝ) (p : 0 < ⟪l, K.T i r0⟫) : ∃ c > 0, ∃ δ > 0, ∀ x y, r0 - δ < x → x ≤ y → y < r0 + δ →
    c * (y - x) ≤ ⟪l, K.γ i y - K.γ i x⟫ := by
  have cc : Continuous fun r => ⟪l, K.T i r⟫ := continuous_const.inner (K.cont i)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (cc.continuousAt.eventually_const_lt (show ⟪l, K.T i r0⟫/2 < ⟪l, K.T i r0⟫ by linarith))
  refine ⟨_, half_pos p, δ, δ0, fun x y a b c => ?_⟩
  have d : ∀ r, HasDerivAt (fun r => ⟪l, K.γ i r⟫ - ⟪l, K.T i r0⟫/2 * r) (⟪l, K.T i r⟫ - ⟪l, K.T i r0⟫/2) r := fun r => by
    have a := (hasDerivAt_const r l).inner ℝ (K.hasDeriv i r)
    have b := (hasDerivAt_id r).const_mul (⟪l, K.T i r0⟫/2)
    simpa using a.sub b
  have : MonotoneOn (fun r => ⟪l, K.γ i r⟫ - ⟪l, K.T i r0⟫/2 * r) (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => (d r).hasDerivWithinAt) fun r hr => ?_
    have hr' := interior_subset hr
    have := hδ (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2])
    linarith
  have := this ⟨le_rfl, b⟩ ⟨b, le_rfl⟩ b
  beta_reduce at this
  rw [inner_sub_right]; linarith

theorem View.str_loc (i : Fin n) (r0 : ℝ) : ∃ l : E3, ∃ c > 0, ∃ δ > 0, ∀ t ∈ I01, ∀ x y, r0 - δ < x → x ≤ y → y < r0 + δ →
    c * ‖str K D v t i y - str K D v t i x‖ ≤ ⟪l, str K D v t i y - str K D v t i x⟫ := by
  have mo := sz_mono G (hn i)
  by_cases H : ∃ k, az D i k = true ∧ r0 ∈ Icc (sz D i k) (sz D i (k+1))
  · obtain ⟨k, a, m⟩ := H
    have S := az_short G (hn i) h a
    obtain ⟨g, hg⟩ := S.vert
    have p := K.arc_up i _ _ r0 S.lt S.len m
    rw [hg, real_inner_comm] at p
    obtain ⟨c, c0, δ, δ0, H⟩ := grow (K := K) i _ r0 p
    refine ⟨g • v, c/2, half_pos c0, δ, δ0, fun t ht x y a b d => ?_⟩
    have e : ⟪g • v, str K D v t i y - str K D v t i x⟫ = ⟪g • v, K.γ i y - K.γ i x⟫ := by
      have q : ∀ r, ⟪v, str K D v t i r⟫ = ⟪v, K.γ i r⟫ := fun r => by
        rw [real_inner_comm, V.str_height G hn h, real_inner_comm]
      rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right, q, q]
    rw [e]
    have g1 := γ_lip (K := K) i x y
    have g2 := V.wf_lip G hn h i x y
    rw [abs_of_nonneg (by linarith)] at g1 g2
    have : ‖str K D v t i y - str K D v t i x‖ ≤ 2 * (y - x) := by
      have e : str K D v t i y - str K D v t i x = (K.γ i y - K.γ i x) + t • (wf K D v i y - wf K D v i x) := by unfold str; rw [smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.1, ht.2, norm_nonneg (wf K D v i y - wf K D v i x)]
    nlinarith [H x y a b d]
  · -- no arc near `r0`
    obtain ⟨k, k1, k2⟩ := sz_cover G (hn i) r0
    have ak : az D i k = false := by
      by_contra c; exact H ⟨k, by simpa using c, k1, k2.le⟩
    obtain ⟨j, j1, j2⟩ : ∃ j, sz D i j < r0 ∧ ∀ k', j ≤ k' → k' ≤ k → az D i k' = false := by
      rcases k1.lt_or_eq with l | l
      · exact ⟨k, l, fun k' a b => by rw [le_antisymm b a]; exact ak⟩
      · refine ⟨k-1, by rw [← l]; exact mo (by omega), fun k' a b => ?_⟩
        rcases (show k' = k ∨ k' = k-1 by omega) with e | e
        · rw [e]; exact ak
        · rw [e]; by_contra c
          exact H ⟨k-1, by simpa using c, by rw [← l]; exact (mo (by omega)).le, by rw [sub_add_cancel]; exact l.ge⟩
    have off : ∀ x, sz D i j < x → x < sz D i (k+1) → wf K D v i x = 0 := fun x a b => wf_off (by
      rintro ⟨k', c, m⟩
      have a1 := mo.lt_iff_lt.1 (a.trans_le m.2)
      have a2 := mo.lt_iff_lt.1 (m.1.trans_lt b)
      rw [j2 k' (by omega) (by omega)] at c; exact absurd c (by simp))
    obtain ⟨c, c0, δ, δ0, H⟩ := grow (K := K) i (K.T i r0) r0 (by rw [real_inner_self_eq_norm_sq, K.unit]; norm_num)
    set δ' := min δ (min (r0 - sz D i j) (sz D i (k+1) - r0)) with hδ'
    have d1 : δ' ≤ δ := min_le_left _ _
    have d2 : δ' ≤ r0 - sz D i j := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : δ' ≤ sz D i (k+1) - r0 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨K.T i r0, c, c0, δ', lt_min δ0 (lt_min (by linarith) (by linarith)), fun t _ x y a b d => ?_⟩
    have ex : str K D v t i x = K.γ i x := by unfold str; rw [off x (by linarith) (by linarith), smul_zero, add_zero]
    have ey : str K D v t i y = K.γ i y := by unfold str; rw [off y (by linarith) (by linarith), smul_zero, add_zero]
    rw [ex, ey]
    have g1 := γ_lip (K := K) i x y
    rw [abs_of_nonneg (by linarith)] at g1
    nlinarith [H x y (by linarith) b (by linarith)]

/-- **The straightening is regular**, for every monotone parametrisation. -/
theorem View.str_regular (P : Fin n → ℕ) (hP : ∀ i, 0 < P i) (σ : Fin n → ℝ → ℝ) (cσ : ∀ i, Continuous (σ i)) (mσ : ∀ i, Monotone (σ i))
    (pσ : ∀ i x (m : ℤ), σ i (x + m * (P i : ℝ)) = σ i x + m * K.ℓ i) :
    RegularFamily (fun i => (P i : ℝ)) (fun t i x => str K D v t i (σ i x)) where
  pos i := by exact_mod_cast hP i
  cont i := Continuous.comp (g := fun q : ℝ × ℝ => str K D v q.1 i q.2) (V.str_cont G hn h i) (f := fun q : ℝ × ℝ => (q.1, σ i q.2))
    (continuous_fst.prodMk ((cσ i).comp continuous_snd))
  per t i x := by
    have := pσ i x 1
    simp only [Int.cast_one, one_mul] at this
    beta_reduce; rw [this, V.str_per G hn h]
  simple t ht i j x y e := by
    obtain ⟨rfl, m, hm⟩ := V.str_simple G hn h ht i j _ _ e
    refine ⟨rfl, -m, fun w hw => ?_⟩
    have e : σ i (y + ((-m : ℤ):ℝ) * P i) = σ i x := by rw [pσ, hm]; push_cast; ring
    have : σ i w = σ i x := by
      rcases mem_uIcc.1 hw with ⟨a, b⟩ | ⟨a, b⟩
      · exact le_antisymm ((mσ i b).trans e.le) (mσ i a)
      · exact le_antisymm (mσ i b) (e.ge.trans (mσ i a))
    beta_reduce; rw [this]
  loc t0 ht0 d _ i x0 x1 le hr := by
    have l0 := K.ℓ_pos i
    have rest : ∀ w ∈ Icc x0 x1, σ i w = σ i x0 := by
      intro w hw
      by_contra ne
      have up := mσ i hw.1
      obtain ⟨-, m, hm⟩ := V.str_simple G hn h ht0 i i _ _ (hr w hw).symm
      have m1 : 1 ≤ m := by
        by_contra c
        have : (m:ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
        exact ne (le_antisymm (by rw [hm]; nlinarith) up)
      have m1' : (1:ℝ) ≤ m := by exact_mod_cast m1
      obtain ⟨w', hw', e⟩ := intermediate_value_Icc hw.1 (cσ i).continuousOn (show σ i x0 + K.ℓ i / 2 ∈ Icc (σ i x0) (σ i w) from
        ⟨by linarith, by rw [hm]; nlinarith⟩)
      obtain ⟨-, m', hm'⟩ := V.str_simple G hn h ht0 i i _ _ (hr w' ⟨hw'.1, hw'.2.trans hw.2⟩).symm
      rw [e] at hm'
      have h2 : (2 * m' : ℝ) = 1 := by
        apply mul_right_cancel₀ l0.ne'; linarith
      have : 2 * m' = 1 := by exact_mod_cast h2
      omega
    obtain ⟨l, c, c0, δ, δ0, H⟩ := V.str_loc G hn h i (σ i x0)
    obtain ⟨δ', δ0', H'⟩ := Cells.near_rest (cσ i) le rest δ δ0
    refine ⟨l, c, c0, δ', δ0', fun t ht _ _ x y a b d => ?_⟩
    have hx := abs_lt.1 (H' x a (b.trans_lt d))
    have hy := abs_lt.1 (H' y (a.trans_le b) d)
    exact H t ht _ _ (by linarith [hx.1]) (mσ i b) (by linarith [hy.2])
end
end ThickLink
end Ropelength
