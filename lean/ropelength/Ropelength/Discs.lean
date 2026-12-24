/- Lemma 3.4 of ropelength.tex: the discs between the short arcs and their vertical chords. -/
import Ropelength.Thick
open Real
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

namespace Ropelength
namespace ThickLink
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} (K : ThickLink E ι)

/-- On an arc shorter than `π` the coordinate along the chord increases strictly. -/
theorem arc_strictMono (i : ι) (a b : ℝ) (hab : a < b) (hπ : b - a < π) :
    StrictMonoOn (fun x => ⟪K.γ i x, K.γ i b - K.γ i a⟫) (Set.Icc a b) := by
  have hd : ∀ x, HasDerivAt (fun x => ⟪K.γ i x, K.γ i b - K.γ i a⟫) ⟪K.T i x, K.γ i b - K.γ i a⟫ x := fun x => by
    simpa using (K.hasDeriv i x).inner ℝ (hasDerivAt_const x (K.γ i b - K.γ i a))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((K.γ_cont i).inner continuous_const).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  exact K.arc_up i a b x hab hπ ⟨hx.1.le, hx.2.le⟩

/-- The arc of component `i` over `[a, b]` is short for the vertical direction `v`:
it is shorter than `π` and its ends lie on one vertical line. -/
structure IsShort (v : E) (i : ι) (a b : ℝ) : Prop where
  lt : a < b
  len : b - a < π
  vert : ∃ h : ℝ, K.γ i b - K.γ i a = h • v

/-- The horizontal vector from the point at `r` to the vertical line through the point at `a`. -/
noncomputable def toLine (v : E) (i : ι) (a r : ℝ) : E :=
  ⟪K.γ i r - K.γ i a, v⟫ • v - (K.γ i r - K.γ i a)

/-- The disc `D`: all horizontal segments from points of the arc to the vertical line. -/
def disc (v : E) (i : ι) (a b : ℝ) : Set E :=
  {q | ∃ r ∈ Set.Icc a b, ∃ l ∈ Set.Icc (0:ℝ) 1, q = K.γ i r + l • K.toLine v i a r}

variable {K} {v : E}

theorem toLine_horizontal (hv : ‖v‖ = 1) (i : ι) (a r : ℝ) : ⟪v, K.toLine v i a r⟫ = 0 := by
  unfold toLine
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, real_inner_comm]; ring

/-- The two ends of a short arc have the same coordinate in every horizontal direction. -/
theorem IsShort.ends {i : ι} {a b : ℝ} (h : K.IsShort v i a b) (c : E) (hc : ⟪v, c⟫ = 0) :
    ⟪K.γ i b, c⟫ = ⟪K.γ i a, c⟫ := by
  obtain ⟨t, ht⟩ := h.vert
  have : ⟪K.γ i b - K.γ i a, c⟫ = 0 := by rw [ht, real_inner_smul_left, hc, mul_zero]
  rw [inner_sub_left] at this; linarith

/-- The end of the horizontal segment is on the vertical line. -/
theorem foot (i : ι) (a r : ℝ) (c : E) (hc : ⟪v, c⟫ = 0) :
    ⟪K.γ i r + K.toLine v i a r, c⟫ = ⟪K.γ i a, c⟫ := by
  unfold toLine
  rw [show K.γ i r + (⟪K.γ i r - K.γ i a, v⟫ • v - (K.γ i r - K.γ i a)) = ⟪K.γ i r - K.γ i a, v⟫ • v + K.γ i a by abel,
    inner_add_left, real_inner_smul_left, hc]; ring

theorem IsShort.toLine_lt_one (hv : ‖v‖ = 1) {i : ι} {a b : ℝ} (h : K.IsShort v i a b) {r : ℝ} (hr : r ∈ Set.Icc a b) :
    ‖K.toLine v i a r‖ < 1 := by
  set w := K.toLine v i a r with hw
  by_cases h0 : w = 0
  · rw [h0, norm_zero]; exact one_pos
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  set e : E := (-(‖w‖)⁻¹) • w with he
  have hvw : ⟪v, w⟫ = 0 := toLine_horizontal hv i a r
  have hve : ⟪v, e⟫ = 0 := by rw [he, real_inner_smul_right, hvw, mul_zero]
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := K.width i a b h.lt h.len e he1 (by
    obtain ⟨t, ht⟩ := h.vert
    rw [ht, real_inner_smul_left, hve, mul_zero]) r hr
  have e2 : K.γ i r - K.γ i a = ⟪K.γ i r - K.γ i a, v⟫ • v - w := by rw [hw, toLine]; abel
  rw [e2, inner_sub_left, real_inner_smul_left, hve, he, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  field_simp at this
  linarith

theorem toLine_end {i : ι} {a b : ℝ} (hv : ‖v‖ = 1) (h : K.IsShort v i a b) {r : ℝ} (hr : r = a ∨ r = b) :
    K.toLine v i a r = 0 := by
  rcases hr with rfl | rfl
  · simp [toLine]
  · obtain ⟨t, ht⟩ := h.vert
    unfold toLine
    rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp

/-- Lemma 3.4, first claim: a disc meets the link only in its own arc. -/
theorem disc_inter_link (hv : ‖v‖ = 1) {i : ι} {a b : ℝ} (h : K.IsShort v i a b) (j : ι) (s : ℝ)
    (hq : K.γ j s ∈ K.disc v i a b) : ∃ r ∈ Set.Icc a b, K.γ j s = K.γ i r := by
  obtain ⟨r, hr, l, hl, hq⟩ := hq
  set w := K.toLine v i a r with hw
  have hvw : ⟪v, w⟫ = 0 := toLine_horizontal hv i a r
  have hw1 : ‖w‖ < 1 := h.toLine_lt_one hv hr
  have hc : K.γ j s - K.γ i r = l • w := by rw [hq]; abel
  have hn : ‖K.γ j s - K.γ i r‖ < 2 := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl.1]
    nlinarith [hl.1, hl.2, norm_nonneg w]
  obtain ⟨rfl, n, hs⟩ := K.near i j r s hn
  rw [abs_lt] at hs
  set s' := s + n * K.ℓ i with hs'
  have hss : K.γ i s' = K.γ i s := K.γ_shift i s n
  have hvc : ⟪v, l • w⟫ = 0 := by rw [real_inner_smul_right, hvw, mul_zero]
  have hfoot := foot (K := K) i a r (l • w) hvc
  have hq2 : ⟪K.γ i s, l • w⟫ ≤ ⟪K.γ i a, l • w⟫ := by
    rw [← hfoot, hq, inner_add_left, inner_add_left]
    have : ⟪l • w, l • w⟫ ≤ ⟪w, l • w⟫ := by
      rw [real_inner_smul_left]
      have : 0 ≤ ⟪w, l • w⟫ := by rw [real_inner_smul_right]; exact mul_nonneg hl.1 real_inner_self_nonneg
      nlinarith [hl.2]
    linarith
  have hends := h.ends (l • w) hvc
  by_cases c1 : b < s'
  · exfalso
    have m := K.arc_strictMono i r s' (by linarith [hr.2]) (by linarith) ⟨hr.2, c1.le⟩ ⟨by linarith [hr.2], le_rfl⟩ c1
    simp only [hss, hc] at m
    linarith
  by_cases c2 : s' < a
  · exfalso
    have m := K.arc_strictMono i s' r (by linarith [hr.1]) (by linarith) ⟨le_rfl, by linarith [hr.1]⟩ ⟨c2.le, hr.1⟩ c2
    simp only [hss, ← neg_sub (K.γ i s) (K.γ i r), hc, inner_neg_right] at m
    linarith
  exact ⟨s', ⟨not_lt.1 c2, not_lt.1 c1⟩, hss.symm⟩

theorem IsShort.shift {i : ι} {a b : ℝ} (h : K.IsShort v i a b) (n : ℤ) :
    K.IsShort v i (a + n * K.ℓ i) (b + n * K.ℓ i) :=
  ⟨by linarith [h.lt], by linarith [h.len], by simpa [K.γ_shift] using h.vert⟩

/-- The heart of the second claim: two arcs on one component, the second one later. -/
theorem no_common (hv : ‖v‖ = 1) {i : ι} {a b a' b' : ℝ} (h : K.IsShort v i a b) (h' : K.IsShort v i a' b')
    (hba : b ≤ a') {r r' : ℝ} (hr : r ∈ Set.Icc a b) (hr' : r' ∈ Set.Icc a' b') (hrr : r < r') (hπ : r' - r < π)
    {l l' : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1) (hl' : l' ∈ Set.Icc (0:ℝ) 1)
    (hq : K.γ i r + l • K.toLine v i a r = K.γ i r' + l' • K.toLine v i a' r') : False := by
  set c := K.γ i r' - K.γ i r with hc
  have hvc : ⟪v, c⟫ = 0 := by
    have : c = l • K.toLine v i a r - l' • K.toLine v i a' r' := by
      rw [hc, sub_eq_sub_iff_add_eq_add, ← hq]; abel
    rw [this, inner_sub_right, real_inner_smul_right, real_inner_smul_right, toLine_horizontal hv, toLine_horizontal hv]; ring
  have m := K.arc_strictMono i r r' hrr hπ
  have m1 : ⟪K.γ i r, c⟫ ≤ ⟪K.γ i b, c⟫ := m.monotoneOn ⟨le_rfl, hrr.le⟩ ⟨hr.2, hba.trans hr'.1⟩ hr.2
  have m2 : ⟪K.γ i a', c⟫ ≤ ⟪K.γ i r', c⟫ := m.monotoneOn ⟨hr.2.trans hba, hr'.1⟩ ⟨hrr.le, le_rfl⟩ hr'.1
  have f1 := foot (K := K) i a r c hvc
  have f2 := foot (K := K) i a' r' c hvc
  have e1 := h.ends c hvc
  have hq' := congrArg (fun x => ⟪x, c⟫) hq
  simp only [inner_add_left, real_inner_smul_left] at hq' f1 f2
  have q1 : ⟪K.γ i r, c⟫ + l * ⟪K.toLine v i a r, c⟫ ≤ ⟪K.γ i b, c⟫ := by nlinarith [hl.1, hl.2]
  have q2 : ⟪K.γ i a', c⟫ ≤ ⟪K.γ i r', c⟫ + l' * ⟪K.toLine v i a' r', c⟫ := by nlinarith [hl'.1, hl'.2]
  have hba' : b = a' := by
    refine le_antisymm hba (not_lt.1 fun hlt => ?_)
    have : ⟪K.γ i b, c⟫ < ⟪K.γ i a', c⟫ := m ⟨hr.2, hba.trans hr'.1⟩ ⟨hr.2.trans hba, hr'.1⟩ hlt
    linarith
  subst hba'
  obtain ⟨t, ht⟩ := h.vert
  obtain ⟨t', ht'⟩ := h'.vert
  have u1 := K.arc_up i a b b h.lt h.len ⟨h.lt.le, le_rfl⟩
  have u2 := K.arc_up i b b' b h'.lt h'.len ⟨le_rfl, h'.lt.le⟩
  rw [ht, real_inner_smul_right] at u1
  rw [ht', real_inner_smul_right] at u2
  have g1 := (K.arc_strictMono i a b h.lt h.len).monotoneOn hr ⟨h.lt.le, le_rfl⟩ hr.2
  have g2 := (K.arc_strictMono i b b' h'.lt h'.len).monotoneOn ⟨le_rfl, h'.lt.le⟩ hr' hr'.1
  simp only [ht, ht', real_inner_smul_right] at g1 g2
  have hh : ⟪K.γ i r', v⟫ = ⟪K.γ i r, v⟫ := by
    have := hvc; rw [real_inner_comm, hc, inner_sub_left] at this; linarith
  rw [hh] at g2
  have hbr : ⟪K.γ i b, v⟫ = ⟪K.γ i r, v⟫ := by
    rcases lt_trichotomy t 0 with s | s | s
    · have : ⟪K.T i b, v⟫ < 0 := by by_contra hn; push_neg at hn; nlinarith
      have : t' < 0 := by by_contra hn; push_neg at hn; nlinarith
      nlinarith
    · rw [s, zero_mul] at u1; exact absurd u1 (lt_irrefl _)
    · have : 0 < ⟪K.T i b, v⟫ := by by_contra hn; push_neg at hn; nlinarith
      have : 0 < t' := by by_contra hn; push_neg at hn; nlinarith
      nlinarith
  have k1 : r = b := by
    refine (K.arc_strictMono i a b h.lt h.len).injOn hr ⟨h.lt.le, le_rfl⟩ ?_
    simp only [ht, real_inner_smul_right, hbr]
  have k2 : b = r' := by
    refine (K.arc_strictMono i b b' h'.lt h'.len).injOn ⟨le_rfl, h'.lt.le⟩ hr' ?_
    simp only [ht', real_inner_smul_right, hbr, hh]
  linarith

/-- Lemma 3.4, second claim: if two short arcs have at most end points in common, so have their discs. -/
theorem disc_inter_disc (hv : ‖v‖ = 1) {i j : ι} {a b a' b' : ℝ} (h : K.IsShort v i a b) (h' : K.IsShort v j a' b')
    (hend : ∀ r ∈ Set.Icc a b, ∀ r' ∈ Set.Icc a' b', K.γ i r = K.γ j r' → (r = a ∨ r = b) ∧ (r' = a' ∨ r' = b'))
    (q : E) (hq : q ∈ K.disc v i a b) (hq' : q ∈ K.disc v j a' b') :
    ∃ r r', (r = a ∨ r = b) ∧ (r' = a' ∨ r' = b') ∧ q = K.γ i r ∧ q = K.γ j r' := by
  obtain ⟨r, hr, l, hl, e⟩ := hq
  obtain ⟨r', hr', l', hl', e'⟩ := hq'
  by_cases hs : K.γ i r = K.γ j r'
  · obtain ⟨c, c'⟩ := hend r hr r' hr' hs
    have q1 : q = K.γ i r := by rw [e, toLine_end hv h c, smul_zero, add_zero]
    exact ⟨r, r', c, c', q1, q1.trans hs⟩
  exfalso
  have hn : ‖K.γ j r' - K.γ i r‖ < 2 := by
    have : K.γ j r' - K.γ i r = l • K.toLine v i a r - l' • K.toLine v j a' r' := by
      rw [sub_eq_sub_iff_add_eq_add, ← e', e]; abel
    rw [this]
    have n1 := h.toLine_lt_one hv hr
    have n2 := h'.toLine_lt_one hv hr'
    have := norm_sub_le (l • K.toLine v i a r) (l' • K.toLine v j a' r')
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl.1, abs_of_nonneg hl'.1] at this
    nlinarith [hl.1, hl.2, hl'.1, hl'.2, norm_nonneg (K.toLine v i a r), norm_nonneg (K.toLine v j a' r')]
  obtain ⟨rfl, n, hd⟩ := K.near i j r r' hn
  rw [abs_lt] at hd
  have H' := h'.shift n
  set N := (n:ℝ) * K.ℓ i with hN
  have hline : K.toLine v i (a' + N) (r' + N) = K.toLine v i a' r' := by
    unfold toLine; rw [hN, K.γ_shift, K.γ_shift]
  have hpt : K.γ i (r' + N) = K.γ i r' := K.γ_shift i r' n
  have hR' : r' + N ∈ Set.Icc (a' + N) (b' + N) := ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  have hne : r ≠ r' + N := fun hh => hs (by rw [hh, hpt])
  have hE : K.γ i r + l • K.toLine v i a r = K.γ i (r' + N) + l' • K.toLine v i (a' + N) (r' + N) := by
    rw [hline, hpt, ← e, ← e']
  -- the parameter intervals have no common interior point
  have hov : ∀ x, a < x → x < b → a' + N < x → x < b' + N → False := fun x x1 x2 x3 x4 => by
    have := (hend x ⟨x1.le, x2.le⟩ (x - N) ⟨by linarith, by linarith⟩ (by
      have := K.γ_shift i (x - N) n; rw [← hN, sub_add_cancel] at this; exact this)).1
    rcases this with h | h <;> linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hba : b ≤ a' + N := by
      by_contra hc; push_neg at hc
      obtain ⟨x, x1, x2⟩ := exists_between (show max a (a' + N) < min b (b' + N) from
        max_lt (lt_min h.lt (by linarith [hr.1, hR'.2])) (lt_min hc H'.lt))
      rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
      exact hov x x1.1 x2.1 x1.2 x2.2
    exact no_common hv h H' hba hr hR' hlt (by linarith) hl hl' hE
  · have hba : b' + N ≤ a := by
      by_contra hc; push_neg at hc
      obtain ⟨x, x1, x2⟩ := exists_between (show max a (a' + N) < min b (b' + N) from
        max_lt (lt_min h.lt hc) (lt_min (by linarith [hr.2, hR'.1]) H'.lt))
      rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
      exact hov x x1.1 x2.1 x1.2 x2.2
    exact no_common hv H' h hba hR' hr hlt (by linarith) hl' hl hE.symm
end ThickLink
end Ropelength
