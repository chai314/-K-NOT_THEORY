/- Good directions along a lift, and the angle between its two normals. -/
import Ropelength.Push
import Ropelength.Turns
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength
namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s) {e1 e2 v : E3}

/-- near a rest of the lift: a direction orthogonal to the normal in which the lift moves forward -/
theorem loc_a (F : Frame e1 e2 v) (i : Fin n) (x0 x1 : ℝ) (le : x0 ≤ x1) (hr : ∀ w ∈ Icc x0 x1, D.fam e1 e2 v 1 i w = D.fam e1 e2 v 1 i x0) :
    (∀ w ∈ Icc x0 x1, D.a i w = D.a i x0) ∧ ∃ l : E3, ⟪l, D.nor e1 e2 v i x0⟫ = 0 ∧ ∃ c > 0, ∃ δ > 0, ∀ x y, x0 - δ < x → x ≤ y → y < x1 + δ →
      c * ‖D.fam e1 e2 v 1 i y - D.fam e1 e2 v 1 i x‖ ≤ ⟪l, D.fam e1 e2 v 1 i y - D.fam e1 e2 v 1 i x⟫ := by
  have hc : ∀ w ∈ Icc x0 x1, D.c i w = D.c i x0 := fun w hw => (F.pt_inj (hr w hw)).1
  have hh : ∀ w ∈ Icc x0 x1, D.ht 1 i w = D.ht 1 i x0 := fun w hw => (F.pt_inj (hr w hw)).2
  have ra := (D.rest_ab i hc hh).2 (Or.inr rfl)
  refine ⟨ra, ?_⟩
  obtain ⟨σ, hσ, δ1, δ10, sg⟩ := D.same_sign i x0 x1 1 1 (Or.inl rfl) hc
  obtain ⟨δ2, δ20, nb⟩ := near_rest (D.cont_a i) le ra (1/4) (by norm_num)
  have κ0 : 0 < cos (π * (1/4:ℝ)) := cos_pos_low (by norm_num) (by norm_num)
  set κ := cos (π * (1/4:ℝ)) with hκ
  set δ := min (δ1/2) δ2 with hδ
  have d1 : δ ≤ δ1/2 := min_le_left _ _
  have d2 : δ ≤ δ2 := min_le_right _ _
  have near : ∀ x, x0 - δ < x → x < x1 + δ → |D.a i x - D.a i x0| ≤ 1/4 := fun x a b => (nb x (by linarith) (by linarith)).le
  have M0 := D.M0
  set N := M / κ with hN
  have N0 : 0 ≤ N := div_nonneg M0 κ0.le
  have o1 : (1:ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
  refine ⟨pt e1 e2 v ((2 * N + κ⁻¹ : ℝ) * dir (D.a i x0)) σ, ?_, 1/2, by norm_num, δ, by positivity, fun x y a b c => ?_⟩
  · unfold nor; rw [F.inner_pt, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re, Complex.I_mul_im]; ring
  have I1 := D.shadow_inc i (D.a i x0) (1/4) x y (by norm_num) κ0.le (fun w hw _ => near w (a.trans_le hw.1) (hw.2.trans_lt c)) le_rfl b le_rfl
  have I2 := D.height_inc i (D.a i x0) (1/4) σ x y (by norm_num) κ0 (fun w hw _ => near w (a.trans_le hw.1) (hw.2.trans_lt c)) hσ o1
    (fun m hv l1 l2 => sg m hv (by linarith) (by linarith) 1 (by simp) (by simpa using δ10)) le_rfl b le_rfl
  unfold fam
  rw [pt_sub, F.inner_pt]
  set Δ := D.c i y - D.c i x
  set g := D.ht 1 i y - D.ht 1 i x
  set p := dot Δ (dir (D.a i x0)) with hp
  have nΔ : κ * ‖Δ‖ ≤ p := by
    by_cases z : Δ = 0
    · rw [hp, z]; simp [dot]
    have n0 := norm_pos_iff.2 z
    have := I1 ((‖Δ‖⁻¹ : ℝ) * Δ) (by rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
    refine le_trans (le_of_eq ?_) this
    rw [dot_smul_right, dot_self, pow_two, inv_mul_cancel_left₀ n0.ne']
  have nΔ' : ‖Δ‖ ≤ κ⁻¹ * p := by rw [inv_mul_eq_div, le_div_iff₀ κ0]; linarith
  have p0 : 0 ≤ p := (mul_nonneg κ0.le (norm_nonneg Δ)).trans nΔ
  have Np : 0 ≤ N * p := mul_nonneg N0 p0
  have ng : |g| ≤ σ * g + 2 * (N * p) := by
    rcases hσ with e | e <;> rw [e] at I2 ⊢ <;> rw [abs_le] <;> constructor <;> linarith
  have tri : ‖pt e1 e2 v Δ g‖ ≤ ‖Δ‖ + |g| := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [F.norm_pt]; nlinarith [norm_nonneg Δ, abs_nonneg g, sq_abs g, mul_nonneg (norm_nonneg Δ) (abs_nonneg g)]
  have inn : ((2 * N + κ⁻¹ : ℝ) * dir (D.a i x0) : ℂ).re * Δ.re + ((2 * N + κ⁻¹ : ℝ) * dir (D.a i x0) : ℂ).im * Δ.im = 2 * (N * p) + κ⁻¹ * p := by
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hp]; unfold dot; ring
  rw [inn]
  have := norm_nonneg Δ
  linarith

/-- the longest rest to the right of `x` -/
theorem rest_end {g : ℝ → E3} (cg : Continuous g) {x y : ℝ} (xy : x ≤ y) (ne : g y ≠ g x) :
    ∃ x1, x ≤ x1 ∧ (∀ w ∈ Icc x x1, g w = g x) ∧ ∀ δ > 0, ∃ p, x < p ∧ p < x1 + δ ∧ g p ≠ g x := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ r, r ∈ S ↔ x ≤ r ∧ ∀ w ∈ Icc x r, g w = g x := ⟨{r | x ≤ r ∧ ∀ w ∈ Icc x r, g w = g x}, fun r => Iff.rfl⟩
  have bd : ∀ r ∈ S, r ≤ y := fun r hr => by
    by_contra k; push_neg at k; exact ne (((hS r).1 hr).2 y ⟨xy, k.le⟩)
  have hx : x ∈ S := (hS x).2 ⟨le_rfl, fun w hw => by rw [le_antisymm hw.2 hw.1]⟩
  have B : BddAbove S := ⟨y, bd⟩
  obtain ⟨z, hz⟩ : ∃ z, z = sSup S := ⟨_, rfl⟩
  have x1 : x ≤ z := hz ▸ le_csSup B hx
  have on : ∀ w, x ≤ w → w < z → g w = g x := fun w h1 h2 => by
    obtain ⟨r, hr, h⟩ := exists_lt_of_lt_csSup ⟨x, hx⟩ (hz ▸ h2)
    exact ((hS r).1 hr).2 w ⟨h1, h.le⟩
  have onz : g z = g x := by
    rcases x1.eq_or_lt with e | l
    · rw [← e]
    · refine tendsto_nhds_unique ((cg.tendsto z).mono_left (nhdsWithin_le_nhds (s := Iio z))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT l] with w hw using (on w hw.1.le hw.2).symm
  have onc : ∀ w ∈ Icc x z, g w = g x := fun w hw => by
    rcases hw.2.eq_or_lt with e | l
    · rw [e]; exact onz
    · exact on w hw.1 l
  refine ⟨z, x1, onc, fun δ δ0 => ?_⟩
  by_contra k; push_neg at k
  have : z + δ/2 ∈ S := (hS _).2 ⟨by linarith, fun w hw => by
    rcases le_or_gt w z with h | h
    · exact onc w ⟨hw.1, h⟩
    · exact k w (x1.trans_lt h) (by linarith [hw.2])⟩
  have := le_csSup B this
  rw [← hz] at this; linarith

/-- a good direction is nonzero, unless the curve is constant -/
theorem good_ne {g : ℝ → E3} (cg : Continuous g) {x y : ℝ} (xy : x ≤ y) (ne : g y ≠ g x) {l : E3} (h : Good g x l) : l ≠ 0 := fun l0 => by
  obtain ⟨c, c0, ρ, ρ0, k⟩ := h
  obtain ⟨x1, h1, h2, h3⟩ := rest_end cg xy ne
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (ev_near cg x1 (half_pos ρ0))
  obtain ⟨p, p1, p2, p3⟩ := h3 δ δ0
  have a : Near g (ρ/2) x x1 := fun r hr => by rw [uIcc_of_le h1] at hr; rw [h2 r hr, sub_self, norm_zero]; exact half_pos ρ0
  have b : Near g ρ x p := by
    rcases le_or_gt p x1 with q | q
    · exact absurd (h2 p ⟨p1.le, q⟩) p3
    · exact near_shift a (hδ (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith))
  have := k x p p1.le (fun r hr => by rw [uIcc_self, mem_singleton_iff] at hr; rw [hr, sub_self, norm_zero]; exact ρ0) b
  rw [l0, inner_zero_left] at this
  exact absurd this (not_le.2 (mul_pos c0 (norm_pos_iff.2 (sub_ne_zero.2 p3))))

theorem rest_start {g : ℝ → E3} (cg : Continuous g) {x y : ℝ} (xy : y ≤ x) (ne : g y ≠ g x) :
    ∃ x0, x0 ≤ x ∧ (∀ w ∈ Icc x0 x, g w = g x) ∧ ∀ δ > 0, ∃ p, p < x ∧ x0 - δ < p ∧ g p ≠ g x := by
  have c' : Continuous fun r : ℝ => g (-r) := cg.comp continuous_neg
  have ne' : (fun r : ℝ => g (-r)) (-y) ≠ (fun r : ℝ => g (-r)) (-x) := by beta_reduce; rw [neg_neg, neg_neg]; exact ne
  have xy' : -x ≤ -y := neg_le_neg xy
  obtain ⟨z, h1, h2, h3⟩ := rest_end c' xy' ne'
  beta_reduce at h2 h3
  rw [neg_neg] at h2 h3
  refine ⟨-z, by linarith, fun w hw => ?_, fun δ δ0 => ?_⟩
  · have := h2 (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩; rwa [neg_neg] at this
  · obtain ⟨p, a, b, c⟩ := h3 δ δ0
    exact ⟨-p, by linarith, by linarith, c⟩

theorem cont_one (i) : Continuous (D.fam e1 e2 v 1 i) :=
  Continuous.comp (g := fun q : ℝ × ℝ => D.fam e1 e2 v q.1 i q.2) (f := fun x : ℝ => ((1:ℝ), x)) (D.cont_fam i) (Continuous.prodMk_right (1:ℝ))

theorem nor_ne (F : Frame e1 e2 v) (i) (x) : D.nor e1 e2 v i x ≠ 0 := fun e => by
  have : D.nor e1 e2 v i x = pt e1 e2 v 0 0 := by rw [e]; simp [pt]
  exact mul_ne_zero Complex.I_ne_zero (dir_ne _) (F.pt_inj this).1

/-- **everywhere along the lift some good direction is orthogonal to the normal** -/
theorem good (F : Frame e1 e2 v) (i) (x : ℝ) : ∃ l, Good (D.fam e1 e2 v 1 i) x l ∧ ⟪l, D.nor e1 e2 v i x⟫ = 0 := by
  have cg : Continuous (D.fam e1 e2 v 1 i) := D.cont_one i
  have per := D.fam_per (e1 := e1) (e2 := e2) (v := v) 1 i
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  by_cases c : ∃ y, D.fam e1 e2 v 1 i y ≠ D.fam e1 e2 v 1 i x
  · obtain ⟨y, hy⟩ := c
    obtain ⟨k1, h1⟩ := exists_int_gt ((x - y) / D.P i)
    obtain ⟨k2, h2⟩ := exists_int_lt ((x - y) / D.P i)
    rw [div_lt_iff₀ P0] at h1; rw [lt_div_iff₀ P0] at h2
    obtain ⟨x1, a1, a2, a3⟩ := rest_end cg (x := x) (y := y + k1 * D.P i) (by linarith) (by rwa [per.int_mul k1 y])
    obtain ⟨x0, b1, b2, b3⟩ := rest_start cg (x := x) (y := y + k2 * D.P i) (by linarith) (by rwa [per.int_mul k2 y])
    have e0 := b2 x0 ⟨le_rfl, b1⟩
    obtain ⟨ra, l, o, c, c0, δ, δ0, H⟩ := D.loc_a F i x0 x1 (b1.trans a1) fun w hw => by
      rw [e0]
      rcases le_total w x with h | h
      · exact b2 w ⟨hw.1, h⟩
      · exact a2 w ⟨h, hw.2⟩
    obtain ⟨p2, u1, u2, u3⟩ := a3 δ δ0
    obtain ⟨p1, w1, w2, w3⟩ := b3 δ δ0
    refine ⟨l, good_of_block c0 w2 w1 w3 u2 u1 u3 H, ?_⟩
    rw [← o]; unfold nor; rw [ra x ⟨b1, a1⟩]
  · push_neg at c
    refine ⟨0, ⟨1, one_pos, 1, one_pos, fun u w _ _ _ => ?_⟩, inner_zero_left _⟩
    rw [c u, c w]; simp

/-- the angle `θ` from `nor` to `cno` at `x` -/
def Ang (e1 e2 v : E3) (i : Fin n) (x θ : ℝ) : Prop :=
  (sin θ = 0 ∧ D.cno e1 e2 v i x = cos θ • D.nor e1 e2 v i x) ∨
  ∃ (A B : ℝ) (T : ℝ → E3) (μ : E3) (r : ℝ), x ∈ Ioo A B ∧ (∀ y ∈ Ioo A B, HasDerivAt (D.fam e1 e2 v 1 i) (T y) y) ∧ ContinuousAt T x ∧
    0 < det3 (T x) (D.nor e1 e2 v i x) μ ∧ D.cno e1 e2 v i x = cos θ • D.nor e1 e2 v i x + sin θ • μ + r • T x

theorem cell_ang (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) (i) (m : ℤ) : ∃ N : ℤ, |(N:ℝ)| = |D.X i m| ∧ ∀ θ, sin θ = 0 → D.cno e1 e2 v i m = cos θ • D.nor e1 e2 v i m →
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (m:ℝ) (m+1)) ∧ ψ m = θ ∧ ψ (m+1) = θ + π * N ∧ D.cno e1 e2 v i (m+1) = cos (ψ (m+1)) • D.nor e1 e2 v i (m+1) ∧ ∀ x ∈ Icc (m:ℝ) (m+1), D.Ang e1 e2 v i x (ψ x) := by
  obtain ⟨N, hN, h⟩ := D.cell_turn F hs i m
  refine ⟨N, hN, fun θ s0 hθ => ?_⟩
  rcases h with ⟨N0, h⟩ | ⟨T, μ, φ, cT, cμ, cφ, tot, st, en, sφ, h⟩
  · refine ⟨fun _ => θ, continuousOn_const, rfl, by rw [N0]; simp, ?_, fun x hx => Or.inl ⟨s0, ?_⟩⟩
    · obtain ⟨-, a, b⟩ := h (m+1) ⟨by linarith, le_rfl⟩
      rw [a, b, hθ]
    · obtain ⟨-, a, b⟩ := h x hx
      rw [a, b, hθ]
  · have ce : cos (φ m) = cos θ := by
      have := st.symm.trans hθ
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      exact sub_eq_zero.1 (this.resolve_right (D.nor_ne F i m))
    have c2 : cos (θ - φ m) = 1 := by
      rw [cos_sub, s0, zero_mul, add_zero, ce]
      have := sin_sq_add_cos_sq θ; rw [s0] at this; nlinarith
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 c2
    have hc : ∀ y, cos (φ y + (θ - φ m)) = cos (φ y) := fun y => by rw [← hk, cos_add_int_mul_two_pi]
    have hsn : ∀ y, sin (φ y + (θ - φ m)) = sin (φ y) := fun y => by rw [← hk, sin_add_int_mul_two_pi]
    have sN : sin (φ (m+1)) = 0 := by
      have : φ (m+1) = φ m + N * π := by linarith
      rw [this, sin_add, sφ, sin_int_mul_pi]; ring
    refine ⟨fun x => φ x + (θ - φ m), cφ.add continuousOn_const, by ring, by beta_reduce; linarith, by beta_reduce; rw [hc]; exact en, fun x hx => ?_⟩
    beta_reduce
    rcases hx.1.eq_or_lt with e | l
    · left; rw [hc, hsn, ← e]; exact ⟨sφ, st⟩
    rcases hx.2.eq_or_lt with e | l'
    · left; rw [hc, hsn, e]; exact ⟨sN, en⟩
    obtain ⟨-, d, r, hr⟩ := h x hx
    refine Or.inr ⟨m, m+1, T, μ x, r, ⟨l, l'⟩, fun y hy => (h y (Ioo_subset_Icc_self hy)).1.hasDerivAt (Icc_mem_nhds hy.1 hy.2), cT.continuousAt (Icc_mem_nhds l l'), d, ?_⟩
    rw [hc, hsn]; exact hr

/-- **the total angle**, on `k` cells -/
theorem exists_angle (i) (N : ℕ → ℤ) (cells : ∀ m : ℕ, ∀ θ, sin θ = 0 → D.cno e1 e2 v i m = cos θ • D.nor e1 e2 v i m →
      ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (m:ℝ) (m+1)) ∧ ψ m = θ ∧ ψ (m+1) = θ + π * N m ∧ D.cno e1 e2 v i (m+1) = cos (ψ (m+1)) • D.nor e1 e2 v i (m+1) ∧ ∀ x ∈ Icc (m:ℝ) (m+1), D.Ang e1 e2 v i x (ψ x))
    (θ0 : ℝ) (s0 : sin θ0 = 0) (h0 : D.cno e1 e2 v i 0 = cos θ0 • D.nor e1 e2 v i 0) (k : ℕ) :
    ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Icc 0 (k:ℝ)) ∧ Φ 0 = θ0 ∧ Φ k = θ0 + π * ∑ j ∈ Finset.range k, (N j : ℝ) ∧ sin (Φ k) = 0 ∧
      D.cno e1 e2 v i k = cos (Φ k) • D.nor e1 e2 v i k ∧ ∀ x ∈ Icc 0 (k:ℝ), D.Ang e1 e2 v i x (Φ x) := by
  induction k with
  | zero =>
    refine ⟨fun _ => θ0, continuousOn_const, rfl, by simp, s0, by simpa using h0, fun x hx => Or.inl ⟨s0, ?_⟩⟩
    have : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    rw [this]; exact h0
  | succ k ih =>
    obtain ⟨Φ, c, z, tot, sk, hk, A⟩ := ih
    obtain ⟨ψ, c', z', t', en, A'⟩ := cells k (Φ k) sk hk
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have sk' : sin (ψ (k+1)) = 0 := by rw [t', sin_add, sk, mul_comm π, sin_int_mul_pi]; ring
    refine ⟨fun x => if x ≤ k then Φ x else ψ x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast
      have : Icc (0:ℝ) (k+1) = Icc 0 (k:ℝ) ∪ Icc (k:ℝ) (k+1) := (Icc_union_Icc_eq_Icc k0 (by linarith)).symm
      rw [this]
      refine ContinuousOn.union_of_isClosed (c.congr fun x hx => if_pos hx.2) (c'.congr fun x hx => ?_) isClosed_Icc isClosed_Icc
      rcases hx.1.eq_or_lt with e | l
      · rw [← e, if_pos le_rfl, z']
      · exact if_neg (not_le.2 l)
    · beta_reduce; rw [if_pos k0, z]
    · beta_reduce; push_cast; rw [if_neg (by linarith), t', tot, Finset.sum_range_succ]; ring
    · beta_reduce; push_cast; rw [if_neg (by linarith)]; exact sk'
    · beta_reduce; push_cast; rw [if_neg (by linarith)]
      exact en
    · intro x hx
      beta_reduce
      split_ifs with h
      · exact A x ⟨hx.1, h⟩
      · push_neg at h; exact A' x ⟨h.le, by simpa using hx.2⟩
end Cells
end Ropelength
