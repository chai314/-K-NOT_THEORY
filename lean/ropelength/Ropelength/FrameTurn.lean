/- **Change of framing**, proved: the push-offs of a lift along its two normals have linking numbers that differ by the number of turns. -/
import Ropelength.Ramp
import Ropelength.TurnFamily
import Ropelength.Meridian
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength
namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s) {e1 e2 v : E3}

/-- a cell on which the normals turn against each other is vertical -/
theorem turn_vert (hs : s = 1 ∨ s = -1) (i) (m : ℤ) (hX : D.X i m ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc (m:ℝ) (m+1), D.c' i m x = 0 ∧ 0 < σ * D.h' i m x := by
  have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
  rcases D.lift_kind i m with k | ⟨β, β0, k⟩ | k
  · obtain ⟨-, q, hq⟩ := D.move i m k
    have a := hq m ⟨le_rfl, by linarith⟩
    have b := hq (m+1) ⟨by linarith, le_rfl⟩
    refine absurd ?_ hX
    unfold X
    have : s * ((D.h i (m+1) - D.h i m) - s * (D.a i (m+1) - D.a i m)) = 0 := by linear_combination b - a - (D.a i (m+1) - D.a i m) * ss
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at ss; norm_num at ss
    · exact e
  · rcases lt_or_gt_of_ne β0 with l | l
    · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
      obtain ⟨p, p0, a, b⟩ := k x hx
      exact ⟨a, by rw [b]; nlinarith⟩
    · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
      obtain ⟨p, p0, a, b⟩ := k x hx
      exact ⟨a, by rw [b]; nlinarith⟩
  · refine absurd ?_ hX
    obtain ⟨-, a, b⟩ := D.rest_const i m k (m+1) ⟨by linarith, le_rfl⟩
    unfold X; rw [a, b]; simp

theorem gauss_const {P Q : ℝ} {a b : ℝ → E3} (h : ∀ x, a x = a 0) : gauss P Q a b = 0 := by
  have e : a = fun _ => a 0 := funext h
  have d : deriv a = fun _ => 0 := by rw [e]; exact deriv_const' _
  unfold gauss
  simp [d, det3_coord]

/-- the ramp field gives a piecewise C¹ push-off -/
theorem ramp_C1 {P : ℕ} {m0 : ℕ} (hm : m0 < P) {W : ℤ} {C S : ℝ → ℝ}
    (hCS : ∀ x ∈ Icc 0 (P:ℝ), C x = cos (2 * π * W * ramp (m0 + 1/4) x) ∧ S x = sin (2 * π * W * ramp (m0 + 1/4) x)) {g ν w : ℝ → E3}
    (hg : ∀ m : ℤ, ContDiffOn ℝ 1 g (Icc (m:ℝ) (m+1))) (hν : ∀ m : ℤ, ContDiffOn ℝ 1 ν (Icc (m:ℝ) (m+1))) (hw : ∀ m : ℤ, ContDiffOn ℝ 1 w (Icc (m:ℝ) (m+1))) (ε : ℝ) :
    PieceC1 P (fun x => g x + ε • (C x • ν x + S x • w x)) := by
  refine ⟨4 * P, fun j => ((j:ℕ):ℝ) / 4, fun a b ab => ?_, by simp, fun j => ?_⟩
  · have : ((a:ℕ):ℝ) < ((b:ℕ):ℝ) := by exact_mod_cast ab
    beta_reduce; linarith
  simp only [Fin.coe_castSucc, Fin.val_succ]
  set r : ℕ := (j:ℕ) with hr
  have r1 : r < 4 * P := j.2
  have q1 : ((r / 4 : ℕ) : ℝ) ≤ r / 4 := Nat.cast_div_le
  have q2 : ((r:ℝ) + 1) / 4 ≤ ((r / 4 : ℕ) : ℝ) + 1 := by
    have : r + 1 ≤ 4 * (r / 4) + 4 := by omega
    have : (r:ℝ) + 1 ≤ 4 * ((r / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
    linarith
  have sub : Icc ((r:ℝ)/4) (((r + 1 : ℕ):ℝ)/4) ⊆ Icc (((r/4 : ℕ) : ℤ) : ℝ) (((r/4 : ℕ) : ℤ) + 1) := by
    push_cast; exact Icc_subset_Icc (by exact_mod_cast q1) (by exact_mod_cast q2)
  have R : ContDiffOn ℝ 1 (ramp (m0 + 1/4)) (Icc ((r:ℝ)/4) (((r + 1 : ℕ):ℝ)/4)) := by
    push_cast
    by_cases c1 : r + 1 ≤ 4 * m0 + 1
    · have : (r:ℝ) + 1 ≤ 4 * m0 + 1 := by exact_mod_cast c1
      exact (contDiffOn_const (c := (0:ℝ))).congr fun x hx => ramp_lo (by linarith [hx.2])
    by_cases c2 : 4 * m0 + 3 ≤ r
    · have : 4 * (m0:ℝ) + 3 ≤ r := by exact_mod_cast c2
      exact (contDiffOn_const (c := (1:ℝ))).congr fun x hx => ramp_hi (by linarith [hx.1])
    have a1 : 4 * (m0:ℝ) + 1 ≤ r := by exact_mod_cast (by omega : 4 * m0 + 1 ≤ r)
    have a2 : (r:ℝ) ≤ 4 * m0 + 2 := by exact_mod_cast (by omega : r ≤ 4 * m0 + 2)
    refine ContDiffOn.congr (f := fun x => 2 * (x - ((m0:ℝ) + 1/4))) (by fun_prop) fun x hx => ramp_mid ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have inP : ∀ x ∈ Icc ((r:ℝ)/4) (((r + 1 : ℕ):ℝ)/4), x ∈ Icc 0 (P:ℝ) := fun x hx => by
    have : ((r + 1 : ℕ):ℝ) ≤ 4 * P := by exact_mod_cast r1
    exact ⟨le_trans (by positivity) hx.1, by linarith [hx.2]⟩
  have cC : ContDiffOn ℝ 1 C (Icc ((r:ℝ)/4) (((r + 1 : ℕ):ℝ)/4)) := ((contDiffOn_const.mul R).cos).congr fun x hx => (hCS x (inP x hx)).1
  have cS : ContDiffOn ℝ 1 S (Icc ((r:ℝ)/4) (((r + 1 : ℕ):ℝ)/4)) := ((contDiffOn_const.mul R).sin).congr fun x hx => (hCS x (inP x hx)).2
  exact ((hg _).mono sub).add (((cC.smul ((hν _).mono sub)).add (cS.smul ((hw _).mono sub))).const_smul ε)

theorem ramp_field_zero {W : ℤ} {α x : ℝ} (h : x ≤ α ∨ α + 1/2 ≤ x) : cos (2 * π * W * ramp α x) = 1 ∧ sin (2 * π * W * ramp α x) = 0 := by
  rcases h with h | h
  · rw [ramp_lo h]; simp
  · rw [ramp_hi h, show 2 * π * (W:ℝ) * 1 = W * (2 * π) by ring]
    exact ⟨cos_int_mul_two_pi W, by rw [show (W:ℝ) * (2 * π) = 0 + W * (2 * π) by ring, sin_add_int_mul_two_pi, sin_zero]⟩

theorem dirw_C1 (σ : ℝ) (i) (m : ℤ) : ContDiffOn ℝ 1 (fun x => pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0) (Icc (m:ℝ) (m+1)) := by
  refine contDiffOn_cell (f' := fun x => pt e1 e2 v ((-σ : ℝ) * (dir (D.a i x) * ((π * D.a' i m x : ℝ) * Complex.I))) 0) (by linarith)
    (fun x hx => hasDerivWithinAt_pt ((dir_deriv (D.da i m x hx)).const_mul _) (hasDerivWithinAt_const _ _ _)) ?_
  refine continuousOn_pt (continuousOn_const.mul (((dir_cont.comp (D.cont_a i)).continuousOn).mul (ContinuousOn.mul ?_ continuousOn_const))) continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn ((D.ca i m).const_smul π)

theorem far_box {P Q : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) {a : ℝ → E3} {B : ℝ → ℝ → E3} (ca : Continuous a) (pa : Function.Periodic a P) (cB : Continuous fun q : ℝ × ℝ => B q.1 q.2)
    (dis : ∀ t ∈ I01, ∀ x, ∀ y ∈ Icc 0 Q, a x ≠ B t y) : ∃ d > 0, ∀ t ∈ I01, ∀ x, ∀ y ∈ Icc 0 Q, d ≤ ‖a x - B t y‖ := by
  have K : IsCompact ((I01 ×ˢ Icc (0:ℝ) Q) ×ˢ Icc (0:ℝ) P) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have c : Continuous fun q : (ℝ × ℝ) × ℝ => ‖a q.2 - B q.1.1 q.1.2‖ :=
    ((ca.comp continuous_snd).sub (Continuous.comp (g := fun q : ℝ × ℝ => B q.1 q.2) cB continuous_fst)).norm
  obtain ⟨q, hq, hm⟩ := K.exists_isMinOn ⟨((0, 0), 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, Q0.le⟩⟩, ⟨le_rfl, P0.le⟩⟩ c.continuousOn
  refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (dis q.1.1 hq.1.1 q.2 q.1.2 hq.1.2)), fun t ht x y hy => ?_⟩
  obtain ⟨m, hm1, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
  rw [zsmul_eq_mul, zero_add] at hm1
  have := hm (show ((t, y), x + m * P) ∈ _ from ⟨⟨ht, hy⟩, Ico_subset_Icc_self hm1⟩)
  simpa only [mem_setOf_eq, pa.int_mul m x] using this

section vertical
variable {i : Fin n} {m0 : ℕ} {σ : ℝ}

theorem vert_const (vert : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x) : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c i x = D.c i m0 := by
  refine constant_of_has_deriv_right_zero (D.cont_c i).continuousOn fun x hx => ?_
  have := D.dc i m0 x (by simpa using Ico_subset_Icc_self hx)
  rw [(vert x (Ico_subset_Icc_self hx)).1] at this
  simp only [Int.cast_natCast] at this
  refine this.mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)

theorem vert_deriv (vert : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x) :
    (∀ x ∈ Icc (m0:ℝ) (m0+1), HasDerivWithinAt (D.h i) (D.h' i m0 x) (Icc (m0:ℝ) (m0+1)) x) ∧ ContinuousOn (D.h' i m0) (Icc (m0:ℝ) (m0+1)) ∧
    (∀ x y, (m0:ℝ) ≤ x → x < y → y ≤ m0 + 1 → σ * D.h i x < σ * D.h i y) := by
  have d : ∀ x ∈ Icc (m0:ℝ) (m0+1), HasDerivWithinAt (D.h i) (D.h' i m0 x) (Icc (m0:ℝ) (m0+1)) x := fun x hx => by simpa using D.dh i m0 x (by simpa using hx)
  refine ⟨d, by simpa using D.ch i m0, fun x y h1 h2 h3 => ?_⟩
  have : StrictMonoOn (fun x => σ * D.h i x) (Icc (m0:ℝ) (m0+1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul (D.cont_h i).continuousOn) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(((d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).const_mul σ).deriv]
    exact (vert x (Ioo_subset_Icc_self hx)).2
  exact this ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2

theorem vert_det (F : Frame e1 e2 v) (vert : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x) :
    ∀ x ∈ Icc (m0:ℝ) (m0+1), 0 < det3 (D.fam' e1 e2 v 1 i m0 x) (D.nor e1 e2 v i x) (pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0) := fun x hx => by
  obtain ⟨z, p⟩ := vert x hx
  have dd := dot_self (dir (D.a i x))
  rw [norm_dir] at dd
  rw [fam'_one, z]; unfold nor
  rw [F.det_pt, Complex.I_mul_re, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  unfold dot at dd
  simp only [Complex.zero_re, Complex.zero_im]
  refine lt_of_lt_of_eq p ?_
  linear_combination (-(σ * D.h' i m0 x)) * dd

theorem vert_trans (F : Frame e1 e2 v) (vert : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x) {x : ℝ} (hx : x ∈ Ioo (m0:ℝ) (m0+1)) :
    (∀ y ∈ Ioo (m0:ℝ) (m0+1), HasDerivAt (D.fam e1 e2 v 1 i) (D.fam' e1 e2 v 1 i m0 y) y) ∧ ContinuousAt (D.fam' e1 e2 v 1 i m0) x ∧
    ∀ c s' : ℝ, c^2 + s'^2 = 1 → Trans (D.fam e1 e2 v 1 i) x (c • D.nor e1 e2 v i x + s' • pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0) := by
  have d : ∀ y ∈ Ioo (m0:ℝ) (m0+1), HasDerivAt (D.fam e1 e2 v 1 i) (D.fam' e1 e2 v 1 i m0 y) y := fun y hy => by
    have := D.fam_deriv (e1 := e1) (e2 := e2) (v := v) 1 i m0 y (by simpa using Ioo_subset_Icc_self hy)
    simp only [Int.cast_natCast] at this
    exact this.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have c : ContinuousAt (D.fam' e1 e2 v 1 i m0) x := by
    have := D.fam_deriv_cont (e1 := e1) (e2 := e2) (v := v) 1 i m0
    simp only [Int.cast_natCast] at this
    exact this.continuousAt (Icc_mem_nhds hx.1 hx.2)
  refine ⟨d, c, fun a b ab => ?_⟩
  obtain ⟨z, hz⟩ := det_turn (r := 0) ab (D.vert_det F vert x (Ioo_subset_Icc_self hx))
  rw [zero_smul, add_zero] at hz
  exact good_of_det hx d c hz

/-- the meridian at the height three quarters of a vertical cell -/
theorem vert_meridian (F : Frame e1 e2 v) (hm : m0 < D.P i) (hσ : σ = 1 ∨ σ = -1) (vert : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x)
    {g' : ℝ → E3} (hg : Curve (D.P i) (D.fam e1 e2 v 1 i) g') (W : ℤ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), gi (D.P i) 1 (D.fam e1 e2 v 1 i) g'
      (mer (D.fam e1 e2 v 1 i (m0 + 3/4)) (D.nor e1 e2 v i (m0 + 3/4)) (pt e1 e2 v ((-σ : ℝ) * dir (D.a i (m0 + 3/4))) 0) W ε)
      (mer' (D.nor e1 e2 v i (m0 + 3/4)) (pt e1 e2 v ((-σ : ℝ) * dir (D.a i (m0 + 3/4))) 0) W ε) = 4 * π * W := by
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  have P1 : (1:ℝ) ≤ D.P i := by exact_mod_cast D.P_pos i
  set x0 : ℝ := m0 + 3/4 with hx0
  have σσ : σ * σ = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have dd := dot_self (dir (D.a i x0))
  rw [norm_dir] at dd
  obtain ⟨dh, ch, mono⟩ := D.vert_deriv vert
  have vc := D.vert_const vert
  have hh : ∀ x, D.ht 1 i x = D.h i x := fun x => D.ht_one i x
  have sub : Icc ((m0:ℝ) + 1/2) (m0 + 7/8) ⊆ Icc (m0:ℝ) (m0+1) := Icc_subset_Icc (by linarith) (by linarith)
  have nrm : ∀ u : ℂ, ∀ h : ℝ, ‖u‖^2 + h^2 = 1 → ‖pt e1 e2 v u h‖ = 1 := fun u h e => by
    have := F.norm_pt u h
    rw [e] at this
    nlinarith [norm_nonneg (pt e1 e2 v u h)]
  obtain ⟨ε0, e0, H⟩ := meridian P0 hg (v := pt e1 e2 v 0 σ) (ν := D.nor e1 e2 v i x0) (w := pt e1 e2 v ((-σ : ℝ) * dir (D.a i x0)) 0)
    (nrm _ _ (by rw [norm_zero]; linear_combination σσ)) (nrm _ _ (by rw [norm_mul, Complex.norm_I, norm_dir]; norm_num))
    (nrm _ _ (by rw [norm_mul, norm_dir, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]; linear_combination σσ))
    (by unfold nor; rw [F.inner_pt]; simp) (by rw [F.inner_pt]; simp)
    (by unfold nor; rw [F.inner_pt, Complex.I_mul_re, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring)
    (by
      unfold nor
      rw [F.det_pt, Complex.I_mul_re, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      unfold dot at dd
      simp only [Complex.zero_re, Complex.zero_im]
      linear_combination (σ * σ) * dd + σσ)
    (A := m0 + 1/2) (B := m0 + 7/8) (x0 := x0) (by rw [hx0]; linarith) (by rw [hx0]; linarith) (by linarith)
    (H := fun x => σ * (D.h i x - D.h i x0)) (H' := fun x => σ * D.h' i m0 x)
    (fun x hx => by
      unfold fam
      rw [pt_smul, pt_add, hh, hh, vc x (sub hx), vc x0 ⟨by linarith, by linarith⟩]
      congr 1
      · simp
      · linear_combination (-(D.h i x - D.h i x0)) * σσ)
    (fun x hx => (((dh x (sub hx)).mono sub).sub_const _).const_mul σ) (continuousOn_const.mul (ch.mono sub)) (fun x hx => (vert x (sub hx)).2)
    (fun x hx e => by
      obtain ⟨-, k, hk⟩ := D.fam_simple F ⟨zero_le_one, le_rfl⟩ i i x0 x e.symm
      have far : ∀ z ∈ uIcc x0 (x + k * D.P i), σ * D.h i z = σ * D.h i x0 := fun z hz => by
        have := (F.pt_inj (hk z hz)).2
        rw [hh, hh] at this; rw [this]
      rcases le_or_gt 0 k with k0 | k0
      · have : (0:ℝ) ≤ k * D.P i := mul_nonneg (by exact_mod_cast k0) P0.le
        have := far (m0 + 7/8) (by rw [mem_uIcc]; left; constructor <;> linarith [hx.1])
        exact absurd this (mono x0 (m0+7/8) (by linarith) (by linarith) (by linarith)).ne'
      · have k1 : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : k * (D.P i : ℝ) ≤ -1 * D.P i := mul_le_mul_of_nonneg_right k1 P0.le
        have := far (m0 + 1/2) (by rw [mem_uIcc]; right; constructor <;> linarith [hx.2])
        exact absurd this (mono (m0+1/2) x0 (by linarith) (by linarith) (by linarith)).ne) W
  filter_upwards [Ioo_mem_nhdsGT e0] with ε hε using (H ε hε).2

set_option maxHeartbeats 1000000 in
/-- **the turns on the window count** -/
theorem ramp_gauss (F : Frame e1 e2 v) (hm : m0 < D.P i) (hσ : σ = 1 ∨ σ = -1)
    (vert : ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x) {W : ℤ} {C S : ℝ → ℝ} (cC : Continuous C) (cS : Continuous S)
    (pC : Function.Periodic C (D.P i)) (pS : Function.Periodic S (D.P i))
    (hCS : ∀ x ∈ Icc 0 (D.P i : ℝ), C x = cos (2 * π * W * ramp (m0 + 1/4) x) ∧ S x = sin (2 * π * W * ramp (m0 + 1/4) x)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • (C x • D.nor e1 e2 v i x + S x • pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0))
      = gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.nor e1 e2 v i x) + W := by
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  have P1 : (m0:ℝ) + 1 ≤ D.P i := by exact_mod_cast hm
  have m00 : (0:ℝ) ≤ m0 := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((D.P i : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g, g = D.fam e1 e2 v 1 i := ⟨_, rfl⟩
  obtain ⟨ν, eν⟩ : ∃ ν, ν = D.nor e1 e2 v i := ⟨_, rfl⟩
  obtain ⟨w, ew⟩ : ∃ w : ℝ → E3, w = fun x => pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0 := ⟨_, rfl⟩
  have ew' : ∀ x, pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0 = w x := fun x => by rw [ew]
  have cg : Continuous g := eg ▸ D.cont_one i
  have pg : Function.Periodic g P := by rw [eg, hP]; exact D.fam_per 1 i
  have cν : Continuous ν := eν ▸ D.cont_nor i
  have pν : Function.Periodic ν P := by rw [eν, hP]; exact D.per_nor i
  have cw : Continuous w := by rw [ew]; exact continuous_of_cells fun m => (D.dirw_C1 σ i m).continuousOn
  have pw : Function.Periodic w P := fun x => by
    obtain ⟨W, hW⟩ := D.pab i
    rw [ew, hP]; beta_reduce; rw [(hW x).1, dir_add, dir_two, mul_one]
  have g1 : ∀ m : ℤ, ContDiffOn ℝ 1 g (Icc (m:ℝ) (m+1)) := fun m => eg ▸ D.fam_C1 1 i m
  have ν1 : ∀ m : ℤ, ContDiffOn ℝ 1 ν (Icc (m:ℝ) (m+1)) := fun m => eν ▸ D.nor_C1 i m
  have w1 : ∀ m : ℤ, ContDiffOn ℝ 1 w (Icc (m:ℝ) (m+1)) := fun m => ew ▸ D.dirw_C1 σ i m
  have simple : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x := fun x y e => by
    rw [eg] at e ⊢; rw [hP]; exact (D.fam_simple F ⟨zero_le_one, le_rfl⟩ i i x y e).2
  have nrm : ∀ u : ℂ, ‖u‖ = 1 → ‖pt e1 e2 v u 0‖ ≤ 1 := fun u e => by
    have := F.norm_pt u 0
    rw [e] at this; nlinarith [norm_nonneg (pt e1 e2 v u 0)]
  have nν : ∀ x, ‖ν x‖ ≤ 1 := fun x => by rw [eν]; exact nrm _ (by rw [norm_mul, Complex.norm_I, norm_dir, one_mul])
  have nw : ∀ x, ‖w x‖ ≤ 1 := fun x => by
    rw [ew]; refine nrm _ ?_
    rw [norm_mul, norm_dir, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]; rcases hσ with e | e <;> rw [e] <;> simp
  obtain ⟨g', hg⟩ := PieceC1.curve P0 cg (hP ▸ pg) (pieceC1_of_cells g1)
  obtain ⟨ν', hν⟩ := PieceC1.curve P0 cν (hP ▸ pν) (pieceC1_of_cells ν1)
  obtain ⟨w', hw⟩ := PieceC1.curve P0 cw (hP ▸ pw) (pieceC1_of_cells w1)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 4 * π * W := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = m0 + 1/4 := ⟨_, rfl⟩
  have trn : ∀ x, Trans g x (ν x) := fun x => by rw [eg, eν]; exact ⟨D.nor_ne F i x, D.good F i x⟩
  -- the push-offs are disjoint from the curve
  have free0 := push_free P0 cg (hP ▸ pg) (hP ▸ simple) (E := fun _ => ν) (cν.comp continuous_snd) (isCompact_Icc.prod isCompact_Icc : IsCompact (I01 ×ˢ Icc 0 ((D.P i : ℕ):ℝ))) fun q _ => trn q.2
  have free1 := push_free P0 cg (hP ▸ pg) (hP ▸ simple) (E := fun t x => cos (κ * t * (x - α)) • ν x + sin (κ * t * (x - α)) • w x)
    (((by fun_prop : Continuous fun q : ℝ × ℝ => cos (κ * q.1 * (q.2 - α))).smul (cν.comp continuous_snd)).add
      ((by fun_prop : Continuous fun q : ℝ × ℝ => sin (κ * q.1 * (q.2 - α))).smul (cw.comp continuous_snd)))
    (isCompact_Icc.prod isCompact_Icc : IsCompact (I01 ×ˢ Icc α (α + 1/2))) fun q hq => by
      have := (D.vert_trans F vert (x := q.2) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2.2 _ _ (cos_sq_add_sin_sq (κ * q.1 * (q.2 - α)))
      rw [ew', ← eν, ← eg] at this; exact this
  have mm := D.vert_meridian F hm hσ vert (eg ▸ hg) W
  simp only [ew', ← eν, ← eg] at mm ⊢
  rw [show (m0:ℝ) + 3/4 = α + 1/2 by rw [hα]; ring] at mm
  rw [← hα] at hCS
  filter_upwards [free0, free1, mm] with ε h0 h1 h2
  have pb0 : Function.Periodic (fun x => g x + ε • ν x) P := fun x => by beta_reduce; rw [pg, pν]
  have pb1 : Function.Periodic (fun x => g x + ε • (C x • ν x + S x • w x)) P := fun x => by beta_reduce; rw [pg, pν, pw, hP, pC, pS]
  have cb0 : Continuous fun x => g x + ε • ν x := cg.add (cν.const_smul ε)
  have cb1 : Continuous fun x => g x + ε • (C x • ν x + S x • w x) := cg.add (((cC.smul cν).add (cS.smul cw)).const_smul ε)
  obtain ⟨b0', hb0⟩ := PieceC1.curve P0 cb0 (hP ▸ pb0) (pieceC1_of_cells fun m => (g1 m).add ((ν1 m).const_smul ε))
  obtain ⟨b1', hb1⟩ := PieceC1.curve P0 cb1 (hP ▸ pb1) (ramp_C1 hm (hα ▸ hCS) g1 ν1 w1 ε)
  have redP : ∀ y : ℝ, ∃ k : ℤ, y + k * P ∈ Icc 0 P := fun y => by
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico P0 y 0
    rw [zsmul_eq_mul, zero_add, ← hP] at hk
    exact ⟨k, Ico_subset_Icc_self hk⟩
  have d0 : ∀ x y, g x ≠ g y + ε • ν y := fun x y => by
    obtain ⟨k, hk⟩ := redP y
    have := h0 (0, y + k * P) ⟨⟨le_rfl, zero_le_one⟩, hP ▸ hk⟩ x
    simpa only [pg.int_mul k y, pν.int_mul k y] using this
  have offw : ∀ y ∈ Icc 0 P, y ≤ α ∨ α + 1/2 ≤ y → g y + ε • (C y • ν y + S y • w y) = g y + ε • ν y := fun y hy h => by
    obtain ⟨a, b⟩ := ramp_field_zero (W := W) h
    rw [(hCS y (hP ▸ hy)).1, (hCS y (hP ▸ hy)).2, a, b]; simp
  have inw : ∀ y ∈ Icc α (α + 1/2), C y = cos (κ * (y - α)) ∧ S y = sin (κ * (y - α)) := fun y hy => by
    have := hCS y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [ramp_mid hy, show 2 * π * (W:ℝ) * (2 * (y - α)) = κ * (y - α) by rw [hκ]; ring] at this
    exact this
  have d1 : ∀ x y, g x ≠ g y + ε • (C y • ν y + S y • w y) := fun x y => by
    obtain ⟨k, hk⟩ := redP y
    have e := pb1.int_mul k y
    beta_reduce at e
    rw [← e]
    by_cases c : y + k * P ≤ α ∨ α + 1/2 ≤ y + k * P
    · rw [offw _ hk c]; exact d0 x _
    · push_neg at c
      have c' : y + k * P ∈ Icc α (α + 1/2) := ⟨c.1.le, c.2.le⟩
      have := h1 (1, y + k * P) ⟨⟨zero_le_one, le_rfl⟩, c'⟩ x
      rw [(inw _ c').1, (inw _ c').2]; simpa only [mul_one] using this
  have cc : ∀ {f : ℝ → E3}, Continuous f → Continuous fun q : ℝ × ℝ => f (α + q.2) := fun cf => cf.comp (by fun_prop)
  have cB : Continuous fun q : ℝ × ℝ => tB g ν w α κ ε q.1 q.2 :=
    (cc cg).add ((((by fun_prop : Continuous fun q : ℝ × ℝ => cos (κ * q.1 * q.2)).smul (cc cν)).add
      ((by fun_prop : Continuous fun q : ℝ × ℝ => sin (κ * q.1 * q.2)).smul (cc cw))).const_smul ε)
  obtain ⟨r1, r10, f1⟩ := far_box P0 (Q := 1/2) (by norm_num) cg (hP ▸ pg) cB fun t ht x y hy => by
    have := h1 (t, α + y) ⟨ht, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩ x
    simpa only [add_sub_cancel_left] using this
  obtain ⟨r2, r20, f2⟩ := far_pos P0 P0 (A := fun _ => g) (B := fun _ x => g x + ε • ν x) (cg.comp continuous_snd) (cb0.comp continuous_snd) (fun _ => hP ▸ pg) (fun _ => hP ▸ pb0) fun _ _ => d0
  obtain ⟨r3, r30, f3⟩ := far_pos P0 P0 (A := fun _ => g) (B := fun _ x => g x + ε • (C x • ν x + S x • w x)) (cg.comp continuous_snd) (cb1.comp continuous_snd) (fun _ => hP ▸ pg) (fun _ => hP ▸ pb1) fun _ _ => d1
  have key := window (Q := 1/2) (α := α) (d := min r1 (min r2 r3)) P0 (by norm_num) (by rw [hα]; positivity) (by linarith) hg hb0 hb1
    (moving_turn (α := α) (κ := κ) (ε := ε) (by norm_num) hg hν hw nν nw) (fun y _ => by simp [tB])
    (fun y hy => by
      have := inw (α + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [add_sub_cancel_left] at this
      rw [this.1, this.2]; simp only [tB, mul_one]) (fun y hy => offw y (hP ▸ hy)) (lt_min r10 (lt_min r20 r30))
    (fun x y => ((min_le_right _ _).trans (min_le_left _ _)).trans (f2 0 ⟨le_rfl, zero_le_one⟩ x y))
    (fun x y => ((min_le_right _ _).trans (min_le_right _ _)).trans (f3 0 ⟨le_rfl, zero_le_one⟩ x y))
    (fun t ht x y hy => (min_le_left _ _).trans (f1 t ht x y hy))
  have fl : (∫ x in (0:ℝ)..(D.P i : ℝ), ∫ t in (0:ℝ)..1, (Fl g g' (tB g ν w α κ ε) (tBt ν w α κ ε) x (1/2) t - Fl g g' (tB g ν w α κ ε) (tBt ν w α κ ε) x 0 t))
      = gi (D.P i) 1 g g' (mer (g (α + 1/2)) (ν (α + 1/2)) (w (α + 1/2)) W ε) (mer' (ν (α + 1/2)) (w (α + 1/2)) W ε) := by
    unfold gi
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun t _ => ?_
    beta_reduce
    have z : tBt ν w α κ ε t 0 = 0 := by simp [tBt]
    have ar : κ * t * (1/2) = 2 * π * W * t := by rw [hκ]; ring
    have e1 : tB g ν w α κ ε t (1/2) = mer (g (α + 1/2)) (ν (α + 1/2)) (w (α + 1/2)) W ε t := by unfold tB mer; rw [ar]
    have e2 : tBt ν w α κ ε t (1/2) = mer' (ν (α + 1/2)) (w (α + 1/2)) W ε t := by
      unfold tBt mer'; rw [ar, show κ * (1/2) = 2 * π * W by rw [hκ]; ring]; module
    unfold Fl
    rw [z, e1, e2]
    have : det3 (g' x) 0 (field (g x - tB g ν w α κ ε t 0)) = 0 := by simp [det3_coord]
    rw [this, sub_zero]
  rw [fl, h2] at key
  rw [gauss_eq hg hb1, gauss_eq hg hb0]
  have pi0 := pi_pos.ne'
  have : gi (D.P i) (D.P i) g g' (fun x => g x + ε • (C x • ν x + S x • w x)) b1' = gi (D.P i) (D.P i) g g' (fun x => g x + ε • ν x) b0' + 4 * π * W := by linarith
  rw [this]; field_simp
end vertical

/-- **Change of framing** for the two normals of a lift. -/
theorem frame_gauss (F : Frame e1 e2 v) (i) (N : ℕ → ℤ) (hN : ∀ m : ℕ, |(N m : ℝ)| = |D.X i m|) (hs : s = 1 ∨ s = -1)
    (cells : ∀ m : ℕ, ∀ θ, sin θ = 0 → D.cno e1 e2 v i m = cos θ • D.nor e1 e2 v i m →
      ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc (m:ℝ) (m+1)) ∧ ψ m = θ ∧ ψ (m+1) = θ + π * N m ∧
        D.cno e1 e2 v i (m+1) = cos (ψ (m+1)) • D.nor e1 e2 v i (m+1) ∧ ∀ x ∈ Icc (m:ℝ) (m+1), D.Ang e1 e2 v i x (ψ x)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.cno e1 e2 v i x)
      = gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.nor e1 e2 v i x) + (1/2) * ∑ j ∈ Finset.range (D.P i), (N j : ℝ) := by
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  have tv : ∀ m : ℕ, N m ≠ 0 → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc (m:ℝ) (m+1), D.c' i m x = 0 ∧ 0 < σ * D.h' i m x := fun m h => by
    obtain ⟨σ, hσ, k⟩ := D.turn_vert hs i m fun e => h (by have := hN m; rw [e, abs_zero, abs_eq_zero] at this; exact_mod_cast this)
    exact ⟨σ, hσ, by simpa using k⟩
  by_cases nc : ∃ y, D.fam e1 e2 v 1 i y ≠ D.fam e1 e2 v 1 i 0
  swap
  · push_neg at nc
    have z : ∀ m, N m = 0 := fun m => by
      by_contra h
      obtain ⟨σ, hσ, k⟩ := tv m h
      have a := (D.vert_deriv k).2.2 m (m+1) le_rfl (by linarith) le_rfl
      have b := (F.pt_inj ((nc m).trans (nc (m+1)).symm)).2
      rw [D.ht_one, D.ht_one] at b
      rw [b] at a; exact lt_irrefl _ a
    refine Eventually.of_forall fun ε => ?_
    rw [gauss_const nc, gauss_const nc]; simp [z]
  obtain ⟨k, hk⟩ := D.int i 0
  push_cast at hk
  have h0 : D.cno e1 e2 v i 0 = cos (π * k) • D.nor e1 e2 v i 0 := by
    unfold cno nor; rw [← hk, pt_smul, dir_int _ _ k hk]; congr 1 <;> ring
  obtain ⟨Φ, cΦ, z, tot, sP, eP, A⟩ := D.exists_angle i N cells (π * k) (by rw [mul_comm]; exact sin_int_mul_pi k) h0 (D.P i)
  have s0 : sin (Φ 0) = 0 := by rw [z, mul_comm]; exact sin_int_mul_pi k
  -- the total number of turns is an integer
  obtain ⟨W, hW⟩ : ∃ W : ℤ, π * ∑ j ∈ Finset.range (D.P i), (N j : ℝ) = W * (2 * π) := by
    have a := D.per_cno (e1 := e1) (e2 := e2) (v := v) i 0
    have b := D.per_nor (e1 := e1) (e2 := e2) (v := v) i 0
    rw [zero_add] at a b
    rw [a, b, h0, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at eP
    have e := sub_eq_zero.1 (eP.resolve_right (D.nor_ne F i 0))
    rw [← z] at e
    have : cos (Φ (D.P i) - Φ 0) = 1 := by
      rw [cos_sub, s0, mul_zero, add_zero, ← e]
      have := sin_sq_add_cos_sq (Φ 0); rw [s0] at this; nlinarith
    obtain ⟨W, hW⟩ := (cos_eq_one_iff _).1 this
    exact ⟨W, by rw [hW, tot, z]; ring⟩
  have half : (1/2) * ∑ j ∈ Finset.range (D.P i), (N j : ℝ) = W := by
    have := pi_pos.ne'
    apply mul_left_cancel₀ this; linear_combination hW / 2
  have rg : ∃ a', Curve (D.P i) (D.fam e1 e2 v 1 i) a' := (pieceC1_of_cells (D.fam_C1 1 i)).curve P0 (D.cont_one i) (D.fam_per 1 i)
  have rc : ∀ ε : ℝ, ∃ b', Curve (D.P i) (fun x => D.fam e1 e2 v 1 i x + ε • D.cno e1 e2 v i x) b' := fun ε =>
    (pieceC1_of_cells fun m => (D.fam_C1 1 i m).add ((D.cno_C1 i m).const_smul ε)).curve P0 ((D.cont_one i).add ((D.cont_cno i).const_smul ε))
      (fun x => by beta_reduce; rw [D.fam_per 1 i x, D.per_cno i x])
  have tot' : Φ (D.P i) = Φ 0 + 2 * π * W := by rw [tot, z, hW]; ring
  rw [half]
  obtain ⟨m0, hm, σ, hσ, vert⟩ : ∃ m0 < D.P i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (W ≠ 0 → ∀ x ∈ Icc (m0:ℝ) (m0+1), D.c' i m0 x = 0 ∧ 0 < σ * D.h' i m0 x) := by
    by_cases W0 : W = 0
    · exact ⟨0, D.P_pos i, 1, Or.inl rfl, fun h => absurd W0 h⟩
    · have : ∃ j ∈ Finset.range (D.P i), N j ≠ 0 := by
        by_contra c; push_neg at c
        rw [Finset.sum_eq_zero fun j hj => by rw [c j hj, Int.cast_zero], mul_zero] at half
        exact W0 (by exact_mod_cast half.symm)
      obtain ⟨j, hj, h⟩ := this
      obtain ⟨σ, hσ, k⟩ := tv j h
      exact ⟨j, Finset.mem_range.1 hj, σ, hσ, fun _ => k⟩
  have P1 : (m0:ℝ) + 1 ≤ D.P i := by exact_mod_cast hm
  have cw : Continuous fun x => pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0 := continuous_of_cells fun m => (D.dirw_C1 σ i m).continuousOn
  have pw : Function.Periodic (fun x => pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0) (D.P i) := fun x => by
    obtain ⟨W, hW⟩ := D.pab i
    beta_reduce; rw [(hW x).1, dir_add, dir_two, mul_one]
  obtain ⟨C, S, cC, cS, pC, pS, hCS, ev⟩ := D.to_ramp F i rg cΦ s0 tot' A (α := m0 + 1/4) (by positivity) (by linarith) nc cw pw fun W0 x hx => by
    have hx' : x ∈ Ioo (m0:ℝ) (m0+1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨d, c, -⟩ := D.vert_trans F (vert W0) hx'
    exact ⟨m0, m0+1, _, hx', d, c, D.vert_det F (vert W0) x (Ioo_subset_Icc_self hx')⟩
  have rd : ∀ ε : ℝ, ∃ b', Curve (D.P i) (fun x => D.fam e1 e2 v 1 i x + ε • (C x • D.nor e1 e2 v i x + S x • pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 0)) b' := fun ε =>
    (ramp_C1 hm hCS (D.fam_C1 1 i) (D.nor_C1 i) (D.dirw_C1 σ i) ε).curve P0 ((D.cont_one i).add (((cC.smul (D.cont_nor i)).add (cS.smul cw)).const_smul ε))
      (fun x => by have := pw x; beta_reduce at this ⊢; rw [D.fam_per 1 i x, D.per_nor i x, pC, pS, this])
  by_cases W0 : W = 0
  · filter_upwards [ev] with ε h
    rw [h (rc ε) (rd ε), W0, Int.cast_zero, add_zero]
    have : ∀ x, C x = 1 ∧ S x = 0 := fun x => by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico P0 x 0
      rw [zsmul_eq_mul, zero_add] at hk
      have := hCS _ (Ico_subset_Icc_self hk)
      rw [pC.int_mul k x, pS.int_mul k x, W0] at this
      simpa using this
    simp only [(this _).1, (this _).2, one_smul, zero_smul, add_zero]
  · filter_upwards [ev, D.ramp_gauss F hm hσ (vert W0) cC cS pC pS hCS] with ε h h'
    rw [h (rc ε) (rd ε), h']
end Cells
end Ropelength
