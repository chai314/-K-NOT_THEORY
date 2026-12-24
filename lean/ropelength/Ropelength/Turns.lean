/- The half-twist count of a lift, and the bound of the arc index by the count for the two lifts. -/
import Ropelength.Framing
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

theorem pieceC1_of_cells {P : ℕ} {g : ℝ → E3} (h : ∀ m : ℤ, ContDiffOn ℝ 1 g (Icc (m:ℝ) (m+1))) : PieceC1 P g := by
  refine ⟨P, fun j => (j:ℕ), fun a b ab => by simpa using ab, by simp, fun j => ?_⟩
  simpa using h (j:ℕ)

theorem pieceReg_of_cells {P : ℕ} {g : ℝ → E3} (h : ∀ m : ℤ, (∀ x ∈ Icc (m:ℝ) (m+1), g x = g m) ∨
    ∃ g' : ℝ → E3, ContinuousOn g' (Icc (m:ℝ) (m+1)) ∧ ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt g (g' x) (Icc (m:ℝ) (m+1)) x ∧ g' x ≠ 0) :
    PieceReg P g := by
  refine ⟨P, fun j => (j:ℕ), fun a b ab => by simpa using ab, by simp, fun j => ?_⟩
  have e1 : ((j.castSucc : ℕ) : ℝ) = ((j:ℕ) : ℤ) := by simp
  have e2 : ((j.succ : ℕ) : ℝ) = ((j:ℕ) : ℤ) + 1 := by simp
  simp only [e1, e2]
  rcases h (j:ℕ) with k | ⟨g', c, d⟩
  · exact Or.inl k
  · refine Or.inr ⟨contDiffOn_cell (by linarith) (fun x hx => (d x hx).1) c, fun x hx => ?_⟩
    rw [(d x hx).1.derivWithin (uniqueDiffOn_Icc (by linarith) x hx)]
    exact (d x hx).2

namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s) {e1 e2 v : E3}

variable (e1 e2 v) in
noncomputable def fam' (t : ℝ) (i : Fin n) (m : ℤ) (x : ℝ) : E3 := pt e1 e2 v (D.c' i m x) ((1-t) * D.z' i m x + t * D.h' i m x)

theorem continuousOn_pt {f : ℝ → ℂ} {g : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => pt e1 e2 v (f x) (g x)) S := by
  have b := continuous_pt (e1 := e1) (e2 := e2) (v := v)
  exact Continuous.comp_continuousOn (g := fun q : ℂ × ℝ => pt e1 e2 v q.1 q.2) (f := fun x => (f x, g x)) b (hf.prodMk hg)

theorem fam_deriv (t i) (m : ℤ) : ∀ x ∈ Icc (m:ℝ) (m+1),
    HasDerivWithinAt (D.fam e1 e2 v t i) (D.fam' e1 e2 v t i m x) (Icc (m:ℝ) (m+1)) x := fun x hx =>
  hasDerivWithinAt_pt (D.dc i m x hx) (((D.dz i m x hx).const_mul (1-t)).add ((D.dh i m x hx).const_mul t))

theorem fam_deriv_cont (t i) (m : ℤ) : ContinuousOn (D.fam' e1 e2 v t i m) (Icc (m:ℝ) (m+1)) :=
  continuousOn_pt (D.cc i m) (((D.cz i m).const_smul (1-t)).add ((D.ch i m).const_smul t))

theorem fam_C1 (t i) (m : ℤ) : ContDiffOn ℝ 1 (D.fam e1 e2 v t i) (Icc (m:ℝ) (m+1)) :=
  contDiffOn_cell (by linarith) (D.fam_deriv t i m) (D.fam_deriv_cont t i m)

theorem nor_C1 (i) (m : ℤ) : ContDiffOn ℝ 1 (D.nor e1 e2 v i) (Icc (m:ℝ) (m+1)) := by
  refine contDiffOn_cell (f' := fun x => pt e1 e2 v (Complex.I * (dir (D.a i x) * ((π * D.a' i m x : ℝ) * Complex.I))) 0) (by linarith)
    (fun x hx => hasDerivWithinAt_pt ((dir_deriv (D.da i m x hx)).const_mul Complex.I) (hasDerivWithinAt_const _ _ _)) ?_
  refine continuousOn_pt (continuousOn_const.mul (((dir_cont.comp (D.cont_a i)).continuousOn).mul (ContinuousOn.mul ?_ continuousOn_const))) continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn ((D.ca i m).const_smul π)

theorem psh_C1 (l) (i) (m : ℤ) : ContDiffOn ℝ 1 (D.psh e1 e2 v l i) (Icc (m:ℝ) (m+1)) := by
  have cm : Continuous (D.mix l i) := by
    have a := D.cont_a i
    have b := D.cont_b i
    unfold mix; fun_prop
  refine contDiffOn_cell (f' := fun x => pt e1 e2 v (Complex.I * (dir (D.mix l i x) * ((π * ((1-l) * D.a' i m x + l * D.b' i m x) : ℝ) * Complex.I))) 0) (by linarith)
    (fun x hx => hasDerivWithinAt_pt ((dir_deriv (((D.da i m x hx).const_mul (1-l)).add ((D.db i m x hx).const_mul l))).const_mul Complex.I) (hasDerivWithinAt_const _ _ _)) ?_
  refine continuousOn_pt (continuousOn_const.mul (((dir_cont.comp cm).continuousOn).mul (ContinuousOn.mul ?_ continuousOn_const))) continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn ((((D.ca i m).const_smul (1-l)).add ((D.cb i m).const_smul l)).const_smul π)

theorem cno_C1 (i) (m : ℤ) : ContDiffOn ℝ 1 (D.cno e1 e2 v i) (Icc (m:ℝ) (m+1)) := by
  refine contDiffOn_cell (f' := fun x => pt e1 e2 v (Complex.I * (dir (s * D.h i x) * ((π * (s * D.h' i m x) : ℝ) * Complex.I))) 0) (by linarith)
    (fun x hx => hasDerivWithinAt_pt ((dir_deriv ((D.dh i m x hx).const_mul s)).const_mul Complex.I) (hasDerivWithinAt_const _ _ _)) ?_
  refine continuousOn_pt (continuousOn_const.mul (((dir_cont.comp (continuous_const.mul (D.cont_h i))).continuousOn).mul (ContinuousOn.mul ?_ continuousOn_const))) continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn (((D.ch i m).const_smul s).const_smul π)

/-- a cell whose lift rests -/
theorem rest_const (i) (m : ℤ) (r : ∀ x ∈ Icc (m:ℝ) (m+1), D.c' i m x = 0 ∧ D.h' i m x = 0 ∧ D.a' i m x = 0) :
    ∀ x ∈ Icc (m:ℝ) (m+1), D.c i x = D.c i m ∧ D.h i x = D.h i m ∧ D.a i x = D.a i m := by
  intro x hx
  have re : (D.c i x).re = (D.c i m).re := (const_cell (f := fun x => (D.c i x).re) (f' := fun x => (D.c' i m x).re)
    (fun w hw => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt w (D.dc i m w hw)) le_rfl hx.1 hx.2
    fun w hw => by simp [(r w ⟨hw.1, hw.2.trans hx.2⟩).1]).symm
  have im : (D.c i x).im = (D.c i m).im := (const_cell (f := fun x => (D.c i x).im) (f' := fun x => (D.c' i m x).im)
    (fun w hw => Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt w (D.dc i m w hw)) le_rfl hx.1 hx.2
    fun w hw => by simp [(r w ⟨hw.1, hw.2.trans hx.2⟩).1]).symm
  exact ⟨Complex.ext re im, (const_cell (D.dh i m) le_rfl hx.1 hx.2 fun w hw => (r w ⟨hw.1, hw.2.trans hx.2⟩).2.1).symm,
    (const_cell (D.da i m) le_rfl hx.1 hx.2 fun w hw => (r w ⟨hw.1, hw.2.trans hx.2⟩).2.2).symm⟩

/-- For the lift a cell moves, or is vertical with nonzero slope `β p`, or rests. -/
theorem lift_kind (i) (m : ℤ) : D.Move i m ∨ (∃ β : ℝ, β ≠ 0 ∧ ∀ x ∈ Icc (m:ℝ) (m+1), ∃ p > 0, D.c' i m x = 0 ∧ D.h' i m x = β * p) ∨
    ∀ x ∈ Icc (m:ℝ) (m+1), D.c' i m x = 0 ∧ D.h' i m x = 0 ∧ D.a' i m x = 0 := by
  rcases D.kind i m with k | k | k
  · exact Or.inl k
  · obtain ⟨α, β, -, f, g⟩ := D.vert i m k
    by_cases b : β = 0
    · refine Or.inr (Or.inr fun x hx => ?_)
      obtain ⟨p, -, a1, -, a2, -⟩ := f x hx
      exact ⟨a1, by rw [a2, b, zero_mul], g (Or.inr b) x hx⟩
    · refine Or.inr (Or.inl ⟨β, b, fun x hx => ?_⟩)
      obtain ⟨p, p0, a1, -, a2, -⟩ := f x hx
      exact ⟨p, p0, a1, a2⟩
  · refine Or.inr (Or.inr fun x hx => ?_)
    obtain ⟨a, -, b, c, -⟩ := D.rest i m k x hx
    exact ⟨a, b, c⟩

theorem ht_one (i x) : D.ht 1 i x = D.h i x := by unfold ht; ring
theorem ht_zero (i x) : D.ht 0 i x = D.z i x := by unfold ht; ring

theorem fam'_one (i m x) : D.fam' e1 e2 v 1 i m x = pt e1 e2 v (D.c' i m x) (D.h' i m x) := by
  unfold fam'; congr 1; ring

theorem fam'_ne (F : Frame e1 e2 v) (i) (m : ℤ) (h : D.Move i m ∨ ∃ β : ℝ, β ≠ 0 ∧ ∀ x ∈ Icc (m:ℝ) (m+1), ∃ p > 0, D.c' i m x = 0 ∧ D.h' i m x = β * p) (x) (hx : x ∈ Icc (m:ℝ) (m+1)) :
    D.fam' e1 e2 v 1 i m x ≠ 0 := by
  rw [fam'_one]
  intro z
  have z0 : (0:E3) = pt e1 e2 v 0 0 := by simp [pt]
  rw [z0] at z
  obtain ⟨a, b⟩ := F.pt_inj z
  rcases h with h | ⟨β, β0, h⟩
  · obtain ⟨r, r0, e, -⟩ := (D.move i m h).1 x hx
    rw [e] at a
    rcases mul_eq_zero.1 a with h | h
    · exact r0.ne' (by exact_mod_cast h)
    · exact dir_ne _ h
  · obtain ⟨p, p0, -, e⟩ := h x hx
    rw [e] at b
    exact (mul_ne_zero β0 p0.ne') b

/-- the lift is piecewise regular -/
theorem fam_reg (F : Frame e1 e2 v) (i) : PieceReg (D.P i) (D.fam e1 e2 v 1 i) := by
  refine pieceReg_of_cells fun m => ?_
  rcases D.lift_kind i m with k | k | k
  · exact Or.inr ⟨_, D.fam_deriv_cont 1 i m, fun x hx => ⟨D.fam_deriv 1 i m x hx, D.fam'_ne F i m (Or.inl k) x hx⟩⟩
  · exact Or.inr ⟨_, D.fam_deriv_cont 1 i m, fun x hx => ⟨D.fam_deriv 1 i m x hx, D.fam'_ne F i m (Or.inr k) x hx⟩⟩
  · refine Or.inl fun x hx => ?_
    obtain ⟨a, b, -⟩ := D.rest_const i m k x hx
    unfold fam; rw [ht_one, ht_one, a, b]

/-- the straightened link is piecewise regular -/
theorem fam0_reg (F : Frame e1 e2 v) (i) : PieceReg (D.P i) (D.fam e1 e2 v 0 i) := by
  refine pieceReg_of_cells fun m => ?_
  have f0 : ∀ x, D.fam' e1 e2 v 0 i m x = pt e1 e2 v (D.c' i m x) (D.z' i m x) := fun x => by unfold fam'; congr 1; ring
  have z0 : (0:E3) = pt e1 e2 v 0 0 := by simp [pt]
  have still : (∀ x ∈ Icc (m:ℝ) (m+1), D.c' i m x = 0 ∧ D.z' i m x = 0) → ∀ x ∈ Icc (m:ℝ) (m+1), D.fam e1 e2 v 0 i x = D.fam e1 e2 v 0 i m := by
    intro r x hx
    have re : (D.c i x).re = (D.c i m).re := (const_cell (f := fun x => (D.c i x).re) (f' := fun x => (D.c' i m x).re)
      (fun w hw => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt w (D.dc i m w hw)) le_rfl hx.1 hx.2
      fun w hw => by simp [(r w ⟨hw.1, hw.2.trans hx.2⟩).1]).symm
    have im : (D.c i x).im = (D.c i m).im := (const_cell (f := fun x => (D.c i x).im) (f' := fun x => (D.c' i m x).im)
      (fun w hw => Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt w (D.dc i m w hw)) le_rfl hx.1 hx.2
      fun w hw => by simp [(r w ⟨hw.1, hw.2.trans hx.2⟩).1]).symm
    have z := const_cell (D.dz i m) le_rfl hx.1 hx.2 fun w hw => (r w ⟨hw.1, hw.2.trans hx.2⟩).2
    unfold fam; rw [ht_zero, ht_zero, Complex.ext re im, z]
  rcases D.kind i m with k | k | k
  · refine Or.inr ⟨_, D.fam_deriv_cont 0 i m, fun x hx => ⟨D.fam_deriv 0 i m x hx, fun z => ?_⟩⟩
    rw [f0, z0] at z
    obtain ⟨r, r0, e, -⟩ := (D.move i m k).1 x hx
    have a := (F.pt_inj z).1
    rw [e] at a
    rcases mul_eq_zero.1 a with h | h
    · exact r0.ne' (by exact_mod_cast h)
    · exact dir_ne _ h
  · obtain ⟨α, β, -, f, -⟩ := D.vert i m k
    by_cases a : α = 0
    · exact Or.inl (still fun x hx => by
        obtain ⟨p, -, a1, a2, -⟩ := f x hx
        exact ⟨a1, by rw [a2, a, zero_mul]⟩)
    · refine Or.inr ⟨_, D.fam_deriv_cont 0 i m, fun x hx => ⟨D.fam_deriv 0 i m x hx, fun z => ?_⟩⟩
      rw [f0, z0] at z
      obtain ⟨p, p0, -, a2, -⟩ := f x hx
      have b := (F.pt_inj z).2
      rw [a2] at b
      exact (mul_ne_zero a p0.ne') b
  · exact Or.inl (still fun x hx => ⟨(D.rest i m k x hx).1, (D.rest i m k x hx).2.1⟩)

theorem normal_eq (F : Frame e1 e2 v) (i x) : normalAt e1 e2 s ⟪D.fam e1 e2 v 1 i x, v⟫ = D.cno e1 e2 v i x := by
  unfold fam; rw [F.height_pt, ht_one, normalAt_eq (v := v)]; rfl

theorem dir_int (a b : ℝ) (k : ℤ) (h : a - b = k) : dir a = cos (π * (a - b)) * dir b := by
  have : a = b + k := by linarith
  have e : dir (k:ℝ) = cos (π * k) := by
    apply Complex.ext
    · rw [dir_re, Complex.ofReal_re]
    · rw [dir_im, Complex.ofReal_im, mul_comm, sin_int_mul_pi]
  rw [h, this, dir_add, e]; ring

/-- the lift is Legendrian -/
theorem fam_legendrian (F : Frame e1 e2 v) (i) : IsLegendrian e1 e2 v s (D.fam e1 e2 v 1 i) := by
  intro x T hT
  set m := ⌊x⌋
  have hx : x ∈ Icc (m:ℝ) (m+1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have e : T = D.fam' e1 e2 v 1 i m x :=
    (uniqueDiffOn_Icc (by linarith) x hx).eq_deriv _ hT.hasDerivWithinAt (D.fam_deriv 1 i m x hx)
  rw [D.normal_eq F, e, fam'_one]
  unfold cno
  rw [F.inner_pt, mul_zero, add_zero]
  change dot _ _ = 0
  rcases D.lift_kind i m with k | ⟨β, -, k⟩ | k
  · obtain ⟨f, q, hq⟩ := D.move i m k
    obtain ⟨r, -, e, -⟩ := f x hx
    have : dot (Complex.I * dir (D.a i x)) (dir (D.a i x)) = 0 := dot_I _
    rw [e, dot_smul_left, dir_int _ _ q (hq x hx), show Complex.I * ((cos (π * (s * D.h i x - D.a i x)) : ℝ) * dir (D.a i x))
      = (cos (π * (s * D.h i x - D.a i x)) : ℝ) * (Complex.I * dir (D.a i x)) by ring, dot_smul_right]
    unfold dot at this ⊢; linear_combination r * cos (π * (s * D.h i x - D.a i x)) * this
  · obtain ⟨p, -, z, -⟩ := k x hx
    rw [z]; simp [dot]
  · rw [(k x hx).1]; simp [dot]

/-- the half-twists at the cell `m` (up to sign) -/
noncomputable def X (i : Fin n) (m : ℤ) : ℝ := (D.h i (m+1) - D.h i m) - s * (D.a i (m+1) - D.a i m)

theorem rest_dir (F : Frame e1 e2 v) (i x y) (hr : ∀ w ∈ Icc x y, D.fam e1 e2 v 1 i w = D.fam e1 e2 v 1 i x) :
    (∀ w ∈ Icc x y, D.c i w = D.c i x) ∧ ∀ w ∈ Icc x y, D.a i w = D.a i x := by
  have hc : ∀ w ∈ Icc x y, D.c i w = D.c i x := fun w hw => (F.pt_inj (hr w hw)).1
  have hh : ∀ w ∈ Icc x y, D.ht 1 i w = D.ht 1 i x := fun w hw => (F.pt_inj (hr w hw)).2
  exact ⟨hc, (D.rest_ab i hc hh).2 (Or.inr rfl)⟩

theorem det_corner (F : Frame e1 e2 v) (i) (m : ℤ) (x) (hx : x ∈ Icc (m:ℝ) (m+1)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : D.Vert i m → 0 ≤ σ * D.h' i m x)
    (nz : D.fam' e1 e2 v 1 i m x ≠ 0) :
    0 < det3 (D.fam' e1 e2 v 1 i m x) (D.nor e1 e2 v i x) (pt e1 e2 v ((-(σ * (M+1)⁻¹) : ℝ) * dir (D.a i x)) 1) := by
  have M0 := D.M0
  have η0 : 0 < (M+1)⁻¹ := by positivity
  have η1 : M * (M+1)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  have key : det3 (D.fam' e1 e2 v 1 i m x) (D.nor e1 e2 v i x) (pt e1 e2 v ((-(σ * (M+1)⁻¹) : ℝ) * dir (D.a i x)) 1)
      = dot (D.c' i m x) (dir (D.a i x)) + σ * (M+1)⁻¹ * D.h' i m x := by
    rw [fam'_one]; unfold nor
    rw [F.det_pt, Complex.I_mul_re, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have := dot_self (dir (D.a i x))
    rw [norm_dir] at this
    unfold dot at this ⊢
    linear_combination σ * (M+1)⁻¹ * D.h' i m x * this
  rw [key]
  rcases D.kind i m with k | k | k
  · obtain ⟨r, r0, e, -, b⟩ := (D.move i m k).1 x hx
    rw [e, dot_dir, sub_self, mul_zero, cos_zero, mul_one]
    rw [abs_le] at b
    have : -(M * r * (M+1)⁻¹) ≤ σ * (M+1)⁻¹ * D.h' i m x := by
      rcases hσ with e | e <;> rw [e] <;> nlinarith
    have : M * r * (M+1)⁻¹ < r := by nlinarith
    linarith
  · obtain ⟨α, β, -, f, -⟩ := D.vert i m k
    obtain ⟨p, p0, z, -⟩ := f x hx
    have h1 := hs k
    have h2 : D.h' i m x ≠ 0 := fun h => nz (by rw [fam'_one, z, h]; simp [pt])
    have h3 : 0 < σ * D.h' i m x := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero (by rcases hσ with e | e <;> rw [e] <;> norm_num) h2))
    rw [z]
    have : dot 0 (dir (D.a i x)) = 0 := by simp [dot]
    rw [this]; nlinarith
  · exfalso
    apply nz
    obtain ⟨a, -, b, -⟩ := D.rest i m k x hx
    rw [fam'_one, a, b]; simp [pt]

theorem corner (F : Frame e1 e2 v) (i) : ∀ x y, x ≤ y → (∀ w ∈ Icc x y, D.fam e1 e2 v 1 i w = D.fam e1 e2 v 1 i x) → ∀ T T' : E3, T ≠ 0 → T' ≠ 0 →
    HasDerivWithinAt (D.fam e1 e2 v 1 i) T (Iic x) x → HasDerivWithinAt (D.fam e1 e2 v 1 i) T' (Ici y) y →
    ∃ w, 0 < det3 T (D.nor e1 e2 v i x) w ∧ 0 < det3 T' (D.nor e1 e2 v i x) w := by
  intro x y xy hr T T' T0 T0' dT dT'
  obtain ⟨hc, ha⟩ := D.rest_dir F i x y hr
  obtain ⟨σ, hσ, δ, δ0, sg'⟩ := D.same_sign i x y 1 1 (Or.inl rfl) hc
  have sg : ∀ m : ℤ, D.Vert i m → (m:ℝ) < y + δ → x - δ < m + 1 → ∀ w ∈ Icc (m:ℝ) (m+1), 0 ≤ σ * D.h' i m w := fun m hv a b w hw => by
    have := sg' m hv a b 1 (by simp) (by simpa using δ0) w hw
    simpa using this
  have ay := ha y ⟨xy, le_rfl⟩
  refine ⟨pt e1 e2 v ((-(σ * (M+1)⁻¹) : ℝ) * dir (D.a i x)) 1, ?_, ?_⟩
  · set m : ℤ := ⌈x⌉ - 1 with hm
    have l : (m:ℝ) < x := by rw [hm]; push_cast; linarith [Int.ceil_lt_add_one x]
    have u : x ≤ (m:ℝ) + 1 := by rw [hm]; push_cast; linarith [Int.le_ceil x]
    have e : T = D.fam' e1 e2 v 1 i m x :=
      (uniqueDiffOn_Icc l x ⟨l.le, le_rfl⟩).eq_deriv _ (dT.mono Icc_subset_Iic_self)
        ((D.fam_deriv 1 i m x ⟨l.le, u⟩).mono (Icc_subset_Icc le_rfl u))
    rw [e] at T0 ⊢
    exact D.det_corner F i m x ⟨l.le, u⟩ σ hσ (fun h => sg m h (by linarith) (by linarith) x ⟨l.le, u⟩) T0
  · set m : ℤ := ⌊y⌋ with hm
    have l : (m:ℝ) ≤ y := Int.floor_le y
    have u : y < (m:ℝ) + 1 := Int.lt_floor_add_one y
    have e : T' = D.fam' e1 e2 v 1 i m y :=
      (uniqueDiffOn_Icc u y ⟨le_rfl, u.le⟩).eq_deriv _ (dT'.mono Icc_subset_Ici_self)
        ((D.fam_deriv 1 i m y ⟨l, u.le⟩).mono (Icc_subset_Icc l le_rfl))
    have ν : D.nor e1 e2 v i x = D.nor e1 e2 v i y := by unfold nor; rw [ay]
    rw [e] at T0' ⊢
    rw [ν, ← ay]
    exact D.det_corner F i m y ⟨l, u.le⟩ σ hσ (fun h => sg m h (by linarith) (by linarith) y ⟨l, u.le⟩) T0'

/-- one cell of the comparison of the two framings -/
theorem cell_turn (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) (i) (m : ℤ) : ∃ N : ℤ, |(N:ℝ)| = |D.X i m| ∧
    ((N = 0 ∧ ∀ x ∈ Icc (m:ℝ) (m+1), D.fam e1 e2 v 1 i x = D.fam e1 e2 v 1 i m ∧ D.nor e1 e2 v i x = D.nor e1 e2 v i m ∧ D.cno e1 e2 v i x = D.cno e1 e2 v i m) ∨
    ∃ T μ : ℝ → E3, ∃ φ : ℝ → ℝ, ContinuousOn T (Icc (m:ℝ) (m+1)) ∧ ContinuousOn μ (Icc (m:ℝ) (m+1)) ∧
      ContinuousOn φ (Icc (m:ℝ) (m+1)) ∧ φ (m+1) - φ m = π * N ∧
      D.cno e1 e2 v i m = cos (φ m) • D.nor e1 e2 v i m ∧ D.cno e1 e2 v i (m+1) = cos (φ (m+1)) • D.nor e1 e2 v i (m+1) ∧
      sin (φ m) = 0 ∧
      ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt (D.fam e1 e2 v 1 i) (T x) (Icc (m:ℝ) (m+1)) x ∧ 0 < det3 (T x) (D.nor e1 e2 v i x) (μ x) ∧
        ∃ r : ℝ, D.cno e1 e2 v i x = cos (φ x) • D.nor e1 e2 v i x + sin (φ x) • μ x + r • T x) := by
  have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
  obtain ⟨k0, hk0⟩ := D.int i m
  obtain ⟨k1, hk1⟩ := D.int i (m+1)
  push_cast at hk1
  have hX : s * D.X i m = k1 - k0 := by unfold X; linear_combination hk1 - hk0 + (D.a i m - D.a i (m+1)) * ss
  have absX : |D.X i m| = |(k1:ℝ) - k0| := by
    have : |s| = 1 := by rcases hs with e | e <;> rw [e] <;> simp
    rw [← hX, abs_mul, this, one_mul]
  -- `cno` in terms of `nor`
  have rel : ∀ x (k : ℤ), s * D.h i x - D.a i x = k → D.cno e1 e2 v i x = cos (π * (s * D.h i x - D.a i x)) • D.nor e1 e2 v i x := by
    intro x k hk
    unfold cno nor
    rw [pt_smul, dir_int _ _ k hk]; congr 1
    · ring
    · ring
  rcases D.lift_kind i m with k | ⟨β, β0, k⟩ | k
  · obtain ⟨f, q, hq⟩ := D.move i m k
    have q0 : (q:ℝ) = k0 := by rw [← hq m ⟨le_rfl, by linarith⟩, hk0]
    have q1 : (q:ℝ) = k1 := by rw [← hq (m+1) ⟨by linarith, le_rfl⟩, hk1]
    refine ⟨0, by rw [absX, ← q0, ← q1]; simp, Or.inr ⟨D.fam' e1 e2 v 1 i m, fun _ => pt e1 e2 v 0 1, fun _ => π * q,
      D.fam_deriv_cont 1 i m, continuousOn_const, continuousOn_const, by simp, ?_, ?_, ?_, ?_⟩⟩
    · rw [rel m k0 hk0, hk0, q0]
    · rw [rel (m+1) k1 hk1, hk1, q1]
    · rw [mul_comm, sin_int_mul_pi]
    · intro x hx
      refine ⟨D.fam_deriv 1 i m x hx, ?_, 0, ?_⟩
      · obtain ⟨r, r0, e, -⟩ := f x hx
        rw [fam'_one]; unfold nor
        rw [F.det_pt, Complex.I_mul_re, Complex.I_mul_im]
        have : dot (D.c' i m x) (dir (D.a i x)) = r := by rw [e, dot_dir]; simp
        unfold dot at this
        simp only [Complex.zero_re, Complex.zero_im]; linarith
      · rw [rel x q (hq x hx), hq x hx, mul_comm π, sin_int_mul_pi]; simp
  · obtain ⟨σ, hσ, sβ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * β := by
      rcases lt_or_gt_of_ne β0 with l | l
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have f : ∀ x ∈ Icc (m:ℝ) (m+1), D.c' i m x = 0 ∧ 0 < σ * D.h' i m x := fun x hx => by
      obtain ⟨p, p0, a, b⟩ := k x hx
      exact ⟨a, by rw [b, ← mul_assoc]; exact mul_pos sβ p0⟩
    have σσ : σ * σ = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
    obtain ⟨σ', hσ'⟩ : ∃ σ' : ℤ, (σ' : ℝ) = σ := by
      rcases hσ with e | e
      · exact ⟨1, by rw [e]; simp⟩
      · exact ⟨-1, by rw [e]; simp⟩
    have cosσ : ∀ y, cos (σ * y) = cos y := fun y => by rcases hσ with e | e <;> rw [e] <;> simp
    have sinσ : ∀ y, sin (σ * y) = σ * sin y := fun y => by rcases hσ with e | e <;> rw [e] <;> simp
    refine ⟨σ' * (k1 - k0), ?_, Or.inr ⟨D.fam' e1 e2 v 1 i m, fun x => pt e1 e2 v ((-σ : ℝ) * dir (D.a i x)) 1,
      fun x => σ * (π * (s * D.h i x - D.a i x)), D.fam_deriv_cont 1 i m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · push_cast; rw [hσ', absX, abs_mul]; rcases hσ with e | e <;> rw [e] <;> simp
    · exact continuousOn_pt (continuous_const.mul (dir_cont.comp (D.cont_a i))).continuousOn continuousOn_const
    · have a := D.cont_a i
      have b := D.cont_h i
      exact Continuous.continuousOn (by fun_prop)
    · beta_reduce; push_cast; rw [hσ', hk0, hk1]; ring
    · rw [cosσ]; exact rel m k0 hk0
    · rw [cosσ]; exact rel (m+1) k1 hk1
    · beta_reduce; rw [sinσ, hk0, mul_comm π, sin_int_mul_pi, mul_zero]
    · intro x hx
      obtain ⟨z, p⟩ := f x hx
      have hne : D.h' i m x ≠ 0 := fun e => by rw [e, mul_zero] at p; exact lt_irrefl _ p
      have dd := dot_self (dir (D.a i x))
      rw [norm_dir] at dd
      refine ⟨D.fam_deriv 1 i m x hx, ?_, -σ * sin (π * (s * D.h i x - D.a i x)) / D.h' i m x, ?_⟩
      · rw [fam'_one, z]; unfold nor
        rw [F.det_pt, Complex.I_mul_re, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        unfold dot at dd
        simp only [Complex.zero_re, Complex.zero_im]
        have : (0:ℝ) * ((dir (D.a i x)).re * 1 - 0 * (-σ * (dir (D.a i x)).im)) + 0 * (0 * (-σ * (dir (D.a i x)).re) - -(dir (D.a i x)).im * 1)
            + D.h' i m x * (-(dir (D.a i x)).im * (-σ * (dir (D.a i x)).im) - (dir (D.a i x)).re * (-σ * (dir (D.a i x)).re)) = σ * D.h' i m x := by
          linear_combination σ * D.h' i m x * dd
        rw [this]; exact p
      · beta_reduce
        rw [cosσ, sinσ, fam'_one, z]
        set ψ := π * (s * D.h i x - D.a i x) with hψ
        have split : dir (s * D.h i x) = (cos ψ + sin ψ * Complex.I) * dir (D.a i x) := by
          have : s * D.h i x = (s * D.h i x - D.a i x) + D.a i x := by ring
          conv_lhs => rw [this, dir_add]
          congr 1
          unfold dir
          rw [← hψ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        unfold cno nor
        rw [pt_smul, pt_smul, pt_smul, pt_add, pt_add, split]
        congr 1
        · have : (σ:ℂ) * σ = 1 := by exact_mod_cast σσ
          have II := Complex.I_mul_I
          push_cast
          linear_combination Complex.sin ψ * dir (D.a i x) * II + Complex.sin ψ * dir (D.a i x) * this
        · field_simp; ring
  · have c := D.rest_const i m k
    refine ⟨0, ?_, Or.inl ⟨rfl, fun x hx => ?_⟩⟩
    · obtain ⟨-, a, b⟩ := c (m+1) ⟨by linarith, le_rfl⟩
      unfold X; rw [a, b]; simp
    · obtain ⟨a, b, c⟩ := c x hx
      unfold fam nor cno; rw [ht_one, ht_one, a, b, c]; exact ⟨rfl, rfl, rfl⟩

open Classical in
/-- **The contact framing of the lift**: a part that depends only on the straightened link, plus half the signed twists. -/
theorem framing (LI : LinkingInvariance) (FC : FramingChange) (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) :
    ∃ S : ℝ, |S| ≤ (1/2) * ∑ i, ∑ m ∈ Finset.range (D.P i), |D.X i m| ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      contactFraming e1 e2 v s (fun i => (D.P i : ℝ)) (D.fam e1 e2 v 1) ε
        = (∑ i, ∑ j, if i = j then gauss (D.P i) (D.P i) (D.fam e1 e2 v 0 i) (fun x => D.fam e1 e2 v 0 i x + ε • D.psh e1 e2 v 1 i x)
            else gauss (D.P i) (D.P j) (D.fam e1 e2 v 0 i) (D.fam e1 e2 v 0 j)) + S := by
  have P0 : ∀ i, (0:ℝ) < D.P i := fun i => by exact_mod_cast D.P_pos i
  choose N hN cells using fun i (m : ℕ) => D.cell_turn F hs i m
  have RT : ∀ i, RelativeTurn (D.P i) (D.fam e1 e2 v 1 i) (D.nor e1 e2 v i) (D.cno e1 e2 v i) (D.P i) (fun j => (j:ℝ)) (N i) := fun i =>
    { pos := P0 i
      mono := fun j _ => by push_cast; linarith
      closed := by simp
      per := D.fam_per 1 i
      perν := D.per_nor i
      perν' := D.per_cno i
      contν := D.cont_nor i
      contν' := D.cont_cno i
      smoothν := fun j _ => by simpa using D.nor_C1 (e1 := e1) (e2 := e2) (v := v) i j
      smoothν' := fun j _ => by simpa using D.cno_C1 (e1 := e1) (e2 := e2) (v := v) i j
      simple := fun x y e => by
        obtain ⟨-, m, h⟩ := D.fam_simple F ⟨zero_le_one, le_rfl⟩ i i x y e
        exact ⟨m, fun w hw => h w hw⟩
      corner := D.corner F i
      piece := fun j _ => by simpa using cells i j }
  refine ⟨∑ i, (1/2) * ∑ j ∈ Finset.range (D.P i), (N i j : ℝ), ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by norm_num)
    exact (hN i j).le
  have E1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.cno e1 e2 v i x)
      = gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.nor e1 e2 v i x) + (1/2) * ∑ j ∈ Finset.range (D.P i), (N i j : ℝ) :=
    eventually_all.2 fun i => FC _ _ _ _ _ _ _ (RT i)
  have E2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ t ∈ I01, ∀ l ∈ I01, (l = 1 ∨ t = 1) → ∀ x y,
      D.fam e1 e2 v t i x ≠ D.fam e1 e2 v t i y + ε • D.psh e1 e2 v l i y :=
    eventually_all.2 fun i => D.push_disjoint F i
  have E3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → ∀ t ∈ I01, ∀ x y,
      D.fam e1 e2 v t i x ≠ D.fam e1 e2 v t j y + (t * ε) • D.cno e1 e2 v j y :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases ij : i = j
      · exact Eventually.of_forall fun ε h => absurd ij h
      · exact (D.push_other F ij).mono fun ε h _ => h
  filter_upwards [E1, E2, E3] with ε h1 h2 h3
  unfold contactFraming
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [if_pos rfl]
    simp only [D.normal_eq F]
    rw [h1 i]
    have cn := D.cont_psh (e1 := e1) (e2 := e2) (v := v) i
    have o1 : (1:ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
    have t1 := LI (D.P i) (D.P i) (fun _ => D.fam e1 e2 v 1 i) (fun l x => D.fam e1 e2 v 1 i x + ε • D.psh e1 e2 v l i x) (P0 i) (P0 i)
      (((D.cont_fam i).comp (Continuous.prodMk_right (1:ℝ))).comp continuous_snd)
      ((((D.cont_fam i).comp (Continuous.prodMk_right (1:ℝ))).comp continuous_snd).add (cn.const_smul ε)) (fun _ => D.fam_per 1 i)
      (fun l x => by beta_reduce; rw [D.fam_per 1 i x, D.per_psh l i x]) (fun l hl x y => h2 i 1 o1 l hl (Or.inr rfl) x y)
      (pieceC1_of_cells (D.fam_C1 1 i)) (pieceC1_of_cells (D.fam_C1 1 i))
      (pieceC1_of_cells fun m => (D.fam_C1 1 i m).add ((D.psh_C1 0 i m).const_smul ε))
      (pieceC1_of_cells fun m => (D.fam_C1 1 i m).add ((D.psh_C1 1 i m).const_smul ε))
    have t2 := LI (D.P i) (D.P i) (fun t => D.fam e1 e2 v t i) (fun t x => D.fam e1 e2 v t i x + ε • D.psh e1 e2 v 1 i x) (P0 i) (P0 i)
      (D.cont_fam i) ((D.cont_fam i).add (((cn.comp (Continuous.prodMk_right (1:ℝ))).comp continuous_snd).const_smul ε)) (fun t => D.fam_per t i)
      (fun t x => by beta_reduce; rw [D.fam_per t i x, D.per_psh 1 i x]) (fun t ht x y => h2 i t ht 1 o1 (Or.inl rfl) x y)
      (pieceC1_of_cells (D.fam_C1 0 i)) (pieceC1_of_cells (D.fam_C1 1 i))
      (pieceC1_of_cells fun m => (D.fam_C1 0 i m).add ((D.psh_C1 1 i m).const_smul ε))
      (pieceC1_of_cells fun m => (D.fam_C1 1 i m).add ((D.psh_C1 1 i m).const_smul ε))
    have pz : ∀ x, D.psh e1 e2 v 0 i x = D.nor e1 e2 v i x := fun x => congrFun (D.psh_zero i) x
    simp only [pz] at t1
    rw [t1, t2]; ring
  · intro j _ ji
    rw [if_neg (Ne.symm ji)]
    simp only [D.normal_eq F]
    have cn := D.cont_cno (e1 := e1) (e2 := e2) (v := v) j
    have := LI (D.P i) (D.P j) (fun t => D.fam e1 e2 v t i) (fun t x => D.fam e1 e2 v t j x + (t * ε) • D.cno e1 e2 v j x) (P0 i) (P0 j)
      (D.cont_fam i) ((D.cont_fam j).add ((continuous_fst.mul continuous_const).smul (cn.comp continuous_snd))) (fun t => D.fam_per t i)
      (fun t x => by beta_reduce; rw [D.fam_per t j x, D.per_cno j x]) (fun t ht x y => h3 i j (Ne.symm ji) t ht x y)
      (pieceC1_of_cells (D.fam_C1 0 i)) (pieceC1_of_cells (D.fam_C1 1 i))
      (pieceC1_of_cells fun m => (D.fam_C1 0 j m).add ((D.cno_C1 j m).const_smul (0 * ε)))
      (pieceC1_of_cells fun m => (D.fam_C1 1 j m).add ((D.cno_C1 j m).const_smul (1 * ε)))
    simp only [zero_mul, zero_smul, add_zero, one_mul] at this
    rw [this, sub_self]
  · simp
end Cells

/-- **The arc index is at most half the number of half-twists of the two lifts.** -/
theorem arcIndex_le (IE : IsotopyExtension) (LI : LinkingInvariance) (FC : FramingChange) (DP : DynnikovPrasolov)
    {n : ℕ} {M q : ℝ} (R : Cells n M q 1) (L : Cells n M q (-1)) (hP : R.P = L.P) (hc : R.c = L.c) (hz : R.z = L.z) (hb : R.b = L.b)
    {e1 e2 v : E3} (F : Frame e1 e2 v) (K : Link) (hK : HasType K (fun i => (R.P i : ℝ)) (R.fam e1 e2 v 0)) :
    (K.arcIndex : ℝ) ≤ (1/2) * ∑ i, ∑ m ∈ Finset.range (R.P i), (|R.X i m| + |L.X i m|) := by
  have f0 : L.fam e1 e2 v 0 = R.fam e1 e2 v 0 := by
    funext i x; unfold Cells.fam; rw [L.ht_zero, R.ht_zero, hc, hz]
  have nn : ∀ i, L.psh e1 e2 v 1 i = R.psh e1 e2 v 1 i := fun i => by funext x; unfold Cells.psh Cells.mix; rw [hb]; simp
  obtain ⟨SR, bR, eR⟩ := R.framing LI FC F (Or.inl rfl)
  obtain ⟨SL, bL, eL⟩ := L.framing LI FC F (Or.inr rfl)
  have hK' : HasType K (fun i => (L.P i : ℝ)) (L.fam e1 e2 v 0) := by rw [f0, ← hP]; exact hK
  have tR := IE n _ _ (R.regular F) (fun i => R.fam_reg F i) K hK
  have tL := IE n _ _ (L.regular F) (fun i => L.fam_reg F i) K hK'
  have regL : ∀ i, PieceReg ((R.P i : ℕ) : ℝ) (L.fam e1 e2 v 1 i) := fun i => by rw [hP]; exact L.fam_reg F i
  have main := DP n (fun i => (R.P i : ℝ)) _ _ K e1 e2 v F (fun i => Nat.cast_pos.2 (R.P_pos i)) tR (by rw [hP]; exact tL)
    (fun i => R.fam_reg F i) regL (fun i => R.fam_legendrian F i) (fun i => L.fam_legendrian F i)
  obtain ⟨ε, h1, h2, h3⟩ := (main.and (eR.and eL)).exists
  rw [f0] at h3
  simp only [nn] at h3
  rw [hP] at h1 h2
  rw [h2, h3] at h1
  rw [abs_le] at bR bL
  have : ∑ i, ∑ m ∈ Finset.range (R.P i), (|R.X i m| + |L.X i m|)
      = ∑ i, ∑ m ∈ Finset.range (R.P i), |R.X i m| + ∑ i, ∑ m ∈ Finset.range (L.P i), |L.X i m| := by
    rw [hP]; simp only [Finset.sum_add_distrib]
  rw [this]; linarith [bR.2, bL.1]
end Ropelength
