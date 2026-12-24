/- Isotopies of space given by explicit formulas; a linear map of positive determinant is isotopic to the identity. -/
import Ropelength.Published
import Mathlib.LinearAlgebra.Matrix.Transvection
open Real Set Matrix
open scoped RealInnerProductSpace

namespace Ropelength

/-- a continuous family of homeomorphisms, with the inverses -/
structure Fam (f g : ℝ → E3 → E3) : Prop where
  cf : Continuous fun q : ℝ × E3 => f q.1 q.2
  cg : Continuous fun q : ℝ × E3 => g q.1 q.2
  gf : ∀ t x, g t (f t x) = x
  fg : ∀ t x, f t (g t x) = x

theorem Fam.comp {f g f' g' : ℝ → E3 → E3} (F : Fam f g) (F' : Fam f' g') : Fam (fun t x => f t (f' t x)) (fun t x => g' t (g t x)) where
  cf := F.cf.comp (continuous_fst.prodMk F'.cf)
  cg := F'.cg.comp (continuous_fst.prodMk F.cg)
  gf t x := by rw [F.gf, F'.gf]
  fg t x := by rw [F'.fg, F.fg]

def Fam.homeo {f g : ℝ → E3 → E3} (F : Fam f g) (t : ℝ) : E3 ≃ₜ E3 where
  toFun := f t
  invFun := g t
  left_inv := F.gf t
  right_inv := F.fg t
  continuous_toFun := F.cf.comp (Continuous.prodMk_right t)
  continuous_invFun := F.cg.comp (Continuous.prodMk_right t)

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def mv (M : M3) (x : E3) : E3 := WithLp.toLp 2 (M *ᵥ x.ofLp)
theorem mv_mul (M N : M3) (x : E3) : mv M (mv N x) = mv (M * N) x := by simp [mv, Matrix.mulVec_mulVec]
theorem mv_one (x : E3) : mv 1 x = x := by simp [mv]
theorem mv_apply (M : M3) (x : E3) (i) : mv M x i = M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2 := by
  simp [mv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem cont_mv {Z : Type*} [TopologicalSpace Z] {M : Z → M3} {x : Z → E3} (hM : Continuous M) (hx : Continuous x) : Continuous fun z => mv (M z) (x z) :=
  (PiLp.continuous_toLp 2 _).comp (hM.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hx))

theorem fam_of_path {γ : ℝ → M3} (c : Continuous γ) (d : ∀ t, (γ t).det ≠ 0) : Fam (fun t => mv (γ t)) (fun t => mv (γ t)⁻¹) where
  cf := cont_mv (c.comp continuous_fst) continuous_snd
  cg := by
    refine cont_mv (Continuous.comp (g := fun t => (γ t)⁻¹) ?_ continuous_fst) continuous_snd
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (c.matrix_det.inv₀ d).smul c.matrix_adjugate
  gf t x := by rw [mv_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (d t)), mv_one]
  fg t x := by rw [mv_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (d t)), mv_one]

/-- the reflection in the plane z = 0 -/
def Rz : M3 := !![1,0,0;0,1,0;0,0,-1]

/-- joined to the identity or to a reflection through invertible matrices -/
def Joins (M : M3) : Prop := ∃ γ : ℝ → M3, Continuous γ ∧ (∀ t, (γ t).det ≠ 0) ∧ γ 1 = M ∧ (γ 0 = 1 ∨ γ 0 = Rz)

theorem Joins.mul {M N : M3} : Joins M → Joins N → Joins (M * N) := fun ⟨γ, c, d, e, s⟩ ⟨γ', c', d', e', s'⟩ => by
  refine ⟨fun t => γ t * γ' t, c.matrix_mul c', fun t => by rw [det_mul]; exact mul_ne_zero (d t) (d' t), by beta_reduce; rw [e, e'], ?_⟩
  have rr : Rz * Rz = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three]
  beta_reduce
  rcases s with s | s <;> rcases s' with s' | s' <;> rw [s, s'] <;> simp [rr]

theorem cont_mat {γ : ℝ → M3} (h : ∀ i j, Continuous fun t => γ t i j) : Continuous γ := continuous_pi fun i => continuous_pi fun j => h i j

theorem joins_neg (i : Fin 3) : Joins (Matrix.diagonal (Function.update 1 i (-1))) := by
  fin_cases i
  · refine ⟨fun t => !![cos (π*t),0,sin (π*t);0,1,0;sin (π*t),0,-cos (π*t)], cont_mat fun i j => ?_, fun t => ?_, ?_, Or.inr ?_⟩
    · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    · rw [det_fin_three]; simp; nlinarith [sin_sq_add_cos_sq (π*t)]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Function.update]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]
  · refine ⟨fun t => !![1,0,0;0,cos (π*t),sin (π*t);0,sin (π*t),-cos (π*t)], cont_mat fun i j => ?_, fun t => ?_, ?_, Or.inr ?_⟩
    · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    · rw [det_fin_three]; simp; nlinarith [sin_sq_add_cos_sq (π*t)]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Function.update]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Rz]
  · refine ⟨fun _ => Rz, continuous_const, fun t => ?_, ?_, Or.inr rfl⟩
    · rw [det_fin_three]; simp [Rz]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.diagonal_apply, Function.update]

theorem joins_pos (D : Fin 3 → ℝ) (h : ∀ i, 0 < D i) : Joins (Matrix.diagonal D) := by
  refine ⟨fun t => Matrix.diagonal fun i => exp (t * log (D i)), ?_, fun t => ?_, ?_, Or.inl ?_⟩
  · exact Continuous.matrix_diagonal (continuous_pi fun i => by fun_prop)
  · rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => (exp_pos _).ne'
  · beta_reduce; congr 1; funext i; rw [one_mul, exp_log (h i)]
  · simp

theorem joins_all (M : M3) (h : M.det ≠ 0) : Joins M := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero Joins M h (fun D hD => ?_) (fun T => ?_) fun A B _ _ => Joins.mul
  · have hD' : ∀ i, D i ≠ 0 := fun i => by rw [det_diagonal] at hD; exact Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
    have one : ∀ i, Joins (Matrix.diagonal (Function.update 1 i (SignType.sign (D i) : ℝ))) := fun i => by
      rcases lt_or_gt_of_ne (hD' i) with c | c
      · rw [sign_neg c]; simpa using joins_neg i
      · rw [sign_pos c]
        exact joins_pos _ fun j => by by_cases e : j = i <;> simp [Function.update, e]
    have := ((one 0).mul ((one 1).mul (one 2))).mul (joins_pos (fun i => |D i|) fun i => abs_pos.2 (hD' i))
    convert this using 1
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    fin_cases i <;> simp [Function.update, sign_mul_abs]
  · refine ⟨fun t => Matrix.transvection T.i T.j (t * T.c), ?_, fun t => ?_, ?_, Or.inl ?_⟩
    · refine cont_mat fun i j => ?_
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
      refine continuous_const.add ?_
      split <;> fun_prop
    · rw [Matrix.det_transvection_of_ne _ _ T.hij]; exact one_ne_zero
    · beta_reduce; rw [one_mul]; rfl
    · simp

/-- **A linear map of positive determinant is isotopic to the identity.** -/
theorem exists_path (M : M3) (h : 0 < M.det) : ∃ γ : ℝ → M3, Continuous γ ∧ (∀ t, (γ t).det ≠ 0) ∧ γ 1 = M ∧ γ 0 = 1 := by
  obtain ⟨γ, c, d, e, s⟩ := joins_all M h.ne'
  refine ⟨γ, c, d, e, s.resolve_right fun r => ?_⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) c.matrix_det.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨by rw [r, det_fin_three]; simp [Rz], by rw [e]; exact h.le⟩)
  exact d t ht

/-! ### The coordinates -/
section
variable (e1 e2 v : E3) (s : ℝ)

noncomputable def ang (p : E3) : ℝ := π * (s * ⟪p, v⟫)
/-- the coordinates in which `ker (cos dy - sin dx)` is the standard contact structure `ker (x dy + dz)`; for `s = 1` they reverse the orientation -/
noncomputable def ctc (p : E3) : E3 :=
  !₂[⟪p, e1⟫ * cos (ang v s p) + ⟪p, e2⟫ * sin (ang v s p), ang v s p, -(⟪p, e1⟫ * sin (ang v s p)) + ⟪p, e2⟫ * cos (ang v s p)]
/-- the same, with the orientation kept -/
noncomputable def ctx (p : E3) : E3 := !₂[ctc e1 e2 v s p 0, ctc e1 e2 v s p 1, -s * ctc e1 e2 v s p 2]

noncomputable def frm : M3 := !![e1 0, e1 1, e1 2; π * s * v 0, π * s * v 1, π * s * v 2; -s * e2 0, -s * e2 1, -s * e2 2]
/-- rotation about the y-axis, by an angle that grows with y -/
noncomputable def wr (c : ℝ) (x : E3) : E3 := !₂[x 0 * cos (c * x 1) - x 2 * sin (c * x 1), x 1, x 0 * sin (c * x 1) + x 2 * cos (c * x 1)]

theorem wr_inv (c x) : wr (-c) (wr c x) = x := by
  have h := sin_sq_add_cos_sq (c * x 1)
  ext i; fin_cases i
  · simp [wr]; linear_combination (x 0) * h
  · simp [wr]
  · simp [wr]; linear_combination (x 2) * h

theorem wr_cont : Continuous fun q : ℝ × E3 => wr q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem inner_coord (p a : E3) : ⟪p, a⟫ = a 0 * p 0 + a 1 * p 1 + a 2 * p 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- the coordinate change is isotopic to the identity -/
theorem ctx_isotopy (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) : ∃ f g : ℝ → E3 → E3, Fam f g ∧ (∀ x, f 0 x = x) ∧ ∀ x, f 1 x = ctx e1 e2 v s x := by
  have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have det : 0 < (frm e1 e2 v s).det := by
    have : (frm e1 e2 v s).det = π := by
      have h := F.det_one
      rw [det3_coord] at h
      have e : (frm e1 e2 v s).det = e1 0 * (π * s * v 1) * (-s * e2 2) - e1 0 * (π * s * v 2) * (-s * e2 1) - e1 1 * (π * s * v 0) * (-s * e2 2)
          + e1 1 * (π * s * v 2) * (-s * e2 0) + e1 2 * (π * s * v 0) * (-s * e2 1) - e1 2 * (π * s * v 1) * (-s * e2 0) := det_fin_three _
      rw [e]
      linear_combination (s * s * π) * h + π * ss
    rw [this]; exact pi_pos
  obtain ⟨γ, c, d, γ1, γ0⟩ := exists_path _ det
  have W : Fam (fun t => wr (s * t)) (fun t => wr (-(s * t))) := by
    refine ⟨wr_cont.comp (f := fun q : ℝ × E3 => (s * q.1, q.2)) (by fun_prop), wr_cont.comp (f := fun q : ℝ × E3 => (-(s * q.1), q.2)) (by fun_prop),
      fun t x => wr_inv _ x, fun t x => ?_⟩
    have := wr_inv (-(s * t)) x; rwa [neg_neg] at this
  refine ⟨_, _, W.comp (fam_of_path c d), fun x => ?_, fun x => ?_⟩
  · beta_reduce; rw [γ0, mv_one]; ext i; fin_cases i <;> simp [wr]
  · beta_reduce; rw [γ1, mul_one]
    have m0 : mv (frm e1 e2 v s) x 0 = ⟪x, e1⟫ := by rw [mv_apply, inner_coord]; rfl
    have m1 : mv (frm e1 e2 v s) x 1 = ang v s x := by rw [mv_apply]; unfold ang; rw [inner_coord]; change π * s * v 0 * x 0 + π * s * v 1 * x 1 + π * s * v 2 * x 2 = _; ring
    have m2 : mv (frm e1 e2 v s) x 2 = -s * ⟪x, e2⟫ := by rw [mv_apply, inner_coord]; change -s * e2 0 * x 0 + -s * e2 1 * x 1 + -s * e2 2 * x 2 = _; ring
    unfold wr; rw [m0, m1, m2]
    have sn : sin (s * ang v s x) = s * sin (ang v s x) := by rcases hs with h | h <;> subst h <;> simp
    have cn : cos (s * ang v s x) = cos (ang v s x) := by rcases hs with h | h <;> subst h <;> simp
    rw [sn, cn]
    ext i; fin_cases i
    · simp [ctx, ctc]; linear_combination (⟪x, e2⟫ * sin (ang v s x)) * ss
    · simp [ctx, ctc]
    · simp [ctx, ctc]; ring
end
end Ropelength
