/- The Gauss integral under change of parameter, reflection, and isotopy of space. -/
import Ropelength.LinkingInv
import Ropelength.LinIso
open Real Set Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace Ropelength

theorem Curve.scale {P ℓ : ℝ} {a a' : ℝ → E3} (P0 : 0 < P) (l0 : 0 < ℓ) (h : Curve ℓ a a') :
    Curve P (fun x => a (ℓ/P * x)) (fun x => (ℓ/P) • a' (ℓ/P * x)) := by
  have c0 : ℓ/P ≠ 0 := (div_pos l0 P0).ne'
  obtain ⟨C, C0, hC⟩ := h.bdd
  obtain ⟨S, hS, dS⟩ := h.der
  refine ⟨h.cont.comp (by fun_prop), fun x => ?_, (h.meas.comp (by fun_prop : Measurable fun x : ℝ => ℓ/P * x)).const_smul (ℓ/P), ⟨|ℓ/P| * C, by positivity, fun x => ?_⟩, ⟨(fun x => ℓ/P * x) ⁻¹' S, ?_, fun x hx => ?_⟩⟩
  · beta_reduce; rw [mul_add, div_mul_cancel₀ _ P0.ne']; exact h.per _
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · exact hS.preimage (mul_right_injective₀ c0)
  · have d : HasDerivAt (fun x : ℝ => ℓ/P * x) (ℓ/P) x := by simpa using (hasDerivAt_id x).const_mul (ℓ/P)
    exact (dS _ hx).scomp x d

theorem gauss_scale {P Q ℓ m : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) (l0 : 0 < ℓ) (m0 : 0 < m) (a b : ℝ → E3) :
    gauss P Q (fun x => a (ℓ/P * x)) (fun y => b (m/Q * y)) = gauss ℓ m a b := by
  have c0 : ℓ/P ≠ 0 := (div_pos l0 P0).ne'
  have d0 : m/Q ≠ 0 := (div_pos m0 Q0).ne'
  unfold gauss; congr 1
  let F : ℝ → ℝ → ℝ := fun x y => det3 (deriv a x) (deriv b y) (a x - b y) / ‖a x - b y‖^3
  have e : ∀ x y, det3 (deriv (fun x => a (ℓ/P * x)) x) (deriv (fun y => b (m/Q * y)) y) (a (ℓ/P * x) - b (m/Q * y)) / ‖a (ℓ/P * x) - b (m/Q * y)‖^3
      = (ℓ/P) * ((m/Q) * F (ℓ/P * x) (m/Q * y)) := fun x y => by
    rw [deriv_comp_mul_left (ℓ/P) a x, deriv_comp_mul_left (m/Q) b y]
    simp only [F, det3_coord, PiLp.smul_apply, smul_eq_mul]; ring
  refine (intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => e x y).trans ?_
  have i0 : ∀ x, (∫ y in (0:ℝ)..Q, (ℓ/P) * ((m/Q) * F (ℓ/P * x) (m/Q * y))) = (ℓ/P) * ((m/Q) * ∫ y in (0:ℝ)..Q, F (ℓ/P * x) (m/Q * y)) := fun x => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [i0]
  rw [intervalIntegral.integral_const_mul]
  have i1 : ∀ x, (m/Q) * ∫ y in (0:ℝ)..Q, F x (m/Q * y) = ∫ y in (0:ℝ)..m, F x y := fun x => by
    have := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := Q) (F x) (m/Q)
    rwa [smul_eq_mul, mul_zero, div_mul_cancel₀ _ Q0.ne'] at this
  simp only [i1]
  have := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := P) (fun x => ∫ y in (0:ℝ)..m, F x y) (ℓ/P)
  rwa [smul_eq_mul, mul_zero, div_mul_cancel₀ _ P0.ne'] at this

/-- **Change of parameter.** The new parameters may rest. -/
theorem gauss_param {P Q ℓ m : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) (l0 : 0 < ℓ) (m0 : 0 < m) {a b : ℝ → E3} (ra : ∃ a', Curve ℓ a a') (rb : ∃ b', Curve m b b')
    (dis : ∀ x y, a x ≠ b y) {τ σ : ℝ → ℝ} (cτ : Continuous τ) (cσ : Continuous σ) (pτ : ∀ x, τ (x + P) = τ x + ℓ) (pσ : ∀ x, σ (x + Q) = σ x + m)
    (rτ : ∃ a', Curve P (fun x => a (τ x)) a') (rσ : ∃ b', Curve Q (fun x => b (σ x)) b') :
    gauss P Q (fun x => a (τ x)) (fun x => b (σ x)) = gauss ℓ m a b := by
  obtain ⟨a', ha⟩ := ra
  obtain ⟨b', hb⟩ := rb
  rw [← gauss_scale P0 Q0 l0 m0 a b]
  have key := linking_curves (P := P) (Q := Q) (A := fun t x => a ((1-t) * τ x + t * (ℓ/P * x))) (B := fun t x => b ((1-t) * σ x + t * (m/Q * x))) P0 Q0
    (ha.cont.comp (by fun_prop)) (hb.cont.comp (by fun_prop))
    (fun t x => by
      beta_reduce; rw [pτ, show (1-t) * (τ x + ℓ) + t * (ℓ/P * (x + P)) = (1-t) * τ x + t * (ℓ/P * x) + ℓ by field_simp; ring]; exact ha.per _)
    (fun t x => by
      beta_reduce; rw [pσ, show (1-t) * (σ x + m) + t * (m/Q * (x + Q)) = (1-t) * σ x + t * (m/Q * x) + m by field_simp; ring]; exact hb.per _)
    (fun _ _ _ _ => dis _ _) (by simpa using rτ) (by simpa using ⟨_, ha.scale P0 l0⟩) (by simpa using rσ) (by simpa using ⟨_, hb.scale Q0 m0⟩)
  simpa using key

/-- the reflection in the plane z = 0 -/
noncomputable def mz : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrRight 2 ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ]
theorem mz_0 (p : E3) : mz p 0 = p 0 := rfl
theorem mz_1 (p : E3) : mz p 1 = p 1 := rfl
theorem mz_2 (p : E3) : mz p 2 = -p 2 := rfl
theorem mz_mz (p : E3) : mz (mz p) = p := by
  ext i; fin_cases i
  · rfl
  · rfl
  · change mz (mz p) 2 = p 2; rw [mz_2, mz_2, neg_neg]

theorem deriv_mz (a : ℝ → E3) (x : ℝ) : deriv (fun x => mz (a x)) x = mz (deriv a x) := by
  have := mz.comp_fderiv (f := a) (x := x)
  rw [← fderiv_deriv, ← fderiv_deriv]
  exact congrArg (fun L => L 1) this

theorem gauss_mz (P Q : ℝ) (a b : ℝ → E3) : gauss P Q (fun x => mz (a x)) (fun x => mz (b x)) = -gauss P Q a b := by
  unfold gauss
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  beta_reduce
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ => ?_
  beta_reduce
  rw [deriv_mz, deriv_mz, ← map_sub, mz.norm_map, ← neg_div]
  congr 1
  simp only [det3_coord, mz_0, mz_1, mz_2]; ring

theorem gauss_isotopy {f g : ℝ → E3 → E3} (F : Fam f g) (f0 : ∀ x, f 0 x = x) {P Q : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) {a b : ℝ → E3} (ra : ∃ a', Curve P a a')
    (rb : ∃ b', Curve Q b b') (dis : ∀ x y, a x ≠ b y) (ra1 : ∃ a', Curve P (fun x => f 1 (a x)) a') (rb1 : ∃ b', Curve Q (fun x => f 1 (b x)) b') :
    gauss P Q (fun x => f 1 (a x)) (fun x => f 1 (b x)) = gauss P Q a b := by
  obtain ⟨a', ha⟩ := ra
  obtain ⟨b', hb⟩ := rb
  have key := linking_curves (P := P) (Q := Q) (A := fun t x => f t (a x)) (B := fun t x => f t (b x)) P0 Q0
    (F.cf.comp (continuous_fst.prodMk (ha.cont.comp continuous_snd))) (F.cf.comp (continuous_fst.prodMk (hb.cont.comp continuous_snd)))
    (fun t x => by beta_reduce; rw [ha.per]) (fun t x => by beta_reduce; rw [hb.per])
    (fun t _ x y e => dis x y (by have := congrArg (g t) e; rwa [F.gf, F.gf] at this))
    (by simp only [f0]; exact ⟨a', ha⟩) ra1 (by simp only [f0]; exact ⟨b', hb⟩) rb1
  simp only [f0] at key
  exact key.symm

theorem PieceC1.map {P : ℝ} {g : ℝ → E3} (h : PieceC1 P g) {f : E3 → E3} (hf : ContDiff ℝ 1 f) : PieceC1 P fun x => f (g x) := by
  obtain ⟨k, b, m, l, c⟩ := h
  exact ⟨k, b, m, l, fun j => hf.comp_contDiffOn (c j)⟩
end Ropelength
