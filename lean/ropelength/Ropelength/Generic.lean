/- Generic directions (A5 of PLAN.md): Sard in equal dimensions. -/
import Ropelength.Finite
import Ropelength.ViewMean

open MeasureTheory Set Filter

set_option linter.unusedVariables false
namespace Ropelength

lemma diff_coord (i : Fin 3) : Differentiable ℝ (fun p : E3 => p i) := fun p =>
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt

lemma det_zero_of_ker (L : E3 →L[ℝ] E3) (v : E3) (hv : v ≠ 0) (hL : L v = 0) :
    L.det = 0 := by
  by_contra hne
  have hu : IsUnit (LinearMap.det (L : E3 →ₗ[ℝ] E3)) := isUnit_iff_ne_zero.2 hne
  have hu' : IsUnit (L : E3 →ₗ[ℝ] E3) := (LinearMap.isUnit_iff_isUnit_det _).2 hu
  have hinj := ((Module.End.isUnit_iff _).1 hu').1
  apply hv
  apply hinj
  simpa using hL

lemma det_zero_of_range (L : E3 →L[ℝ] E3) (K : Submodule ℝ E3) (hK : K ≠ ⊤)
    (hL : ∀ v, L v ∈ K) : L.det = 0 := by
  by_contra hne
  have hu : IsUnit (LinearMap.det (L : E3 →ₗ[ℝ] E3)) := isUnit_iff_ne_zero.2 hne
  have hu' : IsUnit (L : E3 →ₗ[ℝ] E3) := (LinearMap.isUnit_iff_isUnit_det _).2 hu
  have hsurj := ((Module.End.isUnit_iff _).1 hu').2
  apply hK
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, hx⟩ := hsurj y
  have hxK := hL x
  have hxy : L x = y := hx
  rw [hxy] at hxK
  exact hxK

lemma span_ne_top (a b c : E3) (h : ¬ LinearIndependent ℝ ![a, b, c]) :
    Submodule.span ℝ (Set.range ![a, b, c]) ≠ ⊤ := by
  intro htop
  apply h
  rw [linearIndependent_iff_card_eq_finrank_span]
  rw [Set.finrank, htop, finrank_top]
  simp

lemma fderiv_eq_of_curve (F : E3 → E3) (L : E3 →L[ℝ] E3) (p v D : E3)
    (hF : HasFDerivAt F L p)
    (hD : HasDerivAt (fun t : ℝ => F (p + t • v)) D 0) : L v = D := by
  have hγ : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have h1 : HasDerivAt (fun t : ℝ => F (p + t • v)) (L v) 0 :=
    hF.comp_hasDerivAt_of_eq 0 hγ (by simp)
  exact h1.unique hD

theorem ae_not_parallel (T : ℝ → E3) (hT : ContDiff ℝ 1 T) :
    ∀ᵐ w : E3, ∀ s l : ℝ, w ≠ l • T s := by
  have hTd : Differentiable ℝ T := hT.differentiable (by norm_num)
  let F : E3 → E3 := fun p => p 1 • T (p 0)
  have hFd : Differentiable ℝ F := fun p =>
    (diff_coord 1 p).smul ((hTd (p 0)).comp p (diff_coord 0 p))
  have hdet : ∀ p ∈ (univ : Set E3), (fderiv ℝ F p).det = 0 := by
    intro p _
    have hne : (EuclideanSpace.single (2 : Fin 3) (1:ℝ) : E3) ≠ 0 := by
      intro h
      have := congrArg (fun x : E3 => x 2) h
      simp at this
    apply det_zero_of_ker (fderiv ℝ F p) (EuclideanSpace.single (2 : Fin 3) (1:ℝ)) hne
    apply fderiv_eq_of_curve F (fderiv ℝ F p) p _ 0 ((hFd p).hasFDerivAt)
    have hc : (fun t : ℝ => F (p + t • (EuclideanSpace.single (2 : Fin 3) (1:ℝ) : E3)))
        = fun _ => F p := by
      funext t
      simp [F]
    rw [hc]
    exact hasDerivAt_const _ _
  have hnull : volume (F '' univ) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (s := univ) (f := F)
      (f' := fun p => fderiv ℝ F p) (fun x _ => (hFd x).hasFDerivAt.hasFDerivWithinAt) hdet
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with w hw
  intro s l hwl
  apply hw
  refine ⟨(EuclideanSpace.single (0 : Fin 3) s + EuclideanSpace.single (1 : Fin 3) l : E3),
    mem_univ _, ?_⟩
  simp [F, hwl]

theorem ae_transverse (g h : ℝ → E3) (T U : ℝ → E3)
    (hg : ∀ s, HasDerivAt g (T s) s) (hh : ∀ s, HasDerivAt h (U s) s)
    (hT : Continuous T) (hU : Continuous U) :
    ∀ᵐ w : E3, ∀ s t l : ℝ, l ≠ 0 → h t - g s = l • w → LinearIndependent ℝ ![T s, U t, w] := by
  have hgd : Differentiable ℝ g := fun s => (hg s).differentiableAt
  have hhd : Differentiable ℝ h := fun s => (hh s).differentiableAt
  let G : E3 → E3 := fun p => p 2 • (h (p 1) - g (p 0))
  have hGd : Differentiable ℝ G := fun p =>
    (diff_coord 2 p).smul (((hhd (p 1)).comp p (diff_coord 1 p)).sub
      ((hgd (p 0)).comp p (diff_coord 0 p)))
  let C : Set E3 := {p | p 2 ≠ 0 ∧ ¬ LinearIndependent ℝ ![T (p 0), U (p 1), G p]}
  have hdet : ∀ p ∈ C, (fderiv ℝ G p).det = 0 := by
    rintro p ⟨hp2, hdep⟩
    have hmem : ∀ v : E3, fderiv ℝ G p v ∈
        Submodule.span ℝ (Set.range ![T (p 0), U (p 1), G p]) := by
      intro v
      have hA : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v 2)).const_add (p 2)
      have hB : HasDerivAt (fun t : ℝ => h (p 1 + t * v 1)) (v 1 • U (p 1)) 0 := by
        have hin : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v 1)).const_add (p 1)
        simpa using (hh (p 1 + 0 * v 1)).scomp 0 hin
      have hC : HasDerivAt (fun t : ℝ => g (p 0 + t * v 0)) (v 0 • T (p 0)) 0 := by
        have hin : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v 0)).const_add (p 0)
        simpa using (hg (p 0 + 0 * v 0)).scomp 0 hin
      have hfun : (fun t : ℝ => G (p + t • v)) =
          fun t : ℝ => (p 2 + t * v 2) • (h (p 1 + t * v 1) - g (p 0 + t * v 0)) := by
        funext t
        simp [G]
      have hD := hA.smul (hB.sub hC)
      have hder : fderiv ℝ G p v = v 2 • (h (p 1) - g (p 0))
          + p 2 • (v 1 • U (p 1) - v 0 • T (p 0)) := by
        apply fderiv_eq_of_curve G (fderiv ℝ G p) p v _ ((hGd p).hasFDerivAt)
        rw [hfun]
        convert hD using 1
        simp only [zero_mul, add_zero, Pi.sub_apply]
        abel
      rw [hder]
      have hd : h (p 1) - g (p 0) = (p 2)⁻¹ • G p := by
        simp only [G]
        rw [inv_smul_smul₀ hp2]
      have hU' : U (p 1) ∈ Submodule.span ℝ (Set.range ![T (p 0), U (p 1), G p]) :=
        Submodule.subset_span ⟨1, by simp⟩
      have hT' : T (p 0) ∈ Submodule.span ℝ (Set.range ![T (p 0), U (p 1), G p]) :=
        Submodule.subset_span ⟨0, by simp⟩
      have hG' : G p ∈ Submodule.span ℝ (Set.range ![T (p 0), U (p 1), G p]) :=
        Submodule.subset_span ⟨2, by simp⟩
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hU')
          (Submodule.smul_mem _ _ hT')))
      rw [hd]
      exact Submodule.smul_mem _ _ hG'
    have hK : Submodule.span ℝ (Set.range ![T (p 0), U (p 1), G p]) ≠ ⊤ :=
      span_ne_top _ _ _ hdep
    exact det_zero_of_range (fderiv ℝ G p) _ hK hmem
  have hnull : volume (G '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (s := C) (f := G)
      (f' := fun p => fderiv ℝ G p) (fun x _ => (hGd x).hasFDerivAt.hasFDerivWithinAt) hdet
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with w hw
  intro s t l hl hwl
  by_contra hdep
  apply hw
  set p : E3 := EuclideanSpace.single (0 : Fin 3) s + EuclideanSpace.single (1 : Fin 3) t
    + EuclideanSpace.single (2 : Fin 3) l⁻¹ with hp
  have hp0 : p 0 = s := by simp [hp]
  have hp1 : p 1 = t := by simp [hp]
  have hp2 : p 2 = l⁻¹ := by simp [hp]
  have hGp : G p = w := by
    simp only [G]
    rw [hp1, hp0, hp2, hwl, smul_smul, inv_mul_cancel₀ hl, one_smul]
  refine ⟨p, ⟨?_, ?_⟩, hGp⟩
  · rw [hp2]; exact inv_ne_zero hl
  · rw [hp0, hp1, hGp]
    exact hdep

namespace ThickLink
variable {ι : Type*} [DecidableEq ι] [Fintype ι] (K : ThickLink E3 ι)

/-- for almost every `w`, the direction of `w` is generic -/
theorem ae_generic (hC : ∀ i, ContDiff ℝ 1 (K.T i)) : ∀ᵐ w : E3, K.Generic (‖w‖⁻¹ • w) := by
  have a : ∀ᵐ w : E3, ∀ i s (l : ℝ), w ≠ l • K.T i s := by
    rw [ae_all_iff]
    exact fun i => ae_not_parallel (K.T i) (hC i)
  have b : ∀ᵐ w : E3, ∀ i j s t (l : ℝ), l ≠ 0 → K.γ j t - K.γ i s = l • w → LinearIndependent ℝ ![K.T i s, K.T j t, w] := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    exact ae_transverse (K.γ i) (K.γ j) (K.T i) (K.T j) (K.hasDeriv i) (K.hasDeriv j) (K.cont i) (K.cont j)
  have z : ∀ᵐ w : E3, w ≠ 0 := by
    have : (volume : Measure E3) {0} = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun w hw => by simpa using hw
  filter_upwards [a, b, z] with w a b z
  have n0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 z
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0], fun i s l h => ?_, fun i j s t l l0 h => ?_⟩
  · refine a i s (‖w‖ * l) ?_
    rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ n0, one_smul]
  · have h' : K.γ j t - K.γ i s = (l * ‖w‖⁻¹) • w := by rw [h, smul_smul]
    have li := b i j s t _ (mul_ne_zero l0 (inv_ne_zero n0)) h'
    have := li.units_smul ![1, 1, Units.mk0 ‖w‖⁻¹ (inv_ne_zero n0)]
    have e : (![1, 1, Units.mk0 ‖w‖⁻¹ (inv_ne_zero n0)] : Fin 3 → ℝˣ) • ![K.T i s, K.T j t, w]
        = ![K.T i s, K.T j t, ‖w‖⁻¹ • w] := by
      funext k; fin_cases k <;> simp [Units.smul_def]
    rwa [e] at this
end ThickLink
end Ropelength
