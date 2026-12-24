/- The contact framings of the two lifts, and the bound of the arc index by their half-twists. -/
import Ropelength.FrameTurn
import Ropelength.SmoothCells
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength
namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s) {e1 e2 v : E3}

open Classical in
/-- **The contact framing of the lift**: a part that depends only on the straightened link, plus half the signed twists. -/
theorem framing (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) :
    ∃ S : ℝ, |S| ≤ (1/2) * ∑ i, ∑ m ∈ Finset.range (D.P i), |D.X i m| ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      contactFraming e1 e2 v s (fun i => (D.P i : ℝ)) (D.fam e1 e2 v 1) ε
        = (∑ i, ∑ j, if i = j then gauss (D.P i) (D.P i) (D.fam e1 e2 v 0 i) (fun x => D.fam e1 e2 v 0 i x + ε • D.psh e1 e2 v 1 i x)
            else gauss (D.P i) (D.P j) (D.fam e1 e2 v 0 i) (D.fam e1 e2 v 0 j)) + S := by
  have P0 : ∀ i, (0:ℝ) < D.P i := fun i => by exact_mod_cast D.P_pos i
  choose N hN cells using fun i (m : ℕ) => D.cell_ang F hs i m
  refine ⟨∑ i, (1/2) * ∑ j ∈ Finset.range (D.P i), (N i j : ℝ), ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by norm_num)
    exact (hN i j).le
  have E1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.cno e1 e2 v i x)
      = gauss (D.P i) (D.P i) (D.fam e1 e2 v 1 i) (fun x => D.fam e1 e2 v 1 i x + ε • D.nor e1 e2 v i x) + (1/2) * ∑ j ∈ Finset.range (D.P i), (N i j : ℝ) :=
    eventually_all.2 fun i => D.frame_gauss F i (N i) (fun m => by simpa using hN i m) hs fun m => by simpa using cells i m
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
    have t1 := linking_invariance (D.P i) (D.P i) (fun _ => D.fam e1 e2 v 1 i) (fun l x => D.fam e1 e2 v 1 i x + ε • D.psh e1 e2 v l i x) (P0 i) (P0 i)
      (((D.cont_fam i).comp (Continuous.prodMk_right (1:ℝ))).comp continuous_snd)
      ((((D.cont_fam i).comp (Continuous.prodMk_right (1:ℝ))).comp continuous_snd).add (cn.const_smul ε)) (fun _ => D.fam_per 1 i)
      (fun l x => by beta_reduce; rw [D.fam_per 1 i x, D.per_psh l i x]) (fun l hl x y => h2 i 1 o1 l hl (Or.inr rfl) x y)
      (pieceC1_of_cells (D.fam_C1 1 i)) (pieceC1_of_cells (D.fam_C1 1 i))
      (pieceC1_of_cells fun m => (D.fam_C1 1 i m).add ((D.psh_C1 0 i m).const_smul ε))
      (pieceC1_of_cells fun m => (D.fam_C1 1 i m).add ((D.psh_C1 1 i m).const_smul ε))
    have t2 := linking_invariance (D.P i) (D.P i) (fun t => D.fam e1 e2 v t i) (fun t x => D.fam e1 e2 v t i x + ε • D.psh e1 e2 v 1 i x) (P0 i) (P0 i)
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
    have := linking_invariance (D.P i) (D.P j) (fun t => D.fam e1 e2 v t i) (fun t x => D.fam e1 e2 v t j x + (t * ε) • D.cno e1 e2 v j x) (P0 i) (P0 j)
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
theorem arcIndex_le (IE : IsotopyExtension) (DP : DynnikovPrasolovThm)
    {n : ℕ} {M q : ℝ} (R : Cells n M q 1) (L : Cells n M q (-1)) (hP : R.P = L.P) (hc : R.c = L.c) (hz : R.z = L.z) (hb : R.b = L.b) (sR : R.Smooth) (sL : L.Smooth)
    {e1 e2 v : E3} (F : Frame e1 e2 v) (K : Link) (hK : HasType K (fun i => (R.P i : ℝ)) (R.fam e1 e2 v 0)) :
    (K.arcIndex : ℝ) ≤ (1/2) * ∑ i, ∑ m ∈ Finset.range (R.P i), (|R.X i m| + |L.X i m|) := by
  have f0 : L.fam e1 e2 v 0 = R.fam e1 e2 v 0 := by
    funext i x; unfold Cells.fam; rw [L.ht_zero, R.ht_zero, hc, hz]
  have nn : ∀ i, L.psh e1 e2 v 1 i = R.psh e1 e2 v 1 i := fun i => by funext x; unfold Cells.psh Cells.mix; rw [hb]; simp
  obtain ⟨SR, bR, eR⟩ := R.framing F (Or.inl rfl)
  obtain ⟨SL, bL, eL⟩ := L.framing F (Or.inr rfl)
  have hK' : HasType K (fun i => (L.P i : ℝ)) (L.fam e1 e2 v 0) := by rw [f0, ← hP]; exact hK
  have tR := IE n _ _ (R.regular F) (fun i => R.fam_reg F i) K hK
  have tL := IE n _ _ (L.regular F) (fun i => L.fam_reg F i) K hK'
  have legL : ∀ i, LegReg e1 e2 v (-1) ((R.P i : ℕ) : ℝ) (L.fam e1 e2 v 1 i) := fun i => by rw [hP]; exact sL.legReg F i
  have main := arcIndex_le_framing DP F (P := fun i => (R.P i : ℝ)) (fun i => Nat.cast_pos.2 (R.P_pos i)) tR (by rw [hP]; exact tL)
    (fun i => sR.legReg F i) legL (R.push_off F (Or.inl rfl)) (L.push_off F (Or.inr rfl))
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
