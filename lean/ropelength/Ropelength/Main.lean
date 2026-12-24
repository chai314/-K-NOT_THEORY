/- How the numerical bound follows (end of Section 6 and Corollary 1.4 of ropelength.tex).

NOT a formal proof of the corollary: `hmean` is the outcome of the geometric part of the paper, and it is an assumption here.
See README.md for the list of what is proved and what is not. -/
import Ropelength.Constant

namespace Ropelength

/-- `S` is the set of lengths of the curves of thickness at least 1 of one link type, and `sInf S` is its ropelength. -/
theorem ropelength_ge (S : Set ℝ) (hS : S.Nonempty) (arcIndex : ℝ) (h0 : 0 < arcIndex)
    (hmean : ∀ L ∈ S, arcIndex ≤ ropeConst * L) : 2.7 * arcIndex ≤ sInf S := by
  refine le_csInf hS fun L hL => ?_
  have h := hmean L hL
  have hc := ropeConst_lt
  have hc0 : 0 ≤ ropeConst := by
    unfold ropeConst
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun t ht => ?_)
    refine intervalIntegral.integral_nonneg (by positivity) fun β hβ => le_max_of_le_right ?_
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩) Real.pi_pos.le
  have hL0 : 0 < L := by by_contra hn; nlinarith
  have : ropeConst * L < 1/2.7 * L := mul_lt_mul_of_pos_right hc hL0
  norm_num at this ⊢; linarith

/-- The alternating case. `hMB` is the theorem of Morton and Beltrami for non-split alternating links. -/
theorem ropelength_alternating (S : Set ℝ) (hS : S.Nonempty) (arcIndex : ℝ) (cr : ℕ)
    (hMB : (cr:ℝ) + 2 ≤ arcIndex) (hmean : ∀ L ∈ S, arcIndex ≤ ropeConst * L) :
    2.7 * ((cr:ℝ) + 2) ≤ sInf S := by
  have hcr : (0:ℝ) ≤ cr := cr.cast_nonneg
  linarith [ropelength_ge S hS arcIndex (by linarith) hmean]
end Ropelength
