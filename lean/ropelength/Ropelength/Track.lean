/- One component of the straightened link and of its lift, cut at division points `S k`, `k ∈ ℤ`.
The interval `k` is an arc that is replaced by a vertical segment (`A k`), or it is kept.
Cell `2k` carries the interval `k`; on cell `2k+1` the curve stays at `S (k+1)` and the lift may jump. -/
import Ropelength.Zig
open Real Set Filter
open scoped Topology

namespace Ropelength

structure Track (M q : ℝ) where
  N : ℕ
  N_pos : 0 < N
  ℓ : ℝ
  S : ℤ → ℝ
  A : ℤ → Bool
  S_lt : ∀ k, S k < S (k+1)
  S_per : ∀ k, S (k+N) = S k + ℓ
  A_per : ∀ k, A (k+N) = A k
  noadj : ∀ k, A k = true → A (k+1) = true → False
  /-- the shadow, the height, and their derivatives -/
  g : ℝ → ℂ
  f : ℝ → ℝ
  u : ℝ → ℂ
  f' : ℝ → ℝ
  /-- total turning, in half-turns -/
  ϑ : ℝ → ℝ
  ω : ℝ → ℝ
  dg : ∀ x, HasDerivAt g (u x) x
  df : ∀ x, HasDerivAt f (f' x) x
  dϑ : ∀ x, HasDerivAt ϑ (ω x) x
  cu : Continuous u
  cf' : Continuous f'
  cω : Continuous ω
  g_per : ∀ x, g (x + ℓ) = g x
  f_per : ∀ x, f (x + ℓ) = f x
  ϑ_per : ∃ C, ∀ x, ϑ (x + ℓ) = ϑ x + C
  /-- direction at `S k`, continued along the straightened link -/
  θ : ℤ → ℝ
  tt : ℤ → ℝ
  θ_succ : ∀ k, θ (k+1) = θ k + tt k
  θ_per : ∃ w : ℤ, ∀ k, θ (k+N) = θ k + 2 * w
  tt_free : ∀ k, A k = false → tt k = ϑ (S (k+1)) - ϑ (S k)
  dir_free : ∀ k, A k = false → ∀ x ∈ Icc (S k) (S (k+1)), u x = (‖u x‖ : ℝ) * dir (θ k + (ϑ x - ϑ (S k)))
  u0 : ∀ x, 0 < ‖u x‖
  Mf : ∀ x, |f' x| ≤ M * ‖u x‖
  Mω : ∀ x, |ω x| ≤ M * ‖u x‖
  arc_g : ∀ k, A k = true → g (S (k+1)) = g (S k)
  arc_f : ∀ k, A k = true → ∀ x ∈ Icc (S k) (S (k+1)), 0 < (f (S (k+1)) - f (S k)) * f' x
  arc_t : ∀ k, A k = true → |tt k| ≤ 2 * q

namespace Track
variable {M q : ℝ} (T : Track M q)

def L (k : ℤ) : ℝ := T.S (k+1) - T.S k
/-- the parameter on the link -/
noncomputable def pos (k : ℤ) (r : ℝ) : ℝ := T.S k + r * T.L k
noncomputable def Δ (k : ℤ) : ℝ := T.f (T.S (k+1)) - T.f (T.S k)
/-- the part of the height of an arc that is reached -/
noncomputable def la (k : ℤ) (r : ℝ) : ℝ := (T.f (T.pos k r) - T.f (T.S k)) / T.Δ k

theorem L_pos (k) : 0 < T.L k := sub_pos.2 (T.S_lt k)
theorem pos_zero (k) : T.pos k 0 = T.S k := by simp [pos]
theorem pos_one (k) : T.pos k 1 = T.S (k+1) := by simp [pos, L]
theorem pos_mem (k) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : T.pos k r ∈ Icc (T.S k) (T.S (k+1)) := by
  have := T.L_pos k
  unfold pos
  constructor
  · nlinarith [hr.1]
  · have : r * T.L k ≤ 1 * T.L k := mul_le_mul_of_nonneg_right hr.2 this.le
    unfold L at this ⊢; linarith

theorem Δ_ne {k} (h : T.A k = true) : T.Δ k ≠ 0 := fun e => by
  have := T.arc_f k h (T.S k) ⟨le_rfl, (T.S_lt k).le⟩
  unfold Δ at e; rw [e, zero_mul] at this; exact lt_irrefl _ this
theorem la_zero (k) : T.la k 0 = 0 := by simp [la, pos_zero]
theorem la_one {k} (h : T.A k = true) : T.la k 1 = 1 := by
  unfold la; rw [pos_one]; exact div_self (T.Δ_ne h)

theorem d_pos (k) (r : ℝ) (I : Set ℝ) : HasDerivWithinAt (T.pos k) (T.L k) I r := by
  unfold pos
  simpa using ((hasDerivWithinAt_id r I).mul_const (T.L k)).const_add (T.S k)
theorem c_pos (k) : Continuous (T.pos k) := by unfold pos; fun_prop

theorem comp_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F F' : ℝ → V} (d : ∀ x, HasDerivAt F (F' x) x) (k) (r : ℝ) (I : Set ℝ) :
    HasDerivWithinAt (fun r => F (T.pos k r)) (T.L k • F' (T.pos k r)) I r :=
  (d _).scomp_hasDerivWithinAt r (T.d_pos k r I)

/-- offset of the second direction at the joint after the interval `k` -/
noncomputable def off (k : ℤ) : ℝ := if T.A k then -(T.tt k / 2) else if T.A (k+1) then T.tt (k+1) / 2 else 0

noncomputable def cE (k : ℤ) (r : ℝ) : ℂ := if T.A k then T.g (T.S k) else T.g (T.pos k r)
noncomputable def cO (k : ℤ) (_ : ℝ) : ℂ := T.g (T.S (k+1))
noncomputable def cE' (k : ℤ) (r : ℝ) : ℂ := if T.A k then 0 else T.L k • T.u (T.pos k r)
noncomputable def zE (k : ℤ) (r : ℝ) : ℝ := T.f (T.pos k r)
noncomputable def zO (k : ℤ) (_ : ℝ) : ℝ := T.f (T.S (k+1))
noncomputable def zE' (k : ℤ) (r : ℝ) : ℝ := T.L k • T.f' (T.pos k r)
noncomputable def aE (k : ℤ) (r : ℝ) : ℝ := if T.A k then T.θ k + T.tt k * T.la k r else T.θ k + (T.ϑ (T.pos k r) - T.ϑ (T.S k))
noncomputable def aO (k : ℤ) (_ : ℝ) : ℝ := T.θ (k+1)
noncomputable def aE' (k : ℤ) (r : ℝ) : ℝ := if T.A k then T.tt k * (T.L k • T.f' (T.pos k r) / T.Δ k) else T.L k • T.ω (T.pos k r)
noncomputable def bE (k : ℤ) (r : ℝ) : ℝ := if T.A k then T.θ k + T.tt k / 2
  else T.θ k + (T.ϑ (T.pos k r) - T.ϑ (T.S k)) + (T.off (k-1) + r * (T.off k - T.off (k-1)))
noncomputable def bO (k : ℤ) (_ : ℝ) : ℝ := T.θ (k+1) + T.off k
noncomputable def bE' (k : ℤ) (r : ℝ) : ℝ := if T.A k then 0 else T.L k • T.ω (T.pos k r) + (T.off k - T.off (k-1))

variable (s : ℝ) (W : ℤ → ℝ)
/-- start and end height of the lift on the interval `k`; `W k` is the window height at `S k` -/
noncomputable def st (k : ℤ) : ℝ := if T.A k then W (k-1) + s * T.tt (k-1) else W k
noncomputable def en (k : ℤ) : ℝ := if T.A k then W (k+1) else W k + s * T.tt k
noncomputable def hE (k : ℤ) (r : ℝ) : ℝ := if T.A k then T.st s W k + (T.en s W k - T.st s W k) * T.la k r
  else W k + s * (T.ϑ (T.pos k r) - T.ϑ (T.S k))
noncomputable def hO (k : ℤ) (r : ℝ) : ℝ := T.en s W k + r * (T.st s W (k+1) - T.en s W k)
noncomputable def hE' (k : ℤ) (r : ℝ) : ℝ := if T.A k then (T.en s W k - T.st s W k) * (T.L k • T.f' (T.pos k r) / T.Δ k)
  else s * (T.L k • T.ω (T.pos k r))
noncomputable def hO' (k : ℤ) (_ : ℝ) : ℝ := T.st s W (k+1) - T.en s W k

theorem prev_free {k} (h : T.A k = true) : T.A (k-1) = false := by
  by_contra c; rw [Bool.not_eq_false] at c
  exact T.noadj (k-1) c (by rw [sub_add_cancel]; exact h)
theorem next_free {k} (h : T.A k = true) : T.A (k+1) = false := by
  by_contra c; rw [Bool.not_eq_false] at c
  exact T.noadj k h c

/-- no jump next to an arc -/
theorem no_jump {k} (h : T.A k = true ∨ T.A (k+1) = true) : T.st s W (k+1) = T.en s W k := by
  rcases h with h | h
  · simp [st, en, h, T.next_free h]
  · have := T.prev_free h
    rw [add_sub_cancel_right] at this
    simp [st, en, h, this]

theorem c1 (k) : T.cE k 1 = T.cO k 0 := by
  unfold cE cO; rw [pos_one]; split
  · rename_i h; exact (T.arc_g k h).symm
  · rfl
theorem c2 (k) : T.cO k 1 = T.cE (k+1) 0 := by unfold cE cO; rw [pos_zero]; split <;> rfl
theorem z1 (k) : T.zE k 1 = T.zO k 0 := by unfold zE zO; rw [pos_one]
theorem z2 (k) : T.zO k 1 = T.zE (k+1) 0 := by unfold zE zO; rw [pos_zero]
theorem a1 (k) : T.aE k 1 = T.aO k 0 := by
  unfold aE aO; rw [T.θ_succ]; split
  · rename_i h; rw [T.la_one h, mul_one]
  · rename_i h; rw [T.tt_free k (by simpa using h), pos_one]
theorem a2 (k) : T.aO k 1 = T.aE (k+1) 0 := by unfold aE aO; rw [la_zero, pos_zero]; split <;> ring
theorem b1 (k) : T.bE k 1 = T.bO k 0 := by
  unfold bE bO; rw [T.θ_succ]
  by_cases h : T.A k = true
  · simp only [h, if_true, off]; ring
  · rw [if_neg h, T.tt_free k (by simpa using h), pos_one]; ring
theorem b2 (k) : T.bO k 1 = T.bE (k+1) 0 := by
  unfold bE bO; rw [pos_zero]
  by_cases h : T.A (k+1) = true
  · have := T.prev_free h
    rw [add_sub_cancel_right] at this
    simp [off, h, this]
  · rw [if_neg h, add_sub_cancel_right]; ring
theorem h1 (k) : T.hE s W k 1 = T.hO s W k 0 := by
  unfold hE hO; rw [pos_one]
  by_cases h : T.A k = true
  · rw [if_pos h, T.la_one h]; ring
  · rw [if_neg h, ← T.tt_free k (by simpa using h)]; simp [en, h]
theorem h2 (k) : T.hO s W k 1 = T.hE s W (k+1) 0 := by
  unfold hE hO; rw [la_zero, pos_zero]
  by_cases h : T.A (k+1) = true
  · rw [if_pos h]; ring
  · rw [if_neg h]; simp [st, h]

theorem d_la (k) (r : ℝ) (I : Set ℝ) : HasDerivWithinAt (T.la k) (T.L k • T.f' (T.pos k r) / T.Δ k) I r :=
  ((T.comp_pos T.df k r I).sub_const _).div_const _

theorem dcE (k) (r) (_ : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (T.cE k) (T.cE' k r) (Icc 0 1) r := by
  unfold cE cE'
  by_cases h : T.A k = true
  · simp only [h, if_true]; exact hasDerivWithinAt_const _ _ _
  · simp only [h]; exact T.comp_pos T.dg k r _
theorem dzE (k) (r) (_ : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (T.zE k) (T.zE' k r) (Icc 0 1) r := T.comp_pos T.df k r _
theorem daE (k) (r) (_ : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (T.aE k) (T.aE' k r) (Icc 0 1) r := by
  unfold aE aE'
  by_cases h : T.A k = true
  · simp only [h, if_true]; exact ((T.d_la k r _).const_mul _).const_add _
  · simp only [h]; exact ((T.comp_pos T.dϑ k r _).sub_const _).const_add _
theorem dbE (k) (r) (_ : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (T.bE k) (T.bE' k r) (Icc 0 1) r := by
  unfold bE bE'
  by_cases h : T.A k = true
  · simp only [h, if_true]; exact hasDerivWithinAt_const _ _ _
  · simp only [h]
    have a := ((T.comp_pos T.dϑ k r (Icc 0 1)).sub_const (T.ϑ (T.S k))).const_add (T.θ k)
    have b := ((hasDerivWithinAt_id r (Icc (0:ℝ) 1)).mul_const (T.off k - T.off (k-1))).const_add (T.off (k-1))
    simpa using a.add b
theorem dhE (k) (r) (_ : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (T.hE s W k) (T.hE' s W k r) (Icc 0 1) r := by
  unfold hE hE'
  by_cases h : T.A k = true
  · simp only [h, if_true]; exact ((T.d_la k r _).const_mul _).const_add _
  · simp only [h]; exact (((T.comp_pos T.dϑ k r _).sub_const _).const_mul _).const_add _
theorem dhO (k) (r) (_ : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (T.hO s W k) (T.hO' s W k r) (Icc 0 1) r := by
  unfold hO hO'
  simpa using ((hasDerivWithinAt_id r (Icc (0:ℝ) 1)).mul_const (T.st s W (k+1) - T.en s W k)).const_add (T.en s W k)

theorem ccE (k) : ContinuousOn (T.cE' k) (Icc 0 1) := by
  have := T.cu.comp (T.c_pos k)
  unfold cE'; split
  · exact continuousOn_const
  · exact (this.const_smul (T.L k)).continuousOn
theorem czE (k) : ContinuousOn (T.zE' k) (Icc 0 1) := ((T.cf'.comp (T.c_pos k)).const_smul (T.L k)).continuousOn
theorem caE (k) : ContinuousOn (T.aE' k) (Icc 0 1) := by
  unfold aE'; split
  · exact (continuous_const.mul (((T.cf'.comp (T.c_pos k)).const_smul (T.L k)).div_const _)).continuousOn
  · exact ((T.cω.comp (T.c_pos k)).const_smul (T.L k)).continuousOn
theorem cbE (k) : ContinuousOn (T.bE' k) (Icc 0 1) := by
  unfold bE'; split
  · exact continuousOn_const
  · exact (((T.cω.comp (T.c_pos k)).const_smul (T.L k)).add continuous_const).continuousOn
theorem chE (k) : ContinuousOn (T.hE' s W k) (Icc 0 1) := by
  unfold hE'; split
  · exact (continuous_const.mul (((T.cf'.comp (T.c_pos k)).const_smul (T.L k)).div_const _)).continuousOn
  · exact (continuous_const.mul ((T.cω.comp (T.c_pos k)).const_smul (T.L k))).continuousOn

/-! ### Periods -/
theorem S_per' (k) : T.S (k+T.N+1) = T.S (k+1) + T.ℓ := by rw [show k+T.N+1 = k+1+T.N by ring, T.S_per]
theorem A_per' (k) : T.A (k+T.N+1) = T.A (k+1) := by rw [show k+T.N+1 = k+1+T.N by ring, T.A_per]
theorem A_per'' (k) : T.A (k+T.N-1) = T.A (k-1) := by rw [show k+T.N-1 = k-1+T.N by ring, T.A_per]
theorem L_per (k) : T.L (k+T.N) = T.L k := by unfold L; rw [S_per', T.S_per]; ring
theorem pos_per (k r) : T.pos (k+T.N) r = T.pos k r + T.ℓ := by unfold pos; rw [L_per, T.S_per]; ring
theorem Δ_per (k) : T.Δ (k+T.N) = T.Δ k := by unfold Δ; rw [S_per', T.S_per, T.f_per, T.f_per]
theorem la_per (k r) : T.la (k+T.N) r = T.la k r := by unfold la; rw [pos_per, Δ_per, T.S_per, T.f_per, T.f_per]
theorem tt_per (k) : T.tt (k+T.N) = T.tt k := by
  obtain ⟨w, hw⟩ := T.θ_per
  have a := T.θ_succ (k+T.N)
  have b := T.θ_succ k
  rw [show k+T.N+1 = k+1+T.N by ring, hw, hw] at a
  linarith
theorem tt_per' (k) : T.tt (k+T.N+1) = T.tt (k+1) := by rw [show k+T.N+1 = k+1+T.N by ring, T.tt_per]
theorem tt_per'' (k) : T.tt (k+T.N-1) = T.tt (k-1) := by rw [show k+T.N-1 = k-1+T.N by ring, T.tt_per]
theorem off_per (k) : T.off (k+T.N) = T.off k := by unfold off; rw [T.A_per, A_per', tt_per, tt_per']
theorem off_per'' (k) : T.off (k+T.N-1) = T.off (k-1) := by rw [show k+T.N-1 = k-1+T.N by ring, off_per]
theorem ϑ_diff (x y) : T.ϑ (x+T.ℓ) - T.ϑ (y+T.ℓ) = T.ϑ x - T.ϑ y := by
  obtain ⟨C, h⟩ := T.ϑ_per; rw [h, h]; ring

theorem c_per (x : ℝ) : zig T.cE T.cO (x + ((2*T.N : ℕ):ℝ)) = zig T.cE T.cO x := by
  have := zig_shift (E := T.cE) (O := T.cO) id id T.N (fun k r => by simp only [id, cE]; rw [T.A_per, pos_per, T.S_per, T.g_per, T.g_per])
    (fun k r => by simp only [id, cO]; rw [S_per', T.g_per]) x
  simpa using this
theorem z_per (x : ℝ) : zig T.zE T.zO (x + ((2*T.N : ℕ):ℝ)) = zig T.zE T.zO x := by
  have := zig_shift (E := T.zE) (O := T.zO) id id T.N (fun k r => by simp only [id, zE]; rw [pos_per, T.f_per])
    (fun k r => by simp only [id, zO]; rw [S_per', T.f_per]) x
  simpa using this
theorem ab_per : ∃ w : ℤ, ∀ x : ℝ, zig T.aE T.aO (x + ((2*T.N : ℕ):ℝ)) = zig T.aE T.aO x + 2 * w ∧
    zig T.bE T.bO (x + ((2*T.N : ℕ):ℝ)) = zig T.bE T.bO x + 2 * w := by
  obtain ⟨w, hw⟩ := T.θ_per
  have hw' : ∀ k, T.θ (k+T.N+1) = T.θ (k+1) + 2 * w := fun k => by rw [show k+T.N+1 = k+1+T.N by ring, hw]
  refine ⟨w, fun x => ⟨?_, ?_⟩⟩
  · have := zig_shift (E := T.aE) (O := T.aO) id (fun y => y + 2 * (w:ℝ)) T.N
      (fun k r => by simp only [id, aE]; rw [T.A_per, pos_per, T.S_per, ϑ_diff, la_per, hw, tt_per]; split <;> ring)
      (fun k r => by simp only [id, aO]; rw [hw']) x
    simpa using this
  · have := zig_shift (E := T.bE) (O := T.bO) id (fun y => y + 2 * (w:ℝ)) T.N
      (fun k r => by simp only [id, bE]; rw [T.A_per, pos_per, T.S_per, ϑ_diff, hw, tt_per, off_per, off_per'']; split <;> ring)
      (fun k r => by simp only [id, bO]; rw [hw', off_per]; ring) x
    simpa using this

variable {s W}
theorem st_per (hW : ∀ k, W (k+T.N) = W k) (k) : T.st s W (k+T.N) = T.st s W k := by
  unfold st; rw [T.A_per, hW, show k+T.N-1 = k-1+T.N by ring, hW, tt_per]
theorem en_per (hW : ∀ k, W (k+T.N) = W k) (k) : T.en s W (k+T.N) = T.en s W k := by
  unfold en; rw [T.A_per, hW, show k+T.N+1 = k+1+T.N by ring, hW, tt_per]
theorem h_per (hW : ∀ k, W (k+T.N) = W k) (x : ℝ) : zig (T.hE s W) (T.hO s W) (x + ((2*T.N : ℕ):ℝ)) = zig (T.hE s W) (T.hO s W) x := by
  have := zig_shift (E := T.hE s W) (O := T.hO s W) id id T.N
    (fun k r => by simp only [id, hE]; rw [T.A_per, pos_per, T.S_per, ϑ_diff, la_per, T.st_per hW, T.en_per hW, hW])
    (fun k r => by simp only [id, hO]; rw [show k+T.N+1 = k+1+T.N by ring, T.st_per hW, T.en_per hW]) x
  simpa using this

/-! ### The contact condition -/
theorem st_int (hs : s = 1 ∨ s = -1) (hW : ∀ k, ∃ n : ℤ, s * W k - T.θ k = n) (k) : ∃ n : ℤ, s * T.st s W k - T.θ k = n := by
  have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
  unfold st; split
  · obtain ⟨n, hn⟩ := hW (k-1)
    have := T.θ_succ (k-1)
    rw [sub_add_cancel] at this
    exact ⟨n, by rw [this]; linear_combination hn + T.tt (k-1) * ss⟩
  · exact hW k
theorem en_int (hs : s = 1 ∨ s = -1) (hW : ∀ k, ∃ n : ℤ, s * W k - T.θ k = n) (k) : ∃ n : ℤ, s * T.en s W k - T.θ (k+1) = n := by
  have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
  unfold en; split
  · exact hW (k+1)
  · obtain ⟨n, hn⟩ := hW k
    exact ⟨n, by rw [T.θ_succ]; linear_combination hn + T.tt k * ss⟩

theorem q_nonneg {k} (h : T.A k = true) : 0 ≤ q := by linarith [T.arc_t k h, abs_nonneg (T.tt k)]

theorem off_le (q0 : 0 ≤ q) (k) : |T.off k| ≤ q := by
  unfold off; split
  · rename_i h; rw [abs_neg, abs_div, abs_two]; linarith [T.arc_t k h]
  split
  · rename_i _ h; rw [abs_div, abs_two]; linarith [T.arc_t _ h]
  · simpa using q0

/-- on an arc the height reached increases from 0 to 1 -/
theorem la_mono {k} (h : T.A k = true) : MonotoneOn (T.la k) (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun r hr => (T.d_la k r _).continuousWithinAt)
    (fun r _ => T.d_la k r _) fun r hr => ?_
  have hr' := interior_subset hr
  have := T.arc_f k h _ (T.pos_mem k hr')
  have L0 := T.L_pos k
  have e : T.L k • T.f' (T.pos k r) / T.Δ k = T.L k * (T.Δ k * T.f' (T.pos k r)) / T.Δ k ^ 2 := by
    have := T.Δ_ne h; rw [smul_eq_mul]; field_simp
  rw [e]; unfold Δ at *; positivity
theorem la_mem {k} (h : T.A k = true) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : T.la k r ∈ Icc (0:ℝ) 1 :=
  ⟨by rw [← T.la_zero k]; exact T.la_mono h ⟨le_rfl, zero_le_one⟩ hr hr.1, by rw [← T.la_one h]; exact T.la_mono h hr ⟨zero_le_one, le_rfl⟩ hr.2⟩

theorem abE (q0 : 0 ≤ q) (k) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : |T.aE k r - T.bE k r| ≤ q := by
  unfold aE bE
  by_cases h : T.A k = true
  · rw [if_pos h, if_pos h]
    have t := T.arc_t k h
    have l := T.la_mem h hr
    have e : T.θ k + T.tt k * T.la k r - (T.θ k + T.tt k / 2) = T.tt k * (T.la k r - 1/2) := by ring
    rw [e, abs_mul]
    have : |T.la k r - 1/2| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [l.1, l.2]
    nlinarith [abs_nonneg (T.tt k), abs_nonneg (T.la k r - 1/2)]
  · rw [if_neg h, if_neg h]
    have x := T.off_le q0 k
    have y := T.off_le q0 (k-1)
    rw [abs_le] at x y ⊢
    obtain ⟨r0, r1⟩ := hr
    constructor <;> nlinarith
theorem abO (q0 : 0 ≤ q) (k) (r : ℝ) : |T.aO k r - T.bO k r| ≤ q := by
  unfold aO bO; rw [show T.θ (k+1) - (T.θ (k+1) + T.off k) = -T.off k by ring, abs_neg]; exact T.off_le q0 k
end Track
end Ropelength
