/- Functions made of cells: on `[2k, 2k+1]` the function is `E k`, on `[2k+1, 2k+2]` it is `O k`, both in the parameter `r ∈ [0,1]`. -/
import Ropelength.Cells
open Real Set Filter
open scoped Topology

namespace Ropelength
variable {X : Type*}

/-- the value on cell `m` -/
def zcell (E O : ℤ → ℝ → X) (m : ℤ) (x : ℝ) : X := if m % 2 = 0 then E (m / 2) (x - m) else O (m / 2) (x - m)

noncomputable def zig (E O : ℤ → ℝ → X) (x : ℝ) : X := zcell E O ⌊x⌋ x

theorem zcell_even (E O : ℤ → ℝ → X) (k : ℤ) (x : ℝ) : zcell E O (2*k) x = E k (x - 2*k) := by
  unfold zcell; rw [if_pos (by omega), show 2*k/2 = k by omega]; push_cast; rfl

theorem zcell_odd (E O : ℤ → ℝ → X) (k : ℤ) (x : ℝ) : zcell E O (2*k+1) x = O k (x - (2*k+1)) := by
  unfold zcell; rw [if_neg (by omega), show (2*k+1)/2 = k by omega]; push_cast; rfl

theorem parity (m : ℤ) : ∃ k : ℤ, m = 2*k ∨ m = 2*k+1 := ⟨m/2, by omega⟩

variable {E O : ℤ → ℝ → X}

/-- on the closed cell `m` the function is given by the formula of the cell -/
theorem zig_eq (h1 : ∀ k, E k 1 = O k 0) (h2 : ∀ k, O k 1 = E (k+1) 0) (m : ℤ) {x : ℝ} (hx : x ∈ Icc (m:ℝ) (m+1)) :
    zig E O x = zcell E O m x := by
  rcases hx.2.eq_or_lt with e | l
  · have f : ⌊x⌋ = m + 1 := by rw [e, show ((m:ℝ)+1) = ((m+1 : ℤ):ℝ) by push_cast; ring, Int.floor_intCast]
    unfold zig; rw [f]
    obtain ⟨k, rfl | rfl⟩ := parity m
    · rw [zcell_odd, zcell_even, e]; push_cast
      rw [show (2*(k:ℝ)+1 - (2*k+1)) = 0 by ring, show (2*(k:ℝ)+1 - 2*k) = 1 by ring, h1]
    · rw [show 2*k+1+1 = 2*(k+1) by ring, zcell_even, zcell_odd, e]; push_cast
      rw [show (2*(k:ℝ)+1+1 - 2*(k+1)) = 0 by ring, show (2*(k:ℝ)+1+1 - (2*k+1)) = 1 by ring, h2]
  · have f : ⌊x⌋ = m := Int.floor_eq_iff.2 ⟨hx.1, l⟩
    unfold zig; rw [f]

theorem zig_even (h1 : ∀ k, E k 1 = O k 0) (h2 : ∀ k, O k 1 = E (k+1) 0) (k : ℤ) {x : ℝ} (hx : x ∈ Icc (2*k:ℝ) (2*k+1)) :
    zig E O x = E k (x - 2*k) := by
  rw [zig_eq h1 h2 (2*k) (by push_cast; exact hx), zcell_even]

theorem zig_odd (h1 : ∀ k, E k 1 = O k 0) (h2 : ∀ k, O k 1 = E (k+1) 0) (k : ℤ) {x : ℝ} (hx : x ∈ Icc (2*k+1:ℝ) (2*k+2)) :
    zig E O x = O k (x - (2*k+1)) := by
  rw [zig_eq h1 h2 (2*k+1) (by push_cast; exact ⟨hx.1, by linarith [hx.2]⟩), zcell_odd]

/-- derivatives, cell by cell -/
theorem zig_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E O E' O' : ℤ → ℝ → V}
    (h1 : ∀ k, E k 1 = O k 0) (h2 : ∀ k, O k 1 = E (k+1) 0)
    (dE : ∀ k, ∀ r ∈ Icc (0:ℝ) 1, HasDerivWithinAt (E k) (E' k r) (Icc 0 1) r)
    (dO : ∀ k, ∀ r ∈ Icc (0:ℝ) 1, HasDerivWithinAt (O k) (O' k r) (Icc 0 1) r)
    (m : ℤ) (x : ℝ) (hx : x ∈ Icc (m:ℝ) (m+1)) : HasDerivWithinAt (zig E O) (zcell E' O' m x) (Icc (m:ℝ) (m+1)) x := by
  have key : ∀ (f f' : ℝ → V), (∀ r ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' r) (Icc 0 1) r) →
      HasDerivWithinAt (fun x => f (x - m)) (f' (x - m)) (Icc (m:ℝ) (m+1)) x := fun f f' h => by
    have a := h (x - m) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have b : HasDerivWithinAt (fun x : ℝ => x - m) 1 (Icc (m:ℝ) (m+1)) x := (hasDerivWithinAt_id x _).sub_const _
    have := HasDerivWithinAt.scomp x a b (show MapsTo (fun x : ℝ => x - m) (Icc (m:ℝ) (m+1)) (Icc 0 1) from fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    simpa using this
  have c : HasDerivWithinAt (zcell E O m) (zcell E' O' m x) (Icc (m:ℝ) (m+1)) x := by
    unfold zcell
    by_cases p : m % 2 = 0
    · simp only [if_pos p]; exact key _ _ (dE _)
    · simp only [if_neg p]; exact key _ _ (dO _)
  exact c.congr_of_mem (fun y hy => zig_eq h1 h2 m hy) hx

theorem zcell_cont {V : Type*} [TopologicalSpace V] {E O : ℤ → ℝ → V} (cE : ∀ k, ContinuousOn (E k) (Icc 0 1))
    (cO : ∀ k, ContinuousOn (O k) (Icc 0 1)) (m : ℤ) : ContinuousOn (zcell E O m) (Icc (m:ℝ) (m+1)) := by
  have key : ∀ f : ℝ → V, ContinuousOn f (Icc 0 1) → ContinuousOn (fun x => f (x - m)) (Icc (m:ℝ) (m+1)) := fun f h =>
    h.comp (by fun_prop) fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  unfold zcell
  by_cases p : m % 2 = 0
  · simp only [if_pos p]; exact key _ (cE _)
  · simp only [if_neg p]; exact key _ (cO _)

/-- shift by `2 n` -/
theorem zig_shift {Y : Type*} (φ : X → Y) (ψ : X → Y) (n : ℤ) (hE : ∀ k r, φ (E (k+n) r) = ψ (E k r)) (hO : ∀ k r, φ (O (k+n) r) = ψ (O k r)) (x : ℝ) :
    φ (zig E O (x + 2*n)) = ψ (zig E O x) := by
  have f : ⌊x + 2*n⌋ = ⌊x⌋ + 2*n := by
    rw [show (x + 2*(n:ℝ)) = x + ((2*n : ℤ):ℝ) by push_cast; ring, Int.floor_add_intCast]
  unfold zig zcell
  rw [f, show (⌊x⌋ + 2*n) % 2 = ⌊x⌋ % 2 by omega, show (⌊x⌋ + 2*n) / 2 = ⌊x⌋/2 + n by omega,
    show x + 2*(n:ℝ) - ((⌊x⌋ + 2*n : ℤ):ℝ) = x - ⌊x⌋ by push_cast; ring]
  split
  · exact hE _ _
  · exact hO _ _

/-- sums over the integers -/
theorem exists_sum {G : Type*} [AddCommGroup G] (f : ℤ → G) : ∃ F : ℤ → G, ∀ k, F (k+1) = F k + f k := by
  refine ⟨fun k => (∑ j ∈ Finset.Ico 0 k, f j) - ∑ j ∈ Finset.Ico k 0, f j, fun k => ?_⟩
  beta_reduce
  rcases le_or_gt 0 k with h | h
  · rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp),
      Finset.Ico_eq_empty (show ¬ k+1 < 0 by omega), Finset.Ico_eq_empty (show ¬ k < 0 by omega)]
    abel
  · rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.sum_insert (by simp),
      Finset.Ico_eq_empty (show ¬ (0:ℤ) < k+1 by omega), Finset.Ico_eq_empty (show ¬ (0:ℤ) < k by omega)]
    simp

theorem sum_periodic {G : Type*} [AddCommGroup G] {f F : ℤ → G} (h : ∀ k, F (k+1) = F k + f k) (n : ℤ) (p : ∀ k, f (k+n) = f k) (k : ℤ) :
    F (k+n) - F k = F n - F 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show (k:ℤ)+1+n = (k+n)+1 by ring, h, h, p, ← ih]; abel
  | pred k ih =>
    rw [← ih]
    have a := h (-(k:ℤ)-1+n)
    have b := h (-(k:ℤ)-1)
    rw [show -(k:ℤ)-1+n+1 = -k+n by ring] at a
    rw [show -(k:ℤ)-1+1 = -k by ring] at b
    rw [a, b, p]; abel
end Ropelength
