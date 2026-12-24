/- Curves made of unit cells `[m, m+1]`, `m ∈ ℤ`. On a cell the curve moves, or is vertical, or rests.
The height is interpolated between `z` (the straightened link) and `h` (a Legendrian lift).
Here: this family of links is regular. -/
import Ropelength.Published
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

/-- the horizontal unit vector of direction `a` half-turns -/
noncomputable def dir (a : ℝ) : ℂ := Complex.exp ((π * a : ℝ) * Complex.I)

theorem dir_re (a : ℝ) : (dir a).re = cos (π * a) := Complex.exp_ofReal_mul_I_re _
theorem dir_im (a : ℝ) : (dir a).im = sin (π * a) := Complex.exp_ofReal_mul_I_im _
theorem dir_cont : Continuous dir := by unfold dir; fun_prop

/-- `s = 1` or `s = -1` chooses the contact structure; `M` bounds the slopes. `a` is the direction of the shadow, and `b` a second
direction that is constant on the vertical cells and differs from `a` by at most `q < 1/2`.
On a vertical cell the heights `z` and `h` are affine functions of one another, with derivatives `α p`, `β p`, `p > 0`. -/
structure Cells (n : ℕ) (M q s : ℝ) where
  P : Fin n → ℕ
  P_pos : ∀ i, 0 < P i
  c : Fin n → ℝ → ℂ
  z : Fin n → ℝ → ℝ
  h : Fin n → ℝ → ℝ
  a : Fin n → ℝ → ℝ
  b : Fin n → ℝ → ℝ
  c' : Fin n → ℤ → ℝ → ℂ
  z' : Fin n → ℤ → ℝ → ℝ
  h' : Fin n → ℤ → ℝ → ℝ
  a' : Fin n → ℤ → ℝ → ℝ
  b' : Fin n → ℤ → ℝ → ℝ
  dc : ∀ i (m : ℤ), ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt (c i) (c' i m x) (Icc (m:ℝ) (m+1)) x
  dz : ∀ i (m : ℤ), ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt (z i) (z' i m x) (Icc (m:ℝ) (m+1)) x
  dh : ∀ i (m : ℤ), ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt (h i) (h' i m x) (Icc (m:ℝ) (m+1)) x
  da : ∀ i (m : ℤ), ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt (a i) (a' i m x) (Icc (m:ℝ) (m+1)) x
  db : ∀ i (m : ℤ), ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt (b i) (b' i m x) (Icc (m:ℝ) (m+1)) x
  cc : ∀ i (m : ℤ), ContinuousOn (c' i m) (Icc (m:ℝ) (m+1))
  cz : ∀ i (m : ℤ), ContinuousOn (z' i m) (Icc (m:ℝ) (m+1))
  ch : ∀ i (m : ℤ), ContinuousOn (h' i m) (Icc (m:ℝ) (m+1))
  ca : ∀ i (m : ℤ), ContinuousOn (a' i m) (Icc (m:ℝ) (m+1))
  cb : ∀ i (m : ℤ), ContinuousOn (b' i m) (Icc (m:ℝ) (m+1))
  pc : ∀ i, Function.Periodic (c i) (P i)
  pz : ∀ i, Function.Periodic (z i) (P i)
  ph : ∀ i, Function.Periodic (h i) (P i)
  pab : ∀ i, ∃ w : ℤ, ∀ x, a i (x + P i) = a i x + 2 * w ∧ b i (x + P i) = b i x + 2 * w
  q1 : q < 1/2
  ab : ∀ i x, |a i x - b i x| ≤ q
  M0 : 0 ≤ M
  Move : Fin n → ℤ → Prop
  Vert : Fin n → ℤ → Prop
  Rest : Fin n → ℤ → Prop
  kind : ∀ i m, Move i m ∨ Vert i m ∨ Rest i m
  move : ∀ i (m : ℤ), Move i m → (∀ x ∈ Icc (m:ℝ) (m+1), ∃ r > (0:ℝ), c' i m x = r * dir (a i x) ∧ |z' i m x| ≤ M * r ∧ |h' i m x| ≤ M * r) ∧
    ∃ k : ℤ, ∀ x ∈ Icc (m:ℝ) (m+1), s * h i x - a i x = k
  vert : ∀ i (m : ℤ), Vert i m → ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ (∀ x ∈ Icc (m:ℝ) (m+1), ∃ p > 0, c' i m x = 0 ∧
    z' i m x = α * p ∧ h' i m x = β * p ∧ b' i m x = 0) ∧ (α = 0 ∨ β = 0 → ∀ x ∈ Icc (m:ℝ) (m+1), a' i m x = 0)
  rest : ∀ i (m : ℤ), Rest i m → ∀ x ∈ Icc (m:ℝ) (m+1), c' i m x = 0 ∧ z' i m x = 0 ∧ h' i m x = 0 ∧ a' i m x = 0 ∧ b' i m x = 0
  /-- at the integers the contact plane contains the direction of the shadow -/
  int : ∀ i (m : ℤ), ∃ k : ℤ, s * h i m - a i m = k
  /-- between two vertical cells there is a moving cell -/
  adj : ∀ i m m', m < m' → Vert i m → Vert i m' → ∃ k, m < k ∧ k < m' ∧ Move i k
  simple : ∀ t ∈ I01, ∀ i j x y, c i x = c j y → (1-t) * z i x + t * h i x = (1-t) * z j y + t * h j y →
    i = j ∧ ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P i), c i w = c i x ∧ (1-t) * z i w + t * h i w = (1-t) * z i x + t * h i x

/-- a function that is continuous on every cell is continuous -/
theorem continuous_of_cells {X : Type*} [TopologicalSpace X] {f : ℝ → X} (h : ∀ m : ℤ, ContinuousOn f (Icc (m:ℝ) (m+1))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have a := h (⌈x⌉ - 1)
    have l : ((⌈x⌉ - 1 : ℤ):ℝ) < x := by push_cast; linarith [Int.ceil_lt_add_one x]
    have u : x ≤ ((⌈x⌉ - 1 : ℤ):ℝ) + 1 := by push_cast; linarith [Int.le_ceil x]
    refine (a x ⟨l.le, u⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [Ioo_mem_nhdsLT l] with y hy using ⟨hy.1.le, hy.2.le.trans u⟩
  · have a := h ⌊x⌋
    have l := Int.floor_le x
    have u := Int.lt_floor_add_one x
    refine (a x ⟨l, u.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [Ioo_mem_nhdsGT u] with y hy using ⟨l.trans hy.1.le, hy.2.le⟩

/-- a function that is monotone on the part of an interval in every cell is monotone on the interval -/
theorem monotone_of_cells {f : ℝ → ℝ} {A B : ℝ} (h : ∀ m : ℤ, ∀ x y, A ≤ x → y ≤ B → (m:ℝ) ≤ x → x ≤ y → y ≤ m+1 → f x ≤ f y) :
    ∀ x y, A ≤ x → x ≤ y → y ≤ B → f x ≤ f y := by
  have key : ∀ N : ℕ, ∀ x y, A ≤ x → x ≤ y → y ≤ B → y ≤ ⌊x⌋ + 1 + N → f x ≤ f y := by
    intro N
    induction N with
    | zero =>
      intro x y h1 h2 h3 h4
      exact h ⌊x⌋ x y h1 h3 (Int.floor_le x) h2 (by simpa using h4)
    | succ N ih =>
      intro x y h1 h2 h3 h4
      by_cases c : y ≤ ⌊x⌋ + 1
      · exact h ⌊x⌋ x y h1 h3 (Int.floor_le x) h2 c
      push_neg at c
      have l := (Int.lt_floor_add_one x).le
      refine (h ⌊x⌋ x (⌊x⌋+1) h1 (c.le.trans h3) (Int.floor_le x) l le_rfl).trans ?_
      refine ih _ y (h1.trans l) c.le h3 ?_
      have : ⌊((⌊x⌋:ℝ)+1)⌋ = ⌊x⌋ + 1 := by
        have : ((⌊x⌋:ℝ)+1) = ((⌊x⌋+1 : ℤ):ℝ) := by push_cast; ring
        rw [this, Int.floor_intCast]
      rw [this]; push_cast at h4 ⊢; linarith
  intro x y h1 h2 h3
  obtain ⟨N, hN⟩ := exists_nat_ge (y - ⌊x⌋)
  exact key N x y h1 h2 h3 (by linarith)

/-- monotone on a part of a cell, from the derivative -/
theorem mono_cell {f f' : ℝ → ℝ} {m x y : ℝ} (d : ∀ w ∈ Icc m (m+1), HasDerivWithinAt f (f' w) (Icc m (m+1)) w)
    (h1 : m ≤ x) (h2 : x ≤ y) (h3 : y ≤ m+1) (p : ∀ w ∈ Icc x y, 0 ≤ f' w) : f x ≤ f y := by
  have sub : Icc x y ⊆ Icc m (m+1) := Icc_subset_Icc h1 h3
  have : MonotoneOn f (Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y) (fun w hw => ((d w (sub hw)).mono sub).continuousWithinAt)
      (fun w hw => (d w (sub (interior_subset hw))).mono (interior_subset.trans sub)) fun w hw => p w (interior_subset hw)
  exact this ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2

theorem const_cell {f f' : ℝ → ℝ} {m x y : ℝ} (d : ∀ w ∈ Icc m (m+1), HasDerivWithinAt f (f' w) (Icc m (m+1)) w)
    (h1 : m ≤ x) (h2 : x ≤ y) (h3 : y ≤ m+1) (p : ∀ w ∈ Icc x y, f' w = 0) : f x = f y := by
  refine le_antisymm (mono_cell d h1 h2 h3 fun w hw => (p w hw).ge) ?_
  have := mono_cell (f := fun w => -f w) (f' := fun w => -f' w) (fun w hw => (d w hw).neg) h1 h2 h3 fun w hw => by simp [p w hw]
  linarith

namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s)

theorem cont_c (i) : Continuous (D.c i) := continuous_of_cells fun m x hx => (D.dc i m x hx).continuousWithinAt
theorem cont_z (i) : Continuous (D.z i) := continuous_of_cells fun m x hx => (D.dz i m x hx).continuousWithinAt
theorem cont_h (i) : Continuous (D.h i) := continuous_of_cells fun m x hx => (D.dh i m x hx).continuousWithinAt
theorem cont_a (i) : Continuous (D.a i) := continuous_of_cells fun m x hx => (D.da i m x hx).continuousWithinAt
theorem cont_b (i) : Continuous (D.b i) := continuous_of_cells fun m x hx => (D.db i m x hx).continuousWithinAt

/-- inner product with a fixed horizontal vector -/
noncomputable def dot (u w : ℂ) : ℝ := u.re * w.re + u.im * w.im

theorem dot_sub (u u' w : ℂ) : dot (u - u') w = dot u w - dot u' w := by unfold dot; rw [Complex.sub_re, Complex.sub_im]; ring

theorem dot_dir (r : ℝ) (a b : ℝ) : dot (r * dir a) (dir b) = r * cos (π * (a - b)) := by
  unfold dot
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, dir_re, dir_im, dir_re, dir_im, mul_sub, cos_sub]; ring

theorem dot_le (r a : ℝ) (hr : 0 ≤ r) (w : ℂ) (hw : ‖w‖ = 1) : dot (r * dir a) w ≤ r := by
  unfold dot
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, dir_re, dir_im]
  have q : w.re^2 + w.im^2 = 1 := by
    have := Complex.normSq_eq_norm_sq w; rw [hw, Complex.normSq_apply] at this; nlinarith
  have : cos (π*a) * w.re + sin (π*a) * w.im ≤ 1 := by
    nlinarith [sq_nonneg (cos (π*a) - w.re), sq_nonneg (sin (π*a) - w.im), sin_sq_add_cos_sq (π*a)]
  nlinarith

theorem dot_deriv {f : ℝ → ℂ} {f' : ℂ} {S : Set ℝ} {x : ℝ} (h : HasDerivWithinAt f f' S x) (w : ℂ) :
    HasDerivWithinAt (fun x => dot (f x) w) (dot f' w) S x := by
  unfold dot
  have r : HasDerivWithinAt (fun x => (f x).re) f'.re S x := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x h
  have i : HasDerivWithinAt (fun x => (f x).im) f'.im S x := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x h
  exact (r.mul_const _).add (i.mul_const _)

theorem cos_low {x r : ℝ} (h : |x| ≤ r) (r1 : r ≤ 1/2) : cos (π * r) ≤ cos (π * x) := by
  rw [← cos_abs (π * x), abs_mul, abs_of_pos pi_pos]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

theorem cos_pos_low {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1/2) : 0 < cos (π * r) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

include D in
theorem q0 (i : Fin n) : 0 ≤ q := (abs_nonneg _).trans (D.ab i 0)

/-- Near a stretch on which the shadow rests there is at most one vertical cell. -/
theorem one_vert (i : Fin n) (x0 x1 : ℝ) (hc : ∀ w ∈ Icc x0 x1, D.c i w = D.c i x0) :
    ∃ δ > 0, ∀ m m' : ℤ, D.Vert i m → D.Vert i m' → (m:ℝ) < x1 + δ → x0 - δ < m + 1 → (m':ℝ) < x1 + δ → x0 - δ < m' + 1 → m = m' := by
  -- cells that meet the open neighbourhood already touch `[x0, x1]`
  obtain ⟨δ, δ0, h1, h2⟩ : ∃ δ > 0, (∀ m : ℤ, (m:ℝ) < x1 + δ → (m:ℝ) ≤ x1) ∧ ∀ m : ℤ, x0 - δ < (m:ℝ) + 1 → x0 ≤ m + 1 := by
    refine ⟨min (⌊x1⌋ + 1 - x1) (x0 - (⌈x0⌉ - 1)), lt_min (by linarith [Int.lt_floor_add_one x1]) (by linarith [Int.ceil_lt_add_one x0]), ?_, ?_⟩
    · intro m hm
      have : (m:ℝ) < ((⌊x1⌋ + 1 : ℤ):ℝ) := by push_cast; linarith [min_le_left ((⌊x1⌋:ℝ) + 1 - x1) (x0 - (⌈x0⌉ - 1))]
      have : m < ⌊x1⌋ + 1 := by exact_mod_cast this
      exact Int.le_floor.1 (by omega)
    · intro m hm
      have : ((⌈x0⌉ - 1 : ℤ):ℝ) < ((m + 1 : ℤ):ℝ) := by push_cast; linarith [min_le_right ((⌊x1⌋:ℝ) + 1 - x1) (x0 - (⌈x0⌉ - 1))]
      have : ⌈x0⌉ - 1 < m + 1 := by exact_mod_cast this
      have := Int.ceil_le.1 (show ⌈x0⌉ ≤ m + 1 by omega)
      push_cast at this; exact this
  have noMove : ∀ m k m' : ℤ, x0 ≤ (m:ℝ) + 1 → (m':ℝ) ≤ x1 → m < k → k < m' → ¬D.Move i k := by
    intro m k m' a b c d mv
    have c' : (m:ℝ) + 1 ≤ k := by exact_mod_cast c
    have d' : (k:ℝ) + 1 ≤ m' := by exact_mod_cast d
    obtain ⟨f, -⟩ := D.move i k mv
    have mem : (k:ℝ) ∈ Icc (k:ℝ) (k+1) := ⟨le_rfl, by linarith⟩
    obtain ⟨r, r0, e, -⟩ := f k mem
    have z0 : D.c' i k k = 0 := by
      have u := D.dc i k k mem
      have v : HasDerivWithinAt (D.c i) 0 (Icc (k:ℝ) (k+1)) k := by
        refine (hasDerivWithinAt_const (k:ℝ) (Icc (k:ℝ) (k+1)) (D.c i x0)).congr_of_mem (fun y hy => hc y ⟨?_, ?_⟩) mem
        · linarith [hy.1]
        · linarith [hy.2]
      exact (uniqueDiffOn_Icc (by linarith) _ mem).eq_deriv _ u v
    rw [e] at z0
    have : dir (D.a i k) ≠ 0 := Complex.exp_ne_zero _
    rcases mul_eq_zero.1 z0 with h | h
    · exact r0.ne' (by exact_mod_cast h)
    · exact this h
  refine ⟨δ, δ0, fun m m' hm hm' a b a' b' => ?_⟩
  rcases lt_trichotomy m m' with l | l | l
  · obtain ⟨k, k1, k2, mv⟩ := D.adj i m m' l hm hm'
    exact absurd mv (noMove m k m' (h2 m b) (h1 m' a') k1 k2)
  · exact l
  · obtain ⟨k, k1, k2, mv⟩ := D.adj i m' m l hm' hm
    exact absurd mv (noMove m' k m (h2 m' b') (h1 m a) k1 k2)

/-- the height slope of a vertical cell keeps its sign for a short time after (or before) `t0` -/
theorem time_sign (α β t0 d : ℝ) (hd : d = 1 ∨ d = -1) (ne : α ≠ 0 ∨ β ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ δ > 0, ∀ t, 0 ≤ d * (t - t0) → |t - t0| < δ → 0 ≤ σ * ((1-t) * α + t * β) := by
  set f0 := (1-t0) * α + t0 * β with hf
  have e : ∀ t, (1-t) * α + t * β = f0 + (t - t0) * (β - α) := fun t => by rw [hf]; ring
  rcases lt_trichotomy f0 0 with h | h | h
  · refine ⟨-1, Or.inr rfl, -f0 / (|β - α| + 1), div_pos (by linarith) (by positivity), fun t _ ht => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at ht
    have : (t - t0) * (β - α) ≤ |t - t0| * |β - α| := by rw [← abs_mul]; exact le_abs_self _
    rw [e]; nlinarith [abs_nonneg (t - t0)]
  · have nz : β - α ≠ 0 := fun k => by
      have : β = α := by linarith
      rw [this] at hf ne; have : α = 0 := by linarith
      rcases ne with n | n <;> exact n this
    rcases lt_or_gt_of_ne nz with k | k
    · refine ⟨-d, by rcases hd with r | r <;> rw [r] <;> simp, 1, one_pos, fun t ht _ => ?_⟩
      rw [e, h]; nlinarith
    · refine ⟨d, hd, 1, one_pos, fun t ht _ => ?_⟩
      rw [e, h]; nlinarith
  · refine ⟨1, Or.inl rfl, f0 / (|β - α| + 1), div_pos h (by positivity), fun t _ ht => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at ht
    have : -((t - t0) * (β - α)) ≤ |t - t0| * |β - α| := by rw [← abs_mul]; exact neg_le_abs _
    rw [e]; nlinarith [abs_nonneg (t - t0)]

/-- near a rest, shortly after or before `t0`, the vertical cells go in one direction -/
theorem same_sign (i : Fin n) (x0 x1 t0 d : ℝ) (hd : d = 1 ∨ d = -1) (hc : ∀ w ∈ Icc x0 x1, D.c i w = D.c i x0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ δ > 0, ∀ m : ℤ, D.Vert i m → (m:ℝ) < x1 + δ → x0 - δ < m + 1 → ∀ t, 0 ≤ d * (t - t0) → |t - t0| < δ →
      ∀ x ∈ Icc (m:ℝ) (m+1), 0 ≤ σ * ((1-t) * D.z' i m x + t * D.h' i m x) := by
  obtain ⟨δ, δ0, one⟩ := D.one_vert i x0 x1 hc
  by_cases ex : ∃ m : ℤ, D.Vert i m ∧ (m:ℝ) < x1 + δ ∧ x0 - δ < m + 1
  · obtain ⟨m, hv, a, b⟩ := ex
    obtain ⟨α, β, ne, f, -⟩ := D.vert i m hv
    obtain ⟨σ, hσ, δ', δ0', sg⟩ := time_sign α β t0 d hd ne
    refine ⟨σ, hσ, min δ δ', lt_min δ0 δ0', fun m' hv' a' b' t ht ht' x hx => ?_⟩
    have l := min_le_left δ δ'
    have e := one m m' hv hv' a b (by linarith) (by linarith)
    subst e
    obtain ⟨p, p0, -, z, h, -⟩ := f x hx
    have := sg t ht (ht'.trans_le (min_le_right _ _))
    rw [z, h, show σ * ((1-t) * (α * p) + t * (β * p)) = σ * ((1-t) * α + t * β) * p by ring]
    exact mul_nonneg this p0.le
  · exact ⟨1, Or.inl rfl, δ, δ0, fun m hv a b => absurd ⟨m, hv, a, b⟩ ex⟩

/-- the height at time `t` -/
noncomputable def ht (t : ℝ) (i : Fin n) (x : ℝ) : ℝ := (1-t) * D.z i x + t * D.h i x

theorem cont_ht (i) : Continuous fun q : ℝ × ℝ => D.ht q.1 i q.2 := by
  have a := D.cont_z i
  have b := D.cont_h i
  unfold ht; fun_prop

/-- `x` is in a moving cell -/
def Moves (i : Fin n) (x : ℝ) : Prop := ∃ m : ℤ, D.Move i m ∧ x ∈ Icc (m:ℝ) (m+1)

theorem move_dot (i : Fin n) (a0 r0 : ℝ) (r1 : r0 ≤ 1/2) (m : ℤ) (k : D.Move i m) (u : ℝ) (hu : u ∈ Icc (m:ℝ) (m+1)) (ha : |D.a i u - a0| ≤ r0) :
    ∃ r > (0:ℝ), D.c' i m u = r * dir (D.a i u) ∧ cos (π * r0) * r ≤ dot (D.c' i m u) (dir a0) ∧ |D.z' i m u| ≤ M * r ∧ |D.h' i m u| ≤ M * r := by
  obtain ⟨r, r0, e, b1, b2⟩ := (D.move i m k).1 u hu
  refine ⟨r, r0, e, ?_, b1, b2⟩
  rw [e, dot_dir, mul_comm]
  exact mul_le_mul_of_nonneg_left (cos_low ha r1) r0.le

/-- `⟨c, u⟩ - κ⟨c, w⟩` increases, where the direction varies little -/
theorem shadow_inc (i : Fin n) (a0 r0 A B : ℝ) (r1 : r0 ≤ 1/2) (r2 : 0 ≤ cos (π * r0)) (ha : ∀ x ∈ Icc A B, D.Moves i x → |D.a i x - a0| ≤ r0)
    {x y : ℝ} (h1 : A ≤ x) (h2 : x ≤ y) (h3 : y ≤ B) :
    ∀ w : ℂ, ‖w‖ = 1 → cos (π * r0) * dot (D.c i y - D.c i x) w ≤ dot (D.c i y - D.c i x) (dir a0) := by
  intro w hw
  have := monotone_of_cells (f := fun x => dot (D.c i x) (dir a0) - cos (π * r0) * dot (D.c i x) w) (A := A) (B := B) (fun (m:ℤ) x y a1 a2 a3 a4 a5 => by
    refine mono_cell (f' := fun x => dot (D.c' i m x) (dir a0) - cos (π * r0) * dot (D.c' i m x) w)
      (fun u hu => (dot_deriv (D.dc i m u hu) _).sub ((dot_deriv (D.dc i m u hu) _).const_mul _)) a3 a4 a5 fun u hu => ?_
    have hu' : u ∈ Icc (m:ℝ) (m+1) := ⟨a3.trans hu.1, hu.2.trans a5⟩
    beta_reduce
    rcases D.kind i m with k | k | k
    · obtain ⟨r, rp, e, l, -⟩ := D.move_dot i a0 r0 r1 m k u hu' (ha u ⟨a1.trans hu.1, hu.2.trans a2⟩ ⟨m, k, hu'⟩)
      have := dot_le r (D.a i u) rp.le w hw
      rw [← e] at this; nlinarith
    · obtain ⟨_, _, _, f, _⟩ := D.vert i m k
      obtain ⟨p, -, z, -⟩ := f u hu'
      rw [z]; simp [dot]
    · rw [(D.rest i m k u hu').1]; simp [dot]) x y h1 h2 h3
  rw [dot_sub, dot_sub]; simp only at this; linarith

/-- `σ·height + (M/κ)⟨c, u⟩` increases near a rest -/
theorem height_inc (i : Fin n) (a0 r0 σ A B : ℝ) (r1 : r0 ≤ 1/2) (r2 : 0 < cos (π * r0)) (ha : ∀ x ∈ Icc A B, D.Moves i x → |D.a i x - a0| ≤ r0)
    (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ I01)
    (hv : ∀ m : ℤ, D.Vert i m → (m:ℝ) ≤ B → A ≤ m + 1 → ∀ x ∈ Icc (m:ℝ) (m+1), 0 ≤ σ * ((1-t) * D.z' i m x + t * D.h' i m x))
    {x y : ℝ} (h1 : A ≤ x) (h2 : x ≤ y) (h3 : y ≤ B) :
    0 ≤ σ * (D.ht t i y - D.ht t i x) + M / cos (π * r0) * dot (D.c i y - D.c i x) (dir a0) := by
  obtain ⟨t0, t1⟩ := ht
  have := monotone_of_cells (f := fun x => σ * D.ht t i x + M / cos (π * r0) * dot (D.c i x) (dir a0)) (A := A) (B := B) (fun (m:ℤ) x y a1 a2 a3 a4 a5 => by
    refine mono_cell (f' := fun x => σ * ((1-t) * D.z' i m x + t * D.h' i m x) + M / cos (π * r0) * dot (D.c' i m x) (dir a0))
      (fun u hu => ((((D.dz i m u hu).const_mul _).add ((D.dh i m u hu).const_mul _)).const_mul _).add
        ((dot_deriv (D.dc i m u hu) _).const_mul _)) a3 a4 a5 fun u hu => ?_
    have hu' : u ∈ Icc (m:ℝ) (m+1) := ⟨a3.trans hu.1, hu.2.trans a5⟩
    have M0 := D.M0
    beta_reduce
    rcases D.kind i m with k | k | k
    · obtain ⟨r, rp, e, l, b1, b2⟩ := D.move_dot i a0 r0 r1 m k u hu' (ha u ⟨a1.trans hu.1, hu.2.trans a2⟩ ⟨m, k, hu'⟩)
      have l' : M * r ≤ M / cos (π * r0) * dot (D.c' i m u) (dir a0) := by
        have := mul_le_mul_of_nonneg_left l (div_nonneg M0 r2.le)
        refine le_trans (le_of_eq ?_) this
        field_simp
      rw [abs_le] at b1 b2
      have q : |(1-t) * D.z' i m u + t * D.h' i m u| ≤ M * r := by rw [abs_le]; constructor <;> nlinarith
      rw [abs_le] at q
      rcases hσ with e | e <;> rw [e] <;> linarith [q.1, q.2]
    · have := hv m k (by linarith [hu.1, hu.2]) (by linarith [hu.1, hu.2]) u hu'
      obtain ⟨_, _, _, f, _⟩ := D.vert i m k
      obtain ⟨p, -, z, -⟩ := f u hu'
      rw [z]; simp only [dot, Complex.zero_re, Complex.zero_im]; linarith
    · obtain ⟨r1, r2, r3, -⟩ := D.rest i m k u hu'
      rw [r1, r2, r3]; simp [dot]) x y h1 h2 h3
  rw [dot_sub]; simp only at this; linarith

variable (e1 e2 v : E3)
/-- the family of links -/
noncomputable def fam (t : ℝ) (i : Fin n) (x : ℝ) : E3 := pt e1 e2 v (D.c i x) (D.ht t i x)
variable {e1 e2 v}

theorem cont_fam (i) : Continuous fun q : ℝ × ℝ => D.fam e1 e2 v q.1 i q.2 := by
  have a : Continuous fun q : ℝ × ℝ => (D.c i q.2, D.ht q.1 i q.2) := ((D.cont_c i).comp continuous_snd).prodMk (D.cont_ht i)
  have b := continuous_pt (e1 := e1) (e2 := e2) (v := v)
  exact Continuous.comp (g := fun q : ℂ × ℝ => pt e1 e2 v q.1 q.2) (f := fun q : ℝ × ℝ => (D.c i q.2, D.ht q.1 i q.2)) b a

theorem fam_per (t i) : Function.Periodic (D.fam e1 e2 v t i) (D.P i) := fun x => by
  unfold fam ht; rw [D.pc i x, D.pz i x, D.ph i x]

theorem fam_simple (F : Frame e1 e2 v) {t : ℝ} (tI : t ∈ I01) (i j x y) (e : D.fam e1 e2 v t i x = D.fam e1 e2 v t j y) :
    i = j ∧ ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * D.P i), D.fam e1 e2 v t i w = D.fam e1 e2 v t i x := by
  obtain ⟨a, b⟩ := F.pt_inj e
  obtain ⟨c, m, h⟩ := D.simple t tI i j x y a b
  refine ⟨c, m, fun w hw => ?_⟩
  unfold fam ht
  rw [(h w hw).1, (h w hw).2]

/-- A rest of the curve is a rest of the direction `b`; at the times 0 and 1 also of `a`. -/
theorem rest_ab (i : Fin n) {t x0 x1 : ℝ} (hc : ∀ w ∈ Icc x0 x1, D.c i w = D.c i x0)
    (hh : ∀ w ∈ Icc x0 x1, D.ht t i w = D.ht t i x0) : (∀ w ∈ Icc x0 x1, D.b i w = D.b i x0) ∧ (t = 0 ∨ t = 1 → ∀ w ∈ Icc x0 x1, D.a i w = D.a i x0) := by
  have key : ∀ f' : ℤ → ℝ → ℝ, ∀ f : ℝ → ℝ, (∀ m : ℤ, ∀ x ∈ Icc (m:ℝ) (m+1), HasDerivWithinAt f (f' m x) (Icc (m:ℝ) (m+1)) x) →
      (∀ m : ℤ, ∀ x y : ℝ, x0 ≤ x → y ≤ x1 → (m:ℝ) ≤ x → x < y → y ≤ m+1 → ∀ u ∈ Icc x y, f' m u = 0) → ∀ w ∈ Icc x0 x1, f w = f x0 := by
    intro f' f d z w hw
    refine le_antisymm ?_ ?_
    · have := monotone_of_cells (f := fun x => -f x) (A := x0) (B := x1) (fun (m:ℤ) x y a1 a2 a3 a4 a5 => by
        rcases a4.eq_or_lt with e | e
        · rw [e]
        · exact (congrArg Neg.neg (const_cell (d m) a3 a4 a5 (z m x y a1 a2 a3 e a5))).le) x0 w le_rfl hw.1 hw.2
      linarith
    · exact monotone_of_cells (f := f) (A := x0) (B := x1) (fun (m:ℤ) x y a1 a2 a3 a4 a5 => by
        rcases a4.eq_or_lt with e | e
        · rw [e]
        · exact (const_cell (d m) a3 a4 a5 (z m x y a1 a2 a3 e a5)).le) x0 w le_rfl hw.1 hw.2
  have pt : ∀ m : ℤ, ∀ x y : ℝ, x0 ≤ x → y ≤ x1 → (m:ℝ) ≤ x → x < y → y ≤ m+1 → ∀ u ∈ Icc x y, D.b' i m u = 0 ∧ (t = 0 ∨ t = 1 → D.a' i m u = 0) := by
    intro m x y a1 a2 a3 a4 a5 u hu
    have hu' : u ∈ Icc (m:ℝ) (m+1) := ⟨a3.trans hu.1, hu.2.trans a5⟩
    have sub : Icc x y ⊆ Icc (m:ℝ) (m+1) := Icc_subset_Icc a3 a5
    have dc0 : D.c' i m u = 0 := by
      have p := (D.dc i m u hu').mono sub
      have q : HasDerivWithinAt (D.c i) 0 (Icc x y) u :=
        (hasDerivWithinAt_const u (Icc x y) (D.c i x0)).congr_of_mem (fun w hw => hc w ⟨a1.trans hw.1, hw.2.trans a2⟩) hu
      exact (uniqueDiffOn_Icc a4 u hu).eq_deriv _ p q
    have dh0 : (1-t) * D.z' i m u + t * D.h' i m u = 0 := by
      have p := (((D.dz i m u hu').const_mul (1-t)).add ((D.dh i m u hu').const_mul t)).mono sub
      have q : HasDerivWithinAt (D.ht t i) 0 (Icc x y) u :=
        (hasDerivWithinAt_const u (Icc x y) (D.ht t i x0)).congr_of_mem (fun w hw => hh w ⟨a1.trans hw.1, hw.2.trans a2⟩) hu
      exact (uniqueDiffOn_Icc a4 u hu).eq_deriv _ p q
    rcases D.kind i m with k | k | k
    · obtain ⟨r, r0, e, -⟩ := (D.move i m k).1 u hu'
      rw [e] at dc0
      rcases mul_eq_zero.1 dc0 with h | h
      · exact absurd (by exact_mod_cast h) r0.ne'
      · exact absurd h (Complex.exp_ne_zero _)
    · obtain ⟨α, β, -, f, g⟩ := D.vert i m k
      obtain ⟨p, p0, -, z, h, b⟩ := f u hu'
      refine ⟨b, fun ht => g ?_ u hu'⟩
      rw [z, h] at dh0
      rcases ht with e | e <;> rw [e] at dh0
      · left; have : α * p = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right p0.ne'
      · right; have : β * p = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right p0.ne'
    · obtain ⟨-, -, -, a, b⟩ := D.rest i m k u hu'
      exact ⟨b, fun _ => a⟩
  exact ⟨key (D.b' i) (D.b i) (D.db i) fun m x y a1 a2 a3 a4 a5 u hu => (pt m x y a1 a2 a3 a4 a5 u hu).1,
    fun ht => key (D.a' i) (D.a i) (D.da i) fun m x y a1 a2 a3 a4 a5 u hu => (pt m x y a1 a2 a3 a4 a5 u hu).2 ht⟩

/-- a continuous function varies little near a rest of it -/
theorem near_rest {f : ℝ → ℝ} (cf : Continuous f) {x0 x1 : ℝ} (le : x0 ≤ x1) (r : ∀ w ∈ Icc x0 x1, f w = f x0) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ δ > 0, ∀ x, x0 - δ < x → x < x1 + δ → |f x - f x0| < ε := by
  obtain ⟨δ2, δ20, h2⟩ := Metric.continuousAt_iff.1 (cf.continuousAt (x := x0)) ε ε0
  obtain ⟨δ3, δ30, h3⟩ := Metric.continuousAt_iff.1 (cf.continuousAt (x := x1)) ε ε0
  have d2 := min_le_left δ2 δ3
  have d3 := min_le_right δ2 δ3
  refine ⟨min δ2 δ3, lt_min δ20 δ30, fun x a b => ?_⟩
  rcases le_total x x0 with l | l
  · exact h2 (show dist x x0 < δ2 by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rcases le_total x x1 with l' | l'
  · rw [r x ⟨l, l'⟩]; simpa using ε0
  · rw [← r x1 ⟨le, le_rfl⟩]
    exact h3 (show dist x x1 < δ3 by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

/-- **The family is regular.** -/
theorem regular (F : Frame e1 e2 v) : RegularFamily (fun i => (D.P i : ℝ)) (D.fam e1 e2 v) where
  pos i := by exact_mod_cast D.P_pos i
  cont := D.cont_fam
  per := D.fam_per
  simple t ht i j x y e := D.fam_simple F ht i j x y e
  loc t0 ht0 d hd i x0 x1 le hr := by
    have hc : ∀ w ∈ Icc x0 x1, D.c i w = D.c i x0 := fun w hw => (F.pt_inj (hr w hw)).1
    have hh : ∀ w ∈ Icc x0 x1, D.ht t0 i w = D.ht t0 i x0 := fun w hw => (F.pt_inj (hr w hw)).2
    obtain ⟨σ, hσ, δ1, δ10, sg⟩ := D.same_sign i x0 x1 t0 d hd hc
    have q0 := D.q0 i
    have q1 := D.q1
    obtain ⟨δ2, δ20, nb⟩ := near_rest (D.cont_b i) le (D.rest_ab i hc hh).1 ((1/2 - q)/2) (by linarith)
    set r0 := q + (1/2 - q)/2 with hr0
    have r1 : r0 < 1/2 := by rw [hr0]; linarith
    have κ0 : 0 < cos (π * r0) := cos_pos_low (by rw [hr0]; linarith) r1
    set κ := cos (π * r0) with hκ
    have κ1 : κ ≤ 1 := cos_le_one _
    set δ := min (δ1/2) δ2 with hδ
    have d1 : δ ≤ δ1/2 := min_le_left _ _
    have d2 : δ ≤ δ2 := min_le_right _ _
    have near : ∀ x, x0 - δ < x → x < x1 + δ → |D.a i x - D.b i x0| ≤ r0 := by
      intro x a b
      have := abs_sub_le (D.a i x) (D.b i x) (D.b i x0)
      linarith [D.ab i x, nb x (by linarith) (by linarith)]
    have M0 := D.M0
    set N := M / κ with hN
    have N0 : 0 ≤ N := div_nonneg M0 κ0.le
    refine ⟨pt e1 e2 v ((2 * N + κ⁻¹ : ℝ) * dir (D.b i x0)) σ, 1/2, by norm_num, δ, by positivity, fun t ht td tt x y a b c => ?_⟩
    have I1 := D.shadow_inc i (D.b i x0) r0 x y r1.le κ0.le (fun w hw _ => near w (a.trans_le hw.1) (hw.2.trans_lt c)) le_rfl b le_rfl
    have I2 := D.height_inc i (D.b i x0) r0 σ x y r1.le κ0 (fun w hw _ => near w (a.trans_le hw.1) (hw.2.trans_lt c)) hσ ht
      (fun m hv l1 l2 => sg m hv (by linarith) (by linarith) t td (by linarith)) le_rfl b le_rfl
    unfold fam
    rw [pt_sub, F.inner_pt]
    set Δ := D.c i y - D.c i x
    set g := D.ht t i y - D.ht t i x
    set p := dot Δ (dir (D.b i x0)) with hp
    have nΔ : κ * ‖Δ‖ ≤ p := by
      by_cases z : Δ = 0
      · rw [hp, z]; simp [dot]
      have n0 := norm_pos_iff.2 z
      have := I1 ((‖Δ‖⁻¹ : ℝ) * Δ) (by rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
      refine le_trans (le_of_eq ?_) this
      unfold dot
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have e : Δ.re * Δ.re + Δ.im * Δ.im = ‖Δ‖^2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have : Δ.re * (‖Δ‖⁻¹ * Δ.re) + Δ.im * (‖Δ‖⁻¹ * Δ.im) = ‖Δ‖⁻¹ * ‖Δ‖^2 := by rw [← e]; ring
      rw [this, pow_two, inv_mul_cancel_left₀ n0.ne']
    have nΔ' : ‖Δ‖ ≤ κ⁻¹ * p := by rw [inv_mul_eq_div, le_div_iff₀ κ0]; linarith
    have p0 : 0 ≤ p := (mul_nonneg κ0.le (norm_nonneg Δ)).trans nΔ
    have Np : 0 ≤ N * p := mul_nonneg N0 p0
    have ng : |g| ≤ σ * g + 2 * (N * p) := by
      rcases hσ with e | e <;> rw [e] at I2 ⊢ <;> rw [abs_le] <;> constructor <;> linarith
    have tri : ‖pt e1 e2 v Δ g‖ ≤ ‖Δ‖ + |g| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [F.norm_pt]; nlinarith [norm_nonneg Δ, abs_nonneg g, sq_abs g, mul_nonneg (norm_nonneg Δ) (abs_nonneg g)]
    have inn : ((2 * N + κ⁻¹ : ℝ) * dir (D.b i x0) : ℂ).re * Δ.re + ((2 * N + κ⁻¹ : ℝ) * dir (D.b i x0) : ℂ).im * Δ.im = 2 * (N * p) + κ⁻¹ * p := by
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hp]; unfold dot; ring
    rw [inn]
    have := norm_nonneg Δ
    linarith
end Cells
end Ropelength
