/- The topological step: `TwistBound` at the arc index, from the four published theorems of Published.lean. -/
import Ropelength.Straighten
import Ropelength.ArcBound
import Ropelength.IsotopyDerive
import Ropelength.Triple
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
set_option linter.unusedSectionVars false

namespace Ropelength

theorem sum_double (f : ℕ → ℝ) (N : ℕ) : ∑ m ∈ Finset.range (2*N), f m = ∑ k ∈ Finset.range N, (f (2*k) + f (2*k+1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2*(N+1) = 2*N+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

namespace Track
variable {M q : ℝ} (T : Track M q)

/-- half-twists on the cell `m` -/
noncomputable def tw (s : ℝ) (W : ℤ → ℝ) (m : ℤ) : ℝ :=
  (T.hh s W ((m:ℝ)+1) - T.hh s W m) - s * (zig T.aE T.aO ((m:ℝ)+1) - zig T.aE T.aO m)

theorem tw_even (s W) (k : ℤ) : T.tw s W (2*k) = T.en s W k - T.st s W k - s * T.tt k := by
  have a : (2*k:ℝ) ∈ Icc (2*k:ℝ) (2*k+1) := ⟨le_rfl, by linarith⟩
  have b : (2*k:ℝ)+1 ∈ Icc (2*k:ℝ) (2*k+1) := ⟨by linarith, le_rfl⟩
  unfold tw hh; push_cast
  rw [zig_even (T.h1 s W) (T.h2 s W) k a, zig_even (T.h1 s W) (T.h2 s W) k b, zig_even T.a1 T.a2 k a, zig_even T.a1 T.a2 k b,
    sub_self, show (2*(k:ℝ)+1-2*k) = 1 by ring, T.h1, T.a1, ← sub_add_cancel k 1, ← T.h2, ← T.a2, sub_add_cancel]
  unfold hO aO; rw [sub_add_cancel, T.θ_succ]; ring

theorem tw_odd (s W) (k : ℤ) : T.tw s W (2*k+1) = T.st s W (k+1) - T.en s W k := by
  have a : (2*k+1:ℝ) ∈ Icc (2*k+1:ℝ) (2*k+2) := ⟨le_rfl, by linarith⟩
  have b : (2*k+1:ℝ)+1 ∈ Icc (2*k+1:ℝ) (2*k+2) := ⟨by linarith, by linarith⟩
  unfold tw hh; push_cast
  rw [zig_odd (T.h1 s W) (T.h2 s W) k a, zig_odd (T.h1 s W) (T.h2 s W) k b, zig_odd T.a1 T.a2 k a, zig_odd T.a1 T.a2 k b]
  unfold hO aO; ring

/-- the lift has at most the half-twists of the windows -/
theorem sum_tw (s : ℝ) (W : ℤ → ℝ) (hW : ∀ k, W (k+T.N) = W k) :
    ∑ m ∈ Finset.range (2*T.N), |T.tw s W m| ≤ ∑ k ∈ Finset.range T.N, |W ((k:ℤ)+1) - W k - s * T.tt k| := by
  set τ : ℤ → ℝ := fun k => |W (k+1) - W k - s * T.tt k| with hτ
  set φ : ℤ → ℝ := fun k => if T.A (k+1) then τ k else 0 with hφ
  have τ0 : ∀ k, 0 ≤ τ k := fun k => abs_nonneg _
  have step : ∀ k : ℤ, |T.tw s W (2*k)| + |T.tw s W (2*k+1)| ≤ τ k - φ k + φ (k-1) := by
    intro k
    rw [T.tw_even, T.tw_odd]
    simp only [hφ, sub_add_cancel]
    by_cases a : T.A k = true
    · have n := T.next_free a
      rw [T.no_jump s W (Or.inl a), sub_self, abs_zero, add_zero]
      simp only [a, n, if_true, Bool.false_eq_true, if_false, sub_zero, st, en, hτ, sub_add_cancel]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    · have e : T.en s W k - T.st s W k - s * T.tt k = 0 := by simp [en, st, a]
      rw [e, abs_zero, zero_add]
      simp only [a, Bool.false_eq_true, if_false, add_zero]
      by_cases b : T.A (k+1) = true
      · rw [T.no_jump s W (Or.inr b)]; simp [b]
      · simp only [b, Bool.false_eq_true, if_false, sub_zero, st, en, a, hτ]
        refine le_of_eq ?_
        congr 1; ring
  rw [sum_double (fun m => |T.tw s W m|)]
  have shift : ∑ k ∈ Finset.range T.N, φ ((k:ℤ)-1) = ∑ k ∈ Finset.range T.N, φ k := by
    have a := Finset.sum_range_succ (fun k : ℕ => φ ((k:ℤ)-1)) T.N
    have b := Finset.sum_range_succ' (fun k : ℕ => φ ((k:ℤ)-1)) T.N
    have p : φ ((T.N:ℤ)-1) = φ (((0:ℕ):ℤ)-1) := by
      have := T.A_per 0
      have w := hW (-1)
      have w0 := hW 0
      have t := T.tt_per (-1)
      simp only [hφ, hτ, sub_add_cancel]
      rw [show ((T.N:ℤ)-1) = -1 + T.N by ring, w, t]
      rw [zero_add] at this w0
      rw [this, w0]; simp
    have c : ∀ k : ℕ, φ (((k+1:ℕ):ℤ)-1) = φ k := fun k => by congr 1; push_cast; ring
    simp only [c] at b
    linarith
  have := Finset.sum_le_sum fun (k:ℕ) (_ : k ∈ Finset.range T.N) => step k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, shift] at this
  simp only [Finset.sum_add_distrib]
  push_cast
  linarith
end Track

namespace ThickLink
variable {n : ℕ} {K : ThickLink E3 (Fin n)} {e1 e2 v : E3}

theorem View.exists_M (V : K.View e1 e2 v) : ∃ M, 0 ≤ M ∧ ∀ i x, 1 + |om K e1 e2 i x| ≤ M * ‖uu K e1 e2 i x‖ := by
  have one : ∀ i, ∃ M, 0 ≤ M ∧ ∀ x, 1 + |om K e1 e2 i x| ≤ M * ‖uu K e1 e2 i x‖ := by
    intro i
    have p : ∀ x, 0 < ‖uu K e1 e2 i x‖ := fun x => norm_pos_iff.2 (V.nt i x)
    have c : Continuous fun x => (1 + |om K e1 e2 i x|) / ‖uu K e1 e2 i x‖ :=
      (continuous_const.add (V.com i).abs).div (V.cu i).norm fun x => (p x).ne'
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := K.ℓ i)).exists_bound_of_continuousOn c.continuousOn
    have key : ∀ x, (1 + |om K e1 e2 i x|) / ‖uu K e1 e2 i x‖ ≤ M := fun x => by
      have per : Function.Periodic (fun x => (1 + |om K e1 e2 i x|) / ‖uu K e1 e2 i x‖) (K.ℓ i) := fun x => by
        have := K.T_periodic i x
        beta_reduce; rw [V.om_per i]; unfold uu; rw [this]
      obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ (K.ℓ_pos i) x
      rw [e]; exact (le_abs_self _).trans (hM y (Ico_subset_Icc_self hy))
    refine ⟨M, ?_, fun x => ?_⟩
    · exact (div_nonneg (by positivity) (p 0).le).trans (key 0)
    · have := key x; rwa [div_le_iff₀ (p x)] at this
  choose M M0 hM using one
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ => M0 i, fun i x => (hM i x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M) (fun i _ => M0 i) (Finset.mem_univ i)) (norm_nonneg _)

theorem View.arc_turn (V : K.View e1 e2 v) {i : Fin n} {a b : ℝ} (S : K.IsShort v i a b) :
    |(uu K e1 e2 i b / uu K e1 e2 i a).arg / π| < 1 := by
  have pp := pi_pos
  rw [abs_div, abs_of_pos pp, div_lt_one pp, abs_lt]
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun e => ?_⟩
  obtain ⟨-, im⟩ := Complex.arg_eq_pi_iff.1 e
  set z := uu K e1 e2 i b / uu K e1 e2 i a with hz
  have na : uu K e1 e2 i a ≠ 0 := V.nt i a
  have r : proj e1 e2 (K.T i b) = z.re * proj e1 e2 (K.T i a) := by
    have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [im])
    rw [← this]; exact (div_mul_cancel₀ _ na).symm
  obtain ⟨g, hg⟩ := S.vert
  have g0 : g ≠ 0 := fun h => by
    rw [h, zero_smul] at hg
    exact two_dist (K := K) S.lt (by linarith [S.len]) (sub_eq_zero.1 hg).symm
  have LI := V.gen.transverse i i a b g g0 hg
  have d := V.F.vertical (x := z.re • K.T i a) (y := K.T i b) (by rw [proj_smul, r])
  set l := ⟪K.T i b, v⟫ - ⟪z.re • K.T i a, v⟫
  have := Fintype.linearIndependent_iff.1 LI ![z.re, -1, l] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← d]; module) 1
  simp at this

theorem View.exists_q (V : K.View e1 e2 v) {C : Finset (Seg (Fin n))} (h : K.Choice v C) :
    ∃ q, 0 ≤ q ∧ q < 1/2 ∧ ∀ A ∈ C, |(uu K e1 e2 A.1 A.2.2 / uu K e1 e2 A.1 A.2.1).arg / π| ≤ 2 * q := by
  have lt : ∀ A ∈ C, |(uu K e1 e2 A.1 A.2.2 / uu K e1 e2 A.1 A.2.1).arg / π| < 1 := fun A hA => V.arc_turn (h.short A hA)
  rcases C.eq_empty_or_nonempty with e | e
  · exact ⟨0, le_rfl, by norm_num, by simp [e]⟩
  obtain ⟨B, hB, mx⟩ := C.exists_max_image (fun A => |(uu K e1 e2 A.1 A.2.2 / uu K e1 e2 A.1 A.2.1).arg / π|) e
  exact ⟨|(uu K e1 e2 B.1 B.2.2 / uu K e1 e2 B.1 B.2.1).arg / π| / 2, div_nonneg (abs_nonneg _) zero_le_two, by linarith [lt B hB], fun A hA => by linarith [mx A hA]⟩

section
variable (V : K.View e1 e2 v) {D : K.Division} {C : Finset (Seg (Fin n))} {ε : ℝ} (G : D.Good C ε) (hn : ∀ i, 0 < D.n i)
  (h : K.Choice v C) {M q : ℝ}
include V G hn h

theorem View.gap (T : Fin n → Track M q) (hN : ∀ i, (T i).N = D.n i) (hℓ : ∀ i, (T i).ℓ = K.ℓ i) (hS : ∀ i, (T i).S = sz D i)
    (hA : ∀ i, (T i).A = az D i) (hg : ∀ i, (T i).g = fun x => proj e1 e2 (K.γ i x)) (hf : ∀ i, (T i).f = fun x => ⟪K.γ i x, v⟫) :
    Track.Gap T := by
  have fr : ∀ i x, (T i).FreeAt x → K.Free C i x := by
    rintro i x ⟨k, a, m⟩
    rw [hA] at a; rw [hS] at m
    exact (az_free G (hn i) a).2 x m
  have arc : ∀ i j k y, az D i k = true → proj e1 e2 (K.γ i (sz D i k)) = proj e1 e2 (K.γ j y) →
      i = j ∧ ∃ m : ℤ, y + m * K.ℓ i = sz D i k ∨ y + m * K.ℓ i = sz D i (k+1) := by
    intro i j k y a e
    have S := az_short G (hn i) h a
    have ne := two_dist (K := K) (i := i) S.lt (by linarith [S.len, pi_pos])
    have back : ∀ x, K.γ i x = K.γ j y → i = j ∧ ∃ m : ℤ, y + m * K.ℓ i = x := fun x e => by
      obtain ⟨e, m, hm⟩ := K.simple _ _ _ _ e
      exact ⟨e, -m, by rw [hm]; push_cast; ring⟩
    by_cases c1 : K.γ i (sz D i k) = K.γ j y
    · obtain ⟨e, m, hm⟩ := back _ c1; exact ⟨e, m, Or.inl hm⟩
    by_cases c2 : K.γ i (sz D i (k+1)) = K.γ j y
    · obtain ⟨e, m, hm⟩ := back _ c2; exact ⟨e, m, Or.inr hm⟩
    exact (V.no3 (short_proj V.F S).symm e ne c1 c2).elim
  refine ⟨fun i j x y fx fy e => ?_, fun i j k y a _ e => ?_, fun i j k k' a a' e => ?_⟩
  · rw [hg, hg] at e
    rw [hf, hf, hℓ, hS, hA]
    beta_reduce at e ⊢
    by_cases c : K.γ i x = K.γ j y
    · obtain ⟨e, m, hm⟩ := K.simple _ _ _ _ c
      exact Or.inl ⟨e, -m, by rw [hm]; push_cast; ring⟩
    refine Or.inr ?_
    have vt := V.F.vertical e
    by_cases d : 2 ≤ |⟪K.γ i x, v⟫ - ⟪K.γ j y, v⟫|
    · exact Or.inr d
    push_neg at d
    left
    obtain ⟨A, hAC, e1, e2, m, hm⟩ := free_free V.F.nv h (fr i x fx) (fr j y fy) c vt (by
      rw [vt, norm_smul, V.F.nv, mul_one, Real.norm_eq_abs, abs_sub_comm]; exact d)
    subst e1
    obtain ⟨k, a, s1, s2⟩ := arc_appears G (hn i) h hAC e2 m
    rw [← s1, ← s2] at hm
    have back : ∀ x y, K.γ i x = K.γ i y → ∃ m : ℤ, x + m * K.ℓ i = y := fun x y e => by
      obtain ⟨-, m, hm⟩ := K.simple _ _ _ _ e
      exact ⟨m, hm.symm⟩
    have move : ∀ (m : ℤ), az D i (k + m * D.n i) = true := fun m => by rw [az_mul G (hn i)]; exact a
    refine ⟨rfl, ?_⟩
    rcases hm with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · obtain ⟨m1, h1⟩ := back _ _ p1.symm
      obtain ⟨m2, h2⟩ := back _ _ p2
      refine ⟨k + m1 * D.n i, move m1, m1 + m2, Or.inl ⟨by rw [sz_mul G (hn i)]; exact h1.symm, ?_⟩⟩
      rw [show k + m1 * D.n i + 1 = k + 1 + m1 * D.n i by ring, sz_mul G (hn i), ← h2]; push_cast; ring
    · obtain ⟨m1, h1⟩ := back _ _ p1.symm
      obtain ⟨m2, h2⟩ := back _ _ p2
      refine ⟨k + m1 * D.n i, move m1, m1 + m2, Or.inr ⟨?_, ?_⟩⟩
      · rw [show k + m1 * D.n i + 1 = k + 1 + m1 * D.n i by ring, sz_mul G (hn i)]; exact h1.symm
      · rw [sz_mul G (hn i), ← h2]; push_cast; ring
  · rw [hA] at a; rw [hg, hg, hS] at e; rw [hℓ, hS]
    exact arc i j k y a e
  · rw [hA] at a a'; rw [hg, hg, hS, hS] at e; rw [hN]
    have mo := sz_mono G (hn i)
    obtain ⟨rfl, m, hm⟩ := arc i j k _ a e
    refine ⟨rfl, m, ?_⟩
    rw [← sz_mul G (hn i)] at hm
    rcases hm with hm | hm
    · exact (mo.injective hm).symm
    · have := mo.injective hm
      exact (V.noadj G (hn i) h k a (by rw [← this, az_mul G (hn i)]; exact a')).elim
end

/-- a link and its parametrisation with rests -/
theorem hasType_self (L : Link) {P : Fin L.n → ℝ} (τ : Fin L.n → ℝ → ℝ) (c : ∀ i, Continuous (τ i)) (m : ∀ i, Monotone (τ i))
    (p : ∀ i x, τ i (x + P i) = τ i x + L.ℓ i) : HasType L P (fun i x => L.γ i (τ i x)) := by
  refine ⟨L, ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, Equiv.refl _, fun i => ⟨id, continuous_id, strictMono_id,
    fun _ => rfl, fun _ => rfl⟩⟩, Equiv.refl _, fun i => ⟨τ i, c i, m i, p i, fun _ => rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The topological step for one direction of view.** -/
theorem View.bound (IE : IsotopyExtension) (DP : DynnikovPrasolovThm)
    (V : K.View e1 e2 v) (hC : ∀ i, ContDiff ℝ ∞ (K.T i)) {μ : ℝ} (hμ : 1/2 < μ) : ∃ D : K.Division, ∀ c, (K.toLink.arcIndex : ℝ) ≤ (1/2) * twists D e1 e2 v μ c := by
  classical
  obtain ⟨S, hS⟩ := exists_listing V.gen
  obtain ⟨C, h⟩ := exists_choice hS
  obtain ⟨M, M0, hM⟩ := V.exists_M
  obtain ⟨q, q0, q1, hq⟩ := V.exists_q h
  set δ := (2*μ - 1)/8 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have μ0 : 0 ≤ μ := by linarith
  obtain ⟨D, G⟩ := exists_division h (δ / (μ + M + 1)) (by positivity)
  have hn : ∀ i, 0 < D.n i := fun i => Nat.pos_of_ne_zero fun e => by
    have := D.closed i; rw [e] at this; linarith [K.ℓ_pos i]
  refine ⟨D, fun c => ?_⟩
  choose T hN hℓ hS hA hg hf hϑ hω htt hθ using fun i => V.exists_track (M := M) (q := q) G (hn i) h (hM i) hq
  have gap := V.gap G hn h T hN hℓ hS hA hg hf
  have sg : ∀ i, ContDiff ℝ ∞ (T i).g := fun i => by rw [hg]; exact proj_smooth (γ_smooth hC i)
  have sf : ∀ i, ContDiff ℝ ∞ (T i).f := fun i => by rw [hf]; exact (γ_smooth hC i).inner ℝ contDiff_const
  have sϑ : ∀ i, ContDiff ℝ ∞ (T i).ϑ := fun i => by rw [hϑ]; exact V.th_smooth hC i
  -- the windows
  set W : ℝ → Fin n → ℤ → ℝ := fun s i k => H (s * dz' K e1 e2 D i k) (μ * ⟪K.γ i (sz D i k), v⟫) c with hW
  have win : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ i, (T i).Win s (W s i) μ δ c := by
    intro s hs i
    have small : ∀ k, az D i k = false → ∀ x ∈ Icc (sz D i k) (sz D i (k+1)), (μ + M + 1) * |x - sz D i k| ≤ δ := fun k a x hx => by
      have := (az_free G (hn i) a).1
      rw [le_div_iff₀ (by positivity)] at this
      rw [abs_of_nonneg (by linarith [hx.1])]
      have p : 0 < μ + M + 1 := by positivity
      nlinarith [hx.2]
    refine ⟨fun k => ?_, fun k => ?_, fun k a x hx => ?_, fun k a x hx => ?_, fun k => ?_, fun k => ?_⟩
    · rw [hf, hS]; exact (H_mem _ _ _).1
    · rw [hf, hS]; exact (H_mem _ _ _).2
    · rw [hA] at a; rw [hS] at hx ⊢; rw [hf]
      have s1 := small k a x hx
      have g1 := γ_lip (K := K) i (sz D i k) x
      have g2 := abs_real_inner_le_norm (K.γ i x - K.γ i (sz D i k)) v
      rw [V.F.nv, mul_one, inner_sub_left] at g2
      rw [← mul_sub, abs_mul, abs_of_nonneg μ0]
      nlinarith [abs_nonneg (x - sz D i k)]
    · rw [hA] at a; rw [hS] at hx ⊢; rw [hϑ]
      have s1 := small k a x hx
      have u1 : ∀ x, ‖uu K e1 e2 i x‖ ≤ 1 := fun x => by
        have := V.F.norm_proj (K.T i x) (K.unit i x)
        change ‖uu K e1 e2 i x‖^2 = _ at this
        nlinarith [norm_nonneg (uu K e1 e2 i x), sq_nonneg ⟪K.T i x, v⟫]
      have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := th K e1 e2 i) (f' := om K e1 e2 i) (C := M)
        (fun x _ => (V.dth i x).hasDerivWithinAt) (fun x _ => by
          rw [Real.norm_eq_abs]; nlinarith [hM i x, u1 x]) (mem_univ (sz D i k)) (mem_univ x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (x - sz D i k)]
    · rw [hN]; simp only [hW]; rw [V.dz_per G (hn i), sz_per (hn i), K.periodic i]
    · obtain ⟨m, hm⟩ := hθ i k
      rw [hm]; simp only [hW]
      have e := H_sub (s * dz' K e1 e2 D i k) (μ * ⟪K.γ i (sz D i k), v⟫) c
      set b := -⌊s * dz' K e1 e2 D i k - (c + μ * ⟪K.γ i (sz D i k), v⟫)⌋
      rcases hs with hs | hs <;> rw [hs] at e ⊢
      · exact ⟨b - 2*m, by push_cast at e ⊢; linarith⟩
      · exact ⟨-b - 2*m, by push_cast at e ⊢; linarith⟩
  have hδ' : 4*δ < 2*μ - 1 := by rw [hδ]; linarith
  set R := Track.cells gap q0 q1 M0 (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) μ0 hδ' (win 1 (Or.inl rfl)) with hR
  set L := Track.cells gap q0 q1 M0 (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1) μ0 hδ' (win (-1) (Or.inr rfl)) with hL
  -- the straightened link has the type of `K`
  have csig : ∀ i, Continuous (T i).sig := fun i => continuous_of_cells fun m => by
    have : ContinuousOn (zcell (T i).pos (fun k _ => (T i).S (k+1)) m) (Icc (m:ℝ) (m+1)) :=
      zcell_cont (fun k => ((T i).c_pos k).continuousOn) (fun _ => continuousOn_const) m
    exact this.congr fun x hx => zig_eq (T i).s1 (T i).s2 m hx
  have psig : ∀ i x (m : ℤ), (T i).sig (x + m * ((2*(T i).N : ℕ):ℝ)) = (T i).sig x + m * K.ℓ i := fun i x m => by
    rw [(T i).sig_shift, hℓ]
  have reg := V.str_regular G hn h (fun i => 2*(T i).N) (fun i => by have := (T i).N_pos; change 0 < 2*(T i).N; omega) (fun i => (T i).sig) csig
    (fun i => (T i).sig_mono) psig
  have end1 : (fun i x => str K D v 1 i ((T i).sig x)) = R.fam e1 e2 v 0 := by
    funext i x
    have e0 : R.fam e1 e2 v 0 i x = pt e1 e2 v ((T i).cc x) ((T i).zz x) := by
      unfold Cells.fam; rw [R.ht_zero]; rfl
    rw [e0, (T i).zz_eq, hf]
    rcases (T i).near_or x with ⟨k, nk⟩ | ⟨⟨j, aj, mj⟩, e⟩
    · -- near an arc
      have a := nk.1
      rw [hA] at a
      have mem : (T i).sig x ∈ Icc (sz D i k) (sz D i (k+1)) := by
        have m := nk.2
        have e1 : (T i).sig (2*k-1) = sz D i k := by
          have := (T i).sig_odd (k-1) (x := 2*k-1) ⟨by push_cast; linarith, by push_cast; linarith⟩
          rw [this, sub_add_cancel, hS]
        have e2 : (T i).sig (2*k+2) = sz D i (k+1) := by
          rw [(T i).sig_odd k ⟨by linarith, le_rfl⟩, hS]
        rw [← e1, ← e2]; exact ⟨(T i).sig_mono m.1, (T i).sig_mono m.2⟩
      rw [(T i).near_cc nk, hg, hS]
      unfold str; rw [V.wf_arc G hn h a mem, one_smul]
      set r := (T i).sig x
      unfold toLine
      have E := V.F.expand (K.γ i (sz D i k))
      have E' : pt e1 e2 v (proj e1 e2 (K.γ i (sz D i k))) ⟪K.γ i r, v⟫
          = K.γ i (sz D i k) + (⟪K.γ i r, v⟫ - ⟪K.γ i (sz D i k), v⟫) • v := by
        conv_rhs => rw [E]
        rw [V.F.height_pt]; unfold pt; module
      beta_reduce
      rw [E', inner_sub_left]; abel
    · -- outside the arcs the curve does not change
      by_cases ex : ∃ k, az D i k = true ∧ (T i).sig x ∈ Icc (sz D i k) (sz D i (k+1))
      · obtain ⟨k, a, m⟩ := ex
        have f : wf K D v i ((T i).sig x) = 0 := by
          rw [hA] at aj; rw [hS] at mj
          have mo := sz_mono G (hn i)
          have S := az_short G (hn i) h a
          rw [V.wf_arc G hn h a m]
          refine toLine_end V.F.nv S ?_
          by_contra c; push_neg at c
          have l1 := lt_of_le_of_ne m.1 (Ne.symm c.1)
          have l2 := lt_of_le_of_ne m.2 c.2
          have a1 := mo.lt_iff_lt.1 (l1.trans_le mj.2)
          have a2 := mo.lt_iff_lt.1 (mj.1.trans_lt l2)
          have : j = k := by omega
          rw [this, a] at aj; exact absurd aj (by simp)
        unfold str; rw [f, smul_zero, add_zero, e, hg]; exact V.F.expand _
      · unfold str; rw [wf_off ex, smul_zero, add_zero, e, hg]; exact V.F.expand _
  have start : (fun i x => str K D v 0 i ((T i).sig x)) = fun i x => K.toLink.γ i ((T i).sig x) := by
    funext i x; unfold str; rw [zero_smul, add_zero]; rfl
  have t0 : HasType K.toLink (fun i => ((2*(T i).N : ℕ):ℝ)) (fun i x => str K D v 0 i ((T i).sig x)) := by
    rw [start]
    exact hasType_self K.toLink (fun i => (T i).sig) csig (fun i => (T i).sig_mono) fun i x => by
      have := psig i x 1; simpa using this
  have t1 := IE n _ _ reg (fun i => by
    beta_reduce; rw [show (fun x => str K D v 1 i ((T i).sig x)) = R.fam e1 e2 v 0 i from congrFun end1 i]
    exact R.fam0_reg V.F i) K.toLink t0
  have t1' : HasType K.toLink (fun i => (R.P i : ℝ)) (R.fam e1 e2 v 0) := by rw [← end1]; exact t1
  refine (arcIndex_le IE DP R L rfl rfl rfl rfl (Track.cells_smooth _ _ _ _ _ _ _ _ sg sf sϑ) (Track.cells_smooth _ _ _ _ _ _ _ _ sg sf sϑ) V.F K.toLink t1').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold twists
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have sR := (T i).sum_tw 1 (W 1 i) (win 1 (Or.inl rfl) i).per
  have sL := (T i).sum_tw (-1) (W (-1) i) (win (-1) (Or.inr rfl) i).per
  have dA : ∀ k : ℕ, k ≤ D.n i → dirAt D e1 e2 i k = dz' K e1 e2 D i k := fun k hk => by unfold dirAt dz' uu; rw [sz_nat (hn i) hk]
  have lA : ∀ k : ℕ, k ≤ D.n i → lvl D v μ i k = μ * ⟪K.γ i (sz D i k), v⟫ := fun k hk => by unfold lvl; rw [sz_nat (hn i) hk]
  have tA : ∀ k : ℕ, k < D.n i → turnAt D e1 e2 i k = tz K e1 e2 D i k := fun k hk => by
    have s1 := sz_nat (D := D) (hn i) hk.le
    have s2 := sz_nat (D := D) (hn i) (show k+1 ≤ D.n i from hk)
    push_cast at s2
    unfold turnAt tz
    rw [az_nat (hn i) hk, s1, s2]
    split
    · rfl
    · unfold th
      rw [intervalIntegral.integral_interval_sub_left ((V.com i).intervalIntegrable _ _) ((V.com i).intervalIntegrable _ _)]
      exact (intervalIntegral.integral_div _ _).symm
  rw [hN] at sR sL
  refine add_le_add (le_trans (le_of_eq ?_) (sR.trans (le_of_eq ?_))) (le_trans (le_of_eq ?_) (sL.trans (le_of_eq ?_)))
  · change ∑ m ∈ Finset.range (2*(T i).N), _ = _
    rw [hN]; rfl
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [dA k hk'.le, dA (k+1) hk', lA k hk'.le, lA (k+1) hk', tA k hk', htt]
    simp only [hW]; push_cast; simp only [one_mul]
  · change ∑ m ∈ Finset.range (2*(T i).N), _ = _
    rw [hN]; rfl
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [dA k hk'.le, dA (k+1) hk', lA k hk'.le, lA (k+1) hk', tA k hk', htt]
    simp only [hW]; push_cast; simp only [neg_mul, one_mul, sub_neg_eq_add]

theorem ae_view (hC : ∀ i, ContDiff ℝ 1 (K.T i)) : ∀ᵐ w : E3, ∀ e1 e2, Frame e1 e2 (‖w‖⁻¹ • w) → K.View e1 e2 (‖w‖⁻¹ • w) := by
  have tr : ∀ᵐ w : E3, ∀ i j k : Fin n, ∀ s t u a b : ℝ, a ≠ 0 → b ≠ 0 → K.γ j t - K.γ i s = a • w → K.γ k u - K.γ i s = b • w →
      ¬LinearIndependent ℝ ![K.T j t, K.T k u, w] := by
    simp only [ae_all_iff (ι := Fin n)]
    exact fun i j k => ae_no_triple _ _ _ _ _ _ (K.hasDeriv i) (K.hasDeriv j) (K.hasDeriv k) (K.cont i) (K.cont j) (K.cont k)
  filter_upwards [K.ae_generic hC, tr] with w g tr e1 e2 F
  refine ⟨hC, F, g, fun i j k s t u a b a0 b0 h1 h2 LI => ?_⟩
  have w0 : ‖w‖ ≠ 0 := fun e => by
    have := F.nv; rw [e, inv_zero, zero_smul, norm_zero] at this; exact zero_ne_one this
  refine tr i j k s t u (a * ‖w‖⁻¹) (b * ‖w‖⁻¹) (mul_ne_zero a0 (inv_ne_zero w0)) (mul_ne_zero b0 (inv_ne_zero w0))
    (by rw [h1, smul_smul]) (by rw [h2, smul_smul]) ?_
  have := LI.units_smul ![1, 1, Units.mk0 ‖w‖ w0]
  convert this using 1
  funext x
  fin_cases x
  · simp
  · simp
  · simp [Units.smul_def, smul_smul, w0]

theorem topological_step (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm) : TopologicalStep := by
  intro n K hC
  unfold TwistBound
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_view fun i => (hC i).of_le (by exact_mod_cast le_top)] with w V μ hμ e1 e2 F
  exact (V e1 e2 F).bound (isotopyExtension_of_thm IE) DP hC hμ
end ThickLink

/-- **The ropelength of alternating links.** A non-split alternating link with smooth components and thickness at least 1 has length at least
`2.7 (Cr + 2)`. The hypotheses are the published theorems stated in Published.lean and Defs.lean. -/
theorem ropelength_alternating_link (IE : IsotopyExtensionThm) (DP : DynnikovPrasolovThm)
    (MB : MortonBeltrami) (n : ℕ) (K : ThickLink E3 (Fin n)) (hC : ∀ i, ContDiff ℝ ∞ (K.T i)) (hn : 0 < n)
    (alt : K.toLink.Alternating) (ns : ¬K.toLink.Split) : 2.7 * ((K.toLink.crossingNumber : ℝ) + 2) ≤ K.length :=
  link_lemma MB (ThickLink.topological_step IE DP) n K hC hn alt ns
end Ropelength
