/- The published theorems used by the topological step, as statements about general closed curves.
They enter the final theorem as hypotheses, never as `axiom`. References and remarks are in README.md.

A curve may *rest*: its parametrisation may be constant on some intervals. This is only a convention for the parameter. -/
import Ropelength.Defs
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

/-- the unit interval, for times -/
abbrev I01 : Set ℝ := Icc 0 1

/-- piecewise C¹ (one-sided derivatives at the finitely many break points), of period `P` -/
def PieceC1 (P : ℝ) (g : ℝ → E3) : Prop :=
  ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + P ∧
    ∀ j : Fin k, ContDiffOn ℝ 1 g (Icc (b j.castSucc) (b j.succ))

/-- piecewise C¹, and on each piece the curve either rests or has nonzero derivative -/
def PieceReg (P : ℝ) (g : ℝ → E3) : Prop :=
  ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + P ∧
    ∀ j : Fin k, (∀ x ∈ Icc (b j.castSucc) (b j.succ), g x = g (b j.castSucc)) ∨
      (ContDiffOn ℝ 1 g (Icc (b j.castSucc) (b j.succ)) ∧
        ∀ x ∈ Icc (b j.castSucc) (b j.succ), derivWithin g (Icc (b j.castSucc) (b j.succ)) x ≠ 0)

/-- the closed curves `g i` of period `P i`, which may rest, run once along the components of a link isotopic to `L` -/
def HasType (L : Link) {n : ℕ} (P : Fin n → ℝ) (g : Fin n → ℝ → E3) : Prop :=
  ∃ L' : Link, L.Equiv L' ∧ ∃ e : Fin n ≃ Fin L'.n, ∀ i, ∃ τ : ℝ → ℝ, Continuous τ ∧ Monotone τ ∧
    (∀ x, τ (x + P i) = τ x + L'.ℓ (e i)) ∧ ∀ x, g i x = L'.γ (e i) (τ x)

/-- A family of links, `t ∈ [0,1]`. `loc`: near every rest, for all times shortly after `t0` (`d = 1`) and for all times
shortly before `t0` (`d = -1`), the curve is a graph over one line, with a uniform Lipschitz constant.
By compactness `[0,1]` is a finite union of closed intervals on which the family is locally flat. -/
structure RegularFamily {n : ℕ} (P : Fin n → ℝ) (G : ℝ → Fin n → ℝ → E3) : Prop where
  pos : ∀ i, 0 < P i
  cont : ∀ i, Continuous fun q : ℝ × ℝ => G q.1 i q.2
  per : ∀ t i, Function.Periodic (G t i) (P i)
  simple : ∀ t ∈ I01, ∀ i j x y, G t i x = G t j y → i = j ∧ ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P i), G t i w = G t i x
  loc : ∀ t0 ∈ I01, ∀ d : ℝ, (d = 1 ∨ d = -1) → ∀ i x0 x1, x0 ≤ x1 → (∀ w ∈ Icc x0 x1, G t0 i w = G t0 i x0) →
    ∃ l : E3, ∃ c > 0, ∃ δ > 0, ∀ t ∈ I01, 0 ≤ d * (t - t0) → |t - t0| < δ → ∀ x y, x0 - δ < x → x ≤ y → y < x1 + δ →
      c * ‖G t i y - G t i x‖ ≤ ⟪l, G t i y - G t i x⟫

/-- **Isotopy extension** (Edwards–Kirby): a locally flat isotopy of a compact submanifold is covered by an ambient isotopy.
So the link type does not change along a regular family. -/
def IsotopyExtension : Prop :=
  ∀ (n : ℕ) (P : Fin n → ℝ) (G : ℝ → Fin n → ℝ → E3), RegularFamily P G → (∀ i, PieceReg (P i) (G 1 i)) →
    ∀ L : Link, HasType L P (G 0) → HasType L P (G 1)

/-- the determinant of three vectors -/
noncomputable def det3 (a b c : E3) : ℝ := ⟪a, cross b c⟫

/-- the linking number of two disjoint closed curves, by the Gauss integral -/
noncomputable def gauss (P Q : ℝ) (a b : ℝ → E3) : ℝ :=
  (4 * π)⁻¹ * ∫ x in (0:ℝ)..P, ∫ y in (0:ℝ)..Q, det3 (deriv a x) (deriv b y) (a x - b y) / ‖a x - b y‖^3

/-- **Homotopy invariance of the linking number**: it does not change while the two curves stay disjoint. -/
def LinkingInvariance : Prop :=
  ∀ (P Q : ℝ) (A B : ℝ → ℝ → E3), 0 < P → 0 < Q → Continuous (fun q : ℝ × ℝ => A q.1 q.2) →
    Continuous (fun q : ℝ × ℝ => B q.1 q.2) → (∀ t, Function.Periodic (A t) P) → (∀ t, Function.Periodic (B t) Q) →
    (∀ t ∈ I01, ∀ x y, A t x ≠ B t y) → PieceC1 P (A 0) → PieceC1 P (A 1) → PieceC1 Q (B 0) → PieceC1 Q (B 1) →
    gauss P Q (A 0) (B 0) = gauss P Q (A 1) (B 1)

/-- Two transverse fields `ν`, `ν'` along the curve `g`, compared on the pieces between the break points `b 0 < b 1 < ...`.
On piece `j` the field `ν'` turns against `ν` by `N j` half-turns about the tangent of `g` (right-handed turns count positive).
At break points `ν' = ± ν`. -/
structure RelativeTurn (P : ℝ) (g ν ν' : ℝ → E3) (k : ℕ) (b : ℕ → ℝ) (N : ℕ → ℤ) : Prop where
  pos : 0 < P
  mono : ∀ j < k, b j < b (j+1)
  closed : b k = b 0 + P
  per : Function.Periodic g P
  perν : Function.Periodic ν P
  perν' : Function.Periodic ν' P
  contν : Continuous ν
  contν' : Continuous ν'
  smoothν : ∀ j < k, ContDiffOn ℝ 1 ν (Icc (b j) (b (j+1)))
  smoothν' : ∀ j < k, ContDiffOn ℝ 1 ν' (Icc (b j) (b (j+1)))
  simple : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x
  /-- at a corner (possibly with a rest) `ν` is transverse to the plane sector between the two tangents -/
  corner : ∀ x y, x ≤ y → (∀ w ∈ Icc x y, g w = g x) → ∀ T T' : E3, T ≠ 0 → T' ≠ 0 →
    HasDerivWithinAt g T (Iic x) x → HasDerivWithinAt g T' (Ici y) y → ∃ w, 0 < det3 T (ν x) w ∧ 0 < det3 T' (ν x) w
  piece : ∀ j < k,
    (N j = 0 ∧ ∀ x ∈ Icc (b j) (b (j+1)), g x = g (b j) ∧ ν x = ν (b j) ∧ ν' x = ν' (b j)) ∨
    ∃ T μ : ℝ → E3, ∃ φ : ℝ → ℝ, ContinuousOn T (Icc (b j) (b (j+1))) ∧ ContinuousOn μ (Icc (b j) (b (j+1))) ∧
      ContinuousOn φ (Icc (b j) (b (j+1))) ∧ φ (b (j+1)) - φ (b j) = π * N j ∧
      ν' (b j) = cos (φ (b j)) • ν (b j) ∧ ν' (b (j+1)) = cos (φ (b (j+1))) • ν (b (j+1)) ∧
      sin (φ (b j)) = 0 ∧
      ∀ x ∈ Icc (b j) (b (j+1)), HasDerivWithinAt g (T x) (Icc (b j) (b (j+1))) x ∧ 0 < det3 (T x) (ν x) (μ x) ∧
        ∃ r : ℝ, ν' x = cos (φ x) • ν x + sin (φ x) • μ x + r • T x

/-- **Change of framing**: the linking number of a curve with its push-off changes by the number of full turns of the framing. -/
def FramingChange : Prop :=
  ∀ (P : ℝ) (g ν ν' : ℝ → E3) (k : ℕ) (b : ℕ → ℝ) (N : ℕ → ℤ), RelativeTurn P g ν ν' k b N →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), gauss P P g (fun x => g x + ε • ν' x)
      = gauss P P g (fun x => g x + ε • ν x) + (1/2) * ∑ j ∈ Finset.range k, (N j : ℝ)

/-- The unit normal, at height `h`, of the contact structure whose planes contain `v` and the horizontal direction of `s h` half-turns.
`s = 1` gives the negative structure `ξ_R`, `s = -1` the positive structure `ξ_L`. -/
noncomputable def normalAt (e1 e2 : E3) (s h : ℝ) : E3 := (-sin (π * (s * h))) • e1 + cos (π * (s * h)) • e2

def IsLegendrian (e1 e2 v : E3) (s : ℝ) (g : ℝ → E3) : Prop :=
  ∀ x T, HasDerivAt g T x → ⟪T, normalAt e1 e2 s ⟪g x, v⟫⟫ = 0

/-- the contact framing number of a Legendrian link: total linking number with its push-off along the contact normal -/
noncomputable def contactFraming (e1 e2 v : E3) (s : ℝ) {n : ℕ} (P : Fin n → ℝ) (g : Fin n → ℝ → E3) (ε : ℝ) : ℝ :=
  ∑ i, ∑ j, gauss (P i) (P j) (g i) (fun x => g j x + ε • normalAt e1 e2 s ⟪g j x, v⟫)

/-- **Dynnikov–Prasolov**: `TB(K) + TB(mK) = -α(K)`. Here `TB(K)` is at least the contact framing of a Legendrian
representative in the positive structure, and `TB(mK)` at least minus that of one in the negative structure. -/
def DynnikovPrasolov : Prop :=
  ∀ (n : ℕ) (P : Fin n → ℝ) (gR gL : Fin n → ℝ → E3) (L : Link) (e1 e2 v : E3), Frame e1 e2 v → (∀ i, 0 < P i) →
    HasType L P gR → HasType L P gL → (∀ i, PieceReg (P i) (gR i)) → (∀ i, PieceReg (P i) (gL i)) →
    (∀ i, IsLegendrian e1 e2 v 1 (gR i)) → (∀ i, IsLegendrian e1 e2 v (-1) (gL i)) →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (L.arcIndex : ℝ) ≤ contactFraming e1 e2 v 1 P gR ε - contactFraming e1 e2 v (-1) P gL ε

/-! ### Coordinates in a frame -/

/-- the point with horizontal coordinates `u` and height `h` -/
noncomputable def pt (e1 e2 v : E3) (u : ℂ) (h : ℝ) : E3 := u.re • e1 + u.im • e2 + h • v

section
variable {e1 e2 v : E3}

theorem pt_sub (u u' : ℂ) (h h' : ℝ) : pt e1 e2 v u h - pt e1 e2 v u' h' = pt e1 e2 v (u - u') (h - h') := by
  unfold pt; rw [Complex.sub_re, Complex.sub_im]; module

theorem pt_add (u u' : ℂ) (h h' : ℝ) : pt e1 e2 v u h + pt e1 e2 v u' h' = pt e1 e2 v (u + u') (h + h') := by
  unfold pt; rw [Complex.add_re, Complex.add_im]; module

theorem pt_smul (r : ℝ) (u : ℂ) (h : ℝ) : r • pt e1 e2 v u h = pt e1 e2 v (r * u) (r * h) := by
  unfold pt; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; module

theorem Frame.inner_pt (F : Frame e1 e2 v) (u u' : ℂ) (h h' : ℝ) :
    ⟪pt e1 e2 v u h, pt e1 e2 v u' h'⟫ = u.re * u'.re + u.im * u'.im + h * h' := by
  have a : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n1]; norm_num
  have b : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n2]; norm_num
  have c : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.nv]; norm_num
  have d : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o12
  have f : ⟪v, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o1v
  have g : ⟪v, e2⟫ = 0 := by rw [real_inner_comm]; exact F.o2v
  unfold pt
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, a, b, c, d, f, g, F.o12, F.o1v, F.o2v]
  ring

theorem Frame.height_pt (F : Frame e1 e2 v) (u : ℂ) (h : ℝ) : ⟪pt e1 e2 v u h, v⟫ = h := by
  have : v = pt e1 e2 v 0 1 := by simp [pt]
  conv_lhs => rw [this]
  rw [show pt e1 e2 (pt e1 e2 v 0 1) u h = pt e1 e2 v u h by rw [← this], F.inner_pt]; simp

theorem Frame.norm_pt (F : Frame e1 e2 v) (u : ℂ) (h : ℝ) : ‖pt e1 e2 v u h‖^2 = ‖u‖^2 + h^2 := by
  rw [← real_inner_self_eq_norm_sq, F.inner_pt, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem Frame.pt_inj (F : Frame e1 e2 v) {u u' : ℂ} {h h' : ℝ} (e : pt e1 e2 v u h = pt e1 e2 v u' h') : u = u' ∧ h = h' := by
  have z : ‖pt e1 e2 v (u - u') (h - h')‖^2 = 0 := by rw [← pt_sub, e]; simp
  rw [F.norm_pt] at z
  have a : ‖u - u'‖ = 0 := by nlinarith [sq_nonneg ‖u - u'‖, sq_nonneg (h - h')]
  have b : h - h' = 0 := by nlinarith [sq_nonneg ‖u - u'‖, sq_nonneg (h - h')]
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 a), by linarith⟩

theorem cross_coord (a b : E3) : cross a b = !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  ext i; fin_cases i <;> simp [cross, crossProduct]

theorem det3_coord (a b c : E3) : det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2)
    + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  unfold det3
  rw [cross_coord]; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem Frame.det_one (F : Frame e1 e2 v) : det3 e1 e2 v = 1 := by
  have : det3 e1 e2 v = ⟪v, cross e1 e2⟫ := by
    change _ = det3 v e1 e2
    rw [det3_coord, det3_coord]; ring
  rw [this, F.orient, real_inner_self_eq_norm_sq, F.nv]; norm_num

theorem Frame.det_pt (F : Frame e1 e2 v) (a b c : ℂ) (x y z : ℝ) :
    det3 (pt e1 e2 v a x) (pt e1 e2 v b y) (pt e1 e2 v c z)
      = a.re * (b.im * z - y * c.im) + a.im * (y * c.re - b.re * z) + x * (b.re * c.im - b.im * c.re) := by
  have h := F.det_one
  have key : det3 (pt e1 e2 v a x) (pt e1 e2 v b y) (pt e1 e2 v c z)
      = (a.re * (b.im * z - y * c.im) + a.im * (y * c.re - b.re * z) + x * (b.re * c.im - b.im * c.re)) * det3 e1 e2 v := by
    simp only [det3_coord, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [key, h, mul_one]

theorem normalAt_eq (s h : ℝ) : normalAt e1 e2 s h = pt e1 e2 v (Complex.I * Complex.exp ((π * (s * h) : ℝ) * Complex.I)) 0 := by
  unfold normalAt pt
  have a := Complex.exp_ofReal_mul_I_re (π * (s * h))
  have b := Complex.exp_ofReal_mul_I_im (π * (s * h))
  rw [Complex.I_mul_re, Complex.I_mul_im, a, b]; simp

theorem hasDerivWithinAt_pt {u : ℝ → ℂ} {h : ℝ → ℝ} {u' : ℂ} {h' x : ℝ} {S : Set ℝ} (hu : HasDerivWithinAt u u' S x)
    (hh : HasDerivWithinAt h h' S x) : HasDerivWithinAt (fun x => pt e1 e2 v (u x) (h x)) (pt e1 e2 v u' h') S x := by
  unfold pt
  have r : HasDerivWithinAt (fun x => (u x).re) u'.re S x := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hu
  have i : HasDerivWithinAt (fun x => (u x).im) u'.im S x := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x hu
  exact ((r.smul_const e1).add (i.smul_const e2)).add (hh.smul_const v)

theorem continuous_pt : Continuous fun q : ℂ × ℝ => pt e1 e2 v q.1 q.2 := by
  unfold pt
  exact (((Complex.continuous_re.comp continuous_fst).smul continuous_const).add
    ((Complex.continuous_im.comp continuous_fst).smul continuous_const)).add (continuous_snd.smul continuous_const)
end
end Ropelength
