/- The theorem of Dynnikov and Prasolov in their own terms, and the form in which the proof uses it.

I. Dynnikov, M. Prasolov, *Bypasses for rectangular diagrams. Proof of Jones' conjecture and related questions*, arXiv:1206.0898.
Section 2.1: the standard contact structure is the kernel of `ω = x dy + dz`; "piecewise smooth link[s] consisting of finitely many
arcs that are everywhere tangent to the standard contact structure [...] can be spoken of as Legendrian links".
Section 2.3: `tb(L)` is the linking number `lk(L, L⁺)`, where `L⁺` is a small shift of `L` along `e_z = (0,0,1)`.
Equation (2): `-c(R) = tb(L_R) + tb(L_{R^y})`, where `R^y` (a quarter-turn of `R`, all crossings flipped) represents the mirror image.
Corollary 3: "If R is the simplest rectangular diagram representing a given link type, then L_R has the largest Thurston–Bennequin
number among all Legendrian links of the same topological type."
Section 4.1: rectangular diagrams are the same thing as arc presentations, so the least complexity `c(R)` is the arc index.

If `R` is simplest for `L`, then `R^y` is simplest for the mirror image. So the largest numbers for `L` and for its mirror image
exist, and their sum is minus the arc index. This is `DynnikovPrasolovThm`. -/
import Ropelength.IsotopyDerive
import Ropelength.GaussMap
open Real Set Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace Ropelength

/-- the form `x dy + dz` at the point `p`, applied to the vector `T` -/
def stdForm (p T : E3) : ℝ := p 0 * T 1 + T 2
noncomputable def ez : E3 := !₂[0,0,1]

/-- each component consists of finitely many smooth regular arcs that are everywhere tangent to `ker (x dy + dz)` -/
def Link.Legendrian (L : Link) : Prop :=
  ∀ i, ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + L.ℓ i ∧
    ∀ j : Fin k, ContDiffOn ℝ ∞ (L.γ i) (Icc (b j.castSucc) (b j.succ)) ∧ ∀ t ∈ Icc (b j.castSucc) (b j.succ),
      derivWithin (L.γ i) (Icc (b j.castSucc) (b j.succ)) t ≠ 0 ∧ stdForm (L.γ i t) (derivWithin (L.γ i) (Icc (b j.castSucc) (b j.succ)) t) = 0

/-- `tb(L) = t`: the small shifts along `e_z` are disjoint from `L` and have linking number `t` with it -/
def Link.HasTb (L : Link) (t : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), (∀ i j x y, L.γ i x ≠ L.γ j y + ε • ez) ∧ ∑ i, ∑ j, gauss (L.ℓ i) (L.ℓ j) (L.γ i) (fun x => L.γ j x + ε • ez) = t

/-- the image of a link under a diffeomorphism of space -/
def Link.map (L : Link) (f g : E3 → E3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (gf : ∀ x, g (f x) = x) : Link where
  n := L.n
  γ i x := f (L.γ i x)
  ℓ := L.ℓ
  ℓ_pos := L.ℓ_pos
  cont i := hf.continuous.comp (L.cont i)
  periodic i x := by beta_reduce; rw [L.periodic]
  simple i j s s' e := L.simple i j s s' (by have := congrArg g e; rwa [gf, gf] at this)
  pieces i := by
    obtain ⟨k, b, m, l, h⟩ := L.pieces i
    refine ⟨k, b, m, l, fun j => ⟨(hf.of_le (by exact_mod_cast le_top)).comp_contDiffOn (h j).1, fun t ht e => (h j).2 t ht ?_⟩⟩
    have u : UniqueDiffWithinAt ℝ (Icc (b j.castSucc) (b j.succ)) t := uniqueDiffOn_Icc (m j.castSucc_lt_succ) t ht
    have d1 : HasDerivWithinAt (fun x => f (L.γ i x)) 0 (Icc (b j.castSucc) (b j.succ)) t := by
      have := ((hf.differentiable (by simp) _).comp_differentiableWithinAt t (((h j).1).differentiableOn le_rfl t ht)).hasDerivWithinAt
      have e' : derivWithin (f ∘ L.γ i) (Icc (b j.castSucc) (b j.succ)) t = 0 := e
      rw [e'] at this; exact this
    have d2 := (hg.differentiable (by simp) (f (L.γ i t))).hasFDerivAt.comp_hasDerivWithinAt t d1
    rw [map_zero] at d2
    exact (d2.congr_of_eventuallyEq (Eventually.of_forall fun x => (gf _).symm) (gf _).symm).derivWithin u

theorem contDiff_mz : ContDiff ℝ ∞ mz := mz.contDiff
noncomputable def Link.mirror (L : Link) : Link := L.map mz mz contDiff_mz contDiff_mz mz_mz

/-- **Dynnikov–Prasolov**, Corollary 3 with equation (2): the largest Thurston–Bennequin numbers of Legendrian links of the type of `L`
and of its mirror image exist, and their sum is minus the arc index. -/
def DynnikovPrasolovThm : Prop :=
  ∀ L : Link, ∃ a b : ℝ, IsGreatest {t | ∃ K : Link, L.Equiv K ∧ K.Legendrian ∧ K.HasTb t} a ∧
    IsGreatest {t | ∃ K : Link, L.mirror.Equiv K ∧ K.Legendrian ∧ K.HasTb t} b ∧ a + b = -(L.arcIndex : ℝ)

theorem Link.Equiv.mirror {L M : Link} (h : L.Equiv M) : L.mirror.Equiv M.mirror := by
  obtain ⟨Φ, c, c', h0, σ, h1⟩ := h
  refine ⟨fun t => (mz.toHomeomorph.trans (Φ t)).trans mz.toHomeomorph, ?_, ?_, ?_, σ, fun i => ?_⟩
  · exact mz.continuous.comp (c.comp (f := fun p : ℝ × E3 => (p.1, mz p.2)) (continuous_fst.prodMk (mz.continuous.comp continuous_snd)))
  · have e : (fun p : ℝ × E3 => ((mz.toHomeomorph.trans (Φ p.1)).trans mz.toHomeomorph).symm p.2) = fun p => mz ((Φ p.1).symm (mz p.2)) := by
      funext p
      refine (((mz.toHomeomorph.trans (Φ p.1)).trans mz.toHomeomorph).toEquiv.symm_apply_eq).2 ?_
      change p.2 = mz (Φ p.1 (mz (mz ((Φ p.1).symm (mz p.2)))))
      rw [mz_mz, Homeomorph.apply_symm_apply, mz_mz]
    rw [e]
    exact mz.continuous.comp (c'.comp (f := fun p : ℝ × E3 => (p.1, mz p.2)) (continuous_fst.prodMk (mz.continuous.comp continuous_snd)))
  · ext1 x; change mz (Φ 0 (mz x)) = x; rw [h0]; exact mz_mz x
  · obtain ⟨τ, a, b, p, e⟩ := h1 i
    refine ⟨τ, a, b, p, fun s => ?_⟩
    change mz (Φ 1 (mz (mz (L.γ i s)))) = mz (M.γ (σ i) (τ s))
    rw [mz_mz, e]

/-! ### The change of coordinates -/
section
variable {e1 e2 v : E3} {s : ℝ}

theorem smooth_inner (w : E3) : ContDiff ℝ ∞ fun x : E3 => ⟪x, w⟫ := contDiff_id.inner ℝ contDiff_const
theorem ang_smooth : ContDiff ℝ ∞ (ang v s) := contDiff_const.mul (contDiff_const.mul (smooth_inner v))

theorem ctc_smooth : ContDiff ℝ ∞ (ctc e1 e2 v s) := by
  have a := smooth_inner e1
  have b := smooth_inner e2
  have c := ang_smooth (v := v) (s := s)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (a.mul c.cos).add (b.mul c.sin)
  · exact c
  · exact (a.mul c.sin).neg.add (b.mul c.cos)

theorem push_smooth (ε : ℝ) : ContDiff ℝ ∞ fun p : E3 => p + ε • normalAt e1 e2 s ⟪p, v⟫ := by
  have c := ang_smooth (v := v) (s := s)
  exact contDiff_id.add (contDiff_const.smul ((c.sin.neg.smul contDiff_const).add (c.cos.smul contDiff_const)))

theorem ctx_eq (hs : s = 1 ∨ s = -1) (p : E3) : ctx e1 e2 v s p = if s = 1 then mz (ctc e1 e2 v s p) else ctc e1 e2 v s p := by
  rcases hs with h | h <;> subst h
  · rw [if_pos rfl]; ext i; fin_cases i
    · rfl
    · rfl
    · change -1 * ctc e1 e2 v 1 p 2 = -ctc e1 e2 v 1 p 2; ring
  · rw [if_neg (by norm_num)]; ext i; fin_cases i
    · rfl
    · rfl
    · change -(-1) * ctc e1 e2 v (-1) p 2 = ctc e1 e2 v (-1) p 2; ring

/-- the inverse of `ctc` -/
noncomputable def cti (e1 e2 v : E3) (s : ℝ) (q : E3) : E3 :=
  (q 0 * cos (q 1) - q 2 * sin (q 1)) • e1 + (q 0 * sin (q 1) + q 2 * cos (q 1)) • e2 + (s * (q 1 / π)) • v

theorem cti_smooth : ContDiff ℝ ∞ (cti e1 e2 v s) := by unfold cti; fun_prop

theorem Frame.expand' (F : Frame e1 e2 v) (p : E3) : p = pt e1 e2 v ⟨⟪p, e1⟫, ⟪p, e2⟫⟩ ⟪p, v⟫ := by
  have h := F.det_one
  have a := F.n1; have b := F.n2; have c := F.nv
  have M : ∀ q : E3, ⟪q, e1⟫ = 0 → ⟪q, e2⟫ = 0 → ⟪q, v⟫ = 0 → q = 0 := fun q h1 h2 h3 => by
    rw [inner_coord] at h1 h2 h3
    rw [det3_coord] at h
    ext i; fin_cases i
    · change q 0 = 0
      linear_combination (e2 1 * v 2 - e2 2 * v 1) * h1 + (v 1 * e1 2 - v 2 * e1 1) * h2 + (e1 1 * e2 2 - e1 2 * e2 1) * h3 - q 0 * h
    · change q 1 = 0
      linear_combination (e2 2 * v 0 - e2 0 * v 2) * h1 + (v 2 * e1 0 - v 0 * e1 2) * h2 + (e1 2 * e2 0 - e1 0 * e2 2) * h3 - q 1 * h
    · change q 2 = 0
      linear_combination (e2 0 * v 1 - e2 1 * v 0) * h1 + (v 0 * e1 1 - v 1 * e1 0) * h2 + (e1 0 * e2 1 - e1 1 * e2 0) * h3 - q 2 * h
  have E1 : ∀ (u : ℂ) (h : ℝ), ⟪pt e1 e2 v u h, e1⟫ = u.re := fun u h => by
    have := F.inner_pt u 1 h 0; rw [show pt e1 e2 v 1 0 = e1 by simp [pt]] at this; rw [this]; simp
  have E2 : ∀ (u : ℂ) (h : ℝ), ⟪pt e1 e2 v u h, e2⟫ = u.im := fun u h => by
    have := F.inner_pt u Complex.I h 0; rw [show pt e1 e2 v Complex.I 0 = e2 by simp [pt]] at this; rw [this]; simp
  rw [← sub_eq_zero]
  refine M _ ?_ ?_ ?_
  · rw [inner_sub_left, E1, sub_self]
  · rw [inner_sub_left, E2, sub_self]
  · rw [inner_sub_left, F.height_pt, sub_self]

theorem cti_ctc (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) (p : E3) : cti e1 e2 v s (ctc e1 e2 v s p) = p := by
  have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have t := sin_sq_add_cos_sq (ang v s p)
  conv_rhs => rw [F.expand' p]
  unfold cti pt
  change (((⟪p, e1⟫ * cos (ang v s p) + ⟪p, e2⟫ * sin (ang v s p)) * cos (ang v s p) - (-(⟪p, e1⟫ * sin (ang v s p)) + ⟪p, e2⟫ * cos (ang v s p)) * sin (ang v s p)) • e1
    + ((⟪p, e1⟫ * cos (ang v s p) + ⟪p, e2⟫ * sin (ang v s p)) * sin (ang v s p) + (-(⟪p, e1⟫ * sin (ang v s p)) + ⟪p, e2⟫ * cos (ang v s p)) * cos (ang v s p)) • e2
    + (s * (ang v s p / π)) • v) = _
  congr 1
  · congr 1
    · congr 1; linear_combination ⟪p, e1⟫ * t
    · congr 1; linear_combination ⟪p, e2⟫ * t
  · congr 1; unfold ang; have := pi_pos.ne'; field_simp; linear_combination ⟪p, v⟫ * ss

/-- the shift along the contact normal is the shift along `e_z` -/
theorem ctc_push (F : Frame e1 e2 v) (p : E3) (ε : ℝ) : ctc e1 e2 v s (p + ε • normalAt e1 e2 s ⟪p, v⟫) = ctc e1 e2 v s p + ε • ez := by
  have a : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n1]; norm_num
  have b : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.n2]; norm_num
  have d : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o12
  have t := sin_sq_add_cos_sq (ang v s p)
  have n1 : ⟪normalAt e1 e2 s ⟪p, v⟫, e1⟫ = -sin (ang v s p) := by
    unfold normalAt ang; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, a, d]; ring
  have n2 : ⟪normalAt e1 e2 s ⟪p, v⟫, e2⟫ = cos (ang v s p) := by
    unfold normalAt ang; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, b, F.o12]; ring
  have n3 : ⟪normalAt e1 e2 s ⟪p, v⟫, v⟫ = 0 := by
    unfold normalAt; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, F.o1v, F.o2v]; ring
  have h : ang v s (p + ε • normalAt e1 e2 s ⟪p, v⟫) = ang v s p := by
    unfold ang; rw [inner_add_left, real_inner_smul_left, n3, mul_zero, add_zero]
  unfold ctc
  rw [h, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, n1, n2]
  ext i; fin_cases i
  · simp [ez]; ring
  · simp [ez]
  · simp [ez]; linear_combination ε * t

/-- the coordinate change carries one contact structure to the other -/
theorem ctc_form (F : Frame e1 e2 v) {g : ℝ → E3} {g' : E3} {I : Set ℝ} {x : ℝ} (h : HasDerivWithinAt g g' I x) :
    ∃ T, HasDerivWithinAt (fun x => ctc e1 e2 v s (g x)) T I x ∧ stdForm (ctc e1 e2 v s (g x)) T = ⟪g', normalAt e1 e2 s ⟪g x, v⟫⟫ := by
  have i : ∀ w : E3, HasDerivWithinAt (fun x => ⟪g x, w⟫) ⟪g', w⟫ I x := fun w => by simpa using h.inner ℝ (hasDerivWithinAt_const x I w)
  have dθ : HasDerivWithinAt (fun x => ang v s (g x)) (π * (s * ⟪g', v⟫)) I x := ((i v).const_mul s).const_mul π
  have dp := ((i e1).mul dθ.cos).add ((i e2).mul dθ.sin)
  have dq := ((i e1).mul dθ.sin).neg.add ((i e2).mul dθ.cos)
  let E : ℝ → ℝ → ℝ → E3 := fun a b c => a • !₂[1,0,0] + b • !₂[0,1,0] + c • !₂[0,0,1]
  have hE : ∀ a b c, E a b c = !₂[a,b,c] := fun a b c => by ext i; fin_cases i <;> simp [E]
  refine ⟨E (⟪g', e1⟫ * cos (ang v s (g x)) + ⟪g x, e1⟫ * (-sin (ang v s (g x)) * (π * (s * ⟪g', v⟫))) +
      (⟪g', e2⟫ * sin (ang v s (g x)) + ⟪g x, e2⟫ * (cos (ang v s (g x)) * (π * (s * ⟪g', v⟫))))) (π * (s * ⟪g', v⟫))
      (-(⟪g', e1⟫ * sin (ang v s (g x)) + ⟪g x, e1⟫ * (cos (ang v s (g x)) * (π * (s * ⟪g', v⟫)))) +
      (⟪g', e2⟫ * cos (ang v s (g x)) + ⟪g x, e2⟫ * (-sin (ang v s (g x)) * (π * (s * ⟪g', v⟫))))), ?_, ?_⟩
  · have k := ((dp.smul_const (!₂[1,0,0] : E3)).add (dθ.smul_const (!₂[0,1,0] : E3))).add (dq.smul_const (!₂[0,0,1] : E3))
    exact k.congr (fun y _ => (hE _ _ _).symm) (hE _ _ _).symm
  rw [hE]
  unfold normalAt
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change (⟪g x, e1⟫ * cos (ang v s (g x)) + ⟪g x, e2⟫ * sin (ang v s (g x))) * (π * (s * ⟪g', v⟫)) + _ = _
  simp only [ang]
  change _ + (-(⟪g', e1⟫ * sin (π * (s * ⟪g x, v⟫)) + ⟪g x, e1⟫ * (cos (π * (s * ⟪g x, v⟫)) * (π * (s * ⟪g', v⟫)))) +
    (⟪g', e2⟫ * cos (π * (s * ⟪g x, v⟫)) + ⟪g x, e2⟫ * (-sin (π * (s * ⟪g x, v⟫)) * (π * (s * ⟪g', v⟫))))) = _
  ring
end
end Ropelength
