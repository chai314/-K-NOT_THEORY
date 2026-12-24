/- From Legendrian curves with rests in the two contact structures of a frame to Legendrian links in the standard contact structure,
and the bound of the arc index by contact framings, from the theorem of Dynnikov and Prasolov as quoted in Contact.lean. -/
import Ropelength.Contact
import Ropelength.Collapse
open Real Set Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace Ropelength
variable {e1 e2 v : E3} {s : ℝ}

/-- smooth, regular and tangent to the contact structure of the frame on `[a,b]` -/
def LegOn (e1 e2 v : E3) (s : ℝ) (g : ℝ → E3) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ ∞ g (Icc a b) ∧ ∀ x ∈ Icc a b, derivWithin g (Icc a b) x ≠ 0 ∧ ⟪derivWithin g (Icc a b) x, normalAt e1 e2 s ⟪g x, v⟫⟫ = 0

/-- finitely many pieces; on each the curve rests or is a smooth regular Legendrian arc -/
def LegReg (e1 e2 v : E3) (s P : ℝ) (g : ℝ → E3) : Prop :=
  ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + P ∧
    ∀ j : Fin k, (∀ x ∈ Icc (b j.castSucc) (b j.succ), g x = g (b j.castSucc)) ∨ LegOn e1 e2 v s g (b j.castSucc) (b j.succ)

theorem LegReg.pieceC1 {P : ℝ} {g : ℝ → E3} (h : LegReg e1 e2 v s P g) : PieceC1 P g := by
  obtain ⟨k, b, m, l, c⟩ := h
  refine ⟨k, b, m, l, fun j => ?_⟩
  rcases c j with r | r
  · exact contDiffOn_const.congr r
  · exact r.2.1.of_le (by exact_mod_cast le_top)

theorem Link.pieceC1 (L : Link) (i) : PieceC1 (L.ℓ i) (L.γ i) := by
  obtain ⟨k, b, m, l, c⟩ := L.pieces i
  exact ⟨k, b, m, l, fun j => (c j).1⟩

theorem Link.equiv_of_eq (L M : Link) (σ : Fin L.n ≃ Fin M.n) (hℓ : ∀ i, L.ℓ i = M.ℓ (σ i)) (hγ : ∀ i x, L.γ i x = M.γ (σ i) x) : L.Equiv M :=
  ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, σ, fun i => ⟨id, continuous_id, strictMono_id, fun x => by simp [hℓ], fun x => hγ i x⟩⟩

/-- **Removing the rests.** -/
theorem exists_leg_link {n : ℕ} {P : Fin n → ℝ} {g : Fin n → ℝ → E3} {L : Link} (P0 : ∀ i, 0 < P i) (ty : HasType L P g) (lg : ∀ i, LegReg e1 e2 v s (P i) (g i)) :
    ∃ (γ : Fin n → ℝ → E3) (ℓ : Fin n → ℝ) (τ : Fin n → ℝ → ℝ) (G : Link) (hn : n = G.n), L.Equiv G ∧ (∀ i, G.γ (Fin.cast hn i) = γ i) ∧ (∀ i, G.ℓ (Fin.cast hn i) = ℓ i) ∧
      (∀ i, Continuous (τ i)) ∧ (∀ i x, τ i (x + P i) = τ i x + ℓ i) ∧ (∀ i x, g i x = γ i (τ i x)) ∧
      ∀ i, ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + ℓ i ∧ ∀ j : Fin k, LegOn e1 e2 v s (γ i) (b j.castSucc) (b j.succ) := by
  obtain ⟨L', eq, e, he⟩ := ty
  choose φ cφ mφ pφ gφ using he
  have sφ := fun i => shift_surjective (P0 i) (L'.ℓ_pos (e i)) (cφ i) (pφ i)
  have nc : ∀ i, ∃ x, g i x ≠ g i 0 := fun i => by
    by_contra c; push_neg at c
    obtain ⟨w, -, hw⟩ := L'.not_const (e i) (zero_lt_one)
    obtain ⟨x, rfl⟩ := sφ i w
    obtain ⟨y, hy⟩ := sφ i 0
    rw [← hy, ← gφ, ← gφ, c x, c y] at hw; exact hw rfl
  have cg : ∀ i, Continuous (g i) := fun i => ((L'.cont (e i)).comp (cφ i)).congr fun x => (gφ i x).symm
  have pg : ∀ i, Function.Periodic (g i) (P i) := fun i x => by rw [gφ, gφ, pφ, L'.periodic]
  have ex := fun i => exists_collapse_with (LegOn e1 e2 v s (g i)) (P0 i) (g i) (cg i) (pg i) (by
    obtain ⟨k, b, m, l, c⟩ := lg i
    exact ⟨k, b, m, l, fun j => (c j).imp id fun q => ⟨⟨q.2.1.of_le (by exact_mod_cast le_top), fun x hx => (q.2.2 x hx).1⟩, q⟩⟩) (nc i)
  choose γ ℓ τ l0 cγ pγ pc cτ mτ pτ gτ rest using ex
  have same : ∀ i x y, x ≤ y → (φ i x = φ i y ↔ τ i x = τ i y) := fun i x y xy => by
    constructor
    · intro h
      refine rest i x y xy fun w hw => ?_
      rw [gφ, gφ, le_antisymm (h ▸ mφ i hw.2) (mφ i hw.1)]
    · intro h
      by_contra c
      have lt := lt_of_le_of_ne (mφ i xy) c
      obtain ⟨w, hw, k⟩ := L'.not_const (e i) lt
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc xy (cφ i).continuousOn hw
      refine k ?_
      rw [← gφ, ← gφ, gτ, gτ, le_antisymm (h ▸ mτ i hu.2) (mτ i hu.1)]
  choose α hα pα using fun i => exists_change (P0 i) (l0 i) (L'.ℓ_pos (e i)) (cφ i) (mφ i) (pφ i) (cτ i) (mτ i) (pτ i) (same i)
  have gα : ∀ i z, γ i (α i z) = L'.γ (e i) z := fun i z => by
    obtain ⟨x, rfl⟩ := sφ i z
    rw [hα, ← gτ, gφ]
  let G : Link := ⟨n, γ, ℓ, l0, cγ, pγ, fun i j a b h => by
      obtain ⟨z, rfl⟩ := (α i).surjective a
      obtain ⟨w, rfl⟩ := (α j).surjective b
      rw [gα, gα] at h
      obtain ⟨a1, m, hm⟩ := L'.simple _ _ _ _ h
      have ij := e.injective a1
      subst ij
      exact ⟨rfl, m, by rw [hm, shift_int (pα i)]⟩, fun i => by
      obtain ⟨k, b, m, l, c⟩ := pc i
      exact ⟨k, b, m, l, fun j => (c j).1⟩⟩
  have GLe : G.Equiv L' := ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, e, fun i => ⟨(α i).symm, (α i).symm.continuous, (α i).symm.strictMono,
    fun x => by
      apply (α i).injective
      rw [(α i).apply_symm_apply, pα, (α i).apply_symm_apply],
    fun x => by
      change γ i x = _
      rw [← gα, (α i).apply_symm_apply]⟩⟩
  refine ⟨γ, ℓ, τ, G, rfl, eq.trans (Link.Equiv.symm GLe), fun i => rfl, fun i => rfl, cτ, pτ, gτ, fun i => ?_⟩
  obtain ⟨k, b, m, l, c⟩ := pc i
  refine ⟨k, b, m, l, fun j => ?_⟩
  obtain ⟨-, d, ⟨h0, h1, h2⟩, h3⟩ := c j
  have ab : b j.castSucc < b j.succ := m j.castSucc_lt_succ
  have mt : MapsTo (fun x => x + d) (Icc (b j.castSucc) (b j.succ)) (Icc (b j.castSucc + d) (b j.succ + d)) := fun x hx => ⟨by beta_reduce; linarith [hx.1], by beta_reduce; linarith [hx.2]⟩
  refine ⟨ab, (h1.comp (by fun_prop) mt).congr h3, fun x hx => ?_⟩
  have D : HasDerivWithinAt (γ i) (derivWithin (g i) (Icc (b j.castSucc + d) (b j.succ + d)) (x + d)) (Icc (b j.castSucc) (b j.succ)) x := by
    have a := (h1.differentiableOn (by simp) _ (mt hx)).hasDerivWithinAt
    have b := a.scomp x ((hasDerivWithinAt_id x (Icc (b j.castSucc) (b j.succ))).add_const d) mt
    rw [one_smul] at b
    exact b.congr h3 (h3 x hx)
  rw [D.derivWithin (uniqueDiffOn_Icc ab x hx), h3 x hx]
  exact h2 _ (mt hx)

/-- **From curves with rests in the contact structure `s` of a frame to a Legendrian link in the standard structure.** -/
theorem exists_legendrian (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) {n : ℕ} {P : Fin n → ℝ} {g : Fin n → ℝ → E3} {L : Link} (P0 : ∀ i, 0 < P i)
    (ty : HasType L P g) (lg : ∀ i, LegReg e1 e2 v s (P i) (g i))
    (dis : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j x y, g i x ≠ g j y + ε • normalAt e1 e2 s ⟪g j y, v⟫) :
    ∃ (K : Link) (t : ℝ), K.Legendrian ∧ K.HasTb t ∧ (s = -1 → L.Equiv K) ∧ (s = 1 → L.mirror.Equiv K) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), contactFraming e1 e2 v s P g ε = -s * t := by
  have ss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨γ, ℓ, τ, G, rfl, LG, eγ, eℓ, cτ, pτ, gτ, pc⟩ := exists_leg_link P0 ty lg
  have eγ : ∀ i, G.γ i = γ i := eγ
  have eℓ : ∀ i, G.ℓ i = ℓ i := eℓ
  obtain rfl : γ = G.γ := funext fun i => (eγ i).symm
  obtain rfl : ℓ = G.ℓ := funext fun i => (eℓ i).symm
  let N : ℝ → E3 → E3 := fun ε p => p + ε • normalAt e1 e2 s ⟪p, v⟫
  have sN : ∀ ε, ContDiff ℝ ∞ (N ε) := fun ε => push_smooth ε
  have one : ∀ {f : E3 → E3}, ContDiff ℝ ∞ f → ContDiff ℝ 1 f := fun h => h.of_le (by exact_mod_cast le_top)
  have cg : ∀ i, Continuous (g i) := fun i => ((G.cont i).comp (cτ i)).congr fun x => (gτ i x).symm
  have pg : ∀ i, Function.Periodic (g i) (P i) := fun i x => by rw [gτ, gτ, pτ, G.periodic]
  have sτ := fun i => shift_surjective (P0 i) (G.ℓ_pos i) (cτ i) (pτ i)
  -- closed curves
  have cuG : ∀ (f : E3 → E3) (_ : ContDiff ℝ ∞ f) (i), ∃ a', Curve (G.ℓ i) (fun x => f (G.γ i x)) a' := fun f hf i =>
    ((G.pieceC1 i).map (one hf)).curve (G.ℓ_pos i) (hf.continuous.comp (G.cont i)) fun x => by beta_reduce; rw [G.periodic]
  have cug : ∀ (f : E3 → E3) (_ : ContDiff ℝ ∞ f) (i), ∃ a', Curve (P i) (fun x => f (g i x)) a' := fun f hf i =>
    ((lg i).pieceC1.map (one hf)).curve (P0 i) (hf.continuous.comp (cg i)) fun x => by beta_reduce; rw [pg]
  have cxs : ContDiff ℝ ∞ (ctx e1 e2 v s) := by
    have e : ctx e1 e2 v s = fun p => if s = 1 then mz (ctc e1 e2 v s p) else ctc e1 e2 v s p := funext (ctx_eq hs)
    rw [e]; split
    · exact contDiff_mz.comp ctc_smooth
    · exact ctc_smooth
  let K : Link := G.map (ctc e1 e2 v s) (cti e1 e2 v s) ctc_smooth cti_smooth (cti_ctc F hs)
  obtain ⟨f, f', FF, f0, f1⟩ := ctx_isotopy e1 e2 v s F hs
  -- the framing number does not depend on the small shift
  obtain ⟨ε0, e0, D⟩ : ∃ ε0 > (0:ℝ), ∀ ε ∈ Ioo 0 ε0, ∀ i j x y, g i x ≠ N ε (g j y) := by
    obtain ⟨ε0, h, k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 dis
    exact ⟨ε0, h, fun ε hε => k hε⟩
  have const : ∀ ε ∈ Ioo 0 ε0, contactFraming e1 e2 v s P g ε = contactFraming e1 e2 v s P g (ε0/2) := fun ε hε => by
    have h2 : ε0/2 ∈ Ioo 0 ε0 := ⟨by linarith, by linarith⟩
    unfold contactFraming
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have cn : Continuous fun x => normalAt e1 e2 s ⟪g j x, v⟫ := by
      have := (cg j).inner (𝕜 := ℝ) (continuous_const (y := v)); unfold normalAt; fun_prop
    have key := linking_curves (P := P i) (Q := P j) (A := fun _ x => g i x) (B := fun t x => g j x + ((1-t) * ε + t * (ε0/2)) • normalAt e1 e2 s ⟪g j x, v⟫) (P0 i) (P0 j)
      ((cg i).comp continuous_snd) (((cg j).comp continuous_snd).add (Continuous.smul (by fun_prop) (cn.comp continuous_snd)))
      (fun _ => pg i) (fun t x => by beta_reduce; rw [pg]) (fun t ht x y => D _ ⟨?_, ?_⟩ i j x y)
      (cug _ contDiff_id i) (cug _ contDiff_id i) (cug _ (sN _) j) (cug _ (sN _) j)
    · simpa using key
    · nlinarith [ht.1, ht.2, hε.1, h2.1, mul_nonneg (sub_nonneg.2 ht.2) hε.1.le, mul_nonneg ht.1 h2.1.le]
    · nlinarith [ht.1, ht.2, hε.2, h2.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hε.2.le), mul_nonneg ht.1 (sub_nonneg.2 h2.2.le)]
  have Kpush : ∀ ε i x, K.γ i x + ε • ez = ctc e1 e2 v s (N ε (G.γ i x)) := fun ε i x => (ctc_push F _ ε).symm
  have DG : ∀ ε ∈ Ioo 0 ε0, ∀ i j x y, G.γ i x ≠ N ε (G.γ j y) := fun ε hε i j x y => by
    obtain ⟨x, rfl⟩ := sτ i x
    obtain ⟨y, rfl⟩ := sτ j y
    rw [← gτ, ← gτ]; exact D ε hε i j x y
  have cinj : Function.Injective (ctc e1 e2 v s) := Function.LeftInverse.injective (cti_ctc F hs)
  have term : ∀ ε ∈ Ioo 0 ε0, ∀ i j, gauss (G.ℓ i) (G.ℓ j) (K.γ i) (fun x => K.γ j x + ε • ez)
      = -s * gauss (P i) (P j) (g i) (fun x => g j x + ε • normalAt e1 e2 s ⟪g j x, v⟫) := fun ε hε i j => by
    have q1 : gauss (P i) (P j) (g i) (fun x => N ε (g j x)) = gauss (G.ℓ i) (G.ℓ j) (G.γ i) (fun x => N ε (G.γ j x)) := by
      have := gauss_param (P0 i) (P0 j) (G.ℓ_pos i) (G.ℓ_pos j) (a := G.γ i) (b := fun x => N ε (G.γ j x)) (cuG _ contDiff_id i) (cuG _ (sN ε) j) (DG ε hε i j)
        (cτ i) (cτ j) (pτ i) (pτ j) (by simp only [← gτ]; exact cug _ contDiff_id i) (by simp only [← gτ]; exact cug _ (sN ε) j)
      simp only [← gτ] at this; exact this
    have q2 := gauss_isotopy FF f0 (G.ℓ_pos i) (G.ℓ_pos j) (a := G.γ i) (b := fun x => N ε (G.γ j x)) (cuG _ contDiff_id i) (cuG _ (sN ε) j) (DG ε hε i j)
      (by simp only [f1]; exact cuG _ cxs i) (by simp only [f1]; exact cuG _ (cxs.comp (sN ε)) j)
    simp only [f1] at q2
    simp only [Kpush]
    change _ = -s * gauss (P i) (P j) (g i) (fun x => N ε (g j x))
    rw [q1, ← q2]
    change gauss _ _ (fun x => ctc e1 e2 v s (G.γ i x)) _ = _
    rcases hs with h | h
    · have m : ∀ p, ctx e1 e2 v s p = mz (ctc e1 e2 v s p) := fun p => by rw [ctx_eq (Or.inl h), if_pos h]
      simp only [m]
      rw [gauss_mz, h]; ring
    · have m : ∀ p, ctx e1 e2 v s p = ctc e1 e2 v s p := fun p => by rw [ctx_eq (Or.inr h), if_neg (by rw [h]; norm_num)]
      simp only [m]
      rw [h]; ring
  have near : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε0 := Ioo_mem_nhdsGT e0
  have GX : s = -1 → G.Equiv K := fun h => ⟨FF.homeo, FF.cf, FF.cg, Homeomorph.ext f0, Equiv.refl _, fun i => ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun x => by
    change f 1 (G.γ i x) = ctc e1 e2 v s (G.γ i x)
    rw [f1, ctx_eq hs, if_neg (by rw [h]; norm_num)]⟩⟩
  refine ⟨K, -s * contactFraming e1 e2 v s P g (ε0/2), fun i => ?_, ?_, fun h => LG.trans (GX h), fun h => LG.mirror.trans ?_, ?_⟩
  · obtain ⟨k, b, m, l, c⟩ := pc i
    refine ⟨k, b, m, l, fun j => ?_⟩
    obtain ⟨ab, h1, h2⟩ := c j
    refine ⟨ctc_smooth.comp_contDiffOn h1, fun x hx => ?_⟩
    have d := (h1.differentiableOn (by simp) x hx).hasDerivWithinAt
    obtain ⟨T, dT, fT⟩ := ctc_form (s := s) F d
    have U := uniqueDiffOn_Icc ab x hx
    have eT : derivWithin (K.γ i) (Icc (b j.castSucc) (b j.succ)) x = T := dT.derivWithin U
    rw [eT]
    refine ⟨fun T0 => (h2 x hx).1 ?_, fT.trans (h2 x hx).2⟩
    rw [T0] at dT
    have d2 := ((cti_smooth (e1 := e1) (e2 := e2) (v := v) (s := s)).differentiable (by simp) (ctc e1 e2 v s (G.γ i x))).hasFDerivAt.comp_hasDerivWithinAt x dT
    rw [map_zero] at d2
    exact (d2.congr (fun y _ => (cti_ctc F hs _).symm) (cti_ctc F hs _).symm).derivWithin U
  · filter_upwards [near] with ε hε
    refine ⟨fun i j x y h => ?_, ?_⟩
    · rw [Kpush] at h
      exact DG ε hε i j x y (cinj h)
    · rw [← const ε hε]
      unfold contactFraming
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => term ε hε i j
  · let X : Link := G.map (fun p => mz (ctc e1 e2 v s p)) (fun p => cti e1 e2 v s (mz p)) (contDiff_mz.comp ctc_smooth) (cti_smooth.comp contDiff_mz)
      (fun p => by beta_reduce; rw [mz_mz, cti_ctc F hs])
    have GY : G.Equiv X := ⟨FF.homeo, FF.cf, FF.cg, Homeomorph.ext f0, Equiv.refl _, fun i => ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun x => by
      change f 1 (G.γ i x) = mz (ctc e1 e2 v s (G.γ i x))
      rw [f1, ctx_eq hs, if_pos h]⟩⟩
    exact GY.mirror.trans (Link.equiv_of_eq _ _ (Equiv.refl _) (fun _ => rfl) fun i x => mz_mz _)
  · filter_upwards [near] with ε hε
    rw [const ε hε]; linear_combination (-contactFraming e1 e2 v s P g (ε0/2)) * ss

/-- **The arc index and the contact framings**, from the theorem of Dynnikov and Prasolov. -/
theorem arcIndex_le_framing (DP : DynnikovPrasolovThm) (F : Frame e1 e2 v) {n : ℕ} {P : Fin n → ℝ} {gR gL : Fin n → ℝ → E3} {L : Link} (P0 : ∀ i, 0 < P i)
    (tR : HasType L P gR) (tL : HasType L P gL) (lR : ∀ i, LegReg e1 e2 v 1 (P i) (gR i)) (lL : ∀ i, LegReg e1 e2 v (-1) (P i) (gL i))
    (dR : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j x y, gR i x ≠ gR j y + ε • normalAt e1 e2 1 ⟪gR j y, v⟫)
    (dL : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j x y, gL i x ≠ gL j y + ε • normalAt e1 e2 (-1) ⟪gL j y, v⟫) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (L.arcIndex : ℝ) ≤ contactFraming e1 e2 v 1 P gR ε - contactFraming e1 e2 v (-1) P gL ε := by
  obtain ⟨K, t, h1, h2, -, h3, h4⟩ := exists_legendrian F (Or.inl rfl) P0 tR lR dR
  obtain ⟨K', t', k1, k2, k3, -, k4⟩ := exists_legendrian F (Or.inr rfl) P0 tL lL dL
  obtain ⟨a, b, ha, hb, ab⟩ := DP L
  have i1 : t ≤ b := hb.2 ⟨K, h3 rfl, h1, h2⟩
  have i2 : t' ≤ a := ha.2 ⟨K', k3 rfl, k1, k2⟩
  filter_upwards [h4, k4] with ε e1 e2
  rw [e1, e2]; linarith
end Ropelength
