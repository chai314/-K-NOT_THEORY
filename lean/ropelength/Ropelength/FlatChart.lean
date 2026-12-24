/- A moving arc that goes forward in a fixed direction is locally flat, in the sense of the isotopy extension theorem. -/
import Ropelength.IsotopyThm
import Mathlib.Analysis.InnerProductSpace.PiL2
open Real Set Filter
open scoped RealInnerProductSpace Topology unitInterval

namespace Ropelength

/-- the conditions of `LocallyFlat` at one point -/
def FlatAt {X : Type} [TopologicalSpace X] (h : X × I → E3) (x : X) (t : I) : Prop :=
  ∃ t0 t1 : I, Icc t0 t1 ∈ 𝓝 t ∧
    ∃ (α : Disc 1 × Icc t0 t1 → X × I) (β : Disc 1 × Disc 2 × Icc t0 t1 → E3 × I),
      Topology.IsEmbedding α ∧ Topology.IsEmbedding β ∧ (∀ p, (α p).2 = p.2.1) ∧ (∀ p, (β p).2 = p.2.2.1) ∧
      range α ∈ 𝓝 (x, t) ∧ range β ∈ 𝓝 (h (x, t), t) ∧
      ∀ u τ, β (u, Disc.zero 2, τ) = (h (α (u, τ)), τ.1)

theorem compl_basis {l : E3} (l0 : l ≠ 0) : ∃ f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E3, (∀ b, ⟪l, f b⟫ = 0) ∧ ∀ w, ⟪l, w⟫ = 0 → ∃ b, f b = w := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have fr : Module.finrank ℝ (ℝ ∙ l)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton l0
  let e := ((stdOrthonormalBasis ℝ (ℝ ∙ l)ᗮ).reindex (finCongr fr)).repr
  refine ⟨(ℝ ∙ l)ᗮ.subtypeₗᵢ.comp e.symm.toLinearIsometry, fun b => ?_, fun w hw => ⟨e ⟨w, ?_⟩, ?_⟩⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e.symm b).2
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw
  · simp

theorem disc_one (a : Disc 1) : |a.1 0| ≤ 1 := by
  have := a.2
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq] at this
  simpa [Real.sqrt_sq_eq_abs] using this

theorem flat_of_graph {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {h : X × I → E3} (ch : Continuous h)
    (inj : ∀ t, Function.Injective fun x => h (x, t)) {Y : ℝ → I → X} (cY : Continuous fun q : ℝ × I => Y q.1 q.2) {p1 p2 ξ c : ℝ} {l : E3} (c0 : 0 < c)
    (h1 : p1 ≤ ξ) (h2 : ξ ≤ p2) (u0 : I)
    (H : ∀ u : I, ∀ y y', p1 ≤ y → y ≤ y' → y' ≤ p2 → c * ‖h (Y y' u, u) - h (Y y u, u)‖ ≤ ⟪l, h (Y y' u, u) - h (Y y u, u)⟫)
    (s1 : ⟪l, h (Y p1 u0, u0)⟫ < ⟪l, h (Y ξ u0, u0)⟫) (s2 : ⟪l, h (Y ξ u0, u0)⟫ < ⟪l, h (Y p2 u0, u0)⟫)
    (nb : ∀ᶠ q : X × I in 𝓝 (Y ξ u0, u0), ∃ y ∈ Icc p1 p2, Y y q.2 = q.1) : FlatAt h (Y ξ u0) u0 := by
  let G : ℝ → I → E3 := fun y u => h (Y y u, u)
  have cG : Continuous fun q : ℝ × I => G q.1 q.2 := ch.comp (cY.prodMk continuous_snd)
  have cGy : ∀ y, Continuous (G y) := fun y => cG.comp (Continuous.prodMk_right y)
  have cGu : ∀ u, Continuous fun y => G y u := fun u => cG.comp (Continuous.prodMk_left u)
  have l0 : l ≠ 0 := fun e => by rw [e] at s1; simp at s1
  have Hs : ∀ u : I, ∀ y ∈ Icc p1 p2, ∀ y' ∈ Icc p1 p2, c * ‖G y' u - G y u‖ ≤ |⟪l, G y' u⟫ - ⟪l, G y u⟫| := fun u y hy y' hy' => by
    rcases le_total y y' with q | q
    · have := H u y y' hy.1 q hy'.2
      rw [inner_sub_right] at this; exact this.trans (le_abs_self _)
    · have := H u y' y hy'.1 q hy.2
      rw [inner_sub_right] at this; rw [norm_sub_rev, abs_sub_comm]; exact this.trans (le_abs_self _)
  set q0 := ⟪l, G ξ u0⟫ with hq0
  obtain ⟨r, r0, r1, r2⟩ : ∃ r > 0, ⟪l, G p1 u0⟫ < q0 - r ∧ q0 + r < ⟪l, G p2 u0⟫ := by
    have a : 0 < q0 - ⟪l, G p1 u0⟫ := sub_pos.2 s1
    have b : 0 < ⟪l, G p2 u0⟫ - q0 := sub_pos.2 s2
    refine ⟨min (q0 - ⟪l, G p1 u0⟫) (⟪l, G p2 u0⟫ - q0) / 2, half_pos (lt_min a b), ?_, ?_⟩
    · linarith [min_le_left (q0 - ⟪l, G p1 u0⟫) (⟪l, G p2 u0⟫ - q0)]
    · linarith [min_le_right (q0 - ⟪l, G p1 u0⟫) (⟪l, G p2 u0⟫ - q0)]
  have ev : ∀ᶠ u in 𝓝 u0, ⟪l, G p1 u⟫ < q0 - r ∧ q0 + r < ⟪l, G p2 u⟫ :=
    ((continuous_const.inner (cGy p1)).continuousAt.eventually_lt continuousAt_const r1).and
      (continuousAt_const.eventually_lt (continuous_const.inner (cGy p2)).continuousAt r2)
  obtain ⟨t0, t1, -, tn, ts⟩ := exists_Icc_mem_subset_of_mem_nhds ev
  refine ⟨t0, t1, tn, ?_⟩
  have ex : ∀ p : Disc 1 × Icc t0 t1, ∃ y ∈ Icc p1 p2, ⟪l, G y p.2.1⟫ = q0 + r * p.1.1 0 := fun p => by
    have b := abs_le.1 (disc_one p.1)
    obtain ⟨a1, a2⟩ := ts p.2.2
    have := intermediate_value_Icc (h1.trans h2) (continuous_const.inner (cGu p.2.1) : Continuous fun y => ⟪l, G y p.2.1⟫).continuousOn
    exact this ⟨by nlinarith, by nlinarith⟩
  choose y hy ey using ex
  let z : Disc 1 × Icc t0 t1 → E3 := fun p => G (y p) p.2.1
  have cz : Continuous z := by
    refine continuous_iff_continuousAt.2 fun p0 => ?_
    have cd : Continuous fun p : Disc 1 × Icc t0 t1 => q0 + r * p.1.1 0 :=
      continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_subtype_val.comp continuous_fst)))
    have ck : Continuous fun p : Disc 1 × Icc t0 t1 => G (y p0) p.2.1 := (cGy (y p0)).comp (continuous_subtype_val.comp continuous_snd)
    have cb : Continuous fun p : Disc 1 × Icc t0 t1 => c⁻¹ * |q0 + r * p.1.1 0 - ⟪l, G (y p0) p.2.1⟫| + ‖G (y p0) p.2.1 - z p0‖ :=
      (continuous_const.mul (cd.sub (continuous_const.inner ck)).abs).add (ck.sub continuous_const).norm
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ((cb.tendsto p0).trans_eq ?_)
    · have := Hs p.2.1 (y p0) (hy p0) (y p) (hy p)
      rw [ey p] at this
      have a : ‖z p - G (y p0) p.2.1‖ ≤ c⁻¹ * |q0 + r * p.1.1 0 - ⟪l, G (y p0) p.2.1⟫| := by rw [inv_mul_eq_div, le_div_iff₀ c0]; linarith
      linarith [norm_sub_le_norm_sub_add_norm_sub (z p) (G (y p0) p.2.1) (z p0)]
    · beta_reduce; rw [ey p0, sub_self, abs_zero, mul_zero, zero_add, show G (y p0) p0.2.1 - z p0 = 0 from sub_self _, norm_zero]
  have zinj : ∀ p p', z p = z p' → p.2 = p'.2 → p = p' := fun p p' e e2 => by
    have : q0 + r * p.1.1 0 = q0 + r * p'.1.1 0 := by rw [← ey p, ← ey p']; exact congrArg (fun w => ⟪l, w⟫) e
    have : p.1.1 0 = p'.1.1 0 := mul_left_cancel₀ r0.ne' (add_left_cancel this)
    refine Prod.ext (Subtype.ext ?_) e2
    ext j; rw [Subsingleton.elim j 0]; exact this
  haveI : CompactSpace (Icc t0 t1) := isCompact_iff_compactSpace.1 isCompact_Icc
  haveI : CompactSpace (Disc 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  haveI : CompactSpace (Disc 2) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨f, f0, fs⟩ := compl_basis l0
  let α : Disc 1 × Icc t0 t1 → X × I := fun p => (Y (y p) p.2.1, p.2.1)
  let β : Disc 1 × Disc 2 × Icc t0 t1 → E3 × I := fun p => (z (p.1, p.2.2) + f p.2.1.1, p.2.2.1)
  have emb : Topology.IsEmbedding fun q : X × I => (h q, q.2) := by
    refine ((ch.prodMk continuous_snd).isClosedEmbedding fun q q' e => ?_).isEmbedding
    obtain ⟨x, t⟩ := q
    obtain ⟨x', t'⟩ := q'
    obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    simp only at a b
    subst b
    exact Prod.ext (inj t a) rfl
  have cα : Continuous α := by
    rw [emb.continuous_iff]
    exact cz.prodMk (continuous_subtype_val.comp continuous_snd)
  have iα : Function.Injective α := fun p p' e => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    have b' : p.2 = p'.2 := Subtype.ext b
    exact zinj p p' (congrArg h e) b'
  have cβ : Continuous β :=
    ((cz.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).add (f.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have iβ : Function.Injective β := fun p p' e => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    simp only [β] at a b
    have b' : p.2.2 = p'.2.2 := Subtype.ext b
    have k := congrArg (fun w => ⟪l, w⟫) a
    simp only [inner_add_right, f0, add_zero] at k
    have k' : q0 + r * p.1.1 0 = q0 + r * p'.1.1 0 := by rw [← ey (p.1, p.2.2), ← ey (p'.1, p'.2.2)]; exact k
    have k2 : p.1.1 0 = p'.1.1 0 := mul_left_cancel₀ r0.ne' (add_left_cancel k')
    have k3 : p.1 = p'.1 := Subtype.ext (by ext j; rw [Subsingleton.elim j 0]; exact k2)
    rw [k3, b'] at a
    exact Prod.ext k3 (Prod.ext (Subtype.ext (f.injective (add_left_cancel a))) b')
  have mkd : ∀ w : ℝ, |w - q0| < r → ∃ a : Disc 1, q0 + r * a.1 0 = w := fun w hw => by
    refine ⟨⟨EuclideanSpace.single 0 ((w - q0)/r), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos r0, div_le_one r0]; exact hw.le
    · simp only [EuclideanSpace.single_apply, if_true]; field_simp; ring
  refine ⟨α, β, (cα.isClosedEmbedding iα).isEmbedding, (cβ.isClosedEmbedding iβ).isEmbedding, fun _ => rfl, fun _ => rfl, ?_, ?_, fun u τ => ?_⟩
  · have e1 : ∀ᶠ q : X × I in 𝓝 (Y ξ u0, u0), |⟪l, h q⟫ - q0| < r :=
      (((continuous_const.inner ch).sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const (by
        change |⟪l, G ξ u0⟫ - q0| < r; rw [← hq0, sub_self, abs_zero]; exact r0)
    have e2 : ∀ᶠ q : X × I in 𝓝 (Y ξ u0, u0), q.2 ∈ Icc t0 t1 := continuous_snd.continuousAt.eventually tn
    filter_upwards [nb, e1, e2] with q ⟨w, hw, ew⟩ h1 h2
    obtain ⟨a, ha⟩ := mkd _ h1
    refine ⟨(a, ⟨q.2, h2⟩), Prod.ext (inj q.2 ?_) rfl⟩
    have k := Hs q.2 w hw (y (a, ⟨q.2, h2⟩)) (hy _)
    have hq : G w q.2 = h q := by change h (Y w q.2, q.2) = h q; rw [ew]
    rw [ey (a, ⟨q.2, h2⟩), hq, ha, sub_self, abs_zero] at k
    have : ‖G (y (a, ⟨q.2, h2⟩)) q.2 - h q‖ = 0 := le_antisymm (by by_contra c'; push_neg at c'; nlinarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · have cq : Continuous fun q : E3 × I => G ξ q.2 := (cGy ξ).comp continuous_snd
    have ci : Continuous fun q : E3 × I => ⟪l, q.1⟫ := continuous_const.inner continuous_fst
    have e1 : ∀ᶠ q : E3 × I in 𝓝 (G ξ u0, u0), |⟪l, q.1⟫ - q0| < r :=
      ((ci.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const (by change |⟪l, G ξ u0⟫ - q0| < r; rw [← hq0, sub_self, abs_zero]; exact r0)
    have e2 : ∀ᶠ q : E3 × I in 𝓝 (G ξ u0, u0), q.2 ∈ Icc t0 t1 := continuous_snd.continuousAt.eventually tn
    have e3 : ∀ᶠ q : E3 × I in 𝓝 (G ξ u0, u0), ‖q.1 - G ξ q.2‖ + c⁻¹ * |⟪l, q.1⟫ - ⟪l, G ξ q.2⟫| < 1 :=
      (((continuous_fst.sub cq).norm.add (continuous_const.mul (ci.sub (continuous_const.inner cq)).abs)).continuousAt).eventually_lt continuousAt_const (by simp)
    filter_upwards [e1, e2, e3] with q h1' h2' h3
    obtain ⟨a, ha⟩ := mkd _ h1'
    let τ : Icc t0 t1 := ⟨q.2, h2'⟩
    have k := Hs q.2 ξ ⟨h1, h2⟩ (y (a, τ)) (hy _)
    rw [ey (a, τ), ha] at k
    have k' : ‖z (a, τ) - G ξ q.2‖ ≤ c⁻¹ * |⟪l, q.1⟫ - ⟪l, G ξ q.2⟫| := by rw [inv_mul_eq_div, le_div_iff₀ c0]; linarith
    obtain ⟨b, hb⟩ := fs (q.1 - z (a, τ)) (by rw [inner_sub_right, show ⟪l, z (a, τ)⟫ = _ from ey (a, τ), ha, sub_self])
    have nb' : ‖b‖ ≤ 1 := by
      rw [← f.norm_map, hb]
      have := norm_sub_le_norm_sub_add_norm_sub q.1 (G ξ q.2) (z (a, τ))
      rw [norm_sub_rev (G ξ q.2)] at this; linarith
    refine ⟨(a, ⟨b, mem_closedBall_zero_iff.2 nb'⟩, τ), Prod.ext ?_ rfl⟩
    change z (a, τ) + f b = q.1; rw [hb]; abel
  · change (z (u, τ) + f 0, τ.1) = (h (α (u, τ)), τ.1)
    rw [map_zero, add_zero]
end Ropelength
