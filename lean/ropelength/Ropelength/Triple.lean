import Ropelength.Generic
open MeasureTheory Set Filter Topology
namespace Ropelength

/-- determinant of three vectors of `E3` (as columns) -/
noncomputable def detE (a b c : E3) : ℝ :=
  Matrix.det !![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2]

lemma li_iff_det (a b c : E3) : LinearIndependent ℝ ![a, b, c] ↔ detE a b c ≠ 0 := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : e.det ![a, b, c] = detE a b c := by
    rw [Module.Basis.det_apply]
    unfold detE
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply, e]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  constructor
  · intro h
    have hb := (Module.Basis.is_basis_iff_det e).1 ⟨h, h.span_eq_top_of_card_eq_finrank hcard⟩
    rw [hdet] at hb
    exact isUnit_iff_ne_zero.1 hb
  · intro h
    have hu : IsUnit (e.det ![a, b, c]) := by rw [hdet]; exact isUnit_iff_ne_zero.2 h
    exact ((Module.Basis.is_basis_iff_det e).2 hu).1

lemma cyl_null (N : Set (ℝ × ℝ)) (hNm : MeasurableSet N) (hN : volume N = 0) :
    volume {q : E3 | (q 0, q 1) ∈ N} = 0 := by
  let F1 : E3 → (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hA : MeasurePreserving F1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hB := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 2
  have hC : MeasurePreserving (Prod.map id (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ))
      (volume.prod (volume : Measure (Fin 2 → ℝ))) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  let F : E3 → ℝ × (ℝ × ℝ) := fun q =>
    (F1 q 2, (F1 q 0, F1 q 1))
  have hF : MeasurePreserving F volume (volume.prod volume) := by
    have hBC := hC.comp hB
    have hABC := hBC.comp hA
    convert hABC using 1
  have hset : {q : E3 | (q 0, q 1) ∈ N} = F ⁻¹' ((univ : Set ℝ) ×ˢ N) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, F]
    rfl
  have h0 : (volume.prod (volume : Measure (ℝ × ℝ))) ((univ : Set ℝ) ×ˢ N) = 0 := by
    rw [Measure.prod_prod, hN, mul_zero]
  rw [hset, hF.measure_preimage (MeasurableSet.univ.prod hNm).nullMeasurableSet]
  exact h0

/-- parameters `(s,t,u,l)` of a configuration `k u - g s = l • (h t - g s)` with
independent `U t, V u, h t - g s` and `l ≠ 0` -/
def PS (g h k U V : ℝ → E3) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | k x.2.2.1 - g x.1 - x.2.2.2 • (h x.2.1 - g x.1) = 0 ∧ x.2.2.2 ≠ 0 ∧
      detE (U x.2.1) (V x.2.2.1) (h x.2.1 - g x.1) ≠ 0}

lemma iso_of_PS (g h k U V : ℝ → E3) (hk : ∀ u, HasDerivAt k (V u) u)
    (hh : ∀ t, HasDerivAt h (U t) t) (hU : Continuous U) (hV : Continuous V)
    (s : ℝ) (y0 : ℝ × ℝ × ℝ) (hy0 : (s, y0) ∈ PS g h k U V) :
    ∀ᶠ y in 𝓝 y0, (s, y) ∈ PS g h k U V → y = y0 := by
  obtain ⟨hF0, hl0, hdet0⟩ := hy0
  set t0 := y0.1 with ht0
  set u0 := y0.2.1 with hu0
  set l0 := y0.2.2 with hl0def
  set A := h t0 - g s with hA
  let Φ : ℝ × ℝ × ℝ → E3 := fun y => k y.2.1 - g s - y.2.2 • (h y.1 - g s)
  -- derivatives of the one–variable pieces
  have hk1 : ContDiff ℝ 1 k := by
    refine contDiff_one_iff_deriv.2 ⟨fun u => (hk u).differentiableAt, ?_⟩
    have : deriv k = V := funext fun u => (hk u).deriv
    rw [this]; exact hV
  have hh1 : ContDiff ℝ 1 h := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hh t).differentiableAt, ?_⟩
    have : deriv h = U := funext fun t => (hh t).deriv
    rw [this]; exact hU
  let ℓu : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let ℓt : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let ℓl : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Au : ℝ × ℝ × ℝ →L[ℝ] E3 := ((ContinuousLinearMap.id ℝ ℝ).smulRight (V u0)).comp ℓu
  let Bt : ℝ × ℝ × ℝ →L[ℝ] E3 := ((ContinuousLinearMap.id ℝ ℝ).smulRight (U t0)).comp ℓt
  let L : ℝ × ℝ × ℝ →L[ℝ] E3 := Au - (l0 • Bt + ℓl.smulRight A)
  have hLapp : ∀ y, L y = y.2.1 • V u0 - (l0 • (y.1 • U t0) + y.2.2 • A) := by
    intro y; simp [L, Au, Bt, ℓu, ℓt, ℓl]
  have hΦd : HasFDerivAt Φ L y0 := by
    have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => k y.2.1)
        Au y0 := by
      have := (hk u0).hasFDerivAt.comp y0 ℓu.hasFDerivAt
      exact this
    have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => h y.1 - g s)
        Bt y0 :=
      ((hh t0).hasFDerivAt.comp y0 ℓt.hasFDerivAt).sub_const _
    have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2) ℓl y0 := ℓl.hasFDerivAt
    have h4 := (h1.sub_const (g s)).sub (h3.smul h2)
    convert h4 using 1
  have hcont : ContDiff ℝ 1 Φ := by
    simp only [Φ]
    fun_prop
  have hΦa : HasStrictFDerivAt Φ L y0 := hcont.contDiffAt.hasStrictFDerivAt' hΦd le_rfl
  have hLinj : ∀ y, L y = 0 → y = 0 := by
    intro y hy
    rw [hLapp] at hy
    have hli : LinearIndependent ℝ ![U t0, V u0, A] := (li_iff_det _ _ _).2 hdet0
    have hc := (Fintype.linearIndependent_iff.1 hli) ![-(y.1 * l0), y.2.1, -y.2.2] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination (norm := module) hy)
    have h0 : -(y.1 * l0) = 0 := by simpa using hc 0
    have h1 : y.2.1 = 0 := by simpa using hc 1
    have h2 : -y.2.2 = 0 := by simpa using hc 2
    have h3 : y.1 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_right hl0
    have h4 : y.2.2 = 0 := neg_eq_zero.1 h2
    exact Prod.ext h3 (Prod.ext h1 h4)
  have hker : LinearMap.ker (L : ℝ × ℝ × ℝ →ₗ[ℝ] E3) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    exact hLinj y hy
  have hinj : Function.Injective (L : ℝ × ℝ × ℝ →ₗ[ℝ] E3) := LinearMap.ker_eq_bot.1 hker
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by simp
  have hsurj : LinearMap.range (L : ℝ × ℝ × ℝ →ₗ[ℝ] E3) = ⊤ :=
    LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj)
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective L hker hsurj
  have hΦe : HasStrictFDerivAt Φ (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) y0 := hΦa
  have hev := hΦe.eventually_left_inverse
  have hG0 := hΦe.localInverse_apply_image
  have hΦ0 : Φ y0 = 0 := hF0
  filter_upwards [hev] with y hy hmem
  have hΦy : Φ y = 0 := hmem.1
  calc y = hΦe.localInverse Φ e y0 (Φ y) := hy.symm
    _ = hΦe.localInverse Φ e y0 0 := by rw [hΦy]
    _ = hΦe.localInverse Φ e y0 (Φ y0) := by rw [hΦ0]
    _ = y0 := hG0

lemma countable_slice (g h k U V : ℝ → E3) (hk : ∀ u, HasDerivAt k (V u) u)
    (hh : ∀ t, HasDerivAt h (U t) t) (hU : Continuous U) (hV : Continuous V) (s : ℝ) :
    {y : ℝ × ℝ × ℝ | (s, y) ∈ PS g h k U V}.Countable := by
  have hdisc : DiscreteTopology {y : ℝ × ℝ × ℝ | (s, y) ∈ PS g h k U V} := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨y, hy⟩
    obtain ⟨O, hO, hOprop⟩ := eventually_iff_exists_mem.1
      (iso_of_PS g h k U V hk hh hU hV s y hy)
    rw [isOpen_induced_iff]
    refine ⟨interior O, isOpen_interior, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro hzO
      exact hOprop z (interior_subset hzO) hz
    · rintro rfl
      exact mem_interior_iff_mem_nhds.2 hO
  have : Countable {y : ℝ × ℝ × ℝ | (s, y) ∈ PS g h k U V} := by
    haveI := hdisc
    exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact Set.countable_coe_iff.1 this

lemma cont_coord (i : Fin 3) : Continuous (fun a : E3 => a i) :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous

lemma detE_eq (a b c : E3) : detE a b c = a 0 * (b 1 * c 2 - b 2 * c 1)
    - b 0 * (a 1 * c 2 - a 2 * c 1) + c 0 * (a 1 * b 2 - a 2 * b 1) := by
  unfold detE
  simp [Matrix.det_fin_three]
  ring

lemma cont_detE : Continuous (fun p : E3 × E3 × E3 => detE p.1 p.2.1 p.2.2) := by
  simp only [detE_eq]
  have h0 : ∀ i : Fin 3, Continuous (fun p : E3 × E3 × E3 => p.1 i) := fun i =>
    (cont_coord i).comp continuous_fst
  have h1 : ∀ i : Fin 3, Continuous (fun p : E3 × E3 × E3 => p.2.1 i) := fun i =>
    (cont_coord i).comp (continuous_fst.comp continuous_snd)
  have h2 : ∀ i : Fin 3, Continuous (fun p : E3 × E3 × E3 => p.2.2 i) := fun i =>
    (cont_coord i).comp (continuous_snd.comp continuous_snd)
  fun_prop

lemma cont_detE' {X : Type*} [TopologicalSpace X] (a b c : X → E3) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous (fun x => detE (a x) (b x) (c x)) :=
  by
    have := cont_detE.comp (ha.prodMk (hb.prodMk hc))
    simpa only [Function.comp_def] using this

/-- the compact pieces of the parameter set -/
def KS (g h k U V : ℝ → E3) (n m : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Metric.closedBall 0 (n : ℝ) ∩ ({x | 1 / ((m : ℝ) + 1) ≤ |x.2.2.2|} ∩
    ({x | 1 / ((m : ℝ) + 1) ≤ |detE (U x.2.1) (V x.2.2.1) (h x.2.1 - g x.1)|} ∩
      {x | k x.2.2.1 - g x.1 - x.2.2.2 • (h x.2.1 - g x.1) = 0}))

/-- the set of `(s,t)` admitting a configuration -/
def NS (g h k U V : ℝ → E3) : Set (ℝ × ℝ) :=
  {p | ∃ u l : ℝ, (p.1, p.2, u, l) ∈ PS g h k U V}

lemma KS_compact (g h k U V : ℝ → E3) (hgc : Continuous g) (hhc : Continuous h)
    (hkc : Continuous k) (hUc : Continuous U) (hVc : Continuous V) (n m : ℕ) :
    IsCompact (KS g h k U V n m) := by
  have hdetc : Continuous (fun x : ℝ × ℝ × ℝ × ℝ =>
      detE (U x.2.1) (V x.2.2.1) (h x.2.1 - g x.1)) :=
    cont_detE' (fun x : ℝ × ℝ × ℝ × ℝ => U x.2.1) (fun x : ℝ × ℝ × ℝ × ℝ => V x.2.2.1)
      (fun x : ℝ × ℝ × ℝ × ℝ => h x.2.1 - g x.1) (by fun_prop) (by fun_prop) (by fun_prop)
  have hclosed : IsClosed (KS g h k U V n m) := by
    unfold KS
    refine IsClosed.inter Metric.isClosed_closedBall ?_
    refine (isClosed_le continuous_const (by fun_prop)).inter ?_
    refine (isClosed_le continuous_const (by fun_prop)).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 (n : ℝ)) hclosed
    (fun x hx => hx.1)

lemma NS_measurable (g h k U V : ℝ → E3) (hgc : Continuous g) (hhc : Continuous h)
    (hkc : Continuous k) (hUc : Continuous U) (hVc : Continuous V) :
    MeasurableSet (NS g h k U V) := by
  have heq : NS g h k U V = ⋃ n : ℕ, ⋃ m : ℕ,
      (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1)) '' KS g h k U V n m := by
    ext p
    constructor
    · rintro ⟨u, l, hmem⟩
      obtain ⟨hF, hl, hd⟩ := hmem
      obtain ⟨n, hn⟩ := exists_nat_ge ‖((p.1, p.2, u, l) : ℝ × ℝ × ℝ × ℝ)‖
      have hε : 0 < min |l| |detE (U p.2) (V u) (h p.2 - g p.1)| :=
        lt_min (abs_pos.2 hl) (abs_pos.2 hd)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, ⟨(p.1, p.2, u, l), ?_, rfl⟩⟩⟩
      refine ⟨?_, ?_, ?_, hF⟩
      · exact mem_closedBall_zero_iff.2 hn
      · exact le_of_lt (lt_of_lt_of_le hm (min_le_left _ _))
      · exact le_of_lt (lt_of_lt_of_le hm (min_le_right _ _))
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hn
      obtain ⟨x, ⟨_, hl', hd', hF⟩, hxp⟩ := hm
      refine ⟨x.2.2.1, x.2.2.2, ?_⟩
      rw [← hxp]
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      refine ⟨hF, ?_, ?_⟩
      · exact (abs_pos.1 (lt_of_lt_of_le hpos hl'))
      · exact (abs_pos.1 (lt_of_lt_of_le hpos hd'))
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
    ((KS_compact g h k U V hgc hhc hkc hUc hVc n m).image (by fun_prop)).isClosed.measurableSet

lemma NS_null (g h k U V : ℝ → E3) (hgc : Continuous g) (hhc : Continuous h)
    (hkc : Continuous k) (hUc : Continuous U) (hVc : Continuous V)
    (hk : ∀ u, HasDerivAt k (V u) u) (hh : ∀ t, HasDerivAt h (U t) t) :
    volume (NS g h k U V) = 0 := by
  have hNm := NS_measurable g h k U V hgc hhc hkc hUc hVc
  have hslice : ∀ s : ℝ, volume (Prod.mk s ⁻¹' NS g h k U V) = 0 := by
    intro s
    have hc : ((fun y : ℝ × ℝ × ℝ => y.1) '' {y | (s, y) ∈ PS g h k U V}).Countable :=
      (countable_slice g h k U V hk hh hUc hVc s).image _
    refine measure_mono_null ?_ (hc.measure_zero volume)
    rintro t ⟨u, l, hmem⟩
    exact ⟨(t, u, l), hmem, rfl⟩
  rw [Measure.volume_eq_prod]
  exact (Measure.measure_prod_null hNm).2 (Filter.Eventually.of_forall hslice)

theorem ae_no_triple (g h k : ℝ → E3) (T U V : ℝ → E3)
    (hg : ∀ s, HasDerivAt g (T s) s) (hh : ∀ s, HasDerivAt h (U s) s) (hk : ∀ s, HasDerivAt k (V s) s)
    (hT : Continuous T) (hU : Continuous U) (hV : Continuous V) :
    ∀ᵐ w : E3, ∀ s t u a b : ℝ, a ≠ 0 → b ≠ 0 → h t - g s = a • w → k u - g s = b • w →
      ¬ LinearIndependent ℝ ![U t, V u, w] := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun s => (hh s).continuousAt
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun s => (hk s).continuousAt
  have hgd : Differentiable ℝ g := fun s => (hg s).differentiableAt
  have hhd : Differentiable ℝ h := fun s => (hh s).differentiableAt
  have hC : volume {q : E3 | (q 0, q 1) ∈ NS g h k U V} = 0 :=
    cyl_null _ (NS_measurable g h k U V hgc hhc hkc hU hV) (NS_null g h k U V hgc hhc hkc hU hV
      (fun u => hk u) (fun t => hh t))
  let G : E3 → E3 := fun p => p 2 • (h (p 1) - g (p 0))
  have hGd : Differentiable ℝ G := fun p =>
    (diff_coord 2 p).smul (((hhd (p 1)).comp p (diff_coord 1 p)).sub
      ((hgd (p 0)).comp p (diff_coord 0 p)))
  have hnull : volume (G '' {q : E3 | (q 0, q 1) ∈ NS g h k U V}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      (hGd.differentiableOn) hC
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with w hw
  intro s t u a b ha hb hA hB hli
  apply hw
  have hdw : detE (U t) (V u) w ≠ 0 := (li_iff_det _ _ _).1 hli
  have hdA : detE (U t) (V u) (h t - g s) ≠ 0 := by
    rw [hA]
    intro h0
    apply hdw
    have hsc : detE (U t) (V u) (a • w) = a * detE (U t) (V u) w := by
      simp only [detE_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsc] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha
  let p : E3 := EuclideanSpace.single (0 : Fin 3) s + EuclideanSpace.single (1 : Fin 3) t
    + EuclideanSpace.single (2 : Fin 3) a⁻¹
  have hp0 : p 0 = s := by simp [p]
  have hp1 : p 1 = t := by simp [p]
  have hp2 : p 2 = a⁻¹ := by simp [p]
  have hpmem : p ∈ {q : E3 | (q 0, q 1) ∈ NS g h k U V} := by
    show (p 0, p 1) ∈ NS g h k U V
    refine ⟨u, b * a⁻¹, ?_⟩
    rw [hp0, hp1]
    refine ⟨?_, mul_ne_zero hb (inv_ne_zero ha), hdA⟩
    dsimp only
    have e1 : b * a⁻¹ * a = b := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rw [hA, smul_smul, e1, ← hB, sub_self]
  refine ⟨p, hpmem, ?_⟩
  simp only [G]
  rw [hp1, hp0, hp2, hA, smul_smul, inv_mul_cancel₀ ha, one_smul]

end Ropelength

