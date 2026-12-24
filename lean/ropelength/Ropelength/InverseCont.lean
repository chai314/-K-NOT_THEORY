import Ropelength.Published
open Set Filter
open scoped Topology unitInterval
namespace Ropelength
/-- the inverses of a continuous family of homeomorphisms are a continuous family -/
theorem inverse_continuous (H : I → E3 ≃ₜ E3) (c : Continuous fun p : E3 × I => H p.2 p.1) : Continuous fun p : E3 × I => (H p.2).symm p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y, t⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (H t).symm y := ⟨_, rfl⟩
  have hxy : H t x = y := by rw [hx]; exact (H t).apply_symm_apply y
  show Tendsto (fun p : E3 × I => (H p.2).symm p.1) (𝓝 (y, t)) (𝓝 ((H t).symm y))
  rw [← hx, Metric.tendsto_nhds]
  intro r hr
  have hcomp : Continuous (fun z : I × E3 => ‖H z.1 z.2 - y‖) :=
    ((c.comp continuous_swap).sub continuous_const).norm
  have hS : IsCompact (Metric.sphere x r) := isCompact_sphere x r
  have hne : (Metric.sphere x r).Nonempty := by
    haveI : Nontrivial E3 := inferInstance
    exact NormedSpace.sphere_nonempty.2 hr.le
  obtain ⟨s0, hs0, hmin⟩ := hS.exists_isMinOn hne
    (f := fun s => ‖H t s - y‖) ((H t).continuous.sub continuous_const).norm.continuousOn
  have hs0x : s0 ≠ x := by
    intro h
    rw [h, Metric.mem_sphere, dist_self] at hs0
    exact hr.ne hs0
  have hpos : 0 < ‖H t s0 - y‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    exact hs0x ((H t).injective (h.trans hxy.symm))
  set η := ‖H t s0 - y‖ / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hgap : ∀ s ∈ Metric.sphere x r, η < ‖H t s - y‖ := fun s hs => by
    have := hmin hs
    simp only [mem_setOf_eq] at this
    linarith
  have hT : ∀ᶠ t' in 𝓝 t, ∀ s ∈ Metric.sphere x r, η < ‖H t' s - y‖ := by
    apply hS.eventually_forall_of_forall_eventually
    intro s hs
    exact (hcomp.tendsto (t, s)).eventually (lt_mem_nhds (hgap s hs))
  have hx' : ∀ᶠ t' in 𝓝 t, ‖H t' x - y‖ < η := by
    have hc2 : Continuous (fun t' : I => ‖H t' x - y‖) :=
      ((c.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm
    have h0 : ‖H t x - y‖ < η := by rw [hxy, sub_self, norm_zero]; exact hη
    exact (hc2.tendsto t).eventually (gt_mem_nhds h0)
  have hN : ∀ᶠ t' in 𝓝 t, (∀ s ∈ Metric.sphere x r, η < ‖H t' s - y‖) ∧ ‖H t' x - y‖ < η :=
    hT.and hx'
  have hP : ∀ᶠ p : E3 × I in 𝓝 (y, t), p.1 ∈ Metric.ball y η ∧
      ((∀ s ∈ Metric.sphere x r, η < ‖H p.2 s - y‖) ∧ ‖H p.2 x - y‖ < η) :=
    Filter.Eventually.prodMk_nhds (Metric.ball_mem_nhds y hη) hN
  refine hP.mono ?_
  rintro ⟨y', t'⟩ ⟨hy'mem, hsph, hxnear⟩
  simp only at hy'mem hsph hxnear ⊢
  rw [Metric.mem_ball] at hy'mem
  have hconn : IsPreconnected ((fun z => (H t').symm z) '' Metric.ball y η) :=
    (convex_ball y η).isPreconnected.image _ ((H t').symm.continuous.continuousOn)
  have hsuv : (fun z => (H t').symm z) '' Metric.ball y η ⊆
      Metric.ball x r ∪ {z | r < dist z x} := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball] at hw
    by_cases h : dist ((H t').symm w) x < r
    · exact Or.inl (Metric.mem_ball.2 h)
    · right
      refine lt_of_le_of_ne (not_lt.1 h) fun heq => ?_
      have hmem : (H t').symm w ∈ Metric.sphere x r := Metric.mem_sphere.2 heq.symm
      have := hsph _ hmem
      rw [(H t').apply_symm_apply, ← dist_eq_norm] at this
      linarith [hw]
  have hsu : ((fun z => (H t').symm z) '' Metric.ball y η ∩ Metric.ball x r).Nonempty :=
    ⟨x, ⟨H t' x, Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hxnear), (H t').symm_apply_apply x⟩,
      Metric.mem_ball_self hr⟩
  have hsub := IsPreconnected.subset_left_of_subset_union (u := Metric.ball x r)
    (v := {z | r < dist z x}) Metric.isOpen_ball
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
    (Set.disjoint_left.2 fun z h1 h2 => by
      simp only [Metric.mem_ball, mem_setOf_eq] at h1 h2
      linarith) hsuv hsu hconn
  have hmem : (H t').symm y' ∈ (fun z => (H t').symm z) '' Metric.ball y η :=
    ⟨y', Metric.mem_ball.2 hy'mem, rfl⟩
  exact Metric.mem_ball.1 (hsub hmem)
end Ropelength
