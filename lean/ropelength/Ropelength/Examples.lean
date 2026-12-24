/- A test of the definitions: the round circle of radius 1 is a thick link with arc index 2 and crossing number 0,
alternating and not split. So `ThickLink` is not empty and the definitions give the right values on it. -/
import Ropelength.Defs
open Real Set
open scoped RealInnerProductSpace

namespace Ropelength

/-- no arc presentation has fewer than two half-planes -/
theorem Link.two_le_of_isArcPresentation (L : Link) (h0 : 0 < L.n) (m : ℕ) (h : L.IsArcPresentation m) : 2 ≤ m := by
  match m, h with
  | 0, h =>
    obtain ⟨θ, -, fin, sub, -⟩ := h
    set i : Fin L.n := ⟨0, h0⟩
    have l0 := L.ℓ_pos i
    have s : range (L.γ i) ⊆ L.image ∩ axis := fun x hx => by
      have im : x ∈ L.image := mem_iUnion.2 ⟨i, hx⟩
      refine ⟨im, ?_⟩
      rcases sub im with h | h
      · exact h
      · obtain ⟨a, -⟩ := mem_iUnion.1 h; exact a.elim0
    have inj : InjOn (L.γ i) (Ioo 0 (L.ℓ i)) := by
      intro x hx y hy e
      obtain ⟨-, k, hk⟩ := L.simple _ _ _ _ e
      have u : (k:ℝ) < 1 := by by_contra c; push_neg at c; nlinarith [hx.1, hx.2, hy.1, hy.2]
      have w : (-1:ℝ) < k := by by_contra c; push_neg at c; nlinarith [hx.1, hx.2, hy.1, hy.2]
      have u' : k < 1 := by exact_mod_cast u
      have w' : -1 < k := by exact_mod_cast w
      have : k = 0 := by omega
      rw [this] at hk; simpa using hk.symm
    exact absurd ((fin.subset (s.trans' (image_subset_range _ _))).of_finite_image inj) (Ioo_infinite l0)
  | 1, h => exact absurd h (L.not_isArcPresentation_one h0)
  | (k+2), _ => omega

/-- a link with one component is not split -/
theorem Link.not_split_of_one (L : Link) (h1 : L.n = 1) : ¬L.Split := by
  rintro ⟨L', ⟨Φ, -, -, -, σ, -⟩, ⟨i, hi⟩, ⟨j, hj⟩, hne⟩
  have n1 : L'.n = 1 := by
    have := Fintype.card_congr σ
    simpa [h1] using this.symm
  have : Subsingleton (Fin L'.n) := by rw [n1]; infer_instance
  obtain rfl : i = j := Subsingleton.elim _ _
  exact lt_asymm (hi 0) (hj 0)

theorem Link.equiv_refl (L : Link) : L.Equiv L :=
  ⟨fun _ => Homeomorph.refl E3, continuous_snd, continuous_snd, rfl, Equiv.refl _, fun i =>
    ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun _ => rfl⟩⟩

/-! ### The round circle -/

noncomputable def circleH (s : ℝ) : E3 := !₂[cos s, sin s, 0]
noncomputable def circleT (s : ℝ) : E3 := !₂[-sin s, cos s, 0]

theorem inner3 (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem norm_sq3 (a : E3) : ‖a‖^2 = a 0^2 + a 1^2 + a 2^2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]; ring

theorem circle_eq {s s' : ℝ} (hc : cos s = cos s') (hs : sin s = sin s') : ∃ m : ℤ, s' = s + m * (2 * π) := by
  have : (s' : Real.Angle) = (s : Real.Angle) := Real.Angle.cos_sin_inj hc.symm hs.symm
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
  exact ⟨m, by linear_combination hm⟩

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' s : ℝ} (a : HasDerivAt f f' s) (b : HasDerivAt g g' s)
    (c : HasDerivAt h h' s) : HasDerivAt (fun x => (!₂[f x, g x, h x] : E3)) !₂[f', g', h'] s := by
  have : HasDerivAt (fun x => ![f x, g x, h x]) ![f', g', h'] s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact a
    · exact b
    · exact c
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s this

noncomputable def circle : ThickLink E3 (Fin 1) where
  γ _ := circleH
  T _ := circleT
  ℓ _ := 2 * π
  ℓ_pos _ := two_pi_pos
  hasDeriv _ s := hasDerivAt_vec (hasDerivAt_cos s) (hasDerivAt_sin s) (hasDerivAt_const s 0)
  cont _ := by
    unfold circleT
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  unit _ s := by
    have h : ‖circleT s‖^2 = 1 := by
      rw [norm_sq3]; simp [circleT]
    nlinarith [norm_nonneg (circleT s)]
  periodic _ s := by simp [circleH, cos_add_two_pi, sin_add_two_pi]
  simple i j s s' e := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have e0 := congrArg (fun p : E3 => p 0) e
    have e1 := congrArg (fun p : E3 => p 1) e
    simp [circleH] at e0 e1
    exact circle_eq e0 e1
  curv _ s s' _ := by
    rw [inner3]; simp [circleT]; rw [cos_sub]; linarith
  normal := normal_of_discs fun _ _ s s' p h1 n1 h2 n2 => by
    have key : ∀ t, ⟪p - circleH t, circleT t⟫ = 0 → ‖p - circleH t‖ < 1 →
        0 < p 0 * cos t + p 1 * sin t ∧ p 0 = (p 0 * cos t + p 1 * sin t) * cos t ∧
          p 1 = (p 0 * cos t + p 1 * sin t) * sin t := by
      intro t a b
      rw [inner3] at a
      simp [circleH, circleT] at a
      have pyth := sin_sq_add_cos_sq t
      have o : p 1 * cos t = p 0 * sin t := by linear_combination a
      have x : p 0 = (p 0 * cos t + p 1 * sin t) * cos t := by
        linear_combination (-(p 0)) * pyth - (sin t) * o
      have y : p 1 = (p 0 * cos t + p 1 * sin t) * sin t := by
        linear_combination (-(p 1)) * pyth + (cos t) * o
      refine ⟨?_, x, y⟩
      have b' : ‖p - circleH t‖^2 < 1 := by nlinarith [norm_nonneg (p - circleH t)]
      rw [norm_sq3] at b'
      simp [circleH] at b'
      set r := p 0 * cos t + p 1 * sin t with hr
      have e : (p 0 - cos t)^2 + (p 1 - sin t)^2 = (r - 1)^2 := by
        rw [x, y]; linear_combination (r - 1)^2 * pyth
      nlinarith [sq_nonneg (p 2)]
    obtain ⟨r0, x, y⟩ := key s h1 n1
    obtain ⟨r0', x', y'⟩ := key s' h2 n2
    set r := p 0 * cos s + p 1 * sin s
    set r' := p 0 * cos s' + p 1 * sin s'
    have q : r^2 = r'^2 := by
      have a : p 0^2 + p 1^2 = r^2 := by rw [x, y]; linear_combination r^2 * sin_sq_add_cos_sq s
      have b : p 0^2 + p 1^2 = r'^2 := by rw [x', y']; linear_combination r'^2 * sin_sq_add_cos_sq s'
      rw [← a, ← b]
    have rr : r = r' := (pow_left_inj₀ r0.le r0'.le two_ne_zero).1 q
    have c : cos s = cos s' := mul_left_cancel₀ r0.ne' (by rw [← x, rr, ← x'])
    have d : sin s = sin s' := mul_left_cancel₀ r0.ne' (by rw [← y, rr, ← y'])
    simp [circleH, c, d]

/-- rotation about the x-axis -/
noncomputable def rot (a : ℝ) (p : E3) : E3 := !₂[p 0, cos a * p 1 - sin a * p 2, sin a * p 1 + cos a * p 2]

theorem rot_rot (a : ℝ) (p : E3) : rot (-a) (rot a p) = p ∧ rot a (rot (-a) p) = p := by
  have h := sin_sq_add_cos_sq a
  constructor <;> ext i <;> fin_cases i <;> simp [rot, cos_neg, sin_neg] <;> first
    | linear_combination (p 1) * h
    | linear_combination (p 2) * h

theorem continuous_rot (f : ℝ → ℝ) (cf : Continuous f) : Continuous fun q : ℝ × E3 => rot (f q.1) q.2 := by
  unfold rot
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have c : ∀ j : Fin 3, Continuous fun q : ℝ × E3 => q.2 j := fun j => (PiLp.continuous_apply 2 _ j).comp continuous_snd
  have a : Continuous fun q : ℝ × E3 => f q.1 := cf.comp continuous_fst
  fin_cases i
  · exact c 0
  · exact ((continuous_cos.comp a).mul (c 1)).sub ((continuous_sin.comp a).mul (c 2))
  · exact ((continuous_sin.comp a).mul (c 1)).add ((continuous_cos.comp a).mul (c 2))

noncomputable def rotH (a : ℝ) : E3 ≃ₜ E3 where
  toFun := rot a
  invFun := rot (-a)
  left_inv p := (rot_rot a p).1
  right_inv p := (rot_rot a p).2
  continuous_toFun := (continuous_rot (fun _ => a) continuous_const).comp (Continuous.prodMk_right (0:ℝ))
  continuous_invFun := (continuous_rot (fun _ => -a) continuous_const).comp (Continuous.prodMk_right (0:ℝ))

/-- the circle stood upright, in the plane `y = 0` -/
noncomputable def upright : Link where
  n := 1
  γ _ s := !₂[cos s, 0, sin s]
  ℓ _ := 2 * π
  ℓ_pos _ := two_pi_pos
  cont _ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  periodic _ s := by simp [cos_add_two_pi, sin_add_two_pi]
  simple i j s s' e := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have e0 := congrArg (fun p : E3 => p 0) e
    have e2 := congrArg (fun p : E3 => p 2) e
    simp at e0 e2
    exact circle_eq e0 e2
  pieces _ := by
    have d : ∀ s, HasDerivAt (fun s => (!₂[cos s, 0, sin s] : E3)) !₂[-sin s, 0, cos s] s := fun s =>
      hasDerivAt_vec (hasDerivAt_cos s) (hasDerivAt_const s 0) (hasDerivAt_sin s)
    have c : ContDiff ℝ 1 (fun s => (!₂[cos s, 0, sin s] : E3)) := by
      have : ContDiff ℝ 1 (fun s => ![cos s, 0, sin s]) := by
        rw [contDiff_pi]; intro i; fin_cases i <;> simp
        · exact contDiff_cos
        · exact contDiff_const
        · exact contDiff_sin
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp this
    have l : (0:ℝ) < 2 * π := two_pi_pos
    refine ⟨1, ![0, 2 * π], ?_, by simp, fun j => ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
      exact pi_pos
    have j0 : j = 0 := Subsingleton.elim _ _
    subst j0
    have l' : (![0, 2 * π] : Fin 2 → ℝ) (Fin.castSucc 0) < (![0, 2 * π] : Fin 2 → ℝ) (Fin.succ 0) := by simpa using l
    refine ⟨c.contDiffOn, fun t ht => ?_⟩
    rw [(d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc l' t ht)]
    intro h
    have h0 := congrArg (fun p : E3 => p 0) h
    have h2 := congrArg (fun p : E3 => p 2) h
    simp at h0 h2
    have := sin_sq_add_cos_sq t
    rw [h0, h2] at this
    norm_num at this

theorem circle_equiv_upright : circle.toLink.Equiv upright := by
  refine ⟨fun t => rotH (t * (π/2)), ?_, ?_, ?_, Equiv.refl (Fin 1), fun i =>
    ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun s => ?_⟩⟩
  · exact continuous_rot (fun t => t * (π/2)) (by fun_prop)
  · exact continuous_rot (fun t => -(t * (π/2))) (by fun_prop)
  · ext p i; fin_cases i <;> simp [rotH, rot]
  · change rot (1 * (π/2)) (circleH s) = !₂[cos s, 0, sin s]
    ext i; fin_cases i <;> simp [rot, circleH]

theorem upright_presentation : upright.IsArcPresentation 2 := by
  have img : upright.image = range fun s => (!₂[cos s, 0, sin s] : E3) := by
    ext p
    constructor
    · intro h; obtain ⟨_, h⟩ := mem_iUnion.1 h; exact h
    · intro h; exact mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, h⟩
  have pt : ∀ s : ℝ, (!₂[cos s, 0, sin s] : E3) ∈ upright.image := fun s => by rw [img]; exact ⟨s, rfl⟩
  have ax : ∀ s : ℝ, (!₂[cos s, 0, sin s] : E3) ∈ axis ↔ cos s = 0 := fun s => by simp [axis]
  -- the two half-planes are `x > 0` and `x < 0` in the plane `y = 0`
  have H0 : ∀ p : E3, p ∈ halfPlane 0 ↔ 0 < p 0 ∧ p 1 = 0 := fun p => by
    simp only [halfPlane, cos_zero, sin_zero, mul_one, mul_zero, mem_setOf_eq]
    constructor
    · rintro ⟨r, r0, h, k⟩; exact ⟨h ▸ r0, k⟩
    · rintro ⟨h, k⟩; exact ⟨p 0, h, rfl, k⟩
  have H1 : ∀ p : E3, p ∈ halfPlane π ↔ p 0 < 0 ∧ p 1 = 0 := fun p => by
    simp only [halfPlane, cos_pi, sin_pi, mul_neg, mul_one, mul_zero, mem_setOf_eq]
    constructor
    · rintro ⟨r, r0, h, k⟩; exact ⟨by rw [h]; linarith, k⟩
    · rintro ⟨h, k⟩; exact ⟨-p 0, by linarith, by ring, k⟩
  -- each half of the circle is an arc
  have arc : ∀ (θ c : ℝ), (∀ p : E3, p ∈ halfPlane θ ↔ 0 < c * p 0 ∧ p 1 = 0) → c^2 = 1 →
      ∀ a : ℝ, (∀ s, 0 < c * cos s ↔ ∃ t ∈ Ioo (a - π/2) (a + π/2), cos t = cos s ∧ sin t = sin s) →
      upright.image ∩ halfPlane θ = (fun s => (!₂[cos s, 0, sin s] : E3)) '' Ioo (a - π/2) (a + π/2) := by
    intro θ c hH _ a char
    refine subset_antisymm ?_ ?_
    · rintro p ⟨hp, hq⟩
      rw [img] at hp
      obtain ⟨s, rfl⟩ := hp
      have := (hH _).1 hq
      simp at this
      obtain ⟨t, ht, h1, h2⟩ := (char s).1 this
      exact ⟨t, ht, by simp [h1, h2]⟩
    · rintro p ⟨t, ht, rfl⟩
      refine ⟨pt t, (hH _).2 ⟨?_, by simp⟩⟩
      simpa using (char t).2 ⟨t, ht, rfl, rfl⟩
  have pos : ∀ s, 0 < cos s ↔ ∃ t ∈ Ioo (0 - π/2) (0 + π/2), cos t = cos s ∧ sin t = sin s := by
    intro s
    constructor
    · intro h
      have hp := pi_pos
      set t := toIocMod two_pi_pos (-π) s with ht
      have m := toIocMod_mem_Ioc two_pi_pos (-π) s
      have e : t = s - (toIocDiv two_pi_pos (-π) s) • (2 * π) := by
        rw [ht, ← self_sub_toIocDiv_zsmul]
      have c : cos t = cos s := by rw [e, zsmul_eq_mul]; exact cos_sub_int_mul_two_pi _ _
      have sn : sin t = sin s := by rw [e, zsmul_eq_mul]; exact sin_sub_int_mul_two_pi _ _
      refine ⟨t, ?_, c, sn⟩
      have ct : 0 < cos t := c ▸ h
      obtain ⟨m1, m2⟩ := m
      rw [← ht] at m1 m2
      constructor
      · by_contra k; push_neg at k
        have : cos (-t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        rw [cos_neg] at this; linarith
      · by_contra k; push_neg at k
        have := cos_nonpos_of_pi_div_two_le_of_le (show π/2 ≤ t by linarith) (by linarith)
        linarith
    · rintro ⟨t, ht, c, -⟩
      rw [← c]; exact cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have neg : ∀ s, 0 < -cos s ↔ ∃ t ∈ Ioo (π - π/2) (π + π/2), cos t = cos s ∧ sin t = sin s := by
    intro s
    rw [← cos_sub_pi, pos (s - π)]
    constructor
    · rintro ⟨t, ht, c, d⟩
      refine ⟨t + π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
      · rw [cos_add_pi, c, cos_sub_pi, neg_neg]
      · rw [sin_add_pi, d, sin_sub_pi, neg_neg]
    · rintro ⟨t, ht, c, d⟩
      exact ⟨t - π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [cos_sub_pi, cos_sub_pi, c],
        by rw [sin_sub_pi, sin_sub_pi, d]⟩
  have A0 := arc 0 1 (fun p => by rw [H0]; simp) (by norm_num) 0 (fun s => by simpa using pos s)
  have A1 := arc π (-1) (fun p => by rw [H1]; simp) (by norm_num) π (fun s => by simpa using neg s)
  have cont : Continuous fun s => (!₂[cos s, 0, sin s] : E3) := upright.cont ⟨0, Nat.one_pos⟩
  have ends : ∀ a : ℝ, cos (a - π/2) = 0 → cos (a + π/2) = 0 → sin (a - π/2) ≠ sin (a + π/2) →
      ∀ S : Set E3, S = (fun s => (!₂[cos s, 0, sin s] : E3)) '' Ioo (a - π/2) (a + π/2) →
      IsConnected S ∧ ∃ p q, p ≠ q ∧ p ∈ axis ∩ closure S ∧ q ∈ axis ∩ closure S := by
    intro a c1 c2 ne S hS
    have l : a - π/2 < a + π/2 := by linarith [pi_pos]
    subst hS
    refine ⟨(isConnected_Ioo l).image _ cont.continuousOn, _, _, ?_, ⟨(ax _).2 c1, ?_⟩, ⟨(ax _).2 c2, ?_⟩⟩
    · intro e
      have := congrArg (fun p : E3 => p 2) e
      simp at this
      exact ne this
    · exact image_closure_subset_closure_image cont ⟨_, by rw [closure_Ioo l.ne]; exact ⟨le_rfl, l.le⟩, rfl⟩
    · exact image_closure_subset_closure_image cont ⟨_, by rw [closure_Ioo l.ne]; exact ⟨l.le, le_rfl⟩, rfl⟩
  refine ⟨![0, π], ?_, ?_, ?_, ?_⟩
  · intro a b h
    have q : (!₂[1, 0, 0] : E3) ∈ halfPlane 0 := (H0 _).2 (by simp)
    have q' : (!₂[1, 0, 0] : E3) ∉ halfPlane π := fun hh => by
      have := ((H1 _).1 hh).1; simp at this; linarith
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact q' (h ▸ q)
    · exact q' (h.symm ▸ q)
  · have : upright.image ∩ axis ⊆ {!₂[0, 0, 1], !₂[0, 0, -1]} := by
      rintro p ⟨hp, hq⟩
      rw [img] at hp
      obtain ⟨s, rfl⟩ := hp
      have c := (ax s).1 hq
      have : sin s = 1 ∨ sin s = -1 := sq_eq_one_iff.1 (by have := sin_sq_add_cos_sq s; rw [c] at this; linarith)
      rcases this with h | h
      · left; simp [c, h]
      · right; simp [c, h]
    exact (Set.toFinite _).subset this
  · intro p hp
    have hp' := hp
    rw [img] at hp'
    obtain ⟨s, rfl⟩ := hp'
    rcases lt_trichotomy (cos s) 0 with h | h | h
    · exact Or.inr (mem_iUnion.2 ⟨1, (H1 _).2 (by simpa using h)⟩)
    · exact Or.inl ((ax s).2 h)
    · exact Or.inr (mem_iUnion.2 ⟨0, (H0 _).2 (by simpa using h)⟩)
  · intro a
    fin_cases a
    · refine ends 0 (by simp) (by simp) (by simp; norm_num) _ A0
    · refine ends π (by rw [cos_sub, cos_pi_div_two, sin_pi]; ring) (by rw [cos_add, cos_pi_div_two, sin_pi]; ring)
        (by rw [sin_sub, sin_add, cos_pi_div_two, cos_pi, sin_pi_div_two]; norm_num) _ A1

/-- **The circle has arc index 2.** -/
theorem circle_arcIndex : circle.toLink.arcIndex = 2 := by
  have mem : 2 ∈ {m | ∃ L' : Link, circle.toLink.Equiv L' ∧ L'.IsArcPresentation m} :=
    ⟨upright, circle_equiv_upright, upright_presentation⟩
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨2, mem⟩ ?_)
  rintro m ⟨L', ⟨Φ, -, -, -, σ, -⟩, h⟩
  exact L'.two_le_of_isArcPresentation (lt_of_le_of_lt (Nat.zero_le _) (σ ⟨0, Nat.one_pos⟩).2) m h

theorem circle_crossingSet : circle.toLink.crossingSet = ∅ := by
  refine eq_empty_of_forall_notMem fun c ⟨a, b, ne, h⟩ => ne ?_
  obtain ⟨⟨i, s⟩, ⟨j, t⟩⟩ := c
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
  simp only [shadow, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  simp [ThickLink.toLink, circle, circleH] at h1 h2 a b
  obtain ⟨m, hm⟩ := circle_eq h1 h2
  have hp := two_pi_pos
  have u : (m:ℝ) < 1 := by by_contra k; push_neg at k; nlinarith [a.1, a.2, b.1, b.2]
  have w : (-1:ℝ) < m := by by_contra k; push_neg at k; nlinarith [a.1, a.2, b.1, b.2]
  have u' : m < 1 := by exact_mod_cast u
  have w' : -1 < m := by exact_mod_cast w
  have : m = 0 := by omega
  rw [this] at hm; simp at hm
  rw [hm]

theorem circle_regular : circle.toLink.Regular :=
  ⟨by rw [circle_crossingSet]; exact finite_empty, fun c hc => by rw [circle_crossingSet] at hc; exact hc.elim,
    fun c hc => by rw [circle_crossingSet] at hc; exact hc.elim⟩

theorem circle_crossingNumber : circle.toLink.crossingNumber = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨circle.toLink, circle.toLink.equiv_refl, circle_regular, by
    rw [Link.diagramCrossings, circle_crossingSet]; simp⟩)

theorem circle_alternating : circle.toLink.Alternating :=
  ⟨circle.toLink, circle.toLink.equiv_refl, circle_regular, fun c hc => by rw [circle_crossingSet] at hc; exact hc.elim⟩

theorem circle_not_split : ¬circle.toLink.Split := circle.toLink.not_split_of_one rfl

/-- On the circle the published bound holds with equality, and the link lemma's conclusion is true. -/
theorem circle_check : circle.toLink.crossingNumber + 2 ≤ circle.toLink.arcIndex ∧
    2.7 * ((circle.toLink.crossingNumber : ℝ) + 2) ≤ circle.length := by
  rw [circle_crossingNumber, circle_arcIndex]
  refine ⟨le_rfl, ?_⟩
  have : circle.length = 2 * π := by simp [ThickLink.length, circle]
  rw [this]; push_cast; nlinarith [pi_gt_three]
end Ropelength
