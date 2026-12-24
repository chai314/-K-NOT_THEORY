/- Definitions of knot theory (D1 of PLAN.md) and the target statement of the link lemma.
**These definitions have not been reviewed.** Published theorems enter as hypotheses, never as `axiom`,
so a wrong statement here cannot make Lean inconsistent. -/
import Ropelength.Reduce
open Real Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace Ropelength

/-- A tame link: finitely many disjoint simple closed curves, each piecewise C¹ with nonzero speed.
Component `i` is parametrised with period `ℓ i`; the orientation is the direction of the parameter. -/
structure Link where
  n : ℕ
  γ : Fin n → ℝ → E3
  ℓ : Fin n → ℝ
  ℓ_pos : ∀ i, 0 < ℓ i
  cont : ∀ i, Continuous (γ i)
  periodic : ∀ i, Function.Periodic (γ i) (ℓ i)
  simple : ∀ i j s s', γ i s = γ j s' → i = j ∧ ∃ m : ℤ, s' = s + m * ℓ i
  /-- finitely many break points per period; C¹ with nonzero derivative on the closed pieces -/
  pieces : ∀ i, ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + ℓ i ∧
    ∀ j : Fin k, ContDiffOn ℝ 1 (γ i) (Icc (b j.castSucc) (b j.succ)) ∧
      ∀ t ∈ Icc (b j.castSucc) (b j.succ), derivWithin (γ i) (Icc (b j.castSucc) (b j.succ)) t ≠ 0

/-- Ambient isotopy that carries `L` to `L'`, respecting orientations (components may be renumbered). -/
def Link.Equiv (L L' : Link) : Prop :=
  ∃ Φ : ℝ → E3 ≃ₜ E3, Continuous (fun p : ℝ × E3 => Φ p.1 p.2) ∧ Continuous (fun p : ℝ × E3 => (Φ p.1).symm p.2) ∧
    Φ 0 = Homeomorph.refl E3 ∧ ∃ σ : Fin L.n ≃ Fin L'.n, ∀ i, ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧
      (∀ s, τ (s + L.ℓ i) = τ s + L'.ℓ (σ i)) ∧ ∀ s, Φ 1 (L.γ i s) = L'.γ (σ i) (τ s)

/-! ### Arc index -/

/-- the open half-plane at angle `θ` bounded by the z-axis -/
def halfPlane (θ : ℝ) : Set E3 := {p | ∃ r > 0, p 0 = r * cos θ ∧ p 1 = r * sin θ}

def axis : Set E3 := {p | p 0 = 0 ∧ p 1 = 0}

def Link.image (L : Link) : Set E3 := ⋃ i, range (L.γ i)

/-- an arc presentation with `m` half-planes, each holding one arc of the link, with two different ends on the axis.
The link meets the axis in finitely many points (without this a segment of the axis could close up a single arc). -/
def Link.IsArcPresentation (L : Link) (m : ℕ) : Prop :=
  ∃ θ : Fin m → ℝ, (∀ a b, halfPlane (θ a) = halfPlane (θ b) → a = b) ∧
    (L.image ∩ axis).Finite ∧ L.image ⊆ axis ∪ ⋃ a, halfPlane (θ a) ∧ ∀ a, IsConnected (L.image ∩ halfPlane (θ a)) ∧
      ∃ p q, p ≠ q ∧ p ∈ axis ∩ closure (L.image ∩ halfPlane (θ a)) ∧ q ∈ axis ∩ closure (L.image ∩ halfPlane (θ a))

/-- Sanity check of the definition: no link with a component has an arc presentation with one half-plane. -/
theorem Link.not_isArcPresentation_one (L : Link) (h0 : 0 < L.n) : ¬L.IsArcPresentation 1 := by
  rintro ⟨θ, -, fin, sub, con⟩
  obtain ⟨C, p, q, pq, ⟨pa, pc⟩, ⟨qa, qc⟩⟩ := con 0
  set H := halfPlane (θ 0) with hH
  set i : Fin L.n := ⟨0, h0⟩ with hi
  have off : ∀ x ∈ H, x ∉ axis := fun x ⟨r, r0, h1, h2⟩ ⟨a0, a1⟩ => by
    rw [a0] at h1; rw [a1] at h2
    have c : cos (θ 0) = 0 := by rcases mul_eq_zero.1 h1.symm with h | h; exact absurd h r0.ne'; exact h
    have s : sin (θ 0) = 0 := by rcases mul_eq_zero.1 h2.symm with h | h; exact absurd h r0.ne'; exact h
    have := sin_sq_add_cos_sq (θ 0)
    rw [c, s] at this; norm_num at this
  have mem : ∀ x ∈ L.image, x ∉ axis → x ∈ H := fun x hx hn => by
    rcases sub hx with h | h
    · exact absurd h hn
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    rwa [Subsingleton.elim a 0] at ha
  have l0 := L.ℓ_pos
  -- the range of a component is the image of one period
  have rng : ∀ j a, L.γ j '' Icc a (a + L.ℓ j) = range (L.γ j) := fun j a => by
    refine subset_antisymm (image_subset_range _ _) ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, ht, e⟩ := (L.periodic j).exists_mem_Ico (l0 j) s a
    exact ⟨t, Ico_subset_Icc_self ht, e.symm⟩
  have cpt : ∀ j, IsCompact (range (L.γ j)) := fun j => by
    rw [← rng j 0]; exact isCompact_Icc.image (L.cont j)
  -- every component has a point off the axis
  have offpt : ∀ j (a b : ℝ), a < b → b - a ≤ L.ℓ j → ∃ s ∈ Ioo a b, L.γ j s ∉ axis := by
    intro j a b ab len
    by_contra c
    push_neg at c
    have inj : InjOn (L.γ j) (Ioo a b) := by
      intro x hx y hy e
      obtain ⟨-, m, hm⟩ := L.simple _ _ _ _ e
      have u : (m:ℝ) < 1 := by by_contra k; push_neg at k; nlinarith [hx.1, hx.2, hy.1, hy.2, l0 j]
      have w : (-1:ℝ) < m := by by_contra k; push_neg at k; nlinarith [hx.1, hx.2, hy.1, hy.2, l0 j]
      have u' : m < 1 := by exact_mod_cast u
      have w' : -1 < m := by exact_mod_cast w
      have : m = 0 := by omega
      rw [this] at hm; simpa using hm.symm
    have : (L.γ j '' Ioo a b).Finite := fin.subset (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨mem_iUnion.2 ⟨j, mem_range_self s⟩, c s hs⟩)
    exact (Ioo_infinite ab) (this.of_finite_image inj)
  -- the half-plane part lies on one component
  have one : ∀ j : Fin L.n, j = i := by
    intro j
    by_contra ne
    have other : IsClosed (⋃ k ∈ {k : Fin L.n | k ≠ i}, range (L.γ k)) :=
      (Set.toFinite _).isClosed_biUnion fun k _ => (cpt k).isClosed
    have disj : ∀ x ∈ range (L.γ i), x ∉ ⋃ k ∈ {k : Fin L.n | k ≠ i}, range (L.γ k) := by
      rintro x ⟨s, rfl⟩ h
      obtain ⟨k, hk, s', e⟩ := mem_iUnion₂.1 h
      exact hk (L.simple _ _ _ _ e).1
    have P : ∀ k, (L.image ∩ H ∩ range (L.γ k)).Nonempty := fun k => by
      obtain ⟨s, -, hs⟩ := offpt k 0 (L.ℓ k) (l0 k) (by simp)
      have im : L.γ k s ∈ L.image := mem_iUnion.2 ⟨k, mem_range_self s⟩
      exact ⟨_, ⟨im, mem _ im hs⟩, mem_range_self s⟩
    obtain ⟨x, hx, h1, h2⟩ := isPreconnected_closed_iff.1 C.isPreconnected _ _ (cpt i).isClosed other
      (fun x hx => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx.1
        by_cases e : k = i
        · exact Or.inl (e ▸ hk)
        · exact Or.inr (mem_iUnion₂.2 ⟨k, e, hk⟩))
      (P i) (by
        obtain ⟨x, hx, r⟩ := P j
        exact ⟨x, hx, mem_iUnion₂.2 ⟨j, ne, r⟩⟩)
    exact disj x h1 h2
  have img : L.image = range (L.γ i) := by
    refine subset_antisymm (iUnion_subset fun k => ?_) (subset_iUnion (fun k => range (L.γ k)) i)
    rw [one k]
  -- the two end points cut the curve into two parts
  have cl : closure (L.image ∩ H) ⊆ range (L.γ i) :=
    closure_minimal (inter_subset_left.trans img.subset) (cpt i).isClosed
  obtain ⟨a, ha⟩ := cl pc
  obtain ⟨b0, hb0⟩ := cl qc
  obtain ⟨b, hb, eb⟩ := (L.periodic i).exists_mem_Ico (l0 i) b0 a
  have qb : L.γ i b = q := by rw [← eb, hb0]
  have ab : a < b := lt_of_le_of_ne hb.1 fun e => pq (by rw [← ha, e, qb])
  have u1 : IsClosed (L.γ i '' Icc a b) := (isCompact_Icc.image (L.cont i)).isClosed
  have u2 : IsClosed (L.γ i '' Icc b (a + L.ℓ i)) := (isCompact_Icc.image (L.cont i)).isClosed
  have point : ∀ s, L.γ i s ∉ axis → L.γ i s ∈ L.image ∩ H := fun s hs => by
    have im : L.γ i s ∈ L.image := mem_iUnion.2 ⟨i, mem_range_self s⟩
    exact ⟨im, mem _ im hs⟩
  obtain ⟨x, hx, h1, h2⟩ := isPreconnected_closed_iff.1 C.isPreconnected _ _ u1 u2
    (fun x hx => by
      have : x ∈ L.γ i '' Icc a (a + L.ℓ i) := by rw [rng, ← img]; exact hx.1
      obtain ⟨s, hs, rfl⟩ := this
      rcases le_total s b with h | h
      · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩)
    (by
      obtain ⟨s, hs, n⟩ := offpt i a b ab (by linarith [hb.2])
      exact ⟨_, point s n, s, Ioo_subset_Icc_self hs, rfl⟩)
    (by
      obtain ⟨s, hs, n⟩ := offpt i b (a + L.ℓ i) hb.2 (by linarith)
      exact ⟨_, point s n, s, Ioo_subset_Icc_self hs, rfl⟩)
  -- a common point is `p` or `q`, which are on the axis
  obtain ⟨s, hs, es⟩ := h1
  obtain ⟨t, ht, et⟩ := h2
  obtain ⟨-, m, hm⟩ := L.simple _ _ _ _ (es.trans et.symm)
  have xoff := off x hx.2
  have hl := l0 i
  have u : (m:ℝ) < 2 := by by_contra k; push_neg at k; nlinarith [hs.1, ht.2, hb.2]
  have w : (-1:ℝ) < m := by by_contra k; push_neg at k; nlinarith [hs.2, ht.1, hb.2]
  have u' : m < 2 := by exact_mod_cast u
  have w' : -1 < m := by exact_mod_cast w
  have : m = 0 ∨ m = 1 := by omega
  rcases this with k | k <;> subst k
  · have e : s = b := le_antisymm hs.2 (by simp at hm; rw [← hm]; exact ht.1)
    exact xoff (by rw [← es, e, qb]; exact qa)
  · simp at hm
    have e : s = a := le_antisymm (by linarith [ht.2]) hs.1
    exact xoff (by rw [← es, e, ha]; exact pa)

/-- the arc index -/
noncomputable def Link.arcIndex (L : Link) : ℕ := sInf {m | ∃ L' : Link, L.Equiv L' ∧ L'.IsArcPresentation m}

/-! ### Diagrams: crossing number, alternating, split -/

/-- the projection to the xy-plane -/
def shadow (p : E3) : ℝ × ℝ := (p 0, p 1)

/-- a crossing, seen from one of its two strands: the parameters in `[0, ℓ)` of this point and of the other one -/
def Link.crossingSet (L : Link) : Set ((Fin L.n × ℝ) × (Fin L.n × ℝ)) :=
  {c | c.1.2 ∈ Ico 0 (L.ℓ c.1.1) ∧ c.2.2 ∈ Ico 0 (L.ℓ c.2.1) ∧ c.1 ≠ c.2 ∧ shadow (L.γ c.1.1 c.1.2) = shadow (L.γ c.2.1 c.2.2)}

/-- the projection is regular: finitely many double points, no triple points, and transverse crossings -/
structure Link.Regular (L : Link) : Prop where
  finite : L.crossingSet.Finite
  noTriple : ∀ c ∈ L.crossingSet, ∀ d ∈ L.crossingSet, c.1 = d.1 → c.2 = d.2
  transverse : ∀ c ∈ L.crossingSet, ∃ u v : E3, HasDerivAt (L.γ c.1.1) u c.1.2 ∧ HasDerivAt (L.γ c.2.1) v c.2.2 ∧
    u 0 * v 1 - u 1 * v 0 ≠ 0

noncomputable def Link.diagramCrossings (L : Link) : ℕ := L.crossingSet.ncard / 2

/-- the crossing number -/
noncomputable def Link.crossingNumber (L : Link) : ℕ :=
  sInf {m | ∃ L' : Link, L.Equiv L' ∧ L'.Regular ∧ L'.diagramCrossings = m}

def Link.Over (L : Link) (c : (Fin L.n × ℝ) × (Fin L.n × ℝ)) : Prop := L.γ c.2.1 c.2.2 2 < L.γ c.1.1 c.1.2 2

/-- consecutive crossings met along a component are one over and one under -/
def Link.DiagramAlternates (L : Link) : Prop :=
  ∀ c ∈ L.crossingSet, ∀ d ∈ L.crossingSet, c.1.1 = d.1.1 →
    ∀ m : ℤ, c.1.2 < d.1.2 + m * L.ℓ c.1.1 →
      (∀ e ∈ L.crossingSet, e.1.1 = c.1.1 → ∀ k : ℤ,
        ¬(c.1.2 < e.1.2 + k * L.ℓ c.1.1 ∧ e.1.2 + k * L.ℓ c.1.1 < d.1.2 + m * L.ℓ c.1.1)) →
      (L.Over c ↔ ¬L.Over d)

def Link.Alternating (L : Link) : Prop := ∃ L' : Link, L.Equiv L' ∧ L'.Regular ∧ L'.DiagramAlternates

/-- some components can be separated from the others by a plane, after an isotopy -/
def Link.Split (L : Link) : Prop :=
  ∃ L' : Link, L.Equiv L' ∧ (∃ i, ∀ s, L'.γ i s 2 < 0) ∧ (∃ j, ∀ s, 0 < L'.γ j s 2) ∧
    ∀ i s, L'.γ i s 2 ≠ 0

/-! ### Thick links as links, and the target -/

namespace ThickLink
variable {n : ℕ} (K : ThickLink E3 (Fin n))

/-- a thick link of thickness at least 1, as a link -/
def toLink : Link where
  n := n
  γ := K.γ
  ℓ := K.ℓ
  ℓ_pos := K.ℓ_pos
  cont := K.γ_cont
  periodic := K.periodic
  simple := K.simple
  pieces i := by
    refine ⟨1, ![0, K.ℓ i], ?_, by simp, fun j => ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
      exact K.ℓ_pos i
    have c : ContDiff ℝ 1 (K.γ i) := by
      rw [contDiff_one_iff_deriv]
      have d : deriv (K.γ i) = K.T i := funext fun s => (K.hasDeriv i s).deriv
      exact ⟨fun s => (K.hasDeriv i s).differentiableAt, d ▸ K.cont i⟩
    have j0 : j = 0 := Subsingleton.elim _ _
    subst j0
    have l : (![0, K.ℓ i] : Fin 2 → ℝ) (Fin.castSucc 0) < (![0, K.ℓ i] : Fin 2 → ℝ) (Fin.succ 0) := by
      simpa using K.ℓ_pos i
    refine ⟨c.contDiffOn, fun t ht => ?_⟩
    rw [(K.hasDeriv i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc l t ht)]
    intro h
    have := K.unit i t
    rw [h, norm_zero] at this
    exact zero_ne_one this
end ThickLink

/-- H. R. Morton, E. Beltrami, *Arc index and the Kauffman polynomial*, Math. Proc. Cambridge Philos. Soc. 123 (1998), 41-48, page 47:
"Corollary 6. Let L be an alternating link with crossing number c(L); then α(L) ≥ c(L) + 2."
We assume it only for non-split links, which is all the proof needs. Links have at least one component; for the empty link the inequality is false. -/
def MortonBeltrami : Prop :=
  ∀ L : Link, 0 < L.n → L.Alternating → ¬L.Split → L.crossingNumber + 2 ≤ L.arcIndex

/-- The topological step, proved in Final.lean (`topological_step`) from published theorems: for every smooth thick link, `TwistBound` at its arc index. -/
def TopologicalStep : Prop :=
  ∀ n (K : ThickLink E3 (Fin n)), (∀ i, ContDiff ℝ ∞ (K.T i)) → K.TwistBound (K.toLink.arcIndex)

/-- **The link lemma**, for smooth links, from the published bound and the topological step. -/
theorem link_lemma (mb : MortonBeltrami) (top : TopologicalStep) (n : ℕ) (K : ThickLink E3 (Fin n))
    (hC : ∀ i, ContDiff ℝ ∞ (K.T i)) (hn : 0 < n) (alt : K.toLink.Alternating) (ns : ¬K.toLink.Split) :
    2.7 * ((K.toLink.crossingNumber : ℝ) + 2) ≤ K.length :=
  K.alternating_le_length_of_twistBound (fun i => (hC i).of_le (by exact_mod_cast le_top)) _ _ (by exact_mod_cast mb _ hn alt ns) (top n K hC)
end Ropelength
