/- Definitions of knot theory (D1 of PLAN.md) and the target statement of the link lemma.
**These definitions have not been reviewed.** Published theorems enter as hypotheses, never as `axiom`,
so a wrong statement here cannot make Lean inconsistent. -/
import Ropelength.Reduce
open Real Set MeasureTheory
open scoped RealInnerProductSpace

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

/-- an arc presentation with `m` half-planes, each holding one arc of the link, with two different ends on the axis -/
def Link.IsArcPresentation (L : Link) (m : ℕ) : Prop :=
  ∃ θ : Fin m → ℝ, (∀ a b, halfPlane (θ a) = halfPlane (θ b) → a = b) ∧
    L.image ⊆ axis ∪ ⋃ a, halfPlane (θ a) ∧ ∀ a, IsConnected (L.image ∩ halfPlane (θ a)) ∧
      ∃ p q, p ≠ q ∧ p ∈ axis ∩ closure (L.image ∩ halfPlane (θ a)) ∧ q ∈ axis ∩ closure (L.image ∩ halfPlane (θ a))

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

/-- The published input: Morton–Beltrami with Cromwell and Thistlethwaite (references in README.md). -/
def MortonBeltrami : Prop :=
  ∀ L : Link, L.Alternating → ¬L.Split → L.crossingNumber + 2 ≤ L.arcIndex

/-- **What is left to prove**, with the published theorems it may use still to be added as hypotheses:
for every C² thick link, `TwistBound` at its arc index. -/
def TopologicalStep : Prop :=
  ∀ n (K : ThickLink E3 (Fin n)), (∀ i, ContDiff ℝ 1 (K.T i)) → K.TwistBound (K.toLink.arcIndex)

/-- **The link lemma**, for C² links, from the published bound and the topological step. -/
theorem link_lemma (mb : MortonBeltrami) (top : TopologicalStep) (n : ℕ) (K : ThickLink E3 (Fin n))
    (hC : ∀ i, ContDiff ℝ 1 (K.T i)) (alt : K.toLink.Alternating) (ns : ¬K.toLink.Split) :
    2.7 * ((K.toLink.crossingNumber : ℝ) + 2) ≤ K.length :=
  K.alternating_le_length_of_twistBound hC _ _ (by exact_mod_cast mb _ alt ns) (top n K hC)
end Ropelength
