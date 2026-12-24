/- The isotopy extension theorem, stated as in the literature.

S. Friedl, M. Nagel, P. Orson, M. Powell, *A survey of the foundations of four-manifold theory in the topological category*,
arXiv:1910.07372, Definition 2.19 and Theorem 2.20 (from R. D. Edwards, R. C. Kirby, *Deformations of spaces of imbeddings*,
Ann. of Math. 93 (1971), Corollary 1.4):

"Theorem 2.20. (Isotopy Extension Theorem) Let h : X × [0, 1] → M be a locally flat proper isotopy of a compact manifold X
into a manifold M. Then h can be covered by an ambient isotopy of M, i.e. there exists an isotopy H : M × [0, 1] → M such that
H_0 = Id and h_t = H_t ∘ h_0 for all t ∈ [0, 1]."

Here M is `E3` and X has dimension 1 and no boundary, so "proper" holds automatically.
Definition 2.19 asks for a compact M, the theorem only for a manifold M; see the remark in README.md. -/
import Ropelength.Published
open Real Set Filter
open scoped RealInnerProductSpace Topology unitInterval

namespace Ropelength

/-- the closed disc D^k -/
abbrev Disc (k : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
def Disc.zero (k : ℕ) : Disc k := ⟨0, by simp⟩

/-- Definition 2.19 (1), for k = 1 and m = 3: near every `(x,t)` the isotopy is a product, by level-preserving embeddings
`α : D^1 × [t0,t1] → X × [0,1]` and `β : D^1 × D^2 × [t0,t1] → M × [0,1]` to neighbourhoods of `(x,t)` and `(h_t(x),t)`.
The existence of `α` says that X is a manifold of dimension 1 without boundary. -/
def LocallyFlat {X : Type} [TopologicalSpace X] (h : X × I → E3) : Prop :=
  ∀ (x : X) (t : I), ∃ t0 t1 : I, Icc t0 t1 ∈ 𝓝 t ∧
    ∃ (α : Disc 1 × Icc t0 t1 → X × I) (β : Disc 1 × Disc 2 × Icc t0 t1 → E3 × I),
      Topology.IsEmbedding α ∧ Topology.IsEmbedding β ∧ (∀ p, (α p).2 = p.2.1) ∧ (∀ p, (β p).2 = p.2.2.1) ∧
      range α ∈ 𝓝 (x, t) ∧ range β ∈ 𝓝 (h (x, t), t) ∧
      ∀ u τ, β (u, Disc.zero 2, τ) = (h (α (u, τ)), τ.1)

/-- **Isotopy extension theorem** (Edwards–Kirby 1971, Corollary 1.4; FNOP, Theorem 2.20). -/
def IsotopyExtensionThm : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (h : X × I → E3), Continuous h →
    (∀ t, Topology.IsEmbedding fun x => h (x, t)) → LocallyFlat h →
    ∃ H : I → E3 ≃ₜ E3, Continuous (fun p : E3 × I => H p.2 p.1) ∧ H 0 = Homeomorph.refl E3 ∧ ∀ x t, h (x, t) = H t (h (x, 0))
end Ropelength
