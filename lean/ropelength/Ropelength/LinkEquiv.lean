/- Isotopy of links is an equivalence relation, and the invariants respect it. -/
import Ropelength.Defs
open Real Set Filter
open scoped Topology

namespace Ropelength
namespace Link

theorem Equiv.trans {L M N : Link} (h : L.Equiv M) (k : M.Equiv N) : L.Equiv N := by
  obtain ⟨Φ, c, c', z, σ, H⟩ := h
  obtain ⟨Ψ, d, d', w, ρ, J⟩ := k
  refine ⟨fun t => (Φ t).trans (Ψ t), ?_, ?_, ?_, σ.trans ρ, fun i => ?_⟩
  · exact d.comp (continuous_fst.prodMk c)
  · exact c'.comp (continuous_fst.prodMk d')
  · ext x; simp [z, w]
  · obtain ⟨τ, a1, a2, a3, a4⟩ := H i
    obtain ⟨τ', b1, b2, b3, b4⟩ := J (σ i)
    refine ⟨τ' ∘ τ, b1.comp a1, b2.comp a2, fun s => ?_, fun s => ?_⟩
    · simp only [Function.comp, a3, b3]; rfl
    · change Ψ 1 (Φ 1 (L.γ i s)) = _
      rw [a4, b4]; rfl

/-- a strictly monotone continuous map with a period is a bijection, with an inverse of the same kind -/
theorem inverse {τ : ℝ → ℝ} {P Q : ℝ} (P0 : 0 < P) (Q0 : 0 < Q) (c : Continuous τ) (m : StrictMono τ) (p : ∀ s, τ (s + P) = τ s + Q) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ StrictMono ρ ∧ (∀ s, ρ (s + Q) = ρ s + P) ∧ (∀ s, τ (ρ s) = s) ∧ ∀ s, ρ (τ s) = s := by
  have pn : ∀ n : ℕ, τ (n * P) = τ 0 + n * Q := fun n => by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [add_mul, one_mul, p, ih]; ring
  have pn' : ∀ n : ℕ, τ (-(n * P)) = τ 0 - n * Q := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := p (-((n+1 : ℕ) * P))
      push_cast at this ⊢
      rw [show -(((n:ℝ)+1) * P) + P = -(n * P) by ring, ih] at this; linarith
  have sur : Function.Surjective τ := fun y => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|y - τ 0| / Q)
    rw [div_lt_iff₀ Q0] at hn
    have := abs_lt.1 hn
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(n * P) ≤ n * P by have : 0 ≤ (n:ℝ) * P := by positivity
                                                                          linarith) c.continuousOn
      (show y ∈ Icc (τ (-(n*P))) (τ (n*P)) by rw [pn, pn']; constructor <;> linarith [this.1, this.2])
    exact ⟨x, hx⟩
  set e := m.orderIsoOfSurjective τ sur with he
  have e1 : ∀ s, τ (e.symm s) = s := fun s => e.apply_symm_apply s
  have e2 : ∀ s, e.symm (τ s) = s := fun s => e.symm_apply_apply s
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, fun s => ?_, e1, e2⟩
  apply m.injective
  rw [e1, p, e1]

theorem Equiv.symm {L M : Link} (h : L.Equiv M) : M.Equiv L := by
  obtain ⟨Φ, c, c', z, σ, H⟩ := h
  refine ⟨fun t => (Φ t).symm, c', c, by change (Φ 0).symm = _; rw [z]; rfl, σ.symm, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨τ, a1, a2, a3, a4⟩ := H i
  obtain ⟨ρ, b1, b2, b3, b4, -⟩ := inverse (L.ℓ_pos i) (M.ℓ_pos (σ i)) a1 a2 a3
  rw [σ.symm_apply_apply]
  exact ⟨ρ, b1, b2, b3, fun s => (Φ 1).injective (by
    change Φ 1 ((Φ 1).symm _) = _
    rw [Homeomorph.apply_symm_apply, a4, b4])⟩

theorem Equiv.iff {L M : Link} (h : L.Equiv M) (N : Link) : L.Equiv N ↔ M.Equiv N := ⟨h.symm.trans, h.trans⟩

theorem Equiv.crossingNumber {L M : Link} (h : L.Equiv M) : L.crossingNumber = M.crossingNumber := by
  unfold Link.crossingNumber; simp only [h.iff]
theorem Equiv.alternating {L M : Link} (h : L.Equiv M) : L.Alternating ↔ M.Alternating := by
  unfold Link.Alternating; simp only [h.iff]
theorem Equiv.split {L M : Link} (h : L.Equiv M) : L.Split ↔ M.Split := by
  unfold Link.Split; simp only [h.iff]
end Link
end Ropelength
