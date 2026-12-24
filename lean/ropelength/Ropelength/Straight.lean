/- Choice of the short arcs (B1) and the distances in the straightened link (B3, Lemma 3.5 of ropelength.tex). -/
import Ropelength.Discs
open Real Set
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

namespace Ropelength
namespace ThickLink
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [DecidableEq ι] (K : ThickLink E ι) (v : E)

/-- an arc: component and two parameters -/
abbrev Seg (ι : Type*) := ι × ℝ × ℝ

/-- `x` is inside some translate of the arc `A` (on component `i`) -/
def Inside (A : Seg ι) (i : ι) (x : ℝ) : Prop :=
  i = A.1 ∧ ∃ n : ℤ, A.2.1 + n * K.ℓ i < x ∧ x < A.2.2 + n * K.ℓ i

/-- `(a, b)` on component `i` is a translate of `A` -/
def Copy (A : Seg ι) (i : ι) (a b : ℝ) : Prop :=
  i = A.1 ∧ ∃ n : ℤ, a = A.2.1 + n * K.ℓ i ∧ b = A.2.2 + n * K.ℓ i

/-- `S` lists all short arcs up to translation, each once -/
structure Listing (S : Finset (Seg ι)) : Prop where
  short : ∀ A ∈ S, K.IsShort v A.1 A.2.1 A.2.2
  all : ∀ i a b, K.IsShort v i a b → ∃ A ∈ S, K.Copy A i a b
  once : ∀ A ∈ S, ∀ B ∈ S, K.Copy A B.1 B.2.1 B.2.2 → B = A

/-- the chosen arcs: no two translates of them have common interior points, and every short arc is a
translate of a chosen one or has an end inside one -/
structure Choice (C : Finset (Seg ι)) : Prop where
  short : ∀ A ∈ C, K.IsShort v A.1 A.2.1 A.2.2
  apart : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → A.1 = B.1 → ∀ n : ℤ, ∀ x,
    A.2.1 < x → x < A.2.2 → B.2.1 + n * K.ℓ A.1 < x → x < B.2.2 + n * K.ℓ A.1 → False
  cover : ∀ i a b, K.IsShort v i a b → ∃ A ∈ C, K.Copy A i a b ∨ K.Inside A i a ∨ K.Inside A i b

open Classical in
/-- greedy choice among the arcs of `S`, longest first -/
theorem exists_sub (S : Finset (Seg ι)) (hS : ∀ A ∈ S, K.IsShort v A.1 A.2.1 A.2.2)
    (once : ∀ A ∈ S, ∀ B ∈ S, K.Copy A B.1 B.2.1 B.2.2 → B = A) :
    ∃ C ⊆ S, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → A.1 = B.1 → ∀ n : ℤ, ∀ x,
        A.2.1 < x → x < A.2.2 → B.2.1 + n * K.ℓ A.1 < x → x < B.2.2 + n * K.ℓ A.1 → False) ∧
      (∀ D ∈ S, ∃ A ∈ C, D = A ∨ K.Inside A D.1 D.2.1 ∨ K.Inside A D.1 D.2.2) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨∅, by simp, by simp, by simp [h]⟩
    obtain ⟨M, hM, max⟩ := S.exists_max_image (fun A => A.2.2 - A.2.1) h
    set S' := S.filter fun D => D ≠ M ∧ ¬K.Inside M D.1 D.2.1 ∧ ¬K.Inside M D.1 D.2.2 with hS'
    have sub : S' ⊂ S := by
      refine Finset.filter_ssubset.2 ⟨M, hM, fun H => H.1 rfl⟩
    obtain ⟨C, hC, apart, cover⟩ := ih S' sub (fun A hA => hS A (Finset.mem_filter.1 hA).1)
      (fun A hA B hB => once A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1)
    -- a later arc and the longest one have no common interior points
    have key : ∀ B ∈ C, B.1 = M.1 → ∀ n : ℤ, ∀ x, M.2.1 < x → x < M.2.2 →
        B.2.1 + n * K.ℓ M.1 < x → x < B.2.2 + n * K.ℓ M.1 → False := by
      intro B hB h1 n x x1 x2 x3 x4
      obtain ⟨hBS, hBM, n1, n2⟩ := Finset.mem_filter.1 (hC hB)
      have len := max B hBS
      -- neither end of `B + nℓ` is inside `M`
      have e1 : ¬(M.2.1 < B.2.1 + n * K.ℓ M.1 ∧ B.2.1 + n * K.ℓ M.1 < M.2.2) := fun H =>
        n1 ⟨h1, -n, by rw [h1]; push_cast; linarith [H.1], by rw [h1]; push_cast; linarith [H.2]⟩
      have e2 : ¬(M.2.1 < B.2.2 + n * K.ℓ M.1 ∧ B.2.2 + n * K.ℓ M.1 < M.2.2) := fun H =>
        n2 ⟨h1, -n, by rw [h1]; push_cast; linarith [H.1], by rw [h1]; push_cast; linarith [H.2]⟩
      have c1 : B.2.1 + n * K.ℓ M.1 ≤ M.2.1 := by
        by_contra c; push_neg at c; exact e1 ⟨c, x3.trans x2⟩
      have c2 : M.2.2 ≤ B.2.2 + n * K.ℓ M.1 := by
        by_contra c; push_neg at c; exact e2 ⟨x1.trans x4, c⟩
      refine hBM (once M hM B hBS ⟨h1, -n, ?_, ?_⟩)
      · rw [h1]; push_cast; linarith
      · rw [h1]; push_cast; linarith
    refine ⟨insert M C, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hM (hC.trans (Finset.filter_subset _ _))
    · intro A hA B hB ne e n x x1 x2 x3 x4
      rcases Finset.mem_insert.1 hA with eA | hA' <;> rcases Finset.mem_insert.1 hB with eB | hB'
      · exact ne (eA.trans eB.symm)
      · rw [eA] at e x1 x2 x3 x4
        exact key B hB' e.symm n x x1 x2 x3 x4
      · rw [eB] at e x3 x4
        refine key A hA' e (-n) (x - n * K.ℓ A.1) ?_ ?_ ?_ ?_
        · linarith
        · linarith
        · rw [← e]; push_cast; linarith
        · rw [← e]; push_cast; linarith
      · exact apart A hA' B hB' ne e n x x1 x2 x3 x4
    · intro D hD
      by_cases hD' : D ∈ S'
      · obtain ⟨A, hA, h⟩ := cover D hD'
        exact ⟨A, Finset.mem_insert_of_mem hA, h⟩
      refine ⟨M, Finset.mem_insert_self _ _, ?_⟩
      rw [hS', Finset.mem_filter] at hD'
      by_cases e : D = M
      · exact Or.inl e
      by_cases i1 : K.Inside M D.1 D.2.1
      · exact Or.inr (Or.inl i1)
      by_cases i2 : K.Inside M D.1 D.2.2
      · exact Or.inr (Or.inr i2)
      exact absurd ⟨hD, e, i1, i2⟩ hD'

variable {K v}

theorem exists_choice {S : Finset (Seg ι)} (h : K.Listing v S) : ∃ C, K.Choice v C := by
  obtain ⟨C, hC, apart, cover⟩ := K.exists_sub v S h.short h.once
  refine ⟨C, fun A hA => h.short A (hC hA), apart, fun i a b s => ?_⟩
  obtain ⟨D, hD, hi, n, ha, hb⟩ := h.all i a b s
  obtain ⟨A, hA, c⟩ := cover D hD
  refine ⟨A, hA, ?_⟩
  rcases c with rfl | c | c
  · exact Or.inl ⟨hi, n, ha, hb⟩
  · obtain ⟨j, m, m1, m2⟩ := c
    refine Or.inr (Or.inl ⟨hi.trans j, m + n, ?_, ?_⟩) <;> rw [← hi] at m1 m2 <;> push_cast <;> linarith
  · obtain ⟨j, m, m1, m2⟩ := c
    refine Or.inr (Or.inr ⟨hi.trans j, m + n, ?_, ?_⟩) <;> rw [← hi] at m1 m2 <;> push_cast <;> linarith

variable (K)
/-- a point of the link that is not replaced by the straightening -/
def Free (C : Finset (Seg ι)) (i : ι) (s : ℝ) : Prop := ∀ A ∈ C, ¬K.Inside A i s
variable {K}

/-- Two free points on one vertical line at distance less than 2 are the two ends of a chosen arc. -/
theorem free_free (hv : ‖v‖ = 1) {C : Finset (Seg ι)} (h : K.Choice v C) {i j : ι} {s s' t : ℝ}
    (fs : K.Free C i s) (fs' : K.Free C j s') (ne : K.γ i s ≠ K.γ j s') (ht : K.γ j s' - K.γ i s = t • v)
    (hd : ‖K.γ j s' - K.γ i s‖ < 2) :
    ∃ A ∈ C, i = j ∧ i = A.1 ∧ ∃ n : ℤ, K.γ i s = K.γ i (A.2.1 + n * K.ℓ i) ∧ K.γ j s' = K.γ i (A.2.2 + n * K.ℓ i) ∨
      K.γ i s = K.γ i (A.2.2 + n * K.ℓ i) ∧ K.γ j s' = K.γ i (A.2.1 + n * K.ℓ i) := by
  obtain ⟨rfl, m, hm⟩ := K.near i j s s' hd
  rw [abs_lt] at hm
  set s2 := s' + m * K.ℓ i with hs2
  have p2 : K.γ i s2 = K.γ i s' := K.γ_shift i s' m
  have f2 : K.Free C i s2 := fun A hA ⟨e, n, n1, n2⟩ =>
    fs' A hA ⟨e, n - m, by push_cast; linarith, by push_cast; linarith⟩
  have ne2 : s ≠ s2 := fun e => ne (by rw [e, p2])
  rcases lt_or_gt_of_ne ne2 with lt | gt
  · have short : K.IsShort v i s s2 := ⟨lt, by linarith, t, by rw [p2]; exact ht⟩
    obtain ⟨A, hA, c⟩ := h.cover i s s2 short
    rcases c with ⟨ei, n, ha, hb⟩ | c | c
    · exact ⟨A, hA, rfl, ei, n, Or.inl ⟨by rw [← ha], by rw [← hb, p2]⟩⟩
    · exact absurd c (fs A hA)
    · exact absurd c (f2 A hA)
  · have short : K.IsShort v i s2 s := ⟨gt, by linarith, -t, by rw [p2, neg_smul, ← ht]; abel⟩
    obtain ⟨A, hA, c⟩ := h.cover i s2 s short
    rcases c with ⟨ei, n, ha, hb⟩ | c | c
    · exact ⟨A, hA, rfl, ei, n, Or.inr ⟨by rw [← hb], by rw [← ha, p2]⟩⟩
    · exact absurd c (f2 A hA)
    · exact absurd c (fs A hA)

/-- A free point on the vertical chord of a chosen arc is an end of the arc. -/
theorem free_chord (hv : ‖v‖ = 1) {C : Finset (Seg ι)} (h : K.Choice v C) {A : Seg ι} (hA : A ∈ C)
    {j : ι} {s : ℝ} (fs : K.Free C j s) {r : ℝ} (hr : r ∈ Icc A.2.1 A.2.2)
    (on : K.γ j s = K.γ A.1 r + K.toLine v A.1 A.2.1 r) :
    K.γ j s = K.γ A.1 A.2.1 ∨ K.γ j s = K.γ A.1 A.2.2 := by
  have S := h.short A hA
  obtain ⟨r', hr', e⟩ := K.disc_inter_link hv S j s ⟨r, hr, 1, ⟨zero_le_one, le_rfl⟩, by rw [one_smul]; exact on⟩
  obtain ⟨rfl, n, hs⟩ := K.simple _ _ _ _ e.symm
  have : ¬(A.2.1 < r' ∧ r' < A.2.2) := fun H =>
    fs A hA ⟨rfl, n, by rw [hs]; linarith [H.1], by rw [hs]; linarith [H.2]⟩
  rcases eq_or_lt_of_le hr'.1 with e1 | e1
  · exact Or.inl (by rw [e, ← e1])
  rcases eq_or_lt_of_le hr'.2 with e2 | e2
  · exact Or.inr (by rw [e, e2])
  exact absurd ⟨e1, e2⟩ this

/-- The vertical chords (and discs) of two different chosen arcs meet only in common end points. -/
theorem chord_chord (hv : ‖v‖ = 1) {C : Finset (Seg ι)} (h : K.Choice v C) {A B : Seg ι} (hA : A ∈ C) (hB : B ∈ C)
    (ne : A ≠ B) (q : E) (qa : q ∈ K.disc v A.1 A.2.1 A.2.2) (qb : q ∈ K.disc v B.1 B.2.1 B.2.2) :
    ∃ r r', (r = A.2.1 ∨ r = A.2.2) ∧ (r' = B.2.1 ∨ r' = B.2.2) ∧ q = K.γ A.1 r ∧ q = K.γ B.1 r' := by
  have SA := h.short A hA
  have SB := h.short B hB
  refine K.disc_inter_disc hv SA SB (fun r hr r' hr' e => ?_) q qa qb
  obtain ⟨e1, n, hs⟩ := K.simple _ _ _ _ e
  -- common interior points are impossible
  have no : ∀ x, A.2.1 < x → x < A.2.2 → B.2.1 + (-n : ℤ) * K.ℓ A.1 < x → x < B.2.2 + (-n : ℤ) * K.ℓ A.1 → False :=
    fun x => h.apart A hA B hB ne e1 (-n) x
  set c := B.2.1 + ((-n : ℤ) : ℝ) * K.ℓ A.1 with hc
  set d := B.2.2 + ((-n : ℤ) : ℝ) * K.ℓ A.1 with hd
  have rc : c ≤ r := by rw [hc]; push_cast; linarith [hr'.1]
  have rd : r ≤ d := by rw [hd]; push_cast; linarith [hr'.2]
  have cd : c < d := by rw [hc, hd]; linarith [SB.lt]
  have disj : A.2.2 ≤ c ∨ d ≤ A.2.1 := by
    by_contra H
    push_neg at H
    obtain ⟨x, x1, x2⟩ := exists_between (show max A.2.1 c < min A.2.2 d from
      max_lt (lt_min SA.lt H.2) (lt_min H.1 cd))
    rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
    exact no x x1.1 x2.1 x1.2 x2.2
  have key : (r = A.2.1 ∨ r = A.2.2) ∧ (r = c ∨ r = d) := by
    rcases disj with H | H
    · have a : r = A.2.2 := le_antisymm hr.2 (H.trans rc)
      exact ⟨Or.inr a, Or.inl (le_antisymm (a ▸ H) rc)⟩
    · have a : r = A.2.1 := le_antisymm (rd.trans H) hr.1
      exact ⟨Or.inl a, Or.inr (le_antisymm rd (a ▸ H))⟩
  refine ⟨key.1, ?_⟩
  rcases key.2 with k | k
  · left; rw [hc] at k; push_cast at k; linarith
  · right; rw [hd] at k; push_cast at k; linarith
end ThickLink
end Ropelength
