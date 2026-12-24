/- Step 1 of PLAN.md 3a: the division of each component into the straightened arcs and short intervals. -/
import Ropelength.Straight
import Ropelength.Reduce
open Real Set
set_option linter.unusedSectionVars false

namespace Ropelength
namespace ThickLink
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : ThickLink E3 ι} {v : E3} {C : Finset (Seg ι)}

/-- the ends of translates of chosen arcs are free points -/
theorem free_ends (h : K.Choice v C) {A : Seg ι} (hA : A ∈ C) (n : ℤ) :
    K.Free C A.1 (A.2.1 + n * K.ℓ A.1) ∧ K.Free C A.1 (A.2.2 + n * K.ℓ A.1) := by
  have SA := h.short A hA
  have l2 := K.two_pi_le A.1
  have pp := pi_pos
  constructor <;> rintro B hB ⟨e, m, m1, m2⟩
  all_goals
    have SB := h.short B hB
    rw [← e] at SB
    have lab : A.2.1 < A.2.2 := SA.lt
    have len : A.2.2 - A.2.1 < π := SA.len
    by_cases ne : A = B
    · subst ne
      have hl : 0 < K.ℓ A.1 := K.ℓ_pos _
      have u : (m:ℝ) < n + 1 := by by_contra c; push_neg at c; nlinarith
      have w : (n:ℝ) - 1 < m := by by_contra c; push_neg at c; nlinarith
      have u' : m < n + 1 := by exact_mod_cast u
      have w' : n - 1 < m := by exact_mod_cast w
      have : m = n := by omega
      subst this; linarith
  all_goals
    refine ?_
  -- another arc: the two translates have common interior points
  · have key := h.apart A hA B hB ne e (m - n)
    have : ((m - n : ℤ) : ℝ) * K.ℓ A.1 = m * K.ℓ A.1 - n * K.ℓ A.1 := by push_cast; ring
    obtain ⟨x, x1, x2⟩ := exists_between (show max A.2.1 (B.2.1 + (m - n : ℤ) * K.ℓ A.1) < min A.2.2 (B.2.2 + (m - n : ℤ) * K.ℓ A.1) from
      max_lt (lt_min lab (by rw [this]; linarith)) (lt_min (by rw [this]; linarith) (by rw [this]; linarith [SB.lt])))
    rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
    exact key x x1.1 x2.1 x1.2 x2.2
  · have key := h.apart A hA B hB ne e (m - n)
    have : ((m - n : ℤ) : ℝ) * K.ℓ A.1 = m * K.ℓ A.1 - n * K.ℓ A.1 := by push_cast; ring
    obtain ⟨x, x1, x2⟩ := exists_between (show max A.2.1 (B.2.1 + (m - n : ℤ) * K.ℓ A.1) < min A.2.2 (B.2.2 + (m - n : ℤ) * K.ℓ A.1) from
      max_lt (lt_min lab (by rw [this]; linarith)) (lt_min (by rw [this]; linarith) (by rw [this]; linarith [SB.lt])))
    rw [max_lt_iff] at x1; rw [lt_min_iff] at x2
    exact key x x1.1 x2.1 x1.2 x2.2

/-- what the intervals of a division look like -/
def Division.Good (D : K.Division) (C : Finset (Seg ι)) (ε : ℝ) : Prop :=
  ∀ i k, k < D.n i → K.Free C i (D.s i k) ∧ D.s i k < D.s i (k+1) ∧
    (D.arc i k = true → ∃ A ∈ C, K.Copy A i (D.s i k) (D.s i (k+1))) ∧
    (D.arc i k = false → D.s i (k+1) - D.s i k ≤ ε ∧ ∀ x ∈ Icc (D.s i k) (D.s i (k+1)), K.Free C i x)

/-- one component -/
theorem exists_points (h : K.Choice v C) (i : ι) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ n : ℕ, ∃ s : ℕ → ℝ, ∃ arc : ℕ → Bool, Monotone s ∧ s n = s 0 + K.ℓ i ∧
      ∀ k < n, K.Free C i (s k) ∧ s k < s (k+1) ∧ (arc k = true → ∃ A ∈ C, K.Copy A i (s k) (s (k+1))) ∧
        (arc k = false → s (k+1) - s k ≤ ε ∧ ∀ x ∈ Icc (s k) (s (k+1)), K.Free C i x) := by
  classical
  have l0 := K.ℓ_pos i
  -- a free starting point
  obtain ⟨s0, hs0⟩ : ∃ s0, K.Free C i s0 := by
    by_cases ex : ∃ A ∈ C, A.1 = i
    · obtain ⟨A, hA, e⟩ := ex
      exact ⟨A.2.1, by simpa [e] using (free_ends h hA 0).1⟩
    · exact ⟨0, fun A hA ⟨e, _⟩ => ex ⟨A, hA, e.symm⟩⟩
  have shift : ∀ x (m : ℤ), K.Free C i x → K.Free C i (x + m * K.ℓ i) := fun x m hx A hA ⟨e, k, k1, k2⟩ =>
    hx A hA ⟨e, k - m, by push_cast; linarith, by push_cast; linarith⟩
  have s1 : K.Free C i (s0 + K.ℓ i) := by simpa using shift s0 1 hs0
  obtain ⟨N, hN⟩ := exists_nat_gt (K.ℓ i / ε)
  have N0 : (0:ℝ) < N := lt_trans (div_pos l0 ε0) hN
  have step : K.ℓ i / N < ε := by
    rw [div_lt_iff₀ N0]; rw [div_lt_iff₀ ε0] at hN; linarith
  -- ends of translates of arcs that lie in the period
  set I : Set ℝ := Icc s0 (s0 + K.ℓ i) with hI
  set E : Set ℝ := {x | x ∈ I ∧ ∃ A ∈ C, A.1 = i ∧ ∃ m : ℤ, x = A.2.1 + m * K.ℓ i ∨ x = A.2.2 + m * K.ℓ i} with hE
  have Efin : E.Finite := by
    have : E ⊆ ⋃ A ∈ (C : Set (Seg ι)), ((fun m : ℤ => A.2.1 + m * K.ℓ i) '' {m : ℤ | A.2.1 + m * K.ℓ i ∈ I}
        ∪ (fun m : ℤ => A.2.2 + m * K.ℓ i) '' {m : ℤ | A.2.2 + m * K.ℓ i ∈ I}) := by
      rintro x ⟨hx, A, hA, -, m, e | e⟩
      · exact mem_iUnion₂.2 ⟨A, hA, Or.inl ⟨m, by simpa [← e] using hx, e.symm⟩⟩
      · exact mem_iUnion₂.2 ⟨A, hA, Or.inr ⟨m, by simpa [← e] using hx, e.symm⟩⟩
    refine (C.finite_toSet.biUnion fun A _ => ?_).subset this
    have f : ∀ a : ℝ, {m : ℤ | a + m * K.ℓ i ∈ I}.Finite := fun a => by
      refine (Set.finite_Icc ⌈(s0 - a) / K.ℓ i⌉ ⌊(s0 + K.ℓ i - a) / K.ℓ i⌋).subset fun m hm => ?_
      constructor
      · rw [Int.ceil_le, div_le_iff₀ l0]; linarith [hm.1]
      · rw [Int.le_floor, le_div_iff₀ l0]; linarith [hm.2]
    exact ((f _).image _).union ((f _).image _)
  set G : Set ℝ := {x | x ∈ I ∧ K.Free C i x ∧ ∃ k : ℕ, k ≤ N ∧ x = s0 + k * (K.ℓ i / N)} with hG
  have Gfin : G.Finite := by
    refine ((Set.finite_Iic N).image fun k : ℕ => s0 + k * (K.ℓ i / N)).subset ?_
    rintro x ⟨-, -, k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  set T : Finset ℝ := Efin.toFinset ∪ Gfin.toFinset ∪ {s0, s0 + K.ℓ i} with hT
  have memT : ∀ x, x ∈ T ↔ x ∈ E ∨ x ∈ G ∨ x = s0 ∨ x = s0 + K.ℓ i := fun x => by
    simp [hT]; tauto
  have inI : ∀ x ∈ T, x ∈ I := by
    intro x hx
    rcases (memT x).1 hx with h | h | h | h
    · exact h.1
    · exact h.1
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · rw [h]; exact ⟨by linarith, le_rfl⟩
  have freeT : ∀ x ∈ T, K.Free C i x := by
    intro x hx
    rcases (memT x).1 hx with hh | hh | hh | hh
    · obtain ⟨-, A, hA, e, m, he | he⟩ := hh
      · rw [he, ← e]; exact (free_ends h hA m).1
      · rw [he, ← e]; exact (free_ends h hA m).2
    · exact hh.2.1
    · rw [hh]; exact hs0
    · rw [hh]; exact s1
  have s0T : s0 ∈ T := (memT _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have s1T : s0 + K.ℓ i ∈ T := (memT _).2 (Or.inr (Or.inr (Or.inr rfl)))
  have card : 1 < T.card := Finset.one_lt_card.2 ⟨s0, s0T, _, s1T, by linarith⟩
  set n := T.card - 1 with hn
  have cardn : T.card = n + 1 := by omega
  set e := T.orderEmbOfFin cardn with he
  set s : ℕ → ℝ := fun k => e ⟨min k n, by omega⟩ with hs
  have smem : ∀ k, s k ∈ T := fun k => T.orderEmbOfFin_mem _ _
  have mono : Monotone s := fun a b ab => e.monotone (by
    change min a n ≤ min b n; omega)
  have s_first : s 0 = s0 := by
    have a : s 0 = T.min' ⟨s0, s0T⟩ := by
      have := T.orderEmbOfFin_zero cardn (by omega)
      simpa [hs, he] using this
    rw [a]
    exact le_antisymm (T.min'_le _ s0T) (T.le_min' _ _ fun x hx => (inI x hx).1)
  have s_last : s n = s0 + K.ℓ i := by
    have a : s n = T.max' ⟨s0, s0T⟩ := by
      have := T.orderEmbOfFin_last cardn (by omega)
      simpa [hs, he] using this
    rw [a]
    exact le_antisymm (T.max'_le _ _ fun x hx => (inI x hx).2) (T.le_max' _ s1T)
  -- no point of `T` lies strictly between consecutive ones
  have gap : ∀ k < n, ∀ x ∈ T, s k < x → x < s (k+1) → False := by
    intro k hk x hx a b
    have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, hj⟩ := this
    have j1 : (⟨min k n, by omega⟩ : Fin (n+1)) < j := e.lt_iff_lt.1 (hj ▸ a)
    have j2 : j < (⟨min (k+1) n, by omega⟩ : Fin (n+1)) := e.lt_iff_lt.1 (hj ▸ b)
    rw [Fin.lt_def] at j1 j2; simp at j1 j2; omega
  have strict : ∀ k < n, s k < s (k+1) := fun k hk => e.strictMono (by
    rw [Fin.lt_def]; simp; omega)
  -- an arc that contains a point of an interval contains the whole interval
  have inside : ∀ k < n, ∀ x, s k < x → x < s (k+1) → ¬K.Free C i x →
      ∃ A ∈ C, K.Copy A i (s k) (s (k+1)) := by
    intro k hk x xa xb nf
    unfold Free at nf
    push_neg at nf
    obtain ⟨A, hA, ei, m, m1, m2⟩ := nf
    have SA := h.short A hA
    set a := A.2.1 + m * K.ℓ i with ha
    set b := A.2.2 + m * K.ℓ i with hb
    have fa : K.Free C i a := by rw [ha, ei]; exact (free_ends h hA m).1
    have fb : K.Free C i b := by rw [hb, ei]; exact (free_ends h hA m).2
    have Ik := inI _ (smem k)
    have Ik1 := inI _ (smem (k+1))
    -- the ends `s0` and `s0 + ℓ` are free, so the arc lies in the period
    have copy : A.1 = i := ei.symm
    have ain : s0 ≤ a := by
      by_contra c; push_neg at c
      exact hs0 A hA ⟨ei, m, c, lt_of_le_of_lt Ik.1 (xa.trans m2)⟩
    have bin : b ≤ s0 + K.ℓ i := by
      by_contra c; push_neg at c
      exact s1 A hA ⟨ei, m, lt_of_lt_of_le (m1.trans xb) Ik1.2, c⟩
    have ab : a < b := by rw [ha, hb]; linarith [SA.lt]
    have aT : a ∈ T := (memT _).2 (Or.inl ⟨⟨ain, ab.le.trans bin⟩, A, hA, copy, m, Or.inl ha⟩)
    have bT : b ∈ T := (memT _).2 (Or.inl ⟨⟨ain.trans ab.le, bin⟩, A, hA, copy, m, Or.inr hb⟩)
    have ka : a ≤ s k := by
      by_contra c; push_neg at c
      exact gap k hk a aT c (m1.trans xb)
    have kb : s (k+1) ≤ b := by
      by_contra c; push_neg at c
      exact gap k hk b bT (xa.trans m2) c
    have ska : s k = a := by
      refine le_antisymm (not_lt.1 fun c => ?_) ka
      exact freeT _ (smem k) A hA ⟨ei, m, c, xa.trans m2⟩
    have skb : s (k+1) = b := by
      refine le_antisymm kb (not_lt.1 fun c => ?_)
      exact freeT _ (smem (k+1)) A hA ⟨ei, m, m1.trans xb, c⟩
    exact ⟨A, hA, ei, m, ska, skb⟩
  refine ⟨n, s, fun k => decide (∃ A ∈ C, K.Copy A i (s k) (s (k+1))), mono, by rw [s_first, s_last],
    fun k hk => ⟨freeT _ (smem k), strict k hk, fun t => by simpa using t, fun f => ?_⟩⟩
  have f' : ¬∃ A ∈ C, K.Copy A i (s k) (s (k+1)) := by simpa using f
  have free : ∀ x ∈ Icc (s k) (s (k+1)), K.Free C i x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with e1 | e1
    · rw [← e1]; exact freeT _ (smem k)
    rcases eq_or_lt_of_le hx.2 with e2 | e2
    · rw [e2]; exact freeT _ (smem (k+1))
    by_contra nf
    exact f' (inside k hk x e1 e2 nf)
  refine ⟨?_, free⟩
  by_contra big
  push_neg at big
  -- a grid point lies strictly between
  have big' : K.ℓ i / N < s (k+1) - s k := step.trans big
  set δ := K.ℓ i / N with hδ
  have δ0 : 0 < δ := div_pos l0 N0
  set j : ℕ := ⌊(s k - s0) / δ⌋₊ + 1 with hj
  have sk0 := (inI _ (smem k)).1
  have low : s k < s0 + j * δ := by
    have := Nat.lt_floor_add_one ((s k - s0) / δ)
    rw [div_lt_iff₀ δ0] at this
    rw [hj]; push_cast; linarith
  have high : s0 + j * δ < s (k+1) := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 sk0) δ0.le)
    rw [le_div_iff₀ δ0] at this
    rw [hj]; push_cast; linarith
  have gj : s0 + j * δ ∈ Icc (s k) (s (k+1)) := ⟨low.le, high.le⟩
  have jN : j ≤ N := by
    have a : s0 + j * δ < s0 + N * δ := by
      have : (N:ℝ) * δ = K.ℓ i := by rw [hδ]; field_simp
      rw [this]; exact high.trans_le (inI _ (smem (k+1))).2
    have : (j:ℝ) * δ < N * δ := by linarith
    have := lt_of_mul_lt_mul_right this δ0.le
    exact_mod_cast this.le
  have gT : s0 + j * δ ∈ T := (memT _).2 (Or.inr (Or.inl
    ⟨⟨(inI _ (smem k)).1.trans low.le, high.le.trans (inI _ (smem (k+1))).2⟩, free _ gj, j, jN, rfl⟩))
  exact gap k hk _ gT low high

/-- **The division exists.** Its intervals are the chosen arcs and intervals of length at most `ε` that avoid them. -/
theorem exists_division (h : K.Choice v C) (ε : ℝ) (ε0 : 0 < ε) : ∃ D : K.Division, D.Good C ε := by
  choose n s arc mono closed good using fun i => exists_points h i ε ε0
  exact ⟨⟨n, s, mono, closed, arc⟩, fun i k hk => good i k hk⟩
end ThickLink
end Ropelength
