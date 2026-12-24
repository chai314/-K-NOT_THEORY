/- The track of a component of a thick link, from a division. -/
import Ropelength.Assemble
import Ropelength.Divide
import Ropelength.Framing
set_option linter.unusedSectionVars false
open Real Set Filter MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Topology

namespace Ropelength

section
variable {e1 e2 v : E3}
theorem Frame.expand (F : Frame e1 e2 v) (x : E3) : x = pt e1 e2 v (proj e1 e2 x) ⟪x, v⟫ := by
  have on : Orthonormal ℝ ![e1, e2, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o12
    have hv1 : ⟪v, e1⟫ = 0 := by rw [real_inner_comm]; exact F.o1v
    have hv2 : ⟪v, e2⟫ = 0 := by rw [real_inner_comm]; exact F.o2v
    fin_cases i <;> fin_cases j <;> simp [F.n1, F.n2, F.nv, F.o12, F.o1v, F.o2v, h21, hv1, hv2]
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  set b := (basisOfOrthonormalOfCardEqFinrank on card).toOrthonormalBasis (by simpa using on) with hb
  have bv : ∀ i, b i = ![e1, e2, v] i := fun i => by simp [hb]
  have P := b.sum_repr' x
  simp only [Fin.sum_univ_three, bv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at P
  conv_lhs => rw [← P]
  unfold pt proj
  rw [real_inner_comm x v]; simp

theorem Frame.proj_v (F : Frame e1 e2 v) : proj e1 e2 v = 0 := by unfold proj; rw [F.o1v, F.o2v]; simp
theorem proj_sub (x y : E3) : proj e1 e2 (x - y) = proj e1 e2 x - proj e1 e2 y := by
  unfold proj; rw [inner_sub_right, inner_sub_right]; push_cast; ring
theorem proj_smul (r : ℝ) (x : E3) : proj e1 e2 (r • x) = r * proj e1 e2 x := by
  unfold proj; rw [real_inner_smul_right, real_inner_smul_right]; push_cast; ring

/-- points with the same shadow differ by a multiple of `v` -/
theorem Frame.vertical (F : Frame e1 e2 v) {x y : E3} (h : proj e1 e2 x = proj e1 e2 y) : y - x = (⟪y, v⟫ - ⟪x, v⟫) • v := by
  have a := F.expand (y - x)
  rw [proj_sub, h, sub_self, inner_sub_left] at a
  rw [a]; simp [pt]

theorem proj_cont {h : ℝ → E3} (ch : Continuous h) : Continuous fun x => proj e1 e2 (h x) := by
  unfold proj
  exact (Complex.continuous_ofReal.comp (continuous_const.inner ch)).add
    ((Complex.continuous_ofReal.comp (continuous_const.inner ch)).mul continuous_const)

theorem proj_deriv {h : ℝ → E3} {h' : E3} {x : ℝ} (d : HasDerivAt h h' x) : HasDerivAt (fun x => proj e1 e2 (h x)) (proj e1 e2 h') x := by
  have a : ∀ e : E3, HasDerivAt (fun y => ((⟪e, h y⟫ : ℝ) : ℂ)) ((⟪e, h'⟫ : ℝ) : ℂ) x := fun e => by
    have := (hasDerivAt_const x e).inner ℝ d
    simpa using this.ofReal_comp
  exact (a e1).add ((a e2).mul_const Complex.I)
end

theorem dir_arg (z : ℂ) (h : z ≠ 0) : (‖z‖ : ℝ) * dir (z.arg / π) = z := by
  unfold dir
  rw [mul_div_cancel₀ _ pi_ne_zero]; exact Complex.norm_mul_exp_arg_mul_I z

theorem dir_eq {a b : ℝ} (h : dir a = dir b) : ∃ m : ℤ, a = b + 2 * m := by
  unfold dir at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have : ((π * a : ℝ):ℂ) = ((π * b + m * (2 * π) : ℝ):ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hm]; push_cast; ring
  have := Complex.ofReal_injective this
  have p := pi_ne_zero
  apply mul_left_cancel₀ p; linarith

theorem dir_even (a : ℝ) (m : ℤ) : dir (a + 2 * m) = dir a := by rw [dir_add, dir_two, mul_one]

namespace ThickLink
variable {n : ℕ} {K : ThickLink E3 (Fin n)}

/-- a direction of view without tangents, tangential double points and triple points -/
structure View (K : ThickLink E3 (Fin n)) (e1 e2 v : E3) : Prop where
  C2 : ∀ i, ContDiff ℝ 1 (K.T i)
  F : Frame e1 e2 v
  gen : K.Generic v
  trip : ∀ i j k s t u (a b : ℝ), a ≠ 0 → b ≠ 0 → K.γ j t - K.γ i s = a • v → K.γ k u - K.γ i s = b • v →
    ¬LinearIndependent ℝ ![K.T j t, K.T k u, v]

section
variable {e1 e2 v : E3} (V : K.View e1 e2 v)
include V
theorem View.nt (i s) : proj e1 e2 (K.T i s) ≠ 0 := fun e => by
  have a := V.F.expand (K.T i s)
  have b := V.F.norm_proj (K.T i s) (K.unit i s)
  rw [e, norm_zero] at b
  have c : K.T i s = ⟪K.T i s, v⟫ • v := by
    conv_lhs => rw [a, e]
    simp [pt]
  refine V.gen.not_tangent i s ⟪K.T i s, v⟫ ?_
  conv_rhs => rw [c]
  rw [smul_smul, show ⟪⟪K.T i s, v⟫ • v, v⟫ = ⟪K.T i s, v⟫ by rw [← c]]
  rw [show ⟪K.T i s, v⟫ * ⟪K.T i s, v⟫ = 1 by nlinarith, one_smul]

/-- at most two points of the link lie on one vertical line -/
theorem View.no3 {i j k : Fin n} {s t u : ℝ} (h1 : proj e1 e2 (K.γ i s) = proj e1 e2 (K.γ j t)) (h2 : proj e1 e2 (K.γ i s) = proj e1 e2 (K.γ k u))
    (n1 : K.γ i s ≠ K.γ j t) (n2 : K.γ i s ≠ K.γ k u) (n3 : K.γ j t ≠ K.γ k u) : False := by
  have key : ∀ {x y : E3}, proj e1 e2 x = proj e1 e2 y → x ≠ y → ⟪y, v⟫ - ⟪x, v⟫ ≠ 0 := fun h n e => by
    have := V.F.vertical h; rw [e, zero_smul] at this; exact n (sub_eq_zero.1 this).symm
  exact V.trip i j k s t u _ _ (key h1 n1) (key h2 n2) (V.F.vertical h1) (V.F.vertical h2)
    (V.gen.transverse j k t u _ (key (h1.symm.trans h2) n3) (V.F.vertical (h1.symm.trans h2)))
end

/-! ### The division over the integers -/
section
variable (D : K.Division) (i : Fin n)
def idx (k : ℤ) : ℕ := (k % (D.n i : ℤ)).toNat
/-- division points, continued periodically -/
noncomputable def sz (k : ℤ) : ℝ := D.s i (idx D i k) + (k / (D.n i : ℤ) : ℤ) * K.ℓ i
def az (k : ℤ) : Bool := D.arc i (idx D i k)

variable {D i} (hn : 0 < D.n i)
include hn
theorem idx_lt (k : ℤ) : idx D i k < D.n i := by
  have a := Int.emod_nonneg k (show (D.n i : ℤ) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos k (show 0 < (D.n i : ℤ) by omega)
  unfold idx; omega

theorem sz_succ (k : ℤ) : sz D i (k+1) = D.s i (idx D i k + 1) + (k / (D.n i : ℤ) : ℤ) * K.ℓ i := by
  have p : 0 < (D.n i : ℤ) := by omega
  have a := Int.emod_nonneg k p.ne'
  have b := Int.emod_lt_of_pos k p
  have e := Int.emod_add_mul_ediv k (D.n i)
  set r := k % (D.n i : ℤ) with hr
  set d := k / (D.n i : ℤ) with hd
  have I : idx D i k = r.toNat := rfl
  unfold sz
  by_cases c : r + 1 < D.n i
  · have h := (Int.ediv_emod_unique p).2 (show (r+1) + (D.n i : ℤ) * d = k + 1 ∧ 0 ≤ r+1 ∧ r+1 < D.n i from ⟨by linarith, by omega, c⟩)
    have I' : idx D i (k+1) = r.toNat + 1 := by unfold idx; rw [h.2]; omega
    rw [h.1, I', I]
  · have h := (Int.ediv_emod_unique p).2 (show 0 + (D.n i : ℤ) * (d+1) = k + 1 ∧ (0:ℤ) ≤ 0 ∧ (0:ℤ) < D.n i from
      ⟨by rw [← e, show r = D.n i - 1 by omega]; ring, le_rfl, p⟩)
    have I' : idx D i (k+1) = 0 := by unfold idx; rw [h.2]; rfl
    have I2 : r.toNat + 1 = D.n i := by omega
    rw [h.1, I', I, I2, D.closed i]; push_cast; ring

theorem idx_per (k : ℤ) : idx D i (k + D.n i) = idx D i k := by unfold idx; rw [Int.add_emod_right]
theorem sz_per (k : ℤ) : sz D i (k + D.n i) = sz D i k + K.ℓ i := by
  unfold sz; rw [idx_per hn, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]; push_cast; ring
theorem az_per (k : ℤ) : az D i (k + D.n i) = az D i k := by unfold az; rw [idx_per hn]

theorem sz_nat {k : ℕ} (h : k ≤ D.n i) : sz D i k = D.s i k := by
  rcases h.lt_or_eq with l | e
  · unfold sz idx
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]; simp
  · unfold sz idx
    rw [e, Int.ediv_self (by omega), Int.emod_self, D.closed i]; simp
theorem az_nat {k : ℕ} (h : k < D.n i) : az D i k = D.arc i k := by
  unfold az idx; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
end

section
variable {D : K.Division} {C : Finset (Seg (Fin n))} {ε : ℝ} (G : D.Good C ε) {i : Fin n} (hn : 0 < D.n i)

theorem free_shift {i : Fin n} {x : ℝ} (m : ℤ) (h : K.Free C i x) : K.Free C i (x + m * K.ℓ i) := fun A hA ⟨e, k, k1, k2⟩ =>
  h A hA ⟨e, k - m, by push_cast; linarith, by push_cast; linarith⟩

include G hn
theorem sz_lt (k : ℤ) : sz D i k < sz D i (k+1) := by
  rw [sz_succ hn]; unfold sz
  have := (G i _ (idx_lt hn k)).2.1
  linarith
theorem sz_free (k : ℤ) : K.Free C i (sz D i k) := free_shift _ (G i _ (idx_lt hn k)).1
theorem az_arc {k : ℤ} (h : az D i k = true) : ∃ A ∈ C, K.Copy A i (sz D i k) (sz D i (k+1)) := by
  obtain ⟨A, hA, e, m, a, b⟩ := (G i _ (idx_lt hn k)).2.2.1 h
  refine ⟨A, hA, e, m + k / (D.n i : ℤ), ?_, ?_⟩
  · unfold sz; rw [a]; push_cast; ring
  · rw [sz_succ hn, b]; push_cast; ring
theorem az_free {k : ℤ} (h : az D i k = false) : sz D i (k+1) - sz D i k ≤ ε ∧ ∀ x ∈ Icc (sz D i k) (sz D i (k+1)), K.Free C i x := by
  obtain ⟨a, b⟩ := (G i _ (idx_lt hn k)).2.2.2 h
  rw [sz_succ hn]
  constructor
  · unfold sz; linarith
  · intro x hx
    unfold sz at hx
    have := free_shift (k / (D.n i : ℤ)) (b (x - (k / (D.n i : ℤ) : ℤ) * K.ℓ i) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    simpa using this
theorem az_short {v : E3} (h : K.Choice v C) {k : ℤ} (a : az D i k = true) : K.IsShort v i (sz D i k) (sz D i (k+1)) := by
  obtain ⟨A, hA, e, m, a, b⟩ := az_arc G hn a
  subst e
  rw [a, b]; exact (h.short A hA).shift m

theorem sz_mono : StrictMono (sz D i) := strictMono_int_of_lt_succ (sz_lt G hn)

theorem sz_mul (k m : ℤ) : sz D i (k + m * D.n i) = sz D i k + m * K.ℓ i := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [show k + ((m:ℤ)+1) * D.n i = k + m * D.n i + D.n i by ring, sz_per hn, ih]; push_cast; ring
  | pred m ih =>
    have := sz_per hn (k + (-(m:ℤ)-1) * D.n i)
    rw [show k + (-(m:ℤ)-1) * D.n i + D.n i = k + -m * D.n i by ring, ih] at this
    push_cast at this ⊢; linarith
theorem az_mul (k m : ℤ) : az D i (k + m * D.n i) = az D i k :=
  (show Function.Periodic (az D i) (D.n i) from az_per hn).int_mul m k

/-- every parameter lies in an interval -/
theorem sz_cover (p : ℝ) : ∃ k, sz D i k ≤ p ∧ p < sz D i (k+1) := by
  have l := K.ℓ_pos i
  obtain ⟨m, hm⟩ := exists_int_lt ((p - sz D i 0) / K.ℓ i)
  obtain ⟨M, hM⟩ := exists_int_gt ((p - sz D i 0) / K.ℓ i)
  rw [lt_div_iff₀ l] at hm
  rw [div_lt_iff₀ l] at hM
  have a := sz_mul G hn 0 m
  have b := sz_mul G hn 0 M
  obtain ⟨k, hk, mx⟩ := Int.exists_greatest_of_bdd (P := fun k => sz D i k ≤ p)
    ⟨0 + M * D.n i, fun z hz => by
      by_contra c; push_neg at c
      have := sz_mono G hn c; linarith⟩ ⟨0 + m * D.n i, by linarith⟩
  refine ⟨k, hk, ?_⟩
  by_contra c; push_neg at c
  have := mx (k+1) c; omega

/-- every chosen arc is an interval of the division -/
theorem arc_appears {v : E3} (h : K.Choice v C) {A : Seg (Fin n)} (hA : A ∈ C) (e : i = A.1) (m : ℤ) :
    ∃ k, az D i k = true ∧ sz D i k = A.2.1 + m * K.ℓ i ∧ sz D i (k+1) = A.2.2 + m * K.ℓ i := by
  have SA := h.short A hA
  have lt := SA.lt
  have len := SA.len
  have l2 := K.two_pi_le i
  have pp := pi_pos
  set p := (A.2.1 + A.2.2)/2 + m * K.ℓ i with hp
  obtain ⟨k, k1, k2⟩ := sz_cover G hn p
  have nf : ¬K.Free C i p := fun f => f A hA ⟨e, m, by rw [hp]; linarith, by rw [hp]; linarith⟩
  have ak : az D i k = true := by
    by_contra c
    exact nf ((az_free G hn (by simpa using c)).2 p ⟨k1, k2.le⟩)
  obtain ⟨B, hB, e', m', b1, b2⟩ := az_arc G hn ak
  have k1' : sz D i k < p := lt_of_le_of_ne k1 fun h => nf (h ▸ sz_free G hn k)
  have AB : A = B := by
    by_contra ne
    subst e
    refine h.apart A hA B hB ne e' (m' - m) (p - m * K.ℓ A.1) ?_ ?_ ?_ ?_
    · rw [hp]; linarith
    · rw [hp]; linarith
    · push_cast; linarith
    · push_cast; linarith
  subst AB
  have : m' = m := by
    have u : (m':ℝ) < m + 1 := by by_contra c; push_neg at c; nlinarith
    have w : (m:ℝ) - 1 < m' := by by_contra c; push_neg at c; nlinarith
    have u' : m' < m + 1 := by exact_mod_cast u
    have w' : m - 1 < m' := by exact_mod_cast w
    omega
  subst this
  exact ⟨k, ak, b1, b2⟩
end

/-! ### The track -/
section
variable (K) (e1 e2 : E3)
noncomputable def uu (i : Fin n) (x : ℝ) : ℂ := proj e1 e2 (K.T i x)
noncomputable def om (i : Fin n) (x : ℝ) : ℝ := turnRate (proj e1 e2 (K.T i x)) (proj e1 e2 (deriv (K.T i) x)) / π
noncomputable def th (i : Fin n) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, om K e1 e2 i y
variable (D : K.Division)
noncomputable def dz' (i : Fin n) (k : ℤ) : ℝ := (uu K e1 e2 i (sz D i k)).arg / π
noncomputable def tz (i : Fin n) (k : ℤ) : ℝ := if az D i k then (uu K e1 e2 i (sz D i (k+1)) / uu K e1 e2 i (sz D i k)).arg / π
  else th K e1 e2 i (sz D i (k+1)) - th K e1 e2 i (sz D i k)
end

section
variable {e1 e2 v : E3} (V : K.View e1 e2 v) (i : Fin n)
include V
theorem View.cu : Continuous (uu K e1 e2 i) := proj_cont (K.cont i)
theorem View.com : Continuous (om K e1 e2 i) := by
  unfold om turnRate
  have a := V.cu i
  have b := proj_cont (e1 := e1) (e2 := e2) (V.C2 i).continuous_deriv_one
  exact ((Complex.continuous_im.comp ((Complex.continuous_conj.comp a).mul b)).div (a.norm.pow 2)
    fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (V.nt i x))).div_const _
theorem View.dth (x) : HasDerivAt (th K e1 e2 i) (om K e1 e2 i x) x :=
  integral_hasDerivAt_right ((V.com i).intervalIntegrable _ _) ((V.com i).stronglyMeasurableAtFilter _ _) (V.com i).continuousAt
theorem View.om_per (x) : om K e1 e2 i (x + K.ℓ i) = om K e1 e2 i x := by
  have p := K.T_periodic i
  have p' : deriv (K.T i) (x + K.ℓ i) = deriv (K.T i) x := by
    have h1 := ((V.C2 i).differentiable le_rfl (x + K.ℓ i)).hasDerivAt.comp_add_const x (K.ℓ i)
    have e : (fun y => K.T i (y + K.ℓ i)) = K.T i := funext p
    rw [e] at h1
    exact h1.unique ((V.C2 i).differentiable le_rfl x).hasDerivAt
  unfold om; rw [p x, p']
theorem View.th_per : ∃ c, ∀ x, th K e1 e2 i (x + K.ℓ i) = th K e1 e2 i x + c := by
  refine ⟨∫ y in (0:ℝ)..(K.ℓ i), om K e1 e2 i y, fun x => ?_⟩
  unfold th
  have ii := fun a b => (V.com i).intervalIntegrable (μ := volume) a b
  rw [← integral_add_adjacent_intervals (ii 0 x) (ii x (x + K.ℓ i))]
  congr 1
  have := (show Function.Periodic (om K e1 e2 i) (K.ℓ i) from V.om_per i).intervalIntegral_add_eq x 0
  rwa [zero_add] at this

/-- the direction turns with `th` -/
theorem View.turn {a b α : ℝ} (ab : a ≤ b) (h : uu K e1 e2 i a = (‖uu K e1 e2 i a‖ : ℝ) * dir α) :
    uu K e1 e2 i b = (‖uu K e1 e2 i b‖ : ℝ) * dir (α + (th K e1 e2 i b - th K e1 e2 i a)) := by
  have T := turning (uu K e1 e2 i) (fun x => proj e1 e2 (deriv (K.T i) x)) a b ab
    (fun x => proj_deriv ((V.C2 i).differentiable le_rfl x).hasDerivAt) (proj_cont (V.C2 i).continuous_deriv_one) (V.nt i)
  have ii := fun a b => (V.com i).intervalIntegrable (μ := volume) a b
  have e : th K e1 e2 i b - th K e1 e2 i a = (∫ x in a..b, turnRate (uu K e1 e2 i x) (proj e1 e2 (deriv (K.T i) x))) / π := by
    unfold th
    rw [integral_interval_sub_left (ii _ _) (ii _ _)]
    exact intervalIntegral.integral_div _ _
  rw [dir_add, e]
  have n0 : ((‖uu K e1 e2 i a‖ : ℝ):ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (V.nt i a)).ne'
  have d : dir ((∫ x in a..b, turnRate (uu K e1 e2 i x) (proj e1 e2 (deriv (K.T i) x))) / π)
      = Complex.exp ((∫ x in a..b, turnRate (uu K e1 e2 i x) (proj e1 e2 (deriv (K.T i) x)) : ℝ) * Complex.I) := by
    unfold dir; rw [mul_div_cancel₀ _ pi_ne_zero]
  rw [d]
  refine T.trans ?_
  rw [Complex.ofReal_div]
  calc _ = ((‖uu K e1 e2 i b‖ : ℝ):ℂ) / (‖uu K e1 e2 i a‖ : ℝ) *
        Complex.exp ((∫ x in a..b, turnRate (uu K e1 e2 i x) (proj e1 e2 (deriv (K.T i) x)) : ℝ) * Complex.I) * ((‖uu K e1 e2 i a‖ : ℝ) * dir α) := by rw [← h]
    _ = _ := by field_simp
end

section
variable {e1 e2 v : E3} (V : K.View e1 e2 v) {D : K.Division} {C : Finset (Seg (Fin n))} {ε : ℝ} (G : D.Good C ε) {i : Fin n} (hn : 0 < D.n i)

theorem two_dist {i : Fin n} {a b : ℝ} (h1 : a < b) (h2 : b < a + 2*π) : K.γ i a ≠ K.γ i b := fun e => by
  obtain ⟨-, m, hm⟩ := K.simple _ _ _ _ e
  have l := K.two_pi_le i
  have pp := pi_pos
  have u : (m:ℝ) < 1 := by by_contra c; push_neg at c; nlinarith
  have w : (0:ℝ) < m := by by_contra c; push_neg at c; nlinarith
  have u' : m < 1 := by exact_mod_cast u
  have w' : 0 < m := by exact_mod_cast w
  omega

theorem short_proj {i : Fin n} {a b : ℝ} (F : Frame e1 e2 v) (h : K.IsShort v i a b) : proj e1 e2 (K.γ i b) = proj e1 e2 (K.γ i a) := by
  obtain ⟨l, hl⟩ := h.vert
  have := congrArg (proj e1 e2) hl
  rw [proj_sub, proj_smul, F.proj_v, mul_zero] at this
  exact sub_eq_zero.1 this

include V G hn
theorem View.noadj (h : K.Choice v C) (k : ℤ) (a : az D i k = true) (b : az D i (k+1) = true) : False := by
  have A := az_short G hn h a
  have B := az_short G hn h b
  have pp := pi_pos
  exact V.no3 (i := i) (j := i) (k := i) (short_proj V.F A) (short_proj V.F B).symm
    (two_dist A.lt (by linarith [A.len])).symm (two_dist B.lt (by linarith [B.len]))
    (two_dist (A.lt.trans B.lt) (by linarith [A.len, B.len]))

theorem View.step (k : ℤ) : ∃ m : ℤ, dz' K e1 e2 D i k + tz K e1 e2 D i k = dz' K e1 e2 D i (k+1) + 2 * m := by
  apply dir_eq
  set a := sz D i k
  set b := sz D i (k+1)
  have ab : a ≤ b := (sz_lt G hn k).le
  have na := V.nt i a
  have nb := V.nt i b
  have Na : ((‖uu K e1 e2 i a‖ : ℝ):ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 na).ne'
  have Nb : ((‖uu K e1 e2 i b‖ : ℝ):ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 nb).ne'
  have ea := dir_arg _ na
  have eb := dir_arg _ nb
  apply mul_left_cancel₀ Nb
  unfold dz' tz
  change _ = (‖uu K e1 e2 i b‖ : ℝ) * dir ((proj e1 e2 (K.T i b)).arg / π)
  rw [show ((‖uu K e1 e2 i b‖ : ℝ):ℂ) * dir ((proj e1 e2 (K.T i b)).arg / π) = uu K e1 e2 i b from eb]
  split
  · have er := dir_arg (uu K e1 e2 i b / uu K e1 e2 i a) (div_ne_zero nb na)
    rw [norm_div, Complex.ofReal_div] at er
    have ea' : ((‖uu K e1 e2 i a‖ : ℝ):ℂ) * dir ((uu K e1 e2 i a).arg / π) = uu K e1 e2 i a := ea
    rw [dir_add]
    have nd : uu K e1 e2 i a ≠ 0 := na
    calc _ = ((‖uu K e1 e2 i a‖ : ℝ) * dir ((uu K e1 e2 i a).arg / π)) *
          ((‖uu K e1 e2 i b‖ : ℝ) / (‖uu K e1 e2 i a‖ : ℝ) * dir ((uu K e1 e2 i b / uu K e1 e2 i a).arg / π)) := by field_simp; rfl
      _ = _ := by rw [er, ea']; field_simp
  · exact (V.turn i ab ea.symm).symm

theorem View.tz_per (k : ℤ) : tz K e1 e2 D i (k + D.n i) = tz K e1 e2 D i k := by
  obtain ⟨c, hc⟩ := V.th_per i
  have t := K.T_periodic i
  unfold tz
  rw [az_per hn, show k + D.n i + 1 = k + 1 + D.n i by ring, sz_per hn, sz_per hn, hc, hc]
  unfold uu; rw [t, t]; split <;> ring
theorem View.dz_per (k : ℤ) : dz' K e1 e2 D i (k + D.n i) = dz' K e1 e2 D i k := by
  unfold dz' uu; rw [sz_per hn, K.T_periodic i]

theorem View.exists_dir : ∃ θ : ℤ → ℝ, (∀ k, θ (k+1) = θ k + tz K e1 e2 D i k) ∧ (∃ w : ℤ, ∀ k, θ (k + D.n i) = θ k + 2 * w) ∧
    ∀ k, ∃ m : ℤ, θ k = dz' K e1 e2 D i k + 2 * m := by
  choose m hm using V.step G hn
  obtain ⟨U, hU⟩ := exists_sum m
  have per : ∀ k, m (k + D.n i) = m k := fun k => by
    have a := hm (k + D.n i)
    rw [V.dz_per G hn, V.tz_per G hn, show k + D.n i + 1 = k + 1 + D.n i by ring, V.dz_per G hn, hm k] at a
    have : ((m k : ℤ):ℝ) = m (k + D.n i) := by linarith
    exact_mod_cast this.symm
  refine ⟨fun k => dz' K e1 e2 D i k + 2 * U k, fun k => ?_, ⟨U (D.n i) - U 0, fun k => ?_⟩, fun k => ⟨U k, rfl⟩⟩
  · beta_reduce; rw [hU]; push_cast; linarith [hm k]
  · have := sum_periodic hU (D.n i) per k
    beta_reduce
    rw [V.dz_per G hn, ← this]; push_cast; ring

variable {q M : ℝ}
/-- the track of component `i` -/
theorem View.exists_track (h : K.Choice v C) (hM : ∀ x, 1 + |om K e1 e2 i x| ≤ M * ‖uu K e1 e2 i x‖)
    (hq : ∀ A ∈ C, |(uu K e1 e2 A.1 A.2.2 / uu K e1 e2 A.1 A.2.1).arg / π| ≤ 2 * q) :
    ∃ T : Track M q, T.N = D.n i ∧ T.ℓ = K.ℓ i ∧ T.S = sz D i ∧ T.A = az D i ∧ T.g = (fun x => proj e1 e2 (K.γ i x)) ∧
      T.f = (fun x => ⟪K.γ i x, v⟫) ∧ T.ϑ = th K e1 e2 i ∧ T.ω = om K e1 e2 i ∧ T.tt = tz K e1 e2 D i ∧ ∀ k, ∃ m : ℤ, T.θ k = dz' K e1 e2 D i k + 2 * m := by
  obtain ⟨θ, θ1, θ2, θ3⟩ := V.exists_dir G hn
  have df : ∀ x, HasDerivAt (fun x => ⟪K.γ i x, v⟫) ⟪K.T i x, v⟫ x := fun x => by
    simpa using (K.hasDeriv i x).inner ℝ (hasDerivAt_const x v)
  refine ⟨{ N := D.n i, N_pos := hn, ℓ := K.ℓ i, S := sz D i, A := az D i, S_lt := sz_lt G hn, S_per := sz_per hn, A_per := az_per hn
            noadj := V.noadj G hn h
            g := fun x => proj e1 e2 (K.γ i x), f := fun x => ⟪K.γ i x, v⟫, u := uu K e1 e2 i, f' := fun x => ⟪K.T i x, v⟫
            ϑ := th K e1 e2 i, ω := om K e1 e2 i, dg := fun x => proj_deriv (K.hasDeriv i x), df := df, dϑ := V.dth i
            cu := V.cu i, cf' := (K.cont i).inner continuous_const, cω := V.com i
            g_per := fun x => by rw [K.periodic i], f_per := fun x => by rw [K.periodic i], ϑ_per := V.th_per i
            θ := θ, tt := tz K e1 e2 D i, θ_succ := θ1, θ_per := θ2
            tt_free := fun k a => by unfold tz; simp [a]
            dir_free := fun k _ x hx => ?_
            u0 := fun x => norm_pos_iff.2 (V.nt i x)
            Mf := fun x => ?_, Mω := fun x => by linarith [hM x]
            arc_g := fun k a => short_proj V.F (az_short G hn h a)
            arc_f := fun k a x hx => ?_, arc_t := fun k a => ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, θ3⟩
  · refine V.turn i hx.1 ?_
    obtain ⟨m, hm⟩ := θ3 k
    rw [hm, dir_even]; exact (dir_arg _ (V.nt i _)).symm
  · have := abs_real_inner_le_norm (K.T i x) v
    rw [K.unit, V.F.nv, one_mul] at this
    linarith [hM x, abs_nonneg (om K e1 e2 i x)]
  · have S := az_short G hn h a
    have p := K.arc_up i _ _ x S.lt S.len hx
    rw [V.F.vertical (short_proj V.F S).symm, real_inner_smul_right] at p
    exact p
  · obtain ⟨A, hA, e, m, a1, a2⟩ := az_arc G hn a
    have p : ∀ x, uu K e1 e2 i (x + m * K.ℓ i) = uu K e1 e2 i x := fun x => by
      unfold uu; rw [(K.T_periodic i).int_mul m x]
    unfold tz; rw [if_pos a, a1, a2, p, p]
    subst e; exact hq A hA
end
end ThickLink
end Ropelength
