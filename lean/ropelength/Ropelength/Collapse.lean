import Ropelength.Published
open Real Set Filter MeasureTheory
open scoped Topology Pointwise
namespace Ropelength

/-- `g` is constant on a neighbourhood of `u` -/
def RestAt (g : ℝ → E3) (u : ℝ) : Prop := ∃ ε > 0, ∀ v ∈ Metric.ball u ε, g v = g u

/-- the points where `g` is not locally constant (the moving points) -/
def moveSet (g : ℝ → E3) : Set ℝ := {u | RestAt g u}ᶜ

/-- indicator of the moving points -/
noncomputable def moveInd (g : ℝ → E3) (u : ℝ) : ℝ := (moveSet g).indicator (fun _ => (1:ℝ)) u

/-- the parameter `τ x = ∫_0^x (moving indicator)` -/
noncomputable def tauF (g : ℝ → E3) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, moveInd g u

lemma isOpen_restSet (g : ℝ → E3) : IsOpen {u | RestAt g u} := by
  rw [isOpen_iff_forall_mem_open]
  rintro u ⟨ε, hε, h⟩
  refine ⟨Metric.ball u ε, fun v hv => ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
  have hv' : dist v u < ε := Metric.mem_ball.1 hv
  refine ⟨ε - dist v u, by linarith, fun w hw => ?_⟩
  have hw' : dist w v < ε - dist v u := Metric.mem_ball.1 hw
  have hwu : w ∈ Metric.ball u ε := by
    rw [Metric.mem_ball]
    linarith [dist_triangle w v u]
  rw [h w hwu, h v hv]

lemma measurableSet_moveSet (g : ℝ → E3) : MeasurableSet (moveSet g) :=
  (isOpen_restSet g).measurableSet.compl

lemma measurable_moveInd (g : ℝ → E3) : Measurable (moveInd g) :=
  measurable_const.indicator (measurableSet_moveSet g)

lemma moveInd_nonneg (g : ℝ → E3) (u : ℝ) : 0 ≤ moveInd g u := by
  unfold moveInd
  by_cases h : u ∈ moveSet g <;> simp [Set.indicator, h]

lemma intervalIntegrable_moveInd (g : ℝ → E3) (a b : ℝ) :
    IntervalIntegrable (moveInd g) volume a b := by
  refine intervalIntegrable_iff.2 ?_
  unfold moveInd
  exact ((integrableOn_const (by exact (measure_Ioc_lt_top).ne)).indicator (measurableSet_moveSet g))

lemma tauF_continuous (g : ℝ → E3) : Continuous (tauF g) :=
  intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_moveInd g a b) 0

lemma tauF_monotone (g : ℝ → E3) : Monotone (tauF g) := by
  intro x y hxy
  unfold tauF
  have h := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_moveInd g 0 x) (intervalIntegrable_moveInd g x y)
  have h2 : 0 ≤ ∫ u in x..y, moveInd g u :=
    intervalIntegral.integral_nonneg hxy (fun u _ => moveInd_nonneg g u)
  linarith

lemma restAt_add_period {g : ℝ → E3} {c : ℝ} (hc : Function.Periodic g c) {u : ℝ}
    (h : RestAt g u) : RestAt g (u + c) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun v hv => ?_⟩
  have hv2 := Metric.mem_ball.1 hv
  have hmem : v - c ∈ Metric.ball u ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [dist_eq_norm] at hv2
    convert hv2 using 2
    ring
  have e1 : g (v - c) = g v := by
    have := hc (v - c)
    rw [sub_add_cancel] at this
    exact this.symm
  rw [hc u, ← e1]
  exact h _ hmem

lemma restAt_shift_iff {g : ℝ → E3} {P : ℝ} (hper : Function.Periodic g P) (u : ℝ) :
    RestAt g (u + P) ↔ RestAt g u :=
  ⟨fun h => by simpa using restAt_add_period hper.neg h, restAt_add_period hper⟩

lemma moveInd_periodic {g : ℝ → E3} {P : ℝ} (hper : Function.Periodic g P) (u : ℝ) :
    moveInd g (u + P) = moveInd g u := by
  unfold moveInd moveSet
  by_cases h : RestAt g u
  · have h' := (restAt_shift_iff hper u).2 h
    simp [h, h']
  · have h' : ¬ RestAt g (u + P) := fun hh => h ((restAt_shift_iff hper u).1 hh)
    simp [h, h']

lemma tauF_add_period {g : ℝ → E3} {P : ℝ} (hper : Function.Periodic g P) (x : ℝ) :
    tauF g (x + P) = tauF g x + ∫ u in (0:ℝ)..P, moveInd g u := by
  have hM : Function.Periodic (moveInd g) P := fun u => moveInd_periodic hper u
  unfold tauF
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_moveInd g 0 x)
    (intervalIntegrable_moveInd g x (x + P))]
  congr 1
  have := hM.intervalIntegral_add_eq x 0
  simpa using this

lemma tauF_eq_of_const (g : ℝ → E3) {x y : ℝ} (hxy : x ≤ y) (h : ∀ w ∈ Icc x y, g w = g x) :
    tauF g x = tauF g y := by
  unfold tauF
  have hzero : ∫ u in x..y, moveInd g u = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_, intervalIntegral.integral_zero]
    filter_upwards [(Set.countable_singleton y).ae_notMem volume] with u hu hIoc
    rw [uIoc_of_le hxy] at hIoc
    have hne : u ≠ y := by simpa using hu
    have hu' : u ∈ Ioo x y := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne⟩
    have hr : RestAt g u := by
      refine ⟨min (u - x) (y - u), lt_min (by linarith [hu'.1]) (by linarith [hu'.2]),
        fun v hv => ?_⟩
      have hv2 : |v - u| < min (u - x) (y - u) := by
        simpa [Real.dist_eq] using Metric.mem_ball.1 hv
      rcases abs_lt.1 hv2 with ⟨h1, h2⟩
      have h3 := min_le_left (u - x) (y - u)
      have h4 := min_le_right (u - x) (y - u)
      rw [h v ⟨by linarith, by linarith⟩, h u ⟨hu'.1.le, hu'.2.le⟩]
    have hnot : u ∉ moveSet g := fun hh => hh hr
    show moveInd g u = 0
    unfold moveInd
    exact Set.indicator_of_notMem hnot _
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_moveInd g 0 x)
    (intervalIntegrable_moveInd g x y), hzero, add_zero]

/-! ### Piece machinery -/

lemma integral_moveInd_of_one {g : ℝ → E3} {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ w ∈ Ioo c d, moveInd g w = 1) : ∫ u in c..d, moveInd g u = d - c := by
  have hae : ∫ u in c..d, moveInd g u = ∫ u in c..d, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton d).ae_notMem volume] with u hu hIoc
    rw [uIoc_of_le hcd] at hIoc
    have hne : u ≠ d := by simpa using hu
    exact h u ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne⟩
  rw [hae]
  simp [hcd]

lemma tauF_sub (g : ℝ → E3) (a x : ℝ) :
    tauF g x = tauF g a + ∫ u in a..x, moveInd g u := by
  unfold tauF
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_moveInd g 0 a)
    (intervalIntegrable_moveInd g a x)]

noncomputable def ellF (g : ℝ → E3) (P : ℝ) : ℝ := ∫ u in (0:ℝ)..P, moveInd g u

lemma tauF_add_period' {g : ℝ → E3} {P : ℝ} (hper : Function.Periodic g P) (x : ℝ) :
    tauF g (x + P) = tauF g x + ellF g P :=
  tauF_add_period hper x

/-- a moving piece cannot meet a zero-integral interval -/
lemma pos_contra {g : ℝ → E3} {x y a b u : ℝ} (hI : ∫ t in x..y, moveInd g t = 0)
    (hxy : x ≤ y) (hxu : x < u) (huy : u < y) (hab : a < b) (hau : a ≤ u) (hub : u ≤ b)
    (hmov : ∀ w ∈ Ioo a b, moveInd g w = 1) : False := by
  have hδ : 0 < min (u - x) (y - u) := lt_min (by linarith) (by linarith)
  have hδ1 : min (u - x) (y - u) ≤ u - x := min_le_left _ _
  have hδ2 : min (u - x) (y - u) ≤ y - u := min_le_right _ _
  have hcd : max (u - min (u - x) (y - u)) a < min (u + min (u - x) (y - u)) b := by
    rcases max_cases (u - min (u - x) (y - u)) a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases min_cases (u + min (u - x) (y - u)) b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] <;> linarith
  have hint : 0 < ∫ t in max (u - min (u - x) (y - u)) a..min (u + min (u - x) (y - u)) b,
      moveInd g t := by
    rw [integral_moveInd_of_one hcd.le (fun w hw => hmov w
      ⟨lt_of_le_of_lt (le_max_right _ _) hw.1, lt_of_lt_of_le hw.2 (min_le_right _ _)⟩)]
    linarith
  have hmono := intervalIntegral.integral_mono_interval
    (le_trans (by linarith : x ≤ u - min (u - x) (y - u)) (le_max_left _ _))
    hcd.le ((min_le_left _ _).trans (by linarith))
    (ae_of_all _ (fun t => moveInd_nonneg g t)) (intervalIntegrable_moveInd g x y)
  linarith

lemma cover_piece (B : ℕ → ℝ) (K : ℕ) {v : ℝ} (h0 : B 0 ≤ v) (hK : v < B K) :
    ∃ j < K, B j ≤ v ∧ v < B (j+1) := by
  classical
  have hex : ∃ m, v < B m := ⟨K, hK⟩
  have hmin := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hmin
    linarith
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨j, ?_, ?_, ?_⟩
  · have := Nat.find_min' hex hK
    omega
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    push_neg at this
    exact this
  · rw [← hj]
    exact hmin

lemma floor_piece {P : ℝ} (hP : 0 < P) {B : ℕ → ℝ} {K : ℕ} (hBK : B K = B 0 + P) (u : ℝ) :
    ∃ n : ℤ, ∃ j < K, B j + n*P ≤ u ∧ u < B (j+1) + n*P := by
  have h1 : (⌊(u - B 0)/P⌋ : ℝ) ≤ (u - B 0)/P := Int.floor_le _
  have h2 : (u - B 0)/P < (⌊(u - B 0)/P⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hP] at h1
  rw [div_lt_iff₀ hP] at h2
  have h3 : ((⌊(u - B 0)/P⌋ : ℝ) + 1) * P = (⌊(u - B 0)/P⌋ : ℝ) * P + P := by ring
  rw [h3] at h2
  obtain ⟨j, hj, hb1, hb2⟩ := cover_piece B K (v := u - (⌊(u - B 0)/P⌋ : ℝ) * P)
    (by linarith) (by rw [hBK]; linarith)
  exact ⟨⌊(u - B 0)/P⌋, j, hj, by linarith, by linarith⟩

lemma piece_left {P : ℝ} {K : ℕ} {B : ℕ → ℝ} (hBm : ∀ j < K, B j < B (j+1)) (hBK : B K = B 0 + P)
    {j : ℕ} (hj : j < K) (n : ℤ) :
    ∃ j' < K, ∃ n' : ℤ, B (j'+1) + n'*P = B j + n*P ∧ B j' + n'*P < B j + n*P := by
  rcases j with _ | i
  · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    refine ⟨m, by omega, n - 1, ?_, ?_⟩
    · rw [hBK]; push_cast; ring
    · have h1 := hBm m (by omega)
      rw [hBK] at h1
      have e : ((n:ℝ) - 1) * P = n*P - P := by ring
      push_cast
      rw [e]
      linarith
  · refine ⟨i, by omega, n, rfl, ?_⟩
    have := hBm i (by omega)
    linarith

lemma moveInd_of_reg {g : ℝ → E3} {a b : ℝ}
    (hC : ContDiffOn ℝ 1 g (Icc a b)) (hd : ∀ w ∈ Icc a b, derivWithin g (Icc a b) w ≠ 0) :
    ∀ t ∈ Ioo a b, moveInd g t = 1 := by
  intro t ht
  have hnr : ¬ RestAt g t := by
    rintro ⟨ε, hε, h⟩
    have hn : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hev : g =ᶠ[𝓝 t] fun _ => g t := by
      filter_upwards [Metric.ball_mem_nhds t hε] with v hv using h v hv
    have h0 : derivWithin g (Icc a b) t = 0 := by
      rw [derivWithin_of_mem_nhds hn, hev.deriv_eq]
      simp
    exact hd t ⟨ht.1.le, ht.2.le⟩ h0
  unfold moveInd
  exact Set.indicator_of_mem (show t ∈ moveSet g from fun h => hnr h) _

lemma piece_shift {g : ℝ → E3} {P : ℝ} (hper : Function.Periodic g P) (n : ℤ) {a b : ℝ}
    (hD : (∀ w ∈ Icc a b, g w = g a) ∨ (∀ w ∈ Ioo a b, moveInd g w = 1)) :
    (∀ w ∈ Icc (a + n*P) (b + n*P), g w = g (a + n*P)) ∨
      (∀ w ∈ Ioo (a + n*P) (b + n*P), moveInd g w = 1) := by
  have hc := hper.int_mul n
  rcases hD with h | h
  · left
    intro w hw
    have e1 : g (w - n*P) = g w := by
      have := hc (w - n*P)
      rw [sub_add_cancel] at this
      exact this.symm
    have e2 : g (a + n*P) = g a := hc a
    rw [← e1, e2]
    exact h _ ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · right
    intro w hw
    have e := moveInd_periodic hc (w - n*P)
    rw [sub_add_cancel] at e
    rw [e]
    exact h _ ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- the partition: `B 0 < … < B K = B 0 + P`, each piece rests or is regular -/
def PieceData (g : ℝ → E3) (K : ℕ) (B : ℕ → ℝ) : Prop :=
  (∀ j < K, B j < B (j+1)) ∧ ∀ j < K, (∀ w ∈ Icc (B j) (B (j+1)), g w = g (B j)) ∨
    (ContDiffOn ℝ 1 g (Icc (B j) (B (j+1))) ∧
      ∀ w ∈ Icc (B j) (B (j+1)), derivWithin g (Icc (B j) (B (j+1))) w ≠ 0)

lemma rest_at_of_pieces {P : ℝ} (hP : 0 < P) {g : ℝ → E3} (hper : Function.Periodic g P)
    {K : ℕ} {B : ℕ → ℝ} (hD : PieceData g K B) (hBK : B K = B 0 + P)
    {x y u : ℝ} (hI : ∫ t in x..y, moveInd g t = 0) (hxy : x ≤ y) (hxu : x < u) (huy : u < y) :
    RestAt g u := by
  have hdn : ∀ j < K, ∀ n : ℤ, (∀ w ∈ Icc (B j + n*P) (B (j+1) + n*P), g w = g (B j + n*P)) ∨
      (∀ w ∈ Ioo (B j + n*P) (B (j+1) + n*P), moveInd g w = 1) := by
    intro j hj n
    apply piece_shift hper n
    rcases hD.2 j hj with h | ⟨hC, hd⟩
    · exact Or.inl h
    · exact Or.inr (moveInd_of_reg hC hd)
  have hrestp : ∀ j < K, ∀ n : ℤ, B j + n*P ≤ u → u ≤ B (j+1) + n*P →
      ∀ w ∈ Icc (B j + n*P) (B (j+1) + n*P), g w = g (B j + n*P) := by
    intro j hj n h1 h2
    rcases hdn j hj n with h | h
    · exact h
    · exact (pos_contra hI hxy hxu huy (by linarith [hD.1 j hj]) h1 h2 h).elim
  obtain ⟨n, j, hj, ha, hb⟩ := floor_piece hP hBK u
  have hr := hrestp j hj n ha hb.le
  rcases eq_or_lt_of_le ha with heq | hlt
  · obtain ⟨j', hj', n', e1, e2⟩ := piece_left hD.1 hBK hj n
    have hr' := hrestp j' hj' n' (by linarith) (by linarith)
    refine ⟨min (u - (B j' + n'*P)) (B (j+1) + n*P - u), lt_min (by linarith) (by linarith),
      fun v hv => ?_⟩
    have hv2 : |v - u| < min (u - (B j' + n'*P)) (B (j+1) + n*P - u) := by
      simpa [Real.dist_eq] using Metric.mem_ball.1 hv
    rcases abs_lt.1 hv2 with ⟨h1, h2⟩
    have m1 := min_le_left (u - (B j' + n'*P)) (B (j+1) + n*P - u)
    have m2 := min_le_right (u - (B j' + n'*P)) (B (j+1) + n*P - u)
    rcases le_total v u with hvu | hvu
    · rw [hr' v ⟨by linarith, by linarith⟩, hr' u ⟨by linarith, by linarith⟩]
    · rw [hr v ⟨by linarith, by linarith⟩, hr u ⟨by linarith, hb.le⟩]
  · refine ⟨min (u - (B j + n*P)) (B (j+1) + n*P - u), lt_min (by linarith) (by linarith),
      fun v hv => ?_⟩
    have hv2 : |v - u| < min (u - (B j + n*P)) (B (j+1) + n*P - u) := by
      simpa [Real.dist_eq] using Metric.mem_ball.1 hv
    rcases abs_lt.1 hv2 with ⟨h1, h2⟩
    have m1 := min_le_left (u - (B j + n*P)) (B (j+1) + n*P - u)
    have m2 := min_le_right (u - (B j + n*P)) (B (j+1) + n*P - u)
    rw [hr v ⟨by linarith, by linarith⟩, hr u ⟨ha, hb.le⟩]

lemma bmono {K : ℕ} {B : ℕ → ℝ} (hBm : ∀ j < K, B j < B (j+1)) {i j : ℕ} (hij : i ≤ j)
    (hjK : j ≤ K) : B i ≤ B j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc]
    exact le_trans (ih (by omega) (by omega)) (hBm (i+t) (by omega)).le

lemma fib_aux {P : ℝ} (hP : 0 < P) {g : ℝ → E3} (hper : Function.Periodic g P)
    {K : ℕ} {B : ℕ → ℝ} (hD : PieceData g K B) (hBK : B K = B 0 + P) (cg : Continuous g)
    {x y : ℝ} (hxy : x ≤ y) (h : tauF g x = tauF g y) : g x = g y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  have hI : ∫ t in x..y, moveInd g t = 0 := by
    have hs := tauF_sub g x y
    linarith
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt g 0 t := by
    intro t ht
    obtain ⟨ε, hε, hc⟩ := rest_at_of_pieces hP hper hD hBK hI hlt.le ht.1 ht.2
    have hev : g =ᶠ[𝓝 t] fun _ => g t := by
      filter_upwards [Metric.ball_mem_nhds t hε] with v hv using hc v hv
    exact (hasDerivAt_const t (g t)).congr_of_eventuallyEq hev
  have hm : (x + y)/2 ∈ Ioo x y := ⟨by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℝ g (Ioo x y) :=
    fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  have heq : (Ioo x y).EqOn (deriv g) 0 := fun t ht => (hderiv t ht).deriv
  have hsub : Ioo x y ⊆ {t | g t = g ((x + y)/2)} := fun t ht =>
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo hdiff heq ht hm
  have hcl : closure (Ioo x y) ⊆ {t | g t = g ((x + y)/2)} :=
    closure_minimal hsub (isClosed_eq cg continuous_const)
  rw [closure_Ioo hlt.ne] at hcl
  have h1 : g x = g ((x + y)/2) := hcl ⟨le_rfl, hlt.le⟩
  have h2 : g y = g ((x + y)/2) := hcl ⟨hlt.le, le_rfl⟩
  rw [h1, h2]

lemma fib {P : ℝ} (hP : 0 < P) {g : ℝ → E3} (hper : Function.Periodic g P)
    {K : ℕ} {B : ℕ → ℝ} (hD : PieceData g K B) (hBK : B K = B 0 + P) (cg : Continuous g)
    {x y : ℝ} (h : tauF g x = tauF g y) : g x = g y := by
  rcases le_total x y with h1 | h1
  · exact fib_aux hP hper hD hBK cg h1 h
  · exact (fib_aux hP hper hD hBK cg h1 h.symm).symm

lemma ell_pos {P : ℝ} (hP : 0 < P) {g : ℝ → E3} (hper : Function.Periodic g P)
    {K : ℕ} {B : ℕ → ℝ} (hD : PieceData g K B) (hBK : B K = B 0 + P)
    (nc : ∃ x, g x ≠ g 0) : 0 < ellF g P := by
  have hM : Function.Periodic (moveInd g) P := fun u => moveInd_periodic hper u
  have hshift : ∫ u in B 0..B 0 + P, moveInd g u = ellF g P := by
    have := hM.intervalIntegral_add_eq (B 0) 0
    simpa [ellF] using this
  by_contra hle
  push_neg at hle
  have hall : ∀ j < K, ∀ w ∈ Icc (B j) (B (j+1)), g w = g (B j) := by
    intro j hj
    rcases hD.2 j hj with h | ⟨hC, hd⟩
    · exact h
    · exfalso
      have hmov := moveInd_of_reg hC hd
      have hlen := integral_moveInd_of_one (g := g) (hD.1 j hj).le hmov
      have hmono := intervalIntegral.integral_mono_interval
        (bmono hD.1 (Nat.zero_le j) hj.le) (hD.1 j hj).le
        (show B (j+1) ≤ B 0 + P by rw [← hBK]; exact bmono hD.1 (show j+1 ≤ K by omega) le_rfl)
        (ae_of_all _ (fun t => moveInd_nonneg g t)) (intervalIntegrable_moveInd g _ _)
      linarith [hD.1 j hj]
  have hconstB : ∀ j ≤ K, ∀ w ∈ Icc (B 0) (B j), g w = g (B 0) := by
    intro j
    induction j with
    | zero => intro _ w hw; have : w = B 0 := le_antisymm hw.2 hw.1; rw [this]
    | succ m ih =>
      intro hm w hw
      rcases le_total w (B m) with h | h
      · exact ih (by omega) w ⟨hw.1, h⟩
      · rw [hall m (by omega) w ⟨h, hw.2⟩]
        exact ih (by omega) (B m) ⟨bmono hD.1 (Nat.zero_le m) (by omega), le_rfl⟩
  have hglob : ∀ x, g x = g (B 0) := by
    intro x
    obtain ⟨y, hy, hgy⟩ := hper.exists_mem_Ico hP x (B 0)
    rw [hgy]
    exact hconstB K le_rfl y ⟨hy.1, by rw [hBK]; exact hy.2.le⟩
  obtain ⟨x, hx⟩ := nc
  exact hx (by rw [hglob x, hglob 0])

lemma tau_int {g : ℝ → E3} {P : ℝ} (hper : Function.Periodic g P) (n : ℤ) :
    tauF g (n*P) = tauF g 0 + n * ellF g P := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    have h := tauF_add_period' hper ((i:ℝ)*P)
    rw [show ((i:ℝ)+1)*P = (i:ℝ)*P + P by ring, h, ih]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    have h := tauF_add_period' hper ((-(i:ℝ)-1)*P)
    rw [show (-(i:ℝ)-1)*P + P = -(i:ℝ)*P by ring, ih] at h
    have e : (-(i:ℝ)-1)*ellF g P = -(i:ℝ)*ellF g P - ellF g P := by ring
    rw [e]
    linarith

lemma tau_tendsto {g : ℝ → E3} {P : ℝ} (hP : 0 < P) (hper : Function.Periodic g P)
    (hℓ : 0 < ellF g P) : Tendsto (tauF g) atTop atTop ∧ Tendsto (tauF g) atBot atBot := by
  constructor
  · rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - tauF g 0) / ellF g P)
    refine ⟨(n:ℝ) * P, fun x hx => ?_⟩
    have h1 := tauF_monotone g hx
    have h2 := tau_int hper (n:ℤ)
    push_cast at h2
    rw [div_lt_iff₀ hℓ] at hn
    linarith
  · rw [tendsto_atBot_atBot]
    intro M
    obtain ⟨n, hn⟩ := exists_nat_gt ((tauF g 0 - M) / ellF g P)
    refine ⟨-(n:ℝ) * P, fun x hx => ?_⟩
    have h1 := tauF_monotone g hx
    have h2 := tau_int hper (-(n:ℤ))
    push_cast at h2
    rw [div_lt_iff₀ hℓ] at hn
    linarith

lemma isClosedMap_of_tendsto {f : ℝ → ℝ} (hf : Continuous f) (htop : Tendsto f atTop atTop)
    (hbot : Tendsto f atBot atBot) : IsClosedMap f := by
  intro F hF
  apply isClosed_of_closure_subset
  intro s hs
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (htop.eventually_gt_atTop (s + 1))
  obtain ⟨M2, hM2⟩ := eventually_atBot.1 (hbot.eventually_lt_atBot (s - 1))
  have hKc : IsClosed (F ∩ f ⁻¹' Icc (s - 1) (s + 1)) := hF.inter (isClosed_Icc.preimage hf)
  have hKsub : F ∩ f ⁻¹' Icc (s - 1) (s + 1) ⊆ Icc M2 M1 := by
    rintro x ⟨_, hx⟩
    have hx' : f x ∈ Icc (s - 1) (s + 1) := hx
    constructor
    · by_contra h
      push_neg at h
      exact absurd hx'.1 (not_le.2 (hM2 x h.le))
    · by_contra h
      push_neg at h
      exact absurd hx'.2 (not_le.2 (hM1 x h.le))
  have hKcpt : IsCompact (F ∩ f ⁻¹' Icc (s - 1) (s + 1)) := isCompact_Icc.of_isClosed_subset hKc hKsub
  have hCc : IsCompact (f '' (F ∩ f ⁻¹' Icc (s - 1) (s + 1))) := hKcpt.image hf
  have hsub : s ∈ closure (f '' (F ∩ f ⁻¹' Icc (s - 1) (s + 1))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, ⟨x, hxF, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hs (min ε 1) (lt_min hε one_pos)
    have h1 : |s - f x| < 1 := by
      have := lt_of_lt_of_le hd (min_le_right ε 1)
      rwa [Real.dist_eq] at this
    obtain ⟨h1', h2'⟩ := abs_lt.1 h1
    refine ⟨f x, ⟨x, ⟨hxF, ⟨by linarith, by linarith⟩⟩, rfl⟩, ?_⟩
    exact lt_of_lt_of_le hd (min_le_left ε 1)
  rw [hCc.isClosed.closure_eq] at hsub
  obtain ⟨x, hxK, hfx⟩ := hsub
  exact ⟨x, hxK.1, hfx⟩

noncomputable def gam (g : ℝ → E3) (hsurj : Function.Surjective (tauF g)) (s : ℝ) : E3 :=
  g (Function.surjInv hsurj s)

lemma gam_tau {g : ℝ → E3} {P : ℝ} (hP : 0 < P) (hper : Function.Periodic g P)
    {K : ℕ} {B : ℕ → ℝ} (hD : PieceData g K B) (hBK : B K = B 0 + P) (cg : Continuous g)
    (hsurj : Function.Surjective (tauF g)) (x : ℝ) : gam g hsurj (tauF g x) = g x := by
  unfold gam
  exact fib hP hper hD hBK cg (Function.surjInv_eq hsurj (tauF g x))

lemma gam_per {g : ℝ → E3} {P : ℝ} (hP : 0 < P) (hper : Function.Periodic g P)
    {K : ℕ} {B : ℕ → ℝ} (hD : PieceData g K B) (hBK : B K = B 0 + P) (cg : Continuous g)
    (hsurj : Function.Surjective (tauF g)) (s : ℝ) :
    gam g hsurj (s + ellF g P) = gam g hsurj s := by
  have e : s + ellF g P = tauF g (Function.surjInv hsurj s + P) := by
    rw [tauF_add_period' hper, Function.surjInv_eq hsurj]
  rw [e, gam_tau hP hper hD hBK cg hsurj, hper (Function.surjInv hsurj s)]
  rfl

/-- one output piece: `γ` is `g` shifted by `d` on `[a,b]`, and the shifted piece is regular -/
def GoodPiece (Q : ℝ → ℝ → Prop) (g γ : ℝ → E3) (a b : ℝ) : Prop :=
  ∃ d : ℝ, Q (a + d) (b + d) ∧ (∀ s ∈ Icc a b, γ s = g (s + d)) ∧ ContDiffOn ℝ 1 g (Icc (a + d) (b + d)) ∧
    ∀ t ∈ Icc (a + d) (b + d), derivWithin g (Icc (a + d) (b + d)) t ≠ 0

lemma good_piece_gamma {Q : ℝ → ℝ → Prop} {g γ : ℝ → E3} {a b : ℝ} (hG : GoodPiece Q g γ a b) :
    ContDiffOn ℝ 1 γ (Icc a b) ∧ ∀ t ∈ Icc a b, derivWithin γ (Icc a b) t ≠ 0 := by
  obtain ⟨d, -, hγd, hC, hder⟩ := hG
  have hmaps : MapsTo (fun s => s + d) (Icc a b) (Icc (a + d) (b + d)) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf : ContDiffOn ℝ 1 (fun s : ℝ => s + d) (Icc a b) :=
    (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => s + d)).contDiffOn
  have hcomp : ContDiffOn ℝ 1 (g ∘ fun s : ℝ => s + d) (Icc a b) := hC.comp hf hmaps
  have hγC : ContDiffOn ℝ 1 γ (Icc a b) := hcomp.congr (fun s hs => hγd s hs)
  refine ⟨hγC, fun t ht => ?_⟩
  have h1 : derivWithin γ (Icc a b) t = derivWithin (fun s => g (s + d)) (Icc a b) t :=
    derivWithin_congr (fun s hs => hγd s hs) (hγd t ht)
  have hset : d +ᵥ Icc a b = Icc (a + d) (b + d) := by
    ext z
    simp only [Set.mem_vadd_set, Set.mem_Icc, vadd_eq_add]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨z - d, ⟨by linarith, by linarith⟩, by ring⟩
  rw [h1, derivWithin_comp_add_const, hset]
  exact hder (t + d) (hmaps ht)

lemma rest_deriv {g : ℝ → E3} {a b : ℝ} (ab : a ≤ b) (r : ∀ w ∈ Icc a b, g w = g a) : derivWithin g (Icc a b) a = 0 := by
  rw [derivWithin_congr (f := fun _ => g a) r rfl]; simp

/-- the induction over the pieces, building the output partition -/
lemma collapse_ind (Q : ℝ → ℝ → Prop) (g γ : ℝ → E3) (hγ : ∀ x, γ (tauF g x) = g x) {K : ℕ} {B : ℕ → ℝ}
    (hD : PieceData g K B) (hQ : ∀ j < K, (∀ w ∈ Icc (B j) (B (j+1)), g w = g (B j)) ∨ Q (B j) (B (j+1))) : ∀ j ≤ K, ∃ k' : ℕ, ∃ c : ℕ → ℝ, c 0 = tauF g (B 0) ∧
      c k' = tauF g (B j) ∧ (∀ i < k', c i < c (i+1)) ∧ (∀ i < k', GoodPiece Q g γ (c i) (c (i+1))) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨0, fun _ => tauF g (B 0), rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨k', c, hc0, hck, hcinc, hgood⟩ := ih (by omega)
    have hjK : j < K := by omega
    rcases hD.2 j hjK with hrest | ⟨hreg, hder⟩
    · refine ⟨k', c, hc0, ?_, hcinc, hgood⟩
      rw [hck]
      exact tauF_eq_of_const g (hD.1 j hjK).le hrest
    · have hmov := moveInd_of_reg hreg hder
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = B j - tauF g (B j) := ⟨_, rfl⟩
      have hlen : tauF g (B (j+1)) - tauF g (B j) = B (j+1) - B j := by
        rw [tauF_sub g (B j) (B (j+1)), integral_moveInd_of_one (hD.1 j hjK).le hmov]
        ring
      have hA : tauF g (B j) + d = B j := by rw [hd]; ring
      have hB : tauF g (B (j+1)) + d = B (j+1) := by linarith
      have hlt : tauF g (B j) < tauF g (B (j+1)) := by linarith [hD.1 j hjK]
      obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℝ, ∀ i, c' i = if i ≤ k' then c i else tauF g (B (j+1)) :=
        ⟨_, fun i => rfl⟩
      have hc'lo : ∀ i ≤ k', c' i = c i := fun i hi => by rw [hc', if_pos hi]
      have hc'k1 : c' (k'+1) = tauF g (B (j+1)) := by rw [hc', if_neg (by omega)]
      refine ⟨k'+1, c', ?_, hc'k1, ?_, ?_⟩
      · rw [hc'lo 0 (Nat.zero_le _), hc0]
      · intro i hi
        rcases Nat.lt_or_ge i k' with hik | hik
        · rw [hc'lo i (by omega), hc'lo (i+1) (by omega)]
          exact hcinc i hik
        · have hik' : i = k' := by omega
          rw [hik', hc'lo k' le_rfl, hc'k1, hck]
          exact hlt
      · intro i hi
        rcases Nat.lt_or_ge i k' with hik | hik
        · rw [hc'lo i (by omega), hc'lo (i+1) (by omega)]
          exact hgood i hik
        · have hik' : i = k' := by omega
          rw [hik', hc'lo k' le_rfl, hc'k1, hck]
          refine ⟨d, by rw [hA, hB]; exact (hQ j hjK).resolve_left fun r => hder (B j) ⟨le_rfl, (hD.1 j hjK).le⟩ (rest_deriv (hD.1 j hjK).le r), fun s hs => ?_, ?_, ?_⟩
          · have hle1 : B j ≤ s + d := by linarith [hs.1]
            have hle2 : s + d ≤ B (j+1) := by linarith [hs.2]
            have hsd : tauF g (s + d) = s := by
              rw [tauF_sub g (B j) (s + d),
                integral_moveInd_of_one hle1 (fun w hw => hmov w ⟨hw.1, lt_of_lt_of_le hw.2 hle2⟩)]
              linarith
            have := hγ (s + d)
            rw [hsd] at this
            exact this
          · rw [hA, hB]
            exact hreg
          · rw [hA, hB]
            exact hder


/-- A closed curve that rests on some pieces and is regular on the others is a regular closed curve run through with rests. -/
theorem exists_collapse_with (Q : ℝ → ℝ → Prop) {P : ℝ} (P0 : 0 < P) (g : ℝ → E3) (cg : Continuous g) (per : Function.Periodic g P) 
    (reg : ∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + P ∧ ∀ j : Fin k, (∀ x ∈ Icc (b j.castSucc) (b j.succ), g x = g (b j.castSucc)) ∨
      (ContDiffOn ℝ 1 g (Icc (b j.castSucc) (b j.succ)) ∧ ∀ x ∈ Icc (b j.castSucc) (b j.succ), derivWithin g (Icc (b j.castSucc) (b j.succ)) x ≠ 0) ∧
        Q (b j.castSucc) (b j.succ)) (nc : ∃ x, g x ≠ g 0) :
    ∃ (γ : ℝ → E3) (ℓ : ℝ) (τ : ℝ → ℝ), 0 < ℓ ∧ Continuous γ ∧ Function.Periodic γ ℓ ∧
      (∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + ℓ ∧
        ∀ j : Fin k, (ContDiffOn ℝ 1 γ (Icc (b j.castSucc) (b j.succ)) ∧
          ∀ t ∈ Icc (b j.castSucc) (b j.succ), derivWithin γ (Icc (b j.castSucc) (b j.succ)) t ≠ 0) ∧
          ∃ d, Q (b j.castSucc + d) (b j.succ + d) ∧ ∀ s ∈ Icc (b j.castSucc) (b j.succ), γ s = g (s + d)) ∧
      Continuous τ ∧ Monotone τ ∧ (∀ x, τ (x + P) = τ x + ℓ) ∧ (∀ x, g x = γ (τ x)) ∧
      ∀ x y, x ≤ y → (∀ w ∈ Icc x y, g w = g x) → τ x = τ y := by
  obtain ⟨K, bF, hmono, hbK, hpc'⟩ := reg
  have hpc := fun j => (hpc' j).imp id And.left
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ j (hj : j ≤ K), B j = bF ⟨j, by omega⟩ :=
    ⟨fun j => bF ⟨min j K, by omega⟩, fun j hj => congrArg bF (Fin.ext (Nat.min_eq_left hj))⟩
  have hD : PieceData g K B := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hB j (by omega), hB (j+1) (by omega)]
      exact hmono (Fin.mk_lt_mk.2 (by omega))
    · have e1 : B j = bF (Fin.castSucc ⟨j, hj⟩) := hB j (by omega)
      have e2 : B (j+1) = bF (Fin.succ ⟨j, hj⟩) := hB (j+1) (by omega)
      rw [e1, e2]
      exact hpc ⟨j, hj⟩
  have hQ : ∀ j < K, (∀ w ∈ Icc (B j) (B (j+1)), g w = g (B j)) ∨ Q (B j) (B (j+1)) := fun j hj => by
    have e1 : B j = bF (Fin.castSucc ⟨j, hj⟩) := hB j (by omega)
    have e2 : B (j+1) = bF (Fin.succ ⟨j, hj⟩) := hB (j+1) (by omega)
    rw [e1, e2]
    exact (hpc' ⟨j, hj⟩).imp id And.right
  have hBK : B K = B 0 + P := by
    rw [hB K le_rfl, hB 0 (Nat.zero_le _)]
    exact hbK
  have hℓ := ell_pos P0 per hD hBK nc
  obtain ⟨ht, hb⟩ := tau_tendsto P0 per hℓ
  have hsurj : Function.Surjective (tauF g) := (tauF_continuous g).surjective ht hb
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → E3, γ = gam g hsurj := ⟨_, rfl⟩
  have hγ : ∀ x, γ (tauF g x) = g x := by
    rw [hγdef]
    exact fun x => gam_tau P0 per hD hBK cg hsurj x
  have hγcont : Continuous γ := by
    have hq : Topology.IsQuotientMap (tauF g) :=
      (isClosedMap_of_tendsto (tauF_continuous g) ht hb).isQuotientMap (tauF_continuous g) hsurj
    rw [hγdef, hq.continuous_iff]
    have : gam g hsurj ∘ tauF g = g := funext (fun x => gam_tau P0 per hD hBK cg hsurj x)
    rw [this]
    exact cg
  have hγper : Function.Periodic γ (ellF g P) := by
    intro s
    rw [hγdef]
    exact gam_per P0 per hD hBK cg hsurj s
  obtain ⟨k', c, hc0, hck, hcinc, hgood⟩ := collapse_ind Q g γ hγ hD hQ K le_rfl
  refine ⟨γ, ellF g P, tauF g, hℓ, hγcont, hγper, ⟨k', fun i => c i, ?_, ?_, ?_⟩,
    tauF_continuous g, tauF_monotone g, fun x => tauF_add_period' per x,
    fun x => (hγ x).symm, fun x y hxy h => tauF_eq_of_const g hxy h⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => hcinc i i.isLt
  · show c k' = c 0 + ellF g P
    rw [hck, hc0, hBK, tauF_add_period' per]
  · intro j
    refine ⟨good_piece_gamma (hgood j j.isLt), ?_⟩
    obtain ⟨d, q, e, -⟩ := hgood j j.isLt
    exact ⟨d, q, e⟩

theorem exists_collapse {P : ℝ} (P0 : 0 < P) (g : ℝ → E3) (cg : Continuous g) (per : Function.Periodic g P) (reg : PieceReg P g) (nc : ∃ x, g x ≠ g 0) :
    ∃ (γ : ℝ → E3) (ℓ : ℝ) (τ : ℝ → ℝ), 0 < ℓ ∧ Continuous γ ∧ Function.Periodic γ ℓ ∧
      (∃ k : ℕ, ∃ b : Fin (k+1) → ℝ, StrictMono b ∧ b (Fin.last k) = b 0 + ℓ ∧
        ∀ j : Fin k, ContDiffOn ℝ 1 γ (Icc (b j.castSucc) (b j.succ)) ∧
          ∀ t ∈ Icc (b j.castSucc) (b j.succ), derivWithin γ (Icc (b j.castSucc) (b j.succ)) t ≠ 0) ∧
      Continuous τ ∧ Monotone τ ∧ (∀ x, τ (x + P) = τ x + ℓ) ∧ (∀ x, g x = γ (τ x)) ∧
      ∀ x y, x ≤ y → (∀ w ∈ Icc x y, g w = g x) → τ x = τ y := by
  obtain ⟨k, b, m, l, h⟩ := reg
  obtain ⟨γ, ℓ, τ, a1, a2, a3, ⟨k', b', m', l', h'⟩, r⟩ := exists_collapse_with (fun _ _ => True) P0 g cg per ⟨k, b, m, l, fun j => (h j).imp id fun q => ⟨q, trivial⟩⟩ nc
  exact ⟨γ, ℓ, τ, a1, a2, a3, ⟨k', b', m', l', fun j => (h' j).1⟩, r⟩

end Ropelength
