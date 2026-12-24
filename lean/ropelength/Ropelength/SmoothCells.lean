/- The lifts of a smooth link are smooth on every cell. -/
import Ropelength.Legend
import Ropelength.Assemble
import Ropelength.Concrete
import Ropelength.Ramp
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

namespace Ropelength
namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s) {e1 e2 v : E3}

/-- shadow and height of the lift are smooth on every closed cell -/
def Smooth : Prop := ∀ i (m : ℤ), ContDiffOn ℝ ∞ (D.c i) (Icc (m:ℝ) (m+1)) ∧ ContDiffOn ℝ ∞ (D.h i) (Icc (m:ℝ) (m+1))

theorem fam_leg_cell (F : Frame e1 e2 v) (i) (m : ℤ) : ∀ x ∈ Icc (m:ℝ) (m+1), ⟪D.fam' e1 e2 v 1 i m x, normalAt e1 e2 s ⟪D.fam e1 e2 v 1 i x, v⟫⟫ = 0 := by
  intro x hx
  rw [D.normal_eq F, fam'_one]
  unfold cno
  rw [F.inner_pt, mul_zero, add_zero]
  change dot _ _ = 0
  rcases D.lift_kind i m with k | ⟨β, -, k⟩ | k
  · obtain ⟨f, q, hq⟩ := D.move i m k
    obtain ⟨r, -, e, -⟩ := f x hx
    have : dot (Complex.I * dir (D.a i x)) (dir (D.a i x)) = 0 := dot_I _
    rw [e, dot_smul_left, dir_int _ _ q (hq x hx), show Complex.I * ((cos (π * (s * D.h i x - D.a i x)) : ℝ) * dir (D.a i x))
      = (cos (π * (s * D.h i x - D.a i x)) : ℝ) * (Complex.I * dir (D.a i x)) by ring, dot_smul_right]
    unfold dot at this ⊢; linear_combination r * cos (π * (s * D.h i x - D.a i x)) * this
  · obtain ⟨p, -, z, -⟩ := k x hx
    rw [z]; simp [dot]
  · rw [(k x hx).1]; simp [dot]

theorem Smooth.legReg {D : Cells n M q s} (S : D.Smooth) (F : Frame e1 e2 v) (i) : LegReg e1 e2 v s (D.P i) (D.fam e1 e2 v 1 i) := by
  refine ⟨D.P i, fun j => (j:ℕ), fun a b ab => by simpa using ab, by simp, fun j => ?_⟩
  have e1' : ((j.castSucc : ℕ) : ℝ) = ((j:ℕ) : ℤ) := by simp
  have e2' : ((j.succ : ℕ) : ℝ) = ((j:ℕ) : ℤ) + 1 := by simp
  simp only [e1', e2']
  generalize (((j:ℕ) : ℤ)) = m
  have lt : (m:ℝ) < m + 1 := by linarith
  have go : (D.Move i m ∨ ∃ β : ℝ, β ≠ 0 ∧ ∀ x ∈ Icc (m:ℝ) (m+1), ∃ p > 0, D.c' i m x = 0 ∧ D.h' i m x = β * p) →
      LegOn e1 e2 v s (D.fam e1 e2 v 1 i) m (m+1) := fun k => by
    refine ⟨lt, ?_, fun x hx => ?_⟩
    · obtain ⟨a, b⟩ := S i m
      have e : D.fam e1 e2 v 1 i = fun x => (D.c i x).re • e1 + (D.c i x).im • e2 + (D.h i x) • v := by
        funext x; unfold fam; rw [ht_one]; rfl
      rw [e]
      exact (((Complex.reCLM.contDiff.comp_contDiffOn a).smul contDiffOn_const).add ((Complex.imCLM.contDiff.comp_contDiffOn a).smul contDiffOn_const)).add (b.smul contDiffOn_const)
    · rw [(D.fam_deriv 1 i m x hx).derivWithin (uniqueDiffOn_Icc lt x hx)]
      exact ⟨D.fam'_ne F i m k x hx, D.fam_leg_cell F i m x hx⟩
  rcases D.lift_kind i m with k | k | k
  · exact Or.inr (go (Or.inl k))
  · exact Or.inr (go (Or.inr k))
  · refine Or.inl fun x hx => ?_
    obtain ⟨a, b, -⟩ := D.rest_const i m k x hx
    unfold fam; rw [ht_one, ht_one, a, b]

/-- the contact normal is transverse to the lift -/
theorem cno_trans (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) (i) (x : ℝ) : Trans (D.fam e1 e2 v 1 i) x (D.cno e1 e2 v i x) := by
  have n1 : ‖D.cno e1 e2 v i x‖ ≠ 0 := fun h => by
    have := F.norm_pt (Complex.I * dir (s * D.h i x)) 0
    unfold cno at h; rw [h, norm_mul, Complex.norm_I, norm_dir] at this; norm_num at this
  refine ⟨norm_ne_zero_iff.1 n1, ?_⟩
  obtain ⟨k, hk⟩ := D.int i ⌊x⌋
  have e0 : D.cno e1 e2 v i (⌊x⌋:ℝ) = cos (π * k) • D.nor e1 e2 v i (⌊x⌋:ℝ) := by
    unfold cno nor
    rw [pt_smul, dir_int _ _ k hk, hk, mul_zero]; congr 1; ring
  have s0 : sin (π * k) = 0 := by rw [mul_comm]; exact sin_int_mul_pi k
  obtain ⟨N, -, h⟩ := D.cell_ang F hs i ⌊x⌋
  obtain ⟨ψ, -, -, -, -, A⟩ := h _ s0 e0
  rcases A x ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩ with ⟨-, h2⟩ | ⟨a, b, T, μ, r, hab, d, cT, dp, -⟩
  · obtain ⟨l, g, o⟩ := D.good F i x
    exact ⟨l, g, by rw [h2, real_inner_smul_right, o, mul_zero]⟩
  · refine ⟨T x, good_of_deriv hab d cT ?_, ?_⟩
    · refine real_inner_self_pos.2 fun e => ?_
      rw [e] at dp; simp [det3_coord] at dp
    · have := D.fam_legendrian F i x (T x) (d x hab)
      rwa [D.normal_eq F] at this

theorem push_self (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) (i) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x y, D.fam e1 e2 v 1 i x ≠ D.fam e1 e2 v 1 i y + ε • D.cno e1 e2 v i y := by
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  filter_upwards [push_free P0 (D.cont_one i) (D.fam_per 1 i) (fun x y e => (D.fam_simple F ⟨zero_le_one, le_rfl⟩ i i x y e).2)
    (E := fun _ => D.cno e1 e2 v i) ((D.cont_cno i).comp continuous_snd) (isCompact_singleton.prod isCompact_Icc : IsCompact ({(0:ℝ)} ×ˢ Icc 0 ((D.P i : ℕ):ℝ)))
    fun q _ => D.cno_trans F hs i q.2] with ε h x y
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico P0 y 0
  rw [zsmul_eq_mul, zero_add] at hm
  have := h (0, y + m * D.P i) ⟨rfl, Ico_subset_Icc_self hm⟩ x
  simpa only [(D.fam_per 1 i).int_mul m y, (D.per_cno i).int_mul m y] using this

/-- the small pushes along the contact normal are disjoint from the lift -/
theorem push_off (F : Frame e1 e2 v) (hs : s = 1 ∨ s = -1) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j x y,
    D.fam e1 e2 v 1 i x ≠ D.fam e1 e2 v 1 j y + ε • normalAt e1 e2 s ⟪D.fam e1 e2 v 1 j y, v⟫ := by
  have o1 : (1:ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩
  have E2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i x y, D.fam e1 e2 v 1 i x ≠ D.fam e1 e2 v 1 i y + ε • D.cno e1 e2 v i y :=
    eventually_all.2 fun i => D.push_self F hs i
  have E3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → ∀ t ∈ I01, ∀ x y, D.fam e1 e2 v t i x ≠ D.fam e1 e2 v t j y + (t * ε) • D.cno e1 e2 v j y :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases ij : i = j
      · exact Eventually.of_forall fun ε h => absurd ij h
      · exact (D.push_other F ij).mono fun ε h _ => h
  filter_upwards [E2, E3] with ε h2 h3 i j x y
  rw [D.normal_eq F]
  by_cases ij : i = j
  · subst ij; exact h2 i x y
  · have := h3 i j ij 1 o1 x y; rwa [one_mul] at this
end Cells

theorem zcell_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E O : ℤ → ℝ → V} (cE : ∀ k, ContDiff ℝ ∞ (E k)) (cO : ∀ k, ContDiff ℝ ∞ (O k)) (m : ℤ) :
    ContDiff ℝ ∞ (zcell E O m) := by
  unfold zcell
  by_cases p : m % 2 = 0
  · simp only [if_pos p]; exact (cE _).comp (by fun_prop)
  · simp only [if_neg p]; exact (cO _).comp (by fun_prop)

namespace Track
variable {M q : ℝ} (T : Track M q)
theorem pos_smooth (k) : ContDiff ℝ ∞ (T.pos k) := by unfold pos; fun_prop
theorem cE_smooth (hg : ContDiff ℝ ∞ T.g) (k) : ContDiff ℝ ∞ (T.cE k) := by
  unfold cE; split
  · exact contDiff_const
  · exact hg.comp (T.pos_smooth k)
theorem hE_smooth (hf : ContDiff ℝ ∞ T.f) (hϑ : ContDiff ℝ ∞ T.ϑ) (s W) (k) : ContDiff ℝ ∞ (T.hE s W k) := by
  have a := hf.comp (T.pos_smooth k)
  have b := hϑ.comp (T.pos_smooth k)
  unfold hE; split
  · unfold la; exact contDiff_const.add (contDiff_const.mul ((a.sub contDiff_const).div_const _))
  · exact contDiff_const.add (contDiff_const.mul (b.sub contDiff_const))

theorem cells_smooth {n : ℕ} {T : Fin n → Track M q} (G : Gap T) (q0 : 0 ≤ q) (q1 : q < 1/2) (M0 : 0 ≤ M) {s : ℝ} (hs : s = 1 ∨ s = -1) {W : Fin n → ℤ → ℝ} {μ δ c0 : ℝ}
    (μ0 : 0 ≤ μ) (hδ : 4*δ < 2*μ - 1) (w : ∀ i, (T i).Win s (W i) μ δ c0)
    (hg : ∀ i, ContDiff ℝ ∞ (T i).g) (hf : ∀ i, ContDiff ℝ ∞ (T i).f) (hϑ : ∀ i, ContDiff ℝ ∞ (T i).ϑ) : (cells G q0 q1 M0 hs μ0 hδ w).Smooth := fun i m => by
  constructor
  · exact (zcell_smooth ((T i).cE_smooth (hg i)) (fun k => contDiff_const) m).contDiffOn.congr fun x hx => zig_eq (T i).c1 (T i).c2 m hx
  · exact (zcell_smooth ((T i).hE_smooth (hf i) (hϑ i) s (W i)) (fun k => by unfold hO; fun_prop) m).contDiffOn.congr fun x hx => zig_eq ((T i).h1 _ _) ((T i).h2 _ _) m hx
end Track

theorem smooth_of_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : ℝ → V} (d : ∀ x, HasDerivAt f (f' x) x) (h : ContDiff ℝ ∞ f') : ContDiff ℝ ∞ f := by
  rw [contDiff_infty_iff_deriv, show deriv f = f' from funext fun x => (d x).deriv]
  exact ⟨fun x => (d x).differentiableAt, h⟩

namespace ThickLink
variable {n : ℕ} {K : ThickLink E3 (Fin n)} {e1 e2 v : E3}
theorem proj_smooth {h : ℝ → E3} (H : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun x => proj e1 e2 (h x) := by
  have e : (fun x => proj e1 e2 (h x)) = fun x => ((⟪h x, e1⟫:ℝ):ℂ) + ((⟪h x, e2⟫:ℝ):ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [proj, real_inner_comm]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (H.inner ℝ contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp (H.inner ℝ contDiff_const)).mul contDiff_const)

theorem γ_smooth (hC : ∀ i, ContDiff ℝ ∞ (K.T i)) (i) : ContDiff ℝ ∞ (K.γ i) := smooth_of_deriv (K.hasDeriv i) (hC i)

theorem View.th_smooth (V : K.View e1 e2 v) (hC : ∀ i, ContDiff ℝ ∞ (K.T i)) (i) : ContDiff ℝ ∞ (th K e1 e2 i) := by
  refine smooth_of_deriv (V.dth i) ?_
  unfold om turnRate
  have a : ContDiff ℝ ∞ fun x => proj e1 e2 (K.T i x) := proj_smooth (hC i)
  have b : ContDiff ℝ ∞ fun x => proj e1 e2 (deriv (K.T i) x) := proj_smooth (contDiff_infty_iff_deriv.1 (hC i)).2
  exact ((Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp a).mul b)).div ((a.norm ℝ (V.nt i)).pow 2)
    fun x => pow_ne_zero 2 (norm_ne_zero_iff.2 (V.nt i x))).div_const _
end ThickLink
end Ropelength
