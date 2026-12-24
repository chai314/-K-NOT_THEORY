/- The contact framing of a lift, compared with the horizontal normal of the shadow. -/
import Ropelength.Cells
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace Ropelength

theorem contDiffOn_cell {f f' : ℝ → E3} {a b : ℝ} (ab : a < b) (d : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (c : ContinuousOn f' (Icc a b)) : ContDiffOn ℝ 1 f (Icc a b) := by
  have u := uniqueDiffOn_Icc ab
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_derivWithin u]
  refine ⟨fun x hx => (d x hx).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact c.congr fun x hx => (d x hx).derivWithin (u x hx)

theorem dir_add (a b : ℝ) : dir (a + b) = dir a * dir b := by
  unfold dir; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem dir_ne (a : ℝ) : dir a ≠ 0 := Complex.exp_ne_zero _

theorem dir_two (k : ℤ) : dir (2 * k) = 1 := by
  unfold dir
  rw [show ((π * (2 * k) : ℝ) : ℂ) * Complex.I = k * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem dir_deriv {f : ℝ → ℝ} {f' x : ℝ} {S : Set ℝ} (h : HasDerivWithinAt f f' S x) :
    HasDerivWithinAt (fun x => dir (f x)) (dir (f x) * ((π * f' : ℝ) * Complex.I)) S x := by
  unfold dir
  have a : HasDerivWithinAt (fun x => ((π * f x : ℝ) : ℂ)) ((π * f' : ℝ) : ℂ) S x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (h.const_mul π)
  exact (a.mul_const Complex.I).cexp

namespace Cells
variable {n : ℕ} {M q s : ℝ} (D : Cells n M q s)

theorem dot_self (w : ℂ) : dot w w = ‖w‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl

theorem dot_I (a : ℝ) : dot (Complex.I * dir a) (dir a) = 0 := by
  unfold dot; rw [Complex.I_mul_re, Complex.I_mul_im]; ring

theorem dot_smul_left (r : ℝ) (u w : ℂ) : dot (r * u) w = r * dot u w := by
  unfold dot; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem dot_smul_right (r : ℝ) (u w : ℂ) : dot u (r * w) = r * dot u w := by
  unfold dot; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem norm_dir (a : ℝ) : ‖dir a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem zero_of_dot {Δ : ℂ} (h : ∀ w : ℂ, ‖w‖ = 1 → dot Δ w ≤ 0) : Δ = 0 := by
  by_contra z
  have n0 := norm_pos_iff.2 z
  have := h ((‖Δ‖⁻¹ : ℝ) * Δ) (by rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne'])
  rw [dot_smul_right, dot_self] at this
  have : 0 < ‖Δ‖⁻¹ * ‖Δ‖^2 := by positivity
  linarith

/-- The shadow does not meet its own push-off nearby, in a direction close to normal. -/
theorem no_near (i : Fin n) (x y ε a0 r0 : ℝ) (ε0 : ε ≠ 0) (r1 : r0 < 1/2) (r2 : 0 ≤ r0)
    (ha : ∀ w ∈ uIcc x y, D.Moves i w → |D.a i w - a0| ≤ r0)
    (e : D.c i x - D.c i y = ε * (Complex.I * dir a0)) : False := by
  have κ := cos_pos_low r2 r1
  have z : dot (D.c i x - D.c i y) (dir a0) = 0 := by rw [e, dot_smul_left, dot_I, mul_zero]
  have nz : D.c i x - D.c i y ≠ 0 := by
    rw [e]; exact mul_ne_zero (by exact_mod_cast ε0) (mul_ne_zero Complex.I_ne_zero (dir_ne _))
  rcases le_total x y with l | l
  · rw [uIcc_of_le l] at ha
    have := D.shadow_inc i a0 r0 x y r1.le κ.le ha le_rfl l le_rfl
    refine nz ?_
    have h := zero_of_dot (Δ := D.c i y - D.c i x) fun w hw => by
      have := this w hw
      rw [dot_sub] at z
      rw [dot_sub (D.c i y) (D.c i x) (dir _)] at this
      by_contra c; push_neg at c
      nlinarith [mul_pos κ c]
    rw [← neg_sub, h, neg_zero]
  · rw [uIcc_of_ge l] at ha
    have := D.shadow_inc i a0 r0 y x r1.le κ.le ha le_rfl l le_rfl
    exact nz (zero_of_dot fun w hw => by
      have := this w hw; rw [z] at this
      by_contra c; push_neg at c
      nlinarith [mul_pos κ c])

variable (e1 e2 v : E3)
/-- the horizontal normal of the shadow -/
noncomputable def nor (i : Fin n) (x : ℝ) : E3 := pt e1 e2 v (Complex.I * dir (D.a i x)) 0
/-- the direction between `a` and `b` -/
noncomputable def mix (l : ℝ) (i : Fin n) (x : ℝ) : ℝ := (1-l) * D.a i x + l * D.b i x
/-- the horizontal normal of the direction `mix` -/
noncomputable def psh (l : ℝ) (i : Fin n) (x : ℝ) : E3 := pt e1 e2 v (Complex.I * dir (D.mix l i x)) 0
/-- the contact normal along the lift -/
noncomputable def cno (i : Fin n) (x : ℝ) : E3 := pt e1 e2 v (Complex.I * dir (s * D.h i x)) 0
variable {e1 e2 v}

theorem cont_nor (i) : Continuous (D.nor e1 e2 v i) := by
  have a : Continuous fun x => (Complex.I * dir (D.a i x), (0:ℝ)) :=
    (continuous_const.mul (dir_cont.comp (D.cont_a i))).prodMk continuous_const
  have b := continuous_pt (e1 := e1) (e2 := e2) (v := v)
  exact Continuous.comp (g := fun q : ℂ × ℝ => pt e1 e2 v q.1 q.2) (f := fun x => (Complex.I * dir (D.a i x), (0:ℝ))) b a

theorem cont_cno (i) : Continuous (D.cno e1 e2 v i) := by
  have a : Continuous fun x => (Complex.I * dir (s * D.h i x), (0:ℝ)) :=
    (continuous_const.mul (dir_cont.comp (continuous_const.mul (D.cont_h i)))).prodMk continuous_const
  have b := continuous_pt (e1 := e1) (e2 := e2) (v := v)
  exact Continuous.comp (g := fun q : ℂ × ℝ => pt e1 e2 v q.1 q.2) (f := fun x => (Complex.I * dir (s * D.h i x), (0:ℝ))) b a

theorem per_nor (i) : Function.Periodic (D.nor e1 e2 v i) (D.P i) := fun x => by
  obtain ⟨w, hw⟩ := D.pab i
  unfold nor; rw [(hw x).1, dir_add, dir_two, mul_one]

theorem psh_zero (i) : D.psh e1 e2 v 0 i = D.nor e1 e2 v i := by
  funext x; unfold psh nor mix; congr 3; ring

theorem cont_psh (i) : Continuous fun q : ℝ × ℝ => D.psh e1 e2 v q.1 i q.2 := by
  have ca := D.cont_a i
  have cb := D.cont_b i
  have a : Continuous fun q : ℝ × ℝ => (Complex.I * dir (D.mix q.1 i q.2), (0:ℝ)) := by
    refine (continuous_const.mul (dir_cont.comp ?_)).prodMk continuous_const
    unfold mix; fun_prop
  have b := continuous_pt (e1 := e1) (e2 := e2) (v := v)
  exact Continuous.comp (g := fun q : ℂ × ℝ => pt e1 e2 v q.1 q.2) (f := fun q : ℝ × ℝ => (Complex.I * dir (D.mix q.1 i q.2), (0:ℝ))) b a

theorem per_psh (l : ℝ) (i) : Function.Periodic (D.psh e1 e2 v l i) (D.P i) := fun x => by
  obtain ⟨w, hw⟩ := D.pab i
  have : D.mix l i (x + D.P i) = D.mix l i x + 2 * w := by unfold mix; rw [(hw x).1, (hw x).2]; ring
  unfold psh; rw [this, dir_add, dir_two, mul_one]

theorem per_cno (i) : Function.Periodic (D.cno e1 e2 v i) (D.P i) := fun x => by
  unfold cno; rw [D.ph i x]

theorem exists_shift (i : Fin n) (x : ℝ) : ∃ m : ℤ, x + m * D.P i ∈ Icc (0:ℝ) (D.P i) := by
  have P0 : (0:ℝ) < D.P i := by exact_mod_cast D.P_pos i
  refine ⟨-⌊x / D.P i⌋, ?_, ?_⟩
  · have := (le_div_iff₀ P0).1 (Int.floor_le (x / D.P i)); push_cast; linarith
  · have := (div_lt_iff₀ P0).1 (Int.lt_floor_add_one (x / D.P i)); push_cast; linarith

set_option maxHeartbeats 2000000 in
/-- **The push-off along the normal is disjoint from the component**: at all times for the direction `b`, and at time 1 for all
directions between `a` and `b`. -/
theorem push_disjoint (F : Frame e1 e2 v) (i : Fin n) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ I01, ∀ l ∈ I01, (l = 1 ∨ t = 1) → ∀ x y,
    D.fam e1 e2 v t i x ≠ D.fam e1 e2 v t i y + ε • D.psh e1 e2 v l i y := by
  have cf := D.cont_fam (e1 := e1) (e2 := e2) (v := v) i
  have cn := D.cont_psh (e1 := e1) (e2 := e2) (v := v) i
  set S : Set (ℝ × ℝ) := (I01 ×ˢ I01) ∩ ({q | q.2 = 1} ∪ {q | q.1 = 1}) with hS
  have KS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_fst continuous_const))
  have K : IsCompact (S ×ˢ Icc (0:ℝ) (D.P i) ×ˢ Icc (0:ℝ) (D.P i)) := KS.prod (isCompact_Icc.prod isCompact_Icc)
  have q0 := D.q0 i
  have q1 := D.q1
  have main : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ q ∈ S ×ˢ Icc (0:ℝ) (D.P i) ×ˢ Icc (0:ℝ) (D.P i), q.1 ∈ S → ε ≠ 0 →
      D.fam e1 e2 v q.1.1 i q.2.1 ≠ D.fam e1 e2 v q.1.1 i q.2.2 + ε • D.psh e1 e2 v q.1.2 i q.2.2 := by
    refine K.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨⟨t0, l0⟩, x0, y0⟩ := q
    obtain ⟨⟨⟨ht0, hl0⟩, hS0⟩, -, -⟩ := hq
    by_cases eq : D.fam e1 e2 v t0 i x0 = D.fam e1 e2 v t0 i y0
    · obtain ⟨-, m, hm⟩ := D.fam_simple F ht0 i i x0 y0 eq
      set p : ℝ := m * D.P i with hp
      set A := min x0 (y0 + p) with hA
      set B := max x0 (y0 + p) with hB
      have AB : A ≤ B := min_le_max
      have hm' : ∀ w ∈ Icc A B, D.fam e1 e2 v t0 i w = D.fam e1 e2 v t0 i A := fun w hw => by
        rw [hm w hw, hm A ⟨le_rfl, AB⟩]
      obtain ⟨rb, ra⟩ := D.rest_ab i (t := t0) (fun w hw => (F.pt_inj (hm' w hw)).1) (fun w hw => (F.pt_inj (hm' w hw)).2)
      set η := (1/2 - q)/4 with hη
      have η0 : 0 < η := by rw [hη]; linarith
      obtain ⟨δ1, δ10, n1⟩ := near_rest (D.cont_b i) AB rb η η0
      obtain ⟨δ2, δ20, n2⟩ : ∃ δ > 0, t0 = 1 → ∀ x, A - δ < x → x < B + δ → |D.a i x - D.a i A| < η := by
        by_cases c : t0 = 1
        · obtain ⟨δ, h, k⟩ := near_rest (D.cont_a i) AB (ra (Or.inr c)) η η0
          exact ⟨δ, h, fun _ => k⟩
        · exact ⟨1, one_pos, fun h => absurd h c⟩
      set δ := min δ1 δ2 with hδ
      have δ0 : 0 < δ := lt_min δ10 δ20
      have dl1 : δ ≤ δ1 := min_le_left _ _
      have dl2 : δ ≤ δ2 := min_le_right _ _
      have ev : ∀ᶠ z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) in 𝓝 ((0:ℝ), ((t0, l0), x0, y0)), |z.2.2.1 - x0| < δ ∧ |z.2.2.2 - y0| < δ ∧ (t0 ≠ 1 → z.2.1.1 ≠ 1) := by
        have c1 : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => |z.2.2.1 - x0| := by fun_prop
        have c2 : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => |z.2.2.2 - y0| := by fun_prop
        have c3 : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => z.2.1.1 := by fun_prop
        refine (c1.continuousAt.eventually_lt continuousAt_const (by simpa using δ0)).and
          ((c2.continuousAt.eventually_lt continuousAt_const (by simpa using δ0)).and ?_)
        by_cases c : t0 = 1
        · exact Eventually.of_forall fun z h => absurd c h
        · exact (c3.continuousAt.eventually_ne (by simpa using c)).mono fun z h _ => h
      filter_upwards [ev] with z hz hzS ε0 e
      obtain ⟨ε, ⟨t, l⟩, x, y⟩ := z
      obtain ⟨hx, hy, ht1⟩ := hz
      obtain ⟨⟨htI, hlI⟩, hlt⟩ := hzS
      simp only at e ε0 hx hy ht1 htI hlI
      have hlt' : l = 1 ∨ t = 1 := hlt
      rw [abs_lt] at hx hy
      have mA1 := min_le_left x0 (y0+p)
      have mA2 := min_le_right x0 (y0+p)
      have mB1 := le_max_left x0 (y0+p)
      have mB2 := le_max_right x0 (y0+p)
      have rng : ∀ w ∈ uIcc x (y + p), A - δ < w ∧ w < B + δ := fun w hw => by
        rw [mem_uIcc] at hw
        rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
      have per : D.fam e1 e2 v t i (y + p) = D.fam e1 e2 v t i y := by
        rw [hp]; exact ((D.fam_per t i).int_mul m) y
      have pern : D.psh e1 e2 v l i (y + p) = D.psh e1 e2 v l i y := by
        rw [hp]; exact ((D.per_psh l i).int_mul m) y
      rw [← per, ← pern] at e
      refine D.no_near i x (y + p) ε (D.mix l i (y + p)) (q + 2 * η) ε0 (by rw [hη]; linarith) (by linarith) (fun w hw _ => ?_) ?_
      · obtain ⟨w1, w2⟩ := rng w hw
        obtain ⟨y1, y2⟩ := rng (y+p) right_mem_uIcc
        have b1 := n1 w (by linarith) (by linarith)
        have b2 := n1 (y+p) (by linarith) (by linarith)
        have ab := D.ab i w
        rw [abs_lt] at b1 b2
        rw [abs_le] at ab
        by_cases c : t0 = 1
        · have a1 := n2 c w (by linarith) (by linarith)
          have a2 := n2 c (y+p) (by linarith) (by linarith)
          rw [abs_lt] at a1 a2
          obtain ⟨l1, l2⟩ := hlI
          unfold mix
          have e : D.a i w - ((1-l) * D.a i (y+p) + l * D.b i (y+p)) = (1-l) * (D.a i w - D.a i (y+p)) + l * (D.a i w - D.b i (y+p)) := by ring
          rw [e, abs_le]
          constructor <;> nlinarith
        · have l1 : l = 1 := hlt'.resolve_right (ht1 c)
          unfold mix
          rw [l1, abs_le]; constructor <;> linarith
      · unfold fam psh at e
        rw [pt_smul, pt_add] at e
        rw [(F.pt_inj e).1]; ring
    · have c1 : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => D.fam e1 e2 v z.2.1.1 i z.2.2.1 :=
        Continuous.comp (g := fun q : ℝ × ℝ => D.fam e1 e2 v q.1 i q.2) cf (f := fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => (z.2.1.1, z.2.2.1)) (by fun_prop)
      have c2 : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => D.fam e1 e2 v z.2.1.1 i z.2.2.2 :=
        Continuous.comp (g := fun q : ℝ × ℝ => D.fam e1 e2 v q.1 i q.2) cf (f := fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => (z.2.1.1, z.2.2.2)) (by fun_prop)
      have c3 : Continuous fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => D.psh e1 e2 v z.2.1.2 i z.2.2.2 :=
        Continuous.comp (g := fun q : ℝ × ℝ => D.psh e1 e2 v q.1 i q.2) cn (f := fun z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) => (z.2.1.2, z.2.2.2)) (by fun_prop)
      have : ∀ᶠ z : ℝ × ((ℝ × ℝ) × ℝ × ℝ) in 𝓝 ((0:ℝ), ((t0, l0), x0, y0)),
          D.fam e1 e2 v z.2.1.1 i z.2.2.1 ≠ D.fam e1 e2 v z.2.1.1 i z.2.2.2 + z.1 • D.psh e1 e2 v z.2.1.2 i z.2.2.2 := by
        refine c1.continuousAt.ne_iff_eventually_ne (c2.add (continuous_fst.smul c3)).continuousAt |>.1 ?_
        simpa using eq
      exact this.mono fun z hz _ _ => hz
  filter_upwards [main.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h ε0 t ht l hl hlt x y e
  obtain ⟨m, hm⟩ := D.exists_shift i x
  obtain ⟨k, hk⟩ := D.exists_shift i y
  have mS : (t, l) ∈ S := ⟨⟨ht, hl⟩, hlt⟩
  refine h ((t, l), x + m * D.P i, y + k * D.P i) ⟨mS, hm, hk⟩ mS (ne_of_gt ε0) ?_
  have a := (D.fam_per (e1 := e1) (e2 := e2) (v := v) t i).int_mul m x
  have b := (D.fam_per (e1 := e1) (e2 := e2) (v := v) t i).int_mul k y
  have c := (D.per_psh (e1 := e1) (e2 := e2) (v := v) l i).int_mul k y
  simp only [a, b, c, e]

/-- Push-offs of different components by a bounded field stay disjoint. -/
theorem push_other (F : Frame e1 e2 v) {i j : Fin n} (ij : i ≠ j) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ I01, ∀ x y,
    D.fam e1 e2 v t i x ≠ D.fam e1 e2 v t j y + (t * ε) • D.cno e1 e2 v j y := by
  have cfi := D.cont_fam (e1 := e1) (e2 := e2) (v := v) i
  have cfj := D.cont_fam (e1 := e1) (e2 := e2) (v := v) j
  have cn := D.cont_cno (e1 := e1) (e2 := e2) (v := v) j
  have K : IsCompact (I01 ×ˢ Icc (0:ℝ) (D.P i) ×ˢ Icc (0:ℝ) (D.P j)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have main : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ q ∈ I01 ×ˢ Icc (0:ℝ) (D.P i) ×ˢ Icc (0:ℝ) (D.P j),
      D.fam e1 e2 v q.1 i q.2.1 ≠ D.fam e1 e2 v q.1 j q.2.2 + (q.1 * ε) • D.cno e1 e2 v j q.2.2 := by
    refine K.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨t0, x0, y0⟩ := q
    obtain ⟨ht0, -, -⟩ := hq
    have eq : D.fam e1 e2 v t0 i x0 ≠ D.fam e1 e2 v t0 j y0 := fun e => ij (D.fam_simple F ht0 i j x0 y0 e).1
    have c1 : Continuous fun z : ℝ × (ℝ × ℝ × ℝ) => D.fam e1 e2 v z.2.1 i z.2.2.1 :=
      Continuous.comp (g := fun q : ℝ × ℝ => D.fam e1 e2 v q.1 i q.2) cfi (f := fun z : ℝ × (ℝ × ℝ × ℝ) => (z.2.1, z.2.2.1)) (by fun_prop)
    have c2 : Continuous fun z : ℝ × (ℝ × ℝ × ℝ) => D.fam e1 e2 v z.2.1 j z.2.2.2 :=
      Continuous.comp (g := fun q : ℝ × ℝ => D.fam e1 e2 v q.1 j q.2) cfj (f := fun z : ℝ × (ℝ × ℝ × ℝ) => (z.2.1, z.2.2.2)) (by fun_prop)
    have c3 : Continuous fun z : ℝ × (ℝ × ℝ × ℝ) => (z.2.1 * z.1) • D.cno e1 e2 v j z.2.2.2 := by fun_prop
    refine c1.continuousAt.ne_iff_eventually_ne (c2.add c3).continuousAt |>.1 ?_
    simpa using eq
  filter_upwards [main.filter_mono nhdsWithin_le_nhds] with ε h t ht x y e
  obtain ⟨m, hm⟩ := D.exists_shift i x
  obtain ⟨k, hk⟩ := D.exists_shift j y
  refine h (t, x + m * D.P i, y + k * D.P j) ⟨ht, hm, hk⟩ ?_
  have a := (D.fam_per (e1 := e1) (e2 := e2) (v := v) t i).int_mul m x
  have b := (D.fam_per (e1 := e1) (e2 := e2) (v := v) t j).int_mul k y
  have c := (D.per_cno (e1 := e1) (e2 := e2) (v := v) j).int_mul k y
  simp only [a, b, c, e]
end Cells
end Ropelength
