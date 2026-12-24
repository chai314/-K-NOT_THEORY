import Ropelength.Published
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace Ropelength

noncomputable section

/-! Auxiliary material. For a curve `g`, `plDd g x z` is the distance from `g z` to the image
of `[0,x]`, and `plPsi g P s` is the integral over one period of `Dd(0,z) - Dd(s,z)`. -/

def plDd (g : ℝ → E3) (x z : ℝ) : ℝ :=
  sInf ((fun r : ℝ => ‖g (r * x) - g z‖) '' Icc (0:ℝ) 1)

def plPsi (g : ℝ → E3) (P s : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..P, (plDd g 0 z - plDd g s z)

def plLift (g : ℝ → E3) (P x : ℝ) : ℝ :=
  plPsi g P (x - ⌊x / P⌋ * P) + plPsi g P P * ((⌊x / P⌋ : ℤ) : ℝ)

def plQ1 (G : ℝ → ℝ → E3) (P : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℝ :=
  plPsi (G p.1) P (p.2 - m * P) + plPsi (G p.1) P P * (m : ℝ)

def plQ2 (G : ℝ → ℝ → E3) (P : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℝ :=
  plPsi (G p.1) P (p.2 - m * P + P) + plPsi (G p.1) P P * ((m : ℝ) - 1)

def plQ (G : ℝ → ℝ → E3) (P : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ (m : ℝ) * P then plQ2 G P m p else plQ1 G P m p

lemma plDd_nonneg (g : ℝ → E3) (x z : ℝ) : 0 ≤ plDd g x z := by
  unfold plDd
  apply Real.sInf_nonneg
  rintro _ ⟨r, -, rfl⟩
  exact norm_nonneg _

lemma plBdd (g : ℝ → E3) (z : ℝ) (s : Set ℝ) :
    BddBelow ((fun w => ‖g w - g z‖) '' s) :=
  ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _⟩

lemma plDd_eq (g : ℝ → E3) {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    plDd g x z = sInf ((fun w => ‖g w - g z‖) '' Icc 0 x) := by
  have h : (fun r : ℝ => r * x) '' Icc (0:ℝ) 1 = Icc 0 x := by
    have := Set.image_mul_right_Icc (a := (0:ℝ)) (b := 1) (c := x) zero_le_one hx
    simpa using this
  unfold plDd
  congr 1
  rw [show (fun r : ℝ => ‖g (r * x) - g z‖) = (fun w => ‖g w - g z‖) ∘ (fun r : ℝ => r * x) from rfl,
    Set.image_comp, h]

lemma plDd_anti (g : ℝ → E3) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (z : ℝ) :
    plDd g y z ≤ plDd g x z := by
  rw [plDd_eq g hx z, plDd_eq g (hx.trans hxy) z]
  exact csInf_le_csInf (plBdd g z _) ⟨_, x, ⟨hx, le_rfl⟩, rfl⟩
    (Set.image_mono (Icc_subset_Icc le_rfl hxy))

lemma plDd_zero_self (g : ℝ → E3) {b w : ℝ} (hb : 0 ≤ b) (hw : w ∈ Icc 0 b) :
    plDd g b w = 0 := by
  rw [plDd_eq g hb w]
  apply le_antisymm
  · have := csInf_le (plBdd g w (Icc 0 b)) (⟨w, hw, rfl⟩ : _ ∈ (fun v => ‖g v - g w‖) '' Icc 0 b)
    simpa using this
  · apply Real.sInf_nonneg
    rintro _ ⟨v, -, rfl⟩
    exact norm_nonneg _

lemma plDd_rest (g : ℝ → E3) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : ∀ w ∈ Icc a b, g w = g a) (z : ℝ) : plDd g b z = plDd g a z := by
  apply le_antisymm (plDd_anti g ha hab z)
  rw [plDd_eq g ha z, plDd_eq g (ha.trans hab) z]
  apply le_csInf
  · exact ⟨_, 0, ⟨le_rfl, ha.trans hab⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    by_cases hwa : w ≤ a
    · exact csInf_le (plBdd g z _) ⟨w, ⟨hw.1, hwa⟩, rfl⟩
    · have hgw : g w = g a := hr w ⟨le_of_lt (not_le.1 hwa), hw.2⟩
      have := csInf_le (plBdd g z (Icc 0 a)) (⟨a, ⟨ha, le_rfl⟩, rfl⟩ :
        _ ∈ (fun v => ‖g v - g z‖) '' Icc 0 a)
      simpa [hgw] using this

lemma plDd_pos (g : ℝ → E3) (hg : Continuous g) {a w : ℝ} (ha : 0 ≤ a)
    (hw : ∀ v ∈ Icc 0 a, g v ≠ g w) : 0 < plDd g a w := by
  rw [plDd_eq g ha w]
  have hcpt : IsCompact ((fun v => ‖g v - g w‖) '' Icc 0 a) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨v, hv, hveq⟩ := hcpt.sInf_mem ⟨_, 0, ⟨le_rfl, ha⟩, rfl⟩
  rw [← hveq]
  exact norm_pos_iff.2 (sub_ne_zero.2 (hw v hv))

lemma plDd_cont (g : ℝ → E3) (hg : Continuous g) :
    Continuous fun p : ℝ × ℝ => plDd g p.1 p.2 := by
  unfold plDd
  refine IsCompact.continuous_sInf (f := fun (p : ℝ × ℝ) (r : ℝ) => ‖g (r * p.1) - g p.2‖)
    isCompact_Icc ?_
  show Continuous fun q : (ℝ × ℝ) × ℝ => ‖g (q.2 * q.1.1) - g q.1.2‖
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => q.2 * q.1.1 := by fun_prop
  have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 := by fun_prop
  exact ((hg.comp h1).sub (hg.comp h2)).norm

lemma plDd_cont3 (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) :
    Continuous fun p : ℝ × ℝ × ℝ => plDd (G p.1) p.2.1 p.2.2 := by
  unfold plDd
  refine IsCompact.continuous_sInf
    (f := fun (p : ℝ × ℝ × ℝ) (r : ℝ) => ‖G p.1 (r * p.2.1) - G p.1 p.2.2‖) isCompact_Icc ?_
  show Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => ‖G q.1.1 (q.2 * q.1.2.1) - G q.1.1 q.1.2.2‖
  have h1 : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => ((q.1.1, q.2 * q.1.2.1) : ℝ × ℝ) := by fun_prop
  have h2 : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => ((q.1.1, q.1.2.2) : ℝ × ℝ) := by fun_prop
  exact ((cG.comp h1).sub (cG.comp h2)).norm

lemma plDd_zcont (g : ℝ → E3) (hg : Continuous g) (s : ℝ) :
    Continuous fun z => plDd g s z := by
  have h : Continuous fun z : ℝ => ((s, z) : ℝ × ℝ) := continuous_const.prodMk continuous_id
  have H := (plDd_cont g hg).comp h
  exact H

lemma plPsi_zero (g : ℝ → E3) (P : ℝ) : plPsi g P 0 = 0 := by
  unfold plPsi
  simp

lemma plPsi_cont (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) (P : ℝ) :
    Continuous fun p : ℝ × ℝ => plPsi (G p.1) P p.2 := by
  have D := plDd_cont3 G cG
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => ((q.1.1, (0:ℝ), q.2) : ℝ × ℝ × ℝ) := by fun_prop
  have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.1.2, q.2) : ℝ × ℝ × ℝ) := by fun_prop
  have D1 := D.comp h1
  have D2 := D.comp h2
  have hf := D1.sub D2
  unfold plPsi
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (z : ℝ) => plDd (G p.1) 0 z - plDd (G p.1) p.2 z) hf 0 P

lemma plPsi_mono (g : ℝ → E3) (hg : Continuous g) {P a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbP : b ≤ P) : plPsi g P a ≤ plPsi g P b := by
  unfold plPsi
  apply intervalIntegral.integral_mono_on (ha.trans (hab.trans hbP))
  · exact ((plDd_zcont g hg 0).sub (plDd_zcont g hg a)).intervalIntegrable _ _
  · exact ((plDd_zcont g hg 0).sub (plDd_zcont g hg b)).intervalIntegrable _ _
  · intro z _
    show plDd g 0 z - plDd g a z ≤ plDd g 0 z - plDd g b z
    have := plDd_anti g ha hab z
    linarith

lemma plPsi_rest (g : ℝ → E3) {P a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : ∀ w ∈ Icc a b, g w = g a) : plPsi g P a = plPsi g P b := by
  unfold plPsi
  simp only [plDd_rest g ha hab hr]

lemma plInt_pos {P : ℝ} (hP : 0 < P) (f : ℝ → ℝ) (hf : Continuous f) (hnn : ∀ z, 0 ≤ f z)
    {w : ℝ} (hw0 : 0 < w) (hwP : w ≤ P) (hfw : 0 < f w) :
    0 < ∫ z in (0:ℝ)..P, f z := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z, dist z w < δ → 0 < f z := by
    have h := (hf.tendsto w).eventually (lt_mem_nhds hfw)
    obtain ⟨δ, hδ, h'⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨δ, hδ, fun z hz => h' hz⟩
  set a := max 0 (w - δ / 2) with ha_def
  set b := min P (w + δ / 2) with hb_def
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb : b ≤ P := min_le_left _ _
  have hab : a < b := by
    apply lt_min
    · exact lt_of_lt_of_le (max_lt hw0 (by linarith)) hwP
    · exact max_lt (by linarith) (by linarith)
  have hpos : ∀ z ∈ Ioo a b, 0 < f z := by
    intro z hz
    apply hball
    rw [Real.dist_eq, abs_lt]
    have h1 : w - δ / 2 ≤ a := le_max_right _ _
    have h2 : b ≤ w + δ / 2 := min_le_right _ _
    constructor <;> linarith [hz.1, hz.2]
  have hint : 0 < ∫ z in a..b, f z :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) hpos hab
  have h1 : 0 ≤ ∫ z in (0:ℝ)..a, f z :=
    intervalIntegral.integral_nonneg ha0 (fun u _ => hnn u)
  have h2 : 0 ≤ ∫ z in b..P, f z :=
    intervalIntegral.integral_nonneg hb (fun u _ => hnn u)
  have hi : ∀ u v, IntervalIntegrable f volume u v := fun u v => hf.intervalIntegrable u v
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a P)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b P)
  linarith

lemma plComb (g : ℝ → E3) (hg : Continuous g) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic g P)
    (hsim : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyP : y ≤ P) (hne : g x ≠ g y) :
    ∃ w ∈ Icc x y, ∀ v ∈ Icc 0 x, g v ≠ g w := by
  by_contra H
  push_neg at H
  obtain ⟨v, hv, hvy⟩ := H y ⟨hxy, le_rfl⟩
  obtain ⟨m, hm⟩ := hsim v y hvy
  rcases le_or_lt 0 m with hm0 | hm0
  · apply hne
    have hmP0 : (0:ℝ) ≤ m * P := mul_nonneg (by exact_mod_cast hm0) hP.le
    have hxmem : x ∈ uIcc v (y + m * P) := by
      rw [Set.mem_uIcc]
      left
      exact ⟨hv.2, by linarith⟩
    exact (hm x hxmem).trans hvy
  · have hm1 : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hmP1 : (m:ℝ) * P ≤ -P := by
      have := mul_le_mul_of_nonneg_right hm1 hP.le
      linarith
    have hPmem : P + m * P ∈ uIcc v (y + m * P) := by
      rw [Set.mem_uIcc]
      right
      exact ⟨by linarith, by linarith [hv.1]⟩
    have hGP : g P = g y := by
      have e1 : g (P + m * P) = g P := hper.int_mul m P
      rw [← e1, hm _ hPmem, hvy]
    have key : ∀ w ∈ Icc x y, g w = g x ∨ g w = g y := by
      intro w hw
      obtain ⟨u, hu, hug⟩ := H w hw
      obtain ⟨m', hm'⟩ := hsim u w hug
      rcases le_or_lt 0 m' with h0 | h0
      · left
        have hm'0 : (0:ℝ) ≤ m' * P := mul_nonneg (by exact_mod_cast h0) hP.le
        have hxmem : x ∈ uIcc u (w + m' * P) := by
          rw [Set.mem_uIcc]
          left
          exact ⟨hu.2, by linarith [hw.1]⟩
        exact hug.symm.trans (hm' x hxmem).symm
      · right
        have hm1' : (m':ℝ) ≤ -1 := by exact_mod_cast (show m' ≤ -1 by omega)
        have hm'P : (m':ℝ) * P ≤ -P := by
          have := mul_le_mul_of_nonneg_right hm1' hP.le
          linarith
        have hmem : P + m' * P ∈ uIcc u (w + m' * P) := by
          rw [Set.mem_uIcc]
          right
          exact ⟨by linarith [hw.2], by linarith [hu.1]⟩
        have e1 : g (P + m' * P) = g P := hper.int_mul m' P
        have e2 : g (P + m' * P) = g u := hm' _ hmem
        exact hug.symm.trans (e2.symm.trans (e1.trans hGP))
    have hc : 0 < ‖g y - g x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    have hcon : ContinuousOn (fun s => ‖g s - g x‖) (Icc x y) :=
      ((hg.sub continuous_const).norm).continuousOn
    have hmem : ‖g y - g x‖ / 2 ∈
        Icc ((fun s => ‖g s - g x‖) x) ((fun s => ‖g s - g x‖) y) := by
      simp only [sub_self, norm_zero]
      constructor <;> linarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc hxy hcon hmem
    simp only at hsv
    rcases key s hs with h1 | h1
    · rw [h1, sub_self, norm_zero] at hsv
      linarith
    · rw [h1] at hsv
      linarith

lemma plCore (g : ℝ → E3) (hg : Continuous g) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic g P)
    (hsim : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbP : b ≤ P) (hne : g a ≠ g b) :
    plPsi g P a < plPsi g P b := by
  obtain ⟨w, hw, hwv⟩ := plComb g hg hP hper hsim ha hab hbP hne
  have hw0 : 0 < w := by
    rcases (ha.trans hw.1).eq_or_lt with h | h
    · exact absurd (congrArg g h) (hwv 0 ⟨le_rfl, ha⟩)
    · exact h
  have hwP : w ≤ P := hw.2.trans hbP
  have hnn : ∀ z, 0 ≤ plDd g a z - plDd g b z := fun z => sub_nonneg.2 (plDd_anti g ha hab z)
  have hfw : 0 < plDd g a w - plDd g b w := by
    have h1 := plDd_pos g hg ha hwv
    have h2 := plDd_zero_self g (ha.trans hab) ⟨hw0.le, hw.2⟩
    linarith
  have hint : 0 < ∫ z in (0:ℝ)..P, (plDd g a z - plDd g b z) :=
    plInt_pos hP _ ((plDd_zcont g hg a).sub (plDd_zcont g hg b)) hnn hw0 hwP hfw
  have hdiff : plPsi g P b - plPsi g P a = ∫ z in (0:ℝ)..P, (plDd g a z - plDd g b z) := by
    unfold plPsi
    have h1 : IntervalIntegrable (fun z => plDd g 0 z - plDd g b z) volume 0 P :=
      ((plDd_zcont g hg 0).sub (plDd_zcont g hg b)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z => plDd g 0 z - plDd g a z) volume 0 P :=
      ((plDd_zcont g hg 0).sub (plDd_zcont g hg a)).intervalIntegrable _ _
    have e : (fun z => plDd g a z - plDd g b z) =
        fun z => (plDd g 0 z - plDd g b z) - (plDd g 0 z - plDd g a z) := by
      funext z; ring
    rw [e, intervalIntegral.integral_sub h1 h2]
  linarith

lemma plred_bounds {P : ℝ} (hP : 0 < P) (x : ℝ) :
    0 ≤ x - ⌊x / P⌋ * P ∧ x - ⌊x / P⌋ * P < P := by
  have h1 := (le_div_iff₀ hP).1 (Int.floor_le (x / P))
  have h2 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (x / P))
  constructor <;> linarith

lemma per_sub (g : ℝ → E3) {P : ℝ} (hper : Function.Periodic g P) (n : ℤ) (z : ℝ) :
    g (z - n * P) = g z := by
  have h := hper.int_mul n (z - n * P)
  rw [sub_add_cancel] at h
  exact h.symm

lemma plfloor_eq {P x : ℝ} (hP : 0 < P) {k : ℤ} (h1 : (k:ℝ) * P ≤ x)
    (h2 : x < ((k:ℝ) + 1) * P) : ⌊x / P⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hP]; exact h1
  · rw [div_lt_iff₀ hP]; exact h2

lemma const_period (g : ℝ → E3) {P : ℝ} (hP : 0 < P) (hper : Function.Periodic g P) (c : ℝ)
    (h : ∀ w ∈ Icc c (c + P), g w = g c) (z : ℝ) : g z = g c := by
  have h1' := (le_div_iff₀ hP).1 (Int.floor_le ((z - c) / P))
  have h2' := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one ((z - c) / P))
  have hw := h (z - ⌊(z - c) / P⌋ * P) ⟨by linarith, by linarith⟩
  exact (per_sub g hper _ z).symm.trans hw

lemma plLift_shift (g : ℝ → E3) {P : ℝ} (hP : 0 < P) (x : ℝ) (k : ℤ) :
    plLift g P (x + k * P) = plLift g P x + plPsi g P P * k := by
  have hfl : ⌊(x + k * P) / P⌋ = ⌊x / P⌋ + k := by
    have e : (x + k * P) / P = x / P + k := by
      rw [add_div, mul_div_cancel_right₀ _ hP.ne']
    rw [e, Int.floor_add_intCast]
  unfold plLift
  rw [hfl]
  have e2 : x + k * P - ((⌊x / P⌋ + k : ℤ) : ℝ) * P = x - ⌊x / P⌋ * P := by
    push_cast; ring
  rw [e2]
  push_cast
  ring

lemma plLift_mono (g : ℝ → E3) (hg : Continuous g) {P : ℝ} (hP : 0 < P) {x y : ℝ}
    (hxy : x ≤ y) : plLift g P x ≤ plLift g P y := by
  have hx := plred_bounds hP x
  have hy := plred_bounds hP y
  have hk : ⌊x / P⌋ ≤ ⌊y / P⌋ := Int.floor_mono (div_le_div_of_nonneg_right hxy hP.le)
  have hL0 : 0 ≤ plPsi g P P := by
    have := plPsi_mono g hg (le_refl (0:ℝ)) hP.le le_rfl
    rwa [plPsi_zero] at this
  unfold plLift
  rcases hk.eq_or_lt with heq | hlt
  · rw [← heq] at hy ⊢
    have := plPsi_mono g hg hx.1 (show x - ⌊x / P⌋ * P ≤ y - ⌊x / P⌋ * P by linarith) hy.2.le
    linarith
  · have hk1 : (1:ℝ) ≤ ((⌊y / P⌋ : ℤ) : ℝ) - ((⌊x / P⌋ : ℤ) : ℝ) := by
      have h1 : (1:ℤ) ≤ ⌊y / P⌋ - ⌊x / P⌋ := by omega
      have h2 : ((1:ℤ):ℝ) ≤ ((⌊y / P⌋ - ⌊x / P⌋ : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hxL : plPsi g P (x - ⌊x / P⌋ * P) ≤ plPsi g P P :=
      plPsi_mono g hg hx.1 hx.2.le le_rfl
    have hyL : 0 ≤ plPsi g P (y - ⌊y / P⌋ * P) := by
      have := plPsi_mono g hg (le_refl (0:ℝ)) hy.1 hy.2.le
      rwa [plPsi_zero] at this
    have hm := mul_le_mul_of_nonneg_right hk1 hL0
    nlinarith

lemma plLift_strict (g : ℝ → E3) (hg : Continuous g) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic g P)
    (hsim : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x)
    {x y : ℝ} (hxy : x ≤ y) (hne : g x ≠ g y) : plLift g P x < plLift g P y := by
  have hx := plred_bounds hP x
  have hy := plred_bounds hP y
  have hk : ⌊x / P⌋ ≤ ⌊y / P⌋ := Int.floor_mono (div_le_div_of_nonneg_right hxy hP.le)
  have hgx0 := per_sub g hper ⌊x / P⌋ x
  have hgy0 := per_sub g hper ⌊y / P⌋ y
  have hgP : g P = g 0 := by simpa using hper 0
  have hL0 : 0 ≤ plPsi g P P := by
    have := plPsi_mono g hg (le_refl (0:ℝ)) hP.le le_rfl
    rwa [plPsi_zero] at this
  unfold plLift
  rcases hk.eq_or_lt with heq | hlt
  · rw [← heq] at hy hgy0 ⊢
    have hcore : plPsi g P (x - ⌊x / P⌋ * P) < plPsi g P (y - ⌊x / P⌋ * P) :=
      plCore g hg hP hper hsim hx.1 (by linarith) hy.2.le
        (by rw [hgx0, hgy0]; exact hne)
    linarith
  · have hk1 : (1:ℝ) ≤ ((⌊y / P⌋ : ℤ) : ℝ) - ((⌊x / P⌋ : ℤ) : ℝ) := by
      have h1 : (1:ℤ) ≤ ⌊y / P⌋ - ⌊x / P⌋ := by omega
      have h2 : ((1:ℤ):ℝ) ≤ ((⌊y / P⌋ - ⌊x / P⌋ : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hxL : plPsi g P (x - ⌊x / P⌋ * P) ≤ plPsi g P P :=
      plPsi_mono g hg hx.1 hx.2.le le_rfl
    have hyL : 0 ≤ plPsi g P (y - ⌊y / P⌋ * P) := by
      have := plPsi_mono g hg (le_refl (0:ℝ)) hy.1 hy.2.le
      rwa [plPsi_zero] at this
    have hm := mul_le_mul_of_nonneg_right hk1 hL0
    by_cases hyg : g y = g 0
    · have hne2 : g (x - ⌊x / P⌋ * P) ≠ g P := by
        rw [hgx0, hgP, ← hyg]; exact hne
      have hcore2 : plPsi g P (x - ⌊x / P⌋ * P) < plPsi g P P :=
        plCore g hg hP hper hsim hx.1 hx.2.le le_rfl hne2
      nlinarith
    · have hne3 : g 0 ≠ g (y - ⌊y / P⌋ * P) := by
        rw [hgy0]; exact Ne.symm hyg
      have hcore3 : plPsi g P 0 < plPsi g P (y - ⌊y / P⌋ * P) :=
        plCore g hg hP hper hsim (le_refl 0) hy.1 hy.2.le hne3
      rw [plPsi_zero] at hcore3
      nlinarith

lemma plLift_rest (g : ℝ → E3) (hg : Continuous g) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic g P) (hnc : ∃ z, g z ≠ g 0) {x y : ℝ} (hxy : x ≤ y)
    (hr : ∀ w ∈ Icc x y, g w = g x) : plLift g P x = plLift g P y := by
  have hx := plred_bounds hP x
  have hy := plred_bounds hP y
  have hk : ⌊x / P⌋ ≤ ⌊y / P⌋ := Int.floor_mono (div_le_div_of_nonneg_right hxy hP.le)
  have hgx0 := per_sub g hper ⌊x / P⌋ x
  have hper' : ∀ (k : ℤ) (z : ℝ), g (z + k * P) = g z := fun k z => hper.int_mul k z
  unfold plLift
  rcases hk.eq_or_lt with heq | hlt
  · rw [← heq] at hy ⊢
    have hle : x - ⌊x / P⌋ * P ≤ y - ⌊x / P⌋ * P := by linarith
    have hr' : ∀ w ∈ Icc (x - ⌊x / P⌋ * P) (y - ⌊x / P⌋ * P),
        g w = g (x - ⌊x / P⌋ * P) := by
      intro w hw
      have h2 : w + ⌊x / P⌋ * P ∈ Icc x y :=
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      calc g w = g (w + ⌊x / P⌋ * P) := (hper' _ w).symm
        _ = g x := hr _ h2
        _ = g (x - ⌊x / P⌋ * P) := (per_sub g hper _ x).symm
    rw [plPsi_rest g hx.1 hle hr']
  · set K : ℤ := ⌊x / P⌋ with hKdef
    set K' : ℤ := ⌊y / P⌋ with hK'def
    have hgx0 : g (x - K * P) = g x := per_sub g hper K x
    have hKP : x < ((K:ℝ) + 1) * P := by linarith [hx.2]
    by_cases hk2 : K + 2 ≤ K'
    · exfalso
      have hk2R : (K:ℝ) + 2 ≤ (K':ℝ) := by exact_mod_cast hk2
      have hk2P : ((K:ℝ) + 2) * P ≤ (K':ℝ) * P := mul_le_mul_of_nonneg_right hk2R hP.le
      have hcon : ∀ w ∈ Icc (((K:ℝ) + 1) * P) (((K:ℝ) + 1) * P + P),
          g w = g (((K:ℝ) + 1) * P) := by
        intro w hw
        have hxc : x ≤ ((K:ℝ) + 1) * P := hKP.le
        have hcy : ((K:ℝ) + 1) * P ≤ y := by linarith [hy.1, hk2P]
        have hwy : w ≤ y := by linarith [hw.2, hy.1, hk2P]
        exact (hr w ⟨by linarith [hw.1], hwy⟩).trans (hr _ ⟨hxc, hcy⟩).symm
      obtain ⟨z, hz⟩ := hnc
      have h1 := const_period g hP hper _ hcon z
      have h2 := const_period g hP hper _ hcon 0
      exact hz (h1.trans h2.symm)
    · have hk1 : K' = K + 1 := by omega
      have hKR : (K':ℝ) = (K:ℝ) + 1 := by rw [hk1]; push_cast; ring
      have hKRP : (K':ℝ) * P = ((K:ℝ) + 1) * P := by rw [hKR]
      have hA : plPsi g P (x - K * P) = plPsi g P P := by
        apply plPsi_rest g hx.1 hx.2.le
        intro w hw
        have hmem : w + K * P ∈ Icc x y :=
          ⟨by linarith [hw.1], by linarith [hw.2, hy.1, hKRP]⟩
        calc g w = g (w + K * P) := (hper' K w).symm
          _ = g x := hr _ hmem
          _ = g (x - K * P) := hgx0.symm
      have hB : plPsi g P 0 = plPsi g P (y - K' * P) := by
        apply plPsi_rest g (le_refl 0) hy.1
        intro w hw
        have hmemw : w + K' * P ∈ Icc x y :=
          ⟨by linarith [hw.1, hKRP, hKP], by linarith [hw.2]⟩
        have hmem0 : 0 + K' * P ∈ Icc x y :=
          ⟨by linarith [hKRP, hKP], by linarith [hy.1]⟩
        calc g w = g (w + K' * P) := (hper' K' w).symm
          _ = g x := hr _ hmemw
          _ = g (0 + K' * P) := (hr _ hmem0).symm
          _ = g 0 := hper' K' 0
      rw [hA, ← hB, plPsi_zero, hKR]
      ring

lemma plL_pos (g : ℝ → E3) (hg : Continuous g) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic g P)
    (hsim : ∀ x y, g x = g y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), g w = g x)
    (hnc : ∃ z, g z ≠ g 0) : 0 < plPsi g P P := by
  obtain ⟨z, hz⟩ := hnc
  have hx := plred_bounds hP z
  have hgz := per_sub g hper ⌊z / P⌋ z
  have hne : g 0 ≠ g (z - ⌊z / P⌋ * P) := by
    rw [hgz]; exact Ne.symm hz
  have h1 := plCore g hg hP hper hsim (le_refl 0) hx.1 hx.2.le hne
  have h2 : plPsi g P (z - ⌊z / P⌋ * P) ≤ plPsi g P P :=
    plPsi_mono g hg hx.1 hx.2.le le_rfl
  rw [plPsi_zero] at h1
  linarith

lemma plQ1_cont (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) (P : ℝ) (m : ℤ) :
    Continuous (plQ1 G P m) := by
  unfold plQ1
  have H := plPsi_cont G cG P
  have cA : Continuous fun p : ℝ × ℝ => plPsi (G p.1) P (p.2 - m * P) :=
    H.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have cL : Continuous fun p : ℝ × ℝ => plPsi (G p.1) P P :=
    H.comp (continuous_fst.prodMk continuous_const)
  exact cA.add (cL.mul continuous_const)

lemma plQ2_cont (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) (P : ℝ) (m : ℤ) :
    Continuous (plQ2 G P m) := by
  unfold plQ2
  have H := plPsi_cont G cG P
  have cB : Continuous fun p : ℝ × ℝ => plPsi (G p.1) P (p.2 - m * P + P) :=
    H.comp (continuous_fst.prodMk ((continuous_snd.sub continuous_const).add continuous_const))
  have cL : Continuous fun p : ℝ × ℝ => plPsi (G p.1) P P :=
    H.comp (continuous_fst.prodMk continuous_const)
  exact cB.add (cL.mul continuous_const)

lemma plQ_cont (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) (P : ℝ) (m : ℤ) :
    Continuous (plQ G P m) := by
  unfold plQ
  refine Continuous.if_le (plQ2_cont G cG P m) (plQ1_cont G cG P m) continuous_snd
    continuous_const ?_
  intro p hp
  have hp' : p.2 = (m:ℝ) * P := hp
  unfold plQ1 plQ2
  rw [show p.2 - (m:ℝ) * P + P = P by rw [hp']; ring,
    show p.2 - (m:ℝ) * P = 0 by rw [hp']; ring, plPsi_zero]
  ring

lemma plLift_cont (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) {P : ℝ}
    (hP : 0 < P) : Continuous fun p : ℝ × ℝ => plLift (G p.1) P p.2 := by
  refine continuous_iff_continuousAt.2 fun p0 => ?_
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (m:ℝ) * P ≤ p0.2 ∧ p0.2 < ((m:ℝ) + 1) * P :=
    ⟨⌊p0.2 / P⌋, (le_div_iff₀ hP).1 (Int.floor_le (p0.2 / P)),
      (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (p0.2 / P))⟩
  have hev : ∀ᶠ p in 𝓝 p0, p.2 ∈ Ioo ((m:ℝ) * P - P) (((m:ℝ) + 1) * P) :=
    (continuous_snd.tendsto p0).eventually (Ioo_mem_nhds (by linarith) hm2)
  refine ((plQ_cont G cG P m)).continuousAt.congr ?_
  filter_upwards [hev] with p hp
  obtain ⟨hp1, hp2⟩ := hp
  show plQ G P m p = plLift (G p.1) P p.2
  by_cases h : p.2 ≤ (m:ℝ) * P
  · rcases lt_or_eq_of_le h with hlt | heq
    · have hfl : ⌊p.2 / P⌋ = m - 1 :=
        plfloor_eq hP (by push_cast; linarith) (by push_cast; linarith)
      unfold plQ plQ2 plLift
      rw [if_pos h, hfl, show p.2 - ((m - 1 : ℤ) : ℝ) * P = p.2 - m * P + P by push_cast; ring]
      push_cast
      ring
    · have hfl : ⌊p.2 / P⌋ = m := plfloor_eq hP (le_of_eq heq.symm) hp2
      unfold plQ plQ2 plLift
      rw [if_pos h, hfl, heq]
      simp only [sub_self, zero_add, plPsi_zero]
      ring
  · have hfl : ⌊p.2 / P⌋ = m :=
      plfloor_eq hP (le_of_lt (not_le.1 h)) hp2
    unfold plQ plQ1 plLift
    rw [if_neg h, hfl]

theorem exists_param {P : ℝ} (P0 : 0 < P) (G : ℝ → ℝ → E3) (cG : Continuous fun q : ℝ × ℝ => G q.1 q.2) (per : ∀ t, Function.Periodic (G t) P)
    (simple : ∀ t ∈ I01, ∀ x y, G t x = G t y → ∃ m : ℤ, ∀ w ∈ uIcc x (y + m * P), G t w = G t x)
    (nc : ∀ t ∈ I01, ∃ x, G t x ≠ G t 0) :
    ∃ φ : ℝ → ℝ → ℝ, ContinuousOn (fun q : ℝ × ℝ => φ q.1 q.2) (I01 ×ˢ univ) ∧ ∀ t ∈ I01, Monotone (φ t) ∧ (∀ x, φ t (x + P) = φ t x + 1) ∧
      (∀ x y, φ t x = φ t y → G t x = G t y) ∧ ∀ x y, x ≤ y → (∀ w ∈ Icc x y, G t w = G t x) → φ t x = φ t y := by
  have hGc : ∀ t, Continuous (G t) := fun t => cG.comp (continuous_const.prodMk continuous_id)
  have hLpos : ∀ t ∈ I01, 0 < plPsi (G t) P P := fun t ht =>
    plL_pos (G t) (hGc t) P0 (per t) (simple t ht) (nc t ht)
  have hLc : Continuous fun q : ℝ × ℝ => plPsi (G q.1) P P :=
    (plPsi_cont G cG P).comp (continuous_fst.prodMk continuous_const)
  refine ⟨fun t x => plLift (G t) P x / plPsi (G t) P P, ?_, ?_⟩
  · show ContinuousOn (fun q : ℝ × ℝ => plLift (G q.1) P q.2 / plPsi (G q.1) P P) (I01 ×ˢ univ)
    exact ContinuousOn.div (plLift_cont G cG P0).continuousOn hLc.continuousOn
      (fun q hq => (hLpos q.1 hq.1).ne')
  · intro t ht
    have hL := hLpos t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hxy
      show plLift (G t) P x / plPsi (G t) P P ≤ plLift (G t) P y / plPsi (G t) P P
      exact div_le_div_of_nonneg_right (plLift_mono (G t) (hGc t) P0 hxy) hL.le
    · intro x
      show plLift (G t) P (x + P) / plPsi (G t) P P = plLift (G t) P x / plPsi (G t) P P + 1
      have h := plLift_shift (G t) P0 x 1
      simp only [Int.cast_one, one_mul, mul_one] at h
      rw [h]
      field_simp
    · intro x y h
      have h' : plLift (G t) P x / plPsi (G t) P P = plLift (G t) P y / plPsi (G t) P P := h
      by_contra hne
      rcases le_total x y with hxy | hxy
      · have hlt := plLift_strict (G t) (hGc t) P0 (per t) (simple t ht) hxy hne
        have := (div_lt_div_iff_of_pos_right hL).2 hlt
        linarith
      · have hlt := plLift_strict (G t) (hGc t) P0 (per t) (simple t ht) hxy (Ne.symm hne)
        have := (div_lt_div_iff_of_pos_right hL).2 hlt
        linarith
    · intro x y hxy hr
      show plLift (G t) P x / plPsi (G t) P P = plLift (G t) P y / plPsi (G t) P P
      rw [plLift_rest (G t) (hGc t) P0 (per t) (nc t ht) hxy hr]

end

end Ropelength
