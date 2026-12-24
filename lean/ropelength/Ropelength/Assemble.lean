/- The cells of a family of tracks. -/
import Ropelength.Track
open Real Set Filter
open scoped Topology

namespace Ropelength
namespace Track
variable {M q : ℝ}

section
variable (T : Track M q)
/-- the parameter on the link -/
noncomputable def sig : ℝ → ℝ := zig T.pos (fun k _ => T.S (k+1))
theorem s1 (k) : T.pos k 1 = T.S (k+1) := T.pos_one k
theorem s2 (k) : T.S (k+1) = T.pos (k+1) 0 := (T.pos_zero _).symm
theorem sig_even (k : ℤ) {x : ℝ} (hx : x ∈ Icc (2*k:ℝ) (2*k+1)) : T.sig x = T.pos k (x - 2*k) := zig_even T.s1 T.s2 k hx
theorem sig_odd (k : ℤ) {x : ℝ} (hx : x ∈ Icc (2*k+1:ℝ) (2*k+2)) : T.sig x = T.S (k+1) := zig_odd (O := fun k _ => T.S (k+1)) T.s1 T.s2 k hx

theorem sig_mono : Monotone T.sig := by
  intro x y xy
  refine monotone_of_cells (A := x) (B := y) (fun m a b _ _ h1 h2 h3 => ?_) x y le_rfl xy le_rfl
  obtain ⟨k, rfl | rfl⟩ := parity m
  · push_cast at h1 h3
    rw [T.sig_even k ⟨h1, h2.trans h3⟩, T.sig_even k ⟨h1.trans h2, h3⟩]
    have := T.L_pos k
    unfold pos; nlinarith
  · push_cast at h1 h3
    rw [T.sig_odd k ⟨h1, by linarith⟩, T.sig_odd k ⟨by linarith, by linarith⟩]

theorem sig_shift (x : ℝ) (m : ℤ) : T.sig (x + m * ((2*T.N : ℕ):ℝ)) = T.sig x + m * T.ℓ := by
  have one : ∀ x, T.sig (x + ((2*T.N : ℕ):ℝ)) = T.sig x + T.ℓ := fun x => by
    have := zig_shift (E := T.pos) (O := fun k _ => T.S (k+1)) id (fun y => y + T.ℓ) T.N
      (fun k r => T.pos_per k r) (fun k r => T.S_per' k) x
    simpa [sig] using this
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => push_cast at ih one ⊢; rw [add_mul, one_mul, ← add_assoc, one, ih]; ring
  | pred m ih =>
    have := one (x + ((-(m:ℤ)-1 : ℤ):ℝ) * ((2*T.N : ℕ):ℝ))
    push_cast at ih this ⊢
    rw [show x + (-(m:ℝ)-1) * (2*T.N) + 2*T.N = x + -(m:ℝ) * (2*T.N) by ring, ih] at this
    linarith

theorem sig_lt {x y : ℝ} (h : x < y) (e : T.sig x = T.sig y) : ∃ k : ℤ, x ∈ Icc (2*k+1:ℝ) (2*k+2) ∧ y ∈ Icc (2*k+1:ℝ) (2*k+2) := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  obtain ⟨k, hk | hk⟩ := parity ⌊x⌋ <;> rw [hk] at a b <;> push_cast at a b
  · exfalso
    have L0 := T.L_pos k
    have m : T.sig (min y (2*k+1)) ≤ T.sig y := T.sig_mono (min_le_left _ _)
    have l : x < min y (2*k+1) := lt_min h b
    rw [T.sig_even k ⟨a.trans l.le, min_le_right _ _⟩, ← e, T.sig_even k ⟨a, b.le⟩] at m
    unfold pos at m; nlinarith
  · refine ⟨k, ⟨a, by linarith⟩, by linarith, ?_⟩
    by_contra c; push_neg at c
    have L0 := T.L_pos (k+1)
    have m : T.sig (min y (2*((k+1:ℤ):ℝ)+1)) ≤ T.sig y := T.sig_mono (min_le_left _ _)
    have l : 2*((k+1:ℤ):ℝ) < min y (2*((k+1:ℤ):ℝ)+1) := lt_min (by push_cast; linarith) (by linarith)
    rw [T.sig_even (k+1) ⟨l.le, min_le_right _ _⟩, ← e, T.sig_odd k ⟨a, by linarith⟩] at m
    unfold pos at m; nlinarith

theorem sig_fiber {x y : ℝ} (e : T.sig x = T.sig y) : x = y ∨ ∃ k : ℤ, x ∈ Icc (2*k+1:ℝ) (2*k+2) ∧ y ∈ Icc (2*k+1:ℝ) (2*k+2) := by
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (T.sig_lt h e)
  · exact Or.inl h
  · obtain ⟨k, a, b⟩ := T.sig_lt h e.symm; exact Or.inr ⟨k, b, a⟩

theorem sig_joint {x : ℝ} {k : ℤ} (e : T.sig x = T.S (k+1)) : x ∈ Icc (2*k+1:ℝ) (2*k+2) := by
  have e' : T.sig x = T.sig (2*k+1) := by rw [e, T.sig_odd k ⟨le_rfl, by linarith⟩]
  rcases T.sig_fiber e' with h | ⟨k', h1, h2, h3⟩
  · rw [h]; exact ⟨le_rfl, by linarith⟩
  · have a : (k':ℝ) ≤ k := by linarith
    have b : (k:ℝ) < k' + 1 := by linarith
    have a' : k' ≤ k := by exact_mod_cast a
    have b' : k < k' + 1 := by exact_mod_cast b
    have : k' = k := by omega
    rwa [this] at h1

/-- a point of the link outside the open arcs -/
def FreeAt (p : ℝ) : Prop := ∃ k, T.A k = false ∧ p ∈ Icc (T.S k) (T.S (k+1))

variable (s : ℝ) (W : ℤ → ℝ)
noncomputable def cc : ℝ → ℂ := zig T.cE T.cO
noncomputable def zz : ℝ → ℝ := zig T.zE T.zO
noncomputable def hh : ℝ → ℝ := zig (T.hE s W) (T.hO s W)

theorem zz_eq (x) : T.zz x = T.f (T.sig x) := by unfold zz sig zig zcell; split <;> rfl

/-- `x` is on the arc `k` or on one of the joints next to it -/
def Near (k : ℤ) (x : ℝ) : Prop := T.A k = true ∧ x ∈ Icc (2*k-1:ℝ) (2*k+2)

/-- `x` is near an arc or at a free point -/
theorem near_or (x : ℝ) : (∃ k, T.Near k x) ∨ (T.FreeAt (T.sig x) ∧ T.cc x = T.g (T.sig x)) := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  obtain ⟨k, hk | hk⟩ := parity ⌊x⌋ <;> rw [hk] at a b <;> push_cast at a b
  · by_cases h : T.A k = true
    · exact Or.inl ⟨k, h, by linarith, by linarith⟩
    · refine Or.inr ⟨⟨k, by simpa using h, ?_⟩, ?_⟩
      · rw [T.sig_even k ⟨a, b.le⟩]; exact T.pos_mem k ⟨by linarith, by linarith⟩
      · unfold cc; rw [zig_even T.c1 T.c2 k ⟨a, b.le⟩, T.sig_even k ⟨a, b.le⟩]; simp [cE, h]
  · by_cases h : T.A k = true
    · exact Or.inl ⟨k, h, by linarith, by linarith⟩
    · have m : x ∈ Icc (2*k+1:ℝ) (2*k+2) := ⟨a, by linarith⟩
      refine Or.inr ⟨⟨k, by simpa using h, ?_⟩, ?_⟩
      · rw [T.sig_odd k m]; exact ⟨(T.S_lt k).le, le_rfl⟩
      · unfold cc; rw [zig_odd T.c1 T.c2 k m, T.sig_odd k m]; rfl

/-- a stretch on which the shadow rests and the heights are affine in one monotone function -/
def Ramp (A B : ℝ) : Prop := ∃ la : ℝ → ℝ, MonotoneOn la (Icc A B) ∧ ∃ (c0 : ℂ) (z0 h0 α β : ℝ), ∀ w ∈ Icc A B,
  T.cc w = c0 ∧ T.zz w = z0 + la w * α ∧ T.hh s W w = h0 + la w * β

theorem Ramp.const {T : Track M q} {s : ℝ} {W : ℤ → ℝ} {A B : ℝ} (R : T.Ramp s W A B) {x y t : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A B)
    (e : (1-t) * T.zz x + t * T.hh s W x = (1-t) * T.zz y + t * T.hh s W y) :
    ∀ w ∈ uIcc x y, T.cc w = T.cc x ∧ (1-t) * T.zz w + t * T.hh s W w = (1-t) * T.zz x + t * T.hh s W x := by
  obtain ⟨la, mono, c0, z0, h0, α, β, R⟩ := R
  intro w hw
  have hw' : w ∈ Icc A B := (uIcc_subset_Icc hx hy) hw
  obtain ⟨c1, z1, h1⟩ := R x hx
  obtain ⟨-, z2, h2⟩ := R y hy
  obtain ⟨c3, z3, h3⟩ := R w hw'
  refine ⟨by rw [c1, c3], ?_⟩
  rw [z1, h1, z2, h2] at e
  rw [z1, h1, z3, h3]
  have e' : (la x - la y) * ((1-t) * α + t * β) = 0 := by linear_combination e
  rcases mul_eq_zero.1 e' with k | k
  · have : la w = la x := by
      rcases mem_uIcc.1 hw with ⟨a, b⟩ | ⟨a, b⟩
      · have := mono hx hw' a; have := mono hw' hy b; linarith
      · have := mono hy hw' a; have := mono hw' hx b; linarith
    rw [this]
  · linear_combination (la w - la x) * k

theorem ramp_joint (k : ℤ) : T.Ramp s W (2*k+1) (2*k+2) := by
  refine ⟨fun w => w, fun a _ b _ h => h, T.g (T.S (k+1)), T.f (T.S (k+1)), T.en s W k - (2*k+1) * (T.st s W (k+1) - T.en s W k), 0,
    T.st s W (k+1) - T.en s W k, fun w hw => ⟨?_, ?_, ?_⟩⟩
  · unfold cc; rw [zig_odd T.c1 T.c2 k hw]; rfl
  · unfold zz; rw [zig_odd T.z1 T.z2 k hw]; simp [zO]
  · unfold hh; rw [zig_odd (T.h1 s W) (T.h2 s W) k hw]; unfold hO; ring

theorem ramp_arc {k : ℤ} (h : T.A k = true) : T.Ramp s W (2*k-1) (2*k+2) := by
  have cl : ∀ r : ℝ, max 0 (min 1 r) ∈ Icc (0:ℝ) 1 := fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun w => T.la k (max 0 (min 1 (w - 2*k))), ?_, T.g (T.S k), T.f (T.S k), T.st s W k, T.Δ k, T.en s W k - T.st s W k, ?_⟩
  · intro a _ b _ ab
    exact T.la_mono h (cl _) (cl _) (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
  intro w ⟨w1, w2⟩
  have D := T.Δ_ne h
  have e1 : (2*((k-1:ℤ):ℝ)+1) = 2*k-1 := by push_cast; ring
  have e2 : (2*((k-1:ℤ):ℝ)+2) = 2*k := by push_cast; ring
  rcases le_total w (2*k) with a | a
  · have hw : w ∈ Icc (2*((k-1:ℤ):ℝ)+1) (2*((k-1:ℤ):ℝ)+2) := by rw [e1, e2]; exact ⟨w1, a⟩
    have l : max (0:ℝ) (min 1 (w - 2*k)) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    beta_reduce
    rw [l, T.la_zero]
    have nj := T.no_jump s W (k := k-1) (Or.inr (by rw [sub_add_cancel]; exact h))
    rw [sub_add_cancel] at nj
    refine ⟨?_, ?_, ?_⟩
    · unfold cc; rw [zig_odd T.c1 T.c2 (k-1) hw]; simp [cO]
    · unfold zz; rw [zig_odd T.z1 T.z2 (k-1) hw]; simp [zO]
    · unfold hh; rw [zig_odd (T.h1 s W) (T.h2 s W) (k-1) hw]; unfold hO; rw [sub_add_cancel, nj]; ring
  rcases le_total w (2*k+1) with b | b
  · have hw : w ∈ Icc (2*k:ℝ) (2*k+1) := ⟨a, b⟩
    have l : max (0:ℝ) (min 1 (w - 2*k)) = w - 2*k := by rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    beta_reduce
    rw [l]
    refine ⟨?_, ?_, ?_⟩
    · unfold cc; rw [zig_even T.c1 T.c2 k hw]; simp [cE, h]
    · unfold zz; rw [zig_even T.z1 T.z2 k hw]; unfold zE la; field_simp; ring
    · unfold hh; rw [zig_even (T.h1 s W) (T.h2 s W) k hw]; unfold hE; rw [if_pos h]; ring
  · have hw : w ∈ Icc (2*k+1:ℝ) (2*k+2) := ⟨b, w2⟩
    have l : max (0:ℝ) (min 1 (w - 2*k)) = 1 := by rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    beta_reduce
    rw [l, T.la_one h]
    refine ⟨?_, ?_, ?_⟩
    · unfold cc; rw [zig_odd T.c1 T.c2 k hw]; exact T.arc_g k h
    · unfold zz; rw [zig_odd T.z1 T.z2 k hw]; unfold zO Δ; ring
    · unfold hh; rw [zig_odd (T.h1 s W) (T.h2 s W) k hw]; unfold hO; rw [T.no_jump s W (Or.inl h)]; ring

theorem near_cc {k : ℤ} {x : ℝ} (h : T.Near k x) : T.cc x = T.g (T.S k) := by
  have R := T.ramp_arc 1 0 h.1
  obtain ⟨la, mono, c0, z0, h0, α, β, R⟩ := R
  rw [(R x h.2).1, ← (R (2*k) ⟨by linarith, by linarith⟩).1]
  unfold cc; rw [zig_even T.c1 T.c2 k ⟨le_rfl, by linarith⟩]; simp [cE, h.1]

/-- windows: `c0` is the shift of the windows, `μ` the pressing factor, `δ` bounds the changes on a kept interval -/
structure Win (μ δ c0 : ℝ) : Prop where
  lo : ∀ k, c0 + μ * T.f (T.S k) ≤ W k
  hi : ∀ k, W k < c0 + μ * T.f (T.S k) + 1
  sf : ∀ k, T.A k = false → ∀ x ∈ Icc (T.S k) (T.S (k+1)), |μ * T.f x - μ * T.f (T.S k)| ≤ δ
  sϑ : ∀ k, T.A k = false → ∀ x ∈ Icc (T.S k) (T.S (k+1)), |T.ϑ x - T.ϑ (T.S k)| ≤ δ
  per : ∀ k, W (k+T.N) = W k
  int : ∀ k, ∃ n : ℤ, s * W k - T.θ k = n

variable {T s W}
/-- outside the arcs the lift stays near its window -/
theorem Win.near {μ δ c0 : ℝ} (w : T.Win s W μ δ c0) (hs : s = 1 ∨ s = -1) {x : ℝ} (no : ∀ k, ¬T.Near k x) :
    c0 + μ * T.zz x - 2*δ ≤ T.hh s W x ∧ T.hh s W x ≤ c0 + μ * T.zz x + 1 + 2*δ := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  have key : ∀ k, T.A k = false → ∀ y ∈ Icc (T.S k) (T.S (k+1)), c0 + μ * T.f y - 2*δ ≤ W k + s * (T.ϑ y - T.ϑ (T.S k)) ∧
      W k + s * (T.ϑ y - T.ϑ (T.S k)) ≤ c0 + μ * T.f y + 1 + 2*δ := fun k h y hy => by
    have p := w.sf k h y hy
    have r := w.sϑ k h y hy
    have lo := w.lo k
    have hi := w.hi k
    rw [abs_le] at p r
    rcases hs with e | e <;> rw [e] <;> constructor <;> linarith [p.1, p.2, r.1, r.2]
  obtain ⟨k, hk | hk⟩ := parity ⌊x⌋ <;> rw [hk] at a b <;> push_cast at a b
  · have h : T.A k = false := by
      by_contra h; rw [Bool.not_eq_false] at h
      exact no k ⟨h, by linarith, by linarith⟩
    unfold zz hh
    rw [zig_even T.z1 T.z2 k ⟨a, b.le⟩, zig_even (T.h1 s W) (T.h2 s W) k ⟨a, b.le⟩]
    unfold zE hE; simp only [h]
    exact key k h _ (T.pos_mem k ⟨by linarith, by linarith⟩)
  · have h : T.A k = false := by
      by_contra h; rw [Bool.not_eq_false] at h
      exact no k ⟨h, by linarith, by linarith⟩
    have h' : T.A (k+1) = false := by
      by_contra h; rw [Bool.not_eq_false] at h
      exact no (k+1) ⟨h, by push_cast; linarith, by push_cast; linarith⟩
    have m : x ∈ Icc (2*k+1:ℝ) (2*k+2) := ⟨a, by linarith⟩
    unfold zz hh
    rw [zig_odd T.z1 T.z2 k m, zig_odd (T.h1 s W) (T.h2 s W) k m]
    unfold zO hO en st; simp only [h, h']
    have p := key k h (T.S (k+1)) ⟨(T.S_lt k).le, le_rfl⟩
    rw [← T.tt_free k h] at p
    have q := key (k+1) h' (T.S (k+1)) ⟨le_rfl, (T.S_lt (k+1)).le⟩
    rw [sub_self, mul_zero, add_zero] at q
    have r0 : 0 ≤ x - (2*k+1) := by linarith
    have r1 : x - (2*k+1) ≤ 1 := by linarith
    simp only [Bool.false_eq_true, if_false]
    constructor <;> nlinarith [p.1, p.2, q.1, q.2]
end

variable {n : ℕ} (T : Fin n → Track M q)

/-- What the straightened link looks like along one vertical line. -/
structure Gap : Prop where
  free : ∀ i j x y, (T i).FreeAt x → (T j).FreeAt y → (T i).g x = (T j).g y →
    (i = j ∧ ∃ m : ℤ, y + m * (T i).ℓ = x) ∨
    (i = j ∧ ∃ k, (T i).A k = true ∧ ∃ m : ℤ, (x = (T i).S k ∧ y + m * (T i).ℓ = (T i).S (k+1)) ∨ (x = (T i).S (k+1) ∧ y + m * (T i).ℓ = (T i).S k)) ∨
    2 ≤ |(T i).f x - (T j).f y|
  arc : ∀ i j k y, (T i).A k = true → (T j).FreeAt y → (T i).g ((T i).S k) = (T j).g y →
    i = j ∧ ∃ m : ℤ, y + m * (T i).ℓ = (T i).S k ∨ y + m * (T i).ℓ = (T i).S (k+1)
  arcs : ∀ i j k k', (T i).A k = true → (T j).A k' = true → (T i).g ((T i).S k) = (T j).g ((T j).S k') →
    i = j ∧ ∃ m : ℤ, k = k' + m * (T i).N

variable {T}
theorem simple_of_gap (G : Gap T) {s : ℝ} (hs : s = 1 ∨ s = -1) {W : Fin n → ℤ → ℝ} {μ δ c0 : ℝ} (μ0 : 0 ≤ μ) (hδ : 4*δ < 2*μ - 1)
    (w : ∀ i, (T i).Win s (W i) μ δ c0) {t : ℝ} (ht : t ∈ I01) (i j x y) (ec : (T i).cc x = (T j).cc y)
    (eh : (1-t) * (T i).zz x + t * (T i).hh s (W i) x = (1-t) * (T j).zz y + t * (T j).hh s (W j) y) :
    i = j ∧ ∃ m : ℤ, ∀ v ∈ uIcc x (y + m * ((2*(T i).N : ℕ):ℝ)), (T i).cc v = (T i).cc x ∧
      (1-t) * (T i).zz v + t * (T i).hh s (W i) v = (1-t) * (T i).zz x + t * (T i).hh s (W i) x := by
  -- it is enough to have a ramp with both points
  have fin : ∀ (e : i = j) (m : ℤ) (A B : ℝ), (T i).Ramp s (W i) A B → x ∈ Icc A B → y + m * ((2*(T i).N : ℕ):ℝ) ∈ Icc A B →
      i = j ∧ ∃ m : ℤ, ∀ v ∈ uIcc x (y + m * ((2*(T i).N : ℕ):ℝ)), (T i).cc v = (T i).cc x ∧
      (1-t) * (T i).zz v + t * (T i).hh s (W i) v = (1-t) * (T i).zz x + t * (T i).hh s (W i) x := by
    intro e m A B R hx hy
    subst e
    refine ⟨rfl, m, R.const hx hy ?_⟩
    have p1 : (T i).zz (y + m * ((2*(T i).N : ℕ):ℝ)) = (T i).zz y :=
      (show Function.Periodic (T i).zz ((2*(T i).N : ℕ):ℝ) from (T i).z_per).int_mul m y
    have p2 : (T i).hh s (W i) (y + m * ((2*(T i).N : ℕ):ℝ)) = (T i).hh s (W i) y :=
      (show Function.Periodic ((T i).hh s (W i)) ((2*(T i).N : ℕ):ℝ) from (T i).h_per (w i).per).int_mul m y
    rw [p1, p2]; exact eh
  -- points over an end of an arc are near the arc
  have ends : ∀ i k x, (T i).A k = true → ((T i).sig x = (T i).S k ∨ (T i).sig x = (T i).S (k+1)) → x ∈ Icc (2*k-1:ℝ) (2*k+2) := by
    intro i k x _ h
    rcases h with h | h
    · have := (T i).sig_joint (k := k-1) (by rw [sub_add_cancel]; exact h)
      push_cast at this; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := (T i).sig_joint h; exact ⟨by linarith [this.1], this.2⟩
  by_cases nx : ∃ k, (T i).Near k x
  · obtain ⟨k, hk⟩ := nx
    by_cases ny : ∃ k, (T j).Near k y
    · obtain ⟨k', hk'⟩ := ny
      rw [near_cc _ hk, near_cc _ hk'] at ec
      obtain ⟨e, m, hm⟩ := G.arcs i j k k' hk.1 hk'.1 ec
      refine fin e m _ _ ((T i).ramp_arc s (W i) hk.1) hk.2 ?_
      have := hk'.2
      rw [hm]; push_cast; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · obtain ⟨fy, cy⟩ := ((T j).near_or y).resolve_left ny
      rw [near_cc _ hk, cy] at ec
      obtain ⟨e, m, hm⟩ := G.arc i j k _ hk.1 fy ec
      refine fin e m _ _ ((T i).ramp_arc s (W i) hk.1) hk.2 (ends i k _ hk.1 ?_)
      subst e
      rw [(T i).sig_shift]; exact hm
  · obtain ⟨fx, cx⟩ := ((T i).near_or x).resolve_left nx
    by_cases ny : ∃ k, (T j).Near k y
    · obtain ⟨k', hk'⟩ := ny
      rw [near_cc _ hk', cx] at ec
      obtain ⟨e, m, hm⟩ := G.arc j i k' _ hk'.1 fx ec.symm
      subst e
      have := ends j k' (x + m * ((2*(T j).N : ℕ):ℝ)) hk'.1 (by rw [(T j).sig_shift]; exact hm)
      have A' : (T j).A (k' - m * (T j).N) = true := by
        have : ∀ m : ℤ, (T j).A (k' - m * (T j).N) = (T j).A k' := fun m =>
          (show Function.Periodic (T j).A ((T j).N : ℤ) from (T j).A_per).sub_int_mul_eq m
        rw [this]; exact hk'.1
      refine fin rfl (-m) _ _ ((T j).ramp_arc s (W j) A') ?_ ?_
      · push_cast at this ⊢; exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · have := hk'.2; push_cast; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · obtain ⟨fy, cy⟩ := ((T j).near_or y).resolve_left ny
      rw [cx, cy] at ec
      rcases G.free i j _ _ fx fy ec with ⟨e, m, hm⟩ | ⟨e, k, hk, m, hm⟩ | g
      · subst e
        rw [← (T i).sig_shift] at hm
        rcases (T i).sig_fiber hm with h | ⟨k, h1, h2⟩
        · refine ⟨rfl, m, fun v hv => ?_⟩
          rw [h, uIcc_self] at hv
          rw [mem_singleton_iff.1 hv]; exact ⟨rfl, rfl⟩
        · exact fin rfl m _ _ ((T i).ramp_joint s (W i) k) h2 h1
      · subst e
        rw [← (T i).sig_shift] at hm
        refine fin rfl m _ _ ((T i).ramp_arc s (W i) hk) (ends i k _ hk ?_) (ends i k _ hk ?_)
        · rcases hm with h | h
          · exact Or.inl h.1
          · exact Or.inr h.1
        · rcases hm with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
      · exfalso
        push_neg at nx ny
        have a := (w i).near hs nx
        have b := (w j).near hs ny
        rw [← (T i).zz_eq, ← (T j).zz_eq] at g
        obtain ⟨t0, t1⟩ := ht
        rcases le_abs.1 g with g | g
        · have h : 0 < (T i).hh s (W i) x - (T j).hh s (W j) y := by nlinarith [a.1, b.2]
          rcases t0.eq_or_lt with z | z
          · rw [← z] at eh; linarith
          · nlinarith
        · have h : 0 < (T j).hh s (W j) y - (T i).hh s (W i) x := by nlinarith [b.1, a.2]
          rcases t0.eq_or_lt with z | z
          · rw [← z] at eh; linarith
          · nlinarith

/-- **The cells of the lift.** -/
noncomputable def cells (G : Gap T) (q0 : 0 ≤ q) (q1 : q < 1/2) (M0 : 0 ≤ M) {s : ℝ} (hs : s = 1 ∨ s = -1) {W : Fin n → ℤ → ℝ} {μ δ c0 : ℝ}
    (μ0 : 0 ≤ μ) (hδ : 4*δ < 2*μ - 1) (w : ∀ i, (T i).Win s (W i) μ δ c0) : Cells n M q s where
  P i := 2 * (T i).N
  P_pos i := by have := (T i).N_pos; omega
  c i := (T i).cc
  z i := (T i).zz
  h i := (T i).hh s (W i)
  a i := zig (T i).aE (T i).aO
  b i := zig (T i).bE (T i).bO
  c' i := zcell (T i).cE' (fun _ _ => 0)
  z' i := zcell (T i).zE' (fun _ _ => 0)
  h' i := zcell ((T i).hE' s (W i)) ((T i).hO' s (W i))
  a' i := zcell (T i).aE' (fun _ _ => 0)
  b' i := zcell (T i).bE' (fun _ _ => 0)
  dc i := zig_deriv (T i).c1 (T i).c2 (T i).dcE fun k r _ => hasDerivWithinAt_const _ _ _
  dz i := zig_deriv (T i).z1 (T i).z2 (T i).dzE fun k r _ => hasDerivWithinAt_const _ _ _
  dh i := zig_deriv ((T i).h1 _ _) ((T i).h2 _ _) ((T i).dhE _ _) ((T i).dhO _ _)
  da i := zig_deriv (T i).a1 (T i).a2 (T i).daE fun k r _ => hasDerivWithinAt_const _ _ _
  db i := zig_deriv (T i).b1 (T i).b2 (T i).dbE fun k r _ => hasDerivWithinAt_const _ _ _
  cc i := zcell_cont (T i).ccE fun _ => continuousOn_const
  cz i := zcell_cont (T i).czE fun _ => continuousOn_const
  ch i := zcell_cont ((T i).chE _ _) fun _ => continuousOn_const
  ca i := zcell_cont (T i).caE fun _ => continuousOn_const
  cb i := zcell_cont (T i).cbE fun _ => continuousOn_const
  pc i := (T i).c_per
  pz i := (T i).z_per
  ph i := (T i).h_per (w i).per
  pab i := (T i).ab_per
  q1 := q1
  ab i x := by
    unfold zig zcell
    have a := Int.floor_le x
    have b := Int.lt_floor_add_one x
    split
    · exact (T i).abE q0 _ ⟨by linarith, by linarith⟩
    · exact (T i).abO q0 _ _
  M0 := M0
  Move i m := m % 2 = 0 ∧ (T i).A (m/2) = false
  Vert i m := (m % 2 = 0 ∧ (T i).A (m/2) = true) ∨ (m % 2 = 1 ∧ (T i).st s (W i) (m/2+1) - (T i).en s (W i) (m/2) ≠ 0)
  Rest i m := m % 2 = 1 ∧ (T i).st s (W i) (m/2+1) - (T i).en s (W i) (m/2) = 0
  kind i m := by
    rcases Int.emod_two_eq_zero_or_one m with h | h
    · by_cases a : (T i).A (m/2) = true
      · exact Or.inr (Or.inl (Or.inl ⟨h, a⟩))
      · exact Or.inl ⟨h, by simpa using a⟩
    · by_cases a : (T i).st s (W i) (m/2+1) - (T i).en s (W i) (m/2) = 0
      · exact Or.inr (Or.inr ⟨h, a⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨h, a⟩))
  move i m := by
    rintro ⟨h, A⟩
    obtain ⟨k, rfl | rfl⟩ := parity m
    swap; · omega
    rw [show 2*k/2 = k by omega] at A
    push_cast
    have L0 := (T i).L_pos k
    have ss : s * s = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
    have as : |s| = 1 := by rcases hs with e | e <;> rw [e] <;> norm_num
    constructor
    · intro x hx
      have hr : x - 2*k ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨(T i).L k * ‖(T i).u ((T i).pos k (x - 2*k))‖, mul_pos L0 ((T i).u0 _), ?_, ?_, ?_⟩
      · rw [zcell_even, zig_even (T i).a1 (T i).a2 k hx]
        have := (T i).dir_free k A _ ((T i).pos_mem k hr)
        unfold cE' aE; simp only [A, Bool.false_eq_true, if_false]
        rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc, ← this]
      · rw [zcell_even]; unfold zE'
        rw [smul_eq_mul, abs_mul, abs_of_pos L0]
        nlinarith [(T i).Mf ((T i).pos k (x - 2*k))]
      · rw [zcell_even]; unfold hE'; simp only [A, Bool.false_eq_true, if_false]
        rw [smul_eq_mul, abs_mul, as, one_mul, abs_mul, abs_of_pos L0]
        nlinarith [(T i).Mω ((T i).pos k (x - 2*k))]
    · obtain ⟨n, hn⟩ := (w i).int k
      refine ⟨n, fun x hx => ?_⟩
      unfold hh
      rw [zig_even ((T i).h1 _ _) ((T i).h2 _ _) k hx, zig_even (T i).a1 (T i).a2 k hx]
      unfold hE aE; simp only [A, Bool.false_eq_true, if_false]
      linear_combination hn + ((T i).ϑ ((T i).pos k (x - 2*k)) - (T i).ϑ ((T i).S k)) * ss
  vert i m := by
    intro h
    obtain ⟨k, rfl | rfl⟩ := parity m
    · have A : (T i).A k = true := by
        rcases h with h | h
        · rw [show 2*k/2 = k by omega] at h; exact h.2
        · omega
      have D := (T i).Δ_ne A
      have L0 := (T i).L_pos k
      push_cast
      refine ⟨(T i).Δ k, (T i).en s (W i) k - (T i).st s (W i) k, Or.inl D, fun x hx => ?_, fun z x hx => ?_⟩
      · have hr : x - 2*k ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have p := (T i).arc_f k A _ ((T i).pos_mem k hr)
        refine ⟨(T i).L k • (T i).f' ((T i).pos k (x - 2*k)) / (T i).Δ k, ?_, ?_, ?_, ?_, ?_⟩
        · have e : (T i).L k • (T i).f' ((T i).pos k (x - 2*k)) / (T i).Δ k
              = (T i).L k * ((T i).Δ k * (T i).f' ((T i).pos k (x - 2*k))) / (T i).Δ k ^ 2 := by rw [smul_eq_mul]; field_simp
          rw [e]; exact div_pos (mul_pos L0 p) (by positivity)
        · rw [zcell_even]; simp [cE', A]
        · rw [zcell_even]; unfold zE'; field_simp
        · rw [zcell_even]; simp [hE', A]
        · rw [zcell_even]; simp [bE', A]
      · have b0 : (T i).en s (W i) k - (T i).st s (W i) k = 0 := z.resolve_left D
        -- the turn is an integer smaller than 1
        obtain ⟨a, ha⟩ := (T i).st_int hs (w i).int k
        obtain ⟨b, hb⟩ := (T i).en_int hs (w i).int k
        have t : (T i).tt k = ((a - b : ℤ):ℝ) := by
          rw [(T i).θ_succ] at hb; push_cast; linear_combination ha - hb + s * b0
        have l := (T i).arc_t k A
        have l1 : |(T i).tt k| < 1 := by linarith
        rw [t] at l1
        have : a - b = 0 := by
          rw [← Int.cast_abs] at l1
          have : |a - b| < 1 := by exact_mod_cast l1
          exact Int.abs_lt_one_iff.1 this
        rw [zcell_even]; unfold aE'; rw [if_pos A, t, this]; simp
    · have J : (T i).st s (W i) (k+1) - (T i).en s (W i) k ≠ 0 := by
        rcases h with h | h
        · omega
        · rw [show (2*k+1)/2 = k by omega] at h; exact h.2
      refine ⟨0, _, Or.inr J, fun x _ => ⟨1, one_pos, ?_, ?_, ?_, ?_⟩, fun _ x _ => ?_⟩
      · rw [zcell_odd]
      · rw [zcell_odd]; simp
      · rw [zcell_odd]; simp [hO']
      · rw [zcell_odd]
      · rw [zcell_odd]
  rest i m := by
    rintro ⟨h, J⟩ x _
    obtain ⟨k, rfl | rfl⟩ := parity m
    · omega
    rw [show (2*k+1)/2 = k by omega] at J
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [zcell_odd]
    exact J
  int i m := by
    have m0 : (m:ℝ) ∈ Icc (m:ℝ) (m+1) := ⟨le_rfl, by linarith⟩
    unfold hh
    rw [zig_eq ((T i).h1 _ _) ((T i).h2 _ _) m m0, zig_eq (T i).a1 (T i).a2 m m0]
    obtain ⟨k, rfl | rfl⟩ := parity m
    · obtain ⟨n, hn⟩ := (T i).st_int hs (w i).int k
      refine ⟨n, ?_⟩
      rw [zcell_even, zcell_even]; push_cast
      rw [sub_self, ← hn]; unfold hE aE; rw [(T i).la_zero, (T i).pos_zero]
      by_cases h : (T i).A k = true
      · simp [h]
      · simp [h, st]
    · obtain ⟨n, hn⟩ := (T i).en_int hs (w i).int k
      refine ⟨n, ?_⟩
      rw [zcell_odd, zcell_odd]; push_cast
      rw [sub_self, ← hn]; unfold hO aO; ring
  adj i m m' l h h' := by
    have nj : ∀ k, ((T i).A k = true ∨ (T i).A (k+1) = true) → (T i).st s (W i) (k+1) - (T i).en s (W i) k = 0 := fun k h =>
      sub_eq_zero.2 ((T i).no_jump s (W i) h)
    obtain ⟨k, rfl | rfl⟩ := parity m
    · have A : (T i).A k = true := by
        rcases h with h | h
        · rw [show 2*k/2 = k by omega] at h; exact h.2
        · omega
      have F := (T i).next_free A
      refine ⟨2*(k+1), by omega, ?_, by omega, by rw [show 2*(k+1)/2 = k+1 by omega]; exact F⟩
      by_contra c
      have : m' = 2*k+1 ∨ m' = 2*(k+1) := by omega
      rcases this with e | e <;> subst e
      · rcases h' with h' | h'
        · omega
        · rw [show (2*k+1)/2 = k by omega] at h'; exact h'.2 (nj k (Or.inl A))
      · rcases h' with h' | h'
        · rw [show 2*(k+1)/2 = k+1 by omega, F] at h'; exact absurd h'.2 (by simp)
        · omega
    · have J : (T i).st s (W i) (k+1) - (T i).en s (W i) k ≠ 0 := by
        rcases h with h | h
        · omega
        · rw [show (2*k+1)/2 = k by omega] at h; exact h.2
      have F : (T i).A (k+1) = false := by
        by_contra c; rw [Bool.not_eq_false] at c; exact J (nj k (Or.inr c))
      refine ⟨2*(k+1), by omega, ?_, by omega, by rw [show 2*(k+1)/2 = k+1 by omega]; exact F⟩
      by_contra c
      have e : m' = 2*(k+1) := by omega
      subst e
      rcases h' with h' | h'
      · rw [show 2*(k+1)/2 = k+1 by omega, F] at h'; exact absurd h'.2 (by simp)
      · omega
  simple t ht i j x y := simple_of_gap G hs μ0 hδ w ht i j x y
end Track
end Ropelength
