module

public import AndersonEdge.Readings.Guard
public import AndersonEdge.Readings.Patch

/-!
# The form on functions with zero readings

Coercivity, exponential decay of the restricted inverse, and the real lifts of the readings, §49.3
[sub:readings-3].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Readings

open Packet

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The space `𝒳` on the cells in `T`: zero extensions with zero readings, §49.3
[sub:readings-3]. -/
def Patch.NullOn (p : Patch N κ) (T : Finset κ) (f : Site N → ℝ) : Prop :=
  SuppIn (p.regionOf T) f ∧ ∀ l ∈ T, latPair p.h (p.e l) f = 0

/-- The form `fᵀ (L_h + V) g`. -/
def Patch.formOf (p : Patch N κ) (f g : Site N → ℝ) : ℝ :=
  latPair p.h f fun x => latLap p.h g x + p.V x * g x

/-- `‖f‖_ρ² = ‖∇_h f‖² + ρ⁻² ‖f‖²` on a set. -/
def Patch.normOn (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℝ) : ℝ :=
  bondOn S (fun x => (f x : ℂ)) + massOn p.h S (fun x => (f x : ℂ)) / p.ρ ^ 2

/-- The sites at scaled distance at least `s` from a set. -/
def Patch.awayFrom (p : Patch N κ) (Z : Set (Site N)) (s : ℝ) : Set (Site N) :=
  {x | ∀ y ∈ Z, s ≤ sdist p.h x y}

/-! ### The scaled distance -/

private lemma coercive_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma coercive_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, coercive_cyc, coercive_cyc]

private lemma coercive_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  simp [sdist, coercive_dist]

omit [NeZero N] in
private lemma coercive_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

omit [NeZero N] in
private lemma coercive_dist_nonneg {h : ℝ} (hh : 0 < h) (x y : Site N) : 0 ≤ sdist h x y :=
  mul_nonneg hh.le (Nat.cast_nonneg _)

private lemma coercive_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [coercive_dist]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

private lemma coercive_unit : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))

private lemma coercive_step {h : ℝ} (hh : 0 < h) {e : Site N} (he : e = (1, 0) ∨ e = (0, 1))
    (x : Site N) : sdist h x (x + e) ≤ h ∧ sdist h x (x - e) ≤ h := by
  have h1 := coercive_unit (N := N)
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have a : torusDist x (x + e) ≤ 1 ∧ torusDist x (x - e) ≤ 1 := by
    rcases he with rfl | rfl <;> constructor <;> simpa [coercive_dist] using by assumption
  have b : ∀ n : ℕ, n ≤ 1 → h * (n : ℝ) ≤ h := fun n hn => by
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    nlinarith
  exact ⟨b _ a.1, b _ a.2⟩

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma coercive_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 := key a.1 _ _ _ i1 j1
  have h2 := key a.2 _ _ _ i2 j2
  rw [sdist, torusDist]
  rcases le_total (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)))
    (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N))) with hm | hm
  · rw [max_eq_right hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hh.le).trans u2
  · rw [max_eq_left hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) hh.le).trans u1

/-- The distance to a set which is not empty. -/
private lemma coercive_distTo (h : ℝ) {Z : Set (Site N)} (hZ : Z.Nonempty) :
    ∃ d : Site N → ℝ, ∀ x, (∀ y ∈ Z, d x ≤ sdist h x y) ∧ ∃ y ∈ Z, d x = sdist h x y := by
  have H : ∀ x, ∃ y ∈ Z, ∀ z ∈ Z, sdist h x y ≤ sdist h x z := fun x =>
    Set.exists_min_image Z (sdist h x) (Set.toFinite Z) hZ
  choose y hy hm using H
  exact ⟨fun x => sdist h x (y x), fun x => ⟨hm x, y x, hy x, rfl⟩⟩

private lemma coercive_distTo_lip {h : ℝ} (hh : 0 < h) {Z : Set (Site N)} {d : Site N → ℝ}
    (hd : ∀ x, (∀ y ∈ Z, d x ≤ sdist h x y) ∧ ∃ y ∈ Z, d x = sdist h x y) (x y : Site N) :
    d x ≤ d y + sdist h x y := by
  obtain ⟨z, hz, e⟩ := (hd y).2
  have := (hd x).1 z hz
  have := coercive_tri hh x y z
  linarith

/-! ### The norm and the form as sums over bonds -/

private lemma coercive_shift (F : Site N → ℝ) (v : Site N) : ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

private lemma coercive_mass_nonneg (h : ℝ) (f : Site N → ℝ) : 0 ≤ latMass h f :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma coercive_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype κ] [DecidableEq κ] in
open Classical in
private lemma coercive_normOn (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℝ) :
    p.normOn S f = (∑ x, ((if x ∈ S ∧ x + (1, 0) ∈ S then (f (x + (1, 0)) - f x) ^ 2 else 0) +
      if x ∈ S ∧ x + (0, 1) ∈ S then (f (x + (0, 1)) - f x) ^ 2 else 0)) +
        p.h ^ 2 * (∑ x, if x ∈ S then f x ^ 2 else 0) / p.ρ ^ 2 := by
  simp only [Patch.normOn, bondOn, massOn, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_normOn_univ (p : Patch N κ) (f : Site N → ℝ) :
    p.normOn Set.univ f = latGrad f + latMass p.h f / p.ρ ^ 2 := by
  classical
  rw [coercive_normOn]
  simp [latGrad, latMass]

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_norm_nonneg (p : Patch N κ) (S : Set (Site N)) (f : Site N → ℝ) :
    0 ≤ p.normOn S f := by
  classical
  rw [coercive_normOn]
  refine add_nonneg (Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_)
    (div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => ?_)) (sq_nonneg _)) <;>
    split_ifs <;> positivity

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_norm_mono (p : Patch N κ) {S S' : Set (Site N)} (hS : S ⊆ S')
    (f : Site N → ℝ) : p.normOn S f ≤ p.normOn S' f := by
  classical
  have key : ∀ (P P' : Prop) [Decidable P] [Decidable P'] (a : ℝ), (P → P') →
      (if P then a ^ 2 else 0) ≤ if P' then a ^ 2 else 0 := by
    intro P P' _ _ a h
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left (h hP)]
    · rw [ite_eq_right hP]
      split_ifs <;> positivity
  rw [coercive_normOn, coercive_normOn]
  exact add_le_add (Finset.sum_le_sum fun x _ => add_le_add
      (key _ _ _ fun h => ⟨hS h.1, hS h.2⟩) (key _ _ _ fun h => ⟨hS h.1, hS h.2⟩))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      key _ _ _ fun h => hS h) (sq_nonneg _)) (sq_nonneg _))

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_norm_sub (p : Patch N κ) (S : Set (Site N)) (f g : Site N → ℝ) :
    p.normOn S (fun x => f x - g x) ≤ 2 * p.normOn S f + 2 * p.normOn S g := by
  classical
  have key : ∀ (P : Prop) [Decidable P] (a b : ℝ), (if P then (a - b) ^ 2 else 0) ≤
      2 * (if P then a ^ 2 else 0) + 2 * if P then b ^ 2 else 0 := by
    intro P _ a b
    split_ifs
    · nlinarith [sq_nonneg (a + b)]
    · simp
  have h1 : (∑ x, ((if x ∈ S ∧ x + (1, 0) ∈ S then
      ((f (x + (1, 0)) - g (x + (1, 0))) - (f x - g x)) ^ 2 else 0) +
      if x ∈ S ∧ x + (0, 1) ∈ S then
        ((f (x + (0, 1)) - g (x + (0, 1))) - (f x - g x)) ^ 2 else 0)) ≤
      2 * (∑ x, ((if x ∈ S ∧ x + (1, 0) ∈ S then (f (x + (1, 0)) - f x) ^ 2 else 0) +
        if x ∈ S ∧ x + (0, 1) ∈ S then (f (x + (0, 1)) - f x) ^ 2 else 0)) +
      2 * ∑ x, ((if x ∈ S ∧ x + (1, 0) ∈ S then (g (x + (1, 0)) - g x) ^ 2 else 0) +
        if x ∈ S ∧ x + (0, 1) ∈ S then (g (x + (0, 1)) - g x) ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have a := key (x ∈ S ∧ x + (1, 0) ∈ S) (f (x + (1, 0)) - f x) (g (x + (1, 0)) - g x)
    have b := key (x ∈ S ∧ x + (0, 1) ∈ S) (f (x + (0, 1)) - f x) (g (x + (0, 1)) - g x)
    rw [sub_sub_sub_comm] at a b
    linarith
  have h2 : (∑ x, if x ∈ S then (f x - g x) ^ 2 else 0) ≤
      2 * (∑ x, if x ∈ S then f x ^ 2 else 0) + 2 * ∑ x, if x ∈ S then g x ^ 2 else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => key _ _ _
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg p.h))
    (sq_nonneg p.ρ)
  rw [coercive_normOn, coercive_normOn, coercive_normOn]
  refine (add_le_add h1 h3).trans_eq ?_
  ring

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_norm_zero (p : Patch N κ) {S : Set (Site N)} {f : Site N → ℝ}
    (hf : ∀ x ∈ S, f x = 0) : p.normOn S f = 0 := by
  classical
  rw [coercive_normOn, Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero, zero_div, add_zero]
  · intro x _
    split_ifs with h
    · rw [hf x h, sq, mul_zero]
    · rfl
  · intro x _
    have key : ∀ v : Site N, (if x ∈ S ∧ x + v ∈ S then (f (x + v) - f x) ^ 2 else 0) = 0 := by
      intro v
      split_ifs with h
      · rw [hf x h.1, hf _ h.2, sub_zero, sq, mul_zero]
      · rfl
    rw [key, key, add_zero]

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_norm_smul (p : Patch N κ) (c : ℝ) (f : Site N → ℝ) :
    p.normOn Set.univ (fun x => c * f x) = c ^ 2 * p.normOn Set.univ f := by
  have e1 : latMass p.h (fun x => c * f x) = c ^ 2 * latMass p.h f := by
    simp only [latMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : latGrad (fun x => c * f x) = c ^ 2 * latGrad f := by
    simp only [latGrad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [coercive_normOn_univ, coercive_normOn_univ, e1, e2]
  ring

private lemma coercive_pair_add (h : ℝ) (f g₁ g₂ : Site N → ℝ) :
    latPair h f (fun x => g₁ x + g₂ x) = latPair h f g₁ + latPair h f g₂ := by
  simp only [latPair, mul_add, Finset.sum_add_distrib]

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_form (p : Patch N κ) (hh : p.h ≠ 0) (f g : Site N → ℝ) :
    p.formOf f g = (∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))) +
        latPair p.h f fun x => p.V x * g x := by
  rw [Patch.formOf, coercive_pair_add p.h f (latLap p.h g) fun x => p.V x * g x,
    latPair_latLap hh]

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_form_self (p : Patch N κ) (hh : p.h ≠ 0) (f : Site N → ℝ) :
    p.formOf f f = latGrad f + latPair p.h f fun x => p.V x * f x := by
  rw [coercive_form p hh, latGrad]
  simp only [sq]

/-! ### Coercivity -/

private lemma coercive_pairC (h : ℝ) (e f : Site N → ℝ) :
    pairC h e (fun x => (f x : ℂ)) = ((latPair h e f : ℝ) : ℂ) := by
  simp only [pairC, latPair]
  push_cast
  rfl

/-- Coercivity on `𝒳`, when `m₀ ρ` is small. -/
theorem pinned_coercive : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ : ℝ)
    (T : Finset κ), IsPatch C (1 / 2) p → 1 ≤ m₀ → GuardOK Cg m₀ p.h (p.regionOf T) p.V →
    m₀ * p.ρ ≤ c₁ → ∀ f, p.NullOn T f → p.normOn Set.univ f ≤ K * p.formOf f f := by
  intro C Cg hC hCg
  obtain ⟨K, hK, H⟩ := patch_sampling C hC
  have hCg0 : 0 < Cg := by linarith
  refine ⟨min 1 (1 / (4 * Cg * K)), 4 * (1 + K), by positivity, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ T hp hm hg hs f hf
  classical
  have hρ : 0 < p.ρ := hp.mesh_pos.trans_le hp.mesh_le
  have hm0 : 0 < m₀ := by linarith
  have s0 : 0 < m₀ * p.ρ := mul_pos hm0 hρ
  have s1 : m₀ * p.ρ ≤ 1 := hs.trans (min_le_left _ _)
  have s2 : m₀ * p.ρ ≤ 1 / (4 * Cg * K) := hs.trans (min_le_right _ _)
  have s3 : 4 * Cg * K * (m₀ * p.ρ) ^ 2 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at s2
    have : (m₀ * p.ρ) ^ 2 ≤ m₀ * p.ρ := by nlinarith
    have : 4 * Cg * K * (m₀ * p.ρ) ^ 2 ≤ 4 * Cg * K * (m₀ * p.ρ) := by gcongr
    linarith
  have G0 := coercive_grad_nonneg f
  have M0 := coercive_mass_nonneg p.h f
  have sam : latMass p.h f ≤ K * p.ρ ^ 2 * latGrad f := by
    have a := H N κ p hp T fun x => (f x : ℂ)
    have b : massOn p.h (p.regionOf T) (fun x => (f x : ℂ)) = latMass p.h f := by
      simp only [massOn, latMass, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      split_ifs with hx
      · rfl
      · rw [hf.1 x hx, sq, mul_zero]
    have c : bondOn (p.regionOf T) (fun x => (f x : ℂ)) ≤ latGrad f := by
      simp only [bondOn, latGrad, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;> split_ifs <;>
        first | exact le_rfl | positivity
    have d : ∑ l ∈ T, ‖pairC p.h (p.e l) fun x => (f x : ℂ)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [coercive_pairC, hf.2 l hl, Complex.ofReal_zero, norm_zero, sq, mul_zero]
    rw [b, d, add_zero] at a
    exact a.trans (mul_le_mul_of_nonneg_left c (by positivity))
  have low := hg.lower f hf.1
  rw [coercive_normOn_univ, coercive_form_self p hp.mesh_pos.ne']
  have x1 : Cg * m₀ ^ 2 * latMass p.h f ≤ latGrad f / 4 := by
    calc Cg * m₀ ^ 2 * latMass p.h f ≤ Cg * m₀ ^ 2 * (K * p.ρ ^ 2 * latGrad f) := by gcongr
      _ = (4 * Cg * K * (m₀ * p.ρ) ^ 2) * (latGrad f / 4) := by ring
      _ ≤ 1 * (latGrad f / 4) := mul_le_mul_of_nonneg_right s3 (by positivity)
      _ = _ := one_mul _
  have x2 : latMass p.h f / p.ρ ^ 2 ≤ K * latGrad f := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have x3 : latGrad f ≤ 4 * (latGrad f + latPair p.h f fun x => p.V x * f x) := by linarith
  calc latGrad f + latMass p.h f / p.ρ ^ 2 ≤ (1 + K) * latGrad f := by linarith
    _ ≤ (1 + K) * (4 * (latGrad f + latPair p.h f fun x => p.V x * f x)) := by gcongr
    _ = _ := by ring

/-! ### The weight -/

omit [Fintype κ] [DecidableEq κ] in
/-- The support of a reading is not empty and lies in its cell. -/
private lemma coercive_supp {C : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) (l : κ) :
    {x | p.e l x ≠ 0}.Nonempty ∧ ∀ x, p.e l x ≠ 0 → x ∈ p.cell l := by
  constructor
  · by_contra h0
    have h1 : ∀ x, p.e l x = 0 := fun x => by
      by_contra hx
      exact h0 ⟨x, hx⟩
    have h2 := (hp.read l).total
    simp only [latPair, h1, zero_mul, Finset.sum_const_zero, mul_zero] at h2
    norm_num at h2
  · intro x hx
    obtain ⟨Q', hs, -, hz⟩ := (hp.read l).supp
    by_contra h0
    exact hx (hz x fun h' => h0 (hs h'))

omit [Fintype κ] [DecidableEq κ] in
/-- A weight of slope `(1 + C²)/ρ`, zero on `Z`, constant on the support of each reading, and equal
to the distance from `Z` in units of `ρ` up to `C`. -/
private lemma coercive_weight {C : ℝ} (hC : 1 ≤ C) [Finite κ] {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) {Z : Set (Site N)} (hZ : Z.Nonempty) :
    ∃ φ : Site N → ℝ, (∀ x ∈ Z, φ x = 0) ∧
      (∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → φ x = m) ∧
      (∀ x y, φ x ≤ φ y + (1 + C ^ 2) / p.ρ * sdist p.h x y) ∧
      ∀ s x, x ∈ p.awayFrom Z s → s / p.ρ - C ≤ φ x := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  obtain ⟨D, hD⟩ := coercive_distTo p.h hZ
  have hδ := fun l => coercive_distTo p.h (coercive_supp hp l).1
  choose δ hδ using hδ
  have hm : ∀ l, ∃ y, p.e l y ≠ 0 ∧ ∀ x, p.e l x ≠ 0 → D y ≤ D x := fun l =>
    Set.exists_min_image {x | p.e l x ≠ 0} D (Set.toFinite _) (coercive_supp hp l).1
  choose y hy hym using hm
  have D0 : ∀ x, 0 ≤ D x := fun x => by
    obtain ⟨z, -, e⟩ := (hD x).2
    rw [e]
    exact coercive_dist_nonneg hh _ _
  have δ0 : ∀ l x, 0 ≤ δ l x := fun l x => by
    obtain ⟨z, -, e⟩ := (hδ l x).2
    rw [e]
    exact coercive_dist_nonneg hh _ _
  have diam : ∀ l x z, p.e l x ≠ 0 → p.e l z ≠ 0 → sdist p.h x z ≤ C * p.ρ := fun l x z hx hz =>
    coercive_diam hh (hp.box l) ((coercive_supp hp l).2 x hx) ((coercive_supp hp l).2 z hz)
  -- the distance from `Z` against the values at the readings
  have cmp : ∀ l x, D x ≤ D (y l) + δ l x + C * p.ρ := fun l x => by
    obtain ⟨z, hz, e⟩ := (hδ l x).2
    have a := coercive_distTo_lip hh hD x (y l)
    have b := coercive_tri hh x z (y l)
    have c := diam l z (y l) hz (hy l)
    linarith
  have H : ∀ x, ∃ v : ℝ, v ≤ D x ∧ (∀ l, v ≤ D (y l) + (1 + C ^ 2) * δ l x) ∧
      (v = D x ∨ ∃ l, v = D (y l) + (1 + C ^ 2) * δ l x) := fun x => by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option κ =>
      o.elim (D x) fun l => D (y l) + (1 + C ^ 2) * δ l x
    refine ⟨_, ho none, fun l => ho (some l), ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some l => exact Or.inr ⟨l, rfl⟩
  choose φ h1 h2 h3 using H
  have φ0 : ∀ x, 0 ≤ φ x := fun x => by
    rcases h3 x with e | ⟨l, e⟩ <;> rw [e]
    · exact D0 x
    · have := D0 (y l)
      have := δ0 l x
      positivity
  refine ⟨fun x => φ x / p.ρ, fun x hx => ?_, fun l => ⟨D (y l) / p.ρ, fun x hx => ?_⟩,
    fun x z => ?_, fun s x hx => ?_⟩
  · have a := (hD x).1 x hx
    rw [coercive_self] at a
    have : φ x = 0 := le_antisymm ((h1 x).trans a) (φ0 x)
    simp only [this, zero_div]
  · have a := (hδ l x).1 x hx
    rw [coercive_self] at a
    have b : δ l x = 0 := le_antisymm a (δ0 l x)
    have c := h2 x l
    rw [b, mul_zero, add_zero] at c
    refine congrArg (· / p.ρ) (le_antisymm c ?_)
    rcases h3 x with e | ⟨m, e⟩ <;> rw [e]
    · exact hym l x hx
    · by_cases hlm : m = l
      · rw [hlm, b, mul_zero, add_zero]
      · obtain ⟨z, hz, e'⟩ := (hδ m x).2
        have hxm : x ∉ p.cell m := fun h' =>
          Finset.disjoint_left.1 (hp.disj m l hlm) h' ((coercive_supp hp l).2 x hx)
        have d := (hp.read m).margin z hz x hxm
        rw [coercive_comm, ← e', div_le_iff₀ hC0] at d
        have := cmp m x
        have := hym l x hx
        nlinarith
  · have key : φ x ≤ φ z + (1 + C ^ 2) * sdist p.h x z := by
      have d0 := coercive_dist_nonneg hh x z
      have : 0 ≤ C ^ 2 * sdist p.h x z := by positivity
      rcases h3 z with e | ⟨l, e⟩ <;> rw [e]
      · have := h1 x
        have := coercive_distTo_lip hh hD x z
        linarith
      · have a := h2 x l
        have b := coercive_distTo_lip hh (hδ l) x z
        have : (1 + C ^ 2) * δ l x ≤ (1 + C ^ 2) * (δ l z + sdist p.h x z) := by gcongr
        linarith
    have := div_le_div_of_nonneg_right key hρ.le
    refine this.trans_eq ?_
    ring
  · obtain ⟨z, hz, e⟩ := (hD x).2
    have a := hx z hz
    rw [← e] at a
    have b : s - C * p.ρ ≤ φ x := by
      rcases h3 x with e' | ⟨l, e'⟩ <;> rw [e']
      · have : 0 < C * p.ρ := by positivity
        linarith
      · have := cmp l x
        have := mul_nonneg (sq_nonneg C) (δ0 l x)
        linarith
    rw [le_div_iff₀ hρ, sub_mul, div_mul_cancel₀ _ hρ.ne']
    exact b

/-! ### Conjugation by the weight -/

/-- The increment of an exponential along a bond. -/
private lemma coercive_exp {a b δ : ℝ} (h1 : a ≤ b + δ) (h2 : b ≤ a + δ) (hδ : δ ≤ 1) :
    |Real.exp a - Real.exp b| ≤ 2 * δ * Real.exp b := by
  have h3 : |a - b| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := Real.abs_exp_sub_one_le (h3.trans hδ)
  have e : Real.exp a - Real.exp b = (Real.exp (a - b) - 1) * Real.exp b := by
    rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos b)]
  exact mul_le_mul_of_nonneg_right (h4.trans (by linarith)) (Real.exp_pos b).le

/-- One bond of the conjugated form. -/
private lemma coercive_bond {w w' f f' δ : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h1 : |w' - w| ≤ 2 * δ * w) (h2 : |w' - w| ≤ 2 * δ * w') :
    (w' * f' - w * f) ^ 2 - 2 * δ ^ 2 * ((w * f) ^ 2 + (w' * f') ^ 2) ≤
      (w' * (w' * f') - w * (w * f)) * (f' - f) := by
  have hδ : 0 ≤ 2 * δ := by
    by_contra h0
    have := (abs_nonneg _).trans h1
    nlinarith
  have a : (w' - w) ^ 2 ≤ 4 * δ ^ 2 * (w * w') := by
    calc (w' - w) ^ 2 = |w' - w| * |w' - w| := by rw [← sq, sq_abs]
      _ ≤ (2 * δ * w) * (2 * δ * w') := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b : (w' - w) ^ 2 * (f * f') ≤ 2 * δ ^ 2 * ((w * f) ^ 2 + (w' * f') ^ 2) := by
    calc (w' - w) ^ 2 * (f * f') ≤ (w' - w) ^ 2 * |f * f'| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ 4 * δ ^ 2 * (w * w') * |f * f'| := mul_le_mul_of_nonneg_right a (abs_nonneg _)
      _ = 2 * δ ^ 2 * (2 * |(w * f) * (w' * f')|) := by
          rw [show (w * f) * (w' * f') = (w * w') * (f * f') by ring, abs_mul (w * w'),
            abs_of_pos (mul_pos hw hw')]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [abs_mul, ← sq_abs (w * f), ← sq_abs (w' * f')]
          nlinarith [sq_nonneg (|w * f| - |w' * f'|)]
  have e : (w' * (w' * f') - w * (w * f)) * (f' - f) =
      (w' * f' - w * f) ^ 2 - (w' - w) ^ 2 * (f * f') := by ring
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- The form at `e^{2φ} f` and `f` against the form at `e^φ f`. -/
private lemma coercive_conj (p : Patch N κ) (hh : p.h ≠ 0) {φ : Site N → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ) (f : Site N → ℝ) :
    p.formOf (fun x => Real.exp (φ x) * f x) (fun x => Real.exp (φ x) * f x) -
      8 * δ ^ 2 * ∑ x, (Real.exp (φ x) * f x) ^ 2 ≤
        p.formOf (fun x => Real.exp (φ x) * (Real.exp (φ x) * f x)) f := by
  set G : Site N → ℝ := fun x => Real.exp (φ x) * f x with hG
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      (G (x + e) - G x) ^ 2 - 2 * δ ^ 2 * (G x ^ 2 + G (x + e) ^ 2) ≤
        (Real.exp (φ (x + e)) * G (x + e) - Real.exp (φ x) * G x) * (f (x + e) - f x) := by
    intro e he x
    refine coercive_bond (Real.exp_pos _) (Real.exp_pos _)
      (coercive_exp (hφ e he x).1 (hφ e he x).2 hδ) ?_
    rw [abs_sub_comm]
    exact coercive_exp (hφ e he x).2 (hφ e he x).1 hδ
  have pot : (latPair p.h (fun x => Real.exp (φ x) * G x) fun x => p.V x * f x) =
      latPair p.h G fun x => p.V x * G x := by
    simp only [latPair, hG]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
  have s1 := coercive_shift (fun x => G x ^ 2) (1, 0)
  have s2 := coercive_shift (fun x => G x ^ 2) (0, 1)
  have sum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    add_le_add (key (1, 0) (Or.inl rfl) x) (key (0, 1) (Or.inr rfl) x)
  rw [coercive_form_self p hh, coercive_form p hh, pot]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2] at sum
  simp only [latGrad, Finset.sum_add_distrib]
  linarith

/-- One bond of the solution against the conjugated solution. -/
private lemma coercive_back {w w' f f' δ m : ℝ} (hm : 0 < m) (hw' : m ≤ w')
    (h : |w' - w| ≤ 2 * δ * w) :
    (f' - f) ^ 2 ≤ (m ^ 2)⁻¹ * (2 * (w' * f' - w * f) ^ 2 + 8 * δ ^ 2 * (w * f) ^ 2) := by
  have a : (w' - w) ^ 2 ≤ (2 * δ * w) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have b : m ^ 2 ≤ w' ^ 2 := pow_le_pow_left₀ hm.le hw' 2
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc (f' - f) ^ 2 * m ^ 2 ≤ (f' - f) ^ 2 * w' ^ 2 := by gcongr
    _ = ((w' * f' - w * f) - (w' - w) * f) ^ 2 := by ring
    _ ≤ 2 * (w' * f' - w * f) ^ 2 + 2 * ((w' - w) ^ 2 * f ^ 2) := by
        nlinarith [sq_nonneg ((w' * f' - w * f) + (w' - w) * f)]
    _ ≤ 2 * (w' * f' - w * f) ^ 2 + 2 * ((2 * δ * w) ^ 2 * f ^ 2) := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- The norm on a set where the weight is at least `μ`. -/
private lemma coercive_far (p : Patch N κ) {φ : Site N → ℝ} {δ μ : ℝ} (hδ : δ ≤ 1)
    (hs : 16 * δ ^ 2 ≤ p.h ^ 2 / p.ρ ^ 2)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ) {S : Set (Site N)} (hS : ∀ x ∈ S, μ ≤ φ x)
    (f : Site N → ℝ) :
    p.normOn S f ≤ (Real.exp μ ^ 2)⁻¹ *
      (2 * p.normOn Set.univ fun x => Real.exp (φ x) * f x) := by
  classical
  set G : Site N → ℝ := fun x => Real.exp (φ x) * f x with hG
  set E := (Real.exp μ ^ 2)⁻¹ with hE
  have E0 : 0 < E := by positivity
  have lo : ∀ x ∈ S, Real.exp μ ≤ Real.exp (φ x) := fun x hx => Real.exp_le_exp.2 (hS x hx)
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      (if x ∈ S ∧ x + e ∈ S then (f (x + e) - f x) ^ 2 else 0) ≤
        E * (2 * (G (x + e) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2) := by
    intro e he x
    split_ifs with h
    · exact coercive_back (Real.exp_pos μ) (lo _ h.2)
        (coercive_exp (hφ e he x).1 (hφ e he x).2 hδ)
    · positivity
  have mass : ∀ x, (if x ∈ S then f x ^ 2 else 0) ≤ E * G x ^ 2 := by
    intro x
    split_ifs with h
    · rw [hE, ← div_eq_inv_mul, le_div_iff₀ (by positivity), hG, mul_pow, mul_comm]
      have := pow_le_pow_left₀ (Real.exp_pos μ).le (lo x h) 2
      gcongr
    · positivity
  have s1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    add_le_add (key (1, 0) (Or.inl rfl) x) (key (0, 1) (Or.inr rfl) x)
  have s2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => mass x
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ x, (E * (2 * (G (x + (1, 0)) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2) +
      E * (2 * (G (x + (0, 1)) - G x) ^ 2 + 8 * δ ^ 2 * G x ^ 2)) =
      E * (2 * latGrad G + 16 * δ ^ 2 * ∑ x, G x ^ 2) := by
    rw [latGrad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1] at s1
  have Q0 : 0 ≤ ∑ x, G x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s3 := mul_le_mul_of_nonneg_right hs Q0
  have s4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2 (sq_nonneg p.h))
    (sq_nonneg p.ρ)
  rw [coercive_normOn, coercive_normOn_univ, latMass]
  refine (add_le_add s1 s4).trans ?_
  calc _ ≤ E * (2 * latGrad G + p.h ^ 2 / p.ρ ^ 2 * ∑ x, G x ^ 2) +
        p.h ^ 2 * (E * ∑ x, G x ^ 2) / p.ρ ^ 2 := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- Multiplication by a function constant on the support of each reading preserves `𝒳`. -/
private lemma coercive_null_mul {p : Patch N κ} {T : Finset κ} {f w : Site N → ℝ}
    (hf : p.NullOn T f) (hw : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → w x = m) :
    p.NullOn T fun x => w x * f x := by
  refine ⟨fun x hx => by simp only [hf.1 x hx, mul_zero], fun l hl => ?_⟩
  obtain ⟨m, hm⟩ := hw l
  have e : latPair p.h (p.e l) (fun x => w x * f x) = m * latPair p.h (p.e l) f := by
    simp only [latPair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p.e l x = 0
    · rw [hx]; ring
    · rw [hm x hx]; ring
  rw [e, hf.2 l hl, mul_zero]

/-! ### Decay -/

/-- Decay of the solution of the restricted equation away from the support `Z` of the forcing. -/
theorem pinned_decay : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ : ℝ)
    (T : Finset κ), IsPatch C (1 / 2) p → 1 ≤ m₀ → GuardOK Cg m₀ p.h (p.regionOf T) p.V →
    m₀ * p.ρ ≤ c₁ → ∀ (Z : Set (Site N)) (F f : Site N → ℝ) (t : ℝ), SuppIn Z F → 0 ≤ t →
    (∀ g, SuppIn (p.regionOf T) g → |latPair p.h g F| ≤ t * Real.sqrt (p.normOn Set.univ g)) →
    p.NullOn T f → (∀ g, p.NullOn T g → p.formOf g f = latPair p.h g F) → ∀ s : ℝ, 0 ≤ s →
      p.normOn (p.awayFrom Z s) f ≤ K * Real.exp (-(c * s / p.ρ)) * t ^ 2 := by
  intro C Cg hC hCg
  obtain ⟨c₁, K₀, hc₁, hK₀, H⟩ := pinned_coercive C Cg hC hCg
  set K₁ := K₀ + 1 with hK₁
  have K1 : 1 ≤ K₁ := by linarith
  have K1' : 0 < K₁ := by linarith
  set A := 1 + C ^ 2 with hA
  have A0 : 0 < A := by positivity
  set c₀ := 1 / (4 * A * K₁) with hc₀
  have c0 : 0 < c₀ := by positivity
  have cA : c₀ * A * K₁ = 1 / 4 := by rw [hc₀]; field_simp
  have cA' : c₀ * A ≤ 1 / 4 := by
    have : 0 < c₀ * A := by positivity
    nlinarith
  refine ⟨c₁, 2 * c₀, 4 * K₁ ^ 2 * Real.exp (2 * c₀ * C), hc₁, by positivity, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ T hp hm hg hs Z F f t hF ht hdual hf heq s hs0
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have co : ∀ g, p.NullOn T g → p.normOn Set.univ g ≤ K₁ * p.formOf g g := fun g hg' => by
    have a := H N κ p m₀ T hp hm hg hs g hg'
    have b := coercive_norm_nonneg p Set.univ g
    have : 0 ≤ p.formOf g g := by
      by_contra h0
      have := mul_neg_of_pos_of_neg hK₀ (not_le.1 h0)
      linarith
    linarith
  have n0 := coercive_norm_nonneg p Set.univ f
  have pair0 : p.formOf f f ≤ t * Real.sqrt (p.normOn Set.univ f) := by
    rw [heq f hf]
    exact (le_abs_self _).trans (hdual f hf.1)
  have en : p.formOf f f ≤ K₁ * t ^ 2 := by
    have a := co f hf
    have b := Real.sq_sqrt n0
    have r0 := Real.sqrt_nonneg (p.normOn Set.univ f)
    set r := Real.sqrt (p.normOn Set.univ f)
    have c : r ≤ K₁ * t := by
      rcases r0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · have : r * r ≤ r * (K₁ * t) := by nlinarith
        exact le_of_mul_le_mul_left this h0
    calc _ ≤ t * r := pair0
      _ ≤ t * (K₁ * t) := by gcongr
      _ = _ := by ring
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · have F0 : ∀ x, F x = 0 := fun x => hF x (by rw [hZ]; exact Set.notMem_empty x)
    have a := co f hf
    have b : latPair p.h f F = 0 := by simp [latPair, F0]
    rw [heq f hf, b, mul_zero] at a
    exact ((coercive_norm_mono p (Set.subset_univ _) f).trans a).trans (by positivity)
  obtain ⟨φ, φZ, φe, φl, φs⟩ := coercive_weight hC hp hZ
  set δ := c₀ * A * p.h / p.ρ with hδ
  have hq : p.h / p.ρ ≤ 1 := (div_le_one hρ).2 hp.mesh_le
  have δ1 : δ ≤ 1 := by
    have : 0 ≤ p.h / p.ρ := by positivity
    rw [hδ, mul_div_assoc]
    nlinarith
  have δ2 : δ ^ 2 = (c₀ * A) ^ 2 * (p.h ^ 2 / p.ρ ^ 2) := by rw [hδ]; ring
  have hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      c₀ * φ (x + e) ≤ c₀ * φ x + δ ∧ c₀ * φ x ≤ c₀ * φ (x + e) + δ := by
    intro e he x
    have st := (coercive_step hh he x).1
    have a := φl (x + e) x
    have b := φl x (x + e)
    rw [coercive_comm] at a
    have d : A / p.ρ * sdist p.h x (x + e) ≤ A / p.ρ * p.h := by gcongr
    have e1 : δ = c₀ * (A / p.ρ * p.h) := by rw [hδ]; ring
    rw [e1]
    constructor <;> rw [← mul_add] <;> exact mul_le_mul_of_nonneg_left (by linarith) c0.le
  set G : Site N → ℝ := fun x => Real.exp (c₀ * φ x) * f x with hG
  have cst : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → Real.exp (c₀ * φ x) = m := fun l => by
    obtain ⟨m, hm'⟩ := φe l
    exact ⟨Real.exp (c₀ * m), fun x hx => by rw [hm' x hx]⟩
  have hGn : p.NullOn T G := coercive_null_mul hf cst
  have conj := coercive_conj p hh.ne' (φ := fun x => c₀ * φ x) δ1 hφ f
  have test : p.formOf (fun x => Real.exp (c₀ * φ x) * (Real.exp (c₀ * φ x) * f x)) f =
      p.formOf f f := by
    rw [heq _ (coercive_null_mul hGn cst), heq f hf]
    simp only [latPair]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : x ∈ Z
    · rw [φZ x hx, mul_zero, Real.exp_zero, one_mul]
      simp only [hG, φZ x hx, mul_zero, Real.exp_zero, one_mul]
    · rw [hF x hx, mul_zero, mul_zero]
  rw [test] at conj
  have nG : p.normOn Set.univ G ≤ 2 * K₁ ^ 2 * t ^ 2 := by
    have a := co G hGn
    have b : 8 * δ ^ 2 * ∑ x, G x ^ 2 ≤ 8 * (c₀ * A) ^ 2 * p.normOn Set.univ G := by
      rw [coercive_normOn_univ, δ2]
      have := coercive_grad_nonneg G
      calc _ = 8 * (c₀ * A) ^ 2 * (latMass p.h G / p.ρ ^ 2) := by rw [latMass]; ring
        _ ≤ _ := by gcongr; linarith
    have c : K₁ * (8 * (c₀ * A) ^ 2) ≤ 1 / 2 := by
      have : K₁ * (8 * (c₀ * A) ^ 2) = 8 * (c₀ * A * K₁) * (c₀ * A) := by ring
      rw [this, cA]
      linarith
    have d := mul_le_mul_of_nonneg_right c (coercive_norm_nonneg p Set.univ G)
    have e : p.formOf G G ≤ K₁ * t ^ 2 + 8 * (c₀ * A) ^ 2 * p.normOn Set.univ G := by linarith
    have := mul_le_mul_of_nonneg_left e K1'.le
    nlinarith
  have far := coercive_far p (φ := fun x => c₀ * φ x) (μ := c₀ * (s / p.ρ - C)) δ1 (by
      rw [δ2]
      have : 0 ≤ p.h ^ 2 / p.ρ ^ 2 := by positivity
      have h2 : (c₀ * A) ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      nlinarith) hφ (S := p.awayFrom Z s)
    (fun x hx => mul_le_mul_of_nonneg_left (φs s x hx) c0.le) f
  have ex : (Real.exp (c₀ * (s / p.ρ - C)) ^ 2)⁻¹ =
      Real.exp (2 * c₀ * C) * Real.exp (-(2 * c₀ * s / p.ρ)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg, ← Real.exp_add]
    refine congrArg _ ?_
    push_cast
    ring
  rw [ex] at far
  refine far.trans ?_
  calc _ ≤ Real.exp (2 * c₀ * C) * Real.exp (-(2 * c₀ * s / p.ρ)) *
        (2 * (2 * K₁ ^ 2 * t ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### The first lift -/

/-- A quantity which is at most quadratic at each scale is at most linear. -/
private lemma coercive_rescale {X a b n : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b)
    (H : ∀ r : ℝ, 0 < r → r * X ≤ a * (r ^ 2 * n ^ 2) + b) : X ≤ (a + b) * n := by
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    by_contra hX
    have hX := not_le.1 hX
    have h1 := H ((b + 1) / X) (by positivity)
    rw [← h0, div_mul_cancel₀ _ hX.ne'] at h1
    linarith
  · have h1 := H n⁻¹ (by positivity)
    rw [inv_pow, inv_mul_cancel₀ (by positivity), mul_one, ← div_eq_inv_mul, div_le_iff₀ h0] at h1
    exact h1

/-- The clamped values of two numbers. -/
private lemma coercive_clamp {a b d : ℝ} (hd : 0 ≤ d) (h : a ≤ b + d) :
    min 1 (max 0 a) ≤ min 1 (max 0 b) + d := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

omit [NeZero N] in
/-- The area of a rectangle of scale `ρ`. -/
private lemma coercive_area {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q) :
    h ^ 2 * (Q.card : ℝ) ≤ C ^ 2 * ρ ^ 2 := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have a1 : (latBox a m₁ m₂).card ≤ m₁ * m₂ := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have a2 : ((latBox a m₁ m₂).card : ℝ) ≤ m₁ * m₂ := by exact_mod_cast a1
  calc h ^ 2 * ((latBox a m₁ m₂).card : ℝ) ≤ h ^ 2 * (m₁ * m₂) := by gcongr
    _ = (h * m₁) * (h * m₂) := by ring
    _ ≤ (C * ρ) * (C * ρ) := mul_le_mul u1 u2 (by positivity)
        ((by positivity : 0 ≤ h * (m₁ : ℝ)).trans u1)
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- A cutoff of the cell divided by the integral of the reading. -/
private lemma coercive_first {C : ℝ} (hC : 1 ≤ C) {p : Patch N κ} (hp : IsPatch C (1 / 2) p)
    (l : κ) : ∃ w : Site N → ℝ, (∀ x ∉ p.cell l, w x = 0) ∧ latPair p.h (p.e l) w = 1 ∧
      p.normOn Set.univ w ≤ 20 * C ^ 4 := by
  classical
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  obtain ⟨δ, hδ⟩ := coercive_distTo p.h (coercive_supp hp l).1
  set I := latPair p.h (p.e l) fun _ => 1 with hI
  have I1 : 1 / 2 ≤ I := by
    have := (abs_le.1 (hp.read l).total).1
    linarith
  have I0 : 0 < I := by linarith
  set η : Site N → ℝ := fun x => min 1 (max 0 (1 - C * δ x / p.ρ)) with hη
  have η0 : ∀ x, 0 ≤ η x := fun x => le_min zero_le_one (le_max_left _ _)
  have η1 : ∀ x, η x ≤ 1 := fun x => min_le_left _ _
  have ηs : ∀ x, p.e l x ≠ 0 → η x = 1 := fun x hx => by
    have a := (hδ x).1 x hx
    rw [coercive_self] at a
    have b : C * δ x / p.ρ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC0.le a) hρ.le
    exact min_eq_left (le_max_of_le_right (by linarith))
  have ηz : ∀ x ∉ p.cell l, η x = 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := (hδ x).2
    have a := (hp.read l).margin z hz x hx
    rw [coercive_comm, ← e, div_le_iff₀ hC0] at a
    have b : 1 ≤ C * δ x / p.ρ := by rw [le_div_iff₀ hρ]; linarith
    have c : max 0 (1 - C * δ x / p.ρ) = 0 := max_eq_left (by linarith)
    simp only [hη, c]
    exact min_eq_right zero_le_one
  have ηl : ∀ x y, η x ≤ η y + C / p.ρ * sdist p.h x y := fun x y => by
    refine coercive_clamp (mul_nonneg (by positivity) (coercive_dist_nonneg hh _ _)) ?_
    have a := coercive_distTo_lip hh hδ y x
    rw [coercive_comm] at a
    have b : C / p.ρ * δ y ≤ C / p.ρ * (δ x + sdist p.h x y) := by gcongr
    have c : ∀ z, C * δ z / p.ρ = C / p.ρ * δ z := fun z => by ring
    rw [c, c]
    linarith
  refine ⟨fun x => I⁻¹ * η x, fun x hx => by simp only [ηz x hx, mul_zero], ?_, ?_⟩
  · have e : latPair p.h (p.e l) (fun x => I⁻¹ * η x) = I⁻¹ * I := by
      simp only [hI, latPair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : p.e l x = 0
      · rw [hx]; ring
      · rw [ηs x hx]; ring
    rw [e, inv_mul_cancel₀ I0.ne']
  · have Q1 := coercive_area hh (hp.box l)
    set Q := p.cell l
    have cnt : ∑ x, (if x ∈ Q then (1 : ℝ) else 0) = Q.card := by simp
    have b0 : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x, (η (x + e) - η x) ^ 2 ≤
        (C / p.ρ * p.h) ^ 2 * ((if x ∈ Q then 1 else 0) + if x + e ∈ Q then 1 else 0) := by
      intro e he x
      have st := (coercive_step hh he x).1
      have a := ηl (x + e) x
      have b := ηl x (x + e)
      rw [coercive_comm] at a
      have d : C / p.ρ * sdist p.h x (x + e) ≤ C / p.ρ * p.h := by gcongr
      have sqd : (η (x + e) - η x) ^ 2 ≤ (C / p.ρ * p.h) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have s0 := sq_nonneg (C / p.ρ * p.h)
      by_cases h1 : x ∈ Q
      · rw [ite_eq_left h1]
        split_ifs <;> linarith
      · by_cases h2 : x + e ∈ Q
        · rw [ite_eq_right h1, ite_eq_left h2]
          linarith
        · rw [ηz _ h1, ηz _ h2, ite_eq_right h1, ite_eq_right h2]
          norm_num
    have gr : latGrad η ≤ (C / p.ρ * p.h) ^ 2 * (4 * Q.card) := by
      refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
        add_le_add (b0 (1, 0) (Or.inl rfl) x) (b0 (0, 1) (Or.inr rfl) x)).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [coercive_shift (fun x => if x ∈ Q then (1 : ℝ) else 0),
        coercive_shift (fun x => if x ∈ Q then (1 : ℝ) else 0), cnt]
      ring
    have ma : latMass p.h η ≤ p.h ^ 2 * Q.card := by
      rw [latMass, ← cnt]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
      split_ifs with h1
      · exact pow_le_one₀ (η0 x) (η1 x)
      · rw [ηz x h1, sq, mul_zero]
    have tot : p.normOn Set.univ η ≤ 5 * C ^ 4 := by
      rw [coercive_normOn_univ]
      have g1 : latGrad η ≤ 4 * C ^ 4 := by
        refine gr.trans ?_
        calc (C / p.ρ * p.h) ^ 2 * (4 * Q.card) =
              4 * C ^ 2 * (p.h ^ 2 * Q.card) / p.ρ ^ 2 := by ring
          _ ≤ 4 * C ^ 2 * (C ^ 2 * p.ρ ^ 2) / p.ρ ^ 2 := by gcongr
          _ = 4 * C ^ 4 := by field_simp
      have g2 : latMass p.h η / p.ρ ^ 2 ≤ C ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        exact ma.trans Q1
      have g3 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
      linarith
    rw [coercive_norm_smul]
    have i2 : I⁻¹ ^ 2 ≤ 4 := by
      have : I⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ I0 two_pos]
        linarith
      calc I⁻¹ ^ 2 ≤ 2 ^ 2 := by gcongr
        _ = 4 := by norm_num
    calc _ ≤ 4 * (5 * C ^ 4) := mul_le_mul i2 tot (coercive_norm_nonneg _ _ _) (by norm_num)
      _ = _ := by ring

/-! ### The dual bound of the first lift -/

/-- Polarization of the relative form bound at one scale. -/
private lemma coercive_polar {h C m₀ s : ℝ} {S : Set (Site N)} {V : Site N → ℝ}
    (hV : SmallForm C m₀ h S V) (h1 : h ≤ s) (h2 : s ≤ 1) (a : Site N) {f g : Site N → ℝ}
    (hf : SuppIn {x | x ∈ S ∧ h * torusDist x a ≤ s} f)
    (hg : SuppIn {x | x ∈ S ∧ h * torusDist x a ≤ s} g) :
    |latPair h f fun x => V x * g x| ≤ C * m₀ * s / 2 *
      ((latGrad f + latMass h f / s ^ 2) + (latGrad g + latMass h g / s ^ 2)) := by
  have u := hV s h1 h2 a (fun x => f x + g x) fun x hx => by
    simp only [hf x hx, hg x hx, add_zero]
  have v := hV s h1 h2 a (fun x => f x - g x) fun x hx => by
    simp only [hf x hx, hg x hx, sub_zero]
  have e1 : (latPair h (fun x => f x + g x) fun x => V x * (f x + g x)) -
      (latPair h (fun x => f x - g x) fun x => V x * (f x - g x)) =
      4 * latPair h f fun x => V x * g x := by
    simp only [latPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : latGrad (fun x => f x + g x) + latGrad (fun x => f x - g x) =
      2 * (latGrad f + latGrad g) := by
    simp only [latGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : latMass h (fun x => f x + g x) + latMass h (fun x => f x - g x) =
      2 * (latMass h f + latMass h g) := by
    simp only [latMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e4 : C * m₀ * s * (latGrad (fun x => f x + g x) + latMass h (fun x => f x + g x) / s ^ 2) +
      C * m₀ * s * (latGrad (fun x => f x - g x) + latMass h (fun x => f x - g x) / s ^ 2) =
      4 * (C * m₀ * s / 2 *
        ((latGrad f + latMass h f / s ^ 2) + (latGrad g + latMass h g / s ^ 2))) := by
    calc _ = C * m₀ * s * ((latGrad (fun x => f x + g x) + latGrad (fun x => f x - g x)) +
          (latMass h (fun x => f x + g x) + latMass h (fun x => f x - g x)) / s ^ 2) := by ring
      _ = _ := by rw [e2, e3]; ring
  have u' := abs_le.1 u
  have v' := abs_le.1 v
  rw [abs_le]
  constructor <;> linarith [u'.1, u'.2, v'.1, v'.2]

omit [Fintype κ] [DecidableEq κ] in
/-- The norm at scale `2 C ρ` after a cutoff at that scale. -/
private lemma coercive_cut {C : ℝ} (hC : 1 ≤ C) (p : Patch N κ) (hh : 0 < p.h) (hρ : 0 < p.ρ)
    {χ : Site N → ℝ} (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hl : ∀ x y, χ x ≤ χ y + (C * p.ρ)⁻¹ * sdist p.h x y) (g : Site N → ℝ) :
    latGrad (fun x => χ x * g x) + latMass p.h (fun x => χ x * g x) / (2 * C * p.ρ) ^ 2 ≤
      5 * p.normOn Set.univ g := by
  have hC0 : 0 < C := by linarith
  have i0 : (C * p.ρ)⁻¹ ≤ p.ρ⁻¹ := by
    refine inv_anti₀ hρ ?_
    nlinarith
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      (χ (x + e) * g (x + e) - χ x * g x) ^ 2 ≤
        2 * (g (x + e) - g x) ^ 2 + 2 * (p.ρ⁻¹ * p.h) ^ 2 * g x ^ 2 := by
    intro e he x
    have st := (coercive_step hh he x).1
    have a := hl (x + e) x
    have b := hl x (x + e)
    rw [coercive_comm] at a
    have d : (C * p.ρ)⁻¹ * sdist p.h x (x + e) ≤ p.ρ⁻¹ * p.h :=
      mul_le_mul i0 st (coercive_dist_nonneg hh _ _) (by positivity)
    have sqd : (χ (x + e) - χ x) ^ 2 ≤ (p.ρ⁻¹ * p.h) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have c2 : χ (x + e) ^ 2 ≤ 1 := pow_le_one₀ (h0 _) (h1 _)
    calc _ = (χ (x + e) * (g (x + e) - g x) + (χ (x + e) - χ x) * g x) ^ 2 := by ring
      _ ≤ 2 * (χ (x + e) ^ 2 * (g (x + e) - g x) ^ 2) + 2 * ((χ (x + e) - χ x) ^ 2 * g x ^ 2) := by
          nlinarith [sq_nonneg (χ (x + e) * (g (x + e) - g x) - (χ (x + e) - χ x) * g x)]
      _ ≤ 2 * (1 * (g (x + e) - g x) ^ 2) + 2 * ((p.ρ⁻¹ * p.h) ^ 2 * g x ^ 2) := by gcongr
      _ = _ := by ring
  have gr : latGrad (fun x => χ x * g x) ≤ 2 * latGrad g + 4 * (latMass p.h g / p.ρ ^ 2) := by
    refine (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      add_le_add (key (1, 0) (Or.inl rfl) x) (key (0, 1) (Or.inr rfl) x)).trans_eq ?_
    simp only [latGrad, latMass, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have ma : latMass p.h (fun x => χ x * g x) ≤ latMass p.h g := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h0 x) (h1 x))
  have M0 := coercive_mass_nonneg p.h g
  have ma' : latMass p.h (fun x => χ x * g x) / (2 * C * p.ρ) ^ 2 ≤ latMass p.h g / p.ρ ^ 2 := by
    have : p.ρ ≤ 2 * C * p.ρ := by nlinarith
    gcongr
  have G0 := coercive_grad_nonneg g
  rw [coercive_normOn_univ]
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- The first lift, inserted in the equation, in the dual of `‖·‖_ρ`; the bound does not contain
`m₀`. -/
private lemma coercive_dual {C Cg m₀ : ℝ} (hC : 1 ≤ C) (hCg : 1 ≤ Cg) {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) (hm : 1 ≤ m₀) {T : Finset κ}
    (hg : GuardOK Cg m₀ p.h (p.regionOf T) p.V) (hs : m₀ * p.ρ ≤ 1 / (2 * C)) {l : κ} (hl : l ∈ T)
    {w : Site N → ℝ} (hw : ∀ x ∉ p.cell l, w x = 0) (hn : p.normOn Set.univ w ≤ 20 * C ^ 4)
    (g : Site N → ℝ) (hgs : SuppIn (p.regionOf T) g) :
    |latPair p.h g fun x => latLap p.h w x + p.V x * w x| ≤
      (1 / 2 + 5 * (C * Cg) + (1 / 2 + C * Cg) * (20 * C ^ 4)) *
        Real.sqrt (p.normOn Set.univ g) := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  have hCg0 : 0 < Cg := by linarith
  have hm0 : 0 < m₀ := by linarith
  rw [le_div_iff₀ (by positivity)] at hs
  have hs1 : 2 * C * p.ρ ≤ 1 := by
    have : p.ρ ≤ m₀ * p.ρ := by nlinarith
    calc 2 * C * p.ρ ≤ 2 * C * (m₀ * p.ρ) := by gcongr
      _ ≤ 1 := by linarith
  have hs2 : p.h ≤ 2 * C * p.ρ := by
    have := hp.mesh_le
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a ∈ p.cell l := by
    obtain ⟨x, hx⟩ := (coercive_supp hp l).1
    exact ⟨x, (coercive_supp hp l).2 x hx⟩
  set χ : Site N → ℝ := fun x => min 1 (max 0 (2 - (C * p.ρ)⁻¹ * sdist p.h x a)) with hχ
  have χ0 : ∀ x, 0 ≤ χ x := fun x => le_min zero_le_one (le_max_left _ _)
  have χ1 : ∀ x, χ x ≤ 1 := fun x => min_le_left _ _
  have χl : ∀ x y, χ x ≤ χ y + (C * p.ρ)⁻¹ * sdist p.h x y := fun x y => by
    refine coercive_clamp (mul_nonneg (by positivity) (coercive_dist_nonneg hh _ _)) ?_
    have u := coercive_tri hh y x a
    rw [coercive_comm p.h y x] at u
    have v : (C * p.ρ)⁻¹ * sdist p.h y a ≤
        (C * p.ρ)⁻¹ * (sdist p.h x y + sdist p.h x a) := by gcongr
    linarith
  have χc : ∀ x ∈ p.cell l, χ x = 1 := fun x hx => by
    have u := coercive_diam hh (hp.box l) hx ha
    have v : (C * p.ρ)⁻¹ * sdist p.h x a ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one (by positivity)]
      exact u
    exact min_eq_left (le_max_of_le_right (by linarith))
  have χz : ∀ x, 2 * C * p.ρ < p.h * torusDist x a → χ x = 0 := fun x hx => by
    have v : 2 ≤ (C * p.ρ)⁻¹ * sdist p.h x a := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), sdist]
      linarith
    have c : max 0 (2 - (C * p.ρ)⁻¹ * sdist p.h x a) = 0 := max_eq_left (by linarith)
    simp only [hχ, c]
    exact min_eq_right zero_le_one
  have w0 := coercive_norm_nonneg p Set.univ w
  -- the bound without a scale
  have key : ∀ g : Site N → ℝ, SuppIn (p.regionOf T) g →
      |latPair p.h g fun x => latLap p.h w x + p.V x * w x| ≤
        (1 / 2 + 5 * (C * Cg)) * p.normOn Set.univ g + (1 / 2 + C * Cg) * (20 * C ^ 4) := by
    intro g hgs
    have g0 := coercive_norm_nonneg p Set.univ g
    have kin : |latPair p.h g (latLap p.h w)| ≤ 1 / 2 * latGrad g + 1 / 2 * latGrad w := by
      rw [latPair_latLap hh.ne']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [latGrad, latGrad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_le]
      constructor <;>
        nlinarith [sq_nonneg ((g (x + (1, 0)) - g x) + (w (x + (1, 0)) - w x)),
          sq_nonneg ((g (x + (1, 0)) - g x) - (w (x + (1, 0)) - w x)),
          sq_nonneg ((g (x + (0, 1)) - g x) + (w (x + (0, 1)) - w x)),
          sq_nonneg ((g (x + (0, 1)) - g x) - (w (x + (0, 1)) - w x))]
    have e : (latPair p.h g fun x => p.V x * w x) =
        latPair p.h (fun x => χ x * g x) fun x => p.V x * w x := by
      simp only [latPair]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      by_cases hx : x ∈ p.cell l
      · rw [χc x hx, one_mul]
      · rw [hw x hx, mul_zero, mul_zero, mul_zero]
    have pot := coercive_polar hg.small hs2 hs1 a (f := fun x => χ x * g x) (g := w)
      (fun x hx => by
        by_cases h1 : x ∈ p.regionOf T
        · have : χ x = 0 := χz x (not_le.1 fun h2 => hx ⟨h1, h2⟩)
          simp only [this, zero_mul]
        · simp only [hgs x h1, mul_zero])
      fun x hx => hw x fun h1 => hx ⟨⟨l, hl, h1⟩, by
        have := coercive_diam hh (hp.box l) h1 ha
        rw [sdist] at this
        have : 0 < C * p.ρ := by positivity
        linarith⟩
    rw [← e] at pot
    have n1 := coercive_cut hC p hh hρ χ0 χ1 χl g
    have M0 := coercive_mass_nonneg p.h w
    have n2 : latGrad w + latMass p.h w / (2 * C * p.ρ) ^ 2 ≤ p.normOn Set.univ w := by
      rw [coercive_normOn_univ]
      have : p.ρ ≤ 2 * C * p.ρ := by nlinarith
      gcongr
    have k1 : Cg * m₀ * (2 * C * p.ρ) / 2 ≤ C * Cg := by
      have : m₀ * p.ρ ≤ 1 := by nlinarith [mul_pos hm0 hρ]
      calc _ = C * Cg * (m₀ * p.ρ) := by ring
        _ ≤ C * Cg * 1 := by gcongr
        _ = _ := mul_one _
    have pot' : |latPair p.h g fun x => p.V x * w x| ≤
        C * Cg * (5 * p.normOn Set.univ g + p.normOn Set.univ w) :=
      pot.trans (mul_le_mul k1 (add_le_add n1 n2) (add_nonneg
        (add_nonneg (coercive_grad_nonneg _) (div_nonneg (coercive_mass_nonneg _ _) (sq_nonneg _)))
        (add_nonneg (coercive_grad_nonneg _) (div_nonneg M0 (sq_nonneg _)))) (by positivity))
    have dg : latGrad g ≤ p.normOn Set.univ g := by
      rw [coercive_normOn_univ]
      exact le_add_of_nonneg_right (div_nonneg (coercive_mass_nonneg _ _) (sq_nonneg _))
    have dw : latGrad w ≤ p.normOn Set.univ w := by
      rw [coercive_normOn_univ]
      exact le_add_of_nonneg_right (div_nonneg M0 (sq_nonneg _))
    rw [coercive_pair_add p.h g (latLap p.h w) fun x => p.V x * w x]
    refine (abs_add_le _ _).trans ((add_le_add kin pot').trans ?_)
    have : C * Cg * p.normOn Set.univ w ≤ C * Cg * (20 * C ^ 4) := by gcongr
    linarith
  refine coercive_rescale (Real.sqrt_nonneg _) (by positivity) fun r hr => ?_
  have k := key (fun x => r * g x) fun x hx => by simp only [hgs x hx, mul_zero]
  have e : (latPair p.h (fun x => r * g x) fun x => latLap p.h w x + p.V x * w x) =
      r * latPair p.h g fun x => latLap p.h w x + p.V x * w x := by
    simp only [latPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, abs_mul, abs_of_pos hr, coercive_norm_smul] at k
  rw [Real.sq_sqrt (coercive_norm_nonneg _ _ _)]
  exact k

/-! ### The lifts -/

/-- The restricted equation has a solution when the form is definite. -/
private lemma coercive_solve {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (X : Submodule ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ)
    (hB : ∀ f ∈ X, B f f = 0 → f = 0) : ∃ f ∈ X, ∀ g ∈ X, B g f = L g := by
  set A : X →ₗ[ℝ] Module.Dual ℝ X := B.flip.domRestrict₁₂ X X with hA
  have ap : ∀ f g : X, A f g = B g f := fun f g => rfl
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have := hB f f.property (by rw [← ap, hf, LinearMap.zero_apply])
    exact Subtype.ext this
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := X)).symm).1 inj
  obtain ⟨f, hf⟩ := sur (L.domRestrict X)
  refine ⟨f, f.property, fun g hg => ?_⟩
  rw [← ap f ⟨g, hg⟩, hf, LinearMap.domRestrict_apply]

private lemma coercive_pair_left (h c : ℝ) (f₁ f₂ g : Site N → ℝ) :
    latPair h (f₁ + f₂) g = latPair h f₁ g + latPair h f₂ g ∧
      latPair h (c • f₁) g = c * latPair h f₁ g := by
  constructor
  · simp only [latPair, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  · simp only [latPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

private lemma coercive_pair_right (h c : ℝ) (f g₁ g₂ : Site N → ℝ) :
    latPair h f (g₁ + g₂) = latPair h f g₁ + latPair h f g₂ ∧
      latPair h f (c • g₁) = c * latPair h f g₁ := by
  constructor
  · simp only [latPair, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  · simp only [latPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype κ] [DecidableEq κ] in
private lemma coercive_form_right (p : Patch N κ) (c : ℝ) (f g₁ g₂ : Site N → ℝ) :
    p.formOf f (g₁ + g₂) = p.formOf f g₁ + p.formOf f g₂ ∧
      p.formOf f (c • g₁) = c * p.formOf f g₁ := by
  constructor
  · rw [Patch.formOf, Patch.formOf, Patch.formOf, ← coercive_pair_add]
    refine congrArg _ (funext fun x => ?_)
    simp only [latLap, Pi.add_apply]
    ring
  · rw [Patch.formOf, Patch.formOf, ← (coercive_pair_right p.h c f _ 0).2]
    refine congrArg _ (funext fun x => ?_)
    simp only [latLap, Pi.smul_apply, smul_eq_mul]
    ring

omit [Fintype κ] [DecidableEq κ] in
/-- The solution on `𝒳` for a given forcing. -/
private lemma coercive_exists {p : Patch N κ} (hh : 0 < p.h) (hρ : 0 < p.ρ) {T : Finset κ}
    {K : ℝ} (hc : ∀ f, p.NullOn T f → p.normOn Set.univ f ≤ K * p.formOf f f)
    (F : Site N → ℝ) :
    ∃ f, p.NullOn T f ∧ ∀ g, p.NullOn T g → p.formOf g f = latPair p.h g F := by
  let X : Submodule ℝ (Site N → ℝ) :=
    { carrier := {f | p.NullOn T f}
      add_mem' := fun {f g} hf hg => ⟨fun x hx => by
          rw [Pi.add_apply, hf.1 x hx, hg.1 x hx, add_zero], fun l hl => by
          rw [(coercive_pair_right p.h 0 (p.e l) f g).1, hf.2 l hl, hg.2 l hl, add_zero]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun l _ => by simp [latPair]⟩
      smul_mem' := fun c f hf => ⟨fun x hx => by
          rw [Pi.smul_apply, hf.1 x hx, smul_zero], fun l hl => by
          rw [(coercive_pair_right p.h c (p.e l) f 0).2, hf.2 l hl, mul_zero]⟩ }
  let B : (Site N → ℝ) →ₗ[ℝ] (Site N → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ p.formOf
    (fun f₁ f₂ g => (coercive_pair_left p.h 0 f₁ f₂ _).1)
    (fun c f g => (coercive_pair_left p.h c f 0 _).2)
    (fun f g₁ g₂ => (coercive_form_right p 0 f g₁ g₂).1)
    (fun c f g => (coercive_form_right p c f g 0).2)
  let L : (Site N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => latPair p.h g F
      map_add' := fun f g => (coercive_pair_left p.h 0 f g F).1
      map_smul' := fun c f => (coercive_pair_left p.h c f 0 F).2 }
  refine coercive_solve X B L fun f hf h0 => ?_
  have a := hc f hf
  have b : p.formOf f f = 0 := h0
  have G0 := coercive_grad_nonneg f
  have M0 := coercive_mass_nonneg p.h f
  have q0 : 0 ≤ latMass p.h f / p.ρ ^ 2 := by positivity
  rw [b, mul_zero, coercive_normOn_univ] at a
  have q1 : latMass p.h f / p.ρ ^ 2 = 0 := by linarith
  have q2 : latMass p.h f = 0 := (div_eq_zero_iff.1 q1).resolve_right (by positivity)
  have q3 : ∑ x, f x ^ 2 = 0 := (mul_eq_zero.1 q2).resolve_left (by positivity)
  funext x
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 q3 x (Finset.mem_univ x))

/-- The real lifts `W_l`, with the readings of a unit vector, zero form against `𝒳`, and decay from
the cell `l`; the third bound of (49.4) [eq:P68]. They depend on the patch only. -/
theorem exists_lifts : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ : ℝ)
    (T : Finset κ), IsPatch C (1 / 2) p → 1 ≤ m₀ → GuardOK Cg m₀ p.h (p.regionOf T) p.V →
    m₀ * p.ρ ≤ c₁ → ∃ W : κ → Site N → ℝ, ∀ l ∈ T, SuppIn (p.regionOf T) (W l) ∧
      (∀ m ∈ T, latPair p.h (p.e m) (W l) = if m = l then 1 else 0) ∧
      (∀ g, p.NullOn T g → p.formOf g (W l) = 0) ∧
      ∀ s : ℝ, 0 ≤ s → p.normOn (p.awayFrom (p.cell l) s) (W l) ≤ 
        K * Real.exp (-(c * s / p.ρ)) := by
  intro C Cg hC hCg
  obtain ⟨c₂, K₂, hc₂, hK₂, H₂⟩ := pinned_coercive C Cg hC hCg
  obtain ⟨c₃, c, K₃, hc₃, hc, hK₃, H₃⟩ := pinned_decay C Cg hC hCg
  have hC0 : 0 < C := by linarith
  have hCg0 : 0 < Cg := by linarith
  set t := 1 / 2 + 5 * (C * Cg) + (1 / 2 + C * Cg) * (20 * C ^ 4) with ht
  have t0 : 0 < t := by positivity
  refine ⟨min (min c₂ c₃) (1 / (2 * C)), c, 2 * (20 * C ^ 4) + 2 * (K₃ * Real.exp c * t ^ 2),
    by positivity, hc, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ T hp hm hg hs
  have hs₂ := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs₃ := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs₄ := hs.trans (min_le_right _ _)
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have co := H₂ N κ p m₀ T hp hm hg hs₂
  have H : ∀ l, ∃ W : Site N → ℝ, l ∈ T → SuppIn (p.regionOf T) W ∧
      (∀ m ∈ T, latPair p.h (p.e m) W = if m = l then 1 else 0) ∧
      (∀ g, p.NullOn T g → p.formOf g W = 0) ∧
      ∀ s : ℝ, 0 ≤ s → p.normOn (p.awayFrom (p.cell l) s) W ≤
        (2 * (20 * C ^ 4) + 2 * (K₃ * Real.exp c * t ^ 2)) * Real.exp (-(c * s / p.ρ)) := by
    intro l
    by_cases hl : l ∈ T
    swap
    · exact ⟨0, fun h => absurd h hl⟩
    obtain ⟨w, hw, hw1, hwn⟩ := coercive_first hC hp l
    set F : Site N → ℝ := fun x => latLap p.h w x + p.V x * w x with hF
    obtain ⟨f, hf, hfe⟩ := coercive_exists hh hρ co F
    have sub : ∀ (e : Site N → ℝ), latPair p.h e (fun x => w x - f x) =
        latPair p.h e w - latPair p.h e f := fun e => by
      simp only [latPair, mul_sub, Finset.sum_sub_distrib]
    refine ⟨fun x => w x - f x, fun _ => ⟨fun x hx => ?_, fun m hm' => ?_, fun g hg' => ?_,
      fun s hs0 => ?_⟩⟩
    · have : w x = 0 := hw x fun h => hx ⟨l, hl, h⟩
      simp only [this, hf.1 x hx, sub_zero]
    · rw [sub, hf.2 m hm', sub_zero]
      split_ifs with hml
      · rw [hml, hw1]
      · rw [latPair, Finset.sum_eq_zero, mul_zero]
        intro x _
        by_cases hx : x ∈ p.cell l
        · have : p.e m x = 0 := by
            by_contra h
            exact Finset.disjoint_left.1 (hp.disj m l hml) ((coercive_supp hp m).2 x h) hx
          rw [this, zero_mul]
        · rw [hw x hx, mul_zero]
    · have e : p.formOf g (fun x => w x - f x) = p.formOf g w - p.formOf g f := by
        simp only [Patch.formOf, latPair]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
        simp only [latLap]
        ring
      rw [e, hfe g hg', Patch.formOf, sub_self]
    · -- the forcing is supported within one step of the cell
      set Z : Set (Site N) := {x | ∃ y ∈ p.cell l, sdist p.h x y ≤ p.h} with hZ
      have FZ : SuppIn Z F := by
        intro x hx
        have nb : ∀ y, sdist p.h x y ≤ p.h → w y = 0 := fun y hy =>
          hw y fun h => hx ⟨y, h, hy⟩
        have a0 : w x = 0 := nb x (by rw [coercive_self]; exact hh.le)
        have a1 := coercive_step hh (Or.inl rfl) x
        have a2 := coercive_step hh (Or.inr rfl) x
        simp only [hF, latLap, a0, nb _ a1.1, nb _ a1.2, nb _ a2.1, nb _ a2.2]
        ring
      have away : p.awayFrom (p.cell l) s ⊆ p.awayFrom Z (max 0 (s - p.h)) := by
        rintro x hx z ⟨y, hy, hzy⟩
        have u := hx y hy
        have v := coercive_tri hh x z y
        exact max_le (coercive_dist_nonneg hh _ _) (by linarith)
      have dec := H₃ N κ p m₀ T hp hm hg hs₃ Z F f t FZ t0.le
        (coercive_dual hC hCg hp hm hg hs₄ hl hw hwn) hf hfe (max 0 (s - p.h)) (le_max_left _ _)
      set E := Real.exp (-(c * s / p.ρ)) with hE
      have E0 : 0 < E := Real.exp_pos _
      have ex : Real.exp (-(c * max 0 (s - p.h) / p.ρ)) ≤ Real.exp c * E := by
        rw [hE, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have u : c * (s - p.h) / p.ρ ≤ c * max 0 (s - p.h) / p.ρ := by
          gcongr
          exact le_max_right _ _
        have v : c * p.h / p.ρ ≤ c := by
          rw [div_le_iff₀ hρ]
          exact mul_le_mul_of_nonneg_left hp.mesh_le hc.le
        have e : c * (s - p.h) / p.ρ = c * s / p.ρ - c * p.h / p.ρ := by ring
        linarith
      have nf : p.normOn (p.awayFrom (p.cell l) s) f ≤ K₃ * Real.exp c * t ^ 2 * E := by
        calc _ ≤ _ := (coercive_norm_mono p away f).trans dec
          _ ≤ K₃ * (Real.exp c * E) * t ^ 2 := by gcongr
          _ = _ := by ring
      have nw : p.normOn (p.awayFrom (p.cell l) s) w ≤ 20 * C ^ 4 * E := by
        rcases hs0.eq_or_lt with h0 | h0
        · have : E = 1 := by rw [hE, ← h0, mul_zero, zero_div, neg_zero, Real.exp_zero]
          rw [this, mul_one]
          exact (coercive_norm_mono p (Set.subset_univ _) w).trans hwn
        · rw [coercive_norm_zero p fun x hx => hw x fun h => ?_]
          · positivity
          · have := hx x h
            rw [coercive_self] at this
            exact absurd h0 (not_lt.2 this)
      refine (coercive_norm_sub p _ w f).trans ?_
      calc _ ≤ 2 * (20 * C ^ 4 * E) + 2 * (K₃ * Real.exp c * t ^ 2 * E) := by gcongr
        _ = _ := by ring
  choose W hW using H
  exact ⟨W, fun l hl => hW l hl⟩

end AndersonEdge.Readings
