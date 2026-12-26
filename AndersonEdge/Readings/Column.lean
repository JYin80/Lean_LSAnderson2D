module

public import AndersonEdge.Pins.Response
public import AndersonEdge.Readings.Kernel
public import AndersonEdge.Readings.Patch
public import AndersonEdge.Readings.Substitution

/-!
# The reading columns

The cutoff columns `f_x`, the readings `e_x` and the constants `c_x` with the bounds (49.2)
[eq:P66], and the response in terms of the readings, §49.2 [sub:readings-2].
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge.Readings

open Packet Pins

/-- `h² (L_h + V)` as a complex matrix on the torus: the physical operator `E - H`. -/
def latForm {N : ℕ} [NeZero N] (h : ℝ) (V : Site N → ℝ) : Matrix (Site N) (Site N) ℂ :=
  (4 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) - hopping N + diagonal fun x => ((h ^ 2 * V x : ℝ) : ℂ)

/-! ### Distances on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

private lemma column_cyc (a b : ZMod N) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma column_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, column_cyc, column_cyc]

private lemma column_self (y : Site N) : torusDist y y = 0 := by
  simp [column_dist]

omit [NeZero N] in
private lemma column_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

private lemma column_tri (x y z : Site N) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    rw [← sub_add_sub_cancel a b c]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  simp only [column_dist]
  omega

private lemma column_cast_le (t : ℤ) : (t : ZMod N).valMinAbs.natAbs ≤ t.natAbs :=
  ZMod.natAbs_min_of_le_div_two N _ t (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private lemma column_cast_eq {t : ℤ} (h : 2 * t.natAbs < N) : (t : ZMod N).valMinAbs = t := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by omega, by omega⟩

/-- A step to one of the four neighbours changes the distance by at most one. -/
private lemma column_step (x y : Site N) {v : Site N}
    (hv : v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1)) :
    torusDist (x + v) y ≤ torusDist x y + 1 ∧ torusDist x y ≤ torusDist (x + v) y + 1 := by
  have hp : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by simpa using column_cast_le (N := N) 1
  have hm : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.natAbs_valMinAbs_neg]; exact hp
  have h1 : torusDist (x + v) x ≤ 1 := by
    rw [column_dist]
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hp]
  have a := column_tri (x + v) x y
  have b := column_tri x (x + v) y
  rw [column_comm x (x + v)] at b
  omega

/-- The number of sites within distance `r`. -/
private lemma column_count (y : Site N) (r : ℕ) {c : ℝ} (hc : 0 ≤ c) {F : Site N → ℝ}
    (hF : ∀ x, F x ≤ if torusDist x y ≤ r then c else 0) : ∑ x, F x ≤ c * (2 * r + 1) ^ 2 := by
  have hcard : (Finset.univ.filter fun x : Site N => torusDist x y ≤ r).card ≤
      (2 * r + 1) ^ 2 := by
    have hsub : (Finset.univ.filter fun x : Site N => torusDist x y ≤ r) ⊆
        (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
          fun t => (y.1 + (t.1 : ZMod N), y.2 + (t.2 : ZMod N)) := by
      intro x hx
      rw [Finset.mem_filter, column_dist] at hx
      rw [Finset.mem_image]
      refine ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega
      · simp
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    rw [Finset.card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  refine (Finset.sum_le_sum fun x _ => hF x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hc

/-- Walking from a site of the square in the direction `-e₁` leaves the square. -/
private lemma column_exit {m : ℕ} (hm : 2 * m + 2 < N) (y x : Site N) (hx : torusDist x y ≤ m) :
    ∃ j : ℕ, j ≤ 2 * m + 1 ∧ m < torusDist (x - ((j : ZMod N), 0)) y := by
  set a := (x.1 - y.1).valMinAbs with ha
  rw [column_dist] at hx
  refine ⟨(a + m + 1).toNat, by omega, ?_⟩
  have hj : (((a + m + 1).toNat : ℕ) : ZMod N) = ((a + m + 1 : ℤ) : ZMod N) := by
    rw [← Int.cast_natCast (R := ZMod N) (a + m + 1).toNat, Int.toNat_of_nonneg (by omega)]
  have h1 : (x - (((a + m + 1).toNat : ZMod N), 0)).1 - y.1 = ((-(m + 1 : ℤ)) : ZMod N) := by
    rw [Prod.fst_sub, hj]
    have : x.1 - y.1 = (a : ZMod N) := (ZMod.coe_valMinAbs _).symm
    push_cast
    linear_combination this
  have h2 : ((-(m + 1 : ℤ)) : ZMod N).valMinAbs.natAbs = m + 1 := by
    have h3 : (((m + 1 : ℤ)) : ZMod N).valMinAbs = (m + 1 : ℤ) := column_cast_eq (by omega)
    push_cast at h3 ⊢
    rw [ZMod.natAbs_valMinAbs_neg, h3]
    omega
  rw [column_dist, h1, h2]
  omega

end Torus

/-! ### The lattice Laplacian with unit mesh -/

section Lattice

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma column_lap (f : Site N → ℝ) (x : Site N) :
    latLap 1 f x =
      4 * f x - (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))) := by
  simp [latLap]

omit [NeZero N] in
private lemma column_lap_mesh (h : ℝ) (f : Site N → ℝ) (x : Site N) :
    latLap h f x = (h ^ 2)⁻¹ * latLap 1 f x := by
  rw [column_lap]
  rfl

private lemma column_green (f g : Site N → ℝ) :
    ∑ x, f x * latLap 1 g x = ∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x)) := by
  rw [← latPair_latLap one_ne_zero f g]
  simp [latPair]

private lemma column_grad_eq (f : Site N → ℝ) : latGrad f = ∑ x, f x * latLap 1 f x := by
  rw [column_green, latGrad]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma column_grad_nonneg (f : Site N → ℝ) : 0 ≤ latGrad f :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma column_cs (a b : Site N → ℝ) :
    (∑ x, a x * latLap 1 b x) ^ 2 ≤ latGrad a * latGrad b := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Site N ⊕ Site N))
    (Sum.elim (fun x => a (x + (1, 0)) - a x) fun x => a (x + (0, 1)) - a x)
    (Sum.elim (fun x => b (x + (1, 0)) - b x) fun x => b (x + (0, 1)) - b x)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib] at key
  rw [column_green]
  exact key

private lemma column_sq_add (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

/-- The Cauchy-Schwarz inequality against the constant one. -/
private lemma column_sq_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Poincaré inequality on a square with zero values outside, in lattice units. -/
private lemma column_poincare {m : ℕ} (hm : 2 * m + 2 < N) (y : Site N) (u : Site N → ℝ)
    (hu : SuppIn {x | torusDist x y ≤ m} u) :
    ∑ x, u x ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 * latGrad u := by
  set d : Site N → ℝ := fun z => (u (z + (1, 0)) - u z) ^ 2 with hd
  have hd0 : ∀ z, 0 ≤ d z := fun z => sq_nonneg _
  have pt : ∀ x, u x ^ 2 ≤ (2 * (m : ℝ) + 1) *
      ∑ i ∈ Finset.range (2 * m + 1), d (x - (((i + 1 : ℕ) : ZMod N), 0)) := by
    intro x
    have hR : 0 ≤ ∑ i ∈ Finset.range (2 * m + 1), d (x - (((i + 1 : ℕ) : ZMod N), 0)) :=
      Finset.sum_nonneg fun _ _ => hd0 _
    by_cases hx : torusDist x y ≤ m
    swap
    · rw [hu x hx, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) hR
    obtain ⟨j, hj, hjd⟩ := column_exit hm y x hx
    set s : ℕ → ℝ := fun i => u (x - ((i : ZMod N), 0)) with hs
    have hsj : s j = 0 := hu _ (not_le.2 hjd)
    have hs0 : s 0 = u x := by
      simp only [hs, Nat.cast_zero, Prod.mk_zero_zero, sub_zero]
    have htel : ∑ i ∈ Finset.range j, (s i - s (i + 1)) = u x := by
      rw [Finset.sum_range_sub' s, hsj, hs0, sub_zero]
    have hsq : ∀ i, (s i - s (i + 1)) ^ 2 = d (x - (((i + 1 : ℕ) : ZMod N), 0)) := by
      intro i
      have e : x - (((i + 1 : ℕ) : ZMod N), 0) + (1, 0) = x - ((i : ZMod N), 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.fst_sub, Nat.cast_add, Nat.cast_one]
          ring
        · simp
      simp only [hs, hd, e]
    have cs := column_sq_sum (Finset.range j) fun i => s i - s (i + 1)
    rw [htel, Finset.card_range] at cs
    simp only [hsq] at cs
    refine cs.trans (mul_le_mul (by exact_mod_cast hj)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ => hd0 _)
      (Finset.sum_nonneg fun _ _ => hd0 _) (by positivity))
  have hshift : ∀ v : Site N, ∑ x, d (x - v) = ∑ x, d x := fun v =>
    Equiv.sum_comp (Equiv.subRight v) d
  have hdg : ∑ x, d x ≤ latGrad u :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _)
  refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hshift]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, sq]
  push_cast
  exact mul_le_mul_of_nonneg_left hdg (by positivity)

private lemma column_zero {m : ℕ} (hm : 2 * m + 2 < N) (y : Site N) (u : Site N → ℝ)
    (hu : SuppIn {x | torusDist x y ≤ m} u) (h0 : latGrad u = 0) : u = 0 := by
  have h1 := column_poincare hm y u hu
  rw [h0, mul_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (u x)).1
    (le_antisymm h1 (Finset.sum_nonneg fun x _ => sq_nonneg _))
  funext x
  exact pow_eq_zero_iff two_ne_zero |>.1 (h2 x (Finset.mem_univ x))

/-- The Dirichlet problem is solvable when its form is definite. -/
private lemma column_solve (D : Set (Site N)) (W b : Site N → ℝ)
    (hco : ∀ u, SuppIn D u → latGrad u + ∑ x, W x * u x ^ 2 = 0 → u = 0) :
    ∃ g : Site N → ℝ, SuppIn D g ∧ ∀ x ∈ D, latLap 1 g x + W x * g x = b x := by
  classical
  let T : (Site N → ℝ) →ₗ[ℝ] (Site N → ℝ) :=
    { toFun := fun u x => if x ∈ D then latLap 1 u x + W x * u x else u x
      map_add' := by
        intro u v
        ext x
        simp only [Pi.add_apply]
        split_ifs
        · simp only [column_lap, Pi.add_apply]; ring
        · rfl
      map_smul' := by
        intro c u
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp only [column_lap, Pi.smul_apply, smul_eq_mul]; ring
        · rfl }
  have hT : ∀ u x, T u x = if x ∈ D then latLap 1 u x + W x * u x else u x := fun _ _ => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hs : SuppIn D u := fun x hx => by
      have := congrFun hu x
      rwa [hT, ite_eq_right hx] at this
    refine hco u hs ?_
    rw [column_grad_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ D
    · have := congrFun hu x
      rw [hT, ite_eq_left hx, Pi.zero_apply] at this
      linear_combination u x * this
    · rw [hs x hx]; ring
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun x => if x ∈ D then b x else 0
  refine ⟨g, fun x hx => ?_, fun x hx => ?_⟩
  · have := congrFun hg x
    rwa [hT, ite_eq_right hx, ite_eq_right hx] at this
  · have := congrFun hg x
    rwa [hT, ite_eq_left hx, ite_eq_left hx] at this

/-- The maximum principle on a square. -/
private lemma column_max {m : ℕ} (hm : 2 * m + 2 < N) (y : Site N) (w : Site N → ℝ)
    (hw : ∀ x, torusDist x y ≤ m → latLap 1 w x = 0) {M : ℝ}
    (hb : ∀ z, torusDist z y = m + 1 → w z ≤ M) (x : Site N) (hx : torusDist x y ≤ m) :
    w x ≤ M := by
  set D := Finset.univ.filter fun z : Site N => torusDist z y ≤ m with hD
  have hmem : ∀ z, z ∈ D ↔ torusDist z y ≤ m := fun z => by simp [hD]
  obtain ⟨x₀, hx₀, hmax⟩ := D.exists_max_image w ⟨x, (hmem x).2 hx⟩
  refine (hmax x ((hmem x).2 hx)).trans (le_of_not_gt fun hlt => ?_)
  have key : ∀ z, torusDist z y ≤ m → w z = w x₀ →
      torusDist (z - (1, 0)) y ≤ m ∧ w (z - (1, 0)) = w x₀ := by
    intro z hz hwz
    have nb : ∀ v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) →
        w (z + v) ≤ w x₀ := by
      intro v hv
      have := (column_step z y hv).1
      by_cases h : torusDist (z + v) y ≤ m
      · exact hmax _ ((hmem _).2 h)
      · exact (hb _ (by omega)).trans hlt.le
    have a := nb (1, 0) (Or.inl rfl)
    have b := nb (-(1, 0)) (Or.inr (Or.inl rfl))
    have c := nb (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
    have d := nb (-(0, 1)) (Or.inr (Or.inr (Or.inr rfl)))
    rw [← sub_eq_add_neg] at b d
    have e := hw z hz
    rw [column_lap, hwz] at e
    have f : w (z - (1, 0)) = w x₀ := by linarith
    refine ⟨?_, f⟩
    have := (column_step z y (v := -(1, 0)) (Or.inr (Or.inl rfl))).1
    rw [← sub_eq_add_neg] at this
    by_contra h
    have := hb (z - (1, 0)) (by omega)
    linarith
  have walk : ∀ j : ℕ, torusDist (x₀ - ((j : ZMod N), 0)) y ≤ m ∧
      w (x₀ - ((j : ZMod N), 0)) = w x₀ := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero, Prod.mk_zero_zero, sub_zero]
      exact ⟨(hmem _).1 hx₀, rfl⟩
    | succ j ih =>
      have e : x₀ - (((j + 1 : ℕ) : ZMod N), 0) = x₀ - ((j : ZMod N), 0) - (1, 0) := by
        rw [sub_sub, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_one]
      rw [e]
      exact key _ ih.1 ih.2
  obtain ⟨j, -, hj⟩ := column_exit hm y x₀ ((hmem _).1 hx₀)
  exact absurd (walk j).1 (not_le.2 hj)

/-- The form bound of (49.1) [eq:P65] for two functions. -/
private lemma column_polar {h ρ θ : ℝ} (hθ : 0 ≤ θ) {S : Set (Site N)} {V : Site N → ℝ}
    (hV : ∀ f, SuppIn S f → |latPair h f fun x => V x * f x| ≤
      θ * (latGrad f + latMass h f / ρ ^ 2))
    {a b : Site N → ℝ} (ha : SuppIn S a) (hb : SuppIn S b) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hNa : latGrad a + latMass h a / ρ ^ 2 ≤ A ^ 2)
    (hNb : latGrad b + latMass h b / ρ ^ 2 ≤ B ^ 2) :
    |latPair h a fun x => V x * b x| ≤ θ * A * B := by
  set t := A / B with ht
  have ht0 : 0 < t := div_pos hA hB
  set u : Site N → ℝ := fun x => a x + t * b x with hu
  set v : Site N → ℝ := fun x => a x - t * b x with hv
  have hus : SuppIn S u := fun x hx => by simp [hu, ha x hx, hb x hx]
  have hvs : SuppIn S v := fun x hx => by simp [hv, ha x hx, hb x hx]
  have hQ : (latPair h u fun x => V x * u x) - (latPair h v fun x => V x * v x) =
      4 * t * latPair h a fun x => V x * b x := by
    simp only [latPair]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm (4 * t), Finset.mul_sum _ _ (4 * t)]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    simp only [hu, hv]
    ring
  have hG : latGrad u + latGrad v = 2 * latGrad a + 2 * t ^ 2 * latGrad b := by
    simp only [latGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hu, hv]
    ring
  have hM : latMass h u + latMass h v = 2 * latMass h a + 2 * t ^ 2 * latMass h b := by
    simp only [latMass]
    rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm 2, mul_left_comm (2 * t ^ 2),
      ← mul_add, Finset.mul_sum _ _ 2, Finset.mul_sum _ _ (2 * t ^ 2), ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    simp only [hu, hv]
    ring
  have h1 := abs_sub (latPair h u fun x => V x * u x) (latPair h v fun x => V x * v x)
  rw [hQ] at h1
  have h2 := h1.trans (add_le_add (hV u hus) (hV v hvs))
  have h3 : θ * (latGrad u + latMass h u / ρ ^ 2) + θ * (latGrad v + latMass h v / ρ ^ 2) =
      θ * (2 * (latGrad a + latMass h a / ρ ^ 2) +
        2 * t ^ 2 * (latGrad b + latMass h b / ρ ^ 2)) := by
    linear_combination θ * hG + θ / ρ ^ 2 * hM
  have h4 : t ^ 2 * B ^ 2 = A ^ 2 := by
    rw [ht, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hB.ne')]
  have h5 : θ * (2 * (latGrad a + latMass h a / ρ ^ 2) +
      2 * t ^ 2 * (latGrad b + latMass h b / ρ ^ 2)) ≤ 4 * t * (θ * A * B) := by
    have h6 : 4 * t * (θ * A * B) = θ * (2 * A ^ 2 + 2 * t ^ 2 * B ^ 2) := by
      have : t * B = A := by rw [ht, div_mul_cancel₀ _ hB.ne']
      linear_combination 4 * θ * A * this - 2 * θ * h4
    rw [h6]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hNa (by norm_num))
      (mul_le_mul_of_nonneg_left hNb (by positivity))) hθ
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * t), h3] at h2
  exact le_of_mul_le_mul_left (h2.trans h5) (by positivity)

end Lattice

/-! ### The free Dirichlet column -/

private lemma column_len (u : Plane) :
    ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) ≤ latLen u ∧
      latLen u ≤ 2 * ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ) := by
  have h1 : ∀ t : ℤ, (t : ℝ) ^ 2 = (t.natAbs : ℝ) ^ 2 := fun t => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [latLen, h1, h1]
  have a : (u.1.natAbs : ℝ) ≤ (max u.1.natAbs u.2.natAbs : ℕ) := by
    exact_mod_cast le_max_left _ _
  have b : (u.2.natAbs : ℝ) ≤ (max u.1.natAbs u.2.natAbs : ℕ) := by
    exact_mod_cast le_max_right _ _
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rcases max_choice u.1.natAbs u.2.natAbs with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [Real.sqrt_le_left (by positivity)]
    have c := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
    have d := pow_le_pow_left₀ (Nat.cast_nonneg _) b 2
    rw [mul_pow]
    linarith only [c, d, sq_nonneg ((max u.1.natAbs u.2.natAbs : ℕ) : ℝ)]

/-- The values of the free column of a square, by comparison with the kernel of `latLog`,
§49.2 [sub:readings-2]. -/
private lemma column_free : ∃ C₀ C₂ : ℝ, 1 ≤ C₀ ∧ 0 ≤ C₂ ∧ ∀ (N : ℕ) [NeZero N] (m : ℕ)
    (y : Site N), 8 ≤ m → 4 * m ≤ N → ∀ g : Site N → ℝ, SuppIn {x | torusDist x y ≤ m} g →
    (∀ x, torusDist x y ≤ m → latLap 1 g x = if x = y then 1 else 0) →
    g y ≤ Real.log (m + 1) + C₂ ∧
      ∀ z, m + 1 ≤ 36 * (torusDist z y + 1) → |g z| ≤ C₀ := by
  obtain ⟨c₀, C, hC, Hv⟩ := latLog_value
  have habs := abs_nonneg c₀
  refine ⟨|c₀| + 2 * C + 100, |c₀| + C + 1, by linarith, by linarith, ?_⟩
  intro N _ m y hm hN g hg heq
  have hmN : 2 * m + 2 < N := by omega
  set κ : ℝ := (2 * Real.pi)⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  set z : Site N → Plane := fun x => ((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs) with hz
  have hdz : ∀ x, torusDist x y = max (z x).1.natAbs (z x).2.natAbs := fun x => column_dist x y
  have hz0 : ∀ x, z x = 0 ↔ x = y := fun x => by
    rw [Prod.ext_iff, Prod.ext_iff]
    simp only [hz, Prod.fst_zero, Prod.snd_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero]
  have hzy : z y = 0 := (hz0 y).2 rfl
  have ha0 : latLog 0 = 0 := (latLog_lap 0).1
  have hval : ∀ u : Plane, u ≠ 0 → 1 ≤ latLen u →
      |latLog u - (κ * Real.log (latLen u) + c₀)| ≤ C := fun u hu h1 =>
    (Hv u hu).trans (div_le_self hC.le h1)
  set w : Site N → ℝ := fun x => g x + latLog (z x) with hw
  have hharm : ∀ x, torusDist x y ≤ m → latLap 1 w x = 0 := by
    intro x hx
    have hcoord : ∀ (a : ZMod N) (s : ℤ), a.valMinAbs.natAbs ≤ m → s.natAbs ≤ 1 →
        (a + (s : ZMod N)).valMinAbs = a.valMinAbs + s := by
      intro a s ha hs
      have h1 : a + (s : ZMod N) = ((a.valMinAbs + s : ℤ) : ZMod N) := by
        rw [Int.cast_add, ZMod.coe_valMinAbs]
      rw [h1]
      exact column_cast_eq (by omega)
    have h1 : (x.1 - y.1).valMinAbs.natAbs ≤ m := by rw [column_dist] at hx; omega
    have h2 : (x.2 - y.2).valMinAbs.natAbs ≤ m := by rw [column_dist] at hx; omega
    have e1 : z (x + (1, 0)) = z x + (1, 0) := by
      have := hcoord _ 1 h1 (by decide)
      rw [Int.cast_one] at this
      simp only [hz, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk, add_sub_right_comm,
        this]
    have e2 : z (x - (1, 0)) = z x - (1, 0) := by
      have := hcoord _ (-1) h1 (by decide)
      rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
      simp only [hz, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk,
        sub_right_comm _ _ y.1, this]
    have e3 : z (x + (0, 1)) = z x + (0, 1) := by
      have := hcoord _ 1 h2 (by decide)
      rw [Int.cast_one] at this
      simp only [hz, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk, add_sub_right_comm,
        this]
    have e4 : z (x - (0, 1)) = z x - (0, 1) := by
      have := hcoord _ (-1) h2 (by decide)
      rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
      simp only [hz, Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_sub_mk,
        sub_right_comm _ _ y.2, this]
    have hk := (latLog_lap (z x)).2.2
    have hg' := heq x hx
    rw [column_lap] at hg' ⊢
    simp only [hw, e1, e2, e3, e4]
    have hif : ((if z x = 0 then (-1 : ℝ) else 0)) = -(if x = y then 1 else 0) := by
      by_cases h : x = y
      · rw [ite_eq_left ((hz0 x).2 h), ite_eq_left h]
      · rw [ite_eq_right (mt (hz0 x).1 h), ite_eq_right h, neg_zero]
    rw [hif] at hk
    linear_combination hg' + hk
  set L : ℝ := κ * Real.log (m + 1) + c₀ with hL
  have hbd : ∀ x, torusDist x y = m + 1 → L - C ≤ w x ∧ w x ≤ L + 1 + C := by
    intro x hx
    have hgx : g x = 0 := hg x (show ¬torusDist x y ≤ m by omega)
    have hne : z x ≠ 0 := by
      rw [Ne, hz0]
      rintro rfl
      rw [column_self] at hx
      omega
    have hlen := column_len (z x)
    rw [← hdz, hx] at hlen
    push_cast at hlen
    have hm0 : (0 : ℝ) < m + 1 := by positivity
    have hl1 : 1 ≤ latLen (z x) := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m]) hlen.1
    have v := abs_le.1 (hval _ hne hl1)
    have lo : Real.log (m + 1) ≤ Real.log (latLen (z x)) := Real.log_le_log hm0 hlen.1
    have hi : Real.log (latLen (z x)) ≤ Real.log (m + 1) + 1 := by
      refine (Real.log_le_log (by linarith) hlen.2).trans ?_
      rw [Real.log_mul two_ne_zero hm0.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have lo' := mul_le_mul_of_nonneg_left lo hκ0
    have hi' := mul_le_mul_of_nonneg_left hi hκ0
    rw [mul_add, mul_one] at hi'
    simp only [hw, hgx, zero_add, hL]
    constructor <;> linarith [v.1, v.2]
  have hup : ∀ x, torusDist x y ≤ m → w x ≤ L + 1 + C :=
    column_max hmN y w hharm fun x hx => (hbd x hx).2
  have hlow : ∀ x, torusDist x y ≤ m → L - C ≤ w x := by
    intro x hx
    have h := column_max hmN y (fun x => -w x) (M := -(L - C)) (fun x hx => by
      have := hharm x hx
      rw [column_lap] at this ⊢
      linear_combination -this) (fun x hx => neg_le_neg (hbd x hx).1) x hx
    linarith
  have hgy : w y = g y := by simp only [hw, hzy, ha0, add_zero]
  have hy0 : torusDist y y ≤ m := by rw [column_self]; omega
  have hlog0 : 0 ≤ Real.log (m + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hklog : κ * Real.log (m + 1) ≤ Real.log (m + 1) := mul_le_of_le_one_left hlog0 hκ1
  have hklog0 : 0 ≤ κ * Real.log (m + 1) := mul_nonneg hκ0 hlog0
  refine ⟨?_, fun x hx => ?_⟩
  · have := hup y hy0
    rw [hgy] at this
    linarith [le_abs_self c₀]
  · by_cases hxm : torusDist x y ≤ m
    swap
    · rw [hg x hxm, abs_zero]; linarith
    have u := hup x hxm
    have l := hlow x hxm
    by_cases hxy : x = y
    · subst hxy
      rw [column_self] at hx
      have hm36 : (m : ℝ) + 1 ≤ 36 := by exact_mod_cast (show m + 1 ≤ 36 by omega)
      have h36 : Real.log (m + 1) ≤ 35 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + 1 by positivity)
        linarith
      rw [hgy] at u l
      rw [abs_le]
      constructor <;> linarith [le_abs_self c₀, neg_abs_le c₀]
    · have hne : z x ≠ 0 := mt (hz0 x).1 hxy
      set δ := torusDist x y with hδ
      have hδ1 : 1 ≤ δ := by
        rw [hδ, hdz]
        have : (z x).1 ≠ 0 ∨ (z x).2 ≠ 0 := by
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
        omega
      have hlen := column_len (z x)
      rw [← hdz, ← hδ] at hlen
      have hδR : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
      have hm0 : (0 : ℝ) < m + 1 := by positivity
      have hl1 : 1 ≤ latLen (z x) := hδR.trans hlen.1
      have v := abs_le.1 (hval _ hne hl1)
      have hi : Real.log (m + 1) - Real.log (latLen (z x)) ≤ 71 := by
        have h1 : (m : ℝ) + 1 ≤ 72 * latLen (z x) := by
          have : (m : ℝ) + 1 ≤ 72 * δ := by exact_mod_cast (show m + 1 ≤ 72 * δ by omega)
          linarith [hlen.1]
        have h2 := Real.log_le_log hm0 h1
        rw [Real.log_mul (by norm_num) (by linarith)] at h2
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 72 by norm_num)]
      have lo : -1 ≤ Real.log (m + 1) - Real.log (latLen (z x)) := by
        have h1 : latLen (z x) ≤ 2 * ((m : ℝ) + 1) := by
          have : (δ : ℝ) ≤ m := by exact_mod_cast hxm
          linarith [hlen.2]
        have h2 := Real.log_le_log (by linarith) h1
        rw [Real.log_mul two_ne_zero hm0.ne'] at h2
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hi' := mul_le_mul_of_nonneg_left hi hκ0
      have lo' := mul_le_mul_of_nonneg_left lo hκ0
      rw [mul_sub] at hi' lo'
      have gx : g x = w x - latLog (z x) := by simp only [hw, add_sub_cancel_right]
      rw [gx, abs_le]
      constructor <;> linarith [v.1, v.2]

/-- The gradient of the free column on the annulus, by the cutoff test of §49.2
[sub:readings-2]. -/
private lemma column_annulus {N : ℕ} [NeZero N] {m : ℕ} (y : Site N) (hm : 8 ≤ m)
    (g : Site N → ℝ) (hg : ∀ x, torusDist x y ≤ m → x ≠ y → latLap 1 g x = 0) {C₀ : ℝ}
    (hC₀ : ∀ z, m / 8 / 2 ≤ torusDist z y → |g z| ≤ C₀) :
    ∑ z, (if m / 8 ≤ torusDist z y ∧ torusDist z y ≤ m / 2 + 1 then
      (g (z + (1, 0)) - g z) ^ 2 + (g (z + (0, 1)) - g z) ^ 2 else 0) ≤ 5248 * C₀ ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = m / 8 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = m / 2 := ⟨_, rfl⟩
  rw [← hk, ← hq]
  rw [← hk] at hC₀
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hqR : 2 * (q : ℝ) ≤ m := by exact_mod_cast (show 2 * q ≤ m by omega)
  set a : ℕ := k / 2 with ha
  have haR : 2 * (a : ℝ) ≤ k := by exact_mod_cast (show 2 * a ≤ k by omega)
  set s : ℝ := (k : ℝ) - a with hs
  set t : ℝ := (m : ℝ) - q - 1 with ht
  have hs0 : 0 < s := by linarith
  have hsk : (k : ℝ) ≤ 2 * s := by linarith
  have ht3 : 3 * (m : ℝ) ≤ 8 * t := by linarith
  have ht0 : 0 < t := by linarith
  set cl : ℝ → ℝ := fun u => max 0 (min 1 u) with hcl
  have cl01 : ∀ u, 0 ≤ cl u ∧ cl u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have cl0 : ∀ u, u ≤ 0 → cl u = 0 := fun u hu =>
    max_eq_left ((min_le_right _ _).trans hu)
  have cl1 : ∀ u, 1 ≤ u → cl u = 1 := fun u hu => by
    simp only [hcl, min_eq_left hu, max_eq_right zero_le_one]
  have cllip : ∀ u v, |cl u - cl v| ≤ |u - v| := fun u v => by
    simp only [hcl]
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  set α : ℕ → ℝ := fun n => cl (((n : ℝ) - a) / s) with hα
  set β : ℕ → ℝ := fun n => cl (((m : ℝ) - n) / t) with hβ
  have α0 : ∀ n, n ≤ a → α n = 0 := fun n hn => by
    refine cl0 _ (div_nonpos_of_nonpos_of_nonneg ?_ hs0.le)
    have : (n : ℝ) ≤ a := by exact_mod_cast hn
    linarith
  have α1 : ∀ n, k ≤ n → α n = 1 := fun n hn => by
    refine cl1 _ ?_
    have : (k : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ hs0]
    linarith
  have β0 : ∀ n, m ≤ n → β n = 0 := fun n hn => by
    refine cl0 _ (div_nonpos_of_nonpos_of_nonneg ?_ ht0.le)
    have : (m : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have β1 : ∀ n, n ≤ q + 1 → β n = 1 := fun n hn => by
    refine cl1 _ ?_
    have : (n : ℝ) ≤ q + 1 := by exact_mod_cast hn
    rw [le_div_iff₀ ht0]
    linarith
  set χ : Site N → ℝ := fun x => α (torusDist x y) * β (torusDist x y) with hχ
  have χ1 : ∀ x, k ≤ torusDist x y → torusDist x y ≤ q + 1 → χ x = 1 := fun x h1 h2 => by
    simp only [hχ, α1 _ h1, β1 _ h2, mul_one]
  have hf : ∀ x, χ x ≠ 0 → latLap 1 g x = 0 := by
    intro x hx
    have h1 : a < torusDist x y := by
      by_contra h
      exact hx (by simp only [hχ, α0 _ (not_lt.1 h), zero_mul])
    have h2 : torusDist x y < m := by
      by_contra h
      exact hx (by simp only [hχ, β0 _ (not_lt.1 h), mul_zero])
    refine hg x h2.le ?_
    rintro rfl
    rw [column_self] at h1
    omega
  set A : ℝ := 4 * C₀ ^ 2 / s ^ 2 with hA
  set B : ℝ := 4 * C₀ ^ 2 / t ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set R : Site N → ℝ := fun x => (if torusDist x y ≤ k + 1 then A else 0) +
    if torusDist x y ≤ m + 1 then B else 0 with hR
  have hR0 : ∀ x, 0 ≤ R x := fun x => by
    simp only [hR]
    exact add_nonneg (by split_ifs <;> [exact hA0; exact le_rfl])
      (by split_ifs <;> [exact hB0; exact le_rfl])
  have bond : ∀ x v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) →
      (χ (x + v) - χ x) ^ 2 * (g x ^ 2 + g (x + v) ^ 2) ≤ R x := by
    intro x v hv
    have st := column_step x y hv
    by_cases heq : χ (x + v) = χ x
    · rw [heq, sub_self, zero_pow two_ne_zero, zero_mul]
      exact hR0 x
    set n := torusDist x y with hn
    set n' := torusDist (x + v) y with hn'
    have hχx : χ x = α n * β n := rfl
    have hχv : χ (x + v) = α n' * β n' := rfl
    have far : a ≤ n ∧ a ≤ n' := by
      by_contra h
      have h1 : n ≤ a := by omega
      have h2 : n' ≤ a := by omega
      exact heq (by rw [hχx, hχv, α0 _ h1, α0 _ h2, zero_mul, zero_mul])
    have gsq : ∀ z : Site N, a ≤ torusDist z y → g z ^ 2 ≤ C₀ ^ 2 := fun z hz => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC₀ z hz) 2
    have gx := gsq x far.1
    have gv := gsq (x + v) far.2
    have hdist : |(n' : ℝ) - n| ≤ 1 := by
      have h1 : (n' : ℝ) ≤ n + 1 := by exact_mod_cast st.1
      have h2 : (n : ℝ) ≤ n' + 1 := by exact_mod_cast st.2
      rw [abs_le]
      constructor <;> linarith
    have da : (α n' - α n) ^ 2 ≤ if n ≤ k + 1 then 1 / s ^ 2 else 0 := by
      split_ifs with h
      · have h1 : |α n' - α n| ≤ 1 / s := by
          refine (cllip _ _).trans ?_
          rw [← sub_div, abs_div, abs_of_pos hs0, sub_sub_sub_cancel_right]
          exact div_le_div_of_nonneg_right hdist hs0.le
        rw [← sq_abs, ← one_pow 2, ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · rw [α1 n (by omega), α1 n' (by omega), sub_self, zero_pow two_ne_zero]
    have db : (β n' - β n) ^ 2 ≤ if n ≤ m + 1 then 1 / t ^ 2 else 0 := by
      split_ifs with h
      · have h1 : |β n' - β n| ≤ 1 / t := by
          refine (cllip _ _).trans ?_
          rw [← sub_div, abs_div, abs_of_pos ht0, sub_sub_sub_cancel_left, abs_sub_comm]
          exact div_le_div_of_nonneg_right hdist ht0.le
        rw [← sq_abs, ← one_pow 2, ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      · rw [β0 n (by omega), β0 n' (by omega), sub_self, zero_pow two_ne_zero]
    have dχ : (χ (x + v) - χ x) ^ 2 ≤ 2 * (α n' - α n) ^ 2 + 2 * (β n' - β n) ^ 2 := by
      have e : χ (x + v) - χ x = α n' * (β n' - β n) + β n * (α n' - α n) := by
        rw [hχv, hχx]; ring
      have h1 : α n' ^ 2 ≤ 1 := pow_le_one₀ (cl01 _).1 (cl01 _).2
      have h2 : β n ^ 2 ≤ 1 := pow_le_one₀ (cl01 _).1 (cl01 _).2
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (β n' - β n))
      have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (α n' - α n))
      rw [e]
      refine (column_sq_add _ _).trans ?_
      rw [mul_pow, mul_pow]
      linarith only [h3, h4]
    have dχ' : (χ (x + v) - χ x) ^ 2 ≤ 2 * (if n ≤ k + 1 then 1 / s ^ 2 else 0) +
        2 * (if n ≤ m + 1 then 1 / t ^ 2 else 0) := by
      linarith
    have gg : g x ^ 2 + g (x + v) ^ 2 ≤ 2 * C₀ ^ 2 := by linarith
    refine (mul_le_mul dχ' gg (by positivity) ((sq_nonneg _).trans dχ')).trans (le_of_eq ?_)
    simp only [hR, hA, hB, ← hn]
    split_ifs <;> ring
  have hc := harmonic_cutoff hf
  have h1 : ∑ x, (if k ≤ torusDist x y ∧ torusDist x y ≤ q + 1 then
        (g (x + (1, 0)) - g x) ^ 2 + (g (x + (0, 1)) - g x) ^ 2 else 0) ≤
      ∑ x, ((χ x ^ 2 + χ (x + (1, 0)) ^ 2) * (g (x + (1, 0)) - g x) ^ 2 +
        (χ x ^ 2 + χ (x + (0, 1)) ^ 2) * (g (x + (0, 1)) - g x) ^ 2) := by
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · rw [χ1 x h.1 h.2, one_pow]
      exact add_le_add
        (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
        (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
    · positivity
  have h2 : ∑ x, ((χ (x + (1, 0)) - χ x) ^ 2 * (g x ^ 2 + g (x + (1, 0)) ^ 2) +
        (χ (x + (0, 1)) - χ x) ^ 2 * (g x ^ 2 + g (x + (0, 1)) ^ 2)) ≤
      ∑ x, (R x + R x) :=
    Finset.sum_le_sum fun x _ => add_le_add (bond x _ (Or.inl rfl))
      (bond x _ (Or.inr (Or.inr (Or.inl rfl))))
  have h3 : ∑ x, R x ≤ A * (2 * (k + 1 : ℕ) + 1) ^ 2 + B * (2 * (m + 1 : ℕ) + 1) ^ 2 := by
    simp only [hR, Finset.sum_add_distrib]
    exact add_le_add (column_count y (k + 1) hA0 fun _ => le_rfl)
      (column_count y (m + 1) hB0 fun _ => le_rfl)
  have h4 : A * (2 * (k + 1 : ℕ) + 1) ^ 2 ≤ 400 * C₀ ^ 2 := by
    have e1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 100 * s ^ 2 := by
      have : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 10 * s := by push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left e1 hA0).trans_eq ?_
    rw [hA]; field_simp; ring
  have h5 : B * (2 * (m + 1 : ℕ) + 1) ^ 2 ≤ 256 * C₀ ^ 2 := by
    have e1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 64 * t ^ 2 := by
      have : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ 8 * t := by push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left e1 hB0).trans_eq ?_
    rw [hB]; field_simp; ring
  have h6 : ∑ x, (R x + R x) = (∑ x, R x) + ∑ x, R x := Finset.sum_add_distrib
  rw [h6] at h2
  linarith

/-! ### The cutoff -/

/-- A cutoff on the integers with bounded second differences: an interval averaged twice. -/
private lemma column_prof (k : ℕ) (hk : 1 ≤ k) : ∃ φ : ℤ → ℝ, (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧
    (∀ t : ℤ, t.natAbs ≤ k + 1 → φ t = 1) ∧ (∀ t : ℤ, 3 * k ≤ t.natAbs → φ t = 0) ∧
    (∀ t, |φ (t + 1) - φ t| ≤ 1 / (k : ℝ)) ∧
    ∀ t, |φ (t + 1) - 2 * φ t + φ (t - 1)| ≤ 2 / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set I : ℤ → ℝ := fun s => if s.natAbs ≤ 2 * k then 1 else 0 with hI
  have I01 : ∀ s, 0 ≤ I s ∧ I s ≤ 1 := fun s => by
    simp only [hI]; split_ifs <;> norm_num
  set S : ℤ → ℝ := fun t => ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, I (t + i - j) with hS
  set D : ℤ → ℝ := fun t => ∑ j ∈ Finset.range k, (I (t + k - j) - I (t - j)) with hD
  have hcount : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (1 : ℝ) = (k : ℝ) ^ 2 := by
    simp [sq]
  have h1 : ∀ t, S (t + 1) - S t = D t := by
    intro t
    simp only [hS, hD]
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Finset.sum_range_sub (fun i : ℕ => I (t + i - j)) k
    simp only [Nat.cast_zero, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm (i : ℤ), ← add_assoc]
  have h2 : ∀ t, D t - D (t - 1) = I (t + k) - 2 * I t + I (t - k) := by
    intro t
    have a := Finset.sum_range_sub' (fun j : ℕ => I (t + k - j)) k
    have b := Finset.sum_range_sub' (fun j : ℕ => I (t - j)) k
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at a b
    have e : D t - D (t - 1) =
        (∑ j ∈ Finset.range k, (I (t + k - j) - I (t + k - (j + 1)))) -
          ∑ j ∈ Finset.range k, (I (t - j) - I (t - (j + 1))) := by
      simp only [hD]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : t - 1 + (k : ℤ) - j = t + k - (j + 1) := by ring
      have e2 : t - 1 - (j : ℤ) = t - (j + 1) := by ring
      rw [e1, e2]
      ring
    rw [e, a, b]
    ring
  refine ⟨fun t => S t / (k : ℝ) ^ 2, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t => ?_, fun t => ?_⟩
  all_goals dsimp only
  · have a : 0 ≤ S t := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (I01 _).1
    have b : S t ≤ (k : ℝ) ^ 2 := by
      rw [← hcount]
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (I01 _).2
    exact ⟨div_nonneg a hk2.le, div_le_one_of_le₀ b hk2.le⟩
  · have : S t = (k : ℝ) ^ 2 := by
      rw [← hcount]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      exact ite_eq_left (by omega)
    rw [this, div_self hk2.ne']
  · have : S t = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      exact ite_eq_right (by omega)
    rw [this, zero_div]
  · have a : |D t| ≤ k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ j ∈ Finset.range k, (1 : ℝ) = k := by simp
      refine le_of_le_of_eq (Finset.sum_le_sum fun j _ => ?_) this
      rw [abs_le]
      constructor <;> linarith [(I01 (t + k - j)).1, (I01 (t + k - j)).2, (I01 (t - j)).1,
        (I01 (t - j)).2]
    rw [← sub_div, h1, abs_div, abs_of_pos hk2, div_le_div_iff₀ hk2 hk0, one_mul, sq]
    exact mul_le_mul_of_nonneg_right a hk0.le
  · have e : S (t + 1) / (k : ℝ) ^ 2 - 2 * (S t / (k : ℝ) ^ 2) + S (t - 1) / (k : ℝ) ^ 2 =
        (D t - D (t - 1)) / (k : ℝ) ^ 2 := by
      rw [← h1 t, ← h1 (t - 1), sub_add_cancel]
      ring
    rw [e, h2, abs_div, abs_of_pos hk2]
    refine div_le_div_of_nonneg_right ?_ hk2.le
    rw [abs_le]
    constructor <;> linarith [(I01 (t + k)).1, (I01 (t + k)).2, (I01 t).1, (I01 t).2,
      (I01 (t - k)).1, (I01 (t - k)).2]

/-- The one-variable cutoff on the cycle. -/
private lemma column_bump (N : ℕ) [NeZero N] (k : ℕ) (hk : 1 ≤ k) (hN : 8 * k ≤ N) :
    ∃ ψ : ZMod N → ℝ, (∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1) ∧
      (∀ a : ZMod N, a.valMinAbs.natAbs ≤ k + 1 → ψ a = 1) ∧
      (∀ a : ZMod N, 3 * k ≤ a.valMinAbs.natAbs → ψ a = 0) ∧
      (∀ a, |ψ (a + 1) - ψ a| ≤ 1 / (k : ℝ)) ∧
      ∀ a, |ψ (a + 1) - 2 * ψ a + ψ (a - 1)| ≤ 2 / (k : ℝ) ^ 2 := by
  obtain ⟨φ, h01, h1, h0, hd1, hd2⟩ := column_prof k hk
  have wrap : ∀ (a : ZMod N) (s : ℤ), s.natAbs ≤ 1 →
      φ (a + (s : ZMod N)).valMinAbs = φ (a.valMinAbs + s) := by
    intro a s hs
    by_cases h : (a + (s : ZMod N)).valMinAbs = a.valMinAbs + s
    · rw [h]
    have hdvd : (N : ℤ) ∣ a.valMinAbs + s - (a + (s : ZMod N)).valMinAbs := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp
    have hge : N ≤ (a.valMinAbs + s - (a + (s : ZMod N)).valMinAbs).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 (Ne.symm h))) (Int.natCast_dvd.1 hdvd)
    have b1 := ZMod.natAbs_valMinAbs_le a
    have b2 := ZMod.natAbs_valMinAbs_le (a + (s : ZMod N))
    rw [h0 _ (by omega), h0 _ (by omega)]
  have up : ∀ a : ZMod N, φ (a + 1).valMinAbs = φ (a.valMinAbs + 1) := fun a => by
    simpa using wrap a 1 (by decide)
  have down : ∀ a : ZMod N, φ (a - 1).valMinAbs = φ (a.valMinAbs - 1) := fun a => by
    simpa [← sub_eq_add_neg] using wrap a (-1) (by decide)
  refine ⟨fun a => φ a.valMinAbs, fun a => h01 _, fun a ha => h1 _ ha, fun a ha => h0 _ ha,
    fun a => ?_, fun a => ?_⟩
  · simp only [up]; exact hd1 _
  · simp only [up, down]; exact hd2 _

/-- The square of the commutator at one site. -/
private lemma column_commsq {κ p₁ p₂ p₃ p₄ r₁ r₂ r₃ r₄ u : ℝ}
    (h1 : |p₁| ≤ κ) (h2 : |p₂| ≤ κ) (h3 : |p₃| ≤ κ) (h4 : |p₄| ≤ κ)
    (hs : |p₁ + p₂ + p₃ + p₄| ≤ 4 * κ ^ 2) :
    (p₁ * (u + r₁) + p₂ * (u + r₂) + p₃ * (u + r₃) + p₄ * (u + r₄)) ^ 2 ≤
      8 * κ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2) + 32 * κ ^ 4 * u ^ 2 := by
  have sq : ∀ {p b : ℝ}, |p| ≤ b → p ^ 2 ≤ b ^ 2 := fun {p b} h => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  set X := p₁ * r₁ + p₂ * r₂ + p₃ * r₃ + p₄ * r₄ with hX
  set Y := p₁ + p₂ + p₃ + p₄ with hY
  have e : p₁ * (u + r₁) + p₂ * (u + r₂) + p₃ * (u + r₃) + p₄ * (u + r₄) = X + u * Y := by
    rw [hX, hY]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    ![p₁, p₂, p₃, p₄] ![r₁, r₂, r₃, r₄]
  simp only [Fin.sum_univ_four, Matrix.cons_val] at cs
  have hP : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 ≤ 4 * κ ^ 2 := by
    linarith [sq h1, sq h2, sq h3, sq h4]
  have hXsq : X ^ 2 ≤ 4 * κ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2) :=
    cs.trans (mul_le_mul_of_nonneg_right hP (by positivity))
  have hYsq : (u * Y) ^ 2 ≤ 16 * κ ^ 4 * u ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((sq hs).trans_eq (by ring)) (sq_nonneg _)
  rw [e]
  exact (column_sq_add _ _).trans (by linarith only [hXsq, hYsq])

/-! ### The column of one pin -/

set_option maxHeartbeats 400000 in
-- all the bounds of one column share the free column, the cutoff and the constants
/-- The cutoff column of one pin with all its bounds, (49.2) [eq:P66], and the bound of the
constant `c_x` of §49.2 [sub:readings-2]. -/
private lemma column_core : ∃ c₁ K : ℝ, 0 < c₁ ∧ 2 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (h ρ θ : ℝ)
    (y : Site N) (V : Site N → ℝ), 0 < h → 8 * h ≤ ρ → ρ ≤ 1 → 4 ≤ h * N → 0 ≤ θ →
    θ * Real.sqrt (1 + Real.log (ρ / h)) ≤ c₁ →
    (∀ f, SuppIn {x | sdist h x y ≤ ρ} f → |latPair h f fun x => V x * f x| ≤
      θ * (latGrad f + latMass h f / ρ ^ 2)) →
    ∃ (q : ℕ) (f e : Site N → ℝ), h * q ≤ ρ / 2 ∧ ρ / 2 ≤ h * (2 * q + 1) ∧
      h * (2 * q + 1) ≤ 2 * ρ ∧ 2 * q + 1 ≤ N ∧
      (∀ x, f x ≠ 0 → torusDist x y ≤ q) ∧ (∀ x, e x ≠ 0 → torusDist x y ≤ q) ∧
      (∀ x, latLap h f x + V x * f x = (if x = y then (h ^ 2)⁻¹ else 0) - e x) ∧
      latH1 h f ≤ K * (1 + Real.log (ρ / h)) ∧ latMass h e ≤ (K / ρ) ^ 2 ∧
      h ^ 2 * ∑ x, |e x| ≤ K ∧
      |latPair h e (fun _ => 1) - 1| ≤ K * θ * Real.sqrt (1 + Real.log (ρ / h)) ∧
      |f y| ≤ K * (1 + Real.log (ρ / h)) ∧
      |f y + latPair h e f| ≤ K * (1 + Real.log (ρ / h)) := by
  obtain ⟨C₀, C₂, hC₀, hC₂, Hfree⟩ := column_free
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = C₂ + 1 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = 8 * C₀ ^ 2 + 10 * B := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : ℝ, F = 2 * (5248 * C₀ ^ 2) + 2 * B := ⟨_, rfl⟩
  obtain ⟨C₃, h3d⟩ : ∃ C₃ : ℝ, C₃ = 4096 * F + 2097152 * E := ⟨_, rfl⟩
  obtain ⟨C₄, h4d⟩ : ∃ C₄ : ℝ, C₄ = 28 * B + 1024 * E := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = 9 * C₄ + 2 * C₃ + 4 * B + 4 := ⟨_, rfl⟩
  have hC₀2 : 0 ≤ C₀ ^ 2 := sq_nonneg _
  have hB1 : 1 ≤ B := by linarith
  have hE1 : 0 ≤ E := by linarith
  have hF1 : 0 ≤ F := by linarith
  have h31 : 0 ≤ C₃ := by linarith
  have h41 : 1 ≤ C₄ := by linarith
  have hK4 : 4 ≤ K := by linarith
  refine ⟨1 / 16, K, by norm_num, by linarith, ?_⟩
  intro N _ h ρ θ y V hh h8 hρ1 hN hθ hθc hV
  have hρ : 0 < ρ := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 1 + Real.log (ρ / h) := ⟨_, rfl⟩
  rw [← hℓ] at hθc ⊢
  have hρh : 8 ≤ ρ / h := by rw [le_div_iff₀ hh]; linarith
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_nonneg (show 1 ≤ ρ / h by linarith)
    linarith
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hm8 : 8 ≤ m := by
    rw [hmd]
    exact Nat.le_floor (by exact_mod_cast hρh)
  have hmle : (m : ℝ) ≤ ρ / h := by rw [hmd]; exact Nat.floor_le (by positivity)
  have hmlt : ρ / h < m + 1 := by rw [hmd]; exact Nat.lt_floor_add_one _
  have hhm : h * m ≤ ρ := by rw [le_div_iff₀ hh] at hmle; linarith
  have hhm1 : ρ < h * (m + 1) := by rw [div_lt_iff₀ hh] at hmlt; linarith
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm8
  have hN4 : 4 * m ≤ N := by
    have : h * (4 * m) ≤ h * N := by linarith
    have := le_of_mul_le_mul_left this hh
    exact_mod_cast this
  have hmN : 2 * m + 2 < N := by omega
  have hlogm : Real.log (m + 1) ≤ ℓ := by
    have h1 : (m : ℝ) + 1 ≤ 9 / 8 * (ρ / h) := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  have hsℓ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.2 hℓ1
  have hθ16 : θ ≤ 1 / 16 := (le_mul_of_one_le_right hθ hsℓ).trans hθc
  set D : Set (Site N) := {x | torusDist x y ≤ m} with hD
  have hhm2 : (h * (2 * m + 1)) ^ 2 ≤ 5 * ρ ^ 2 := by
    have : h * (2 * m + 1) ≤ 17 / 8 * ρ := by linarith
    refine (pow_le_pow_left₀ (by positivity) this 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hmass : ∀ u, SuppIn D u → latMass h u ≤ 5 * ρ ^ 2 * latGrad u := by
    intro u hu
    refine (mul_le_mul_of_nonneg_left (column_poincare hmN y u hu) (sq_nonneg h)).trans ?_
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right hhm2 (column_grad_nonneg u)
  have hmassρ : ∀ u, SuppIn D u → latMass h u / ρ ^ 2 ≤ 5 * latGrad u := fun u hu => by
    rw [div_le_iff₀ (by positivity)]
    linarith [hmass u hu]
  have hsupp : ∀ u, SuppIn D u → SuppIn {x | sdist h x y ≤ ρ} u := by
    intro u hu x hx
    refine hu x fun h' => hx ?_
    have : (torusDist x y : ℝ) ≤ m := by exact_mod_cast h'
    exact (mul_le_mul_of_nonneg_left this hh.le).trans hhm
  have hQ : ∀ u : Site N → ℝ, (latPair h u fun x => V x * u x) =
      ∑ x, h ^ 2 * V x * u x ^ 2 := fun u => by
    rw [latPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hform : ∀ u, SuppIn D u → |latPair h u fun x => V x * u x| ≤ 6 * θ * latGrad u := by
    intro u hu
    refine (hV u (hsupp u hu)).trans ?_
    have := mul_le_mul_of_nonneg_left
      (show latGrad u + latMass h u / ρ ^ 2 ≤ 6 * latGrad u by linarith [hmassρ u hu]) hθ
    linarith
  have hco : ∀ u, SuppIn D u → latGrad u + ∑ x, h ^ 2 * V x * u x ^ 2 = 0 → u = 0 := by
    intro u hu h0
    refine column_zero hmN y u hu (le_antisymm ?_ (column_grad_nonneg u))
    have h1 := hform u hu
    rw [hQ] at h1
    have h2 := mul_le_mul_of_nonneg_right hθ16 (column_grad_nonneg u)
    have h3 := (abs_le.1 h1).1
    linarith [column_grad_nonneg u]
  obtain ⟨g₀, hg₀s, hg₀e⟩ := column_solve D (fun _ => 0) (fun x => if x = y then 1 else 0)
    fun u hu h0 => column_zero hmN y u hu (by simpa using h0)
  obtain ⟨g, hgs, hge⟩ := column_solve D (fun x => h ^ 2 * V x)
    (fun x => if x = y then 1 else 0) hco
  have hg₀e' : ∀ x, torusDist x y ≤ m → latLap 1 g₀ x = if x = y then 1 else 0 :=
    fun x hx => by simpa using hg₀e x hx
  obtain ⟨hg₀y, hg₀b⟩ := Hfree N m y hm8 hN4 g₀ hg₀s hg₀e'
  -- the free column and its pairings
  have hpair : ∀ u, SuppIn D u → ∑ x, u x * latLap 1 g₀ x = u y := by
    intro u hu
    have : ∀ x, u x * latLap 1 g₀ x = if x = y then u x else 0 := by
      intro x
      by_cases hx : torusDist x y ≤ m
      · rw [hg₀e' x hx, mul_ite, mul_one, mul_zero]
      · have h0 : u x = 0 := hu x hx
        simp [h0]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hG : latGrad g₀ = g₀ y := by rw [column_grad_eq, hpair g₀ hg₀s]
  have hG0 : 0 < latGrad g₀ := by
    refine lt_of_le_of_ne (column_grad_nonneg _) fun h0 => ?_
    have h1 := column_zero hmN y g₀ hg₀s h0.symm
    have h2 := hg₀e' y (by rw [column_self]; omega)
    rw [h1, column_lap] at h2
    simp at h2
  have hGB : latGrad g₀ ≤ B * ℓ := by
    rw [hG]
    have := le_mul_of_one_le_right hC₂ hℓ1
    rw [hBd, add_mul, one_mul]
    linarith
  -- the difference from the free column
  obtain ⟨w, hw⟩ : ∃ w : Site N → ℝ, w = fun x => g x - g₀ x := ⟨_, rfl⟩
  have hws : SuppIn D w := fun x hx => by simp [hw, hgs x hx, hg₀s x hx]
  have hgw : ∀ x, g x = g₀ x + w x := fun x => by simp [hw]
  have hP : latGrad w =
      -(latPair h g₀ fun x => V x * w x) - latPair h w fun x => V x * w x := by
    rw [column_grad_eq]
    simp only [latPair, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : torusDist x y ≤ m
    · have h1 := hge x hx
      have h2 := hg₀e x hx
      have e : latLap 1 w x = latLap 1 g x - latLap 1 g₀ x := by
        simp only [column_lap, hw]; ring
      have h3 : latLap 1 w x = -(h ^ 2 * V x * g x) := by
        rw [e]; linear_combination h1 - h2
      rw [h3, hgw x]; ring
    · have h0 : w x = 0 := hws x hx
      simp [h0]
  have hPG : latGrad w ≤ 100 * θ ^ 2 * latGrad g₀ := by
    rcases (column_grad_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    set P := latGrad w with hPd
    set G := latGrad g₀ with hGd
    have hNa : latGrad g₀ + latMass h g₀ / ρ ^ 2 ≤ Real.sqrt (6 * G) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [hmassρ g₀ hg₀s]
    have hNb : latGrad w + latMass h w / ρ ^ 2 ≤ Real.sqrt (6 * P) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [hmassρ w hws]
    have h1 := column_polar hθ hV (hsupp _ hg₀s) (hsupp _ hws)
      (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)) hNa hNb
    have h2 := hform w hws
    rw [← hPd] at h2
    have e : θ * Real.sqrt (6 * G) * Real.sqrt (6 * P) =
        6 * θ * (Real.sqrt G * Real.sqrt P) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
      have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      linear_combination θ * Real.sqrt G * Real.sqrt P * h6
    rw [e] at h1
    have h3 : P ≤ 6 * θ * (Real.sqrt G * Real.sqrt P) + 6 * θ * P := by
      have a := (abs_le.1 h1).1
      have b := (abs_le.1 h2).1
      linarith [hP]
    have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 h0
    have eP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt h0.le
    have eG : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0.le
    have h4 : Real.sqrt P ≤ 10 * θ * Real.sqrt G := by
      have h5 : 6 * θ * P ≤ 3 / 8 * P :=
        mul_le_mul_of_nonneg_right (by linarith) h0.le
      have h6 : 5 / 8 * Real.sqrt P ≤ 6 * θ * Real.sqrt G := by
        refine le_of_mul_le_mul_right ?_ hsP
        rw [mul_assoc, eP, mul_assoc]
        linarith
      have := mul_nonneg hθ (Real.sqrt_nonneg G)
      linarith
    have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    rw [Real.sq_sqrt h0.le, mul_pow, mul_pow, eG] at h7
    linarith
  have hPB : latGrad w ≤ B := by
    have h1 : (θ * Real.sqrt ℓ) ^ 2 ≤ (1 / 16) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hθ (Real.sqrt_nonneg _)) hθc 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left hGB (show 0 ≤ 100 * θ ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 100 * B by linarith)
    linarith [hPG]
  have hwy : |w y| ≤ B * ℓ := by
    have h1 := column_cs w g₀
    rw [hpair w hws] at h1
    have h2 : latGrad w * latGrad g₀ ≤ B * (B * ℓ) :=
      mul_le_mul hPB hGB hG0.le (by linarith)
    have h3 : B * (B * ℓ) ≤ (B * ℓ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ B ^ 2 * ℓ by positivity)
      linarith
    have h4 := sq_le_sq.1 ((h1.trans h2).trans h3)
    rwa [abs_of_nonneg (show 0 ≤ B * ℓ by positivity)] at h4
  have hgrad : latGrad g ≤ 4 * (B * ℓ) := by
    have h1 : latGrad g ≤ 2 * latGrad g₀ + 2 * latGrad w := by
      simp only [latGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have e : ∀ v : Site N, g (x + v) - g x = (g₀ (x + v) - g₀ x) + (w (x + v) - w x) :=
        fun v => by rw [hgw, hgw]; ring
      rw [e, e]
      refine (add_le_add (column_sq_add _ _) (column_sq_add _ _)).trans (le_of_eq ?_)
      ring
    have h2 := le_mul_of_one_le_right (show 0 ≤ B by linarith) hℓ1
    linarith
  -- the cutoff
  obtain ⟨k, hk⟩ : ∃ k, k = m / 8 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = m / 2 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have h3k : 3 * k ≤ q := by omega
  have hqm : q ≤ m := by omega
  obtain ⟨ψ, ψ01, ψ1, ψ0, ψd, ψdd⟩ := column_bump N k hk1 (by omega)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκm : κ ≤ 16 / m := by
    have : (m : ℝ) ≤ 16 * k := by exact_mod_cast (show m ≤ 16 * k by omega)
    rw [hκ, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [← hκ] at ψd
  have hκ2 : 2 / (k : ℝ) ^ 2 = 2 * κ ^ 2 := by rw [hκ]; ring
  rw [hκ2] at ψdd
  obtain ⟨χ, hχ⟩ : ∃ χ : Site N → ℝ, χ = fun x => ψ (x.1 - y.1) * ψ (x.2 - y.2) := ⟨_, rfl⟩
  have χ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    simp only [hχ]
    exact ⟨mul_nonneg (ψ01 _).1 (ψ01 _).1,
      (mul_le_of_le_one_left (ψ01 _).1 (ψ01 _).2).trans (ψ01 _).2⟩
  have χ1 : ∀ x, torusDist x y ≤ k + 1 → χ x = 1 := by
    intro x hx
    rw [column_dist] at hx
    simp only [hχ]
    rw [ψ1 _ (by omega), ψ1 _ (by omega), mul_one]
  have χ0 : ∀ x, 3 * k ≤ torusDist x y → χ x = 0 := by
    intro x hx
    rw [column_dist] at hx
    simp only [hχ]
    rcases le_max_iff.1 hx with h | h
    · rw [ψ0 _ h, zero_mul]
    · rw [ψ0 _ h, mul_zero]
  have χy : χ y = 1 := χ1 y (by rw [column_self]; omega)
  have c1 : ∀ (x : Site N), (x + (1, 0)).1 - y.1 = x.1 - y.1 + 1 ∧
      (x + (1, 0)).2 - y.2 = x.2 - y.2 := fun x => by
    constructor <;> simp [add_sub_right_comm]
  have c2 : ∀ (x : Site N), (x + (0, 1)).1 - y.1 = x.1 - y.1 ∧
      (x + (0, 1)).2 - y.2 = x.2 - y.2 + 1 := fun x => by
    constructor <;> simp [add_sub_right_comm]
  have c3 : ∀ (x : Site N), (x - (1, 0)).1 - y.1 = x.1 - y.1 - 1 ∧
      (x - (1, 0)).2 - y.2 = x.2 - y.2 := fun x => by
    constructor <;> simp [sub_right_comm _ _ y.1]
  have c4 : ∀ (x : Site N), (x - (0, 1)).1 - y.1 = x.1 - y.1 ∧
      (x - (0, 1)).2 - y.2 = x.2 - y.2 - 1 := fun x => by
    constructor <;> simp [sub_right_comm _ _ y.2]
  have χd1 : ∀ x, |χ (x + (1, 0)) - χ x| ≤ κ := by
    intro x
    simp only [hχ, (c1 x).1, (c1 x).2]
    rw [← sub_mul, abs_mul, abs_of_nonneg (ψ01 (x.2 - y.2)).1]
    exact (mul_le_mul (ψd _) (ψ01 _).2 (ψ01 _).1 hκ0).trans_eq (mul_one _)
  have χd2 : ∀ x, |χ (x + (0, 1)) - χ x| ≤ κ := by
    intro x
    simp only [hχ, (c2 x).1, (c2 x).2]
    rw [← mul_sub, abs_mul, abs_of_nonneg (ψ01 (x.1 - y.1)).1]
    exact (mul_le_mul (ψ01 _).2 (ψd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have χd3 : ∀ x, |χ (x - (1, 0)) - χ x| ≤ κ := fun x => by
    have := χd1 (x - (1, 0))
    rwa [sub_add_cancel, abs_sub_comm] at this
  have χd4 : ∀ x, |χ (x - (0, 1)) - χ x| ≤ κ := fun x => by
    have := χd2 (x - (0, 1))
    rwa [sub_add_cancel, abs_sub_comm] at this
  have χlap : ∀ x, |(χ (x + (1, 0)) - χ x) + (χ (x - (1, 0)) - χ x) +
      (χ (x + (0, 1)) - χ x) + (χ (x - (0, 1)) - χ x)| ≤ 4 * κ ^ 2 := by
    intro x
    have e : (χ (x + (1, 0)) - χ x) + (χ (x - (1, 0)) - χ x) + (χ (x + (0, 1)) - χ x) +
        (χ (x - (0, 1)) - χ x) =
        (ψ (x.1 - y.1 + 1) - 2 * ψ (x.1 - y.1) + ψ (x.1 - y.1 - 1)) * ψ (x.2 - y.2) +
          ψ (x.1 - y.1) *
            (ψ (x.2 - y.2 + 1) - 2 * ψ (x.2 - y.2) + ψ (x.2 - y.2 - 1)) := by
      simp only [hχ, (c1 x).1, (c1 x).2, (c2 x).1, (c2 x).2, (c3 x).1, (c3 x).2, (c4 x).1,
        (c4 x).2]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ψ01 (x.2 - y.2)).1,
      abs_of_nonneg (ψ01 (x.1 - y.1)).1]
    have a := (mul_le_mul (ψdd (x.1 - y.1)) (ψ01 (x.2 - y.2)).2 (ψ01 _).1
      (by positivity)).trans_eq (mul_one _)
    have b := (mul_le_mul (ψ01 (x.1 - y.1)).2 (ψdd (x.2 - y.2)) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
    linarith
  -- the column, the reading and the commutator
  obtain ⟨f, hfd⟩ : ∃ f : Site N → ℝ, f = fun x => χ x * g x := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e : Site N → ℝ, e = fun x =>
    (if x = y then (h ^ 2)⁻¹ else 0) - (latLap h f x + V x * f x) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : Site N → ℝ, T = fun x =>
    (χ (x + (1, 0)) - χ x) * g (x + (1, 0)) + (χ (x - (1, 0)) - χ x) * g (x - (1, 0)) +
      (χ (x + (0, 1)) - χ x) * g (x + (0, 1)) + (χ (x - (0, 1)) - χ x) * g (x - (0, 1)) :=
    ⟨_, rfl⟩
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have heq : ∀ x, latLap h f x + V x * f x = (if x = y then (h ^ 2)⁻¹ else 0) - e x := by
    intro x
    simp only [hed]
    ring
  have he1 : ∀ x, h ^ 2 * e x =
      (if x = y then 1 else 0) - latLap 1 f x - h ^ 2 * V x * f x := by
    intro x
    simp only [hed, column_lap_mesh h]
    split_ifs
    · field_simp
      ring
    · field_simp
      ring
  have hlapf : ∀ x, latLap 1 f x = χ x * latLap 1 g x - T x := by
    intro x
    simp only [column_lap, hfd, hTd]
    ring
  have heT : ∀ x, h ^ 2 * e x = T x := by
    intro x
    rw [he1, hlapf]
    have hfx : f x = χ x * g x := by rw [hfd]
    rw [hfx]
    by_cases hx : torusDist x y ≤ m
    · have h1 := hge x hx
      have h2 : χ x * (if x = y then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
        split_ifs with hxy
        · rw [hxy, χy, one_mul]
        · rw [mul_zero]
      linear_combination (-(χ x)) * h1 - h2
    · have h1 : χ x = 0 := χ0 x (by omega)
      have h2 : x ≠ y := by
        rintro rfl
        rw [column_self] at hx
        omega
      simp [h1, h2]
  have hTsupp : ∀ x, T x ≠ 0 → k + 1 ≤ torusDist x y ∧ torusDist x y ≤ 3 * k := by
    intro x hx
    have st : ∀ v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) →
        torusDist (x + v) y ≤ torusDist x y + 1 ∧ torusDist x y ≤ torusDist (x + v) y + 1 :=
      fun v hv => column_step x y hv
    have s1 := st (1, 0) (Or.inl rfl)
    have s2 := st (-(1, 0)) (Or.inr (Or.inl rfl))
    have s3 := st (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
    have s4 := st (-(0, 1)) (Or.inr (Or.inr (Or.inr rfl)))
    rw [← sub_eq_add_neg] at s2 s4
    constructor
    · by_contra hc
      refine hx ?_
      simp only [hTd]
      rw [χ1 x (by omega), χ1 (x + (1, 0)) (by omega), χ1 (x - (1, 0)) (by omega),
        χ1 (x + (0, 1)) (by omega), χ1 (x - (0, 1)) (by omega)]
      ring
    · by_contra hc
      refine hx ?_
      simp only [hTd]
      rw [χ0 x (by omega), χ0 (x + (1, 0)) (by omega), χ0 (x - (1, 0)) (by omega),
        χ0 (x + (0, 1)) (by omega), χ0 (x - (0, 1)) (by omega)]
      ring
  have hfsupp : ∀ x, f x ≠ 0 → torusDist x y ≤ q := by
    intro x hx
    by_contra hc
    exact hx (by simp only [hfd]; rw [χ0 x (by omega), zero_mul])
  have hesupp : ∀ x, e x ≠ 0 → torusDist x y ≤ q := by
    intro x hx
    have : T x ≠ 0 := by rw [← heT]; exact mul_ne_zero hh2 hx
    have := (hTsupp x this).2
    omega
  -- the annulus
  have hann : ∀ z : Site N, k ≤ torusDist z y → |g₀ z| ≤ C₀ := fun z hz =>
    hg₀b z (by omega)
  obtain ⟨d1, hd1⟩ : ∃ d1 : (Site N → ℝ) → Site N → ℝ,
      d1 = fun u z => (u (z + (1, 0)) - u z) ^ 2 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2 : (Site N → ℝ) → Site N → ℝ,
      d2 = fun u z => (u (z + (0, 1)) - u z) ^ 2 := ⟨_, rfl⟩
  have d10 : ∀ u z, 0 ≤ d1 u z := fun u z => by rw [hd1]; exact sq_nonneg _
  have d20 : ∀ u z, 0 ≤ d2 u z := fun u z => by rw [hd2]; exact sq_nonneg _
  have hGA0 : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
      d1 g₀ z + d2 g₀ z else 0) ≤ 5248 * C₀ ^ 2 := by
    have h1 := column_annulus y hm8 g₀ (fun x hx hxy => by rw [hg₀e' x hx, ite_eq_right hxy])
      (C₀ := C₀) (fun z hz => by
        by_cases h : torusDist z y ≤ m
        · exact hg₀b z (by omega)
        · rw [hg₀s z h, abs_zero]; linarith)
    rw [← hk, ← hq] at h1
    simp only [hd1, hd2]
    exact h1
  have hGA : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
      d1 g z + d2 g z else 0) ≤ F := by
    have h1 : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
          d1 g z + d2 g z else 0) ≤
        2 * (∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
          d1 g₀ z + d2 g₀ z else 0)) + 2 * latGrad w := by
      rw [latGrad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · have e : ∀ v : Site N, g (x + v) - g x = (g₀ (x + v) - g₀ x) + (w (x + v) - w x) :=
          fun v => by rw [hgw, hgw]; ring
        simp only [hd1, hd2]
        rw [e, e]
        refine (add_le_add (column_sq_add _ _) (column_sq_add _ _)).trans (le_of_eq ?_)
        ring
      · rw [mul_zero, zero_add]; exact mul_nonneg zero_le_two (add_nonneg (sq_nonneg _)
          (sq_nonneg _))
    rw [hFd]
    linarith
  have hSA : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then g z ^ 2 else 0) ≤
      E * (m : ℝ) ^ 2 := by
    have h1 : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then g z ^ 2 else 0) ≤
        2 * (∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then g₀ z ^ 2 else 0)) +
          2 * ∑ z, w z ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · rw [hgw]
        exact column_sq_add _ _
      · rw [mul_zero, zero_add]; exact mul_nonneg zero_le_two (sq_nonneg _)
    have h2 : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then g₀ z ^ 2 else 0) ≤
        C₀ ^ 2 * (2 * (q + 1 : ℕ) + 1) ^ 2 := by
      refine column_count y (q + 1) hC₀2 fun x => ?_
      by_cases hx : torusDist x y ≤ q + 1
      · rw [ite_eq_left hx]
        split_ifs with h'
        · rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hann x h'.1) 2
        · exact hC₀2
      · rw [ite_eq_right hx, ite_eq_right fun h' => hx h'.2]
    have h3 : (2 * ((q + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have : 2 * ((q + 1 : ℕ) : ℝ) + 1 ≤ 2 * m := by
        exact_mod_cast (show 2 * (q + 1) + 1 ≤ 2 * m by omega)
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    have h4 : ∑ z, w z ^ 2 ≤ 5 * (m : ℝ) ^ 2 * B := by
      refine (column_poincare hmN y w hws).trans ?_
      refine mul_le_mul ?_ hPB (column_grad_nonneg w) (by positivity)
      have : 2 * (m : ℝ) + 1 ≤ 17 / 8 * m := by linarith
      refine (pow_le_pow_left₀ (by positivity) this 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 hC₀2)
    rw [hEd]
    linarith
  -- the commutator
  have hTsq : ∑ x, T x ^ 2 ≤ C₃ / (m : ℝ) ^ 2 := by
    have pt : ∀ x, T x ^ 2 ≤
        8 * κ ^ 2 * ((if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d1 g x else 0) +
          (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d1 g (x - (1, 0)) else 0) +
          (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d2 g x else 0) +
          (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d2 g (x - (0, 1)) else 0)) +
        32 * κ ^ 4 *
          (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then g x ^ 2 else 0) := by
      intro x
      by_cases hx : k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q
      swap
      · have h0 : T x = 0 := by
          by_contra h0
          have := hTsupp x h0
          omega
        simp only [ite_eq_right hx, h0]
        linarith
      simp only [ite_eq_left hx]
      have h1 := column_commsq (κ := κ) (u := g x)
        (r₁ := g (x + (1, 0)) - g x) (r₂ := g (x - (1, 0)) - g x)
        (r₃ := g (x + (0, 1)) - g x) (r₄ := g (x - (0, 1)) - g x)
        (χd1 x) (χd3 x) (χd2 x) (χd4 x)
        (by
          have := χlap x
          convert this using 2)
      simp only [add_sub_cancel] at h1
      have e2 : d1 g (x - (1, 0)) = (g (x - (1, 0)) - g x) ^ 2 := by
        simp only [hd1, sub_add_cancel]; ring
      have e4 : d2 g (x - (0, 1)) = (g (x - (0, 1)) - g x) ^ 2 := by
        simp only [hd2, sub_add_cancel]; ring
      rw [e2, e4]
      simp only [hd1, hd2, hTd]
      exact h1
    have shift : ∀ (d : Site N → ℝ) (v : Site N), (∀ z, 0 ≤ d z) →
        (∀ x, k + 1 ≤ torusDist x y → torusDist x y ≤ q →
          k ≤ torusDist (x - v) y ∧ torusDist (x - v) y ≤ q + 1) →
        ∑ x, (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d (x - v) else 0) ≤
          ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d z else 0) := by
      intro d v hd0 hv
      rw [← Equiv.sum_comp (Equiv.subRight v)
        (fun z => if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d z else 0)]
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [Equiv.subRight_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hv x h1.1 h1.2) h2
      · exact hd0 _
      · exact le_rfl
    have mono : ∀ d : Site N → ℝ, (∀ z, 0 ≤ d z) →
        ∑ x, (if k + 1 ≤ torusDist x y ∧ torusDist x y ≤ q then d x else 0) ≤
          ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d z else 0) := by
      intro d hd0
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (show k ≤ torusDist x y ∧ torusDist x y ≤ q + 1 by omega) h2
      · exact hd0 _
      · exact le_rfl
    have near : ∀ v : Site N, v = (1, 0) ∨ v = (0, 1) → ∀ x : Site N,
        k + 1 ≤ torusDist x y → torusDist x y ≤ q →
        k ≤ torusDist (x - v) y ∧ torusDist (x - v) y ≤ q + 1 := by
      intro v hv x h1 h2
      have st := column_step x y (v := -v) (by
        rcases hv with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))])
      rw [← sub_eq_add_neg] at st
      omega
    have m1 := mono (d1 g) (d10 g)
    have m3 := mono (d2 g) (d20 g)
    have m2 := shift (d1 g) (1, 0) (d10 g) (near _ (Or.inl rfl))
    have m4 := shift (d2 g) (0, 1) (d20 g) (near _ (Or.inr rfl))
    have m5 := mono (fun z => g z ^ 2) (fun z => sq_nonneg _)
    have split : ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then
          d1 g z + d2 g z else 0) =
        (∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d1 g z else 0)) +
          ∑ z, (if k ≤ torusDist z y ∧ torusDist z y ≤ q + 1 then d2 g z else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    have total := Finset.sum_le_sum (s := Finset.univ) fun x _ => pt x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
    have hκ2m : κ ^ 2 ≤ 256 / (m : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ hκ0 hκm 2).trans_eq ?_
      rw [div_pow]; norm_num
    have hκ4m : κ ^ 4 ≤ 65536 / (m : ℝ) ^ 4 := by
      refine (pow_le_pow_left₀ hκ0 hκm 4).trans_eq ?_
      rw [div_pow]; norm_num
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have A1 : 8 * κ ^ 2 * (2 * F) ≤ 4096 * F / (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hκ2m (show 0 ≤ 16 * F by linarith)
      refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
    have A2 : 32 * κ ^ 4 * (E * (m : ℝ) ^ 2) ≤ 2097152 * E / (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hκ4m
        (show 0 ≤ 32 * (E * (m : ℝ) ^ 2) by positivity)
      refine le_of_eq_of_le (by ring) (this.trans_eq ?_)
      field_simp
      ring
    refine total.trans ?_
    rw [h3d, add_div]
    refine add_le_add (le_trans ?_ A1) (le_trans ?_ A2)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    · exact mul_le_mul_of_nonneg_left (m5.trans hSA) (by positivity)
  -- the bounds of the column
  have hfg : ∀ x, f x ^ 2 ≤ g x ^ 2 := fun x => by
    rw [hfd, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ01 x).1 (χ01 x).2)
  have hfmass : latMass h f ≤ latMass h g :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hfg x) (sq_nonneg h)
  have hfgrad : latGrad f ≤ 2 * latGrad g + 1024 * E := by
    have pt : ∀ x, (f (x + (1, 0)) - f x) ^ 2 + (f (x + (0, 1)) - f x) ^ 2 ≤
        2 * ((g (x + (1, 0)) - g x) ^ 2 + (g (x + (0, 1)) - g x) ^ 2) +
          4 * κ ^ 2 * (if k ≤ torusDist x y ∧ torusDist x y ≤ q + 1 then g x ^ 2 else 0) := by
      intro x
      have one : ∀ v : Site N, |χ (x + v) - χ x| ≤ κ →
          (f (x + v) - f x) ^ 2 ≤
            2 * (g (x + v) - g x) ^ 2 + 2 * ((χ (x + v) - χ x) ^ 2 * g x ^ 2) := by
        intro v _
        have e : f (x + v) - f x =
            χ (x + v) * (g (x + v) - g x) + (χ (x + v) - χ x) * g x := by
          simp only [hfd]; ring
        have h1 : (χ (x + v) * (g (x + v) - g x)) ^ 2 ≤ (g (x + v) - g x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ01 _).1 (χ01 _).2)
        rw [e, ← mul_pow (χ (x + v) - χ x)]
        refine (column_sq_add _ _).trans (add_le_add ?_ le_rfl)
        exact mul_le_mul_of_nonneg_left h1 zero_le_two
      have far : ∀ v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) →
          |χ (x + v) - χ x| ≤ κ → (χ (x + v) - χ x) ^ 2 * g x ^ 2 ≤
            κ ^ 2 * (if k ≤ torusDist x y ∧ torusDist x y ≤ q + 1 then g x ^ 2 else 0) := by
        intro v hv hκv
        have st := column_step x y hv
        split_ifs with hx
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hκv 2
        · have : χ (x + v) = χ x := by
            rcases Nat.lt_or_ge (torusDist x y) k with h | h
            · rw [χ1 x (by omega), χ1 (x + v) (by omega)]
            · rw [χ0 x (by omega), χ0 (x + v) (by omega)]
          rw [this, sub_self, zero_pow two_ne_zero, zero_mul, mul_zero]
      have a := one (1, 0) (χd1 x)
      have b := one (0, 1) (χd2 x)
      have c := far (1, 0) (Or.inl rfl) (χd1 x)
      have d := far (0, 1) (Or.inr (Or.inr (Or.inl rfl))) (χd2 x)
      linarith
    have total := Finset.sum_le_sum (s := Finset.univ) fun x _ => pt x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
    have hκ2m : κ ^ 2 ≤ 256 / (m : ℝ) ^ 2 := by
      refine (pow_le_pow_left₀ hκ0 hκm 2).trans_eq ?_
      rw [div_pow]; norm_num
    have A1 : 4 * κ ^ 2 * (E * (m : ℝ) ^ 2) ≤ 1024 * E := by
      have := mul_le_mul_of_nonneg_right hκ2m
        (show 0 ≤ 4 * (E * (m : ℝ) ^ 2) by positivity)
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      refine le_of_eq_of_le (by ring) (this.trans_eq ?_)
      field_simp
      ring
    simp only [latGrad, Finset.sum_add_distrib]
    refine total.trans (add_le_add le_rfl (le_trans ?_ A1))
    exact mul_le_mul_of_nonneg_left hSA (by positivity)
  have hBℓ : 1 ≤ B * ℓ := one_le_mul_of_one_le_of_one_le hB1 hℓ1
  have hEℓ : E ≤ E * ℓ := le_mul_of_one_le_right hE1 hℓ1
  have h7 : 7 * latGrad g + 1024 * E ≤ C₄ * ℓ := by
    have e : C₄ * ℓ = 28 * (B * ℓ) + 1024 * (E * ℓ) := by rw [h4d]; ring
    linarith
  have hH1 : latH1 h f ≤ C₄ * ℓ := by
    have h1 := hmass g hgs
    have h2 : 5 * ρ ^ 2 * latGrad g ≤ 5 * latGrad g := by
      have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
      exact mul_le_mul_of_nonneg_right (by linarith) (column_grad_nonneg g)
    rw [latH1]
    linarith
  have hfS : SuppIn {x | sdist h x y ≤ ρ} f := hsupp f fun x hx => by
    by_contra h0
    exact hx (show torusDist x y ≤ m by have := hfsupp x h0; omega)
  have hNf : latGrad f + latMass h f / ρ ^ 2 ≤ C₄ * ℓ := by
    have h1 : latMass h f / ρ ^ 2 ≤ 5 * latGrad g :=
      (div_le_div_of_nonneg_right hfmass (sq_nonneg _)).trans (hmassρ g hgs)
    linarith
  have hC4K : C₄ * ℓ ≤ K * ℓ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hfy : |f y| ≤ 2 * (B * ℓ) := by
    have e : f y = g₀ y + w y := by
      simp only [hfd, χy, one_mul]
      exact hgw y
    rw [e]
    have h1 : |g₀ y| ≤ B * ℓ := by
      rw [← hG, abs_of_pos hG0]; exact hGB
    exact (abs_add_le _ _).trans (by linarith)
  have hfζ : ∀ ζ : Site N → ℝ, (∀ x, torusDist x y ≤ q → ζ x = 1) → ∀ x, f x * ζ x = f x := by
    intro ζ hζ x
    by_cases hx : f x = 0
    · rw [hx, zero_mul]
    · rw [hζ x (hfsupp x hx), mul_one]
  have hsum1 : ∑ x, latLap 1 f x = 0 := by
    have h1 := column_green (fun _ => (1 : ℝ)) f
    simpa using h1
  -- the integral of the reading
  have htotal : |latPair h e (fun _ => 1) - 1| ≤ K * θ * Real.sqrt ℓ := by
    have hmq : (0 : ℝ) < (m : ℝ) - q := by
      have : (q : ℝ) + 1 ≤ m := by exact_mod_cast (show q + 1 ≤ m by omega)
      linarith
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Site N → ℝ, ζ = fun x =>
      max 0 (min 1 (((m : ℝ) - torusDist x y) / ((m : ℝ) - q))) := ⟨_, rfl⟩
    have ζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x => by
      rw [hζ]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have ζ1 : ∀ x, torusDist x y ≤ q → ζ x = 1 := fun x hx => by
      have h1 : (torusDist x y : ℝ) ≤ q := by exact_mod_cast hx
      have h2 : 1 ≤ ((m : ℝ) - torusDist x y) / ((m : ℝ) - q) := by
        rw [le_div_iff₀ hmq]; linarith
      simp only [hζ, min_eq_left h2, max_eq_right zero_le_one]
    have ζ0 : ∀ x, m ≤ torusDist x y → ζ x = 0 := fun x hx => by
      have h1 : (m : ℝ) ≤ torusDist x y := by exact_mod_cast hx
      have h2 : ((m : ℝ) - torusDist x y) / ((m : ℝ) - q) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hmq.le
      simp only [hζ]
      exact max_eq_left ((min_le_right _ _).trans h2)
    have ζD : SuppIn D ζ := fun x hx => by
      have : ¬torusDist x y ≤ m := hx
      exact ζ0 x (by omega)
    have ζR : ∀ x, ζ x ^ 2 ≤ if torusDist x y ≤ m then (1 : ℝ) else 0 := fun x => by
      split_ifs with hx
      · exact pow_le_one₀ (ζ01 x).1 (ζ01 x).2
      · rw [ζD x hx, zero_pow two_ne_zero]
    have ζmass : latMass h ζ ≤ 5 * ρ ^ 2 := by
      have h1 := column_count y m zero_le_one ζR
      rw [one_mul] at h1
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans ?_
      rw [← mul_pow]
      exact hhm2
    have ζgrad : latGrad ζ ≤ 72 := by
      have dz : ∀ x v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) →
          (ζ (x + v) - ζ x) ^ 2 ≤
            if torusDist x y ≤ m + 1 then 4 / (m : ℝ) ^ 2 else 0 := by
        intro x v hv
        have st := column_step x y hv
        split_ifs with hx
        · have h1 : |ζ (x + v) - ζ x| ≤ 2 / m := by
            simp only [hζ]
            rw [max_comm 0, max_comm 0]
            refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
            refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
            rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div,
              abs_of_pos hmq, sub_sub_sub_cancel_left]
            have h2 : |(torusDist x y : ℝ) - torusDist (x + v) y| ≤ 1 := by
              have a : (torusDist (x + v) y : ℝ) ≤ torusDist x y + 1 := by exact_mod_cast st.1
              have b : (torusDist x y : ℝ) ≤ torusDist (x + v) y + 1 := by exact_mod_cast st.2
              rw [abs_le]; constructor <;> linarith
            have h3 : (m : ℝ) ≤ 2 * ((m : ℝ) - q) := by
              have : (2 : ℝ) * q ≤ m := by exact_mod_cast (show 2 * q ≤ m by omega)
              linarith
            rw [div_le_div_iff₀ hmq (by linarith)]
            have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) m)
            linarith
          rw [← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq ?_
          rw [div_pow]; norm_num
        · rw [ζ0 x (by omega), ζ0 (x + v) (by omega), sub_self, zero_pow two_ne_zero]
      have h1 : latGrad ζ ≤ 8 / (m : ℝ) ^ 2 * (2 * (m + 1 : ℕ) + 1) ^ 2 := by
        refine column_count y (m + 1) (by positivity) fun x => ?_
        have a := dz x (1, 0) (Or.inl rfl)
        have b := dz x (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
        refine (add_le_add a b).trans_eq ?_
        split_ifs <;> ring
      refine h1.trans ?_
      have h2 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ 3 * m := by push_cast; linarith
        exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hNζ : latGrad ζ + latMass h ζ / ρ ^ 2 ≤ 9 ^ 2 := by
      have h1 : latMass h ζ / ρ ^ 2 ≤ 5 := by
        rw [div_le_iff₀ (by positivity)]; exact ζmass
      linarith
    have hNf' : latGrad f + latMass h f / ρ ^ 2 ≤ Real.sqrt (C₄ * ℓ) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
      exact hNf
    have h1 := column_polar hθ hV hfS (hsupp ζ ζD)
      (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))) (by norm_num : (0 : ℝ) < 9)
      hNf' hNζ
    have h2 : latPair h e (fun _ => 1) - 1 = -latPair h f fun x => V x * ζ x := by
      have a : latPair h e (fun _ => 1) = ∑ x, h ^ 2 * e x := by
        simp only [latPair, mul_one, Finset.mul_sum]
      have b : (latPair h f fun x => V x * ζ x) = ∑ x, h ^ 2 * V x * f x := by
        rw [latPair, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        linear_combination h ^ 2 * V x * hfζ ζ ζ1 x
      rw [a, b]
      simp only [he1, Finset.sum_sub_distrib, hsum1, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      ring
    rw [h2, abs_neg]
    refine h1.trans ?_
    have h3 : Real.sqrt (C₄ * ℓ) ≤ C₄ * Real.sqrt ℓ := by
      rw [Real.sqrt_mul (by linarith)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.2 ⟨by linarith, le_self_pow₀ h41 two_ne_zero⟩) (Real.sqrt_nonneg _)
    have h4 : 9 * C₄ * (θ * Real.sqrt ℓ) ≤ K * (θ * Real.sqrt ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hθ (Real.sqrt_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ θ * 9 by linarith)
    linarith
  -- the norms of the reading
  have hmh : ρ ^ 2 ≤ 2 * ((m : ℝ) * h) ^ 2 := by
    have : 7 / 8 * ρ ≤ (m : ℝ) * h := by linarith
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [mul_pow] at this
    linarith only [this, sq_nonneg ((m : ℝ) * h)]
  have hemass : latMass h e ≤ (K / ρ) ^ 2 := by
    have h1 : latMass h e = (∑ x, T x ^ 2) / h ^ 2 := by
      rw [latMass, eq_div_iff hh2, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← heT]; ring
    have hmh0 : (0 : ℝ) < (m : ℝ) * h := mul_pos (by linarith) hh
    have h2 : latMass h e ≤ C₃ / ((m : ℝ) * h) ^ 2 := by
      rw [h1, mul_pow, ← div_div]
      exact div_le_div_of_nonneg_right hTsq (sq_nonneg _)
    have h3 : C₃ / ((m : ℝ) * h) ^ 2 ≤ 2 * C₃ / ρ ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hmh0 2) (by positivity)]
      have := mul_le_mul_of_nonneg_left hmh h31
      linarith
    have h4 : 2 * C₃ ≤ K ^ 2 := by
      have : K ≤ K ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      linarith
    rw [div_pow]
    exact (h2.trans h3).trans (div_le_div_of_nonneg_right h4 (sq_nonneg _))
  have heone : h ^ 2 * ∑ x, |e x| ≤ K := by
    have h1 : h ^ 2 * ∑ x, |e x| = ∑ x, |T x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← heT, abs_mul, abs_of_nonneg (sq_nonneg h)]
    set S := Finset.univ.filter fun x : Site N => torusDist x y ≤ q with hS
    have h2 : ∑ x, |T x| = ∑ x ∈ S, |T x| := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_).symm
      rw [abs_eq_zero]
      by_contra h0
      have := (hTsupp x h0).2
      exact hx (by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩)
    have h3 : (S.card : ℝ) ≤ (2 * (q : ℝ) + 1) ^ 2 := by
      have := column_count y q zero_le_one (F := fun x => if torusDist x y ≤ q then 1 else 0)
        fun _ => le_rfl
      rwa [one_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    have h4 : (∑ x ∈ S, |T x|) ^ 2 ≤ (S.card : ℝ) * ∑ x, T x ^ 2 := by
      have := column_sq_sum S fun x => |T x|
      simp only [sq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _)
        (Nat.cast_nonneg _))
    have h5 : (2 * (q : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have : 2 * (q : ℝ) + 1 ≤ 2 * m := by
        exact_mod_cast (show 2 * q + 1 ≤ 2 * m by omega)
      exact (pow_le_pow_left₀ (by positivity) this 2).trans_eq (by ring)
    have h6 : (∑ x ∈ S, |T x|) ^ 2 ≤ 4 * C₃ := by
      refine h4.trans ((mul_le_mul (h3.trans h5) hTsq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
    have h7 : 4 * C₃ ≤ K ^ 2 := by
      have h8 : 2 * C₃ + 4 ≤ K := by linarith
      have h9 := pow_le_pow_left₀ (by linarith) h8 2
      nlinarith only [h9, h31, sq_nonneg (C₃ - 2)]
    rw [h1, h2]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)).1 (h6.trans h7)
  have hc : |f y + latPair h e f| ≤ K * ℓ := by
    have h1 : latPair h e f = f y - latGrad f - latPair h f fun x => V x * f x := by
      have a : latPair h e f = ∑ x, (h ^ 2 * e x) * f x := by
        rw [latPair, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have b : ∀ x, (h ^ 2 * e x) * f x =
          (if x = y then f x else 0) - f x * latLap 1 f x - h ^ 2 * V x * f x ^ 2 := by
        intro x
        rw [he1]
        split_ifs <;> ring
      rw [a, hQ, column_grad_eq]
      simp only [b, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : |latPair h f fun x => V x * f x| ≤ C₄ * ℓ := by
      refine (hV f hfS).trans ?_
      have h3 := mul_le_mul (show θ ≤ 1 by linarith) hNf
        (add_nonneg (column_grad_nonneg f) (div_nonneg
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)))
        zero_le_one
      rwa [one_mul] at h3
    have h3 : latGrad f ≤ C₄ * ℓ := by
      have : 0 ≤ latMass h f / ρ ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (sq_nonneg _)
      linarith
    have h4 : 4 * (B * ℓ) + 2 * (C₄ * ℓ) ≤ K * ℓ := by
      have := mul_le_mul_of_nonneg_right (show 4 * B + 2 * C₄ ≤ K by linarith)
        (show 0 ≤ ℓ by linarith)
      linarith
    have a := abs_le.1 hfy
    have b := abs_le.1 h2
    have c := column_grad_nonneg f
    rw [h1, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨q, f, e, ?_, ?_, ?_, ?_, hfsupp, hesupp, heq, hH1.trans hC4K, hemass, heone, htotal,
    ?_, hc⟩
  · have : 2 * (q : ℝ) ≤ m := by exact_mod_cast (show 2 * q ≤ m by omega)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  · have : (m : ℝ) ≤ 2 * q + 1 := by exact_mod_cast (show m ≤ 2 * q + 1 by omega)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  · have : 2 * (q : ℝ) + 1 ≤ m + 1 := by
      exact_mod_cast (show 2 * q + 1 ≤ m + 1 by omega)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  · omega
  · have h1 : 2 * (B * ℓ) ≤ K * ℓ := by
      have := mul_le_mul_of_nonneg_right (show 2 * B ≤ K by linarith) (show 0 ≤ ℓ by linarith)
      linarith
    exact hfy.trans h1

/-! ### The family of columns -/

private lemma column_entry {N : ℕ} [NeZero N] (h : ℝ) (V u : Site N → ℝ) (x : Site N) :
    (latForm h V *ᵥ fun z => (u z : ℂ)) x =
      ((latLap 1 u x + h ^ 2 * V x * u x : ℝ) : ℂ) := by
  have hhop : (hopping N *ᵥ fun z => (u z : ℂ)) x =
      (u (x + (1, 0)) : ℂ) + u (x - (1, 0)) + u (x + (0, 1)) + u (x - (0, 1)) := by
    simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [latForm, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply, hhop, Matrix.mulVec_diagonal]
  simp only [column_lap, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma column_far {N : ℕ} [NeZero N] (h : ℝ) (V : Site N → ℝ) {x z : Site N}
    (hd : 1 < torusDist z x) : latForm h V x z = 0 := by
  have h1 : x ≠ z := by
    rintro rfl
    rw [column_self] at hd
    omega
  have h2 : ∀ v : Site N, v = (1, 0) ∨ v = -(1, 0) ∨ v = (0, 1) ∨ v = -(0, 1) → z ≠ x + v := by
    intro v hv e
    have := (column_step x x hv).1
    rw [column_self, ← e] at this
    omega
  have a := h2 (1, 0) (Or.inl rfl)
  have b := h2 (-(1, 0)) (Or.inr (Or.inl rfl))
  have c := h2 (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
  have d := h2 (-(0, 1)) (Or.inr (Or.inr (Or.inr rfl)))
  rw [← sub_eq_add_neg] at b d
  simp [latForm, hopping, h1, a, b, c, d]

/-- The columns of a family of pins with disjoint squares satisfy the algebraic relations of
(49.3) [eq:P67] for every symmetric matrix which is local on the squares. -/
theorem columns_family : ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧ ∀ (N : ℕ) [NeZero N] (ι : Type) [Fintype ι]
    [DecidableEq ι] (h ρ θ : ℝ) (y : ι → Site N) (V : Site N → ℝ), 0 < h → 8 * h ≤ ρ → ρ ≤ 1 →
    4 ≤ h * N → 0 ≤ θ → θ * Real.sqrt (1 + Real.log (ρ / h)) ≤ c₁ →
    (∀ i j, i ≠ j → 2 * ρ < sdist h (y i) (y j)) →
    (∀ i f, SuppIn {x | sdist h x (y i) ≤ ρ} f → |latPair h f fun x => V x * f x| ≤
      θ * (latGrad f + latMass h f / ρ ^ 2)) →
    let ℓ := 1 + Real.log (ρ / h)
    ∃ (f e : ι → Site N → ℝ) (c : ι → ℝ),
      (∀ i, |c i| ≤ K * ℓ ∧ SuppIn {x | sdist h x (y i) ≤ ρ / 2} (f i) ∧
        ∀ Q : Finset (Site N), (∀ x, sdist h x (y i) ≤ ρ → x ∈ Q) →
          IsReading h ρ K (K * θ * Real.sqrt ℓ) Q (e i)) ∧
      ∀ A : Matrix (Site N) (Site N) ℂ, Aᵀ = A →
        (∀ i x x', sdist h x (y i) ≤ ρ → A x x' = latForm h V x x') →
        IsSubst A (Matrix.of fun x i => if x = y i then 1 else 0)
          (Matrix.of fun x i => ((h ^ 2 * e i x : ℝ) : ℂ)) (Matrix.of fun x i => (f i x : ℂ))
          (fun i => (f i (y i) : ℂ)) fun i => (c i : ℂ) := by
  obtain ⟨c₁, K, hc, hK, H⟩ := column_core
  refine ⟨c₁, K, hc, by linarith,
    fun N _ ι _ _ h ρ θ y V hh h8 hρ1 hN hθ hθc hsep hV => ?_⟩
  intro ℓ
  choose q f e hq hq2 hq3 hqN hf he heq h1 h2 h3 h4 h5 h6 using
    fun i => H N h ρ θ (y i) V hh h8 hρ1 hN hθ hθc (hV i)
  have hρ : 0 < ρ := by linarith
  have hnear : ∀ (i : ι) (x : Site N), torusDist x (y i) ≤ q i → sdist h x (y i) ≤ ρ / 2 := by
    intro i x hx
    have : (torusDist x (y i) : ℝ) ≤ q i := by exact_mod_cast hx
    exact (mul_le_mul_of_nonneg_left this hh.le).trans (hq i)
  have htri : ∀ x z w : Site N, sdist h x w ≤ sdist h x z + sdist h z w := by
    intro x z w
    have : (torusDist x w : ℝ) ≤ torusDist x z + torusDist z w := by
      exact_mod_cast column_tri x z w
    simp only [sdist]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left this hh.le
  have hsymm : ∀ x z : Site N, sdist h x z = sdist h z x := fun x z => by
    rw [sdist, sdist, column_comm]
  have hzero : ∀ x : Site N, sdist h x x = 0 := fun x => by
    rw [sdist, column_self, Nat.cast_zero, mul_zero]
  have hfz : ∀ i x, ρ / 2 < sdist h x (y i) → f i x = 0 := by
    intro i x hx
    by_contra h0
    exact absurd (hnear i x (hf i x h0)) (not_le.2 hx)
  have hez : ∀ i x, ρ / 2 < sdist h x (y i) → e i x = 0 := by
    intro i x hx
    by_contra h0
    exact absurd (hnear i x (he i x h0)) (not_le.2 hx)
  have hother : ∀ i j : ι, i ≠ j → f i (y j) = 0 := by
    intro i j hij
    refine hfz i _ ?_
    have := hsep j i (Ne.symm hij)
    linarith
  obtain ⟨c, hcd⟩ : ∃ c : ι → ℝ, c = fun i => f i (y i) + latPair h (e i) (f i) := ⟨_, rfl⟩
  refine ⟨f, e, c, fun i => ⟨?_, ?_, fun Q hQ => ?_⟩, fun A hA hloc => ?_⟩
  · rw [hcd]; exact h6 i
  · exact fun x hx => hfz i x (not_le.1 hx)
  · have hbox : ∀ x : Site N,
        x ∈ latBox (y i - (((q i : ℕ) : ZMod N), ((q i : ℕ) : ZMod N))) (2 * q i + 1)
          (2 * q i + 1) ↔ torusDist x (y i) ≤ q i := by
      intro x
      have hqN' := hqN i
      have one : ∀ a b : ZMod N, (∃ n < 2 * q i + 1, b - (q i : ZMod N) + (n : ZMod N) = a) ↔
          (a - b).valMinAbs.natAbs ≤ q i := by
        intro a b
        constructor
        · rintro ⟨n, hn, rfl⟩
          have e1 : b - (q i : ZMod N) + (n : ZMod N) - b = (((n : ℤ) - q i : ℤ) : ZMod N) := by
            push_cast; ring
          rw [e1]
          exact (column_cast_le _).trans (by omega)
        · intro hab
          refine ⟨((a - b).valMinAbs + q i).toNat, by omega, ?_⟩
          have e1 : ((((a - b).valMinAbs + q i).toNat : ℕ) : ZMod N) =
              (((a - b).valMinAbs + q i : ℤ) : ZMod N) := by
            rw [← Int.cast_natCast (R := ZMod N) ((a - b).valMinAbs + q i).toNat,
              Int.toNat_of_nonneg (by omega)]
          rw [e1, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
          ring
      rw [column_dist, max_le_iff, ← one, ← one, latBox, Finset.mem_image]
      constructor
      · rintro ⟨⟨n, k⟩, hnk, rfl⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnk
        exact ⟨⟨n, hnk.1, rfl⟩, ⟨k, hnk.2, rfl⟩⟩
      · rintro ⟨⟨n, hn, e1⟩, ⟨k, hk, e2⟩⟩
        refine ⟨(n, k), ?_, Prod.ext e1 e2⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨hn, hk⟩
    have hsub : ρ / K ≤ ρ / 2 := div_le_div_of_nonneg_left hρ.le two_pos hK
    have hK1 : 2 * ρ ≤ K * ρ := mul_le_mul_of_nonneg_right hK hρ.le
    obtain ⟨Q', hQ'⟩ : ∃ Q' : Finset (Site N), Q' = latBox
        (y i - (((q i : ℕ) : ZMod N), ((q i : ℕ) : ZMod N))) (2 * q i + 1) (2 * q i + 1) :=
      ⟨_, rfl⟩
    rw [← hQ'] at hbox
    refine
      { supp := ⟨Q', fun x hx => hQ x ?_, ⟨_, _, _, hQ', by omega, by omega, hqN i, hqN i,
          ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
        mass := h2 i
        total := h4 i
        margin := fun x hx z hz => ?_ }
    · have := hnear i x ((hbox x).1 hx)
      linarith
    · push_cast; linarith [hq2 i]
    · push_cast; linarith [hq3 i]
    · push_cast; linarith [hq2 i]
    · push_cast; linarith [hq3 i]
    · by_contra h0
      exact hx ((hbox x).2 (he i x h0))
    · have a : ρ < sdist h z (y i) := not_le.1 fun h' => hz (hQ z h')
      have b := htri z x (y i)
      have c' := hnear i x (he i x hx)
      rw [hsymm z x] at b
      linarith
  · refine ⟨hA, ?_, ?_, ?_⟩
    · ext x i
      rw [Matrix.mul_apply, Matrix.sub_apply]
      simp only [Matrix.of_apply]
      by_cases hx : sdist h x (y i) ≤ ρ
      · have a : ∑ z, A x z * (f i z : ℂ) = (latForm h V *ᵥ fun z => (f i z : ℂ)) x :=
          Finset.sum_congr rfl fun z _ => by rw [hloc i x z hx]
        have b : latLap 1 (f i) x + h ^ 2 * V x * f i x =
            (if x = y i then 1 else 0) - h ^ 2 * e i x := by
          have h7 := heq i x
          rw [column_lap_mesh h] at h7
          have h8 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
          split_ifs at h7 ⊢
          · field_simp at h7
            linear_combination h7
          · field_simp at h7
            linear_combination h7
        rw [a, column_entry, b]
        split_ifs <;> push_cast <;> ring
      · have hxy : x ≠ y i := by
          rintro rfl
          exact hx (by rw [hzero]; exact hρ.le)
        have he0 : e i x = 0 := hez i x (by linarith)
        rw [ite_eq_right hxy, he0, mul_zero, Complex.ofReal_zero, sub_zero]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : f i z = 0
        · rw [hz, Complex.ofReal_zero, mul_zero]
        have hzn := hnear i z (hf i z hz)
        have hAz : A x z = 0 := by
          have e1 : A x z = A z x := by
            conv_lhs => rw [← hA]
            rw [Matrix.transpose_apply]
          rw [e1, hloc i z x (by linarith)]
          refine column_far h V ?_
          have a := htri x z (y i)
          have b : 4 * h < sdist h x z := by
            have := not_le.1 hx
            linarith
          rw [sdist] at b
          have c' : (4 : ℝ) < torusDist x z := by
            have : h * 4 < h * torusDist x z := by linarith
            exact lt_of_mul_lt_mul_left this hh.le
          have d' : 4 < torusDist x z := by exact_mod_cast c'
          omega
        rw [hAz, zero_mul]
    · ext i j
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs with hij
      · rw [hij]
      · rw [hother i j hij, Complex.ofReal_zero]
    · ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs with hij
      · subst hij
        rw [hcd]
        simp only [latPair]
        push_cast
        rw [Finset.mul_sum, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
      · rw [hother i j hij, Complex.ofReal_zero, add_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hfx : f j x = 0
        · rw [hfx, Complex.ofReal_zero, mul_zero]
        by_cases hex : e i x = 0
        · rw [hex, mul_zero, Complex.ofReal_zero, zero_mul]
        have a := hnear j x (hf j x hfx)
        have b := hnear i x (he i x hex)
        have c' := htri (y i) x (y j)
        rw [hsymm (y i) x] at c'
        have := hsep i j hij
        linarith

/-! ### The response -/

/-- The response with point columns in terms of the reading columns: equal for functionals off the
supports, and at the pins equal up to the factor `1 + c z`. The columns are real, so the height is
added after this step. -/
theorem site_response {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {A : Matrix V V ℂ} {B J F : Matrix V ι ℝ} {f c : ι → ℝ}
    (hS : IsSubst A (colC B) (colC J) (colC F) (fun j => f j) fun j => c j) {z : ι → ℂ}
    (hA : (arrA A B z).det ≠ 0) (hc : ∀ j, |c j| * ‖z j‖ ≤ 1 / 2 ∧ |f j| * ‖z j‖ ≤ 1 / 2)
    {q : V → ℂ} (hq : (colC F)ᵀ *ᵥ q = 0) :
    (arrA A J (hatZ (fun j => c j) z)).det ≠ 0 ∧
      (∀ g : V → ℝ, Fᵀ *ᵥ g = 0 →
        arrV A J (hatZ (fun j => c j) z) q g = arrV A B z q g) ∧
      ∀ j, arrR A J (hatZ (fun j => c j) z) q j = (1 + c j * z j) * arrR A B z q j := by
  have small : ∀ (a : ℝ) (w : ℂ), |a| * ‖w‖ ≤ 1 / 2 → 1 + (a : ℂ) * w ≠ 0 := by
    intro a w haw h0
    have h1 : ‖(a : ℂ) * w‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hz : ∀ j, 1 + (c j : ℂ) * z j ≠ 0 := fun j => small _ _ (hc j).1
  have hzf : ∀ j, 1 + z j * (f j : ℂ) ≠ 0 := fun j => by
    rw [mul_comm]; exact small _ _ (hc j).2
  have hdet := substitution_det hS hz
  have hid := congrArg Matrix.det (substitution_identity hS hz)
  rw [Matrix.det_mul, Matrix.det_mul, hdet.1, hdet.2] at hid
  have hR : (∏ j, (1 + z j * (f j : ℂ)) / (1 + (c j : ℂ) * z j)) * (arrA A B z).det ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => div_ne_zero (hzf j) (hz j)) hA
  have hdJ : (arrA A J (hatZ (fun j => c j) z)).det ≠ 0 := by
    refine left_ne_zero_of_mul (b := ∏ j, (1 + z j * (f j : ℂ))) ?_
    intro h0
    exact hR (hid.symm.trans h0)
  obtain ⟨v, hvd⟩ : ∃ v : V → ℂ, v = arrG A B z *ᵥ q := ⟨_, rfl⟩
  have hv : (A + colC B * diagonal z * (colC B)ᵀ) *ᵥ v = q := by
    have h1 : arrA A B z *ᵥ v = q := by
      rw [hvd, arrG, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA),
        Matrix.one_mulVec]
    exact h1
  obtain ⟨s1, s2, -⟩ := substitution_solution hS hz hv hq
  obtain ⟨v', hv'd⟩ : ∃ v' : V → ℂ, v' = v + colC F *ᵥ (diagonal z *ᵥ ((colC B)ᵀ *ᵥ v)) :=
    ⟨_, rfl⟩
  rw [← hv'd] at s1 s2
  have hG : arrG A J (hatZ (fun j => c j) z) *ᵥ q = v' := by
    have h1 : arrA A J (hatZ (fun j => c j) z) *ᵥ v' = q := s1
    rw [arrG, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdJ),
      Matrix.one_mulVec]
  refine ⟨hdJ, fun g hg => ?_, fun j => ?_⟩
  · have h0 : (colC F)ᵀ *ᵥ (fun x => (g x : ℂ)) = 0 := by
      funext j
      have h1 := congrFun hg j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h1 ⊢
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
      simpa [colC] using h2
    have h2 : (fun x => (g x : ℂ)) ⬝ᵥ (colC F *ᵥ (diagonal z *ᵥ ((colC B)ᵀ *ᵥ v))) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]
    rw [arrV, arrV, hG, hv'd, dotProduct_add, h2, add_zero, hvd]
  · have e1 : arrR A J (hatZ (fun j => c j) z) q j = ((colC J)ᵀ *ᵥ v') j := by
      rw [arrR, arrV, hG]
      simp [Matrix.mulVec, dotProduct, colC]
    have e2 : arrR A B z q j = ((colC B)ᵀ *ᵥ v) j := by
      rw [arrR, arrV, ← hvd]
      simp [Matrix.mulVec, dotProduct, colC]
    rw [e1, e2]
    exact s2 j

end AndersonEdge.Readings
