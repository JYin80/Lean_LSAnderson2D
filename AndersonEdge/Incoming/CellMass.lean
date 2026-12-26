module

public import AndersonEdge.Incoming.Compress
public import AndersonEdge.Incoming.TileGuard
public import Anderson2D.SiteTest.Weights

/-!
# The mass at zero height on small squares

§53.3, the two steps before (53.4) [eq:G109]: on the guard the trace `X` is
bounded by its projection on the constants of small squares, and each projected term has a bounded
mean over the Gaussian shift of the whole square.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open Anderson2D Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Spatial Anderson2D.Probe
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge.Incoming

/-- `Im ⟨φ_I, F φ_I⟩` for the normalized constant `φ_I` of a set `I` of sites. -/
def cellIm {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ)
    (I : Finset (Site N)) : ℝ :=
  (I.card : ℝ)⁻¹ * ∑ x ∈ I, ∑ y ∈ I, (scatResolvent H a E 0 x y).im

/-! ### The partition into rectangles -/

/-- One coordinate of the partition: `⌊N/ℓ⌋` intervals of length `ℓ`, the last one of length
between `ℓ` and `2ℓ − 1`. -/
private lemma cellMass_interval {N ℓ : ℕ} [NeZero N] (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ N) :
    ∃ cz : ZMod N → Fin (N / ℓ), N / ℓ * ℓ ≤ N ∧ ∀ i : Fin (N / ℓ), ∃ s m : ℕ,
      (ℓ ≤ m ∧ m < 2 * ℓ ∧ m ≤ N) ∧ s + m ≤ N ∧
        ∀ a : ZMod N, cz a = i ↔ s ≤ a.val ∧ a.val < s + m := by
  have hℓ : 0 < ℓ := h1
  have hk : 0 < N / ℓ := Nat.div_pos h2 hℓ
  have hkl : N / ℓ * ℓ ≤ N := Nat.div_mul_le_self N ℓ
  have hlt : N < (N / ℓ + 1) * ℓ := by
    have h3 := Nat.lt_div_mul_add (a := N) hℓ
    rw [Nat.add_one_mul]
    exact h3
  refine ⟨fun a => ⟨min (a.val / ℓ) (N / ℓ - 1), by omega⟩, hkl, fun i => ?_⟩
  have hi := i.isLt
  by_cases hlast : i.val = N / ℓ - 1
  · have e1 : (N / ℓ - 1) * ℓ + ℓ = N / ℓ * ℓ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
    have e2 : (N / ℓ + 1) * ℓ = (N / ℓ - 1) * ℓ + 2 * ℓ := by
      rw [Nat.add_one_mul]
      omega
    refine ⟨(N / ℓ - 1) * ℓ, N - (N / ℓ - 1) * ℓ, ⟨by omega, by omega, by omega⟩, by omega,
      fun a => ?_⟩
    have ha := ZMod.val_lt a
    rw [Fin.ext_iff]
    dsimp only
    rw [hlast, min_eq_right_iff, Nat.le_div_iff_mul_le hℓ]
    omega
  · have hi' : i.val + 1 ≤ N / ℓ := by omega
    have e3 : i.val * ℓ + ℓ ≤ N := by
      rw [← Nat.add_one_mul]
      exact (Nat.mul_le_mul_right ℓ hi').trans hkl
    refine ⟨i.val * ℓ, ℓ, ⟨le_rfl, by omega, h2⟩, e3, fun a => ?_⟩
    rw [Fin.ext_iff]
    dsimp only
    have h4 : min (a.val / ℓ) (N / ℓ - 1) = i.val ↔ a.val / ℓ = i.val := by omega
    rw [h4, Nat.div_eq_iff hℓ]
    omega

/-- A partition of the torus into rectangles with sides in `[ℓ, 2ℓ)`; at `ℓ = 1` the cells are the
sites. -/
theorem cell_grid {N : ℕ} [NeZero N] {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ N) :
    ∃ G : CellGrid N, G.k₁ * ℓ ≤ N ∧ G.k₂ * ℓ ≤ N ∧ ∀ I : Fin G.k₁ × Fin G.k₂,
      ∃ (x : Site N) (m₁ m₂ : ℕ), (ℓ ≤ m₁ ∧ m₁ < 2 * ℓ ∧ m₁ ≤ N) ∧
        (ℓ ≤ m₂ ∧ m₂ < 2 * ℓ ∧ m₂ ≤ N) ∧ cellSet G I = latBox x m₁ m₂ := by
  obtain ⟨cz, hk, H⟩ := cellMass_interval h1 h2
  refine ⟨⟨N / ℓ, N / ℓ, cz, cz⟩, hk, hk, fun I => ?_⟩
  obtain ⟨s₁, m₁, hm₁, hs₁, hz₁⟩ := H I.1
  obtain ⟨s₂, m₂, hm₂, hs₂, hz₂⟩ := H I.2
  refine ⟨((s₁ : ZMod N), (s₂ : ZMod N)), m₁, m₂, hm₁, hm₂, ?_⟩
  have key : ∀ (s m : ℕ), s + m ≤ N → ∀ a : ZMod N,
      (s ≤ a.val ∧ a.val < s + m) ↔ ∃ i, i < m ∧ (s : ZMod N) + (i : ZMod N) = a := by
    intro s m hsm a
    constructor
    · intro h
      refine ⟨a.val - s, by omega, ?_⟩
      rw [← Nat.cast_add, Nat.add_sub_cancel' h.1, ZMod.natCast_zmod_val]
    · rintro ⟨i, hi, rfl⟩
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
      omega
  ext a
  have hL : a ∈ cellSet (⟨N / ℓ, N / ℓ, cz, cz⟩ : CellGrid N) I ↔
      cz a.1 = I.1 ∧ cz a.2 = I.2 := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, CellGrid.cell, Prod.ext_iff]
  have hR : a ∈ latBox ((s₁ : ZMod N), (s₂ : ZMod N)) m₁ m₂ ↔
      (∃ i, i < m₁ ∧ (s₁ : ZMod N) + (i : ZMod N) = a.1) ∧
        ∃ j, j < m₂ ∧ (s₂ : ZMod N) + (j : ZMod N) = a.2 := by
    simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
      Prod.ext_iff]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, h3, h4⟩
      exact ⟨⟨i, hi, h3⟩, j, hj, h4⟩
    · rintro ⟨⟨i, hi, h3⟩, j, hj, h4⟩
      exact ⟨i, j, ⟨hi, hj⟩, h3, h4⟩
  rw [hL, hR, hz₁, hz₂, key s₁ m₁ hs₁, key s₂ m₂ hs₂]

/-! ### The resolvent as a quadratic form -/

section Algebra

open Matrix

variable {N : ℕ} [NeZero N]

/-- `⟨f, (4 − A)f⟩` is the sum of the squared bond differences. -/
private lemma cellMass_energy (f : Site N → ℂ) :
    star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) - Anderson2D.hopping N) *ᵥ f) =
      (gridEnergy f : ℂ) := by
  have hmul : ∀ x : Site N, (Anderson2D.hopping N *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    ring
  have hbond : ∀ e : Site N, ∑ x, ((‖f (x + e) - f x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, star (f x) * (2 * f x - f (x + e) - f (x - e)) := by
    intro e
    have h1 : ∑ x, star (f (x + e)) * f (x + e) = ∑ x, star (f x) * f x :=
      Equiv.sum_comp (Equiv.addRight e) (fun x => star (f x) * f x)
    have h2 : ∑ x, star (f (x + e)) * f x = ∑ x, star (f x) * f (x - e) := by
      rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => star (f x) * f (x - e))]
      simp
    have h3 : ∑ x, star (f x) * (2 * f x) = 2 * ∑ x, star (f x) * f x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [hsq, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2, h3]
    ring
  rw [gridEnergy, Finset.sum_add_distrib, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_sum, hbond, hbond, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, hmul, Pi.star_apply,
    smul_eq_mul]
  ring

/-- The torus Hamiltonian is symmetric. -/
private lemma cellMass_symm (V : Site N → ℝ) : (torusHam N V)ᵀ = torusHam N V := by
  have h : ∀ x y : Site N, Anderson2D.hopping N x y = Anderson2D.hopping N y x := by
    intro x y
    have e1 : ∀ e : Site N, (y = x + e) ↔ (x = y - e) := fun e => by
      rw [eq_sub_iff_add_eq, eq_comm]
    have e2 : ∀ e : Site N, (y = x - e) ↔ (x = y + e) := fun e => by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [Anderson2D.hopping, of_apply, e1, e2]
    ring
  ext i j
  rw [transpose_apply]
  unfold torusHam
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, h j i]
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

/-- The entries of the hopping matrix are real. -/
private lemma cellMass_hop_re (i j : Site N) :
    (((Anderson2D.hopping N i j).re : ℝ) : ℂ) = Anderson2D.hopping N i j := by
  refine Complex.ext (by simp) ?_
  simp [Anderson2D.hopping, apply_ite Complex.im]

/-- The argument of the resolvent is `E + iD − V` subtracted from `4 − A` with the sign reversed. -/
private lemma cellMass_arg (V a : Site N → ℝ) (E : ℝ) :
    scatArg (torusHam N V) a E 0 =
      -((4 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) - Anderson2D.hopping N) +
        diagonal fun x => ((4 - E + V x : ℝ) : ℂ) - Complex.I * (a x : ℂ) := by
  ext i j
  unfold scatArg torusHam
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Complex.ofReal_add, cellMass_hop_re]
  by_cases hij : i = j
  · subst hij
    simp only [one_apply_eq, diagonal_apply_eq]
    push_cast
    ring
  · simp only [one_apply_ne hij, diagonal_apply_ne _ hij, Complex.ofReal_zero]
    ring

/-- `⟨u, (H − E − iD)u⟩` for `u = Fb`, §53.3: the imaginary part is the mass against the strengths
and the real part is the energy. -/
private lemma cellMass_identity (V a : Site N → ℝ) (E : ℝ)
    (hu : IsUnit (scatArg (torusHam N V) a E 0).det) (b u : Site N → ℂ)
    (hub : u = scatResolvent (torusHam N V) a E 0 *ᵥ b) :
    (star u ⬝ᵥ b).im = -∑ x, a x * ‖u x‖ ^ 2 ∧
      (star u ⬝ᵥ b).re =
        (4 - E) * (∑ x, ‖u x‖ ^ 2) - gridEnergy u + ∑ x, V x * ‖u x‖ ^ 2 := by
  have hAu : scatArg (torusHam N V) a E 0 *ᵥ u = b := by
    rw [hub, scatResolvent_eq, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hD : star u ⬝ᵥ ((diagonal fun x => ((4 - E + V x : ℝ) : ℂ) - Complex.I * (a x : ℂ)) *ᵥ u) =
      ∑ x, (((4 - E + V x : ℝ) : ℂ) - Complex.I * (a x : ℂ)) * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  have h : star u ⬝ᵥ b = -(gridEnergy u : ℂ) +
      ∑ x, (((4 - E + V x : ℝ) : ℂ) - Complex.I * (a x : ℂ)) * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hAu, cellMass_arg, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg,
      cellMass_energy, hD]
  have him : ∀ x, ((((4 - E + V x : ℝ) : ℂ) - Complex.I * (a x : ℂ)) *
      ((‖u x‖ ^ 2 : ℝ) : ℂ)).im = -(a x * ‖u x‖ ^ 2) := fun x => by
    rw [Complex.im_mul_ofReal, Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im,
      Complex.ofReal_re]
    ring
  have hre : ∀ x, ((((4 - E + V x : ℝ) : ℂ) - Complex.I * (a x : ℂ)) *
      ((‖u x‖ ^ 2 : ℝ) : ℂ)).re = (4 - E) * ‖u x‖ ^ 2 + V x * ‖u x‖ ^ 2 := fun x => by
    rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re,
      Complex.ofReal_im]
    ring
  rw [h]
  constructor
  · rw [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add, Complex.im_sum]
    simp only [him]
    rw [Finset.sum_neg_distrib]
  · rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_sum]
    simp only [hre]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- The resolvent is symmetric. -/
private lemma cellMass_res_symm (V a : Site N → ℝ) (E : ℝ) (x y : Site N) :
    scatResolvent (torusHam N V) a E 0 x y = scatResolvent (torusHam N V) a E 0 y x := by
  have hA : (scatArg (torusHam N V) a E 0)ᵀ = scatArg (torusHam N V) a E 0 := by
    simp only [scatArg, transpose_sub, transpose_smul, transpose_one, diagonal_transpose,
      ← transpose_map, cellMass_symm]
  have hT : (scatResolvent (torusHam N V) a E 0)ᵀ = scatResolvent (torusHam N V) a E 0 := by
    rw [scatResolvent_eq, transpose_nonsing_inv, hA]
  exact congrFun (congrFun hT y) x

/-- The column `y` of the resolvent: the Ward identity and the energy at the site `y`. -/
private lemma cellMass_column (V a : Site N → ℝ) (E : ℝ)
    (hu : IsUnit (scatArg (torusHam N V) a E 0).det) (y : Site N) :
    (scatResolvent (torusHam N V) a E 0 y y).im =
        ∑ x, a x * ‖scatResolvent (torusHam N V) a E 0 x y‖ ^ 2 ∧
      (scatResolvent (torusHam N V) a E 0 y y).re =
        (4 - E) * (∑ x, ‖scatResolvent (torusHam N V) a E 0 x y‖ ^ 2) -
          gridEnergy (fun x => scatResolvent (torusHam N V) a E 0 x y) +
          ∑ x, V x * ‖scatResolvent (torusHam N V) a E 0 x y‖ ^ 2 := by
  have h := cellMass_identity V a E hu (Pi.single y 1)
    (fun x => scatResolvent (torusHam N V) a E 0 x y) (by rw [mulVec_single_one]; rfl)
  rw [dotProduct_single_one, Pi.star_apply, Complex.star_def, Complex.conj_im,
    Complex.conj_re] at h
  exact ⟨neg_injective h.1, h.2⟩

/-- The Ward identity for the sum of the columns of a set of sites. -/
private lemma cellMass_ward (V a : Site N → ℝ) (E : ℝ)
    (hu : IsUnit (scatArg (torusHam N V) a E 0).det) (I : Finset (Site N)) :
    ∑ x ∈ I, ∑ y ∈ I, (scatResolvent (torusHam N V) a E 0 x y).im =
      ∑ y, a y * ‖∑ x ∈ I, scatResolvent (torusHam N V) a E 0 x y‖ ^ 2 := by
  set F := scatResolvent (torusHam N V) a E 0 with hF
  have hu' : (fun x => ∑ y ∈ I, F x y) = F *ᵥ fun y => if y ∈ I then 1 else 0 := by
    funext x
    simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  have h := (cellMass_identity V a E hu (fun y => if y ∈ I then 1 else 0)
    (fun x => ∑ y ∈ I, F x y) hu').1
  have h1 : star (fun x => ∑ y ∈ I, F x y) ⬝ᵥ (fun y => if y ∈ I then (1 : ℂ) else 0) =
      ∑ x ∈ I, star (∑ y ∈ I, F x y) := by
    simp only [dotProduct, Pi.star_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [h1, Complex.im_sum] at h
  simp only [Complex.star_def, Complex.conj_im, Complex.im_sum, Finset.sum_neg_distrib,
    neg_inj] at h
  rw [h]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 3
  exact Finset.sum_congr rfl fun x _ => cellMass_res_symm V a E y x

end Algebra

/-! ### The low modes -/

section Box

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- A rectangle with sides at most `N` has `m₁ m₂` sites. -/
private lemma cellMass_card (x : Site N) {m₁ m₂ : ℕ} (h1 : m₁ ≤ N) (h2 : m₂ ≤ N) :
    (latBox x m₁ m₂).card = m₁ * m₂ := by
  rw [latBox, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro p hp q hq hpq
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  have key : ∀ i j : ℕ, i < N → j < N → (i : ZMod N) = (j : ZMod N) → i = j := by
    intro i j hi hj h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  have h3 := Prod.ext_iff.1 hpq
  exact Prod.ext (key _ _ (by omega) (by omega) (add_left_cancel h3.1))
    (key _ _ (by omega) (by omega) (add_left_cancel h3.2))

/-- The Poincaré inequality on a rectangle with a complex function: the norm is bounded by the
kinetic energy of the rectangle and the square of the sum. -/
private lemma cellMass_box {C₀ : ℝ}
    (H : ∀ (N : ℕ) [NeZero N] (a : Site N) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ N → m₂ ≤ N →
      m₁ ≤ 8 * m₂ → m₂ ≤ 8 * m₁ → ∀ χ f : Site N → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      (1 : ℝ) * (m₁ * m₂) ≤ ∑ x ∈ latBox a m₁ m₂, χ x → ∑ x ∈ latBox a m₁ m₂, χ x * f x = 0 →
      ∑ x ∈ latBox a m₁ m₂, f x ^ 2 ≤ C₀ * (m₁ * m₂) * gradOn (latBox a m₁ m₂) f)
    (x : Site N) {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (h1' : m₁ ≤ N) (h2' : m₂ ≤ N)
    (h12 : m₁ ≤ 8 * m₂) (h21 : m₂ ≤ 8 * m₁) (hC₀ : 0 ≤ C₀) (g : Site N → ℂ) :
    ∑ z ∈ latBox x m₁ m₂, ‖g z‖ ^ 2 ≤
      C₀ * (m₁ * m₂) * (∑ z ∈ latBox x m₁ m₂,
          (‖g (z + (1, 0)) - g z‖ ^ 2 + ‖g (z + (0, 1)) - g z‖ ^ 2)) +
        ‖∑ z ∈ latBox x m₁ m₂, g z‖ ^ 2 / (latBox x m₁ m₂).card := by
  set S := latBox x m₁ m₂ with hS
  have hcard : (S.card : ℝ) = m₁ * m₂ := by
    rw [hS, cellMass_card x h1' h2']
    push_cast
    ring
  have hpos : (0 : ℝ) < S.card := by
    rw [hcard]
    have a : (0 : ℝ) < m₁ := by exact_mod_cast h1
    have b : (0 : ℝ) < m₂ := by exact_mod_cast h2
    positivity
  have key : ∀ f : Site N → ℝ, ∑ z ∈ S, f z ^ 2 ≤
      C₀ * (m₁ * m₂) * gradOn S f + (∑ z ∈ S, f z) ^ 2 / S.card := by
    intro f
    set μ : ℝ := (∑ z ∈ S, f z) / S.card with hμ
    have hsum : ∑ z ∈ S, (f z - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ]
      field_simp
      ring
    have hP := H N x m₁ m₂ h1 h2 h1' h2' h12 h21 (fun _ => 1) (fun z => f z - μ)
      (fun _ => ⟨zero_le_one, le_rfl⟩)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, ← hS, hcard])
      (by simpa only [one_mul] using hsum)
    have hg : gradOn S (fun z => f z - μ) = gradOn S f := by
      unfold gradOn
      simp only [sub_sub_sub_cancel_right]
    rw [← hS, hg] at hP
    have hsq : ∑ z ∈ S, f z ^ 2 =
        (∑ z ∈ S, (f z - μ) ^ 2) + (∑ z ∈ S, f z) ^ 2 / S.card := by
      have e : ∀ z, f z ^ 2 = (f z - μ) ^ 2 + (2 * μ * (f z - μ) + μ ^ 2) := fun z => by ring
      rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum, mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [hμ]
      field_simp
    rw [hsq]
    exact add_le_add hP le_rfl
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hgrad : ∀ (f : Site N → ℝ), gradOn S f ≤
      ∑ z ∈ S, ((f (z + (1, 0)) - f z) ^ 2 + (f (z + (0, 1)) - f z) ^ 2) := by
    intro f
    refine Finset.sum_le_sum fun z _ => add_le_add ?_ ?_ <;> split_ifs
    exacts [le_rfl, sq_nonneg _, le_rfl, sq_nonneg _]
  have hg2 : gradOn S (fun z => (g z).re) + gradOn S (fun z => (g z).im) ≤
      ∑ z ∈ S, (‖g (z + (1, 0)) - g z‖ ^ 2 + ‖g (z + (0, 1)) - g z‖ ^ 2) := by
    refine (add_le_add (hgrad _) (hgrad _)).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hnorm, hnorm, Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im]
    ring
  have h3 := add_le_add (key fun z => (g z).re) (key fun z => (g z).im)
  have h4 : ∑ z ∈ S, ‖g z‖ ^ 2 = (∑ z ∈ S, (g z).re ^ 2) + ∑ z ∈ S, (g z).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => hnorm _
  have h5 : ‖∑ z ∈ S, g z‖ ^ 2 / S.card =
      (∑ z ∈ S, (g z).re) ^ 2 / S.card + (∑ z ∈ S, (g z).im) ^ 2 / S.card := by
    rw [hnorm, Complex.re_sum, Complex.im_sum, add_div]
  have h6 := mul_le_mul_of_nonneg_left hg2
    (show (0 : ℝ) ≤ C₀ * (m₁ * m₂) by positivity)
  rw [mul_add] at h6
  rw [h4, h5]
  linarith

end Box

/-- The low modes of §53.3: on the guard at the scale `Kh²`, `X` is at most twice
the sum of the projected terms plus the number of marks times the area of a cell. The kinetic energy
of `F√D` is bounded by unitarity, and the constants on cells of scaled side at most `c/√K` replace
the low cosine modes. -/
theorem mass_project : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (E K h : ℝ)
    (V a : Site N → ℝ) (ℓ : ℕ) (G : CellGrid N), 0 < h → h ≤ 1 → 4 - h ^ 2 ≤ E → E ≤ 4 → 1 ≤ K →
    PotForm (K * h ^ 2) V → (∀ x, 0 ≤ a x) → IsUnit (scatArg (torusHam N V) a E 0).det →
    1 ≤ ℓ → (ℓ = 1 ∨ h * ℓ ≤ c / Real.sqrt K) →
    (∀ I, ∃ (x : Site N) (m₁ m₂ : ℕ), (ℓ ≤ m₁ ∧ m₁ < 2 * ℓ ∧ m₁ ≤ N) ∧
      (ℓ ≤ m₂ ∧ m₂ < 2 * ℓ ∧ m₂ ≤ N) ∧ cellSet G I = latBox x m₁ m₂) →
      (∀ I, 0 ≤ cellIm (torusHam N V) a E (cellSet G I)) ∧
      traceIm (torusHam N V) a E ≤ 2 * (∑ I, cellIm (torusHam N V) a E (cellSet G I)) +
        C * (ℓ : ℝ) ^ 2 * (Finset.univ.filter fun x => a x ≠ 0).card := by
  obtain ⟨C₀, hC₀, H⟩ := box_poincare 1 one_pos
  refine ⟨Real.sqrt (3 / (64 * C₀)), 32 * C₀ / 3, Real.sqrt_pos.2 (by positivity),
    by positivity, fun N _ E K h V a ℓ G hh _ hE hE4 hK hV ha hu hℓ hsmall hG => ?_⟩
  set F := scatResolvent (torusHam N V) a E 0 with hF
  set n : ℝ := ((Finset.univ.filter fun x => a x ≠ 0).card : ℝ) with hn
  set X : ℝ := ∑ y, a y * ∑ x, ‖F x y‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun y _ =>
    mul_nonneg (ha y) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hpos : ∀ I, 0 ≤ cellIm (torusHam N V) a E (cellSet G I) := fun I => by
    unfold cellIm
    rw [cellMass_ward V a E hu]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (sq_nonneg _))
  refine ⟨hpos, ?_⟩
  have htr : traceIm (torusHam N V) a E = X := by
    rw [traceIm_eq (cellMass_symm V) ha E hu, hX, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  have hfib : ∀ f : Site N → ℝ, ∑ I, ∑ x ∈ cellSet G I, f x = ∑ x, f x := fun f =>
    Finset.sum_fiberwise (s := Finset.univ) (g := G.cell) (f := f)
  have hsum0 : 0 ≤ ∑ I, cellIm (torusHam N V) a E (cellSet G I) :=
    Finset.sum_nonneg fun I _ => hpos I
  -- the projected term of one cell, summed over the columns
  have hproj : ∀ I, ∑ y, a y * (‖∑ x ∈ cellSet G I, F x y‖ ^ 2 / (cellSet G I).card) =
      cellIm (torusHam N V) a E (cellSet G I) := by
    intro I
    unfold cellIm
    rw [cellMass_ward V a E hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [← hF]; ring
  rw [htr]
  rcases hℓ.eq_or_lt with h1 | h1
  · -- the cells are the sites
    have hone : ∀ y, ∑ x, ‖F x y‖ ^ 2 =
        ∑ I, ‖∑ x ∈ cellSet G I, F x y‖ ^ 2 / (cellSet G I).card := by
      intro y
      rw [← hfib]
      refine Finset.sum_congr rfl fun I _ => ?_
      obtain ⟨x, m₁, m₂, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hbox⟩ := hG I
      have hm₁ : m₁ = 1 := by omega
      have hm₂ : m₂ = 1 := by omega
      have hc : (cellSet G I).card = 1 := by
        rw [hbox, cellMass_card x a3 b3, hm₁, hm₂]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hc
      rw [hz, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
        div_one]
    have hXs : X = ∑ I, cellIm (torusHam N V) a E (cellSet G I) := by
      rw [hX]
      simp only [hone, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => hproj I
    have h2 : 0 ≤ 32 * C₀ / 3 * (ℓ : ℝ) ^ 2 * n := by positivity
    rw [← hXs] at hsum0 ⊢
    linarith
  · have hsm : h * ℓ ≤ Real.sqrt (3 / (64 * C₀)) / Real.sqrt K :=
      hsmall.resolve_left (by omega)
    have hK0 : 0 < K := by linarith
    have hsq : (h * ℓ) ^ 2 * K ≤ 3 / (64 * C₀) := by
      have h2 := pow_le_pow_left₀ (by positivity) hsm 2
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK0.le, le_div_iff₀ hK0] at h2
      exact h2
    set T : Site N → ℝ := fun y => gridEnergy (fun x => F x y) with hT
    -- the energy of one column
    have hen : ∀ y, a y * T y ≤ 4 / 3 * (2 * K * h ^ 2 * (a y * ∑ x, ‖F x y‖ ^ 2) +
        a y * ‖F y y‖) := by
      intro y
      set S : ℝ := ∑ x, ‖F x y‖ ^ 2 with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
      have hre := (cellMass_column V a E hu y).2
      rw [← hF] at hre
      have hpot := hV fun x => F x y
      rw [cellMass_energy, Complex.ofReal_re] at hpot
      have hpot' := (le_abs_self _).trans hpot
      have h3 : -‖F y y‖ ≤ (F y y).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
      have h4 : (4 - E) * S ≤ K * h ^ 2 * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS0
        have h5 : h ^ 2 ≤ K * h ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hK
        linarith
      have h6 : T y ≤ 4 / 3 * (2 * K * h ^ 2 * S + ‖F y y‖) := by
        simp only [hT]
        linarith
      refine (mul_le_mul_of_nonneg_left h6 (ha y)).trans_eq ?_
      ring
    -- the marks
    have hmark : ∑ y, a y * ‖F y y‖ ≤ n := by
      have h2 : ∀ y, a y * ‖F y y‖ ≤ if a y ≠ 0 then 1 else 0 := by
        intro y
        split_ifs with h3
        · have hw := (cellMass_column V a E hu y).1
          rw [← hF] at hw
          have h4 : a y * ‖F y y‖ ^ 2 ≤ ‖F y y‖ := by
            refine le_trans ?_ (Complex.im_le_norm (F y y))
            rw [hw]
            exact Finset.single_le_sum (f := fun x => a x * ‖F x y‖ ^ 2)
              (fun x _ => mul_nonneg (ha x) (sq_nonneg _)) (Finset.mem_univ y)
          rcases (norm_nonneg (F y y)).eq_or_lt with h5 | h5
          · rw [← h5, mul_zero]
            exact zero_le_one
          · refine le_of_mul_le_mul_right ?_ h5
            rw [one_mul, mul_assoc, ← sq]
            exact h4
        · rw [not_not.1 h3, zero_mul]
      refine (Finset.sum_le_sum fun y _ => h2 y).trans_eq ?_
      rw [hn, Finset.sum_boole]
    have hTsum : ∑ y, a y * T y ≤ 4 / 3 * (2 * K * h ^ 2 * X + n) := by
      refine (Finset.sum_le_sum fun y _ => hen y).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hX]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmark) (by norm_num)
    -- the Poincaré inequality on the cells
    have hcol : ∀ y, ∑ x, ‖F x y‖ ^ 2 ≤ 4 * C₀ * (ℓ : ℝ) ^ 2 * T y +
        ∑ I, ‖∑ x ∈ cellSet G I, F x y‖ ^ 2 / (cellSet G I).card := by
      intro y
      have h2 : ∀ I, ∑ x ∈ cellSet G I, ‖F x y‖ ^ 2 ≤
          4 * C₀ * (ℓ : ℝ) ^ 2 * (∑ z ∈ cellSet G I,
              (‖F (z + (1, 0)) y - F z y‖ ^ 2 + ‖F (z + (0, 1)) y - F z y‖ ^ 2)) +
            ‖∑ x ∈ cellSet G I, F x y‖ ^ 2 / (cellSet G I).card := by
        intro I
        obtain ⟨x, m₁, m₂, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hbox⟩ := hG I
        have h3 := cellMass_box H x (m₁ := m₁) (m₂ := m₂) (by omega) (by omega) a3 b3
          (by omega) (by omega) hC₀.le (fun z => F z y)
        rw [← hbox] at h3
        refine h3.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun z _ => by positivity)) le_rfl)
        have h4 : (m₁ : ℝ) ≤ 2 * ℓ := by exact_mod_cast a2.le
        have h5 : (m₂ : ℝ) ≤ 2 * ℓ := by exact_mod_cast b2.le
        have h6 := mul_le_mul h4 h5 (Nat.cast_nonneg _) (by positivity)
        refine (mul_le_mul_of_nonneg_left h6 hC₀.le).trans_eq ?_
        ring
      rw [← hfib fun x => ‖F x y‖ ^ 2]
      refine (Finset.sum_le_sum fun I _ => h2 I).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        hfib fun z => ‖F (z + (1, 0)) y - F z y‖ ^ 2 + ‖F (z + (0, 1)) y - F z y‖ ^ 2]
      rfl
    have hXb : X ≤ 4 * C₀ * (ℓ : ℝ) ^ 2 * (∑ y, a y * T y) +
        ∑ I, cellIm (torusHam N V) a E (cellSet G I) := by
      have h2 := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
        mul_le_mul_of_nonneg_left (hcol y) (ha y)
      rw [← hX] at h2
      refine h2.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun y _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        exact hproj I
    have h7 := mul_le_mul_of_nonneg_left hTsum
      (show 0 ≤ 4 * C₀ * (ℓ : ℝ) ^ 2 by positivity)
    have h8 : 32 / 3 * C₀ * ((h * ℓ) ^ 2 * K) * X ≤ X / 2 := by
      have h9 : 32 / 3 * C₀ * ((h * ℓ) ^ 2 * K) ≤ 1 / 2 := by
        refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
        field_simp
        ring
      exact (mul_le_mul_of_nonneg_right h9 hX0).trans_eq (by ring)
    have h10 : 4 * C₀ * (ℓ : ℝ) ^ 2 * (4 / 3 * (2 * K * h ^ 2 * X + n)) =
        32 / 3 * C₀ * ((h * ℓ) ^ 2 * K) * X + 16 / 3 * C₀ * (ℓ : ℝ) ^ 2 * n := by ring
    have h11 : 32 * C₀ / 3 * (ℓ : ℝ) ^ 2 * n = 2 * (16 / 3 * C₀ * (ℓ : ℝ) ^ 2 * n) := by ring
    rw [h11]
    linarith

/-! ### The integral over a shift of the potential on a set -/

section Contour

open Matrix

/-- The determinant of a matrix with differentiable entries is differentiable. -/
private lemma cellMass_det_diff {n : Type*} [Fintype n] [DecidableEq n] {M : ℂ → Matrix n n ℂ}
    {z₀ : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) z₀) :
    DifferentiableAt ℂ (fun z => (M z).det) z₀ := by
  simp only [det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => (DifferentiableAt.fun_finsetProd fun i _ => h _ _)
    |>.const_mul _

/-- The entries of the inverse of a matrix with differentiable entries are differentiable where the
determinant does not vanish. -/
private lemma cellMass_inv_diff {n : Type*} [Fintype n] [DecidableEq n] {M : ℂ → Matrix n n ℂ}
    {z₀ : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) z₀) (hdet : (M z₀).det ≠ 0)
    (i j : n) : DifferentiableAt ℂ (fun z => (M z)⁻¹ i j) z₀ := by
  have e : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z
    rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  refine ((cellMass_det_diff h).inv hdet).mul ?_
  simp only [adjugate_apply]
  refine cellMass_det_diff fun k l => ?_
  simp only [updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact h k l

/-- The Cauchy–Schwarz inequality for the sesquilinear pairing. -/
private lemma cellMass_cs {n : Type*} [Fintype n] (u v : n → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ x, ‖u x‖ ^ 2) * ∑ x, ‖v x‖ ^ 2 := by
  have h : ‖star u ⬝ᵥ v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A matrix is bounded in the sum of squares. -/
private lemma cellMass_mulVec {n : Type*} [Fintype n] (B : Matrix n n ℂ) (w : n → ℂ) :
    ∑ x, ‖(B *ᵥ w) x‖ ^ 2 ≤ (∑ x, ∑ y, ‖B x y‖ ^ 2) * ∑ x, ‖w x‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h : ‖(B *ᵥ w) x‖ ≤ ∑ y, ‖B x y‖ * ‖w y‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The imaginary pairing of a dissipative matrix, plus a real shift `t` of the diagonal on `I`,
integrates over `t` to at most `π`: the contour of §53.3 in the lower half-plane. -/
private lemma cellMass_poisson {n : Type*} [Fintype n] [DecidableEq n] (B₀ : Matrix n n ℂ)
    {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ w : n → ℂ, (star w ⬝ᵥ (B₀ *ᵥ w)).im ≤ -δ * ∑ x, ‖w x‖ ^ 2) (I : Finset n)
    (φ : n → ℂ) (hφ : ∀ x, x ∉ I → φ x = 0) (hφ1 : ∑ x, ‖φ x‖ ^ 2 = 1) :
    ∫⁻ t : ℝ, ENNReal.ofReal
        ((star φ ⬝ᵥ ((B₀ + diagonal fun x => if x ∈ I then (t : ℂ) else 0)⁻¹ *ᵥ φ)).im) ≤
      ENNReal.ofReal Real.pi := by
  set B : ℂ → Matrix n n ℂ := fun z => B₀ + diagonal fun x => if x ∈ I then z else 0 with hBd
  set g : ℂ → ℂ := fun z => star φ ⬝ᵥ ((B z)⁻¹ *ᵥ φ) with hgd
  change ∫⁻ t : ℝ, ENNReal.ofReal (g t).im ≤ ENNReal.ofReal Real.pi
  -- the pairing with the diagonal shift
  have hBw : ∀ (z : ℂ) (w : n → ℂ) (x : n),
      (B z *ᵥ w) x = (B₀ *ᵥ w) x + (if x ∈ I then z else 0) * w x := fun z w x => by
    simp only [hBd, add_mulVec, Pi.add_apply, mulVec_diagonal]
  have hdis : ∀ (z : ℂ), z.im ≤ 0 → ∀ w : n → ℂ,
      (star w ⬝ᵥ (B z *ᵥ w)).im ≤ -δ * ∑ x, ‖w x‖ ^ 2 := by
    intro z hz w
    have h1 : star w ⬝ᵥ (B z *ᵥ w) = star w ⬝ᵥ (B₀ *ᵥ w) +
        ∑ x, (if x ∈ I then z else 0) * ((‖w x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, hBw, mul_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
      push_cast
      ring
    have h2 : (∑ x, (if x ∈ I then z else 0) * ((‖w x‖ ^ 2 : ℝ) : ℂ)).im ≤ 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_nonpos fun x _ => ?_
      rw [Complex.im_mul_ofReal]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      split_ifs
      exacts [hz, le_of_eq Complex.zero_im]
    rw [h1, Complex.add_im]
    linarith [hB w]
  have hdet : ∀ z : ℂ, z.im ≤ 0 → (B z).det ≠ 0 := by
    intro z hz h0
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 := hdis z hz w
    rw [hw, dotProduct_zero, Complex.zero_im] at h1
    have h2 : 0 < ∑ x, ‖w x‖ ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hw0
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨x, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hx) 2⟩
    nlinarith
  have hsolve : ∀ z : ℂ, z.im ≤ 0 → B z *ᵥ ((B z)⁻¹ *ᵥ φ) = φ := fun z hz => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet z hz)), one_mulVec]
  have hdiff : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ g z := by
    intro z hz
    have hM : ∀ i j, DifferentiableAt ℂ (fun w => B w i j) z := by
      intro i j
      simp only [hBd, Matrix.add_apply, diagonal_apply]
      split_ifs <;> fun_prop
    simp only [hgd, dotProduct, mulVec]
    refine DifferentiableAt.fun_sum fun i _ => (DifferentiableAt.fun_sum fun j _ => ?_).const_mul _
    exact (cellMass_inv_diff hM (hdet z hz) i j).mul_const _
  have hposim : ∀ t : ℝ, 0 ≤ (g t).im := by
    intro t
    have ht : ((t : ℂ)).im ≤ 0 := le_of_eq (Complex.ofReal_im t)
    set w := (B t)⁻¹ *ᵥ φ with hw
    have h1 := hdis t ht w
    have hstar : star w ⬝ᵥ φ = star (star φ ⬝ᵥ w) := by
      rw [star_dotProduct, dotProduct_comm]
    rw [hsolve t ht, hstar, Complex.star_def, Complex.conj_im] at h1
    have h2 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : (g t).im = (star φ ⬝ᵥ w).im := rfl
    rw [h3]
    nlinarith
  -- the decay of `g − 1/(z − i)`
  set K : ℝ := ∑ x, ∑ y, ‖B₀ x y‖ ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set L : ℝ := 2 * K * (1 + K / δ ^ 2) with hL
  have hL0 : 0 ≤ L := by positivity
  set R₀ : ℝ := max 1 (Real.sqrt (2 * L)) with hR₀
  set C : ℝ := Real.sqrt (2 * L) + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have hdecay : ∀ z : ℂ, z.im ≤ 0 → R₀ ≤ ‖z‖ → ‖g z - (z - Complex.I)⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
    intro z hz hR
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hR
    have hz0 : 0 < ‖z‖ := by linarith
    have hzne : z ≠ 0 := norm_pos_iff.1 hz0
    have hzL : 2 * L ≤ ‖z‖ ^ 2 := by
      have h1 : Real.sqrt (2 * L) ≤ ‖z‖ := (le_max_right _ _).trans hR
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    set w := (B z)⁻¹ *ᵥ φ with hw
    have hs : B z *ᵥ w = φ := hsolve z hz
    set wI : n → ℂ := fun x => if x ∈ I then w x else 0 with hwI
    set wJ : n → ℂ := fun x => if x ∈ I then 0 else w x with hwJ
    have hsplit : w = wI + wJ := by
      funext x
      simp only [hwI, hwJ, Pi.add_apply]
      split_ifs <;> simp
    set qI : ℝ := ∑ x, ‖wI x‖ ^ 2 with hqI
    set qJ : ℝ := ∑ x, ‖wJ x‖ ^ 2 with hqJ
    have hqI0 : 0 ≤ qI := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hqJ0 : 0 ≤ qJ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq : ∑ x, ‖w x‖ ^ 2 = qI + qJ := by
      rw [hqI, hqJ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hwI, hwJ]
      split_ifs <;> simp
    have hJ : δ ^ 2 * qJ ≤ K * qI := by
      have h1 : star wJ ⬝ᵥ (B₀ *ᵥ w) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ I
        · simp [hwJ, hx]
        · have h2 := hBw z w x
          rw [hs, hφ x hx] at h2
          simp only [hx, ite_false, zero_mul, add_zero] at h2
          rw [← h2, mul_zero]
      have h3 : star wJ ⬝ᵥ (B₀ *ᵥ wJ) = -(star wJ ⬝ᵥ (B₀ *ᵥ wI)) := by
        rw [hsplit, mulVec_add, dotProduct_add] at h1
        exact eq_neg_of_add_eq_zero_right h1
      have h4 : δ * qJ ≤ ‖star wJ ⬝ᵥ (B₀ *ᵥ wI)‖ := by
        have h5 := hB wJ
        rw [h3, Complex.neg_im, ← hqJ] at h5
        have h6 := Complex.im_le_norm (star wJ ⬝ᵥ (B₀ *ᵥ wI))
        linarith
      have h7 : (δ * qJ) ^ 2 ≤ qJ * (K * qI) := by
        refine (pow_le_pow_left₀ (by positivity) h4 2).trans ((cellMass_cs _ _).trans ?_)
        exact mul_le_mul_of_nonneg_left (cellMass_mulVec B₀ wI) hqJ0
      rcases hqJ0.eq_or_lt with h8 | h8
      · rw [← h8, mul_zero]
        positivity
      · refine le_of_mul_le_mul_left ?_ h8
        exact (le_of_eq (by ring)).trans h7
    have hqw : ∑ x, ‖w x‖ ^ 2 ≤ (1 + K / δ ^ 2) * qI := by
      have h1 : qJ ≤ K / δ ^ 2 * qI := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
        exact hJ
      rw [hq]
      linarith
    have hBw2 : ∑ x, ‖(B₀ *ᵥ w) x‖ ^ 2 ≤ L / 2 * qI := by
      refine (cellMass_mulVec B₀ w).trans ?_
      refine (mul_le_mul_of_nonneg_left hqw hK0).trans_eq ?_
      rw [hL]
      ring
    have hzw : ∀ x ∈ I, z * w x = φ x - (B₀ *ᵥ w) x := by
      intro x hx
      have h2 := hBw z w x
      rw [hs] at h2
      simp only [hx, ite_true] at h2
      rw [h2]
      ring
    have hqI4 : qI ≤ 4 / ‖z‖ ^ 2 := by
      have h1 : ‖z‖ ^ 2 * qI ≤ 2 * 1 + 2 * ∑ x, ‖(B₀ *ᵥ w) x‖ ^ 2 := by
        rw [← hφ1, hqI, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ I
        · have h2 : ‖z‖ * ‖wI x‖ = ‖φ x - (B₀ *ᵥ w) x‖ := by
            simp only [hwI, hx, ite_true]
            rw [← norm_mul, hzw x hx]
          rw [← mul_pow, h2]
          have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (φ x) ((B₀ *ᵥ w) x)) 2
          nlinarith [sq_nonneg (‖φ x‖ - ‖(B₀ *ᵥ w) x‖)]
        · simp only [hwI, hx, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero]
          positivity
      have h4 : L * qI ≤ ‖z‖ ^ 2 / 2 * qI :=
        mul_le_mul_of_nonneg_right (by linarith) hqI0
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hgI : z * g z = 1 - star φ ⬝ᵥ (B₀ *ᵥ w) := by
      have h1 : ∀ x, z * (star (φ x) * w x) =
          ((‖φ x‖ ^ 2 : ℝ) : ℂ) - star (φ x) * (B₀ *ᵥ w) x := by
        intro x
        by_cases hx : x ∈ I
        · rw [mul_left_comm, hzw x hx, mul_sub, Complex.star_def, Complex.conj_mul']
          push_cast
          ring
        · simp [hφ x hx]
      have h2 : g z = ∑ x, star (φ x) * w x := rfl
      rw [h2, Finset.mul_sum, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib,
        ← Complex.ofReal_sum, hφ1, Complex.ofReal_one]
      rfl
    have hg1 : ‖z * g z - 1‖ ≤ Real.sqrt (2 * L) / ‖z‖ := by
      have h1 : ‖z * g z - 1‖ ^ 2 ≤ 2 * L / ‖z‖ ^ 2 := by
        have h2 : z * g z - 1 = -(star φ ⬝ᵥ (B₀ *ᵥ w)) := by
          rw [hgI]
          ring
        rw [h2, norm_neg]
        refine (cellMass_cs _ _).trans ?_
        rw [hφ1, one_mul]
        refine hBw2.trans ((mul_le_mul_of_nonneg_left hqI4 (by positivity)).trans_eq ?_)
        ring
      have h3 := Real.le_sqrt_of_sq_le h1
      rwa [Real.sqrt_div (by positivity), Real.sqrt_sq hz0.le] at h3
    have hg2 : ‖g z - z⁻¹‖ ≤ Real.sqrt (2 * L) / ‖z‖ ^ 2 := by
      have h1 : g z - z⁻¹ = (z * g z - 1) / z := by field_simp
      rw [h1, norm_div, sq, ← div_div]
      exact div_le_div_of_nonneg_right hg1 hz0.le
    have hg3 : ‖z⁻¹ - (z - Complex.I)⁻¹‖ ≤ 1 / ‖z‖ ^ 2 := by
      have hzI : z - Complex.I ≠ 0 := fun h => by
        have h2 := congrArg Complex.im h
        rw [Complex.sub_im, Complex.I_im, Complex.zero_im] at h2
        linarith
      have h1 : z⁻¹ - (z - Complex.I)⁻¹ = -Complex.I / (z * (z - Complex.I)) := by
        field_simp
        ring
      have h2 : ‖z‖ ≤ ‖z - Complex.I‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
        nlinarith
      rw [h1, norm_div, norm_neg, Complex.norm_I, norm_mul]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left h2 hz0.le
    have h9 := norm_sub_le_norm_sub_add_norm_sub (g z) z⁻¹ (z - Complex.I)⁻¹
    rw [hC, add_div]
    exact h9.trans (add_le_add hg2 hg3)
  -- the rectangle `[-R, R] × [-R, 0]`
  have hcont : Continuous fun t : ℝ => g t := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (hdiff t (le_of_eq (Complex.ofReal_im t))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hcontI : Continuous fun t : ℝ => ((t : ℂ) - Complex.I)⁻¹ := by
    refine (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h => ?_
    have h2 := congrArg Complex.im h
    simp at h2
  have hrect : ∀ R : ℝ, R₀ ≤ R → ∫ t in (-R)..R, (g t).im ≤ Real.pi + 4 * C / R := by
    intro R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR0 : 0 < R := by linarith
    set f : ℂ → ℂ := fun z => g z - (z - Complex.I)⁻¹ with hf
    have hfd : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ f z := by
      intro z hz
      have hzI : z - Complex.I ≠ 0 := fun h => by
        have h2 := congrArg Complex.im h
        rw [Complex.sub_im, Complex.I_im, Complex.zero_im] at h2
        linarith
      exact (hdiff z hz).sub ((differentiableAt_id.sub_const _).inv hzI)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨-R, -R⟩ ⟨R, 0⟩ (fun z hz => by
        have h2 : z.im ∈ Set.uIcc (-R) 0 := hz.2
        rw [Set.uIcc_of_le (by linarith)] at h2
        exact (hfd z h2.2).differentiableWithinAt)
    dsimp only at h
    have hbound : ∀ z : ℂ, z.im ≤ 0 → R ≤ ‖z‖ → ‖f z‖ ≤ C / R ^ 2 := by
      intro z hz hzR
      refine (hdecay z hz (hR.trans hzR)).trans ?_
      exact div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hR0.le hzR 2)
    have hbot : ‖∫ x in (-R)..R, f (x + ((-R : ℝ) : ℂ) * Complex.I)‖ ≤
        C / R ^ 2 * |R - -R| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hbound _ ?_ ?_
      · simpa using hR0.le
      · refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp [abs_of_pos hR0]
    have hside : ∀ s : ℝ, |s| = R →
        ‖∫ y in (-R)..(0 : ℝ), f (s + y * Complex.I)‖ ≤ C / R ^ 2 * |0 - -R| := by
      intro s hs
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => hbound _ ?_ ?_
      · rw [Set.uIoc_of_le (by linarith)] at hy
        simpa using hy.2
      · refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp [hs]
    have hr := hside R (abs_of_pos hR0)
    have hl := hside (-R) (by rw [abs_neg, abs_of_pos hR0])
    have htop : ‖∫ x in (-R)..R, f (x + ((0 : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * C / R := by
      have e : (∫ x in (-R)..R, f (x + ((0 : ℝ) : ℂ) * Complex.I)) =
          (∫ x in (-R)..R, f (x + ((-R : ℝ) : ℂ) * Complex.I)) +
            Complex.I • (∫ y in (-R)..(0 : ℝ), f (R + y * Complex.I)) -
              Complex.I • ∫ y in (-R)..(0 : ℝ), f (((-R : ℝ) : ℂ) + y * Complex.I) := by
        linear_combination -h
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      refine (add_le_add (add_le_add hbot hr) hl).trans_eq ?_
      rw [show R - -R = 2 * R by ring, show (0 : ℝ) - -R = R by ring,
        abs_of_pos (by linarith : (0 : ℝ) < 2 * R), abs_of_pos hR0]
      field_simp
      ring
    have e0 : (fun x : ℝ => f (x + ((0 : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ => g x - ((x : ℂ) - Complex.I)⁻¹ := by
      funext x
      rw [Complex.ofReal_zero, zero_mul, add_zero]
    rw [e0] at htop
    have hi1 : IntervalIntegrable (fun t : ℝ => g t) volume (-R) R := hcont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => ((t : ℂ) - Complex.I)⁻¹) volume (-R) R :=
      hcontI.intervalIntegrable _ _
    have him : ∫ t in (-R)..R, (g t).im = (∫ t in (-R)..R, g t).im :=
      Complex.imCLM.intervalIntegral_comp_comm hi1
    have hIim : (∫ t in (-R)..R, ((t : ℂ) - Complex.I)⁻¹).im ≤ Real.pi := by
      have h1 : ∀ t : ℝ, (((t : ℂ) - Complex.I)⁻¹).im = (1 + t ^ 2)⁻¹ := fun t => by
        rw [Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        rw [show -(0 - 1 : ℝ) = 1 by ring, show (t - 0) * (t - 0) + (0 - 1) * (0 - 1) =
          1 + t ^ 2 by ring, one_div]
      have h2 : (∫ t in (-R)..R, ((t : ℂ) - Complex.I)⁻¹).im =
          ∫ t in (-R)..R, (((t : ℂ) - Complex.I)⁻¹).im :=
        (Complex.imCLM.intervalIntegral_comp_comm hi2).symm
      rw [h2]
      simp only [h1]
      rw [integral_inv_one_add_sq, Real.arctan_neg]
      linarith [Real.arctan_lt_pi_div_two R]
    have h3 : (∫ t in (-R)..R, g t).im = (∫ t in (-R)..R, ((t : ℂ) - Complex.I)⁻¹).im +
        (∫ t in (-R)..R, (g t - ((t : ℂ) - Complex.I)⁻¹)).im := by
      rw [intervalIntegral.integral_sub hi1 hi2, Complex.sub_im]
      ring
    rw [him, h3]
    exact add_le_add hIim ((Complex.im_le_norm _).trans htop)
  -- the lower integral
  have hcim : Continuous fun t : ℝ => (g t).im := Complex.continuous_im.comp hcont
  have hfin : ∀ k : ℕ, ∫⁻ t in Set.Ioc (-(k : ℝ)) k, ENNReal.ofReal (g t).im ≤
      ENNReal.ofReal Real.pi := by
    intro k
    have hlim : Filter.Tendsto (fun R : ℝ => ENNReal.ofReal (Real.pi + 4 * C / R)) Filter.atTop
        (nhds (ENNReal.ofReal Real.pi)) := by
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Filter.Tendsto (fun R : ℝ => 4 * C / R) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      simpa using h1.const_add Real.pi
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (max R₀ (k : ℝ))] with R hR
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans hR
    have hkR : (k : ℝ) ≤ R := (le_max_right _ _).trans hR
    have hle : -R ≤ R := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    refine (lintegral_mono_set (Set.Ioc_subset_Ioc (neg_le_neg hkR) hkR)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hcim.integrableOn_Ioc)
      (Filter.Eventually.of_forall fun t => hposim t), ← intervalIntegral.integral_of_le hle]
    exact ENNReal.ofReal_le_ofReal (hrect R hR0)
  have hU : ⋃ k : ℕ, Set.Ioc (-(k : ℝ)) k = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt |t|
    have h := abs_lt.1 hk
    exact Set.mem_iUnion.2 ⟨k, h.1, h.2.le⟩
  have hmono : Monotone fun k : ℕ => Set.Ioc (-(k : ℝ)) k := fun a b hab =>
    Set.Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.2 hab)) (Nat.cast_le.2 hab)
  rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le hfin

/-- The imaginary pairing of the form of a real symmetric matrix plus a diagonal. -/
private lemma cellMass_quad {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (d w : Site N → ℂ) :
    (star w ⬝ᵥ ((H.map (fun t => (t : ℂ)) + diagonal d) *ᵥ w)).im =
      ∑ i, (d i).im * ‖w i‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have h := congrFun (congrFun hH i) j
    rw [transpose_apply] at h
    simp [h]
  have h0 : (star w ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ w).im = 0 :=
    hHerm.im_star_dotProduct_mulVec_self w
  rw [add_mulVec, dotProduct_add, Complex.add_im, h0, zero_add, dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : star w i * (diagonal d *ᵥ w) i = d i * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [h1, Complex.im_mul_ofReal]

/-- The average over a shift of the potential on a set, §53.3: the Lebesgue integral of the
imaginary pairing with the constant of the set is at most `π`, by a positive regularizer and then
Fatou. -/
private lemma cellMass_shift {N : ℕ} [NeZero N] (V a : Site N → ℝ) (ha : ∀ x, 0 ≤ a x) (E : ℝ)
    {I : Finset (Site N)} (hI : I.Nonempty) :
    ∫⁻ s : ℝ, ENNReal.ofReal
        (cellIm (torusHam N fun z => V z + if z ∈ I then s else 0) a E I) ≤
      ENNReal.ofReal Real.pi := by
  set c : ℝ := (I.card : ℝ) with hc
  have hc0 : 0 < c := by
    rw [hc]
    exact_mod_cast Finset.card_pos.2 hI
  set φ : Site N → ℂ := fun x => if x ∈ I then ((Real.sqrt c : ℝ) : ℂ)⁻¹ else 0 with hφ
  have hφ1 : ∑ x, ‖φ x‖ ^ 2 = 1 := by
    have h1 : ∀ x, ‖φ x‖ ^ 2 = if x ∈ I then c⁻¹ else 0 := fun x => by
      simp only [hφ]
      split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hc0.le]
      · simp
    simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← hc]
    exact mul_inv_cancel₀ hc0.ne'
  set H₀ : Matrix (Site N) (Site N) ℂ := (torusHam N V).map (fun t => (t : ℂ)) with hH₀
  set d : ℝ → Site N → ℂ := fun δ x =>
    -(E : ℂ) - Complex.I * (a x : ℂ) - Complex.I * (δ : ℂ) with hd
  set D : ℝ → Matrix (Site N) (Site N) ℂ := fun s =>
    diagonal fun x => if x ∈ I then (s : ℂ) else 0 with hD
  -- the argument with the shift
  have harg : ∀ s : ℝ, scatArg (torusHam N fun z => V z + if z ∈ I then s else 0) a E 0 =
      H₀ + diagonal (d 0) + D s := by
    intro s
    ext i j
    simp only [scatArg, hH₀, hd, hD, torusHam, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq]
      push_cast
      split_ifs <;> push_cast <;> ring
    · simp only [diagonal_apply_ne _ hij, one_apply_ne hij, mul_zero, sub_zero, add_zero]
  set h : ℝ → ℝ → ℝ := fun δ s => (star φ ⬝ᵥ ((H₀ + diagonal (d δ) + D s)⁻¹ *ᵥ φ)).im with hh
  have hcell : ∀ s : ℝ, cellIm (torusHam N fun z => V z + if z ∈ I then s else 0) a E I =
      h 0 s := by
    intro s
    set F := scatResolvent (torusHam N fun z => V z + if z ∈ I then s else 0) a E 0 with hF
    have hFi : (H₀ + diagonal (d 0) + D s)⁻¹ = F := by
      rw [← harg, hF, scatResolvent_eq]
    have hmv : ∀ x, (F *ᵥ φ) x = (∑ y ∈ I, F x y) * ((Real.sqrt c : ℝ) : ℂ)⁻¹ := fun x => by
      simp only [mulVec, dotProduct, hφ, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_mul]
    have h1 : star φ ⬝ᵥ (F *ᵥ φ) = ((c⁻¹ : ℝ) : ℂ) * ∑ x ∈ I, ∑ y ∈ I, F x y := by
      have h2 : ∀ x, star (φ x) * (F *ᵥ φ) x =
          if x ∈ I then ((c⁻¹ : ℝ) : ℂ) * ∑ y ∈ I, F x y else 0 := fun x => by
        rw [hmv]
        simp only [hφ]
        split_ifs
        · have h3 : (((Real.sqrt c : ℝ) : ℂ))⁻¹ * (((Real.sqrt c : ℝ) : ℂ))⁻¹ =
              ((c⁻¹ : ℝ) : ℂ) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le, Complex.ofReal_inv]
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← h3]
          ring
        · rw [star_zero, zero_mul]
      rw [dotProduct, Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, h2 x],
        Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    simp only [hh]
    rw [hFi, h1, Complex.im_ofReal_mul, Complex.im_sum]
    unfold cellIm
    rw [← hF, ← hc]
    simp only [Complex.im_sum]
  -- the bound at a positive regularizer
  have hdis : ∀ δ : ℝ, 0 ≤ δ → ∀ w : Site N → ℂ,
      (star w ⬝ᵥ ((H₀ + diagonal (d δ)) *ᵥ w)).im ≤ -δ * ∑ x, ‖w x‖ ^ 2 := by
    intro δ _ w
    rw [hH₀, cellMass_quad (cellMass_symm V), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : (d δ i).im = -a i - δ := by
      simp [hd]
    rw [h1]
    linarith [ha i]
  have hpos : ∀ δ : ℝ, 0 < δ → ∫⁻ s : ℝ, ENNReal.ofReal (h δ s) ≤ ENNReal.ofReal Real.pi :=
    fun δ hδ => cellMass_poisson (H₀ + diagonal (d δ)) hδ (hdis δ hδ.le) I φ
      (fun x hx => by simp [hφ, hx]) hφ1
  -- continuity in the shift at a positive regularizer
  have hdet : ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, (H₀ + diagonal (d δ) + D s).det ≠ 0 := by
    intro δ hδ s h0
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : (star w ⬝ᵥ ((H₀ + diagonal (d δ) + D s) *ᵥ w)).im ≤ -δ * ∑ x, ‖w x‖ ^ 2 := by
      have e : H₀ + diagonal (d δ) + D s =
          H₀ + diagonal fun x => d δ x + if x ∈ I then (s : ℂ) else 0 := by
        rw [hD, add_assoc, diagonal_add]
      rw [e, hH₀, cellMass_quad (cellMass_symm V), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : (d δ i + if i ∈ I then (s : ℂ) else 0).im = -a i - δ := by
        split_ifs <;> simp [hd]
      rw [h2]
      linarith [ha i]
    rw [hw, dotProduct_zero, Complex.zero_im] at h1
    have h2 : 0 < ∑ x, ‖w x‖ ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hw0
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨x, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hx) 2⟩
    nlinarith
  have hcont : ∀ δ : ℝ, 0 < δ → Continuous (h δ) := by
    intro δ hδ
    have hM : Continuous fun s : ℝ => H₀ + diagonal (d δ) + D s := by
      refine continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun x => ?_))
      split_ifs
      exacts [Complex.continuous_ofReal, continuous_const]
    have hinv : Continuous fun s : ℝ => (H₀ + diagonal (d δ) + D s)⁻¹ := by
      refine continuous_iff_continuousAt.2 fun s => ?_
      refine ContinuousAt.comp ?_ hM.continuousAt
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet δ hδ s)
    exact Complex.continuous_im.comp (Continuous.dotProduct continuous_const
      (Continuous.matrix_mulVec hinv continuous_const))
  -- Fatou along `δ = 1/(k+1)`
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => by
    simp only [hδ]
    positivity
  have hδlim : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfatou : ∀ s : ℝ, ENNReal.ofReal (h 0 s) ≤
      Filter.liminf (fun k => ENNReal.ofReal (h (δ k) s)) Filter.atTop := by
    intro s
    by_cases h0 : (H₀ + diagonal (d 0) + D s).det = 0
    · have h1 : h 0 s = 0 := by
        simp only [hh]
        rw [nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero), zero_mulVec,
          dotProduct_zero, Complex.zero_im]
      rw [h1, ENNReal.ofReal_zero]
      exact zero_le
    · have hM : Continuous fun t : ℝ => H₀ + diagonal (d t) + D s := by
        refine (continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun x => ?_))).add
          continuous_const
        simp only [hd]
        exact continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
      have hinv : ContinuousAt (fun t : ℝ => (H₀ + diagonal (d t) + D s)⁻¹) 0 := by
        refine ContinuousAt.comp ?_ hM.continuousAt
        refine continuousAt_matrix_inv _ ?_
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ h0
      have hat : ContinuousAt (fun t : ℝ => h t s) 0 := by
        have h1 : ContinuousAt (fun t : ℝ => star φ ⬝ᵥ ((H₀ + diagonal (d t) + D s)⁻¹ *ᵥ φ)) 0 :=
          (Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id
            continuous_const)).continuousAt.comp hinv
        exact Complex.continuous_im.continuousAt.comp h1
      have hlim := ENNReal.tendsto_ofReal (hat.tendsto.comp hδlim)
      exact le_of_eq (Filter.Tendsto.liminf_eq hlim).symm
  have hmeas : ∀ k, Measurable fun s : ℝ => ENNReal.ofReal (h (δ k) s) := fun k =>
    ENNReal.measurable_ofReal.comp (hcont _ (hδ0 k)).measurable
  simp only [hcell]
  refine (lintegral_mono hfatou).trans ((lintegral_liminf_le hmeas).trans ?_)
  exact Filter.liminf_le_of_frequently_le'
    (Filter.Frequently.of_forall fun k => hpos _ (hδ0 k))

end Contour

/-! ### The Gaussian shift of a cell -/

/-- The integral of a product of functions of the coordinates is the product of the integrals. -/
private lemma cellMass_pi_prod {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (h : ι → ℝ → ℝ≥0∞) (hh : ∀ i, Measurable (h i)) :
    ∫⁻ g, ∏ i, h i (g i) ∂Measure.pi μ = ∏ i, ∫⁻ x, h i x ∂μ i := by
  classical
  have key : ∀ (s : Finset ι) (x : ι → ℝ),
      (∫⋯∫⁻_s, (fun g => ∏ i ∈ s, h i (g i)) ∂μ) x = ∏ i ∈ s, ∫⁻ t, h i t ∂μ i := by
    intro s
    induction s using Finset.induction with
    | empty => intro x; simp
    | insert j s hj ih =>
      intro x
      have hm : Measurable fun g : ι → ℝ => ∏ i ∈ insert j s, h i (g i) :=
        Finset.measurable_prod _ fun i _ => (hh i).comp (measurable_pi_apply i)
      have e : ∀ t, (∫⋯∫⁻_s, (fun g => ∏ i ∈ insert j s, h i (g i)) ∂μ)
          (Function.update x j t) = h j t * ∏ i ∈ s, ∫⁻ t, h i t ∂μ i := by
        intro t
        rw [← ih (Function.update x j t)]
        unfold lmarginal
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun y => ?_
          dsimp only
          rw [Finset.prod_insert hj]
          congr 1
          simp [Function.updateFinset, hj]
        · exact (Finset.measurable_prod _ fun i _ =>
            (hh i).comp (measurable_pi_apply i)).comp measurable_updateFinset
      rw [lmarginal_insert _ hm hj, Finset.prod_insert hj]
      simp only [e]
      rw [lintegral_mul_const _ (hh j)]
  have h1 := key Finset.univ (fun _ => 0)
  rwa [lmarginal_univ] at h1

/-- The product of standard Gaussian laws has the product of the Gaussian densities. -/
private lemma cellMass_density {ι : Type*} [Fintype ι] :
    (Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1) =
      volume.withDensity fun g : ι → ℝ => ∏ i, ProbabilityTheory.gaussianPDF 0 1 (g i) := by
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have e : ∀ g : ι → ℝ, (Set.univ.pi s).indicator
      (fun g => ∏ i, ProbabilityTheory.gaussianPDF 0 1 (g i)) g =
      ∏ i, (s i).indicator (ProbabilityTheory.gaussianPDF 0 1) (g i) := by
    intro g
    by_cases h : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (h i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem h]
      rw [Set.mem_univ_pi, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp only [e]
  rw [volume_pi, cellMass_pi_prod (fun _ => volume) _ fun i =>
    (ProbabilityTheory.measurable_gaussianPDF 0 1).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs i)]

/-- The density of the Gaussian field along the constant of a set is at most `√(|I|/(2π))` times its
integral along this line. -/
private lemma cellMass_line_density {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset ι}
    (hI : I.Nonempty) (φ : ι → ℝ) (hφ : ∀ i, φ i = if i ∈ I then 1 else 0) (h : ι → ℝ) (t : ℝ) :
    ∏ i, ProbabilityTheory.gaussianPDF 0 1 ((h + t • φ) i) ≤
      ENNReal.ofReal (Real.sqrt (I.card / (2 * Real.pi))) *
        ∫⁻ s : ℝ, ∏ i, ProbabilityTheory.gaussianPDF 0 1 ((h + s • φ) i) := by
  set k : ℝ := (I.card : ℝ) with hk
  have hk0 : 0 < k := by
    rw [hk]
    exact_mod_cast Finset.card_pos.2 hI
  set A : ℝ := ∏ _i : ι, (Real.sqrt (2 * Real.pi))⁻¹ with hA
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun _ _ => by positivity
  set S : ℝ := ∑ i, h i * φ i with hS
  set Q : ℝ := (∑ i, h i ^ 2) - S ^ 2 / k with hQ
  set P : ℝ := A * Real.exp (-Q / 2) with hP
  have hP0 : 0 ≤ P := mul_nonneg hA0 (Real.exp_pos _).le
  have hφ2 : ∑ i, φ i ^ 2 = k := by
    have e : ∀ i, φ i ^ 2 = if i ∈ I then (1 : ℝ) else 0 := fun i => by
      rw [hφ]
      split_ifs <;> norm_num
    simp only [e, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← hk]
  have hprod : ∀ s : ℝ, ∏ i, ProbabilityTheory.gaussianPDF 0 1 ((h + s • φ) i) =
      ENNReal.ofReal (P * Real.exp (-(k / 2) * (s + S / k) ^ 2)) := by
    intro s
    have h1 : ∀ i, ProbabilityTheory.gaussianPDF 0 1 ((h + s • φ) i) = ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((h i + s * φ i) ^ 2 / 2))) := fun i => by
      rw [ProbabilityTheory.gaussianPDF_def]
      dsimp only
      rw [ProbabilityTheory.gaussianPDFReal_def]
      dsimp only
      rw [NNReal.coe_one, mul_one, sub_zero, mul_one, neg_div, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    have h2 : ∑ i, -((h i + s * φ i) ^ 2 / 2) = -Q / 2 + -(k / 2) * (s + S / k) ^ 2 := by
      have h3 : ∑ i, (h i + s * φ i) ^ 2 = (∑ i, h i ^ 2) + 2 * s * S + s ^ 2 * k := by
        rw [← hφ2, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, h3, hQ]
      field_simp
      ring
    rw [Finset.prod_congr rfl fun i _ => h1 i, ← ENNReal.ofReal_prod_of_nonneg fun i _ =>
      mul_nonneg (by positivity) (Real.exp_pos _).le, Finset.prod_mul_distrib,
      ← Real.exp_sum, h2, Real.exp_add, hP, hA, mul_assoc]
  have hint : ∫⁻ s : ℝ, ∏ i, ProbabilityTheory.gaussianPDF 0 1 ((h + s • φ) i) =
      ENNReal.ofReal (P * Real.sqrt (Real.pi / (k / 2))) := by
    simp only [hprod]
    have hi : Integrable fun s : ℝ => P * Real.exp (-(k / 2) * (s + S / k) ^ 2) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < k / 2)).comp_add_right (S / k)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun s =>
      mul_nonneg hP0 (Real.exp_pos _).le), integral_const_mul,
      integral_add_right_eq_self (fun s => Real.exp (-(k / 2) * s ^ 2)) (S / k), integral_gaussian]
  rw [hprod, hint, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.sqrt (k / (2 * Real.pi)) * Real.sqrt (Real.pi / (k / 2)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h2 : k / (2 * Real.pi) * (Real.pi / (k / 2)) = 1 := by
      field_simp
    rw [h2, Real.sqrt_one]
  calc P * Real.exp (-(k / 2) * (t + S / k) ^ 2) ≤ P * 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_) hP0
        have : 0 ≤ k / 2 * (t + S / k) ^ 2 := by positivity
        linarith
    _ = Real.sqrt (k / (2 * Real.pi)) * (P * Real.sqrt (Real.pi / (k / 2))) := by
        rw [mul_one, mul_left_comm, h1, mul_one]

/-- Fubini along a line: a density that is bounded along the lines of direction `φ` by its integral
over the line, and a function with bounded line integrals. The coordinates are changed by a shear of
determinant one. -/
private lemma cellMass_line {ι : Type*} [Fintype ι] (φ : ι → ℝ) (i₀ : ι)
    (h₀ : φ i₀ = 1) {ρ f : (ι → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) (hf : Measurable f) {c₁ c₂ : ℝ≥0∞}
    (h1 : ∀ (h : ι → ℝ) (t : ℝ), ρ (h + t • φ) ≤ c₁ * ∫⁻ s : ℝ, ρ (h + s • φ))
    (h2 : ∀ h : ι → ℝ, ∫⁻ t : ℝ, f (h + t • φ) ≤ c₂) (hmass : ∫⁻ g, ρ g = 1) :
    ∫⁻ g, ρ g * f g ≤ c₁ * c₂ := by
  classical
  set M : Matrix ι ι ℝ := 1 + Matrix.replicateCol Unit (φ - Pi.single i₀ (1 : ℝ)) *
    Matrix.replicateRow Unit (Pi.single i₀ (1 : ℝ)) with hM
  have hdet : M.det = 1 := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow, single_one_dotProduct,
      Pi.sub_apply, h₀, Pi.single_eq_same, sub_self, add_zero]
  set L : (ι → ℝ) → ι → ℝ := fun g => g + g i₀ • (φ - Pi.single i₀ 1) with hL
  have hLM : ∀ g, Matrix.toLin' M g = L g := by
    intro g
    funext i
    have h3 : (Matrix.replicateRow Unit (Pi.single i₀ (1 : ℝ))).mulVec g = fun _ => g i₀ := by
      funext u
      exact single_one_dotProduct i₀ g
    rw [Matrix.toLin'_apply, hM, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h3]
    simp [hL, Matrix.mulVec, dotProduct, mul_comm]
  have hLm : Measurable L :=
    measurable_id.add ((measurable_pi_apply i₀).smul_const (φ - Pi.single i₀ 1))
  have hmp : MeasurePreserving L volume volume := by
    refine ⟨hLm, ?_⟩
    have h3 : L = Matrix.toLin' M := funext fun g => (hLM g).symm
    rw [h3, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero), hdet,
      inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  have hLu : ∀ (x : ι → ℝ) (t : ℝ), L (Function.update x i₀ t) =
      Function.update x i₀ 0 + t • φ := by
    intro x t
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [hL, h₀]
    · simp [hL, hi]
  have key : ∀ G : (ι → ℝ) → ℝ≥0∞, Measurable G → ∫⁻ g, G g =
      (∫⋯∫⁻_Finset.univ.erase i₀,
        (fun x => ∫⁻ t : ℝ, G (Function.update x i₀ t)) ∂fun _ => volume) 0 := by
    intro G hG
    rw [← lmarginal_erase' G hG (Finset.mem_univ i₀), lmarginal_univ]
    rfl
  have hρL : Measurable fun g => ρ (L g) := hρ.comp hLm
  have hfL : Measurable fun g => f (L g) := hf.comp hLm
  have hQm : Measurable fun x : ι → ℝ => ∫⁻ s : ℝ, ρ (L (Function.update x i₀ s)) :=
    Measurable.lintegral_prod_right'
      (f := fun p : (ι → ℝ) × ℝ => ρ (L (Function.update p.1 i₀ p.2))) (hρL.comp measurable_update')
  have hQ1 : (∫⋯∫⁻_Finset.univ.erase i₀,
      (fun x => ∫⁻ s : ℝ, ρ (L (Function.update x i₀ s))) ∂fun _ => volume) 0 = 1 := by
    rw [← key _ hρL, hmp.lintegral_comp hρ, hmass]
  have hb : ∀ x : ι → ℝ, ∫⁻ t : ℝ, ρ (L (Function.update x i₀ t)) * f (L (Function.update x i₀ t))
      ≤ c₁ * c₂ * ∫⁻ s : ℝ, ρ (L (Function.update x i₀ s)) := by
    intro x
    simp only [hLu]
    set z := Function.update x i₀ 0 with hz
    set Q := ∫⁻ s : ℝ, ρ (z + s • φ) with hQ
    have hmf : Measurable fun t : ℝ => f (z + t • φ) :=
      hf.comp (measurable_const.add (measurable_id.smul_const φ))
    calc ∫⁻ t : ℝ, ρ (z + t • φ) * f (z + t • φ)
        ≤ ∫⁻ t : ℝ, c₁ * Q * f (z + t • φ) := lintegral_mono fun t => mul_le_mul_left (h1 z t) _
      _ = c₁ * Q * ∫⁻ t : ℝ, f (z + t • φ) := lintegral_const_mul _ hmf
      _ ≤ c₁ * Q * c₂ := mul_le_mul_right (h2 z) _
      _ = c₁ * c₂ * Q := by ring
  have h3 : ∫⁻ g, ρ g * f g = ∫⁻ g, ρ (L g) * f (L g) :=
    (hmp.lintegral_comp (f := fun g => ρ g * f g) (hρ.mul hf)).symm
  rw [h3, key (fun g => ρ (L g) * f (L g)) (hρL.mul hfL)]
  refine (lmarginal_mono hb 0).trans (le_of_eq ?_)
  have h4 : (∫⋯∫⁻_Finset.univ.erase i₀,
      (fun x => c₁ * c₂ * ∫⁻ s : ℝ, ρ (L (Function.update x i₀ s))) ∂fun _ => volume) 0 =
      c₁ * c₂ * (∫⋯∫⁻_Finset.univ.erase i₀,
        (fun x => ∫⁻ s : ℝ, ρ (L (Function.update x i₀ s))) ∂fun _ => volume) 0 := by
    unfold lmarginal
    exact lintegral_const_mul _ (hQm.comp measurable_updateFinset)
  rw [h4, hQ1, mul_one]

/-- The entries of the resolvent give a measurable `cellIm` of measurable data. -/
private lemma cellMass_meas {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] (E : ℝ)
    (I : Finset (Site N)) {X a : α → Site N → ℝ} (hX : Measurable X) (ha : Measurable a) :
    Measurable fun w => cellIm (torusHam N (X w)) (a w) E I := by
  have h1 : ∀ x y : Site N,
      Measurable fun w => (scatResolvent (torusHam N (X w)) (a w) E 0 x y).im := by
    intro x y
    have h0 := ((scat_meas E 0).1 x y).comp (hX.prodMk ha)
    have h2 := Complex.measurable_im.comp h0
    exact h2
  simp only [cellIm]
  exact (Finset.measurable_sum I fun x _ => Finset.measurable_sum I fun y _ => h1 x y).const_mul _

/-- The average over the scalar Gaussian shift of a whole cell, §53.3: the
Lebesgue integral over the shift is at most `π`, and the density of the normalized shift is at most
`√(M|I|/(2π))`. The potential on a set `S ⊇ I` is Gaussian of variance `1/M`, and all other data are
fixed. -/
theorem cell_gauss {N : ℕ} [NeZero N] {M : ℝ} (hM : 0 < M) (E : ℝ) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (V : Site N → ℝ) {I S : Finset (Site N)} (hI : I.Nonempty) (hS : I ⊆ S) :
    ∫⁻ g, ENNReal.ofReal (cellIm (torusHam N fun z => if z ∈ S then g z / Real.sqrt M else V z)
      a E I) ∂(Measure.pi fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * Real.sqrt (I.card * M)) := by
  set W : (Site N → ℝ) → Site N → ℝ := fun g z => if z ∈ S then g z / Real.sqrt M else V z with hW
  change ∫⁻ g, ENNReal.ofReal (cellIm (torusHam N (W g)) a E I)
    ∂(Measure.pi fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) ≤ _
  set f : (Site N → ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (cellIm (torusHam N (W g)) a E I)
    with hfd
  set ρ : (Site N → ℝ) → ℝ≥0∞ := fun g => ∏ i, ProbabilityTheory.gaussianPDF 0 1 (g i) with hρd
  set φ : Site N → ℝ := fun i => if i ∈ I then 1 else 0 with hφ
  have hWm : Measurable W := by
    refine Measurable.of_eval fun z => ?_
    simp only [hW]
    split_ifs
    exacts [(measurable_pi_apply z).div_const _, measurable_const]
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (cellMass_meas E I hWm measurable_const)
  have hρ : Measurable ρ := Finset.measurable_prod _ fun i _ =>
    (ProbabilityTheory.measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  have hd : (Measure.pi fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) =
      volume.withDensity ρ := cellMass_density
  have hmass : ∫⁻ g, ρ g = 1 := by
    have h1 : (volume.withDensity ρ) Set.univ = 1 := by
      rw [← hd]
      exact measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  obtain ⟨i₀, hi₀⟩ := hI
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have h2 : ∀ h : Site N → ℝ, ∫⁻ t : ℝ, f (h + t • φ) ≤
      ENNReal.ofReal (Real.sqrt M * Real.pi) := by
    intro h
    set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal
      (cellIm (torusHam N fun z => W h z + if z ∈ I then s else 0) a E I) with hF
    have hFm : Measurable F := by
      refine ENNReal.measurable_ofReal.comp (cellMass_meas E I ?_ measurable_const)
      refine Measurable.of_eval fun z => ?_
      refine measurable_const.add ?_
      split_ifs
      exacts [measurable_id, measurable_const]
    have e : ∀ t : ℝ, f (h + t • φ) = F (t * (Real.sqrt M)⁻¹) := by
      intro t
      have h3 : W (h + t • φ) = fun z => W h z + if z ∈ I then t * (Real.sqrt M)⁻¹ else 0 := by
        funext z
        simp only [hW, hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hz : z ∈ I
        · simp only [hz, hS hz, ite_true]
          ring
        · simp only [hz, ite_false, mul_zero, add_zero]
      simp only [hfd, hF, h3]
    have h4 : ∫⁻ t : ℝ, F (t * (Real.sqrt M)⁻¹) = ENNReal.ofReal (Real.sqrt M) * ∫⁻ s, F s := by
      rw [← lintegral_map hFm (measurable_mul_const _), Real.map_volume_mul_right
        (inv_ne_zero hsM.ne'), inv_inv, abs_of_pos hsM, lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_congr e, h4, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_right (cellMass_shift (W h) a ha E ⟨i₀, hi₀⟩) _
  have h5 := cellMass_line φ i₀ (by simp [hφ, hi₀]) hρ hf
    (c₁ := ENNReal.ofReal (Real.sqrt (I.card / (2 * Real.pi))))
    (fun h t => cellMass_line_density ⟨i₀, hi₀⟩ φ (fun _ => rfl) h t) h2 hmass
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  refine h5.trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have h6 : Real.sqrt (I.card / (2 * Real.pi)) * Real.pi ≤ 2 * Real.sqrt I.card := by
    have h7 : Real.sqrt (I.card / (2 * Real.pi)) * Real.pi =
        Real.sqrt (I.card * (Real.pi / 2)) := by
      have h8 : (I.card : ℝ) * (Real.pi / 2) = I.card / (2 * Real.pi) * Real.pi ^ 2 := by
        field_simp
      rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]
    rw [h7]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hk]
    nlinarith [Real.pi_lt_four]
  rw [Real.sqrt_mul hk]
  refine (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg M)).trans_eq (by ring))

/-! ### The average over a tile law -/

/-- The same average over a tile law, for a cell that meets at most four tiles. -/
theorem cell_average {P m : ℕ} [NeZero P] [NeZero m] {s : TileScale} {t : Tile P 1}
    {ν : Measure ℝ} (ht : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {I : Finset (Site (P * m * 1))} (hI : I.Nonempty)
    {J : Finset (Site m)} (hJ : J.card ≤ 4) (hIJ : ∀ x ∈ I, tileOf P 1 m x ∈ J) :
    ∫⁻ w, ENNReal.ofReal (cellIm (startHam s t m w) (atCentres P 1 m (startStr s w)) s.E I)
      ∂startLaw s t ν m ≤ ENNReal.ofReal (12 * Real.sqrt (I.card * s.M)) := by
  set str : (Site m → Fin 3) → Site m → ℝ := fun z c =>
    if z c = 1 then s.p else if z c = 2 then s.σ' else 0 with hstr
  have hstr0 : ∀ z c, 0 ≤ str z c := fun z c => by
    simp only [hstr]
    split_ifs
    exacts [ht.p_pos.le, ht.late_nonneg.2, le_rfl]
  have hat : ∀ (z : Site m → Fin 3) (x : Site (P * m * 1)), 0 ≤ atCentres P 1 m (str z) x := by
    intro z x
    unfold atCentres
    split_ifs
    exacts [hstr0 _ _, le_rfl]
  set f : (Site m → Fin 3) × (Site m → TileField (P * 1)) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (cellIm (torusHam (P * m * 1) (gluePot P 1 m s.M w.2))
      (atCentres P 1 m (str w.1)) s.E I) with hfd
  have hglue : Measurable fun w : (Site m → Fin 3) × (Site m → TileField (P * 1)) =>
      gluePot P 1 m s.M w.2 := by
    refine Measurable.of_eval fun x => ?_
    exact ((measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp measurable_snd)).div_const _
  have hcentres : Measurable fun w : (Site m → Fin 3) × (Site m → TileField (P * 1)) =>
      atCentres P 1 m (str w.1) := by
    refine Measurable.of_eval fun x => ?_
    unfold atCentres
    split_ifs
    · exact (Measurable.of_discrete (f := fun i : Fin 3 =>
        if i = 1 then s.p else if i = 2 then s.σ' else 0)).comp
          ((measurable_pi_apply _).comp measurable_fst)
    · exact measurable_const
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (cellMass_meas s.E I hglue hcentres)
  have h := tile_average ht hp hν hR J hJ hf
    (K := ENNReal.ofReal (2 * Real.sqrt (I.card * s.M))) ?_
  · have e1 : ∀ w : Site m → t.Sample, ENNReal.ofReal (cellIm (startHam s t m w)
        (atCentres P 1 m (startStr s w)) s.E I) = f (fun c => (w c).1, fun c => (w c).2.2) := by
      intro w
      have hH : startHam s t m w =
          torusHam (P * m * 1) (gluePot P 1 m s.M fun c => (w c).2.2) := by
        simp only [startHam]
      have hA : startStr s w = str fun c => (w c).1 := by
        funext c
        simp only [startStr, hstr]
      simp only [hfd, hH, hA]
    rw [lintegral_congr e1]
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · intro z x
    set S : Finset (Site (P * m * 1)) := Finset.univ.filter fun y => tileOf P 1 m y ∈ J with hS
    have hIS : I ⊆ S := fun y hy => by
      rw [hS]
      simpa using hIJ y hy
    set V : Site (P * m * 1) → ℝ := fun y =>
      x (tileOf P 1 m y) (tilePos P 1 m y) / Real.sqrt s.M with hV
    have h2 := cell_gauss ht.M_pos s.E (a := atCentres P 1 m (str z)) (hat z) V hI hIS
    have hm : Measurable fun g : Site (P * m * 1) → ℝ => ENNReal.ofReal (cellIm
        (torusHam (P * m * 1) fun y => if y ∈ S then g y / Real.sqrt s.M else V y)
        (atCentres P 1 m (str z)) s.E I) := by
      refine ENNReal.measurable_ofReal.comp (cellMass_meas s.E I ?_ measurable_const)
      refine Measurable.of_eval fun y => ?_
      split_ifs
      exacts [(measurable_pi_apply y).div_const _, measurable_const]
    have h3 := (gauss_tiles P m).lintegral_comp hm
    rw [← h3] at h2
    have e2 : ∀ g : Site m → TileField (P * 1),
        gluePot P 1 m s.M (fun c => if c ∈ J then g c else x c) = fun y =>
          if y ∈ S then g (tileOf P 1 m y) (tilePos P 1 m y) / Real.sqrt s.M else V y := by
      intro g
      funext y
      unfold gluePot
      by_cases h4 : tileOf P 1 m y ∈ J <;> simp [hS, hV, h4]
    refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) h2
    simp only [hfd]
    rw [e2 g]

end AndersonEdge.Incoming
