module

public import Anderson2D.Model.Finite
public import Anderson2D.Ward
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Restriction to a periodic square

The side-`L` periodic square centred at a host site, the rows where its hopping differs from the
host hopping, the center-row condition of (48.5) [win:physical], the restriction bound of
Section 35.2 with given row data ((35.6) [pr:row]), and the atom bound (48.7) [win:atom].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace Anderson2D

/-- The side-`L` periodic square centered at the host site `x` (offsets `valMinAbs`). -/
def restriction_site {L l : ℕ} [NeZero L] [NeZero l] (x : Site l) (i : Site L) : Site l :=
  x + (((ZMod.valMinAbs i.1 : ℤ) : ZMod l), ((ZMod.valMinAbs i.2 : ℤ) : ZMod l))

open Classical in
/-- The inner boundary: the rows where the periodic hopping differs from the host hopping. -/
def restriction_boundary (L l : ℕ) [NeZero L] [NeZero l] (x : Site l) : Finset (Site L) :=
  Finset.univ.filter fun i => ∃ j : Site L,
    hopping L i j ≠ hopping l (restriction_site x i) (restriction_site x j)

/-- The center row of (48.5) [win:physical] at energy `u`, time `ζ`, length `ℓ`, parameter `K`
and constant `C_k` (`k = 10`), on the periodic side-`L` square with potential `ω'`. -/
def restriction_rowGood (L : ℕ) [NeZero L] (M u ζ ℓ K Ck : ℝ) (ω' : Site L → ℝ) : Prop :=
  ∃ (f : Site L → ℂ) (F : Matrix (Site L) (Site L) ℂ),
    (hamiltonian M ω' - (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) -
        (ζ : ℂ) • Matrix.diagonal f) * F = 1 ∧
    (∀ a, f a = F a a) ∧ (∀ a, 0 < (f a).im) ∧
    (∀ a, ‖f a‖ + ((f a).im)⁻¹ ≤ ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ)) ∧
    ∑ a, ((torusDist (0 : Site L) a : ℝ) / ℓ) ^ 40 * ‖F 0 a‖ ^ 4 ≤
      Ck * ((f 0).im) ^ 2 / (K * ζ)

/-! ### The square and its boundary -/

/-- The hopping row at `y` applied to `g` is the sum over the four directed steps. -/
private theorem hopping_sum_mul {n : ℕ} [NeZero n] (g : Site n → ℂ) (y : Site n) :
    ∑ j, hopping n y j * g j =
      g (y + (1, 0)) + g (y - (1, 0)) + g (y + (0, 1)) + g (y - (0, 1)) := by
  simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Hamiltonian applied to `g` at `y`: the four steps and the potential term. -/
private theorem hamiltonian_mulVec_apply {n : ℕ} [NeZero n] (M : ℝ) (ω : Site n → ℝ)
    (g : Site n → ℂ) (y : Site n) :
    (hamiltonian M ω *ᵥ g) y =
      (g (y + (1, 0)) + g (y - (1, 0)) + g (y + (0, 1)) + g (y - (0, 1))) +
        ((ω y / Real.sqrt M : ℝ) : ℂ) * g y := by
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  congr 1
  exact hopping_sum_mul g y

/-- The hopping entries as natural numbers: the number of directed steps from `y` to `j`. -/
def restriction_hopN (n : ℕ) [NeZero n] (y j : Site n) : ℕ :=
  (if j = y + (1, 0) then 1 else 0) + (if j = y - (1, 0) then 1 else 0) +
    (if j = y + (0, 1) then 1 else 0) + (if j = y - (0, 1) then 1 else 0)

private theorem hopping_eq_restriction_hopN {n : ℕ} [NeZero n] (y j : Site n) :
    hopping n y j = ((restriction_hopN n y j : ℕ) : ℂ) := by
  simp only [hopping, restriction_hopN, Matrix.of_apply]
  push_cast
  rfl

private theorem sum_restriction_hopN {n : ℕ} [NeZero n] (y : Site n) :
    ∑ j, restriction_hopN n y j = 4 := by
  simp only [restriction_hopN, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Distinct offsets of absolute value below `l/2` give distinct sites. -/
private theorem restriction_site_injective {L l : ℕ} [NeZero L] [NeZero l] (hLl : L ≤ l)
    (x : Site l) : Function.Injective (restriction_site (L := L) x) := by
  have key : ∀ a b : ZMod L, ((a.valMinAbs : ℤ) : ZMod l) = ((b.valMinAbs : ℤ) : ZMod l) →
      a = b := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have ha := a.valMinAbs_mem_Ioc
    have hb := b.valMinAbs_mem_Ioc
    simp only [Set.mem_Ioc] at ha hb
    have h0 : b.valMinAbs - a.valMinAbs = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hab ?_
      rw [abs_lt]
      constructor <;> omega
    exact ZMod.valMinAbs_inj.1 (by omega)
  intro i j h
  simp only [restriction_site, add_right_inj, Prod.mk.injEq] at h
  exact Prod.ext (key _ _ h.1) (key _ _ h.2)

private theorem restriction_site_zero {L l : ℕ} [NeZero L] [NeZero l] (x : Site l) :
    restriction_site (L := L) x 0 = x := by
  simp [restriction_site]

private theorem valMinAbs_add_one' {L : ℕ} [NeZero L] (a : ZMod L)
    (h : (a.valMinAbs + 1) * 2 ≤ L) : (a + 1).valMinAbs = a.valMinAbs + 1 := by
  have ha := a.valMinAbs_mem_Ioc
  simp only [Set.mem_Ioc] at ha
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, ?_, h⟩
  omega

private theorem valMinAbs_sub_one' {L : ℕ} [NeZero L] (a : ZMod L)
    (h : -(L : ℤ) < (a.valMinAbs - 1) * 2) : (a - 1).valMinAbs = a.valMinAbs - 1 := by
  have ha := a.valMinAbs_mem_Ioc
  simp only [Set.mem_Ioc] at ha
  rw [ZMod.valMinAbs_spec]
  refine ⟨by push_cast [ZMod.coe_valMinAbs]; rfl, h, ?_⟩
  omega

/-- A row whose offsets stay away from the wrap is not on the inner boundary. -/
private theorem not_mem_restriction_boundary {L l : ℕ} [NeZero L] [NeZero l] (hLl : L ≤ l)
    (x : Site l) (a : Site L)
    (h1 : (a.1.valMinAbs + 1) * 2 ≤ L) (h1' : -(L : ℤ) < (a.1.valMinAbs - 1) * 2)
    (h2 : (a.2.valMinAbs + 1) * 2 ≤ L) (h2' : -(L : ℤ) < (a.2.valMinAbs - 1) * 2) :
    a ∉ restriction_boundary L l x := by
  have e1 : restriction_site x (a + (1, 0)) = restriction_site x a + (1, 0) := by
    simp only [restriction_site, Prod.fst_add, Prod.snd_add, add_zero, valMinAbs_add_one' _ h1]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have e2 : restriction_site x (a - (1, 0)) = restriction_site x a - (1, 0) := by
    simp only [restriction_site, Prod.fst_sub, Prod.snd_sub, sub_zero,
      valMinAbs_sub_one' _ h1']
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  have e3 : restriction_site x (a + (0, 1)) = restriction_site x a + (0, 1) := by
    simp only [restriction_site, Prod.fst_add, Prod.snd_add, add_zero, valMinAbs_add_one' _ h2]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  have e4 : restriction_site x (a - (0, 1)) = restriction_site x a - (0, 1) := by
    simp only [restriction_site, Prod.fst_sub, Prod.snd_sub, sub_zero,
      valMinAbs_sub_one' _ h2']
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
      push_cast <;> ring
  have hs := restriction_site_injective hLl x
  simp only [restriction_boundary, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_not]
  intro j
  simp only [hopping, Matrix.of_apply, ← e1, ← e2, ← e3, ← e4, hs.eq_iff]

/-- The offset of a coordinate is at most its cyclic distance from `0`. -/
private theorem natAbs_valMinAbs_le_cyclicDist {L : ℕ} [NeZero L] (a : ZMod L) :
    a.valMinAbs.natAbs ≤ cyclicDist 0 a := by
  have h1 : a.valMinAbs.natAbs ≤ a.val := by
    rw [ZMod.valMinAbs_natAbs_eq_min]; exact min_le_left _ _
  have h2 : a.valMinAbs.natAbs ≤ (-a).val := by
    rw [← ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min]; exact min_le_left _ _
  simp only [cyclicDist, zero_sub, sub_zero]
  exact le_min h2 h1

/-- Rows of the inner boundary are at max distance at least `L/2 - 1` from the center. -/
private theorem restriction_boundary_dist {L l : ℕ} [NeZero L] [NeZero l] (hLl : L ≤ l)
    (x : Site l) {a : Site L} (ha : a ∈ restriction_boundary L l x) :
    (L : ℝ) ≤ 2 * (torusDist (0 : Site L) a : ℝ) + 2 := by
  by_contra hlt
  have hlt' : 2 * torusDist (0 : Site L) a + 2 < L := by exact_mod_cast not_le.1 hlt
  have d1 : a.1.valMinAbs.natAbs ≤ torusDist (0 : Site L) a :=
    (natAbs_valMinAbs_le_cyclicDist a.1).trans (le_max_left _ _)
  have d2 : a.2.valMinAbs.natAbs ≤ torusDist (0 : Site L) a :=
    (natAbs_valMinAbs_le_cyclicDist a.2).trans (le_max_right _ _)
  refine not_mem_restriction_boundary hLl x a ?_ ?_ ?_ ?_ ha <;> omega

/-- A row off the inner boundary has the same four-step sum on the square and on the host. -/
private theorem restriction_row_eq {L l : ℕ} [NeZero L] [NeZero l] (hLl : L ≤ l)
    (x : Site l) (ψ : Site l → ℂ) {a : Site L} (ha : a ∉ restriction_boundary L l x) :
    ∑ j, hopping L a j * ψ (restriction_site x j) =
      ∑ y, hopping l (restriction_site x a) y * ψ y := by
  classical
  set s := restriction_site (L := L) x
  have hs : Function.Injective s := restriction_site_injective hLl x
  have hrow : ∀ j, hopping L a j = hopping l (s a) (s j) := by
    simpa [restriction_boundary] using ha
  have hrowN : ∀ j, restriction_hopN L a j = restriction_hopN l (s a) (s j) := fun j => by
    have := hrow j
    rw [hopping_eq_restriction_hopN, hopping_eq_restriction_hopN] at this
    exact_mod_cast this
  set T := Finset.univ.image s
  have hT : ∀ g : Site l → ℂ, ∑ y ∈ T, g y = ∑ j, g (s j) := fun g =>
    Finset.sum_image fun i _ j _ h => hs h
  have hTN : ∑ y ∈ T, restriction_hopN l (s a) y = 4 := by
    rw [Finset.sum_image fun i _ j _ h => hs h]
    simp_rw [← hrowN]
    exact sum_restriction_hopN a
  have hcompl : ∀ y ∈ Tᶜ, restriction_hopN l (s a) y = 0 := by
    have h4 := sum_restriction_hopN (s a)
    rw [← Finset.sum_add_sum_compl T, hTN] at h4
    exact Finset.sum_eq_zero_iff.1 (by omega)
  rw [← Finset.sum_add_sum_compl T, hT]
  have h0 : ∑ y ∈ Tᶜ, hopping l (s a) y * ψ y = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [hopping_eq_restriction_hopN, hcompl y hy]; simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [hrow j]

/-- The inner boundary has at most `L²` rows. -/
private theorem restriction_boundary_card_le {L l : ℕ} [NeZero L] [NeZero l] (x : Site l) :
    ((restriction_boundary L l x).card : ℝ) ≤ (L : ℝ) ^ 2 := by
  have h := Finset.card_le_univ (restriction_boundary L l x)
  rw [Fintype.card_prod, ZMod.card] at h
  rw [sq]
  exact_mod_cast h

/-! ### Norm estimates -/

/-- Composition with an injective map does not increase the squared norm. -/
private theorem sum_comp_le_one {L l : ℕ} [NeZero L] [NeZero l] {ψ : Site l → ℂ}
    (hnorm : ∑ y, ‖ψ y‖ ^ 2 = 1) {g : Site L → Site l} (hg : Function.Injective g)
    (S : Finset (Site L)) : ∑ a ∈ S, ‖ψ (g a)‖ ^ 2 ≤ 1 := by
  classical
  calc ∑ a ∈ S, ‖ψ (g a)‖ ^ 2 ≤ ∑ a, ‖ψ (g a)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = ∑ y ∈ Finset.univ.image g, ‖ψ y‖ ^ 2 :=
        (Finset.sum_image (f := fun y => ‖ψ y‖ ^ 2) fun i _ j _ h => hg h).symm
    _ ≤ ∑ y, ‖ψ y‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = 1 := hnorm

/-- Cauchy–Schwarz for a finite sum of complex products. -/
private theorem norm_sum_mul_le {ι : Type*} (S : Finset ι) (p q : ι → ℂ) :
    ‖∑ a ∈ S, p a * q a‖ ≤
      Real.sqrt (∑ a ∈ S, ‖p a‖ ^ 2) * Real.sqrt (∑ a ∈ S, ‖q a‖ ^ 2) := by
  calc ‖∑ a ∈ S, p a * q a‖ ≤ ∑ a ∈ S, ‖p a‖ * ‖q a‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        simp only [norm_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt S _ _

/-- `(a₁ + ⋯ + a₈)² ≤ 8 (a₁² + ⋯ + a₈²)`. -/
private theorem sq_sum_eight_le (a b c d e f g h : ℝ) :
    (a + b + c + d + e + f + g + h) ^ 2 ≤
      8 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (a - f), sq_nonneg (a - g), sq_nonneg (a - h), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (b - f), sq_nonneg (b - g),
    sq_nonneg (b - h), sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (c - f),
    sq_nonneg (c - g), sq_nonneg (c - h), sq_nonneg (d - e), sq_nonneg (d - f),
    sq_nonneg (d - g), sq_nonneg (d - h), sq_nonneg (e - f), sq_nonneg (e - g),
    sq_nonneg (e - h), sq_nonneg (f - g), sq_nonneg (f - h), sq_nonneg (g - h)]

/-! ### The restriction bound -/

/-- Restriction identity of Section 35.2 [sec:projection] with given row data ((35.6) [pr:row]):
a unit eigenvector of the host at `v` has `|ψ x| ≤ ‖F_{0·}‖ (|v-u| + ζ max |f|) + 8 ‖F_{0,∂}‖`. -/
theorem restriction_row_bound {L l : ℕ} [NeZero L] [NeZero l] (hLl : L ≤ l) (M : ℝ)
    (ω : Site l → ℝ) (x : Site l) {u ζ v fmax : ℝ} (hζ : 0 ≤ ζ) {f : Site L → ℂ}
    (hfmax : ∀ a, ‖f a‖ ≤ fmax) {F : Matrix (Site L) (Site L) ℂ}
    (hF : (hamiltonian M (ω ∘ restriction_site x) - (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) -
        (ζ : ℂ) • Matrix.diagonal f) * F = 1)
    {ψ : Site l → ℂ} (hψ : hamiltonian M ω *ᵥ ψ = (v : ℂ) • ψ) (hnorm : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    ‖ψ x‖ ≤ Real.sqrt (∑ a, ‖F 0 a‖ ^ 2) * (|v - u| + ζ * fmax) +
      8 * Real.sqrt (∑ a ∈ restriction_boundary L l x, ‖F 0 a‖ ^ 2) := by
  classical
  set s := restriction_site (L := L) x with hs_def
  have hs : Function.Injective s := restriction_site_injective hLl x
  set B := restriction_boundary L l x with hB
  set A := hamiltonian M (ω ∘ s) - (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) -
    (ζ : ℂ) • Matrix.diagonal f with hA_def
  set φ : Site L → ℂ := fun a => ψ (s a) with hφ
  set c : Site L → ℂ := fun a => ((v - u : ℝ) : ℂ) - (ζ : ℂ) * f a with hc
  set r : Site L → ℂ := fun a =>
    (φ (a + (1, 0)) + φ (a - (1, 0)) + φ (a + (0, 1)) + φ (a - (0, 1))) -
      (ψ (s a + (1, 0)) + ψ (s a - (1, 0)) + ψ (s a + (0, 1)) + ψ (s a - (0, 1))) with hr
  -- the square equation: `(A φ)(a) = (v - u - ζ f_a) φ_a + r_a`
  have hAφ : ∀ a, (A *ᵥ φ) a = c a * φ a + r a := by
    intro a
    have hv := congrFun hψ (s a)
    rw [hamiltonian_mulVec_apply] at hv
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    rw [hA_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply,
      hamiltonian_mulVec_apply, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_diagonal]
    simp only [smul_eq_mul, Function.comp_apply, hc, hr, hφ]
    push_cast at hv ⊢
    linear_combination hv
  -- `r` vanishes off the inner boundary
  have hr0 : ∀ a ∉ B, r a = 0 := by
    intro a ha
    have h := restriction_row_eq hLl x ψ ha
    rw [hopping_sum_mul (fun j => ψ (restriction_site x j)), hopping_sum_mul ψ] at h
    simp only [hr, hφ, hs_def]
    rw [sub_eq_zero]
    exact h
  -- the restriction identity at the center row
  have hFA : F * A = 1 := mul_eq_one_comm.mp hF
  have hφ0 : φ 0 = (∑ a, F 0 a * (c a * φ a)) + ∑ a ∈ B, F 0 a * r a := by
    have h := congrFun (show F *ᵥ (A *ᵥ φ) = φ by
      rw [Matrix.mulVec_mulVec, hFA, Matrix.one_mulVec]) 0
    rw [← h, show (F *ᵥ (A *ᵥ φ)) 0 = ∑ a, F 0 a * (A *ᵥ φ) a from rfl]
    simp only [hAφ, mul_add, Finset.sum_add_distrib]
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ B) fun a _ ha => ?_).symm
    rw [hr0 a ha, mul_zero]
  -- the boundary vector has norm at most `8`
  have hr2 : ∑ a ∈ B, ‖r a‖ ^ 2 ≤ 64 := by
    have hpt : ∀ a, ‖r a‖ ^ 2 ≤ 8 * (‖φ (a + (1, 0))‖ ^ 2 + ‖φ (a - (1, 0))‖ ^ 2 +
        ‖φ (a + (0, 1))‖ ^ 2 + ‖φ (a - (0, 1))‖ ^ 2 + ‖ψ (s a + (1, 0))‖ ^ 2 +
        ‖ψ (s a - (1, 0))‖ ^ 2 + ‖ψ (s a + (0, 1))‖ ^ 2 + ‖ψ (s a - (0, 1))‖ ^ 2) := by
      intro a
      have hn : ‖r a‖ ≤ ‖φ (a + (1, 0))‖ + ‖φ (a - (1, 0))‖ + ‖φ (a + (0, 1))‖ +
          ‖φ (a - (0, 1))‖ + ‖ψ (s a + (1, 0))‖ + ‖ψ (s a - (1, 0))‖ +
          ‖ψ (s a + (0, 1))‖ + ‖ψ (s a - (0, 1))‖ := by
        simp only [hr]
        refine (norm_sub_le _ _).trans ?_
        have h1 := norm_add_le (φ (a + (1, 0)) + φ (a - (1, 0)) + φ (a + (0, 1)))
          (φ (a - (0, 1)))
        have h2 := norm_add_le (φ (a + (1, 0)) + φ (a - (1, 0))) (φ (a + (0, 1)))
        have h3 := norm_add_le (φ (a + (1, 0))) (φ (a - (1, 0)))
        have h4 := norm_add_le (ψ (s a + (1, 0)) + ψ (s a - (1, 0)) + ψ (s a + (0, 1)))
          (ψ (s a - (0, 1)))
        have h5 := norm_add_le (ψ (s a + (1, 0)) + ψ (s a - (1, 0))) (ψ (s a + (0, 1)))
        have h6 := norm_add_le (ψ (s a + (1, 0))) (ψ (s a - (1, 0)))
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
      exact sq_sum_eight_le _ _ _ _ _ _ _ _
    have hinj1 : Function.Injective fun a : Site L => s (a + (1, 0)) :=
      hs.comp (add_left_injective _)
    have hinj2 : Function.Injective fun a : Site L => s (a - (1, 0)) :=
      hs.comp (sub_left_injective)
    have hinj3 : Function.Injective fun a : Site L => s (a + (0, 1)) :=
      hs.comp (add_left_injective _)
    have hinj4 : Function.Injective fun a : Site L => s (a - (0, 1)) :=
      hs.comp (sub_left_injective)
    have hinj5 : Function.Injective fun a : Site L => s a + (1, 0) :=
      (add_left_injective _).comp hs
    have hinj6 : Function.Injective fun a : Site L => s a - (1, 0) :=
      (sub_left_injective).comp hs
    have hinj7 : Function.Injective fun a : Site L => s a + (0, 1) :=
      (add_left_injective _).comp hs
    have hinj8 : Function.Injective fun a : Site L => s a - (0, 1) :=
      (sub_left_injective).comp hs
    calc ∑ a ∈ B, ‖r a‖ ^ 2 ≤ ∑ a ∈ B, 8 * (‖φ (a + (1, 0))‖ ^ 2 + ‖φ (a - (1, 0))‖ ^ 2 +
          ‖φ (a + (0, 1))‖ ^ 2 + ‖φ (a - (0, 1))‖ ^ 2 + ‖ψ (s a + (1, 0))‖ ^ 2 +
          ‖ψ (s a - (1, 0))‖ ^ 2 + ‖ψ (s a + (0, 1))‖ ^ 2 + ‖ψ (s a - (0, 1))‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = 8 * ((∑ a ∈ B, ‖ψ (s (a + (1, 0)))‖ ^ 2) + (∑ a ∈ B, ‖ψ (s (a - (1, 0)))‖ ^ 2) +
          (∑ a ∈ B, ‖ψ (s (a + (0, 1)))‖ ^ 2) + (∑ a ∈ B, ‖ψ (s (a - (0, 1)))‖ ^ 2) +
          (∑ a ∈ B, ‖ψ (s a + (1, 0))‖ ^ 2) + (∑ a ∈ B, ‖ψ (s a - (1, 0))‖ ^ 2) +
          (∑ a ∈ B, ‖ψ (s a + (0, 1))‖ ^ 2) + ∑ a ∈ B, ‖ψ (s a - (0, 1))‖ ^ 2) := by
          rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib, hφ]
      _ ≤ 8 * (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by
          gcongr
          · exact sum_comp_le_one hnorm hinj1 B
          · exact sum_comp_le_one hnorm hinj2 B
          · exact sum_comp_le_one hnorm hinj3 B
          · exact sum_comp_le_one hnorm hinj4 B
          · exact sum_comp_le_one hnorm hinj5 B
          · exact sum_comp_le_one hnorm hinj6 B
          · exact sum_comp_le_one hnorm hinj7 B
          · exact sum_comp_le_one hnorm hinj8 B
      _ = 64 := by norm_num
  -- the interior term
  have hK0 : 0 ≤ |v - u| + ζ * fmax :=
    add_nonneg (abs_nonneg _) (mul_nonneg hζ ((norm_nonneg _).trans (hfmax 0)))
  have hcK : ∀ a, ‖c a‖ ≤ |v - u| + ζ * fmax := by
    intro a
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hζ]
    gcongr
    exact hfmax a
  have hφn : ∑ a, ‖φ a‖ ^ 2 ≤ 1 := sum_comp_le_one hnorm hs _
  have h1 : Real.sqrt (∑ a, ‖c a * φ a‖ ^ 2) ≤ |v - u| + ζ * fmax := by
    rw [← Real.sqrt_sq hK0]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ a, ‖c a * φ a‖ ^ 2 ≤ ∑ a, (|v - u| + ζ * fmax) ^ 2 * ‖φ a‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul, mul_pow]
          gcongr
          exact hcK a
      _ = (|v - u| + ζ * fmax) ^ 2 * ∑ a, ‖φ a‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (|v - u| + ζ * fmax) ^ 2 * 1 := by gcongr
      _ = (|v - u| + ζ * fmax) ^ 2 := mul_one _
  have h2 : Real.sqrt (∑ a ∈ B, ‖r a‖ ^ 2) ≤ 8 := by
    rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num [hr2])
  have hx : φ 0 = ψ x := by simp only [hφ, hs_def, restriction_site_zero]
  rw [← hx, hφ0]
  calc ‖(∑ a, F 0 a * (c a * φ a)) + ∑ a ∈ B, F 0 a * r a‖
      ≤ ‖∑ a, F 0 a * (c a * φ a)‖ + ‖∑ a ∈ B, F 0 a * r a‖ := norm_add_le _ _
    _ ≤ Real.sqrt (∑ a, ‖F 0 a‖ ^ 2) * Real.sqrt (∑ a, ‖c a * φ a‖ ^ 2) +
        Real.sqrt (∑ a ∈ B, ‖F 0 a‖ ^ 2) * Real.sqrt (∑ a ∈ B, ‖r a‖ ^ 2) :=
        add_le_add (norm_sum_mul_le _ _ _) (norm_sum_mul_le _ _ _)
    _ ≤ Real.sqrt (∑ a, ‖F 0 a‖ ^ 2) * (|v - u| + ζ * fmax) +
        Real.sqrt (∑ a ∈ B, ‖F 0 a‖ ^ 2) * 8 := by gcongr
    _ = _ := by ring

/-! ### The atom bound -/

/-- `X q^{-a} ≤ q^{-b}/k` follows from `k X q^b ≤ q^a`. -/
private theorem mul_inv_pow_le {q X k : ℝ} (hq : 0 < q) (hk : 0 < k) (a b : ℕ)
    (h : k * X * q ^ b ≤ q ^ a) : X * (q ^ a)⁻¹ ≤ (q ^ b)⁻¹ / k := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The real square `(u : ℂ) • 1` is Hermitian. -/
private theorem isHermitian_real_smul_one {n : ℕ} [NeZero n] (u : ℝ) :
    ((u : ℂ) • (1 : Matrix (Site n) (Site n) ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- (48.7) [win:atom]: if the center row of (48.5) [win:physical] holds on the square at `x` at
an energy `u` within `ζ = V^{-3/4}` of `v`, with `ℓ ≤ V^{3/8+1/100}` and `K ≥ 1`, then every
unit eigenvector at `v` has `|ψ x|² ≤ V^{-2/3}`, `V = L²`, for `V` large. -/
theorem restriction_atom_sq_le {Ck : ℝ} (hCk : 0 < Ck) :
    ∃ V₀ : ℝ, ∀ {L l : ℕ} [NeZero L] [NeZero l], L ≤ l → V₀ ≤ (L : ℝ) ^ 2 →
      ∀ (M : ℝ) (ω : Site l → ℝ) (x : Site l) (u v ℓ K : ℝ) (ψ : Site l → ℂ),
        1 ≤ K → 0 < ℓ → ℓ ≤ ((L : ℝ) ^ 2) ^ (3 / 8 + 1 / 100 : ℝ) →
        restriction_rowGood L M u (((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ)) ℓ K Ck
          (ω ∘ restriction_site x) →
        |v - u| ≤ ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) →
        hamiltonian M ω *ᵥ ψ = (v : ℂ) • ψ → ∑ y, ‖ψ y‖ ^ 2 = 1 →
        ‖ψ x‖ ^ 2 ≤ ((L : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (Ck + 1) * 4 ^ 40 := ⟨_, rfl⟩
  have hC1k : 4 ^ 40 * Ck ≤ C1 := by rw [hC1]; nlinarith
  have hC1one : 1 ≤ C1 := by rw [hC1]; nlinarith
  refine ⟨(256 * C1) ^ 1200, ?_⟩
  intro L l _ _ hLl hV M ω x u v ℓ K ψ hK hℓ0 hℓ hgood hvu hψ hnorm
  obtain ⟨f, F, hF, hfF, him, hfW, hrow⟩ := hgood
  -- the scale `q = V^{1/1200}`
  have hV0 : 0 < (L : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hV
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = ((L : ℝ) ^ 2) ^ (1 / 1200 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq_def ▸ Real.rpow_pos_of_pos hV0 _
  have hqQ : 256 * C1 ≤ q := by
    calc 256 * C1 = ((256 * C1) ^ 1200) ^ (1 / 1200 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ q := hq_def ▸ Real.rpow_le_rpow (by positivity) hV (by norm_num)
  have hq1 : 1 ≤ q := by linarith
  have hpow : ∀ r : ℝ, ((L : ℝ) ^ 2) ^ r = q ^ (1200 * r) := by
    intro r
    rw [hq_def, ← Real.rpow_mul hV0.le]
    congr 1
    ring
  have hnat : ∀ (r : ℝ) (n : ℕ), 1200 * r = n → ((L : ℝ) ^ 2) ^ r = q ^ n := by
    intro r n h
    rw [hpow, h, Real.rpow_natCast]
  have hneg : ∀ (r : ℝ) (n : ℕ), 1200 * r = -n → ((L : ℝ) ^ 2) ^ r = (q ^ n)⁻¹ := by
    intro r n h
    rw [hpow, h, Real.rpow_neg hq0.le, Real.rpow_natCast]
  have hLq : (L : ℝ) = q ^ 600 := by
    calc (L : ℝ) = ((L : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by norm_num)).symm
      _ = q ^ 600 := hnat _ 600 (by norm_num)
  have hL4 : (4 : ℝ) ≤ L := by
    rw [hLq]
    calc (4 : ℝ) ≤ q := by linarith
      _ ≤ q ^ 600 := le_self_pow₀ hq1 (by norm_num)
  set ζ : ℝ := ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) with hζ_def
  set W : ℝ := ((L : ℝ) ^ 2) ^ (1 / 100 : ℝ) with hW_def
  clear_value ζ W
  have hζq : ζ = (q ^ 900)⁻¹ := by rw [hζ_def]; exact hneg _ 900 (by norm_num)
  have hWq : W = q ^ 12 := by rw [hW_def]; exact hnat _ 12 (by norm_num)
  have hℓq : ℓ ≤ q ^ 462 := by rw [← hnat (3 / 8 + 1 / 100) 462 (by norm_num)]; exact hℓ
  have htgt : ((L : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) = (q ^ 800)⁻¹ := hneg _ 800 (by norm_num)
  have hζ0 : 0 < ζ := by rw [hζq]; positivity
  have hW0 : 0 < W := by rw [hWq]; positivity
  have hfmax : ∀ a, ‖f a‖ ≤ W := fun a => by
    have := inv_pos.2 (him a)
    linarith [hfW a]
  have hrb := restriction_row_bound hLl M ω x hζ0.le hfmax hF hψ hnorm
  -- the Ward identity for the center row
  have hH : (hamiltonian M (ω ∘ restriction_site x) -
      (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)).IsHermitian :=
    (hamiltonian_isHermitian M _).sub (isHermitian_real_smul_one u)
  have hF' : ((hamiltonian M (ω ∘ restriction_site x) -
      (u : ℂ) • (1 : Matrix (Site L) (Site L) ℂ)) -
      Matrix.diagonal (fun a => (ζ : ℂ) * f a)) * F = 1 := by
    rw [show Matrix.diagonal (fun a => (ζ : ℂ) * f a) = (ζ : ℂ) • Matrix.diagonal f by
      rw [← Matrix.diagonal_smul]; rfl]
    exact hF
  have hward := Ward.weighted_row hH hF' 0
  simp only [Complex.im_ofReal_mul] at hward
  rw [← hfF 0] at hward
  have hlow : ∀ a, W⁻¹ ≤ (f a).im := fun a =>
    inv_le_of_inv_le₀ (him a) (by linarith [hfW a, norm_nonneg (f a)])
  have hf0W : (f 0).im ≤ W := (Complex.im_le_norm _).trans (hfmax 0)
  -- the row norm: `∑ |F_{0a}|² ≤ V^{2/100}/ζ`
  have hS0 : ∑ a, ‖F 0 a‖ ^ 2 ≤ q ^ 924 := by
    have h1 : ζ * W⁻¹ * ∑ a, ‖F 0 a‖ ^ 2 ≤ W := by
      refine le_trans ?_ hf0W
      rw [hward, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      gcongr
      exact hlow a
    rw [hζq, hWq] at h1
    calc ∑ a, ‖F 0 a‖ ^ 2
        = (q ^ 900 * q ^ 12) * ((q ^ 900)⁻¹ * (q ^ 12)⁻¹ * ∑ a, ‖F 0 a‖ ^ 2) := by
          field_simp
      _ ≤ (q ^ 900 * q ^ 12) * q ^ 12 := by gcongr
      _ = q ^ 924 := by ring
  have hsq0 : Real.sqrt (∑ a, ‖F 0 a‖ ^ 2) ≤ q ^ 462 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ q ^ 462)]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hS0)
  -- the interior term is at most `V^{-1/3}/2`
  have hT1 : Real.sqrt (∑ a, ‖F 0 a‖ ^ 2) * (|v - u| + ζ * W) ≤ (q ^ 400)⁻¹ / 2 := by
    have hvuW : |v - u| + ζ * W ≤ (2 * q ^ 12) * (q ^ 900)⁻¹ := by
      rw [← hζq, ← hWq]
      have : 1 ≤ W := by rw [hWq]; exact one_le_pow₀ hq1
      nlinarith
    calc Real.sqrt (∑ a, ‖F 0 a‖ ^ 2) * (|v - u| + ζ * W)
        ≤ q ^ 462 * ((2 * q ^ 12) * (q ^ 900)⁻¹) := by
          gcongr
      _ = (2 * q ^ 474) * (q ^ 900)⁻¹ := by ring
      _ ≤ (q ^ 400)⁻¹ / 2 := by
          refine mul_inv_pow_le hq0 two_pos 900 400 ?_
          have h26 : 4 ≤ q ^ 26 := le_trans (by linarith) (le_self_pow₀ hq1 (by norm_num))
          calc 2 * (2 * q ^ 474) * q ^ 400 = 4 * q ^ 874 := by ring
            _ ≤ q ^ 26 * q ^ 874 := by gcongr
            _ = q ^ 900 := by ring
  -- each boundary entry is tiny
  set B := restriction_boundary L l x with hB
  have hpt : ∀ a ∈ B, ‖F 0 a‖ ^ 2 ≤ C1 * (q ^ 2298)⁻¹ := by
    intro a ha
    set d : ℝ := (torusDist (0 : Site L) a : ℝ) with hd_def
    have hd : (L : ℝ) ≤ 2 * d + 2 := restriction_boundary_dist hLl x ha
    have hdL : q ^ 600 / 4 ≤ d := by rw [← hLq]; linarith
    have hdl : q ^ 138 / 4 ≤ d / ℓ := by
      calc q ^ 138 / 4 = (q ^ 600 / 4) / q ^ 462 := by field_simp
        _ ≤ d / ℓ := div_le_div₀ (by linarith [show (0 : ℝ) < q ^ 600 / 4 by positivity])
              hdL hℓ0 hℓq
    have hone : (d / ℓ) ^ 40 * ‖F 0 a‖ ^ 4 ≤ Ck * q ^ 924 := by
      refine le_trans (Finset.single_le_sum (f := fun a =>
        ((torusDist (0 : Site L) a : ℝ) / ℓ) ^ 40 * ‖F 0 a‖ ^ 4)
        (fun b _ => by positivity) (Finset.mem_univ a)) (le_trans hrow ?_)
      have hi2 : (f 0).im ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (him 0).le hf0W 2
      calc Ck * (f 0).im ^ 2 / (K * ζ) ≤ Ck * W ^ 2 / ζ :=
            div_le_div₀ (by positivity) (by gcongr) hζ0 (by nlinarith)
        _ = Ck * q ^ 924 := by rw [hζq, hWq]; field_simp
    set y := ‖F 0 a‖ ^ 2 with hy_def
    have hy0 : 0 ≤ y := by positivity
    have hy4 : q ^ 5520 * y ^ 2 ≤ 4 ^ 40 * Ck * q ^ 924 := by
      have h1 : (q ^ 138 / 4) ^ 40 * y ^ 2 ≤ Ck * q ^ 924 := by
        refine le_trans ?_ hone
        rw [hy_def, ← pow_mul]
        gcongr
      have h2 : (q ^ 138 / 4) ^ 40 = q ^ 5520 / 4 ^ 40 := by rw [div_pow, ← pow_mul]
      rw [h2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      linarith
    have hy5 : q ^ 4596 * y ^ 2 ≤ C1 ^ 2 := by
      have h : q ^ 924 * (q ^ 4596 * y ^ 2) ≤ q ^ 924 * C1 ^ 2 := by
        calc q ^ 924 * (q ^ 4596 * y ^ 2) = q ^ 5520 * y ^ 2 := by ring
          _ ≤ 4 ^ 40 * Ck * q ^ 924 := hy4
          _ ≤ C1 ^ 2 * q ^ 924 := by gcongr; nlinarith
          _ = q ^ 924 * C1 ^ 2 := by ring
      exact le_of_mul_le_mul_left h (by positivity)
    have hgoal : y ^ 2 ≤ (C1 * (q ^ 2298)⁻¹) ^ 2 := by
      have hq' : (q ^ 2298) ^ 2 = q ^ 4596 := by rw [← pow_mul]
      rw [mul_pow, inv_pow, hq', le_mul_inv_iff₀ (by positivity)]
      linarith
    exact (pow_le_pow_iff_left₀ hy0 (by positivity) two_ne_zero).1 hgoal
  -- the boundary term is at most `V^{-1/3}/2`
  have hSB : ∑ a ∈ B, ‖F 0 a‖ ^ 2 ≤ (q ^ 800)⁻¹ / 256 := by
    have hcard : (B.card : ℝ) ≤ q ^ 1200 := by
      have h := restriction_boundary_card_le (L := L) (l := l) x
      rw [hLq, ← pow_mul] at h
      exact h
    calc ∑ a ∈ B, ‖F 0 a‖ ^ 2 ≤ B.card • (C1 * (q ^ 2298)⁻¹) := Finset.sum_le_card_nsmul _ _ _ hpt
      _ = (B.card : ℝ) * C1 * (q ^ 2298)⁻¹ := by rw [nsmul_eq_mul, mul_assoc]
      _ ≤ q ^ 1200 * C1 * (q ^ 2298)⁻¹ := by gcongr
      _ ≤ (q ^ 800)⁻¹ / 256 := by
          refine mul_inv_pow_le hq0 (by norm_num) 2298 800 ?_
          have h298 : 256 * C1 ≤ q ^ 298 := le_trans hqQ (le_self_pow₀ hq1 (by norm_num))
          calc 256 * (q ^ 1200 * C1) * q ^ 800 = (256 * C1) * q ^ 2000 := by ring
            _ ≤ q ^ 298 * q ^ 2000 := by gcongr
            _ = q ^ 2298 := by ring
  have hT2 : 8 * Real.sqrt (∑ a ∈ B, ‖F 0 a‖ ^ 2) ≤ (q ^ 400)⁻¹ / 2 := by
    have h : Real.sqrt (∑ a ∈ B, ‖F 0 a‖ ^ 2) ≤ (q ^ 400)⁻¹ / 16 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (q ^ 400)⁻¹ / 16)]
      refine Real.sqrt_le_sqrt (le_trans hSB (le_of_eq ?_))
      rw [div_pow, inv_pow, ← pow_mul]
      norm_num
    linarith
  have hψx : ‖ψ x‖ ≤ (q ^ 400)⁻¹ := by linarith
  rw [htgt]
  calc ‖ψ x‖ ^ 2 ≤ ((q ^ 400)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hψx 2
    _ = (q ^ 800)⁻¹ := by rw [inv_pow, ← pow_mul]

end Anderson2D
end
