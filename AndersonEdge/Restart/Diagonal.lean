module

public import AndersonEdge.Restart.FreeDiff
public import AndersonEdge.Restart.Inverse
public import AndersonEdge.Restart.Sampling

/-!
# Removing the diagonal singularity

§22.1 [sub:restart-1]: the resolvent identity against the free kernel, the modulus of continuity
(22.4) [eq:G30], its consequences for the diagonal and for the entries inside one cell, and the sums
over one cell that occur with (22.6) [eq:G31].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial
open AndersonEdge.Annular

noncomputable section

namespace AndersonEdge

/-- The hypotheses on a unit-height kernel in (22.4) [eq:G30]: the bounds (22.2) [eq:G28] and (22.3)
[eq:G29] of the potential, `|ζ| ≤ Λh²` and `Im ζ ≥ h²`. -/
structure UnitHeight {l : ℕ} [NeZero l] (h a δ K Lam : ℝ) (Z : Site l → ℝ) (ζ : Site l → ℂ) :
    Prop where
  /-- The ranges of the constants. -/
  range : 1 ≤ a ∧ 1 ≤ K ∧ 1 ≤ Lam ∧ 0 ≤ δ ∧ δ ≤ 1
  /-- The local bounds of the potential. -/
  good : LocalGood h a δ K Z
  /-- `|ζ_x| ≤ Λh²`. -/
  size : ∀ x, ‖ζ x‖ ≤ Lam * h ^ 2
  /-- The height is at least `h²`. -/
  height : ∀ x, h ^ 2 ≤ (ζ x).im

/-- The adjacency matrix of the pencil is that of the free kernel, §22.1 [sub:restart-1]. -/
private lemma diagonal_hopping {l : ℕ} [NeZero l] (x y : Site l) :
    Anderson2D.hopping l x y = hopping l x y := by
  simp only [Anderson2D.hopping, hopping, of_apply]

/-- The resolvent identity of the proof of (22.4) [eq:G30]:
`G + K_h = K_h((4 − E + h²) + diag(Z) − diag(ζ))G`. -/
theorem restart_resolvent {l : ℕ} [NeZero l] {h E : ℝ} (hh : 0 < h) {Z : Site l → ℝ}
    {ζ : Site l → ℂ} (hu : IsUnit (fieldPencil (respHam Z) E 1 ζ).det) (x z : Site l) :
    (unitG E ζ Z + freeMass l h) x z = ∑ y, freeMass l h x y *
      (((4 - E + h ^ 2 + Z y : ℝ) : ℂ) - ζ y) * unitG E ζ Z y z := by
  set D : Matrix (Site l) (Site l) ℂ :=
    ((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l with hD
  set P := fieldPencil (respHam Z) E 1 ζ with hP
  have hsum : D + P = diagonal fun y => ((4 - E + h ^ 2 + Z y : ℝ) : ℂ) - ζ y := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [hD, hP, fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, one_apply_eq, diagonal_apply_eq, smul_eq_mul, Complex.ofReal_one,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_pow]
      linear_combination diagonal_hopping a a
    · simp only [hD, hP, fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, one_apply_ne hab, diagonal_apply_ne _ hab, smul_eq_mul, mul_zero]
      linear_combination diagonal_hopping a b
  have h1 : D⁻¹ * D = 1 := nonsing_inv_mul _ (freeMass_kernel (l := l) hh).1
  have h2 : P * P⁻¹ = 1 := mul_nonsing_inv _ hu
  have hmat : P⁻¹ + D⁻¹ =
      D⁻¹ * (diagonal fun y => ((4 - E + h ^ 2 + Z y : ℝ) : ℂ) - ζ y) * P⁻¹ := by
    rw [← hsum, Matrix.mul_add, h1, Matrix.add_mul, one_mul, Matrix.mul_assoc, h2, mul_one]
  have h3 := congrFun (congrFun hmat x) z
  rw [Matrix.mul_apply] at h3
  simp only [Matrix.mul_diagonal] at h3
  exact h3

/-! ### Norms of a pairing -/

/-- Conjugation keeps `‖·‖₁` of §22.1 [sub:restart-1]. -/
private lemma diagonal_h1_star {l : ℕ} [NeZero l] (h : ℝ) (f : Site l → ℂ) :
    h1Sq h (fun x => star (f x)) = h1Sq h f := by
  simp only [h1Sq, gridEnergy, ← star_sub, norm_star]

/-- `h‖f‖_{2} ≤ ‖f‖₁` in the norms of §22.1 [sub:restart-1]. -/
private lemma diagonal_h1_mass {l : ℕ} [NeZero l] (h : ℝ) (f : Site l → ℂ) :
    h * Real.sqrt (∑ x, ‖f x‖ ^ 2) ≤ Real.sqrt (h1Sq h f) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold h1Sq gridEnergy
  have : 0 ≤ ∑ x, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2) := by positivity
  linarith

/-- The form bound of (22.2) [eq:G28] for a product without conjugation. -/
private lemma diagonal_form {l : ℕ} [NeZero l] {h t : ℝ} {S : Finset (Site l)} {Z : Site l → ℝ}
    (hZ : FormOn h S Z t) (f g : Site l → ℂ) :
    ‖∑ x ∈ S, f x * ((Z x : ℝ) : ℂ) * g x‖ ≤
      t * (Real.sqrt (h1Sq h f) * Real.sqrt (h1Sq h g)) := by
  have h1 := hZ (fun x => star (f x)) g
  rw [diagonal_h1_star] at h1
  simpa only [star_star] using h1

/-- The scalar part of the lower order form in the proof of (22.4) [eq:G30] on the torus. -/
private lemma diagonal_scalar_far {l : ℕ} [NeZero l] {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {e : Site l → ℂ} (he : ∀ x, ‖e x‖ ≤ t * h ^ 2) (f g : Site l → ℂ) :
    ‖∑ x, f x * e x * g x‖ ≤ t * (Real.sqrt (h1Sq h f) * Real.sqrt (h1Sq h g)) := by
  have h1 : ‖∑ x, f x * e x * g x‖ ≤ t * h ^ 2 * ∑ x, ‖f x‖ * ‖g x‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun x _ => ?_
    rw [norm_mul, norm_mul]
    calc ‖f x‖ * ‖e x‖ * ‖g x‖ ≤ ‖f x‖ * (t * h ^ 2) * ‖g x‖ := by gcongr; exact he x
      _ = _ := by ring
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖f x‖) fun x => ‖g x‖
  calc _ ≤ t * h ^ 2 * (Real.sqrt (∑ x, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖g x‖ ^ 2)) :=
        h1.trans (by gcongr)
    _ = t * ((h * Real.sqrt (∑ x, ‖f x‖ ^ 2)) * (h * Real.sqrt (∑ x, ‖g x‖ ^ 2))) := by ring
    _ ≤ _ := by
      have a := diagonal_h1_mass h f
      have b := diagonal_h1_mass h g
      gcongr

/-- The scalar part of the lower order form in the proof of (22.4) [eq:G30] on a set of at most
`m²` sites, against a bounded function. -/
private lemma diagonal_scalar_near {l : ℕ} [NeZero l] {h t m B : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (hm : 0 ≤ m) {S : Finset (Site l)} (hS : (S.card : ℝ) ≤ m ^ 2) {e : Site l → ℂ}
    (he : ∀ x, ‖e x‖ ≤ t * h ^ 2) (f g : Site l → ℂ) (hg : ∀ x, ‖g x‖ ≤ B) :
    ‖∑ x ∈ S, f x * e x * g x‖ ≤ t * (h * m) * (Real.sqrt (h1Sq h f) * B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg 0)
  have h1 : ‖∑ x ∈ S, f x * e x * g x‖ ≤ t * h ^ 2 * B * ∑ x ∈ S, 1 * ‖f x‖ := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun x _ => ?_
    rw [norm_mul, norm_mul]
    calc ‖f x‖ * ‖e x‖ * ‖g x‖ ≤ ‖f x‖ * (t * h ^ 2) * B := by gcongr; exacts [he x, hg x]
      _ = _ := by ring
  have h2 : ∑ x ∈ S, 1 * ‖f x‖ ≤ m * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) fun x => ‖f x‖).trans ?_
    refine mul_le_mul ?_ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hm
    · refine (Real.sqrt_le_left hm).2 ?_
      simpa using hS
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  calc _ ≤ t * h ^ 2 * B * (m * Real.sqrt (∑ x, ‖f x‖ ^ 2)) := h1.trans (by gcongr)
    _ = t * (h * m) * ((h * Real.sqrt (∑ x, ‖f x‖ ^ 2)) * B) := by ring
    _ ≤ _ := by
      have a := diagonal_h1_mass h f
      gcongr

/-! ### Distances and squares -/

/-- The cyclic distance is the size of the least residue. -/
private lemma diagonal_cyc {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (b - a).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show a - b = -(b - a) by ring, ZMod.neg_val,
    min_comm]
  split_ifs with h
  · simp [h]
  · rfl

/-- Distinct sites are at distance at least one. -/
private lemma diagonal_dist_pos {l : ℕ} [NeZero l] {x y : Site l} (hne : x ≠ y) :
    1 ≤ torusDist x y := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_
  rw [torusDist, diagonal_cyc, diagonal_cyc] at h0
  have e1 : y.1 - x.1 = 0 := (ZMod.valMinAbs_eq_zero _).1 (by omega)
  have e2 : y.2 - x.2 = 0 := (ZMod.valMinAbs_eq_zero _).1 (by omega)
  exact Prod.ext (sub_eq_zero.1 e1).symm (sub_eq_zero.1 e2).symm

private lemma diagonal_dist_self {l : ℕ} (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- A residue within `ρ` of `a` lies in the arc of length `2ρ + 1` that starts at `a − ρ`. -/
private lemma diagonal_arc {l : ℕ} [NeZero l] {a b : ZMod l} {ρ : ℕ} (h : cyclicDist a b ≤ ρ) :
    ∃ i < 2 * ρ + 1, a - (ρ : ZMod l) + (i : ZMod l) = b := by
  rw [diagonal_cyc] at h
  refine ⟨((b - a).valMinAbs + ρ).toNat, by omega, ?_⟩
  have h1 : ((((b - a).valMinAbs + ρ).toNat : ℕ) : ℤ) = (b - a).valMinAbs + ρ :=
    Int.toNat_of_nonneg (by omega)
  have h2 := congrArg (Int.cast : ℤ → ZMod l) h1
  rw [Int.cast_natCast, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast] at h2
  rw [h2]
  ring

/-- The square of side `2ρ + 1` centred at `x` contains the sites within `ρ` of `x`, and has at
most `(2ρ + 1)²` sites. -/
private lemma diagonal_square {l : ℕ} [NeZero l] (x : Site l) (ρ : ℕ) :
    ∃ a : Site l, (∀ y, torusDist x y ≤ ρ → y ∈ Packet.latBox a (2 * ρ + 1) (2 * ρ + 1)) ∧
      ((Packet.latBox a (2 * ρ + 1) (2 * ρ + 1)).card : ℝ) ≤ ((2 * ρ + 1 : ℕ) : ℝ) ^ 2 := by
  refine ⟨(x.1 - (ρ : ZMod l), x.2 - (ρ : ZMod l)), fun y hy => ?_, ?_⟩
  · unfold torusDist at hy
    obtain ⟨i, hi, ei⟩ := diagonal_arc ((le_max_left _ _).trans hy)
    obtain ⟨j, hj, ej⟩ := diagonal_arc ((le_max_right _ _).trans hy)
    exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
      Finset.mem_range.2 hj⟩, Prod.ext ei ej⟩
  · have h1 : (Packet.latBox (x.1 - (ρ : ZMod l), x.2 - (ρ : ZMod l)) (2 * ρ + 1)
        (2 * ρ + 1)).card ≤ (2 * ρ + 1) ^ 2 := by
      unfold Packet.latBox
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, sq]
    exact_mod_cast h1

/-! ### The modulus -/

/-- The columns and entries of a unit-height kernel are at most `C(K + Λ)√u` and `C(K + Λ)u`,
after (22.3) [eq:G29]. -/
private lemma diagonal_columns : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E a δ K Lam : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → UnitHeight h a δ K Lam Z ζ →
    IsUnit (fieldPencil (respHam Z) E 1 ζ).det ∧ ∀ x z : Site l,
      Real.sqrt (h1Sq h fun y => unitG E ζ Z y z) ≤ C * (K + Lam) * Real.sqrt u ∧
        ‖unitG E ζ Z x z‖ ≤ C * (K + Lam) * u := by
  obtain ⟨C, hC, H⟩ := restart_columns
  refine ⟨2 * C, by positivity, fun l _ u h E a δ K Lam Z ζ hs hU => ?_⟩
  obtain ⟨-, hK, hL, -, -⟩ := hU.range
  have hu : 0 ≤ u := zero_le_one.trans hs.size
  obtain ⟨hdet, hc⟩ := H l u h E K Lam 1 Z ζ hs (by linarith) (by linarith) one_pos hU.good.full
    (fun x => (Complex.abs_re_le_norm _).trans (hU.size x)) fun x => by
      rw [one_mul]
      exact hU.height x
  have hk : C * (1 + (1 + K + Lam) / 1) ≤ 2 * C * (K + Lam) := by
    rw [div_one]
    nlinarith
  exact ⟨hdet, fun x z => ⟨(hc x z).1.trans (by gcongr), (hc x z).2.trans (by gcongr)⟩⟩

/-- The constants of the four terms in the proof of (22.4) [eq:G30]. -/
private lemma diagonal_collect {Cs Cc CF a κ K Lam u su w p q r A B Γ S : ℝ} (hCs : 0 < Cs)
    (hCc : 0 < Cc) (hCF : 0 < CF) (ha : 1 ≤ a) (hK : 1 ≤ K) (hL : 1 ≤ Lam) (hκ : κ = K + Lam)
    (hu : 1 ≤ u) (hsu : su ≤ u) (hw : 0 ≤ w) (hp : p ≤ 21 / 4 * w) (hq0 : 0 ≤ q)
    (hq : q ≤ 17 / 4 * w) (hr : r ≤ w) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hΓ0 : 0 ≤ Γ) (hS0 : 0 ≤ S) (hA : A ≤ Cs * u) (hB : B ≤ Cs * r) (hΓ : Γ ≤ Cc * κ * su)
    (hS : S ≤ Cc * κ * u) :
    a * p * (A * Γ) + 3 * Lam * q * (A * S) + CF * K * (B * Γ) + 3 * Lam * (B * Γ) ≤
      (21 + CF) * (Cs * Cc) * (a * κ ^ 2 * u ^ 2) * w := by
  have hκ1 : 1 ≤ κ := by linarith
  have hKκ : K ≤ κ := by linarith
  have hLκ : Lam ≤ κ := by linarith
  have hB' : B ≤ Cs * w := hB.trans (by gcongr)
  have hΓ' : Γ ≤ Cc * κ * u := hΓ.trans (by gcongr)
  have hu0 : 0 ≤ u := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have ha0 : 0 ≤ a := by linarith
  have haκ : κ ≤ a * κ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg κ)]
  have haκ2 : κ ^ 2 ≤ a * κ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha
  have huu : u ≤ u ^ 2 := by nlinarith
  have t1 : a * p * (A * Γ) ≤ a * (21 / 4 * w) * (Cs * u * (Cc * κ * u)) := by gcongr
  have t2 : 3 * Lam * q * (A * S) ≤ 3 * κ * (17 / 4 * w) * (Cs * u * (Cc * κ * u)) := by gcongr
  have t3 : CF * K * (B * Γ) ≤ CF * κ * (Cs * w * (Cc * κ * u)) := by gcongr
  have t4 : 3 * Lam * (B * Γ) ≤ 3 * κ * (Cs * w * (Cc * κ * u)) := by gcongr
  have hc : 0 ≤ Cs * Cc * w := by positivity
  have s1 : a * κ * u ^ 2 ≤ a * κ ^ 2 * u ^ 2 := by
    have : κ ≤ κ ^ 2 := by nlinarith
    gcongr
  have s2 : κ ^ 2 * u ^ 2 ≤ a * κ ^ 2 * u ^ 2 := by gcongr
  have s3 : κ ^ 2 * u ≤ a * κ ^ 2 * u ^ 2 := by gcongr
  have r1 := mul_le_mul_of_nonneg_left s1 hc
  have r2 := mul_le_mul_of_nonneg_left s2 hc
  have r3 := mul_le_mul_of_nonneg_left s3 hc
  have r4 := mul_le_mul_of_nonneg_left r3 hCF.le
  have r5 : 0 ≤ Cs * Cc * w * (a * κ ^ 2 * u ^ 2) := by positivity
  linarith

/-- (22.4) [eq:G30] in the first coordinate. -/
private lemma diagonal_first : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E a δ K Lam : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → UnitHeight h a δ K Lam Z ζ →
    ∀ x x' z : Site l, h * torusDist x x' ≤ 1 / 16 →
      ‖(unitG E ζ Z + freeMass l h) x z - (unitG E ζ Z + freeMass l h) x' z‖ ≤
          C * (a * (K + Lam) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + δ) := by
  obtain ⟨Cs, hCs, Hs⟩ := freeMass_split
  obtain ⟨Cc, hCc, Hc⟩ := diagonal_columns
  obtain ⟨CF, hCF, HF⟩ := restart_form_full
  refine ⟨(21 + CF) * (Cs * Cc), by positivity,
    fun l _ u h E a δ K Lam Z ζ hs hU x x' z hd => ?_⟩
  obtain ⟨ha, hK, hL, hδ, hδ1⟩ := hU.range
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hu : 1 ≤ u := hs.size
  by_cases hne : x = x'
  · subst hne
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨hdet, hcol⟩ := Hc l u h E a δ K Lam Z ζ hs hU
  obtain ⟨f₁, f₂, hsplit, hsupp, hf₁, hf₂⟩ := Hs l u h E hs x x' hne hd
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = h * torusDist x x' := ⟨_, rfl⟩
  rw [← hdd] at hd hsupp hf₂ ⊢
  have hhd : h ≤ d := by
    rw [hdd]
    exact le_mul_of_one_le_right hh.le (by exact_mod_cast diagonal_dist_pos hne)
  have hd0 : 0 ≤ d := hh.le.trans hhd
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt d := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : r ^ 2 = d := hr ▸ Real.sq_sqrt hd0
  have hr4 : r ≤ 1 / 4 := by nlinarith
  have hdr : d ≤ r / 4 := by nlinarith
  have hw : r ≤ Real.sqrt (d + δ) := hr ▸ Real.sqrt_le_sqrt (by linarith)
  have hwδ : δ ≤ Real.sqrt (d + δ) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [← hr] at hsupp hf₂
  -- the square that contains the support of the near part
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ⌊2 * r / h⌋₊ := ⟨_, rfl⟩
  have hρ1 : h * ρ ≤ 2 * r := by
    have := Nat.floor_le (show 0 ≤ 2 * r / h by positivity)
    rw [← hρ, le_div_iff₀ hh] at this
    linarith
  obtain ⟨b, hbox, hcard⟩ := diagonal_square x ρ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * ρ + 1 := ⟨_, rfl⟩
  rw [← hm] at hbox hcard
  have hmr : h * (m : ℝ) ≤ 17 / 4 * r := by
    rw [hm]
    push_cast
    linarith
  have hml : m ≤ l := by
    have h1 : h * (m : ℝ) < h * l := by linarith [hs.side]
    exact_mod_cast (lt_of_mul_lt_mul_left h1 hh.le).le
  have hbx := hU.good.box b m m (by omega) (by omega) hml hml
  rw [max_self] at hbx
  have hzero : ∀ y, y ∉ Packet.latBox b m m → f₁ y = 0 := fun y hy => by
    refine hsupp y ?_
    by_contra hc
    refine hy (hbox y ?_)
    rw [hρ]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hh]
    linarith
  -- the scalar part of the form
  obtain ⟨e, he⟩ : ∃ e : Site l → ℂ, e = fun y => ((4 - E + h ^ 2 : ℝ) : ℂ) - ζ y := ⟨_, rfl⟩
  have hes : ∀ y, ‖e y‖ ≤ 3 * Lam * h ^ 2 := fun y => by
    have h1 : ‖((4 - E + h ^ 2 : ℝ) : ℂ)‖ ≤ 2 * h ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hs.energy.1, hs.energy.2, sq_nonneg h]
    have h2 := norm_sub_le ((4 - E + h ^ 2 : ℝ) : ℂ) (ζ y)
    have h3 := hU.size y
    have h4 : h ^ 2 ≤ Lam * h ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hL
    rw [he]
    linarith
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = fun y => unitG E ζ Z y z := ⟨_, rfl⟩
  have hsym := (freeMass_kernel (l := l) hh).2.2.2
  have hid : (unitG E ζ Z + freeMass l h) x z - (unitG E ζ Z + freeMass l h) x' z =
      ((∑ y ∈ Packet.latBox b m m, f₁ y * ((Z y : ℝ) : ℂ) * g y) +
        ∑ y ∈ Packet.latBox b m m, f₁ y * e y * g y) +
      ((∑ y, f₂ y * ((Z y : ℝ) : ℂ) * g y) + ∑ y, f₂ y * e y * g y) := by
    rw [restart_resolvent hh hdet, restart_resolvent hh hdet, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_subset (Finset.subset_univ (Packet.latBox b m m)) fun y _ hy => by
        rw [hzero y hy]
        ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := hsplit y
    rw [hsym y x, hsym y x'] at h1
    rw [hg, he]
    push_cast
    linear_combination ((4 - (E : ℂ) + (h : ℂ) ^ 2 + (Z y : ℂ)) - ζ y) * unitG E ζ Z y z * h1
  have hL0 : 0 ≤ 3 * Lam := by linarith
  have hgS : ∀ y, ‖g y‖ ≤ Cc * (K + Lam) * u := fun y => by
    rw [hg]
    exact (hcol y z).2
  have b1 := diagonal_form hbx f₁ g
  have b2 := diagonal_scalar_near hh hL0 (Nat.cast_nonneg m) hcard hes f₁ g hgS
  have b3 := diagonal_form (HF l h K Z hh hK hU.good.full) f₂ g
  have b4 := diagonal_scalar_far hh hL0 hes f₂ g
  have hΓ : Real.sqrt (h1Sq h g) ≤ Cc * (K + Lam) * Real.sqrt u := by
    rw [hg]
    exact (hcol x z).1
  have hu0 : 0 ≤ u := by linarith
  rw [hid]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2))
    ((norm_add_le _ _).trans (add_le_add b3 b4)))).trans ?_
  rw [← add_assoc]
  refine diagonal_collect hCs hCc hCF ha hK hL rfl hu ?_
    (Real.sqrt_nonneg _) ?_ ?_ ?_ hw (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) ?_ hf₁ hf₂ hΓ le_rfl
  · exact (Real.sqrt_le_left hu0).2 (by nlinarith)
  · linarith
  · positivity
  · linarith
  · positivity

/-- (22.4) [eq:G30]: `G + K_h` varies by at most `Ca(K + Λ)²u²(r(x, x′) + δ)^{1/2}` for
`r(x, x′) ≤ 1/16`, in either coordinate. -/
theorem restart_modulus : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E a δ K Lam : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → UnitHeight h a δ K Lam Z ζ →
    ∀ x x' z : Site l, h * torusDist x x' ≤ 1 / 16 →
      ‖(unitG E ζ Z + freeMass l h) x z - (unitG E ζ Z + freeMass l h) x' z‖ ≤
          C * (a * (K + Lam) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + δ) ∧
        ‖(unitG E ζ Z + freeMass l h) z x - (unitG E ζ Z + freeMass l h) z x'‖ ≤
          C * (a * (K + Lam) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + δ) := by
  obtain ⟨C, hC, H⟩ := diagonal_first
  refine ⟨C, hC, fun l _ u h E a δ K Lam Z ζ hs hU x x' z hd =>
    ⟨H l u h E a δ K Lam Z ζ hs hU x x' z hd, ?_⟩⟩
  have hsym : ∀ y, (unitG E ζ Z + freeMass l h) z y = (unitG E ζ Z + freeMass l h) y z :=
    fun y => by
      rw [Matrix.add_apply, Matrix.add_apply, unitG_symm,
        (freeMass_kernel (l := l) hs.mesh.1).2.2.2]
  rw [hsym x, hsym x']
  exact H l u h E a δ K Lam Z ζ hs hU x x' z hd

/-- The diagonal of the free kernel is constant, after (22.6) [eq:G31]. -/
private lemma diagonal_free {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) (x y : Site l) :
    freeMass l h x x = freeMass l h y y := by
  have H : ∀ w : Site l, freeMass l h w w = freeMass l h 0 0 := fun w => by
    have h1 := (freeMass_kernel (l := l) hh).2.2.1 0 0 w
    rwa [zero_add] at h1
  rw [H x, H y]

/-- After (22.4) [eq:G30]: the diagonal of `G` has the modulus of (22.4), and so has `G(·, z)` at
points `x, x′` with `(r(x, x′) + δ)^{1/2} ≤ r(x, z)`. -/
theorem restart_modulus_entry : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E a δ K Lam : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → UnitHeight h a δ K Lam Z ζ →
    ∀ x x' : Site l, h * torusDist x x' ≤ 1 / 16 →
      ‖unitG E ζ Z x x - unitG E ζ Z x' x'‖ ≤
          C * (a * (K + Lam) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + δ) ∧
        ∀ z, Real.sqrt (h * torusDist x x' + δ) ≤ h * torusDist x z →
          ‖unitG E ζ Z x z - unitG E ζ Z x' z‖ ≤
            C * (a * (K + Lam) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + δ) := by
  obtain ⟨C, hC, H⟩ := restart_modulus
  obtain ⟨Cb, hCb, Hb⟩ := freeMass_bounds
  refine ⟨2 * C + Cb, by positivity, fun l _ u h E a δ K Lam Z ζ hs hU x x' hd => ?_⟩
  obtain ⟨ha, hK, hL, hδ, hδ1⟩ := hU.range
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hu : 1 ≤ u := hs.size
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = a * (K + Lam) ^ 2 * u ^ 2 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hu)
  have hM := H l u h E a δ K Lam Z ζ hs hU x x'
  rw [← hR] at hM ⊢
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt (h * torusDist x x' + δ) := ⟨_, rfl⟩
  rw [← hw] at hM ⊢
  have hw0 : 0 ≤ w := hw ▸ Real.sqrt_nonneg _
  have hCbw : 0 ≤ Cb * R * w := by positivity
  have hCw : 0 ≤ C * R * w := by positivity
  refine ⟨?_, fun z hz => ?_⟩
  · have h1 := (hM x hd).1
    have h2 := (hM x' hd).2
    have e : unitG E ζ Z x x - unitG E ζ Z x' x' =
        ((unitG E ζ Z + freeMass l h) x x - (unitG E ζ Z + freeMass l h) x' x) +
          ((unitG E ζ Z + freeMass l h) x' x - (unitG E ζ Z + freeMass l h) x' x') := by
      simp only [Matrix.add_apply]
      linear_combination -diagonal_free hh x x'
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  · by_cases hne : x = x'
    · subst hne
      rw [sub_self, norm_zero]
      positivity
    have hD : (1 : ℝ) ≤ torusDist x x' := by exact_mod_cast diagonal_dist_pos hne
    obtain ⟨D, hDD⟩ : ∃ D : ℝ, D = torusDist x x' := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = torusDist x z := ⟨_, rfl⟩
    rw [← hDD] at hd hD hw
    rw [← hT] at hz
    have hd0 : 0 < h * D := by positivity
    have hw2 : w ^ 2 = h * D + δ := hw ▸ Real.sq_sqrt (by linarith)
    have hw4 : 4 * (h * D) ≤ w := by
      rw [hw]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hwp : 0 < w := by linarith
    have hDT : 4 * D ≤ T := by
      have h1 : h * (4 * D) ≤ h * T := by linarith
      exact le_of_mul_le_mul_left h1 hh
    have hT0 : 0 < T := by linarith
    have hxz : x ≠ z := fun h0 => by
      rw [hT, ← h0, diagonal_dist_self, Nat.cast_zero] at hT0
      exact lt_irrefl _ hT0
    have h2 : 2 * torusDist x x' ≤ torusDist x z := by
      have : (2 : ℝ) * torusDist x x' ≤ torusDist x z := by
        rw [← hDD, ← hT]
        linarith
      exact_mod_cast this
    have hb := (Hb l u h E hs x x' z).2.2 hxz h2
    rw [← hDD, ← hT] at hb
    have hb' : Cb * D / T ≤ Cb * w := by
      rw [div_le_iff₀ hT0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCb.le
      refine le_of_mul_le_mul_left ?_ hh
      nlinarith [mul_le_mul_of_nonneg_left hz hw0]
    have hb2 : Cb * w ≤ Cb * R * w := by
      have := mul_le_mul_of_nonneg_left hR1 (mul_nonneg hCb.le hw0)
      linarith
    have h1 := (hM z (by rwa [← hDD])).1
    have e : unitG E ζ Z x z - unitG E ζ Z x' z =
        ((unitG E ζ Z + freeMass l h) x z - (unitG E ζ Z + freeMass l h) x' z) -
          (freeMass l h x z - freeMass l h x' z) := by
      simp only [Matrix.add_apply]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith

end AndersonEdge
