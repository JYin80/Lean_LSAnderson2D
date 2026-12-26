module

public import AndersonEdge.Shift.BareEvent
public import AndersonEdge.Shift.ClearRow
public import AndersonEdge.Shift.TileCouple

/-!
# The energy of one scattering row

The normalized source energy of §63.1 [ss:localize:1], its restriction to a square about the source,
and the deterministic comparison of the row energies of two tori on the good events of
§63.3 [ss:localize:3]. All radii are in units.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

section

variable {b q : ℕ} [NeZero b] [NeZero q]

/-- `b² X_i` of §63.1 [ss:localize:1]: the energy of the scattering row at the centre of the tile
`c`. -/
def rowEnergy (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (c : Site m)
    (w : Site m → t.Sample) : ℝ :=
  siteEnergy (startUnits s t m w) (unitCentre b m c)

/-- `b² Y_o` of §63.3 [ss:localize:3]: the energy of a row restricted to the distances at most `K`
from the source. -/
def nearEnergy (K : ℕ) (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (c : Site m)
    (w : Site m → t.Sample) : ℝ :=
  ∑ j, if torusDist j (unitCentre b m c) ≤ K then
    scatW (startUnits s t m w) (unitCentre b m c) j * chordSq (b * m) (unitCentre b m c) j else 0

variable {s : TileScale} {t : Tile b q} {ν : Measure ℝ}

/-! ### Distances and chords -/

private theorem rowEnergy_dist_comm {N : ℕ} [NeZero N] (x y : Site N) :
    torusDist x y = torusDist y x :=
  Anderson2D.Return.transferSquares_torusDist_comm x y

private theorem rowEnergy_dist_self {N : ℕ} [NeZero N] (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

private theorem rowEnergy_chord_dist {N : ℕ} [NeZero N] (x y : Site N) :
    chordSq N x y ≤ 8 * (torusDist x y : ℝ) ^ 2 :=
  chordSq_le_torusDist x y

private theorem rowEnergy_chord_nonneg {N : ℕ} [NeZero N] (x y : Site N) : 0 ≤ chordSq N x y := by
  unfold chordSq
  positivity

private theorem rowEnergy_chord_self {N : ℕ} [NeZero N] (x : Site N) : chordSq N x x = 0 := by
  simp [chordSq]

private theorem rowEnergy_chord_diam {N : ℕ} [NeZero N] (x y : Site N) :
    chordSq N x y ≤ (N : ℝ) ^ 2 := by
  refine (chordSq_le_diam x y).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h8 : 8 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg (N : ℝ))]

/-- The squared chord of two points of a circle of length `n`, in terms of their difference. -/
private theorem rowEnergy_circle {n : ℕ} [NeZero n] (u v : ZMod n) :
    (Real.cos (2 * Real.pi * (u.val : ℝ) / n) - Real.cos (2 * Real.pi * (v.val : ℝ) / n)) ^ 2 +
      (Real.sin (2 * Real.pi * (u.val : ℝ) / n) - Real.sin (2 * Real.pi * (v.val : ℝ) / n)) ^ 2 =
      4 * Real.sin (Real.pi * ((v - u).valMinAbs : ℝ) / n) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hd : (n : ℤ) ∣ (v.val : ℤ) - u.val - (v - u).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]
    ring
  obtain ⟨k, hk⟩ := hd
  set w := (v - u).valMinAbs with hw
  have hkr : (v.val : ℝ) - u.val - w = n * k := by exact_mod_cast hk
  set α := 2 * Real.pi * (u.val : ℝ) / n with hα
  set β := 2 * Real.pi * (v.val : ℝ) / n with hβ
  set σ := Real.pi * (w : ℝ) / n with hσ
  have h1 : β - α = 2 * σ + k * (2 * Real.pi) := by
    rw [hα, hβ, hσ]
    field_simp
    linear_combination hkr
  have h2 : Real.cos (β - α) = 1 - 2 * Real.sin σ ^ 2 := by
    rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [Real.cos_sub] at h2
  linear_combination Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β - 2 * h2

/-- The chord does not change under a translation. -/
private theorem rowEnergy_chord_add {N : ℕ} [NeZero N] (x y u : Site N) :
    chordSq N (x + u) (y + u) = chordSq N x y := by
  have h1 := rowEnergy_circle (x.1 + u.1) (y.1 + u.1)
  have h2 := rowEnergy_circle (x.2 + u.2) (y.2 + u.2)
  have h3 := rowEnergy_circle x.1 y.1
  have h4 := rowEnergy_circle x.2 y.2
  rw [add_sub_add_right_eq_sub] at h1 h2
  unfold chordSq
  simp only [Prod.fst_add, Prod.snd_add]
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * h1 - ((N : ℝ) / Real.pi) ^ 2 * h3 +
    ((N : ℝ) / Real.pi) ^ 2 * h2 - ((N : ℝ) / Real.pi) ^ 2 * h4

/-! ### Scattering matrices -/

private theorem rowEnergy_ham_symm {N : ℕ} [NeZero N] (v : Site N → ℝ) :
    (Anderson2D.Sampling.torusHam N v).transpose = Anderson2D.Sampling.torusHam N v := by
  have h : (Anderson2D.hopping N).transpose = Anderson2D.hopping N := by
    ext x y
    have hr : ∀ e : Site N, x = y + e ↔ y = x - e := fun e =>
      ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
    have hr' : ∀ e : Site N, x = y - e ↔ y = x + e := fun e =>
      ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
    simp only [Matrix.transpose_apply, Anderson2D.hopping, Matrix.of_apply, hr, hr']
    ring
  unfold Anderson2D.Sampling.torusHam
  rw [Matrix.transpose_add, Matrix.diagonal_transpose, ← Matrix.transpose_map, h]

/-- The scattering matrix of a real symmetric matrix and nonnegative strengths is unitary, also at
a singular pencil. -/
private theorem rowEnergy_unitary {N : ℕ} [NeZero N] {H : Matrix (Site N) (Site N) ℝ}
    (hH : H.transpose = H) {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) :
    scatMatrix H a E 0 ∈ Matrix.unitaryGroup (Site N) ℂ := by
  by_cases hu : IsUnit (scatArg H a E 0).det
  · exact scatMatrix_mem_unitaryGroup hH ha E hu
  · have hG : scatResolvent H a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hu
    have : scatMatrix H a E 0 = 1 := by simp [scatMatrix, hG]
    rw [this]
    exact one_mem _

private theorem rowEnergy_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- A weight that vanishes at the row and is at most `C` has a weighted row sum at most `C`. -/
private theorem rowEnergy_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (h0 : f i = 0)
    (hf : ∀ j, f j ≤ C) : ∑ j, scatW S i j * f j ≤ C := by
  calc ∑ j, scatW S i j * f j ≤ ∑ j, C * ‖S i j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : i = j
        · rw [← h, h0, mul_zero]
          positivity
        · have : scatW S i j = ‖S i j‖ ^ 2 := by
            simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h]
          rw [this, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf j) (sq_nonneg _)
    _ = C := by rw [← Finset.mul_sum, rowEnergy_row_sum hS, mul_one]

/-- An entry of `S - 1` is at most twice the entry of the inverse when the strengths are at most
one. -/
private theorem rowEnergy_entry_le {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ)
    {a : Site N → ℝ} (ha : ∀ x, a x ≤ 1) (E : ℝ) (i j : Site N) :
    ‖(scatMatrix H a E 0 - 1) i j‖ ≤ 2 * ‖scatResolvent H a E 0 i j‖ := by
  have e : (scatMatrix H a E 0 - 1) i j = 2 * Complex.I *
      ((Real.sqrt (a i) : ℂ) * scatResolvent H a E 0 i j * (Real.sqrt (a j) : ℂ)) := by
    simp [scatMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h : ∀ x, ‖(Real.sqrt (a x) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (ha x)
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)) (h j) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [one_mul, mul_one]

/-! ### Contacts and centres -/

private theorem rowEnergy_contact_val {N q : ℕ} [NeZero N] [NeZero q] (u : ZMod N) :
    (((u.val * q : ℕ) : ZMod (N * q))).val = u.val * q :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) (Nat.pos_of_neZero q))

private theorem rowEnergy_coord_add {N q : ℕ} [NeZero N] (u v : ZMod N) :
    (((u + v).val * q : ℕ) : ZMod (N * q)) =
      ((u.val * q : ℕ) : ZMod (N * q)) + ((v.val * q : ℕ) : ZMod (N * q)) := by
  rw [← Nat.cast_add, ← add_mul, ZMod.val_add, ← Nat.mul_mod_mul_right, ZMod.natCast_mod]

private theorem rowEnergy_contact_add {N q : ℕ} [NeZero N] (x y : Site N) :
    contactSite N q (x + y) = contactSite N q x + contactSite N q y :=
  Prod.ext (rowEnergy_coord_add _ _) (rowEnergy_coord_add _ _)

private theorem rowEnergy_contact_inj {N q : ℕ} [NeZero N] [NeZero q] :
    Function.Injective (contactSite N q) := by
  intro x y h
  have key : ∀ u v : ZMod N, ((u.val * q : ℕ) : ZMod (N * q)) = ((v.val * q : ℕ) : ZMod (N * q)) →
      u = v := fun u v h => by
    have h' := congrArg ZMod.val h
    rw [rowEnergy_contact_val, rowEnergy_contact_val] at h'
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_neZero q) h')
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

/-- On contacts the distance in sites is `q` times the distance in units. -/
private theorem rowEnergy_contact_dist {N q : ℕ} [NeZero N] [NeZero q] (x y : Site N) :
    torusDist (contactSite N q x) (contactSite N q y) = q * torusDist x y := by
  have sub : ∀ u v : ZMod N,
      (((u.val * q : ℕ) : ZMod (N * q)) - ((v.val * q : ℕ) : ZMod (N * q))).val =
        (u - v).val * q := fun u v => by
    have e : ((u.val * q : ℕ) : ZMod (N * q)) =
        (((u - v).val * q : ℕ) : ZMod (N * q)) + ((v.val * q : ℕ) : ZMod (N * q)) := by
      rw [← rowEnergy_coord_add, sub_add_cancel]
    rw [e, add_sub_cancel_right, rowEnergy_contact_val]
  have key : ∀ u v : ZMod N, cyclicDist ((u.val * q : ℕ) : ZMod (N * q))
      ((v.val * q : ℕ) : ZMod (N * q)) = q * cyclicDist u v := fun u v => by
    unfold cyclicDist
    rw [sub, sub, Nat.mul_min_mul_right, mul_comm]
  unfold torusDist contactSite
  rw [key, key, Nat.mul_max_mul_left]

private theorem rowEnergy_contact_unitDist {m : ℕ} [NeZero m] (x y : Site (b * m)) :
    unitDist (contactSite (b * m) q x) (contactSite (b * m) q y) = torusDist x y := by
  unfold unitDist
  rw [rowEnergy_contact_dist, Nat.cast_mul, mul_div_cancel_left₀]
  exact_mod_cast NeZero.ne q

private theorem rowEnergy_centre_val {m : ℕ} [NeZero m] (c : ZMod m) :
    (((c.val * b + b / 2 : ℕ) : ZMod (b * m))).val = c.val * b + b / 2 := by
  refine ZMod.val_natCast_of_lt ?_
  have h2 : b / 2 < b := Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two
  calc c.val * b + b / 2 < c.val * b + b := by omega
    _ = (c.val + 1) * b := by ring
    _ ≤ m * b := Nat.mul_le_mul_right _ (ZMod.val_lt c)
    _ = b * m := mul_comm _ _

omit [NeZero q] in
private theorem rowEnergy_contact_centre {m : ℕ} [NeZero m] (c : Site m) :
    contactSite (b * m) q (unitCentre b m c) = centreSite b q m c := by
  unfold contactSite unitCentre centreSite
  simp only [rowEnergy_centre_val]
  refine Prod.ext ?_ ?_ <;>
  · dsimp only
    congr 1
    ring

private theorem rowEnergy_centre_inj {m : ℕ} [NeZero m] :
    Function.Injective (unitCentre b m) := fun c d h =>
  masked_centre_injective (b := b) (q := 1) (by
    rw [← rowEnergy_contact_centre, ← rowEnergy_contact_centre, h])

private theorem rowEnergy_str_off {m : ℕ} [NeZero m] (f : Site m → ℝ) (x : Site (b * m * q))
    (hx : x ∉ Set.range (contactSite (b * m) q)) : atCentres b q m f x = 0 := by
  refine masked_atCentres_off f fun h => hx ?_
  rw [masked_centre_iff] at h
  exact ⟨unitCentre b m (tileOf b q m x), by rw [rowEnergy_contact_centre, ← h]⟩

private theorem rowEnergy_str_units {m : ℕ} [NeZero m] (f : Site m → ℝ) (z : Site (b * m))
    (hz : z ∉ Set.range (unitCentre b m)) : atCentres b q m f (contactSite (b * m) q z) = 0 := by
  refine masked_atCentres_off f fun h => hz ?_
  rw [masked_centre_iff] at h
  refine ⟨tileOf b q m (contactSite (b * m) q z), rowEnergy_contact_inj (q := q) ?_⟩
  rw [rowEnergy_contact_centre, ← h]

private theorem rowEnergy_str_nonneg (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') {m : ℕ}
    (w : Site m → t.Sample) (x : Site (b * m * q)) : 0 ≤ atCentres b q m (startStr s w) x := by
  unfold atCentres startStr
  split_ifs <;> first | assumption | exact le_rfl

private theorem rowEnergy_str_le (hp : s.p ≤ 1) (hσ : s.σ' ≤ 1) {m : ℕ}
    (w : Site m → t.Sample) (x : Site (b * m * q)) : atCentres b q m (startStr s w) x ≤ 1 := by
  unfold atCentres startStr
  split_ifs <;> first | assumption | exact zero_le_one

/-! ### The scattering matrix on the units -/

private theorem rowEnergy_units_sym (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (w : Site m → t.Sample) :
    (contactHam (contactSite (b * m) q) s.E (startHam s t m w)).transpose =
      contactHam (contactSite (b * m) q) s.E (startHam s t m w) :=
  contactHam_transpose _ _ (rowEnergy_ham_symm _)

private theorem rowEnergy_units_unitary (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (m : ℕ) [NeZero m]
    (w : Site m → t.Sample) : startUnits s t m w ∈ Matrix.unitaryGroup (Site (b * m)) ℂ :=
  rowEnergy_unitary (rowEnergy_units_sym s t m w)
    (fun _ => rowEnergy_str_nonneg hp hσ w _) _

private theorem rowEnergy_units_symm (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (w : Site m → t.Sample) (i j : Site (b * m)) :
    (startUnits s t m w - 1) i j = (startUnits s t m w - 1) j i := by
  have h : (startUnits s t m w - 1).transpose = startUnits s t m w - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    unfold startUnits
    rw [scatMatrix_transpose (rowEnergy_units_sym s t m w)]
  exact congrFun (congrFun h j) i

/-- The entries of `S - 1` on the units are those on the sites at the contacts. -/
private theorem rowEnergy_units_entry (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (w : Site m → t.Sample)
    (hoff : IsUnit (offBlock (contactSite (b * m) q) s.E (startHam s t m w)).det)
    (i j : Site (b * m)) :
    (startUnits s t m w - 1) i j =
      (scatMatrix (startHam s t m w) (atCentres b q m (startStr s w)) s.E 0 - 1)
        (contactSite (b * m) q i) (contactSite (b * m) q j) := by
  have h := (scatMatrix_contactHam (contactSite (b * m) q) rowEnergy_contact_inj s.E
    (startHam s t m w) (atCentres b q m (startStr s w)) (rowEnergy_str_off _) hoff i j).2
  have h1 : (1 : Matrix (Site (b * m)) (Site (b * m)) ℂ) i j =
      (1 : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ)
        (contactSite (b * m) q i) (contactSite (b * m) q j) := by
    simp only [Matrix.one_apply, rowEnergy_contact_inj.eq_iff]
  rw [Matrix.sub_apply, Matrix.sub_apply, h1, ← h]
  simp only [startUnits, Function.comp_def]

/-! ### Translations of the tiles -/

private theorem rowEnergy_ham_shift {n : ℕ} [NeZero n] (v : Site n → ℝ) (u : Site n) :
    Anderson2D.Sampling.torusHam n (fun x => v (x + u)) =
      (Anderson2D.Sampling.torusHam n v).submatrix (Equiv.addRight u) (Equiv.addRight u) := by
  ext x y
  have h : ∀ e : Site n, y + u = x + u + e ↔ y = x + e := fun e => by
    rw [add_right_comm, add_left_inj]
  have h' : ∀ e : Site n, y + u = x + u - e ↔ y = x - e := fun e => by
    rw [show x + u - e = x - e + u by abel, add_left_inj]
  simp only [Anderson2D.Sampling.torusHam, Anderson2D.hopping, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Equiv.coe_addRight, h, h', add_left_inj]

private theorem rowEnergy_contactHam_shift {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (κ : ι → V) (E : ℝ) (H : Matrix V V ℝ) (σ : V ≃ V) (τ : ι ≃ ι)
    (h : ∀ z, κ (τ z) = σ (κ z)) :
    contactHam κ E (H.submatrix σ σ) = (contactHam κ E H).submatrix τ τ := by
  classical
  have hr : ∀ x, x ∈ (Set.range κ)ᶜ ↔ σ x ∈ (Set.range κ)ᶜ := fun x => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨τ z, h z⟩
    · rintro ⟨z, hz⟩
      refine ⟨τ.symm z, σ.injective ?_⟩
      rw [← h, τ.apply_symm_apply, hz]
  have h1 : offBlock κ E (H.submatrix σ σ) =
      (offBlock κ E H).submatrix (σ.subtypeEquiv hr) (σ.subtypeEquiv hr) := by
    unfold offBlock
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, Matrix.submatrix_one_equiv]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Equiv.subtypeEquiv_apply]
  have h2 : (H.submatrix σ σ).submatrix κ κ = (H.submatrix κ κ).submatrix τ τ := by
    ext i j
    simp only [Matrix.submatrix_apply, h]
  have h3 : (H.submatrix σ σ).submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V) =
      (H.submatrix κ (Subtype.val : ↥(Set.range κ)ᶜ → V)).submatrix τ (σ.subtypeEquiv hr) := by
    ext i x
    simp only [Matrix.submatrix_apply, h, Equiv.subtypeEquiv_apply]
  have h4 : (H.submatrix σ σ).submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) κ =
      (H.submatrix (Subtype.val : ↥(Set.range κ)ᶜ → V) κ).submatrix (σ.subtypeEquiv hr) τ := by
    ext x i
    simp only [Matrix.submatrix_apply, h, Equiv.subtypeEquiv_apply]
  unfold contactHam
  rw [h1, h2, h3, h4, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply]

private theorem rowEnergy_scat_shift {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ)
    (a : Site N → ℝ) (E : ℝ) (τ : Site N ≃ Site N) :
    scatMatrix (H.submatrix τ τ) (a ∘ τ) E 0 = (scatMatrix H a E 0).submatrix τ τ := by
  have hA : scatArg (H.submatrix τ τ) (a ∘ τ) E 0 = (scatArg H a E 0).submatrix τ τ := by
    ext i j
    simp only [scatArg, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, τ.injective.eq_iff,
      Function.comp_apply]
  have hD : Matrix.diagonal (fun x => ((Real.sqrt ((a ∘ τ) x) : ℝ) : ℂ)) =
      (Matrix.diagonal fun x => ((Real.sqrt (a x) : ℝ) : ℂ)).submatrix τ τ := by
    rw [Matrix.submatrix_diagonal_equiv]
    rfl
  unfold scatMatrix
  rw [scatResolvent_eq, scatResolvent_eq, hA, Matrix.inv_submatrix_equiv, hD,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
    τ.injective.eq_iff]

private theorem rowEnergy_tile_add {m : ℕ} [NeZero m] (x u : Site (b * m * q)) (d : Site m)
    (hu : u = (((d.1.val * (b * q) : ℕ) : ZMod (b * m * q)),
      ((d.2.val * (b * q) : ℕ) : ZMod (b * m * q)))) :
    tileOf b q m (x + u) = tileOf b q m x + d ∧ tilePos b q m (x + u) = tilePos b q m x := by
  have hP : 0 < b * q := Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  have hn : b * m * q = b * q * m := by ring
  have key : ∀ (z : ZMod (b * m * q)) (e : ZMod m),
      (((z + ((e.val * (b * q) : ℕ) : ZMod (b * m * q))).val / (b * q) : ℕ) : ZMod m) =
          ((z.val / (b * q) : ℕ) : ZMod m) + e ∧
        (z + ((e.val * (b * q) : ℕ) : ZMod (b * m * q))).val % (b * q) = z.val % (b * q) := by
    intro z e
    have hlt : e.val * (b * q) < b * m * q := by
      rw [hn, mul_comm (b * q)]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt e) hP
    have hv : (z + ((e.val * (b * q) : ℕ) : ZMod (b * m * q))).val =
        (z.val + e.val * (b * q)) % (b * m * q) := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hlt]
    rw [hv]
    generalize z.val = v
    rw [hn]
    constructor
    · rw [Nat.mod_mul_right_div_self, ZMod.natCast_mod, Nat.add_mul_div_right _ _ hP,
        Nat.cast_add, ZMod.natCast_zmod_val]
    · rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
  subst hu
  refine ⟨Prod.ext (key _ _).1 (key _ _).1, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · simp only [tilePos, Fin.val_ofNat]
    exact (key _ _).2
  · simp only [tilePos, Fin.val_ofNat]
    exact (key _ _).2

omit [NeZero b] in
private theorem rowEnergy_centre_add {m : ℕ} [NeZero m] (c d : Site m) :
    unitCentre b m (c + d) = unitCentre b m c +
      (((b * d.1.val : ℕ) : ZMod (b * m)), ((b * d.2.val : ℕ) : ZMod (b * m))) := by
  have key : ∀ x y : ZMod m, (((x + y).val * b + b / 2 : ℕ) : ZMod (b * m)) =
      ((x.val * b + b / 2 : ℕ) : ZMod (b * m)) + ((b * y.val : ℕ) : ZMod (b * m)) := by
    intro x y
    have h : (((x + y).val * b : ℕ) : ZMod (b * m)) =
        (((x.val + y.val) * b : ℕ) : ZMod (b * m)) := by
      rw [ZMod.val_add, ← Nat.mul_mod_mul_right, mul_comm m b, ZMod.natCast_mod]
    rw [Nat.cast_add, h, Nat.cast_add (x.val * b)]
    push_cast
    ring
  exact Prod.ext (key _ _) (key _ _)

omit [NeZero b] [NeZero q] in
private theorem rowEnergy_str_add {m : ℕ} [NeZero m] (s : TileScale) (w : Site m → t.Sample)
    (c d : Site m) : startStr s (fun e => w (e + d)) c = startStr s w (c + d) := by
  simp only [startStr]

/-- A translation of the tiles moves the source of the row, §63.1 [ss:localize:1]. -/
private theorem rowEnergy_shift (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (d c : Site m)
    (w : Site m → t.Sample) :
    rowEnergy s t m c (fun e => w (e + d)) = rowEnergy s t m (c + d) w := by
  set v : Site (b * m) :=
    (((b * d.1.val : ℕ) : ZMod (b * m)), ((b * d.2.val : ℕ) : ZMod (b * m))) with hv
  set κ := contactSite (b * m) q with hκ
  have hvval : ∀ y : ZMod m, (((b * y.val : ℕ) : ZMod (b * m))).val = b * y.val := fun y =>
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) (Nat.pos_of_neZero b))
  have hu : κ v = (((d.1.val * (b * q) : ℕ) : ZMod (b * m * q)),
      ((d.2.val * (b * q) : ℕ) : ZMod (b * m * q))) := by
    simp only [hκ, hv, contactSite, hvval]
    refine Prod.ext ?_ ?_ <;>
    · dsimp only
      congr 1
      ring
  have htile := fun x => rowEnergy_tile_add (b := b) (q := q) x (κ v) d hu
  have hH : startHam s t m (fun e => w (e + d)) =
      (startHam s t m w).submatrix (Equiv.addRight (κ v)) (Equiv.addRight (κ v)) := by
    unfold startHam
    rw [← rowEnergy_ham_shift]
    refine congrArg _ (funext fun x => ?_)
    unfold gluePot
    rw [(htile x).1, (htile x).2]
  have hstr : ∀ x, atCentres b q m (startStr s fun e => w (e + d)) x =
      atCentres b q m (startStr s w) (x + κ v) := by
    intro x
    unfold atCentres
    simp only [(htile x).1, (htile x).2, rowEnergy_str_add]
  have hC : contactHam κ s.E (startHam s t m (fun e => w (e + d))) =
      (contactHam κ s.E (startHam s t m w)).submatrix (Equiv.addRight v) (Equiv.addRight v) := by
    rw [hH]
    exact rowEnergy_contactHam_shift κ s.E _ (Equiv.addRight (κ v)) (Equiv.addRight v)
      fun z => rowEnergy_contact_add z v
  have ha : (fun z => atCentres b q m (startStr s fun e => w (e + d)) (κ z)) =
      (fun z => atCentres b q m (startStr s w) (κ z)) ∘ Equiv.addRight v := by
    funext z
    rw [Function.comp_apply, hstr]
    exact congrArg _ (rowEnergy_contact_add z v).symm
  have hS : startUnits s t m (fun e => w (e + d)) =
      (startUnits s t m w).submatrix (Equiv.addRight v) (Equiv.addRight v) := by
    unfold startUnits
    rw [← hκ, hC, ha]
    exact rowEnergy_scat_shift _ _ _ _
  unfold rowEnergy siteEnergy
  rw [hS, rowEnergy_centre_add, ← hv]
  rw [← Equiv.sum_comp (Equiv.addRight v) fun j =>
    scatW (startUnits s t m w) (unitCentre b m c + v) j *
      chordSq (b * m) (unitCentre b m c + v) j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hW : scatW ((startUnits s t m w).submatrix (Equiv.addRight v) (Equiv.addRight v))
      (unitCentre b m c) j = scatW (startUnits s t m w) (unitCentre b m c + v) (j + v) := by
    have e : (startUnits s t m w).submatrix (Equiv.addRight v) (Equiv.addRight v) - 1 =
        (startUnits s t m w - 1).submatrix (Equiv.addRight v) (Equiv.addRight v) := by
      rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_one_equiv]
    unfold scatW
    rw [e]
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight]
  rw [hW]
  simp only [Equiv.coe_addRight, rowEnergy_chord_add]

/-! ### Measurability -/

private theorem rowEnergy_meas_det {α ι 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (M : α → Matrix ι ι 𝕜)
    (hM : ∀ i j, Measurable fun x => M x i j) : Measurable fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

private theorem rowEnergy_meas_inv {α ι 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (M : α → Matrix ι ι 𝕜)
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) : Measurable fun x => (M x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (rowEnergy_meas_det M hM).inv.mul (rowEnergy_meas_det _ fun a c => ?_)
  by_cases h : a = j
  · simp only [h, Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne h]
    exact hM a c

private theorem rowEnergy_meas_scat {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} [NeZero L]
    (H : Ω → Matrix (Site L) (Site L) ℝ) (a : Ω → Site L → ℝ) (E : ℝ)
    (hH : ∀ i j, Measurable fun w => H w i j) (ha : ∀ x, Measurable fun w => a w x)
    (i j : Site L) : Measurable fun w => scatMatrix (H w) (a w) E 0 i j := by
  have hA : ∀ k l, Measurable fun w => scatArg (H w) (a w) E 0 k l := fun k l => by
    simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.diagonal_apply]
    refine ((((Complex.measurable_ofReal.comp (hH k l)).sub measurable_const).sub ?_).sub
      measurable_const)
    by_cases h : k = l
    · simp only [h, ite_true]
      exact (Complex.measurable_ofReal.comp (ha l)).const_smul Complex.I
    · simp only [h, ite_false]
      exact measurable_const
  have hs : ∀ x, Measurable fun w => ((Real.sqrt (a w x) : ℝ) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (ha x).sqrt
  simp only [scatMatrix, scatResolvent_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  exact measurable_const.add (measurable_const.mul
    (((hs i).mul (rowEnergy_meas_inv _ hA i j)).mul (hs j)))

private theorem rowEnergy_meas_units (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (i j : Site (b * m)) :
    Measurable fun w : Site m → t.Sample => startUnits s t m w i j := by
  have hH : ∀ x y, Measurable fun w : Site m → t.Sample => startHam s t m w x y := fun x y => by
    have h0 : Measurable fun w : Site m → t.Sample =>
        gluePot b q m s.M (fun c => (w c).2.2) x := by
      have h : Measurable fun w : Site m → t.Sample => (w (tileOf b q m x)).2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_pi_apply _))
      exact ((measurable_pi_apply (tilePos b q m x)).comp h).div_const _
    unfold startHam Anderson2D.Sampling.torusHam
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · simp only [h, ite_true]
      rw [h] at h0
      exact measurable_const.add h0
    · simp only [h, ite_false]
      exact measurable_const
  have ha : ∀ x, Measurable fun w : Site m → t.Sample => atCentres b q m (startStr s w) x := by
    intro x
    refine masked_meas_atCentres _ (fun c => ?_) x
    have h1 : Measurable fun w : Site m → t.Sample => (w c).1 :=
      measurable_fst.comp (measurable_pi_apply c)
    unfold startStr
    exact Measurable.ite (h1 (measurableSet_singleton 1)) measurable_const
      (Measurable.ite (h1 (measurableSet_singleton 2)) measurable_const measurable_const)
  have hO : ∀ x y, Measurable fun w : Site m → t.Sample =>
      offBlock (contactSite (b * m) q) s.E (startHam s t m w) x y := fun x y => by
    unfold offBlock
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    exact (hH _ _).sub measurable_const
  have hC : ∀ k l, Measurable fun w : Site m → t.Sample =>
      contactHam (contactSite (b * m) q) s.E (startHam s t m w) k l := fun k l => by
    classical
    unfold contactHam
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    refine (hH _ _).sub (Finset.measurable_sum _ fun y _ => ?_)
    refine Measurable.mul (Finset.measurable_sum _ fun x _ => ?_) (hH _ _)
    exact (hH _ _).mul (rowEnergy_meas_inv _ hO x y)
  exact rowEnergy_meas_scat _ _ _ hC (fun x => ha _) i j

/-- The energy of a scattering row at a centre is a measurable function of the samples. -/
theorem rowEnergy_measurable (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (c : Site m) :
    Measurable (rowEnergy s t m c) := by
  unfold rowEnergy siteEnergy scatW
  refine Finset.measurable_sum _ fun j _ => Measurable.mul_const ?_ _
  have h : Measurable fun w : Site m → t.Sample =>
      (startUnits s t m w - 1) (unitCentre b m c) j := by
    simp only [Matrix.sub_apply]
    exact (rowEnergy_meas_units s t m _ _).sub measurable_const
  exact h.norm.pow_const 2

/-- The energy of a row restricted to a square about the source is a measurable function of the
samples. -/
theorem rowEnergy_measurable_near (K : ℕ) (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m]
    (c : Site m) : Measurable (nearEnergy K s t m c) := by
  unfold nearEnergy
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hj : torusDist j (unitCentre b m c) ≤ K
  · simp only [hj, ite_true]
    unfold scatW
    refine Measurable.mul_const ?_ _
    have h : Measurable fun w : Site m → t.Sample =>
        (startUnits s t m w - 1) (unitCentre b m c) j := by
      simp only [Matrix.sub_apply]
      exact (rowEnergy_meas_units s t m _ _).sub measurable_const
    exact h.norm.pow_const 2
  · simp only [hj, ite_false]
    exact measurable_const

/-! ### The statements -/

private theorem rowEnergy_bounds (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (m : ℕ) [NeZero m] (c : Site m)
    (w : Site m → t.Sample) :
    0 ≤ rowEnergy s t m c w ∧ rowEnergy s t m c w ≤ ((b * m : ℕ) : ℝ) ^ 2 :=
  ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (rowEnergy_chord_nonneg _ _),
    rowEnergy_weight_le (rowEnergy_units_unitary hp hσ m w) _ (sq_nonneg _)
      (rowEnergy_chord_self _) fun _ => rowEnergy_chord_diam _ _⟩

/-- `F(V) = E X_i(V)` by the invariance under translations of tiles, §63.1 [ss:localize:1]; the rows
that are not at a centre have no energy. -/
theorem startEnergy_row (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (m : ℕ) [NeZero m] (c : Site m) :
    startEnergy s t ν m = ((b : ℝ) ^ 2)⁻¹ * ∫ w, rowEnergy s t m c w ∂startLaw s t ν m ∧
      ∀ (w : Site m → t.Sample) (z : Site (b * m)), z ∉ Set.range (unitCentre b m) →
        siteEnergy (startUnits s t m w) z = 0 := by
  have hp : 0 ≤ s.p := h.p_pos.le
  have hσ : 0 ≤ s.σ' := h.late_nonneg.2
  have hoff : ∀ (w : Site m → t.Sample) (z : Site (b * m)), z ∉ Set.range (unitCentre b m) →
      siteEnergy (startUnits s t m w) z = 0 := by
    intro w z hz
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : atCentres b q m (startStr s w) (contactSite (b * m) q z) = 0 :=
      rowEnergy_str_units _ z hz
    have h1 : (startUnits s t m w - 1) z j = 0 := by
      unfold startUnits scatMatrix
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, h0]
    unfold scatW
    rw [h1, norm_zero, zero_pow two_ne_zero, zero_mul]
  refine ⟨?_, hoff⟩
  have : IsProbabilityMeasure (t.law s ν) := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  have hint : ∀ c' : Site m, Integrable (rowEnergy s t m c') (startLaw s t ν m) := fun c' =>
    Integrable.of_bound (rowEnergy_measurable s t m c').aestronglyMeasurable
      (((b * m : ℕ) : ℝ) ^ 2) (ae_of_all _ fun w => by
        have h1 := rowEnergy_bounds (s := s) (t := t) hp hσ m c' w
        rw [Real.norm_of_nonneg h1.1]
        exact h1.2)
  have heq : ∀ c' : Site m, ∫ w, rowEnergy s t m c' w ∂startLaw s t ν m =
      ∫ w, rowEnergy s t m c w ∂startLaw s t ν m := by
    intro c'
    have h1 := (measurePreserving_piCongrLeft (fun _ : Site m => t.law s ν)
      (Equiv.addRight (-(c' - c)))).integral_comp' (rowEnergy s t m c)
    have h2 : ∀ w : Site m → t.Sample,
        MeasurableEquiv.piCongrLeft (fun _ : Site m => t.Sample) (Equiv.addRight (-(c' - c))) w =
          fun e => w (e + (c' - c)) := by
      intro w
      funext e
      have h3 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site m => t.Sample)
        (Equiv.addRight (-(c' - c))) w (e + (c' - c))
      rwa [show (Equiv.addRight (-(c' - c))) (e + (c' - c)) = e by
        rw [Equiv.coe_addRight]; exact add_neg_cancel_right e (c' - c)] at h3
    have h4 : ∀ w : Site m → t.Sample, rowEnergy s t m c (fun e => w (e + (c' - c))) =
        rowEnergy s t m c' w := fun w => by
      rw [rowEnergy_shift, add_sub_cancel]
    simp only [h2, h4] at h1
    exact h1
  have hsum : ∀ w : Site m → t.Sample,
      transEnergy (startUnits s t m w) = ∑ c', rowEnergy s t m c' w := by
    intro w
    rw [transEnergy_eq_sum_siteEnergy,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (unitCentre b m)))
        fun z _ hz => hoff w z (by simpa using hz),
      Finset.sum_image fun x _ y _ h => rowEnergy_centre_inj h]
    simp only [rowEnergy]
  have hcard : Fintype.card (Site m) = m * m := by
    rw [Fintype.card_prod, ZMod.card]
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold startEnergy
  rw [integral_congr_ae (ae_of_all _ hsum), integral_finsetSum _ fun c' _ => hint c',
    Finset.sum_congr rfl fun c' _ => heq c', Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul]
  push_cast
  field_simp

/-- The bounds by unitarity, for every sample: a row energy is at most the squared side, and at most
`8 K²` within `K` of the source, §63.3 [ss:localize:3]. -/
theorem rowEnergy_mem (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (m : ℕ) [NeZero m] (c : Site m) (K : ℕ)
    (w : Site m → t.Sample) :
    (0 ≤ rowEnergy s t m c w ∧ rowEnergy s t m c w ≤ ((b * m : ℕ) : ℝ) ^ 2) ∧
      (0 ≤ nearEnergy K s t m c w ∧ nearEnergy K s t m c w ≤ 8 * (K : ℝ) ^ 2) ∧
      nearEnergy K s t m c w ≤ rowEnergy s t m c w := by
  have hU := rowEnergy_units_unitary (s := s) (t := t) hp hσ m w
  have h0 : ∀ j, 0 ≤ scatW (startUnits s t m w) (unitCentre b m c) j *
      chordSq (b * m) (unitCentre b m c) j := fun j =>
    mul_nonneg (sq_nonneg _) (rowEnergy_chord_nonneg _ _)
  refine ⟨rowEnergy_bounds hp hσ m c w, ⟨Finset.sum_nonneg fun j _ => ?_, ?_⟩,
    Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    exacts [h0 j, le_rfl]
  · have e : nearEnergy K s t m c w = ∑ j, scatW (startUnits s t m w) (unitCentre b m c) j *
        (if torusDist j (unitCentre b m c) ≤ K then chordSq (b * m) (unitCentre b m c) j
          else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [e]
    refine rowEnergy_weight_le hU _ (by positivity) (by simp [rowEnergy_chord_self]) fun j => ?_
    split_ifs with h
    · refine (rowEnergy_chord_dist _ _).trans ?_
      rw [rowEnergy_dist_comm]
      gcongr
    · positivity
  · split_ifs
    exacts [le_rfl, h0 j]

/-- The part of a pure row beyond `K` on the event (63.4) [disp:localize:4],
§63.3 [ss:localize:3]. -/
theorem row_tail (hp : 0 ≤ s.p ∧ s.p ≤ 1) (hσ : 0 ≤ s.σ' ∧ s.σ' ≤ 1) {m₀ K : ℕ} [NeZero m₀]
    {Γ ε r : ℝ} (hε : 0 ≤ ε) (hr : r ≤ K) (c₀ : Site m₀) {w₀ : Site m₀ → t.Sample}
    (h₀ : BareGood s t m₀ Γ ε r w₀) :
    rowEnergy s t m₀ c₀ w₀ - nearEnergy K s t m₀ c₀ w₀ ≤
      4 * (((b * m₀ : ℕ) : ℝ) * (b * m₀ * q : ℕ) * ε) ^ 2 := by
  set o := unitCentre b m₀ c₀ with ho
  have hentry : ∀ j : Site (b * m₀), K < torusDist j o →
      ‖(startUnits s t m₀ w₀ - 1) o j‖ ≤ 2 * ε := by
    intro j hj
    rw [rowEnergy_units_entry s t m₀ w₀ h₀.off]
    refine (rowEnergy_entry_le _ (rowEnergy_str_le hp.2 hσ.2 w₀) _ _ _).trans
      (mul_le_mul_of_nonneg_left (h₀.far _ _ ?_) zero_le_two)
    rw [rowEnergy_contact_unitDist, rowEnergy_dist_comm]
    exact hr.trans (by exact_mod_cast hj.le)
  have hterm : ∀ j : Site (b * m₀),
      scatW (startUnits s t m₀ w₀) o j * chordSq (b * m₀) o j -
        (if torusDist j o ≤ K then
          scatW (startUnits s t m₀ w₀) o j * chordSq (b * m₀) o j else 0) ≤
      (2 * ε) ^ 2 * ((b * m₀ : ℕ) : ℝ) ^ 2 := by
    intro j
    split_ifs with h
    · rw [sub_self]
      positivity
    · rw [sub_zero]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hentry j (not_le.1 h)) 2)
        (rowEnergy_chord_diam _ _) (rowEnergy_chord_nonneg _ _) (sq_nonneg _)
  have hcard : Fintype.card (Site (b * m₀)) = (b * m₀) * (b * m₀) := by
    rw [Fintype.card_prod, ZMod.card]
  unfold rowEnergy siteEnergy nearEnergy
  rw [← ho, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have e1 : (((b * m₀) * (b * m₀) : ℕ) : ℝ) * ((2 * ε) ^ 2 * ((b * m₀ : ℕ) : ℝ) ^ 2) =
      4 * (((b * m₀ : ℕ) : ℝ) * (b * m₀ : ℕ) * ε) ^ 2 := by
    push_cast
    ring
  rw [e1]
  have e2 : ((b * m₀ * q : ℕ) : ℝ) = ((b * m₀ : ℕ) : ℝ) * q := Nat.cast_mul _ _
  rw [e2]
  gcongr
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hq

/-- The map of the sites sends contacts to the images of the map of the units. -/
private theorem rowEnergy_nearMap_contact {n N q : ℕ} [NeZero n] [NeZero N] [NeZero q]
    (o j : Site n) (o' : Site N) :
    nearMap (n * q) (N * q) (contactSite n q o) (contactSite N q o') (contactSite n q j) =
      contactSite N q (nearMap n N o o' j) := by
  have hmin : ∀ u : ZMod n, (((u.val * q : ℕ) : ZMod (n * q))).valMinAbs = u.valMinAbs * q := by
    intro u
    have h := (ZMod.valMinAbs_spec u u.valMinAbs).1 rfl
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
    · have hd : (n : ℤ) ∣ (u.val : ℤ) - u.valMinAbs := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast [ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]
        ring
      have e : (((u.val * q : ℕ) : ℤ) : ZMod (n * q)) = ((u.valMinAbs * q : ℤ) : ZMod (n * q)) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        have := mul_dvd_mul_right hd (q : ℤ)
        rw [← dvd_neg]
        push_cast
        convert this using 1
        ring
      rwa [Int.cast_natCast] at e
    · obtain ⟨h1, h2⟩ := h.2
      have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_neZero q
      constructor
      · push_cast
        nlinarith
      · push_cast
        nlinarith
  have hsub : ∀ u v : ZMod n, ((u.val * q : ℕ) : ZMod (n * q)) - ((v.val * q : ℕ) : ZMod (n * q)) =
      (((u - v).val * q : ℕ) : ZMod (n * q)) := fun u v => by
    rw [sub_eq_iff_eq_add, ← rowEnergy_coord_add, sub_add_cancel]
  have hcast : ∀ w : ℤ, ((((w : ZMod N)).val * q : ℕ) : ZMod (N * q)) =
      ((w * q : ℤ) : ZMod (N * q)) := by
    intro w
    have hd : (N : ℤ) ∣ w - ((w : ZMod N).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [ZMod.natCast_zmod_val]
      ring
    rw [← Int.cast_natCast (R := ZMod (N * q)), ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [← sub_mul]
    exact mul_dvd_mul_right hd _
  have key : ∀ (a c : ZMod n) (a' : ZMod N),
      ((a'.val * q : ℕ) : ZMod (N * q)) +
        (((((c.val * q : ℕ) : ZMod (n * q)) - ((a.val * q : ℕ) : ZMod (n * q))).valMinAbs : ℤ) :
          ZMod (N * q)) =
      (((a' + ((c - a).valMinAbs : ZMod N)).val * q : ℕ) : ZMod (N * q)) := by
    intro a c a'
    rw [hsub, hmin, rowEnergy_coord_add, hcast]
  exact Prod.ext (key _ _ _) (key _ _ _)

/-- The row energies when the samples agree on all tiles within `k` of the source,
§63.3 [ss:localize:3]: the error of the chords, and the error of the column at the seam times the
squared side. -/
theorem row_agree (hp : 0 ≤ s.p ∧ s.p ≤ 1) (hσ : 0 ≤ s.σ' ∧ s.σ' ≤ 1) {m₀ m k K : ℕ} [NeZero m₀]
    [NeZero m] (hk₀ : 2 * k + 2 ≤ m₀) (hk : 2 * k + 2 ≤ m) (hK : K + b ≤ k * b) {Γ ε r : ℝ}
    (hε : 0 ≤ ε) (hr : r ≤ K) (c₀ : Site m₀) (c : Site m) {w₀ : Site m₀ → t.Sample}
    {w : Site m → t.Sample} (h₀ : BareGood s t m₀ Γ ε r w₀) (h : CapGood s t m Γ w)
    (hw : ∀ d, torusDist d c₀ ≤ k → w (nearMap m₀ m c₀ c d) = w₀ d) :
    |rowEnergy s t m c w - nearEnergy K s t m₀ c₀ w₀| ≤
      108 * (K : ℝ) ^ 4 / ((min (b * m₀) (b * m) : ℕ) : ℝ) ^ 2 +
        64 * ((b * m : ℕ) : ℝ) ^ 2 * (Γ * (b * m₀ * q : ℕ) * ε) := by
  have hbpos : 0 < b := Nat.pos_of_neZero b
  have hqpos : 0 < q := Nat.pos_of_neZero q
  -- the radius fits in both tori
  have hA : ∀ m' : ℕ, 2 * k + 2 ≤ m' → 2 * K + 4 * b ≤ b * m' := fun m' h' => by
    have := Nat.mul_le_mul_left b h'
    nlinarith
  have hB : ∀ m' : ℕ, 2 * k + 2 ≤ m' → 2 * (K * q) + 4 * (b * q) ≤ b * m' * q := fun m' h' => by
    have := Nat.mul_le_mul_right q (hA m' h')
    nlinarith
  have hbq : 0 < b * q := Nat.mul_pos hbpos hqpos
  have hn : 2 * (K * q + 1) < b * m₀ * q := by have := hB m₀ hk₀; omega
  have hN : 2 * (K * q + 1) < b * m * q := by have := hB m hk; omega
  have hn' : 2 * (K * q) + 2 * (b * q) < b * m₀ * q := by have := hB m₀ hk₀; omega
  have hN' : 2 * (K * q) + 2 * (b * q) < b * m * q := by have := hB m hk; omega
  have hKm₀ : 2 * K < b * m₀ := by have := hA m₀ hk₀; omega
  have hKm : 2 * K < b * m := by have := hA m hk; omega
  set o := unitCentre b m c with ho
  set o₀ := unitCentre b m₀ c₀ with ho₀
  set cs := centreSite b q m c with hcs
  set cs₀ := centreSite b q m₀ c₀ with hcs₀
  set a := atCentres b q m (startStr s w) with ha
  set a₀ := atCentres b q m₀ (startStr s w₀) with ha₀
  set G := scatResolvent (startHam s t m w) a s.E 0 with hG
  set G₀ := scatResolvent (startHam s t m₀ w₀) a₀ s.E 0 with hG₀
  have hκo : contactSite (b * m) q o = cs := rowEnergy_contact_centre c
  have hκo₀ : contactSite (b * m₀) q o₀ = cs₀ := rowEnergy_contact_centre c₀
  -- the coefficients agree on the square
  have hagree : ∀ x : Site (b * m₀ * q), torusDist x cs₀ ≤ K * q →
      gluePot b q m s.M (fun d => (w d).2.2) (nearMap (b * m₀ * q) (b * m * q) cs₀ cs x) =
          gluePot b q m₀ s.M (fun d => (w₀ d).2.2) x ∧
        a (nearMap (b * m₀ * q) (b * m * q) cs₀ cs x) = a₀ x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := nearMap_tile c₀ c (K := K * q) hn' hN' hx
    have hd : torusDist (tileOf b q m₀ x) c₀ ≤ k := by
      have : b * q * torusDist (tileOf b q m₀ x) c₀ ≤ b * q * k := by
        have := Nat.mul_le_mul_right q hK
        nlinarith
      exact Nat.le_of_mul_le_mul_left this hbq
    have hw' := hw _ hd
    constructor
    · unfold gluePot
      rw [h1, h2]
      dsimp only
      rw [hw']
    · simp only [ha, ha₀]
      unfold atCentres startStr
      rw [h1, h2, hw']
  have hfar : ∀ x : Site (b * m₀ * q), K * q ≤ torusDist x cs₀ → ‖G₀ x cs₀‖ ≤ ε := by
    intro x hx
    refine h₀.far x _ (hr.trans ?_)
    unfold unitDist
    rw [le_div_iff₀ (by exact_mod_cast hqpos)]
    exact_mod_cast hx
  set Jg := ballExt (K * q) cs₀ cs (fun x => G₀ x cs₀) with hJg
  have hcol : ∑ y, ‖G y cs - Jg y‖ ^ 2 ≤ (8 * Γ * ((b * m₀ * q : ℕ) : ℝ) * ε) ^ 2 := by
    refine (agree_column (o := cs₀) (o' := cs) (K := K * q) hn hN h₀.unit h.unit hε hagree
      hfar).trans ?_
    have h1 : ‖G‖ ≤ Γ := h.inv
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    gcongr
    exact h1
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans h.inv
  -- the two rows on the units
  set φ := nearMap (b * m) (b * m₀) o o₀ with hφ
  set S : Site (b * m) → ℂ := fun j => (startUnits s t m w - 1) o j with hS
  set T : Site (b * m) → ℂ := fun j =>
    if torusDist j o ≤ K then (startUnits s t m₀ w₀ - 1) o₀ (φ j) else 0 with hT
  have hφo : φ o = o₀ := by simp [hφ, nearMap]
  have hsa : ∀ j : Site (b * m), j ≠ o → ‖S j - T j‖ ≤
      2 * ‖G (contactSite (b * m) q j) cs - Jg (contactSite (b * m) q j)‖ := by
    intro j hj
    have hSj : S j = (scatMatrix (startHam s t m w) a s.E 0 - 1) (contactSite (b * m) q j) cs := by
      simp only [hS]
      rw [rowEnergy_units_symm, rowEnergy_units_entry s t m w h.off, hκo]
    have hdist : torusDist (contactSite (b * m) q j) cs = q * torusDist j o := by
      rw [← hκo, rowEnergy_contact_dist]
    by_cases hjK : torusDist j o ≤ K
    · obtain ⟨hd, hinv⟩ := nearMap_inv o o₀ (K := K) hKm hKm₀ hjK
      rw [← hφ] at hd hinv
      set x := contactSite (b * m₀) q (φ j) with hx
      have hxd : torusDist x cs₀ ≤ K * q := by
        rw [hx, ← hκo₀, rowEnergy_contact_dist, hd, mul_comm]
        exact Nat.mul_le_mul_right q hjK
      have hxj : nearMap (b * m₀ * q) (b * m * q) cs₀ cs x = contactSite (b * m) q j := by
        rw [← hκo, ← hκo₀, hx, rowEnergy_nearMap_contact, hinv]
      have hjx : nearMap (b * m * q) (b * m₀ * q) cs cs₀ (contactSite (b * m) q j) = x := by
        rw [← hκo, ← hκo₀, hx, rowEnergy_nearMap_contact]
      have haj : a (contactSite (b * m) q j) = a₀ x := by
        rw [← hxj]
        exact (hagree x hxd).2
      have hacs : a cs = a₀ cs₀ := by
        have h1 := (hagree cs₀ (by rw [rowEnergy_dist_self]; exact Nat.zero_le _)).2
        rwa [show nearMap (b * m₀ * q) (b * m * q) cs₀ cs cs₀ = cs by simp [nearMap]] at h1
      have hJ : Jg (contactSite (b * m) q j) = G₀ x cs₀ := by
        rw [hJg]
        unfold ballExt
        rw [ite_eq_left (by rw [hdist, mul_comm]; exact Nat.mul_le_mul_right q hjK), hjx]
      have hφj : φ j ≠ o₀ := fun h' => hj (by
        rw [← hinv, h']
        simp [nearMap])
      have hTj : T j = (scatMatrix (startHam s t m₀ w₀) a₀ s.E 0 - 1) x cs₀ := by
        simp only [hT, ite_eq_left hjK]
        rw [rowEnergy_units_symm, rowEnergy_units_entry s t m₀ w₀ h₀.off, hκo₀]
      have hne : contactSite (b * m) q j ≠ cs := fun h' =>
        hj (rowEnergy_contact_inj (q := q) (h'.trans hκo.symm))
      have hne₀ : x ≠ cs₀ := fun h' =>
        hφj (rowEnergy_contact_inj (q := q) (h'.trans hκo₀.symm))
      have hentry : ∀ {N : ℕ} [NeZero N] (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
          (i j : Site N), i ≠ j → (scatMatrix H a s.E 0 - 1) i j = 2 * Complex.I *
            ((Real.sqrt (a i) : ℂ) * scatResolvent H a s.E 0 i j * (Real.sqrt (a j) : ℂ)) := by
        intro N _ H a i j _
        simp [scatMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have e : S j - T j = 2 * Complex.I * ((Real.sqrt (a (contactSite (b * m) q j)) : ℂ) *
          (G (contactSite (b * m) q j) cs - G₀ x cs₀) * (Real.sqrt (a cs) : ℂ)) := by
        have e1 := hentry (startHam s t m w) a _ _ hne
        have e2 := hentry (startHam s t m₀ w₀) a₀ _ _ hne₀
        rw [← hG] at e1
        rw [← hG₀] at e2
        rw [hSj, hTj, e1, e2, haj, hacs]
        ring
      have hle : ∀ y, ‖(Real.sqrt (a y) : ℂ)‖ ≤ 1 := fun y => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.2 (rowEnergy_str_le hp.2 hσ.2 w y)
      rw [hJ, e, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (hle _) (norm_nonneg _)) (hle cs)
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [one_mul, mul_one]
    · have hJ : Jg (contactSite (b * m) q j) = 0 := by
        rw [hJg]
        unfold ballExt
        rw [ite_eq_right]
        rw [hdist, mul_comm]
        exact fun h' => hjK (Nat.le_of_mul_le_mul_right h' hqpos)
      have hTj : T j = 0 := by simp only [hT, ite_eq_right hjK]
      rw [hJ, hTj, sub_zero, sub_zero, hSj]
      exact rowEnergy_entry_le _ (rowEnergy_str_le hp.2 hσ.2 w) _ _ _
  -- the diagonal entries carry the chord zero
  set S' : Site (b * m) → ℝ := fun j => if j = o then 0 else ‖S j‖ with hS'
  set T' : Site (b * m) → ℝ := fun j => if j = o then 0 else ‖T j‖ with hT'
  have hrow : rowEnergy s t m c w = ∑ j, S' j ^ 2 * chordSq (b * m) o j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ho]
    by_cases hj : j = o
    · simp [hj, rowEnergy_chord_self]
    · simp only [hS', ite_eq_right hj, hS, scatW]
  have hnear : nearEnergy K s t m₀ c₀ w₀ = ∑ j, T' j ^ 2 * chordSq (b * m₀) o₀ (φ j) := by
    set ψ := nearMap (b * m₀) (b * m) o₀ o with hψ
    have e : nearEnergy K s t m₀ c₀ w₀ = ∑ j, if torusDist j o ≤ K then
        scatW (startUnits s t m₀ w₀) o₀ (φ j) * chordSq (b * m₀) o₀ (φ j) else 0 := by
      unfold nearEnergy
      rw [← ho₀, ← Finset.sum_filter, ← Finset.sum_filter]
      have h1 : ∀ z : Site (b * m₀), torusDist z o₀ ≤ K →
          torusDist (ψ z) o ≤ K ∧ φ (ψ z) = z := fun z hz => by
        obtain ⟨h1, h2⟩ := nearMap_inv o₀ o (K := K) hKm₀ hKm hz
        exact ⟨h1.le.trans hz, h2⟩
      have h2 : ∀ j : Site (b * m), torusDist j o ≤ K →
          torusDist (φ j) o₀ ≤ K ∧ ψ (φ j) = j := fun j hj => by
        obtain ⟨h1, h2⟩ := nearMap_inv o o₀ (K := K) hKm hKm₀ hj
        exact ⟨h1.le.trans hj, h2⟩
      refine Finset.sum_nbij' ψ φ (fun z hz => ?_) (fun j hj => ?_) (fun z hz => ?_)
        (fun j hj => ?_) (fun z hz => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact (h1 z hz).1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (h2 j hj).1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact (h1 z hz).2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact (h2 j hj).2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [(h1 z hz).2]
    rw [e]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = o
    · simp [hj, hT', hφo, rowEnergy_chord_self]
    · by_cases hjK : torusDist j o ≤ K
      · simp only [hT', ite_eq_right hj, hT, ite_eq_left hjK, scatW]
      · simp only [hT', ite_eq_right hj, hT, ite_eq_right hjK, norm_zero, zero_pow two_ne_zero,
          zero_mul]
  have hS0 : ∀ j, 0 ≤ S' j := fun j => by
    simp only [hS']
    split_ifs
    exacts [le_rfl, norm_nonneg _]
  have hT0 : ∀ j, 0 ≤ T' j := fun j => by
    simp only [hT']
    split_ifs
    exacts [le_rfl, norm_nonneg _]
  have hS2 : ∑ j, S' j ^ 2 ≤ 1 := by
    have hU := rowEnergy_units_unitary (s := s) (t := t) hp.1 hσ.1 m w
    refine (Finset.sum_le_sum fun j _ => ?_).trans_eq (rowEnergy_row_sum hU o)
    by_cases hj : j = o
    · simp [hS', hj]
    · simp only [hS', ite_eq_right hj, hS, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hj),
        sub_zero, le_refl]
  have hT2 : ∑ j, T' j ^ 2 ≤ 1 := by
    have hU := rowEnergy_units_unitary (s := s) (t := t) hp.1 hσ.1 m₀ w₀
    set B : Finset (Site (b * m)) :=
      Finset.univ.filter fun j => torusDist j o ≤ K ∧ j ≠ o with hBdef
    have hinj : Set.InjOn φ B := by
      intro x hx y hy hxy
      rw [hBdef, Finset.coe_filter] at hx hy
      rw [← (nearMap_inv o o₀ (K := K) hKm hKm₀ hx.2.1).2,
        ← (nearMap_inv o o₀ (K := K) hKm hKm₀ hy.2.1).2, ← hφ, hxy]
    have h1 : ∑ j, T' j ^ 2 ≤ ∑ j ∈ B, ‖(startUnits s t m₀ w₀) o₀ (φ j)‖ ^ 2 := by
      rw [hBdef, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = o
      · simp [hT', hj]
      by_cases hjK : torusDist j o ≤ K
      · have hφj : o₀ ≠ φ j := fun h' => hj (by
          rw [← (nearMap_inv o o₀ (K := K) hKm hKm₀ hjK).2, ← hφ, ← h']
          simp [nearMap])
        rw [ite_eq_left ⟨hjK, hj⟩]
        simp only [hT', ite_eq_right hj, hT, ite_eq_left hjK, Matrix.sub_apply,
          Matrix.one_apply_ne hφj, sub_zero, le_refl]
      · simp [hT', hT, hj, hjK]
    refine h1.trans ?_
    rw [← Finset.sum_image (f := fun z => ‖(startUnits s t m₀ w₀) o₀ z‖ ^ 2) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans_eq (rowEnergy_row_sum hU o₀)
  -- the column error
  have hD : ∑ j, |S' j - T' j| ^ 2 ≤ (2 * (8 * Γ * ((b * m₀ * q : ℕ) : ℝ) * ε)) ^ 2 := by
    set κ := contactSite (b * m) q with hκ
    have h1 : ∀ j, |S' j - T' j| ^ 2 ≤ 4 * ‖G (κ j) cs - Jg (κ j)‖ ^ 2 := fun j => by
      by_cases hj : j = o
      · simp only [hS', hT', ite_eq_left hj, sub_zero, abs_zero, zero_pow two_ne_zero]
        positivity
      · simp only [hS', hT', ite_eq_right hj]
        have h2 := (abs_norm_sub_norm_le (S j) (T j)).trans (hsa j hj)
        refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq ?_
        ring
    have h3 : ∑ j, ‖G (κ j) cs - Jg (κ j)‖ ^ 2 ≤ ∑ y, ‖G y cs - Jg y‖ ^ 2 := by
      rw [← Finset.sum_image (s := Finset.univ) (g := κ) (f := fun y => ‖G y cs - Jg y‖ ^ 2)
        rowEnergy_contact_inj.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.mul_sum, mul_pow]
    refine (mul_le_mul_of_nonneg_left (h3.trans hcol) (by norm_num)).trans_eq ?_
    ring
  have hfirst : ∑ j, |S' j - T' j| * (S' j + T' j) ≤
      4 * (8 * Γ * ((b * m₀ * q : ℕ) : ℝ) * ε) := by
    have h1 : ∑ j, (S' j + T' j) ^ 2 ≤ 4 := by
      have h2 : ∀ j, (S' j + T' j) ^ 2 ≤ 2 * S' j ^ 2 + 2 * T' j ^ 2 := fun j => by
        nlinarith [sq_nonneg (S' j - T' j)]
      refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (add_nonneg (hS0 j) (hT0 j))) (by positivity) two_ne_zero).1 ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine (mul_le_mul hD h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)).trans_eq ?_
    ring
  -- the two errors
  set M : ℝ := ((min (b * m₀) (b * m) : ℕ) : ℝ) with hM
  set N : ℝ := ((b * m : ℕ) : ℝ) with hNdef
  have hterm : ∀ j, |S' j ^ 2 * chordSq (b * m) o j - T' j ^ 2 * chordSq (b * m₀) o₀ (φ j)| ≤
      N ^ 2 * (|S' j - T' j| * (S' j + T' j)) + T' j ^ 2 * (27 * (K : ℝ) ^ 4 / M ^ 2) := by
    intro j
    have e : S' j ^ 2 * chordSq (b * m) o j - T' j ^ 2 * chordSq (b * m₀) o₀ (φ j) =
        chordSq (b * m) o j * ((S' j - T' j) * (S' j + T' j)) +
          T' j ^ 2 * (chordSq (b * m) o j - chordSq (b * m₀) o₀ (φ j)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (rowEnergy_chord_nonneg _ _), abs_mul,
        abs_of_nonneg (add_nonneg (hS0 j) (hT0 j))]
      exact mul_le_mul_of_nonneg_right (rowEnergy_chord_diam _ _)
        (mul_nonneg (abs_nonneg _) (add_nonneg (hS0 j) (hT0 j)))
    · rw [abs_mul, abs_of_nonneg (sq_nonneg (T' j))]
      by_cases hjK : torusDist j o ≤ K
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1 := chordSq_near o o₀ (K := K) hKm hKm₀ hjK
        rw [hM, min_comm]
        exact h1
      · have h1 : T' j = 0 := by
          simp only [hT', hT, ite_eq_right hjK, norm_zero, ite_self]
        rw [h1]
        simp
  have htotal : |rowEnergy s t m c w - nearEnergy K s t m₀ c₀ w₀| ≤
      N ^ 2 * (4 * (8 * Γ * ((b * m₀ * q : ℕ) : ℝ) * ε)) + 27 * (K : ℝ) ^ 4 / M ^ 2 := by
    rw [hrow, hnear, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hfirst (sq_nonneg _)) ?_
    exact mul_le_of_le_one_left (by positivity) hT2
  refine htotal.trans ?_
  have h1 : 27 * (K : ℝ) ^ 4 / M ^ 2 ≤ 108 * (K : ℝ) ^ 4 / M ^ 2 := by
    gcongr
    norm_num
  have h2 : 0 ≤ N ^ 2 * (Γ * ((b * m₀ * q : ℕ) : ℝ) * ε) := by positivity
  linarith

/-- The row energy of the second torus behind a clean annulus, §63.3 [ss:localize:3]: the samples
agree on the tiles that meet the annulus of half width `w₁` about the radius `K₁`; nothing is asked
of the other tiles. -/
theorem row_clean (hp : 0 ≤ s.p ∧ s.p ≤ 1) (hσ : 0 ≤ s.σ' ∧ s.σ' ≤ 1) {m₀ m k K₁ w₁ : ℕ}
    [NeZero m₀] [NeZero m] (hk₀ : 2 * k + 2 ≤ m₀) (hk : 2 * k + 2 ≤ m)
    (hK : K₁ + w₁ + 1 + b ≤ k * b) (hw₁ : 1 ≤ w₁) (hw₂ : w₁ ≤ K₁) {Γ ε r : ℝ} (hε : 0 ≤ ε)
    (hr : r ≤ w₁) (c₀ : Site m₀) (c : Site m) {w₀ : Site m₀ → t.Sample} {w : Site m → t.Sample}
    (h₀ : BareGood s t m₀ Γ ε r w₀) (h : CapGood s t m Γ w)
    (hw : ∀ d, torusDist d c₀ ≤ k →
      d ∈ ringTiles b q m₀ c₀ (K₁ - w₁) (K₁ + w₁) → w (nearMap m₀ m c₀ c d) = w₀ d) :
    rowEnergy s t m c w ≤ 8 * (K₁ + 1 : ℝ) ^ 2 +
      256 * ((b * m : ℕ) : ℝ) ^ 2 * (Γ ^ 3 * ((b * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 := by
  have hbpos : 0 < b := Nat.pos_of_neZero b
  have hqpos : 0 < q := Nat.pos_of_neZero q
  have hbq : 0 < b * q := Nat.mul_pos hbpos hqpos
  have hA : ∀ m' : ℕ, 2 * k + 2 ≤ m' → 2 * (K₁ + w₁) + 4 * b + 2 ≤ b * m' := fun m' h' => by
    have := Nat.mul_le_mul_left b h'
    nlinarith
  have hB : ∀ m' : ℕ, 2 * k + 2 ≤ m' →
      2 * ((K₁ + w₁) * q) + 4 * (b * q) + 2 * q ≤ b * m' * q := fun m' h' => by
    have := Nat.mul_le_mul_right q (hA m' h')
    nlinarith
  have hn : 2 * ((K₁ + w₁) * q + 1 + 1) < b * m₀ * q := by have := hB m₀ hk₀; omega
  have hN : 2 * ((K₁ + w₁) * q + 1 + 1) < b * m * q := by have := hB m hk; omega
  have hn' : 2 * ((K₁ + w₁) * q) + 2 * (b * q) < b * m₀ * q := by have := hB m₀ hk₀; omega
  have hN' : 2 * ((K₁ + w₁) * q) + 2 * (b * q) < b * m * q := by have := hB m hk; omega
  set o := unitCentre b m c with ho
  set cs := centreSite b q m c with hcs
  set cs₀ := centreSite b q m₀ c₀ with hcs₀
  set a := atCentres b q m (startStr s w) with ha
  set a₀ := atCentres b q m₀ (startStr s w₀) with ha₀
  set G := scatResolvent (startHam s t m w) a s.E 0 with hG
  set G₀ := scatResolvent (startHam s t m₀ w₀) a₀ s.E 0 with hG₀
  have hκo : contactSite (b * m) q o = cs := rowEnergy_contact_centre c
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans h.inv
  -- the coefficients agree on the annulus
  have hagree : ∀ x : Site (b * m₀ * q), K₁ * q ≤ torusDist x cs₀ + w₁ * q →
      torusDist x cs₀ ≤ K₁ * q + w₁ * q →
      gluePot b q m s.M (fun d => (w d).2.2) (nearMap (b * m₀ * q) (b * m * q) cs₀ cs x) =
          gluePot b q m₀ s.M (fun d => (w₀ d).2.2) x ∧
        a (nearMap (b * m₀ * q) (b * m * q) cs₀ cs x) = a₀ x := by
    intro x hx1 hx2
    have hx3 : torusDist x cs₀ ≤ (K₁ + w₁) * q := by rwa [add_mul]
    obtain ⟨h1, h2, h3⟩ := nearMap_tile c₀ c (K := (K₁ + w₁) * q) hn' hN' hx3
    have hd : torusDist (tileOf b q m₀ x) c₀ ≤ k := by
      have : b * q * torusDist (tileOf b q m₀ x) c₀ ≤ b * q * k := by
        have := Nat.mul_le_mul_right q hK
        nlinarith
      exact Nat.le_of_mul_le_mul_left this hbq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hring : tileOf b q m₀ x ∈ ringTiles b q m₀ c₀ ((K₁ : ℝ) - w₁) ((K₁ : ℝ) + w₁) := by
      refine ⟨x, rfl, ?_, ?_⟩
      · unfold unitDist
        rw [le_div_iff₀ hq', ← hcs₀]
        have : (K₁ : ℝ) * q ≤ (torusDist x cs₀ : ℝ) + w₁ * q := by exact_mod_cast hx1
        linarith
      · unfold unitDist
        rw [div_le_iff₀ hq', ← hcs₀]
        have : (torusDist x cs₀ : ℝ) ≤ K₁ * q + w₁ * q := by exact_mod_cast hx2
        linarith
    have hw' := hw _ hd hring
    constructor
    · unfold gluePot
      rw [h1, h2]
      dsimp only
      rw [hw']
    · simp only [ha, ha₀]
      unfold atCentres startStr
      rw [h1, h2, hw']
  have hfar : ∀ x y : Site (b * m₀ * q), w₁ * q ≤ torusDist x y → ‖G₀ x y‖ ≤ ε := by
    intro x y hxy
    refine h₀.far x y (hr.trans ?_)
    unfold unitDist
    rw [le_div_iff₀ (by exact_mod_cast hqpos)]
    exact_mod_cast hxy
  have hcol := clean_column (o := cs₀) (o' := cs) (K := (K₁ + w₁) * q + 1) hn hN h₀.unit h.unit hε
    (K₁ := K₁ * q) (w := w₁ * q) (Nat.mul_pos hw₁ hqpos) (Nat.mul_le_mul_right q hw₂)
    (by rw [add_mul]; exact Nat.lt_succ_self _) hagree hfar
  have hfar2 : ∑ y, (if K₁ * q < torusDist y cs then ‖G y cs‖ ^ 2 else 0) ≤
      (8 * Γ ^ 3 * ((b * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 := by
    refine hcol.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h1 : ‖G‖ ≤ Γ := h.inv
    have h2 : ‖scatArg (startHam s t m₀ w₀) a₀ s.E 0‖ ≤ Γ := h₀.arg
    have h3 : ‖G‖ ^ 2 * ‖scatArg (startHam s t m₀ w₀) a₀ s.E 0‖ ≤ Γ ^ 3 := by
      rw [pow_succ Γ 2]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (norm_nonneg _) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hε
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hU := rowEnergy_units_unitary (s := s) (t := t) hp.1 hσ.1 m w
  have hsplit : rowEnergy s t m c w =
      (∑ j, scatW (startUnits s t m w) o j *
        (if torusDist j o ≤ K₁ then chordSq (b * m) o j else 0)) +
      ∑ j, (if K₁ < torusDist j o then
        scatW (startUnits s t m w) o j * chordSq (b * m) o j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ho]
    by_cases hj : torusDist j o ≤ K₁
    · rw [ite_eq_left hj, ite_eq_right (not_lt.2 hj), add_zero]
    · rw [ite_eq_right hj, ite_eq_left (not_le.1 hj), mul_zero, zero_add]
  have hnear : (∑ j, scatW (startUnits s t m w) o j *
      (if torusDist j o ≤ K₁ then chordSq (b * m) o j else 0)) ≤ 8 * (K₁ + 1 : ℝ) ^ 2 := by
    refine rowEnergy_weight_le hU _ (by positivity) (by simp [rowEnergy_chord_self]) fun j => ?_
    split_ifs with hj
    · refine (rowEnergy_chord_dist _ _).trans ?_
      rw [rowEnergy_dist_comm]
      have : (torusDist j o : ℝ) ≤ K₁ + 1 := by
        have : torusDist j o ≤ K₁ + 1 := Nat.le_succ_of_le hj
        exact_mod_cast this
      gcongr
    · positivity
  have htail : ∑ j, (if K₁ < torusDist j o then
      scatW (startUnits s t m w) o j * chordSq (b * m) o j else 0) ≤
      256 * ((b * m : ℕ) : ℝ) ^ 2 * (Γ ^ 3 * ((b * m₀ * q : ℕ) : ℝ) ^ 2 * ε) ^ 2 := by
    set κ := contactSite (b * m) q with hκ
    have h1 : ∀ j : Site (b * m), (if K₁ < torusDist j o then
        scatW (startUnits s t m w) o j * chordSq (b * m) o j else 0) ≤
        4 * ((b * m : ℕ) : ℝ) ^ 2 *
          (if K₁ * q < torusDist (κ j) cs then ‖G (κ j) cs‖ ^ 2 else 0) := fun j => by
      by_cases hj : K₁ < torusDist j o
      · have hj' : K₁ * q < torusDist (κ j) cs := by
          rw [← hκo, hκ, rowEnergy_contact_dist, mul_comm q]
          exact Nat.mul_lt_mul_of_pos_right hj hqpos
        rw [ite_eq_left hj, ite_eq_left hj']
        have h2 : ‖(startUnits s t m w - 1) o j‖ ≤ 2 * ‖G (κ j) cs‖ := by
          rw [rowEnergy_units_symm, rowEnergy_units_entry s t m w h.off,
            show contactSite (b * m) q o = cs from hκo]
          exact rowEnergy_entry_le _ (rowEnergy_str_le hp.2 hσ.2 w) _ _ _
        unfold scatW
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 2) (rowEnergy_chord_diam _ _)
          (rowEnergy_chord_nonneg _ _) (sq_nonneg _)).trans_eq ?_
        ring
      · rw [ite_eq_right hj]
        refine mul_nonneg (by positivity) ?_
        split_ifs
        exacts [sq_nonneg _, le_rfl]
    have h3 : ∑ j : Site (b * m), (if K₁ * q < torusDist (κ j) cs then ‖G (κ j) cs‖ ^ 2 else 0) ≤
        ∑ y, (if K₁ * q < torusDist y cs then ‖G y cs‖ ^ 2 else 0) := by
      rw [← Finset.sum_image (s := Finset.univ) (g := κ)
        (f := fun y => if K₁ * q < torusDist y cs then ‖G y cs‖ ^ 2 else 0)
        rowEnergy_contact_inj.injOn]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ?_
      split_ifs
      exacts [sq_nonneg _, le_rfl]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h3.trans hfar2) (by positivity)).trans_eq ?_
    ring
  rw [hsplit]
  exact add_le_add hnear htail

end

end AndersonEdge
