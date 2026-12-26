module

public import AndersonEdge.Removal.Start
public import AndersonEdge.Shift.PointCompare
public import AndersonEdge.Shift.ScatAlgebra

/-!
# Comparison of the time-zero energies at two meshes

(62.3) [disp:point-bridge:3], stated by the index of the contacts, so that the unit of the fine mesh
may differ from the unit of the coarse one by a dilation (§66.2). The energies of the fine law and
of its projection are means over one law of flags and fields.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission

/-- The squared displacement of `S(F)` on the set `T` of contacts, with the chords of the torus of
side `100 m` units (§62.2 [ss:point-bridge:2]). -/
def flagEnergy (m : ℕ) [NeZero m] (σ : ℝ) (F : Matrix (Site m) (Site m) ℝ) (T : Site m → Bool) :
    ℝ :=
  ∑ i : {c // T c = true}, ∑ j : {c // T c = true},
    chordSq (100 * m) (unitCentre 100 m i) (unitCentre 100 m j) *
      ‖scatOf σ (F.submatrix Subtype.val Subtype.val) i j‖ ^ 2

/-! ### The squared displacement on a set of contacts -/

section Flag

variable {m : ℕ} [NeZero m]

/-- Each row of a unitary matrix has mass one. -/
private theorem meshCompare_row {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h1 : ((∑ j, ‖S i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact_mod_cast h1

private theorem meshCompare_card (T : Site m → Bool) :
    (Fintype.card {c // T c = true} : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h : Fintype.card {c // T c = true} ≤ m ^ 2 := by
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, ZMod.card, sq]
  exact_mod_cast h

omit [NeZero m] in
private theorem meshCompare_symm {F : Matrix (Site m) (Site m) ℝ} (hF : Fᵀ = F)
    (T : Site m → Bool) :
    (F.submatrix (Subtype.val : {c // T c = true} → Site m)
      (Subtype.val : {c // T c = true} → Site m))ᵀ = F.submatrix Subtype.val Subtype.val := by
  rw [Matrix.transpose_submatrix, hF]

/-- A principal submatrix does not have a larger operator norm. -/
private theorem meshCompare_norm_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop)
    [DecidablePred p] (A : Matrix ι ι ℂ) :
    ‖A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι)‖ ≤ ‖A‖ := by
  obtain ⟨J, hJ⟩ : ∃ J : Matrix ι {i // p i} ℂ, J = (1 : Matrix ι ι ℂ).submatrix id Subtype.val :=
    ⟨_, rfl⟩
  have h1 : Jᴴ * J = 1 := by
    rw [hJ, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Subtype.ext_iff]
  have h2 : ‖J‖ ≤ 1 := by
    have h3 := Matrix.l2_opNorm_conjTranspose_mul_self J
    have h4 : ‖(1 : Matrix {i // p i} {i // p i} ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
    rw [h1] at h3
    nlinarith [norm_nonneg J]
  have h5 : A.submatrix (Subtype.val : {i // p i} → ι) (Subtype.val : {i // p i} → ι) =
      Jᴴ * A * J := by
    rw [hJ, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    ext k l
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [h5]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rwa [Matrix.l2_opNorm_conjTranspose]

/-- The squared displacement is the sum over the four chord coordinates,
§62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_coord (σ : ℝ) (F : Matrix (Site m) (Site m) ℝ) (T : Site m → Bool) :
    flagEnergy m σ F T = ∑ ν : Fin 4, ∑ i : {c // T c = true}, ∑ j : {c // T c = true},
      (chordCoord (100 * m) ν (unitCentre 100 m i) - chordCoord (100 * m) ν (unitCentre 100 m j)) ^
        2 * ‖scatOf σ (F.submatrix Subtype.val Subtype.val) i j‖ ^ 2 := by
  unfold flagEnergy
  simp only [chordSq_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem meshCompare_coord_le (N : ℕ) [NeZero N] (ν : Fin 4) (x : Site N) :
    |chordCoord N ν x| ≤ (N : ℝ) / Real.pi := by
  have h0 : 0 ≤ (N : ℝ) / Real.pi := by positivity
  unfold chordCoord
  rw [abs_mul, abs_of_nonneg h0]
  refine mul_le_of_le_one_right h0 ?_
  fin_cases ν
  exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _, Real.abs_cos_le_one _,
    Real.abs_sin_le_one _]

/-- The triangle inequality in four coordinates. -/
private theorem meshCompare_four {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e) (f g : Fin 4 → ℝ)
    (hf : ∀ ν, 0 ≤ f ν) (hg : ∀ ν, 0 ≤ g ν)
    (h : ∀ ν, Real.sqrt (f ν) ≤ K * Real.sqrt (g ν) + e) :
    Real.sqrt (∑ ν, f ν) ≤ K * Real.sqrt (∑ ν, g ν) + 2 * e := by
  have hG : 0 ≤ ∑ ν, g ν := Finset.sum_nonneg fun ν _ => hg ν
  have hs := Real.sq_sqrt hG
  have h0 := Real.sqrt_nonneg (∑ ν, g ν)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ ν, f ν ≤ K ^ 2 * g ν + 2 * K * e * Real.sqrt (g ν) + e ^ 2 := fun ν => by
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h ν) 2
    rw [Real.sq_sqrt (hf ν)] at h2
    have h3 := Real.sq_sqrt (hg ν)
    calc f ν ≤ (K * Real.sqrt (g ν) + e) ^ 2 := h2
      _ = K ^ 2 * Real.sqrt (g ν) ^ 2 + 2 * K * e * Real.sqrt (g ν) + e ^ 2 := by ring
      _ = _ := by rw [h3]
  have h4 : ∑ ν, Real.sqrt (g ν) ≤ 2 * Real.sqrt (∑ ν, g ν) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun ν => Real.sqrt (g ν))
    simp only [Real.sq_sqrt (hg _), Finset.card_univ, Fintype.card_fin] at h5
    rw [mul_pow, hs]
    refine h5.trans (le_of_eq ?_)
    norm_num
  calc ∑ ν, f ν ≤ ∑ ν, (K ^ 2 * g ν + 2 * K * e * Real.sqrt (g ν) + e ^ 2) :=
        Finset.sum_le_sum fun ν _ => h1 ν
    _ = K ^ 2 * (∑ ν, g ν) + 2 * K * e * (∑ ν, Real.sqrt (g ν)) + 4 * e ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    _ ≤ K ^ 2 * (∑ ν, g ν) + 2 * K * e * (2 * Real.sqrt (∑ ν, g ν)) + 4 * e ^ 2 := by gcongr
    _ = (K * Real.sqrt (∑ ν, g ν) + 2 * e) ^ 2 := by
        rw [add_sq, mul_pow, hs]
        ring

end Flag

/-- The squared displacement is at most `R⁴`, `R = 100 m`, by unitarity
(§62.2 [ss:point-bridge:2]). -/
theorem flagEnergy_mem (m : ℕ) [NeZero m] (σ : ℝ) {F : Matrix (Site m) (Site m) ℝ} (hF : Fᵀ = F)
    (T : Site m → Bool) :
    0 ≤ flagEnergy m σ F T ∧ flagEnergy m σ F T ≤ ((100 * m : ℕ) : ℝ) ^ 4 := by
  have hchord : ∀ x y : Site (100 * m), 0 ≤ chordSq (100 * m) x y := fun x y => by
    rw [chordSq_eq_sum]
    exact Finset.sum_nonneg fun ν _ => sq_nonneg _
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hchord _ _) (sq_nonneg _), ?_⟩
  have hS := scatOf_mem_unitary σ (meshCompare_symm hF T)
  have hπ := Real.pi_gt_three
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((100 * m : ℕ) : ℝ) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ Nat.cast_nonneg _
  have hmR : (m : ℝ) ^ 2 ≤ R ^ 2 := by
    refine pow_le_pow_left₀ (Nat.cast_nonneg m) ?_ 2
    rw [hR]
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hd : 8 * R ^ 2 / Real.pi ^ 2 ≤ R ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h9 : 8 ≤ Real.pi ^ 2 := by nlinarith
    nlinarith [sq_nonneg R]
  unfold flagEnergy
  rw [← hR]
  calc _ ≤ ∑ i : {c // T c = true}, ∑ j : {c // T c = true},
        R ^ 2 * ‖scatOf σ (F.submatrix Subtype.val Subtype.val) i j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine (chordSq_le_diam _ _).trans ?_
        rw [← hR]
        exact hd
    _ = (Fintype.card {c // T c = true} : ℝ) * R ^ 2 := by
        simp only [← Finset.mul_sum, meshCompare_row hS, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
    _ ≤ R ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_right ((meshCompare_card T).trans hmR) (sq_nonneg R)
    _ = R ^ 4 := by ring

/-- The comparison of the squared displacements on every set of contacts
(§62.2 [ss:point-bridge:2]): `ε` is the error of (62.1) [disp:point-bridge:1] and `b` its scalar. -/
theorem flagEnergy_le (m : ℕ) [NeZero m] {σ b ε : ℝ} (hσ : 0 ≤ σ)
    {F F' : Matrix (Site m) (Site m) ℝ} (hF : Fᵀ = F) (hF' : F'ᵀ = F')
    (hε : ‖(F - F' - b • 1).map fun r => (r : ℂ)‖ ≤ ε) (T : Site m → Bool) :
    Real.sqrt (flagEnergy m σ F T) ≤ (1 + σ * |b|) ^ 2 * Real.sqrt (flagEnergy m σ F' T) +
      σ * ε * ((100 * m : ℕ) : ℝ) ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hsub : (F.submatrix (Subtype.val : {c // T c = true} → Site m)
        (Subtype.val : {c // T c = true} → Site m) -
      F'.submatrix Subtype.val Subtype.val - b • 1).map (fun r => (r : ℂ)) =
      ((F - F' - b • 1).map fun r => (r : ℂ)).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, Subtype.ext_iff]
  have hε' := (congrArg norm hsub).le.trans ((meshCompare_norm_sub _ _).trans hε)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((100 * m : ℕ) : ℝ) := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hRm : R = 100 * m := by rw [hR]; push_cast; ring
  have hR0 : 0 ≤ R := by rw [hRm]; positivity
  have key := fun ν : Fin 4 => scatOf_compare hσ (meshCompare_symm hF T)
    (meshCompare_symm hF' T) hε'
    (x := fun i => chordCoord (100 * m) ν (unitCentre 100 m i)) (X := R / Real.pi)
    fun i => hR ▸ meshCompare_coord_le _ ν _
  have h4 := meshCompare_four (K := (1 + σ * |b|) ^ 2)
    (e := 4 * σ * ε * (R / Real.pi) * Real.sqrt (Fintype.card {c // T c = true})) (sq_nonneg _)
    (by positivity) _ _ (fun ν => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun ν => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) key
  rw [← meshCompare_coord, ← meshCompare_coord] at h4
  refine h4.trans (add_le_add_right ?_ _)
  have hc : Real.sqrt (Fintype.card {c // T c = true}) ≤ m :=
    Real.sqrt_le_iff.2 ⟨hm0, meshCompare_card T⟩
  have hp : R / Real.pi ≤ R := div_le_self hR0 (by linarith [Real.pi_gt_three])
  rw [← hR]
  calc 2 * (4 * σ * ε * (R / Real.pi) * Real.sqrt (Fintype.card {c // T c = true}))
      ≤ 2 * (4 * σ * ε * R * m) := by gcongr
    _ = σ * ε * (R * (8 * m)) := by ring
    _ ≤ σ * ε * (R * R) := by
        gcongr
        rw [hRm]
        linarith
    _ = σ * ε * R ^ 2 := by ring

/-! ### The contacts in sites and in units -/

section Contacts

open Anderson2D.Sampling

variable {q m : ℕ} [NeZero q] [NeZero m]

omit [NeZero q] in
private theorem meshCompare_unit_val (a : ZMod m) :
    ((a.val * 100 + 100 / 2 : ℕ) : ZMod (100 * m)).val = a.val * 100 + 100 / 2 := by
  have h1 := ZMod.val_lt a
  exact ZMod.val_natCast_of_lt (by omega)

private theorem meshCompare_site_val (a : ZMod m) :
    ((a.val * (100 * q) + 100 / 2 * q : ℕ) : ZMod (100 * m * q)).val =
      (a.val * 100 + 100 / 2) * q := by
  have h1 := ZMod.val_lt a
  have e : a.val * (100 * q) + 100 / 2 * q = (a.val * 100 + 100 / 2) * q := by ring
  rw [e]
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_neZero q))

omit [NeZero q] in
/-- The centre of a tile is the lattice site of its unit. -/
private theorem meshCompare_contact (c : Site m) :
    contactSite (100 * m) q (unitCentre 100 m c) = centreSite 100 q m c := by
  unfold contactSite unitCentre centreSite
  simp only [meshCompare_unit_val]
  have e : ∀ n : ℕ, (n * 100 + 100 / 2) * q = n * (100 * q) + 100 / 2 * q := fun n => by ring
  rw [e, e]

private theorem meshCompare_contact_inj : Function.Injective (contactSite (100 * m) q) := by
  have key : ∀ u v : ZMod (100 * m),
      ((u.val * q : ℕ) : ZMod (100 * m * q)) = ((v.val * q : ℕ) : ZMod (100 * m * q)) → u = v :=
    fun u v h => by
      have hq := Nat.pos_of_neZero q
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt u) hq),
        ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt v) hq)] at h1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hq h1)
  intro x y h
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

omit [NeZero q] in
private theorem meshCompare_unit_inj : Function.Injective (unitCentre 100 m) := by
  intro c c' h
  have h1 := meshCompare_contact (q := 1) c
  rw [h, meshCompare_contact] at h1
  exact (masked_centre_injective h1).symm

/-- The chord of two centres on the sites is `q` times the chord on the units,
§62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_chord (c c' : Site m) :
    chordSq (100 * m * q) (centreSite 100 q m c) (centreSite 100 q m c') =
      (q : ℝ) ^ 2 * chordSq (100 * m) (unitCentre 100 m c) (unitCentre 100 m c') := by
  have hN : ((100 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (100 * m)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have key : ∀ k : ℕ, 2 * Real.pi * ((k * q : ℕ) : ℝ) / ((100 * m * q : ℕ) : ℝ) =
      2 * Real.pi * (k : ℝ) / ((100 * m : ℕ) : ℝ) := fun k => by
    rw [Nat.cast_mul k q, Nat.cast_mul (100 * m) q, ← mul_assoc, mul_div_mul_right _ _ hq]
  have hs : ((100 * m * q : ℕ) : ℝ) = ((100 * m : ℕ) : ℝ) * q := Nat.cast_mul _ _
  simp only [chordSq, centreSite, unitCentre, meshCompare_site_val, meshCompare_unit_val, key]
  rw [hs]
  ring

/-- The energy of a scattering matrix whose nontrivial block is `S(F)` up to conjugation: the
diagonal does not contribute, §62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_energy {L : ℕ} [NeZero L] {S : Matrix (Site L) (Site L) ℂ} {k σ : ℝ}
    {F : Matrix (Site m) (Site m) ℝ} {T : Site m → Bool} {κ : Site m → Site L}
    (hκ : Function.Injective κ)
    (hchord : ∀ c c', chordSq L (κ c) (κ c') =
      k * chordSq (100 * m) (unitCentre 100 m c) (unitCentre 100 m c'))
    (h0 : ∀ x y, x ∉ Set.range (fun i : {c // T c = true} => κ i) ∨
      y ∉ Set.range (fun i : {c // T c = true} => κ i) → (S - 1) x y = 0)
    (hS : ∀ i j : {c // T c = true},
      ‖S (κ i) (κ j)‖ = ‖scatOf σ (F.submatrix Subtype.val Subtype.val) i j‖) :
    transEnergy S = k * flagEnergy m σ F T := by
  have hinj : Function.Injective (fun i : {c // T c = true} => κ i) :=
    hκ.comp Subtype.val_injective
  have hz : ∀ x y, x ∉ Set.range (fun i : {c // T c = true} => κ i) ∨
      y ∉ Set.range (fun i : {c // T c = true} => κ i) → ‖(S - 1) x y‖ ^ 2 * chordSq L x y = 0 :=
    fun x y h => by rw [h0 x y h, norm_zero, zero_pow two_ne_zero, zero_mul]
  unfold transEnergy flagEnergy
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective _ hinj _ _ (fun x hx => Finset.sum_eq_zero fun y _ =>
    hz x y (Or.inl hx)) fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective _ hinj _ _ (fun y hy => hz _ y (Or.inr hy)) fun j => ?_
  rw [hchord, ← hS]
  by_cases hij : i = j
  · subst hij
    have hd : chordSq (100 * m) (unitCentre 100 m i) (unitCentre 100 m i) = 0 := by
      rw [chordSq_eq_sum]
      exact Finset.sum_eq_zero fun ν _ => by rw [sub_self, zero_pow two_ne_zero]
    rw [hd]
    ring
  · have hne : κ i ≠ κ j := fun h => hij (hinj h)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
    ring

private theorem meshCompare_ham_symm {L : ℕ} [NeZero L] (v : Site L → ℝ) :
    (torusHam L v)ᵀ = torusHam L v := by
  have h : ∀ x y : Site L, (Anderson2D.hopping L y x).re = (Anderson2D.hopping L x y).re :=
    fun x y => by
      have h1 := congrArg Complex.re ((Anderson2D.hopping_isHermitian (l := L)).apply x y)
      rwa [Complex.star_def, Complex.conj_re] at h1
  unfold torusHam
  rw [Matrix.transpose_add, Matrix.diagonal_transpose]
  refine congrArg (· + Matrix.diagonal v) ?_
  ext x y
  exact h x y

/-- The scattering matrix on the sites with the strength `σ` at the contacts of `T`: its block is
`S(F)` up to conjugation, and it is the identity elsewhere, §62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_sites {σ a u : ℝ} (hσ : 0 ≤ σ) {V : Site (100 * m * q) → ℝ}
    (hu : IsUnit (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V).det) (T : Site m → Bool) :
    (∀ i j : {c // T c = true}, ‖scatMatrix (torusHam (100 * m * q) fun x => a * V x)
        (atCentres 100 q m fun c => if T c = true then σ else 0) (meshEnergy a u) 0
        (centreSite 100 q m i) (centreSite 100 q m j)‖ =
      ‖scatOf σ ((contactInv q m a u V).submatrix Subtype.val Subtype.val) i j‖) ∧
    ∀ x y, x ∉ Set.range (fun i : {c // T c = true} => centreSite 100 q m i) ∨
      y ∉ Set.range (fun i : {c // T c = true} => centreSite 100 q m i) →
      (scatMatrix (torusHam (100 * m * q) fun x => a * V x)
        (atCentres 100 q m fun c => if T c = true then σ else 0) (meshEnergy a u) 0 - 1) x y =
          0 := by
  have hp : meshEnergy a u • (1 : Matrix (Site (100 * m * q)) (Site (100 * m * q)) ℝ) -
      torusHam (100 * m * q) (fun x => a * V x) =
        sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V := by
    unfold sitePencil meshEnergy
    rfl
  have h := scatMatrix_scatOf (ι := {c // T c = true}) (σ := σ)
    (H := torusHam (100 * m * q) fun x => a * V x) (meshCompare_ham_symm _) (E := meshEnergy a u) hσ
    (by rw [hp]; exact hu) (κ := fun i => centreSite 100 q m i)
    (masked_centre_injective.comp Subtype.val_injective)
    (a := atCentres 100 q m fun c => if T c = true then σ else 0)
    (fun i => by rw [masked_atCentres_centre, ite_eq_left i.property])
    (fun x hx => by
      by_cases ht : tilePos 100 q m x = tileCtr 100 q
      · have hc := (masked_centre_iff x).1 ht
        rw [hc, masked_atCentres_centre]
        refine ite_eq_right fun hT => hx ⟨⟨_, hT⟩, hc.symm⟩
      · exact masked_atCentres_off _ ht)
  refine ⟨fun i j => ?_, h.2⟩
  rw [h.1 i j, RCLike.norm_conj, hp]
  unfold contactInv
  rw [Matrix.submatrix_submatrix]
  rfl

end Contacts

/-! ### Measurability -/

section Meas

open Anderson2D.Sampling

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem meshCompare_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℝ} (hA : ∀ i j, Measurable fun w => A w i j) :
    Measurable fun w => (A w).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hA _ _)

private theorem meshCompare_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℝ} (hA : ∀ i j, Measurable fun w => A w i j) (i j : ι) :
    Measurable fun w => (A w)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (meshCompare_meas_det hA).inv.mul (meshCompare_meas_det fun k l => ?_)
  by_cases h : k = j
  · simp only [Matrix.updateRow_apply, h, ite_true]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hA k l

private theorem meshCompare_meas_pencil {N : ℕ} [NeZero N] {V : Ω → Site N → ℝ}
    (hV : ∀ x, Measurable fun w => V w x) (h d : ℝ) (x y : Site N) :
    Measurable fun w => sitePencil h d (V w) x y := by
  simp only [sitePencil, torusHam, Matrix.sub_apply, Matrix.add_apply]
  refine measurable_const.sub (measurable_const.add ?_)
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    exact measurable_const.mul (hV x)
  · simp only [Matrix.diagonal_apply_ne _ hxy]
    exact measurable_const

private theorem meshCompare_meas_contact {q m : ℕ} [NeZero q] [NeZero m]
    {V : Ω → Site (100 * m * q) → ℝ} (hV : ∀ x, Measurable fun w => V w x) (a u : ℝ)
    (i j : Site m) : Measurable fun w => contactInv q m a u (V w) i j := by
  simp only [contactInv, Matrix.submatrix_apply]
  exact meshCompare_meas_inv (meshCompare_meas_pencil hV _ _) _ _

/-- The squared displacement is measurable in the inverse and in the set of contacts. -/
private theorem meshCompare_meas_flag {m : ℕ} [NeZero m] (σ : ℝ)
    {F : Ω → Matrix (Site m) (Site m) ℝ} (hF : ∀ i j, Measurable fun w => F w i j)
    {T : Ω → Site m → Bool} (hT : Measurable T) :
    Measurable fun w => flagEnergy m σ (F w) (T w) := by
  have h1 : ∀ T₀ : Site m → Bool, Measurable fun w => flagEnergy m σ (F w) T₀ := fun T₀ => by
    unfold flagEnergy
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (Measurable.pow_const (Measurable.norm ?_) 2)
    simp only [scatOf, Matrix.sub_apply, Matrix.smul_apply]
    refine (Measurable.const_smul (matrix_inv_measurable (fun k l => ?_) i j) (2 : ℂ)).sub
      measurable_const
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply,
      smul_eq_mul]
    exact measurable_const.sub (measurable_const.mul (Complex.measurable_ofReal.comp (hF _ _)))
  have h2 : (fun w => flagEnergy m σ (F w) (T w)) = fun w => ∑ T₀ : Site m → Bool,
      if T w = T₀ then flagEnergy m σ (F w) T₀ else 0 := by
    funext w
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [h2]
  exact Finset.measurable_sum _ fun T₀ _ =>
    Measurable.ite (hT (measurableSet_singleton T₀)) (h1 T₀) measurable_const

private theorem meshCompare_meas_glue {q m : ℕ} [NeZero q] {w : Ω → Site m → TileField (100 * q)}
    (hw : ∀ c, Measurable fun x => w x c) (x : Site (100 * m * q)) :
    Measurable fun z => gluePot 100 q m 1 (w z) x := by
  unfold gluePot
  exact ((measurable_pi_apply _).comp (hw _)).div_const _

private theorem meshCompare_meas_avg (P Q r : ℕ) : Measurable (cellAvg P Q r) := by
  refine Measurable.of_eval fun x => ?_
  unfold cellAvg
  refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
  split_ifs
  · exact measurable_pi_apply y
  · exact measurable_const

end Meas

/-! ### The pencil is invertible almost surely -/

section Null

open Anderson2D.Sampling

/-- `K = h⁻² (E - H)` and `E - H` are invertible together, §62.1 [ss:point-bridge:1]. -/
private theorem meshCompare_unit {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) {u : ℝ} {V : Site N → ℝ}
    (hK : IsUnit (meshK h u V).det) :
    IsUnit (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).det := by
  have hhop : ∀ x y : Site N, (((Anderson2D.hopping N x y).re : ℝ) : ℂ) = hopping N x y := by
    intro x y
    have hre (p : Prop) [Decidable p] :
        (((if p then (1 : ℂ) else 0).re : ℝ) : ℂ) = if p then (1 : ℂ) else 0 := by
      split_ifs <;> simp
    simp only [Anderson2D.hopping, hopping, Matrix.of_apply, Complex.add_re, Complex.ofReal_add,
      hre]
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e : meshK h u V = (((h ^ 2)⁻¹ : ℝ) : ℂ) •
      (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V).map Complex.ofRealHom := by
    rw [(meshK_eq hh u V).1]
    generalize Real.log (1 / h) / (2 * Real.pi) - u = d
    ext x y
    simp only [sitePencil, torusHam, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.map_apply, smul_eq_mul, Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, hhop]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      push_cast
      field_simp
      ring
    · simp only [Matrix.one_apply_ne hxy, Matrix.diagonal_apply_ne _ hxy]
      push_cast
      ring
  rw [isUnit_iff_ne_zero] at hK ⊢
  intro h0
  refine hK ?_
  have hd := RingHom.map_det Complex.ofRealHom
    (sitePencil h (Real.log (1 / h) / (2 * Real.pi) - u) V)
  rw [h0, map_zero] at hd
  rw [e, Matrix.det_smul]
  exact mul_eq_zero_of_right _ hd.symm

variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

/-- Almost surely both pencils of the refinement are invertible, §62.1 [ss:point-bridge:1]. -/
private theorem meshCompare_unit_ae {ρ : Measure (Bool × TileField (100 * (q * q')))}
    (hρ : IsProbabilityMeasure ρ)
    (hle : ρ.map Prod.snd ≤ ENNReal.ofReal (3 / 2) • tileGauss (100 * (q * q'))) {h : ℝ}
    (hh : 0 < h) (u : ℝ) :
    (∀ᵐ g ∂(Measure.pi fun _ : Site m => ρ), IsUnit (sitePencil h
      (Real.log (1 / h) / (2 * Real.pi) - u) (gluePot 100 q m 1 fun c =>
        cellAvg (100 * (q * q')) (100 * q) q' (g c).2)).det) ∧
    ∀ᵐ g ∂(Measure.pi fun _ : Site m => ρ), IsUnit (sitePencil h
      (Real.log (1 / h) / (2 * Real.pi) - u) (gluePot 100 q' m 1 fun c =>
        cellAvg (100 * (q * q')) (100 * q') q (g c).2)).det := by
  have hμ : IsProbabilityMeasure (ρ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hρ
  obtain ⟨hS, hc, hc', -⟩ := refine_pieces (q := q) (q' := q') (m := m)
  have hν := (refine_law (m := m) hμ hle).1
  have hsnd : Measurable fun (g : Site m → Bool × TileField (100 * (q * q'))) c => (g c).2 :=
    Measurable.of_eval fun c => measurable_snd.comp (measurable_pi_apply c)
  have hmap : (Measure.pi fun _ : Site m => ρ).map (fun g c => (g c).2) =
      Measure.pi fun _ : Site m => ρ.map Prod.snd :=
    Measure.pi_map_pi fun _ => measurable_snd.aemeasurable
  have hglue : Measurable (gluePot 100 (q * q') m 1) :=
    Measurable.of_eval fun x => meshCompare_meas_glue (fun c => measurable_pi_apply c) x
  have key : ∀ {n : ℕ} [NeZero n] {c : Site (100 * m * (q * q')) → Site n},
      IsRefined n (meshCell (100 * m * (q * q'))) c →
      ∀ᵐ g ∂(Measure.pi fun _ : Site m => ρ), IsUnit (sitePencil h
        (Real.log (1 / h) / (2 * Real.pi) - u) (meshField (meshCell (100 * m * (q * q'))) c
          (gluePot 100 (q * q') m 1 fun c => (g c).2))).det := fun hc => by
    have h1 := ae_of_ae_map hglue.aemeasurable (mesh_ae_isUnit hS hc hν hh u)
    rw [← hmap] at h1
    exact (ae_of_ae_map hsnd.aemeasurable h1).mono fun g hg => meshCompare_unit hh hg
  refine ⟨(key hc).mono fun g hg => ?_, (key hc').mono fun g hg => ?_⟩
  · rwa [(refine_field (q := q) (q' := q') (m := m) fun c => (g c).2).1] at hg
  · rwa [(refine_field (q := q) (q' := q') (m := m) fun c => (g c).2).2] at hg

end Null

/-! ### The means over flags and fields -/

section Flags

open Anderson2D.Sampling

variable {q m : ℕ} [NeZero q] [NeZero m]

/-- A mean over tiles whose status and field have the law of a flag and an average: the status is
`k` on the flag and `0` off it. -/
private theorem meshCompare_transfer {P : ℕ} {Lab : Type*} [MeasurableSpace Lab]
    {L : Measure (Fin 3 × (Lab × TileField (100 * q)))} (hL : IsProbabilityMeasure L)
    {ρ : Measure (Bool × TileField P)} (hρ : IsProbabilityMeasure ρ)
    {avg : TileField P → TileField (100 * q)} (havg : Measurable avg) {k : Fin 3} (hk : k ≠ 0)
    (hlaw : ρ.map (fun w => (if w.1 then k else 0, avg w.2)) = L.map fun w => (w.1, w.2.2))
    {σ a u : ℝ}
    (hunit : ∀ᵐ g ∂(Measure.pi fun _ : Site m => ρ), IsUnit (sitePencil a
      (Real.log (1 / a) / (2 * Real.pi) - u) (gluePot 100 q m 1 fun c => avg (g c).2)).det)
    {G : (Site m → Fin 3 × (Lab × TileField (100 * q))) → ℝ}
    (hG : ∀ᵐ w ∂(Measure.pi fun _ : Site m => L), (∀ c, (w c).1 = k ∨ (w c).1 = 0) →
      IsUnit (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u)
        (gluePot 100 q m 1 fun c => (w c).2.2)).det →
      G w = flagEnergy m σ (contactInv q m a u (gluePot 100 q m 1 fun c => (w c).2.2))
        fun c => decide ((w c).1 = k)) :
    ∫ w, G w ∂(Measure.pi fun _ : Site m => L) =
      ∫ g, flagEnergy m σ (contactInv q m a u (gluePot 100 q m 1 fun c => avg (g c).2))
        (fun c => (g c).1) ∂(Measure.pi fun _ : Site m => ρ) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Bool × TileField P → Fin 3 × TileField (100 * q),
    φ = fun w => (if w.1 then k else 0, avg w.2) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin 3 × (Lab × TileField (100 * q)) → Fin 3 × TileField (100 * q),
    ψ = fun w => (w.1, w.2.2) := ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    exact (Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
      measurable_const).prodMk (havg.comp measurable_snd)
  have hψm : Measurable ψ := by
    rw [hψ]
    exact measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [← hφ, ← hψ] at hlaw
  have h1 : IsProbabilityMeasure (ρ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφm.aemeasurable).2 hρ
  have h2 : IsProbabilityMeasure (L.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψm.aemeasurable).2 hL
  have hΦm : Measurable fun (g : Site m → Bool × TileField P) c => φ (g c) :=
    Measurable.of_eval fun c => hφm.comp (measurable_pi_apply c)
  have hΨm : Measurable fun (w : Site m → Fin 3 × (Lab × TileField (100 * q))) c => ψ (w c) :=
    Measurable.of_eval fun c => hψm.comp (measurable_pi_apply c)
  have hpi : (Measure.pi fun _ : Site m => ρ).map (fun g c => φ (g c)) =
      (Measure.pi fun _ : Site m => L).map (fun w c => ψ (w c)) := by
    rw [Measure.pi_map_pi fun _ => hφm.aemeasurable, Measure.pi_map_pi fun _ => hψm.aemeasurable,
      hlaw]
  -- the two almost sure properties of the statuses and the fields
  have hfield : ∀ c : Site m, Measurable fun z : Site m → Fin 3 × TileField (100 * q) =>
      (z c).2 := fun c => measurable_snd.comp (measurable_pi_apply c)
  have hV := meshCompare_meas_glue (q := q) (m := m) hfield
  have hPm : MeasurableSet {z : Site m → Fin 3 × TileField (100 * q) |
      (∀ c, (z c).1 = k ∨ (z c).1 = 0) ∧ IsUnit (sitePencil a
        (Real.log (1 / a) / (2 * Real.pi) - u) (gluePot 100 q m 1 fun c => (z c).2)).det} := by
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun c => ?_
      exact (measurable_fst.comp (measurable_pi_apply c))
        (Set.toFinite {i : Fin 3 | i = k ∨ i = 0}).measurableSet
    · simp only [isUnit_iff_ne_zero]
      exact (meshCompare_meas_det (meshCompare_meas_pencil hV _ _)
        (measurableSet_singleton 0)).compl
  have hP : ∀ᵐ w ∂(Measure.pi fun _ : Site m => L), (∀ c, (ψ (w c)).1 = k ∨ (ψ (w c)).1 = 0) ∧
      IsUnit (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u)
        (gluePot 100 q m 1 fun c => (ψ (w c)).2)).det := by
    refine ae_of_ae_map (p := fun z : Site m → Fin 3 × TileField (100 * q) =>
      (∀ c, (z c).1 = k ∨ (z c).1 = 0) ∧ IsUnit (sitePencil a
        (Real.log (1 / a) / (2 * Real.pi) - u) (gluePot 100 q m 1 fun c => (z c).2)).det)
      hΨm.aemeasurable ?_
    rw [← hpi]
    refine (ae_map_iff hΦm.aemeasurable hPm).2 (hunit.mono fun g hg => ⟨fun c => ?_, ?_⟩)
    · rw [hφ]
      by_cases h : (g c).1 = true
      · exact Or.inl (ite_eq_left h)
      · exact Or.inr (ite_eq_right h)
    · rw [hφ]
      exact hg
  -- the mean as an integral over statuses and fields
  obtain ⟨J, hJ⟩ : ∃ J : (Site m → Fin 3 × TileField (100 * q)) → ℝ, J = fun z =>
      flagEnergy m σ (contactInv q m a u (gluePot 100 q m 1 fun c => (z c).2))
        fun c => decide ((z c).1 = k) := ⟨_, rfl⟩
  have hJm : Measurable J := by
    rw [hJ]
    refine meshCompare_meas_flag σ (meshCompare_meas_contact hV a u)
      (Measurable.of_eval fun c => ?_)
    exact (measurable_from_top (f := fun i : Fin 3 => decide (i = k))).comp
      (measurable_fst.comp (measurable_pi_apply c))
  have e1 : ∫ w, G w ∂(Measure.pi fun _ : Site m => L) =
      ∫ w, J (fun c => ψ (w c)) ∂(Measure.pi fun _ : Site m => L) := by
    refine integral_congr_ae ?_
    filter_upwards [hG, hP] with w hw hp
    rw [hψ] at hp
    rw [hψ, hJ]
    exact hw hp.1 hp.2
  rw [e1, ← integral_map hΨm.aemeasurable hJm.aestronglyMeasurable, ← hpi,
    integral_map hΦm.aemeasurable hJm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have hT : (fun c => decide ((φ (g c)).1 = k)) = fun c => (g c).1 := by
    funext c
    rw [hφ]
    cases h : (g c).1
    · simp [h, hk.symm]
    · simp [h]
  have hF : (fun c => (φ (g c)).2) = fun c => avg (g c).2 := by
    funext c
    rw [hφ]
  rw [hJ]
  dsimp only
  rw [hT, hF]

end Flags

/-! ### The energies of one sample -/

section Sample

open Anderson2D.Sampling

variable {q m : ℕ} [NeZero q] [NeZero m]

omit [NeZero m] in
/-- The potential of variance `M⁻¹ = a²` is `a V`, `V` the standardized field. -/
private theorem meshCompare_scale {a M : ℝ} (ha : 0 < a) (hM : M = (a ^ 2)⁻¹)
    (w : Site m → TileField (100 * q)) :
    gluePot 100 q m M w = fun x => a * gluePot 100 q m 1 w x := by
  funext x
  have h : Real.sqrt M = a⁻¹ := by
    rw [hM, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 ha.le)]
  unfold gluePot
  rw [h, Real.sqrt_one, div_one, div_inv_eq_mul, mul_comm]

private theorem meshCompare_off (f : Site m → ℝ) (x : Site (100 * m * q))
    (hx : x ∉ Set.range (contactSite (100 * m) q)) : atCentres 100 q m f x = 0 := by
  refine masked_atCentres_off f fun h => hx ⟨unitCentre 100 m (tileOf 100 q m x), ?_⟩
  rw [meshCompare_contact]
  exact ((masked_centre_iff x).1 h).symm

/-- The energy of a sample of the pure law in units, §62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_start {s : TileScale} {t : Tile 100 q} {a u : ℝ} (ha : 0 < a)
    (hM : s.M = (a ^ 2)⁻¹) (hE : s.E = meshEnergy a u) (hp : 0 ≤ s.p) {w : Site m → t.Sample}
    (hoff : IsUnit (offBlock (contactSite (100 * m) q) s.E (startHam s t m w)).det)
    (hw : ∀ c, (w c).1 = 1 ∨ (w c).1 = 0)
    (hu : IsUnit (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u)
      (gluePot 100 q m 1 fun c => (w c).2.2)).det) :
    transEnergy (startUnits s t m w) =
      flagEnergy m s.p (contactInv q m a u (gluePot 100 q m 1 fun c => (w c).2.2))
        fun c => decide ((w c).1 = 1) := by
  have hham : startHam s t m w = torusHam (100 * m * q) fun x =>
      a * gluePot 100 q m 1 (fun c => (w c).2.2) x := by
    unfold startHam
    rw [meshCompare_scale ha hM]
  have hstr : startStr s w = fun c => if decide ((w c).1 = 1) = true then s.p else 0 := by
    funext c
    unfold startStr
    rcases hw c with h | h
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · have h1 : (w c).1 ≠ 1 := by rw [h]; decide
      have h2 : (w c).1 ≠ 2 := by rw [h]; decide
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simpa using h1)]
  have hS := meshCompare_sites hp hu fun c => decide ((w c).1 = 1)
  have hent : ∀ z z' : Site (100 * m), startUnits s t m w z z' =
      scatMatrix (torusHam (100 * m * q) fun x => a * gluePot 100 q m 1 (fun c => (w c).2.2) x)
        (atCentres 100 q m fun c => if decide ((w c).1 = 1) = true then s.p else 0)
        (meshEnergy a u) 0 (contactSite (100 * m) q z) (contactSite (100 * m) q z') :=
    fun z z' => by
      have h1 := (scatMatrix_contactHam (contactSite (100 * m) q) meshCompare_contact_inj s.E
        (startHam s t m w) (atCentres 100 q m (startStr s w)) (meshCompare_off _) hoff z z').2
      rw [hham, hstr, hE] at h1
      unfold startUnits
      rw [hham, hstr, hE]
      exact h1
  have hrange : ∀ z : Site (100 * m),
      z ∉ Set.range (fun i : {c // decide ((w c).1 = 1) = true} => unitCentre 100 m i) →
      contactSite (100 * m) q z ∉
        Set.range (fun i : {c // decide ((w c).1 = 1) = true} => centreSite 100 q m i) := by
    rintro z hz ⟨i, hi⟩
    refine hz ⟨i, meshCompare_contact_inj (q := q) ?_⟩
    dsimp only at hi ⊢
    rw [meshCompare_contact, hi]
  have h := meshCompare_energy (S := startUnits s t m w) (k := 1) (κ := unitCentre 100 m)
    meshCompare_unit_inj (fun c c' => (one_mul _).symm) (fun x y hxy => by
      have h1 := hS.2 _ _ (hxy.imp (hrange x) (hrange y))
      rw [Matrix.sub_apply] at h1 ⊢
      rw [hent, ← h1]
      simp only [Matrix.one_apply, meshCompare_contact_inj.eq_iff]) (fun i j => by
      rw [hent, meshCompare_contact, meshCompare_contact]
      exact hS.1 i j)
  rw [h, one_mul]

/-- The energy of a sample of the law with the second alternative alone, on the sites and divided by
the squared number of sites per unit, §62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_late {s : TileScale} {t : Tile 100 q} {a u : ℝ} (ha : 0 < a)
    (hM : s.M = (a ^ 2)⁻¹) (hE : s.E = meshEnergy a u) (hp : 0 ≤ s.σ') {w : Site m → t.Sample}
    (hu : IsUnit (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u)
      (gluePot 100 q m 1 fun c => (w c).2.2)).det) :
    transEnergy (scatMatrix (lateHam s t m w).1 (lateHam s t m w).2 s.E 0) / (q : ℝ) ^ 2 =
      flagEnergy m s.σ' (contactInv q m a u (gluePot 100 q m 1 fun c => (w c).2.2))
        fun c => decide ((w c).1 = 2) := by
  have hq : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne q)
  have h1 : (lateHam s t m w).1 = torusHam (100 * m * q) fun x =>
      a * gluePot 100 q m 1 (fun c => (w c).2.2) x := by
    unfold lateHam
    dsimp only
    rw [meshCompare_scale ha hM]
  have h2 : (lateHam s t m w).2 = atCentres 100 q m fun c =>
      if decide ((w c).1 = 2) = true then s.σ' else 0 := by
    unfold lateHam
    simp only [decide_eq_true_eq]
  have hS := meshCompare_sites hp hu fun c => decide ((w c).1 = 2)
  rw [h1, h2, hE, meshCompare_energy masked_centre_injective meshCompare_chord hS.2 hS.1,
    mul_div_cancel_left₀ _ hq]

end Sample

section

variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m] {s s' : TileScale} {t : Tile 100 q}
  {t' : Tile 100 q'} {ν : Measure ℝ}

/-- The law of flags and fields is a probability law, with field marginal of density at most `3/2`,
also when the tile law has a second alternative. -/
private theorem meshCompare_flagLaw (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) : IsProbabilityMeasure (flagLaw s.p t.F₁ (t.Fc ν) q') ∧
      (flagLaw s.p t.F₁ (t.Fc ν) q').map Prod.snd ≤
        ENNReal.ofReal (3 / 2) • tileGauss (100 * (q * q')) := by
  have hpp : s.pure.p = s.p := by simp only [TileScale.pure]
  have h0 : s.pure.p' = 0 := by simp only [TileScale.pure]
  have hRR : s.pure.R = s.R := by simp only [TileScale.pure]
  have h1 := flagLaw_fine (q' := q') h.pure h0 hν (by rw [hRR]; exact hR)
  rw [hpp] at h1
  exact ⟨h1.1, h1.2.1⟩

/-- The energy of a pure law at the mesh `a` as a mean over flags and fields of the refinement,
before (62.3) [disp:point-bridge:3]. -/
theorem startEnergy_flag {a u : ℝ} (ha : 0 < a) (hM : s.M = (a ^ 2)⁻¹) (hE : s.E = meshEnergy a u)
    (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    startEnergy s t ν m = (((100 * m : ℕ) : ℝ) ^ 2)⁻¹ *
      ∫ g, flagEnergy m s.p (contactInv q m a u (gluePot 100 q m 1 fun c =>
        cellAvg (100 * (q * q')) (100 * q) q' (g c).2)) (fun c => (g c).1)
        ∂(Measure.pi fun _ : Site m => flagLaw s.p t.F₁ (t.Fc ν) q') := by
  obtain ⟨hρ, hle, hlaw⟩ := flagLaw_fine (q' := q') h hp hν hR
  have hoff : ∀ᵐ w ∂(Measure.pi fun _ : Site m => t.law s ν),
      IsUnit (offBlock (contactSite (100 * m) q) s.E (startHam s t m w)).det :=
    offBlock_isUnit (χ := 0) (A := 1) (τ := 1) (n := 1) h hν hR
  have key := meshCompare_transfer (m := m) (Tile.law_isProbability h hν hR) hρ
    (meshCompare_meas_avg _ _ _) (k := 1) (by decide) hlaw (σ := s.p)
    (meshCompare_unit_ae hρ hle ha u).1 (G := fun w => transEnergy (startUnits s t m w))
    (hoff.mono fun w hw h1 h2 => meshCompare_start ha hM hE h.p_pos.le hw h1 h2)
  unfold startEnergy startLaw
  rw [key]

/-- The energy of the projected law as a mean over the same flags and fields, before
(62.3) [disp:point-bridge:3]. -/
theorem lateEnergy_flag {u : ℝ} (hM : s'.M = (q' : ℝ) ^ 2) (hE : s'.E = meshEnergy (q' : ℝ)⁻¹ u)
    (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (h' : t'.IsTileLaw s') (hp : s'.p' = s.p) (hσ : s'.σ' = s.p)
    (h₁ : t'.lateIn = meshProj 100 q q' t.F₁) (hc : t'.lateOut = meshProj 100 q q' (t.Fc ν)) :
    lateEnergy s' t' m = (((100 * m : ℕ) : ℝ) ^ 2)⁻¹ *
      ∫ g, flagEnergy m s.p (contactInv q' m (q' : ℝ)⁻¹ u (gluePot 100 q' m 1 fun c =>
        cellAvg (100 * (q * q')) (100 * q') q (g c).2)) (fun c => (g c).1)
        ∂(Measure.pi fun _ : Site m => flagLaw s.p t.F₁ (t.Fc ν) q') := by
  obtain ⟨hρ, hle⟩ := meshCompare_flagLaw (q' := q') h hν hR
  have hlaw := flagLaw_coarse h hν hR h' hp h₁ hc
  have ha : 0 < (q' : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_neZero q')
  have hM' : s'.M = (((q' : ℝ)⁻¹) ^ 2)⁻¹ := by rw [hM, inv_pow, inv_inv]
  have hφ : Measurable fun w : Bool × TileField (100 * (q * q')) =>
      ((if w.1 then (2 : Fin 3) else 0), cellAvg (100 * (q * q')) (100 * q') q w.2) :=
    (Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
      measurable_const).prodMk ((meshCompare_meas_avg _ _ _).comp measurable_snd)
  have hψ : Measurable fun w : t'.Sample => (w.1, w.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hL : IsProbabilityMeasure (t'.lateLaw s') := by
    refine (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).1 ?_
    rw [← hlaw]
    exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hρ
  have key := meshCompare_transfer (m := m) hL hρ (meshCompare_meas_avg _ _ _) (k := 2)
    (by decide) hlaw (σ := s.p) (meshCompare_unit_ae hρ hle ha u).2
    (G := fun w => transEnergy (scatMatrix (lateHam s' t' m w).1 (lateHam s' t' m w).2 s'.E 0) /
      (q' : ℝ) ^ 2)
    (ae_of_all _ fun w _ h2 => by
      have h3 := meshCompare_late ha hM' hE h'.late_nonneg.2 h2
      rwa [hσ] at h3)
  unfold lateEnergy
  rw [key]

end

/-! ### The comparison -/

section Compare

/-- The mark probability is at most one, since the bound of a density of mass one is at least
one. -/
private theorem meshCompare_p_le {q : ℕ} [NeZero q] {s : TileScale} {t : Tile 100 q}
    (h : t.IsTileLaw s) : s.p ≤ 1 := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (100 * q)) := by
    unfold tileGauss
    infer_instance
  have hΛ : 1 ≤ s.Λ := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s.Λ := by
      calc (1 : ℝ≥0∞) = t.present Set.univ := h.mass.symm
        _ = ∫⁻ w, t.dens w ∂(t.prior.prod (tileGauss (100 * q))) := by
            unfold Tile.present
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ ≤ ∫⁻ _, ENNReal.ofReal s.Λ ∂(t.prior.prod (tileGauss (100 * q))) :=
            lintegral_mono h.sup_dens
        _ = ENNReal.ofReal s.Λ := by rw [lintegral_const, measure_univ, mul_one]
    rwa [ENNReal.one_le_ofReal] at h1
  have h2 := h.small
  have h3 := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
  nlinarith [h.p_pos]

/-- The square of `x + y` against `x² + 2 R² y + y²`, with `Φ ≤ R⁴` when `x > R²`,
§62.2 [ss:point-bridge:2]. -/
private theorem meshCompare_square {Φ Φ' K R y : ℝ} (h0 : 0 ≤ Φ) (h4 : Φ ≤ R ^ 4) (h0' : 0 ≤ Φ')
    (hy : 0 ≤ y) (h : Real.sqrt Φ ≤ K ^ 2 * Real.sqrt Φ' + y) :
    Φ ≤ K ^ 4 * Φ' + (2 * R ^ 2 * y + y ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = K ^ 2 * Real.sqrt Φ' := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx2 : x ^ 2 = K ^ 4 * Φ' := by
    rw [hx, mul_pow, Real.sq_sqrt h0']
    ring
  rw [← hx] at h
  rw [← hx2]
  have h1 : Φ ≤ (x + y) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have h2 : 0 ≤ R ^ 2 * y := mul_nonneg (sq_nonneg R) hy
  rcases le_total x (R ^ 2) with h3 | h3
  · have h5 := mul_le_mul_of_nonneg_right h3 hy
    linarith [add_sq x y]
  · have h5 := pow_le_pow_left₀ (sq_nonneg R) h3 2
    have h6 : (R ^ 2) ^ 2 = R ^ 4 := by ring
    linarith [sq_nonneg y]

/-- The scalar of (62.1) [disp:point-bridge:1] is at most a multiple of `κ`. -/
private theorem meshCompare_scalar {A κ a : ℝ} {q q' : ℕ} [NeZero q'] (hκ : 1 ≤ κ)
    (ha : 0 < a) (hq : q = ⌈1 / a⌉₊) (hlog : Real.log (1 / a) ≤ A * κ) (hq' : (q' : ℝ) * a ≤ 1) :
    |(2 * Real.pi)⁻¹ * Real.log (q / q')| ≤ (A + 3) * κ := by
  have hq'1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.pos_of_neZero q'
  have h1 : (q' : ℝ) ≤ 1 / a := by rwa [le_div_iff₀ ha]
  have h2 : 1 / a ≤ q := by
    rw [hq]
    exact Nat.le_ceil _
  have h3 : (q : ℝ) ≤ 2 * (1 / a) := by
    have h4 := Nat.ceil_lt_add_one (one_div_pos.2 ha).le
    rw [← hq] at h4
    linarith
  have h5 : (1 : ℝ) ≤ q / q' := by
    rw [le_div_iff₀ (by linarith), one_mul]
    exact h1.trans h2
  have h6 : (q : ℝ) / q' ≤ 2 * (1 / a) :=
    (div_le_self (Nat.cast_nonneg q) hq'1).trans h3
  have h7 : 0 ≤ Real.log (q / q') := Real.log_nonneg h5
  have h8 : Real.log (q / q') ≤ 1 + A * κ := by
    refine (Real.log_le_log (by linarith) h6).trans ?_
    rw [Real.log_mul two_ne_zero (one_div_pos.2 ha).ne']
    linarith [Real.log_two_lt_d9]
  have h9 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h10 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  rw [abs_of_nonneg (mul_nonneg h10 h7)]
  refine (mul_le_of_le_one_left h7 h9).trans ?_
  nlinarith

/-- The additive errors of (62.3) [disp:point-bridge:3] after division by `R²`. -/
private theorem meshCompare_budget {A D₀ δ p R : ℝ} (hA : 1 ≤ A) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hD : D₀ ≤ δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (R ^ 2)⁻¹ * (2 * R ^ 2 * (p * R ^ (-(δ + 2)) * R ^ 2) + (p * R ^ (-(δ + 2)) * R ^ 2) ^ 2 +
      R ^ (-(δ + 2)) * R ^ 4) ≤ (A + 3) * R ^ (2 - D₀) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = R ^ (-δ) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ Real.rpow_pos_of_pos hR0 _
  have hz1 : z ≤ 1 := hz ▸ Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hzD : z ≤ R ^ (2 - D₀) := hz ▸ Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h1 : R ^ (-(δ + 2)) * R ^ 2 = z := by
    rw [hz, ← Real.rpow_natCast R 2, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  have h2 : (R ^ 2)⁻¹ * (2 * R ^ 2 * (p * R ^ (-(δ + 2)) * R ^ 2) +
      (p * R ^ (-(δ + 2)) * R ^ 2) ^ 2 + R ^ (-(δ + 2)) * R ^ 4) =
        2 * (p * z) + (R ^ 2)⁻¹ * (p * z) ^ 2 + z := by
    have h3 : R ^ (-(δ + 2)) * R ^ 4 = z * R ^ 2 := by rw [← h1]; ring
    rw [mul_assoc p, h1, h3]
    field_simp
  have h4 : p * z ≤ z := mul_le_of_le_one_left hz0.le hp1
  have h5 : 0 ≤ p * z := mul_nonneg hp hz0.le
  have h6 : (R ^ 2)⁻¹ * (p * z) ^ 2 ≤ z := by
    refine (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hR))).trans ?_
    nlinarith
  rw [h2]
  calc 2 * (p * z) + (R ^ 2)⁻¹ * (p * z) ^ 2 + z ≤ 4 * z := by linarith
    _ ≤ (A + 3) * z := mul_le_mul_of_nonneg_right (by linarith) hz0.le
    _ ≤ (A + 3) * R ^ (2 - D₀) := mul_le_mul_of_nonneg_left hzD (by linarith)

/-- The mean of a bounded function that is dominated off a set of small mass. -/
private theorem meshCompare_mean {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    (hπ : IsProbabilityMeasure π) {f g : Ω → ℝ} {K e M ε : ℝ} {B : Set Ω} (hf : Measurable f)
    (hg : Measurable g) (hf0 : ∀ w, 0 ≤ f w) (hfM : ∀ w, f w ≤ M) (hg0 : ∀ w, 0 ≤ g w)
    (hgM : ∀ w, g w ≤ M) (hK : 0 ≤ K) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (h : ∀ w ∉ B, f w ≤ K * g w + e) (hB : π B ≤ ENNReal.ofReal ε) :
    ∫ w, f w ∂π ≤ K * ∫ w, g w ∂π + (e + ε * M) := by
  obtain ⟨w₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure π
  have hM : 0 ≤ M := (hf0 w₀).trans (hfM w₀)
  obtain ⟨B', hB', hBm, hBe⟩ : ∃ B', B ⊆ B' ∧ MeasurableSet B' ∧ π B' = π B :=
    ⟨_, subset_toMeasurable π B, measurableSet_toMeasurable π B, measure_toMeasurable B⟩
  have hfi : Integrable f π := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hf0 w)]; exact hfM w)
  have hgi : Integrable g π := Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hg0 w)]; exact hgM w)
  have hi : Integrable (B'.indicator fun _ => M) π := (integrable_const M).indicator hBm
  have h1 : ∀ w, f w ≤ K * g w + e + B'.indicator (fun _ => M) w := fun w => by
    have h2 : 0 ≤ K * g w := mul_nonneg hK (hg0 w)
    by_cases hw : w ∈ B'
    · rw [Set.indicator_of_mem hw]
      linarith [hfM w]
    · rw [Set.indicator_of_notMem hw, add_zero]
      exact h w fun hw' => hw (hB' hw')
  have h3 : π.real B' ≤ ε := by
    rw [measureReal_def, hBe]
    exact ENNReal.toReal_le_of_le_ofReal hε hB
  have hgK : Integrable (fun w => K * g w) π := hgi.const_mul K
  have hgKe : Integrable (fun w => K * g w + e) π := hgK.add (integrable_const e)
  calc ∫ w, f w ∂π ≤ ∫ w, (K * g w + e + B'.indicator (fun _ => M) w) ∂π :=
        integral_mono hfi (hgKe.add hi) h1
    _ = K * ∫ w, g w ∂π + e + π.real B' * M := by
        rw [integral_add hgKe hi, integral_add hgK (integrable_const e), integral_const_mul,
          integral_const,
          integral_indicator_const _ hBm, probReal_univ, one_smul, smul_eq_mul]
    _ ≤ K * ∫ w, g w ∂π + (e + ε * M) := by
        rw [add_assoc]
        gcongr

/-- The matrix `F_h` on the contacts is symmetric, §62.1 [ss:point-bridge:1]. -/
private theorem meshCompare_inv_symm {q m : ℕ} [NeZero q] [NeZero m] (a u : ℝ)
    (V : Site (100 * m * q) → ℝ) : (contactInv q m a u V)ᵀ = contactInv q m a u V := by
  have h : (sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V)ᵀ =
      sitePencil a (Real.log (1 / a) / (2 * Real.pi) - u) V := by
    unfold sitePencil
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, meshCompare_ham_symm]
  unfold contactInv
  rw [Matrix.transpose_submatrix, Matrix.transpose_nonsing_inv, h]

end Compare

/-- (62.3) [disp:point-bridge:3]: the energy of a pure law at the mesh `a`, with `q = ⌈1/a⌉` sites
per unit, against the energy of its projection to the coarser mesh `1/q'` at the same shifted energy
`u`, on the side `W = 100 m`. The factor is `(1 + C κ σ)⁴`, `σ` the strength of a contact, and the
additive error is `W^{2-D₀}`. The mesh `1/q'` is below the power `W^{-B'}`. -/
theorem start_mesh_compare (A D₀ : ℝ) (hA : 1 ≤ A) : ∃ C B' κ₀ : ℝ, 0 < C ∧ ∀ κ a u : ℝ, κ₀ ≤ κ →
    ∀ (q q' m : ℕ) [NeZero q] [NeZero q'] [NeZero m] (s s' : TileScale) (t : Tile 100 q)
      (t' : Tile 100 q') (ν : Measure ℝ), 0 < a → q = ⌈1 / a⌉₊ → Real.log (1 / a) ≤ A * κ →
      (q' : ℝ) * a ≤ 1 → κ ≤ (100 * m : ℕ) →
      B' * Real.log ((100 * m : ℕ) : ℝ) ≤ Real.log q' →
      |u| ≤ (1 + Real.log ((100 * m : ℕ) : ℝ)) ^ 2 →
      s.M = (a ^ 2)⁻¹ → s.E = meshEnergy a u → s'.M = (q' : ℝ) ^ 2 →
      s'.E = meshEnergy (q' : ℝ)⁻¹ u → s.p' = 0 → s.rc ≤ 8 * q → s'.p' = s.p → s'.σ' = s.p →
      t.IsTileLaw s → t'.IsTileLaw s' → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) →
      t'.lateIn = meshProj 100 q q' t.F₁ → t'.lateOut = meshProj 100 q q' (t.Fc ν) →
      startEnergy s t ν m ≤ (1 + C * κ * s.p) ^ 4 * lateEnergy s' t' m +
        C * ((100 * m : ℕ) : ℝ) ^ (2 - D₀) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = max D₀ 0 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδ ▸ le_max_right _ _
  have hδD : D₀ ≤ δ := hδ ▸ le_max_left _ _
  obtain ⟨B', κ₁, H⟩ := contactInv_compare A (δ + 2) hA
  refine ⟨A + 3, B', max κ₁ 1, by linarith, ?_⟩
  intro κ a u hκ q q' m _ _ _ s s' t t' ν ha hq hlog hq'a hκR hB hu hM hE hM' hE' hp _ hp' hσ' h h'
    hν hR h₁ hc
  have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ
  have hp0 := h.p_pos.le
  have hp1 := meshCompare_p_le h
  have hb := meshCompare_scalar hκ1 ha hq hlog hq'a
  obtain ⟨hρ, hle, -⟩ := flagLaw_fine (q' := q') h hp hν hR
  rw [startEnergy_flag (q' := q') ha hM hE h hp hν hR,
    lateEnergy_flag hM' hE' h hν hR h' hp' hσ' h₁ hc]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = flagLaw s.p t.F₁ (t.Fc ν) q' := ⟨_, rfl⟩
  rw [← hρdef] at hρ hle ⊢
  have hμ : IsProbabilityMeasure (ρ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hρ
  have hbad := H κ a u ((le_max_left _ _).trans hκ) q q' m (ρ.map Prod.snd) ha hq hlog hq'a hκR hB
    hu hμ hle
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ((100 * m : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (2 * Real.pi)⁻¹ * Real.log (q / q') := ⟨_, rfl⟩
  rw [← hbdef] at hb hbad
  have hR1 : 1 ≤ R := hκ1.trans (hRdef ▸ hκR)
  have hR0 : 0 < R := by linarith
  have hsnd : Measurable fun (g : Site m → Bool × TileField (100 * (q * q'))) c => (g c).2 :=
    Measurable.of_eval fun c => measurable_snd.comp (measurable_pi_apply c)
  have hmap : (Measure.pi fun _ : Site m => ρ).map (fun g c => (g c).2) =
      Measure.pi fun _ : Site m => ρ.map Prod.snd :=
    Measure.pi_map_pi fun _ => measurable_snd.aemeasurable
  rw [← hmap] at hbad
  have hbad' := (Measure.le_map_apply hsnd.aemeasurable _).trans hbad
  have hV : ∀ {n r : ℕ} [NeZero n] (x : Site (100 * m * n)), Measurable
      fun g : Site m → Bool × TileField (100 * (q * q')) => gluePot 100 n m 1
        (fun c => cellAvg (100 * (q * q')) (100 * n) r (g c).2) x := fun x =>
    meshCompare_meas_glue (fun c => (meshCompare_meas_avg _ _ _).comp
      (measurable_snd.comp (measurable_pi_apply c))) x
  have hT : Measurable fun (g : Site m → Bool × TileField (100 * (q * q'))) c => (g c).1 :=
    Measurable.of_eval fun c => measurable_fst.comp (measurable_pi_apply c)
  have hmem := fun g : Site m → Bool × TileField (100 * (q * q')) =>
    flagEnergy_mem m s.p (meshCompare_inv_symm a u (gluePot 100 q m 1 fun c =>
      cellAvg (100 * (q * q')) (100 * q) q' (g c).2)) fun c => (g c).1
  have hmem' := fun g : Site m → Bool × TileField (100 * (q * q')) =>
    flagEnergy_mem m s.p (meshCompare_inv_symm (q' : ℝ)⁻¹ u (gluePot 100 q' m 1 fun c =>
      cellAvg (100 * (q * q')) (100 * q') q (g c).2)) fun c => (g c).1
  rw [← hRdef] at hbad' ⊢
  simp only [← hRdef] at hmem hmem'
  have hy : 0 ≤ s.p * R ^ (-(δ + 2)) * R ^ 2 := by positivity
  have hmean := meshCompare_mean (π := Measure.pi fun _ : Site m => ρ) inferInstance
    (K := (1 + s.p * |b|) ^ 4) (M := R ^ 4) (ε := R ^ (-(δ + 2)))
    (e := 2 * R ^ 2 * (s.p * R ^ (-(δ + 2)) * R ^ 2) + (s.p * R ^ (-(δ + 2)) * R ^ 2) ^ 2)
    (meshCompare_meas_flag s.p (meshCompare_meas_contact hV a u) hT)
    (meshCompare_meas_flag s.p (meshCompare_meas_contact hV (q' : ℝ)⁻¹ u) hT)
    (fun g => (hmem g).1) (fun g => (hmem g).2) (fun g => (hmem' g).1) (fun g => (hmem' g).2)
    (by positivity) (by positivity) (by positivity)
    (fun g hg => by
      obtain ⟨-, -, hF⟩ := not_not.1 hg
      have h1 := flagEnergy_le m hp0 (meshCompare_inv_symm _ _ _) (meshCompare_inv_symm _ _ _) hF
        fun c => (g c).1
      rw [← hRdef] at h1
      exact meshCompare_square (hmem g).1 (hmem g).2 (hmem' g).1 hy h1) hbad'
  have hbudget := meshCompare_budget hA hR1 hδ0 hδD hp0 hp1
  have hK : (1 + s.p * |b|) ^ 4 ≤ (1 + (A + 3) * κ * s.p) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have h1 := mul_le_mul_of_nonneg_left hb hp0
    linarith
  have hI : 0 ≤ (R ^ 2)⁻¹ * ∫ g, flagEnergy m s.p (contactInv q' m (q' : ℝ)⁻¹ u
      (gluePot 100 q' m 1 fun c => cellAvg (100 * (q * q')) (100 * q') q (g c).2))
        (fun c => (g c).1) ∂(Measure.pi fun _ : Site m => ρ) :=
    mul_nonneg (by positivity) (integral_nonneg fun g => (hmem' g).1)
  refine (mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ (R ^ 2)⁻¹)).trans ?_
  rw [mul_add, mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right hK hI) hbudget

end AndersonEdge
