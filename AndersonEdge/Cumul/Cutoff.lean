module

public import AndersonEdge.Cumul.Project
public import AndersonEdge.Cumul.Tiles

/-!
# The two maps of the change of period

Restriction of a function on the large torus to the squares and extension by zero, both after the
cutoff, and the resulting counts at every sample, §74 [pow:sec].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {L n q : ℕ} [NeZero L] [NeZero n]

/-- Restriction of `χ f` to the squares, with the alternating sign removed, §74 [pow:sec]. -/
def tileDown (L n q : ℕ) [NeZero n] (sg h : ℝ) :
    (Site L → ℂ) →ₗ[ℂ] (Site n × (Fin q × Fin q) → ℂ) where
  toFun f p := tileSign sg p.1 * (tileCut h p.1 : ℂ) * f (tileSite L p)
  map_add' f g := by ext p; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Extension by zero of `χ g` from the squares, with the alternating sign restored,
§74 [pow:sec]. -/
def tileUp (L n q : ℕ) [NeZero L] [NeZero n] (sg h : ℝ) :
    (Site n × (Fin q × Fin q) → ℂ) →ₗ[ℂ] (Site L → ℂ) where
  toFun g x := ∑ p, if tileSite L p = x then tileSign sg p.1 * (tileCut h p.1 : ℂ) * g p else 0
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring

/-- The localization identity with one cutoff that changes only inside `Γ`: the form at `w f`
exceeds the form at `f` by at most `‖1_Γ f‖ ‖K f‖ + 2 ‖1_Γ f‖²`, §74 [pow:sec]. -/
theorem cutoff_form_le {m : Type*} [Fintype m] {K : Matrix m m ℂ} (hK : K.IsHermitian) (w : m → ℝ)
    (Γ : Finset m) (h0 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (h1 : ∀ x ∉ Γ, w x = 1)
    (h2 : ∀ x y, K x y ≠ 0 → w x ≠ w y → x ∈ Γ ∧ y ∈ Γ)
    (h3 : ∀ x, ∑ y, (w x - w y) ^ 2 * ‖K x y‖ ≤ 4) (f : m → ℂ) :
    (∑ x, star ((w x : ℂ) * f x) * K.mulVec (fun y => (w y : ℂ) * f y) x).re ≤
      (∑ x, star (f x) * K.mulVec f x).re +
        Real.sqrt (∑ x ∈ Γ, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖K.mulVec f x‖ ^ 2) +
        2 * ∑ x ∈ Γ, ‖f x‖ ^ 2 := by
  classical
  -- The term with the weight `w²`.
  have first : (∑ x, ((w x ^ 2 : ℝ) : ℂ) * star (f x) * K.mulVec f x).re ≤
      (∑ x, star (f x) * K.mulVec f x).re +
        Real.sqrt (∑ x ∈ Γ, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖K.mulVec f x‖ ^ 2) := by
    have hpt : ∀ x, (((w x ^ 2 : ℝ) : ℂ) * star (f x) * K.mulVec f x).re ≤
        (star (f x) * K.mulVec f x).re + if x ∈ Γ then ‖f x‖ * ‖K.mulVec f x‖ else 0 := by
      intro x
      rw [mul_assoc, Complex.re_ofReal_mul]
      split_ifs with hx
      · have hz : |(star (f x) * K.mulVec f x).re| ≤ ‖f x‖ * ‖K.mulVec f x‖ :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
        have hw : w x ^ 2 ≤ 1 := pow_le_one₀ (h0 x).1 (h0 x).2
        have hz' := abs_le.1 hz
        have p1 := mul_nonneg (sub_nonneg.2 hw) (neg_le_iff_add_nonneg.1 hz'.1)
        have p2 := mul_nonneg (sq_nonneg (w x))
          (mul_nonneg (norm_nonneg (f x)) (norm_nonneg (K.mulVec f x)))
        linarith
      · rw [h1 x hx, one_pow, one_mul, add_zero]
    rw [Complex.re_sum, Complex.re_sum]
    refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    refine add_le_add le_rfl ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _))
      (Real.sqrt_nonneg _)
  -- The term with the differences of the cutoff.
  have second : -(∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (f x) * f y).re) / 2 ≤
      2 * ∑ x ∈ Γ, ‖f x‖ ^ 2 := by
    set c : m → m → ℝ := fun x y => (w x - w y) ^ 2 * ‖K x y‖ with hc
    have hpt : ∀ x y, -((w x - w y) ^ 2 * (K x y * star (f x) * f y).re) ≤
        c x y * ‖f x‖ ^ 2 / 2 + c x y * ‖f y‖ ^ 2 / 2 := by
      intro x y
      have hz : |(K x y * star (f x) * f y).re| ≤ ‖K x y‖ * (‖f x‖ * ‖f y‖) :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, norm_star, mul_assoc])
      have h4 : -(K x y * star (f x) * f y).re ≤ ‖K x y‖ * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2) := by
        refine (neg_le_abs _).trans (hz.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
        nlinarith [sq_nonneg (‖f x‖ - ‖f y‖)]
      calc -((w x - w y) ^ 2 * (K x y * star (f x) * f y).re)
          = (w x - w y) ^ 2 * -(K x y * star (f x) * f y).re := by ring
        _ ≤ (w x - w y) ^ 2 * (‖K x y‖ * ((‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = _ := by simp only [hc]; ring
    have hrow : ∀ x, (∑ y, c x y) * ‖f x‖ ^ 2 ≤ if x ∈ Γ then 4 * ‖f x‖ ^ 2 else 0 := by
      intro x
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_right (h3 x) (sq_nonneg _)
      · have hz : ∀ y, c x y = 0 := fun y => by
          by_contra hne
          have hw : w x ≠ w y := fun e => hne (by simp [hc, e])
          have hk : K x y ≠ 0 := fun e => hne (by simp [hc, e])
          exact hx (h2 x y hk hw).1
        simp [hz]
    have hsum : ∑ x, (∑ y, c x y) * ‖f x‖ ^ 2 ≤ 4 * ∑ x ∈ Γ, ‖f x‖ ^ 2 := by
      refine (Finset.sum_le_sum fun x _ => hrow x).trans_eq ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    have hKn : ∀ x y, ‖K y x‖ = ‖K x y‖ := fun x y => by rw [← hK.apply x y, norm_star]
    have hsym : ∑ x, ∑ y, c x y * ‖f y‖ ^ 2 / 2 = ∑ x, ∑ y, c x y * ‖f x‖ ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [hc]
      rw [hKn x y, show (w y - w x) ^ 2 = (w x - w y) ^ 2 by ring]
    have htot : -(∑ x, ∑ y, (w x - w y) ^ 2 * (K x y * star (f x) * f y).re) ≤
        ∑ x, (∑ y, c x y) * ‖f x‖ ^ 2 := by
      simp only [← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y).trans_eq ?_
      simp_rw [Finset.sum_add_distrib]
      rw [hsym, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => add_halves _
    linarith
  rw [localization_identity hK w f]
  linarith

omit [NeZero n] in
/-- The alternating sign is real, its square is one and its modulus is one. -/
private theorem cutoff_sign (sg : ℝ) (a : Site n) : star (tileSign sg a) = tileSign sg a ∧
    tileSign sg a * tileSign sg a = 1 ∧ ‖tileSign sg a‖ = 1 := by
  unfold tileSign stagger
  split_ifs <;> simp

/-- A row of the hopping matrix has sum at most four. -/
private theorem cutoff_hop_row {l : ℕ} [NeZero l] (x : Site l) : ∑ y, ‖hopping l x y‖ ≤ 4 := by
  have key : ∀ z : Site l, ∑ y, ‖(if y = z then 1 else 0 : ℂ)‖ = 1 := fun z => by
    simp [apply_ite (fun c : ℂ => ‖c‖)]
  have h1 : ∀ y, ‖hopping l x y‖ ≤ ‖(if y = x + (1, 0) then 1 else 0 : ℂ)‖ +
      ‖(if y = x - (1, 0) then 1 else 0 : ℂ)‖ + ‖(if y = x + (0, 1) then 1 else 0 : ℂ)‖ +
      ‖(if y = x - (0, 1) then 1 else 0 : ℂ)‖ := fun y => by
    rw [hopping, Matrix.of_apply]
    exact norm_add₄_le
  refine (Finset.sum_le_sum fun y _ => h1 y).trans_eq ?_
  simp only [Finset.sum_add_distrib, key]
  norm_num

/-- Off the diagonal the matrix has the modulus of the hopping times `h⁻²`. -/
private theorem cutoff_off_diag {l : ℕ} [NeZero l] {sg h E : ℝ} (hsg : IsEdgeSign sg)
    (V : Site l → ℝ) {x y : Site l} (hxy : x ≠ y) :
    ‖torusK sg h (h ^ 2)⁻¹ E V x y‖ = (h ^ 2)⁻¹ * ‖hopping l x y‖ := by
  have h1 : torusK sg h (h ^ 2)⁻¹ E V x y = -(((h ^ 2)⁻¹ : ℝ) : ℂ) * sg * hopping l x y := by
    simp [torusK, torusH, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    ring
  have h2 : ‖(sg : ℂ)‖ = 1 := by rcases hsg with rfl | rfl <;> simp
  rw [h1, norm_mul, norm_mul, norm_neg, h2, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_one]

/-- The sum over a torus of a function that vanishes off the squares. -/
private theorem cutoff_sum_tiles {M : Type*} [AddCommMonoid M] (hq : q * n ≤ L) (F : Site L → M)
    (hF : ∀ y, (∀ p : Site n × (Fin q × Fin q), tileSite L p ≠ y) → F y = 0) :
    ∑ y, F y = ∑ p : Site n × (Fin q × Fin q), F (tileSite L p) := by
  refine (Finset.sum_of_injOn (tileSite L) (tileSite_injective hq).injOn (by simp) ?_
    fun _ _ => rfl).symm
  intro y _ hy
  exact hF y fun p hp => hy ⟨p, by simp, hp⟩

/-- There is a cutoff on the large torus that is the cutoff of the square on each square and
vanishes elsewhere. -/
private theorem cutoff_big (hq : q * n ≤ L) (h : ℝ) :
    ∃ w : Site L → ℝ, (∀ p : Site n × (Fin q × Fin q), w (tileSite L p) = tileCut h p.1) ∧
      ∀ y, (∀ p : Site n × (Fin q × Fin q), tileSite L p ≠ y) → w y = 0 :=
  ⟨Function.extend (tileSite L) (fun p => tileCut h p.1) 0,
    fun p => (tileSite_injective hq).extend_apply _ _ p,
    fun _ hy => Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy p hp⟩

/-- A site of a square is in the collar of the torus iff it is in the collar of the square. -/
private theorem cutoff_mem_collar (hq : q * n ≤ L) {h : ℝ} (p : Site n × (Fin q × Fin q)) :
    tileSite L p ∈ torusCollar L n q h ↔ p.1 ∈ tileCollar n h := by
  simp only [torusCollar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product, Finset.mem_compl, and_true]
  constructor
  · intro h1
    by_contra h2
    exact h1 ⟨p, h2, rfl⟩
  · rintro h1 ⟨p', h2, h3⟩
    exact h2 (tileSite_injective hq h3 ▸ h1)

/-- A site off the collar of the torus lies in a square and off its collar. -/
private theorem cutoff_not_mem_collar {h : ℝ} {y : Site L} (hy : y ∉ torusCollar L n q h) :
    ∃ p : Site n × (Fin q × Fin q), p.1 ∉ tileCollar n h ∧ tileSite L p = y := by
  simp only [torusCollar, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product, Finset.mem_compl, and_true, not_not] at hy
  exact hy

omit [NeZero L] in
/-- An edge of the direct sum on which the cutoff changes lies inside one square and its collar. -/
private theorem cutoff_tile_edge {h E : ℝ} (hh : 0 < h) (V : Site L → ℝ)
    {p p' : Site n × (Fin q × Fin q)} (hK : tileK L n q h (h ^ 2)⁻¹ E V p p' ≠ 0)
    (hne : tileCut h p.1 ≠ tileCut h p'.1) :
    p.2 = p'.2 ∧ (p.1 ∈ tileCollar n h ∧ p'.1 ∈ tileCollar n h) ∧
      |tileCut h p.1 - tileCut h p'.1| ≤ h ∧
      ‖tileK L n q h (h ^ 2)⁻¹ E V p p'‖ = (h ^ 2)⁻¹ * ‖hopping n p.1 p'.1‖ := by
  have h1 : p.2 = p'.2 := by
    by_contra h2
    exact hK (by rw [tileK, Matrix.blockDiagonal_apply, ite_eq_right h2])
  have h2 : p.1 ≠ p'.1 := fun h3 => hne (by rw [h3])
  have h3 : tileK L n q h (h ^ 2)⁻¹ E V p p' =
      torusK 1 h (h ^ 2)⁻¹ E (fun a => V (tileSite L (a, p.2))) p.1 p'.1 := by
    rw [tileK, Matrix.blockDiagonal_apply, ite_eq_left h1]
  have h4 := cutoff_off_diag (h := h) (E := E) (Or.inl rfl)
    (fun a => V (tileSite L (a, p.2))) h2
  have h5 : hopping n p.1 p'.1 ≠ 0 := fun h0 => by
    rw [h3, ← norm_ne_zero_iff, h4, h0, norm_zero, mul_zero] at hK
    exact hK rfl
  obtain ⟨k1, k2⟩ := (tileCut_spec (n := n) hh).2 _ _ h5
  exact ⟨h1, k2 hne, k1, by rw [h3, h4]⟩

omit [NeZero L] in
/-- The value of the restriction at a position of a square. -/
private theorem cutoff_tileDown_apply (sg h : ℝ) (f : Site L → ℂ)
    (p : Site n × (Fin q × Fin q)) :
    tileDown L n q sg h f p = tileSign sg p.1 * (tileCut h p.1 : ℂ) * f (tileSite L p) := rfl

/-- The value of the extension at a site of the large torus. -/
private theorem cutoff_tileUp_apply (sg h : ℝ) (g : Site n × (Fin q × Fin q) → ℂ) (x : Site L) :
    tileUp L n q sg h g x =
      ∑ p, if tileSite L p = x then tileSign sg p.1 * (tileCut h p.1 : ℂ) * g p else 0 := rfl

/-- The two properties of the restriction in the change of period: the lost mass is on the collar,
and the form increases by at most `‖1_Γ f‖ ‖K f‖ + 2 ‖1_Γ f‖²`, §74 [pow:sec]. -/
theorem tileDown_form {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (hq : q * n ≤ L) (E : ℝ)
    (V : Site L → ℝ) (f : Site L → ℂ) :
    (∑ x, ‖f x‖ ^ 2) - ∑ x ∈ torusCollar L n q h, ‖f x‖ ^ 2 ≤
        ∑ p, ‖tileDown L n q sg h f p‖ ^ 2 ∧
      (∑ p, star (tileDown L n q sg h f p) *
          (tileK L n q h (h ^ 2)⁻¹ E V).mulVec (tileDown L n q sg h f) p).re ≤
        (∑ x, star (f x) * (torusK sg h (h ^ 2)⁻¹ E V).mulVec f x).re +
          Real.sqrt (∑ x ∈ torusCollar L n q h, ‖f x‖ ^ 2) *
            Real.sqrt (∑ x, ‖(torusK sg h (h ^ 2)⁻¹ E V).mulVec f x‖ ^ 2) +
          2 * ∑ x ∈ torusCollar L n q h, ‖f x‖ ^ 2 := by
  have spec := tileCut_spec (n := n) hh
  have hK := torusK_isHermitian sg h (h ^ 2)⁻¹ E V
  constructor
  · have h1 : (∑ x, ‖f x‖ ^ 2) - ∑ x ∈ torusCollar L n q h, ‖f x‖ ^ 2 =
        ∑ x, if x ∈ torusCollar L n q h then 0 else ‖f x‖ ^ 2 := by
      rw [← Finset.sum_add_sum_compl (torusCollar L n q h), add_sub_cancel_left,
        ← Finset.sum_add_sum_compl (torusCollar L n q h) fun x => ite _ _ _,
        Finset.sum_eq_zero fun x hx => ite_eq_left hx, zero_add]
      exact Finset.sum_congr rfl fun x hx => (ite_eq_right (Finset.mem_compl.1 hx)).symm
    rw [h1, cutoff_sum_tiles hq _ fun y hy => ite_eq_left (by
      by_contra h2
      obtain ⟨p, -, hp⟩ := cutoff_not_mem_collar h2
      exact hy p hp)]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h2
    · exact sq_nonneg _
    · rw [cutoff_mem_collar hq] at h2
      rw [cutoff_tileDown_apply, (spec.1 p.1).2.2.2 h2]
      simp [(cutoff_sign sg p.1).2.2]
  · obtain ⟨w, hw1, hw0⟩ := cutoff_big (L := L) (n := n) (q := q) hq h
    -- An edge of the large torus on which the cutoff changes lies inside one square.
    have hedge : ∀ x y, torusK sg h (h ^ 2)⁻¹ E V x y ≠ 0 → w x ≠ 0 → w x ≠ w y →
        (x ∈ torusCollar L n q h ∧ y ∈ torusCollar L n q h) ∧ |w x - w y| ≤ h := by
      intro x y hxy hx hne
      obtain ⟨p, rfl⟩ : ∃ p : Site n × (Fin q × Fin q), tileSite L p = x := by
        by_contra h2
        exact hx (hw0 _ (not_exists.1 h2))
      rw [hw1] at hx
      have hr := torusK_tileSite hsg hq h (h ^ 2)⁻¹ E V p ((spec.1 p.1).2.2.1 hx)
      obtain ⟨p', rfl⟩ : ∃ p' : Site n × (Fin q × Fin q), tileSite L p' = y := by
        by_contra h2
        exact hxy (hr.2 y (not_exists.1 h2))
      rw [hw1, hw1] at hne ⊢
      rw [hr.1] at hxy
      obtain ⟨-, k3, k4, -⟩ := cutoff_tile_edge hh V (right_ne_zero_of_mul hxy) hne
      exact ⟨⟨(cutoff_mem_collar hq p).2 k3.1, (cutoff_mem_collar hq p').2 k3.2⟩, k4⟩
    have hedge' : ∀ x y, torusK sg h (h ^ 2)⁻¹ E V x y ≠ 0 → w x ≠ w y →
        (x ∈ torusCollar L n q h ∧ y ∈ torusCollar L n q h) ∧ |w x - w y| ≤ h := by
      intro x y hxy hne
      by_cases hx : w x = 0
      · have hy : w y ≠ 0 := fun h0 => hne (by rw [hx, h0])
        have hyx : torusK sg h (h ^ 2)⁻¹ E V y x ≠ 0 := by
          rw [← hK.apply]
          exact star_ne_zero.2 hxy
        obtain ⟨k1, k2⟩ := hedge y x hyx hy hne.symm
        exact ⟨k1.symm, by rwa [abs_sub_comm]⟩
      · exact hedge x y hxy hx hne
    have h1 := cutoff_form_le hK w (torusCollar L n q h)
      (fun x => by
        by_cases hx : ∃ p : Site n × (Fin q × Fin q), tileSite L p = x
        · obtain ⟨p, rfl⟩ := hx
          rw [hw1]
          exact ⟨(spec.1 p.1).1, (spec.1 p.1).2.1⟩
        · rw [hw0 _ (not_exists.1 hx)]
          exact ⟨le_rfl, zero_le_one⟩)
      (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := cutoff_not_mem_collar hx
        rw [hw1]
        exact (spec.1 p.1).2.2.2 hp)
      (fun x y hxy hne => (hedge' x y hxy hne).1)
      (fun x => by
        refine (Finset.sum_le_sum fun y _ => ?_).trans (cutoff_hop_row x)
        by_cases hne : w x = w y
        · rw [hne, sub_self]
          simp
        by_cases hz : torusK sg h (h ^ 2)⁻¹ E V x y = 0
        · rw [hz, norm_zero, mul_zero]
          exact norm_nonneg _
        have hxy : x ≠ y := fun h2 => hne (by rw [h2])
        rw [cutoff_off_diag hsg V hxy, ← sq_abs, ← mul_assoc]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hedge' x y hz hne).2 2) f
    refine le_trans (le_of_eq (congrArg Complex.re ?_)) h1
    symm
    rw [cutoff_sum_tiles hq _ fun y hy => by simp [hw0 y hy]]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mulVec, dotProduct]
    rw [cutoff_sum_tiles hq _ fun y hy => by simp [hw0 y hy], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [hw1, hw1, cutoff_tileDown_apply, cutoff_tileDown_apply]
    by_cases hz : tileCut h p.1 = 0
    · simp [hz]
    rw [(torusK_tileSite hsg hq h _ E V p ((spec.1 p.1).2.2.1 hz)).1 p']
    rw [star_mul, star_mul, star_mul, (cutoff_sign sg p.1).1]
    ring

/-- The two properties of the extension in the change of period, §74 [pow:sec]. -/
theorem tileUp_form {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (hq : q * n ≤ L) (E : ℝ)
    (V : Site L → ℝ) (g : Site n × (Fin q × Fin q) → ℂ) :
    (∑ p, ‖g p‖ ^ 2) - ∑ p ∈ tileCollar n h ×ˢ Finset.univ, ‖g p‖ ^ 2 ≤
        ∑ x, ‖tileUp L n q sg h g x‖ ^ 2 ∧
      (∑ x, star (tileUp L n q sg h g x) *
          (torusK sg h (h ^ 2)⁻¹ E V).mulVec (tileUp L n q sg h g) x).re ≤
        (∑ p, star (g p) * (tileK L n q h (h ^ 2)⁻¹ E V).mulVec g p).re +
          Real.sqrt (∑ p ∈ tileCollar n h ×ˢ Finset.univ, ‖g p‖ ^ 2) *
            Real.sqrt (∑ p, ‖(tileK L n q h (h ^ 2)⁻¹ E V).mulVec g p‖ ^ 2) +
          2 * ∑ p ∈ tileCollar n h ×ˢ Finset.univ, ‖g p‖ ^ 2 := by
  have hup : ∀ p, tileUp L n q sg h g (tileSite L p) =
      tileSign sg p.1 * (tileCut h p.1 : ℂ) * g p := fun p => by
    rw [cutoff_tileUp_apply, Finset.sum_eq_single p
      (fun b _ hb => ite_eq_right fun h' => hb (tileSite_injective hq h')) (by simp),
      ite_eq_left rfl]
  have hoff : ∀ y, (∀ p : Site n × (Fin q × Fin q), tileSite L p ≠ y) →
      tileUp L n q sg h g y = 0 := fun y hy => by
    rw [cutoff_tileUp_apply]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right (hy p)
  have spec := tileCut_spec (n := n) hh
  constructor
  · rw [cutoff_sum_tiles hq (fun x => ‖tileUp L n q sg h g x‖ ^ 2) fun y hy => by
        simp [hoff y hy],
      sub_le_iff_le_add, ← Finset.sum_add_sum_compl (tileCollar n h ×ˢ Finset.univ), add_comm]
    refine add_le_add ?_ le_rfl
    refine le_trans (Finset.sum_le_sum fun p hp => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    have h1 : p.1 ∉ tileCollar n h := by simpa using hp
    rw [hup, (spec.1 p.1).2.2.2 h1]
    simp [(cutoff_sign sg p.1).2.2]
  · have hK : (tileK L n q h (h ^ 2)⁻¹ E V).IsHermitian :=
      Matrix.isHermitian_blockDiagonal_iff.2 fun _ => torusK_isHermitian _ _ _ _ _
    have h1 := cutoff_form_le hK (fun p => tileCut h p.1) (tileCollar n h ×ˢ Finset.univ)
      (fun p => ⟨(spec.1 p.1).1, (spec.1 p.1).2.1⟩)
      (fun p hp => (spec.1 p.1).2.2.2 (by simpa using hp))
      (fun p p' hp hne => by
        have := (cutoff_tile_edge hh V hp hne).2.1
        simpa using this) (fun p => by
        have h2 : ∀ p' : Site n × (Fin q × Fin q), (tileCut h p.1 - tileCut h p'.1) ^ 2 *
            ‖tileK L n q h (h ^ 2)⁻¹ E V p p'‖ ≤ if p'.2 = p.2 then ‖hopping n p.1 p'.1‖ else 0 :=
          fun p' => by
          have h0 : 0 ≤ if p'.2 = p.2 then ‖hopping n p.1 p'.1‖ else 0 := by
            split_ifs
            · exact norm_nonneg _
            · exact le_rfl
          by_cases hne : tileCut h p.1 = tileCut h p'.1
          · rw [hne, sub_self]
            simpa using h0
          by_cases hz : tileK L n q h (h ^ 2)⁻¹ E V p p' = 0
          · rw [hz, norm_zero, mul_zero]
            exact h0
          obtain ⟨k1, -, k4, k5⟩ := cutoff_tile_edge hh V hz hne
          rw [ite_eq_left k1.symm, k5, ← sq_abs, ← mul_assoc]
          refine mul_le_of_le_one_left (norm_nonneg _) ?_
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg _) k4 2
        refine (Finset.sum_le_sum fun p' _ => h2 p').trans ?_
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact cutoff_hop_row p.1) g
    refine le_trans (le_of_eq (congrArg Complex.re ?_)) h1
    rw [cutoff_sum_tiles hq _ fun y hy => by simp [hoff y hy]]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mulVec, dotProduct]
    rw [cutoff_sum_tiles hq _ fun y hy => by simp [hoff y hy], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [hup, hup]
    by_cases hz : tileCut h p.1 = 0
    · simp [hz]
    rw [(torusK_tileSite hsg hq h _ E V p ((spec.1 p.1).2.2.1 hz)).1 p']
    rw [star_mul, star_mul, (cutoff_sign sg p.1).1, star_mul]
    have e1 := (cutoff_sign sg p.1).2.1
    have e2 := (cutoff_sign sg p'.1).2.1
    linear_combination (star (g p) * star (tileCut h p.1 : ℂ) * tileK L n q h (h ^ 2)⁻¹ E V p p' *
      (tileCut h p'.1 : ℂ) * g p') * ((tileSign sg p'.1 * tileSign sg p'.1) * e1 + e2)

/-- The direct sum of the squares is Hermitian. -/
private theorem cutoff_tileK_herm (L n q : ℕ) [NeZero n] (lam κ E : ℝ) (V : Site L → ℝ) :
    (tileK L n q lam κ E V).IsHermitian :=
  Matrix.isHermitian_blockDiagonal_iff.2 fun _ => torusK_isHermitian _ _ _ _ _

/-- The count and the diagonal of the projection of the direct sum, square by square. -/
private theorem cutoff_tileK_counts {L n q : ℕ} [NeZero n] (h E : ℝ) (V : Site L → ℝ)
    (I : Set ℝ) :
    specIn (cutoff_tileK_herm L n q h (h ^ 2)⁻¹ E V) I = ∑ i : Fin q × Fin q,
      specIn (torusK_isHermitian 1 h (h ^ 2)⁻¹ E fun b : Site n => V (tileSite L (b, i))) I ∧
      ∀ x i, specMass (cutoff_tileK_herm L n q h (h ^ 2)⁻¹ E V) I (x, i) =
        specMass (torusK_isHermitian 1 h (h ^ 2)⁻¹ E fun b : Site n => V (tileSite L (b, i))) I x :=
  spec_block (fun i => torusK_isHermitian 1 h (h ^ 2)⁻¹ E fun b : Site n =>
    V (tileSite L (b, i))) I

/-- The change of period at every sample, from the large torus to the squares: either sign and every
parity of the large torus, the upper sign on the squares, §74 [pow:sec]. -/
theorem period_down {sg h a v η : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (hq : q * n ≤ L) (E : ℝ)
    (V : Site L → ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (hη : 0 < η) (hη' : η < 1) :
    (specIn (torusK_isHermitian sg h (h ^ 2)⁻¹ E V) (Set.Icc (-a) v) : ℝ) ≤
      (∑ i : Fin q × Fin q, (specCount (torusK_isHermitian 1 h (h ^ 2)⁻¹ E
          fun b : Site n => V (tileSite L (b, i))) (periodLevel a v η) : ℝ)) +
        (η ^ 2)⁻¹ * ∑ x ∈ torusCollar L n q h,
          specMass (torusK_isHermitian sg h (h ^ 2)⁻¹ E V) (Set.Icc (-a) v) x := by
  have h1 := count_project (torusK_isHermitian sg h (h ^ 2)⁻¹ E V)
    (cutoff_tileK_herm L n q h (h ^ 2)⁻¹ E V) (tileDown L n q sg h) (torusCollar L n q h) ha hv hη
    hη' (fun f => (tileDown_form hsg hh hq E V f).1) fun f => (tileDown_form hsg hh hq E V f).2
  rw [(specCount_split (cutoff_tileK_herm L n q h (h ^ 2)⁻¹ E V) 0 _).1,
    (cutoff_tileK_counts h E V _).1] at h1
  push_cast at h1
  simp only [← (specCount_split (torusK_isHermitian _ _ _ _ _) 0 _).1] at h1
  exact h1

/-- The change of period at every sample, from the squares to the large torus, §74 [pow:sec]. -/
theorem period_up {sg h a v η : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (hq : q * n ≤ L) (E : ℝ)
    (V : Site L → ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (hη : 0 < η) (hη' : η < 1) :
    ∑ i : Fin q × Fin q, (specIn (torusK_isHermitian 1 h (h ^ 2)⁻¹ E
        fun b : Site n => V (tileSite L (b, i))) (Set.Icc (-a) v) : ℝ) ≤
      specCount (torusK_isHermitian sg h (h ^ 2)⁻¹ E V) (periodLevel a v η) +
        (η ^ 2)⁻¹ * ∑ i : Fin q × Fin q, ∑ b ∈ tileCollar n h,
          specMass (torusK_isHermitian 1 h (h ^ 2)⁻¹ E fun b : Site n => V (tileSite L (b, i)))
            (Set.Icc (-a) v) b := by
  have h1 := count_project (cutoff_tileK_herm L n q h (h ^ 2)⁻¹ E V)
    (torusK_isHermitian sg h (h ^ 2)⁻¹ E V) (tileUp L n q sg h)
    (tileCollar n h ×ˢ Finset.univ) ha hv hη hη'
    (fun f => (tileUp_form hsg hh hq E V f).1) fun f => (tileUp_form hsg hh hq E V f).2
  rw [(cutoff_tileK_counts h E V _).1, Finset.sum_product_right] at h1
  push_cast at h1
  simp only [(cutoff_tileK_counts h E V _).2] at h1
  exact h1

end AndersonEdge
