module

public import AndersonEdge.Removal.MaskedPass
public import Anderson2D.Scatter.Trace
public import Anderson2D.Transmission.DiskIntegral
public import Anderson2D.Comparison.HaarClose
public import Anderson2D.Comparison.AngularTorus
public import Anderson2D.Model.Finite

/-!
# Masks, probes and feedback

The full sample of the removal of §44.3 with one exponential clock per ordinary piece and one
independent real shift per piece, the states in which some contacts are kept at a given time and the
others are completed with their own shifts (§57), and the bound (59.5) [eq:C37],
(65.4) [disp:last-scale:4] on the completed law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

/-! ### The full sample -/

section Full

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- One tile with the closing times of its `n` ordinary pieces and the shifts of all its pieces;
`none` is the residual piece. -/
abbrev FullSample (t : Tile b q) (n : ℕ) : Type :=
  t.Sample × (Fin n → ℝ) × (Option (Fin n) → ℝ)

/-- The law of one tile with independent rate-one clocks and independent shifts (§44.3). -/
def fullTile (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (n : ℕ) :
    Measure (FullSample t n) :=
  (t.law s ν).prod ((Measure.pi fun _ => expMeasure 1).prod (Measure.pi fun k =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal))

/-- The law of independent tiles. -/
def fullLaw (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (m n : ℕ)
    [NeZero m] : Measure (Site m → FullSample t n) := Measure.pi fun _ => fullTile χ s A τ t ν n

/-- The strength at a centre: a marked contact that is kept has the residual and the pieces with
closing time after `θ`; a completed contact has none; a contact of the second alternative has
`σ'`. -/
def fullStr (s : TileScale) (τ : ℝ) {t : Tile b q} (kept : Bool) (θ : ℝ) (ω : FullSample t n) : ℝ :=
  if ω.1.1 = 1 then
    (if kept then s.p * (τ + copyBeta τ n * (Finset.univ.filter fun k => θ < ω.2.1 k).card) else 0)
  else if ω.1.1 = 2 then s.σ' else 0

/-- The real shift at a centre: the shifts of the pieces closed by the time `θ`, or of all pieces
including the residual one when the contact is completed. -/
def fullShift {t : Tile b q} (kept : Bool) (θ : ℝ) (ω : FullSample t n) : ℝ :=
  if ω.1.1 = 1 then
    (if kept then ∑ k, (if ω.2.1 k ≤ θ then ω.2.2 (some k) else 0) else ∑ k, ω.2.2 k)
  else 0

/-- The scattering matrix on the torus of sites with the contacts in `Q` kept at their times `θ`,
the other contacts completed, and fixed additional strengths `spec` (§57). -/
def maskState (s : TileScale) (τ : ℝ) (t : Tile b q) (spec : Site (b * m * q) → ℝ)
    (Q : Finset (Site m)) (θ : Site m → ℝ) (ω : Site m → FullSample t n) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatMatrix (torusHam (b * m * q) (gluePot b q m s.M (fun c => (ω c).1.2.2) +
      atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)))
    (atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec) s.E 0

/-- The distance of two sites in units. -/
def unitDist (x y : Site (b * m * q)) : ℝ := torusDist x y / q

/-- `‖S_{X,Y}‖²` in Hilbert–Schmidt norm. -/
def cutSq {L : ℕ} (S : Matrix (Site L) (Site L) ℂ) (X Y : Finset (Site L)) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, ‖S x y‖ ^ 2

/-- The candidates at distance between `r` and `r'` units of the site `i`. -/
def shell (b q m : ℕ) [NeZero m] (i : Site (b * m * q)) (r r' : ℝ) : Finset (Site m) :=
  Finset.univ.filter fun c =>
    r ≤ unitDist i (centreSite b q m c) ∧ unitDist i (centreSite b q m c) ≤ r'

/-- The sites of the centres of a set of tiles. -/
def centresOf (b q m : ℕ) (Q : Finset (Site m)) : Finset (Site (b * m * q)) :=
  Q.image (centreSite b q m)

open Classical in
/-- The tiles with centre strictly within `r` units of `i` from the first sample, the others from
the second (§57). -/
def splice {t : Tile b q} (i : Site (b * m * q)) (r : ℝ) (ω ω' : Site m → FullSample t n) :
    Site m → FullSample t n := fun c => if unitDist i (centreSite b q m c) < r then ω c else ω' c

/-- The strength `γ` at each site of `F`. -/
def probeStr {L : ℕ} (γ : ℝ) (F : Finset (Site L)) (x : Site L) : ℝ := if x ∈ F then γ else 0

/-- The inputs of the feedback argument (§59.1) at the probes `i`, `j` of strength `γ`, with
`T = C_T K`, pass length `S` and tolerance `ε₀`: the energy of (54.1) [eq:finish] per contact, the
aperture of the probes, the incident average (44.2) [eq:A3], and (57.2) [eq:C30],
(57.3) [eq:C31]. -/
structure FeedbackInputs (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ)
    (m n : ℕ) [NeZero m] (B₀ ε₀ ξ D K T S γ : ℝ) (i j : Site (b * m * q)) : Prop where
  /-- Without probes, the energy of each contact at the time `T` in units is at most `b² ε₀`. -/
  energy : ∀ c : Site m, ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => T) ω)
    (centreSite b q m c) / (q : ℝ) ^ 2 ∂fullLaw χ s A τ t ν m n ≤ (b : ℝ) ^ 2 * ε₀
  /-- The aperture of a probe after its insertion at the time `T`, alone or with the other one. -/
  probes : ∀ F : Finset (Site (b * m * q)), F ⊆ {i, j} → ∀ x ∈ F,
    ∫ ω, scatAlpha (maskState s τ t (probeStr γ F) Finset.univ (fun _ => T) ω) x
      ∂fullLaw χ s A τ t ν m n ≤ ((b * m : ℕ) : ℝ) ^ (-1 : ℝ)
  /-- (44.2) [eq:A3] with factor `K^{-401}` for every passive exterior. -/
  incident : LocalIncident χ s A τ ξ (K ^ (-401 : ℝ)) (K ^ (401 : ℝ)) (((b * m : ℕ) : ℝ) ^ (-D)) t n
  /-- (57.2) [eq:C30] at every time of the outer pass. -/
  outer : ∀ (Q : Finset (Site m)) (R : ℝ), ((b * m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ R →
    R ≤ ((b * m : ℕ) : ℝ) / 10 ^ 4 → Q ⊆ shell b q m i 0 R → ∀ r ∈ Set.Icc 0 S,
    ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ shell b q m i (2 * R) (4 * R))
        (fun c => if c ∈ shell b q m i (3 * R) (4 * R) then T + r else T) ω)
      (insert i (centresOf b q m Q)) (insert j (centresOf b q m (shell b q m i (3 * R) (4 * R))))
      ∂fullLaw χ s A τ t ν m n ≤ ((b * m : ℕ) : ℝ) ^ (-(9000 * B₀))
  /-- (57.3) [eq:C31] with one independent sample for each comparison. -/
  copies : ∀ (Q : Finset (Site m)) (R : ℝ), ((b * m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ R →
    R ≤ ((b * m : ℕ) : ℝ) / 10 ^ 4 → Q ⊆ shell b q m i 0 R →
    let St := maskState s τ t (probeStr γ {i, j}) (Q ∪ shell b q m i (2 * R) (4 * R)) fun _ => T
    let U := fun ω => cutSq (St ω) (insert i (centresOf b q m Q))
      (insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))))
    ∫ z, ‖St z.1 j j - St (splice i (3 * R) z.2 z.1) j j‖
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) +
      ∫ z, max (U z.1 - U (splice i (3 * R) z.1 z.2)) 0
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) ≤
      ((b * m : ℕ) : ℝ) ^ (-(1000 * B₀))

end Full

open Anderson2D.Comparison

section Model

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]
  {s : TileScale} {τ : ℝ} {t : Tile b q}

/-- The tile and the shifts of a full sample. -/
def masked_Part {t : Tile b q} (ω : Site m → FullSample t n) (c : Site m) : masked_Red t n :=
  ((ω c).1, (ω c).2.2)

/-- The states of §57 in these terms. -/
private theorem masked_state_eq (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m)) (θ : Site m → ℝ)
    (ω : Site m → FullSample t n) : maskState s τ t spec Q θ ω =
      masked_Cst s τ spec 0 Qᶜ (masked_Set θ fun a => (ω a.1).2.1 a.2) (masked_Part ω) := by
  have h1 : (fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)) =
      masked_Shift Qᶜ (masked_Set θ fun a => (ω a.1).2.1 a.2) (masked_Part ω) := by
    funext c
    unfold fullShift masked_Shift masked_Part masked_Set
    by_cases h : c ∈ Q <;> simp [h]
  have h2 : (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) =
      masked_Str s τ Qᶜ (masked_Set θ fun a => (ω a.1).2.1 a.2) (masked_Part ω) := by
    funext c
    unfold fullStr masked_Str masked_Part masked_Set
    by_cases h : c ∈ Q <;> simp [h]
  unfold maskState masked_Cst masked_Ham masked_Abs
  rw [h1, h2, add_zero]
  rfl

end Model

/-! ### The full sample as clocks and tiles -/

section Full

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The clocks of a full sample. -/
def masked_Clk {t : Tile b q} (ω : Site m → FullSample t n) (a : Site m × Fin n) : ℝ :=
  (ω a.1).2.1 a.2

private theorem masked_exp_prob : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private theorem masked_full_prob (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by
  have := masked_exp_prob
  have := fun b => masked_shift_prob hχ A b
  unfold fullLaw fullTile
  infer_instance

/-- The clocks and the tiles of a full sample are independent. -/
private theorem masked_full_split (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    MeasurePreserving (fun ω : Site m → FullSample t n => (masked_Clk ω, masked_Part ω))
      (fullLaw χ s A τ t ν m n) ((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
        (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)) := by
  have := masked_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  set S := Measure.pi fun k : Option (Fin n) =>
    shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal with hS
  have h1 : MeasurePreserving (fun x : FullSample t n => (x.2.1, (x.1, x.2.2)))
      (fullTile χ s A τ t ν n)
      ((Measure.pi fun _ : Fin n => expMeasure 1).prod (masked_RedLaw χ s A τ t ν n)) := by
    have h2 := (measurePreserving_prodAssoc (t.law s ν) (Measure.pi fun _ : Fin n => expMeasure 1)
      S).symm
    have h3 := (Measure.measurePreserving_swap (μ := t.law s ν)
      (ν := Measure.pi fun _ : Fin n => expMeasure 1)).prod (MeasurePreserving.id S)
    have h4 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => expMeasure 1) (t.law s ν) S
    exact (h4.comp h3).comp h2
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by unfold fullTile; infer_instance
  have h5 := measurePreserving_pi (fun _ : Site m => fullTile χ s A τ t ν n)
    (fun _ => (Measure.pi fun _ : Fin n => expMeasure 1).prod (masked_RedLaw χ s A τ t ν n))
    fun _ => h1
  have h6 := measurePreserving_arrowProdEquivProdArrow _ _ (Site m)
    (fun _ => Measure.pi fun _ : Fin n => expMeasure 1) (fun _ => masked_RedLaw χ s A τ t ν n)
  have h7 := (masked_field_proj (expMeasure 1) (fun a : Site m × Fin n => a)
    Function.injective_id).prod (MeasurePreserving.id
      (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n))
  exact (h7.comp h6).comp h5

private theorem masked_meas_set {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (hF : ∀ P, Measurable (F P)) (θ : Site m → ℝ) :
    Measurable fun p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) =>
      F (masked_Set θ p.1) p.2 := by
  have h1 : (fun p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) => F (masked_Set θ p.1) p.2) =
      fun p => ∑ P : Finset (Site m × Fin n), if masked_Set θ p.1 = P then F P p.2 else 0 := by
    funext p; rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [h1]
  refine Finset.measurable_sum _ fun P _ => Measurable.ite ?_ ((hF P).comp measurable_snd)
    measurable_const
  have h2 : {p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) | masked_Set θ p.1 = P} =
      ⋂ a : Site m × Fin n, {p | p.1 a ≤ θ a.1 ↔ a ∈ P} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, masked_Set, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [h2]
  refine MeasurableSet.iInter fun a => ?_
  have h3 : MeasurableSet {p : (Site m × Fin n → ℝ) × (Site m → masked_Red t n) |
      p.1 a ≤ θ a.1} := measurableSet_le ((measurable_pi_apply a).comp measurable_fst)
    measurable_const
  by_cases ha : a ∈ P
  · simpa only [ha, iff_true] using h3
  · simp only [ha, iff_false]; exact h3.compl

private theorem masked_meas_full (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (hF : ∀ P, Measurable (F P)) (θ : Site m → ℝ) :
    Measurable fun ω : Site m → FullSample t n => F (masked_Set θ (masked_Clk ω)) (masked_Part ω) :=
  (masked_meas_set hF θ).comp
    (masked_full_split (s := s) (A := 0) (τ := 0) (ν := ν) (χ := χ) hχ hl).measurable

/-- The mean over the full sample as a mean over the closed pieces. -/
private theorem masked_full_integral (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ} (hF : ∀ P, Measurable (F P))
    {C : ℝ} (hC : ∀ P v, |F P v| ≤ C) {θ : Site m → ℝ} (hθ : ∀ c, 0 ≤ θ c) :
    ∫ ω, F (masked_Set θ (masked_Clk ω)) (masked_Part ω) ∂fullLaw χ s A τ t ν m n =
      masked_Bern Finset.univ (fun a => 1 - Real.exp (-θ a.1)) fun P =>
        ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have := masked_exp_prob
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have hmp := masked_full_split (m := m) (n := n) (A := A) (τ := τ) hχ hl
  have hm := masked_meas_set hF θ
  have h1 : ∫ ω, F (masked_Set θ (masked_Clk ω)) (masked_Part ω) ∂fullLaw χ s A τ t ν m n =
      ∫ p, F (masked_Set θ p.1) p.2 ∂((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
        (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable).symm
  rw [h1, integral_prod _ (masked_integrable hm fun p => hC _ _)]
  exact masked_clock_law (fun a : Site m × Fin n => θ a.1) (fun a => hθ a.1) fun P =>
    ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)

end Full

/-! ### The feedback `z` at the second probe (§59.1) -/

section PortCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℂ} {j : ι} {z : ℂ}

/-- The indicator of a set of sites. -/
def masked_Ind (X : Finset ι) (u : ι) : ℝ := if u ∈ X then 1 else 0

private theorem masked_ind_diff (X : Finset ι) (u v : ι) : |masked_Ind X u - masked_Ind X v| ≤ 1 :=
    by
  unfold masked_Ind; split_ifs <;> simp

private theorem masked_entry_le (hS : S ∈ unitaryGroup ι ℂ) (u v : ι) : ‖S u v‖ ≤ 1 :=
  entry_norm_bound_of_unitary hS u v

private theorem masked_den (hS : S ∈ unitaryGroup ι ℂ) (hz : ‖z‖ < 1) :
    0 < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ ‖1 - z * S j j‖ := by
  refine ⟨by linarith, ?_⟩
  have h1 : ‖z * S j j‖ ≤ ‖z‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (masked_entry_le hS j j)
  have h2 := norm_sub_norm_le (1 : ℂ) (z * S j j)
  rw [norm_one] at h2
  linarith

/-- Entries off the probe after the feedback. -/
private theorem masked_port_off (hS : S ∈ unitaryGroup ι ℂ) (hz : ‖z‖ < 1) {u v : ι} (hu : u ≠ j)
    (hv : v ≠ j) : ‖redheffer S j z u v‖ ^ 2 ≤
      2 * ‖S u v‖ ^ 2 + 2 * ((1 - ‖z‖) ^ 2)⁻¹ * (‖S u j‖ ^ 2 * ‖S j v‖ ^ 2) := by
  obtain ⟨h0, h1⟩ := masked_den (j := j) hS hz
  have h2 : redheffer S j z u v = S u v + z * S u j * S j v / (1 - z * S j j) := by
    simp only [redheffer, ite_eq_right hu, ite_eq_right hv]
  have h3 : ‖z * S u j * S j v / (1 - z * S j j)‖ ^ 2 ≤
      ((1 - ‖z‖) ^ 2)⁻¹ * (‖S u j‖ ^ 2 * ‖S j v‖ ^ 2) := by
    rw [norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow, div_eq_inv_mul]
    have h4 : (‖1 - z * S j j‖ ^ 2)⁻¹ ≤ ((1 - ‖z‖) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le h1 2)
    have h5 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
    refine mul_le_mul h4 ?_ (by positivity) (by positivity)
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) h5
  rw [h2]
  have h4 := norm_add_le (S u v) (z * S u j * S j v / (1 - z * S j j))
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_nonneg (‖S u v‖ - ‖z * S u j * S j v / (1 - z * S j j)‖)]

/-- Entries at the probe after the feedback. -/
private theorem masked_port_col (hS : S ∈ unitaryGroup ι ℂ) (hz : ‖z‖ < 1) {u : ι} (hu : u ≠ j) :
    ‖redheffer S j z u j‖ ^ 2 ≤ ((1 - ‖z‖) ^ 2)⁻¹ * ‖S u j‖ ^ 2 := by
  obtain ⟨h0, h1⟩ := masked_den (j := j) hS hz
  have h2 : redheffer S j z u j = portTrans z * S u j / (1 - z * S j j) := by
    simp only [redheffer, ite_eq_right hu, ite_true]
  have h3 : ‖portTrans z‖ ^ 2 ≤ 1 := by
    unfold portTrans
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    · linarith [Complex.normSq_nonneg z]
    · rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
  rw [h2, norm_div, norm_mul, div_pow, mul_pow, div_eq_inv_mul]
  refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le h1 2)) ?_ (by positivity)
    (by positivity)
  exact mul_le_of_le_one_left (by positivity) h3

/-- The cut between `X` and a set `Y` after the feedback. -/
private theorem masked_port_cut (hS : S ∈ unitaryGroup ι ℂ) (hz : ‖z‖ < 1)
    (hT : ∀ u v, ¬ (u = j ∧ v = j) → ‖T u v‖ = ‖redheffer S j z u v‖) {X Y : Finset ι}
    (hX : j ∉ X) (hY : j ∉ Y) : ∑ u ∈ X, ∑ v ∈ Y, ‖T u v‖ ^ 2 ≤
      2 * (∑ u ∈ X, ∑ v ∈ Y, ‖S u v‖ ^ 2) +
        2 * ((1 - ‖z‖) ^ 2)⁻¹ * ∑ u ∈ X, ‖S u j‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu' : u ≠ j := fun h => hX (h ▸ hu)
  have h1 : ∑ v ∈ Y, ‖S j v‖ ^ 2 ≤ 1 := by
    rw [← masked_row_sum hS j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  calc _ ≤ ∑ v ∈ Y, (2 * ‖S u v‖ ^ 2 +
        2 * ((1 - ‖z‖) ^ 2)⁻¹ * (‖S u j‖ ^ 2 * ‖S j v‖ ^ 2)) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv' : v ≠ j := fun h => hY (h ▸ hv)
        rw [hT u v fun h => hu' h.1]
        exact masked_port_off hS hz hu' hv'
    _ = 2 * (∑ v ∈ Y, ‖S u v‖ ^ 2) +
        2 * ((1 - ‖z‖) ^ 2)⁻¹ * (‖S u j‖ ^ 2 * ∑ v ∈ Y, ‖S j v‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have h2 : ‖S u j‖ ^ 2 * ∑ v ∈ Y, ‖S j v‖ ^ 2 ≤ ‖S u j‖ ^ 2 :=
          mul_le_of_le_one_right (by positivity) h1
        have h3 : 0 ≤ 2 * ((1 - ‖z‖) ^ 2)⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The data energy of the indicator of `X` when the matrix lives on `X`, `Y` and the probe. -/
private theorem masked_ind_energy (hTs : Tᵀ = T) {X Y : Finset ι} (hX : j ∉ X) (hY : j ∉ Y)
    (hXY : Disjoint X Y) (hoff : ∀ u v, u ≠ v → v ∉ X → v ∉ Y → v ≠ j → T u v = 0) :
    dataEnergy T (masked_Ind X) =
      2 * ((∑ u ∈ X, ∑ v ∈ Y, ‖T u v‖ ^ 2) + ∑ u ∈ X, ‖T u j‖ ^ 2) := by
  unfold masked_Ind
  rw [masked_dataEnergy_indicator hTs, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have h1 : insert j Y ⊆ Xᶜ := by
    intro v hv
    rw [Finset.mem_compl]
    rcases Finset.mem_insert.1 hv with h | h
    · rwa [h]
    · exact Finset.disjoint_right.1 hXY h
  rw [← Finset.sum_subset h1 fun v hv hv' => ?_, Finset.sum_insert hY, add_comm]
  rw [Finset.mem_compl] at hv
  rw [Finset.mem_insert, not_or] at hv'
  rw [hoff u v (fun h => hv (h ▸ hu)) hv hv'.2 hv'.1]
  simp

/-- The start of a pass: the data energy after the feedback in terms of the cuts before it. -/
private theorem masked_port_start (hS : S ∈ unitaryGroup ι ℂ) (hz : ‖z‖ < 1)
    (hT : ∀ u v, ¬ (u = j ∧ v = j) → ‖T u v‖ = ‖redheffer S j z u v‖) (hTs : Tᵀ = T)
    {X Y : Finset ι} (hX : j ∉ X) (hY : j ∉ Y) (hXY : Disjoint X Y)
    (hoff : ∀ u v, u ≠ v → v ∉ X → v ∉ Y → v ≠ j → T u v = 0) :
    dataEnergy T (masked_Ind X) ≤ 4 * (∑ u ∈ X, ∑ v ∈ Y, ‖S u v‖ ^ 2) +
      6 * ((1 - ‖z‖) ^ 2)⁻¹ * ∑ u ∈ X, ‖S u j‖ ^ 2 := by
  rw [masked_ind_energy hTs hX hY hXY hoff]
  have h1 := masked_port_cut hS hz hT hX hY
  have h2 : ∑ u ∈ X, ‖T u j‖ ^ 2 ≤ ((1 - ‖z‖) ^ 2)⁻¹ * ∑ u ∈ X, ‖S u j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' : u ≠ j := fun h => hX (h ▸ hu)
    rw [hT u j fun h => hu' h.1]
    exact masked_port_col hS hz hu'
  linarith

/-- The rows of a set of sites in the data energy after the feedback. -/
private theorem masked_port_rows (hS : S ∈ unitaryGroup ι ℂ) (hz : ‖z‖ < 1)
    (hT : ∀ u v, ¬ (u = j ∧ v = j) → ‖T u v‖ = ‖redheffer S j z u v‖) (hTs : Tᵀ = T)
    {X Y : Finset ι} (hX : j ∉ X) (hY : j ∉ Y) (hXY : Disjoint X Y) :
    ∑ c ∈ Y, masked_Row T (masked_Ind X) c ≤
      2 * ((1 - ‖z‖) ^ 2)⁻¹ * ∑ u ∈ X, ∑ v ∈ insert j Y, ‖S u v‖ ^ 2 := by
  have h1 : ∀ c ∈ Y, masked_Row T (masked_Ind X) c = ∑ u ∈ X, ‖T u c‖ ^ 2 := fun c hc => by
    have hc' : c ∉ X := Finset.disjoint_right.1 hXY hc
    unfold masked_Row masked_Ind
    rw [ite_eq_right hc', ← Finset.sum_subset (Finset.subset_univ X)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [ite_eq_left hu]
      have := congrFun (congrFun hTs u) c
      rw [Matrix.transpose_apply] at this
      rw [this]
      ring
    · intro u _ hu
      rw [ite_eq_right hu]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine (masked_port_cut hS hz hT hX hY).trans ?_
  simp only [Finset.sum_insert hY, Finset.sum_add_distrib]
  have h2 : 1 ≤ ((1 - ‖z‖) ^ 2)⁻¹ := by
    obtain ⟨h0, -⟩ := masked_den (j := j) hS hz
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ h0.le (by linarith [norm_nonneg z]))
  have h3 : 0 ≤ ∑ u ∈ X, ∑ v ∈ Y, ‖S u v‖ ^ 2 := by positivity
  nlinarith

end PortCut

section PortState

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {s : TileScale} {τ : ℝ} {t : Tile b q}
  {spec : Site (b * m * q) → ℝ}

/-- The strengths of a state under the feedback `z` at the probe `j`. -/
def masked_Zspec (spec : Site (b * m * q) → ℝ) (j : Site (b * m * q)) (z : ℂ) :
    Site (b * m * q) → ℝ := Function.update spec j (masked_PortStr (spec j) z)

/-- The real shift of a state under the feedback `z` at the probe `j`. -/
def masked_Zdsp (spec : Site (b * m * q) → ℝ) (j : Site (b * m * q)) (z : ℂ) :
    Site (b * m * q) → ℝ := Pi.single j (masked_PortShift (spec j) z)

/-- A state under the feedback `z` in terms of the state without it (§59.1). -/
private theorem masked_feedback_state (hp : 0 ≤ s.p) (hσ : 0 ≤ s.σ') (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hspec : ∀ x, 0 ≤ spec x) {j : Site (b * m * q)} (hj : tilePos b q m j ≠ tileCtr b q)
    (hsj : 0 < spec j) {z : ℂ} (hz : ‖z‖ < 1) (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) :
    (∀ x y, ¬ (x = j ∧ y = j) →
      ‖masked_Cst s τ (masked_Zspec spec j z) (masked_Zdsp spec j z) R P v x y‖ =
        ‖redheffer (masked_Cst s τ spec 0 R P v) j z x y‖) ∧
    dataEnergy (masked_Cst s τ (masked_Zspec spec j z) (masked_Zdsp spec j z) R P v)
      (masked_Ind {j}) =
      2 * transFun z (masked_Cst s τ spec 0 R P v j j) := by
  have haj : masked_Abs s τ spec R P v j = spec j := by
    unfold masked_Abs; rw [Pi.add_apply, masked_atCentres_off _ hj, zero_add]
  have h1 : masked_Ham s (masked_Zdsp spec j z) R P v = masked_Ham s 0 R P v +
      Matrix.diagonal (Pi.single j (masked_PortShift (masked_Abs s τ spec R P v j) z)) := by
    rw [haj]
    ext x y
    rw [Matrix.add_apply, masked_ham_apply, masked_ham_apply, Matrix.diagonal_apply]
    unfold masked_Zdsp
    split_ifs <;> simp [add_assoc]
  have h2 : masked_Abs s τ (masked_Zspec spec j z) R P v =
      Function.update (masked_Abs s τ spec R P v) j
        (masked_PortStr (masked_Abs s τ spec R P v j) z) := by
    rw [haj]
    funext x
    unfold masked_Abs masked_Zspec
    by_cases hx : x = j
    · subst hx
      rw [Pi.add_apply, Function.update_self, Function.update_self, masked_atCentres_off _ hj,
        zero_add]
    · rw [Pi.add_apply, Function.update_of_ne hx, Function.update_of_ne hx, Pi.add_apply]
  have hsym := masked_ham_symm (s := s) (0 : Site (b * m * q) → ℝ) R P v
  have ha := masked_abs_nonneg hp hσ hτ hτ1 hspec R P v
  have haj' : 0 < masked_Abs s τ spec R P v j := by rw [haj]; exact hsj
  constructor
  · intro x y hxy
    unfold masked_Cst
    rw [h1, h2]
    exact masked_port hsym ha s.E j haj' hz x y hxy
  · unfold masked_Cst
    rw [h1, h2]
    exact masked_port_trans hsym ha s.E j haj' hz

private theorem masked_zspec_nonneg (hspec : ∀ x, 0 ≤ spec x) (j : Site (b * m * q)) {z : ℂ}
    (hz : ‖z‖ < 1) (x : Site (b * m * q)) : 0 ≤ masked_Zspec spec j z x := by
  unfold masked_Zspec
  by_cases hx : x = j
  · subst hx
    rw [Function.update_self]
    unfold masked_PortStr
    refine div_nonneg (mul_nonneg (hspec _) ?_) (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  · rw [Function.update_of_ne hx]; exact hspec x

private theorem masked_zspec_core {rc : ℕ} (h : masked_OffCore b q m rc spec) (j : Site (b * m * q))
    (z : ℂ) :
    masked_OffCore b q m rc (masked_Zspec spec j z) ∧ masked_OffCore b q m rc
      (masked_Zdsp spec j z) :=
      by
  constructor <;> intro x hx
  · unfold masked_Zspec
    by_cases hxj : x = j
    · subst hxj
      rw [Function.update_self, h x hx]; simp [masked_PortStr]
    · rw [Function.update_of_ne hxj]; exact h x hx
  · unfold masked_Zdsp
    by_cases hxj : x = j
    · subst hxj
      rw [Pi.single_eq_same, h x hx]; simp [masked_PortShift]
    · exact Pi.single_eq_of_ne hxj _

private theorem masked_zspec_chan (spec : Site (b * m * q) → ℝ) (j : Site (b * m * q)) (z : ℂ) :
    masked_Chan b q m (masked_Zspec spec j z) ⊆ masked_Chan b q m spec := by
  intro x hx
  simp only [masked_Chan, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  refine hx.imp id fun h h0 => h ?_
  unfold masked_Zspec
  by_cases hxj : x = j
  · subst hxj; rw [Function.update_self, h0]; simp [masked_PortStr]
  · rw [Function.update_of_ne hxj, h0]

end PortState

/-! ### Means over closures and tiles -/

section Step

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {spec : Site (b * m * q) → ℝ} {Cm ξ ε θ δ : ℝ}

/-- The mean over the pieces closed by the times `θ` and over the tiles. -/
def masked_Avg (χ : ℝ → ℝ) (s : TileScale) (A τ : ℝ) (t : Tile b q) (ν : Measure ℝ) (θ : Site m → ℝ)
    (F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ) : ℝ :=
  masked_Bern Finset.univ (fun a => 1 - Real.exp (-θ a.1)) fun P =>
    ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)

private theorem masked_avg_eq (θ : Site m → ℝ)
    (F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ) :
    masked_Avg χ s A τ t ν θ F = masked_Bern Finset.univ (fun a => 1 - Real.exp (-θ a.1)) fun P =>
      ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := rfl

/-- Bounded functions with measurable values. -/
def masked_Bdd {t : Tile b q} (F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ) : Prop
  :=
  (∀ P, Measurable (F P)) ∧ ∃ C, ∀ P v, |F P v| ≤ C

section Avg

variable {F F' : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ} {θ : Site m → ℝ}

private theorem masked_bdd_int (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hF : masked_Bdd F) (P : Finset (Site m × Fin n)) :
    Integrable (F P) (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := by
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  obtain ⟨h1, C, hC⟩ := hF
  exact masked_integrable (h1 P) (hC P)

private theorem masked_avg_mono (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hF : masked_Bdd F) (hF' : masked_Bdd F') (hθ : ∀ c, 0 ≤ θ c)
    (h : ∀ P, ∀ᵐ v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n), F P v ≤ F' P v) :
    masked_Avg χ s A τ t ν θ F ≤ masked_Avg χ s A τ t ν θ F' := by
  have h4 : ∀ P ⊆ (Finset.univ : Finset (Site m × Fin n)),
      ∫ v, F P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≤
        ∫ v, F' P v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := fun P _ => by
    have h1 := masked_bdd_int (A := A) (τ := τ) hχ hl hF P
    have h2 := masked_bdd_int (A := A) (τ := τ) hχ hl hF' P
    have h3 := h P
    exact integral_mono_ae h1 h2 h3
  exact masked_bern_mono (fun a : Site m × Fin n => masked_exp_mem (hθ a.1)) h4

private theorem masked_avg_add (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hF : masked_Bdd F) (hF' : masked_Bdd F') :
    masked_Avg χ s A τ t ν θ (fun P v => F P v + F' P v) =
      masked_Avg χ s A τ t ν θ F + masked_Avg χ s A τ t ν θ F' := by
  rw [masked_avg_eq, masked_avg_eq, masked_avg_eq, ← masked_bern_add]
  congr 1
  funext P
  exact integral_add (masked_bdd_int hχ hl hF P) (masked_bdd_int hχ hl hF' P)

private theorem masked_avg_mul (c : ℝ) :
    masked_Avg χ s A τ t ν θ (fun P v => c * F P v) = c * masked_Avg χ s A τ t ν θ F := by
  rw [masked_avg_eq, masked_avg_eq, ← masked_bern_mul]
  simp only [integral_const_mul]

end Avg

private theorem masked_bdd_mul {F F' : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (h : masked_Bdd F) (h' : masked_Bdd F') : masked_Bdd fun P v => F P v * F' P v := by
  obtain ⟨h1, C, hC⟩ := h
  obtain ⟨h1', C', hC'⟩ := h'
  refine ⟨fun P => (h1 P).mul (h1' P), C * C', fun P v => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC P v) (hC' P v) (abs_nonneg _) ((abs_nonneg _).trans (hC P v))

private theorem masked_bdd_const (c : ℝ) :
    masked_Bdd fun (_ : Finset (Site m × Fin n)) (_ : Site m → masked_Red t n) => c :=
  ⟨fun _ => measurable_const, |c|, fun _ _ => le_rfl⟩

private theorem masked_bdd_add {F F' : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (h : masked_Bdd F) (h' : masked_Bdd F') : masked_Bdd fun P v => F P v + F' P v := by
  obtain ⟨h1, C, hC⟩ := h
  obtain ⟨h1', C', hC'⟩ := h'
  exact ⟨fun P => (h1 P).add (h1' P), C + C', fun P v =>
    (abs_add_le _ _).trans (add_le_add (hC P v) (hC' P v))⟩

private theorem masked_cut_mem {L : ℕ} [NeZero L] {S : Matrix (Site L) (Site L) ℂ}
    (hS : S ∈ unitaryGroup (Site L) ℂ) (X Y : Finset (Site L)) :
    0 ≤ cutSq S X Y ∧ cutSq S X Y ≤ X.card := by
  unfold cutSq
  refine ⟨by positivity, ?_⟩
  calc _ ≤ ∑ x ∈ X, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [← masked_row_sum hS x]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => by positivity
    _ = X.card := by simp

private theorem masked_bdd_cut (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm) (R : Finset (Site m))
    (X Y : Finset (Site (b * m * q))) :
    masked_Bdd fun P (v : Site m → masked_Red t n) => cutSq (masked_Cst s τ spec 0 R P v) X Y := by
  refine ⟨fun P => ?_, X.card, fun P v => ?_⟩
  · unfold cutSq
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
      (masked_meas_cst spec 0 R P x y).norm.pow_const 2
  · obtain ⟨h1, h2⟩ := masked_cut_mem (masked_ctx_unitary h (dsp := 0) R P v).1 X Y
    rwa [abs_of_nonneg h1]

private theorem masked_meas_trans (z : ℂ) : Measurable (transFun z) := by
  unfold transFun Complex.normSq
  simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  fun_prop

private theorem masked_bdd_trans (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (R : Finset (Site m))
    (j : Site (b * m * q)) {z : ℂ} (hz : ‖z‖ < 1) :
    masked_Bdd fun P (v : Site m → masked_Red t n) =>
      transFun z (masked_Cst s τ spec 0 R P v j j) := by
  refine ⟨fun P => (masked_meas_trans z).comp (masked_meas_cst spec 0 R P j j), 1, fun P v => ?_⟩
  obtain ⟨h1, h2⟩ := transFun_mem_Icc hz (masked_entry_le
    (masked_ctx_unitary h (dsp := 0) R P v).1 j j)
  rwa [abs_of_nonneg h1]

private theorem masked_centre_mem {Q : Finset (Site m)} {x : Site (b * m * q)} :
    x ∈ centresOf b q m Q ↔ tilePos b q m x = tileCtr b q ∧ tileOf b q m x ∈ Q := by
  unfold centresOf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [masked_centre, masked_tilePos_site, masked_tileOf_site]
    exact ⟨rfl, hc⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, ((masked_centre_iff x).1 h1).symm⟩

/-- A completed contact that is absent from the additional strengths decouples. -/
private theorem masked_cst_off {spec' dsp : Site (b * m * q) → ℝ}
    {R : Finset (Site m)} {P : Finset (Site m × Fin n)} {v : Site m → masked_Red t n}
    (hl : ∀ c, (v c).1.1 ≠ 2) {x y : Site (b * m * q)} (hxy : x ≠ y) (hy : spec' y = 0)
    (hR : y ∉ centresOf b q m Rᶜ) : masked_Cst s τ spec' dsp R P v x y = 0 := by
  refine masked_scat_off _ _ _ hxy (Or.inr ?_)
  unfold masked_Abs
  rw [Pi.add_apply, hy, add_zero]
  by_cases h : tilePos b q m y = tileCtr b q
  · have h1 : tileOf b q m y ∈ R := by
      by_contra h2
      exact hR (masked_centre_mem.2 ⟨h, Finset.mem_compl.2 h2⟩)
    rw [(masked_centre_iff y).1 h, masked_atCentres_centre]
    unfold masked_Str
    rw [ite_eq_right (hl _)]
    split_ifs <;> rfl
  · exact masked_atCentres_off _ h

/-- Without the second alternative every tile is absent or marked. -/
private theorem masked_status_ae (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hp : s.p' = 0) : ∀ᵐ v ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n),
      ∀ c, (v c).1.1 ≠ 2 := by
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have hsh := fun b => masked_shift_prob hχ A b
  have h1 : ∀ᵐ x ∂t.law s ν, x.1 ≠ 2 := by
    have h0 : ∀ (i : Fin 3) (μ : Measure (t.Lab × TileField (b * q))), i ≠ 2 →
        ∀ᵐ x ∂(Measure.dirac i).prod μ, x.1 ≠ 2 := fun i μ hi =>
      Measure.quasiMeasurePreserving_fst.ae ((ae_dirac_iff
        (measurableSet_singleton (2 : Fin 3)).compl).2 hi)
    unfold Tile.law
    rw [ae_add_measure_iff, ae_add_measure_iff, hp, ENNReal.ofReal_zero, zero_smul,
      Measure.prod_zero]
    exact ⟨⟨h0 1 _ (by decide), by simp⟩, h0 0 _ (by decide)⟩
  have h2 : ∀ᵐ x ∂masked_RedLaw χ s A τ t ν n, x.1.1 ≠ 2 := by
    unfold masked_RedLaw
    exact Measure.quasiMeasurePreserving_fst.ae h1
  rw [ae_all_iff]
  exact fun c => (measurePreserving_eval (fun _ : Site m => masked_RedLaw χ s A τ t ν n)
    c).quasiMeasurePreserving.ae h2

end Step

/-! ### One mask at a fixed second sample (§59.1) -/

section Step

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {spec : Site (b * m * q) → ℝ} {Cm ξ ε θ δ : ℝ}

/-- The standing assumptions under the feedback `z`. -/
private theorem masked_ctx_z (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm) (j : Site (b * m * q))
    {z : ℂ}
    (hz : ‖z‖ < 1) : masked_Ctx (m := m) χ s A τ t ν n (masked_Zspec spec j z) Cm :=
  ⟨h.cut, h.prob, h.p_pos, h.late, h.A_pos, h.tau_pos, h.tau_lt, h.n_pos,
    masked_zspec_nonneg h.spec_nonneg j hz, h.mean⟩

private theorem masked_err_le (hδ : 0 ≤ δ) (j : Site (b * m * q)) (z : ℂ) (B : Finset (Site m)) :
    masked_Err (masked_Zspec spec j z) B δ ≤ masked_Err spec Finset.univ δ := by
  unfold masked_Err
  have h1 : (B.card : ℝ) ≤ (Finset.univ : Finset (Site m)).card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_univ B)
  have h2 : ((masked_Chan b q m (masked_Zspec spec j z)).card : ℝ) ≤ (masked_Chan b q m spec).card
      :=
      by
    exact_mod_cast Finset.card_le_card (masked_zspec_chan spec j z)
  gcongr

private theorem masked_term_le (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (j : Site (b * m * q)) (z : ℂ)
    (B : Finset (Site m)) (S : ℝ) :
    masked_Term s A τ (masked_Zspec spec j z) B S ≤ masked_Term s A τ spec Finset.univ S := by
  unfold masked_Term
  have h1 : (B.card : ℝ) ≤ (Finset.univ : Finset (Site m)).card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_univ B)
  have h2 : ((masked_Chan b q m (masked_Zspec spec j z)).card : ℝ) ≤ (masked_Chan b q m spec).card
      :=
      by
    exact_mod_cast Finset.card_le_card (masked_zspec_chan spec j z)
  have h3 := h.p_pos
  have h4 := h.A_pos
  have h5 := h.tau_pos
  gcongr

private theorem masked_bdd_D (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    {f : Site (b * m * q) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ 1) (dsp : Site (b * m * q) → ℝ) (R : Finset (Site m)) :
    masked_Bdd fun P (v : Site m → masked_Red t n) => dataEnergy (masked_Cst s τ spec dsp R P v) f
      :=
  ⟨fun P => masked_meas_D R P, (masked_Chan b q m spec).card, fun P v => by
    obtain ⟨h1, h2⟩ := masked_ctx_D h hf (dsp := dsp) R P v
    rwa [abs_of_nonneg h1]⟩

/-- On two channels the two indicators have the same data energy. -/
private theorem masked_ind_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} {j : ι}
    {X : Finset ι} (hX : j ∉ X) (hTs : Tᵀ = T) (hoff : ∀ u v, u ≠ v → v ∉ X → v ≠ j → T u v = 0) :
    dataEnergy T (masked_Ind X) = dataEnergy T (masked_Ind {j}) := by
  have hsym : ∀ u v, T u v = T v u := fun u v => by
    have := congrFun (congrFun hTs v) u
    rwa [Matrix.transpose_apply] at this
  have h1 : ∀ u, (u ∈ X ∨ u = j) → masked_Ind X u = 1 - masked_Ind {j} u := by
    intro u hu
    unfold masked_Ind
    rcases hu with hu | hu
    · rw [ite_eq_left hu, ite_eq_right (by rw [Finset.mem_singleton]; rintro rfl; exact hX hu)]
      ring
    · subst hu; rw [ite_eq_right hX, ite_eq_left (Finset.mem_singleton_self _)]; ring
  unfold dataEnergy
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv; simp
  by_cases hv : v ∈ X ∨ v = j
  · by_cases hu : u ∈ X ∨ u = j
    · rw [h1 u hu, h1 v hv]; ring
    · rw [not_or] at hu
      rw [hsym u v, hoff v u (Ne.symm huv) hu.1 hu.2]; simp
  · rw [not_or] at hv
    rw [hoff u v huv hv.1 hv.2]; simp

private theorem masked_sum_insert_cut {L : ℕ} (S : Matrix (Site L) (Site L) ℂ)
    (X Y : Finset (Site L))
    {j : Site L} (hY : j ∉ Y) : cutSq S X (insert j Y) =
      (∑ u ∈ X, ‖S u j‖ ^ 2) + ∑ u ∈ X, ∑ v ∈ Y, ‖S u v‖ ^ 2 := by
  unfold cutSq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_insert hY

/-- The configuration of one mask: kept contacts `Q`, the two parts of the shell, the probes. -/
structure masked_Mask (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (rc : ℕ)
    (Q Zi Zo : Finset (Site m)) (i j : Site (b * m * q)) : Prop where
  /-- The kept contacts are off the inner shell. -/
  disj₁ : Disjoint Q Zi
  /-- The kept contacts are off the outer shell. -/
  disj₂ : Disjoint Q Zo
  /-- The two shells are disjoint. -/
  disj₃ : Disjoint Zi Zo
  /-- The probes are distinct. -/
  ne : i ≠ j
  /-- The first probe is off the cores. -/
  core₁ : tilePos b q m i ∉ tileSquare b q rc
  /-- The second probe is off the cores. -/
  core₂ : tilePos b q m j ∉ tileSquare b q rc

private theorem masked_probe_core {γ : ℝ} {rc : ℕ} {F : Finset (Site (b * m * q))}
    (hF : ∀ x ∈ F, tilePos b q m x ∉ tileSquare b q rc) :
    masked_OffCore b q m rc (probeStr γ F) := fun x hx => by
  unfold probeStr
  exact ite_eq_right fun h => hF x h hx

private theorem masked_probe_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {L : ℕ} (F : Finset (Site L)) (x : Site L)
    :
    0 ≤ probeStr γ F x := by unfold probeStr; split_ifs <;> simp [hγ]

private theorem masked_core_ne_ctr {rc : ℕ} {x : Site (b * m * q)}
    (h : tilePos b q m x ∉ tileSquare b q rc) : tilePos b q m x ≠ tileCtr b q :=
  fun h' => h (by rw [h']; exact masked_ctr_core rc)

/-- The entry at the site `j` of the state in which the contacts `K` are kept. -/
def masked_Read (s : TileScale) (τ : ℝ) {t : Tile b q} (spec : Site (b * m * q) → ℝ)
    (j : Site (b * m * q)) (K : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) : ℂ := masked_Cst s τ spec 0 Kᶜ P v j j

/-- The cut between `X` and `Y` of the state in which the contacts `K` are kept. -/
def masked_CutK (s : TileScale) (τ : ℝ) {t : Tile b q} (spec : Site (b * m * q) → ℝ)
    (X Y : Finset (Site (b * m * q))) (K : Finset (Site m)) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) : ℝ := cutSq (masked_Cst s τ spec 0 Kᶜ P v) X Y

/-- The additive error of one mask. -/
def masked_StepErr (G S Cm ε y e er te : ℝ) : ℝ :=
  G * ((6 + 8 * S * Cm) * y * e + te + S * er) + 2 * te + S * (4 * ε * (G * (S * er)) + er)

-- One long computation with many explicit integrals.
set_option maxHeartbeats 1000000 in
/-- One mask of the feedback argument for fixed data of the second sample, under the feedback `z`
and with a weight `w` that depends on the outer contacts up to the time `T` only (§59.1). -/
private theorem masked_step_fixed {γ : ℝ} {i j : Site (b * m * q)} (hγ : 0 < γ)
    (h : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {Q Zi Zo : Finset (Site m)} (hM : masked_Mask b q m s.rc Q Zi Zo i j)
    {z : ℂ} (hz : ‖z‖ < 1) {w : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ}
    (hw : ∀ P, Measurable (w P)) (hw1 : ∀ P v, 0 ≤ w P v ∧ w P v ≤ 1)
    (hwo : ∀ P₀, ∀ c ∈ Zo, ∀ κ, (∀ k, κ = some k → (c, k) ∉ P₀) → ∀ v y,
      w P₀ (masked_Put v c κ y) = w P₀ v)
    (hwi : ∀ P₀, ∀ c ∈ Zi, ∀ v x, w P₀ (Function.update v c x) = w P₀ v)
    {S T e er te : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (her : masked_Err (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) δ ≤ er)
    (hte : masked_Term s A τ (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) S ≤ te)
    (hout : ∀ r ∈ Set.Icc 0 S, masked_Avg (n := n) χ s A τ t ν
      (fun c => if c ∈ Zo then T + r else T) (masked_CutK s τ (probeStr γ {i, j})
        (insert i (centresOf b q m Q)) (insert j (centresOf b q m Zo)) (Q ∪ (Zi ∪ Zo))) ≤ e) :
    masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        2 * transFun z (masked_Read s τ (probeStr γ {i, j}) j Q P v)) ≤
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => (1 - w P v) *
        (2 * transFun z (masked_Read s τ (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) P v))) +
      4 * ε * S * Real.exp (4 * ε * S) * masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        2 * transFun z (masked_Read s τ (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) P v)) +
      4 * Real.exp (4 * ε * S) * masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        masked_CutK s τ (probeStr γ {i, j}) (insert i (centresOf b q m Q))
          (insert j (centresOf b q m (Zi ∪ Zo))) (Q ∪ (Zi ∪ Zo)) P v) +
      masked_StepErr (Real.exp (4 * ε * S)) S Cm ε ((1 - ‖z‖) ^ 2)⁻¹ e er te := by
  set spec := probeStr γ {i, j} with hsp
  set K := Q ∪ (Zi ∪ Zo) with hK
  set X := insert i (centresOf b q m Q) with hX
  set sz := masked_Zspec spec j z with hsz
  set dz := masked_Zdsp spec j z with hdz
  have hχ := h.cut
  have hl := h.prob
  have hcz := masked_ctx_z h j hz
  have hci := masked_core_ne_ctr hM.core₁
  have hcj := masked_core_ne_ctr hM.core₂
  have hcore : masked_OffCore b q m s.rc spec := masked_probe_core fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hM.core₁
    · rw [Finset.mem_singleton.1 hx]; exact hM.core₂
  obtain ⟨hcore1, hcore2⟩ := masked_zspec_core hcore j z
  have hspj : spec j = γ := by rw [hsp]; simp [probeStr]
  have hfb := fun R P (v : Site m → masked_Red t n) => masked_feedback_state (τ := τ) h.p_pos.le
      h.late
    h.tau_pos.le h.tau_lt.le h.spec_nonneg hcj (by rw [hspj]; exact hγ) hz R P v
  have hU := fun R P (v : Site m → masked_Red t n) => masked_ctx_unitary h (dsp := 0) R P v
  have hUz := fun R P (v : Site m → masked_Red t n) => masked_ctx_unitary hcz (dsp := dz) R P v
  -- the sites
  have hno : ∀ {x} {C : Finset (Site m)}, tilePos b q m x ≠ tileCtr b q → x ∉ centresOf b q m C :=
    fun hx h' => hx (masked_centre_mem.1 h').1
  have hjX : j ∉ X := by
    rw [hX, Finset.mem_insert, not_or]
    exact ⟨hM.ne.symm, hno hcj⟩
  have hXd : ∀ C : Finset (Site m), Disjoint Q C → Disjoint X (centresOf b q m C) := fun C hC => by
    rw [hX, Finset.disjoint_insert_left]
    refine ⟨hno hci, Finset.disjoint_left.2 fun x hx hx' => ?_⟩
    exact Finset.disjoint_left.1 hC (masked_centre_mem.1 hx).2 (masked_centre_mem.1 hx').2
  have hsz0 : ∀ y, y ∉ X → y ≠ j → sz y = 0 := fun y hy hyj => by
    rw [hsz]; unfold masked_Zspec
    rw [Function.update_of_ne hyj, hsp]
    unfold probeStr
    refine ite_eq_right fun h' => ?_
    rcases Finset.mem_insert.1 h' with rfl | h'
    · exact hy (Finset.mem_insert_self _ _)
    · exact hyj (Finset.mem_singleton.1 h')
  have hae := masked_status_ae (m := m) (n := n) (A := A) (τ := τ) hχ hl hp'
  have hoff : ∀ (C : Finset (Site m)) P (v : Site m → masked_Red t n), (∀ c, (v c).1.1 ≠ 2) →
      ∀ x y, x ≠ y → y ∉ X → y ∉ centresOf b q m C → y ≠ j →
        masked_Cst s τ sz dz (Q ∪ C)ᶜ P v x y = 0 := fun C P v hv x y hxy hyX hyC hyj => by
    refine masked_cst_off hv hxy (hsz0 y hyX hyj) ?_
    rw [compl_compl, masked_centre_mem]
    rintro ⟨h1, h2⟩
    rcases Finset.mem_union.1 h2 with h2 | h2
    · exact hyX (Finset.mem_insert_of_mem (masked_centre_mem.2 ⟨h1, h2⟩))
    · exact hyC (masked_centre_mem.2 ⟨h1, h2⟩)
  -- the split of the end value
  have hu0 : ∀ c, (0 : ℝ) ≤ (fun _ : Site m => T) c := fun _ => hT
  have hind := fun Y : Finset (Site (b * m * q)) => masked_ind_diff Y
  have hbw : masked_Bdd w := ⟨hw, 1, fun P v => by rw [abs_of_nonneg (hw1 P v).1]; exact
      (hw1 P v).2⟩
  have hbw' : masked_Bdd fun P v => 1 - w P v :=
    ⟨fun P => measurable_const.sub (hw P), 1, fun P v => by
      rw [abs_of_nonneg (by linarith [hw1 P v])]; linarith [hw1 P v]⟩
  have hD := fun R (Y : Finset (Site (b * m * q))) =>
    masked_bdd_D (n := n) hcz (hind Y) dz R
  have hbt := fun R => masked_bdd_trans (n := n) h R j hz
  have hc2 := masked_bdd_const (m := m) (n := n) (t := t) (2 : ℝ)
  have step1 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        2 * transFun z (masked_Read s τ spec j Q P v)) ≤
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => (1 - w P v) *
        dataEnergy (masked_Cst s τ sz dz Qᶜ P v) (masked_Ind {j})) +
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        dataEnergy (masked_Cst s τ sz dz Qᶜ P v) (masked_Ind X)) := by
    rw [← masked_avg_add hχ hl (masked_bdd_mul hbw' (hD _ _)) (masked_bdd_mul hbw (hD _ _))]
    refine masked_avg_mono hχ hl (masked_bdd_mul hc2 (hbt Qᶜ))
      (masked_bdd_add (masked_bdd_mul hbw' (hD _ _)) (masked_bdd_mul hbw (hD _ _))) hu0
      fun P => ?_
    filter_upwards [hae] with v hv
    have h1 := masked_ind_comp hjX (hUz Qᶜ P v).2 fun x y hxy hy hyj => by
      have := hoff ∅ P v hv x y hxy hy (by simp [centresOf]) hyj
      rwa [Finset.union_empty] at this
    rw [h1, (hfb Qᶜ P v).2]
    unfold masked_Read
    apply le_of_eq
    ring
  -- the sets of contacts
  have hKd : Disjoint Q (Zi ∪ Zo) := Finset.disjoint_union_right.2 ⟨hM.disj₁, hM.disj₂⟩
  have hQc : Qᶜ = Kᶜ ∪ (Zi ∪ Zo) := by
    ext c
    have := fun h1 : c ∈ Q => Finset.disjoint_left.1 hKd h1
    simp only [hK, Finset.mem_compl, Finset.mem_union] at this ⊢
    tauto
  have hZK : Disjoint (Zi ∪ Zo) Kᶜ := Finset.disjoint_left.2 fun c hc hc' =>
    Finset.mem_compl.1 hc' (Finset.mem_union_right _ hc)
  set G := Real.exp (4 * ε * S) with hG
  have hG0 : 0 < G := Real.exp_pos _
  have her' := fun B => (masked_err_le (spec := spec) hδ j z B).trans her
  have hte' := fun B => (masked_term_le h j z B S).trans hte
  have hpT : ∀ a : Site m × Fin n, 0 ≤ 1 - Real.exp (-T) ∧ 1 - Real.exp (-T) ≤ 1 :=
    fun _ => masked_exp_mem hT
  have hputi : ∀ (P₀ : Finset (Site m × Fin n)), ∀ c ∈ Zi ∪ Zo, ∀ κ,
      (∀ k, κ = some k → (c, k) ∉ P₀) → ∀ v y, w P₀ (masked_Put v c κ y) = w P₀ v := by
    intro P₀ c hc κ hκ v y
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hwi P₀ c hc v _
    · exact hwo P₀ c hc κ hκ v y
  -- the part with the small feedback
  have step2 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => (1 - w P v) *
        dataEnergy (masked_Cst s τ sz dz Qᶜ P v) (masked_Ind {j})) ≤
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => (1 - w P v) *
        dataEnergy (masked_Cst s τ sz dz Kᶜ P v) (masked_Ind {j})) +
      4 * ε * S * G * masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => 1 *
        dataEnergy (masked_Cst s τ sz dz Kᶜ P v) (masked_Ind {j})) +
      (S * (4 * ε * (G * (S * er)) + er) + te) := by
    rw [hQc]
    have h1 : ∀ P : Finset (Site m × Fin n), masked_Mean χ s A τ ν sz dz (masked_Ind {j})
        (fun v => 1 - w P v) (Kᶜ ∪ (Zi ∪ Zo)) P ≤
        masked_Mean χ s A τ ν sz dz (masked_Ind {j}) (fun v => 1 - w P v) Kᶜ P +
        4 * ε * S * G * masked_Mean χ s A τ ν sz dz (masked_Ind {j})
          (fun _ : Site m → masked_Red t n => 1) Kᶜ P +
        (S * (4 * ε * (G * (S * er)) + er) + te) := fun P => by
      refine (masked_pass_weight hcz ht hinc hξ hε hδ hcore1 hcore2 (hind {j}) (hbw'.1 P)
        (fun v => ⟨by linarith [hw1 P v], by linarith [hw1 P v]⟩) hZK
        (fun c hc κ hκ v y => by simp only [hputi P c hc κ hκ v y]) hS).trans ?_
      have h2 := her' (Zi ∪ Zo)
      have h3 := hte' (Zi ∪ Zo)
      have h4 : S * (4 * ε * (G * (S * masked_Err sz (Zi ∪ Zo) δ)) + masked_Err sz (Zi ∪ Zo) δ) ≤
          S * (4 * ε * (G * (S * er)) + er) := by gcongr
      rw [← hG]
      linarith
    refine (masked_bern_mono hpT fun P _ => h1 P).trans (le_of_eq ?_)
    rw [masked_bern_add, masked_bern_add, masked_bern_mul, masked_bern_const]
    rfl
  -- the part with the large feedback: the inner contacts
  have step3 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        dataEnergy (masked_Cst s τ sz dz Qᶜ P v) (masked_Ind X)) ≤
      G * (masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        dataEnergy (masked_Cst s τ sz dz (Kᶜ ∪ Zo) P v) (masked_Ind X)) + S * er) + te := by
    have hQc' : Qᶜ = Kᶜ ∪ Zo ∪ Zi := by rw [hQc, Finset.union_comm Zi, Finset.union_assoc]
    rw [hQc']
    have h1 : ∀ P : Finset (Site m × Fin n), masked_Mean χ s A τ ν sz dz (masked_Ind X) (w P)
        (Kᶜ ∪ Zo ∪ Zi) P ≤
        G * masked_Mean χ s A τ ν sz dz (masked_Ind X) (w P) (Kᶜ ∪ Zo) P + (G * (S * er) + te) :=
        fun P => by
      refine (masked_pass_free hcz ht hinc hξ hε hδ hcore1 hcore2 (hind X) (hw P) (hw1 P)
        (Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_left.1 hZK).1, hM.disj₃⟩)
        (hwi P) P hS).trans ?_
      have h2 := her' Zi
      have h3 := hte' Zi
      have h4 : G * (S * masked_Err sz Zi δ) ≤ G * (S * er) := by gcongr
      rw [← hG, mul_add]
      linarith
    refine (masked_bern_mono hpT fun P _ => h1 P).trans (le_of_eq ?_)
    rw [masked_bern_add, masked_bern_mul, masked_bern_const, mul_add]
    exact (add_assoc _ _ _).symm
  -- the outer contacts
  have hy0 : 0 ≤ ((1 - ‖z‖) ^ 2)⁻¹ := by positivity
  have hbC : ∀ Y, masked_Bdd fun P (v : Site m → masked_Red t n) => masked_CutK s τ spec X Y K P v
      :=
    fun Y => masked_bdd_cut (n := n) h Kᶜ X Y
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have hrow : ∀ P (v : Site m → masked_Red t n),
      ∑ c ∈ Zo, masked_Mark s τ sz dz (masked_Ind X) Kᶜ P v c ≤ 2 * ((1 - ‖z‖) ^ 2)⁻¹ *
        masked_CutK s τ spec X (insert j (centresOf b q m Zo)) K P v := fun P v => by
    have h2 := masked_port_rows (hU Kᶜ P v).1 hz (hfb Kᶜ P v).1 (hUz Kᶜ P v).2 hjX (hno hcj)
      (hXd Zo hM.disj₂)
    refine le_trans ?_ h2
    unfold centresOf
    rw [Finset.sum_image fun _ _ _ _ h => masked_centre_injective h]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold masked_Mark
    split_ifs
    · exact le_rfl
    · exact masked_row_nonneg _ _ _
  have hrowi : ∀ P : Finset (Site m × Fin n), ∑ c ∈ Zo, ∫ v, masked_Mark s τ sz dz (masked_Ind X) Kᶜ
        P v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) ≤
      ∫ v, 2 * ((1 - ‖z‖) ^ 2)⁻¹ * masked_CutK s τ spec X (insert j (centresOf b q m Zo)) K P v
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := fun P => by
    have hmi : ∀ c ∈ Zo, Integrable (fun v => masked_Mark s τ sz dz (masked_Ind X) Kᶜ P v c)
        (Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n) := fun c _ => by
      refine masked_integrable (C := 1) (masked_meas_mark c) fun v => ?_
      obtain ⟨h1, h2⟩ := masked_mark_mem hcz (hind X) (dsp := dz) (R := Kᶜ) (P := P) v c
      rwa [abs_of_nonneg h1]
    have hi := (masked_bdd_int (A := A) (τ := τ) hχ hl (hbC (insert j (centresOf b q m Zo)))
      P).const_mul (2 * ((1 - ‖z‖) ^ 2)⁻¹)
    rw [← integral_finsetSum _ hmi]
    exact integral_mono (integrable_finsetSum _ hmi) hi fun v => hrow P v
  have hk : ∀ r ∈ Set.Icc 0 S, masked_Bern (Finset.univ : Finset (Site m × Fin n))
      (fun a => 1 - Real.exp (-(if a.1 ∈ Zo then T + r else T)))
      (fun P => ∑ c ∈ Zo, ∫ v, masked_Mark s τ sz dz (masked_Ind X) Kᶜ P v c
        ∂(Measure.pi fun _ : Site m => masked_RedLaw χ s A τ t ν n)) ≤
      2 * ((1 - ‖z‖) ^ 2)⁻¹ * e := fun r hr => by
    have hθ : ∀ c : Site m, 0 ≤ if c ∈ Zo then T + r else T := fun c => by
      split_ifs <;> linarith [hr.1]
    have h1 := mul_le_mul_of_nonneg_left (hout r hr)
      (by positivity : 0 ≤ 2 * ((1 - ‖z‖) ^ 2)⁻¹)
    rw [← masked_avg_mul, masked_avg_eq] at h1
    exact (masked_bern_mono (fun a : Site m × Fin n => masked_exp_mem (hθ a.1))
      fun P _ => hrowi P).trans h1
  have step4 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        dataEnergy (masked_Cst s τ sz dz (Kᶜ ∪ Zo) P v) (masked_Ind X)) ≤
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        dataEnergy (masked_Cst s τ sz dz Kᶜ P v) (masked_Ind X)) +
      S * (4 * Cm * (2 * ((1 - ‖z‖) ^ 2)⁻¹ * e)) + te := by
    have h1 := masked_pass_outer (dsp := dz) hcz (hind X) hw hw1
      (Finset.disjoint_union_left.1 hZK).2 hwo hS hT hk
    exact h1.trans (add_le_add_right (hte' Zo) _)
  have step5 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        dataEnergy (masked_Cst s τ sz dz Kᶜ P v) (masked_Ind X)) ≤
      4 * masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => w P v *
        masked_CutK s τ spec X (insert j (centresOf b q m (Zi ∪ Zo))) K P v) +
      6 * ((1 - ‖z‖) ^ 2)⁻¹ * e := by
    have h0 := hout 0 ⟨le_rfl, hS⟩
    have h0' : (fun c : Site m => if c ∈ Zo then T + 0 else T) = fun _ => T := by
      funext c; simp
    rw [h0'] at h0
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h0
      (by positivity : 0 ≤ 6 * ((1 - ‖z‖) ^ 2)⁻¹)) _)
    have hb1 := masked_bdd_mul (masked_bdd_const (m := m) (n := n) (t := t) (4 : ℝ))
      (masked_bdd_mul hbw (hbC (insert j (centresOf b q m (Zi ∪ Zo)))))
    have hb2 := masked_bdd_mul (masked_bdd_const (m := m) (n := n) (t := t)
      (6 * ((1 - ‖z‖) ^ 2)⁻¹)) (hbC (insert j (centresOf b q m Zo)))
    rw [← masked_avg_mul, ← masked_avg_mul, ← masked_avg_add hχ hl hb1 hb2]
    refine masked_avg_mono hχ hl (masked_bdd_mul hbw (hD _ _)) (masked_bdd_add hb1 hb2) hu0
      fun P => ?_
    filter_upwards [hae] with v hv
    have h1 := masked_port_start (hU Kᶜ P v).1 hz (hfb Kᶜ P v).1 (hUz Kᶜ P v).2 hjX (hno hcj)
      (hXd (Zi ∪ Zo) hKd) (hoff (Zi ∪ Zo) P v hv)
    have h2 : ∑ u ∈ X, ‖masked_Cst s τ spec 0 Kᶜ P v u j‖ ^ 2 ≤
        masked_CutK s τ spec X (insert j (centresOf b q m Zo)) K P v := by
      unfold masked_CutK
      rw [masked_sum_insert_cut _ _ _ (hno hcj)]
      exact le_add_of_nonneg_right (by positivity)
    have h3 : ∑ u ∈ X, ∑ y ∈ centresOf b q m (Zi ∪ Zo), ‖masked_Cst s τ spec 0 Kᶜ P v u y‖ ^ 2 ≤
        masked_CutK s τ spec X (insert j (centresOf b q m (Zi ∪ Zo))) K P v := by
      unfold masked_CutK
      rw [masked_sum_insert_cut _ _ _ (hno hcj)]
      exact le_add_of_nonneg_left (by positivity)
    have h4 := hw1 P v
    have h5 : 0 ≤ ∑ u ∈ X, ‖masked_Cst s τ spec 0 Kᶜ P v u j‖ ^ 2 := by positivity
    have h6 : 0 ≤ 6 * ((1 - ‖z‖) ^ 2)⁻¹ := by positivity
    have h7 := mul_le_mul_of_nonneg_left h1 h4.1
    have h8 := mul_le_mul_of_nonneg_left h3 h4.1
    have h9 := mul_le_mul_of_nonneg_left h2 h6
    have h10 := mul_le_mul_of_nonneg_right h4.2 (mul_nonneg h6 h5)
    nlinarith
  -- the values at the probe
  have hread : ∀ P (v : Site m → masked_Red t n),
      dataEnergy (masked_Cst s τ sz dz Kᶜ P v) (masked_Ind {j}) =
        2 * transFun z (masked_Read s τ spec j K P v) := fun P v => (hfb Kᶜ P v).2
  simp only [hread, one_mul] at step2
  have h6 := mul_le_mul_of_nonneg_left (step4.trans (add_le_add_left (add_le_add_left step5 _) _))
    hG0.le
  unfold masked_StepErr
  nlinarith

end Step

/-! ### Two samples -/

section Splice

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {spec : Site (b * m * q) → ℝ} {Cm ξ ε θ δ : ℝ}

private theorem masked_meas_splice (i : Site (b * m * q)) (r : ℝ) :
    Measurable fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      splice i r p.1 p.2 := by
  refine Measurable.of_eval fun c => ?_
  unfold splice
  by_cases h : unitDist i (centreSite b q m c) < r
  · simp only [ite_eq_left h]
    exact (measurable_pi_apply c).comp measurable_fst
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply c).comp measurable_snd

/-- The exchange of the inner contacts of two independent samples preserves their law. -/
private theorem masked_splice_swap (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (i : Site (b * m * q)) (r : ℝ) :
    MeasurePreserving (fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      (splice i r p.2 p.1, splice i r p.1 p.2))
      ((fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n))
      ((fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n)) := by
  classical
  have := masked_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by unfold fullTile; infer_instance
  have h1 := measurePreserving_arrowProdEquivProdArrow _ _ (Site m)
    (fun _ => fullTile χ s A τ t ν n) (fun _ => fullTile χ s A τ t ν n)
  have h2 := measurePreserving_pi
    (fun _ : Site m => (fullTile χ s A τ t ν n).prod (fullTile χ s A τ t ν n))
    (fun _ => (fullTile χ s A τ t ν n).prod (fullTile χ s A τ t ν n))
    (f := fun c => if unitDist i (centreSite b q m c) < r then Prod.swap else id) fun c => by
      split_ifs
      · exact Measure.measurePreserving_swap
      · exact MeasurePreserving.id _
  have h3 := (h1.comp h2).comp h1.symm
  unfold fullLaw
  convert h3 using 1
  funext p
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · by_cases h : unitDist i (centreSite b q m c) < r
    · simp [splice, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    · simp [splice, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  · by_cases h : unitDist i (centreSite b q m c) < r
    · simp [splice, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    · simp [splice, h, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

private theorem masked_meas_state (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (K : Finset (Site m)) (θ : Site m → ℝ) (x y : Site (b * m * q)) :
    Measurable fun ω : Site m → FullSample t n => maskState s τ t spec K θ ω x y := by
  have h1 := masked_meas_full (m := m) (n := n) hχ hl (F := fun P v =>
    (masked_Cst s τ spec 0 Kᶜ P v x y).re) (fun P => Complex.measurable_re.comp
      (masked_meas_cst spec 0 Kᶜ P x y)) θ
  have h2 := masked_meas_full (m := m) (n := n) hχ hl (F := fun P v =>
    (masked_Cst s τ spec 0 Kᶜ P v x y).im) (fun P => Complex.measurable_im.comp
      (masked_meas_cst spec 0 Kᶜ P x y)) θ
  have h3 := (Complex.measurable_ofReal.comp h1).add
    ((Complex.measurable_ofReal.comp h2).mul_const Complex.I)
  convert h3 using 1
  funext ω
  rw [masked_state_eq]
  exact (Complex.re_add_im _).symm

/-- The closed pieces and the tiles of a spliced sample. -/
private theorem masked_splice_parts (i : Site (b * m * q)) (r : ℝ) (T : ℝ)
    (ω ω' : Site m → FullSample t n) :
    (∀ a, a ∈ masked_Set (fun _ => T) (masked_Clk (splice i r ω ω')) ↔
      if unitDist i (centreSite b q m a.1) < r then a ∈ masked_Set (fun _ => T) (masked_Clk ω)
        else a ∈ masked_Set (fun _ => T) (masked_Clk ω')) ∧
    ∀ c, masked_Part (splice i r ω ω') c =
      if unitDist i (centreSite b q m c) < r then masked_Part ω c else masked_Part ω' c := by
  constructor
  · intro a
    unfold masked_Set masked_Clk splice
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> rfl
  · intro c
    unfold masked_Part splice
    split_ifs <;> rfl

open Classical in
/-- The closed pieces of a spliced sample. -/
def masked_SpP (b q m : ℕ) [NeZero m] (i : Site (b * m * q)) (r : ℝ)
    (P P' : Finset (Site m × Fin n)) : Finset (Site m × Fin n) :=
  Finset.univ.filter fun a => if unitDist i (centreSite b q m a.1) < r then a ∈ P else a ∈ P'

open Classical in
/-- The tiles of a spliced sample. -/
def masked_SpV {t : Tile b q} (i : Site (b * m * q)) (r : ℝ) (v v' : Site m → masked_Red t n) :
    Site m → masked_Red t n := fun c => if unitDist i (centreSite b q m c) < r then v c else v' c

private theorem masked_splice_eq (i : Site (b * m * q)) (r : ℝ) (T : ℝ)
    (ω ω' : Site m → FullSample t n) :
    masked_Set (fun _ => T) (masked_Clk (splice i r ω ω')) = masked_SpP b q m i r
      (masked_Set (fun _ => T) (masked_Clk ω)) (masked_Set (fun _ => T) (masked_Clk ω')) ∧
    masked_Part (splice i r ω ω') = masked_SpV i r (masked_Part ω) (masked_Part ω') := by
  obtain ⟨h1, h2⟩ := masked_splice_parts i r T ω ω'
  refine ⟨Finset.ext fun a => ?_, funext fun c => ?_⟩
  · rw [h1]
    unfold masked_SpP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [h2]; rfl

end Splice

/-! ### One mask for the full samples -/

section StepMean

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ ε θ δ : ℝ}

open Classical in
/-- The weight that selects the samples whose reflection at the probe, with the inner contacts from
a second sample, transmits more than `ϑ/2` under the feedback `z` (§59.1). -/
def masked_Sel (s : TileScale) (τ : ℝ) {t : Tile b q} (spec : Site (b * m * q) → ℝ)
    (i j : Site (b * m * q)) (r : ℝ) (K : Finset (Site m)) (z : ℂ) (ϑ : ℝ)
    (P' : Finset (Site m × Fin n)) (v' : Site m → masked_Red t n) (P : Finset (Site m × Fin n))
    (v : Site m → masked_Red t n) : ℝ :=
  if ϑ / 2 < transFun z (masked_Read s τ spec j K (masked_SpP b q m i r P' P) (masked_SpV i r v' v))
    then 1 else 0

variable {spec : Site (b * m * q) → ℝ} {i j : Site (b * m * q)} {r : ℝ} {K : Finset (Site m)}

private theorem masked_meas_read (P : Finset (Site m × Fin n)) :
    Measurable fun v : Site m → masked_Red t n => masked_Read s τ spec j K P v :=
  masked_meas_cst spec 0 Kᶜ P j j

private theorem masked_meas_spV (v' : Site m → masked_Red t n) :
    Measurable fun v : Site m → masked_Red t n => masked_SpV i r v' v := by
  refine Measurable.of_eval fun c => ?_
  unfold masked_SpV
  by_cases h : unitDist i (centreSite b q m c) < r
  · simp only [ite_eq_left h]; exact measurable_const
  · simp only [ite_eq_right h]; exact measurable_pi_apply c

private theorem masked_sel_facts (z : ℂ) (ϑ : ℝ) (P' : Finset (Site m × Fin n))
    (v' : Site m → masked_Red t n) :
    (∀ P, Measurable (masked_Sel s τ spec i j r K z ϑ P' v' P)) ∧
      ∀ P v, 0 ≤ masked_Sel s τ spec i j r K z ϑ P' v' P v ∧
        masked_Sel s τ spec i j r K z ϑ P' v' P v ≤ 1 := by
  refine ⟨fun P => ?_, fun P v => by unfold masked_Sel; split_ifs <;> simp⟩
  unfold masked_Sel
  refine Measurable.ite (measurableSet_lt measurable_const ?_) measurable_const measurable_const
  exact (masked_meas_trans z).comp ((masked_meas_read _).comp (masked_meas_spV v'))

/-- The selection does not see the open pieces of the outer contacts. -/
private theorem masked_sel_outer (z : ℂ) (ϑ : ℝ) (P' : Finset (Site m × Fin n))
    (v' : Site m → masked_Red t n) (P : Finset (Site m × Fin n)) {c : Site m} (hc : c ∈ K)
    (hr : ¬ unitDist i (centreSite b q m c) < r) (κ : Option (Fin n))
    (hκ : ∀ k, κ = some k → (c, k) ∉ P) (v : Site m → masked_Red t n) (y : ℝ) :
    masked_Sel s τ spec i j r K z ϑ P' v' P (masked_Put v c κ y) =
      masked_Sel s τ spec i j r K z ϑ P' v' P v := by
  have h1 : masked_SpV i r v' (masked_Put v c κ y) = masked_Put (masked_SpV i r v' v) c κ y := by
    funext c'
    by_cases hc' : c' = c
    · subst hc'
      unfold masked_Put masked_SpV
      simp only [Function.update_self, ite_eq_right hr]
    · rw [masked_put_of_ne _ _ _ hc']
      unfold masked_SpV
      rw [masked_put_of_ne _ _ _ hc']
  unfold masked_Sel masked_Read
  rw [h1, masked_cst_put spec 0 _ (fun h => Finset.mem_compl.1 h hc) fun k hk => by
    unfold masked_SpP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_right hr]
    exact hκ k hk]

/-- The selection does not depend on the inner contacts. -/
private theorem masked_sel_inner (z : ℂ) (ϑ : ℝ) (P' : Finset (Site m × Fin n))
    (v' : Site m → masked_Red t n) (P : Finset (Site m × Fin n)) {c : Site m}
    (hr : unitDist i (centreSite b q m c) < r) (v : Site m → masked_Red t n) (x : masked_Red t n) :
    masked_Sel s τ spec i j r K z ϑ P' v' P (Function.update v c x) =
      masked_Sel s τ spec i j r K z ϑ P' v' P v := by
  have h1 : masked_SpV i r v' (Function.update v c x) = masked_SpV i r v' v := by
    funext c'
    unfold masked_SpV
    by_cases hc' : c' = c
    · subst hc'; rw [ite_eq_left hr, ite_eq_left hr]
    · rw [Function.update_of_ne hc']
  unfold masked_Sel
  rw [h1]

/-- The reflection at the probe `j` of the state in which the contacts `K` are kept at `T`. -/
def masked_Probe (s : TileScale) (τ : ℝ) (t : Tile b q) (spec : Site (b * m * q) → ℝ)
    (j : Site (b * m * q)) (K : Finset (Site m)) (T : ℝ) (ω : Site m → FullSample t n) : ℂ :=
  maskState s τ t spec K (fun _ => T) ω j j

private theorem masked_probe_eq (T : ℝ) (ω : Site m → FullSample t n) :
    masked_Probe s τ t spec j K T ω =
      masked_Read s τ spec j K (masked_Set (fun _ => T) (masked_Clk ω)) (masked_Part ω) := by
  unfold masked_Probe masked_Read; rw [masked_state_eq]; rfl

private theorem masked_avg_full (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    {F : Finset (Site m × Fin n) → (Site m → masked_Red t n) → ℝ} (hF : masked_Bdd F)
    {θ : Site m → ℝ} (hθ : ∀ c, 0 ≤ θ c) :
    masked_Avg χ s A τ t ν θ F =
      ∫ ω, F (masked_Set θ (masked_Clk ω)) (masked_Part ω) ∂fullLaw χ s A τ t ν m n := by
  obtain ⟨h1, C, hC⟩ := hF
  exact (masked_full_integral hχ hl h1 hC hθ).symm

/-- One mask for a fixed second sample, in terms of the full samples. -/
private theorem masked_step_full {γ : ℝ} (hγ : 0 < γ)
    (h : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {Q Zi Zo : Finset (Site m)} (hM : masked_Mask b q m s.rc Q Zi Zo i j)
    (hZi : ∀ c ∈ Zi, unitDist i (centreSite b q m c) < r)
    (hZo : ∀ c ∈ Zo, ¬ unitDist i (centreSite b q m c) < r)
    {z : ℂ} (hz : ‖z‖ < 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {S T e er te : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (her : masked_Err (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) δ ≤ er)
    (hte : masked_Term s A τ (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) S ≤ te)
    (hout : ∀ u ∈ Set.Icc 0 S, ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ (Zi ∪ Zo))
        (fun c => if c ∈ Zo then T + u else T) ω) (insert i (centresOf b q m Q))
        (insert j (centresOf b q m Zo)) ∂fullLaw χ s A τ t ν m n ≤ e)
    (ω' : Site m → FullSample t n) :
    let h1 := fun ω => transFun z (masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω)
    let D := fun ω => ‖masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω -
      masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T (splice i r ω' ω)‖
    let U := fun ω => cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ (Zi ∪ Zo)) (fun _ => T) ω)
      (insert i (centresOf b q m Q)) (insert j (centresOf b q m (Zi ∪ Zo)))
    ∫ ω, 2 * transFun z (masked_Probe s τ t (probeStr γ {i, j}) j Q T ω)
        ∂fullLaw χ s A τ t ν m n ≤
      ∫ ω, (if h1 ω ≤ ϑ then 2 * h1 ω else 0) ∂fullLaw χ s A τ t ν m n +
      32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ * ∫ ω, D ω ∂fullLaw χ s A τ t ν m n +
      4 * ε * S * Real.exp (4 * ε * S) * ∫ ω, 2 * h1 ω ∂fullLaw χ s A τ t ν m n +
      4 * Real.exp (4 * ε * S) * ∫ ω, (if ϑ / 2 < h1 (splice i r ω' ω) then 1 else 0) * U ω
        ∂fullLaw χ s A τ t ν m n +
      masked_StepErr (Real.exp (4 * ε * S)) S Cm ε ((1 - ‖z‖) ^ 2)⁻¹ e er te := by
  intro h1 D U
  have hχ := h.cut
  have hl := h.prob
  set spec := probeStr γ {i, j} with hsp
  set K := Q ∪ (Zi ∪ Zo) with hK
  set P' := masked_Set (fun _ => T) (masked_Clk ω') with hP'
  set v' := masked_Part ω' with hv'
  obtain ⟨hw, hw1⟩ := masked_sel_facts (s := s) (τ := τ) (spec := spec) (i := i) (j := j) (r := r)
    (K := K) z ϑ P' v'
  have hfull := masked_full_prob (m := m) (n := n) (A := A) (τ := τ) hχ hl
  have hbt : ∀ K' : Finset (Site m), masked_Bdd fun P (v : Site m → masked_Red t n) =>
      transFun z (masked_Read s τ spec j K' P v) := fun K' => masked_bdd_trans (n := n) h K'ᶜ j hz
  have hbC : ∀ X Y (K' : Finset (Site m)), masked_Bdd fun P (v : Site m → masked_Red t n) =>
      masked_CutK s τ spec X Y K' P v := fun X Y K' => masked_bdd_cut (n := n) h K'ᶜ X Y
  have hstep := masked_step_fixed hγ h ht hp' hinc hξ hε hδ hM hz hw hw1
    (fun P₀ c hc κ hκ v y => masked_sel_outer z ϑ P' v' P₀
      (Finset.mem_union_right _ (Finset.mem_union_right _ hc)) (hZo c hc) κ hκ v y)
    (fun P₀ c hc v x => masked_sel_inner z ϑ P' v' P₀ (hZi c hc) v x) hS hT her hte
    (e := e) fun u hu => by
      have hθ : ∀ c : Site m, 0 ≤ if c ∈ Zo then T + u else T := fun c => by
        split_ifs <;> linarith [hu.1]
      have h2 := hout u hu
      simp only [masked_state_eq] at h2
      rw [masked_avg_full hχ hl (hbC _ _ K) hθ]
      exact h2
  have hc2 := masked_bdd_const (m := m) (n := n) (t := t) (2 : ℝ)
  have hbw : masked_Bdd (masked_Sel s τ spec i j r K z ϑ P' v') :=
    ⟨hw, 1, fun P v => by rw [abs_of_nonneg (hw1 P v).1]; exact (hw1 P v).2⟩
  have hbw' : masked_Bdd fun P v => 1 - masked_Sel s τ spec i j r K z ϑ P' v' P v :=
    ⟨fun P => measurable_const.sub (hw P), 1, fun P v => by
      rw [abs_of_nonneg (by linarith [hw1 P v])]; linarith [hw1 P v]⟩
  have hT0 : ∀ c : Site m, 0 ≤ (fun _ : Site m => T) c := fun _ => hT
  have e1 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
      2 * transFun z (masked_Read s τ spec j Q P v)) =
      ∫ ω, 2 * transFun z (masked_Probe s τ t spec j Q T ω) ∂fullLaw χ s A τ t ν m n := by
    rw [masked_avg_full hχ hl (masked_bdd_mul hc2 (hbt Q)) hT0]
    simp only [masked_probe_eq]
  have e2 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
      2 * transFun z (masked_Read s τ spec j K P v)) = ∫ ω, 2 * h1 ω ∂fullLaw χ s A τ t ν m n := by
    rw [masked_avg_full hχ hl (masked_bdd_mul hc2 (hbt K)) hT0]
    simp only [h1, masked_probe_eq] <;> rfl
  have hsel : ∀ ω, masked_Sel s τ spec i j r K z ϑ P' v' (masked_Set (fun _ => T) (masked_Clk ω))
      (masked_Part ω) = if ϑ / 2 < h1 (splice i r ω' ω) then 1 else 0 := fun ω => by
    obtain ⟨h2, h3⟩ := masked_splice_eq i r T ω' ω
    have h4 : h1 (splice i r ω' ω) = transFun z (masked_Read s τ spec j K
        (masked_SpP b q m i r P' (masked_Set (fun _ => T) (masked_Clk ω)))
          (masked_SpV i r v' (masked_Part ω))) := by
      change transFun z (masked_Probe s τ t spec j K T (splice i r ω' ω)) = _
      rw [masked_probe_eq, h2, h3]
    unfold masked_Sel
    simp only [h4]
  have e3 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
      (1 - masked_Sel s τ spec i j r K z ϑ P' v' P v) *
        (2 * transFun z (masked_Read s τ spec j K P v))) =
      ∫ ω, (1 - if ϑ / 2 < h1 (splice i r ω' ω) then 1 else 0) * (2 * h1 ω)
        ∂fullLaw χ s A τ t ν m n := by
    rw [masked_avg_full hχ hl (masked_bdd_mul hbw' (masked_bdd_mul hc2 (hbt K))) hT0]
    simp only [hsel]
    simp only [h1, masked_probe_eq] <;> rfl
  have e4 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
      masked_Sel s τ spec i j r K z ϑ P' v' P v * masked_CutK s τ spec
        (insert i (centresOf b q m Q)) (insert j (centresOf b q m (Zi ∪ Zo))) K P v) =
      ∫ ω, (if ϑ / 2 < h1 (splice i r ω' ω) then 1 else 0) * U ω ∂fullLaw χ s A τ t ν m n := by
    rw [masked_avg_full hχ hl (masked_bdd_mul hbw (hbC _ _ K)) hT0]
    simp only [hsel]
    simp only [U, masked_state_eq]
    rfl
  rw [e1, e2, e3, e4] at hstep
  -- the pointwise bound off the selection
  have hun : ∀ ω : Site m → FullSample t n, ‖masked_Probe s τ t spec j K T ω‖ ≤ 1 := fun ω => by
    rw [masked_probe_eq]
    exact masked_entry_le (masked_ctx_unitary h (dsp := 0) _ _ _).1 j j
  have hmp : Measurable fun ω : Site m → FullSample t n => masked_Probe s τ t spec j K T ω :=
    masked_meas_state hχ hl K _ j j
  have hms : Measurable fun ω : Site m → FullSample t n => splice i r ω' ω := by
    have h0 := (masked_meas_splice (t := t) (n := n) i r).comp (measurable_prodMk_left (x := ω'))
    exact h0
  have hmh : Measurable h1 := (masked_meas_trans z).comp hmp
  have hmhs : Measurable fun ω => h1 (splice i r ω' ω) := hmh.comp hms
  have hh1 : ∀ ω, 0 ≤ h1 ω ∧ h1 ω ≤ 1 := fun ω => transFun_mem_Icc hz (hun ω)
  have hmD : Measurable D := (hmp.sub (hmp.comp hms)).norm
  have hD2 : ∀ ω, |D ω| ≤ 2 := fun ω => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hun ω, hun (splice i r ω' ω)])
  have hi1 : Integrable (fun ω => (1 - if ϑ / 2 < h1 (splice i r ω' ω) then 1 else 0) * (2 * h1 ω))
      (fullLaw χ s A τ t ν m n) := by
    refine masked_integrable (C := 2) ((measurable_const.sub (Measurable.ite
      (measurableSet_lt measurable_const hmhs) measurable_const measurable_const)).mul
        (hmh.const_mul 2)) fun ω => ?_
    have := hh1 ω
    split_ifs
    · simp
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hi2 : Integrable (fun ω => if h1 ω ≤ ϑ then 2 * h1 ω else 0) (fullLaw χ s A τ t ν m n) := by
    refine masked_integrable (C := 2) (Measurable.ite (measurableSet_le hmh measurable_const)
      (hmh.const_mul 2) measurable_const) fun ω => ?_
    have := hh1 ω
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · simp
  have hi3 : Integrable D (fullLaw χ s A τ t ν m n) := masked_integrable hmD hD2
  have hy0 : 0 ≤ ((1 - ‖z‖) ^ 2)⁻¹ := by positivity
  have h5 : ∫ ω, (1 - if ϑ / 2 < h1 (splice i r ω' ω) then 1 else 0) * (2 * h1 ω)
      ∂fullLaw χ s A τ t ν m n ≤
      ∫ ω, (if h1 ω ≤ ϑ then 2 * h1 ω else 0) ∂fullLaw χ s A τ t ν m n +
        32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ * ∫ ω, D ω ∂fullLaw χ s A τ t ν m n := by
    rw [← integral_const_mul, ← integral_add hi2 (hi3.const_mul _)]
    refine integral_mono hi1 (hi2.add (hi3.const_mul _)) fun ω => ?_
    have h6 := hh1 ω
    have h7 : 0 ≤ D ω := norm_nonneg _
    have h8 : 0 ≤ 32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ * D ω := by positivity
    simp only
    by_cases h9 : ϑ / 2 < h1 (splice i r ω' ω)
    · rw [ite_eq_left h9]
      split_ifs <;> linarith
    · rw [ite_eq_right h9]
      by_cases h10 : h1 ω ≤ ϑ
      · rw [ite_eq_left h10]; linarith
      · rw [ite_eq_right h10]
        have h11 := transFun_lipschitz hz (hun ω) (hun (splice i r ω' ω))
        have h12 : ϑ / 2 ≤ 8 * ((1 - ‖z‖) ^ 2)⁻¹ * D ω := by
          refine le_trans ?_ ((le_abs_self _).trans h11)
          change ϑ / 2 ≤ h1 ω - h1 (splice i r ω' ω)
          push Not at h9 h10
          linarith
        have h13 : 2 ≤ 32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ * D ω := by
          rw [show 32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ * D ω =
            4 * (8 * ((1 - ‖z‖) ^ 2)⁻¹ * D ω) / ϑ by ring, le_div_iff₀ hϑ]
          linarith
        linarith
  linarith

end StepMean

/-! ### One mask in mean -/

/-- The mean of an affine bound. -/
private theorem masked_mean_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {F F' : Ω → ℝ} (hF : Integrable F μ) (hF' : Integrable F' μ) {a B c c' : ℝ}
    (h : ∀ x, a ≤ B + c * F x + c' * F' x) : a ≤ B + c * ∫ x, F x ∂μ + c' * ∫ x, F' x ∂μ := by
  have h1 : Integrable (fun x => B + c * F x) μ := (integrable_const _).add (hF.const_mul c)
  have h2 := integral_mono (integrable_const a) (h1.add (hF'.const_mul c')) h
  have h3 : ∫ x, (B + c * F x + c' * F' x) ∂μ = B + c * ∫ x, F x ∂μ + c' * ∫ x, F' x ∂μ := by
    rw [integral_add h1 (hF'.const_mul c'), integral_add (integrable_const _) (hF.const_mul c),
      integral_const_mul, integral_const_mul]
    simp
  have h4 : ∫ _, a ∂μ = a := by simp
  rw [← h4]
  exact h2.trans h3.le

section StepMean

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ ε θ δ : ℝ}
  {i j : Site (b * m * q)} {r : ℝ}

/-- One mask under the feedback `z`, averaged over the two samples (§59.1). -/
private theorem masked_step_z {γ : ℝ} (hγ : 0 < γ)
    (h : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {Q Zi Zo : Finset (Site m)} (hM : masked_Mask b q m s.rc Q Zi Zo i j)
    (hZi : ∀ c ∈ Zi, unitDist i (centreSite b q m c) < r)
    (hZo : ∀ c ∈ Zo, ¬ unitDist i (centreSite b q m c) < r)
    {z : ℂ} (hz : ‖z‖ < 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {S T e er te e₂ c₀ : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (her : masked_Err (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) δ ≤ er)
    (hte : masked_Term s A τ (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) S ≤ te)
    (hout : ∀ u ∈ Set.Icc 0 S, ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ (Zi ∪ Zo))
        (fun c => if c ∈ Zo then T + u else T) ω) (insert i (centresOf b q m Q))
        (insert j (centresOf b q m Zo)) ∂fullLaw χ s A τ t ν m n ≤ e)
    {h1 : (Site m → FullSample t n) → ℝ} (hh : h1 = fun ω =>
      transFun z (masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω))
    {U : (Site m → FullSample t n) → ℝ} (hU : U = fun ω =>
      cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ (Zi ∪ Zo)) (fun _ => T) ω)
        (insert i (centresOf b q m Q)) (insert j (centresOf b q m (Zi ∪ Zo))))
    (hc₀ : ∫ ω, U ω ∂fullLaw χ s A τ t ν m n ≤ c₀)
    (hcop : ∫ p, ‖masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T p.1 -
        masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T (splice i r p.2 p.1)‖
          ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) +
      ∫ p, max (U p.1 - U (splice i r p.1 p.2)) 0
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) ≤ e₂) :
    ∫ ω, 2 * transFun z (masked_Probe s τ t (probeStr γ {i, j}) j Q T ω)
        ∂fullLaw χ s A τ t ν m n ≤
      ∫ ω, (if h1 ω ≤ ϑ then 2 * h1 ω else 0) ∂fullLaw χ s A τ t ν m n +
      (4 * ε * S * Real.exp (4 * ε * S) + 4 * Real.exp (4 * ε * S) * c₀ / ϑ) *
        ∫ ω, 2 * h1 ω ∂fullLaw χ s A τ t ν m n +
      ((32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ + 4 * Real.exp (4 * ε * S)) * e₂ +
        masked_StepErr (Real.exp (4 * ε * S)) S Cm ε ((1 - ‖z‖) ^ 2)⁻¹ e er te) := by
  have hχ := h.cut
  have hl := h.prob
  have hfull := masked_full_prob (m := m) (n := n) (A := A) (τ := τ) hχ hl
  set Pr := fullLaw χ s A τ t ν m n with hPr
  set G := Real.exp (4 * ε * S) with hG
  have hG0 : 0 < G := Real.exp_pos _
  set K := Q ∪ (Zi ∪ Zo) with hK
  set rd := fun ω : Site m → FullSample t n => masked_Probe s τ t (probeStr γ {i, j}) j K T ω with
      hrd
  have hun : ∀ ω, ‖rd ω‖ ≤ 1 := fun ω => by
    simp only [hrd, masked_probe_eq]
    exact masked_entry_le (masked_ctx_unitary h (dsp := 0) _ _ _).1 j j
  have hmr : Measurable rd := masked_meas_state hχ hl K _ j j
  have hh1 : ∀ ω, 0 ≤ h1 ω ∧ h1 ω ≤ 1 := fun ω => by rw [hh]; exact transFun_mem_Icc hz (hun ω)
  have hmh : Measurable h1 := by rw [hh]; exact (masked_meas_trans z).comp hmr
  have hmU : Measurable U := by
    rw [hU]; unfold cutSq
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
      (masked_meas_state hχ hl K _ x y).norm.pow_const 2
  obtain ⟨CU, hCU⟩ : ∃ C, ∀ ω, 0 ≤ U ω ∧ U ω ≤ C := by
    refine ⟨(insert i (centresOf b q m Q)).card, fun ω => ?_⟩
    rw [hU]
    simp only [masked_state_eq]
    exact masked_cut_mem (masked_ctx_unitary h (dsp := 0) _ _ _).1 _ _
  have hms : Measurable fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      splice i r p.1 p.2 := masked_meas_splice i r
  have hms' : Measurable fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      splice i r p.2 p.1 := hms.comp measurable_swap
  set g := fun ω => if ϑ / 2 < h1 ω then (1 : ℝ) else 0 with hg
  have hmg : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const hmh) measurable_const measurable_const
  have hg1 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := fun ω => by simp only [hg]; split_ifs <;> simp
  -- the inequality for every second sample
  have hstep := fun ω' => masked_step_full (r := r) hγ h ht hp' hinc hξ hε hδ hM hZi hZo hz hϑ hS hT
    her hte hout ω'
  set D := fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
    ‖rd p.1 - rd (splice i r p.2 p.1)‖ with hD
  set W := fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
    g (splice i r p.2 p.1) * U p.1 with hW
  have hDm : Measurable D := ((hmr.comp measurable_fst).sub (hmr.comp hms')).norm
  have hWm : Measurable W := (hmg.comp hms').mul (hmU.comp measurable_fst)
  have hiD : Integrable D (Pr.prod Pr) := masked_integrable (C := 2) hDm fun p => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hun p.1, hun (splice i r p.2 p.1)])
  have hiW : Integrable W (Pr.prod Pr) := masked_integrable (C := CU) hWm fun p => by
    simp only [hW]
    rw [abs_of_nonneg (mul_nonneg (hg1 _).1 (hCU _).1)]
    nlinarith [hg1 (splice i r p.2 p.1), hCU p.1]
  have hpt : ∀ ω', ∫ ω, 2 * transFun z (masked_Probe s τ t (probeStr γ {i, j}) j Q T ω) ∂Pr ≤
      (∫ ω, (if h1 ω ≤ ϑ then 2 * h1 ω else 0) ∂Pr + 4 * ε * S * G * ∫ ω, 2 * h1 ω ∂Pr +
        masked_StepErr G S Cm ε ((1 - ‖z‖) ^ 2)⁻¹ e er te) +
      32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ * ∫ ω, D (ω, ω') ∂Pr + 4 * G * ∫ ω, W (ω, ω') ∂Pr := fun ω' => by
    have h2 := hstep ω'
    simp only [hD, hW, hg, hrd, hh, hU]
    simp only at h2
    linarith
  have hiD' := hiD.integral_prod_right
  have hiW' := hiW.integral_prod_right
  have havg := masked_mean_affine hiD' hiW' hpt
  rw [← integral_prod_symm D hiD, ← integral_prod_symm W hiW] at havg
  -- the selection and the cut
  have hiV : Integrable (fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      g (splice i r p.2 p.1) * U (splice i r p.1 p.2)) (Pr.prod Pr) := by
    refine masked_integrable (C := CU) ((hmg.comp hms').mul (hmU.comp hms)) fun p => ?_
    rw [abs_of_nonneg (mul_nonneg (hg1 _).1 (hCU _).1)]
    nlinarith [hg1 (splice i r p.2 p.1), hCU (splice i r p.1 p.2)]
  have hiM : Integrable (fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      max (U p.1 - U (splice i r p.1 p.2)) 0) (Pr.prod Pr) := by
    refine masked_integrable (C := CU) (((hmU.comp measurable_fst).sub (hmU.comp hms)).max
      measurable_const) fun p => ?_
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hCU p.1, hCU (splice i r p.1 p.2)]) ((hCU p.1).1.trans (hCU p.1).2)
  have h3 : ∫ p, W p ∂Pr.prod Pr ≤ (∫ ω, g ω ∂Pr) * ∫ ω, U ω ∂Pr +
      ∫ p, max (U p.1 - U (splice i r p.1 p.2)) 0 ∂Pr.prod Pr := by
    have h4 : (∫ ω, g ω ∂Pr) * ∫ ω, U ω ∂Pr =
        ∫ p, g (splice i r p.2 p.1) * U (splice i r p.1 p.2) ∂Pr.prod Pr := by
      have hmp := masked_splice_swap (m := m) (n := n) (A := A) (τ := τ) hχ hl i r
      have hgU : Measurable fun p : (Site m → FullSample t n) × (Site m → FullSample t n) =>
        g p.1 * U p.2 := (hmg.comp measurable_fst).mul (hmU.comp measurable_snd)
      have h5 := integral_map (μ := Pr.prod Pr) (f := fun p : (Site m → FullSample t n) ×
        (Site m → FullSample t n) => g p.1 * U p.2) hmp.measurable.aemeasurable
          hgU.aestronglyMeasurable
      rw [hmp.map_eq] at h5
      exact (integral_prod_mul g U).symm.trans h5
    rw [h4, ← integral_add hiV hiM]
    refine integral_mono hiW (hiV.add hiM) fun p => ?_
    have h5 := hg1 (splice i r p.2 p.1)
    have h6 := le_max_left (U p.1 - U (splice i r p.1 p.2)) 0
    have h7 := le_max_right (U p.1 - U (splice i r p.1 p.2)) 0
    simp only [hW, Pi.add_apply]
    nlinarith
  have hi1 : Integrable h1 Pr := masked_integrable (C := 1) hmh fun ω => by
    rw [abs_of_nonneg (hh1 ω).1]; exact (hh1 ω).2
  have h8 : ∫ ω, g ω ∂Pr ≤ 1 / ϑ * ∫ ω, 2 * h1 ω ∂Pr := by
    rw [← integral_const_mul]
    refine integral_mono (masked_integrable (C := 1) hmg fun ω => by
      rw [abs_of_nonneg (hg1 ω).1]; exact (hg1 ω).2) ((hi1.const_mul 2).const_mul _) fun ω => ?_
    have h9 := hh1 ω
    simp only [hg]
    split_ifs with h10
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ hϑ]; linarith
    · have := h9.1; positivity
  have hh0 : 0 ≤ ∫ ω, 2 * h1 ω ∂Pr := integral_nonneg fun ω => by
    have := (hh1 ω).1; positivity
  have hU0 : 0 ≤ ∫ ω, U ω ∂Pr := integral_nonneg fun ω => (hCU ω).1
  have h10 : (∫ ω, g ω ∂Pr) * ∫ ω, U ω ∂Pr ≤ c₀ / ϑ * ∫ ω, 2 * h1 ω ∂Pr := by
    calc _ ≤ (1 / ϑ * ∫ ω, 2 * h1 ω ∂Pr) * c₀ :=
          mul_le_mul h8 hc₀ hU0 (by positivity)
      _ = _ := by ring
  have hD0 : 0 ≤ ∫ p, D p ∂Pr.prod Pr := integral_nonneg fun p => norm_nonneg _
  have hM0 : 0 ≤ ∫ p, max (U p.1 - U (splice i r p.1 p.2)) 0 ∂Pr.prod Pr :=
    integral_nonneg fun p => le_max_right _ _
  have hy0 : 0 ≤ 32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ := by positivity
  have h11 := mul_le_mul_of_nonneg_left (show ∫ p, D p ∂Pr.prod Pr ≤ e₂ by linarith) hy0
  have h12 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h10
    (show ∫ p, max (U p.1 - U (splice i r p.1 p.2)) 0 ∂Pr.prod Pr ≤ e₂ by linarith)))
    (by positivity : 0 ≤ 4 * G)
  have h13 : 4 * G * (c₀ / ϑ * ∫ ω, 2 * h1 ω ∂Pr + e₂) =
    4 * G * c₀ / ϑ * ∫ ω, 2 * h1 ω ∂Pr + 4 * G * e₂ := by ring
  rw [h13] at h12
  linarith

end StepMean

/-! ### Distances of the centres of the tiles -/

section Torus

/-- The two libraries use the same distance. -/
private theorem masked_dist_eq {N : ℕ} (x y : Site N) :
    torusDist x y = Anderson2D.torusDist x y := rfl

private theorem masked_cyclic_tri {N : ℕ} [NeZero N] (a b c : ZMod N) :
    Anderson2D.cyclicDist a c ≤ Anderson2D.cyclicDist a b + Anderson2D.cyclicDist b c := by
  have h1 : ∀ a b : ZMod N, Anderson2D.cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [Anderson2D.cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  rw [h1, h1, h1]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

private theorem masked_torus_tri {N : ℕ} [NeZero N] (x y z : Site N) :
    Anderson2D.torusDist x z ≤ Anderson2D.torusDist x y + Anderson2D.torusDist y z := by
  unfold Anderson2D.torusDist
  have h1 := masked_cyclic_tri x.1 y.1 z.1
  have h2 := masked_cyclic_tri x.2 y.2 z.2
  omega

private theorem masked_torus_comm {N : ℕ} (x y : Site N) :
    Anderson2D.torusDist x y = Anderson2D.torusDist y x := by
  unfold Anderson2D.torusDist Anderson2D.cyclicDist
  rw [min_comm, min_comm (x.2 - y.2).val]

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The number of the tiles in one direction with centre within a given distance. -/
private theorem masked_count_coord (u : ZMod (b * m * q)) (e : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((Finset.univ.filter fun a : ZMod m => (Anderson2D.cyclicDist u
      ((a.val * (b * q) + e : ℕ) : ZMod (b * m * q)) : ℝ) < D).card : ℝ) ≤
      2 * D / ((b * q : ℕ) : ℝ) + 1 := by
  have hbq : (0 : ℝ) < ((b * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_neZero b) (Nat.pos_of_neZero q)
  set B : ℝ := ((b * q : ℕ) : ℝ) with hB
  set c : ℝ := (u.val : ℝ) - e with hc
  set lo : ℤ := ⌈(c - D) / B⌉ with hlo
  set hi : ℤ := ⌊(c + D) / B⌋ with hhi
  have hsub : (Finset.univ.filter fun a : ZMod m => (Anderson2D.cyclicDist u
      ((a.val * (b * q) + e : ℕ) : ZMod (b * m * q)) : ℝ) < D) ⊆
      (Finset.Icc lo hi).image fun t : ℤ => (t : ZMod m) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have h1 := ha.2
    set y : ZMod (b * m * q) := ((a.val * (b * q) + e : ℕ) : ZMod (b * m * q)) with hy
    have key : ∀ t : ℤ, (t : ZMod m) = a → |c - t * B| < D → a ∈ (Finset.Icc lo hi).image
        fun t : ℤ => (t : ZMod m) := fun t ht h2 => by
      refine Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨?_, ?_⟩, ht⟩
      · rw [hlo, Int.ceil_le, div_le_iff₀ hbq]; linarith [(abs_lt.1 h2).2]
      · rw [hhi, Int.le_floor, le_div_iff₀ hbq]; linarith [(abs_lt.1 h2).1]
    have hcast : ∀ d : ZMod (b * m * q), ∀ g : ℤ, (g : ZMod (b * m * q)) = d →
        ∃ k : ℤ, (d.val : ℤ) = g + k * (b * m * q : ℕ) := fun d g hg => by
      have h3 : ((d.val : ℤ) : ZMod (b * m * q)) = (g : ZMod (b * m * q)) := by
        rw [hg]; simp
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
      obtain ⟨k, hk⟩ := h3
      exact ⟨-k, by linarith⟩
    unfold Anderson2D.cyclicDist at h1
    rcases min_choice (u - y).val (y - u).val with h4 | h4
    · rw [h4] at h1
      obtain ⟨k, hk⟩ := hcast (u - y) ((u.val : ℤ) - (a.val * (b * q) + e : ℕ)) (by
        push_cast; rw [hy]; simp)
      refine key (a.val - k * m) (by push_cast; simp) ?_
      have h5 : c - ((a.val - k * m : ℤ) : ℝ) * B = ((u - y).val : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hk
        push_cast at this
        rw [hc, hB]
        push_cast
        rw [this]
        ring
      rw [h5, abs_of_nonneg (Nat.cast_nonneg _)]
      exact h1
    · rw [h4] at h1
      obtain ⟨k, hk⟩ := hcast (y - u) ((a.val * (b * q) + e : ℕ) - (u.val : ℤ)) (by
        push_cast; rw [hy]; simp)
      refine key (a.val + k * m) (by push_cast; simp) ?_
      have h5 : c - ((a.val + k * m : ℤ) : ℝ) * B = -((y - u).val : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hk
        push_cast at this
        rw [hc, hB]
        push_cast
        rw [this]
        ring
      rw [h5, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact h1
  have h1 : ((Finset.univ.filter fun a : ZMod m => (Anderson2D.cyclicDist u
      ((a.val * (b * q) + e : ℕ) : ZMod (b * m * q)) : ℝ) < D).card : ℝ) ≤
      ((Finset.Icc lo hi).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  refine h1.trans ?_
  rw [Int.card_Icc]
  have h2 : (0 : ℝ) ≤ 2 * D / B := by positivity
  rcases le_or_gt 0 (hi + 1 - lo) with h3 | h3
  · have h4 : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h3
    rw [h4]
    push_cast
    have h5 : (hi : ℝ) ≤ (c + D) / B := Int.floor_le _
    have h6 : (c - D) / B ≤ lo := Int.le_ceil _
    have h7 : (c + D) / B - (c - D) / B = 2 * D / B := by ring
    linarith
  · rw [Int.toNat_of_nonpos h3.le]
    push_cast
    linarith

/-- The number of the tiles with centre within `2R` units of a site. -/
private theorem masked_count (i : Site (b * m * q)) {R : ℝ} (hbR : (b : ℝ) ≤ R) :
    ((Finset.univ.filter fun c : Site m => unitDist i (centreSite b q m c) < 2 * R).card : ℝ) ≤
      25 * R ^ 2 / b ^ 2 := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hR : 0 < R := hb.trans_le hbR
  have hD : 0 ≤ 2 * R * q := by positivity
  set F := fun u : ZMod (b * m * q) => Finset.univ.filter fun a : ZMod m =>
    (Anderson2D.cyclicDist u ((a.val * (b * q) + b / 2 * q : ℕ) : ZMod (b * m * q)) : ℝ) <
      2 * R * q with hF
  have hsub : (Finset.univ.filter fun c : Site m => unitDist i (centreSite b q m c) < 2 * R) ⊆
      F i.1 ×ˢ F i.2 := by
    intro c hc
    rw [Finset.mem_filter] at hc
    have h1 := hc.2
    unfold unitDist at h1
    rw [masked_dist_eq] at h1
    rw [div_lt_iff₀ hq] at h1
    have h2 : (Anderson2D.torusDist i (centreSite b q m c) : ℝ) =
      max (Anderson2D.cyclicDist i.1 (centreSite b q m c).1 : ℝ)
        (Anderson2D.cyclicDist i.2 (centreSite b q m c).2 : ℝ) := by
      unfold Anderson2D.torusDist; push_cast; rfl
    rw [h2, max_lt_iff] at h1
    rw [Finset.mem_product, hF]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1
  have h3 := masked_count_coord (b := b) (q := q) (m := m) i.1 (b / 2 * q) hD
  have h4 := masked_count_coord (b := b) (q := q) (m := m) i.2 (b / 2 * q) hD
  have h5 : 2 * (2 * R * q) / ((b * q : ℕ) : ℝ) + 1 ≤ 5 * R / b := by
    push_cast
    rw [show 2 * (2 * R * q) / (b * q : ℝ) = 4 * R / b by field_simp; ring]
    have : 1 ≤ R / b := (one_le_div₀ hb).2 hbR
    have h6 : 5 * R / b = 4 * R / b + R / b := by ring
    linarith
  calc _ ≤ (((F i.1 ×ˢ F i.2).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (F i.1).card * (F i.2).card := by rw [Finset.card_product]; push_cast; rfl
    _ ≤ (5 * R / b) * (5 * R / b) := by
        exact mul_le_mul (h3.trans h5) (h4.trans h5) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end Torus

/-! ### The cutoff between the kept contacts and the shell -/

section Start

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ ε θ δ : ℝ} {i j : Site (b * m * q)} {R : ℝ}

/-- The cutoff between the balls of radius `R` and `2R` units about the site `i`. -/
def masked_Cutoff (i : Site (b * m * q)) (R : ℝ) (x : Site (b * m * q)) : ℝ :=
  min 1 (max 0 (2 - unitDist i x / R))

private theorem masked_cutoff_near (hR : 0 < R) {x : Site (b * m * q)} (h : unitDist i x ≤ R) :
    masked_Cutoff i R x = 1 := by
  unfold masked_Cutoff
  have : unitDist i x / R ≤ 1 := (div_le_one hR).2 h
  exact min_eq_left (le_max_of_le_right (by linarith))

private theorem masked_cutoff_far (hR : 0 < R) {x : Site (b * m * q)} (h : 2 * R ≤ unitDist i x) :
    masked_Cutoff i R x = 0 := by
  unfold masked_Cutoff
  have : 2 ≤ unitDist i x / R := (le_div_iff₀ hR).2 h
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

private theorem masked_cutoff_mem (x : Site (b * m * q)) :
    0 ≤ masked_Cutoff i R x ∧ masked_Cutoff i R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem masked_cutoff_diff (x y : Site (b * m * q)) :
    |masked_Cutoff i R x - masked_Cutoff i R y| ≤ 1 := by
  have h1 := masked_cutoff_mem (i := i) (R := R) x
  have h2 := masked_cutoff_mem (i := i) (R := R) y
  rw [abs_le]; constructor <;> linarith

private theorem masked_clamp_lip (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  simp only [min_def, max_def]
  rcases abs_cases (a - b) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> split_ifs <;>
    rw [abs_le] <;> constructor <;> linarith

private theorem masked_cutoff_lip (hR : 0 < R) (x y : Site (b * m * q)) :
    |masked_Cutoff i R x - masked_Cutoff i R y| ≤ unitDist x y / R := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have h1 : |unitDist i x - unitDist i y| ≤ unitDist x y := by
    unfold unitDist
    rw [masked_dist_eq, masked_dist_eq, masked_dist_eq, ← sub_div, abs_div, abs_of_pos hq]
    refine div_le_div_of_nonneg_right ?_ hq.le
    have h2 : (Anderson2D.torusDist i x : ℝ) ≤ Anderson2D.torusDist i y + Anderson2D.torusDist x y
        := by
      have := masked_torus_tri i y x
      rw [masked_torus_comm y x] at this
      exact_mod_cast this
    have h3 : (Anderson2D.torusDist i y : ℝ) ≤ Anderson2D.torusDist i x + Anderson2D.torusDist x y
        := by
      exact_mod_cast masked_torus_tri i x y
    rw [abs_le]; constructor <;> linarith
  unfold masked_Cutoff
  calc _ ≤ |(2 - unitDist i x / R) - (2 - unitDist i y / R)| := masked_clamp_lip _ _
    _ = |unitDist i x - unitDist i y| / R := by
        rw [← abs_of_pos hR, ← abs_div, abs_of_pos hR, abs_sub_comm]
        congr 1; ring
    _ ≤ _ := div_le_div_of_nonneg_right h1 hR.le

private theorem masked_chord_comm {N : ℕ} [NeZero N] (x y : Site N) : chordSq N x y = chordSq N y x
    := by
  unfold chordSq; ring

private theorem masked_chord_nonneg {N : ℕ} [NeZero N] (x y : Site N) : 0 ≤ chordSq N x y := by
  unfold chordSq; positivity

/-- The data energy of the cutoff in terms of the energies of the contacts within `2R`. -/
private theorem masked_cutoff_energy (hR : 0 < R) {S : Matrix (Site (b * m * q)) (Site (b * m * q))
    ℂ}
    (hsym : Sᵀ = S) (hoff : ∀ x, tilePos b q m x ≠ tileCtr b q → ∀ y, (S - 1) x y = 0) :
    dataEnergy S (masked_Cutoff i R) ≤ Real.pi ^ 2 / (8 * R ^ 2) *
      ∑ c ∈ Finset.univ.filter (fun c : Site m => unitDist i (centreSite b q m c) < 2 * R),
        siteEnergy S (centreSite b q m c) / (q : ℝ) ^ 2 := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  set κ := Real.pi ^ 2 / (16 * (q : ℝ) ^ 2 * R ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set I : Site (b * m * q) → ℝ := fun x => if unitDist i x < 2 * R then 1 else 0 with hI
  have hI0 : ∀ x, 0 ≤ I x := fun x => by simp only [hI]; split_ifs <;> simp
  have hW : ∀ x y, scatW S x y = scatW S y x := fun x y => by
    have := congrFun (congrFun hsym y) x
    rw [Matrix.transpose_apply] at this
    unfold scatW
    rw [Matrix.sub_apply, Matrix.sub_apply, this, Matrix.one_apply, Matrix.one_apply]
    simp only [eq_comm]
  have hpt : ∀ x y, ‖S x y‖ ^ 2 * (masked_Cutoff i R x - masked_Cutoff i R y) ^ 2 ≤
      I x * (κ * (scatW S x y * chordSq (b * m * q) x y)) +
        I y * (κ * (scatW S y x * chordSq (b * m * q) y x)) := by
    intro x y
    rw [hW y x, masked_chord_comm y x, ← add_mul]
    have hw0 : 0 ≤ scatW S x y := sq_nonneg _
    have hc0 := masked_chord_nonneg x y
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, zero_pow two_ne_zero, mul_zero]
      have := hI0 x
      positivity
    have h1 : scatW S x y = ‖S x y‖ ^ 2 := by
      unfold scatW; rw [Matrix.sub_apply, Matrix.one_apply_ne hxy, sub_zero]
    by_cases hnear : unitDist i x < 2 * R ∨ unitDist i y < 2 * R
    · have h2 : 1 ≤ I x + I y := by
        have h3 := hI0 x
        have h4 := hI0 y
        rcases hnear with h | h
        · have : I x = 1 := by simp only [hI, ite_eq_left h]
          linarith
        · have : I y = 1 := by simp only [hI, ite_eq_left h]
          linarith
      have h3 : (masked_Cutoff i R x - masked_Cutoff i R y) ^ 2 ≤ κ * chordSq (b * m * q) x y := by
        have h4 := masked_cutoff_lip (i := i) hR x y
        have h5 := chordSq_ge_torusDist x y
        have h6 : (masked_Cutoff i R x - masked_Cutoff i R y) ^ 2 ≤ (unitDist x y / R) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        refine h6.trans ?_
        have h7 : (unitDist x y / R) ^ 2 =
            κ * (16 / Real.pi ^ 2 * (Anderson2D.torusDist x y : ℝ) ^ 2) := by
          unfold unitDist
          rw [masked_dist_eq, hκ]
          have := Real.pi_pos
          field_simp
        rw [h7]
        exact mul_le_mul_of_nonneg_left h5 hκ0
      rw [h1]
      calc _ ≤ ‖S x y‖ ^ 2 * (κ * chordSq (b * m * q) x y) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = 1 * (κ * (‖S x y‖ ^ 2 * chordSq (b * m * q) x y)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    · push Not at hnear
      rw [masked_cutoff_far hR hnear.1, masked_cutoff_far hR hnear.2, sub_zero,
        zero_pow two_ne_zero, mul_zero]
      have h3 := hI0 x
      have h4 := hI0 y
      positivity
  have h1 : dataEnergy S (masked_Cutoff i R) ≤ 2 * ∑ x, I x * (κ * siteEnergy S x) := by
    unfold dataEnergy
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    have h2 : ∀ x, ∑ y, I x * (κ * (scatW S x y * chordSq (b * m * q) x y)) =
        I x * (κ * siteEnergy S x) := fun x => by
      unfold siteEnergy; rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x y => I y * (κ * (scatW S y x * chordSq (b * m * q) y x)))]
    simp only [h2]
    ring
  have h2 : ∑ x, I x * (κ * siteEnergy S x) =
      ∑ c ∈ Finset.univ.filter (fun c : Site m => unitDist i (centreSite b q m c) < 2 * R),
        κ * siteEnergy S (centreSite b q m c) := by
    rw [Finset.sum_filter]
    have h3 : ∀ c : Site m, (if unitDist i (centreSite b q m c) < 2 * R then
        κ * siteEnergy S (centreSite b q m c) else 0) =
        I (centreSite b q m c) * (κ * siteEnergy S (centreSite b q m c)) := fun c => by
      simp only [hI]; split_ifs <;> simp
    simp only [h3]
    refine (Fintype.sum_of_injective (centreSite b q m) masked_centre_injective _ _ (fun x hx => ?_)
      fun _ => rfl).symm
    have h4 : tilePos b q m x ≠ tileCtr b q := fun h =>
      hx ⟨_, ((masked_centre_iff x).1 h).symm⟩
    have h5 : siteEnergy S x = 0 := by
      unfold siteEnergy scatW
      exact Finset.sum_eq_zero fun y _ => by rw [hoff x h4 y]; simp
    rw [h5]; simp
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hκ]
  field_simp
  ring

/-- The cut in terms of the data energy of the cutoff. -/
private theorem masked_cut_energy {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hsym : Sᵀ = S)
    {f : ι → ℝ} {X Y : Finset ι} (hX : ∀ x ∈ X, f x = 1) (hY : ∀ y ∈ Y, f y = 0) :
    2 * ∑ x ∈ X, ∑ y ∈ Y, ‖S x y‖ ^ 2 ≤ dataEnergy S f := by
  have hd : Disjoint X Y := Finset.disjoint_left.2 fun x hx hy => by
    have := hX x hx; rw [hY x hy] at this; exact zero_ne_one this
  have hs : ∀ x y, S x y = S y x := fun x y => by
    have := congrFun (congrFun hsym y) x
    rwa [Matrix.transpose_apply] at this
  have h0 : ∀ x y, 0 ≤ ‖S x y‖ ^ 2 * (f x - f y) ^ 2 := fun x y => by positivity
  have h1 : ∑ x ∈ X, ∑ y ∈ Y, ‖S x y‖ ^ 2 ≤ ∑ x ∈ X, ∑ y, ‖S x y‖ ^ 2 * (f x - f y) ^ 2 :=
    Finset.sum_le_sum fun x hx => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y) fun y _ _ => h0 x y)
      rw [hX x hx, hY y hy]; ring
  have h2 : ∑ x ∈ X, ∑ y ∈ Y, ‖S x y‖ ^ 2 ≤ ∑ y ∈ Y, ∑ x, ‖S y x‖ ^ 2 * (f y - f x) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y hy => ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun x _ _ => h0 y x)
    rw [hX x hx, hY y hy, hs x y]; ring
  have h3 : (∑ x ∈ X, ∑ y, ‖S x y‖ ^ 2 * (f x - f y) ^ 2) +
      ∑ y ∈ Y, ∑ x, ‖S y x‖ ^ 2 * (f y - f x) ^ 2 ≤ dataEnergy S f := by
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      Finset.sum_nonneg fun y _ => h0 x y
  linarith

end Start

/-! ### The mean cut before the outer pass (§59.1.1) -/

section Start

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ ε θ δ : ℝ} {i j : Site (b * m * q)} {R : ℝ}
  {spec spec' : Site (b * m * q) → ℝ}

private theorem masked_ctx_spec (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (h' : ∀ x, 0 ≤ spec' x) : masked_Ctx (m := m) χ s A τ t ν n spec' Cm :=
  ⟨h.cut, h.prob, h.p_pos, h.late, h.A_pos, h.tau_pos, h.tau_lt, h.n_pos, h', h.mean⟩

private theorem masked_scatW_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (x y : ι) : 0 ≤ scatW S x y ∧ scatW S x y ≤ 4 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold scatW
  have h1 : ‖(S - 1) x y‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have h2 := masked_entry_le hS x y
    have h3 : ‖(1 : Matrix ι ι ℂ) x y‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    linarith
  nlinarith [norm_nonneg ((S - 1) x y)]

private theorem masked_meas_scatW (R : Finset (Site m)) (P : Finset (Site m × Fin n))
    (dsp : Site (b * m * q) → ℝ) (x y : Site (b * m * q)) :
    Measurable fun v : Site m → masked_Red t n => scatW (masked_Cst s τ spec dsp R P v) x y := by
  unfold scatW
  simp only [Matrix.sub_apply]
  exact ((masked_meas_cst spec dsp R P x y).sub measurable_const).norm.pow_const 2

private theorem masked_bdd_weight (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm)
    (R : Finset (Site m))
    (x : Site (b * m * q)) (c : Site (b * m * q) → ℝ) :
    masked_Bdd fun P (v : Site m → masked_Red t n) =>
      ∑ y, scatW (masked_Cst s τ spec 0 R P v) x y * c y := by
  refine ⟨fun P => Finset.measurable_sum _ fun y _ => (masked_meas_scatW R P 0 x y).mul_const _,
    ∑ y, 4 * |c y|, fun P v => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  obtain ⟨h1, h2⟩ := masked_scatW_mem (masked_ctx_unitary h (dsp := 0) R P v).1 x y
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

/-- The insertion of one probe in mean (§59.1.1). -/
private theorem masked_insert_avg {γ : ℝ} (hγ : 0 < γ) {F : Finset (Site (b * m * q))}
    (h : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ F) Cm) (ht : t.IsTileLaw s)
    {f : Site (b * m * q) → ℝ} (hf : ∀ x y, |f x - f y| ≤ 1) {p : Site (b * m * q)} (hp : p ∈ F)
    (hpc : tilePos b q m p ≠ tileCtr b q) (R : Finset (Site m)) {θ : Site m → ℝ}
    (hθ : ∀ c, 0 ≤ θ c) :
    masked_Avg (n := n) χ s A τ t ν θ (fun P v =>
        dataEnergy (masked_Cst s τ (probeStr γ F) 0 R P v) f) ≤
      2 * masked_Avg (n := n) χ s A τ t ν θ (fun P v =>
        dataEnergy (masked_Cst s τ (probeStr γ (F.erase p)) 0 R P v) f) +
      10 * masked_Avg (n := n) χ s A τ t ν θ (fun P v =>
        scatAlpha (masked_Cst s τ (probeStr γ F) 0 R P v) p) := by
  have hχ := h.cut
  have hl := h.prob
  have h' : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ (F.erase p)) Cm :=
    masked_ctx_spec h (masked_probe_nonneg hγ.le _)
  have hb1 := masked_bdd_mul (masked_bdd_const (m := m) (n := n) (t := t) (2 : ℝ))
    (masked_bdd_D h' hf 0 R)
  have hα : masked_Bdd fun P (v : Site m → masked_Red t n) =>
      scatAlpha (masked_Cst s τ (probeStr γ F) 0 R P v) p := by
    have h0 := masked_bdd_weight h R p fun _ => 1
    simp only [mul_one] at h0
    exact h0
  have hb2 := masked_bdd_mul (masked_bdd_const (m := m) (n := n) (t := t) (10 : ℝ)) hα
  rw [← masked_avg_mul, ← masked_avg_mul, ← masked_avg_add hχ hl hb1 hb2]
  refine masked_avg_mono hχ hl (masked_bdd_D h hf 0 R) (masked_bdd_add hb1 hb2) hθ fun P => ?_
  have hup : ∀ v : Site m → masked_Red t n, Function.update (masked_Abs s τ (probeStr γ F) R P v) p
      0
      =
      masked_Abs s τ (probeStr γ (F.erase p)) R P v := fun v => by
    funext x
    unfold masked_Abs probeStr
    by_cases hx : x = p
    · subst hx
      rw [Function.update_self, Pi.add_apply, masked_atCentres_off _ hpc,
        ite_eq_right (Finset.notMem_erase x F), add_zero]
    · rw [Function.update_of_ne hx, Pi.add_apply, Pi.add_apply]
      simp only [Finset.mem_erase, ne_eq, hx, not_false_eq_true, true_and]
  filter_upwards [masked_arg_ae (m := m) (n := n) (A := A) (τ := τ) hχ ht hl
    (probeStr γ (F.erase p)) 0 R P] with v hv
  have hap : 0 < masked_Abs s τ (probeStr γ F) R P v p := by
    unfold masked_Abs probeStr
    rw [Pi.add_apply, masked_atCentres_off _ hpc, ite_eq_left hp, zero_add]
    exact hγ
  have h3 := masked_insert (masked_ham_symm (s := s) 0 R P v) (masked_ctx_abs h R P v) s.E p hap
    (by rw [hup]; exact hv) f hf
  rw [hup] at h3
  exact h3

/-- The mean cut of the kept contacts and the first probe from the shell and the second probe
(§59.1.1) (59.2) [eq:C34]. -/
private theorem masked_cut_start {γ : ℝ} (hγ : 0 < γ)
    (h : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hne : i ≠ j) (hci : tilePos b q m i ∉ tileSquare b q s.rc)
    (hcj : tilePos b q m j ∉ tileSquare b q s.rc) (hbR : (b : ℝ) ≤ R)
    {K : Finset (Site m)} {X Y : Finset (Site (b * m * q))} (hX : ∀ x ∈ X, unitDist i x ≤ R)
    (hY : ∀ y ∈ Y, 2 * R ≤ unitDist i y)
    {S T er te ε₀ a : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hε₀ : 0 ≤ ε₀)
    (her : masked_Err (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) δ ≤ er)
    (hte : masked_Term s A τ (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) S ≤ te)
    (henergy : ∀ c : Site m, ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => T) ω)
      (centreSite b q m c) / (q : ℝ) ^ 2 ∂fullLaw χ s A τ t ν m n ≤ (b : ℝ) ^ 2 * ε₀)
    (hprobes : ∀ F : Finset (Site (b * m * q)), F ⊆ {i, j} → ∀ x ∈ F,
      ∫ ω, scatAlpha (maskState s τ t (probeStr γ F) Finset.univ (fun _ => T) ω) x
        ∂fullLaw χ s A τ t ν m n ≤ a) :
    ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) K (fun _ => T) ω) X Y
      ∂fullLaw χ s A τ t ν m n ≤
        (Real.exp (4 * ε * S) * (128 * ε₀ + 30 * a + S * er) + te) / 2 := by
  classical
  have hχ := h.cut
  have hl := h.prob
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hR : 0 < R := hb.trans_le hbR
  set f := masked_Cutoff i R with hf0
  have hf : ∀ x y, |f x - f y| ≤ 1 := masked_cutoff_diff
  have hT0 : ∀ c : Site m, 0 ≤ (fun _ : Site m => T) c := fun _ => hT
  have hctx := fun F => masked_ctx_spec h (masked_probe_nonneg hγ.le F)
  have hctx0 : masked_Ctx (m := m) χ s A τ t ν n 0 Cm := masked_ctx_spec h fun _ => le_rfl
  have hci' := masked_core_ne_ctr hci
  have hcj' := masked_core_ne_ctr hcj
  -- the state without probes
  have hP0 : probeStr γ (∅ : Finset (Site (b * m * q))) = 0 := by
    funext x; simp [probeStr]
  have hSE : ∀ c : Site m, masked_Bdd fun P (v : Site m → masked_Red t n) =>
      siteEnergy (masked_Cst s τ 0 0 ∅ P v) (centreSite b q m c) / (q : ℝ) ^ 2 := fun c => by
    have h0 := masked_bdd_weight (n := n) hctx0 ∅ (centreSite b q m c) fun y =>
      chordSq (b * m * q) (centreSite b q m c) y / (q : ℝ) ^ 2
    convert h0 using 4 with P v
    unfold siteEnergy
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => mul_div_assoc _ _ _
  set N₀ := Finset.univ.filter fun c : Site m => unitDist i (centreSite b q m c) < 2 * R with hN₀
  set κ := Real.pi ^ 2 / (8 * R ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h1 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
      dataEnergy (masked_Cst s τ 0 0 ∅ P v) f) ≤ 32 * ε₀ := by
    have hb1 : ∀ I : Finset (Site m), masked_Bdd fun P (v : Site m → masked_Red t n) =>
        ∑ c ∈ I, siteEnergy (masked_Cst s τ 0 0 ∅ P v) (centreSite b q m c) / (q : ℝ) ^ 2 := by
      intro I
      induction I using Finset.induction_on with
      | empty => simpa using masked_bdd_const (m := m) (n := n) (t := t) (0 : ℝ)
      | insert c I hc ih =>
        simp only [Finset.sum_insert hc]
        exact masked_bdd_add (hSE c) ih
    have hsum : ∀ I : Finset (Site m), masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        ∑ c ∈ I, siteEnergy (masked_Cst s τ 0 0 ∅ P v) (centreSite b q m c) / (q : ℝ) ^ 2) ≤
          I.card * ((b : ℝ) ^ 2 * ε₀) := by
      intro I
      induction I using Finset.induction_on with
      | empty =>
        have h0 := masked_avg_mul (n := n) (χ := χ) (s := s) (A := A) (τ := τ) (t := t) (ν := ν)
          (θ := fun _ : Site m => T) (F := fun _ _ => 1) 0
        simp only [zero_mul] at h0
        simp [h0]
      | insert c I hc ih =>
        simp only [Finset.sum_insert hc]
        rw [masked_avg_add hχ hl (hSE c) (hb1 I), Finset.card_insert_of_notMem hc]
        have h2 := henergy c
        simp only [masked_state_eq, Finset.compl_univ] at h2
        rw [masked_avg_full hχ hl (hSE c) hT0]
        push_cast
        have h3 := add_le_add h2 ih
        refine h3.trans (le_of_eq ?_)
        ring
    have h2 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        dataEnergy (masked_Cst s τ 0 0 ∅ P v) f) ≤ κ * (N₀.card * ((b : ℝ) ^ 2 * ε₀)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum N₀) hκ0)
      rw [← masked_avg_mul]
      refine masked_avg_mono hχ hl (masked_bdd_D hctx0 hf 0 ∅)
        (masked_bdd_mul (masked_bdd_const _) (hb1 N₀)) hT0 fun P => ae_of_all _ fun v => ?_
      refine masked_cutoff_energy hR (masked_ctx_unitary hctx0 (dsp := 0) ∅ P v).2 fun x hx y => ?_
      have hax : masked_Abs s τ 0 ∅ P v x = 0 := by
        unfold masked_Abs; rw [Pi.add_apply, masked_atCentres_off _ hx]; simp
      unfold masked_Cst
      rw [Matrix.sub_apply, masked_scat_apply, hax]
      simp
    refine h2.trans ?_
    have h3 := masked_count (b := b) (q := q) (m := m) i hbR
    have h4 : κ * (N₀.card * ((b : ℝ) ^ 2 * ε₀)) ≤
        κ * (25 * R ^ 2 / b ^ 2 * ((b : ℝ) ^ 2 * ε₀)) := by gcongr
    refine h4.trans ?_
    have h5 : κ * (25 * R ^ 2 / b ^ 2 * ((b : ℝ) ^ 2 * ε₀)) = Real.pi ^ 2 * (25 / 8) * ε₀ := by
      rw [hκ]; field_simp
    rw [h5]
    have h6 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith
  -- the insertion of the two probes
  have hαb : ∀ F x, masked_Bdd fun P (v : Site m → masked_Red t n) =>
      scatAlpha (masked_Cst s τ (probeStr γ F) 0 ∅ P v) x := fun F x => by
    have h0 := masked_bdd_weight (n := n) (hctx F) ∅ x fun _ => 1
    simp only [mul_one] at h0
    exact h0
  have hα : ∀ F : Finset (Site (b * m * q)), F ⊆ {i, j} → ∀ x ∈ F,
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        scatAlpha (masked_Cst s τ (probeStr γ F) 0 ∅ P v) x) ≤ a := fun F hF x hx => by
    have h2 := hprobes F hF x hx
    simp only [masked_state_eq, Finset.compl_univ] at h2
    rw [masked_avg_full hχ hl (hαb F x) hT0]
    exact h2
  have h2 := masked_insert_avg hγ (hctx {i, j}) ht hf (p := j) (by simp) hcj' ∅ hT0
  have h3 := masked_insert_avg hγ (hctx {i}) ht hf (p := i) (by simp) hci' ∅ hT0
  have he1 : ({i, j} : Finset (Site (b * m * q))).erase j = {i} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h4, h5 | h5⟩
      · exact h5
      · exact absurd h5 h4
    · rintro rfl; exact ⟨hne, Or.inl rfl⟩
  have he2 : ({i} : Finset (Site (b * m * q))).erase i = ∅ := by simp
  rw [he1] at h2
  rw [he2, hP0] at h3
  have h4 := hα {i, j} (Finset.Subset.refl _) j (by simp)
  have h5 := hα {i} (by simp) i (by simp)
  -- the pass over the completed contacts
  have hcore : masked_OffCore b q m s.rc (probeStr γ {i, j}) := masked_probe_core fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hci
    · rw [Finset.mem_singleton.1 hx]; exact hcj
  have hpT : ∀ a : Site m × Fin n, 0 ≤ 1 - Real.exp (-T) ∧ 1 - Real.exp (-T) ≤ 1 :=
    fun _ => masked_exp_mem hT
  set G := Real.exp (4 * ε * S) with hG
  have hG0 : 0 < G := Real.exp_pos _
  have h6 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => 1 *
      dataEnergy (masked_Cst s τ (probeStr γ {i, j}) 0 Kᶜ P v) f) ≤
      G * masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v => 1 *
        dataEnergy (masked_Cst s τ (probeStr γ {i, j}) 0 ∅ P v) f) + (G * (S * er) + te) := by
    have h7 : ∀ P : Finset (Site m × Fin n), masked_Mean χ s A τ ν (probeStr γ {i, j}) 0 f
        (fun _ : Site m → masked_Red t n => 1) Kᶜ P ≤
        G * masked_Mean χ s A τ ν (probeStr γ {i, j}) 0 f
          (fun _ : Site m → masked_Red t n => 1) ∅ P + (G * (S * er) + te) := fun P => by
      have h8 := masked_pass_free (w := fun _ : Site m → masked_Red t n => 1) h ht hinc hξ hε hδ
          hcore
        (dsp := 0) (fun _ _ => rfl) hf measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)
        (Finset.disjoint_empty_right Kᶜ) (fun _ _ _ _ => rfl) P hS
      rw [Finset.empty_union] at h8
      refine h8.trans ?_
      have h9 : masked_Err (probeStr γ {i, j}) Kᶜ δ ≤ er := by
        refine le_trans ?_ her
        unfold masked_Err
        have h10 : ((Kᶜ).card : ℝ) ≤ (Finset.univ : Finset (Site m)).card := by
          exact_mod_cast Finset.card_le_card (Finset.subset_univ Kᶜ)
        gcongr
      have h11 : masked_Term s A τ (probeStr γ {i, j}) Kᶜ S ≤ te := by
        refine le_trans ?_ hte
        unfold masked_Term
        have h10 : ((Kᶜ).card : ℝ) ≤ (Finset.univ : Finset (Site m)).card := by
          exact_mod_cast Finset.card_le_card (Finset.subset_univ Kᶜ)
        have := h.p_pos
        have := h.A_pos
        have := h.tau_pos
        gcongr
      have h12 : G * (S * masked_Err (probeStr γ {i, j}) Kᶜ δ) ≤ G * (S * er) := by gcongr
      rw [← hG, mul_add]
      linarith
    refine (masked_bern_mono hpT fun P _ => h7 P).trans (le_of_eq ?_)
    rw [masked_bern_add, masked_bern_mul, masked_bern_const]
    rfl
  simp only [one_mul] at h6
  -- the cut
  have hbC : masked_Bdd fun P (v : Site m → masked_Red t n) =>
      masked_CutK s τ (probeStr γ {i, j}) X Y K P v := masked_bdd_cut (n := n) h Kᶜ X Y
  have h7 : 2 * masked_Avg (n := n) χ s A τ t ν (fun _ => T)
      (masked_CutK s τ (probeStr γ {i, j}) X Y K) ≤
      masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
        dataEnergy (masked_Cst s τ (probeStr γ {i, j}) 0 Kᶜ P v) f) := by
    rw [← masked_avg_mul]
    refine masked_avg_mono hχ hl (masked_bdd_mul (masked_bdd_const _) hbC) (masked_bdd_D h hf 0 Kᶜ)
      hT0 fun P => ae_of_all _ fun v => ?_
    exact masked_cut_energy (masked_ctx_unitary h (dsp := 0) Kᶜ P v).2
      (fun x hx => masked_cutoff_near hR (hX x hx)) fun y hy => masked_cutoff_far hR (hY y hy)
  have h8 : ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) K (fun _ => T) ω) X Y
      ∂fullLaw χ s A τ t ν m n = masked_Avg (n := n) χ s A τ t ν (fun _ => T)
        (masked_CutK s τ (probeStr γ {i, j}) X Y K) := by
    rw [masked_avg_full hχ hl hbC hT0]
    simp only [masked_state_eq]
    rfl
  rw [h8, le_div_iff₀ two_pos]
  have h9 : masked_Avg (n := n) χ s A τ t ν (fun _ => T) (fun P v =>
      dataEnergy (masked_Cst s τ (probeStr γ {i, j}) 0 ∅ P v) f) ≤ 128 * ε₀ + 30 * a := by linarith
  have h10 := mul_le_mul_of_nonneg_left h9 hG0.le
  linarith

end Start

/-! ### The disk integral -/

section Disk

/-- The transmission weight `(1 - |r|²)^{1/4}` of a reflection. -/
def masked_Phi (r : ℂ) : ℝ := (1 - Complex.normSq r) ^ (1 / 4 : ℝ)

private theorem masked_phi_mem {r : ℂ} (hr : ‖r‖ ≤ 1) : 0 ≤ masked_Phi r ∧ masked_Phi r ≤ 1 := by
  have h1 : 0 ≤ 1 - Complex.normSq r := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg r]
  exact ⟨Real.rpow_nonneg h1 _, Real.rpow_le_one h1 (by linarith [Complex.normSq_nonneg r])
    (by norm_num)⟩

private theorem masked_meas_phi : Measurable masked_Phi := by
  unfold masked_Phi
  exact (measurable_const.sub Complex.continuous_normSq.measurable).pow_const _

private theorem masked_meas_trans₂ : Measurable fun p : ℂ × ℂ => transFun p.1 p.2 := by
  unfold transFun
  have h := Complex.continuous_normSq.measurable
  exact ((measurable_const.sub (h.comp measurable_fst)).mul
    (measurable_const.sub (h.comp measurable_snd))).div
      (h.comp (measurable_const.sub (measurable_fst.mul measurable_snd)))

private theorem masked_meas_diskPoint : Measurable diskPoint := by
  unfold diskPoint; fun_prop

private theorem masked_disk_ae : ∀ᵐ q ∂diskMeasure, 0 < q.1 ∧ q.1 ≤ 1 / 2 := by
  unfold diskMeasure
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
  exact ⟨hq.1.1, hq.1.2⟩

private theorem masked_diskPoint_norm {q : ℝ × ℝ} (hq : 0 < q.1 ∧ q.1 ≤ 1 / 2) :
    ‖diskPoint q‖ = 1 - q.1 := by
  unfold diskPoint
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  linarith

attribute [local irreducible] transFun diskPoint

/-- The disk integral (46.14) of a bound at every feedback `z` off a strip, with constant `C`
(§59.1). -/
def masked_DiskBound (C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r w : Ω → ℂ), Measurable r → Measurable w → (∀ x, ‖r x‖ ≤ 1) →
    (∀ x, ‖w x‖ ≤ 1) → ∀ ϑ κ x₀ e : ℝ, 0 < ϑ → 0 ≤ κ → 0 < x₀ → x₀ ≤ 1 / 2 → 0 ≤ e →
    (∀ z : ℂ, x₀ ≤ 1 - ‖z‖ → ‖z‖ < 1 → ∫ x, transFun z (r x) ∂μ ≤
      ∫ x, (if transFun z (w x) ≤ ϑ then transFun z (w x) else 0) ∂μ +
        κ * ∫ x, transFun z (w x) ∂μ + e) →
    ∫ x, masked_Phi (r x) ∂μ ≤ C * ((ϑ ^ (1 / 8 : ℝ) + κ) * ∫ x, masked_Phi (w x) ∂μ +
      x₀ ^ (1 / 4 : ℝ) + x₀ ^ (-(3 : ℝ) / 4) * e)

/-- The disk integral of a bound at every feedback `z` off a strip (§59.1). -/
private theorem masked_disk : ∃ C : ℝ, 0 < C ∧ masked_DiskBound C := by
  obtain ⟨c, C₁, hc, hC₁, hb⟩ := disk_integral_bounds
  obtain ⟨C₂, hC₂, hs⟩ := disk_strip_bound
  obtain ⟨C₃, hC₃, hm⟩ := disk_small_bound
  refine ⟨(C₁ + C₂ + C₃ + 4 / 3) / c, by positivity, ?_⟩
  intro Ω _ μ _ r w hr hw hr1 hw1 ϑ κ x₀ e hϑ hκ hx₀ hx₀1 he hz
  have hsf : SFinite diskMeasure := by unfold diskMeasure; infer_instance
  set H : (Ω → ℂ) → ℝ × ℝ → Ω → ℝ≥0∞ := fun r q x => ENNReal.ofReal (transFun (diskPoint q) (r x))
    with hH
  have hHm : ∀ r : Ω → ℂ, Measurable r → Measurable fun p : (ℝ × ℝ) × Ω => H r p.1 p.2 :=
    fun r hr => by
      have h0 : Measurable fun p : (ℝ × ℝ) × Ω => (diskPoint p.1, r p.2) :=
        (masked_meas_diskPoint.comp measurable_fst).prodMk (hr.comp measurable_snd)
      have h1 := masked_meas_trans₂.comp h0
      exact h1.ennreal_ofReal
  have hhm : ∀ (r : Ω → ℂ) (z : ℂ), Measurable r → Measurable fun x => transFun z (r x) :=
    fun r z hr => by
      have h0 : Measurable fun x => (z, r x) := measurable_const.prodMk hr
      have h1 := masked_meas_trans₂.comp h0
      exact h1
  have hφi : ∀ r : Ω → ℂ, Measurable r → (∀ x, ‖r x‖ ≤ 1) →
      Integrable (fun x => masked_Phi (r x)) μ := fun r hr hr1 =>
    masked_integrable (C := 1) (masked_meas_phi.comp hr) fun x => by
      rw [abs_of_nonneg (masked_phi_mem (hr1 x)).1]; exact (masked_phi_mem (hr1 x)).2
  have hφl : ∀ (r : Ω → ℂ) (a : ℝ), Measurable r → (∀ x, ‖r x‖ ≤ 1) → 0 ≤ a →
      ∫⁻ x, ENNReal.ofReal (a * masked_Phi (r x)) ∂μ =
        ENNReal.ofReal (a * ∫ x, masked_Phi (r x) ∂μ) := fun r a hr hr1 ha => by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hφi r hr hr1).const_mul a)
      (ae_of_all _ fun x => mul_nonneg ha (masked_phi_mem (hr1 x)).1)]
  have hφ0 : 0 ≤ ∫ x, masked_Phi (w x) ∂μ := integral_nonneg fun x => (masked_phi_mem (hw1 x)).1
  -- the lower bound
  have h1 : ENNReal.ofReal (c * ∫ x, masked_Phi (r x) ∂μ) ≤
      ∫⁻ q, ∫⁻ x, H r q x ∂μ ∂diskMeasure := by
    rw [lintegral_lintegral_swap (hHm r hr).aemeasurable, ← hφl r c hr hr1 hc.le]
    exact lintegral_mono fun x => (hb (r x) (hr1 x)).1
  -- the split
  set B : Set (ℝ × ℝ) := {q | q.1 < x₀} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_fst measurable_const
  rw [← lintegral_add_compl _ hBm] at h1
  have h2 : ∫⁻ q in B, ∫⁻ x, H r q x ∂μ ∂diskMeasure ≤
      ENNReal.ofReal (C₂ * x₀ ^ (1 / 4 : ℝ)) := by
    rw [lintegral_lintegral_swap (hHm r hr).aemeasurable]
    refine (lintegral_mono fun x => hs x₀ hx₀ hx₀1 (r x) (hr1 x)).trans ?_
    simp
  have hof : ∀ (g : Ω → ℝ), Measurable g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := fun g hg hg1 =>
    ofReal_integral_eq_lintegral_ofReal (masked_integrable (C := 1) hg fun x => by
      rw [abs_of_nonneg (hg1 x).1]; exact (hg1 x).2) (ae_of_all _ fun x => (hg1 x).1)
  set L : ℝ × ℝ → Ω → ℝ≥0∞ := fun q x =>
    {q : ℝ × ℝ | transFun (diskPoint q) (w x) ≤ ϑ}.indicator (fun q => H w q x) q with hL
  have hLm : Measurable fun p : (ℝ × ℝ) × Ω => L p.1 p.2 := by
    have h3 : (fun p : (ℝ × ℝ) × Ω => L p.1 p.2) =
        {p : (ℝ × ℝ) × Ω | transFun (diskPoint p.1) (w p.2) ≤ ϑ}.indicator
          fun p => H w p.1 p.2 := rfl
    rw [h3]
    refine (hHm w hw).indicator (measurableSet_le ?_ measurable_const)
    exact masked_meas_trans₂.comp
      ((masked_meas_diskPoint.comp measurable_fst).prodMk (hw.comp measurable_snd))
  have h3 : ∫⁻ q in Bᶜ, ∫⁻ x, H r q x ∂μ ∂diskMeasure ≤
      ∫⁻ q in Bᶜ, ((∫⁻ x, L q x ∂μ) + ENNReal.ofReal κ * (∫⁻ x, H w q x ∂μ) +
        ENNReal.ofReal e) ∂diskMeasure := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hBm.compl, ae_restrict_of_ae masked_disk_ae] with q hq hq1
    have hn := masked_diskPoint_norm hq1
    have hq2 : x₀ ≤ q.1 := not_lt.1 hq
    have hz1 : ‖diskPoint q‖ < 1 := by rw [hn]; linarith [hq1.1]
    have h4 := hz (diskPoint q) (by rw [hn]; linarith) hz1
    have hmem : ∀ (r : Ω → ℂ) x, ‖r x‖ ≤ 1 → 0 ≤ transFun (diskPoint q) (r x) ∧
        transFun (diskPoint q) (r x) ≤ 1 := fun r x hx => transFun_mem_Icc hz1 hx
    have h5 := hof _ (hhm r (diskPoint q) hr) fun x => hmem r x (hr1 x)
    have h6 := hof _ (hhm w (diskPoint q) hw) fun x => hmem w x (hw1 x)
    have h7 := hof (fun x => if transFun (diskPoint q) (w x) ≤ ϑ then transFun (diskPoint q) (w x)
      else 0) (Measurable.ite (measurableSet_le (hhm w _ hw) measurable_const) (hhm w _ hw)
        measurable_const) fun x => by
          have := hmem w x (hw1 x)
          split_ifs
          · exact this
          · exact ⟨le_rfl, zero_le_one⟩
    have h8 : ∀ x, ENNReal.ofReal (if transFun (diskPoint q) (w x) ≤ ϑ then
        transFun (diskPoint q) (w x) else 0) = L q x := fun x => by
      simp only [hL, Set.indicator, Set.mem_ofPred_eq, hH]
      split_ifs <;> simp
    simp only [h8] at h7
    have h9 : 0 ≤ ∫ x, transFun (diskPoint q) (w x) ∂μ :=
      integral_nonneg fun x => (hmem w x (hw1 x)).1
    have h10 : 0 ≤ ∫ x, (if transFun (diskPoint q) (w x) ≤ ϑ then transFun (diskPoint q) (w x)
        else 0) ∂μ := integral_nonneg fun x => by
      have := hmem w x (hw1 x)
      simp only
      split_ifs
      · exact this.1
      · exact le_rfl
    calc ∫⁻ x, H r q x ∂μ = ENNReal.ofReal (∫ x, transFun (diskPoint q) (r x) ∂μ) := h5.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h4
      _ = _ := by
        rw [ENNReal.ofReal_add (add_nonneg h10 (mul_nonneg hκ h9)) he,
          ENNReal.ofReal_add h10 (mul_nonneg hκ h9), ENNReal.ofReal_mul hκ, h6, h7]
  have hm1 : Measurable fun q => ∫⁻ x, L q x ∂μ := hLm.lintegral_prod_right'
  have hm2 : Measurable fun q => ∫⁻ x, H w q x ∂μ := (hHm w hw).lintegral_prod_right'
  have h4 : ∫⁻ q in Bᶜ, ((∫⁻ x, L q x ∂μ) + ENNReal.ofReal κ * (∫⁻ x, H w q x ∂μ) +
        ENNReal.ofReal e) ∂diskMeasure ≤
      ENNReal.ofReal (C₃ * ϑ ^ (1 / 8 : ℝ) * ∫ x, masked_Phi (w x) ∂μ) +
        ENNReal.ofReal κ * ENNReal.ofReal (C₁ * ∫ x, masked_Phi (w x) ∂μ) +
          ENNReal.ofReal e * ENNReal.ofReal (4 / 3 * x₀ ^ (-(3 : ℝ) / 4)) := by
    rw [lintegral_add_right _ measurable_const, lintegral_add_left hm1,
      lintegral_const_mul _ hm2, setLIntegral_const]
    refine add_le_add (add_le_add ?_ (mul_le_mul_right ?_ _)) (mul_le_mul_right ?_ _)
    · refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_lintegral_swap hLm.aemeasurable, ← hφl w _ hw hw1 (by positivity)]
      refine lintegral_mono fun x => ?_
      have hsm : MeasurableSet {q : ℝ × ℝ | transFun (diskPoint q) (w x) ≤ ϑ} :=
        measurableSet_le (masked_meas_trans₂.comp
          (masked_meas_diskPoint.prodMk measurable_const)) measurable_const
      simp only [hL]
      rw [lintegral_indicator hsm]
      exact hm ϑ hϑ (w x) (hw1 x)
    · refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_lintegral_swap (hHm w hw).aemeasurable, ← hφl w _ hw hw1 hC₁.le]
      exact lintegral_mono fun x => (hb (w x) (hw1 x)).2
    · refine le_trans (measure_mono fun q hq => ?_) (diskMeasure_strip_le hx₀)
      exact not_lt.1 (show ¬ q.1 < x₀ from hq)
  have hx1 : 0 ≤ x₀ ^ (1 / 4 : ℝ) := by positivity
  have hx3 : 0 ≤ x₀ ^ (-(3 : ℝ) / 4) := by positivity
  have hϑ1 : 0 ≤ ϑ ^ (1 / 8 : ℝ) := by positivity
  set W := ∫ x, masked_Phi (w x) ∂μ with hW
  have h5 : c * ∫ x, masked_Phi (r x) ∂μ ≤ C₂ * x₀ ^ (1 / 4 : ℝ) +
      (C₃ * ϑ ^ (1 / 8 : ℝ) * W + κ * (C₁ * W) + e * (4 / 3 * x₀ ^ (-(3 : ℝ) / 4))) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    refine h1.trans ((add_le_add h2 (h3.trans h4)).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  refine h5.trans ?_
  have a1 : 0 ≤ ϑ ^ (1 / 8 : ℝ) * W := by positivity
  have a2 : 0 ≤ κ * W := by positivity
  have a3 : 0 ≤ x₀ ^ (-(3 : ℝ) / 4) * e := by positivity
  nlinarith [mul_nonneg hC₁.le a1, mul_nonneg hC₁.le hx1, mul_nonneg hC₁.le a3,
    mul_nonneg hC₂.le a1, mul_nonneg hC₂.le a2, mul_nonneg hC₂.le a3, mul_nonneg hC₃.le a2,
    mul_nonneg hC₃.le hx1, mul_nonneg hC₃.le a3]

end Disk

/-! ### The mean update coefficient -/

private theorem masked_phase_norm {β : ℝ} (hβ : 0 < β) (y : ℝ) : ‖closePhase β y‖ = 1 := by
  have h1 : (y - β * Complex.I : ℂ) = starRingEnd ℂ (y + β * Complex.I) := by simp [sub_eq_add_neg]
  have h2 : (y + β * Complex.I : ℂ) ≠ 0 := fun h => hβ.ne' (by simpa using congrArg Complex.im h)
  unfold closePhase
  rw [h1, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h2)]

private theorem masked_meas_phase (β : ℝ) : Measurable (closePhase β) := by
  unfold closePhase; fun_prop

/-- The mean update coefficient outside the disk, by reflection in the circle. -/
private theorem masked_mean_reflect {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β)
    {C : ℝ}
    (h : ∀ w : ℂ, ‖w‖ < 1 → ‖closeMean ν β w‖ ≤ C) (w : ℂ) : ‖closeMean ν β w‖ ≤ C + 1 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (by simp))
  rcases lt_trichotomy ‖w‖ 1 with hw | hw | hw
  · linarith [h w hw]
  · unfold closeMean; rw [ite_eq_left hw]; simp; linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  set v : ℂ := starRingEnd ℂ w⁻¹ with hv
  have hv1 : ‖v‖ < 1 := by
    rw [hv, RCLike.norm_conj, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hne : ∀ y, 1 - v * closePhase β y ≠ 0 := fun y h0 => by
    have : ‖v * closePhase β y‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul, masked_phase_norm hβ, mul_one] at this
    linarith
  have h1 : ∀ y, closeGamma w (closePhase β y) =
      starRingEnd ℂ (-(v * (1 + v * closeGamma v (closePhase β y)))) := fun y => by
    have h2 := hne y
    have h3 := masked_phase_norm hβ y
    set z := closePhase β y
    have hz : z ≠ 0 := norm_pos_iff.1 (by rw [h3]; exact one_pos)
    have hzc : starRingEnd ℂ z = z⁻¹ := (Complex.inv_eq_conj h3).symm
    have h4 : 1 + v * closeGamma v z = (1 - v * z)⁻¹ := by unfold closeGamma; field_simp; ring
    have hvc : starRingEnd ℂ v = w⁻¹ := by rw [hv, Complex.conj_conj]
    rw [h4]
    simp only [map_neg, map_mul, map_inv₀, map_sub, map_one, hzc, hvc]
    unfold closeGamma
    have h5 : 1 - w * z ≠ 0 := fun h0 => by
      have : ‖w * z‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
      rw [norm_mul, h3, mul_one] at this; linarith
    have h6 : w * z - 1 ≠ 0 := fun h0 => h5 (by linear_combination -h0)
    have h7 : 1 - w⁻¹ * z⁻¹ = (w * z - 1) / (w * z) := by field_simp
    have h8 : w⁻¹ * (w * z / (w * z - 1)) = z / (w * z - 1) := by
      rw [← mul_div_assoc, inv_mul_cancel_left₀ hw0]
    rw [h7, inv_div, h8, ← div_neg, neg_sub]
  have hint : Integrable (fun y => closeGamma v (closePhase β y)) ν := by
    refine Integrable.of_bound (C := (1 - ‖v‖)⁻¹) ?_ (ae_of_all _ fun y => ?_)
    · have h0 := masked_meas_phase β
      exact (h0.div (measurable_const.sub (measurable_const.mul h0))).aestronglyMeasurable
    · unfold closeGamma
      rw [norm_div, masked_phase_norm hβ, one_div]
      refine inv_anti₀ (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) (v * closePhase β y)
      rwa [norm_one, norm_mul, masked_phase_norm hβ, mul_one] at this
  have h2 : closeMean ν β w = starRingEnd ℂ (-(v * (1 + v * closeMean ν β v))) := by
    unfold closeMean
    rw [ite_eq_right hw.ne', ite_eq_right hv1.ne]
    simp only [h1]
    rw [integral_conj, integral_neg, integral_const_mul,
      integral_add (integrable_const _) (hint.const_mul _), integral_const_mul]
    simp
  rw [h2, RCLike.norm_conj, norm_neg, norm_mul]
  have h3 : ‖1 + v * closeMean ν β v‖ ≤ 1 + C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    nlinarith [h v hv1, norm_nonneg v, norm_nonneg (closeMean ν β v)]
  nlinarith [norm_nonneg v, norm_nonneg (1 + v * closeMean ν β v)]

section Ctx

variable {χ : ℝ → ℝ}

/-- The standing assumptions for a large number of pieces (§44.3). -/
private theorem masked_ctx_large (hχ : IsShiftCutoff χ) : ∃ (n₀ : ℕ) (Cm : ℝ), 0 < Cm ∧
    ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (A τ : ℝ) (t : Tile b q)
      (ν : Measure ℝ) (n : ℕ) (spec : Site (b * m * q) → ℝ), n₀ ≤ n → t.IsTileLaw s →
        IsProbabilityMeasure (t.law s ν) →
      4 * s.p ≤ A → 0 < τ → τ < 1 → (∀ x, 0 ≤ spec x) →
      masked_Ctx (m := m) χ s A τ t ν n spec Cm := by
  obtain ⟨c₀, C, hc₀, hC, hm⟩ := angular_moments hχ
  refine ⟨⌈1 / c₀⌉₊ + 1, C + 1, by linarith, ?_⟩
  intro b q m _ _ _ s A τ t ν n spec hn ht hl hA hτ hτ1 hspec
  have hn0 : 0 < n := by omega
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp := ht.p_pos
  have hA0 : 0 < A := by linarith
  have hβ : 0 < copyBeta τ n := div_pos (by linarith) hn1
  refine ⟨hχ, hl, hp, ht.late_nonneg.2, hA0, hτ, hτ1, hn0, hspec, ?_⟩
  have := masked_shift_prob hχ A (s.p * copyBeta τ n)
  refine masked_mean_reflect (mul_pos hp hβ) fun w hw => ?_
  refine (hm (s.p * copyBeta τ n) A (mul_pos hp hβ) hA0 ?_ w hw).2.1
  have h1 : 1 / c₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have h2 : 1 / (n : ℝ) ≤ c₀ := by rw [div_le_iff₀ hn1]; rwa [div_le_iff₀ hc₀, mul_comm] at h1
  have h3 : copyBeta τ n ≤ 1 / n := by unfold copyBeta; gcongr; linarith
  rw [div_le_iff₀ hA0]
  nlinarith [mul_pos hp hβ, mul_le_mul_of_nonneg_left (h3.trans h2) hp.le]

end Ctx

/-! ### One mask after the disk integral (59.4) [eq:C36] -/

section MaskPhi

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ ε θ δ : ℝ}
  {i j : Site (b * m * q)} {r : ℝ}

private theorem masked_probe_facts {spec : Site (b * m * q) → ℝ}
    (h : masked_Ctx (m := m) χ s A τ t ν n spec Cm) (K : Finset (Site m)) (T : ℝ) :
    Measurable (masked_Probe (n := n) s τ t spec j K T) ∧
      ∀ ω, ‖masked_Probe (n := n) s τ t spec j K T ω‖ ≤ 1 := by
  constructor
  · have h0 := masked_meas_state (n := n) (s := s) (τ := τ) (t := t) (spec := spec) h.cut h.prob K
      (fun _ => T) j j
    exact h0
  · intro ω
    unfold masked_Probe
    rw [masked_state_eq]
    exact masked_entry_le (masked_ctx_unitary h (dsp := 0) _ _ _).1 j j

private theorem masked_step_err_mono {G S Cm ε y y' e er te : ℝ} (hG : 0 ≤ G) (hS : 0 ≤ S)
    (hCm : 0 ≤ Cm)
    (he : 0 ≤ e) (hy : y ≤ y') :
    masked_StepErr G S Cm ε y e er te ≤ masked_StepErr G S Cm ε y' e er te := by
  unfold masked_StepErr
  have h1 : (6 + 8 * S * Cm) * y * e ≤ (6 + 8 * S * Cm) * y' * e := by gcongr
  have h2 := mul_le_mul_of_nonneg_left h1 hG
  nlinarith

/-- One mask for the mean transmission weight at the second probe (§59.1), (59.4) [eq:C36]. -/
private theorem masked_step_phi {C : ℝ} (hC : masked_DiskBound C) {γ : ℝ} (hγ : 0 < γ)
    (h : masked_Ctx (m := m) χ s A τ t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hinc : LocalIncident χ s A τ ξ ε θ δ t n) (hξ : 0 < ξ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {Q Zi Zo : Finset (Site m)} (hM : masked_Mask b q m s.rc Q Zi Zo i j)
    (hZi : ∀ c ∈ Zi, unitDist i (centreSite b q m c) < r)
    (hZo : ∀ c ∈ Zo, ¬ unitDist i (centreSite b q m c) < r) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {S T e er te e₂ c₀ x₀ : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (he : 0 ≤ e) (he₂ : 0 ≤ e₂)
    (hc : 0 ≤ c₀) (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1 / 2) (her0 : 0 ≤ er) (hte0 : 0 ≤ te)
    (her : masked_Err (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) δ ≤ er)
    (hte : masked_Term s A τ (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) S ≤ te)
    (hout : ∀ u ∈ Set.Icc 0 S, ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ (Zi ∪ Zo))
        (fun c => if c ∈ Zo then T + u else T) ω) (insert i (centresOf b q m Q))
        (insert j (centresOf b q m Zo)) ∂fullLaw χ s A τ t ν m n ≤ e)
    {U : (Site m → FullSample t n) → ℝ} (hU : U = fun ω =>
      cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ (Zi ∪ Zo)) (fun _ => T) ω)
        (insert i (centresOf b q m Q)) (insert j (centresOf b q m (Zi ∪ Zo))))
    (hc₀ : ∫ ω, U ω ∂fullLaw χ s A τ t ν m n ≤ c₀)
    (hcop : ∫ p, ‖masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T p.1 -
        masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T (splice i r p.2 p.1)‖
          ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) +
      ∫ p, max (U p.1 - U (splice i r p.1 p.2)) 0
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) ≤ e₂) :
    ∫ ω, masked_Phi (masked_Probe s τ t (probeStr γ {i, j}) j Q T ω) ∂fullLaw χ s A τ t ν m n ≤
      C * ((ϑ ^ (1 / 8 : ℝ) +
        (4 * ε * S * Real.exp (4 * ε * S) + 4 * Real.exp (4 * ε * S) * c₀ / ϑ)) *
          ∫ ω, masked_Phi (masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω)
            ∂fullLaw χ s A τ t ν m n + x₀ ^ (1 / 4 : ℝ) + x₀ ^ (-(3 : ℝ) / 4) *
        ((32 / ϑ * (x₀ ^ 2)⁻¹ + 4 * Real.exp (4 * ε * S)) * e₂ +
          masked_StepErr (Real.exp (4 * ε * S)) S Cm ε (x₀ ^ 2)⁻¹ e er te)) := by
  have hpr := masked_full_prob (m := m) (s := s) (A := A) (τ := τ) (t := t) (ν := ν) (n := n)
    h.cut h.prob
  obtain ⟨a1, a2⟩ := masked_probe_facts (j := j) h Q T
  obtain ⟨b1, b2⟩ := masked_probe_facts (j := j) h (Q ∪ (Zi ∪ Zo)) T
  have hCm : 0 ≤ Cm := (norm_nonneg _).trans (h.mean 0)
  set G := Real.exp (4 * ε * S) with hG
  have hG0 : 0 < G := Real.exp_pos _
  have hE0 : 0 ≤ masked_StepErr G S Cm ε (x₀ ^ 2)⁻¹ e er te := by
    unfold masked_StepErr; positivity
  refine hC _ _ _ _ a1 b1 a2 b2 ϑ _ x₀ _ hϑ (by positivity) hx₀ hx₁ (by positivity) fun z hz hz1 =>
      ?_
  have h1 := masked_step_z hγ h ht hp' hinc hξ hε hδ hM hZi hZo hz1 hϑ hS hT her hte hout rfl hU hc₀
    hcop
  rw [← hG] at h1
  have hy : ((1 - ‖z‖) ^ 2)⁻¹ ≤ (x₀ ^ 2)⁻¹ := by gcongr
  have h2 := masked_step_err_mono (ε := ε) (er := er) (te := te) hG0.le hS hCm he hy
  have h3 : (32 / ϑ * ((1 - ‖z‖) ^ 2)⁻¹ + 4 * G) * e₂ ≤ (32 / ϑ * (x₀ ^ 2)⁻¹ + 4 * G) * e₂ := by
    gcongr
  have h4 : ∀ ω, (if transFun z (masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω) ≤ ϑ
      then 2 * transFun z (masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω) else 0) =
      2 * (if transFun z (masked_Probe (n := n) s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω) ≤ ϑ
      then transFun z (masked_Probe s τ t (probeStr γ {i, j}) j (Q ∪ (Zi ∪ Zo)) T ω) else 0) :=
    fun ω => by split_ifs <;> simp
  simp only [h4, integral_const_mul] at h1
  have h5 : 0 ≤ (32 / ϑ * (x₀ ^ 2)⁻¹ + 4 * G) * e₂ + masked_StepErr G S Cm ε (x₀ ^ 2)⁻¹ e er te :=
      by
    positivity
  linarith

end MaskPhi

/-! ### The geometry and the errors of one mask -/

section Geometry

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m] {i j : Site (b * m * q)} {R : ℝ}

private theorem masked_unitDist_self (x : Site (b * m * q)) : unitDist x x = 0 := by
  unfold unitDist
  rw [masked_dist_eq]
  have : Anderson2D.torusDist x x = 0 := by simp [Anderson2D.torusDist, Anderson2D.cyclicDist]
  rw [this]; simp

private theorem masked_shell_mem {c : Site m} {r r' : ℝ} : c ∈ shell b q m i r r' ↔
    r ≤ unitDist i (centreSite b q m c) ∧ unitDist i (centreSite b q m c) ≤ r' := by
  unfold shell; simp

/-- The mask at the radius `R` (§59.1). -/
private theorem masked_mask_geom {rc : ℕ} (hR : 0 < R) {Q : Finset (Site m)}
    (hQ : Q ⊆ shell b q m i 0 R)
    (hij : 0 < unitDist i j)
    (hci : tilePos b q m i ∉ tileSquare b q rc) (hcj : tilePos b q m j ∉ tileSquare b q rc) :
    masked_Mask b q m rc Q (shell b q m i (2 * R) (4 * R) \ shell b q m i (3 * R) (4 * R))
      (shell b q m i (3 * R) (4 * R)) i j := by
  refine ⟨?_, ?_, Finset.sdiff_disjoint, ?_, hci, hcj⟩
  · refine Finset.disjoint_left.2 fun c h1 h2 => ?_
    have h3 := (masked_shell_mem.1 (hQ h1)).2
    have h4 := (masked_shell_mem.1 (Finset.mem_sdiff.1 h2).1).1
    linarith
  · refine Finset.disjoint_left.2 fun c h1 h2 => ?_
    have h3 := (masked_shell_mem.1 (hQ h1)).2
    have h4 := (masked_shell_mem.1 h2).1
    linarith
  · rintro rfl
    rw [masked_unitDist_self] at hij
    exact hij.false

private theorem masked_mask_union (hR : 0 < R) :
    shell b q m i (2 * R) (4 * R) \ shell b q m i (3 * R) (4 * R) ∪ shell b q m i (3 * R) (4 * R) =
      shell b q m i (2 * R) (4 * R) := by
  refine Finset.sdiff_union_of_subset fun c hc => ?_
  have h := masked_shell_mem.1 hc
  exact masked_shell_mem.2 ⟨by linarith [h.1], h.2⟩

private theorem masked_mask_inner {c : Site m}
    (hc : c ∈ shell b q m i (2 * R) (4 * R) \ shell b q m i (3 * R) (4 * R)) :
    unitDist i (centreSite b q m c) < 3 * R := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hc
  by_contra h
  exact h2 (masked_shell_mem.2 ⟨not_lt.1 h, (masked_shell_mem.1 h1).2⟩)

private theorem masked_mask_near (hR : 0 < R) {Q : Finset (Site m)} (hQ : Q ⊆ shell b q m i 0 R)
    {x : Site (b * m * q)} (hx : x ∈ insert i (centresOf b q m Q)) : unitDist i x ≤ R := by
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rw [masked_unitDist_self]; exact hR.le
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact (masked_shell_mem.1 (hQ hc)).2

private theorem masked_mask_far (hij : 2 * R ≤ unitDist i j)
    {y : Site (b * m * q)} (hy : y ∈ insert j (centresOf b q m (shell b q m i (2 * R) (4 * R)))) :
    2 * R ≤ unitDist i y := by
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hij
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    exact (masked_shell_mem.1 hc).1

/-- The number of the sites that can carry a strength. -/
private theorem masked_chan_card (γ : ℝ) :
    ((masked_Chan b q m (probeStr γ {i, j})).card : ℝ) ≤ (m : ℝ) ^ 2 + 2 := by
  classical
  have h1 : masked_Chan b q m (probeStr γ {i, j}) ⊆
      Finset.univ.image (centreSite b q m) ∪ {i, j} := fun x hx => by
    unfold masked_Chan at hx
    rcases (Finset.mem_filter.1 hx).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2
        ⟨_, Finset.mem_univ _, ((masked_centre_iff x).1 h).symm⟩)
    · refine Finset.mem_union_right _ ?_
      by_contra h2
      exact h (by unfold probeStr; exact ite_eq_right h2)
  have h2 : (masked_Chan b q m (probeStr γ {i, j})).card ≤ m ^ 2 + 2 := by
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_))
    · refine Finset.card_image_le.trans ?_
      have : Fintype.card (Site m) = m ^ 2 := by simp [Site, ZMod.card, sq]
      rw [Finset.card_univ, this]
    · exact Finset.card_le_two
  exact_mod_cast h2

end Geometry

section Numbers

/-- The additive errors of one mask in powers of the side (§59.1). -/
private theorem masked_errors {N B D S Cm ϑ ε G er te : ℝ} (hN : 200 ≤ N) (hB : 1 ≤ B) (hS : 0 ≤ S)
    (hSN : S ≤ N) (hCm : 0 ≤ Cm) (hCN : Cm ≤ N) (hϑ : 0 < ϑ) (hϑN : 32 / ϑ ≤ N) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hG : 0 ≤ G) (hG2 : G ≤ 2) (hD : 200 * B + 20 < D) (her0 : 0 ≤ er) (hte0 : 0 ≤ te)
    (her : er ≤ 12 * N ^ 4 * N ^ (-D)) (hte : te ≤ 5 * N ^ 4 * N ^ (-(1000 * B))) :
    (32 / ϑ * ((N ^ (-(4 * B + 4))) ^ 2)⁻¹ + 4 * G) * N ^ (-(1000 * B)) +
        masked_StepErr G S Cm ε ((N ^ (-(4 * B + 4))) ^ 2)⁻¹ (N ^ (-(9000 * B))) er te ≤
      N ^ (-(4 * B + 5)) ∧ S * er + te ≤ N ^ (-1 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hmono : ∀ {a c : ℝ}, a ≤ c → N ^ a ≤ N ^ c := fun h => Real.rpow_le_rpow_of_exponent_le hN1 h
  have hN4 : N ^ 4 = N ^ (4 : ℝ) := by norm_cast
  have hY : ((N ^ (-(4 * B + 4))) ^ 2)⁻¹ = N ^ (8 * B + 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    congr 1; push_cast; ring
  rw [hY]
  set Y := N ^ (8 * B + 8) with hYd
  set E₂ := N ^ (-(1000 * B)) with hE₂
  set E₁ := N ^ (-(9000 * B)) with hE₁
  set w := N ^ (-(200 * B + 14)) with hw
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hN0 _
  have hE₂0 : 0 < E₂ := Real.rpow_pos_of_pos hN0 _
  have hE₁0 : 0 < E₁ := Real.rpow_pos_of_pos hN0 _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hN0 _
  have f1 : N * Y * E₂ ≤ w := by
    have : N * Y * E₂ = N ^ (1 + (8 * B + 8) + -(1000 * B)) := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    rw [this]; exact hmono (by linarith)
  have f2 : E₂ ≤ w := hmono (by linarith)
  have f3 : N * N * Y * E₁ ≤ w := by
    have : N * N * Y * E₁ = N ^ (1 + 1 + (8 * B + 8) + -(9000 * B)) := by
      rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    rw [this]; exact hmono (by linarith)
  have f4 : Y * E₁ ≤ w := by
    have : Y * E₁ = N ^ ((8 * B + 8) + -(9000 * B)) := by rw [Real.rpow_add hN0]
    rw [this]; exact hmono (by linarith)
  have f5 : te ≤ 5 * w := by
    have : N ^ 4 * E₂ ≤ w := by
      rw [hN4, hE₂, ← Real.rpow_add hN0]; exact hmono (by linarith)
    linarith
  have f6 : N * (N * er) ≤ 12 * w := by
    have h1 : N * (N * (N ^ 4 * N ^ (-D))) ≤ w := by
      have : N * (N * (N ^ 4 * N ^ (-D))) = N ^ (1 + (1 + (4 + -D))) := by
        rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one, hN4]
      rw [this]; exact hmono (by linarith)
    have h2 : N * (N * er) ≤ N * (N * (12 * N ^ 4 * N ^ (-D))) := by gcongr
    linarith
  have f7 : S * er ≤ N * er := by gcongr
  have f8 : N * er ≤ 12 * w := by nlinarith [mul_nonneg hN0.le her0]
  have f9 : S * er ≤ 12 * w := f7.trans f8
  have f0 : 0 ≤ S * er := mul_nonneg hS her0
  have f10 : S * (S * er) ≤ 12 * w := (mul_le_mul hSN f7 f0 hN0.le).trans f6
  have g1 : (6 + 8 * S * Cm) * Y * E₁ ≤ 14 * w := by
    have : S * Cm ≤ N * N := by gcongr
    have : S * Cm * (Y * E₁) ≤ N * N * (Y * E₁) := by gcongr
    nlinarith
  have g2 : masked_StepErr G S Cm ε Y E₁ er te ≤ 180 * w := by
    unfold masked_StepErr
    have h1 : G * ((6 + 8 * S * Cm) * Y * E₁ + te + S * er) ≤ 2 * (14 * w + 5 * w + 12 * w) := by
      gcongr
    have h2 : 4 * ε * (G * (S * er)) ≤ 4 * 1 * (2 * (S * er)) := by gcongr
    have h3 : S * (4 * ε * (G * (S * er)) + er) ≤ S * (4 * 1 * (2 * (S * er)) + er) := by gcongr
    nlinarith
  have g3 : (32 / ϑ * Y + 4 * G) * E₂ ≤ 9 * w := by
    have h1 : 32 / ϑ * Y * E₂ ≤ N * Y * E₂ := by gcongr
    have h2 : G * E₂ ≤ 2 * E₂ := by gcongr
    nlinarith
  have g4 : N * w ≤ N ^ (-(4 * B + 5)) := by
    have : N * w = N ^ (1 + -(200 * B + 14)) := by rw [Real.rpow_add hN0, Real.rpow_one]
    rw [this]; exact hmono (by linarith)
  have g5 : N ^ (-(4 * B + 5)) ≤ N ^ (-1 : ℝ) := hmono (by linarith)
  constructor <;> nlinarith

end Numbers

/-! ### One mask from the inputs -/

section Recur

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ D : ℝ} {i j : Site (b * m * q)} {B₀ ε₀ K T S γ : ℝ}

/-- The size of the additive rates of a pass (§59.1.1). -/
private theorem masked_sizes (hp : 0 < s.p) (hA : 4 * s.p ≤ A)
    (hN : 200 ≤ ((b * m : ℕ) : ℝ))
    (hS : Real.exp (-S) ≤ ((b * m : ℕ) : ℝ) ^ (-(1000 * B₀))) :
    masked_Err (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) (((b * m : ℕ) : ℝ) ^ (-D)) ≤
      12 * ((b * m : ℕ) : ℝ) ^ 4 * ((b * m : ℕ) : ℝ) ^ (-D) ∧
    masked_Term s A (Real.exp (-S)) (probeStr γ {i, j}) (Finset.univ : Finset (Site m)) S ≤
      5 * ((b * m : ℕ) : ℝ) ^ 4 * ((b * m : ℕ) : ℝ) ^ (-(1000 * B₀)) := by
  have hmN : (m : ℝ) ≤ ((b * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left m (Nat.pos_of_neZero b)
  set N := ((b * m : ℕ) : ℝ) with hNd
  have hm2 : (m : ℝ) ^ 2 ≤ N ^ 2 := by gcongr
  have hc : ((Finset.univ : Finset (Site m)).card : ℝ) ≤ N ^ 2 := by
    refine le_trans (le_of_eq ?_) hm2
    rw [Finset.card_univ]; simp [Site, ZMod.card, sq]
  have hch : ((masked_Chan b q m (probeStr γ {i, j})).card : ℝ) ≤ 3 * N ^ 2 := by
    have := masked_chan_card (b := b) (q := q) (m := m) (i := i) (j := j) γ
    nlinarith
  have hD0 : 0 ≤ N ^ (-D) := by positivity
  have hE0 : 0 ≤ N ^ (-(1000 * B₀)) := by positivity
  constructor
  · unfold masked_Err
    calc _ ≤ 4 * (N ^ 2 * (3 * N ^ 2 * N ^ (-D))) := by gcongr
      _ = _ := by ring
  · unfold masked_Term
    have hA0 : 0 < A := by linarith
    have h1 : s.p / A ≤ 1 / 4 := by rw [div_le_iff₀ hA0]; linarith
    have h2 : 0 ≤ s.p / A := by positivity
    calc _ = 3 * (masked_Chan b q m (probeStr γ {i, j})).card * (s.p / A) *
          ((Finset.univ : Finset (Site m)).card * (Real.exp (-S) + Real.exp (-S))) := by ring
      _ ≤ 3 * (3 * N ^ 2) * (1 / 4) * (N ^ 2 * (N ^ (-(1000 * B₀)) + N ^ (-(1000 * B₀)))) := by
          gcongr
      _ = 9 / 2 * (N ^ 4 * N ^ (-(1000 * B₀))) := by ring
      _ ≤ 5 * (N ^ 4 * N ^ (-(1000 * B₀))) := by
          have : 0 ≤ N ^ 4 * N ^ (-(1000 * B₀)) := by positivity
          linarith
      _ = _ := by ring

/-- The numerical conditions of the feedback argument at one side. -/
structure masked_Num (N B₀ ε₀ D K S Cm C ϑ d : ℝ) : Prop where
  /-- The side is large. -/
  side : 200 ≤ N
  /-- The tolerance dominates the inverse side. -/
  tol : 31 ≤ ε₀ * N
  /-- The exponent of the target bound. -/
  expo : 1 ≤ B₀
  /-- The error exponent of the incident average. -/
  err : 200 * B₀ + 20 < D
  /-- The pass length is nonnegative. -/
  pass₀ : 0 ≤ S
  /-- The pass length is at most the side. -/
  pass₁ : S ≤ N
  /-- The mean update coefficient is at most the side. -/
  mean₁ : Cm ≤ N
  /-- The threshold is positive. -/
  thr₀ : 0 < ϑ
  /-- The threshold is large compared with the inverse side. -/
  thr₁ : 32 / ϑ ≤ N
  /-- The scale is at least one. -/
  scale : 1 ≤ K
  /-- The factor of the incident average is small compared with the inverse pass length. -/
  factor : 8 * K ^ (-401 : ℝ) * S ≤ 1
  /-- The residual fraction is small. -/
  res : Real.exp (-S) ≤ N ^ (-(1000 * B₀))
  /-- The coefficient of one mask. -/
  coef : C * (ϑ ^ (1 / 8 : ℝ) + (8 * K ^ (-401 : ℝ) * S + 1040 * ε₀ / ϑ)) ≤ d

/-- One mask (59.4) [eq:C36]. -/
private theorem masked_recur {C ϑ d : ℝ} (hC0 : 0 < C) (hC : masked_DiskBound C) (hγ : 0 < γ)
    (hn : masked_Num ((b * m : ℕ) : ℝ) B₀ ε₀ D K S Cm C ϑ d)
    (h : masked_Ctx (m := m) χ s A (Real.exp (-S)) t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hξ : 0 < ξ) (hA : 4 * s.p ≤ A) (hT : 0 ≤ T)
    (hε₀ : 0 < ε₀) (hci : tilePos b q m i ∉ tileSquare b q s.rc)
    (hcj : tilePos b q m j ∉ tileSquare b q s.rc) (hij : ((b * m : ℕ) : ℝ) / 20 ≤ unitDist i j)
    (hF : FeedbackInputs χ s A (Real.exp (-S)) t ν m n B₀ ε₀ ξ D K T S γ i j)
    {Q : Finset (Site m)} {R : ℝ} (hbR : (b : ℝ) ≤ R) (hR1 : ((b * m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ R)
    (hR2 : R ≤ ((b * m : ℕ) : ℝ) / 10 ^ 4) (hQ : Q ⊆ shell b q m i 0 R) :
    ∫ ω, masked_Phi (masked_Probe s (Real.exp (-S)) t (probeStr γ {i, j}) j Q T ω)
        ∂fullLaw χ s A (Real.exp (-S)) t ν m n ≤
      d * ∫ ω, masked_Phi (masked_Probe s (Real.exp (-S)) t (probeStr γ {i, j}) j
        (Q ∪ shell b q m i (2 * R) (4 * R)) T ω) ∂fullLaw χ s A (Real.exp (-S)) t ν m n +
      2 * C * ((b * m : ℕ) : ℝ) ^ (-(B₀ + 1)) := by
  obtain ⟨her, hte⟩ := masked_sizes (b := b) (q := q) (m := m) (s := s) (A := A) (i := i) (j := j)
    (γ := γ) (D := D) h.p_pos hA hn.side hn.res
  set N := ((b * m : ℕ) : ℝ) with hNd
  set τ := Real.exp (-S) with hτ
  set ε := K ^ (-401 : ℝ) with hε
  set er := 12 * N ^ 4 * N ^ (-D) with herd
  set te := 5 * N ^ 4 * N ^ (-(1000 * B₀)) with hted
  set G := Real.exp (4 * ε * S) with hGd
  have hN := hn.side
  have hN0 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith [hn.scale]
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hR : 0 < R := hb.trans_le hbR
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn.scale (by norm_num)
  have hS := hn.pass₀
  have hf := hn.factor
  have hϑ := hn.thr₀
  have hG0 : 0 < G := Real.exp_pos _
  have hG2 : G ≤ 2 := by
    have h1 : G ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have her0 : 0 ≤ er := by positivity
  have hte0 : 0 ≤ te := by positivity
  have hCm : 0 ≤ Cm := (norm_nonneg _).trans (h.mean 0)
  obtain ⟨hE1, hE2⟩ := masked_errors hN hn.expo hS hn.pass₁ hCm hn.mean₁ hϑ hn.thr₁ hε0 hε1 hG0.le
    hG2 hn.err her0 hte0 le_rfl le_rfl
  have hij0 : 0 < unitDist i j := lt_of_lt_of_le (by positivity) hij
  have hij2 : 2 * R ≤ unitDist i j := by
    refine le_trans ?_ hij
    have : 2 * R ≤ 2 * (N / 10 ^ 4) := by linarith
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hM := masked_mask_geom (rc := s.rc) hR hQ hij0 hci hcj
  have hU := masked_mask_union (i := i) hR
  have hδ : 0 ≤ N ^ (-D) := by positivity
  have hcut := masked_cut_start (n := n) hγ h ht hF.incident hξ hε0 hδ hM.ne hci hcj hbR
    (K := Q ∪ shell b q m i (2 * R) (4 * R)) (X := insert i (centresOf b q m Q))
    (Y := insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))))
    (fun x hx => masked_mask_near hR hQ hx) (fun y hy => masked_mask_far hij2 hy)
    hS hT hε₀.le her hte hF.energy hF.probes
  have hc₀ : (Real.exp (4 * ε * S) * (128 * ε₀ + 30 * N ^ (-1 : ℝ) + S * er) + te) / 2 ≤
      130 * ε₀ := by
    have h1 : N ^ (-1 : ℝ) ≤ ε₀ / 31 := by
      rw [Real.rpow_neg_one, inv_le_comm₀ hN0 (by positivity), inv_div, div_le_iff₀ hε₀]
      linarith [hn.tol]
    have h2 : 0 ≤ S * er := mul_nonneg hS her0
    have h3 : 0 ≤ N ^ (-1 : ℝ) := by positivity
    have h4 : G * (128 * ε₀ + 30 * N ^ (-1 : ℝ) + S * er) ≤
        2 * (128 * ε₀ + 30 * N ^ (-1 : ℝ) + S * er) := by gcongr
    rw [← hGd]
    linarith
  have hout : ∀ u ∈ Set.Icc 0 S, _ := fun u hu => hF.outer Q R hR1 hR2 hQ u hu
  have hcop := hF.copies Q R hR1 hR2 hQ
  have hx₀ : 0 < N ^ (-(4 * B₀ + 4)) := by positivity
  have hx₁ : N ^ (-(4 * B₀ + 4)) ≤ 1 / 2 := by
    have h1 : N ^ (-(4 * B₀ + 4)) ≤ N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hn.expo])
    refine h1.trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hmain := masked_step_phi (n := n) (r := 3 * R) hC hγ h ht hp' hF.incident hξ hε0 hδ hM
    (fun c hc => masked_mask_inner hc)
    (fun c hc => not_lt.2 (masked_shell_mem.1 hc).1) hϑ (T := T) (e := N ^ (-(9000 * B₀)))
    (e₂ := N ^ (-(1000 * B₀))) (c₀ := 130 * ε₀) hS hT (by positivity) (by positivity)
    (by positivity) hx₀ hx₁ her0 hte0 her hte (by rw [hU]; exact hout) rfl
    (by rw [hU]; exact hcut.trans hc₀) (by rw [hU]; exact hcop)
  rw [hU] at hmain
  rw [← hGd] at hmain
  have hP := masked_probe_facts (n := n) (j := j) h (Q ∪ shell b q m i (2 * R) (4 * R)) T
  set W := ∫ ω, masked_Phi (masked_Probe s τ t (probeStr γ {i, j}) j
        (Q ∪ shell b q m i (2 * R) (4 * R)) T ω) ∂fullLaw χ s A τ t ν m n with hW
  have hW0 : 0 ≤ W := integral_nonneg fun ω => (masked_phi_mem (hP.2 ω)).1
  refine hmain.trans ?_
  have k1 : 4 * ε * S * G + 4 * G * (130 * ε₀) / ϑ ≤ 8 * ε * S + 1040 * ε₀ / ϑ := by
    have a1 : 4 * ε * S * G ≤ 4 * ε * S * 2 := by gcongr
    have a2 : 4 * G * (130 * ε₀) / ϑ ≤ 4 * 2 * (130 * ε₀) / ϑ := by gcongr
    have a3 : 4 * 2 * (130 * ε₀) / ϑ = 1040 * ε₀ / ϑ := by ring
    linarith
  have k2 : (N ^ (-(4 * B₀ + 4))) ^ (1 / 4 : ℝ) = N ^ (-(B₀ + 1)) := by
    rw [← Real.rpow_mul hN0.le]; congr 1; ring
  have k3 : (N ^ (-(4 * B₀ + 4))) ^ (-(3 : ℝ) / 4) = N ^ (3 * B₀ + 3) := by
    rw [← Real.rpow_mul hN0.le]; congr 1; ring
  rw [k2, k3]
  have k4 : N ^ (3 * B₀ + 3) * ((32 / ϑ * ((N ^ (-(4 * B₀ + 4))) ^ 2)⁻¹ + 4 * G) *
      N ^ (-(1000 * B₀)) + masked_StepErr G S Cm ε ((N ^ (-(4 * B₀ + 4))) ^ 2)⁻¹
        (N ^ (-(9000 * B₀))) er te) ≤ N ^ (-(B₀ + 1)) := by
    calc _ ≤ N ^ (3 * B₀ + 3) * N ^ (-(4 * B₀ + 5)) := by gcongr
      _ = N ^ (3 * B₀ + 3 + -(4 * B₀ + 5)) := (Real.rpow_add hN0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have k5 : (ϑ ^ (1 / 8 : ℝ) + (4 * ε * S * G + 4 * G * (130 * ε₀) / ϑ)) * W ≤
      (ϑ ^ (1 / 8 : ℝ) + (8 * ε * S + 1040 * ε₀ / ϑ)) * W := by gcongr
  have k6 := mul_le_mul_of_nonneg_right hn.coef hW0
  have k7 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k5 (le_refl (N ^ (-(B₀ + 1))))) k4)
      hC0.le
  refine k7.trans ?_
  rw [mul_assoc] at k6
  linarith

end Recur

/-! ### The iteration over the masks (59.5) [eq:C37] -/

section Iterate

private theorem masked_iterate {a : ℕ → ℝ} {d e : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2) (he : 0 ≤ e)
    {M : ℕ}
    (h : ∀ k < M, a k ≤ d * a (k + 1) + e) : a 0 ≤ d ^ M * a M + 2 * e := by
  have h1 : ∀ k ≤ M, a 0 ≤ d ^ k * a k + 2 * e * (1 - d ^ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := ih (by omega)
      have h3 := mul_le_mul_of_nonneg_left (h k (by omega)) (pow_nonneg hd k)
      have h4 : d ^ k * d ≤ d ^ k * (1 / 2) := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd k)
      have h5 := mul_le_mul_of_nonneg_left h4 he
      rw [pow_succ]
      nlinarith
  have h2 := h1 M le_rfl
  have h3 : 0 ≤ e * d ^ M := mul_nonneg he (pow_nonneg hd M)
  linarith

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A : ℝ}
  {t : Tile b q} {ν : Measure ℝ} {Cm ξ D : ℝ} {i j : Site (b * m * q)} {B₀ ε₀ K T S γ : ℝ}

/-- The kept contacts after `k` masks, whose radii grow by factors of ten (§59.1). -/
def masked_Stages (b q m : ℕ) [NeZero m] (i : Site (b * m * q)) (R : ℝ) : ℕ → Finset (Site m)
  | 0 => ∅
  | k + 1 => masked_Stages b q m i R k ∪ shell b q m i (2 * (10 ^ k * R)) (4 * (10 ^ k * R))

private theorem masked_stages_sub {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    masked_Stages b q m i R k ⊆ shell b q m i 0 (10 ^ k * R) := by
  have hpos : ∀ k : ℕ, 0 ≤ (10 : ℝ) ^ k * R := fun k => by positivity
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    have hk := hpos k
    have h1 : (10 : ℝ) ^ (k + 1) * R = 10 * (10 ^ k * R) := by ring
    refine Finset.union_subset (fun c hc => ?_) fun c hc => ?_
    · have h2 := masked_shell_mem.1 (ih hc)
      exact masked_shell_mem.2 ⟨h2.1, by rw [h1]; linarith [h2.2]⟩
    · have h2 := masked_shell_mem.1 hc
      exact masked_shell_mem.2 ⟨by linarith [h2.1], by rw [h1]; linarith [h2.2]⟩

/-- The number of masks (§59.1), (59.5) [eq:C37]. -/
private theorem masked_stage_count {N : ℝ} (hN : (10 : ℝ) ^ 24 ≤ N) : ∃ M : ℕ,
    N ^ (1 / 2 : ℝ) ≤ (10 : ℝ) ^ M ∧ ∀ k < M, (10 : ℝ) ^ k * N ^ (1 / 3 : ℝ) ≤ N / 10 ^ 4 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hx : 0 < N ^ (1 / 2 : ℝ) := by positivity
  classical
  have hex : ∃ M : ℕ, N ^ (1 / 2 : ℝ) ≤ (10 : ℝ) ^ M :=
    (pow_unbounded_of_one_lt _ (by norm_num)).imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => ?_⟩
  · have h1 : (10 : ℝ) ^ k < N ^ (1 / 2 : ℝ) := not_le.1 (Nat.find_min hex hk)
    have h2 : (10 : ℝ) ^ 4 ≤ N ^ (1 / 6 : ℝ) := by
      calc (10 : ℝ) ^ 4 = ((10 : ℝ) ^ 24) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hN (by norm_num)
    have h3 : N ^ (1 / 2 : ℝ) * N ^ (1 / 3 : ℝ) * N ^ (1 / 6 : ℝ) = N := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ N ^ (1 / 2 : ℝ) * N ^ (1 / 3 : ℝ) * N ^ (1 / 6 : ℝ) := by gcongr
      _ = N := h3

private theorem masked_probe_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (hs : Sᵀ = S) {i j : ι} (hij : i ≠ j) :
    ‖S i j‖ ^ (1 / 2 : ℝ) ≤ masked_Phi (S j j) := by
  have h1 := masked_row_sum hS j
  have h2 : ‖S j i‖ ^ 2 + ‖S j j‖ ^ 2 ≤ 1 := by
    rw [← h1, ← Finset.sum_pair (f := fun x => ‖S j x‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h3 : S j i = S i j := by
    have := congrFun (congrFun hs i) j
    rwa [Matrix.transpose_apply] at this
  rw [h3] at h2
  unfold masked_Phi
  rw [Complex.normSq_eq_norm_sq]
  calc ‖S i j‖ ^ (1 / 2 : ℝ) = (‖S i j‖ ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)

/-- With all contacts completed the state does not depend on the times. -/
private theorem masked_state_empty (τ : ℝ) (spec : Site (b * m * q) → ℝ) (θ θ' : Site m → ℝ)
    (ω : Site m → FullSample t n) : maskState s τ t spec ∅ θ ω = maskState s τ t spec ∅ θ' ω := by
  have h1 : ∀ θ : Site m → ℝ, (fun c => fullShift (decide (c ∈ (∅ : Finset (Site m)))) (θ c) (ω c))
      =
      fun c => if (ω c).1.1 = 1 then ∑ k, (ω c).2.2 k else 0 := fun θ => by
    funext c; simp [fullShift]
  have h2 : ∀ θ : Site m → ℝ, (fun c => fullStr s τ (decide (c ∈ (∅ : Finset (Site m)))) (θ c)
      (ω c)) = fun c => if (ω c).1.1 = 1 then 0 else if (ω c).1.1 = 2 then s.σ' else 0 := fun θ =>
        by
    funext c; simp [fullStr]
  unfold maskState
  rw [h1 θ, h1 θ', h2 θ, h2 θ']

/-- (59.5) [eq:C37] under the numerical conditions. -/
private theorem masked_feedback_num {C ϑ : ℝ} (hC0 : 0 < C) (hC : masked_DiskBound C) (hγ : 0 < γ)
    (hn : masked_Num ((b * m : ℕ) : ℝ) B₀ ε₀ D K S Cm C ϑ ((10 : ℝ) ^ (-(2 * (B₀ + 2)))))
    (hN : (10 : ℝ) ^ 24 ≤ ((b * m : ℕ) : ℝ))
    (h : masked_Ctx (m := m) χ s A (Real.exp (-S)) t ν n (probeStr γ {i, j}) Cm)
    (ht : t.IsTileLaw s) (hp' : s.p' = 0) (hξ : 0 < ξ) (hA : 4 * s.p ≤ A) (hT : 0 ≤ T)
    (hε₀ : 0 < ε₀) (hci : tilePos b q m i ∉ tileSquare b q s.rc)
    (hcj : tilePos b q m j ∉ tileSquare b q s.rc) (hij : ((b * m : ℕ) : ℝ) / 20 ≤ unitDist i j)
    (hb : (b : ℝ) ≤ ((b * m : ℕ) : ℝ) ^ (1 / 4 : ℝ))
    (hF : FeedbackInputs χ s A (Real.exp (-S)) t ν m n B₀ ε₀ ξ D K T S γ i j) :
    ∫ ω, ‖maskState s (Real.exp (-S)) t (probeStr γ {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
        ∂fullLaw χ s A (Real.exp (-S)) t ν m n ≤
      (4 * C + 1) * ((b * m : ℕ) : ℝ) ^ (-(B₀ + 1)) := by
  have hpr := masked_full_prob (m := m) (s := s) (A := A) (τ := Real.exp (-S)) (t := t) (ν := ν)
    (n := n) h.cut h.prob
  set N := ((b * m : ℕ) : ℝ) with hNd
  set τ := Real.exp (-S) with hτ
  set d := (10 : ℝ) ^ (-(2 * (B₀ + 2))) with hd
  have hN0 : 0 < N := by linarith [hn.side]
  have hN1 : 1 ≤ N := by linarith [hn.side]
  have hB := hn.expo
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / 2 := by
    have h1 : d ≤ (10 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h1
    linarith
  have hbR : (b : ℝ) ≤ N ^ (1 / 3 : ℝ) :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hR0 : 0 < N ^ (1 / 3 : ℝ) := by positivity
  obtain ⟨M, hM1, hM2⟩ := masked_stage_count hN
  set W : Finset (Site m) → ℝ := fun Q => ∫ ω, masked_Phi (masked_Probe s τ t (probeStr γ {i, j}) j
    Q T ω) ∂fullLaw χ s A τ t ν m n with hW
  have h0 : ∀ (Q : Finset (Site m)) (R : ℝ), (b : ℝ) ≤ R → N ^ (1 / 3 : ℝ) ≤ R → R ≤ N / 10 ^ 4 →
      Q ⊆ shell b q m i 0 R → W Q ≤ d * W (Q ∪ shell b q m i (2 * R) (4 * R)) +
        2 * C * N ^ (-(B₀ + 1)) := fun Q R r1 r2 r3 r4 =>
    masked_recur hC0 hC hγ hn h ht hp' hξ hA hT hε₀ hci hcj hij hF r1 r2 r3 r4
  have h1 : ∀ k < M, (fun k => W (masked_Stages b q m i (N ^ (1 / 3 : ℝ)) k)) k ≤
      d * (fun k => W (masked_Stages b q m i (N ^ (1 / 3 : ℝ)) k)) (k + 1) +
        2 * C * N ^ (-(B₀ + 1)) := fun k hk => by
    have hk1 : N ^ (1 / 3 : ℝ) ≤ 10 ^ k * N ^ (1 / 3 : ℝ) :=
      le_mul_of_one_le_left hR0.le (one_le_pow₀ (by norm_num))
    exact h0 _ _ (hbR.trans hk1) hk1 (hM2 k hk) (masked_stages_sub hR0.le k)
  have h2 := masked_iterate hd0.le hd1 (by positivity) h1
  have he0 : masked_Stages b q m i (N ^ (1 / 3 : ℝ)) 0 = ∅ := by rw [masked_Stages]
  rw [he0] at h2
  set K' := masked_Stages b q m i (N ^ (1 / 3 : ℝ)) M
  have hfact := fun K' => masked_probe_facts (n := n) (j := j) h K' T
  have hle : ∀ K', Integrable (fun ω => masked_Phi (masked_Probe s τ t (probeStr γ {i, j}) j K' T
      ω))
      (fullLaw χ s A τ t ν m n) := fun K' =>
    masked_integrable (C := 1) (masked_meas_phi.comp (hfact K').1) fun ω => by
      have := masked_phi_mem ((hfact K').2 ω)
      rw [abs_of_nonneg this.1]; exact this.2
  have h3 : W K' ≤ 1 := by
    have h4 := integral_mono (hle K')
      (integrable_const 1) fun ω => (masked_phi_mem ((hfact _).2 ω)).2
    simpa using h4
  have h4 : d ^ M ≤ N ^ (-(B₀ + 1)) := by
    have h5 : d ^ M = ((10 : ℝ) ^ M) ^ (-(2 * (B₀ + 2))) := by
      rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm]
    have h6 : N ^ (-(B₀ + 2)) = (N ^ (1 / 2 : ℝ)) ^ (-(2 * (B₀ + 2))) := by
      rw [← Real.rpow_mul hN0.le]; congr 1; ring
    rw [h5]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hM1 (by linarith)).trans ?_
    rw [← h6]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h5 : W ∅ ≤ (4 * C + 1) * N ^ (-(B₀ + 1)) := by
    have h6 : d ^ M * W K' ≤ d ^ M * 1 := by gcongr
    linarith
  refine le_trans ?_ h5
  have hne : i ≠ j := by
    rintro rfl
    rw [masked_unitDist_self] at hij
    linarith
  have hpt : ∀ ω : Site m → FullSample t n, ‖maskState s τ t (probeStr γ {i, j}) ∅ (fun _ => 0) ω
      i j‖ ^ (1 / 2 : ℝ) ≤ masked_Phi (masked_Probe s τ t (probeStr γ {i, j}) j ∅ T ω) := fun ω =>
        by
    unfold masked_Probe
    rw [masked_state_empty τ _ (fun _ => 0) (fun _ => T) ω, masked_state_eq]
    obtain ⟨u1, u2⟩ := masked_ctx_unitary h (dsp := 0) (∅ : Finset (Site m))ᶜ
      (masked_Set (fun _ => T) fun a => (ω a.1).2.1 a.2) (masked_Part ω)
    exact masked_probe_le u1 u2 hne
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) (hle ∅) (ae_of_all _ hpt)

end Iterate

/-! ### The feedback bound -/

/-- The choice of the constants of the feedback argument (§59.1). -/
private theorem masked_constants {B₀ C Cm : ℝ} (hB : 1 ≤ B₀) (hC : 0 < C) (CT CN Cs D : ℝ)
    (hCT : 1 ≤ CT) (hCN : 100 * (4 + CT) ≤ CN) (hD : 200 * B₀ + 20 < D) :
    let d := (10 : ℝ) ^ (-(2 * (B₀ + 2)))
    let ϑ := (d / (4 * C)) ^ (8 : ℕ)
    let ε₀ := ϑ * d / (4160 * C)
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ N S : ℝ, Real.exp (CN * K) ≤ N →
      1000 * B₀ * (CT * K + Real.log (10 * N ^ 2)) ≤ S → S ≤ Cs * K →
        masked_Num N B₀ ε₀ D K S Cm C ϑ d ∧ (10 : ℝ) ^ 24 ≤ N ∧ 0 < S ∧ 0 ≤ CT * K := by
  intro d ϑ ε₀
  have hd : 0 < d := by positivity
  have hϑ : 0 < ϑ := by positivity
  have hε : 0 < ε₀ := by positivity
  set c₁ := d / (4 * C) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨10 ^ 24 + 31 / ε₀ + |Cm| + 32 / ϑ + 8 * |Cs| + 8 * |Cs| / c₁, fun K hK N S hN hS hS' =>
      ?_⟩
  have p1 : 0 < 31 / ε₀ := by positivity
  have p2 := abs_nonneg Cm
  have p3 : 0 < 32 / ϑ := by positivity
  have p4 := abs_nonneg Cs
  have p5 : 0 ≤ 8 * |Cs| / c₁ := by positivity
  have hK1 : (10 : ℝ) ^ 24 ≤ K := by linarith
  have hK0 : 1 ≤ K := by linarith [show (1 : ℝ) ≤ 10 ^ 24 by norm_num]
  have hK00 : 0 < K := by linarith
  have hNK : K ^ 2 ≤ N := by
    refine le_trans ?_ hN
    have h1 : K ≤ CN * K / 2 := by nlinarith
    have h2 := Real.quadratic_le_exp_of_nonneg (x := CN * K) (by nlinarith)
    have h3 : K ^ 2 ≤ (CN * K / 2) ^ 2 := by gcongr
    nlinarith
  have hNK1 : K ≤ N := by nlinarith
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlog : Real.log N ≤ Real.log (10 * N ^ 2) :=
    Real.log_le_log hN0 (by nlinarith)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hCTK : 1 ≤ CT * K := by nlinarith
  have hS1 : 1000 * B₀ * Real.log N ≤ S := by
    refine le_trans ?_ hS
    gcongr
    linarith
  have hS0 : 0 < S := by
    refine lt_of_lt_of_le ?_ hS
    have : 0 < CT * K + Real.log (10 * N ^ 2) := by linarith
    positivity
  have hSa : S ≤ |Cs| * K := hS'.trans (by gcongr; exact le_abs_self _)
  have hf : K ^ (-401 : ℝ) * S ≤ |Cs| / K := by
    have h1 : K ^ (-401 : ℝ) ≤ K ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK0 (by norm_num)
    have h2 : K ^ (-2 : ℝ) * (|Cs| * K) = |Cs| / K := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hK00.le, Real.rpow_natCast]
      field_simp
    rw [← h2]
    gcongr
  have hf1 : |Cs| / K ≤ 1 / 8 := by
    rw [div_le_iff₀ hK00]; linarith
  have hf2 : |Cs| / K ≤ c₁ / 8 := by
    rw [div_le_iff₀ hK00]
    have h1 : 8 * |Cs| / c₁ ≤ K := by linarith
    rw [div_le_iff₀ hc₁0] at h1
    linarith
  refine ⟨⟨?_, ?_, hB, hD, hS0.le, ?_, ?_, hϑ, by linarith, hK0, by linarith, ?_, ?_⟩, by linarith,
    hS0, by linarith⟩
  · linarith [show (200 : ℝ) ≤ 10 ^ 24 by norm_num]
  · have h1 : 31 / ε₀ ≤ N := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  · refine hSa.trans (le_trans ?_ hNK)
    rw [sq]
    gcongr
    linarith
  · linarith [le_abs_self Cm]
  · rw [← Real.exp_log hN0, ← Real.exp_mul, Real.exp_le_exp]
    linarith
  · have h1 : ϑ ^ (1 / 8 : ℝ) = c₁ := by
      show (c₁ ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = c₁
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc₁0.le]; norm_num
    have h2 : 1040 * ε₀ / ϑ = c₁ := by
      show 1040 * (ϑ * d / (4160 * C)) / ϑ = c₁
      rw [hc₁]; field_simp; norm_num
    rw [h1, h2]
    have h3 : C * c₁ = d / 4 := by rw [hc₁]; field_simp
    have h4 : c₁ + (8 * K ^ (-401 : ℝ) * S + c₁) ≤ 3 * c₁ := by linarith
    calc _ ≤ C * (3 * c₁) := by gcongr
      _ = 3 * (d / 4) := by rw [← h3]; ring
      _ ≤ d := by linarith

/-- (59.5) [eq:C37], (65.4) [disp:last-scale:4] on the completed law: with every contact completed,
the two probes have `E |S_ij|^{1/2} ≤ C N^{-B₀-1}`. The tolerance `ε₀` depends on `B₀` and the
cutoff only; the number `q` of sites per unit, the strength and the law are chosen after `K₀`. -/
theorem feedback {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    ∃ ε₀ Cout : ℝ, 0 < ε₀ ∧ 0 < Cout ∧ ∀ CT CN Cs ξ D : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 0 < ξ →
      200 * B₀ + 20 < D →
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (b m q : ℕ) [NeZero b] [NeZero m] [NeZero q] (s : TileScale)
      (A S : ℝ), Real.exp (CN * K) ≤ (b * m : ℕ) → ((b * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * K) →
      (b : ℝ) ≤ ((b * m : ℕ) : ℝ) ^ (1 / 4 : ℝ) → 4 * s.p ≤ A → s.p' = 0 →
      1000 * B₀ * (CT * K + Real.log (10 * ((b * m : ℕ) : ℝ) ^ 2)) ≤ S → S ≤ Cs * K →
    ∃ n₀ : ℕ, ∀ (t : Tile b q) (ν : Measure ℝ) (n : ℕ) (i j : Site (b * m * q)), n₀ ≤ n →
      t.IsTileLaw s → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) →
      tilePos b q m i ∉ tileSquare b q s.rc → tilePos b q m j ∉ tileSquare b q s.rc →
      ((b * m : ℕ) : ℝ) / 20 ≤ unitDist i j →
      FeedbackInputs χ s A (Real.exp (-S)) t ν m n B₀ ε₀ ξ D K (CT * K) S
        (((b * m : ℕ) : ℝ) ^ (-2 : ℝ)) i j →
      ∫ ω, ‖maskState s (Real.exp (-S)) t (probeStr (((b * m : ℕ) : ℝ) ^ (-2 : ℝ)) {i, j}) ∅
          (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ) ∂fullLaw χ s A (Real.exp (-S)) t ν m n ≤
        Cout * ((b * m : ℕ) : ℝ) ^ (-(B₀ + 1)) := by
  obtain ⟨C, hC0, hC⟩ := masked_disk
  obtain ⟨n₀, Cm, -, hctx⟩ := masked_ctx_large hχ
  refine ⟨((10 : ℝ) ^ (-(2 * (B₀ + 2))) / (4 * C)) ^ (8 : ℕ) * (10 : ℝ) ^ (-(2 * (B₀ + 2))) /
    (4160 * C), 4 * C + 1, by positivity, by linarith, fun CT CN Cs ξ D hCT hCN hξ hD => ?_⟩
  obtain ⟨K₀, hK₀⟩ := masked_constants (Cm := Cm) hB₀ hC0 CT CN Cs D hCT hCN hD
  refine ⟨K₀, fun K hK b m q _ _ _ s A S hN _ hb hA hp' hS hS' => ⟨n₀, ?_⟩⟩
  intro t ν n i j hn ht hν hR hci hcj hij hF
  obtain ⟨h1, h2, h3, h4⟩ := hK₀ K hK _ S hN hS hS'
  have hN0 : 0 < ((b * m : ℕ) : ℝ) := by linarith [h1.side]
  have hγ : 0 < ((b * m : ℕ) : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hN0 _
  exact masked_feedback_num hC0 hC hγ h1 h2 (hctx b q m s A _ t ν n _ hn ht
    (Tile.law_isProbability ht hν hR) hA (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith))
    (masked_probe_nonneg hγ.le _)) ht hp' hξ hA h4 (by positivity) hci hcj hij hb hF

/-! ### Clock averages -/

section Clock

private theorem masked_clock_weight {M : ℕ} (r : ℝ) (B : Finset (Fin M)) : clockWeight M r B =
    ∏ a, if a ∈ B then 1 - Real.exp (-r) else 1 - (1 - Real.exp (-r)) := by
  have c1 : (Finset.univ.filter fun a => a ∈ B) = B := by ext; simp
  have c2 : (Finset.univ.filter fun a => a ∉ B) = Bᶜ := by ext; simp
  unfold clockWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, c1, c2, Finset.card_compl,
    Fintype.card_fin, sub_sub_cancel]

/-- The mean of a function that sees the shifts of the rung clocks only. -/
private theorem masked_state_int {M : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (B : Finset (Fin M))
    {g : (Fin M → ℝ) → ℝ} (hg : Measurable g)
    (hd : ∀ y, g (fun a => if a ∈ B then y a else 0) = g y) :
    ∫ y, g y ∂stateLaw (fun _ => ν) B = ∫ y, g y ∂(Measure.pi fun _ : Fin M => ν) := by
  have hp : ∀ a : Fin M, IsProbabilityMeasure (if a ∈ B then ν else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  have h0 : ∀ a : Fin M, MeasurePreserving (fun x : ℝ => if a ∈ B then x else 0) ν
      (if a ∈ B then ν else Measure.dirac (0 : ℝ)) := fun a => by
    by_cases ha : a ∈ B
    · simp only [ha, ite_true]; exact MeasurePreserving.id _
    · simp only [ha, ite_false]
      exact ⟨measurable_const, by simp [Measure.map_const]⟩
  have h1 := measurePreserving_pi _ _ h0
  unfold stateLaw
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun y => hd y)

/-- The clock average of a function that sees the shifts of the rung clocks only, as a mean over
independent rate-one clocks and independent shifts. -/
private theorem masked_clockMix {M : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {G : Finset (Fin M) → (Fin M → ℝ) → ℝ} (hG : ∀ B, Measurable (G B))
    (hd : ∀ B y, G B (fun a => if a ∈ B then y a else 0) = G B y) {r : ℝ}
    (hr : 0 ≤ r) : clockMix (fun _ => ν) G r =
      ∫ u, ∫ y, G (Finset.univ.filter fun a => u a ≤ r) y ∂(Measure.pi fun _ : Fin M => ν)
        ∂(Measure.pi fun _ : Fin M => expMeasure 1) := by
  rw [masked_clock_law (fun _ : Fin M => r) (fun _ => hr) fun B =>
    ∫ y, G B y ∂(Measure.pi fun _ : Fin M => ν)]
  unfold clockMix masked_Bern
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [masked_state_int ν B (hG B) (hd B), masked_clock_weight]

end Clock

section Energy

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The scattering matrix of the tiles `w` with the clocks `u` and the shifts `y` of the ordinary
pieces at the time `r`. -/
def masked_ObsS (s : TileScale) (τ r : ℝ) {t : Tile b q} (w : Site m → t.Sample)
    (u y : Site m × Fin n → ℝ) : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatMatrix (torusHam (b * m * q) (gluePot b q m s.M (fun c => (w c).2.2) +
      atCentres b q m fun c => if (w c).1 = 1 then ∑ k, (if u (c, k) ≤ r then y (c, k) else 0)
        else 0))
    (atCentres b q m fun c => if (w c).1 = 1 then
      s.p * (τ + copyBeta τ n * (Finset.univ.filter fun k => r < u (c, k)).card) else 0) s.E 0

private theorem masked_obs_state (r : ℝ) {ω : Site m → FullSample t n} (hω : ∀ c, (ω c).1.1 ≠ 2) :
    maskState s τ t 0 Finset.univ (fun _ => r) ω =
      masked_ObsS s τ r (fun c => (ω c).1) (fun a => (ω a.1).2.1 a.2)
        fun a => (ω a.1).2.2 (some a.2) := by
  have h1 : (fun c => fullShift (decide (c ∈ (Finset.univ : Finset (Site m)))) r (ω c)) =
      fun c => if (ω c).1.1 = 1 then ∑ k, (if (ω c).2.1 k ≤ r then (ω c).2.2 (some k) else 0)
        else 0 := by
    funext c; simp [fullShift]
  have h2 : (fun c => fullStr s τ (decide (c ∈ (Finset.univ : Finset (Site m)))) r (ω c)) =
      fun c => if (ω c).1.1 = 1 then
        s.p * (τ + copyBeta τ n * (Finset.univ.filter fun k => r < (ω c).2.1 k).card) else 0 := by
    funext c; simp [fullStr, hω c]
  unfold maskState masked_ObsS
  rw [h1, h2, add_zero]

/-- The tiles, the clocks and the shifts of the ordinary pieces of a full sample are independent. -/
private theorem masked_full_obs (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν)) :
    MeasurePreserving (fun ω : Site m → FullSample t n => ((fun c => (ω c).1),
        ((fun a : Site m × Fin n => (ω a.1).2.1 a.2), fun a : Site m × Fin n =>
          (ω a.1).2.2 (some a.2))))
      (fullLaw χ s A τ t ν m n) ((Measure.pi fun _ : Site m => t.law s ν).prod
        ((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
          (Measure.pi fun _ : Site m × Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal))) := by
  have := masked_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by unfold fullTile; infer_instance
  have h1 : MeasurePreserving (fun x : FullSample t n => (x.1, (x.2.1, fun k => x.2.2 (some k))))
      (fullTile χ s A τ t ν n) ((t.law s ν).prod ((Measure.pi fun _ : Fin n => expMeasure 1).prod
        (Measure.pi fun _ : Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal))) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (masked_pi_comp
      (fun k : Option (Fin n) => shiftLaw χ A
        (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal) some (Option.some_injective _)))
  have h5 := measurePreserving_pi (fun _ : Site m => fullTile χ s A τ t ν n) (fun _ => _)
    fun _ => h1
  have h6 := measurePreserving_arrowProdEquivProdArrow _ _ (Site m) (fun _ => t.law s ν)
    (fun _ => (Measure.pi fun _ : Fin n => expMeasure 1).prod
        (Measure.pi fun _ : Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal))
  have h7 := measurePreserving_arrowProdEquivProdArrow _ _ (Site m)
    (fun _ => Measure.pi fun _ : Fin n => expMeasure 1)
    (fun _ => Measure.pi fun _ : Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal)
  have h8 := (masked_field_proj (expMeasure 1) (fun a : Site m × Fin n => a)
    Function.injective_id).prod (masked_field_proj (shiftLaw χ A (s.p * copyBeta τ n).toNNReal)
      (fun a : Site m × Fin n => a) Function.injective_id)
  exact ((MeasurePreserving.id _).prod (h8.comp h7)).comp (h6.comp h5)

/-- A bound of the transmission energy of a unitary matrix. -/
private theorem masked_energy_bound {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) :
    |transEnergy S| ≤ ∑ i : Site N, ∑ j : Site N, 4 * chordSq N i j := by
  have h1 : ∀ i j : Site N, 0 ≤ ‖(S - 1) i j‖ ^ 2 * chordSq N i j ∧
      ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤ 4 * chordSq N i j := fun i j => by
    have h2 := masked_scatW_mem hS i j
    have h3 := masked_chord_nonneg i j
    exact ⟨mul_nonneg h2.1 h3, mul_le_mul_of_nonneg_right h2.2 h3⟩
  unfold transEnergy
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (h1 i j).1)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h1 i j).2

private theorem masked_meas_energy {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {S : Ω → Matrix (Site N) (Site N) ℂ} (hS : ∀ i j, Measurable fun x => S x i j) :
    Measurable fun x => transEnergy (S x) := by
  unfold transEnergy
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (((hS i j).sub measurable_const).norm.pow_const 2).mul measurable_const

private theorem masked_torus_symm {N : ℕ} [NeZero N] (v : Site N → ℝ) : (torusHam N v)ᵀ = torusHam
    N v := by
  simpa [physHam] using physHam_symm (ncp := 0) (N := N) v (fun _ => 0) ∅ (fun _ => 0)

private theorem masked_obs_unitary (hp : 0 ≤ s.p) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (r : ℝ)
    (w : Site m → t.Sample) (u y : Site m × Fin n → ℝ) :
    masked_ObsS s τ r w u y ∈ unitaryGroup (Site (b * m * q)) ℂ := by
  unfold masked_ObsS
  refine (masked_scat_unitary (masked_torus_symm _) (fun x => ?_) s.E).1
  unfold atCentres
  dsimp only
  have := masked_beta_nonneg (n := n) hτ1
  split_ifs <;> positivity

private theorem masked_meas_obs (r : ℝ) (i j : Site (b * m * q)) :
    Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) × (Site m × Fin n → ℝ) =>
      masked_ObsS s τ r p.1 p.2.1 p.2.2 i j := by
  have hw : ∀ c, MeasurableSet {p : (Site m → t.Sample) × (Site m × Fin n → ℝ) ×
      (Site m × Fin n → ℝ) | (p.1 c).1 = 1} := fun c =>
    (measurable_fst.comp ((measurable_pi_apply c).comp measurable_fst)) (measurableSet_singleton 1)
  have hu : ∀ a, Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) ×
      (Site m × Fin n → ℝ) => p.2.1 a := fun a =>
    (measurable_pi_apply a).comp (measurable_fst.comp measurable_snd)
  have hy : ∀ a, Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) ×
      (Site m × Fin n → ℝ) => p.2.2 a := fun a =>
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  have h0 : ∀ x, Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) ×
      (Site m × Fin n → ℝ) => gluePot b q m s.M (fun c => (p.1 c).2.2) x := fun x => by
    have h : Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) ×
        (Site m × Fin n → ℝ) => (p.1 (tileOf b q m x)).2.2 :=
      measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst))
    exact ((measurable_pi_apply (tilePos b q m x)).comp h).div_const _
  have h1 := fun x => masked_meas_atCentres (b := b) (q := q)
    (fun (p : (Site m → t.Sample) × (Site m × Fin n → ℝ) × (Site m × Fin n → ℝ)) c =>
      if (p.1 c).1 = 1 then ∑ k, (if p.2.1 (c, k) ≤ r then p.2.2 (c, k) else 0) else 0)
    (fun c => Measurable.ite (hw c) (Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_le (hu _) measurable_const) (hy _) measurable_const)
        measurable_const) x
  have hcard : ∀ c, Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) ×
      (Site m × Fin n → ℝ) => ((Finset.univ.filter fun k => r < p.2.1 (c, k)).card : ℝ) := by
    intro c
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_lt measurable_const (hu _)) measurable_const measurable_const
  have h2 := fun x => masked_meas_atCentres (b := b) (q := q)
    (fun (p : (Site m → t.Sample) × (Site m × Fin n → ℝ) × (Site m × Fin n → ℝ)) c =>
      if (p.1 c).1 = 1 then
        s.p * (τ + copyBeta τ n * (Finset.univ.filter fun k => r < p.2.1 (c, k)).card) else 0)
    (fun c => Measurable.ite (hw c) (measurable_const.mul (measurable_const.add
      (measurable_const.mul (hcard c)))) measurable_const) x
  unfold masked_ObsS
  refine masked_meas_scat _ _ _ (fun x y => ?_) h2 i j
  have h3 := (h0 x).add (h1 x)
  by_cases h : x = y
  · subst h
    simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply_eq]
    exact Measurable.add measurable_const h3
  · simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply_ne _ h]
    exact measurable_const

end Energy

/-! ### The experiment on the sites as a full sample -/

section Sites

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

section Generic

variable {M : ℕ} (e : Site (b * m * q) × Fin n ≃ Fin M)

/-- The scattering matrix of the pieces of the tiles `w` after the closures `B` with shifts `y` in
units of the strength, for the labels `e`. -/
def masked_Phys (s : TileScale) (τ : ℝ) {t : Tile b q} (w : Site m → t.Sample)
    (B : Finset (Fin M)) (y : Fin M → ℝ) : Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  physCopyState (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
    (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) τ
    (B.map e.symm.toEmbedding) (fun a => y (e a)) s.E

private theorem masked_phys_mem (B : Finset (Fin M)) (a : Site (b * m * q) × Fin n) :
    a ∈ B.map e.symm.toEmbedding ↔ e a ∈ B := by
  rw [Finset.mem_map_equiv, Equiv.symm_symm]

/-- The state in terms of the tiles, the clocks and the shifts. -/
private theorem masked_phys_state (r : ℝ) (w : Site m → t.Sample) (u y : Fin M → ℝ) :
    masked_Phys e s τ w (Finset.univ.filter fun a => u a ≤ r) y =
      masked_ObsS s τ r w (fun a : Site m × Fin n => u (e (centreSite b q m a.1, a.2)))
        fun a => s.p * y (e (centreSite b q m a.1, a.2)) := by
  have hmem : ∀ x k, (x, k) ∈ (Finset.univ.filter fun a => u a ≤ r).map e.symm.toEmbedding ↔
      u (e (x, k)) ≤ r := fun x k => by rw [masked_phys_mem]; simp
  unfold masked_Phys physCopyState masked_ObsS
  have h1 : physHam (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
      (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0)
      ((Finset.univ.filter fun a => u a ≤ r).map e.symm.toEmbedding) (fun a => y (e a)) =
      torusHam (b * m * q) (gluePot b q m s.M (fun c => (w c).2.2) +
        atCentres b q m fun c => if (w c).1 = 1 then
          ∑ k, (if u (e (centreSite b q m c, k)) ≤ r then
            s.p * y (e (centreSite b q m c, k)) else 0) else 0) := by
    unfold physHam torusHam
    rw [add_assoc, Matrix.diagonal_add]
    congr 2
    funext x
    rw [Pi.add_apply]
    congr 1
    simp only [hmem]
    by_cases hx : tilePos b q m x = tileCtr b q
    · obtain ⟨c, rfl⟩ : ∃ c, x = centreSite b q m c := ⟨_, (masked_centre_iff x).1 hx⟩
      simp only [masked_atCentres_centre]
      by_cases hc : (w c).1 = 1
      · simp only [hc, ite_true]
      · simp only [hc, ite_false, zero_mul, ite_self, Finset.sum_const_zero]
    · simp only [masked_atCentres_off _ hx, zero_mul, ite_self, Finset.sum_const_zero]
  have h2 : physAbsorb (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) τ
      ((Finset.univ.filter fun a => u a ≤ r).map e.symm.toEmbedding) =
      atCentres b q m fun c => if (w c).1 = 1 then s.p * (τ + copyBeta τ n *
        (Finset.univ.filter fun k => r < u (e (centreSite b q m c, k))).card) else 0 := by
    funext x
    unfold physAbsorb copyT openCount
    simp only [hmem, not_le]
    by_cases hx : tilePos b q m x = tileCtr b q
    · obtain ⟨c, rfl⟩ : ∃ c, x = centreSite b q m c := ⟨_, (masked_centre_iff x).1 hx⟩
      simp only [masked_atCentres_centre]
      by_cases hc : (w c).1 = 1
      · simp only [hc, ite_true]
      · simp only [hc, ite_false, zero_mul]
    · simp only [masked_atCentres_off _ hx, zero_mul]
  rw [h1, h2]

private theorem masked_phys_dep (w : Site m → t.Sample) (B : Finset (Fin M)) (y : Fin M → ℝ) :
    masked_Phys e s τ w B (fun a => if a ∈ B then y a else 0) = masked_Phys e s τ w B y := by
  unfold masked_Phys physCopyState physHam
  congr 3
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (x, k) ∈ B.map e.symm.toEmbedding
  · have h1 := (masked_phys_mem e B (x, k)).1 h
    rw [ite_eq_left h, ite_eq_left h]
    exact congrArg _ (ite_eq_left h1)
  · rw [ite_eq_right h, ite_eq_right h]

private theorem masked_phys_meas_ham (w : Site m → t.Sample) (B : Finset (Fin M))
    (x z : Site (b * m * q)) :
    Measurable fun y : Fin M → ℝ =>
      physHam (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
        (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0)
        (B.map e.symm.toEmbedding) (fun a => y (e a)) x z := by
  unfold physHam
  have h0 : Measurable fun y : Fin M → ℝ =>
      ∑ k : Fin n, if (x, k) ∈ B.map e.symm.toEmbedding then
        (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) x * y (e (x, k)) else 0 := by
    refine Finset.measurable_sum _ fun k _ => ?_
    split_ifs
    · exact (measurable_pi_apply _).const_mul _
    · exact measurable_const
  by_cases h : x = z
  · subst h
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    exact Measurable.add measurable_const h0
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ h]
    exact measurable_const

private theorem masked_phys_meas (w : Site m → t.Sample) (B : Finset (Fin M)) :
    Measurable fun y : Fin M → ℝ => transEnergy (masked_Phys e s τ w B y) := by
  refine masked_meas_energy fun i j => ?_
  have h0 := masked_meas_scat (fun y : Fin M → ℝ =>
      physHam (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
        (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0)
        (B.map e.symm.toEmbedding) (fun a => y (e a)))
    (fun _ => physAbsorb (atCentres b q m fun c => if (w c).1 = 1 then s.p else 0) τ
      (B.map e.symm.toEmbedding)) s.E (masked_phys_meas_ham e w B) (fun x => measurable_const) i j
  exact h0

/-- The clock average of the energy of one sample on the sites. -/
private theorem masked_phys_mix (hχ : IsShiftCutoff χ) (hp : 0 < s.p) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (w : Site m → t.Sample) {r : ℝ} (hr : 0 ≤ r) :
    clockMix (fun _ : Fin M => shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) (fun B y =>
      transEnergy (masked_Phys e s τ w B y)) r =
      ∫ p, transEnergy (masked_ObsS s τ r w p.1 p.2)
        ∂((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
          (Measure.pi fun _ : Site m × Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal)) := by
  have := masked_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hs0 : IsProbabilityMeasure (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) :=
    masked_shift_prob hχ _ _
  rw [masked_clockMix _ (masked_phys_meas e w)
    (fun B y => congrArg _ (masked_phys_dep e w B y)) hr]
  simp only [masked_phys_state]
  have hm : Measurable fun p : (Site m × Fin n → ℝ) × (Site m × Fin n → ℝ) =>
      transEnergy (masked_ObsS s τ r w p.1 p.2) :=
    masked_meas_energy fun i j => by
      have h0 := (masked_meas_obs (n := n) (s := s) (τ := τ) (t := t) r i j).comp
        (measurable_prodMk_left (x := w))
      exact h0
  have hlab : Function.Injective fun a : Site m × Fin n => e (centreSite b q m a.1, a.2) :=
    fun a a' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective h)
      exact Prod.ext (masked_centre_injective h1) h2
  have h1 := masked_pi_comp (fun _ : Fin M => expMeasure 1) _ hlab
  have h2 := masked_pi_comp (fun _ : Fin M =>
    shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) _ hlab
  have h3 : MeasurePreserving (fun y : ℝ => s.p * y) (shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal)
      (shiftLaw χ A (s.p * copyBeta τ n).toNNReal) :=
    ⟨measurable_const_mul _, shiftLaw_map_mul χ hχ.2.1.choose_spec.continuous.measurable hp
      (masked_beta_nonneg hτ1)⟩
  have h4 := h1.prod ((measurePreserving_pi (fun _ : Site m × Fin n =>
    shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) (fun _ => _) fun _ => h3).comp h2)
  rw [← h4.map_eq, integral_map h4.measurable.aemeasurable hm.aestronglyMeasurable]
  have hi := masked_integrable (μ := (Measure.pi fun _ : Fin M =>
    expMeasure 1).prod (Measure.pi fun _ : Fin M =>
      shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal)) (hm.comp h4.measurable) fun p =>
        masked_energy_bound (masked_obs_unitary hp.le hτ hτ1 r w _ _)
  exact (integral_prod _ hi).symm

end Generic

/-- The mean energy of the experiment on the sites. -/
private theorem masked_sites_energy (r : ℝ) :
    ∃ (M : ℕ) (e : Site (b * m * q) × Fin n ≃ Fin M), (tileSites χ s A τ t ν m n).energy r =
      (((b * m * q : ℕ) : ℝ) ^ 2)⁻¹ *
        ∫ w, clockMix (fun _ => shiftLaw χ (A / s.p) (copyBeta τ n).toNNReal) (fun B y =>
          transEnergy (masked_Phys e s τ w B y)) r ∂(Measure.pi fun _ : Site m => t.law s ν) :=
  ⟨_, (tileSites χ s A τ t ν m n).lab, rfl⟩

private theorem masked_full_energy (hχ : IsShiftCutoff χ) (hl : IsProbabilityMeasure (t.law s ν))
    (hp' : s.p' = 0) (hp : 0 < s.p) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (r : ℝ) :
    ∫ ω, transEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) ∂fullLaw χ s A τ t ν m n =
      ∫ w, ∫ p, transEnergy (masked_ObsS s τ r w p.1 p.2)
        ∂((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
          (Measure.pi fun _ : Site m × Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal))
        ∂(Measure.pi fun _ : Site m => t.law s ν) := by
  have := masked_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hred := masked_red_prob (s := s) (A := A) (τ := τ) (n := n) hχ hl
  have h1 := masked_full_obs (m := m) (n := n) (A := A) (τ := τ) hχ hl
  have hm : Measurable fun p : (Site m → t.Sample) × (Site m × Fin n → ℝ) × (Site m × Fin n → ℝ) =>
      transEnergy (masked_ObsS s τ r p.1 p.2.1 p.2.2) :=
    masked_meas_energy fun i j => masked_meas_obs r i j
  have hi := masked_integrable (μ := (Measure.pi fun _ : Site m => t.law s ν).prod
    ((Measure.pi fun _ : Site m × Fin n => expMeasure 1).prod
      (Measure.pi fun _ : Site m × Fin n => shiftLaw χ A (s.p * copyBeta τ n).toNNReal))) hm
        fun p => masked_energy_bound (masked_obs_unitary hp.le hτ hτ1 r p.1 p.2.1 p.2.2)
  have h2 := integral_prod _ hi
  rw [← h2, ← h1.map_eq, integral_map h1.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have h3 := (measurePreserving_snd.comp (masked_full_split (m := m) (n := n) (s := s) (A := A)
    (τ := τ) (t := t) (ν := ν) hχ hl)).quasiMeasurePreserving.ae
      (masked_status_ae (n := n) (A := A) (τ := τ) hχ hl hp')
  filter_upwards [h3] with ω hω
  rw [masked_obs_state r hω]

end Sites

/-! ### The energy of the full sample -/

section Energies

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- For a pure law the mean energy of the full sample with all contacts kept at the time `r` is the
energy of the removal experiment. -/
theorem fullLaw_energy {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale} {A τ : ℝ} {t : Tile b q}
    {ν : Measure ℝ} (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) :
    (((b * m : ℕ) : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) /
      (q : ℝ) ^ 2 ∂fullLaw χ s A τ t ν m n = (tileRemoval χ s A τ t ν m n).energy r := by
  have hl := Tile.law_isProbability h hν hR
  obtain ⟨M, e, he⟩ := masked_sites_energy (m := m) (n := n) (χ := χ) (s := s) (A := A) (τ := τ)
    (t := t) (ν := ν) r
  rw [tileRemoval_energy hχ h hν hR hA hτ hτ1 hn r, he, integral_div,
    masked_full_energy hχ hl hp h.p_pos hτ.le hτ1 r]
  simp only [masked_phys_mix _ hχ h.p_pos hτ.le hτ1 _ hr]
  push_cast
  field_simp

/-- The angle of a sum of two residues, for a function of period `2π`. -/
private theorem masked_angle_add {N : ℕ} [NeZero N] (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi))
    (u v : ZMod N) : f (2 * Real.pi * ((u + v).val : ℝ) / N) =
      f (2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (v.val : ℝ) / N) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : (u + v).val + N * ((u.val + v.val) / N) = u.val + v.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div _ _
  have h2 : ((u + v).val : ℝ) + N * (((u.val + v.val) / N : ℕ) : ℝ) = u.val + v.val := by
    exact_mod_cast h1
  have h3 : 2 * Real.pi * (u.val : ℝ) / N + 2 * Real.pi * (v.val : ℝ) / N =
      2 * Real.pi * ((u + v).val : ℝ) / N + ((u.val + v.val) / N : ℕ) * (2 * Real.pi) := by
    field_simp
    linarith
  rw [h3, hf.nat_mul]

private theorem masked_chord_add {N : ℕ} [NeZero N] (x y v : Site N) :
    chordSq N (x + v) (y + v) = chordSq N x y := by
  have hrot : ∀ a b c : ℝ, (Real.cos (a + c) - Real.cos (b + c)) ^ 2 +
      (Real.sin (a + c) - Real.sin (b + c)) ^ 2 = (Real.cos a - Real.cos b) ^ 2 +
        (Real.sin a - Real.sin b) ^ 2 := fun a b c => by
    rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add]
    linear_combination ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) *
      Real.sin_sq_add_cos_sq c
  unfold chordSq
  simp only [Prod.fst_add, Prod.snd_add, masked_angle_add _ Real.cos_periodic,
    masked_angle_add _ Real.sin_periodic]
  have h1 := hrot (2 * Real.pi * (x.1.val : ℝ) / N) (2 * Real.pi * (y.1.val : ℝ) / N)
    (2 * Real.pi * (v.1.val : ℝ) / N)
  have h2 := hrot (2 * Real.pi * (x.2.val : ℝ) / N) (2 * Real.pi * (y.2.val : ℝ) / N)
    (2 * Real.pi * (v.2.val : ℝ) / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * (h1 + h2)

/-- Translation of the nearest-neighbour matrix. -/
private theorem masked_torus_add {N : ℕ} [NeZero N] (f : Site N → ℝ) (v x y : Site N) :
    torusHam N (fun z => f (z + v)) x y = torusHam N f (x + v) (y + v) := by
  unfold torusHam
  have h1 : Anderson2D.hopping N x y = Anderson2D.hopping N (x + v) (y + v) := by
    have e1 : ∀ a : Site N, (y + v = x + v + a) ↔ y = x + a := fun a => by
      rw [add_right_comm, add_left_inj]
    have e2 : ∀ a : Site N, (y + v = x + v - a) ↔ y = x - a := fun a => by
      rw [add_sub_right_comm, add_left_inj]
    unfold Anderson2D.hopping
    simp only [Matrix.of_apply, e1, e2]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, h1,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [add_left_inj]

/-- Translation of the scattering matrix. -/
private theorem masked_scat_add {N : ℕ} [NeZero N] (f a : Site N → ℝ) (E : ℝ) (v x y : Site N) :
    scatMatrix (torusHam N fun z => f (z + v)) (fun z => a (z + v)) E 0 x y =
      scatMatrix (torusHam N f) a E 0 (x + v) (y + v) := by
  have h1 : scatArg (torusHam N fun z => f (z + v)) (fun z => a (z + v)) E 0 =
      (scatArg (torusHam N f) a E 0).submatrix (Equiv.addRight v) (Equiv.addRight v) := by
    ext x y
    simp only [scatArg, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Equiv.coe_addRight, masked_torus_add f v x y, Matrix.one_apply,
      Matrix.diagonal_apply, add_left_inj]
  rw [masked_scat_apply, masked_scat_apply, scatResolvent_eq, scatResolvent_eq, h1,
    Matrix.inv_submatrix_equiv, Matrix.submatrix_apply]
  simp only [Equiv.coe_addRight, Matrix.one_apply, add_left_inj]

end Energies

/-! ### The energy of one contact -/

section Translate

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The translation of the sites that moves a tile to the tile `v` steps further. -/
def masked_Step (b q m : ℕ) (v : Site m) : Site (b * m * q) :=
  ((v.1.val * (b * q) : ℕ), (v.2.val * (b * q) : ℕ))

private theorem masked_site_add (c v : Site m) (p : Fin (b * q) × Fin (b * q)) :
    masked_Site b q m c p + masked_Step b q m v = masked_Site b q m (c + v) p := by
  have h1 : ∀ (a u : ZMod m) (e : ℕ), ((a.val * (b * q) + e : ℕ) : ZMod (b * m * q)) +
      ((u.val * (b * q) : ℕ) : ZMod (b * m * q)) = (((a + u).val * (b * q) + e : ℕ) :
        ZMod (b * m * q)) := fun a u e => by
    have h2 : (a + u).val + m * ((a.val + u.val) / m) = a.val + u.val := by
      rw [ZMod.val_add]; exact Nat.mod_add_div _ _
    have h3 : a.val * (b * q) + e + u.val * (b * q) = (a + u).val * (b * q) + e +
        b * m * q * ((a.val + u.val) / m) := by
      calc _ = (a.val + u.val) * (b * q) + e := by ring
        _ = ((a + u).val + m * ((a.val + u.val) / m)) * (b * q) + e := by rw [h2]
        _ = _ := by ring
    rw [← Nat.cast_add, h3, Nat.cast_add _ (b * m * q * _), Nat.cast_mul (b * m * q),
      ZMod.natCast_self, zero_mul, add_zero]
  exact Prod.ext (h1 _ _ _) (h1 _ _ _)

private theorem masked_step_tile (v : Site m) (x : Site (b * m * q)) :
    tileOf b q m (x + masked_Step b q m v) = tileOf b q m x + v ∧
      tilePos b q m (x + masked_Step b q m v) = tilePos b q m x := by
  have h1 : x + masked_Step b q m v = masked_Site b q m (tileOf b q m x + v) (tilePos b q m x) := by
    conv_lhs => rw [← masked_site_tile x]
    exact masked_site_add _ _ _
  rw [h1]
  exact ⟨masked_tileOf_site _ _, masked_tilePos_site _ _⟩

variable {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ}

/-- Translation through tiles of the state with all contacts kept. -/
private theorem masked_state_add (r : ℝ) (v : Site m) (ω : Site m → FullSample t n)
    (x y : Site (b * m * q)) :
    maskState s τ t 0 Finset.univ (fun _ => r) (fun c => ω (c + v)) x y =
      maskState s τ t 0 Finset.univ (fun _ => r) ω (x + masked_Step b q m v)
        (y + masked_Step b q m v) := by
  have h1 : ∀ f : Site m → ℝ, atCentres b q m (fun c => f (c + v)) =
      fun z => atCentres b q m f (z + masked_Step b q m v) := fun f => by
    funext z
    obtain ⟨e1, e2⟩ := masked_step_tile v z
    unfold atCentres
    rw [e1, e2]
  have h2 : ∀ f : Site m → TileField (b * q), gluePot b q m s.M (fun c => f (c + v)) =
      fun z => gluePot b q m s.M f (z + masked_Step b q m v) := fun f => by
    funext z
    obtain ⟨e1, e2⟩ := masked_step_tile v z
    unfold gluePot
    rw [e1, e2]
  unfold maskState
  simp only [Finset.mem_univ, decide_true, add_zero]
  rw [h1 (fun c => fullShift true r (ω c)), h1 (fun c => fullStr s τ true r (ω c)),
    h2 (fun c => (ω c).1.2.2)]
  exact masked_scat_add (gluePot b q m s.M (fun c => (ω c).1.2.2) +
    atCentres b q m fun c => fullShift true r (ω c)) _ s.E _ x y

private theorem masked_siteEnergy_add (r : ℝ) (v : Site m) (ω : Site m → FullSample t n)
    (x : Site (b * m * q)) :
    siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) (fun c => ω (c + v))) x =
      siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) (x + masked_Step b q m v) := by
  unfold siteEnergy
  refine Fintype.sum_equiv (Equiv.addRight (masked_Step b q m v)) _ _ fun y => ?_
  rw [Equiv.coe_addRight, masked_chord_add]
  unfold scatW
  rw [Matrix.sub_apply, Matrix.sub_apply, masked_state_add, Matrix.one_apply, Matrix.one_apply]
  simp only [add_left_inj]

private theorem masked_centre_add (c v : Site m) :
    centreSite b q m c + masked_Step b q m v = centreSite b q m (c + v) := by
  rw [masked_centre, masked_centre, masked_site_add]

/-- The mean energy of a contact does not depend on the contact. -/
private theorem masked_siteEnergy_const (hχ : IsShiftCutoff χ)
    (hl : IsProbabilityMeasure (t.law s ν))
    (r : ℝ) (hm : ∀ x, Measurable fun ω : Site m → FullSample t n =>
      siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) x) (c c' : Site m) :
    ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) (centreSite b q m c)
        ∂fullLaw χ s A τ t ν m n =
      ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) (centreSite b q m c')
        ∂fullLaw χ s A τ t ν m n := by
  have := masked_exp_prob
  have hsh := fun b => masked_shift_prob hχ A b
  have hft : IsProbabilityMeasure (fullTile χ s A τ t ν n) := by unfold fullTile; infer_instance
  have h1 : MeasurePreserving (fun (ω : Site m → FullSample t n) a => ω (a + (c - c')))
      (fullLaw χ s A τ t ν m n) (fullLaw χ s A τ t ν m n) :=
    masked_pi_comp (fun _ : Site m => fullTile χ s A τ t ν n) (fun a => a + (c - c'))
      (add_left_injective _)
  have h2 : ∀ ω : Site m → FullSample t n,
      siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) (fun a => ω (a + (c - c'))))
        (centreSite b q m c') =
      siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) (centreSite b q m c) := fun ω => by
    rw [masked_siteEnergy_add, masked_centre_add, add_sub_cancel]
  conv_rhs => rw [← h1.map_eq]
  rw [integral_map h1.measurable.aemeasurable (hm _).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun ω => (h2 ω).symm)

end Translate

section Full

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- By translation through a tile, the expected energy of one contact is `b²` times the energy
`N⁻² E Σ d_i` (§59.1). -/
theorem contact_energy {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {s : TileScale} {A τ : ℝ} {t : Tile b q}
    {ν : Measure ℝ} (h : t.IsTileLaw s) (hp : s.p' = 0) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (c : Site m) :
    ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) (centreSite b q m c) /
      (q : ℝ) ^ 2 ∂fullLaw χ s A τ t ν m n =
      (b : ℝ) ^ 2 * (tileRemoval χ s A τ t ν m n).energy r := by
  have hl := Tile.law_isProbability h hν hR
  have hpr := masked_full_prob (m := m) (s := s) (A := A) (τ := τ) (t := t) (ν := ν) (n := n) hχ hl
  have hS : ∀ ω : Site m → FullSample t n, maskState s τ t 0 Finset.univ (fun _ => r) ω ∈
      unitaryGroup (Site (b * m * q)) ℂ := fun ω => by
    rw [masked_state_eq]
    exact (masked_cst_unitary h.p_pos.le h.late_nonneg.2 hτ.le hτ1 (fun _ => le_rfl) 0 _ _ _).1
  have hm : ∀ x, Measurable fun ω : Site m → FullSample t n =>
      siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) x := fun x => by
    unfold siteEnergy scatW
    simp only [Matrix.sub_apply]
    refine Finset.measurable_sum _ fun y _ => ?_
    have h0 := masked_meas_state (n := n) (s := s) (τ := τ) (t := t) (spec := 0) (ν := ν) hχ hl
      Finset.univ (fun _ => r) x y
    exact ((h0.sub measurable_const).norm.pow_const 2).mul measurable_const
  have hi : ∀ x, Integrable (fun ω : Site m → FullSample t n =>
      siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) x) (fullLaw χ s A τ t ν m n) :=
    fun x => masked_integrable (C := ∑ y, 4 * chordSq (b * m * q) x y) (hm x) fun ω => by
      have h1 := fun y => masked_scatW_mem (hS ω) x y
      have h2 := fun y => masked_chord_nonneg x y
      unfold siteEnergy
      rw [abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (h1 y).1 (h2 y))]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h1 y).2 (h2 y)
  have h1 := fullLaw_energy (m := m) (n := n) hχ h hp hν hR hA hτ hτ1 hn hr
  set I := ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) (centreSite b q m c)
    ∂fullLaw χ s A τ t ν m n with hI
  have h2 : ∫ ω, transEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω)
      ∂fullLaw χ s A τ t ν m n = (m : ℝ) ^ 2 * I := by
    have h3 : ∀ ω : Site m → FullSample t n,
        transEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) =
          ∑ x, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) x := fun ω => rfl
    simp only [h3]
    rw [integral_finsetSum _ fun x _ => hi x]
    have h4 : ∑ x, ∫ ω, siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) x
        ∂fullLaw χ s A τ t ν m n = ∑ _c : Site m, I := by
      refine (Fintype.sum_of_injective (centreSite b q m) masked_centre_injective _ _
        (fun x hx => ?_) fun c' => masked_siteEnergy_const hχ hl r hm c c').symm
      have h5 : tilePos b q m x ≠ tileCtr b q := fun h5 =>
        hx ⟨_, ((masked_centre_iff x).1 h5).symm⟩
      have h6 : ∀ ω : Site m → FullSample t n,
          siteEnergy (maskState s τ t 0 Finset.univ (fun _ => r) ω) x = 0 := fun ω => by
        unfold siteEnergy scatW maskState
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [Matrix.sub_apply, masked_scat_apply, Pi.add_apply, masked_atCentres_off _ h5]
        simp
      simp only [h6, integral_zero]
    rw [h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp [Site, ZMod.card, sq]
  rw [integral_div, h2] at h1
  rw [integral_div, ← hI, ← h1]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  push_cast
  field_simp

end Full

end AndersonEdge
