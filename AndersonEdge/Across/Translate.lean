module

public import AndersonEdge.Action.Lattice
public import AndersonEdge.Plane.Transfer
public import AndersonEdge.Plane.Transport

/-!
# The sum over the translates

§68.4 [ss:lower:4]: the passage from a local mark to the intensity of a class of states, and the
count of the squares that meet a half-mass ball, on tori and on the plane.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The mean of the sum over the states with energy in `J` of a mark of the field and the state,
read from the origin: on a torus the mark is read periodically, §68.4 [ss:lower:4]. -/
def Space.markMean : Space → ℝ → Set ℝ → ((Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞) → ℝ≥0∞
  | plane, M, J, g => ∫⁻ ω, planeSum M J (fun _ ψ => g ω ψ) ω ∂planeLaw
  | torus l hl, M, J, g =>
    haveI : NeZero l := ⟨hl.ne'⟩
    ∫⁻ V, torusSum (l := l) M J (fun _ ψ => g (torusPull 0 V) (pullOn ψ)) V ∂noiseLaw l

/-- The condition of the sum over translates in §68.4 [ss:lower:4]: for every state with energy in
`J` and the property `F` of the energy and the radius, the marks read from all sites add up to at
least `κ`. -/
def Space.CoverGE : Space → ℝ → Set ℝ → ((Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞) → (ℝ → ℕ → Prop) →
    ℝ≥0∞ → Prop
  | plane, M, J, g, F, κ => ∀ ω, ∀ e ∈ J, ∀ ψ, PlaneState M ω e ψ → F e (planeRadius ψ) →
      κ ≤ ∑' z : Plane, g (fun y => ω (y + z)) fun y => ψ (y + z)
  | torus l hl, M, J, g, F, κ =>
    haveI : NeZero l := ⟨hl.ne'⟩
    ∀ V : Site l → ℝ, ∀ e ∈ J, ∀ ψ, TorusState M V e ψ → F e (torusRadius ψ) →
      κ ≤ ∑ z : Site l, g (torusPull z V) (pullOn fun y => ψ (z + y))

/-! ### The intensity and the mean of the mark -/

/-- A local mark does not depend on the phase of the state. -/
private theorem translate_phase {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) (ω : Plane → ℝ) (ψ : Plane → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    g ω (c • ψ) = g ω ψ := by
  rw [hg.smul, hc, one_pow, ENNReal.ofReal_one, one_mul]

/-- A bound on every state passes to the sum over the states. -/
private theorem translate_sum_le {α : Type*} {J : Set ℝ} {P : ℝ → α → Prop} {f g : ℝ → α → ℝ≥0∞}
    {κ : ℝ≥0∞} (h : ∀ e ∈ J, ∀ ψ, P e ψ → κ * f e ψ ≤ g e ψ) :
    κ * ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J ∧ P e ψ), f e ψ ≤
      ∑' e : ℝ, ⨆ (ψ : α) (_ : e ∈ J ∧ P e ψ), g e ψ := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => ?_
  simp only [ENNReal.mul_iSup]
  exact iSup₂_mono fun ψ hψ => h e hψ.1 ψ hψ.2

/-- The periodic reading about the origin of a translated field is the reading about the site. -/
private theorem translate_pull {l : ℕ} (V : Site l → ℝ) (x : Site l) :
    torusPull 0 (fun y => V (x + y)) = torusPull x V := by
  funext p
  simp only [torusPull, Prod.fst_zero, Prod.snd_zero, zero_add]
  exact congrArg V (Prod.ext rfl rfl)

/-- The periodic reading of a state commutes with a scalar. -/
private theorem translate_pull_smul {l : ℕ} [NeZero l] (c : ℂ) (ψ : Site l → ℂ) :
    pullOn (c • ψ) = c • pullOn ψ := by
  funext x
  simp only [pullOn, Pi.smul_apply]

/-- Direct summation over the translates on a torus. -/
private theorem translate_torus {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) {F : ℝ → ℕ → Prop} {κ : ℝ≥0∞}
    (h : ∀ V : Site l → ℝ, ∀ e ∈ J, ∀ ψ, TorusState M V e ψ → F e (torusRadius ψ) →
      κ ≤ ∑ z : Site l, g (torusPull z V) (pullOn fun y => ψ (z + y))) :
    κ * ((∫⁻ V, torusSum (l := l) M J (fun e ψ => Space.ind F e (torusRadius ψ)) V
        ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2) ≤
      ∫⁻ V, torusSum (l := l) M J (fun _ ψ => g (torusPull 0 V) (pullOn ψ)) V ∂noiseLaw l := by
  have hm : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
      g (torusPull 0 p.2.1) (pullOn p.2.2) := by
    have h1 : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
        (torusPull 0 p.2.1, pullOn p.2.2) := by
      unfold torusPull pullOn
      fun_prop
    exact hg.meas.comp h1
  have hsum := torusSum_translates (l := l) hM hJ
    (m := fun _ V ψ => g (torusPull 0 V) (pullOn ψ)) hm fun _ V ψ c hc => by
      rw [translate_pull_smul, translate_phase hg _ _ hc]
  have hpt : ∀ V : Site l → ℝ,
      κ * torusSum (l := l) M J (fun e ψ => Space.ind F e (torusRadius ψ)) V ≤
        torusSum (l := l) M J (fun _ ψ => ∑ x, g (torusPull 0 fun y => V (x + y))
          (pullOn fun y => ψ (x + y))) V := by
    intro V
    refine translate_sum_le fun e he ψ hψ => ?_
    by_cases hF : F e (torusRadius ψ)
    · have h1 : Space.ind F e (torusRadius ψ) = 1 := by simp [Space.ind, hF]
      rw [h1, mul_one]
      refine (h V e he ψ hψ hF).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
      rw [translate_pull V x]
    · simp [Space.ind, hF]
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  refine (lintegral_const_mul_le _ _).trans ((lintegral_mono hpt).trans ?_)
  rw [mul_comm]
  exact hsum.le

/-- The indicator of `F` at the energy and the radius is a Borel function. -/
private theorem translate_ind_measurable {F : ℝ → ℕ → Prop}
    (hF : ∀ r, MeasurableSet {e | F e r}) :
    Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) => Space.ind F p.1 (planeRadius p.2.2) := by
  have h : Measurable fun q : ℝ × ℕ => Space.ind F q.1 q.2 := by
    refine measurable_from_prod_countable_left fun r => ?_
    unfold Space.ind
    exact Measurable.ite (hF r) measurable_const measurable_const
  exact h.comp (measurable_fst.prodMk
    (measurable_planeRadius.comp (measurable_snd.comp measurable_snd)))

/-- The transport of mass (6.1) [plane:transport] with single sites as tiles. -/
private theorem translate_plane {M : ℝ} (hM : 0 < M) {J : Set ℝ} (hJ : MeasurableSet J)
    {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞} (hg : LocalMark B g)
    {F : ℝ → ℕ → Prop} (hF : ∀ r, MeasurableSet {e | F e r}) {κ : ℝ≥0∞}
    (h : ∀ ω, ∀ e ∈ J, ∀ ψ, PlaneState M ω e ψ → F e (planeRadius ψ) →
      κ ≤ ∑' z : Plane, g (fun y => ω (y + z)) fun y => ψ (y + z)) :
    κ * ∫⁻ ω, planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * Space.ind F e (planeRadius ψ)) ω
        ∂planeLaw ≤
      ∫⁻ ω, planeSum M J (fun _ ψ => g ω ψ) ω ∂planeLaw := by
  have hw : Measurable fun p : ℝ × (Plane → ℝ) × (Plane → ℂ) =>
      g p.2.1 p.2.2 * Space.ind F p.1 (planeRadius p.2.2) :=
    (hg.meas.comp measurable_snd).mul (translate_ind_measurable hF)
  have hph : ∀ (e : ℝ) (ω : Plane → ℝ) (ψ : Plane → ℂ) (c : ℂ), ‖c‖ = 1 →
      g ω (c • ψ) * Space.ind F e (planeRadius (c • ψ)) =
        g ω ψ * Space.ind F e (planeRadius ψ) := fun e ω ψ c hc => by
    rw [translate_phase hg ω ψ hc, planeRadius_smul ψ hc]
  have hsq : square 0 1 = {0} := by
    ext x
    simp only [square, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero]
    omega
  have ht := plane_transport hM hJ
    (w := fun e ω ψ => g ω ψ * Space.ind F e (planeRadius ψ)) hw hph (n := 1) one_pos
  simp only [hsq, Finset.sum_singleton, one_smul] at ht
  have hpt : ∀ ω : Plane → ℝ,
      κ * planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * Space.ind F e (planeRadius ψ)) ω ≤
        planeSum M J (fun e ψ => ‖ψ 0‖ₑ ^ 2 * ∑' i : Plane, g (fun y => ω (y + i))
          (fun y => ψ (y + i)) * Space.ind F e (planeRadius fun y => ψ (y + i))) ω := by
    intro ω
    refine translate_sum_le fun e he ψ hψ => ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    by_cases hFe : F e (planeRadius ψ)
    · have h1 : Space.ind F e (planeRadius ψ) = 1 := by simp [Space.ind, hFe]
      rw [h1, mul_one]
      refine (h ω e he ψ hψ hFe).trans_eq (tsum_congr fun i => ?_)
      rw [planeRadius_shift ψ i, h1, mul_one]
    · simp [Space.ind, hFe]
  refine (lintegral_const_mul_le _ _).trans ((lintegral_mono hpt).trans (ht.le.trans ?_))
  refine lintegral_mono fun ω => tsum_le_tsum fun e => iSup₂_mono fun ψ _ => ?_
  refine mul_le_of_le_one_right' ?_
  unfold Space.ind
  split_ifs <;> simp

/-- **The sum over translates, §68.4 [ss:lower:4]**: the intensity of the states with the property
`F`, times `κ`, is at most the mean of the local mark. On tori this is direct summation, on the
plane it is the transport of mass (6.1) [plane:transport] with single sites as tiles. -/
theorem Space.intensity_le_markMean (X : Space) {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) {B : Finset Plane} {g : (Plane → ℝ) → (Plane → ℂ) → ℝ≥0∞}
    (hg : LocalMark B g) {F : ℝ → ℕ → Prop} (hF : ∀ r, MeasurableSet {e | F e r}) {κ : ℝ≥0∞}
    (h : X.CoverGE M J g F κ) : κ * X.intensity M J (Space.ind F) ≤ X.markMean M J g := by
  cases X with
  | plane => exact translate_plane hM hJ hg hF h
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    exact translate_torus hM hJ hg h

/-! ### The squares that meet a half-mass ball -/

/-- The sites of the square of radius `R` about the origin. -/
private theorem translate_mem_cbox {R : ℕ} {y : Plane} :
    y ∈ cbox R ↔ (-(R : ℤ) ≤ y.1 ∧ y.1 ≤ R) ∧ -(R : ℤ) ≤ y.2 ∧ y.2 ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico]
  push_cast
  omega

/-- The number of sites of the square of radius `R`. -/
private theorem translate_card_cbox (R : ℕ) : (cbox R).card = (2 * R + 1) ^ 2 := by
  simp only [cbox, square, Finset.card_product, Int.card_Ico]
  rw [add_sub_cancel_left, Int.toNat_natCast, sq]

/-- The square of the norm in the two number systems. -/
private theorem translate_enorm_sq (c : ℂ) : ‖c‖ₑ ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The count of the squares: `A` is the set of positions in a square, `Y` a set of sites of half
of the mass, and `Z` holds the square that has the site `y` of `Y` at the position `x`. -/
private theorem translate_squares {α β γ : Type*} (A : Finset α) (Y : Finset β)
    (Z : Finset γ) {m : β → ℝ} {f : α → γ → ℝ} (hf : ∀ x z, 0 ≤ f x z) (τ : α → β → γ)
    (hτ : ∀ x, Function.Injective (τ x)) (hZ : ∀ x ∈ A, ∀ y ∈ Y, τ x y ∈ Z)
    (hm : ∀ x y, f x (τ x y) = m y) (h : 1 / 2 ≤ ∑ y ∈ Y, m y) {S : Set γ} {q : ℝ} (hq : 0 ≤ q)
    (hs : 6 * (Z.card : ℝ) * q ≤ A.card) (hS : ∀ z ∉ S, ∑ x ∈ A, f x z ≤ q) :
    ENNReal.ofReal (A.card / 3) ≤
      ∑ z ∈ Z, S.indicator (fun z => ∑ x ∈ A, ENNReal.ofReal (f x z)) z := by
  classical
  have hhalf : ∀ x ∈ A, (1 : ℝ) / 2 ≤ ∑ z ∈ Z, f x z := by
    intro x hx
    refine h.trans ?_
    simp only [← hm x]
    rw [← Finset.sum_image (f := f x) (hτ x).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 (hZ x hx))
      fun z _ _ => hf x z
  have htot : (A.card : ℝ) / 2 ≤ ∑ z ∈ Z, ∑ x ∈ A, f x z := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hhalf)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hout : ∑ z ∈ Z, Sᶜ.indicator (fun z => ∑ x ∈ A, f x z) z ≤ Z.card * q := by
    refine (Finset.sum_le_card_nsmul Z _ q fun z _ => ?_).trans_eq (nsmul_eq_mul _ _)
    exact Set.indicator_le' (fun z hz => hS z hz) (fun _ _ => hq) z
  have hin : (A.card : ℝ) / 3 ≤ ∑ z ∈ Z, S.indicator (fun z => ∑ x ∈ A, f x z) z := by
    have hsplit : ∑ z ∈ Z, ∑ x ∈ A, f x z =
        (∑ z ∈ Z, S.indicator (fun z => ∑ x ∈ A, f x z) z) +
          ∑ z ∈ Z, Sᶜ.indicator (fun z => ∑ x ∈ A, f x z) z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ =>
        (Set.indicator_self_add_compl_apply S (fun z => ∑ x ∈ A, f x z) z).symm
    linarith
  refine (ENNReal.ofReal_le_ofReal hin).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ => Set.indicator_nonneg
    (fun z _ => Finset.sum_nonneg fun x _ => hf x z) z]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S
  · simp only [Set.indicator_of_mem hz]
    exact ENNReal.ofReal_sum_of_nonneg fun x _ => hf x z
  · simp only [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]

/-- The sum over translates on the plane, §68.4 [ss:lower:4]: squares of radius `a` about the sites
of the enlarged half-mass ball carry at least half of the number of sites of one square, and those
outside `S` carry at most `q` each. -/
theorem plane_cover {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {r a : ℕ} (hr : planeRadius ψ ≤ r) {q : ℝ}
    (hq : 0 ≤ q) (hs : 6 * (2 * (r + a : ℝ) + 1) ^ 2 * q ≤ (2 * a + 1) ^ 2) {S : Set Plane}
    (hS : ∀ z ∉ S, ∑ x ∈ cbox a, ‖ψ (x + z)‖ ^ 2 ≤ q) :
    ENNReal.ofReal ((2 * a + 1) ^ 2 / 3) ≤
      ∑' z : Plane, S.indicator (fun z => ∑ x ∈ cbox a, ‖ψ (x + z)‖ₑ ^ 2) z := by
  obtain ⟨z₀, hz⟩ := (planeHalfMassWithin_iff_radius_le hψ r).2 (Nat.cast_le.2 hr)
  have hmem : ∀ y : Plane, y ∈ (cbox r).image (· + z₀) ↔ planeDist y z₀ ≤ r := by
    intro y
    rw [Finset.mem_image]
    refine ⟨?_, fun h => ⟨y - z₀, ?_, sub_add_cancel y z₀⟩⟩
    · rintro ⟨k, hk, rfl⟩
      rw [translate_mem_cbox] at hk
      simp only [planeDist, Prod.fst_add, Prod.snd_add, add_sub_cancel_right]
      omega
    · rw [translate_mem_cbox]
      simp only [planeDist] at h
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
  have hhalf : (1 : ℝ) / 2 ≤ ∑ y ∈ (cbox r).image (· + z₀), ‖ψ y‖ ^ 2 := by
    rw [tsum_eq_sum (s := (cbox r).image (· + z₀)) fun y hy =>
      ite_eq_right fun h => hy ((hmem y).2 (Nat.cast_le.1 h))] at hz
    exact hz.trans_eq (Finset.sum_congr rfl fun y hy => ite_eq_left (Nat.cast_le.2 ((hmem y).1 hy)))
  have hA : ((cbox a).card : ℝ) = (2 * a + 1) ^ 2 := by
    rw [translate_card_cbox]; push_cast; ring
  have hZ : (((cbox (r + a)).image (· + z₀)).card : ℝ) ≤ (2 * (r + a : ℝ) + 1) ^ 2 := by
    exact_mod_cast Finset.card_image_le.trans_eq (translate_card_cbox (r + a))
  have hs' : 6 * (((cbox (r + a)).image (· + z₀)).card : ℝ) * q ≤ (cbox a).card := by
    rw [hA]
    refine le_trans ?_ hs
    gcongr
  have key := translate_squares (cbox a) ((cbox r).image (· + z₀)) ((cbox (r + a)).image (· + z₀))
    (m := fun y => ‖ψ y‖ ^ 2) (f := fun x z => ‖ψ (x + z)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun x y => y - x) (fun x => sub_left_injective) (fun x hx y hy => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_image.2 ⟨k - x, ?_, by abel⟩
      rw [translate_mem_cbox] at hk hx ⊢
      simp only [Prod.fst_sub, Prod.snd_sub]
      push_cast
      omega)
    (fun x y => by simp only [add_sub_cancel]) hhalf hq hs' hS
  rw [hA] at key
  simp only [translate_enorm_sq]
  exact key.trans (sum_le_tsum _)

/-- A site within cyclic distance `r` is reached by an integer step of size at most `r`. -/
private theorem translate_rep {l : ℕ} [NeZero l] {a b : ZMod l} {r : ℕ} (h : cyclicDist a b ≤ r) :
    ∃ d : ℤ, (-(r : ℤ) ≤ d ∧ d ≤ r) ∧ (d : ZMod l) = a - b := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · refine ⟨(a - b).val, by omega, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · refine ⟨-((b - a).val : ℤ), by omega, ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]

/-- The sum over translates on a torus, §68.4 [ss:lower:4]. The radius may be larger than the
torus. -/
theorem torus_cover {l : ℕ} [NeZero l] {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) {r a : ℕ}
    (ha : 2 * a + 1 ≤ l) (hr : torusRadius ψ ≤ r) {q : ℝ} (hq : 0 ≤ q)
    (hs : 6 * (2 * (r + a : ℝ) + 1) ^ 2 * q ≤ (2 * a + 1) ^ 2) {S : Set (Site l)}
    (hS : ∀ z ∉ S, ∑ x ∈ cbox a, ‖pullOn (fun y => ψ (z + y)) x‖ ^ 2 ≤ q) :
    ENNReal.ofReal ((2 * a + 1) ^ 2 / 3) ≤ ∑ z : Site l,
      S.indicator (fun z => ∑ x ∈ cbox a, ‖pullOn (fun y => ψ (z + y)) x‖ₑ ^ 2) z := by
  have hball : halfMassWithin ψ r := by
    by_contra h
    exact not_lt.2 (Nat.cast_le.2 hr) ((torusRadius_tests hψ r).2.2 h)
  obtain ⟨z₀, hz⟩ := hball
  let c : Plane → Site l := fun k => ((k.1 : ZMod l), (k.2 : ZMod l))
  have hhalf : (1 : ℝ) / 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y => torusDist y z₀ ≤ r), ‖ψ y‖ ^ 2 := by
    rw [Finset.sum_filter]
    simpa only [Nat.cast_le] using hz
  have hA : ((cbox a).card : ℝ) = (2 * a + 1) ^ 2 := by
    rw [translate_card_cbox]; push_cast; ring
  have hZ : (((cbox (r + a)).image fun k => z₀ + c k).card : ℝ) ≤ (2 * (r + a : ℝ) + 1) ^ 2 := by
    exact_mod_cast Finset.card_image_le.trans_eq (translate_card_cbox (r + a))
  have hs' : 6 * (((cbox (r + a)).image fun k => z₀ + c k).card : ℝ) * q ≤ (cbox a).card := by
    rw [hA]
    refine le_trans ?_ hs
    gcongr
  have key := translate_squares (cbox a) (Finset.univ.filter fun y => torusDist y z₀ ≤ r)
    ((cbox (r + a)).image fun k => z₀ + c k) (m := fun y => ‖ψ y‖ ^ 2)
    (f := fun x z => ‖pullOn (fun y => ψ (z + y)) x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun x y => y - c x) (fun x => sub_left_injective) (fun x hx y hy => by
      have hy' := (Finset.mem_filter.1 hy).2
      unfold torusDist at hy'
      obtain ⟨d1, hd1, e1⟩ := translate_rep ((le_max_left _ _).trans hy')
      obtain ⟨d2, hd2, e2⟩ := translate_rep ((le_max_right _ _).trans hy')
      refine Finset.mem_image.2 ⟨(d1 - x.1, d2 - x.2), ?_, Prod.ext ?_ ?_⟩
      · rw [translate_mem_cbox] at hx ⊢
        push_cast
        omega
      · simp only [c, Prod.fst_add, Prod.fst_sub, Int.cast_sub, e1]
        ring
      · simp only [c, Prod.snd_add, Prod.snd_sub, Int.cast_sub, e2]
        ring)
    (fun x y => by
      have e : y - c x + c x = y := sub_add_cancel y (c x)
      exact congrArg (fun w => ‖ψ w‖ ^ 2) e) hhalf hq hs' hS
  rw [hA] at key
  simp only [translate_enorm_sq]
  exact key.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

end AndersonEdge
