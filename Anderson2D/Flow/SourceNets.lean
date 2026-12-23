module

public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.CommOps
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Nets of the source sphere

Measurable nets of the unit sphere of the source functional, the metric comparison of `B_s` with
`B_{r'}` across a block, and the extension of net bounds to the full sphere (§9.1.10).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-! ## The Euclidean net -/

open Module in
private theorem nets_finrank (dim : ℕ) : finrank ℝ (EuclideanSpace ℂ (Fin dim)) = 2 * dim := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin dim)),
    Module.finrank_eq_card_basis Complex.basisOneI, finrank_euclideanSpace_fin, Fintype.card_fin]

open Function Metric Module in
/-- Volume bound: an `r`-separated subset of the unit ball of a real normed space of dimension
`n` has at most `(1 + 2/r)^n` points. -/
private theorem nets_sep_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (re : ℝ) (hre : 0 < re) (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → re < ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 / re) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  set δ : ℝ := re / 2 with hδ
  set ρ : ℝ := 1 + re / 2 with hρ
  have δpos : 0 < δ := by positivity
  have ρpos : 0 < ρ := by positivity
  set A := ⋃ c ∈ s, ball (c : E) δ with hA
  have D : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := h c hc d hd hcd
    linarith
  have A_subset : A ⊆ ball (0 : E) ρ := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith [hs x hx]
  have I :
      (s.card : ENNReal) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) :=
    calc
      (s.card : ENNReal) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ δpos]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) ρ) := measure_mono A_subset
      _ = ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ ρpos]
  have J : (s.card : ENNReal) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  have K : (s.card : ℝ) * δ ^ finrank ℝ E ≤ ρ ^ finrank ℝ E := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg δpos.le _),
      ENNReal.toReal_natCast] at this
  have e : (1 + 2 / re) ^ finrank ℝ E * δ ^ finrank ℝ E = ρ ^ finrank ℝ E := by
    rw [← mul_pow]
    congr 1
    rw [hδ, hρ]
    field_simp
    ring
  have hδn : 0 < δ ^ finrank ℝ E := pow_pos δpos _
  rw [← e] at K
  exact le_of_mul_le_mul_right K hδn


/-- A Euclidean net of the unit sphere of `ℂ^dim` (§9.1.10): for `0 < r < 1` there
is a finite `r`-cover of the unit sphere by unit vectors with at most `((1 + 2/r)²)^dim`
points. -/
theorem srcNets_sphereNet (re : ℝ) (hre0 : 0 < re) (hre1 : re < 1) (dim : ℕ) :
    ∃ N : Finset (EuclideanSpace ℂ (Fin dim)), (∀ v ∈ N, ‖v‖ = 1) ∧
      (N.card : ℝ) ≤ ((1 + 2 / re) ^ 2) ^ dim ∧
      ∀ x : EuclideanSpace ℂ (Fin dim), ‖x‖ = 1 → ∃ v ∈ N, ‖x - v‖ ≤ re :=
  by
  have _ := hre1
  classical
  set E := EuclideanSpace ℂ (Fin dim)
  set K : ℝ := ((1 + 2 / re) ^ 2) ^ dim with hK
  let P : Finset E → Prop := fun s =>
    (∀ v ∈ s, ‖v‖ = 1) ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → re < ‖c - d‖
  have hbd : ∀ s, P s → (s.card : ℝ) ≤ K := fun s hs => by
    have := nets_sep_card re hre0 s (fun c hc => (hs.1 c hc).le) hs.2
    rwa [nets_finrank, pow_mul] at this
  obtain ⟨B, hB⟩ : ∃ B : ℕ, K ≤ B := exists_nat_ge K
  let Q : ℕ → Prop := fun n => ∃ s, P s ∧ s.card = n
  have hQ0 : Q 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  set n := Nat.findGreatest Q B with hn
  obtain ⟨s, hs, hsc⟩ : Q n := Nat.findGreatest_spec (P := Q) (Nat.zero_le B) hQ0
  refine ⟨s, hs.1, hsc ▸ hbd s hs, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxs : x ∉ s := fun hxs => by
    have := hcon x hxs
    simp at this
    linarith
  have hP : P (insert x s) := by
    refine ⟨fun v hv => ?_, fun c hc d hd hcd => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hx
      · exact hs.1 v hv
    · rcases Finset.mem_insert.1 hc with hc' | hc' <;>
        rcases Finset.mem_insert.1 hd with hd' | hd'
      · exact absurd (hc'.trans hd'.symm) hcd
      · rw [hc']
        exact hcon d hd'
      · rw [hd', norm_sub_rev]
        exact hcon c hc'
      · exact hs.2 c hc' d hd' hcd
  have hcard : (insert x s).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hxs, hsc]
  have hle : n + 1 ≤ B := by
    have := hbd _ hP
    rw [hcard] at this
    exact_mod_cast this.trans hB
  have := Nat.le_findGreatest (P := Q) hle ⟨_, hP, hcard⟩
  omega

/-! ## The adapted net -/

/-- The sesquilinear form of `B`: `b(x, y) = x*((G' − G'*)/(2i))y + κx*y`, so that
`b(ξ, ξ) = B(ξ)`. -/
def sourceNets_form (G : Matrix (Site l) (Site l) ℂ) (κ : ℝ) (x y : Site l → ℂ) : ℂ :=
  (star x ⬝ᵥ (G *ᵥ y) - star (star y ⬝ᵥ (G *ᵥ x))) / (2 * Complex.I) + (κ : ℂ) * (star x ⬝ᵥ y)

/-- The normalization `g/√b(g, g)` (zero when `b(g, g) ≤ 0`). -/
def sourceNets_unit {V : Type*} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ) (g : V) : V :=
  (((Real.sqrt (b g g).re)⁻¹ : ℝ) : ℂ) • g

/-- Gram–Schmidt for the form `b` with zero residuals kept as zero vectors (the Gram–Schmidt
step of §9.1.10). -/
def sourceNets_gs {V : Type*} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ) (F : ℕ → V) :
    ℕ → V
  | n => sourceNets_unit b (F n - ∑ i : Fin n, b (sourceNets_gs b F i) (F n) • sourceNets_gs b F i)
termination_by n => n
decreasing_by exact i.isLt

/-- The recursion of the Gram–Schmidt vectors. -/
theorem sourceNets_gs_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ) (F : ℕ → V)
    (n : ℕ) : sourceNets_gs b F n = sourceNets_unit b
      (F n - ∑ i : Fin n, b (sourceNets_gs b F i) (F n) • sourceNets_gs b F i) := by
  rw [sourceNets_gs]


section GS

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {b : V → V → ℂ}

private theorem gs_add (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z) (x y z : V) :
    b x (y + z) = b x y + b x z := by
  simpa using hb x y z 1

private theorem gs_zero_right (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (x : V) : b x 0 = 0 := by
  have := gs_add hb x 0 0
  simp only [add_zero] at this
  linear_combination -this

private theorem gs_smul (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z) (x : V)
    (c : ℂ) (z : V) : b x (c • z) = c * b x z := by
  simpa [gs_zero_right hb] using hb x 0 z c

private theorem gs_sum_right (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z) (x : V)
    {ι : Type*} (s : Finset ι) (f : ι → V) : b x (∑ i ∈ s, f i) = ∑ i ∈ s, b x (f i) :=
  map_sum (AddMonoidHom.mk' (b x) (gs_add hb x)) f s

private theorem gs_sub_right (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (x y z : V) : b x (y - z) = b x y - b x z := by
  have := hb x y z (-1)
  simp only [neg_smul, one_smul, neg_mul, one_mul] at this
  rw [sub_eq_add_neg, this, sub_eq_add_neg]

private theorem gs_zero_left (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (y : V) : b 0 y = 0 := by
  rw [hs, gs_zero_right hb, star_zero]

private theorem gs_smul_left (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (c : ℂ) (x y : V) : b (c • x) y = star c * b x y := by
  rw [hs, gs_smul hb, star_mul', ← hs]

private theorem gs_sum_left (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) {ι : Type*} (s : Finset ι) (f : ι → V) (y : V) :
    b (∑ i ∈ s, f i) y = ∑ i ∈ s, b (f i) y := by
  rw [hs, gs_sum_right hb, star_sum]
  exact Finset.sum_congr rfl fun i _ => (hs _ _).symm

omit [AddCommGroup V] [Module ℂ V] in
private theorem gs_self_im (hs : ∀ x y, b y x = star (b x y)) (x : V) : (b x x).im = 0 := by
  have h := congrArg Complex.im (hs x x)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- The normalization is zero exactly at zero, and has `b = 1` otherwise. -/
private theorem gs_unit_self (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) {g : V} (hg : 0 < (b g g).re) :
    b (sourceNets_unit b g) (sourceNets_unit b g) = 1 := by
  unfold sourceNets_unit
  rw [gs_smul_left hb hs, gs_smul hb]
  set β := (b g g).re with hβ
  have hb' : b g g = (β : ℂ) := Complex.ext rfl (by simp [hβ, gs_self_im hs])
  rw [hb', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hsq := Real.sq_sqrt hg.le
  have hne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  rw [← Complex.ofReal_one]
  congr 1
  rw [show (Real.sqrt β)⁻¹ * ((Real.sqrt β)⁻¹ * β) = β / Real.sqrt β ^ 2 by ring, hsq,
    div_self hg.ne']

private theorem gs_unit_zero (b : V → V → ℂ) : sourceNets_unit b 0 = 0 := by
  simp [sourceNets_unit]

/-- `g = √b(g, g) · unit(g)` when `g ≠ 0 → b(g, g) > 0`. -/
private theorem gs_unit_inv (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (g : V) :
    g = ((Real.sqrt (b g g).re : ℝ) : ℂ) • sourceNets_unit b g := by
  by_cases hg : g = 0
  · simp [hg, gs_unit_zero]
  · have hne : Real.sqrt (b g g).re ≠ 0 := (Real.sqrt_pos.2 (hpd g hg)).ne'
    unfold sourceNets_unit
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hne,
      Complex.ofReal_one, one_smul]

private theorem gs_unit_ne (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) {g : V} (hg : g ≠ 0) :
    sourceNets_unit b g ≠ 0 := fun h => hg (by rw [gs_unit_inv hpd g, h, smul_zero])

/-- Orthonormality of Gram–Schmidt. -/
private theorem gs_orth (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (F : ℕ → V) :
    ∀ n, ∀ m < n, b (sourceNets_gs b F m) (sourceNets_gs b F n) = 0 := by
  classical
  have hself : ∀ k, b (sourceNets_gs b F k) (sourceNets_gs b F k) =
      if sourceNets_gs b F k = 0 then 0 else 1 := fun k => by
    split_ifs with h
    · rw [h, gs_zero_left hb hs]
    · rw [sourceNets_gs_eq] at h ⊢
      exact gs_unit_self hb hs (hpd _ fun h' => h (by rw [h', gs_unit_zero]))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    rw [sourceNets_gs_eq b F n]
    set u := sourceNets_gs b F with hu
    have hpair : ∀ i < n, b (u m) (u i) = if i = m then (if u m = 0 then 0 else 1) else 0 := by
      intro i hi
      split_ifs with h1 h2
      · rw [h1, h2, gs_zero_left hb hs]
      · rw [h1, hself m, ite_eq_right h2]
      · rcases lt_or_gt_of_ne h1 with h | h
        · rw [hs, ih m hm i h, star_zero]
        · exact ih i hi m h
    have hsum : ∑ i : Fin n, b (u m) (b (u i) (F n) • u i) = b (u m) (F n) := by
      have : ∀ i : Fin n, b (u m) (b (u i) (F n) • u i) =
          if (i : ℕ) = m then b (u m) (F n) else 0 := fun i => by
        rw [gs_smul hb, hpair i i.isLt]
        split_ifs with h1 h2
        · rw [h1, h2, gs_zero_left hb hs, mul_zero]
        · rw [h1, mul_one]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl fun i _ => this i]
      rw [Finset.sum_eq_single ⟨m, hm⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h))
        (by simp), ite_eq_left rfl]
    have key : b (u m) (F n - ∑ i : Fin n, b (u i) (F n) • u i) = 0 := by
      rw [gs_sub_right hb, gs_sum_right hb, hsum, sub_self]
    unfold sourceNets_unit
    rw [gs_smul hb, key, mul_zero]

open Classical in
/-- Full orthonormality table of Gram–Schmidt. -/
private theorem gs_on (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (F : ℕ → V)
    (m k : ℕ) : b (sourceNets_gs b F m) (sourceNets_gs b F k) =
      if m = k then (if sourceNets_gs b F m = 0 then 0 else 1) else 0 := by
  split_ifs with h1 h2
  · rw [h1, ← h1, h2, gs_zero_left hb hs]
  · subst h1
    rw [sourceNets_gs_eq] at h2 ⊢
    exact gs_unit_self hb hs (hpd _ fun h' => h2 (by rw [h', gs_unit_zero]))
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact gs_orth hb hs hpd F k m h
    · rw [hs, gs_orth hb hs hpd F m k h, star_zero]

/-- Gram–Schmidt stays in any submodule containing the inputs. -/
private theorem gs_mem (W : Submodule ℂ V) (F : ℕ → V) (hF : ∀ k, F k ∈ W) (n : ℕ) :
    sourceNets_gs b F n ∈ W := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sourceNets_gs_eq]
    exact W.smul_mem _ (W.sub_mem (hF n)
      (W.sum_mem fun i _ => W.smul_mem _ (ih i i.isLt)))

/-- Each input lies in the span of the Gram–Schmidt vectors up to its index. -/
private theorem gs_span (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (F : ℕ → V) (n : ℕ) :
    F n ∈ Submodule.span ℂ (sourceNets_gs b F '' Set.Iic n) := by
  set W := Submodule.span ℂ (sourceNets_gs b F '' Set.Iic n)
  set g := F n - ∑ i : Fin n, b (sourceNets_gs b F i) (F n) • sourceNets_gs b F i with hg
  have hmem : ∀ k ≤ n, sourceNets_gs b F k ∈ W := fun k hk =>
    Submodule.subset_span ⟨k, hk, rfl⟩
  have hF : F n = g + ∑ i : Fin n, b (sourceNets_gs b F i) (F n) • sourceNets_gs b F i := by
    rw [hg, sub_add_cancel]
  rw [hF]
  refine W.add_mem ?_ (W.sum_mem fun i _ => W.smul_mem _ (hmem i i.isLt.le))
  rw [gs_unit_inv hpd g]
  refine W.smul_mem _ ?_
  have := hmem n le_rfl
  rwa [sourceNets_gs_eq] at this

open Classical in
/-- `b(∑ w_j u_j, ∑ w'_k u_k) = ∑_{u_j ≠ 0} conj(w_j) w'_j`. -/
private theorem gs_expand (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (F : ℕ → V)
    {dim : ℕ} (w w' : Fin dim → ℂ) :
    b (∑ j : Fin dim, w j • sourceNets_gs b F j) (∑ k : Fin dim, w' k • sourceNets_gs b F k) =
      ∑ j : Fin dim, if sourceNets_gs b F j = 0 then 0 else star (w j) * w' j := by
  rw [gs_sum_left hb hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gs_smul_left hb hs, gs_sum_right hb]
  simp_rw [gs_smul hb, gs_on hb hs hpd F]
  rw [Finset.sum_eq_single j (fun k _ hk => by
    rw [ite_eq_right (fun h => hk (Fin.ext h).symm), mul_zero]) (by simp)]
  by_cases h : sourceNets_gs b F j = 0 <;> simp [h]

end GS


private theorem form_lin (G : Matrix (Site l) (Site l) ℂ) (κ : ℝ) (x y z : Site l → ℂ) (c : ℂ) :
    sourceNets_form G κ x (y + c • z) = sourceNets_form G κ x y + c * sourceNets_form G κ x z := by
  unfold sourceNets_form
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, star_add, star_smul,
    add_dotProduct, smul_dotProduct, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_conj]
  ring

private theorem form_symm (G : Matrix (Site l) (Site l) ℂ) (κ : ℝ) (x y : Site l → ℂ) :
    sourceNets_form G κ y x = star (sourceNets_form G κ x y) := by
  unfold sourceNets_form
  have h1 : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [star_add, star_mul', star_div₀, star_sub, h1, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_conj]
  ring

private theorem form_self (G : Matrix (Site l) (Site l) ℂ) (κ : ℝ) (x : Site l → ℂ) :
    sourceNets_form G κ x x =
      (((star x ⬝ᵥ (G *ᵥ x)).im + κ * ∑ a, ‖x a‖ ^ 2 : ℝ) : ℂ) := by
  unfold sourceNets_form
  have h1 : star x ⬝ᵥ x = ((∑ a, ‖x a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  rw [Complex.star_def, Complex.sub_conj, h1]
  push_cast
  field_simp

private theorem form_re (d : RespData l) (κ : ℝ) (x : Site l → ℂ) :
    (sourceNets_form (gPr d) κ x x).re = srcB d κ x := by
  rw [form_self, Complex.ofReal_re]
  rfl

private theorem form_pd {d : RespData l} {κ : ℝ} (hκ : 0 < κ) (hR : ∀ ξ, 0 ≤ srcR d ξ)
    (x : Site l → ℂ) (hx : x ≠ 0) : 0 < (sourceNets_form (gPr d) κ x x).re := by
  rw [form_re]
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  have hS : 0 < ∑ a, ‖x a‖ ^ 2 :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 ha) 2)
      (Finset.single_le_sum (f := fun a => ‖x a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  unfold srcB
  nlinarith [hR x]

private theorem form_measurable {α : Type*} [MeasurableSpace α] {G : α → Matrix (Site l) (Site l) ℂ}
    {κ : α → ℝ} {x y : α → Site l → ℂ} (hG : Measurable G) (hκ : Measurable κ)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => sourceNets_form (G a) (κ a) (x a) (y a) := by
  have hc : Continuous fun q : Matrix (Site l) (Site l) ℂ × ℝ × (Site l → ℂ) × (Site l → ℂ) =>
      sourceNets_form q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    unfold sourceNets_form
    fun_prop
  have hm : Measurable fun a => (G a, κ a, x a, y a) := hG.prodMk (hκ.prodMk (hx.prodMk hy))
  have h2 := hc.measurable
  have h3 := h2.comp hm
  exact h3

private theorem gs_measurable {α : Type*} [MeasurableSpace α]
    (b : α → (Site l → ℂ) → (Site l → ℂ) → ℂ) (F : α → ℕ → Site l → ℂ)
    (hb : ∀ x y : α → Site l → ℂ, Measurable x → Measurable y →
      Measurable fun a => b a (x a) (y a))
    (hF : ∀ n, Measurable fun a => F a n) (n : ℕ) :
    Measurable fun a => sourceNets_gs (b a) (F a) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have he : (fun a => sourceNets_gs (b a) (F a) n) = fun a => sourceNets_unit (b a) (F a n -
        ∑ i : Fin n, b a (sourceNets_gs (b a) (F a) i) (F a n) • sourceNets_gs (b a) (F a) i) :=
      funext fun a => sourceNets_gs_eq _ _ _
    rw [he]
    have hg : Measurable fun a => F a n -
        ∑ i : Fin n, b a (sourceNets_gs (b a) (F a) i) (F a n) • sourceNets_gs (b a) (F a) i :=
      (hF n).sub (Finset.measurable_sum _ fun i _ =>
        (hb _ _ (ih i i.isLt) (hF n)).smul (ih i i.isLt))
    unfold sourceNets_unit
    exact (Complex.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
      (Complex.measurable_re.comp (hb _ _ hg hg))).inv)).smul hg

/-- Renormalization in a complex normed space: if `‖a‖ = 1` and `‖a − b‖ ≤ r < 1`, then
`b ≠ 0` and `‖a − b/‖b‖‖ ≤ 2r`. -/
private theorem nets_renorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : E}
    {r : ℝ} (ha : ‖a‖ = 1) (hab : ‖a - b‖ ≤ r) (hr : r < 1) :
    0 < ‖b‖ ∧ ‖a - ((‖b‖⁻¹ : ℝ) : ℂ) • b‖ ≤ 2 * r := by
  have h1 := norm_sub_norm_le a b
  have hb : 0 < ‖b‖ := by linarith
  refine ⟨hb, ?_⟩
  have h2 : a - ((‖b‖⁻¹ : ℝ) : ℂ) • b = (a - b) + ((1 - ‖b‖⁻¹ : ℝ) : ℂ) • b := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have h3 : ‖((1 - ‖b‖⁻¹ : ℝ) : ℂ) • b‖ ≤ r := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : |1 - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - ‖a‖| := by
      rw [ha, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb, sub_mul, one_mul,
        inv_mul_cancel₀ hb.ne']
    rw [h4]
    exact (abs_norm_sub_norm_le b a).trans (by rw [norm_sub_rev]; exact hab)
  rw [h2]
  calc ‖(a - b) + ((1 - ‖b‖⁻¹ : ℝ) : ℂ) • b‖ ≤ ‖a - b‖ + ‖((1 - ‖b‖⁻¹ : ℝ) : ℂ) • b‖ :=
        norm_add_le _ _
    _ ≤ 2 * r := by linarith

section Cover

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {b : V → V → ℂ}

open Classical in
/-- The coefficient vector `w` with the entries at zero Gram–Schmidt vectors removed. -/
def sourceNets_mask (b : V → V → ℂ) (F : ℕ → V) {dim : ℕ} (w : Fin dim → ℂ) :
    EuclideanSpace ℂ (Fin dim) :=
  WithLp.toLp 2 fun j => if sourceNets_gs b F j = 0 then 0 else w j

open Classical in
private theorem nets_mask_apply (F : ℕ → V) {dim : ℕ} (w : Fin dim → ℂ) (j : Fin dim) :
    sourceNets_mask b F w j = if sourceNets_gs b F j = 0 then 0 else w j := by
  simp [sourceNets_mask]

/-- `B(∑ w_j u_j) = ‖mask w‖²`. -/
private theorem nets_normsq (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (F : ℕ → V)
    {dim : ℕ} (w : Fin dim → ℂ) :
    (b (∑ j : Fin dim, w j • sourceNets_gs b F j) (∑ j : Fin dim, w j • sourceNets_gs b F j)).re =
      ‖sourceNets_mask b F w‖ ^ 2 := by
  rw [gs_expand hb hs hpd, EuclideanSpace.norm_sq_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nets_mask_apply]
  split_ifs
  · simp
  · rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The cover property of the adapted net (§9.1.10): every `B`-unit vector of the span of the
Gram–Schmidt vectors lies within `B`-distance `2r` of a nonzero net point. -/
private theorem nets_cover (hb : ∀ x y z (c : ℂ), b x (y + c • z) = b x y + c * b x z)
    (hs : ∀ x y, b y x = star (b x y)) (hpd : ∀ x, x ≠ 0 → 0 < (b x x).re) (F : ℕ → V)
    {dim : ℕ} {re : ℝ} (hre1 : re < 1) (N : Finset (EuclideanSpace ℂ (Fin dim)))
    (hN : ∀ x : EuclideanSpace ℂ (Fin dim), ‖x‖ = 1 → ∃ v ∈ N, ‖x - v‖ ≤ re) (x : V)
    (hx : x ∈ Submodule.span ℂ (Set.range fun j : Fin dim => sourceNets_gs b F j))
    (hx1 : (b x x).re = 1) :
    ∃ v ∈ N, sourceNets_unit b (∑ j : Fin dim, v j • sourceNets_gs b F j) ≠ 0 ∧
      (b (x - sourceNets_unit b (∑ j : Fin dim, v j • sourceNets_gs b F j))
        (x - sourceNets_unit b (∑ j : Fin dim, v j • sourceNets_gs b F j))).re ≤ (2 * re) ^ 2 := by
  classical
  set u := sourceNets_gs b F with hu
  obtain ⟨d', hd'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  set c := sourceNets_mask b F d' with hc
  have hc1 : ‖c‖ = 1 := by
    have h := nets_normsq hb hs hpd F d'
    rw [hd', hx1] at h
    have h0 : 0 ≤ ‖c‖ := norm_nonneg _
    nlinarith
  obtain ⟨v, hvN, hv⟩ := hN c hc1
  set m := sourceNets_mask b F v with hm
  have hcm : ‖c - m‖ ≤ re := by
    refine le_trans ?_ hv
    have h1 : ‖c - m‖ ^ 2 ≤ ‖c - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [PiLp.sub_apply, hc, hm, nets_mask_apply]
      split_ifs with h
      · rw [sub_self, norm_zero, sq, zero_mul]
        positivity
      · exact le_rfl
    exact le_of_sq_le_sq (by simpa using h1) (norm_nonneg _) |>.trans le_rfl
  obtain ⟨hm0, hfin⟩ := nets_renorm hc1 hcm hre1
  set y := ∑ j : Fin dim, v j • u j with hy
  have hyy : (b y y).re = ‖m‖ ^ 2 := nets_normsq hb hs hpd F v
  have hunit : sourceNets_unit b y = ((‖m‖⁻¹ : ℝ) : ℂ) • y := by
    unfold sourceNets_unit
    rw [hyy, Real.sqrt_sq (norm_nonneg _)]
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, gs_zero_left hb hs, Complex.zero_re] at hyy
    have : ‖m‖ ^ 2 > 0 := by positivity
    linarith
  refine ⟨v, hvN, gs_unit_ne hpd hy0, ?_⟩
  rw [hunit]
  have hdiff : x - ((‖m‖⁻¹ : ℝ) : ℂ) • y =
      ∑ j : Fin dim, (d' j - ((‖m‖⁻¹ : ℝ) : ℂ) * v j) • u j := by
    rw [← hd', hy, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_smul, smul_smul]
  rw [hdiff, nets_normsq hb hs hpd F]
  have hmask : sourceNets_mask b F (fun j => d' j - ((‖m‖⁻¹ : ℝ) : ℂ) * v j) =
      c - ((‖m‖⁻¹ : ℝ) : ℂ) • m := by
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, hc, hm, nets_mask_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hmask]
  have h0 : 0 ≤ ‖c - ((‖m‖⁻¹ : ℝ) : ℂ) • m‖ := norm_nonneg _
  have : 0 ≤ re := le_trans (norm_nonneg _) hcm
  nlinarith

end Cover

/-- The frame extended by zero to all indices. -/
def sourceNets_ext {dim : ℕ} (fr : Fin dim → Site l → ℂ) (n : ℕ) : Site l → ℂ :=
  if h : n < dim then fr ⟨n, h⟩ else 0

/-- The net point of the coefficient vector `v` at the input `(frame, G', κ)`: the normalized
`∑ v_j u_j`, where `u_j` are the Gram–Schmidt vectors of the frame for the form of `B`. -/
def sourceNets_point {dim : ℕ} (v : EuclideanSpace ℂ (Fin dim))
    (p : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ × ℝ) : Site l → ℂ :=
  sourceNets_unit (sourceNets_form p.2.1 p.2.2)
    (∑ j : Fin dim, v j • sourceNets_gs (sourceNets_form p.2.1 p.2.2) (sourceNets_ext p.1) j)

private theorem nets_point_measurable {dim : ℕ} (v : EuclideanSpace ℂ (Fin dim)) :
    Measurable (sourceNets_point (l := l) v) := by
  have hb : ∀ x y : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ × ℝ → Site l → ℂ,
      Measurable x → Measurable y →
      Measurable fun a => sourceNets_form a.2.1 a.2.2 (x a) (y a) := fun x y hx hy =>
    form_measurable measurable_snd.fst measurable_snd.snd hx hy
  have hF : ∀ n, Measurable fun a : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ × ℝ =>
      sourceNets_ext a.1 n := fun n => by
    by_cases h : n < dim
    · simp only [sourceNets_ext, h, dite_true]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [sourceNets_ext, h, dite_false]
      exact measurable_const
  have hy : Measurable fun a : (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ × ℝ =>
      ∑ j : Fin dim, v j • sourceNets_gs (sourceNets_form a.2.1 a.2.2) (sourceNets_ext a.1) j :=
    Finset.measurable_sum _ fun j _ =>
      (gs_measurable _ _ hb hF j).const_smul (v j)
  unfold sourceNets_point sourceNets_unit
  exact (Complex.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
    (Complex.measurable_re.comp (hb _ _ hy hy))).inv)).smul hy

/-- The measurable net of the `B` unit sphere of a spanned space (§9.1.10): for
`0 < r < 1`, each side and each frame length `dim` there are at most `((1 + 2/r)²)^dim` net
maps, Borel in the frame, the matrix `G'` and `κ`. At a state with `R ≥ 0` and `κ > 0` every
net point lies in the span, a nonzero net point has `B = 1`, and every `B` unit vector of the
span lies within `B`-distance `2r` of a nonzero net point. -/
theorem srcNets_adapted (re : ℝ) (hre0 : 0 < re) (hre1 : re < 1) (l : ℕ) [NeZero l]
    (dim : ℕ) :
    ∃ (M : ℕ) (pt : Fin M → (Fin dim → Site l → ℂ) × Matrix (Site l) (Site l) ℂ × ℝ →
        Site l → ℂ),
      (M : ℝ) ≤ ((1 + 2 / re) ^ 2) ^ dim ∧ (∀ i, Measurable (pt i)) ∧
      ∀ (fr : Fin dim → Site l → ℂ) (d : RespData l) (κ : ℝ), 0 < κ → (∀ ξ, 0 ≤ srcR d ξ) →
        (∀ i, pt i (fr, gPr d, κ) ∈ spanOf fr) ∧
        (∀ i, pt i (fr, gPr d, κ) ≠ 0 → srcB d κ (pt i (fr, gPr d, κ)) = 1) ∧
        ∀ x ∈ spanOf fr, srcB d κ x = 1 → ∃ i, pt i (fr, gPr d, κ) ≠ 0 ∧
          srcB d κ (x - pt i (fr, gPr d, κ)) ≤ (2 * re) ^ 2 :=
  by
  classical
  obtain ⟨N, -, hNc, hNcov⟩ := srcNets_sphereNet re hre0 hre1 dim
  refine ⟨N.card, fun i => sourceNets_point (N.equivFin.symm i : EuclideanSpace ℂ (Fin dim)), hNc,
    fun i => nets_point_measurable _, ?_⟩
  intro fr d κ hκ hR
  have hb := form_lin (gPr d) κ
  have hs := form_symm (gPr d) κ
  have hpd := form_pd hκ hR
  have hext : ∀ k, sourceNets_ext fr k ∈ spanOf fr := fun k => by
    unfold sourceNets_ext
    split_ifs with h
    · exact Submodule.subset_span ⟨_, rfl⟩
    · exact zero_mem _
  refine ⟨fun i => ?_, fun i hi => ?_, fun x hx hx1 => ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (gs_mem (spanOf fr) _ hext j))
  · rw [← form_re]
    change sourceNets_unit _ _ ≠ 0 at hi
    change (sourceNets_form (gPr d) κ (sourceNets_unit _ _) (sourceNets_unit _ _)).re = 1
    have hy : ∑ j : Fin dim, (N.equivFin.symm i : EuclideanSpace ℂ (Fin dim)) j •
        sourceNets_gs (sourceNets_form (gPr d) κ) (sourceNets_ext fr) j ≠ 0 :=
      fun h => hi (by rw [h, gs_unit_zero])
    rw [gs_unit_self hb hs (hpd _ hy), Complex.one_re]
  · have hspan : spanOf fr ≤ Submodule.span ℂ (Set.range fun j : Fin dim =>
        sourceNets_gs (sourceNets_form (gPr d) κ) (sourceNets_ext fr) j) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      have h := gs_span (b := sourceNets_form (gPr d) κ) hpd (sourceNets_ext fr) k
      have hk : sourceNets_ext fr k = fr k := by simp [sourceNets_ext]
      rw [hk] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨⟨j, lt_of_le_of_lt (Set.mem_Iic.1 hj) k.isLt⟩, rfl⟩
    rw [← form_re] at hx1
    obtain ⟨v, hvN, hv0, hv⟩ := nets_cover hb hs hpd (sourceNets_ext fr) hre1 N hNcov x
      (hspan hx) hx1
    refine ⟨N.equivFin ⟨v, hvN⟩, ?_, ?_⟩
    · simpa [sourceNets_point] using hv0
    · rw [← form_re]
      simpa [sourceNets_point] using hv

/-! ## Quadratic forms -/

/-- The quadratic form `ξ ↦ Im(ξ*Mξ)`; `R_s` and `B_s` are of this form. -/
def sourceNets_qf (M : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) : ℝ :=
  (star u ⬝ᵥ (M *ᵥ u)).im

/-- The matrix of `B_s = R_s + κ‖·‖²` as a form `Im(ξ*Mξ)`: `G' + iκ`. -/
def sourceNets_bmat (d : RespData l) (κ : ℝ) : Matrix (Site l) (Site l) ℂ :=
  gPr d + ((κ : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ)

private theorem nets_dot_self (x : Site l → ℂ) :
    star x ⬝ᵥ x = ((∑ a, ‖x a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

private theorem nets_srcB_eq (d : RespData l) (κ : ℝ) (u : Site l → ℂ) :
    srcB d κ u = sourceNets_qf (sourceNets_bmat d κ) u := by
  unfold srcB srcR sourceNets_qf sourceNets_bmat
  rw [add_mulVec, dotProduct_add, Complex.add_im, smul_mulVec, one_mulVec, dotProduct_smul,
    nets_dot_self, smul_eq_mul]
  congr 1
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private theorem nets_srcR_sub (dr ds : RespData l) (u : Site l → ℂ) :
    srcR ds u - srcR dr u = sourceNets_qf (gPr ds - gPr dr) u := by
  unfold srcR sourceNets_qf
  rw [sub_mulVec, dotProduct_sub, Complex.sub_im]

private theorem qf_comb (M : Matrix (Site l) (Site l) ℂ) (α β : ℝ) (x y : Site l → ℂ) :
    sourceNets_qf M ((α : ℂ) • x + (β : ℂ) • y) = α ^ 2 * sourceNets_qf M x +
      α * β * (star x ⬝ᵥ (M *ᵥ y) + star y ⬝ᵥ (M *ᵥ x)).im + β ^ 2 * sourceNets_qf M y := by
  unfold sourceNets_qf
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, star_add, star_smul, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem qf_smul (M : Matrix (Site l) (Site l) ℂ) (α : ℝ) (x : Site l → ℂ) :
    sourceNets_qf M ((α : ℂ) • x) = α ^ 2 * sourceNets_qf M x := by
  have h := qf_comb M α 0 x 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero, mul_zero, zero_mul] at h
  rw [h]
  simp [sourceNets_qf]

private theorem qf_zero (M : Matrix (Site l) (Site l) ℂ) : sourceNets_qf M 0 = 0 := by
  simp [sourceNets_qf]

private theorem qf_par (M : Matrix (Site l) (Site l) ℂ) (x y : Site l → ℂ) :
    sourceNets_qf M (x + y) + sourceNets_qf M (x - y) =
      2 * sourceNets_qf M x + 2 * sourceNets_qf M y := by
  have h1 := qf_comb M 1 1 x y
  have h2 := qf_comb M 1 (-1) x y
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h1 h2
  rw [h1, h2]
  ring

private theorem qf_pol (M : Matrix (Site l) (Site l) ℂ) (α : ℝ) (a b : Site l → ℂ) :
    sourceNets_qf M ((α : ℂ) • a + b) - sourceNets_qf M ((α : ℂ) • a - b) =
      α * (sourceNets_qf M (a + b) - sourceNets_qf M (a - b)) := by
  have h1 := qf_comb M α 1 a b
  have h2 := qf_comb M α (-1) a b
  have h3 := qf_comb M 1 1 a b
  have h4 := qf_comb M 1 (-1) a b
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
    at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- `|Im(ξ*Mξ)| ≤ (∑|M_ac|)‖ξ‖²`. -/
private theorem qf_crude (M : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) :
    |sourceNets_qf M u| ≤ (∑ a, ∑ c, ‖M a c‖) * ∑ a, ‖u a‖ ^ 2 := by
  set S := ∑ a, ‖u a‖ ^ 2 with hS
  have hle : ∀ a, ‖u a‖ ^ 2 ≤ S := fun a =>
    Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hprod : ∀ a c, ‖u a‖ * ‖u c‖ ≤ S := fun a c => by
    nlinarith [hle a, hle c, sq_nonneg (‖u a‖ - ‖u c‖)]
  unfold sourceNets_qf
  refine (Complex.abs_im_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, norm_star]
  calc ‖u a‖ * ‖∑ c, M a c * u c‖ ≤ ‖u a‖ * ∑ c, ‖M a c‖ * ‖u c‖ := by
        gcongr
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => norm_mul _ _)
    _ = ∑ c, ‖M a c‖ * (‖u a‖ * ‖u c‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ ∑ c, ‖M a c‖ * S :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hprod a c) (norm_nonneg _)
    _ = (∑ c, ‖M a c‖) * S := (Finset.sum_mul _ _ _).symm

/-- `B_{r'} ≥ κ_{r'}‖ξ‖² ≥ 0` when `R_{r'} ≥ 0`. -/
private theorem nets_B_ge {d : RespData l} {κ : ℝ} (hR : ∀ ξ, 0 ≤ srcR d ξ) (u : Site l → ℂ) :
    κ * ∑ a, ‖u a‖ ^ 2 ≤ srcB d κ u := by
  unfold srcB
  linarith [hR u]

private theorem nets_B_nonneg {d : RespData l} {κ : ℝ} (hR : ∀ ξ, 0 ≤ srcR d ξ) (hκ : 0 < κ)
    (u : Site l → ℂ) : 0 ≤ srcB d κ u :=
  le_trans (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (nets_B_ge hR u)

private theorem nets_B_pos {d : RespData l} {κ : ℝ} (hR : ∀ ξ, 0 ≤ srcR d ξ) (hκ : 0 < κ)
    {u : Site l → ℂ} (hu : u ≠ 0) : 0 < srcB d κ u := by
  rw [← form_re]
  exact form_pd hκ hR u hu

/-- One step of the quadratic-form net bound of §9.1.10: if `|R_s − R_{r'}| ≤ C·B_{r'}` on `V`,
the net covers the `B_{r'}` unit sphere of `V` within radius `r` and `|R_s − R_{r'}| ≤ 1/100` at
the net points, then `|R_s − R_{r'}| ≤ (1/100 + 2rC)·B_{r'}` on `V`. -/
private theorem nets_step (dr ds : RespData l) (κr rc C : ℝ) (V : Submodule ℂ (Site l → ℂ))
    {M : ℕ} (pt : Fin M → Site l → ℂ) (hR : ∀ ξ, 0 ≤ srcR dr ξ) (hκ : 0 < κr) (hrc0 : 0 ≤ rc)
    (hC : 0 ≤ C) (hpt : ∀ i, pt i ∈ V)
    (hcov : ∀ x ∈ V, srcB dr κr x = 1 →
      ∃ i, srcB dr κr (pt i) = 1 ∧ srcB dr κr (x - pt i) ≤ rc ^ 2)
    (hnet : ∀ i, srcB dr κr (pt i) = 1 → |srcR ds (pt i) - srcR dr (pt i)| ≤ 1 / 100)
    (hQ : ∀ u ∈ V, |srcR ds u - srcR dr u| ≤ C * srcB dr κr u) :
    ∀ u ∈ V, |srcR ds u - srcR dr u| ≤ (1 / 100 + 2 * rc * C) * srcB dr κr u := by
  set Mq := gPr ds - gPr dr with hMq
  set Mb := sourceNets_bmat dr κr with hMb
  have hQe : ∀ u, srcR ds u - srcR dr u = sourceNets_qf Mq u := nets_srcR_sub dr ds
  have hBe : ∀ u, srcB dr κr u = sourceNets_qf Mb u := nets_srcB_eq dr κr
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    rw [hQe, hBe, qf_zero, qf_zero]
    simp
  have hβ := nets_B_pos hR hκ hu0
  set β := srcB dr κr u with hβdef
  set t := Real.sqrt β with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hβ
  have htt : t ^ 2 = β := Real.sq_sqrt hβ.le
  set x := ((t⁻¹ : ℝ) : ℂ) • u with hx
  have hxV : x ∈ V := V.smul_mem _ hu
  have hBx : srcB dr κr x = 1 := by
    rw [hBe, hx, qf_smul, ← hBe, ← hβdef, inv_pow, htt, inv_mul_cancel₀ hβ.ne']
  have hQx : sourceNets_qf Mq u = β * sourceNets_qf Mq x := by
    rw [hx, qf_smul, inv_pow, htt, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  obtain ⟨i, hp1, hxp⟩ := hcov x hxV hBx
  set p := pt i with hp
  have hpV : p ∈ V := hpt i
  have hQp : |sourceNets_qf Mq p| ≤ 1 / 100 := by
    rw [← hQe]
    exact hnet i hp1
  have hD : |sourceNets_qf Mq x - sourceNets_qf Mq p| ≤ 2 * rc * C := by
    by_cases hrc : rc = 0
    · have h0 : x - p = 0 := by
        by_contra h0
        have := nets_B_pos hR hκ h0
        rw [hrc] at hxp
        linarith
      rw [sub_eq_zero.1 h0, sub_self, abs_zero]
      positivity
    have hrc' : 0 < rc := lt_of_le_of_ne hrc0 (Ne.symm hrc)
    set lam := 2 / rc with hlam
    have hlam0 : 0 < lam := by positivity
    have hlr : lam * rc = 2 := by rw [hlam]; field_simp
    set a := x - p
    set b := x + p
    have hab1 : a + b = ((2 : ℝ) : ℂ) • x := by
      simp only [a, b, Complex.ofReal_ofNat, two_smul]
      abel
    have hab2 : a - b = ((-2 : ℝ) : ℂ) • p := by
      simp only [a, b, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_smul, two_smul]
      abel
    have hpol := qf_pol Mq lam a b
    rw [hab1, hab2, qf_smul Mq 2 x, qf_smul Mq (-2) p] at hpol
    have haV : a ∈ V := V.sub_mem hxV hpV
    have hbV : b ∈ V := V.add_mem hxV hpV
    have h1 := hQ _ (V.add_mem (V.smul_mem ((lam : ℝ) : ℂ) haV) hbV)
    have h2 := hQ _ (V.sub_mem (V.smul_mem ((lam : ℝ) : ℂ) haV) hbV)
    rw [hQe] at h1 h2
    have hpar := qf_par Mb (((lam : ℝ) : ℂ) • a) b
    rw [qf_smul, ← hBe, ← hBe, ← hBe, ← hBe] at hpar
    have hparb := qf_par Mb x p
    rw [← hBe, ← hBe, ← hBe, ← hBe, hBx, hp1] at hparb
    have hBa0 : 0 ≤ srcB dr κr a := nets_B_nonneg hR hκ a
    have hBb : srcB dr κr b ≤ 4 := by linarith
    have hBa : srcB dr κr a ≤ rc ^ 2 := hxp
    have hsum : srcB dr κr (((lam : ℝ) : ℂ) • a + b) + srcB dr κr (((lam : ℝ) : ℂ) • a - b) ≤
        16 := by
      rw [hpar]
      have : lam ^ 2 * srcB dr κr a ≤ lam ^ 2 * rc ^ 2 :=
        mul_le_mul_of_nonneg_left hBa (sq_nonneg _)
      have h4 : lam ^ 2 * rc ^ 2 = 4 := by rw [← mul_pow, hlr]; norm_num
      linarith
    have h3 : 4 * lam * |sourceNets_qf Mq x - sourceNets_qf Mq p| ≤ 16 * C := by
      have e : 4 * lam * |sourceNets_qf Mq x - sourceNets_qf Mq p| =
          |sourceNets_qf Mq (((lam : ℝ) : ℂ) • a + b) -
            sourceNets_qf Mq (((lam : ℝ) : ℂ) • a - b)| := by
        rw [hpol, abs_mul, abs_of_pos hlam0]
        rw [show (2 : ℝ) ^ 2 * sourceNets_qf Mq x - (-2 : ℝ) ^ 2 * sourceNets_qf Mq p =
          4 * (sourceNets_qf Mq x - sourceNets_qf Mq p) by ring, abs_mul,
          abs_of_pos (four_pos : (0 : ℝ) < 4)]
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have : C * (srcB dr κr (((lam : ℝ) : ℂ) • a + b) + srcB dr κr (((lam : ℝ) : ℂ) • a - b)) ≤
          C * 16 := mul_le_mul_of_nonneg_left hsum hC
      linarith
    have h5 : 4 * lam * |sourceNets_qf Mq x - sourceNets_qf Mq p| * rc ≤ 16 * C * rc :=
      mul_le_mul_of_nonneg_right h3 hrc0
    have h6 : 4 * lam * |sourceNets_qf Mq x - sourceNets_qf Mq p| * rc =
        8 * |sourceNets_qf Mq x - sourceNets_qf Mq p| := by
      rw [show 4 * lam * |sourceNets_qf Mq x - sourceNets_qf Mq p| * rc =
        4 * (lam * rc) * |sourceNets_qf Mq x - sourceNets_qf Mq p| by ring, hlr]
      ring
    linarith
  have hQx1 : |sourceNets_qf Mq x| ≤ 1 / 100 + 2 * rc * C := by
    have := abs_sub_abs_le_abs_sub (sourceNets_qf Mq x) (sourceNets_qf Mq p)
    linarith
  rw [hQe, hQx, abs_mul, abs_of_pos hβ, mul_comm]
  exact mul_le_mul_of_nonneg_right hQx1 hβ.le

/-- The metric comparison on one block of §9.1.10: if `R_{r'} ≥ 0`, `κ_{r'} > 0`,
`κ_s = κ_{r'}e^{−t/100}` with `0 ≤ t ≤ 1`, the net covers the `B_{r'}` unit sphere of `V`
within `B_{r'}`-distance `r ≤ 1/4`, and `|R_s − R_{r'}| ≤ 1/100` at the net points, then
`B_s ∈ [B_{r'}/2, 2B_{r'}]` on `V`. -/
theorem srcNets_blockComp (dr ds : RespData l) (κr t rc : ℝ) (V : Submodule ℂ (Site l → ℂ))
    {M : ℕ} (pt : Fin M → Site l → ℂ) (hR : ∀ ξ, 0 ≤ srcR dr ξ) (hκ : 0 < κr) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hrc0 : 0 ≤ rc) (hrc1 : rc ≤ 1 / 4) (hpt : ∀ i, pt i ∈ V)
    (hcov : ∀ x ∈ V, srcB dr κr x = 1 →
      ∃ i, srcB dr κr (pt i) = 1 ∧ srcB dr κr (x - pt i) ≤ rc ^ 2)
    (hnet : ∀ i, srcB dr κr (pt i) = 1 → |srcR ds (pt i) - srcR dr (pt i)| ≤ 1 / 100) :
    BlockComp dr ds κr (κr * Real.exp (-t / 100)) V :=
  by
  set Mq := gPr ds - gPr dr with hMq
  set C1 := (∑ a, ∑ c, ‖Mq a c‖) / κr with hC1
  have hC10 : 0 ≤ C1 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hκ.le
  have h0 : ∀ u ∈ V, |srcR ds u - srcR dr u| ≤ C1 * srcB dr κr u := fun u _ => by
    rw [nets_srcR_sub]
    refine (qf_crude Mq u).trans ?_
    have hB := nets_B_ge hR (κ := κr) u
    rw [hC1, div_mul_eq_mul_div, le_div_iff₀ hκ]
    have hs : 0 ≤ ∑ a, ∑ c, ‖Mq a c‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  have hiter : ∀ n : ℕ, ∀ u ∈ V,
      |srcR ds u - srcR dr u| ≤ (2 / 100 + C1 / 2 ^ n) * srcB dr κr u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      refine (h0 u hu).trans (mul_le_mul_of_nonneg_right ?_ (nets_B_nonneg hR hκ u))
      simp only [pow_zero, div_one]
      linarith
    | succ n ih =>
      intro u hu
      have hC : 0 ≤ 2 / 100 + C1 / 2 ^ n := by positivity
      refine (nets_step dr ds κr rc _ V pt hR hκ hrc0 hC hpt hcov hnet ih u hu).trans
        (mul_le_mul_of_nonneg_right ?_ (nets_B_nonneg hR hκ u))
      rw [pow_succ]
      have : 2 * rc * (2 / 100 + C1 / 2 ^ n) ≤ 1 / 2 * (2 / 100 + C1 / 2 ^ n) :=
        mul_le_mul_of_nonneg_right (by linarith) hC
      have e : C1 / (2 ^ n * 2) = 1 / 2 * (C1 / 2 ^ n) := by ring
      linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C1 / 2 ^ n ≤ 1 / 4 := by
    refine ⟨⌈4 * C1⌉₊, ?_⟩
    have h1 : 4 * C1 ≤ (⌈4 * C1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * C1⌉₊ : ℕ) : ℝ) < 2 ^ ⌈4 * C1⌉₊ := by
      exact_mod_cast Nat.lt_two_pow_self
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hexp1 : Real.exp (-t / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp2 : 1 - t / 100 ≤ Real.exp (-t / 100) := by
    have := Real.add_one_le_exp (-t / 100)
    linarith
  intro ξ hξ
  have hQ := hiter n ξ hξ
  have hB0 := nets_B_nonneg hR hκ ξ
  have hBS := nets_B_ge hR (κ := κr) ξ
  have hQ' : |srcR ds ξ - srcR dr ξ| ≤ (2 / 100 + 1 / 4) * srcB dr κr ξ :=
    hQ.trans (mul_le_mul_of_nonneg_right (by linarith) hB0)
  have hS : 0 ≤ ∑ a, ‖ξ a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk1 : κr * Real.exp (-t / 100) * ∑ a, ‖ξ a‖ ^ 2 ≤ κr * ∑ a, ‖ξ a‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hexp1 hκ.le
    nlinarith
  have hk2 : (κr - κr / 100) * ∑ a, ‖ξ a‖ ^ 2 ≤ κr * Real.exp (-t / 100) * ∑ a, ‖ξ a‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hS
    have : κr * (1 - 1 / 100) ≤ κr * Real.exp (-t / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ.le
    linarith
  rw [abs_le] at hQ'
  unfold srcB at hB0 hBS hQ' hk1 hk2 ⊢
  constructor <;> nlinarith

/-! ## Norms on the span -/

/-- Minkowski for the form `√Im(ξ*Mξ)` on a space where the form is positive definite. -/
private theorem nets_qf_tri (M : Matrix (Site l) (Site l) ℂ) (V : Submodule ℂ (Site l → ℂ))
    (hpos : ∀ u ∈ V, u ≠ 0 → 0 < sourceNets_qf M u) {a b : Site l → ℂ} (ha : a ∈ V)
    (hb : b ∈ V) :
    Real.sqrt (sourceNets_qf M (a + b)) ≤
      Real.sqrt (sourceNets_qf M a) + Real.sqrt (sourceNets_qf M b) := by
  have hnn : ∀ u ∈ V, 0 ≤ sourceNets_qf M u := fun u hu => by
    by_cases h : u = 0
    · rw [h, qf_zero]
    · exact (hpos u hu h).le
  by_cases ha0 : a = 0
  · rw [ha0, zero_add, qf_zero, Real.sqrt_zero, zero_add]
  by_cases hb0 : b = 0
  · rw [hb0, add_zero, qf_zero, Real.sqrt_zero, add_zero]
  have hqa := hpos a ha ha0
  have hqb := hpos b hb hb0
  set A := Real.sqrt (sourceNets_qf M a) with hAdef
  set B := Real.sqrt (sourceNets_qf M b) with hBdef
  have hA : 0 < A := Real.sqrt_pos.2 hqa
  have hB : 0 < B := Real.sqrt_pos.2 hqb
  have hA2 : A ^ 2 = sourceNets_qf M a := Real.sq_sqrt hqa.le
  have hB2 : B ^ 2 = sourceNets_qf M b := Real.sq_sqrt hqb.le
  set lam := B / A with hlam
  have hlam0 : 0 < lam := div_pos hB hA
  have hpol := qf_pol M lam a b
  have hpar := qf_par M a b
  have hpar2 := qf_par M ((lam : ℂ) • a) b
  rw [qf_smul] at hpar2
  have h1 : 0 ≤ sourceNets_qf M ((lam : ℂ) • a - b) := hnn _ (V.sub_mem (V.smul_mem _ ha) hb)
  have hl2 : lam ^ 2 * A ^ 2 = B ^ 2 := by
    rw [hlam, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hA.ne')]
  have hl1 : lam * (4 * A * B) = 4 * B ^ 2 := by
    rw [hlam]
    field_simp
  have key : lam * (sourceNets_qf M (a + b) - sourceNets_qf M (a - b)) ≤ lam * (4 * A * B) := by
    rw [← hpol, hl1]
    rw [← hA2] at hpar2
    rw [← hB2] at hpar2
    linarith
  have key2 := le_of_mul_le_mul_left key hlam0
  have hfin : sourceNets_qf M (a + b) ≤ (A + B) ^ 2 := by nlinarith
  calc Real.sqrt (sourceNets_qf M (a + b)) ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = A + B := Real.sqrt_sq (by positivity)

private theorem nets_qf_hom (M : Matrix (Site l) (Site l) ℂ) (r : ℝ) (u : Site l → ℂ) :
    Real.sqrt (sourceNets_qf M ((r : ℂ) • u)) = |r| * Real.sqrt (sourceNets_qf M u) := by
  rw [qf_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

omit [NeZero l] in
/-- Renormalization for a seminorm `σ` on `V`:
`σ(x/σ(x) − p/σ(p)) ≤ 2σ(x − p)/σ(x)`. -/
private theorem nets_renorm_sigma (σ : (Site l → ℂ) → ℝ) (V : Submodule ℂ (Site l → ℂ))
    (htri : ∀ a ∈ V, ∀ b ∈ V, σ (a + b) ≤ σ a + σ b)
    (hhom : ∀ (r : ℝ) (u : Site l → ℂ), σ ((r : ℂ) • u) = |r| * σ u) {x p : Site l → ℂ}
    (hx : x ∈ V) (hp : p ∈ V) (hx0 : 0 < σ x) (hp0 : 0 < σ p) :
    σ ((((σ x)⁻¹ : ℝ) : ℂ) • x - (((σ p)⁻¹ : ℝ) : ℂ) • p) ≤ 2 * σ (x - p) / σ x := by
  have hneg : σ (p - x) = σ (x - p) := by
    have := hhom (-1) (x - p)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_sub, abs_neg, abs_one,
      one_mul] at this
    exact this
  have hrev : |σ p - σ x| ≤ σ (x - p) := by
    have h1 := htri (x - p) (V.sub_mem hx hp) p hp
    have h2 := htri (p - x) (V.sub_mem hp hx) x hx
    rw [sub_add_cancel] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have he : (((σ x)⁻¹ : ℝ) : ℂ) • x - (((σ p)⁻¹ : ℝ) : ℂ) • p =
      (((σ x)⁻¹ : ℝ) : ℂ) • (x - p) + ((((σ x)⁻¹ - (σ p)⁻¹ : ℝ)) : ℂ) • p := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  rw [he]
  refine (htri _ (V.smul_mem _ (V.sub_mem hx hp)) _ (V.smul_mem _ hp)).trans ?_
  rw [hhom, hhom, abs_of_pos (inv_pos.2 hx0)]
  have hb : |(σ x)⁻¹ - (σ p)⁻¹| * σ p = |σ p - σ x| / σ x := by
    rw [show (σ x)⁻¹ - (σ p)⁻¹ = (σ p - σ x) / (σ x * σ p) by field_simp, abs_div,
      abs_of_pos (mul_pos hx0 hp0)]
    field_simp
  rw [hb, inv_mul_eq_div, ← add_div]
  gcongr
  linarith

private theorem nets_fact_four : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

attribute [local instance] nets_fact_four

/-- The weighted vector whose `ℓ⁴` norm is `‖·‖_{4,c}`. -/
def sourceNets_w4 (c : Site l → ℝ) (x : Site l → ℂ) : PiLp 4 (fun _ : Site l => ℂ) :=
  WithLp.toLp 4 fun a => ((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * x a

private theorem nets_wNorm_eq {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm 4 c x = ‖sourceNets_w4 c x‖ := by
  have h4 : (0 : ℝ) < (4 : ENNReal).toReal := by norm_num
  rw [PiLp.norm_eq_sum h4, wNorm]
  have e4 : (4 : ENNReal).toReal = 4 := by norm_num
  rw [e4]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [sourceNets_w4, PiLp.toLp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (hc a) _)]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos (hc a) _).le (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  norm_num

omit [NeZero l] in
private theorem nets_w4_sub (c : Site l → ℝ) (x y : Site l → ℂ) :
    sourceNets_w4 c (x - y) = sourceNets_w4 c x - sourceNets_w4 c y := by
  simp only [sourceNets_w4, ← WithLp.toLp_sub]
  congr 1
  funext a
  simp [mul_sub]

omit [NeZero l] in
private theorem nets_w4_smul (c : Site l → ℝ) (r : ℂ) (x : Site l → ℂ) :
    sourceNets_w4 c (r • x) = r • sourceNets_w4 c x := by
  simp only [sourceNets_w4, ← WithLp.toLp_smul]
  congr 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero l] in
private theorem nets_w4_zero (c : Site l → ℝ) : sourceNets_w4 c 0 = 0 := by
  simpa using nets_w4_smul c 0 0

private theorem nets_wNorm_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (r : ℝ)
    (x : Site l → ℂ) : wNorm 4 c ((r : ℂ) • x) = |r| * wNorm 4 c x := by
  rw [nets_wNorm_eq hc, nets_wNorm_eq hc, nets_w4_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs]

private theorem nets_sqSum_eq (z : Site l → ℂ) :
    Real.sqrt (sqSum z) = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private theorem nets_zj_sub (d : RespData l) (w : Site l → ℝ) (j : ℕ) (rev : Bool)
    (x y : Site l → ℂ) : zj d w j rev (x - y) = zj d w j rev x - zj d w j rev y := by
  funext a
  simp [zj, mulVec_sub, mul_sub]

private theorem nets_zj_smul (d : RespData l) (w : Site l → ℝ) (j : ℕ) (rev : Bool) (r : ℂ)
    (x : Site l → ℂ) : zj d w j rev (r • x) = r • zj d w j rev x := by
  funext a
  simp only [zj, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem nets_sqSum_smul (r : ℝ) (z : Site l → ℂ) :
    sqSum ((r : ℂ) • z) = r ^ 2 * sqSum z := by
  unfold sqSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem nets_pair_sub (G : Matrix (Site l) (Site l) ℂ) (v₁ v₂ w₁ w₂ : Site l → ℂ) :
    star v₁ ⬝ᵥ (G *ᵥ w₁) - star v₂ ⬝ᵥ (G *ᵥ w₂) =
      star (v₁ - v₂) ⬝ᵥ (G *ᵥ w₁) + star v₂ ⬝ᵥ (G *ᵥ (w₁ - w₂)) := by
  simp only [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
  ring

private theorem nets_pair_smul (G : Matrix (Site l) (Site l) ℂ) (r s : ℝ) (v w : Site l → ℂ) :
    star ((r : ℂ) • v) ⬝ᵥ (G *ᵥ ((s : ℂ) • w)) = (r : ℂ) * s * (star v ⬝ᵥ (G *ᵥ w)) := by
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    RCLike.star_def, Complex.conj_ofReal]
  ring

private theorem nets_srcB_zero (d : RespData l) (κ : ℝ) : srcB d κ 0 = 0 := by
  simp [srcB, srcR]

/-- The extension of the net bounds to the full sphere of §9.1.10: under the block
comparison, with caps `Ĥ` on all of `V` and a net covering the `B_{r'}` unit sphere of `V`
within `B_{r'}`-distance `r`, bounds `h` at the net points and net pairs give the sphere tests
on `V` with `h + 8rĤ` for `N_j/B`, `h + 16rĤ` for `F_j/B²` and `h + 8√2 rĤ` for the
components of `A_j/B_{η,ξ}`. -/
theorem srcNets_extend (dr ds : RespData l) (κr κs : ℝ) (φ : Site l → ℝ) (m₀ : ℕ)
    (V : Submodule ℂ (Site l → ℂ)) {M : ℕ} (pt : Fin M → Site l → ℂ) (rc : ℝ)
    (CN CF CA hN hF hA : ℕ → ℝ) (hR : ∀ ξ, 0 ≤ srcR dr ξ) (hκ : 0 < κr)
    (hmass : ∀ a, 0 < ds.mass a) (hrc : 0 ≤ rc) (hblock : BlockComp dr ds κr κs V)
    (hpt : ∀ i, pt i ∈ V)
    (hcov : ∀ x ∈ V, srcB dr κr x = 1 →
      ∃ i, srcB dr κr (pt i) = 1 ∧ srcB dr κr (x - pt i) ≤ rc ^ 2)
    (hcap : SphereTests ds κs φ m₀ CN CF CA V)
    (hnet : ∀ i, srcB dr κr (pt i) = 1 → ∀ rev : Bool, ∀ j ≤ m₀,
      (1 ≤ j → normN ds κs φ j rev (pt i) ≤ hN j) ∧ normF ds κs φ j rev (pt i) ≤ hF j ∧
      ∀ i', srcB dr κr (pt i') = 1 → 1 ≤ j →
        |(normA ds κs φ j rev (pt i') (pt i)).re| ≤ hA j ∧
          |(normA ds κs φ j rev (pt i') (pt i)).im| ≤ hA j) :
    SphereTests ds κs φ m₀ (fun j => hN j + 8 * rc * CN j) (fun j => hF j + 16 * rc * CF j)
      (fun j => hA j + 8 * Real.sqrt 2 * rc * CA j) V :=
  by
  set σ : (Site l → ℂ) → ℝ := fun u => Real.sqrt (srcB ds κs u) with hσ
  set ũ : (Site l → ℂ) → Site l → ℂ := fun u => (((σ u)⁻¹ : ℝ) : ℂ) • u with hũ
  have hBs_pos : ∀ u ∈ V, u ≠ 0 → 0 < srcB ds κs u := fun u hu hu0 => by
    have h1 := (hblock u hu).1
    have h2 := nets_B_pos hR hκ hu0
    linarith
  have hBs_nn : ∀ u ∈ V, 0 ≤ srcB ds κs u := fun u hu => by
    by_cases h : u = 0
    · rw [h, nets_srcB_zero]
    · exact (hBs_pos u hu h).le
  have htri : ∀ a ∈ V, ∀ b ∈ V, σ (a + b) ≤ σ a + σ b := fun a ha b hb => by
    simp only [hσ, nets_srcB_eq]
    exact nets_qf_tri _ V (fun u hu hu0 => by rw [← nets_srcB_eq]; exact hBs_pos u hu hu0) ha hb
  have hhom : ∀ (r : ℝ) (u : Site l → ℂ), σ ((r : ℂ) • u) = |r| * σ u := fun r u => by
    simp only [hσ, nets_srcB_eq]
    exact nets_qf_hom _ r u
  have hσpos : ∀ u ∈ V, u ≠ 0 → 0 < σ u := fun u hu hu0 => Real.sqrt_pos.2 (hBs_pos u hu hu0)
  have hσsq : ∀ u ∈ V, σ u ^ 2 = srcB ds κs u := fun u hu => Real.sq_sqrt (hBs_nn u hu)
  have hũV : ∀ u ∈ V, ũ u ∈ V := fun u hu => V.smul_mem _ hu
  have hσ1 : ∀ u ∈ V, u ≠ 0 → σ (ũ u) = 1 := fun u hu hu0 => by
    simp only [hũ]
    rw [hhom, abs_of_pos (inv_pos.2 (hσpos u hu hu0)), inv_mul_cancel₀ (hσpos u hu hu0).ne']
  -- the normalized variables at a nonzero vector of `V`
  set z : Bool → ℕ → (Site l → ℂ) → Site l → ℂ := fun rev j u => zj ds (lipW ds φ) j rev u with hz
  set A : Bool → ℕ → (Site l → ℂ) → (Site l → ℂ) → ℂ :=
    fun rev j v w => star v ⬝ᵥ (gj ds (lipW ds φ) j rev *ᵥ w) with hA'
  have hNeq : ∀ rev j, ∀ u ∈ V, u ≠ 0 → normN ds κs φ j rev u = sqSum (z rev j (ũ u)) :=
    fun rev j u hu hu0 => by
    simp only [hz, hũ, normN]
    rw [nets_zj_smul, nets_sqSum_smul, inv_pow, hσsq u hu, inv_mul_eq_div]
  have hFeq : ∀ rev j, ∀ u ∈ V, u ≠ 0 →
      normF ds κs φ j rev u = wNorm 4 ds.mass (z rev j (ũ u)) ^ 4 := fun rev j u hu hu0 => by
    simp only [hz, hũ, normF]
    rw [nets_zj_smul, nets_wNorm_smul hmass, abs_of_pos (inv_pos.2 (hσpos u hu hu0)), mul_pow,
      ← hσsq u hu, ← pow_mul, inv_pow, inv_mul_eq_div]
  have hAeq : ∀ rev j, ∀ v ∈ V, ∀ u ∈ V, v ≠ 0 → u ≠ 0 →
      normA ds κs φ j rev v u = A rev j (ũ v) (ũ u) := fun rev j v hv u hu hv0 hu0 => by
    simp only [hA', hũ, normA]
    rw [nets_pair_smul, Real.sqrt_mul (hBs_nn v hv)]
    have h1 := (hσpos v hv hv0).ne'
    have h2 := (hσpos u hu hu0).ne'
    simp only [hσ] at h1 h2 ⊢
    push_cast
    field_simp
  -- the net point next to a nonzero vector
  have happrox : ∀ ξ ∈ V, ξ ≠ 0 →
      ∃ i, srcB dr κr (pt i) = 1 ∧ σ (ũ ξ - ũ (pt i)) ≤ 4 * rc := fun ξ hξ hξ0 => by
    have hβ := nets_B_pos hR hκ hξ0
    set t := Real.sqrt (srcB dr κr ξ) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 hβ
    set x := ((t⁻¹ : ℝ) : ℂ) • ξ with hx
    have hxV : x ∈ V := V.smul_mem _ hξ
    have hBx : srcB dr κr x = 1 := by
      rw [nets_srcB_eq, hx, qf_smul, ← nets_srcB_eq, inv_pow, ht, Real.sq_sqrt hβ.le,
        inv_mul_cancel₀ hβ.ne']
    have hx0 : x ≠ 0 := fun h => by rw [h, nets_srcB_zero] at hBx; exact zero_ne_one hBx
    obtain ⟨i, hp1, hxp⟩ := hcov x hxV hBx
    refine ⟨i, hp1, ?_⟩
    have hpV := hpt i
    have hp0 : pt i ≠ 0 := fun h => by rw [h, nets_srcB_zero] at hp1; exact zero_ne_one hp1
    have hũx : ũ ξ = ũ x := by
      simp only [hũ, hx]
      rw [hhom, abs_of_pos (inv_pos.2 ht0), smul_smul, ← Complex.ofReal_mul]
      congr 2
      have := (hσpos ξ hξ hξ0).ne'
      field_simp
    rw [hũx]
    have hren := nets_renorm_sigma σ V htri hhom hxV hpV (hσpos x hxV hx0) (hσpos _ hpV hp0)
    refine hren.trans ?_
    have hxpV : x - pt i ∈ V := V.sub_mem hxV hpV
    have h1 : srcB ds κs (x - pt i) ≤ 2 * rc ^ 2 := by
      have := (hblock _ hxpV).2
      linarith
    have h2 : 1 / 2 ≤ srcB ds κs x := by
      have := (hblock _ hxV).1
      linarith
    have h3 : σ (x - pt i) ≤ 2 * rc * σ x := by
      simp only [hσ]
      rw [show 2 * rc * Real.sqrt (srcB ds κs x) = Real.sqrt ((2 * rc) ^ 2 * srcB ds κs x) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_iff₀ (hσpos x hxV hx0)]
    linarith
  -- the caps on all of `V`
  have hcN : ∀ rev j, 1 ≤ j → j ≤ m₀ → ∀ w ∈ V,
      Real.sqrt (sqSum (z rev j w)) ≤ Real.sqrt (CN j) * σ w := fun rev j hj1 hj w hw => by
    by_cases hw0 : w = 0
    · simp only [hz, hσ, hw0]
      rw [show zj ds (lipW ds φ) j rev 0 = 0 by funext a; simp [zj]]
      simp [sqSum, nets_srcB_zero]
    have hc := ((hcap w hw hw0 rev j hj).1 hj1)
    have hB := hBs_pos w hw hw0
    unfold normN at hc
    rw [div_le_iff₀ hB] at hc
    have hCN : 0 ≤ CN j := by
      have : 0 ≤ sqSum (zj ds (lipW ds φ) j rev w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    simp only [hz, hσ]
    rw [← Real.sqrt_mul hCN]
    exact Real.sqrt_le_sqrt hc
  have hcF : ∀ rev j, j ≤ m₀ → ∀ w ∈ V,
      wNorm 4 ds.mass (z rev j w) ≤ Real.sqrt (Real.sqrt (CF j)) * σ w := fun rev j hj w hw => by
    by_cases hw0 : w = 0
    · simp only [hz, hσ, hw0]
      rw [show zj ds (lipW ds φ) j rev 0 = 0 by funext a; simp [zj], nets_wNorm_eq hmass,
        nets_w4_zero, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hc := (hcap w hw hw0 rev j hj).2.1
    have hB := hBs_pos w hw hw0
    unfold normF at hc
    rw [div_le_iff₀ (pow_pos hB 2)] at hc
    have hW0 : 0 ≤ wNorm 4 ds.mass (zj ds (lipW ds φ) j rev w) := by
      rw [nets_wNorm_eq hmass]
      exact norm_nonneg _
    have hCF : 0 ≤ CF j := by
      have : 0 ≤ wNorm 4 ds.mass (zj ds (lipW ds φ) j rev w) ^ 4 := by positivity
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (pow_pos hB 2)
      linarith
    have hK : Real.sqrt (Real.sqrt (CF j)) ^ 4 = CF j := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hCF]
    simp only [hz, hσ]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have hs4 : Real.sqrt (srcB ds κs w) ^ 4 = srcB ds κs w ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hBs_nn w hw)]
    rw [mul_pow, hK, hs4]
    linarith
  have hcA : ∀ rev j, 1 ≤ j → j ≤ m₀ → ∀ v ∈ V, ∀ w ∈ V,
      ‖A rev j v w‖ ≤ Real.sqrt 2 * CA j * (σ v * σ w) := fun rev j hj1 hj v hv w hw => by
    by_cases hv0 : v = 0
    · simp [hA', hv0, hσ, nets_srcB_zero]
    by_cases hw0 : w = 0
    · simp [hA', hw0, hσ, nets_srcB_zero]
    obtain ⟨hre, him⟩ := (hcap w hw hw0 rev j hj).2.2 v hv hv0 hj1
    have hmax : ‖normA ds κs φ j rev v w‖ ≤ Real.sqrt 2 * CA j :=
      (Complex.norm_le_sqrt_two_mul_max _).trans
        (mul_le_mul_of_nonneg_left (max_le hre him) (Real.sqrt_nonneg _))
    have hd : 0 < σ v * σ w := mul_pos (hσpos v hv hv0) (hσpos w hw hw0)
    have heq : A rev j v w = normA ds κs φ j rev v w * ((σ v * σ w : ℝ) : ℂ) := by
      have hX : ((σ v * σ w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
      simp only [hσ] at hX
      simp only [hA', normA, hσ]
      rw [Real.sqrt_mul (hBs_nn v hv), div_mul_cancel₀ _ hX]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right hmax hd.le
  -- the three tests
  intro ξ hξ hξ0 rev j hj
  obtain ⟨i, hp1, hdist⟩ := happrox ξ hξ hξ0
  have hpV := hpt i
  have hp0 : pt i ≠ 0 := fun h => by rw [h, nets_srcB_zero] at hp1; exact zero_ne_one hp1
  obtain ⟨hnN, hnF, hnA⟩ := hnet i hp1 rev j hj
  have hũξV := hũV ξ hξ
  have hũpV := hũV _ hpV
  have hdV : ũ ξ - ũ (pt i) ∈ V := V.sub_mem hũξV hũpV
  have hrc4 : 0 ≤ 4 * rc := by positivity
  refine ⟨fun hj1 => ?_, ?_, fun η hη hη0 hj1 => ?_⟩
  · have hb := hnN hj1
    rw [hNeq rev j _ hpV hp0] at hb
    rw [hNeq rev j _ hξ hξ0]
    set K := Real.sqrt (CN j) with hKdef
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    set a := Real.sqrt (sqSum (z rev j (ũ ξ))) with ha
    set b := Real.sqrt (sqSum (z rev j (ũ (pt i)))) with hbd
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have haK : a ≤ K := by
      have := hcN rev j hj1 hj _ hũξV
      rwa [hσ1 ξ hξ hξ0, mul_one] at this
    have hbK : b ≤ K := by
      have := hcN rev j hj1 hj _ hũpV
      rwa [hσ1 _ hpV hp0, mul_one] at this
    have hab : |a - b| ≤ K * (4 * rc) := by
      have h1 : |a - b| ≤ Real.sqrt (sqSum (z rev j (ũ ξ - ũ (pt i)))) := by
        rw [ha, hbd, nets_sqSum_eq, nets_sqSum_eq, nets_sqSum_eq]
        simp only [hz]
        rw [nets_zj_sub, WithLp.toLp_sub]
        exact abs_norm_sub_norm_le _ _
      refine h1.trans ((hcN rev j hj1 hj _ hdV).trans ?_)
      exact mul_le_mul_of_nonneg_left hdist hK0
    have hCN : K ^ 2 = CN j := by
      have : 0 ≤ CN j := by
        have h1 := (hcap ξ hξ hξ0 rev j hj).1 hj1
        have h2 : 0 ≤ normN ds κs φ j rev ξ :=
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hBs_nn ξ hξ)
        linarith
      exact Real.sq_sqrt this
    have hsa : sqSum (z rev j (ũ ξ)) = a ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    have hsb : sqSum (z rev j (ũ (pt i))) = b ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hsa]
    rw [hsb] at hb
    have h1 : a ^ 2 - b ^ 2 ≤ |a - b| * (a + b) := by
      have := le_abs_self (a - b)
      nlinarith
    have h2 : |a - b| * (a + b) ≤ K * (4 * rc) * (2 * K) :=
      mul_le_mul hab (by linarith) (by positivity) (by positivity)
    nlinarith
  · have hb := hnF
    rw [hFeq rev j _ hpV hp0] at hb
    rw [hFeq rev j _ hξ hξ0]
    set K := Real.sqrt (Real.sqrt (CF j)) with hKdef
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    set a := wNorm 4 ds.mass (z rev j (ũ ξ)) with ha
    set b := wNorm 4 ds.mass (z rev j (ũ (pt i))) with hbd
    have ha0 : 0 ≤ a := by rw [ha, nets_wNorm_eq hmass]; exact norm_nonneg _
    have hb0 : 0 ≤ b := by rw [hbd, nets_wNorm_eq hmass]; exact norm_nonneg _
    have haK : a ≤ K := by
      have := hcF rev j hj _ hũξV
      rwa [hσ1 ξ hξ hξ0, mul_one] at this
    have hbK : b ≤ K := by
      have := hcF rev j hj _ hũpV
      rwa [hσ1 _ hpV hp0, mul_one] at this
    have hab : |a - b| ≤ K * (4 * rc) := by
      have h1 : |a - b| ≤ wNorm 4 ds.mass (z rev j (ũ ξ - ũ (pt i))) := by
        rw [ha, hbd, nets_wNorm_eq hmass, nets_wNorm_eq hmass, nets_wNorm_eq hmass]
        simp only [hz]
        rw [nets_zj_sub, nets_w4_sub]
        exact abs_norm_sub_norm_le _ _
      refine h1.trans ((hcF rev j hj _ hdV).trans ?_)
      exact mul_le_mul_of_nonneg_left hdist hK0
    have hCF : K ^ 4 = CF j := by
      have h0 : 0 ≤ CF j := by
        have := (hcap ξ hξ hξ0 rev j hj).2.1
        have hB := hBs_pos ξ hξ hξ0
        unfold normF at this
        have : 0 ≤ wNorm 4 ds.mass (zj ds (lipW ds φ) j rev ξ) ^ 4 / srcB ds κs ξ ^ 2 := by
          rw [nets_wNorm_eq hmass]
          positivity
        linarith
      rw [hKdef, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt h0]
    have h1 : a ^ 4 - b ^ 4 ≤ |a - b| * ((a + b) * (a ^ 2 + b ^ 2)) := by
      have e : a ^ 4 - b ^ 4 = (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h2 : (a + b) * (a ^ 2 + b ^ 2) ≤ (2 * K) * (2 * K ^ 2) := by
      have : a ^ 2 + b ^ 2 ≤ 2 * K ^ 2 := by nlinarith
      exact mul_le_mul (by linarith) this (by positivity) (by positivity)
    have h3 : |a - b| * ((a + b) * (a ^ 2 + b ^ 2)) ≤ K * (4 * rc) * ((2 * K) * (2 * K ^ 2)) :=
      mul_le_mul hab h2 (by positivity) (by positivity)
    have e2 : K * (4 * rc) * ((2 * K) * (2 * K ^ 2)) = 16 * rc * K ^ 4 := by ring
    rw [e2, hCF] at h3
    linarith
  · obtain ⟨i', hp1', hdist'⟩ := happrox η hη hη0
    have hpV' := hpt i'
    have hp0' : pt i' ≠ 0 := fun h => by rw [h, nets_srcB_zero] at hp1'; exact zero_ne_one hp1'
    obtain ⟨hre, him⟩ := hnA i' hp1' hj1
    have hũηV := hũV η hη
    have hũpV' := hũV _ hpV'
    rw [hAeq rev j _ hpV' _ hpV hp0' hp0] at hre him
    rw [hAeq rev j _ hη _ hξ hη0 hξ0]
    have hCA : 0 ≤ CA j := by
      have := ((hcap ξ hξ hξ0 rev j hj).2.2 η hη hη0 hj1).1
      exact (abs_nonneg _).trans this
    have hD : ‖A rev j (ũ η) (ũ ξ) - A rev j (ũ (pt i')) (ũ (pt i))‖ ≤
        8 * Real.sqrt 2 * rc * CA j := by
      simp only [hA']
      rw [nets_pair_sub]
      refine (norm_add_le _ _).trans ?_
      have h1 := hcA rev j hj1 hj _ (V.sub_mem hũηV hũpV') _ hũξV
      have h2 := hcA rev j hj1 hj _ hũpV' _ hdV
      simp only [hA'] at h1 h2
      rw [hσ1 ξ hξ hξ0, mul_one] at h1
      rw [hσ1 _ hpV' hp0', one_mul] at h2
      have hs : 0 ≤ Real.sqrt 2 * CA j := by positivity
      have h1' := h1.trans (mul_le_mul_of_nonneg_left hdist' hs)
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hdist hs)
      linarith
    have hDre := (Complex.abs_re_le_norm _).trans hD
    have hDim := (Complex.abs_im_le_norm _).trans hD
    rw [Complex.sub_re] at hDre
    rw [Complex.sub_im] at hDim
    constructor
    · have := abs_sub_abs_le_abs_sub (A rev j (ũ η) (ũ ξ)).re (A rev j (ũ (pt i')) (ũ (pt i))).re
      linarith
    · have := abs_sub_abs_le_abs_sub (A rev j (ũ η) (ũ ξ)).im (A rev j (ũ (pt i')) (ũ (pt i))).im
      linarith

end Anderson2D.Flow
