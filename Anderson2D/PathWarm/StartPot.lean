module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.PathWarm.TwWarmStmt

/-!
# The potential at the first join

The increment test on the first clean stage, its probability, and the statement of Proposition 16
[tw:warm] on it.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage
open scoped NNReal

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The event `startPot` belongs to the past at the first join. -/
theorem startPot_measurable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (𝔪 : ℝ) (g : GridNodes n) (k₀ : ℕ) :
    MeasurableSet[gridPast k₀] (startPot (l := l) (Ωs := Ωs) 𝔪 g k₀) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
  have h : Measurable fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g (1 / 𝔪) k₀ ω x :=
    tsEvent_gridX_measurable g (1 / 𝔪) le_rfl
  have e : startPot (l := l) (Ωs := Ωs) 𝔪 g k₀ =
      ⋂ x, {ω | |gridX g (1 / 𝔪) k₀ ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))} := by
    ext ω
    simp [startPot]
  rw [e]
  exact MeasurableSet.iInter fun x =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_iff.1 h x)) measurable_const

/-- The two-sided tail of a centred real Gaussian whose variance is at most `V`. -/
private theorem startPot_tail (v V : ℝ≥0) (hvV : v ≤ V) (hV : (0 : ℝ) < V) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {y | t < |y|} ≤ 2 * Real.exp (-t ^ 2 / (2 * V)) := by
  have ha : 0 ≤ t / (V : ℝ) := div_nonneg ht hV.le
  have hmgf : ∀ s : ℝ, mgf id (gaussianReal 0 v) s ≤ Real.exp (V * s ^ 2 / 2) := fun s => by
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hvV) (sq_nonneg s)) zero_le_two)
  have hexp : Real.exp (-(t / V) * t) * Real.exp (V * (t / V) ^ 2 / 2) =
      Real.exp (-t ^ 2 / (2 * V)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hup : (gaussianReal 0 v).real {y | t ≤ y} ≤ Real.exp (-t ^ 2 / (2 * V)) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) t ha
      (integrable_exp_mul_gaussianReal (t / V))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_pos _).le).trans_eq hexp
  have hlo : (gaussianReal 0 v).real {y | y ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * V)) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (t := -(t / V)) (-t) (neg_nonpos.2 ha)
      (integrable_exp_mul_gaussianReal (-(t / V)))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_pos _).le).trans_eq ?_
    rw [neg_sq, neg_neg, mul_neg, ← neg_mul]
    exact hexp
  have hsub : {y : ℝ | t < |y|} ⊆ {y | t ≤ y} ∪ {y | y ≤ -t} := by
    intro y (hy : t < |y|)
    rcases lt_abs.1 hy with h1 | h1
    · exact Or.inl h1.le
    · exact Or.inr (show y ≤ -t by linarith)
  calc (gaussianReal 0 v).real {y | t < |y|}
      ≤ (gaussianReal 0 v).real ({y | t ≤ y} ∪ {y | y ≤ -t}) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 v).real {y | t ≤ y} + (gaussianReal 0 v).real {y | y ≤ -t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * V)) + Real.exp (-t ^ 2 / (2 * V)) := add_le_add hup hlo
    _ = 2 * Real.exp (-t ^ 2 / (2 * V)) := (two_mul _).symm

/-- At one site the potential at any node, with `γ = 1/𝔪`, exceeds `𝔪^{−.4}` with probability at
most `2 exp(−𝔪^{.2}/2)`. -/
private theorem startPot_site {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ)
    {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) (x : Site l) :
    (gridMeasure P).real
        {ω : GridSpace (Site l) n Ωs | 𝔪 ^ (-(0.4 : ℝ)) < |gridX g (1 / 𝔪) k₀ ω x|} ≤
      2 * Real.exp (-(𝔪 ^ (0.2 : ℝ) / 2)) := by
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), (k : ℕ) = min k₀ n :=
    ⟨⟨min k₀ n, by omega⟩, rfl⟩
  have hX : ∀ ω : GridSpace (Site l) n Ωs,
      gridX g (1 / 𝔪) k₀ ω x = gridX g (1 / 𝔪) k ω x := fun ω => by
    unfold gridX
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j : ℕ) < k₀) = ((j : ℕ) < (k : ℕ)) := propext (by have := j.isLt; omega)
    simp only [hj]
  have hmeas : Measurable fun (ω : GridSpace (Site l) n Ωs) (y : Site l) =>
      gridX g (1 / 𝔪) k ω y :=
    (tsEvent_gridX_measurable g (1 / 𝔪) (le_refl (k : ℕ))).mono (gridPast_le _) le_rfl
  set v : ℝ≥0 := (1 / 𝔪 - remVar (1 / 𝔪) (g.time k)).toNNReal with hv
  have hlaw : MeasurePreserving (fun (ω : GridSpace (Site l) n Ωs) => gridX g (1 / 𝔪) k ω x)
      (gridMeasure P) (gaussianReal 0 v) :=
    (measurePreserving_eval (fun _ : Site l => gaussianReal 0 v) x).comp
      ⟨hmeas, gridX_law P g hγ k⟩
  have hvV : v ≤ (1 / 𝔪).toNNReal := by
    refine Real.toNNReal_le_toNNReal (sub_le_self _ ?_)
    unfold remVar
    positivity
  have hs : MeasurableSet {y : ℝ | 𝔪 ^ (-(0.4 : ℝ)) < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have e : {ω : GridSpace (Site l) n Ωs | 𝔪 ^ (-(0.4 : ℝ)) < |gridX g (1 / 𝔪) k₀ ω x|} =
      (fun ω => gridX g (1 / 𝔪) k ω x) ⁻¹' {y : ℝ | 𝔪 ^ (-(0.4 : ℝ)) < |y|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hX ω]
  rw [e, hlaw.measureReal_preimage hs.nullMeasurableSet]
  have hV : (0 : ℝ) < (1 / 𝔪).toNNReal := by rwa [Real.coe_toNNReal _ hγ.le]
  refine (startPot_tail v _ hvV hV (Real.rpow_nonneg h𝔪.le _)).trans_eq ?_
  have ht2 : (𝔪 ^ (-(0.4 : ℝ))) ^ 2 = 𝔪 ^ (0.2 : ℝ) / 𝔪 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪.le, ← Real.rpow_sub_one h𝔪.ne']
    norm_num
  rw [Real.coe_toNNReal _ hγ.le, neg_div, ht2]
  congr 3
  field_simp

/-- The event `startPot` has probability at least `1 − 𝔪^{−D_*}`: the variance of the potential is
at most `1/𝔪`, and the side is at most `𝔪^{B₀+1}`. -/
theorem startPot_prob (B₀ DS : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real (startPot (l := l) (Ωs := Ωs) 𝔪 g k₀) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |2 * B₀ + 2 + DS| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ abs_nonneg _
  refine ⟨(20 * c + 2) ^ 10, fun 𝔪 h𝔪 l _ hl n Ωs _ P _ g k₀ => ?_⟩
  have hbase : 1 ≤ 20 * c + 2 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := (one_le_pow₀ hbase).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  -- the logarithm is below the power `𝔪^{.2}`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔪 ^ (0.1 : ℝ) := ⟨_, rfl⟩
  have hqc : 20 * c + 2 ≤ q := by
    have h1 : (20 * c + 2 : ℝ) = ((20 * c + 2) ^ 10) ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h1, hq]
    exact Real.rpow_le_rpow (by positivity) h𝔪 (by norm_num)
  have hq2 : 𝔪 ^ (0.2 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hlog : Real.log 𝔪 ≤ 10 * q := by
    have h1 := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 0.1 by norm_num)
    rw [← hq] at h1
    refine h1.trans_eq ?_
    ring
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hkey : Real.log 2 + (2 * B₀ + 2 + DS) * Real.log 𝔪 ≤ 𝔪 ^ (0.2 : ℝ) / 2 := by
    have h1 : (2 * B₀ + 2 + DS) * Real.log 𝔪 ≤ c * (10 * q) :=
      mul_le_mul (hc ▸ le_abs_self _) hlog hlog0 hc0
    have h2 : Real.log 2 ≤ q := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h3 : (20 * c + 2) * q ≤ q * q := mul_le_mul_of_nonneg_right hqc (by linarith)
    rw [hq2, sq]
    linarith
  -- union over the sites
  have hbad : (gridMeasure P).real (startPot (l := l) (Ωs := Ωs) 𝔪 g k₀)ᶜ ≤ 𝔪 ^ (-DS) := by
    have e : (startPot (l := l) (Ωs := Ωs) 𝔪 g k₀)ᶜ =
        ⋃ x, {ω | 𝔪 ^ (-(0.4 : ℝ)) < |gridX g (1 / 𝔪) k₀ ω x|} := by
      ext ω
      simp [startPot]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq, Nat.cast_mul]
    have hl2 : (l : ℝ) ^ 2 ≤ Real.exp ((2 * B₀ + 2) * Real.log 𝔪) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le, Real.rpow_def_of_pos h𝔪0]
      congr 1
      push_cast
      ring
    rw [e]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun x _ => startPot_site P g k₀ h𝔪0 x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    refine (mul_le_mul_of_nonneg_right hl2 (by positivity)).trans ?_
    calc Real.exp ((2 * B₀ + 2) * Real.log 𝔪) * (2 * Real.exp (-(𝔪 ^ (0.2 : ℝ) / 2)))
        = Real.exp (Real.log 2 + (2 * B₀ + 2) * Real.log 𝔪 - 𝔪 ^ (0.2 : ℝ) / 2) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log two_pos]
          ring
      _ ≤ Real.exp (Real.log 𝔪 * -DS) := Real.exp_le_exp.2 (by linarith)
      _ = 𝔪 ^ (-DS) := (Real.rpow_def_of_pos h𝔪0 _).symm
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hm : MeasurableSet (startPot (l := l) (Ωs := Ωs) 𝔪 g k₀) :=
    gridPast_le k₀ _ (startPot_measurable 𝔪 g k₀)
  rw [probReal_compl_eq_one_sub hm] at hbad
  linarith

/-- The statement of Proposition 16 [tw:warm] with the start event `twStart' ∩ startPot`: the
physical increment bound `𝔪^{−.4}` holds also on the first clean stage. -/
def TwWarmStmtP (κ Cc : ℝ) : Prop :=
    ∃ Bs CP Ca ϑ₁ cg : ℝ, 0 < Bs ∧ 0 < CP ∧ 0 < Ca ∧ 0 < ϑ₁ ∧ 0 < cg ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ Cm Cv : ℕ → ℝ,
    ∀ B₀ DS aρ CF : ℝ, 32 ≤ B₀ → 0 < DS → 19 ≤ aρ → 0 < CF →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ (jmax : ℕ) (ϑ C Csp Ag 𝔪₀ : ℝ), 0 < ϑ ∧ 0 < Csp ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ κc : Type, ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ →
      Set (GridSpace (Site l) n Ωs), TestCausal' Tests ∧
    ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω
      (stagePre' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω j)) →
    (∀ j ω, j ≤ N →
      CellGeom (stagePre' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω j) (c.cell j) Cc) →
    WarmConcl P k N
      (twStart' E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS Csp jmax m g (Fam : Set (Site l → ℝ))
        (k 0) ∩
        startPot 𝔪 g (k 0)) (Tests c) (𝔪 ^ (-DS)) (𝔪 ^ (-DS))
      (TwPrefix' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k
        (Fam : Set (Site l → ℝ)) Mo Cm)
      (fun ω => SpatialEnd (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω (k N)) aS bS 1 C ∧
        ∀ v' : ℕ, v' ≤ Mo →
          TerminalEnd (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω (k N)) v' (Cv v'))

end Anderson2D.PathWarm
