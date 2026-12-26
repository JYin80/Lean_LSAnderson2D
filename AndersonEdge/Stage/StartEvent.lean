module

public import AndersonEdge.Stage.EdgeFrame
public import AndersonEdge.Warm.Clean

/-!
# The start event of the warm stage (§18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped NNReal

noncomputable section

namespace AndersonEdge

/-- The bound of the potential at the node `k₀` is an event of the past at `k₀`. -/
theorem startPot_past {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (u γ : ℝ) (g : GridNodes n) (k₀ : ℕ) :
    MeasurableSet[gridPast k₀] (startPot (l := l) (Ωs := Ωs) u γ g k₀) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k₀
  have h : Measurable fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ k₀ ω x :=
    tsEvent_gridX_measurable g γ le_rfl
  have e : startPot (l := l) (Ωs := Ωs) u γ g k₀ =
      ⋂ x, {ω | |gridX g γ k₀ ω x| ≤ u ^ (-(0.4 : ℝ))} := by
    ext ω
    simp [startPot]
  rw [e]
  exact MeasurableSet.iInter fun x =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_iff.1 h x)) measurable_const

/-- The two-sided tail of a centred real Gaussian whose variance is at most `V`. -/
private theorem startEvent_gauss (v V : ℝ≥0) (hvV : v ≤ V) (hV : (0 : ℝ) < V) {t : ℝ}
    (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {y | t < |y|} ≤ 2 * Real.exp (-t ^ 2 / (2 * V)) := by
  have ha : 0 ≤ t / (V : ℝ) := div_nonneg ht hV.le
  have hmgf : ∀ s : ℝ, mgf id (gaussianReal 0 v) s ≤ Real.exp (V * s ^ 2 / 2) := fun s => by
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hvV) (sq_nonneg s)) zero_le_two)
  have hexp : Real.exp (-(t / V) * t) * Real.exp (V * (t / V) ^ 2 / 2) =
      Real.exp (-t ^ 2 / (2 * V)) := by
    rw [← Real.exp_add, show -(t / V) * t + V * (t / V) ^ 2 / 2 = -t ^ 2 / (2 * V) by
      field_simp
      ring]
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
  have h := (measureReal_mono (μ := gaussianReal 0 v) hsub).trans (measureReal_union_le _ _)
  linarith

/-- For `γu ≤ 1` the potential at one site and any node exceeds `u^{−.4}` with probability at most
`2 exp(−u^{.2}/2)`. -/
private theorem startEvent_site {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (k₀ : ℕ) {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hγu : γ * u ≤ 1) (x : Site l) :
    (gridMeasure P).real
        {ω : GridSpace (Site l) n Ωs | u ^ (-(0.4 : ℝ)) < |gridX g γ k₀ ω x|} ≤
      2 * Real.exp (-(u ^ (0.2 : ℝ) / 2)) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), (k : ℕ) = min k₀ n := ⟨⟨min k₀ n, by omega⟩, rfl⟩
  have hX : ∀ ω : GridSpace (Site l) n Ωs, gridX g γ k₀ ω x = gridX g γ k ω x := fun ω => by
    unfold gridX
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j : ℕ) < k₀) = ((j : ℕ) < (k : ℕ)) := propext (by have := j.isLt; omega)
    simp only [hj]
  have hmeas : Measurable fun (ω : GridSpace (Site l) n Ωs) (y : Site l) => gridX g γ k ω y :=
    (tsEvent_gridX_measurable g γ (le_refl (k : ℕ))).mono (gridPast_le _) le_rfl
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, v = (γ - remVar γ (g.time k)).toNNReal := ⟨_, rfl⟩
  have hlaw : MeasurePreserving (fun (ω : GridSpace (Site l) n Ωs) => gridX g γ k ω x)
      (gridMeasure P) (gaussianReal 0 v) :=
    (measurePreserving_eval (fun _ : Site l => gaussianReal 0 v) x).comp
      ⟨hmeas, hv ▸ gridX_law P g hγ k⟩
  have hvV : v ≤ γ.toNNReal := by
    rw [hv]
    refine Real.toNNReal_le_toNNReal (sub_le_self _ ?_)
    unfold remVar
    positivity
  have hs : MeasurableSet {y : ℝ | u ^ (-(0.4 : ℝ)) < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have e : {ω : GridSpace (Site l) n Ωs | u ^ (-(0.4 : ℝ)) < |gridX g γ k₀ ω x|} =
      (fun ω => gridX g γ k ω x) ⁻¹' {y : ℝ | u ^ (-(0.4 : ℝ)) < |y|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hX ω]
  rw [e, hlaw.measureReal_preimage hs.nullMeasurableSet]
  have hV : (0 : ℝ) < γ.toNNReal := by rwa [Real.coe_toNNReal _ hγ.le]
  refine (startEvent_gauss v _ hvV hV (Real.rpow_nonneg hu.le _)).trans ?_
  have ht2 : (u ^ (-(0.4 : ℝ))) ^ 2 = u ^ (0.2 : ℝ) / u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_sub_one hu.ne']
    norm_num
  rw [Real.coe_toNNReal _ hγ.le, ht2]
  have hp : 0 ≤ u ^ (0.2 : ℝ) := Real.rpow_nonneg hu.le _
  have h1 : u ^ (0.2 : ℝ) / 2 ≤ u ^ (0.2 : ℝ) / u / (2 * γ) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hp (by positivity) (by linarith)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  rw [neg_div]
  exact neg_le_neg h1

/-- For `γu ≤ 1` the potential at every node is at most `u^{−.4}` at every site, except with
probability `u^{−D_*}`: its variance at one site is at most `γ`. -/
theorem startPot_tail (B₀ DS : ℝ) : ∃ u₀ : ℝ, ∀ u γ : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    1 - u ^ (-DS) ≤ (gridMeasure P).real (startPot (l := l) (Ωs := Ωs) u γ g k₀) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |2 * B₀ + 2 + DS| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ abs_nonneg _
  refine ⟨(20 * c + 2) ^ 10, fun u γ hu hγ hγu l _ hl n Ωs _ P _ g k₀ => ?_⟩
  have hbase : 1 ≤ 20 * c + 2 := by linarith
  have hu1 : 1 ≤ u := (one_le_pow₀ hbase).trans hu
  have hu0 : 0 < u := by linarith
  -- the logarithm is below the power `u^{.2}`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = u ^ (0.1 : ℝ) := ⟨_, rfl⟩
  have hqc : 20 * c + 2 ≤ q := by
    have h1 : (20 * c + 2 : ℝ) = ((20 * c + 2) ^ 10) ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h1, hq]
    exact Real.rpow_le_rpow (by positivity) hu (by norm_num)
  have hq2 : u ^ (0.2 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have hlog : Real.log u ≤ 10 * q := by
    have h1 := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 0.1 by norm_num)
    rw [← hq] at h1
    refine h1.trans_eq ?_
    ring
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hkey : Real.log 2 + (2 * B₀ + 2 + DS) * Real.log u ≤ u ^ (0.2 : ℝ) / 2 := by
    have h1 : (2 * B₀ + 2 + DS) * Real.log u ≤ c * (10 * q) :=
      mul_le_mul (hc ▸ le_abs_self _) hlog hlog0 hc0
    have h2 : Real.log 2 ≤ q := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h3 : (20 * c + 2) * q ≤ q * q := mul_le_mul_of_nonneg_right hqc (by linarith)
    rw [hq2, sq]
    linarith
  -- union over the sites
  have hbad : (gridMeasure P).real (startPot (l := l) (Ωs := Ωs) u γ g k₀)ᶜ ≤ u ^ (-DS) := by
    have e : (startPot (l := l) (Ωs := Ωs) u γ g k₀)ᶜ =
        ⋃ x, {ω | u ^ (-(0.4 : ℝ)) < |gridX g γ k₀ ω x|} := by
      ext ω
      simp [startPot]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq, Nat.cast_mul]
    have hl2 : (l : ℝ) ^ 2 ≤ Real.exp ((2 * B₀ + 2) * Real.log u) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, Real.rpow_def_of_pos hu0]
      push_cast
      ring_nf
    rw [e]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun x _ => startEvent_site P g k₀ hu0 hγ hγu x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    refine (mul_le_mul_of_nonneg_right hl2 (by positivity)).trans ?_
    calc Real.exp ((2 * B₀ + 2) * Real.log u) * (2 * Real.exp (-(u ^ (0.2 : ℝ) / 2)))
        = Real.exp (Real.log 2 + (2 * B₀ + 2) * Real.log u - u ^ (0.2 : ℝ) / 2) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log two_pos]
          ring
      _ ≤ Real.exp (Real.log u * -DS) := Real.exp_le_exp.2 (by linarith)
      _ = u ^ (-DS) := (Real.rpow_def_of_pos hu0 _).symm
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hm : MeasurableSet (startPot (l := l) (Ωs := Ωs) u γ g k₀) :=
    gridPast_le k₀ _ (startPot_past u γ g k₀)
  rw [probReal_compl_eq_one_sub hm] at hbad
  linarith

/-- The start of the warm stage for the parameters of §17.1 with `E = 4 − d`: the free root exists
with the free data of §17.2, and on every grid with a node `k₀` at `s₀ = dExp log 𝔟` the start event
with the bound of the potential belongs to the past at `k₀`, has probability at least
`1 − u^{−D_*}`, and is not empty. The constants `c, C, C_a, ϑ₁` come before all others. -/
theorem warmStart_prob (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ (d₀ c C Ca ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < d₀ ∧ 0 < c ∧ 0 < C ∧ 0 < Ca ∧ 0 < ϑ₁ ∧
    ∀ Ab DS aρ aS bS CF : ℝ, 1 ≤ Ab → 0 < DS → 19 ≤ aρ → 0 < aS → 0 < bS → bS ≤ 1 → 0 < CF →
    ∀ jmax : ℕ, 0 < CspF Ab B₀ DS aρ aS bS CF jmax ∧ ∃ Ag : ℝ, ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
    ∃ m : ℂ, 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
      EdgeClean Ab B₀ c C u (edgeVar M T) 𝔟 l (4 - d) m ∧
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    k₀ ≤ n → gridTime g k₀ = dExp * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    let Start : Set (GridSpace (Site l) n Ωs) := edgeStart (4 - d) u
      (edgeVar M T) 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS
        (CspF Ab B₀ DS aρ aS bS CF jmax) jmax m g k₀ (Fam : Set (Site l → ℝ)) ∩
      startPot u (edgeVar M T) g k₀
    MeasurableSet[gridPast k₀] Start ∧ 1 - u ^ (-DS) ≤ (gridMeasure P).real Start ∧
      Start.Nonempty := by
  obtain ⟨d₀, c, C, Ca, ϑ₁, hd₀, hc, hC, hCa, hϑ₁, h⟩ := edge_clean B B₀ hB hB₀
  -- the spatial constant as a function of the parameters
  have hsel : ∀ (Ab DS aρ aS bS CF : ℝ) (jmax : ℕ), ∃ Csp : ℝ,
      1 ≤ Ab → 0 < DS → 19 ≤ aρ → 0 < aS → 0 < bS → bS ≤ 1 → 0 < CF → 0 < Csp ∧
      ∃ Ag : ℝ, ∀ᶠ u : ℝ in atTop,
      ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (L : ℕ) [NeZero L], Even L →
      u ^ 63 ≤ edgeVar M T * (L : ℝ) ^ 2 → (L : ℝ) ≤ u ^ (B₀ + 1) →
      ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab →
      ∃ m : ℂ, 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
        EdgeClean Ab B₀ c C u (edgeVar M T) 𝔟 L (4 - d) m ∧
      ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
      g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
      ∀ Fam : Finset (Site L → ℝ), FamOK Fam CF →
      1 - u ^ (-(DS + 1)) ≤ (gridMeasure P).real (EdgeGood (Ωs := Ωs) (4 - d) u (edgeVar M T) 𝔟 c
        (((L : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS Csp jmax m g (Fam : Set (Site L → ℝ))) := by
    intro Ab DS aρ aS bS CF jmax
    by_cases H : 1 ≤ Ab ∧ 0 < DS ∧ 19 ≤ aρ ∧ 0 < aS ∧ 0 < bS ∧ bS ≤ 1 ∧ 0 < CF
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
      obtain ⟨Csp, Ag, hCsp, hu⟩ := h Ab (DS + 1) aρ aS bS CF h1 (by linarith) h3 h4 h5 h6 h7 jmax
      exact ⟨Csp, fun _ _ _ _ _ _ _ => ⟨hCsp, Ag, hu⟩⟩
    · exact ⟨1, fun h1 h2 h3 h4 h5 h6 h7 => absurd ⟨h1, h2, h3, h4, h5, h6, h7⟩ H⟩
  choose F hF using hsel
  refine ⟨d₀, c, C, Ca, ϑ₁, fun Ab _ DS aρ aS bS CF jmax => F Ab DS aρ aS bS CF jmax,
    hd₀, hc, hC, hCa, hϑ₁, ?_⟩
  intro Ab DS aρ aS bS CF hAb hDS haρ haS hbS hbS1 hCF jmax
  obtain ⟨hCsp, Ag, hclean⟩ := hF Ab DS aρ aS bS CF jmax hAb hDS haρ haS hbS hbS1 hCF
  refine ⟨hCsp, Ag, ?_⟩
  obtain ⟨u₁, hlaw⟩ := edgeStart_law c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  obtain ⟨u₂, htail⟩ := startPot_tail B₀ (DS + 1)
  filter_upwards [hclean, eventually_ge_atTop u₁, eventually_ge_atTop u₂, eventually_ge_atTop 2]
    with u hu hu₁ hu₂ hu2
  intro M T d hP l _ hev hlow hup 𝔟 h𝔟 h𝔟u hub
  obtain ⟨m, hm1, hm2, hEC, hprob⟩ := hu M T d hP l hev hlow hup 𝔟 h𝔟 h𝔟u hub
  refine ⟨m, hm1, hm2, hEC, ?_⟩
  intro n Ωs _ P _ g k₀ hk hs hmesh Fam hFam Start
  have hu0 : 0 < u := by linarith
  -- the grid of the first `k₀` steps ends at `s₀`
  have hlast : (truncNodes g k₀).time (Fin.last (min k₀ n)) = dExp * Real.log 𝔟 := by
    rw [← hs, ← trunc_time g k₀ k₀ (le_min le_rfl hk), gridTime]
    refine congrArg (truncNodes g k₀).time (Fin.ext ?_)
    simp only [Fin.val_last]
    omega
  have h1 := hprob (min k₀ n) (truncΩ Ωs k₀) (fun i => P (Fin.castLE (truncLe k₀ n) i))
    (truncNodes g k₀) hlast (prop_trunc_mesh g k₀ hmesh) Fam hFam
  obtain ⟨hmS, hpS⟩ := hlaw u (edgeVar M T) 𝔟 hu₁ l (4 - d) m hEC n Ωs P g k₀ hk hs Ca ϑ₁ aS bS
    (F Ab DS aρ aS bS CF jmax) Fam
  rw [← hpS] at h1
  have h2 := htail u (edgeVar M T) hu₂ hEC.base.1 hEC.base.2.1 l hup n Ωs P g k₀
  have hmP := startPot_past (l := l) (Ωs := Ωs) u (edgeVar M T) g k₀
  have hmeas : MeasurableSet[gridPast k₀] Start := @MeasurableSet.inter _ (gridPast k₀) _ _ hmS hmP
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  -- the two failures
  have hpow : 2 * u ^ (-(DS + 1)) ≤ u ^ (-DS) := by
    have e : u ^ (-(DS + 1)) = u ^ (-DS) * u⁻¹ := by
      rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add hu0, Real.rpow_neg_one]
    have hinv : 2 * u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]
      exact hu2
    rw [e]
    nlinarith [Real.rpow_nonneg hu0.le (-DS)]
  have hprobS : 1 - u ^ (-DS) ≤ (gridMeasure P).real Start := by
    have h3 := measureReal_union_le (μ := gridMeasure P) (edgeStart (4 - d) u (edgeVar M T) 𝔟 c
      (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS (F Ab DS aρ aS bS CF jmax) jmax m g k₀
      (Fam : Set (Site l → ℝ)))ᶜ (startPot u (edgeVar M T) g k₀)ᶜ
    rw [← Set.compl_inter, probReal_compl_eq_one_sub (gridPast_le k₀ _ hmeas),
      probReal_compl_eq_one_sub (gridPast_le k₀ _ hmS),
      probReal_compl_eq_one_sub (gridPast_le k₀ _ hmP)] at h3
    linarith
  refine ⟨hmeas, hprobS, ?_⟩
  have hlt : u ^ (-DS) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  exact nonempty_of_measureReal_ne_zero (by linarith : 0 < (gridMeasure P).real Start).ne'

end AndersonEdge
