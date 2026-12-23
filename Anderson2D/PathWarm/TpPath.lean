module

public import Anderson2D.PathWarm.PathFirst
public import Anderson2D.PathWarm.PathGram

/-!
# Proposition 18

Proposition 18 [tp:path] and the propagation of a source on the transition range.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The propagation of a source on the transition range in base `𝔟` (proof of Proposition 18
[tp:path], and §24.5 [rg:sources] for paths): for any `kk` sites with `kk/K ≤ C_μ(1 + log
𝔪)𝔟^{−.01}`, any rate `r > 0`, any `δ > 0` and any source known at time zero with Gram the
identity on its range and `‖S‖² ≤ C₀Y`. The start event is that of Proposition 16 [tw:warm]
intersected with a source event, the tests and one source family are causal, the start fails with
probability at most `r`, every stage is rejected with conditional probability at most `r`, and on
every reached history the source after join `j` has `‖S‖² ≤ 8C₀Y`, `F ≤ f_j` and has lost at most
`δkk` directions. -/
def PathPropStmt (κ Cc : ℝ) : Prop :=
  ∃ Ca ϑ₁ cg : ℝ, 0 < Ca ∧ 0 < ϑ₁ ∧ 0 < cg ∧ ∀ C₀ Cμ Ab B₀ aρ r : ℝ, 1 ≤ C₀ → 0 < Cμ → 1 ≤ Ab →
    32 ≤ B₀ → 19 ≤ aρ → 0 < r →
  ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 1 ≤ L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ → ∀ δ : ℝ, 0 < δ →
  ∃ (jmax : ℕ) (Csp Ag 𝔪₀ : ℝ), 0 < Csp ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ (kk : ℕ) (p : Fin kk → Site l) (dim : ℝ) (q₀ : GridSpace (Site l) n Ωs → Src l kk), 1 ≤ kk →
    (kk : ℝ) / (𝔪 / m.im) ≤ Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) →
    Measurable[gridPast 0] q₀ →
    (∀ ω, let d := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      SrcGood d p (C₀ * m.im) (srcF d (q₀ ω).1) dim (q₀ ω)) →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  ∀ κc : Type, ∃ (StartS : Set (GridSpace (Site l) n Ωs))
    (Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs))
    (Q : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → GridSpace (Site l) n Ωs → Src l kk),
  TestCausal' Tests ∧ SrcCausal Q ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
  (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
  (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
  (∀ j ≤ N, Measurable[gridPast (k j)] (Q c j)) ∧
  ((∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  WarmConcl P k N
    (twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g distFam (k 0) ∩ startPot 𝔪 g (k 0) ∩ StartS)
    (Tests c) r r
    (fun j ω => SrcGood (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) p (8 * C₀ * m.im) (srcFj 𝔪 δ j)
      (dim - δ * kk) (Q c j ω))
    (fun _ => True))

/-- The family of the distances to sites, as a finite set with at most `l²` members. -/
theorem tp_fam (l : ℕ) [NeZero l] : ∃ Fam : Finset (Site l → ℝ),
    (∀ F ∈ Fam, LipOne F) ∧ (Fam : Set (Site l → ℝ)) = distFam (l := l) ∧
      (Fam.card : ℝ) ≤ (l : ℝ) ^ (2 : ℝ) := by
  have hc : ∀ u v : ZMod l, cyclicDist u v = (u - v).valMinAbs.natAbs := by
    intro u v
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub u v, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have htri : ∀ u v w : ZMod l, cyclicDist u w ≤ cyclicDist u v + cyclicDist v w := by
    intro u v w
    rw [hc, hc, hc, show u - w = (u - v) + (v - w) by ring]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have hsym : ∀ u v : ZMod l, cyclicDist u v = cyclicDist v u := fun u v => by
    unfold cyclicDist
    exact min_comm _ _
  have ht : ∀ x y z : Site l, torusDist x z ≤ torusDist x y + torusDist y z := fun x y z => by
    have h1 := htri x.1 y.1 z.1
    have h2 := htri x.2 y.2 z.2
    unfold torusDist
    omega
  have hs : ∀ x y : Site l, torusDist x y = torusDist y x := fun x y => by
    unfold torusDist
    rw [hsym x.1, hsym x.2]
  refine ⟨Finset.univ.image (fun x : Site l => fun z => (torusDist x z : ℝ)), ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hF
    refine ⟨fun _ => Nat.cast_nonneg _, fun y z => ?_⟩
    have h1 : (torusDist x y : ℝ) ≤ torusDist x z + torusDist y z := by
      exact_mod_cast hs y z ▸ ht x z y
    have h2 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
      exact_mod_cast ht x y z
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  · have h1 : (Finset.univ.image
        (fun x : Site l => fun z => (torusDist x z : ℝ))).card ≤ l * l := by
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    rw [Real.rpow_two, sq]
    exact_mod_cast h1

/-- The reached histories of an intersected start. -/
theorem tp_reached_start {Ω : Type*} (S T : Set Ω) (A : ℕ → Set Ω) (j : ℕ) :
    stageReached (S ∩ T) A j = stageReached S A j ∩ T := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change stageReached (S ∩ T) A j ∩ A j = stageReached S A j ∩ A j ∩ T
    rw [ih, Set.inter_right_comm]

/-- Tests that agree before stage `j` reach the same histories. -/
theorem tp_reached_congr {Ω : Type*} (S : Set Ω) (A B : ℕ → Set Ω) (N : ℕ)
    (h : ∀ j < N, A j = B j) : ∀ j ≤ N, stageReached S A j = stageReached S B j := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    change stageReached S A j ∩ A j = stageReached S B j ∩ B j
    rw [ih (by omega), h j (by omega)]

/-- The propagation from Proposition 16 [tw:warm], the source run of §16.4, and the first
proposal. -/
theorem path_prop_of (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hw : TwWarmStmtP κ Cc)
    (hs : SourceRunStmt) (hfirst : PathFirstStmt κ) : PathPropStmt κ Cc := by
  classical
  obtain ⟨Bs, CP, Ca, ϑ₁, cg, hBs, hCP, hCa, hϑ₁, hcg, hw⟩ := hw
  refine ⟨Ca, ϑ₁, cg, hCa, hϑ₁, hcg, ?_⟩
  intro C₀ Cμ Ab B₀ aρ r hC₀ hCμ hAb hB₀ haρ hr
  -- order: `r₁ = r/2`, `L₀^*(r₁)` and the threshold of Proposition 16, `C₁, C_Y`
  obtain ⟨Lr, hLr, hs⟩ := hs (r / 2) (by positivity)
  obtain ⟨Cm, Cv, hw⟩ := hw Ab hAb 0
  obtain ⟨aS, bS, Lw, haS, hbS, hb1, hLw, hw⟩ := hw B₀ 1 aρ 2 hB₀ one_pos haρ two_pos
  obtain ⟨C₁, hC₁, hst⟩ := path_states κ hκ CP B₀ hCP hB₀
  obtain ⟨CY, hCY, hrf⟩ := path_runFrame κ hκ
  refine ⟨aS, bS, max Lr Lw, haS, hbS, hb1, hLr.trans (le_max_left _ _), fun L₀ hL₀ δ hδ => ?_⟩
  have hL1 : 1 ≤ L₀ := (hLr.trans (le_max_left _ _)).trans hL₀
  obtain ⟨jmax, ϑ, C, Csp, A₁, m₁, hϑ, hCsp, hw⟩ := hw L₀ ((le_max_right _ _).trans hL₀)
  obtain ⟨m₂, hst⟩ := hst Cc Cμ Ab aρ Bs ϑ C aS bS L₀ 0 Cm hCμ hAb hϑ haS hbS hb1
  obtain ⟨m₃, hrf⟩ := hrf Ab B₀ hAb hB₀
  -- then `f_*`, and the first proposal with target `f_*`
  obtain ⟨fs, A₄, m₄, hfs, hfsδ, hs⟩ := hs C₁ CY Ab B₀ aρ 0.005 (2 * C₀) L₀ (δ / 2) hC₁ hCY hAb
    (by linarith) haρ (by norm_num) (by linarith) ((le_max_left _ _).trans hL₀) (by positivity)
  obtain ⟨A₅, m₅, hfirst⟩ := hfirst C₀ Cμ Ab B₀ aρ Ca ϑ₁ cg aS bS Csp L₀ jmax hC₀ hCμ hAb hB₀ haρ
    hCa hϑ₁ hcg haS hbS hb1 hCsp hL1 (δ / 2) fs (r / 2) (by positivity) hfs (by positivity)
  refine ⟨jmax, Csp, max A₁ (max A₄ A₅),
    max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max 1 (2 / r)))))), hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf kk p dim q₀ hkk hμ hq₀ hsrc ρ κc
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hg, hk⟩ := id hf
  have hl2 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ ((one_le_pow₀ hm6).trans hl32)
  have hfA : ∀ A' : ℝ, A' ≤ max A₁ (max A₄ A₅) → PathFrame κ Ab B₀ L₀ A' 𝔪 𝔟 l E m g N k :=
    fun A' hA' => ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm,
      le_trans hg (Real.rpow_le_rpow_of_exponent_le hl2 (by linarith)), hk⟩
  have hA1 := hfA A₁ (le_max_left _ _)
  have hA4 := hfA A₄ ((le_max_left _ _).trans (le_max_right _ _))
  have hA5 := hfA A₅ ((le_max_right _ _).trans (le_max_right _ _))
  have hinv : 𝔪 ^ (-(1 : ℝ)) ≤ r / 2 := by
    rw [Real.rpow_neg h𝔪0.le, Real.rpow_one, inv_le_comm₀ h𝔪0 (by positivity)]
    rwa [inv_div]
  have hinv0 : 0 ≤ 𝔪 ^ (-(1 : ℝ)) := by positivity
  obtain ⟨Fam, hF, hFd, hFc⟩ := tp_fam l
  obtain ⟨T, hTc, hT⟩ := hw 𝔪 𝔟 hm1 h𝔟 h𝔟2 hmb l hl hl32 hlB E hE m hm n Ωs P g
    hA1.2.2.2.2.2.2.2.2.1 Fam hF hFd.ge hFc N k hk κc
  obtain ⟨StartS, q, hSm, hqm, hSb, hSg⟩ := hfirst 𝔪 𝔟 hm5 l E m n Ωs P g N k hA5 kk p dim q₀ hkk
    hμ hq₀ hsrc
  obtain ⟨TS, Q, hTSc, hQc, hrun⟩ := hs 𝔪 𝔟 hm4 l E m n Ωs P g N k
    (hrf 𝔪 𝔟 L₀ A₄ hm3 l E m n g N k hA4) κc kk p q hkk hqm
  obtain ⟨hkm, -, -, -, -⟩ := hk
  refine ⟨StartS, fun c j => T c j ∩ if j < N then TS c j else Set.univ, Q, ?_, hQc, ?_⟩
  · intro c c' j ω h
    have h1 := hTc c c' j ω h
    have h2 := hTSc c c' j ω h
    by_cases hj : j < N
    · simp only [hj, ite_true]
      exact and_congr h1 h2
    · simp only [hj, ite_false]
      exact and_congr h1 Iff.rfl
  intro c hΦ hV
  constructor
  · -- measurability of the source family: the run on the empty start
    have he : ∀ j, stageReached (∅ : Set (GridSpace (Site l) n Ωs)) (fun _ => ∅) j = ∅ := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => exact Set.inter_empty _
    have hrej : ∀ j, stageRej (∅ : Set (GridSpace (Site l) n Ωs)) (fun _ => ∅) j = ∅ := fun j => by
      rw [stageRej, he, Set.empty_sdiff]
    refine (hrun c hΦ hV ∅ (fun _ => ∅) 0 0 le_rfl (fun j _ => ?_) (fun ω h => h.elim)
      (fun j _ ω h => ?_) (fun j _ ω h => ?_) (fun j _ F _ => ?_)).2.1
    · rw [he]; exact @MeasurableSet.empty _ (gridPast (k j))
    · rw [he] at h; exact h.elim
    · rw [he] at h; exact h.elim
    · rw [hrej, Set.inter_empty, measure_empty]; exact zero_le
  intro hA hG
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := hT c hΦ hV hA hG
  rw [hFd] at w1 w2 w4 w5
  set StartO : Set (GridSpace (Site l) n Ωs) :=
    twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g distFam (k 0) ∩ startPot 𝔪 g (k 0) with hSO
  have hSOm : MeasurableSet[gridPast (k 0)] (StartO ∩ StartS) := w2.inter hSm
  have hrO : ∀ j, stageReached (StartO ∩ StartS) (T c) j ⊆ stageReached StartO (T c) j :=
      fun j => by
    rw [tp_reached_start]; exact Set.inter_subset_left
  -- the ordinary rejection on the intersected start
  have hrej : ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (stageRej (StartO ∩ StartS) (T c) j) (𝔪 ^ (-(1 : ℝ))) := by
    intro j hj
    refine stb_jfb_mono ?_ (w4 j hj)
    exact Set.sdiff_subset_sdiff_left (hrO j)
  obtain ⟨r1, -, r3, r4⟩ := hrun c hΦ hV (StartO ∩ StartS) (T c) (𝔪 ^ (-(1 : ℝ)))
    (dim - δ / 2 * kk) hinv0
    (fun j _ => stageReached_measurable k hkm.monotone hSOm w3 j)
    (fun ω hω => by
      have h := hSg ω hω
      change SrcGood (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω 0) _ _ _ _ _
      rw [stagePreE_zero]
      exact h)
    (fun j hj ω hω => (hst 𝔪 𝔟 _ hm2 l E m n Ωs g N k hf κc c hA hG _ j ω hj
      (w5 j hj ω (hrO j hω))).1 j le_rfl)
    (fun j hj ω hω i hi => (hst 𝔪 𝔟 _ hm2 l E m n Ωs g N k hf κc c hA hG _ (j + 1) ω hj
      (w5 (j + 1) hj ω (hrO (j + 1) hω))).2 kk hμ j (Nat.lt_succ_self j) i hi)
    hrej
  -- the tests agree with those of the source run before stage `N`
  have hPe : ∀ j < N, (T c j ∩ if j < N then TS c j else Set.univ) = T c j ∩ TS c j :=
    fun j hj => by simp only [hj, ite_true]
  have hre := tp_reached_congr (StartO ∩ StartS)
    (fun j => T c j ∩ if j < N then TS c j else Set.univ) (fun j => T c j ∩ TS c j) N hPe
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  refine ⟨?_, hSOm, fun j => (w3 j).inter ?_, fun j hj => ?_, fun j hj ω hω => ?_,
    fun _ _ => trivial⟩
  · -- the start: the ordinary failure and the source failure add
    have h1 := hSb Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at h1
    have h2 : (gridMeasure P).real (StartO ∩ StartSᶜ) ≤ r / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h3 : (gridMeasure P).real StartO ≤
        (gridMeasure P).real (StartO ∩ StartS) + (gridMeasure P).real (StartO ∩ StartSᶜ) := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro ω hω
      by_cases h : ω ∈ StartS
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, h⟩
    linarith
  · split_ifs with hj
    · exact r1 j hj
    · exact MeasurableSet.univ
  · have h := r3 j hj
    refine stb_jfb_le (by linarith : 𝔪 ^ (-(1 : ℝ)) + r / 2 ≤ r) (stb_jfb_mono ?_ h)
    rintro ω ⟨h1, h2⟩
    refine ⟨hre j hj.le ▸ h1, fun h4 => h2 ?_⟩
    change ω ∈ T c j ∩ if j < N then TS c j else Set.univ
    rw [hPe j hj]
    exact h4
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := r4 j hj ω (hre j hj ▸ hω)
    refine ⟨g1, g2, g3, g4, fun v => (g5 v).trans_eq (by ring), g6.trans ?_, le_trans ?_ g7⟩
    · unfold srcFj
      have : (0 : ℝ) ≤ 0.995 ^ j := by positivity
      gcongr
      linarith
    · linarith

/-! ### A source from a free Gram, and the coordinate space of a source -/

/-- The restriction of a matrix to the sites of a list. -/
def tp_onSites {kk r : ℕ} (p : Fin kk → Site l) (S : Matrix (Site l) (Fin r) ℝ) :
    Matrix (Fin kk) (Fin r) ℝ := of fun i j => S (p i) j

/-- For distinct sites and a matrix supported on them, `Σ_x (Sv)_x f_x` is a sum over the list. -/
theorem tp_sum_sites {kk : ℕ} {p : Fin kk → Site l} (hp : Function.Injective p)
    (f : Site l → ℝ) (hf : ∀ x, (∀ i, p i ≠ x) → f x = 0) : ∑ x, f x = ∑ i, f (p i) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := p) (f := f) fun a _ b _ h => hp h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x fun i hi => hx ?_).symm
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩

/-- The Gram of a matrix supported on distinct sites is the Gram of its restriction. -/
theorem tp_gram_sites {kk r : ℕ} {p : Fin kk → Site l} (hp : Function.Injective p)
    (M : Matrix (Site l) (Site l) ℝ) (S : Matrix (Site l) (Fin r) ℝ)
    (hS : ∀ x, (∀ i, p i ≠ x) → ∀ j, S x j = 0) :
    Sᵀ * M * S = (tp_onSites p S)ᵀ * (of fun i j => M (p i) (p j)) * tp_onSites p S := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, tp_onSites, of_apply]
  rw [tp_sum_sites hp _ fun x hx => by rw [hS x hx b, mul_zero]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tp_sum_sites hp _ fun x hx => by rw [hS x hx a, zero_mul]]

/-- The orthogonal projection on a subspace of `ℝ^k` as a matrix. -/
theorem tp_proj {kk : ℕ} (W : Submodule ℝ (Fin kk → ℝ)) :
    ∃ P : Matrix (Fin kk) (Fin kk) ℝ, IsOrthProj P ∧ (∀ v, P *ᵥ v ∈ W) ∧
      (Module.finrank ℝ W : ℝ) ≤ P.rank := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (Fin kk → ℝ)
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin kk)) := W.comap e.toLinearMap
  let T : EuclideanSpace ℝ (Fin kk) →ₗ[ℝ] EuclideanSpace ℝ (Fin kk) :=
    (W'.starProjection : EuclideanSpace ℝ (Fin kk) →L[ℝ] EuclideanSpace ℝ (Fin kk)).toLinearMap
  let P : Matrix (Fin kk) (Fin kk) ℝ := Matrix.toEuclideanLin.symm T
  have hT : Matrix.toEuclideanLin P = T := LinearEquiv.apply_symm_apply _ _
  have hPv : ∀ v : Fin kk → ℝ, P *ᵥ v = (W'.starProjection (WithLp.toLp 2 v)).ofLp := fun v => by
    have h := congrArg (fun L => (L (WithLp.toLp 2 v)).ofLp) hT
    exact h
  have hPP : P * P = P := by
    refine Matrix.toEuclideanLin.injective ?_
    refine LinearMap.ext fun v => ?_
    have h1 : (Matrix.toEuclideanLin (P * P) v) =
        Matrix.toEuclideanLin P (Matrix.toEuclideanLin P v) := by
      simp [Matrix.toEuclideanLin]
    rw [h1, hT]
    change W'.starProjection (W'.starProjection v) = W'.starProjection v
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
  have hPs : P.IsSymm := by
    have h : (Matrix.toEuclideanLin P).IsSymmetric := by
      rw [hT]; exact W'.starProjection_isSymmetric
    have h2 := Matrix.isSymmetric_toEuclideanLin_iff.1 h
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h2
  refine ⟨P, ⟨hPs, hPP⟩, fun v => ?_, ?_⟩
  · rw [hPv]
    exact Submodule.starProjection_apply_mem W' (WithLp.toLp 2 v)
  · have h1 : W ≤ LinearMap.range P.mulVecLin := by
      intro w hw
      refine ⟨w, ?_⟩
      rw [Matrix.mulVecLin_apply, hPv]
      have : W'.starProjection (WithLp.toLp 2 w) = WithLp.toLp 2 w :=
        Submodule.starProjection_eq_self_iff.2 hw
      rw [this]
    rw [← Matrix.finrank_range_mulVecLin]
    exact_mod_cast Submodule.finrank_mono h1

/-- A real symmetric kernel with form at least `c > 0` on a space `W` of coordinates at distinct
sites gives a source with Gram the identity on `dim W` directions and `‖S‖² ≤ 1/c`. -/
theorem tp_source {kk : ℕ} {p : Fin kk → Site l} (hp : Function.Injective p) (d : RespData l)
    (hG : ∀ x z, d.G x z = d.G z x) {dim c : ℝ} (hc : 0 < c) (h : PathSubspace d.G p dim c)
    {B : ℝ} (hB : 1 / c ≤ B) : ∃ q : Src l kk, SrcGood d p B (srcF d q.1) dim q := by
  classical
  obtain ⟨W, hdim, hW⟩ := h
  obtain ⟨P, hP, hPW, hrank⟩ := tp_proj W
  let A₀ : Matrix (Fin kk) (Fin kk) ℝ := of fun i j => (d.G (p i) (p j)).im
  have hA₀ : A₀.IsSymm := by
    ext i j
    simp only [A₀, transpose_apply, of_apply]
    rw [hG]
  let A := P * A₀ * P
  have hPt : Pᵀ = P := hP.1
  have hA : A.IsSymm := by
    change (P * A₀ * P)ᵀ = _
    rw [transpose_mul, transpose_mul, hA₀.eq, hPt]
    exact (Matrix.mul_assoc _ _ _).symm
  have hPA : P * A = A := by
    change P * (P * A₀ * P) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.2]
  have hlow : ∀ v : Fin kk → ℝ, c * ∑ j, (P *ᵥ v) j ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := fun v => by
    refine (hW _ (hPW v)).trans_eq ?_
    have e : v ⬝ᵥ (A *ᵥ v) = (P *ᵥ v) ⬝ᵥ (A₀ *ᵥ (P *ᵥ v)) := by
      change v ⬝ᵥ ((P * A₀ * P) *ᵥ v) = _
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v P, ← mulVec_transpose, hPt]
    rw [e]
    simp only [dotProduct, mulVec, A₀, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => by ring
  obtain ⟨hNs, hPN, hNAN, hNn⟩ := srcNorm_spec hA hP hPA hc hlow
  set N := srcNorm A P with hN
  have hNP : N * P = N := by
    have h := congrArg Matrix.transpose hPN
    rwa [transpose_mul, hNs.eq, hPt] at h
  let S : Matrix (Site l) (Fin kk) ℝ := of fun x j => ∑ i, if p i = x then N i j else 0
  have hsupp : ∀ x, (∀ i, p i ≠ x) → ∀ j, S x j = 0 := fun x hx j => by
    simp only [S, of_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (hx i)]
  have hSp : tp_onSites p S = N := by
    ext i j
    simp only [tp_onSites, S, of_apply, hp.eq_iff]
    simp
  refine ⟨(S, P), hsupp, hP, ?_, ?_, fun v => ?_, le_rfl, hdim.trans hrank⟩
  · ext x j
    change (S * P) x j = S x j
    rw [Matrix.mul_apply]
    simp only [S, of_apply, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · conv_rhs => rw [← hNP]
      rw [Matrix.mul_apply]
    · simp
  · change Sᵀ * d.G.map Complex.im * S = P
    rw [tp_gram_sites hp _ S hsupp, hSp, hNs.eq]
    calc N * A₀ * N = N * P * A₀ * (P * N) := by rw [hNP, hPN]
      _ = N * A * N := by simp only [A, Matrix.mul_assoc]
      _ = P := hNAN
  · have h1 : ∑ x, (S *ᵥ v) x ^ 2 = ∑ i, (N *ᵥ v) i ^ 2 := by
      rw [tp_sum_sites hp _ fun x hx => by simp [mulVec, dotProduct, hsupp x hx]]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hSp]
      rfl
    rw [h1]
    exact (hNn v).trans (mul_le_mul_of_nonneg_right hB (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- (16.2) [pa:goal] from a source on distinct sites: the coordinate space of `S` has dimension at
least the rank of `P`, and `Im G ≥ 1/B` on it. -/
theorem tp_space {kk : ℕ} {p : Fin kk → Site l} (hp : Function.Injective p) {d : RespData l}
    {B f dim : ℝ} (hB : 0 < B) {q : Src l kk} (h : SrcGood d p B f dim q) :
    PathSubspace d.G p dim (1 / B) := by
  obtain ⟨hsupp, hP, hSP, hGr, hn, -, hdim⟩ := h
  obtain ⟨S, P⟩ := q
  dsimp only at hsupp hP hSP hGr hn hdim
  set M := tp_onSites p S with hM
  have hGr' : Mᵀ * (of fun i j => (d.G (p i) (p j)).im) * M = P := by
    rw [← hGr]
    exact (tp_gram_sites hp (d.G.map Complex.im) S hsupp).symm
  refine ⟨LinearMap.range M.mulVecLin, hdim.trans ?_, ?_⟩
  · have h1 : P.rank ≤ M.rank := by
      rw [← hGr']
      exact Matrix.rank_mul_le_right _ _
    rw [Matrix.finrank_range_mulVecLin]
    exact_mod_cast h1
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply]
    have hPt : Pᵀ = P := hP.1
    have hMP : M * P = M := by
      ext i j
      have := congrFun (congrFun hSP (p i)) j
      simpa [hM, tp_onSites, Matrix.mul_apply] using this
    have h1 : ∑ i, (M *ᵥ v) i ^ 2 ≤ B * ∑ j, (P *ᵥ v) j ^ 2 := by
      have h2 := hn (P *ᵥ v)
      rw [tp_sum_sites hp _ fun x hx => by simp [mulVec, dotProduct, hsupp x hx]] at h2
      refine le_trans (le_of_eq ?_) h2
      conv_lhs => rw [← hMP]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mulVec_mulVec]
      rfl
    have h3 : ∑ i, ∑ j, (M *ᵥ v) i * (d.G (p i) (p j)).im * (M *ᵥ v) j =
        ∑ j, (P *ᵥ v) j ^ 2 := by
      have e1 : ∑ i, ∑ j, (M *ᵥ v) i * (d.G (p i) (p j)).im * (M *ᵥ v) j =
          (M *ᵥ v) ⬝ᵥ ((of fun i j => (d.G (p i) (p j)).im) *ᵥ (M *ᵥ v)) := by
        simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun a _ => by ring
      have e2 : ∑ j, (P *ᵥ v) j ^ 2 = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by simp only [dotProduct, sq]
      rw [e1, e2, mulVec_mulVec, dotProduct_comm (M *ᵥ v), ← dotProduct_transpose_mulVec,
        mulVec_mulVec, dotProduct_mulVec (P *ᵥ v), ← mulVec_transpose, hPt, mulVec_mulVec, hP.2,
        ← Matrix.mul_assoc, hGr', dotProduct_comm]
    rw [h3, div_mul_eq_mul_div, one_mul, div_le_iff₀ hB, mul_comm]
    exact h1

/-! ### Proposition 18 -/

/-- The sites of a short-step path of `k` sites with `2k < l` are distinct. -/
theorem tp_path_inj {k : ℕ} (p : Fin k → Site l) (hp : IsShortPath p) (hk : 2 * k < l) :
    Function.Injective p := by
  obtain ⟨σ, hσ, h⟩ := hp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  -- the first coordinate advances by `1` or `2` in the direction `σ`
  have hadv : ∀ (d i : ℕ) (hi : i + d < k), ∃ a : ℕ, d ≤ a ∧ a ≤ 2 * d ∧
      (p ⟨i + d, hi⟩).1 = (p ⟨i, by omega⟩).1 + a * σ := by
    intro d
    induction d with
    | zero => exact fun i hi => ⟨0, le_rfl, le_rfl, by simp⟩
    | succ d ih =>
      intro i hi
      obtain ⟨a, h1, h2, h3⟩ := ih i (by omega)
      have hs := h (i + d) hi
      have hs1 : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 ∧
          (p ⟨i + d + 1, hi⟩ - p ⟨i + d, by omega⟩).1 = b * σ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hs | hs | hs | hs <;> rw [hs]
        · exact ⟨1, le_rfl, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, le_rfl, by simp⟩
        · exact ⟨1, le_rfl, by norm_num, by simp⟩
        · exact ⟨1, le_rfl, by norm_num, by simp⟩
      obtain ⟨b, hb1, hb2, hb3⟩ := hs1
      refine ⟨a + b, by omega, by omega, ?_⟩
      rw [Prod.fst_sub, h3] at hb3
      have := eq_add_of_sub_eq hb3
      change (p ⟨i + d + 1, hi⟩).1 = _
      rw [this]
      push_cast
      ring
  have hlt : ∀ i j : Fin k, i < j → p i ≠ p j := by
    intro i j hij he
    obtain ⟨a, h1, h2, h3⟩ := hadv (j - i) i (by omega)
    have hj : (⟨i + (j - i), by omega⟩ : Fin k) = j := Fin.ext (by simp only []; omega)
    rw [hj, ← he] at h3
    have h4 : (a : ZMod l) * σ = 0 := by simpa using h3.symm
    have h5 : (a : ZMod l) = 0 := by
      calc (a : ZMod l) = a * σ * σ := by rw [mul_assoc, hσ2, mul_one]
        _ = 0 := by rw [h4, zero_mul]
    rw [ZMod.natCast_eq_zero_iff] at h5
    have := Nat.le_of_dvd (by omega) h5
    omega
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (hlt i j h)
  · exact h
  · exact absurd he.symm (hlt j i h)

/-- The state at time zero is `Y⁻¹` times the free kernel, and it is symmetric. -/
theorem tp_free_G {𝔪 E : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hm : FreeRoot l E (1 / 𝔪) m) :
    (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G =
        ((m.im⁻¹ : ℝ) : ℂ) • freeKernel l (freeZ 𝔪 E m) ∧
      ∀ x z, (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G x z =
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G z x := by
  constructor
  · change ((m.im⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0)
      (fun _ => m))⁻¹ = _
    rw [(typicalImproveSteps_freePencil E (1 / 𝔪) (by positivity) m hm).1]
    rfl
  · have hs : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0) (fun _ => m))ᵀ =
        fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0) (fun _ => m) := by
      have hh : (hopping l)ᵀ = hopping l := by
        ext x y
        simp only [hopping, transpose_apply, of_apply]
        have e1 : ∀ v : Site l, (x = y + v) = (y = x - v) := fun v =>
          propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
        have e2 : ∀ v : Site l, (x = y - v) = (y = x + v) := fun v =>
          propext ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
        simp only [e1, e2]
        ring
      simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul,
        diagonal_transpose, transpose_one, hh]
    have h1 : ((fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0) (fun _ => m))⁻¹)ᵀ =
        (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar (1 / 𝔪) 0) (fun _ => m))⁻¹ := by
      rw [transpose_nonsing_inv, hs]
    exact fun x z => congrArg (((m.im⁻¹ : ℝ) : ℂ) * ·) (congrFun (congrFun h1 z) x)

/-- The source at time zero on a short-step path of `k ≤ 𝔪^{.99}` sites, from the free Gram
`path_gram`: the sites are distinct, `k/K ≤ C_μ(1 + log 𝔪)𝔟^{−.01}`, and there is a source with
Gram the identity on at least `c₁k` directions and `‖S‖² ≤ C₀Y`; `c₁, C₀, C_μ` depend on `κ` only.
-/
theorem path_source (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ c₁ C₀ Cμ : ℝ, 0 < c₁ ∧ 1 ≤ C₀ ∧ 0 < Cμ ∧
    ∀ Ab B₀ : ℝ, 1 ≤ Ab → 32 ≤ B₀ → ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 L₀ Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → 0 < m.im ∧
    (∀ kk : ℕ, (kk : ℝ) ≤ 𝔪 ^ (0.99 : ℝ) →
      (kk : ℝ) / (𝔪 / m.im) ≤ Cμ * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ))) ∧
    ∀ (kp : ℕ) (p : Fin kp → Site l), IsShortPath p → (kp : ℝ) ≤ 𝔪 ^ (0.99 : ℝ) →
      Function.Injective p ∧ ∃ q : Src l kp,
        let d := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
        SrcGood d p (C₀ * m.im) (srcF d q.1) (c₁ * kp) q := by
  obtain ⟨c₁, dκ, hc₁, hdκ, hgram⟩ := path_gram κ hκ
  obtain ⟨c, C, hc, hC, hfree⟩ := path_free κ hκ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = max 1 (4 / dκ) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C₀ := hC₀ ▸ le_max_left _ _
  have hC2 : 4 / dκ ≤ C₀ := hC₀ ▸ le_max_right _ _
  refine ⟨c₁, C₀, 4 * C, hc₁, hC1, by positivity, fun Ab B₀ hAb hB₀ => ?_⟩
  obtain ⟨m₂, hfree⟩ := hfree Ab B₀ hAb hB₀
  obtain ⟨m₃, hgram⟩ := hgram (max 1 (1 / c)) (le_max_left _ _)
  obtain ⟨m₄, h14, hsm⟩ := path_small 1 (3 * C) 1 1 (1 / 2) le_rfl (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max m₂ (max m₃ (max m₄ (max 2 (6 * C / κ)))), h14.trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
  intro 𝔪 𝔟 L₀ Ag h𝔪 l _ E m n g N k hf
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm2, hm3, hm4, hm5, hm6⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hκ0 := hκ.1
  obtain ⟨-, hlo, hhi, hre⟩ := hfree 𝔪 𝔟 L₀ Ag hm2 l E m n g N k hf
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hg, hk⟩ := hf
  have hY : 0 < m.im := hc.trans_le hlo
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  refine ⟨hY, ?_, ?_⟩
  · intro kk hkk
    have h1 : 𝔪 ^ (-(0.01 : ℝ)) ≤ 2 * 𝔟 ^ (-(0.01 : ℝ)) := by
      have h2 : (2 * 𝔪) ^ (-(0.01 : ℝ)) ≤ 𝔟 ^ (-(0.01 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟2 (by norm_num)
      rw [Real.mul_rpow (by norm_num) h𝔪0.le] at h2
      have h3 : (1 : ℝ) / 2 ≤ 2 ^ (-(0.01 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (-1 : ℝ) ≤ -(0.01 : ℝ))
        rw [Real.rpow_neg_one] at this
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h𝔪0.le (-(0.01 : ℝ)))
      linarith
    have h5 : (kk : ℝ) / 𝔪 ≤ 𝔪 ^ (-(0.01 : ℝ)) := by
      rw [div_le_iff₀ h𝔪0]
      refine hkk.trans_eq ?_
      rw [← Real.rpow_add_one h𝔪0.ne']
      norm_num
    have hb0 : 0 ≤ 𝔟 ^ (-(0.01 : ℝ)) := by positivity
    calc (kk : ℝ) / (𝔪 / m.im) = kk / 𝔪 * m.im := by field_simp
      _ ≤ (2 * 𝔟 ^ (-(0.01 : ℝ))) * (C * (2 + Real.log 𝔪)) :=
          mul_le_mul (h5.trans h1) hhi hY.le (by positivity)
      _ ≤ _ := by
          have : C * (2 + Real.log 𝔪) ≤ 2 * C * (1 + Real.log 𝔪) := by nlinarith
          nlinarith
  intro kp p hp hkp
  have hkp1 : (kp : ℝ) ≤ 𝔪 := hkp.trans
    ((Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans_eq (Real.rpow_one _))
  have hinj : Function.Injective p := by
    refine tp_path_inj p hp ?_
    have h1 : 2 * (kp : ℝ) < l := by
      have h2 : 𝔪 ^ 3 ≤ 𝔪 ^ 32 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      have h3 : 2 * 𝔪 < 𝔪 ^ 3 := by
        have h4 : 4 ≤ 𝔪 ^ 2 := by nlinarith
        calc 2 * 𝔪 < 4 * 𝔪 := by linarith
          _ ≤ 𝔪 ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right h4 h𝔪0.le
          _ = 𝔪 ^ 3 := by ring
      linarith
    exact_mod_cast h1
  refine ⟨hinj, ?_⟩
  have hzim : (freeZ 𝔪 E m).im = m.im / 𝔪 := Defs_freeZ_im 𝔪 E m
  have hz1 : |(freeZ 𝔪 E m).re| ≤ 4 - κ / 3 := by
    have h1 : C / 𝔪 ≤ κ / 6 := by
      rw [div_le_iff₀ hκ0] at hm6
      rw [div_le_iff₀ h𝔪0]
      linarith
    have h2 := abs_sub_abs_le_abs_sub (freeZ 𝔪 E m).re E
    linarith [hE.2]
  have hz2 : 1 / (max 1 (1 / c) * 𝔪) ≤ (freeZ 𝔪 E m).im := by
    rw [hzim, div_le_div_iff₀ (by positivity) h𝔪0]
    have h1 : 1 ≤ m.im * max 1 (1 / c) := by
      calc (1 : ℝ) = c * (1 / c) := by field_simp
        _ ≤ _ := mul_le_mul hlo (le_max_right _ _) (by positivity) hY.le
    nlinarith
  have hz3 : (freeZ 𝔪 E m).im ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := by
    have h1 := (hsm 𝔪 𝔪 hm4 h𝔪0 (by linarith) (by rw [Real.rpow_one])).2
    rw [hzim]
    have h2 : 𝔪 ^ (-(1 : ℝ)) = 1 / 𝔪 := by rw [Real.rpow_neg_one, one_div]
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right (hhi.trans ?_) h𝔪0.le
    nlinarith
  have hgr := hgram 𝔪 hm3 l hl ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) _ hz1 hz2 hz3 kp
    p hp hkp1
  obtain ⟨hG1, hG2⟩ := tp_free_G (l := l) h𝔪0 hm
  have hgr' : PathSubspace (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G p (c₁ * kp)
      (dκ / (4 * m.im)) := by
    obtain ⟨W, hW1, hW2⟩ := hgr
    refine ⟨W, hW1, fun v hv => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hW2 v hv) (inv_nonneg.2 hY.le)
    calc dκ / (4 * m.im) * ∑ i, v i ^ 2 = m.im⁻¹ * (dκ / 4 * ∑ i, v i ^ 2) := by field_simp
      _ ≤ _ := h1
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hG1, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
        ring
  exact tp_source hinj _ hG2 (by positivity) hgr' (B := C₀ * m.im) (by
    calc 1 / (dκ / (4 * m.im)) = 4 / dκ * m.im := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 hY.le)

/-- Proposition 18 [tp:path] over per-join cells and causal tests: `d_path` and `c_*` depend on
`κ` only and precede `C_c`; the start event is that of Proposition 16 [tw:warm] intersected with a
source event; the start fails with probability at most `1/2` and every stage is rejected with
conditional probability at most `1/2`; after the last correction (16.2) [pa:goal] holds on the
path with dimension at least `d_path·k`. -/
def TpPathStmt (κ : ℝ) : Prop :=
  ∃ dpath cs : ℝ, 0 < dpath ∧ 0 < cs ∧ ∀ Cc : ℝ, 0 < Cc →
  ∃ Ca ϑ₁ cg : ℝ, 0 < Ca ∧ 0 < ϑ₁ ∧ 0 < cg ∧
  ∀ B₀ Ab aρ : ℝ, 32 ≤ B₀ → 1 ≤ Ab → 19 ≤ aρ →
  ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (jmax : ℕ) (Csp Ag 𝔪₀ : ℝ), 0 < Csp ∧
  ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
  ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
  ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
  ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
  g.MeshCond ((l : ℝ) ^ 2) Ag →
  ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
  ∀ (kp : ℕ) (p : Fin kp → Site l), IsShortPath p → (kp : ℝ) ≤ 𝔪 ^ (0.99 : ℝ) →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  ∀ κc : Type, ∃ (StartS : Set (GridSpace (Site l) n Ωs))
    (Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs)),
    TestCausal' Tests ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
  (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
  (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
  (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  WarmConcl P k N
    (twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g distFam (k 0) ∩ startPot 𝔪 g (k 0) ∩ StartS)
    (Tests c) (1 / 2) (1 / 2) (fun _ _ => True)
    (fun ω => PathSubspace (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)).G p (dpath * kp) (cs / m.im))

/-- Proposition 18 [tp:path] from the propagation and the free Gram along the path. -/
theorem tp_path_of (κ : ℝ) (hκ : 0 < κ ∧ κ < 4)
    (hD : ∀ Cc : ℝ, 0 < Cc → PathPropStmt κ Cc) : TpPathStmt κ := by
  classical
  obtain ⟨c₁, C₀, Cμ, hc₁, hC1, hCμ, hsrc⟩ := path_source κ hκ
  refine ⟨c₁ / 2, 1 / (8 * C₀), by positivity, by positivity, fun Cc hCc => ?_⟩
  obtain ⟨Ca, ϑ₁, cg, hCa, hϑ₁, hcg, hD⟩ := hD Cc hCc
  refine ⟨Ca, ϑ₁, cg, hCa, hϑ₁, hcg, fun B₀ Ab aρ hB₀ hAb haρ => ?_⟩
  obtain ⟨aS, bS, L₀s, haS, hbS, hb1, hL₀s, hD⟩ := hD C₀ Cμ Ab B₀ aρ (1 / 2) hC1 hCμ hAb hB₀ haρ
    (by norm_num)
  refine ⟨aS, bS, L₀s, haS, hbS, hb1, by linarith, fun L₀ hL₀ => ?_⟩
  obtain ⟨jmax, Csp, Ag, m₁, hCsp, hD⟩ := hD L₀ hL₀ (c₁ / 2) (by positivity)
  obtain ⟨m₂, h12, hsrc⟩ := hsrc Ab B₀ hAb hB₀
  refine ⟨jmax, Csp, Ag, max m₁ m₂, hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl hl32 hlB E hE m hm n Ωs _ P _ g hg N k hk kp p hp hkp ρ κc
  obtain ⟨hm1, hm2⟩ := max_le_iff.1 h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := h12.trans hm2
  have hf : PathFrame κ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k :=
    ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hE, hm, hg, hk⟩
  obtain ⟨hY, hμ, hsrc⟩ := hsrc 𝔪 𝔟 L₀ Ag hm2 l E m n g N k hf
  obtain ⟨hinj, q, hq⟩ := hsrc kp p hp hkp
  rcases Nat.eq_zero_or_pos kp with hk0 | hkpos
  · -- the empty path: one site with the zero source
    subst hk0
    obtain ⟨StartS, Tests, Q, hTc, -, hT⟩ := hD 𝔪 𝔟 hm1 l E m n Ωs P g N k hf 1
      (fun _ => 0) 0 (fun _ => (0, 0)) le_rfl
      (hμ 1 (by simpa using Real.one_le_rpow h𝔪1 (by norm_num)))
      measurable_const (fun ω => by
        refine ⟨fun _ _ _ => rfl, ⟨by simp [Matrix.IsSymm], by simp⟩, by simp, by simp [srcGram],
          fun v => ?_, le_rfl, by simp⟩
        simp only [zero_mulVec, Pi.zero_apply]
        have : 0 ≤ C₀ * m.im * ∑ j, v j ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simpa using this) κc
    refine ⟨StartS, Tests, hTc, fun c' hΦ hV hA hG => ?_⟩
    obtain ⟨w1, w2, w3, w4, -, -⟩ := (hT c' hΦ hV).2 hA hG
    refine ⟨w1, w2, w3, w4, fun _ _ _ _ => trivial, fun ω _ => ⟨⊥, by simp, fun v _ => by simp⟩⟩
  · -- the source at time zero from the free Gram
    obtain ⟨StartS, Tests, Q, hTc, -, hT⟩ := hD 𝔪 𝔟 hm1 l E m n Ωs P g N k hf kp p (c₁ * kp)
      (fun _ => q) hkpos (hμ kp hkp) measurable_const (fun _ => hq) κc
    refine ⟨StartS, Tests, hTc, fun c' hΦ hV hA hG => ?_⟩
    obtain ⟨w1, w2, w3, w4, w5, -⟩ := (hT c' hΦ hV).2 hA hG
    refine ⟨w1, w2, w3, w4, fun _ _ _ _ => trivial, fun ω hω => ?_⟩
    have h := tp_space hinj (by positivity) (w5 N le_rfl ω hω)
    have e1 : c₁ * kp - c₁ / 2 * kp = c₁ / 2 * kp := by ring
    have e2 : 1 / (8 * C₀ * m.im) = 1 / (8 * C₀) / m.im := by rw [div_div]
    rwa [e1, e2] at h

/-- The propagation from Proposition 16 [tw:warm] and the source run of §16.4. -/
theorem path_prop (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hw : TwWarmStmtP κ Cc)
    (hs : SourceRunStmt) : PathPropStmt κ Cc :=
  path_prop_of κ hκ Cc hw hs (path_first κ hκ src_stepH)

/-- Proposition 18 [tp:path] from Proposition 16 [tw:warm] and the source run of §16.4. -/
theorem tp_path' (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (hw : ∀ Cc : ℝ, 0 < Cc → TwWarmStmtP κ Cc)
    (hs : SourceRunStmt) : TpPathStmt κ :=
  tp_path_of κ hκ fun Cc hCc => path_prop κ hκ Cc (hw Cc hCc) hs

end Anderson2D.PathWarm
