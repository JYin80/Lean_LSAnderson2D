module

public import Anderson2D.ListTests.Geometry
public import Anderson2D.ListTests.OfFail
public import Anderson2D.Return.Joint

/-!
# The joint failure of separated tests

(29.3) [low:D:3]: the ordinary level of §25.7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Lists Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

variable {L : ℕ} [NeZero L]

/-- The prescribed pairs of §25.7 for a support `F`: the site set of a list rooted in `F` and a
subset with at least a sixth of its sites. A function of `F` only. -/
def listPairs (L : ℕ) [NeZero L] (nn h Hb : ℕ) (F : Finset (Site L)) :
    Finset (Finset (Site L) × Finset (Site L)) := by
  classical
  exact Finset.univ.filter fun p => ∃ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), toSite L root ∈ F ∧
    IsListFrom root nn h Hb D ∧ p.1 = listSet L D ∧ p.2 ⊆ p.1 ∧ D.length ≤ 6 * p.2.card

/-- The projection of a list to the torus keeps the number of its sites. -/
private lemma ordJoint_card_listSet {root : ℤ × ℤ} {nn h Hb : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root nn h Hb D) (hL : 2 * nn * (2 * h + 1) < L) :
    (listSet L D).card = D.length := by
  rw [listSet, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hD.nodup]
  intro a ha b hb hab
  exact hD.injOn_toSite hL (by simpa using ha) (by simpa using hb) hab

/-- **O8**, ordinary level, (29.3) [low:D:3]: given any past event at the start `kτ ≤ τT` of the
window, `z` prescribed separated components all fail their inverse tests on the common event with
probability at most `exp(−(τ/96000) z T k_j)`, `k_j = nH`. Assembled from O7, the protected spaces
of O3, `coord_inter` and `joint_failure'` at `d₁ = 1/8000`. The state is in the units (11.1)
[intro:units]: `K = 𝔪/Y`, `Y ≥ c_Y`, and `Href` is the scaled matrix. -/
theorem ord_joint (hO7 : ListOfFail) {τ α cY : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hα : 0 < α)
    (hα' : α ≤ τ / 10 ^ 5) (hcY : 0 < cY) :
    ∃ T₀ : ℝ, ∀ T K γ Y : ℝ, T₀ ≤ T → cY ≤ Y → 1 ≤ K → γ = 1 / K →
    K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ) →
    ∀ (L : ℕ) [NeZero L] (nn h Hb r : ℕ), (nn : ℝ) ≤ τ / 200 * T / 10 → τ * T / 2000 - 1 ≤ nn →
    2 ≤ Hb → 2 * Hb ≤ h → 40 * nn * h + 40 * h < L → 2 * nn * (2 * h + 1) < L →
    (r : ℝ) ≤ (1 / 8000) / 72 * (nn * Hb : ℕ) →
    Real.log (Fintype.card (Site L)) ≤ Real.exp T →
    ∀ (n : ℕ) (g : GridNodes n) (kτ kT : Fin (n + 1)), kτ < kT → g.time kτ ≤ τ * T →
    g.time kT = T → ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (z : ℕ)
    (F A : Fin z → GridSpace (Site L) n Ωs → Finset (Site L))
    (Δ : Fin z → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (Href : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (d : GridSpace (Site L) n Ωs → RespData L) (V : GridSpace (Site L) n Ωs → Site L → ℝ)
    (Good : Set (GridSpace (Site L) n Ωs)),
    let Fail : Fin z → Set (GridSpace (Site L) n Ωs) := fun i =>
      {ω | ¬ ∀ x, InverseTests (d ω) (Δ i ω) (F i ω) x (Real.exp (5 * τ * T))
        (Real.exp (-(2 * τ * T)))}
    (∀ i s, MeasurableSet[gridPast kτ] {ω | F i ω = s}) →
    (∀ i s, MeasurableSet[gridPast kτ] {ω | A i ω = s}) →
    (∀ i ω, (F i ω).Nonempty) → (∀ i ω, F i ω ⊆ A i ω) →
    (∀ i ω, ((A i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ)) →
    (∀ i ω, RealSym (Δ i ω)) → (∀ i ω x y, x ∉ F i ω ∨ y ∉ F i ω → Δ i ω x y = 0) →
    (∀ i ω, (Δ i ω).rank ≤ r) →
    (∀ i ω, OpNormLe (Δ i ω) (Real.exp (α * T) ^ (1 / 10 : ℝ))) →
    (∀ ω i j, i ≠ j → ∀ x ∈ A i ω, ∀ y ∈ A j ω, Real.exp (10 * T) / 2 ≤ (torusDist x y : ℝ)) →
    (∀ i ω (root : ℤ × ℤ) (D : List (ℤ × ℤ)), toSite L root ∈ F i ω → IsListFrom root nn h Hb D →
      listSet L D ⊆ A i ω) →
    MeasurableSet Good → (∀ i, MeasurableSet (Fail i)) →
    (∀ ω ω', JointAgreeOffBlocks kτ kT (fun i => A i ω) ω ω' →
      (∀ i, Δ i ω' = Δ i ω) ∧
      Href ω - diagonal (fun x => (jointXinc g γ 1 kτ kT ω x : ℂ)) =
        Href ω' - diagonal (fun x => (jointXinc g γ 1 kτ kT ω' x : ℂ))) →
    (∀ ω ∈ Good, JointGood' (d ω) (Href ω) (Real.exp (α * T)) T ∧
      (d ω).β = K⁻¹ * Real.exp (-T) ∧
      (∀ x, |jointXinc g γ 1 kτ kT ω x| ≤ K * Real.exp (-(τ * T / 2))) ∧
      ∀ i, BufferOK (d ω) (Href ω) (Δ i ω) (F i ω) (A i ω) Y (V ω) nn h
          (20 * nn * h + 20 * h) 0 ∧
        ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), toSite L root ∈ F i ω → IsListFrom root nn h Hb D →
          ListSpace (d ω) D (τ / 200 * T / 2)) →
    JointFailureBound (gridMeasure P) (gridPast kτ) (Good ∩ ⋂ i, Fail i)
      (Real.exp (-(τ / 96000 * z * T * (nn * Hb : ℕ)))) := by
  obtain ⟨T₁, hO7⟩ := hO7 τ α cY hτ hτ' hα hα' hcY
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈24 * (3 * τ + 7) / ((1 / 8000 : ℝ) * τ)⌉₊ := ⟨_, rfl⟩
  refine ⟨max T₁ (max (max (30 / τ) (2 / α)) (2000 * (k₀ + 1) / τ)), ?_⟩
  intro T K γ Y hT hY hK hγ hKZ L _ nn h Hb r hn hn' hHb hh hL hL' hr hlog n g kτ kT hτk hgτ hgT Ωs
    _ P _ z F A Δ Href d V Good Fail hFm hAm hF hFA hAc hΔ hΔF hΔr hΔn hsep hbuf hGood hFail hH1 hG
  simp only [max_le_iff] at hT
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT2.1
  have hkk : k₀ ≤ nn * Hb := by
    have h1 : (k₀ : ℝ) + 1 ≤ τ * T / 2000 := by
      rw [div_le_iff₀ hτ] at hT3
      linarith
    have h2 : (k₀ : ℝ) ≤ nn := by linarith
    have h3 : k₀ ≤ nn := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hFc : ∀ i ω, ((F i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ) := fun i ω =>
    (Nat.cast_le.2 (Finset.card_le_card (hFA i ω))).trans (hAc i ω)
  have key := joint_failure' (τ := τ) (d₁ := 1 / 8000) (ε := τ / 200) (α := α) (T := T) (K := K)
    (γ := γ) (k := nn * Hb) (r := r) hτ hτ' (by norm_num) (by norm_num) (by positivity) le_rfl hα
    hα' (max_le hT2.1 hT2.2) (by rw [← hk₀]; exact hkk) hr g hK hγ hKZ kτ kT hτk hgτ hgT P F A Δ
    (fun i ω => listPairs L nn h Hb (F i ω)) hFm hAm ?_ hF hFA hFc hAc hΔ hΔF hΔr hΔn hsep ?_ Href d
    Good hGood Fail hFail hH1 (fun ω hω => ⟨(hG ω hω).1, (hG ω hω).2.1, (hG ω hω).2.2.1⟩) ?_ ?_ hlog
  · intro E hE
    refine (key E hE).trans (le_of_eq ?_)
    congr 3
    rw [Fintype.card_fin]
    ring
  · -- the pairs are measurable in the past
    intro i s
    have : {ω | listPairs L nn h Hb (F i ω) = s} =
        ⋃ s' ∈ {s' : Finset (Site L) | listPairs L nn h Hb s' = s}, {ω | F i ω = s'} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s' _ => hFm i s'
  · intro i ω p hp
    simp only [listPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨root, D, h1, h2, h3, h4, -⟩ := hp
    exact ⟨h4, by rw [h3]; exact hbuf i ω root D h1 h2⟩
  · -- the protected spaces on the subsets
    intro ω hω i p hp
    simp only [listPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨root, D, h1, h2, h3, h4, h5⟩ := hp
    obtain ⟨W, w1, w2, w3⟩ := ((hG ω hω).2.2.2 i).2 root D h1 h2
    have hgood := (hG ω hω).1
    refine ⟨W ⊓ coordSp p.2, fun v hv => hv.2, ?_, fun v hv => ?_⟩
    · have c1 := coord_inter w1 (h3 ▸ h4)
      rw [ordJoint_card_listSet h2 hL'] at c1
      have c2 : (Module.finrank ℝ W : ℝ) + p.2.card ≤
          Module.finrank ℝ (W ⊓ coordSp p.2 : Submodule ℝ (Site L → ℝ)) + D.length := by
        exact_mod_cast c1
      have c3 : (D.length : ℝ) ≤ 6 * p.2.card := by exact_mod_cast h5
      have c4 : ((nn * Hb : ℕ) : ℝ) ≤ 45 * D.length := by exact_mod_cast h2.length_ge
      linarith
    · refine (w3 v hv.1).trans (le_of_eq ?_)
      rw [Rq, l2sq]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hy : 0 ≤ (d ω).β * (d ω).y x := by
        rw [(hG ω hω).2.1]
        exact mul_nonneg (by positivity) (hgood.2.1.2.2 x).le
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hy, hgood.2.2.1]
      rfl
  · -- every failure gives a pair
    intro i ω hω
    obtain ⟨hω1, hω2⟩ := hω
    obtain ⟨g1, g2, -, g4⟩ := hG ω hω1
    obtain ⟨b, x, χ, hJ, root, D, h1, h2, h3⟩ := hO7 T K Y hT1 hY L (Href ω) (Δ i ω) (d ω) (F i ω)
      (A i ω) (V ω) nn h Hb g1 g2 hK hKZ hlog (hΔ i ω) (hΔF i ω) (hΔn i ω) (hF i ω) (hFA i ω)
      (hFc i ω) (hAc i ω) hn hn' hHb hh hL (g4 i).1 hω2
    refine ⟨b, x, χ, hJ, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ → Bool, q = fun z => decide (Real.exp (-(τ / 200 * T)) ≤
      ‖jointWitnessVec (gB (d ω) (Δ i ω)) (F i ω) χ (toSite L z)‖) := ⟨_, rfl⟩
    rw [← hq] at h3
    refine ⟨(listSet L D, listSet L (D.filter q)), ?_, ?_⟩
    · simp only [listPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨root, D, h1, h2, rfl, ?_, ?_⟩
      · refine Finset.image_subset_image fun z hz => ?_
        rw [List.mem_toFinset] at hz ⊢
        exact List.mem_of_mem_filter hz
      · have : (listSet L (D.filter q)).card = D.countP q := by
          rw [listSet, Finset.card_image_of_injOn,
            List.toFinset_card_of_nodup (h2.nodup.filter q), List.countP_eq_length_filter]
          intro a ha b hb hab
          have ha' : a ∈ D := List.mem_of_mem_filter (by simpa using ha : a ∈ D.filter q)
          have hb' : b ∈ D := List.mem_of_mem_filter (by simpa using hb : b ∈ D.filter q)
          exact h2.injOn_toSite hL' ha' hb' hab
        rw [this]; exact h3
    · intro z hz
      simp only [listSet, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hz
      obtain ⟨w, ⟨-, hw⟩, rfl⟩ := hz
      rw [hq] at hw
      exact of_decide_eq_true hw

end Anderson2D.RLists
