module

public import Anderson2D.MainDefs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The discrete Gaussian grid

The clock `s` of (4.1) [eq:native] with remaining variance `β_s = γ e^{-s}`, a finite grid of
nodes `0 = s_0 < ⋯ < s_n` with mesh `δ_g`, and the sample space carrying one seed per node, one
standard Gaussian vector per step and a final draw, with its product law, the past and future
σ-algebras of each node, and the filtration; the future after a node is independent of its past.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Classical

noncomputable section

namespace Anderson2D.Grid

/-- Remaining variance `β_s = γ e^{-s}` of (4.1) [eq:native]. -/
def remVar (γ s : ℝ) : ℝ := γ * Real.exp (-s)

/-- Grid nodes `0 = s_0 < s_1 < ⋯ < s_n` in the clock `s` of (4.1) [eq:native]. -/
structure GridNodes (n : ℕ) where
  /-- The node times. -/
  time : Fin (n + 1) → ℝ
  /-- The grid starts at `s = 0`. -/
  time_zero : time 0 = 0
  /-- The node times increase strictly. -/
  strictMono : StrictMono time

namespace GridNodes

variable {n : ℕ}

/-- Step variance `v_k = β_{s_k} − β_{s_{k+1}}`. -/
def stepVar (g : GridNodes n) (γ : ℝ) (k : Fin n) : ℝ :=
  remVar γ (g.time k.castSucc) - remVar γ (g.time k.succ)

/-- Step variance on `ℕ`, extended by `0` after the last step. -/
def stepVarN (g : GridNodes n) (γ : ℝ) (k : ℕ) : ℝ :=
  if h : k < n then g.stepVar γ ⟨k, h⟩ else 0

/-- Mesh `δ_g = max_k (s_{k+1} − s_k)`. -/
def mesh (g : GridNodes n) : ℝ := ⨆ k : Fin n, (g.time k.succ - g.time k.castSucc)

/-- Mesh condition `δ_g ≤ N_g^{-A_g}`. -/
def MeshCond (g : GridNodes n) (Ng Ag : ℝ) : Prop := g.mesh ≤ Ng ^ (-Ag)

/-- The coarse grid `g` sits inside the fine grid `g'` through the node map `e`. -/
structure Embeds {n' : ℕ} (g : GridNodes n) (g' : GridNodes n') (e : Fin (n + 1) → Fin (n' + 1)) :
    Prop where
  /-- The node map increases. -/
  mono : StrictMono e
  /-- Coarse nodes are fine nodes. -/
  time_eq : ∀ k, g'.time (e k) = g.time k

end GridNodes

/-- The standard Gaussian law on `ℝ^ι`. -/
def stdGauss (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- Sample space: one seed per node, one draw per step, one final draw. -/
abbrev GridSpace (ι : Type*) (n : ℕ) (Ωs : Fin (n + 1) → Type*) :=
  (∀ k, Ωs k) × (Fin n → ι → ℝ) × (ι → ℝ)

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The product law: seeds, i.i.d. standard Gaussian draws, final draw. -/
def gridMeasure (P : ∀ k, Measure (Ωs k)) [∀ k, SigmaFinite (P k)] :
    Measure (GridSpace ι n Ωs) :=
  (Measure.pi P).prod ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι))

/-- The draw of step `k` (zero after the last step). -/
def drawAt (ω : GridSpace ι n Ωs) (k : ℕ) : ι → ℝ :=
  if h : k < n then ω.2.1 ⟨k, h⟩ else 0

/-- The past `ℱ_k`: seeds `0..k` and draws `0..k-1`. -/
@[instance_reducible] def gridPast (k : ℕ) : MeasurableSpace (GridSpace ι n Ωs) :=
  (⨆ j : Fin (n + 1), ⨆ (_ : (j : ℕ) ≤ k),
      MeasurableSpace.comap (fun ω : GridSpace ι n Ωs => ω.1 j) inferInstance) ⊔
    (⨆ j : Fin n, ⨆ (_ : (j : ℕ) < k),
      MeasurableSpace.comap (fun ω : GridSpace ι n Ωs => ω.2.1 j) inferInstance)

/-- The future after `k`: seeds after `k`, draws from `k` on, the final draw. -/
@[instance_reducible] def gridFuture (k : ℕ) : MeasurableSpace (GridSpace ι n Ωs) :=
  (⨆ j : Fin (n + 1), ⨆ (_ : k < (j : ℕ)),
      MeasurableSpace.comap (fun ω : GridSpace ι n Ωs => ω.1 j) inferInstance) ⊔
    (⨆ j : Fin n, ⨆ (_ : k ≤ (j : ℕ)),
      MeasurableSpace.comap (fun ω : GridSpace ι n Ωs => ω.2.1 j) inferInstance) ⊔
    MeasurableSpace.comap (fun ω : GridSpace ι n Ωs => ω.2.2) inferInstance

/-- The past σ-algebras increase with the node. -/
theorem gridPast_mono : Monotone (gridPast (ι := ι) (n := n) (Ωs := Ωs)) := by
  intro k k' h
  refine sup_le_sup (iSup_mono fun j => ?_) (iSup_mono fun j => ?_)
  · exact iSup_le fun hj => le_iSup_of_le (le_trans hj h) le_rfl
  · exact iSup_le fun hj => le_iSup_of_le (lt_of_lt_of_le hj h) le_rfl

/-- Each past σ-algebra is coarser than the product σ-algebra. -/
theorem gridPast_le (k : ℕ) :
    gridPast (ι := ι) (n := n) (Ωs := Ωs) k ≤
      (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) := by
  refine sup_le (iSup₂_le fun j _ => ?_) (iSup₂_le fun j _ => ?_)
  · exact ((measurable_pi_apply j).comp measurable_fst).comap_le
  · exact ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).comap_le

/-- The filtration `(ℱ_k)`. -/
def gridFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) where
  seq := gridPast
  mono' := gridPast_mono
  le' := gridPast_le

section Laws

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- Under a product law, the σ-algebras of two disjoint sets of coordinates are independent. -/
private theorem space_indep_pi {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ j, MeasurableSpace (E j)] (μ : ∀ j, Measure (E j)) [∀ j, IsProbabilityMeasure (μ j)]
    {S T : Set κ} (h : Disjoint S T) :
    Indep (⨆ j ∈ S, MeasurableSpace.comap (fun x : ∀ j, E j => x j) inferInstance)
      (⨆ j ∈ T, MeasurableSpace.comap (fun x : ∀ j, E j => x j) inferInstance)
      (Measure.pi μ) := by
  refine indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) ?_ h
  exact iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id

/-- The σ-algebra of a set of coordinates is coarser than the product σ-algebra. -/
private theorem space_iSup_comap_le {κ : Type*} {E : κ → Type*} [∀ j, MeasurableSpace (E j)]
    (S : Set κ) :
    (⨆ j ∈ S, MeasurableSpace.comap (fun x : ∀ j, E j => x j) inferInstance) ≤
      (inferInstance : MeasurableSpace (∀ j, E j)) :=
  iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

/-- Independence is preserved by products: pairs of independent σ-algebras on the two factors
give independent joins on the product space. -/
private theorem space_indep_prod {α β : Type*} {a a' mα : MeasurableSpace α}
    {b b' mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ha : a ≤ mα) (ha' : a' ≤ mα)
    (hb : b ≤ mβ) (hb' : b' ≤ mβ) (h₁ : Indep a a' μ) (h₂ : Indep b b' ν) :
    Indep (a.comap Prod.fst ⊔ b.comap Prod.snd) (a'.comap Prod.fst ⊔ b'.comap Prod.snd)
      (μ.prod ν) := by
  refine IndepSets.indep
    (p1 := Set.image2 (· ×ˢ ·) {s | MeasurableSet[a] s} {t | MeasurableSet[b] t})
    (p2 := Set.image2 (· ×ˢ ·) {s | MeasurableSet[a'] s} {t | MeasurableSet[b'] t})
    (sup_le ((MeasurableSpace.comap_mono ha).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hb).trans measurable_snd.comap_le))
    (sup_le ((MeasurableSpace.comap_mono ha').trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hb').trans measurable_snd.comap_le))
    (@isPiSystem_prod α β a b) (@isPiSystem_prod α β a' b')
    (@generateFrom_prod α β a b).symm (@generateFrom_prod α β a' b').symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨s, hs, t, ht, rfl⟩ ⟨s', hs', t', ht', rfl⟩
  rw [Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).1 h₁ s s' hs hs', (Indep_iff _ _ _).1 h₂ t t' ht ht', mul_mul_mul_comm]

/-- L2: the future after `k` is independent of the past at `k`. -/
theorem gridFuture_indep (k : ℕ) :
    Indep (gridPast (ι := ι) (Ωs := Ωs) k) (gridFuture k) (gridMeasure P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hseed := space_indep_pi P (S := {j : Fin (n + 1) | (j : ℕ) ≤ k})
    (T := {j : Fin (n + 1) | k < (j : ℕ)})
    (Set.disjoint_left.2 fun _ h h' => Nat.not_lt.2 h h')
  have hdraw := space_indep_pi (fun _ : Fin n => stdGauss ι) (S := {j : Fin n | (j : ℕ) < k})
    (T := {j : Fin n | k ≤ (j : ℕ)})
    (Set.disjoint_left.2 fun _ h h' => Nat.not_le.2 h h')
  have hfinal : Indep ⊥ (inferInstance : MeasurableSpace (ι → ℝ)) (stdGauss ι) :=
    indep_bot_left _
  have hrest := space_indep_prod (space_iSup_comap_le _) (space_iSup_comap_le _) bot_le le_rfl
    hdraw hfinal
  have h := space_indep_prod (space_iSup_comap_le _) (space_iSup_comap_le _)
    (sup_le ((MeasurableSpace.comap_mono (space_iSup_comap_le _)).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono bot_le).trans measurable_snd.comap_le))
    (sup_le ((MeasurableSpace.comap_mono (space_iSup_comap_le _)).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono le_rfl).trans measurable_snd.comap_le))
    hseed hrest
  convert h using 1
  · simp only [gridPast, Set.mem_ofPred_eq, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, MeasurableSpace.comap_bot, sup_bot_eq]
    rfl
  · simp only [gridFuture, Set.mem_ofPred_eq, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, sup_assoc]
    rfl
  · rfl

end Laws

end Anderson2D.Grid
