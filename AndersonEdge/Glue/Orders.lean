module

public import AndersonEdge.Glue.Local

/-!
# Two orders for one run

§25.2 [sub:common-path-2]: the low constants of Proposition 19 [pr:warm] do not depend on the high
order. Two openings of the statement, at the orders `M₀ ≤ M_o`, belong to one process and to one
family of displacements; the start events and the tests are intersected.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Free Anderson2D.Stage
open Anderson2D.Return Anderson2D.Assign Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l n : ℕ} [NeZero l] {κ : Type}

/-- The constants of the orders at most `M₀` from `f`, and the others from `g`. -/
def ordMix (M₀ : ℕ) (f g : ℕ → ℝ) : ℕ → ℝ := fun j => if j ≤ M₀ then f j else g j

/-- The constants of two openings of Proposition 19 [pr:warm], §25.2 [sub:common-path-2]: the
moments and the weighted mixed norms of the orders at most `M₀` from `c₀`, everything else from
`c`. -/
def PrimCst.mix (M₀ : ℕ) (c₀ c : PrimCst) : PrimCst :=
  { c with Cm := ordMix M₀ c₀.Cm c.Cm, Cv := ordMix M₀ c₀.Cv c.Cv }

/-- A history that passes the tests of two openings has the bounds of the second one with the low
constants of the first one, §25.2 [sub:common-path-2]. -/
theorem primLines_mix {u γ : ℝ} {F : Fr n} {c₀ c : PrimCst} {M₀ Mo : ℕ} {ι : Type} {kk : ι → ℕ}
    {S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ} {h : Hist l n κ} {j : ℕ}
    (h₀ : PrimLines u γ F c₀ M₀ S₀ κ h j) (h₁ : PrimLines u γ F c Mo S₀ κ h j) :
    PrimLines u γ F (PrimCst.mix M₀ c₀ c) Mo S₀ κ h j := by
  obtain ⟨⟨⟨-, a2, a3⟩, -, -⟩, a4⟩ := h₀
  obtain ⟨⟨⟨b1, b2, b3⟩, b4, b5⟩, b6⟩ := h₁
  refine ⟨⟨⟨b1, fun i h1 h2 => ?_, fun j' hj => ⟨?_, (b3 j' hj).2⟩⟩, b4, b5⟩, fun hj => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := b2 i h1 h2
    refine ⟨c1, c2, c3, fun h3 => ⟨(c4 h3).1, fun m hm => ?_⟩⟩
    by_cases h4 : m ≤ M₀
    · exact (((a2 i h1 h2).2.2.2 h3).2 m h4).trans_eq (ite_eq_left h4).symm
    · exact ((c4 h3).2 m hm).trans_eq (ite_eq_right h4).symm
  · obtain ⟨c1, c2, c3, c4⟩ := (b3 j' hj).1
    refine ⟨c1, c2, c3, fun h3 => ⟨(c4 h3).1, fun m hm => ?_⟩⟩
    by_cases h4 : m ≤ M₀
    · exact (((a3 j' hj).1.2.2.2 h3).2 m h4).trans_eq (ite_eq_left h4).symm
    · exact ((c4 h3).2 m hm).trans_eq (ite_eq_right h4).symm
  · obtain ⟨c1, c2, c3⟩ := b6 hj
    refine ⟨c1, fun v hv => ?_, c3⟩
    by_cases h4 : v ≤ M₀
    · have e : (PrimCst.mix M₀ c₀ c).Cv v = c₀.Cv v := ite_eq_left h4
      rw [e]; exact (a4 hj).2.1 v h4
    · have e : (PrimCst.mix M₀ c₀ c).Cv v = c.Cv v := ite_eq_right h4
      rw [e]; exact c2 v hv

/-- A history reached by the intersections is reached by both families of tests. -/
theorem reached_inter {Ω : Type*} (S₁ S₂ : Set Ω) (T₁ T₂ : ℕ → Set Ω) (j : ℕ) :
    stageReached (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j ⊆
      stageReached S₁ T₁ j ∩ stageReached S₂ T₂ j := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact fun ω h => ⟨⟨(ih h.1).1, h.2.1⟩, ⟨(ih h.1).2, h.2.2⟩⟩

/-- The rejection of the intersection is at most the sum of the two rejections. -/
theorem rejection_inter {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {S₁ S₂ : Set Ω} {T₁ T₂ : ℕ → Set Ω} {j : ℕ} {r₁ r₂ r : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hr : r₁ + r₂ ≤ r) (H₁ : JointFailureBound P m (stageRej S₁ T₁ j) r₁)
    (H₂ : JointFailureBound P m (stageRej S₂ T₂ j) r₂) :
    JointFailureBound P m (stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j) r := by
  intro E hE
  have h : E ∩ stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j ⊆
      (E ∩ stageRej S₁ T₁ j) ∪ (E ∩ stageRej S₂ T₂ j) := by
    rintro ω ⟨h1, h2, h3⟩
    have h4 := reached_inter S₁ S₂ T₁ T₂ j h2
    by_cases h5 : ω ∈ T₁ j
    · exact Or.inr ⟨h1, h4.2, fun h6 => h3 ⟨h5, h6⟩⟩
    · exact Or.inl ⟨h1, h4.1, h5⟩
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (H₁ E hE) (H₂ E hE)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add h₁ h₂]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hr) zero_le

/-- Two runs of one frame are one run, §25.2 [sub:common-path-2]: the start events and the tests are
intersected, the rejections add, and every reached history has both properties. -/
theorem geomRun_inter {Cc u γ r₁ r₂ r : ℝ} {F : Fr n} {W₁ W₂ W : HistProp l n} (h₁ : 0 ≤ r₁)
    (h₂ : 0 ≤ r₂) (hr : r₁ + r₂ ≤ r) (hW : ∀ κ h j, W₁ κ h j → W₂ κ h j → W κ h j)
    (H₁ : GeomRun l Cc u γ r₁ F W₁) (H₂ : GeomRun l Cc u γ r₂ F W₂) :
    GeomRun l Cc u γ r F W := by
  intro Ωs _ P _
  obtain ⟨S₁, m₁, p₁, H₁⟩ := H₁ Ωs P
  obtain ⟨S₂, m₂, p₂, H₂⟩ := H₂ Ωs P
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  refine ⟨S₁ ∩ S₂, m₁.inter m₂, ?_, fun κ => ?_⟩
  · have a1 := measureReal_union_add_inter (μ := gridMeasure (ι := Site l) P) (s := S₁)
      (gridPast_le _ _ m₂)
    have a2 : (gridMeasure (ι := Site l) P).real (S₁ ∪ S₂) ≤ 1 := measureReal_le_one
    linarith
  obtain ⟨T₁, c₁, H₁⟩ := H₁ κ
  obtain ⟨T₂, c₂, H₂⟩ := H₂ κ
  refine ⟨fun c j => T₁ c j ∩ T₂ c j, fun c c' j ω h => ?_, fun c d₁ d₂ d₃ d₄ => ?_⟩
  · exact and_congr (c₁ c c' j ω h) (c₂ c c' j ω h)
  obtain ⟨a1, a2, a3⟩ := H₁ c d₁ d₂ d₃ d₄
  obtain ⟨b1, b2, b3⟩ := H₂ c d₁ d₂ d₃ d₄
  refine ⟨fun j hj => (a1 j hj).inter (b1 j hj), fun j hj =>
    rejection_inter h₁ h₂ hr (a2 j hj) (b2 j hj), fun j hj ω h => ?_⟩
  have h' := reached_inter S₁ S₂ (T₁ c) (T₂ c) j h
  exact hW _ _ _ (a3 j hj ω h'.1) (b3 j hj ω h'.2)

/-- Proposition 19 [pr:warm] on a primary square at two orders, §25.2 [sub:common-path-2]: the
constants of the orders at most `M₀` are chosen before `M_o`; the rest is the statement of
`prim_geomRun` at the order `M_o`. The two openings have the power `D₁ + 1`. -/
theorem prim_geomRun_orders (h : EdgeListsStmt) (B Cc : ℝ) (hB : 0 < B) : ∃ d₀ Bs CP : ℝ, 0 < d₀ ∧
    ∀ M₀ : ℕ, ∃ Cm₀ Cv₀ : ℕ → ℝ, ∀ Mo : ℕ, M₀ ≤ Mo → ∃ (Cx : ℝ) (Cm Cv : ℕ → ℝ),
    (∀ j ≤ M₀, Cm j = Cm₀ j ∧ Cv j = Cv₀ j) ∧ ∀ D₁ cs Cs CL Cl : ℝ, 0 < D₁ → 0 < cs → 0 < Cs →
    0 < CL → 0 ≤ Cl → ∃ L₀s : ℝ, 1 ≤ L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ → ∃ (c : PrimCst) (Ag u₀ : ℝ),
    c.Ok ∧ (c.Bs = Bs ∧ c.CP = CP ∧ c.Cx = Cx ∧ c.Cm = Cm ∧ c.Cv = Cv) ∧
    ∀ (u M T d : ℝ), u₀ ≤ u → EdgeParams (B + 1) d₀ u M T d → ∀ (l : ℕ) [NeZero l] (m : ℂ),
    BasePt 10000 (gluePow B) u (edgeVar M T) (glueBase u) l (4 - d) m →
    ∀ (ι : Type) [Fintype ι] (kk : ι → ℕ) (S₀ : ∀ i, Matrix (Site l) (Fin (kk i)) ℝ),
    (∀ i, 1 ≤ kk i ∧ (kk i : ℝ) ≤ CL * u * glueBase u ^ (-(0.04 : ℝ)) ∧
      PrimaryList (Real.sqrt (u / M)) u cs Cs (S₀ i)) →
    (∀ k : ℕ, (Nat.card {i // kk i = k} : ℝ) ≤ Real.exp (Cl * k * Real.log u)) →
    ∀ (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), g.MeshCond ((l : ℝ) ^ 2) Ag →
    let F := glueFr (4 - d) (edgeVar M T) (glueBase u) 19 m g N k
    GlueFrame u (edgeVar M T) L₀ F →
      GeomRun l Cc u (edgeVar M T) (Real.exp (-glueRej D₁ u) / 2) F
        (PrimLines u (edgeVar M T) F c Mo S₀) := by
  obtain ⟨d₀, Bs, CP, hd₀, H⟩ := prim_geomRun h B Cc hB
  refine ⟨d₀, Bs, CP, hd₀, fun M₀ => ?_⟩
  obtain ⟨Cx₀, Cm₀, Cv₀, H₀⟩ := H M₀
  refine ⟨Cm₀, Cv₀, fun Mo hMo => ?_⟩
  obtain ⟨Cx, Cm, Cv, H⟩ := H Mo
  refine ⟨Cx, ordMix M₀ Cm₀ Cm, ordMix M₀ Cv₀ Cv, fun j hj => ⟨ite_eq_left hj, ite_eq_left hj⟩, ?_⟩
  intro D₁ cs Cs CL Cl hD₁ hcs hCs hCL hCl
  obtain ⟨L₁, hL₁, H₀⟩ := H₀ (D₁ + 1) cs Cs CL Cl (by linarith) hcs hCs hCL hCl
  obtain ⟨L₂, hL₂, H⟩ := H (D₁ + 1) cs Cs CL Cl (by linarith) hcs hCs hCL hCl
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun L₀ hL₀ => ?_⟩
  obtain ⟨c₀, Ag₀, u₁, -, ⟨-, -, -, e₁, e₂⟩, H₀⟩ := H₀ L₀ ((le_max_left _ _).trans hL₀)
  obtain ⟨c, Ag, u₂, hc, ⟨f₁, f₂, f₃, f₄, f₅⟩, H⟩ := H L₀ ((le_max_right _ _).trans hL₀)
  refine ⟨PrimCst.mix M₀ c₀ c, max Ag₀ Ag, max (max u₁ u₂) 2, ⟨hc.first, hc.last, hc.weight⟩,
    ⟨f₁, f₂, f₃, by simp only [PrimCst.mix, e₁, f₄], by simp only [PrimCst.mix, e₂, f₅]⟩, ?_⟩
  intro u M T d hu hp l _ m hm ι _ kk S₀ hS hcard n g N k hg F hF
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu2 : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu3 : 2 ≤ u := (le_max_right _ _).trans hu
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.pos l)
  have hmesh : ∀ A, A ≤ max Ag₀ Ag → g.MeshCond ((l : ℝ) ^ 2) A := fun A hA =>
    le_trans hg (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hA))
  have r0 : 0 ≤ Real.exp (-glueRej (D₁ + 1) u) / 2 := by positivity
  refine geomRun_inter r0 r0 ?_ (fun κ h j h₀ h₁ => primLines_mix h₀ h₁)
    (H₀ u M T d hu1 hp l m hm ι kk S₀ hS hcard n g N k (hmesh _ (le_max_left _ _)) hF)
    (H u M T d hu2 hp l m hm ι kk S₀ hS hcard n g N k (hmesh _ (le_max_right _ _)) hF)
  have hlog : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu3
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.exp (-glueRej (D₁ + 1) u) ≤ Real.exp (-glueRej D₁ u) / 2 := by
    rw [show Real.exp (-glueRej D₁ u) / 2 = Real.exp (-glueRej D₁ u - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]]
    refine Real.exp_le_exp.2 ?_
    unfold glueRej
    nlinarith
  linarith

end AndersonEdge
