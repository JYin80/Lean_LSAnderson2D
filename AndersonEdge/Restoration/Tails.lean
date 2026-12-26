module

public import AndersonEdge.Assembly.Rules
public import AndersonEdge.Response.Maps

/-!
# The constants of the sources at a return

§42.3 [sub:restoration-3] and §43.1 [sub:joint-1]: the estimates (34.2) [eq:restr] on two sites and
on a retained space after the choice of their constants, the running maximum of these constants, and
the losses of the form after a return.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The statement of `resp_pairs` after the choice of the source constants `C`. -/
def PairTail (KV KJ CG : ℝ) (ν m k : ℕ) (Cκ₀ δ : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ cs ε : ℝ, 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (r X Cκ lam : ℝ),
        L.Adm c ε N0 AF Dt → L.p = pVol l → SrcStop S KV KJ ν L τ → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → Cκ₀ ≤ Cκ → 0 < lam → lam ≤ 1 / 100 →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ x x' : Site l, x ≠ x' ∧ ∃ j ≤ τ ω, (L.st ω j).1 = true ∧
            ¬ RestrAt (L.dat ω j) (respKap Cκ lam r (L.el j)) m C
              (Matrix.of fun y (i : Fin 2) => if y = ![x, x'] i then (1 : ℝ) else 0)}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A

/-- The statement of `resp_retained` after the choice of the source constants `C`. -/
def RetainedTail (KV KJ CG : ℝ) (ν e m k : ℕ) (Cκ₀ δ : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ (S : LegStop) (low : Finset ℕ), S.Ok low → S.k = k → S.δ = δ →
    ∃ a₀ cs ε : ℝ, 0 < a₀ ∧ 0 < cs ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ) (card : ℕ) (dim : Fin card → ℕ)
        (W : ∀ v, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dim v)) ℝ) (r X : ℝ),
        L.Adm c ε N0 AF Dt → L.p = pVol l → SrcStop S KV KJ ν L τ → 0 ≤ X → L.t 0 = r + X →
        60 * Real.log L.uSize ≤ r → (card : ℝ) ≤ Real.exp (a₀ * L.uSize) →
        (∀ v, (dim v : ℝ) + 1 ≤ a₀ * L.uSize) → (∀ v, Measurable[gridPast L.k₀] (W v)) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r X ∧
          ∃ v, ∑ i, (∑ y, |W v ω y i|) ^ 2 ≤ L.uSize ^ e ∧ ∃ x : Site l, ∃ j ≤ τ ω,
            (L.st ω j).1 = true ∧ ¬ SourceCoeff (L.dat ω j)
              (srcKap (Real.exp (Cκ₀ * (1 + r))) (L.t 0) (L.t j)) m C (W v ω) x}) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A

/-- The constants of the sources are monotone in the power `e` of the first norms: those for `e'`
serve every `e ≤ e'`. So the rule may read an upper bound of `e` that is fixed before stage `0`. -/
theorem RetainedTail.mono {KV KJ CG : ℝ} {ν e e' m k : ℕ} {Cκ₀ δ : ℝ} {C : ℕ → ℝ} (he : e ≤ e')
    (h : RetainedTail KV KJ CG ν e' m k Cκ₀ δ C) : RetainedTail KV KJ CG ν e m k Cκ₀ δ C := by
  intro S low hS hk hδ
  obtain ⟨a₀, cs, ε, h1, h2, h3, h⟩ := h S low hS hk hδ
  refine ⟨a₀, cs, ε, h1, h2, h3, fun c Dt hDt => ?_⟩
  obtain ⟨AF0, h⟩ := h c Dt hDt
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, h⟩ := h AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ L τ card dim W r X hL hp hτ hX ht hr hcard hdim hW
  refine (measure_mono ?_).trans (h l n Ωs P L τ card dim W r X hL hp hτ hX ht hr hcard hdim hW)
  have hu : 1 ≤ L.uSize := (one_le_div hL.grid.1).2 hL.grid.2.1
  rintro ω ⟨hA, hker, v, hv, hrest⟩
  exact ⟨hA, hker, v, hv.trans (pow_le_pow_right₀ hu he), hrest⟩

/-- Five times the running maximum of two sequences: the source constants of a return, increasing in
the order, after the discarded part is added. -/
def runMax (f g : ℕ → ℝ) (j : ℕ) : ℝ :=
  5 * (Finset.range (j + 1)).sup' ⟨0, by simp⟩ fun i => max (f i) (g i)

/-- The running maximum increases, is at least one, and is above five times both sequences. -/
theorem runMax_spec {f g : ℕ → ℝ} (hf : ∀ j, 1 ≤ f j) :
    Monotone (runMax f g) ∧ (∀ j, 1 ≤ runMax f g j) ∧
      ∀ j, 5 * f j ≤ runMax f g j ∧ 5 * g j ≤ runMax f g j := by
  have h1 : ∀ i j, i ≤ j → max (f i) (g i) ≤ (Finset.range (j + 1)).sup' ⟨0, by simp⟩
      fun i => max (f i) (g i) := fun i j h =>
    Finset.le_sup' (fun i => max (f i) (g i)) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have h2 : ∀ j, 5 * f j ≤ runMax f g j ∧ 5 * g j ≤ runMax f g j := fun j => by
    unfold runMax
    have h := h1 j j le_rfl
    constructor
    · linarith [le_max_left (f j) (g j)]
    · linarith [le_max_right (f j) (g j)]
  refine ⟨fun i j hij => ?_, fun j => by linarith [(h2 j).1, hf j], h2⟩
  unfold runMax
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun a ha => ?_) (by norm_num)
  exact h1 a j (by have := Finset.mem_range.1 ha; omega)

/-- The running maximum through the order `j₀` reads the two sequences through `j₀` only. -/
theorem runMax_congr {f g f' g' : ℕ → ℝ} {j₀ : ℕ} (hf : ∀ j ≤ j₀, f j = f' j)
    (hg : ∀ j ≤ j₀, g j = g' j) : ∀ j ≤ j₀, runMax f g j = runMax f' g' j := by
  intro j hj
  unfold runMax
  have h : (Finset.range (j + 1)).sup' ⟨0, by simp⟩ (fun i => max (f i) (g i)) =
      (Finset.range (j + 1)).sup' ⟨0, by simp⟩ fun i => max (f' i) (g' i) :=
    Finset.sup'_congr _ rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [hf i (by omega), hg i (by omega)]
  rw [h]

/-- The floor of the low ceilings: the moments of the output at order zero and at the top of the
list, which bound all orders between them. -/
def lowFloor (m : ℕ) (O : LegOut) : ℝ := |O.K 0| + |O.K (60 + 2 * returnsLeft m)|

/-- The source constants `C` of a return with the order `k'` after it and the order `k` before it,
§42.3 [sub:restoration-3]: increasing, at least one, and at least five times the constants of
(34.2) [eq:restr] on two sites and on a retained space, through the order `k' + 10`; the constants
of the retained space are at least one, as the discarded part reads them. -/
def SrcConst (KV KJ CG : ℝ) (ν e k' k : ℕ) (δ : ℝ) (C : ℕ → ℝ) : Prop :=
  (Monotone C ∧ ∀ j, 1 ≤ C j) ∧ ∃ (Cκ₁ Cκ₂ : ℝ) (C₁ C₂ : ℕ → ℝ),
    PairTail KV KJ CG ν (k' + 10) k Cκ₁ δ C₁ ∧ RetainedTail KV KJ CG ν e (k' + 10) k Cκ₂ δ C₂ ∧
      ∀ j, 1 ≤ C₂ j ∧ 5 * C₁ j ≤ C j ∧ 5 * C₂ j ≤ C j

/-- The source constants exist for `n` returns after this one; through the order `j₀ = 30 + n` they
are chosen before the high orders, §43.1 [sub:joint-1]. -/
theorem src_const (KV KJ CG : ℝ) (hCG : 0 ≤ CG) (n e : ℕ) : ∃ Clow : ℕ → ℝ,
    ∀ (k' k : ℕ) (δ : ℝ), 120 ≤ k' → 30 + n ≤ k' → 4 * k' + 500 ≤ k → 0 < δ →
      ∃ C : ℕ → ℝ, SrcConst KV KJ CG (62 + 2 * n) e k' k δ C ∧ ∀ j ≤ 30 + n, C j = Clow j := by
  obtain ⟨C₁, h1, h2⟩ := resp_pairs KV KJ CG hCG (30 + n) (62 + 2 * n) (by omega)
  obtain ⟨C₂, h3, h4⟩ := resp_retained KV KJ CG hCG (30 + n) (62 + 2 * n) e (by omega)
  refine ⟨runMax C₁ C₂, fun k' k δ hk1 hk2 hk3 hδ => ?_⟩
  obtain ⟨Cκ₁, -, h2⟩ := h2 (k' + 10) k (by omega) (by omega)
  obtain ⟨Cκ₂, -, h4⟩ := h4 (k' + 10) k (by omega) (by omega)
  obtain ⟨C, g1, g2, g3⟩ := h2 δ hδ
  obtain ⟨C', g4, g5, g6⟩ := h4 δ hδ
  have hs := runMax_spec (g := C') g1
  exact ⟨runMax C C', ⟨⟨hs.1, hs.2.1⟩, Cκ₁, Cκ₂, C, C', g3, g6, fun j => ⟨g4 j, hs.2.2 j⟩⟩,
    runMax_congr g2 g5⟩

end AndersonEdge
