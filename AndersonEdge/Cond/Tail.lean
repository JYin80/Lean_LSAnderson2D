module

public import AndersonEdge.Cond.Output

/-!
# Tails of the conditional sample mean

The form of §70.5 [ss:conditional:5] that Theorem 1 [th:scales] reads: an intensity tail `q` gives a
conditional tail `C q^α`. A long window is divided into windows of length at most two.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- "This step preserves the double exponential in (2.6) [eq:B]", §70.5 [ss:conditional:5]: under
the conclusions of §70 [conditional] the second ratio of (2.5) [eq:counts] is at most
`C q^{d / 6}` if the first one is at most `q`. -/
theorem condTail_power {C d sg h : ℝ} {I : Set ℝ} (H : CondBounds C d sg h I l)
    {F : ℝ → ℕ → Prop} {q : ℝ} (hq : 0 ≤ q)
    (hF : (Space.torus l (NeZero.pos l)).IntensityTail (invDisorder h) (branchSet sg h I) F q) :
    (Space.torus l (NeZero.pos l)).CondTail (invDisorder h) (branchSet sg h I) F
      (C * q ^ (d / 6)) := by
  obtain ⟨⟨mS, -⟩, -, -, hle⟩ := hF
  have hl : (l : ℝ≥0∞) ^ 2 ≠ 0 := by simp [NeZero.ne l]
  have hlt : (l : ℝ≥0∞) ^ 2 ≠ ∞ := by finiteness
  set n : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1 with hn
  set S : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder h) (branchSet sg h I)
    fun e ψ => Space.ind F e (torusRadius ψ) with hS
  have hSn : ∀ ω, S ω ≤ n ω := fun ω => tsum_le_tsum fun e => iSup₂_mono fun ψ _ => by
    unfold Space.ind; dsimp only; split_ifs <;> simp
  have hμ : ∫⁻ ω, S ω ∂noiseLaw l ≤ ENNReal.ofReal q * stateMean l sg h I := by
    have h1 : (∫⁻ ω, S ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2 ≤
        ENNReal.ofReal q * ((∫⁻ ω, n ω ∂noiseLaw l) / (l : ℝ≥0∞) ^ 2) := hle
    rw [← mul_div_assoc] at h1
    have h2 := (ENNReal.div_le_iff hl hlt).1 h1
    rwa [ENNReal.div_mul_cancel hl hlt] at h2
  refine ⟨?_, H.power S q hq mS (ae_of_all _ hSn) hμ⟩
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 ?_) H.nonempty
  have := ENNReal.toReal_pos H.mean.1 H.mean.2
  positivity

/-- The sum over the states of a smaller set of energies is smaller, (2.4) [eq:intensity]. -/
private theorem condTail_window_le {M : ℝ} {J J' : Set ℝ} (hJ : J' ⊆ J)
    (g : ℝ → (Site l → ℂ) → ℝ≥0∞) (ω : Site l → ℝ) : torusSum M J' g ω ≤ torusSum M J g ω :=
  tsum_le_tsum fun e => iSup₂_le fun ψ hψ =>
    le_iSup₂_of_le (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ) => g e ψ) ψ
      ⟨hJ hψ.1, hψ.2⟩ le_rfl

/-- A window that is a finite union of windows has a conditional tail at most the sum of their
tails: on `N > 0` the fraction is at most the sum of the fractions of the parts, and a part has a
state only if the window has one. This replaces the division by the total counts in §72
[assembly] for bounded energies. -/
theorem condTail_union {M : ℝ} {ι : Type*} {F : ℝ → ℕ → Prop} {s : Finset ι} (hs : s.Nonempty)
    {J : Set ℝ} {J' : ι → Set ℝ} (hJ : J = ⋃ i ∈ s, J' i) {q : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i)
    (hm : ∀ i ∈ s, (Space.torus l (NeZero.pos l)).Meas M (J' i) (Space.ind F))
    (h : ∀ i ∈ s, (Space.torus l (NeZero.pos l)).CondTail M (J' i) F (q i)) :
    (Space.torus l (NeZero.pos l)).CondTail M J F (∑ i ∈ s, q i) := by
  set n : (Site l → ℝ) → ℝ≥0∞ := torusSum M J fun _ _ => 1 with hn
  set S : (Site l → ℝ) → ℝ≥0∞ := torusSum M J fun e ψ => Space.ind F e (torusRadius ψ) with hS
  set n' : ι → (Site l → ℝ) → ℝ≥0∞ := fun i => torusSum M (J' i) fun _ _ => 1 with hn'
  set S' : ι → (Site l → ℝ) → ℝ≥0∞ := fun i => torusSum M (J' i)
    fun e ψ => Space.ind F e (torusRadius ψ) with hS'
  have hm' : ∀ i ∈ s, AEMeasurable (S' i) (noiseLaw l) ∧ AEMeasurable (n' i) (noiseLaw l) :=
    fun i hi => hm i hi
  have h' : ∀ i ∈ s, 0 < noiseLaw l {ω | n' i ω ≠ 0} ∧ ∫⁻ ω, S' i ω / n' i ω ∂noiseLaw l ≤
      ENNReal.ofReal (q i) * noiseLaw l {ω | n' i ω ≠ 0} := h
  have hsub : ∀ i ∈ s, J' i ⊆ J := fun i hi => by rw [hJ]; exact Set.subset_biUnion_of_mem hi
  have nle : ∀ i ∈ s, ∀ ω, n' i ω ≤ n ω := fun i hi ω => condTail_window_le (hsub i hi) _ ω
  have ple : ∀ i ∈ s, noiseLaw l {ω | n' i ω ≠ 0} ≤ noiseLaw l {ω | n ω ≠ 0} := fun i hi =>
    measure_mono fun ω h0 h1 => h0 (le_antisymm ((nle i hi ω).trans h1.le) zero_le)
  have Sle : ∀ ω, S ω ≤ ∑ i ∈ s, S' i ω := fun ω => by
    simp only [hS, hS', torusSum]
    rw [← Summable.tsum_finsetSum fun i _ => CompleteLattice.summable]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => ?_
    have h1 : e ∈ ⋃ i ∈ s, J' i := hJ ▸ hψ.1
    obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.1 h1
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ⨆ (ψ : Site l → ℂ)
      (_ : e ∈ J' i ∧ TorusState M ω e ψ), Space.ind F e (torusRadius ψ)) (fun _ _ => zero_le) hi)
    exact le_iSup₂_of_le (f := fun (ψ : Site l → ℂ) (_ : e ∈ J' i ∧ TorusState M ω e ψ) =>
      Space.ind F e (torusRadius ψ)) ψ ⟨he, hψ.2⟩ le_rfl
  obtain ⟨i₀, hi₀⟩ := hs
  refine ⟨(h' i₀ hi₀).1.trans_le (ple i₀ hi₀), ?_⟩
  calc ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ ∫⁻ ω, ∑ i ∈ s, S' i ω / n' i ω ∂noiseLaw l := by
        refine lintegral_mono fun ω => ?_
        calc S ω / n ω ≤ (∑ i ∈ s, S' i ω) / n ω := ENNReal.div_le_div_right (Sle ω) _
          _ = ∑ i ∈ s, S' i ω / n ω := by
              simp only [ENNReal.div_eq_inv_mul, Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun i hi => ENNReal.div_le_div_left (nle i hi ω) _
    _ = ∑ i ∈ s, ∫⁻ ω, S' i ω / n' i ω ∂noiseLaw l :=
        lintegral_finsetSum' _ fun i hi => (hm' i hi).1.div (hm' i hi).2
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (q i) * noiseLaw l {ω | n ω ≠ 0} :=
        Finset.sum_le_sum fun i hi => (h' i hi).2.trans (mul_le_mul_right (ple i hi) _)
    _ = _ := by rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg hq]

/-- An interval of positive length at most `2 n` is the union of `n` intervals of positive length at
most two. -/
theorem window_split {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 < volume I) {n : ℕ}
    (hn : volume I ≤ ENNReal.ofReal (2 * n)) : ∃ J : Fin n → Set ℝ, I = ⋃ i, J i ∧ ∀ i,
      (J i).OrdConnected ∧ 0 < volume (J i) ∧ volume (J i) ≤ 2 := by
  obtain ⟨u, w, hw, hv, h1, h2⟩ :=
    window_center hI h0 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn)
  rw [hv, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
  have n0 : (0 : ℝ) < n := by linarith
  set t : ℝ := w / n with ht
  have t0 : 0 < t := div_pos hw n0
  have t2 : t ≤ 2 := by rw [ht, div_le_iff₀ n0]; exact hn
  have htn : t * n = w := by rw [ht]; field_simp
  let P : ℕ → Set ℝ := fun i => Set.Icc (u - w / 2 + i * t) (u - w / 2 + (i + 1) * t)
  refine ⟨fun i => I ∩ P i, ?_, fun i => ⟨hI.inter Set.ordConnected_Icc, ?_, ?_⟩⟩
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset fun i => Set.inter_subset_left)
    have hx' := h2 hx
    set y := (x - (u - w / 2)) / t with hy
    have y0 : 0 ≤ y := div_nonneg (by linarith [hx'.1]) t0.le
    have hyt : y * t = x - (u - w / 2) := div_mul_cancel₀ _ t0.ne'
    have yn : y ≤ n := by
      rw [hy, div_le_iff₀ t0, mul_comm, htn]; linarith [hx'.2]
    have hn0 : 0 < n := by exact_mod_cast n0
    refine Set.mem_iUnion.2 ⟨⟨min ⌊y⌋₊ (n - 1), by omega⟩, hx, ?_⟩
    have f1 := Nat.floor_le y0
    have f2 := Nat.lt_floor_add_one y
    rcases le_total ⌊y⌋₊ (n - 1) with h | h
    · simp only [P, min_eq_left h]
      constructor
      · nlinarith
      · nlinarith
    · simp only [P, min_eq_right h]
      have g1 : ((n - 1 : ℕ) : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h
      have g2 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have : n - 1 + 1 = n := by omega
        exact_mod_cast this
      constructor
      · nlinarith
      · rw [g2]; nlinarith
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo (u - w / 2 + i * t)
      (u - w / 2 + (i + 1) * t)) fun x hx => ⟨h1 ⟨?_, ?_⟩, hx.1.le, hx.2.le⟩)
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    · have : 0 ≤ (i : ℝ) * t := by positivity
      linarith [hx.1]
    · have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      have : ((i : ℕ) + 1 : ℝ) * t ≤ w := by rw [← htn, mul_comm t]; gcongr
      linarith [hx.2]
  · refine (measure_mono Set.inter_subset_right).trans ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end AndersonEdge
