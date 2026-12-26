module

public import Anderson2D.Flow.RunSpatial
public import AndersonEdge.Leg.Record
public import AndersonEdge.Leg.LogY
public import AndersonEdge.Leg.Empirical
public import AndersonEdge.Leg.TraceMax
public import AndersonEdge.Leg.Bracket
public import AndersonEdge.Leg.Cells

/-!
# The integrated comparison of the evolution of the form

§15.4 [sub:continuation-4]: the primitive of the noise of `𝓛` normalized by the masses at the start
of an epoch, and (15.8) [eq:F4] for all paths of finite action, along one interval.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace AndersonEdge

/-- The path of the data `(c, D)` along the interval, for the comparison of the forms. -/
def Leg.track {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) : Spatial.Track l :=
  Spatial.respTrack L.E L.γ L.g
    (fun H => respGuardSet' H L.E L.γ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40 ((l : ℝ) ^ 2) 40 L.g)
    L.x L.k₀ L.z₀ L.H0 ω

/-- The truncated martingale increment `d𝒩` of `𝓛` at the step `j`, §15.4 [sub:continuation-4]. -/
def Leg.dLap {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Matrix (Site l) (Site l) ℝ :=
  of fun a b => boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j)) *
    ∑ y, drawAt ω (L.k₀ + j) y * fderiv ℝ
      (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b) (L.st ω j).2 (Pi.single y 1)

section Core

open Anderson2D.Spatial

/-- The number of minimal offsets at level `e`: `|testOffs nd e| ≤ 4·4^{nd}`. -/
private theorem compare_offs_card (nd e : ℕ) : ((testOffs nd e).card : ℝ) ≤ 4 * 4 ^ nd := by
  have hR : ((2 ^ (nd - e) : ℤ) / 2) = ((2 ^ (nd - e) / 2 : ℕ) : ℤ) := by push_cast; rfl
  have hc : (Finset.Icc (-((2 ^ (nd - e) : ℤ) / 2)) ((2 ^ (nd - e) : ℤ) / 2)).card =
      2 * (2 ^ (nd - e) / 2) + 1 := by
    rw [Int.card_Icc, hR]; omega
  have h2 : 2 * (2 ^ (nd - e) / 2) + 1 ≤ 2 * 2 ^ nd := by
    have h3 : 2 * (2 ^ (nd - e) / 2) ≤ 2 ^ (nd - e) := Nat.mul_div_le _ _
    have h4 : 2 ^ (nd - e) ≤ 2 ^ nd := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h5 : 1 ≤ 2 ^ nd := Nat.one_le_two_pow
    omega
  unfold testOffs
  rw [Finset.card_product, hc]
  have h6 : ((2 * (2 ^ (nd - e) / 2) + 1 : ℕ) : ℝ) ≤ 2 * 2 ^ nd := by exact_mod_cast h2
  have h7 : (0 : ℝ) ≤ ((2 * (2 ^ (nd - e) / 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have : (2 * (2 : ℝ) ^ nd) * (2 * 2 ^ nd) = 4 * 4 ^ nd := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  rw [Nat.cast_mul]
  calc _ ≤ (2 * (2 : ℝ) ^ nd) * (2 * 2 ^ nd) := mul_le_mul h6 h6 h7 (by positivity)
    _ = 4 * 4 ^ nd := this

/-- The numerical closing of the second-chaos budget: with `θ = 1/(4096N^{11})`,
`N_max ≤ a N`, `1 ≤ V ≤ N` and `30aN^{3+D}e^{−N/2^{27}} ≤ 1`:
`N_max·5V²·2e^{−θ²N^{24}/8} ≤ V^{−D}/3`. -/
private theorem compare_dd_num {a D N V Nmax : ℝ} (ha : 0 < a) (hD : 0 < D) (hN : 1 ≤ N)
    (hV : 1 ≤ V)
    (hVN : V ≤ N) (hNm : Nmax ≤ a * N)
    (hpe : 30 * a * N ^ (3 + D) * Real.exp (-(1 / 2 ^ 27) * N) ≤ 1) :
    Nmax * (5 * V ^ 2 * (2 * Real.exp (-((1 / (4096 * N ^ 11)) ^ 2 * N ^ 24) / 8))) ≤
      V ^ (-D) / 3 := by
  have hN0 : 0 < N := by linarith
  have hV0 : 0 < V := by linarith
  have he1 : -((1 / (4096 * N ^ 11)) ^ 2 * N ^ 24) / 8 = -(1 / 2 ^ 27) * N ^ 2 := by
    field_simp; ring
  have he2 : Real.exp (-(1 / 2 ^ 27) * N ^ 2) ≤ Real.exp (-(1 / 2 ^ 27) * N) := by
    refine Real.exp_le_exp.2 ?_
    have : N ≤ N ^ 2 := by nlinarith
    nlinarith
  rw [he1]
  set E := Real.exp (-(1 / 2 ^ 27) * N) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have h1 : Nmax * (5 * V ^ 2 * (2 * Real.exp (-(1 / 2 ^ 27) * N ^ 2))) ≤
      a * N * (5 * N ^ 2 * (2 * E)) := by
    have hV2 : V ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hV0.le hVN 2
    have hx : 0 ≤ 5 * V ^ 2 * (2 * Real.exp (-(1 / 2 ^ 27) * N ^ 2)) := by positivity
    calc _ ≤ a * N * (5 * V ^ 2 * (2 * Real.exp (-(1 / 2 ^ 27) * N ^ 2))) :=
          mul_le_mul_of_nonneg_right hNm hx
      _ ≤ a * N * (5 * N ^ 2 * (2 * E)) := by gcongr
  have hND : N ^ (3 + D) = N ^ 3 * N ^ D := by
    rw [Real.rpow_add hN0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hVD : N ^ (-D) ≤ V ^ (-D) := Real.rpow_le_rpow_of_nonpos hV0 hVN (by linarith)
  have hNDp : 0 < N ^ D := Real.rpow_pos_of_pos hN0 D
  have hNinv : N ^ (-D) = 1 / N ^ D := by rw [Real.rpow_neg hN0.le, one_div]
  have h2 : a * N * (5 * N ^ 2 * (2 * E)) ≤ N ^ (-D) / 3 := by
    rw [hNinv, div_div, le_div_iff₀ (by positivity)]
    rw [hND] at hpe
    have : a * N * (5 * N ^ 2 * (2 * E)) * (N ^ D * 3) = 30 * a * (N ^ 3 * N ^ D) * E := by ring
    rw [this]; exact hpe
  linarith

/-- The second-chaos tests of §15.4 (entries and vector coordinates against weights at most
`1`) exceed `θ = 1/(4096N_g^{11})` on some piece with conditional probability at most
`V^{−D}/3`. -/
private theorem compare_ddEvent {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτm : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (hτn : ∀ ω, k₀ + τ ω ≤ n)
    (dd : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hddm : ∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b)
    (hddmean : ∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0)
    (ddc : ℕ → ℝ) (hddc : ∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) {Ng : ℝ} (hNg1 : 1 ≤ Ng)
    (hddsum : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ 1 / Ng ^ 24)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k₀] A)
    (u ep : ℕ → ℕ) (nd Nmax : ℕ) (W1 : Site l × Site l → Matrix (Site l) (Site l) ℝ)
    (hW1 : ∀ pr a b, |W1 pr a b| ≤ 1) (W2 : ℕ → Site l → ℤ × ℤ → Matrix (Site l) (Site l) ℝ)
    (hW2 : ∀ J c b a a', |W2 J c b a a'| ≤ 1) {a6 D : ℝ} (ha6 : 0 < a6) (hD : 0 < D)
    (hVN : (l : ℝ) ^ 2 ≤ Ng) (hNm : (Nmax : ℝ) ≤ a6 * Ng) (h4nd : (4 : ℝ) ^ nd ≤ (l : ℝ) ^ 2)
    (hpe : 30 * a6 * Ng ^ (3 + D) * Real.exp (-(1 / 2 ^ 27) * Ng) ≤ 1) :
    gridMeasure P (A ∩ {ω | ∃ J < Nmax,
      (∃ pr, ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ 1 / (4096 * Ng ^ 11) ≤
        |∑ j ∈ Finset.Ico (u J) k, (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|) ∨
      (∃ c, ∃ b ∈ testOffs nd (ep J), ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ 1 / (4096 * Ng ^ 11) ≤
        |∑ j ∈ Finset.Ico (u J) k,
          (if j < τ ω then ∑ a, ∑ a', W2 J c b a a' * dd j ω a a' else 0)|)}) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D) / 3) * gridMeasure P A := by
  classical
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := by nlinarith
  have hcardS : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hV, sq]
  have hoffs : ∀ e, ((testOffs nd e).card : ℝ) ≤ 4 * V := fun e =>
    (compare_offs_card nd e).trans (by linarith)
  set θ : ℝ := 1 / (4096 * Ng ^ 11) with hθ
  have hθ0 : 0 < θ := by positivity
  set e : ℝ := 2 * Real.exp (-(θ ^ 2 * Ng ^ 24) / 8) with he
  have hone : ∀ W : Matrix (Site l) (Site l) ℝ, (∀ a b, |W a b| ≤ 1) → ∀ lo hi : ℕ,
      gridMeasure P (A ∩ {ω | ∃ k, lo ≤ k ∧ k ≤ hi ∧ θ ≤ |∑ j ∈ Finset.Ico lo k,
        (if j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b else 0)|}) ≤
        ENNReal.ofReal e * gridMeasure P A := fun W hW lo hi =>
    stoppedSteps_azumaW P k₀ τ hτm hτn dd hddm hddmean ddc hddc hNg0 hddsum A hA lo hi W hW hθ0
  have hU : A ∩ {ω | ∃ J < Nmax,
      (∃ pr, ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤
        |∑ j ∈ Finset.Ico (u J) k, (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|) ∨
      (∃ c, ∃ b ∈ testOffs nd (ep J), ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤
        |∑ j ∈ Finset.Ico (u J) k,
          (if j < τ ω then ∑ a, ∑ a', W2 J c b a a' * dd j ω a a' else 0)|)} ⊆
      ⋃ J ∈ Finset.range Nmax,
        ((⋃ pr ∈ (Finset.univ : Finset (Site l × Site l)), A ∩ {ω | ∃ k, u J ≤ k ∧
          k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|}) ∪
        (⋃ q ∈ (Finset.univ ×ˢ testOffs nd (ep J) : Finset (Site l × (ℤ × ℤ))),
          A ∩ {ω | ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W2 J q.1 q.2 a b * dd j ω a b else 0)|})) := by
    rintro ω ⟨hωA, J, hJ, h⟩
    refine Set.mem_biUnion (Finset.mem_range.2 hJ) ?_
    rcases h with ⟨pr, hk⟩ | ⟨c, b, hb, hk⟩
    · exact Or.inl (Set.mem_biUnion (Finset.mem_univ pr) ⟨hωA, hk⟩)
    · exact Or.inr (Set.mem_biUnion (x := (c, b))
        (Finset.mem_product.2 ⟨Finset.mem_univ c, hb⟩) ⟨hωA, hk⟩)
  have hJb : ∀ J, gridMeasure P ((⋃ pr ∈ (Finset.univ : Finset (Site l × Site l)),
        A ∩ {ω | ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W1 pr a b * dd j ω a b else 0)|}) ∪
        (⋃ q ∈ (Finset.univ ×ˢ testOffs nd (ep J) : Finset (Site l × (ℤ × ℤ))),
          A ∩ {ω | ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |∑ j ∈ Finset.Ico (u J) k,
            (if j < τ ω then ∑ a, ∑ b, W2 J q.1 q.2 a b * dd j ω a b else 0)|})) ≤
      ENNReal.ofReal (5 * V ^ 2 * e) * gridMeasure P A := by
    intro J
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)).trans ?_
    refine (add_le_add (Finset.sum_le_sum fun pr _ => hone _ (hW1 pr) _ _)
      (Finset.sum_le_sum fun q _ => hone _ (hW2 J q.1 q.2) _ _)).trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul, ← mul_assoc]
    gcongr
    have hc1 : ((Finset.univ : Finset (Site l × Site l)).card : ℝ) = V ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod]; push_cast; rw [hcardS]; ring
    have hc2 : ((Finset.univ ×ˢ testOffs nd (ep J) : Finset (Site l × (ℤ × ℤ))).card : ℝ) ≤
        4 * V ^ 2 := by
      rw [Finset.card_product, Finset.card_univ]; push_cast; rw [hcardS]
      nlinarith [hoffs (ep J)]
    have he0 : 0 ≤ e := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add
      (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (5 * V ^ 2 * e) = (V ^ 2 + 4 * V ^ 2) * e := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) he0
  refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun J _ => hJb J).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  gcongr
  rw [he, hθ]
  exact compare_dd_num ha6 hD hNg1 hV1 hVN hNm hpe

/-- The weights of the moment event of §15.4 sum to at most `1` on a piece of epoch `e`:
`∑_{e ≤ q < nd} ∑_b 2^{e−q}⟨b⟩^{−9}/27 + ∑_b ⟨b⟩^{−9}/27 ≤ 1`. -/
private theorem compare_wt_sum (nd e : ℕ) :
    ∑ i ∈ (Finset.Ico e (nd + 1)).sigma (fun q => testOffs nd (if q < nd then q else e)),
      (if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - e) / interpJap i.2 ^ 9 / 27
        else 1 / interpJap i.2 ^ 9 / 27) ≤ 1 := by
  rw [Finset.sum_sigma]
  rcases le_or_gt e nd with hen | hen
  · rw [Finset.sum_Ico_succ_top hen, ite_eq_right (lt_irrefl nd)]
    have h1 : ∀ q ∈ Finset.Ico e nd, ∑ b ∈ testOffs nd (if q < nd then q else e),
        (if q < nd then (1 / 2 : ℝ) ^ (q - e) / interpJap b ^ 9 / 27
          else 1 / interpJap b ^ 9 / 27) ≤ (1 / 2 : ℝ) ^ (q - e) * (1 / 3) := by
      intro q hq
      have hq' : q < nd := (Finset.mem_Ico.1 hq).2
      simp only [ite_eq_left hq']
      have h9 := stoppedSteps_offs_sum nd q
      have : ∑ b ∈ testOffs nd q, (1 / 2 : ℝ) ^ (q - e) / interpJap b ^ 9 / 27 =
          (1 / 2 : ℝ) ^ (q - e) / 27 * ∑ b ∈ testOffs nd q, 1 / interpJap b ^ 9 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      rw [this]
      have : (0 : ℝ) ≤ (1 / 2) ^ (q - e) := by positivity
      nlinarith
    have h2 : ∑ b ∈ testOffs nd (if nd < nd then nd else e), (if nd < nd then
        (1 / 2 : ℝ) ^ (nd - e) / interpJap b ^ 9 / 27 else 1 / interpJap b ^ 9 / 27) ≤ 1 / 3 := by
      simp only [lt_irrefl, ite_false]
      have h9 := stoppedSteps_offs_sum nd e
      have : ∑ b ∈ testOffs nd e, 1 / interpJap b ^ 9 / 27 =
          (∑ b ∈ testOffs nd e, 1 / interpJap b ^ 9) / 27 := by rw [Finset.sum_div]
      rw [this]; linarith
    have hg : ∑ q ∈ Finset.Ico e nd, (1 / 2 : ℝ) ^ (q - e) * (1 / 3) ≤ 2 / 3 := by
      rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range]
      have : ∑ k ∈ Finset.range (nd - e), (1 / 2 : ℝ) ^ (e + k - e) =
          ∑ k ∈ Finset.range (nd - e), (1 / 2 : ℝ) ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
      rw [this]
      have := sum_geometric_two_le (nd - e)
      linarith
    simp only [lt_irrefl, ite_false] at h2 ⊢
    linarith [Finset.sum_le_sum h1]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num

/-- The minimal offsets have `⟨b⟩ ≤ 2^{nd}`. -/
private theorem compare_jap_le (nd q : ℕ) (b : ℤ × ℤ) (hb : b ∈ testOffs nd q) :
    interpJap b ≤ 2 ^ nd := by
  have hR : ((2 ^ (nd - q) : ℤ) / 2) = ((2 ^ (nd - q) / 2 : ℕ) : ℤ) := by push_cast; rfl
  simp only [testOffs, Finset.mem_product, Finset.mem_Icc, hR] at hb
  have h1 : 2 ^ (nd - q) / 2 ≤ 2 ^ nd / 2 :=
    Nat.div_le_div_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have h2 : 1 + 2 ^ nd / 2 ≤ 2 ^ nd := by
    rcases Nat.eq_zero_or_pos nd with h | h
    · subst h; norm_num
    · have : 2 ≤ 2 ^ nd := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ nd := Nat.pow_le_pow_right (by norm_num) h
      omega
  have hm : max |b.1| |b.2| ≤ ((2 ^ nd / 2 : ℕ) : ℤ) := by
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> omega
  have hz : (1 + max |b.1| |b.2| : ℤ) ≤ 2 ^ nd := by
    have : ((1 + 2 ^ nd / 2 : ℕ) : ℤ) ≤ ((2 ^ nd : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this
    have h3 : (((2 ^ nd / 2 : ℕ)) : ℤ) = (2 : ℤ) ^ nd / 2 := by push_cast; rfl
    rw [h3] at hm
    linarith
  unfold interpJap
  exact_mod_cast hz

/-- The final comparison of §15.4: the deterministic bound with `Z_op = Z_n + 1`,
`Z_n² ≤ K_op p`, `K ≤ K_K p`, `N_e ≤ ap`, `δ = N_g^{−36}`, `s_t − s_0 ≤ p ≤ N_g`,
`∑|e| ≤ N_g^{−14}` and `v ≥ N_g^{−1}` is at most
`(√K_op + √K_K + 3 + √a + a)(√(vp) + r_row√p + r_sm p)`. -/
private theorem compare_final_num {v p rrow rsm Ng Zn K Kop KK a Ne st E : ℝ} (hp : 1 ≤ p)
    (hrr : 0 ≤ rrow) (hrs : 0 ≤ rsm) (hNg : 1 ≤ Ng) (hv : Ng⁻¹ ≤ v) (hZn : 0 ≤ Zn)
    (hZn2 : Zn ^ 2 ≤ Kop * p) (hK0 : 0 ≤ K) (hK : K ≤ KK * p) (hNe : Ne ≤ a * p)
    (ha : 0 < a) (hst0 : 0 ≤ st) (hst : st ≤ p) (hpN : p ≤ Ng)
    (hE : E ≤ 1 / Ng ^ 14) :
    Real.sqrt v * (Zn + 1 + Real.sqrt K) + rrow * Real.sqrt Ne + rsm * Ne +
        Real.sqrt (1 / Ng ^ 36) * st + Ng ^ 8 * E ≤
      (Real.sqrt Kop + Real.sqrt KK + 3 + Real.sqrt a + a) *
        (Real.sqrt (v * p) + rrow * Real.sqrt p + rsm * p) := by
  have hNg0 : 0 < Ng := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hsv := Real.sqrt_nonneg v
  have hsp1 : 1 ≤ Real.sqrt p := by rw [Real.one_le_sqrt]; exact hp
  have hvp : Real.sqrt (v * p) = Real.sqrt v * Real.sqrt p := Real.sqrt_mul hv0.le p
  have hKop0 : 0 ≤ Kop := by
    by_contra h; push Not at h; nlinarith
  have hZ : Zn ≤ Real.sqrt Kop * Real.sqrt p := by
    rw [← Real.sqrt_mul hKop0]; exact Real.le_sqrt_of_sq_le hZn2
  have hKs : Real.sqrt K ≤ Real.sqrt KK * Real.sqrt p := by
    have hKK0 : 0 ≤ KK := by
      by_contra h; push Not at h; nlinarith
    rw [← Real.sqrt_mul hKK0]; exact Real.sqrt_le_sqrt hK
  have hNes : Real.sqrt Ne ≤ Real.sqrt a * Real.sqrt p := by
    rw [← Real.sqrt_mul ha.le]; exact Real.sqrt_le_sqrt hNe
  have hX0 : 0 ≤ Real.sqrt (v * p) := Real.sqrt_nonneg _
  have hδ : Real.sqrt (1 / Ng ^ 36) * st ≤ Real.sqrt (v * p) := by
    rw [← Real.sqrt_sq hst0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : st ^ 2 ≤ p * Ng := by nlinarith
    have h2 : 1 / Ng ^ 36 * (p * Ng) ≤ v * p := by
      have : 1 / Ng ^ 36 * (p * Ng) = p * (1 / Ng ^ 35) := by field_simp
      rw [this, mul_comm v]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine le_trans ?_ hv
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le hNg0 (by
        calc Ng = Ng ^ 1 := (pow_one _).symm
          _ ≤ Ng ^ 35 := pow_le_pow_right₀ hNg (by norm_num))
    calc 1 / Ng ^ 36 * st ^ 2 ≤ 1 / Ng ^ 36 * (p * Ng) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ v * p := h2
  have hee : Ng ^ 8 * E ≤ Real.sqrt (v * p) := by
    have h1 : Ng ^ 8 * E ≤ 1 / Ng ^ 6 := by
      calc Ng ^ 8 * E ≤ Ng ^ 8 * (1 / Ng ^ 14) := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 1 / Ng ^ 6 := by field_simp
    refine h1.trans ?_
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / Ng ^ 6 by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : (1 / Ng ^ 6) ^ 2 ≤ Ng⁻¹ := by
      rw [inv_eq_one_div, ← _root_.one_div_pow, ← pow_mul]
      have h3 : 1 / Ng ≤ 1 := by rw [div_le_one hNg0]; exact hNg
      have h4 : 0 ≤ 1 / Ng := by positivity
      calc (1 / Ng) ^ (6 * 2) ≤ (1 / Ng) ^ 1 := pow_le_pow_of_le_one h4 h3 (by norm_num)
        _ = 1 / Ng := pow_one _
    nlinarith
  have hA : Real.sqrt v * (Zn + 1 + Real.sqrt K) ≤
      (Real.sqrt Kop + 1 + Real.sqrt KK) * Real.sqrt (v * p) := by
    rw [hvp]
    have : Zn + 1 + Real.sqrt K ≤ (Real.sqrt Kop + 1 + Real.sqrt KK) * Real.sqrt p := by
      nlinarith
    nlinarith
  have hB : rrow * Real.sqrt Ne ≤ Real.sqrt a * (rrow * Real.sqrt p) := by
    nlinarith
  have hC : rsm * Ne ≤ a * (rsm * p) := by nlinarith
  have hR0 : 0 ≤ rrow * Real.sqrt p := by positivity
  have hS0 : 0 ≤ rsm * p := by positivity
  have hsa := Real.sqrt_nonneg a
  have hsK := Real.sqrt_nonneg Kop
  have hsKK := Real.sqrt_nonneg KK
  nlinarith

/-- `TestK` from the moment bound of §15.4: if at every `x` the weighted sum of the squared
scalar and vector maxima over the pieces `J < N_max` is at most `λ`, then the tests
`Z = √K_ι Z_ι + 1` satisfy `TestK` with `K = 432K_Mλ + 54N_max`, `K_ι ≤ K_M`. -/
private theorem compare_testK (nd : ℕ) (ep : ℕ → ℕ) (Ne Nmax : ℕ) (hNe : Ne ≤ Nmax)
    (hep : ∀ J < Nmax, ep J ≤ nd)
    (Zs : ℕ → (q : ℕ) → Site (2 ^ (nd - q)) → ℤ × ℤ → ℝ)
    (Zv : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℝ) {Ksc Kve KM lam : ℝ}
    (hsc0 : 0 ≤ Ksc) (hve0 : 0 ≤ Kve) (hsc : Ksc ≤ KM) (hve : Kve ≤ KM)
    (hmom : ∀ x' : Site (2 ^ nd), ∑ J ∈ Finset.range Nmax,
      ∑ i ∈ (Finset.Ico (ep J) (nd + 1)).sigma (fun q => testOffs nd (if q < nd then q else ep J)),
        (if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
          else 1 / interpJap i.2 ^ 9 / 27) *
        ((if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2
          else Zv J (interpSq nd (ep J) x') i.2) ^ 2 / 8) ≤ lam) :
    TestK nd ep Ne (fun J j Q b => Real.sqrt Ksc * Zs J j Q b + 1)
      (fun J Q b => Real.sqrt Kve * Zv J Q b + 1) (432 * KM * lam + 54 * Nmax) := by
  intro x'
  have hKM : 0 ≤ KM := hsc0.trans hsc
  have hsq : ∀ (K Z : ℝ), 0 ≤ K → K ≤ KM → (Real.sqrt K * Z + 1) ^ 2 ≤ 2 * KM * Z ^ 2 + 2 :=
    fun K Z hK hKM' => by
      have h1 : (Real.sqrt K * Z + 1) ^ 2 ≤ 2 * (Real.sqrt K * Z) ^ 2 + 2 := by
        nlinarith [sq_nonneg (Real.sqrt K * Z - 1)]
      rw [mul_pow, Real.sq_sqrt hK] at h1
      nlinarith [sq_nonneg Z]
  set S : ℕ → Finset (Σ _ : ℕ, ℤ × ℤ) := fun J =>
    (Finset.Ico (ep J) (nd + 1)).sigma (fun q => testOffs nd (if q < nd then q else ep J))
  set w : ℕ → (Σ _ : ℕ, ℤ × ℤ) → ℝ := fun J i =>
    if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
      else 1 / interpJap i.2 ^ 9 / 27
  set Z : ℕ → (Σ _ : ℕ, ℤ × ℤ) → ℝ := fun J i =>
    if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2 else Zv J (interpSq nd (ep J) x') i.2
  have hw0 : ∀ J i, 0 ≤ w J i := fun J i => by
    have := testsDetSteps_jap_pos i.2; simp only [w]; split_ifs <;> positivity
  have hterm : ∀ J < Nmax, ((∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
      (1 / 2) ^ (j - ep J) / interpJap b ^ 9 *
        (Real.sqrt Ksc * Zs J j (interpSq nd j x') b + 1) ^ 2) +
      ∑ b ∈ testOffs nd (ep J), (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 /
        interpJap b ^ 9) ≤ ∑ i ∈ S J, (432 * KM * (w J i * (Z J i ^ 2 / 8)) + 54 * w J i) := by
    intro J hJ
    simp only [S]
    rw [Finset.sum_sigma, Finset.sum_Ico_succ_top (hep J hJ)]
    refine add_le_add (Finset.sum_le_sum fun q hq => ?_) ?_
    · have hq' : q < nd := (Finset.mem_Ico.1 hq).2
      simp only [ite_eq_left hq', w, Z]
      refine Finset.sum_le_sum fun b _ => ?_
      have hj := testsDetSteps_jap_pos b
      have h := hsq Ksc (Zs J q (interpSq nd q x') b) hsc0 hsc
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ (q - ep J) / interpJap b ^ 9 := by positivity
      have := mul_le_mul_of_nonneg_left h h0
      have e : (1 / 2 : ℝ) ^ (q - ep J) / interpJap b ^ 9 *
          (2 * KM * Zs J q (interpSq nd q x') b ^ 2 + 2) =
          432 * KM * ((1 / 2) ^ (q - ep J) / interpJap b ^ 9 / 27 *
            (Zs J q (interpSq nd q x') b ^ 2 / 8)) +
          54 * ((1 / 2) ^ (q - ep J) / interpJap b ^ 9 / 27) := by ring
      linarith
    · simp only [lt_irrefl, ite_false, w, Z]
      refine Finset.sum_le_sum fun b _ => ?_
      have hj := testsDetSteps_jap_pos b
      have h := hsq Kve (Zv J (interpSq nd (ep J) x') b) hve0 hve
      have h0 : 0 ≤ 1 / interpJap b ^ 9 := by positivity
      have := mul_le_mul_of_nonneg_left h h0
      have e : (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 / interpJap b ^ 9 =
          1 / interpJap b ^ 9 * (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 := by
        ring
      have e2 : 1 / interpJap b ^ 9 * (2 * KM * Zv J (interpSq nd (ep J) x') b ^ 2 + 2) =
          432 * KM * (1 / interpJap b ^ 9 / 27 * (Zv J (interpSq nd (ep J) x') b ^ 2 / 8)) +
          54 * (1 / interpJap b ^ 9 / 27) := by ring
      linarith
  have hw1 : ∀ J, ∑ i ∈ S J, w J i ≤ 1 := fun J => compare_wt_sum nd (ep J)
  have hnn : ∀ J, 0 ≤ (∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
      (1 / 2) ^ (j - ep J) / interpJap b ^ 9 *
        (Real.sqrt Ksc * Zs J j (interpSq nd j x') b + 1) ^ 2) +
      ∑ b ∈ testOffs nd (ep J), (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 /
        interpJap b ^ 9 := fun J => by
    refine add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ => ?_)
      (Finset.sum_nonneg fun b _ => ?_) <;>
    · have := testsDetSteps_jap_pos b; positivity
  calc _ ≤ ∑ J ∈ Finset.range Nmax, ((∑ j ∈ Finset.Ico (ep J) nd, ∑ b ∈ testOffs nd j,
          (1 / 2) ^ (j - ep J) / interpJap b ^ 9 *
            (Real.sqrt Ksc * Zs J j (interpSq nd j x') b + 1) ^ 2) +
          ∑ b ∈ testOffs nd (ep J), (Real.sqrt Kve * Zv J (interpSq nd (ep J) x') b + 1) ^ 2 /
            interpJap b ^ 9) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hNe)
          fun J _ _ => hnn J
    _ ≤ ∑ J ∈ Finset.range Nmax, ∑ i ∈ S J,
          (432 * KM * (w J i * (Z J i ^ 2 / 8)) + 54 * w J i) :=
        Finset.sum_le_sum fun J hJ => hterm J (Finset.mem_range.1 hJ)
    _ = 432 * KM * (∑ J ∈ Finset.range Nmax, ∑ i ∈ S J, w J i * (Z J i ^ 2 / 8)) +
          54 * ∑ J ∈ Finset.range Nmax, ∑ i ∈ S J, w J i := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 432 * KM * lam + 54 * Nmax := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hmom x') (by positivity)) ?_
        have : ∑ J ∈ Finset.range Nmax, ∑ i ∈ S J, w J i ≤ ∑ J ∈ Finset.range Nmax, (1 : ℝ) :=
          Finset.sum_le_sum fun J _ => hw1 J
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
        linarith

/-- `c ≥ N_g^{−8}` gives `c^{−1/2} ≤ N_g⁴`. -/
private theorem compare_isqrt_le {Ng c : ℝ} (hNg : 1 ≤ Ng) (hc : 1 / Ng ^ 8 ≤ c) :
    1 / Real.sqrt c ≤ Ng ^ 4 := by
  have hNg0 : 0 < Ng := by linarith
  have h1 : Real.sqrt (1 / Ng ^ 8) = 1 / Ng ^ 4 := by
    rw [show (1 : ℝ) / Ng ^ 8 = (1 / Ng ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : 1 / Ng ^ 4 ≤ Real.sqrt c := h1 ▸ Real.sqrt_le_sqrt hc
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
  calc (1 : ℝ) = Ng ^ 4 * (1 / Ng ^ 4) := by field_simp
    _ ≤ Ng ^ 4 * Real.sqrt c := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Cauchy–Schwarz on a finite type of at most `N_g` elements: `∑|f| ≤ √N_g (∑f²)^{1/2}`. -/
private theorem compare_l1_le {κ : Type} [Fintype κ] {Ng : ℝ} (hcard : (Fintype.card κ : ℝ) ≤ Ng)
    (f : κ → ℝ) : ∑ a, |f a| ≤ Real.sqrt Ng * Real.sqrt (∑ a, f a ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |f a|)
  simp only [sq_abs, Finset.card_univ] at h
  rw [← Real.sqrt_mul (le_trans (Nat.cast_nonneg _) hcard)]
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun a _ => sq_nonneg _)

/-- The scalar test of §15.4 with a second-chaos part: if `|φᵀNφ'| ≤ σZ`,
`σ = √K√R`, `|φ|, |φ'| ≤ 1`, the second-chaos entries are at most `θ = 1/(4096N_g^{11})`,
`|κ| ≤ N_g` and `R ≥ N_g^{−14}`, then `|φᵀ(N + E)φ'| ≤ (√K Z + 1)√R`. -/
private theorem compare_tb_sc {κ : Type} [Fintype κ] (φ φ' : κ → ℝ) (hφ : ∀ a, |φ a| ≤ 1)
    (hφ' : ∀ a, |φ' a| ≤ 1) {Ng K R Z : ℝ} (hNg : 1 ≤ Ng) (hcard : (Fintype.card κ : ℝ) ≤ Ng)
    (hK : 0 ≤ K) (hR : 1 / Ng ^ 14 ≤ R) (N E : Matrix κ κ ℝ)
    (hN : |φ ⬝ᵥ (N *ᵥ φ')| ≤ Real.sqrt (K * R) * Z)
    (hE : ∀ a b, |E a b| ≤ 1 / (4096 * Ng ^ 11)) :
    |∑ a, ∑ a', φ a * (N + E) a a' * φ' a'| ≤ (Real.sqrt K * Z + 1) * Real.sqrt R := by
  have hNg0 : 0 < Ng := by linarith
  have hsplit : ∑ a, ∑ a', φ a * (N + E) a a' * φ' a' =
      φ ⬝ᵥ (N *ᵥ φ') + ∑ a, ∑ a', φ a * E a a' * φ' a' := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.add_apply]; ring
  have hEb : |∑ a, ∑ a', φ a * E a a' * φ' a'| ≤ Ng * Ng * (1 / (4096 * Ng ^ 11)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ a, |∑ a', φ a * E a a' * φ' a'| ≤ Ng * (1 / (4096 * Ng ^ 11)) := by
      intro a
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ a', |φ a * E a a' * φ' a'| ≤ 1 / (4096 * Ng ^ 11) := fun a' => by
        rw [abs_mul, abs_mul]
        calc |φ a| * |E a a'| * |φ' a'| ≤ 1 * (1 / (4096 * Ng ^ 11)) * 1 :=
              mul_le_mul (mul_le_mul (hφ a) (hE a a') (abs_nonneg _) zero_le_one) (hφ' a')
                (abs_nonneg _) (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum fun a' _ => this a').trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc Ng Ng]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hR7 : Ng * Ng * (1 / (4096 * Ng ^ 11)) ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hR)
    have e : (Ng * Ng * (1 / (4096 * Ng ^ 11))) ^ 2 = 1 / (4096 ^ 2 * Ng ^ 18) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := pow_le_pow_right₀ hNg (show 14 ≤ 18 by norm_num)
    have h2 : 0 < Ng ^ 14 := by positivity
    nlinarith
  rw [hsplit, Real.sqrt_mul hK] at *
  calc _ ≤ |φ ⬝ᵥ (N *ᵥ φ')| + |∑ a, ∑ a', φ a * E a a' * φ' a'| := abs_add_le _ _
    _ ≤ Real.sqrt K * Real.sqrt R * Z + Real.sqrt R := add_le_add hN (hEb.trans hR7)
    _ = _ := by ring

/-- The vector test of §15.4 with a second-chaos part: if the normalized noise vector
`1_P(Nφ')/√c` has norm at most `σZ`, `σ = √K√R`, the second-chaos coordinates satisfy
`|(Eφ')_a| ≤ θ = 1/(4096N_g^{11})` on `P`, `c ≥ N_g^{−8}`, `|κ| ≤ N_g` and `R ≥ N_g^{−13}`, then
`(∑_{a ∈ P} ((N + E)φ')_a²/c_a)^{1/2} ≤ (√K Z + 1)√R`. -/
private theorem compare_tb_ve {κ : Type} [Fintype κ] (c : κ → ℝ) (P : κ → Prop) [DecidablePred P]
    (φ' : κ → ℝ) {Ng K R Z : ℝ} (hNg : 1 ≤ Ng) (hc : ∀ a, 1 / Ng ^ 8 ≤ c a)
    (hcard : (Fintype.card κ : ℝ) ≤ Ng) (hK : 0 ≤ K) (hR : 1 / Ng ^ 13 ≤ R)
    (N E : Matrix κ κ ℝ)
    (hN : Real.sqrt (∑ a, (if P a then (N *ᵥ φ') a / Real.sqrt (c a) else 0) ^ 2) ≤
      Real.sqrt (K * R) * Z)
    (hE : ∀ a, P a → |(E *ᵥ φ') a| ≤ 1 / (4096 * Ng ^ 11)) :
    Real.sqrt (∑ a, if P a then (∑ a', (N + E) a a' * φ' a') ^ 2 / c a else 0) ≤
      (Real.sqrt K * Z + 1) * Real.sqrt R := by
  have hNg0 : 0 < Ng := by linarith
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_lt_of_le (by positivity) (hc a)
  have hre : ∀ a, (if P a then (∑ a', (N + E) a a' * φ' a') ^ 2 / c a else 0) =
      ((if P a then (N *ᵥ φ') a / Real.sqrt (c a) else 0) +
        (if P a then (E *ᵥ φ') a / Real.sqrt (c a) else 0)) ^ 2 := by
    intro a
    split_ifs
    · rw [← add_div, div_pow, Real.sq_sqrt (hc0 a).le]
      congr 2
      simp only [mulVec, dotProduct, ← Finset.sum_add_distrib, Matrix.add_apply, add_mul]
    · simp
  simp only [hre]
  refine (stoppedSteps_minkowski _ _ _).trans ?_
  have hEv : Real.sqrt (∑ a, (if P a then (E *ᵥ φ') a / Real.sqrt (c a) else 0) ^ 2) ≤
      Real.sqrt R := by
    refine Real.sqrt_le_sqrt ?_
    have h1 : ∀ a, (if P a then (E *ᵥ φ') a / Real.sqrt (c a) else 0) ^ 2 ≤
        (1 / (4096 * Ng ^ 11)) ^ 2 * Ng ^ 8 := by
      intro a
      split_ifs with hP
      · rw [div_pow, Real.sq_sqrt (hc0 a).le, div_le_iff₀ (hc0 a)]
        have h2 : (E *ᵥ φ') a ^ 2 ≤ (1 / (4096 * Ng ^ 11)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE a hP) 2
        have h3 : 1 ≤ Ng ^ 8 * c a := by
          have := mul_le_mul_of_nonneg_left (hc a) (show (0 : ℝ) ≤ Ng ^ 8 by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith [sq_nonneg ((E *ᵥ φ') a)]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine le_trans ?_ hR
    calc (Fintype.card κ : ℝ) * ((1 / (4096 * Ng ^ 11)) ^ 2 * Ng ^ 8)
        ≤ Ng * ((1 / (4096 * Ng ^ 11)) ^ 2 * Ng ^ 8) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / (4096 ^ 2 * Ng ^ 13) := by field_simp
      _ ≤ 1 / Ng ^ 13 := one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hNg0 13])
  rw [Real.sqrt_mul hK] at hN
  calc _ ≤ Real.sqrt K * Real.sqrt R * Z + Real.sqrt R := add_le_add hN hEv
    _ = _ := by ring

/-- The bilinear test of a sum of noise increments:
`φᵀ(∑_j a_j∑_y d_{jy}X_{jy})φ' = ∑_j a_j∑_y d_{jy}φᵀX_{jy}φ'`. -/
private theorem compare_bil_sum {κ ι : Type} [Fintype κ] [Fintype ι] (s : Finset ℕ)
    (a : ℕ → ℝ) (d : ℕ → ι → ℝ) (X : ℕ → ι → Matrix κ κ ℝ) (φ φ' : κ → ℝ) :
    φ ⬝ᵥ ((∑ j ∈ s, a j • ∑ y, d j y • X j y) *ᵥ φ') =
      ∑ j ∈ s, a j * ∑ y, d j y * (φ ⬝ᵥ (X j y *ᵥ φ')) := by
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]

/-- The coordinates of a sum of noise increments applied to `φ'`:
`((∑_j a_j∑_y d_{jy}X_{jy})φ')_c = ∑_j a_j∑_y d_{jy}(X_{jy}φ')_c`. -/
private theorem compare_vec_sum {κ ι : Type} [Fintype κ] [Fintype ι] (s : Finset ℕ)
    (a : ℕ → ℝ) (d : ℕ → ι → ℝ) (X : ℕ → ι → Matrix κ κ ℝ) (φ' : κ → ℝ) (c : κ) :
    ((∑ j ∈ s, a j • ∑ y, d j y • X j y) *ᵥ φ') c =
      ∑ j ∈ s, a j * ∑ y, d j y * (X j y *ᵥ φ') c := by
  simp only [sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- The second-chaos test against a single entry: `∑_{ab} 1_{(a,b) = (p,q)}E_{ab} = E_{pq}`. -/
private theorem compare_ent_sum {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix κ κ ℝ)
    (p q : κ) :
    ∑ a, ∑ b, (of fun a b => if a = p ∧ b = q then (1 : ℝ) else 0) a b * E a b = E p q := by
  simp [ite_and]

/-- The second-chaos test against a row: `∑_{a a'} 1_{a = c}φ(a')E_{aa'} = (Eφ)_c`. -/
private theorem compare_row_sum {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix κ κ ℝ)
    (φ : κ → ℝ) (c : κ) :
    ∑ a, ∑ a', (of fun a a' => if a = c then φ a' else 0) a a' * E a a' = (E *ᵥ φ) c := by
  simp only [of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single c
    (fun a _ ha => Finset.sum_eq_zero fun b _ => ite_eq_right ha) (by simp)]
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The bracket lower bounds of §15.4 at `N_g`: for `1 ≤ J ≤ 2^{nd}`, `4^{nd} ≤ N_g`,
`v ≥ N_g^{−1}` and `i ≤ nd`: `v4^{−i}/J^{24} ≥ N_g^{−14}` and `v/J^{24} ≥ N_g^{−13}`. -/
private theorem compare_R_low {Ng v J : ℝ} (nd i : ℕ) (hNg : 1 ≤ Ng) (hv : Ng⁻¹ ≤ v)
    (hJ1 : 1 ≤ J) (hJ : J ≤ 2 ^ nd) (h4 : (4 : ℝ) ^ nd ≤ Ng) (hi : i ≤ nd) :
    1 / Ng ^ 14 ≤ v * (1 / 4) ^ i / J ^ 24 ∧ 1 / Ng ^ 13 ≤ v / J ^ 24 := by
  have hNg0 : 0 < Ng := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ2 : J ^ 2 ≤ Ng := by
    calc J ^ 2 ≤ ((2 : ℝ) ^ nd) ^ 2 := pow_le_pow_left₀ hJ0.le hJ 2
      _ = 4 ^ nd := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ Ng := h4
  have hJ24 : J ^ 24 ≤ Ng ^ 12 := by
    calc J ^ 24 = (J ^ 2) ^ 12 := by rw [← pow_mul]
      _ ≤ Ng ^ 12 := pow_le_pow_left₀ (by positivity) hJ2 12
  have h4i : 1 / Ng ≤ (1 / 4 : ℝ) ^ i := by
    have : (4 : ℝ) ^ i ≤ Ng := le_trans (pow_le_pow_right₀ (by norm_num) hi) h4
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) this
  have hv' : 1 / Ng ≤ v := by rw [one_div]; exact hv
  have hvJ : 1 / Ng ^ 13 ≤ v / J ^ 24 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ v * Ng := by
      have := mul_le_mul_of_nonneg_right hv' hNg0.le
      rwa [one_div_mul_cancel hNg0.ne'] at this
    calc 1 * J ^ 24 ≤ 1 * Ng ^ 12 := by linarith
      _ ≤ v * Ng * Ng ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = v * Ng ^ 13 := by ring
  refine ⟨?_, hvJ⟩
  have h1 : v * (1 / 4) ^ i / J ^ 24 ≥ (v / J ^ 24) * (1 / Ng) := by
    rw [ge_iff_le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4i
      (le_trans (by positivity) hv')) (by positivity)
  calc 1 / Ng ^ 14 = 1 / Ng ^ 13 * (1 / Ng) := by field_simp
    _ ≤ v / J ^ 24 * (1 / Ng) := mul_le_mul_of_nonneg_right hvJ (by positivity)
    _ ≤ _ := h1
/-- A sum over `[lo, k)` cut at `t` is the sum over `[lo, min(k, t))`. -/
private theorem compare_legCut {M : Type*} [AddCommMonoid M] (F : ℕ → M) (lo k t : ℕ) :
    ∑ j ∈ Finset.Ico lo k, (if j < t then F j else 0) =
      ∑ j ∈ Finset.Ico lo (min k t), F j := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

/-- The matrix test of §15.4 [sub:continuation-4] with a second-order part: if the bilinear form
of `N` is at most `r√v‖f‖_c‖h‖_c`, the entries of `E` are at most `θ = 1/(4096N_g^{11})`,
`c ≥ N_g^{−8}`, `|κ| ≤ N_g` and `v ≥ N_g^{−1}`, then the normalized bilinear form of `N + E` is at
most `(r + 1)√v‖f‖‖h‖`. -/
private theorem compare_tb_mat {κ : Type} [Fintype κ] (c : κ → ℝ) {Ng v r : ℝ}
    (hNg : 1 ≤ Ng) (hc : ∀ a, 1 / Ng ^ 8 ≤ c a) (hcard : (Fintype.card κ : ℝ) ≤ Ng)
    (hv : Ng⁻¹ ≤ v) (N E : Matrix κ κ ℝ)
    (hN : ∀ f h : κ → ℝ, |f ⬝ᵥ (N *ᵥ h)| ≤
      r * Real.sqrt v * Real.sqrt (∑ a, c a * f a ^ 2) * Real.sqrt (∑ a, c a * h a ^ 2))
    (hE : ∀ a b, |E a b| ≤ 1 / (4096 * Ng ^ 11)) (f h : κ → ℝ) :
    |∑ a, ∑ b, f a / Real.sqrt (c a) * (N + E) a b * (h b / Real.sqrt (c b))| ≤
      (r + 1) * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := by
  have hNg0 : 0 < Ng := by linarith
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_lt_of_le (by positivity) (hc a)
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hsplit : ∑ a, ∑ b, f a / Real.sqrt (c a) * (N + E) a b * (h b / Real.sqrt (c b)) =
      (fun a => f a / Real.sqrt (c a)) ⬝ᵥ (N *ᵥ fun b => h b / Real.sqrt (c b)) +
        ∑ a, ∑ b, f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.add_apply]; ring
  have hnorm : ∀ w : κ → ℝ, ∑ a, c a * (w a / Real.sqrt (c a)) ^ 2 = ∑ a, w a ^ 2 := fun w =>
    Finset.sum_congr rfl fun a _ => by
      rw [div_pow, Real.sq_sqrt (hc0 a).le]
      field_simp [(hc0 a).ne']
  have hN := hN (fun a => f a / Real.sqrt (c a)) (fun b => h b / Real.sqrt (c b))
  rw [hnorm, hnorm] at hN
  have hd : ∀ a, 1 / Real.sqrt (c a) ≤ Ng ^ 4 := fun a => compare_isqrt_le hNg (hc a)
  have hd0 : ∀ a, 0 ≤ 1 / Real.sqrt (c a) := fun a => by positivity
  have hEb : |∑ a, ∑ b, f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b))| ≤
      1 / (4096 * Ng ^ 11) * Ng ^ 8 * ((∑ a, |f a|) * ∑ b, |h b|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have e : |f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b))| =
        |f a| * (1 / Real.sqrt (c a)) * |E a b| * (|h b| * (1 / Real.sqrt (c b))) := by
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg (c a)),
        abs_of_nonneg (Real.sqrt_nonneg (c b))]; ring
    rw [e]
    have h1 := mul_le_mul (hd a) (hd b) (hd0 b) (by positivity)
    have h2 := mul_le_mul h1 (hE a b) (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg (f a)) (abs_nonneg (h b)))
    calc |f a| * (1 / Real.sqrt (c a)) * |E a b| * (|h b| * (1 / Real.sqrt (c b)))
        = |f a| * |h b| * (1 / Real.sqrt (c a) * (1 / Real.sqrt (c b)) * |E a b|) := by ring
      _ ≤ |f a| * |h b| * (Ng ^ 4 * Ng ^ 4 * (1 / (4096 * Ng ^ 11))) := h3
      _ = _ := by ring
  have hf1 := compare_l1_le hcard f
  have hh1 := compare_l1_le hcard h
  have hsf := Real.sqrt_nonneg (∑ a, f a ^ 2)
  have hsh := Real.sqrt_nonneg (∑ a, h a ^ 2)
  have hsN : Real.sqrt Ng * Real.sqrt Ng = Ng := Real.mul_self_sqrt hNg0.le
  have hθv : 1 / (4096 * Ng ^ 11) * Ng ^ 8 * Ng ≤ Real.sqrt v := by
    have e : 1 / (4096 * Ng ^ 11) * Ng ^ 8 * Ng = 1 / (4096 * Ng ^ 2) := by field_simp
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ hv
    rw [inv_eq_one_div, div_pow, one_pow, div_le_div_iff₀ (by positivity) hNg0]
    nlinarith [pow_le_pow_right₀ hNg (show 1 ≤ 4 by norm_num)]
  have hE2 : |∑ a, ∑ b, f a / Real.sqrt (c a) * E a b * (h b / Real.sqrt (c b))| ≤
      Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := by
    refine hEb.trans ?_
    have hprod : (∑ a, |f a|) * ∑ b, |h b| ≤
        Ng * (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) := by
      calc (∑ a, |f a|) * ∑ b, |h b| ≤ (Real.sqrt Ng * Real.sqrt (∑ a, f a ^ 2)) *
            (Real.sqrt Ng * Real.sqrt (∑ a, h a ^ 2)) :=
          mul_le_mul hf1 hh1 (Finset.sum_nonneg fun b _ => abs_nonneg _) (by positivity)
        _ = Real.sqrt Ng * Real.sqrt Ng *
            (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) := by ring
        _ = _ := by rw [hsN]
    calc 1 / (4096 * Ng ^ 11) * Ng ^ 8 * ((∑ a, |f a|) * ∑ b, |h b|)
        ≤ 1 / (4096 * Ng ^ 11) * Ng ^ 8 *
          (Ng * (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 / (4096 * Ng ^ 11) * Ng ^ 8 * Ng *
          (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) := by ring
      _ ≤ Real.sqrt v * (Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2)) :=
          mul_le_mul_of_nonneg_right hθv (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ r * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) +
        Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := add_le_add hN hE2
    _ = _ := by ring

/-- The count of the moment event: `4^{nd}e^{−λ}(1 + 4e²)^N ≤ e^{−Dp}/3` for
`λ = N log(1 + 4e²) + (D + 2C)p + log 3` and `4^{nd} ≤ e^{2Cp}`. -/
private theorem compare_mom_num (nd N : ℕ) {p C D : ℝ}
    (h4 : (4 : ℝ) ^ nd ≤ Real.exp (2 * C * p)) :
    ((Finset.univ : Finset (Site (2 ^ nd))).card : ℝ) *
      Real.exp (-(N * Real.log (1 + 4 * Real.exp 2) + (D + 2 * C) * p + Real.log 3)) *
      (1 + 4 * Real.exp 2) ^ N ≤ Real.exp (-(D * p)) / 3 := by
  have hc : ((Finset.univ : Finset (Site (2 ^ nd))).card : ℝ) = 4 ^ nd := by
    rw [Finset.card_univ]
    simp only [Site, Fintype.card_prod, ZMod.card]
    push_cast
    rw [← mul_pow]; norm_num
  have he : (1 + 4 * Real.exp 2) ^ N = Real.exp (N * Real.log (1 + 4 * Real.exp 2)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 + 4 * Real.exp 2) ^ N), Real.log_pow]
  rw [hc, he, mul_assoc, ← Real.exp_add]
  have : -(N * Real.log (1 + 4 * Real.exp 2) + (D + 2 * C) * p + Real.log 3) +
      N * Real.log (1 + 4 * Real.exp 2) = -(2 * C * p) + -(D * p) - Real.log 3 := by ring
  rw [this, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_add, Real.exp_neg (2 * C * p),
    mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  rw [← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).2 h4

/-- `432K_Mλ + 54N ≤ (432K_M(4a + D + 2C + 2) + 54a)p` for
`λ = N log(1 + 4e²) + (D + 2C)p + log 3`, `N ≤ ap` and `p ≥ 1`. -/
private theorem compare_K_num {N p C D a KM : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (hKM : 0 ≤ KM)
    (hNa : N ≤ a * p) :
    432 * KM * (N * Real.log (1 + 4 * Real.exp 2) + (D + 2 * C) * p + Real.log 3) +
      54 * N ≤ (432 * KM * (4 * a + D + 2 * C + 2) + 54 * a) * p := by
  have h4 : Real.log (1 + 4 * Real.exp 2) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have he2 : Real.exp 2 = Real.exp (1 / 2) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    have h0 : (0 : ℝ) ≤ 1 + 1 / 2 + (1 / 2) ^ 2 / 2 := by norm_num
    have h6 : 6 ≤ Real.exp 2 := by
      rw [he2]
      calc (6 : ℝ) ≤ (1 + 1 / 2 + (1 / 2) ^ 2 / 2) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ h0 h1 4
    nlinarith
  have h3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hlam : N * Real.log (1 + 4 * Real.exp 2) + (D + 2 * C) * p + Real.log 3 ≤
      (4 * a + D + 2 * C + 2) * p := by
    have : N * Real.log (1 + 4 * Real.exp 2) ≤ 4 * (a * p) :=
      (mul_le_mul_of_nonneg_left h4 hN).trans (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left hlam (show 0 ≤ 432 * KM by positivity)
  linarith

set_option maxHeartbeats 1000000 in
-- The scalar, vector and second-order tests of one interval are bounded in one argument.
/-- §15.4 [sub:continuation-4], the comparison (15.8) [eq:F4] on the node grid for a track adapted
to the grid past, without returns: the coefficients satisfy the step bounds before the stopping
index `τ`, where the cell masses are only bounded above. At a reached node `t` at which the basic
data, the mass drift with `1/4` and the operator bound of the first primitive hold, the pairing is
at most `C_D(√(vp) + r_row√p + r_sm p)` times the actions, outside conditional probability
`e^{−Dp}`. -/
private theorem compare_core (κm κp mlo mhi bin Bin J0 J60 Mhi Cdisp Kop Clab D : ℝ)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hm : 0 < mlo ∧ mlo ≤ mhi) (hb : 0 < bin ∧ bin ≤ Bin)
    (hMhi : 0 < Mhi) (hKop : 0 ≤ Kop) (hClab : 0 ≤ Clab) (hD : 0 < D) :
    ∃ CD N0 : ℝ, 0 < CD ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (γ m x Ng v rrow rsm p : ℝ) (k₀ nT : ℕ)
      (T : GridSpace (Site l) n Ωs → Spatial.Track l) (τ : GridSpace (Site l) n Ωs → ℕ)
      (Rm dd ee : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ddc : ℕ → ℝ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → m = 1 / γ → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng 36 → 1 ≤ x →
      Ng⁻¹ ≤ v → 0 ≤ rrow → 0 ≤ rsm → 1 ≤ p → p ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      gridTime g (k₀ + nT) - gridTime g k₀ ≤ p → k₀ + nT ≤ n →
      2 ≤ Spatial.ellAt m (gridTime g k₀) → Spatial.ellAt m (gridTime g (k₀ + nT)) ≤ l →
      (l : ℝ) ≤ Spatial.ellAt m (gridTime g k₀) * Real.exp (Clab * p) →
      (∀ ω j, (T ω).s j = gridTime g (k₀ + j)) → (∀ ω, (T ω).ret = ∅) →
      (∀ ω, (T ω).Consistent) →
      (∀ j a, Measurable[gridPast (k₀ + j)] fun ω => ((T ω).dat j).c a) →
      (∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => B j y ω a b) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, τ ω ≤ nT) →
      MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, ∀ j < τ ω, (T ω).BasicHyp m κm κp 0 Mhi bin Bin J0 J60 j) →
      (∀ ω ∈ A, ∀ j < τ ω, (T ω).MassDrift (1 / 4) j) →
      (∀ ω ∈ A, ∀ j < τ ω,
        Spatial.StepDecomp g γ x k₀ (T ω) (Rm j ω) (fun y => B j y ω) (dd j ω) (ee j ω) ω j ∧
          Spatial.StepBounds g γ k₀ (T ω) m κm κp v rrow rsm Cdisp (Rm j ω)
            (fun y => B j y ω) j) →
      (∀ j ω, (dd j ω)ᵀ = dd j ω ∧ ∀ a, ∑ b, dd j ω a b = 0) →
      (∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b) →
      (∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0) →
      (∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) →
      ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ Ng ^ (-24 : ℝ) →
      (∀ ω ∈ A, ∑ j ∈ Finset.range (τ ω), ∑ a, ∑ b, |ee j ω a b| ≤ Ng ^ (-14 : ℝ)) →
      (∀ ω ∈ A, ∀ j < τ ω, ∀ a, Ng ^ (-8 : ℝ) ≤ ((T ω).dat j).c a) →
      gridMeasure P (A ∩ {ω | ∃ t, 0 < t ∧ t ≤ τ ω ∧
        (T ω).BasicHyp m κm κp mlo mhi bin Bin J0 J60 t ∧ (T ω).MassDrift (1 / 4) t ∧
        (∀ i k, i ≤ k → k ≤ t →
          gridTime g (k₀ + k) - gridTime g (k₀ + i) ≤ 2 * Real.log 2 → ∀ f h : Site l → ℝ,
          |f ⬝ᵥ ((∑ j ∈ Finset.Ico i k, (boxInd x (drawAt ω (k₀ + j)) *
              Real.sqrt (g.stepVarN γ (k₀ + j))) • ∑ y, drawAt ω (k₀ + j) y • B j y ω) *ᵥ h)| ≤
            Real.sqrt (Kop * p) * Real.sqrt v * Real.sqrt (∑ a, ((T ω).dat i).c a * f a ^ 2) *
              Real.sqrt (∑ a, ((T ω).dat i).c a * h a ^ 2)) ∧
        ∃ w z, (T ω).Admissible t w ∧ (T ω).Admissible t z ∧
        CD * (Real.sqrt (v * p) + rrow * Real.sqrt p + rsm * p) *
          Real.sqrt ((T ω).action t w * (T ω).action t z) < |(T ω).gridMart t w z|}) ≤
        ENNReal.ofReal (Real.exp (-(D * p))) * gridMeasure P A := by
  classical
  obtain ⟨η₁, Λ₀, hη₁, hΛ₀, hTD⟩ :=
    spatial_testsDet κm κp mlo mhi bin Bin J0 J60 1 hκ hm hb one_pos
  set Cd : ℝ := max Cdisp 1 with hCd
  have hCd1 : 1 ≤ Cd := le_max_right _ _
  set Nmul : ℕ := 4 + ⌊3 * Real.log 2 / 1⌋₊ with hNmul
  obtain ⟨C, hC, hTDC⟩ := hTD Cd (by linarith) Nmul
  set a6 : ℝ := 6 + 1 / 1 with ha6
  have ha6p : 0 < a6 := by positivity
  set H0 : ℝ := 16 * 4 ^ 38 * Cd with hH0
  set Ksc : ℝ := 576 * 2 ^ 38 * H0 ^ 2 * Mhi with hKsc
  set Kve : ℝ := 64 * H0 * Mhi with hKve
  set KM : ℝ := max Ksc Kve with hKM
  set KK : ℝ := 432 * KM * (4 * a6 + D + 2 * Clab + 2) + 54 * a6 with hKK
  set Ctot : ℝ := Real.sqrt Kop + Real.sqrt KK + 3 + Real.sqrt a6 + a6 with hCtot
  have hKsc0 : 0 < Ksc := by positivity
  have hKve0 : 0 < Kve := by positivity
  have hKM0 : 0 < KM := lt_max_of_lt_left hKsc0
  obtain ⟨N1, hN10, hN1⟩ :=
    stoppedSteps_poly_exp (30 * a6) (3 + 2 * D) (1 / 2 ^ 27) (by positivity)
  refine ⟨C * Ctot, max N1 2, by positivity, ?_⟩
  intro l _ n Ωs _ P _ g γ m x Ng v rrow rsm p k₀ nT T τ Rm dd ee B ddc A hγ hγ1 hmγ hN0 hlN hmesh
    hx hv hrr hrs hp1 hpV htime htopn h2ℓ hℓtop hside hsT hret hcons hdcm hBm hτm hτnT hA hBH
    hMD hStep hdds hddm hddmean hddc hddsum hee hlow
  have hstd : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hτn : ∀ ω, k₀ + τ ω ≤ n := fun ω => (Nat.add_le_add_left (hτnT ω) k₀).trans htopn
  -- numerics
  have hNg2 : 2 ≤ Ng := le_trans (le_max_right _ _) hN0
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V := by nlinarith
  have hV0 : 0 < V := by linarith
  have hVN : V ≤ Ng := hlN
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hpN : p ≤ Ng := by
    have := Real.log_le_sub_one_of_pos hV0
    linarith
  have hp0 : 0 < p := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hm0 : 0 < m := by rw [hmγ]; positivity
  have hN8 : Ng ^ (-8 : ℝ) = 1 / Ng ^ 8 := by rw [Real.rpow_neg hNg0.le, one_div]; norm_cast
  have hN14 : Ng ^ (-14 : ℝ) = 1 / Ng ^ 14 := by rw [Real.rpow_neg hNg0.le, one_div]; norm_cast
  have hN24 : Ng ^ (-24 : ℝ) = 1 / Ng ^ 24 := by rw [Real.rpow_neg hNg0.le, one_div]; norm_cast
  have hN36 : g.mesh ≤ 1 / Ng ^ 36 := by
    have h := hmesh
    unfold GridNodes.MeshCond at h
    rwa [Real.rpow_neg hNg0.le, ← one_div, show ((36 : ℝ)) = ((36 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
  -- the node times
  set s : ℕ → ℝ := fun j => gridTime g (k₀ + j) with hs
  have hs_mono : Monotone s := fun a b h => stoppedSteps_time_mono g (by omega)
  have hs_lt : ∀ j, k₀ + j < n → s j < s (j + 1) := fun j hj =>
    (stoppedSteps_time_step g hj).1
  have hs_step : ∀ j, k₀ + j < n → s (j + 1) - s j ≤ 1 / Ng ^ 36 := fun j hj =>
    (stoppedSteps_time_step g hj).2.trans hN36
  have hNg36 : 1 / Ng ^ 36 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := le_self_pow₀ hNg1 (by norm_num : (36 : ℕ) ≠ 0)
    linarith
  have hlog2 := testsDetSteps_log2
  -- the last node of the interval
  set top := nT with htop
  replace h2ℓ : 2 ≤ ellAt m (s 0) := by simpa only [hs, add_zero] using h2ℓ
  replace hside : (l : ℝ) ≤ ellAt m (s 0) * Real.exp (Clab * p) := by
    simpa only [hs, add_zero] using hside
  replace hℓtop : ellAt m (s top) ≤ l := hℓtop
  have hell_mono : ∀ a b : ℝ, a ≤ b → ellAt m a ≤ ellAt m b := fun a b h => by
    unfold ellAt; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm0.le
  have hℓ0l : ellAt m (s 0) ≤ l :=
    (hell_mono _ _ (hs_mono (Nat.zero_le top))).trans hℓtop
  obtain ⟨nd, ⟨hn1, hn2⟩, -⟩ := interp_scale_unique l (ellAt m (s 0)) (by linarith) hℓ0l
  -- the schedule
  have hptop : s top - s 0 ≤ p := by simpa only [hs, add_zero] using htime
  obtain ⟨u, ep, Ne, Nmax, hu0, humono, hule, hpiece, hcount, hNmax, hNe⟩ :=
    stoppedSteps_sched l m 1 p s ∅ top nd one_pos hm0
      (fun j hj => hs_lt j (by omega))
      (fun j hj => (hs_step j (by omega)).trans (hNg36.trans (by linarith)))
      (fun j hj => absurd hj (Finset.notMem_empty j)) hn1 hn2 hℓtop hptop hp1
  have hNmaxN : (Nmax : ℝ) ≤ a6 * Ng := by
    calc (Nmax : ℝ) ≤ a6 * p := hNmax
      _ ≤ a6 * Ng := mul_le_mul_of_nonneg_left hpN ha6p.le
  have hun : ∀ J, k₀ + u J ≤ n := fun J => (Nat.add_le_add_left (hule J) k₀).trans htopn
  have humJ : ∀ J, u J ≤ u (J + 1) := fun J => humono (Nat.le_succ J)
  have h4p : (4 : ℝ) ^ nd ≤ Real.exp (2 * Clab * p) := by
    have hℓ0 : 0 < ellAt m (s 0) := by linarith
    have h1 : (2 : ℝ) ^ nd ≤ Real.exp (Clab * p) := by
      have h2 : (0 : ℝ) < 2 ^ nd := by positivity
      rw [le_div_iff₀ h2] at hn1
      exact le_of_mul_le_mul_left (hn1.trans hside) hℓ0
    calc (4 : ℝ) ^ nd = (2 ^ nd) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ Real.exp (Clab * p) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * Clab * p) := by rw [← Real.exp_natCast_mul]; ring_nf
  -- the effective coefficients and the tests
  obtain ⟨ind, hind⟩ : ∃ ind : ℕ → GridSpace (Site l) n Ωs → ℝ,
      ind = fun j ω => if ω ∈ A ∧ j < τ ω then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      Bt = fun j y ω => ind j ω • B j y ω := ⟨_, rfl⟩
  obtain ⟨σsc, hσsc⟩ : ∃ σsc : ℕ → ℕ → ℤ × ℤ → ℝ,
      σsc = fun J q b => Real.sqrt (Ksc * v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24) :=
    ⟨_, rfl⟩
  obtain ⟨asc, hasc⟩ : ∃ asc : ℕ → (q : ℕ) → Site (2 ^ (nd - q)) → ℤ × ℤ → ℕ →
      GridSpace (Site l) n Ωs → Site l → ℝ,
      asc = fun J q Q b i ω y => if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
        (testHat l nd q Q ⬝ᵥ (Bt (i - k₀) y ω *ᵥ testHat l nd q (interpShift nd q Q b))) /
          σsc J q b else 0 := ⟨_, rfl⟩
  have hIcc : ∀ J, (Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).Nonempty := fun J =>
    ⟨k₀ + u J, Finset.mem_Icc.2 ⟨le_rfl, Nat.add_le_add_left (humJ J) k₀⟩⟩
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → (q : ℕ) → Site (2 ^ (nd - q)) → ℤ × ℤ →
      GridSpace (Site l) n Ωs → ℝ,
      Zs = fun J q Q b ω => (Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup' (hIcc J) fun k =>
        |∑ i ∈ Finset.Ico (k₀ + u J) k, boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) *
          ∑ y, asc J q Q b i ω y * drawAt ω i y| := ⟨_, rfl⟩
  obtain ⟨σve, hσve⟩ : ∃ σve : ℤ × ℤ → ℝ,
      σve = fun b => Real.sqrt (Kve * v / interpJap b ^ 24) := ⟨_, rfl⟩
  obtain ⟨bve, hbve⟩ : ∃ bve : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ → ℕ → Site l →
      GridSpace (Site l) n Ωs → Site l → ℝ,
      bve = fun J Q b i y ω c => if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
        (if interpSq nd (ep J) (interpSite l nd c) = Q then
          (Bt (i - k₀) y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c /
            Real.sqrt (((T ω).dat (u J)).c c) else 0) / σve b else 0 := ⟨_, rfl⟩
  obtain ⟨Zv, hZv⟩ : ∃ Zv : (J : ℕ) → Site (2 ^ (nd - ep J)) → ℤ × ℤ →
      GridSpace (Site l) n Ωs → ℝ,
      Zv = fun J Q b ω => (Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup' (hIcc J) fun k =>
        Real.sqrt (∑ c, (∑ i ∈ Finset.range k, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2) := ⟨_, rfl⟩
  set Zn : ℝ := Real.sqrt (Kop * p) with hZn
  set θ : ℝ := 1 / (4096 * Ng ^ 11) with hθ
  obtain ⟨Went, hWent⟩ : ∃ Went : Site l × Site l → Matrix (Site l) (Site l) ℝ,
      Went = fun pr => of fun a b => if a = pr.1 ∧ b = pr.2 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨Wvec, hWvec⟩ : ∃ Wvec : ℕ → Site l → ℤ × ℤ → Matrix (Site l) (Site l) ℝ,
      Wvec = fun J c b => of fun a a' => if a = c then testHat l nd (ep J)
        (interpShift nd (ep J) (interpSq nd (ep J) (interpSite l nd c)) b) a' else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ddS, hddS⟩ : ∃ ddS : Matrix (Site l) (Site l) ℝ → ℕ → ℕ →
      GridSpace (Site l) n Ωs → ℝ,
      ddS = fun W lo k ω => ∑ j ∈ Finset.Ico lo k,
        (if j < τ ω then ∑ a, ∑ b, W a b * dd j ω a b else 0) := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ wt : ℕ → (Σ _ : ℕ, ℤ × ℤ) → ℝ,
      wt = fun J i => if i.1 < nd then (1 / 2) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
        else 1 / interpJap i.2 ^ 9 / 27 := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℕ → Finset (Σ _ : ℕ, ℤ × ℤ),
      Sm = fun J => (Finset.Ico (ep J) (nd + 1)).sigma
        (fun q => testOffs nd (if q < nd then q else ep J)) := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ Zm : ℕ → Site (2 ^ nd) → (Σ _ : ℕ, ℤ × ℤ) →
      GridSpace (Site l) n Ωs → ℝ,
      Zm = fun J x' i ω => if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2 ω
        else Zv J (interpSq nd (ep J) x') i.2 ω := ⟨_, rfl⟩
  set lamM : ℝ := Nmax * Real.log (1 + 4 * Real.exp 2) + (D + 2 * Clab) * p + Real.log 3
    with hlamM
  -- the two exceptional events
  set Edd : Set (GridSpace (Site l) n Ωs) := {ω | ∃ J < Nmax,
    (∃ pr, ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧ θ ≤ |ddS (Went pr) (u J) k ω|) ∨
    (∃ c, ∃ b ∈ testOffs nd (ep J), ∃ k, u J ≤ k ∧ k ≤ u (J + 1) ∧
      θ ≤ |ddS (Wvec J c b) (u J) k ω|)} with hEdd
  set Emom : Set (GridSpace (Site l) n Ωs) := {ω | ∃ x' ∈ (Finset.univ : Finset (Site (2 ^ nd))),
    lamM ≤ ∑ J ∈ Finset.range Nmax, ∑ i ∈ Sm J, wt J i * (Zm J x' i ω ^ 2 / 8)} with hEmom
  set VD : ℝ := Real.exp (-(D * p)) with hVD
  have hVD0 : 0 < VD := Real.exp_pos _
  -- measurability of the effective coefficients
  have hindm : ∀ j, Measurable[gridPast (k₀ + j)] (ind j) := by
    intro j
    have hs' : MeasurableSet[gridPast (k₀ + j)] {ω | ω ∈ A ∧ j < τ ω} := by
      have h1 := (hτm j).compl
      simp only [Set.compl_ofPred, not_le] at h1
      exact (gridPast_mono (Nat.le_add_right k₀ j) _ hA).inter h1
    rw [hind]
    exact Measurable.ite hs' measurable_const measurable_const
  have hBtm : ∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => Bt j y ω a b := by
    intro j y a b
    rw [hBt]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (hindm j).mul (hBm j y a b)
  have hBt_on : ∀ ω ∈ A, ∀ j y, Bt j y ω = if j < τ ω then B j y ω else 0 := by
    intro ω hω j y
    rw [hBt, hind]
    by_cases h : j < τ ω
    · simp [hω, h]
    · simp [h]
  have hBt_sym : ∀ j y ω, (Bt j y ω)ᵀ = Bt j y ω := by
    intro j y ω
    rw [hBt, hind]
    by_cases h : ω ∈ A ∧ j < τ ω
    · simp only [ite_eq_left h, one_smul]
      exact ((hStep ω h.1 j h.2).2.2.1 y).1
    · simp [ite_eq_right h]
  have hcJm : ∀ J a, Measurable[gridPast (k₀ + u J)] fun ω => ((T ω).dat (u J)).c a :=
    fun J a => hdcm (u J) a
  have hsumΔ : ∀ a b, a ≤ b → ∑ j ∈ Finset.Ico a b, (s (j + 1) - s j) = s b - s a := by
    intro a b hab
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hlen2 : ∀ J < Nmax, s (u (J + 1)) - s (u J) ≤ 2 := fun J hJ => by
    have := (hpiece J hJ).2.2.1
    have hl2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).2 (by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith)
    linarith
  have hwsplit : ∀ J, ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n,
      (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then F i else 0) =
        ∑ j ∈ Finset.Ico (u J) (u (J + 1)), F (k₀ + j) := by
    intro J F
    rw [← Finset.sum_range_add_sum_Ico _ (hun (J + 1))]
    have h0 : ∑ i ∈ Finset.Ico (k₀ + u (J + 1)) n,
        (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then F i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Ico] at hi; rw [ite_eq_right (by omega)]
    rw [h0, add_zero, Finset.range_eq_Ico]
    exact stoppedSteps_window_sum F k₀ (u J) (u (J + 1)) (u (J + 1)) 0 (Nat.zero_le _)
      (humJ J) le_rfl
  -- the facts at one step of one piece
  have hstepfacts : ∀ ω ∈ A, ∀ J < Nmax, ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      (T ω).epoch j ≤ nd ∧ ep J ≤ (T ω).epoch j + 1 ∧ (T ω).epoch j ≤ ep J + 1 ∧
      (∀ I, (interpGrid l nd ((T ω).epoch j)).cellMass ((T ω).dat j).c I ≤ Mhi) ∧
      0 < ellAt m (s j) ∧ ellAt m (s j) ≤ 2 * ((l : ℝ) / 2 ^ nd * 2 ^ ep J) ∧
      ((T ω).dat j).IsMarkov ∧
      (∀ a, ∑ b, ((T ω).dat j).P a b * (1 + SpatialData.rho (ellAt m (s j)) a b) ^ 40 ≤ Cd) ∧
      (∀ a, ((T ω).dat j).c a ≤ 2 * ((T ω).dat (u J)).c a) ∧
      StepBounds g γ k₀ (T ω) m κm κp v rrow rsm Cdisp (Rm j ω) (fun y => B j y ω) j ∧
      0 ≤ s (j + 1) - s j := by
    intro ω hω J hJ j hj1 hj2 hjτ
    have hBω := hBH ω hω j hjτ
    have hsω : ∀ i < j, (T ω).s i < (T ω).s (i + 1) := fun i hi => by
      rw [hsT, hsT]; exact hs_lt i (by have := hτn ω; omega)
    have hn1' : ellAt m ((T ω).s 0) ≤ (l : ℝ) / 2 ^ nd := by rw [hsT]; exact hn1
    have hn2' : (l : ℝ) / 2 ^ nd < 2 * ellAt m ((T ω).s 0) := by rw [hsT]; exact hn2
    obtain ⟨-, -, -, hep_nd, hlo, hhi, hG, -⟩ := testsDetSteps_setup (T ω)
      ⟨hκ.2.1, hκ.2.2⟩ hsω hBω hn1' hn2' le_rfl
    rw [hsT] at hlo hhi
    obtain ⟨-, -, -, -, hpw⟩ := hpiece J hJ
    obtain ⟨hw1, hw2⟩ := hpw j hj1 hj2.le
    have hr0 : 0 < (l : ℝ) / 2 ^ nd := by positivity
    obtain ⟨hc1, hc2⟩ := testsDetSteps_ep_close hr0 hlo hhi hw1 hw2
    obtain ⟨hDec, hSB⟩ := hStep ω hω j hjτ
    have hdisp : ∀ a, ∑ b, ((T ω).dat j).P a b * (1 + SpatialData.rho (ellAt m (s j)) a b) ^ 40
        ≤ Cd := fun a => by
      have := hSB.1.2.2.2.2 a
      rw [hsT] at this
      exact this.trans (le_max_left _ _)
    have hℓpos : 0 < ellAt m (s j) := by unfold ellAt; positivity
    -- the mass comparison inside the piece
    have hmd := hMD ω hω j hjτ
    have hret' : ∀ i ∈ (T ω).ret, ¬ (u J < i ∧ i ≤ j) := fun i hi => by
      rw [hret ω] at hi
      exact absurd hi (Finset.notMem_empty i)
    have hsuj : (T ω).s (u J) ≤ (T ω).s j := by rw [hsT, hsT]; exact hs_mono hj1
    have hsuj2 : (T ω).s j - (T ω).s (u J) ≤ 4 * Real.log 2 := by
      rw [hsT, hsT]
      have h1 := hs_mono hj2.le
      have h2 := (hpiece J hJ).2.2.1
      linarith
    have hmass := fun a => (testsDetSteps_mass (T ω) (hcons ω) hBω.1 hmd le_rfl hj1 le_rfl hret'
      hsuj hsuj2 a).1
    refine ⟨hep_nd, hc2, hc1, fun I => (hBω.2.1 j le_rfl _ hG I).2.1, hℓpos, hw2,
      (hBω.1 j le_rfl).1, hdisp, hmass, hSB, ?_⟩
    have := hs_lt j (by have := hτn ω; omega)
    linarith
  -- the scalar, vector and matrix brackets of one step
  have hsc_br : ∀ ω ∈ A, ∀ J < Nmax, ∀ q, ep J ≤ q → q < nd → ∀ (Q : Site (2 ^ (nd - q))) b,
      b ∈ testOffs nd q → ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      g.stepVarN γ (k₀ + j) * ∑ y, (testHat l nd q Q ⬝ᵥ
          (B j y ω *ᵥ testHat l nd q (interpShift nd q Q b))) ^ 2 ≤
        Ksc * v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2 * (s (j + 1) - s j) := by
    intro ω hω J hJ q hq1 hq2 Q b hb j hj1 hj2 hjτ
    obtain ⟨he3, he1, he2, hM, hℓ, hℓw, hMk, hdisp, -, hSB, hΔ⟩ :=
      hstepfacts ω hω J hJ j hj1 hj2 hjτ
    have h4 := hSB.2.2.2 (testHat l nd q Q) (testHat l nd q (interpShift nd q Q b))
    rw [hsT, hsT] at h4
    have hr := stoppedSteps_sc_rate l ((T ω).dat j) hMk nd q (ep J) ((T ω).epoch j) hq2.le hq1
      he1 (by omega) he3 hM Q b hb hℓ hℓw hdisp
    have hjb := testsDetSteps_jap_pos b
    have hjb1 : 1 ≤ interpJap b := by
      have := (testsDetSteps_jap_ge b).1; have := abs_nonneg (b.1 : ℝ); linarith
    have h2438 : 1 / interpJap b ^ 38 ≤ 1 / interpJap b ^ 24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hjb1 (by norm_num))
    have hrate : ∑ a, ((T ω).dat j).c a * ((T ω).dat j).varAt (testHat l nd q Q) a *
        ((T ω).dat j).varAt (testHat l nd q (interpShift nd q Q b)) a ≤
        Ksc * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2 := by
      refine hr.trans ?_
      have : 288 * 2 ^ 38 * (16 * 4 ^ 38 * Cd) ^ 2 * Mhi * (1 / 4) ^ (q - ep J) /
          interpJap b ^ 38 = Ksc * (1 / 4) ^ (q - ep J) / 2 * (1 / interpJap b ^ 38) := by
        rw [hKsc, hH0]; ring
      rw [this]
      have : Ksc * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2 =
          Ksc * (1 / 4) ^ (q - ep J) / 2 * (1 / interpJap b ^ 24) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h2438 (by positivity)
    calc _ ≤ v * (∑ a, ((T ω).dat j).c a * ((T ω).dat j).varAt (testHat l nd q Q) a *
          ((T ω).dat j).varAt (testHat l nd q (interpShift nd q Q b)) a) * (s (j + 1) - s j) := h4
      _ ≤ v * (Ksc * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 / 2) * (s (j + 1) - s j) := by
          gcongr
      _ = _ := by ring
  have hjap1 : ∀ b : ℤ × ℤ, 1 ≤ interpJap b := fun b => by
    have := (testsDetSteps_jap_ge b).1; have := abs_nonneg (b.1 : ℝ); linarith
  have hve_br : ∀ ω ∈ A, ∀ J < Nmax, ∀ (Q : Site (2 ^ (nd - ep J))) b, b ∈ testOffs nd (ep J) →
      ∀ j, u J ≤ j → j < u (J + 1) → j < τ ω →
      g.stepVarN γ (k₀ + j) * ∑ y, ∑ c ∈ Finset.univ.filter
          (fun c => interpSq nd (ep J) (interpSite l nd c) = Q),
          (B j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c ^ 2 /
            ((T ω).dat (u J)).c c ≤
        Kve * v / interpJap b ^ 24 / 2 * (s (j + 1) - s j) := by
    intro ω hω J hJ Q b hb j hj1 hj2 hjτ
    obtain ⟨he3, he1, he2, hM, hℓ, hℓw, hMk, hdisp, hc2, hSB, hΔ⟩ :=
      hstepfacts ω hω J hJ j hj1 hj2 hjτ
    have hcJ : ∀ a, 0 < ((T ω).dat (u J)).c a := fun a =>
      ((hBH ω hω j hjτ).1 (u J) hj1).1.1 a
    have h3 : ∀ (f : Site l → ℝ) a, g.stepVarN γ (k₀ + j) *
        ∑ y, ((B j y ω *ᵥ f) a / ((T ω).dat j).c a) ^ 2 ≤
        v * ((T ω).dat j).varAt f a * (s (j + 1) - s j) := fun f a => by
      have := hSB.2.2.1 f a; rwa [hsT, hsT] at this
    have hvb := stoppedSteps_vec_bracket ((T ω).dat j) hMk _ hcJ hc2 (B j · ω) hv0.le hΔ h3
      (Finset.univ.filter (fun c => interpSq nd (ep J) (interpSite l nd c) = Q))
      (testHat l nd (ep J) (interpShift nd (ep J) Q b))
    have hr := stoppedSteps_ve_rate l ((T ω).dat j) hMk nd (ep J) ((T ω).epoch j)
      (hpiece J hJ).2.1 he1 he2 he3 hM Q b hb hℓ hℓw hdisp
    have hjb := testsDetSteps_jap_pos b
    have h2438 : 1 / interpJap b ^ 38 ≤ 1 / interpJap b ^ 24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (hjap1 b) (by norm_num))
    refine hvb.trans ?_
    calc 2 * v * (s (j + 1) - s j) * ∑ a ∈ Finset.univ.filter
          (fun c => interpSq nd (ep J) (interpSite l nd c) = Q),
          ((T ω).dat j).c a * ((T ω).dat j).varAt
            (testHat l nd (ep J) (interpShift nd (ep J) Q b)) a
        ≤ 2 * v * (s (j + 1) - s j) * (16 * (16 * 4 ^ 38 * Cd) * Mhi / interpJap b ^ 38) := by
          gcongr
      _ = Kve * v / 2 * (s (j + 1) - s j) * (1 / interpJap b ^ 38) := by
          rw [hKve, hH0]; ring
      _ ≤ Kve * v / 2 * (s (j + 1) - s j) * (1 / interpJap b ^ 24) := by gcongr
      _ = _ := by ring
  have h2nd : (2 : ℝ) ^ nd ≤ l := by
    have h1 : 2 ≤ (l : ℝ) / 2 ^ nd := h2ℓ.trans hn1
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) nd]
  have h4nd : (4 : ℝ) ^ nd ≤ V := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, hV]
    exact pow_le_pow_left₀ (by positivity) h2nd 2
  have hcardS : (Fintype.card (Site l) : ℝ) = V := by
    simp [Site, ZMod.card, hV, sq]
  have hV4 : 4 ≤ V := by
    have h2 : 2 ≤ (l : ℝ) := h2ℓ.trans hℓ0l
    rw [hV]; nlinarith
  have hVDle : V ^ (-(2 * D)) ≤ VD := by
    have hlog4 : 1 ≤ Real.log V := by
      have h1 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h2 := Real.log_le_log (by norm_num) hV4
      have h3 := Real.log_two_gt_d9
      linarith
    rw [Real.rpow_def_of_pos hV0, hVD]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hbdd : gridMeasure P (A ∩ Edd) ≤ ENNReal.ofReal (VD / 3) * gridMeasure P A := by
    have hW1 : ∀ pr a b, |Went pr a b| ≤ 1 := by
      intro pr a b; rw [hWent]; simp only [of_apply]; split_ifs <;> simp
    have hW2 : ∀ J c b a a', |Wvec J c b a a'| ≤ 1 := by
      intro J c b a a'; rw [hWvec]; simp only [of_apply]; split_ifs
      · unfold testHat
        rw [abs_of_nonneg (interp_hat_nonneg _ _ _ _)]; exact interp_hat_le_one _ _ _ _
      · simp
    rw [hEdd, hddS]
    refine (compare_ddEvent P k₀ τ hτm hτn dd hddm hddmean ddc hddc hNg1 (hN24 ▸ hddsum) A hA u ep
      nd Nmax Went hW1 Wvec hW2 ha6p (show 0 < 2 * D by linarith) hVN hNmaxN h4nd
      (hN1 Ng (le_trans (le_max_left _ _) hN0))).trans ?_
    gcongr
  have hbmom : gridMeasure P (A ∩ Emom) ≤ ENNReal.ofReal (VD / 3) * gridMeasure P A := by
    have hΔ0 : ∀ j, 0 ≤ s (j + 1) - s j := fun j => by
      have := hs_mono (Nat.le_succ j); linarith
    have hBt0 : ∀ ω j y, ¬ (ω ∈ A ∧ j < τ ω) → Bt j y ω = 0 := fun ω j y h => by
      rw [hBt, hind]; simp only [ite_eq_right h, zero_smul]
    have hpiece_sum : ∀ J < Nmax, ∑ j ∈ Finset.Ico (u J) (u (J + 1)), (s (j + 1) - s j) / 2 ≤ 1 :=
      fun J hJ => by
        rw [← Finset.sum_div, hsumΔ _ _ (humJ J)]; linarith [hlen2 J hJ]
    have hBil_m : ∀ j y (f h : Site l → ℝ), Measurable[gridPast (k₀ + j)]
        fun ω => f ⬝ᵥ (Bt j y ω *ᵥ h) := by
      intro j y f h
      simp only [dotProduct, mulVec]
      exact Finset.measurable_sum _ fun a _ => measurable_const.mul
        (Finset.measurable_sum _ fun b _ => (hBtm j y a b).mul measurable_const)
    have hVec_m : ∀ j y (h : Site l → ℝ) c, Measurable[gridPast (k₀ + j)]
        fun ω => (Bt j y ω *ᵥ h) c := by
      intro j y h c
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun b _ => (hBtm j y c b).mul measurable_const
    -- the scalar brackets on a piece
    have hcap_sc : ∀ J < Nmax, ∀ q, ep J ≤ q → q < nd → ∀ (Q : Site (2 ^ (nd - q))) b,
        b ∈ testOffs nd q → ∀ ω, ∑ i ∈ Finset.Ico (k₀ + u J) (k₀ + u (J + 1)),
          g.stepVarN γ i * ∑ y, asc J q Q b i ω y ^ 2 ≤ 1 := by
      intro J hJ q hq1 hq2 Q b hb ω
      have hjb := testsDetSteps_jap_pos b
      have hσ2 : σsc J q b ^ 2 = Ksc * v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24 := by
        rw [hσsc]; exact Real.sq_sqrt (by positivity)
      have hσ : 0 < σsc J q b ^ 2 := by rw [hσ2]; positivity
      rw [add_comm k₀ (u J), add_comm k₀ (u (J + 1)), ← Finset.sum_Ico_add']
      refine (Finset.sum_le_sum fun j hj => ?_).trans (hpiece_sum J hJ)
      rw [Finset.mem_Ico] at hj
      have hw : k₀ + u J ≤ j + k₀ ∧ j + k₀ < k₀ + u (J + 1) := by omega
      have hjk : j + k₀ - k₀ = j := by omega
      simp only [hasc, ite_eq_left hw, hjk, div_pow, ← Finset.sum_div]
      rw [show j + k₀ = k₀ + j from add_comm _ _, mul_div_assoc', div_le_iff₀ hσ]
      by_cases hc : ω ∈ A ∧ j < τ ω
      · simp only [hBt_on ω hc.1, ite_eq_left hc.2]
        refine (hsc_br ω hc.1 J hJ q hq1 hq2 Q b hb j hj.1 hj.2 hc.2).trans (le_of_eq ?_)
        rw [hσ2]; ring
      · simp only [hBt0 ω j _ hc, zero_mulVec, dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        have := hΔ0 j
        positivity
    -- the vector brackets on a piece
    have hcap_ve : ∀ J < Nmax, ∀ (Q : Site (2 ^ (nd - ep J))) b, b ∈ testOffs nd (ep J) → ∀ ω,
        ∑ i ∈ Finset.range n, g.stepVarN γ i * ∑ y, ∑ c, bve J Q b i y ω c ^ 2 ≤ 1 := by
      intro J hJ Q b hb ω
      have hjb := testsDetSteps_jap_pos b
      have hσ2 : σve b ^ 2 = Kve * v / interpJap b ^ 24 := by
        rw [hσve]; exact Real.sq_sqrt (by positivity)
      have hσ : 0 < σve b ^ 2 := by rw [hσ2]; positivity
      have e : ∀ i, g.stepVarN γ i * ∑ y, ∑ c, bve J Q b i y ω c ^ 2 =
          if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then g.stepVarN γ i * ∑ y, ∑ c,
            ((if interpSq nd (ep J) (interpSite l nd c) = Q then
              (Bt (i - k₀) y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c /
                Real.sqrt (((T ω).dat (u J)).c c) else 0) / σve b) ^ 2 else 0 := by
        intro i
        by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
        · simp only [hbve, ite_eq_left hw]
        · simp only [hbve, ite_eq_right hw]; simp
      simp only [e]
      rw [hwsplit J]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (hpiece_sum J hJ)
      rw [Finset.mem_Ico] at hj
      rw [Nat.add_sub_cancel_left]
      by_cases hc : ω ∈ A ∧ j < τ ω
      · have hcJ : ∀ a, 0 < ((T ω).dat (u J)).c a := fun a =>
          ((hBH ω hc.1 j hc.2).1 (u J) hj.1).1.1 a
        have hre : ∀ y, ∑ c, ((if interpSq nd (ep J) (interpSite l nd c) = Q then
            (Bt j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c /
              Real.sqrt (((T ω).dat (u J)).c c) else 0) / σve b) ^ 2 =
            (∑ c ∈ Finset.univ.filter (fun c => interpSq nd (ep J) (interpSite l nd c) = Q),
              (B j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) c ^ 2 /
                ((T ω).dat (u J)).c c) / σve b ^ 2 := by
          intro y
          rw [Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hBt_on ω hc.1, ite_eq_left hc.2]
          split_ifs
          · rw [div_pow, div_pow, Real.sq_sqrt (hcJ c).le]
          · simp
        simp only [hre, ← Finset.sum_div]
        rw [mul_div_assoc', div_le_iff₀ hσ]
        refine (hve_br ω hc.1 J hJ Q b hb j hj.1 hj.2 hc.2).trans (le_of_eq ?_)
        rw [hσ2]; ring
      · simp only [hBt0 ω j _ hc, zero_mulVec, Pi.zero_apply, zero_div, ite_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        have := hΔ0 j
        positivity
    -- measurability of the running maxima
    have hasc_m : ∀ J q Q b i y, Measurable[gridPast i] fun ω => asc J q Q b i ω y := by
      intro J q Q b i y
      rw [hasc]
      by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
      · simp only [ite_eq_left hw]
        have h := hBil_m (i - k₀) y (testHat l nd q Q) (testHat l nd q (interpShift nd q Q b))
        rw [show k₀ + (i - k₀) = i by omega] at h
        exact h.div_const _
      · simp only [ite_eq_right hw]; exact measurable_const
    have hbve_m : ∀ J Q b i y c, Measurable[gridPast i] fun ω => bve J Q b i y ω c := by
      intro J Q b i y c
      rw [hbve]
      by_cases hw : k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)
      · simp only [ite_eq_left hw]
        split_ifs
        · have h := hVec_m (i - k₀) y (testHat l nd (ep J) (interpShift nd (ep J) Q b)) c
          rw [show k₀ + (i - k₀) = i by omega] at h
          exact (h.div (((hdcm (u J) c).sqrt).mono (gridPast_mono (by omega)) le_rfl)).div_const _
        · simp only [zero_div]; exact measurable_const
      · simp only [ite_eq_right hw]; exact measurable_const
    have hZs_m : ∀ J q Q b, Measurable[gridPast (k₀ + u (J + 1))] (Zs J q Q b) := by
      intro J q Q b
      rw [hZs]
      have h : Measurable[gridPast (k₀ + u (J + 1))] ((Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup'
          (hIcc J) fun k ω => |∑ i ∈ Finset.Ico (k₀ + u J) k, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y|) :=
        Finset.sup'_induction (hIcc J) _
          (p := fun f => Measurable[gridPast (k₀ + u (J + 1))] f)
          (fun _f hf _g hg => Measurable.sup hf hg) (fun k hk => by
          rw [Finset.mem_Icc] at hk
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun i hi => ?_)
          rw [Finset.mem_Ico] at hi
          have hd := stoppedSteps_draw_meas (ι := Site l) (Ωs := Ωs)
            (show i < k₀ + u (J + 1) by omega)
          refine (((stoppedSteps_box_meas x).comp hd).mul measurable_const).mul
            (Finset.measurable_sum _ fun y _ => ?_)
          exact ((hasc_m J q Q b i y).mono (gridPast_mono (by omega)) le_rfl).mul
            ((measurable_pi_apply y).comp hd))
      convert h using 1
      ext ω
      rw [Finset.sup'_apply]
    have hZv_m : ∀ J Q b, Measurable[gridPast (k₀ + u (J + 1))] (Zv J Q b) := by
      intro J Q b
      rw [hZv]
      have h : Measurable[gridPast (k₀ + u (J + 1))] ((Finset.Icc (k₀ + u J) (k₀ + u (J + 1))).sup'
          (hIcc J) fun k ω => Real.sqrt (∑ c, (∑ i ∈ Finset.range k, boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2)) :=
        Finset.sup'_induction (hIcc J) _
          (p := fun f => Measurable[gridPast (k₀ + u (J + 1))] f)
          (fun _f hf _g hg => Measurable.sup hf hg) (fun k hk => by
          rw [Finset.mem_Icc] at hk
          refine (Finset.measurable_sum _ fun c _ => ?_).sqrt
          refine (Finset.measurable_sum _ fun i hi => ?_).pow_const 2
          rw [Finset.mem_range] at hi
          have hd := stoppedSteps_draw_meas (ι := Site l) (Ωs := Ωs)
            (show i < k₀ + u (J + 1) by omega)
          refine (((stoppedSteps_box_meas x).comp hd).mul measurable_const).mul
            (Finset.measurable_sum _ fun y _ => ?_)
          exact ((measurable_pi_apply y).comp hd).mul
            ((hbve_m J Q b i y c).mono (gridPast_mono (by omega)) le_rfl))
      convert h using 1
      ext ω
      rw [Finset.sup'_apply]
    -- the moment bound
    have hmom := stoppedSteps_momentEvent P k₀ u humono Nmax (Finset.univ : Finset (Site (2 ^ nd)))
      (fun J x' => {x'} ×ˢ Sm J) (fun J p => wt J p.2)
      (fun J p => by
        rw [hwt]; have := testsDetSteps_jap_pos p.2.2; dsimp only; split_ifs <;> positivity)
      (fun J _ x' _ => by
        rw [Finset.sum_product, Finset.sum_singleton, hSm, hwt]; exact compare_wt_sum nd (ep J))
      (fun J p ω => Zm J p.1 p.2 ω)
      (fun J p ω => by
        rw [hZm]; dsimp only
        split_ifs
        · rw [hZs]
          exact Finset.le_sup'_of_le _ (Finset.mem_Icc.2 ⟨le_rfl, Nat.add_le_add_left (humJ J) k₀⟩)
            (abs_nonneg _)
        · rw [hZv]
          exact Finset.le_sup'_of_le _ (Finset.mem_Icc.2 ⟨le_rfl, Nat.add_le_add_left (humJ J) k₀⟩)
            (Real.sqrt_nonneg _))
      (fun J p => by
        rw [hZm]; dsimp only
        split_ifs
        · exact hZs_m J _ _ _
        · exact hZv_m J _ _)
      (fun J hJ x' _ p hp B hB t ht => by
        obtain ⟨p1, q, b⟩ := p
        rw [Finset.mem_product, Finset.mem_singleton, hSm, Finset.mem_sigma, Finset.mem_Ico] at hp
        obtain ⟨rfl, ⟨hq1, hq2⟩, hb⟩ := hp
        rw [hZm]; dsimp only
        by_cases hq : q < nd
        · simp only [ite_eq_left hq] at hb ⊢
          rw [hZs]
          exact stoppedSteps_unitTail P g hγ x (k₀ + u J) (k₀ + u (J + 1))
            (Nat.add_le_add_left (humJ J) k₀) (asc J q (interpSq nd q p1) b)
            (hasc_m J q _ b) (hcap_sc J hJ q hq1 hq _ b hb) B hB t ht
        · simp only [ite_eq_right hq] at hb ⊢
          rw [hZv]
          exact stoppedSteps_vecTail P g hγ x (k₀ + u J) (k₀ + u (J + 1))
            (Nat.add_le_add_left (humJ J) k₀) (hun (J + 1)) (bve J (interpSq nd (ep J) p1) b)
            (hbve_m J _ b) (fun i hi y ω c => by
              rw [hbve]; dsimp only
              rw [ite_eq_right (show ¬ (k₀ + u J ≤ i ∧ i < k₀ + u (J + 1)) by omega)])
            (hcap_ve J hJ _ b hb) B hB t ht)
      A (by rw [hu0, add_zero]; exact hA) lamM
    have hsub : A ∩ Emom ⊆ A ∩ {ω | ∃ x' ∈ (Finset.univ : Finset (Site (2 ^ nd))),
        lamM ≤ ∑ J ∈ Finset.range Nmax, ∑ p ∈ {x'} ×ˢ Sm J,
          wt J p.2 * (Zm J p.1 p.2 ω ^ 2 / 8)} := by
      rintro ω ⟨hωA, x', hx', h⟩
      refine ⟨hωA, x', hx', ?_⟩
      simp only [Finset.sum_product, Finset.sum_singleton]
      exact h
    refine (measure_mono hsub).trans (hmom.trans ?_)
    gcongr
    exact compare_mom_num nd Nmax h4p
  refine (measure_mono (t := (A ∩ Edd) ∪ (A ∩ Emom)) ?_).trans ?_
  · rintro ω ⟨hω, t, ht0, htτ, hBS, hmd, hopb, w, z, hAw, hAz, hlt⟩
    by_contra hno
    have hnE : ω ∉ Edd := fun h => hno (Or.inl ⟨hω, h⟩)
    have hnM : ω ∉ Emom := fun h => hno (Or.inr ⟨hω, h⟩)
    rw [hEdd, Set.mem_ofPred_eq] at hnE
    rw [hEmom, Set.mem_ofPred_eq] at hnM
    have httop : t ≤ top := htτ.trans (hτnT ω)
    have htn : k₀ + t ≤ n := (Nat.add_le_add_left httop k₀).trans htopn
    obtain ⟨hNeN, hkuNe, huNe, -⟩ := hNe t httop
    have hJN : ∀ J < Ne t, J < Nmax := fun J hJ => lt_of_lt_of_le hJ hNeN
    have hcJ : ∀ J < Ne t, ∀ a, 1 / Ng ^ 8 ≤ ((T ω).dat (u J)).c a := fun J hJ a => by
      have := hlow ω hω (u J) (lt_of_lt_of_le (huNe J hJ) htτ) a; rwa [hN8] at this
    have hcardN : (Fintype.card (Site l) : ℝ) ≤ Ng := hcardS ▸ hVN
    have h4N : (4 : ℝ) ^ nd ≤ Ng := h4nd.trans hVN
    have hhat : ∀ q (Q : Site (2 ^ (nd - q))) a, |testHat l nd q Q a| ≤ 1 := fun q Q a => by
      unfold testHat
      rw [abs_of_nonneg (interp_hat_nonneg _ _ _ _)]; exact interp_hat_le_one _ _ _ _
    -- the effective increments
    obtain ⟨M, hM⟩ : ∃ M : ℕ → Matrix (Site l) (Site l) ℝ, M = fun j => if j < t then
        (boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j))) •
          (∑ y, drawAt ω (k₀ + j) y • B j y ω) + dd j ω else 0 := ⟨_, rfl⟩
    obtain ⟨Nn, hNn⟩ : ∃ Nn : ℕ → ℕ → Matrix (Site l) (Site l) ℝ, Nn = fun lo k =>
        ∑ j ∈ Finset.Ico lo k, (boxInd x (drawAt ω (k₀ + j)) *
          Real.sqrt (g.stepVarN γ (k₀ + j))) • ∑ y, drawAt ω (k₀ + j) y • Bt j y ω := ⟨_, rfl⟩
    obtain ⟨Ed, hEd⟩ : ∃ Ed : ℕ → ℕ → Matrix (Site l) (Site l) ℝ, Ed = fun lo k =>
        ∑ j ∈ Finset.Ico lo k, (if j < τ ω then dd j ω else 0) := ⟨_, rfl⟩
    have hprim : ∀ J < Ne t, ∀ k, u J ≤ k → k ≤ u (J + 1) → ∃ k', u J ≤ k' ∧ k' ≤ u (J + 1) ∧
        k' ≤ t ∧ testPrim M (u J) k = Nn (u J) k' + Ed (u J) k' := by
      intro J hJ k hk1 hk2
      refine ⟨min k t, le_min hk1 (huNe J hJ).le, (min_le_left _ _).trans hk2, min_le_right _ _, ?_⟩
      unfold testPrim
      rw [hNn, hEd, ← Finset.sum_add_distrib, hM, compare_legCut]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < τ ω := by
        have := (Finset.mem_Ico.1 hj).2
        have := min_le_right k t
        omega
      simp only [hBt_on ω hω, ite_eq_left hj']
    -- the second-chaos tests
    have hEnt : ∀ J < Ne t, ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ a b,
        |Ed (u J) k a b| ≤ 1 / (4096 * Ng ^ 11) := by
      intro J hJ k hk1 hk2 a b
      by_contra hc
      push Not at hc
      refine hnE ⟨J, hJN J hJ, Or.inl ⟨(a, b), k, hk1, hk2, ?_⟩⟩
      have key : ddS (Went (a, b)) (u J) k ω = Ed (u J) k a b := by
        rw [hddS, hWent, hEd]
        dsimp only
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact compare_ent_sum _ a b
        · rfl
      rw [key]; exact hc.le
    have hRow : ∀ J < Ne t, ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ b ∈ testOffs nd (ep J), ∀ c,
        |(Ed (u J) k *ᵥ testHat l nd (ep J)
          (interpShift nd (ep J) (interpSq nd (ep J) (interpSite l nd c)) b)) c| ≤
          1 / (4096 * Ng ^ 11) := by
      intro J hJ k hk1 hk2 b hb c
      by_contra hc
      push Not at hc
      refine hnE ⟨J, hJN J hJ, Or.inr ⟨c, b, hb, k, hk1, hk2, ?_⟩⟩
      have key : ddS (Wvec J c b) (u J) k ω = (Ed (u J) k *ᵥ testHat l nd (ep J)
          (interpShift nd (ep J) (interpSq nd (ep J) (interpSite l nd c)) b)) c := by
        rw [hddS, hWvec, hEd]
        dsimp only
        rw [sum_mulVec, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact compare_row_sum _ _ c
        · simp
      rw [key]; exact hc.le
    -- the matrix tests
    have hTB1 : ∀ J < Ne t, ∀ k, u J ≤ k → k ≤ u (J + 1) → ∀ f h : Site l → ℝ,
        |∑ a, ∑ b, f a / Real.sqrt (((T ω).dat (u J)).c a) * testPrim M (u J) k a b *
            (h b / Real.sqrt (((T ω).dat (u J)).c b))| ≤
          (Zn + 1) * Real.sqrt v * Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, h a ^ 2) := by
      intro J hJ k hk1 hk2 f h
      obtain ⟨k', hk1', hk2', hkt, he⟩ := hprim J hJ k hk1 hk2
      rw [he]
      refine compare_tb_mat _ hNg1 (hcJ J hJ) hcardN hv _ _ (fun f' h' => ?_)
        (hEnt J hJ k' hk1' hk2') f h
      have hlen : s k' - s (u J) ≤ 2 * Real.log 2 :=
        (sub_le_sub_right (hs_mono hk2') _).trans (hpiece J (hJN J hJ)).2.2.1
      have h1 := hopb (u J) k' hk1' hkt hlen f' h'
      have h2 : Nn (u J) k' = ∑ j ∈ Finset.Ico (u J) k', (boxInd x (drawAt ω (k₀ + j)) *
          Real.sqrt (g.stepVarN γ (k₀ + j))) • ∑ y, drawAt ω (k₀ + j) y • B j y ω := by
        rw [hNn]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < τ ω := by have := (Finset.mem_Ico.1 hj).2; omega
        simp only [hBt_on ω hω, ite_eq_left hj']
      rw [h2]
      exact h1
    -- the scalar tests
    have hTB2 : ∀ J < Ne t, ∀ j, ep J ≤ j → j < nd → ∀ (Q : Site (2 ^ (nd - j))),
        ∀ b ∈ testOffs nd j, ∀ k, u J ≤ k → k ≤ u (J + 1) →
        |∑ a, ∑ a', testHat l nd j Q a * testPrim M (u J) k a a' *
            testHat l nd j (interpShift nd j Q b) a'| ≤
          (Real.sqrt Ksc * Zs J j Q b ω + 1) *
            Real.sqrt (v * (1 / 4) ^ (j - ep J) / interpJap b ^ 24) := by
      intro J hJ q hq1 hq2 Q b hb k₁ hk1₁ hk2₁
      obtain ⟨k, hk1, hk2, -, he⟩ := hprim J hJ k₁ hk1₁ hk2₁
      rw [he]
      have hjb := testsDetSteps_jap_pos b
      have hR := (compare_R_low nd (q - ep J) hNg1 hv (hjap1 b) (compare_jap_le nd q b hb) h4N
        (by omega)).1
      refine compare_tb_sc _ _ (hhat _ _) (hhat _ _) hNg1 hcardN hKsc0.le hR _ _ ?_
        (hEnt J hJ k hk1 hk2)
      have hσ : Real.sqrt (Ksc * (v * (1 / 4) ^ (q - ep J) / interpJap b ^ 24)) = σsc J q b := by
        rw [hσsc]; congr 1; ring
      have hσ0 : 0 ≤ σsc J q b := by rw [hσsc]; exact Real.sqrt_nonneg _
      have hσp : 0 < σsc J q b := by
        rw [hσsc]; exact Real.sqrt_pos.2 (by positivity)
      have hZ : |∑ i ∈ Finset.Ico (k₀ + u J) (k₀ + k), boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y| ≤ Zs J q Q b ω := by
        rw [hZs]
        exact Finset.le_sup' (fun k' => |∑ i ∈ Finset.Ico (k₀ + u J) k', boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y|)
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have e : testHat l nd q Q ⬝ᵥ (Nn (u J) k *ᵥ testHat l nd q (interpShift nd q Q b)) =
          σsc J q b * ∑ i ∈ Finset.Ico (k₀ + u J) (k₀ + k), boxInd x (drawAt ω i) *
            Real.sqrt (g.stepVarN γ i) * ∑ y, asc J q Q b i ω y * drawAt ω i y := by
        rw [hNn, compare_bil_sum, Finset.mul_sum, add_comm k₀ (u J), add_comm k₀ k,
          ← Finset.sum_Ico_add']
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hw : k₀ + u J ≤ k₀ + j ∧ k₀ + j < k₀ + u (J + 1) := by omega
        rw [hasc]
        dsimp only
        simp only [show j + k₀ = k₀ + j by omega]
        simp only [ite_eq_left hw, Nat.add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp
      rw [e, hσ, abs_mul, abs_of_nonneg hσ0]
      exact mul_le_mul_of_nonneg_left hZ hσ0
    -- the vector tests
    have hTB3 : ∀ J < Ne t, ∀ (Q : Site (2 ^ (nd - ep J))), ∀ b ∈ testOffs nd (ep J),
        ∀ k, u J ≤ k → k ≤ u (J + 1) →
        Real.sqrt (∑ a, if interpSq nd (ep J) (interpSite l nd a) = Q then
          (∑ a', testPrim M (u J) k a a' *
            testHat l nd (ep J) (interpShift nd (ep J) Q b) a') ^ 2 /
              ((T ω).dat (u J)).c a else 0) ≤
          (Real.sqrt Kve * Zv J Q b ω + 1) * Real.sqrt (v / interpJap b ^ 24) := by
      intro J hJ Q b hb k₁ hk1₁ hk2₁
      obtain ⟨k, hk1, hk2, -, he⟩ := hprim J hJ k₁ hk1₁ hk2₁
      rw [he]
      have hjb := testsDetSteps_jap_pos b
      have hR := (compare_R_low nd 0 hNg1 hv (hjap1 b) (compare_jap_le nd (ep J) b hb) h4N
        (Nat.zero_le _)).2
      refine compare_tb_ve _ (fun a => interpSq nd (ep J) (interpSite l nd a) = Q) _ hNg1
        (hcJ J hJ) hcardN hKve0.le hR _ _ ?_ (fun a hP => by
          have := hRow J hJ k hk1 hk2 b hb a; rwa [hP] at this)
      have hσ : Real.sqrt (Kve * (v / interpJap b ^ 24)) = σve b := by
        rw [hσve]; congr 1; ring
      have hσ0 : 0 ≤ σve b := by rw [hσve]; exact Real.sqrt_nonneg _
      have hσp : 0 < σve b := by rw [hσve]; exact Real.sqrt_pos.2 (by positivity)
      have hZ : Real.sqrt (∑ c, (∑ i ∈ Finset.range (k₀ + k), boxInd x (drawAt ω i) *
          Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2) ≤
          Zv J Q b ω := by
        rw [hZv]
        exact Finset.le_sup' (fun k' => Real.sqrt (∑ c, (∑ i ∈ Finset.range k',
          boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) *
            ∑ y, drawAt ω i y * bve J Q b i y ω c) ^ 2))
          (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have e : ∀ a, (if interpSq nd (ep J) (interpSite l nd a) = Q then
          (Nn (u J) k *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) a /
            Real.sqrt (((T ω).dat (u J)).c a) else 0) =
          σve b * ∑ i ∈ Finset.range (k₀ + k), boxInd x (drawAt ω i) *
            Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y * bve J Q b i y ω a := by
        intro a
        rw [Finset.range_eq_Ico]
        calc _ = σve b * ∑ j ∈ Finset.Ico (u J) k, boxInd x (drawAt ω (k₀ + j)) *
              Real.sqrt (g.stepVarN γ (k₀ + j)) * ∑ y, drawAt ω (k₀ + j) y *
                ((if interpSq nd (ep J) (interpSite l nd a) = Q then
                  (Bt j y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) a /
                    Real.sqrt (((T ω).dat (u J)).c a) else 0) / σve b) := by
              rw [hNn, compare_vec_sum]
              split_ifs
              · simp only [Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
                field_simp
              · simp
          _ = σve b * ∑ i ∈ Finset.Ico 0 (k₀ + k), (if k₀ + u J ≤ i ∧ i < k₀ + u (J + 1) then
              boxInd x (drawAt ω i) * Real.sqrt (g.stepVarN γ i) * ∑ y, drawAt ω i y *
                ((if interpSq nd (ep J) (interpSite l nd a) = Q then
                  (Bt (i - k₀) y ω *ᵥ testHat l nd (ep J) (interpShift nd (ep J) Q b)) a /
                    Real.sqrt (((T ω).dat (u J)).c a) else 0) / σve b) else 0) := by
              rw [stoppedSteps_window_sum _ k₀ (u J) (u (J + 1)) k 0 (Nat.zero_le _) hk1 hk2]
              simp only [Nat.add_sub_cancel_left]
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hbve]
              dsimp only
              split_ifs <;> simp
      simp only [e, mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ0, hσ]
      exact mul_le_mul_of_nonneg_left hZ hσ0
    -- the moment bound at `ω`
    have hmomω : ∀ x' : Site (2 ^ nd), ∑ J ∈ Finset.range Nmax,
        ∑ i ∈ (Finset.Ico (ep J) (nd + 1)).sigma
          (fun q => testOffs nd (if q < nd then q else ep J)),
          (if i.1 < nd then (1 / 2 : ℝ) ^ (i.1 - ep J) / interpJap i.2 ^ 9 / 27
            else 1 / interpJap i.2 ^ 9 / 27) *
          ((if i.1 < nd then Zs J i.1 (interpSq nd i.1 x') i.2 ω
            else Zv J (interpSq nd (ep J) x') i.2 ω) ^ 2 / 8) ≤ lamM := by
      intro x'
      by_contra hc
      push Not at hc
      refine hnM ⟨x', Finset.mem_univ _, ?_⟩
      rw [hSm, hwt, hZm]
      dsimp only
      refine hc.le.trans_eq (Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun i _ => ?_)
      split_ifs <;> rfl
    have hTK := compare_testK nd ep (Ne t) Nmax hNeN (fun J hJ => (hpiece J hJ).2.1)
      (fun J q Q b => Zs J q Q b ω) (fun J Q b => Zv J Q b ω) hKsc0.le hKve0.le
      (le_max_left _ _) (le_max_right _ _) hmomω
    -- the deterministic comparison
    have hdrift : ∀ j < t, DriftBounds (T ω) m κm κp rrow rsm Cd (Rm j ω) j := fun j hj => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hStep ω hω j (by omega)).2.1
      exact ⟨h1, h2, h3, h4, fun a => (h5 a).trans (le_max_left _ _)⟩
    have hMsym : ∀ j < t, (M j)ᵀ = M j ∧ ∀ a, ∑ b, M j a b = 0 := fun j hj => by
      have hB := (hStep ω hω j (by omega)).2.2.1
      rw [hM]
      dsimp only
      rw [ite_eq_left hj]
      refine ⟨?_, fun a => ?_⟩
      · rw [transpose_add, transpose_smul, transpose_sum, (hdds j ω).1]
        simp only [transpose_smul, (hB _).1]
      · have h0 : ∀ y, ∑ b, drawAt ω (k₀ + j) y * B j y ω a b = 0 := fun y => by
          rw [← Finset.mul_sum, (hB y).2 a, mul_zero]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, (hdds j ω).2 a, add_zero, ← Finset.mul_sum, Finset.sum_comm]
        simp [h0]
    have hdec : ∀ j < t, ((T ω).pre (j + 1)).Lap - ((T ω).dat j).Lap +
        ((T ω).s (j + 1) - (T ω).s j) • (((T ω).dat j).Lap * ((T ω).dat j).Ginv *
          ((T ω).dat j).Lap) = ((T ω).s (j + 1) - (T ω).s j) • Rm j ω + M j + ee j ω := by
      intro j hj
      have h := (hStep ω hω j (by omega)).1
      unfold StepDecomp at h
      rw [h, hM]
      dsimp only
      rw [ite_eq_left hj]
      abel
    have hPS : PieceSched (T ω) m nd u ep (Ne t) t := by
      refine ⟨by exact_mod_cast h2nd, hu0, humono, hkuNe, fun J hJ => ?_, fun J hJ => ?_,
        fun j hj hjk => ?_⟩
      · rw [hsT, hsT]; exact (hpiece J (hJN J hJ)).2.2.1
      · obtain ⟨-, hep, -, -, hwin⟩ := hpiece J (hJN J hJ)
        exact ⟨hep, fun j hj1 hj2 => by rw [hsT]; exact hwin j hj1 hj2⟩
      · rw [hret ω] at hj; exact absurd hj (Finset.notMem_empty j)
    have hcnt : ∀ e : ℕ, ((Finset.range (Ne t)).filter (fun J => ep J = e)).card ≤ Nmul :=
      fun e => (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_subset_range.2 hNeN))).trans (hcount e)
    have hlog4 : 0 ≤ Real.log (1 + 4 * Real.exp 2) :=
      Real.log_nonneg (by have := Real.exp_pos 2; linarith)
    have hlam0 : 0 ≤ lamM := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have : 0 ≤ (D + 2 * Clab) * p := by positivity
      positivity
    have hK0 : 0 ≤ 432 * KM * lamM + 54 * Nmax := by positivity
    have hRt : (T ω).Returns m κm κp 1 0 (fun _ => 0) t := by
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · rw [hret ω] at hj; exact absurd hj (Finset.notMem_empty j)
      · rw [hret ω] at hj; exact absurd hj (Finset.notMem_empty j)
      · simp
    have hmain := hTDC l (T ω) m (1 / 4) 0 v rrow rsm (1 / Ng ^ 36) Ng (Zn + 1)
      (432 * KM * lamM + 54 * Nmax) (fun _ => 0) t nd (Ne t) u ep
      (fun j => Rm j ω) M (fun j => ee j ω) (fun J j Q b => Real.sqrt Ksc * Zs J j Q b ω + 1)
      (fun J Q b => Real.sqrt Kve * Zv J Q b ω + 1) (hcons ω) ht0
      (fun j hj => by rw [hsT, hsT]; exact hs_lt j (by omega))
      hBS (by norm_num) (Or.inr ⟨hret ω, le_rfl⟩) hmd le_rfl hΛ₀.le hRt hv0.le hrr hrs
      (by have := Real.sqrt_nonneg (Kop * p)
          positivity) hK0 hlN
      (fun j hj => by rw [hsT, hsT]; exact hs_step j (by omega))
      (fun j hj a => hlow ω hω j (by omega) a)
      (fun j hj => by
        rw [hsT, hsT]
        exact (hs_step j (by omega)).trans (hNg36.trans (by norm_num)))
      hdec hdrift hMsym hPS (by rw [hsT]; exact hn1) (by rw [hsT]; exact hn2) hcnt
      ⟨hTB1, hTB2, hTB3⟩ hTK t ht0 le_rfl w z hAw hAz
    -- the constants
    have hZn0 : 0 ≤ Zn := Real.sqrt_nonneg _
    have hZn2 : Zn ^ 2 ≤ Kop * p := (Real.sq_sqrt (by positivity)).le
    have hKle : 432 * KM * lamM + 54 * Nmax ≤ KK * p :=
      compare_K_num (Nat.cast_nonneg _) hp1 hKM0.le hNmax
    have hNe' : (Ne t : ℝ) ≤ a6 * p :=
      le_trans (by exact_mod_cast hNeN) hNmax
    have hst0 : 0 ≤ (T ω).s t - (T ω).s 0 := by
      rw [hsT, hsT]; have := hs_mono (Nat.zero_le t); simp only [hs] at this; linarith
    have hst : (T ω).s t - (T ω).s 0 ≤ p := by
      rw [hsT, hsT]
      have h1 := hs_mono (show t ≤ top by omega)
      simp only [hs] at h1 hptop
      linarith
    have hE : ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j ω a b| ≤ 1 / Ng ^ 14 := by
      rw [← hN14]
      refine le_trans ?_ (hee ω hω)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 htτ)
        fun j _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    have hfin := compare_final_num hp1 hrr hrs hNg1 hv hZn0 hZn2 hK0 hKle hNe'
      ha6p hst0 hst hpN hE
    have hA0 := Real.sqrt_nonneg ((T ω).action t w * (T ω).action t z)
    have hcmp : C * (Real.sqrt v * (Zn + 1 + Real.sqrt (432 * KM * lamM + 54 * Nmax)) +
        rrow * Real.sqrt (Ne t) + rsm * (Ne t) +
        Real.sqrt (1 / Ng ^ 36) * ((T ω).s t - (T ω).s 0) +
        Ng ^ 8 * ∑ j ∈ Finset.range t, ∑ a, ∑ b, |ee j ω a b|) *
        Real.sqrt ((T ω).action t w * (T ω).action t z) ≤
        C * Ctot * (Real.sqrt (v * p) + rrow * Real.sqrt p + rsm * p) *
          Real.sqrt ((T ω).action t w * (T ω).action t z) := by
      rw [mul_assoc C Ctot]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfin hC.le) hA0
    exact absurd (lt_of_lt_of_le hlt (hmain.trans hcmp)) (lt_irrefl _)
  refine (measure_union_le (μ := gridMeasure (ι := Site l) P) _ _).trans ?_
  refine (add_le_add hbdd hbmom).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  linarith

end Core

/-! ### The data of the path along one interval -/

section Interval

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The hypotheses along the interval at a larger `ε`, a smaller `N₀` and another power `D′` with
`D′ + 2 ≤ A_F + 4`. -/
private theorem compare_run_change {c : LegLow} {gp : GuardPar} {η ε ε' N0 N AF D D' : ℝ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (hε : ε ≤ ε') (hN : N ≤ N0)
    (hD : D' + 2 ≤ AF + 4) (h : LegRun c gp η ε N0 AF D L τ) :
    LegRun c gp η ε' N AF D' L τ := by
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcap, hxN⟩ := id h.adm.grid
  have hu : 0 ≤ L.uSize := (one_div_pos.2 hγ).le
  have hp : 0 ≤ L.p := zero_le_one.trans h.adm.one_le_p
  have h1 := mul_le_mul_of_nonneg_right hε hp
  have hNg : 1 ≤ L.Ng := (i9_probeSizes h.adm.grid).1
  have hcap' : truncCap (Fintype.card (Site l)) n L.Ng (max (D' + 2) (AF + 4)) ≤ L.x := by
    refine le_trans (i9_truncCap_mono _ _ hNg ?_) hcap
    exact (max_le hD le_rfl).trans (le_max_right _ _)
  exact { h with adm := { h.adm with
    grid := ⟨hγ, hγ1, hγl, hN.trans hN0, hlN, hmesh, hx, hcap', hxN⟩
    p_small := h.adm.p_small.trans (mul_le_mul_of_nonneg_right hε hu)
    log_small := h.adm.log_small.trans h1
    bi_small := ⟨h.adm.bi_small.1, h.adm.bi_small.2.trans h1⟩
    bs_small := ⟨h.adm.bs_small.1, h.adm.bs_small.2.trans h1⟩
    ei_small := ⟨h.adm.ei_small.1, h.adm.ei_small.2.trans hε⟩ } }

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A run that is alive at `j` is alive at every earlier index. -/
private theorem compare_alive (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {i j : ℕ}
    (hij : i ≤ j) (h : (r.st ω j).1 = true) : (r.st ω i).1 = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    refine ih ?_
    by_contra hc
    have e : r.st ω (j + 1) = (false, (r.st ω j).2) := ite_eq_right fun h' => hc h'.1
    rw [e] at h
    exact Bool.false_ne_true h

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The size `𝔪` of the state data is the size of the interval. -/
private theorem compare_dat_m (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.dat ω j).m = L.uSize := by
  simp only [Run.dat, stateData', Leg.uSize]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The length of the state data is `ℓ_s = ue^{s/2}`. -/
private theorem compare_ellOf (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : ellOf (L.dat ω j) = Spatial.ellAt L.uSize (L.t j) := by
  simp only [Run.dat, Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hγ, Leg.uSize]

/-- The data of the path at the node `j` are the masses and the kernel of the state. -/
private theorem compare_track_dat (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.track ω).dat j = Spatial.SpatialData.ofResp (L.dat ω j) := by
  simp only [Leg.track, Spatial.respTrack, Spatial.famDat, Spatial.famSt, Run.dat, Run.st,
    Run.guard, Run.t]

/-- The incoming trace of the path is the step data. -/
private theorem compare_track_pre (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.track ω).pre j = Spatial.SpatialData.ofResp (L.dat ω j) := by
  simp only [Leg.track, Spatial.respTrack, Spatial.famDat, Spatial.famSt, Run.dat, Run.st,
    Run.guard, Run.t]

/-- The node times of the path. -/
private theorem compare_track_s (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (L.track ω).s j = L.t j := by
  simp only [Leg.track, Spatial.respTrack, Run.t]

/-- The path has no returns. -/
private theorem compare_track_ret (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) :
    (L.track ω).ret = ∅ := by
  simp only [Leg.track, Spatial.respTrack]

/-- The masses of the path. -/
private theorem compare_track_c (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (a : Site l) : ((L.track ω).dat j).c a = (L.dat ω j).mass a := by
  rw [compare_track_dat]
  simp only [Spatial.SpatialData.ofResp]

/-- The state data at a point of the root domain: `c_a > 0`, `c_a ≤ γ`, `h > 0`,
`∑_b P_ab = 1`, `D ≥ 0` and `D` symmetric. -/
private theorem compare_state {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {q : (Site l → ℝ) × ℝ} (hq : q ∈ rootDomain' H0 E γ) :
    (∀ a, 0 < (stateData' H0 E γ q).mass a ∧ (stateData' H0 E γ q).mass a ≤ γ) ∧
      0 < (stateData' H0 E γ q).h ∧ (∀ a, ∑ b, (stateData' H0 E γ q).P a b = 1) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ q).D a b) ∧
      ∀ a b, (stateData' H0 E γ q).D a b = (stateData' H0 E γ q).D b a := by
  obtain ⟨ν, q₀, hν⟩ := hq
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ q := ⟨_, rfl⟩
  have hdm : d.m = 1 / γ := by simp only [hd, stateData']
  have hdβ : d.β = remVar γ q.2 := by simp only [hd, stateData']
  have hdν : d.ν = ν := by simp only [hd, stateData', hrf]
  have hdG : d.G = (fieldPencil (respHam' H0 q.1) E d.β d.ν)⁻¹ := by
    simp only [hd, stateData', stateG']
  have hm : 0 < d.m := by rw [hdm]; positivity
  have hβ : 0 < d.β := by rw [hdβ]; unfold remVar; positivity
  have hherm : (respHam' H0 q.1).IsHermitian := hH.1.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (q.1 x)))
  have hreal : ∀ x z, (respHam' H0 q.1 x z).im = 0 := by
    intro x z
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  have hpos : IsPositiveRoot (respHam' H0 q.1) E d.β d.ν := by
    rw [hdβ, hdν]; exact hν.1
  have hgap : AnalyticGap (analyticQ d.G d.β) q₀ := by
    rw [hdG, hdβ, hdν]
    exact hν.2.2.2
  obtain ⟨hCT, -, -, -, -, hsum, hmass, -⟩ := resp_markov hherm hreal d hm hβ hpos hdG
    ⟨hν.2.1, hν.2.2.1⟩ hgap
  rw [← hd]
  refine ⟨fun a => ⟨(hmass a).1, (hmass a).2.trans (by rw [hdm, one_div_one_div])⟩, div_pos hβ hm,
    fun a => hsum a, fun a b => div_nonneg (sq_nonneg _)
      (mul_pos (mul_pos hm (hmass a).1) (hmass b).1).le, fun a b => ?_⟩
  have e : d.C a b = d.C b a := by
    have := congrFun (congrFun hCT b) a
    rwa [Matrix.transpose_apply] at this
  simp only [RespData.D]
  rw [e, mul_right_comm]

/-- The moments of the path at the entrance are the moments `J_k` of the state. -/
private theorem compare_jmom (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (j k : ℕ) : ((L.track ω).dat j).Jmom (Spatial.ellAt L.uSize (L.t j)) k = (L.dat ω j).J k := by
  have hsqh : Real.sqrt (L.dat ω j).h = 1 / Spatial.ellAt L.uSize (L.t j) := by
    simp only [Run.dat, Spatial.empiricalStep_sqrt_h (L.H0 ω) L.E hγ, Leg.uSize]
  rw [compare_track_dat]
  unfold Spatial.SpatialData.Jmom RespData.J
  refine iSup_congr fun a => Finset.sum_congr rfl fun b _ => ?_
  simp only [Spatial.SpatialData.ofResp, Matrix.of_apply, Spatial.SpatialData.rho, RespData.rho,
    hsqh]
  ring

/-- At a node with a root the data of the path are Markov data. -/
private theorem compare_legMarkov (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (hH : RealSym (L.H0 ω)) {j : ℕ}
    (hroot : ((L.st ω j).2, L.t j) ∈ rootDomain' (L.H0 ω) L.E L.γ) :
    ((L.track ω).dat j).IsMarkov ∧ ((L.track ω).pre j).IsMarkov := by
  obtain ⟨h1, -, h3, h4, h5⟩ := compare_state hH hγ hroot
  have h : (Spatial.SpatialData.ofResp (L.dat ω j)).IsMarkov := by
    refine ⟨fun a => (h1 a).1, Matrix.ext fun a b => h5 b a, fun a b => h4 a b, fun a => ?_⟩
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (h3 a)
    simp only [Spatial.SpatialData.ofResp, of_apply, RespData.P, Run.dat]
    ring
  rw [compare_track_dat, compare_track_pre]
  exact ⟨h, h⟩

/-- A cell with sides at most `κ₊ℓ`, `κ₊ ≥ 1`, has mass at most `|K_V|κ₊²` when the mass of a ball
of scaled radius `R ≥ 1` is at most `K_VR²`. -/
private theorem compare_cell_cap (d : RespData l) {KV κm κp : ℝ} (hκ : 1 ≤ κp) (hh : 0 < d.h)
    (hcap : ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ KV * R ^ 2)
    (hm : ∀ a, 0 ≤ d.mass a) (G : Spatial.CellGrid l) (hG : G.Comparable κm κp (ellOf d))
    (I : Fin G.k₁ × Fin G.k₂) : G.cellMass d.mass I ≤ |KV| * κp ^ 2 := by
  by_cases hI : ∃ a, G.cell a = I
  · obtain ⟨a, ha⟩ := hI
    refine ((Finset.sum_le_sum fun b _ => ?_).trans (hcap a κp hκ)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self KV) (by positivity))
    by_cases hb : G.cell b = I
    · have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
      have h1 := Spatial.compact_cell_dist G hG (ha.trans hb.symm)
      have h2 : d.rho a b ≤ κp := by
        unfold RespData.rho
        calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ κp * ellOf d * Real.sqrt d.h :=
              mul_le_mul_of_nonneg_right (by linarith) hs.le
          _ = κp := by rw [ellOf, mul_assoc, one_div_mul_cancel hs.ne', mul_one]
      rw [ite_eq_left hb, ite_eq_left h2]
    · rw [ite_eq_right hb]
      split_ifs
      · exact hm b
      · exact le_rfl
  · have h0 : G.cellMass d.mass I = 0 :=
      Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hI ⟨a, h⟩
    rw [h0]
    positivity

/-- §15.4 [sub:continuation-4]: the basic data of the comparison up to a node `j` from the low data
at the entrance, the roots up to `j` and bounds of the cell masses up to `j`. -/
private theorem compare_basic_of {c : LegLow} (hc : c.Ok) {gp : GuardPar}
    {η ε N0 AF D κm κp mlo mhi : ℝ}
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (h : LegRun c gp η ε N0 AF D L τ)
    (hκm : κm ≤ c.κm) (hκp : c.κp ≤ κp) {ω : GridSpace (Site l) n Ωs} (hωA : ω ∈ L.A) {j : ℕ}
    (hjT : j ≤ L.nT) (hu2 : 2 ≤ L.uSize) (hell : ∀ i ≤ L.nT, L.uSize ≤ Spatial.ellAt L.uSize (L.t i)
      ∧ Spatial.ellAt L.uSize (L.t i) ≤ l)
    (hroot : ∀ i ≤ j, ((L.st ω i).2, L.t i) ∈ rootDomain' (L.H0 ω) L.E L.γ)
    (hcell : ∀ i ≤ j, ∀ G : Spatial.CellGrid l,
      G.Comparable κm κp (Spatial.ellAt L.uSize (L.t i)) → ∀ I,
      mlo ≤ G.cellMass (L.dat ω i).mass I ∧ G.cellMass (L.dat ω i).mass I ≤ mhi) :
    (L.track ω).BasicHyp L.uSize κm κp mlo mhi c.b c.B (c.K 0) (c.K 60) j := by
  have hγ := h.adm.grid.1
  have hH := h.adm.base.2 ω
  refine ⟨fun i hi => compare_legMarkov L hγ ω hH (hroot i hi), fun i hi G hG I => ?_,
    ?_, ?_, ⟨L.part, ?_, fun f => ?_⟩, ?_, ?_⟩
  · rw [compare_track_s] at hG
    have h1 := hcell i hi G hG I
    rw [compare_track_dat, compare_track_pre]
    exact ⟨h1.1, h1.2, h1.1, h1.2⟩
  · rw [compare_track_s]
    exact hu2.trans (hell 0 (Nat.zero_le _)).1
  · rw [compare_track_s]
    exact (hell j hjT).2
  · have h1 := h.low.part_cmp ω hωA
    rw [compare_ellOf L hγ] at h1
    rw [compare_track_s]
    exact i9_comp_mono L.part (by linarith [(hell 0 (Nat.zero_le _)).1]) hκm hκp h1
  · have h1 := h.low.form ω hωA f
    rw [compare_track_dat, i9_lap_energy (L.dat ω 0) fun a => ((compare_state hH hγ
      (hroot 0 (Nat.zero_le _))).1 a).1]
    simpa only [Spatial.SpatialData.ofResp] using h1
  · rw [compare_track_s, compare_jmom L hγ]
    exact h.low.moments ω hωA 0 hc.orders.1
  · rw [compare_track_s, compare_jmom L hγ]
    exact h.low.moments ω hωA 60 hc.orders.2.1

end Interval

/-- The union of at most four events of conditional probability `e^{−(D+3)p}`, `p ≥ 1`. -/
private theorem compare_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p D : ℝ}
    (hp : 1 ≤ p) {A S S₁ S₂ S₃ S₄ : Set Ω} (h1 : CondFailP μ p A S₁ (D + 3))
    (h2 : CondFailP μ p A S₂ (D + 3)) (h3 : CondFailP μ p A S₃ (D + 3))
    (h4 : CondFailP μ p A S₄ (D + 3))
    (hS : ∀ ω ∈ A, ω ∈ S → ω ∈ S₁ ∨ ω ∈ S₂ ∨ ω ∈ S₃ ∨ ω ∈ S₄) : CondFailP μ p A S D := by
  unfold CondFailP at h1 h2 h3 h4 ⊢
  have hsub : A ∩ S ⊆ (A ∩ S₁ ∪ A ∩ S₂) ∪ (A ∩ S₃ ∪ A ∩ S₄) := by
    rintro ω ⟨hA, h⟩
    rcases hS ω hA h with h | h | h | h
    exacts [Or.inl (Or.inl ⟨hA, h⟩), Or.inl (Or.inr ⟨hA, h⟩), Or.inr (Or.inl ⟨hA, h⟩),
      Or.inr (Or.inr ⟨hA, h⟩)]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (measure_union_le _ _) (measure_union_le _ _)).trans ((add_le_add (add_le_add h1 h2)
      (add_le_add h3 h4)).trans ?_)))
  simp only [← add_mul]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  have he : 4 ≤ Real.exp (3 * p) := by
    have := Real.add_one_le_exp (3 * p); linarith
  have e1 : Real.exp (-(D * p)) = Real.exp (-((D + 3) * p)) * Real.exp (3 * p) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1]
  nlinarith [Real.exp_pos (-((D + 3) * p))]

/-- The primitive of `d𝒩` in terms of the coefficients `B_y` of the linear part. -/
private theorem compare_dLap {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (B : Site l → Matrix (Site l) (Site l) ℝ)
    (hB : ∀ y a b, B y a b = fderiv ℝ
      (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b) (L.st ω j).2 (Pi.single y 1)) :
    L.dLap ω j = (boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j))) •
      ∑ y, drawAt ω (L.k₀ + j) y • B y := by
  ext a b
  simp only [Leg.dLap, of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hB]

/-- §15.3 [sub:continuation-3] and §15.4 [sub:continuation-4]: the basic data of the comparison
along the interval with the constants `κ₋′ = min(κ₋, 1/4)`, `κ₊′ = max(κ₊, 4)`. -/
private theorem compare_basic (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) :
    LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ¬ (L.track ω).BasicHyp L.uSize (kapW c.κm) (kapE c.κp) (mloM1 c.ym c.κm)
        (mhiM1 c.ym c.Yp c.κm c.κp) c.b c.B (c.K 0) (c.K 60) j := by
  obtain ⟨hy, hyY⟩ := hc.center
  obtain ⟨hρ0, hρ1⟩ := hc.side
  obtain ⟨hκ0, hκ1⟩ := hc.part
  have hW0 : 0 < kapW c.κm := lt_min hκ0 (by norm_num)
  have hW2 : kapW c.κm ≤ c.κm := min_le_left _ _
  have hE1 : 4 ≤ kapE c.κp := le_max_right _ _
  have hE2 : c.κp ≤ kapE c.κp := le_max_left _ _
  have hg0 : 0 < egeo c.ym c.κm c.κp := by unfold egeo; positivity
  obtain ⟨CD, hCD, ε, hε, AF0, H⟩ := leg_empirical c hc gp hgp η D hη hD
  obtain ⟨AF1, HR⟩ := i9_rootDom gp hgp.2.1 hgp.1.le c.aH
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = egeo c.ym c.κm c.κp := ⟨_, rfl⟩
  rw [← hg₀] at hg0
  obtain ⟨w, hw⟩ : ∃ w, w = g₀ / (2 * CD) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  refine ⟨min ε (min (min (g₀ / 2) (1 / 2)) (w ^ 2)), by positivity, max (max AF0 AF1) D,
    fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N1, HR⟩ := HR AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
  have hDA : D + 2 ≤ AF + 4 := by linarith [(le_max_right (max AF0 AF1) D).trans hAF]
  refine ⟨max N0 N1, fun l _ n Ωs _ P _ L τ h _ => (measure_mono ?_).trans (H l n Ωs P L τ
    (compare_run_change (min_le_left _ _) (le_max_left _ _) hDA h) trivial)⟩
  rintro ω ⟨hωA, hωH, j, hjτ, halive, hbad⟩
  refine ⟨hωA, hωH, ?_⟩
  by_contra hno
  have hgood : ∀ i ≤ j, EmpErr (L.dat ω i) L.m₀ c.ρ₀
      (L.ei + CD * Real.sqrt (L.p / L.uSize)) := fun i hi => by
    by_contra hcon
    exact hno ⟨i, hi.trans hjτ, compare_alive L.toRun ω hi halive, hcon⟩
  have hγ := h.adm.grid.1
  have hγ1 := h.adm.grid.2.1
  have hroot : ∀ i ≤ j, ((L.st ω i).2, L.t i) ∈ rootDomain' (L.H0 ω) L.E L.γ := fun i hi =>
    HR l n Ωs L.toRun L.Ng D L.A
      (compare_run_change le_rfl (le_max_right _ _) hDA h).adm.grid h.adm.energy h.gp_eq
      h.adm.norm (chain_time_nonneg _ _) h.adm.time h.low.root ω hωA i
      (compare_alive L.toRun ω hi halive)
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  have hu1 : 1 ≤ L.uSize := (one_le_div hγ).2 hγ1
  obtain ⟨hu2, -, hel⟩ := Leg.sizes (by positivity) L h.adm
  have hu3 : 2 ≤ L.uSize := by
    refine le_trans ?_ hu2
    rw [le_div_iff₀ (by positivity)]
    have : min ε (min (min (g₀ / 2) (1 / 2)) (w ^ 2)) ≤ 1 / 2 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hjT := hjτ.trans (h.le_nT ω)
  have hei : L.ei ≤ g₀ / 2 := h.adm.ei_small.2.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have h4 : Real.sqrt (L.p / L.uSize) ≤ w := by
    rw [Real.sqrt_le_left hw0.le, div_le_iff₀ hu]
    exact h.adm.p_small.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hu.le)
  have h5 : CD * Real.sqrt (L.p / L.uSize) ≤ g₀ / 2 := by
    refine (mul_le_mul_of_nonneg_left h4 hCD.le).trans (le_of_eq ?_)
    rw [hw]
    field_simp
  have hH := h.adm.base.2 ω
  -- the cell masses at the nodes up to `j`
  have hcell : ∀ i ≤ j, ∀ G : Spatial.CellGrid l,
      G.Comparable (kapW c.κm) (kapE c.κp) (Spatial.ellAt L.uSize (L.t i)) → ∀ I,
      mloM1 c.ym c.κm ≤ G.cellMass (L.dat ω i).mass I ∧
        G.cellMass (L.dat ω i).mass I ≤ mhiM1 c.ym c.Yp c.κm c.κp := by
    intro i hi G hG I
    obtain ⟨-, -, -, h1, h2⟩ := hel 0 i (Nat.zero_le _) (hi.trans hjT)
    have hell := compare_ellOf L hγ ω i
    exact cells_empirical c.ym c.Yp c.κm c.κp c.ρ₀ hy ⟨hκ0, hκ1⟩ ⟨hρ0, by linarith⟩ l
      (L.dat ω i) L.m₀ _ G (compare_state hH hγ (hroot i hi)).2.1
      (by rw [hell]; exact hu1.trans h1) (by rw [hell]; exact h2) h.low.center
      (by rw [← hg₀]; linarith) (hgood i hi)
      (by
        rw [hell]
        exact i9_comp_mono G (by linarith) (by linarith) (by linarith) hG) I
  exact hbad (compare_basic_of hc h hW2 hE2 hωA hjT hu3
    (fun i hi => (hel 0 i (Nat.zero_le _) hi).2.2.2) hroot hcell)

/-- The constants of the basic data: `0 < m₋ ≤ m₊`, `0 < κ₋′ ≤ 1/4`, `κ₊′ ≥ 4`. -/
private theorem compare_basic_const (c : LegLow) (hc : c.Ok) :
    0 < mloM1 c.ym c.κm ∧ mloM1 c.ym c.κm ≤ mhiM1 c.ym c.Yp c.κm c.κp ∧ 0 < kapW c.κm ∧
      kapW c.κm ≤ 1 / 4 ∧ 4 ≤ kapE c.κp := by
  obtain ⟨hy, hyY⟩ := hc.center
  have hW0 : 0 < kapW c.κm := lt_min hc.part.1 (by norm_num)
  have hE1 : 4 ≤ kapE c.κp := le_max_right _ _
  refine ⟨?_, ?_, hW0, min_le_right _ _, hE1⟩
  · unfold mloM1; positivity
  · unfold mloM1 mhiM1
    rw [abs_of_pos (hy.trans_le hyY)]
    have h1 : c.ym * (kapW c.κm / 2) / 2 ≤
        c.Yp * (2 * kapE c.κp) + c.ym * (kapW c.κm / 2) / 2 := by
      have : 0 < c.Yp * (2 * kapE c.κp) := by have := hy.trans_le hyY; positivity
      linarith
    calc c.ym ^ 2 * (kapW c.κm / 2) ^ 2 / 4 = (c.ym * (kapW c.κm / 2) / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2

/-- The basic data of the comparison along the interval: Markov data, cell masses between fixed
bounds on every partition with sides in `[κ₋ℓ, κ₊ℓ]`, `2 ≤ ℓ_i`, `ℓ_s ≤ L`, the incoming form and
the incoming `J₀, J₆₀`. The constants depend only on the low data. -/
theorem leg_basic (c : LegLow) (hc : c.Ok) : ∃ mlo mhi κm κp : ℝ, 0 < mlo ∧ mlo ≤ mhi ∧
    0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp ∧
    ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac → ∀ η D : ℝ,
      0 < η ∧ η ≤ 1 / 8 → 0 < D →
      LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
        ¬ (L.track ω).BasicHyp L.uSize κm κp mlo mhi c.b c.B (c.K 0) (c.K 60) j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := compare_basic_const c hc
  exact ⟨_, _, _, _, h1, h2, h3, h4, h5, compare_basic c hc⟩

/-! ### The increments of the generator along one interval -/

section Steps

variable {l : ℕ} [NeZero l]

/-- The operator norm of a functional on `ℝ^Λ` is at most the sum of its coordinates. -/
private theorem compare_opNorm (φ : (Site l → ℝ) →L[ℝ] ℝ) :
    ‖φ‖ ≤ ∑ y, |φ (Pi.single y 1)| := by
  refine φ.opNorm_le_bound (Finset.sum_nonneg fun y _ => abs_nonneg _) fun v => ?_
  have e : φ v = ∑ y, v y * φ (Pi.single y 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v y)
    (abs_nonneg _)

/-- §15.4 [sub:continuation-4]: the entries of `𝓛` along a run have derivatives at most `N_g^A` on
the step balls of the guard, and so has the time increment of their gradient. -/
private theorem compare_caps (gp : GuardPar) (hq : 0 ≤ gp.q ∧ gp.q < 1) (aH : ℝ) :
    ∃ A1 : ℝ, ∀ A : ℝ, A1 ≤ A → ∃ N1 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng AF D : ℝ),
      A ≤ AF → GridSizes l r.γ r.g Ng r.x N1 AF D → r.gp = gp → |r.E| ≤ 4 →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      (∀ a b, Spatial.FamCap r.g r.γ r.x Ng A
        (Spatial.runFam r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 r.g) r.H0
        fun H s Z => (stateData' H r.E r.γ (Z, s)).Lap a b) ∧
      ∀ a b ω k,
        ∀ Z ∈ Spatial.runFam r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 r.g (r.H0 ω) k,
        DifferentiableAt ℝ (fun Z' => (stateData' (r.H0 ω) r.E r.γ (Z', gridTime r.g k)).Lap a b)
          Z ∧
        ‖fderiv ℝ (fun Z' => (stateData' (r.H0 ω) r.E r.γ (Z', gridTime r.g (k + 1))).Lap a b) Z -
            fderiv ℝ (fun Z' => (stateData' (r.H0 ω) r.E r.γ (Z', gridTime r.g k)).Lap a b) Z‖ ≤
          Ng ^ A * (gridTime r.g (k + 1) - gridTime r.g k) := by
  obtain ⟨cL, hcL, a₀, a₂, CL, hDL⟩ := derivCaps_lap gp.q hq aH
  obtain ⟨A2, hDC⟩ := flow_derivCap gp aH cL a₀ a₂ CL hcL
  obtain ⟨A3, hDG⟩ := derivCaps_grid cL a₀ a₂ CL hcL
  refine ⟨max A2 (A3 + 1), fun A hA => ?_⟩
  obtain ⟨N2, hDC⟩ := hDC A ((le_max_left _ _).trans hA)
  obtain ⟨N3, hDG⟩ := hDG (A - 1) (by linarith [(le_max_right A2 (A3 + 1)).trans hA])
  refine ⟨max N2 N3, fun l _ n Ωs _ r Ng AF D hAF hsz hgp hE hB hT => ?_⟩
  obtain ⟨hγ, hγ1, hγl, hN, hlN, hmesh, hx, -, hxN⟩ := id hsz
  have hNg1 : 1 ≤ Ng := (i9_probeSizes hsz).1
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hJC := fun (H0 : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ)
      (hB : BaseMat H0 aH ((l : ℝ) ^ 2)) (hs : 0 ≤ s) (hsp : s ≤ pVol l)
      (hcp : CappedPt H0 r.E r.γ gp.q ((l : ℝ) ^ 2) Z s) =>
    hDL l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγl le_rfl hs hsp hcp
  refine ⟨fun a b => ?_, fun a b ω k Z hZ => ?_⟩
  · have h := hDC l n Ωs r Ng D (fun H s Z => (stateData' H r.E r.γ (Z, s)).Lap a b)
      (i9_sizesAF hsz ((le_max_left _ _).trans hN) hAF) hgp hB hT
      fun H0 s Z hB hs hsp hcp => by
        simpa only [Prod.mk.eta] using hJC H0 s Z hB hs hsp hcp a b
    exact fun ω k Z hZ => h ω k Z hZ
  have hcap : ∀ k', ∀ Z' ∈ r.guard ω k',
      JointCap (fun p => (fun s Z'' => (stateData' (r.H0 ω) r.E r.γ (Z'', s)).Lap a b) p.2 p.1) Z'
        (gridTime r.g k') (cL * ((l : ℝ) ^ 2) ^ (-a₀)) (CL * ((l : ℝ) ^ 2) ^ a₂) := by
    intro k' Z' hZ'
    have hs := (chain_time_mono r.g (Nat.le_max_left k' n)).trans
      (show gridTime r.g (max k' n) ≤ pVol l by
        refine le_trans (le_of_eq ?_) hT
        unfold gridTime
        simp only [min_eq_right (Nat.le_max_right k' n), min_self])
    unfold Run.guard at hZ'
    rw [hgp] at hZ'
    simpa only [Prod.mk.eta] using
      hJC (r.H0 ω) (gridTime r.g k') Z' (hB ω) (chain_time_nonneg r.g k') hs
        ⟨hZ'.1, hZ'.2.1.1, hZ'.2.2⟩ a b
  obtain ⟨-, -, -, h4, h5⟩ := hDG l n r.g r.γ Ng r.x (r.guard ω)
    (fun s Z'' => (stateData' (r.H0 ω) r.E r.γ (Z'', s)).Lap a b) hγ hγ1
    ((le_max_right _ _).trans hN) hlN
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hxN hcap k Z hZ
  refine ⟨(h5 Z (Metric.mem_closedBall_self le_rfl)).1.differentiableAt (by norm_num), ?_⟩
  have hΔ0 : 0 ≤ gridTime r.g (k + 1) - gridTime r.g k :=
    sub_nonneg.2 (chain_time_mono r.g (Nat.le_succ k))
  have hcard : (Fintype.card (Site l) : ℝ) ≤ Ng := by
    rw [Spatial.empiricalLineRun_card]; exact hlN
  calc _ ≤ _ := compare_opNorm _
    _ ≤ ∑ _y : Site l, Ng ^ (A - 1) * (gridTime r.g (k + 1) - gridTime r.g k) :=
        Finset.sum_le_sum fun y _ => by rw [sub_apply]; exact h4 y
    _ = Fintype.card (Site l) * (Ng ^ (A - 1) * (gridTime r.g (k + 1) - gridTime r.g k)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Ng * (Ng ^ (A - 1) * (gridTime r.g (k + 1) - gridTime r.g k)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Ng ^ A * (gridTime r.g (k + 1) - gridTime r.g k) := by
        rw [← mul_assoc]
        congr 1
        rw [mul_comm, ← Real.rpow_add_one hNg0.ne', sub_add_cancel]

/-- §15.4 [sub:continuation-4]: the equation of the generator `𝓛` along one interval. Before `τ` the
increment of `𝓛` over a step is `(−𝓛Γ⁻¹𝓛 + ℛ)Δ` plus the linear part `∑_y g_yB_y`, a centred
second-order part of small square sum and a small remainder; the coefficients satisfy the step
bounds with `v = C_v/u`, `r_row = C_s/√u`, `r_sm = C_r/u`. -/
private theorem compare_steps (c : LegLow) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (κm κp : ℝ) (hκp : 0 ≤ κp) :
    ∃ Cs Cr Cv u₀ AF1 : ℝ, 0 < Cs ∧ 0 ≤ Cr ∧ 1 ≤ Cv ∧ ∀ AF : ℝ, AF1 ≤ AF → ∃ N1 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
      (τ : GridSpace (Site l) n Ωs → ℕ) (η ε D : ℝ), LegRun c gp η ε N1 AF D L τ →
      u₀ ≤ L.uSize →
      ∃ (Rm dd ee : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
        (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (ddc : ℕ → ℝ),
        (∀ j y a b, Measurable[gridPast (L.k₀ + j)] fun ω => B j y ω a b) ∧
        (∀ ω, ∀ j < τ ω, ∀ y a b, B j y ω a b = fderiv ℝ
          (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b) (L.st ω j).2
            (Pi.single y 1)) ∧
        (∀ ω, ∀ j < τ ω,
          Spatial.StepDecomp L.g L.γ L.x L.k₀ (L.track ω) (Rm j ω) (fun y => B j y ω) (dd j ω)
            (ee j ω) ω j ∧
          Spatial.StepBounds L.g L.γ L.k₀ (L.track ω) L.uSize κm κp (Cv * L.γ)
            (Cs * Real.sqrt L.γ) (Cr * L.γ) gp.K40 (Rm j ω) (fun y => B j y ω) j) ∧
        (∀ j ω, (dd j ω)ᵀ = dd j ω ∧ ∀ a, ∑ b, dd j ω a b = 0) ∧
        (∀ j a b, Measurable[gridPast (L.k₀ + j + 1)] fun ω => dd j ω a b) ∧
        (∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (L.k₀ + j)]
          =ᵐ[gridMeasure P] 0) ∧
        (∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) ∧
        ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ L.Ng ^ (-24 : ℝ) ∧
        (∀ ω, ∑ j ∈ Finset.range (τ ω), ∑ a, ∑ b, |ee j ω a b| ≤ L.Ng ^ (-14 : ℝ)) ∧
        (∀ ω, ∀ j < τ ω, ∀ a, L.Ng ^ (-8 : ℝ) ≤ (L.dat ω j).mass a) ∧
        ∀ j a, Measurable[gridPast (L.k₀ + j)] fun ω => (L.dat ω j).mass a := by
  obtain ⟨hq0, hq1, hJ1, hA1⟩ := hgp
  obtain ⟨Cs, Cr, Cq, m₀, hCs, hCr, hCq, hBd⟩ :=
    Spatial.stoppedRunSteps_bounds gp.q gp.J gp.Ac gp.KV gp.K40 κm κp ⟨hq0.le, hq1⟩ hJ1 hA1 hκp
  obtain ⟨A1, hcaps⟩ := compare_caps gp ⟨hq0.le, hq1⟩ c.aH
  refine ⟨Cs * Real.sqrt gp.J, Cr, Cq * (Real.sqrt gp.J * gp.Ac ^ 2 + gp.J) + 1, m₀,
    max A1 0 + 13, by positivity, hCr, by
      have : 0 ≤ Cq * (Real.sqrt gp.J * gp.Ac ^ 2 + gp.J) := by positivity
      linarith, fun AF hAF => ?_⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = AF - 13 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by linarith [le_max_right A1 0]
  obtain ⟨N1, hcaps⟩ := hcaps A (by linarith [le_max_left A1 0])
  refine ⟨max N1 16, ?_⟩
  intro l _ n Ωs _ P _ L τ η ε D h hu₀
  have hsz : GridSizes l L.γ L.g L.Ng L.x N1 AF D :=
    i9_sizesAF h.adm.grid ((le_max_left _ _).trans h.adm.grid.2.2.2.1) le_rfl
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, -, hxN⟩ := id h.adm.grid
  obtain ⟨hNg1, -, htr⟩ := i9_probeSizes h.adm.grid
  have hN16 : 16 ≤ L.Ng := (le_max_right _ _).trans hN0
  have hNg0 : 0 < L.Ng := by linarith
  obtain ⟨hcap, hinc⟩ := hcaps l n Ωs L.toRun L.Ng AF D (by linarith) hsz h.gp_eq h.adm.energy
    h.adm.norm h.adm.time
  -- the guard family of the run
  obtain ⟨G, hG⟩ : ∃ G, G = Spatial.runFam (l := l) L.E L.γ L.gp.q L.gp.J L.gp.Ac L.gp.KV L.gp.K40
      L.g := ⟨_, rfl⟩
  rw [← hG] at hcap hinc
  have hsym := h.adm.base.2
  have hGm : ∀ k, MeasurableSet
      {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) | p.2 ∈ G p.1.val k} := by
    rw [hG]
    exact fun k => stopRun_guard_measurable L.E L.γ hγ _ _ _ _ _ ((l : ℝ) ^ 2) 40 L.g k
  have hdom : ∀ ω k, ∀ Z ∈ G (L.H0 ω) k, (Z, gridTime L.g k) ∈ rootDomain' (L.H0 ω) L.E L.γ := by
    rw [hG]
    exact fun ω k Z hZ => hZ.1
  have hst : ∀ ω j, Spatial.famSt L.g L.γ G L.x L.k₀ L.z₀ L.H0 ω j = L.st ω j := fun ω j => by
    simp only [hG, Spatial.famSt, Spatial.runFam, Run.st, Run.guard]
  have hdat : ∀ ω j, Spatial.famDat L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 ω j = L.dat ω j :=
    fun ω j => by simp only [Spatial.famDat, hst, Run.dat, Run.t]
  have hact : ∀ ω, ∀ j < τ ω, frozenActive L.g L.γ (G (L.H0 ω)) L.x L.k₀ L.z₀ j ω :=
    fun ω j hj => by
      have h1 := h.alive ω j hj
      rw [← hst] at h1
      rw [hG] at h1 ⊢
      exact h1
  have hguard : ∀ ω, ∀ j < τ ω, (L.st ω j).2 ∈ respGuardSet' (L.H0 ω) L.E L.γ gp.q gp.J gp.Ac
      gp.KV gp.K40 ((l : ℝ) ^ 2) 40 L.g (L.k₀ + j) := fun ω j hj => by
    have h1 := (h.alive ω j hj).2
    unfold Run.guard at h1
    rwa [h.gp_eq] at h1
  have hZ : ∀ ω, ∀ j < τ ω, (L.st ω j).2 ∈ G (L.H0 ω) (L.k₀ + j) := fun ω j hj => by
    rw [← hst]; exact (hact ω j hj).2
  have hB : ∀ ω, ∀ j < τ ω, ∀ y a b,
      Spatial.stoppedRunSteps_B L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 j y ω a b = fderiv ℝ
        (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b) (L.st ω j).2
          (Pi.single y 1) := fun ω j hj y a b => by
    rw [Spatial.stoppedRunSteps_B_eq (hact ω j hj)
      (by rw [hst]; exact (hinc a b ω (L.k₀ + j) _ (hZ ω j hj)).1) y, hst]
    simp only [Run.t]
  -- the numerical budget of the steps
  have hK1 : 1 ≤ L.Ng ^ A := Real.one_le_rpow hNg1 hA0
  have hμ : L.Ng ^ A * L.Ng ^ A * L.Ng ^ (-(2 * A + 36)) = 1 / L.Ng ^ 36 :=
    Spatial.stoppedRunSteps_mesh hNg0
  have hΔμ : ∀ k, gridTime L.g (k + 1) - gridTime L.g k ≤ L.Ng ^ (-(2 * A + 36)) := fun k =>
    ((Spatial.empiricalStep_step_le_mesh L.g k).trans hmesh).trans
      (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have hv : ∀ k, 0 ≤ L.g.stepVarN L.γ k ∧
      L.g.stepVarN L.γ k ≤ gridTime L.g (k + 1) - gridTime L.g k := fun k => by
    have h1 := Spatial.empiricalStep_stepVar_le L.g hγ.le k
    exact ⟨h1.1, h1.2.trans (mul_le_of_le_one_left
      (sub_nonneg.2 (chain_time_mono L.g (Nat.le_succ k))) hγ1)⟩
  have hspan : gridTime L.g n - gridTime L.g L.k₀ ≤ L.Ng := by
    have h1 := h.adm.time
    have h2 := chain_time_nonneg L.g L.k₀
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)
    unfold pVol at h1
    linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := Spatial.empiricalLineRun_card
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hdd := fun j => Spatial.stoppedRunSteps_dd_props P hγ hNg0.le hx hsym h.adm.base.1
    h.adm.meas_z hGm hdom hcap hinc j
  refine ⟨fun j ω => Spatial.stoppedRunSteps_R L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 j ω,
    fun j ω => Spatial.stoppedRunSteps_dd L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 hsym j ω,
    fun j ω => Spatial.stoppedRunSteps_ee L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 hsym j ω,
    fun j y ω => Spatial.stoppedRunSteps_B L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 j y ω,
    fun j => Spatial.stoppedRunSteps_ddc L.g L.γ L.x ((l : ℝ) ^ 2) L.Ng A L.k₀ j,
    fun j => (Spatial.stoppedRunSteps_BR_meas (x := L.x) hγ hsym h.adm.base.1 h.adm.meas_z hGm
      hdom j).1,
    hB, fun ω j hj => ⟨?_, ?_⟩, fun j => (hdd j).1, fun j => (hdd j).2.1, fun j => (hdd j).2.2.1,
    fun j => (hdd j).2.2.2, ?_, fun ω => ?_, fun ω j hj a => ?_, fun j a => ?_⟩
  · -- the decomposition of one step
    unfold Spatial.StepDecomp Spatial.stoppedRunSteps_ee
    simp only [compare_track_dat, compare_track_pre, compare_track_s, hdat, Run.t]
    abel
  · -- the bounds of one step
    have hg := hguard ω j hj
    have h1 := hBd l n L.g (L.H0 ω) L.E L.γ (L.track ω) L.k₀ j (L.st ω j).2
      (Spatial.stoppedRunSteps_R L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 j ω)
      (fun y => Spatial.stoppedRunSteps_B L.E L.γ L.g G L.x L.k₀ L.z₀ L.H0 j y ω) (hsym ω) hγ
      (by simpa only [Leg.uSize] using hu₀) hg.1 hg.2.1
      (by rw [compare_track_dat]; simp only [Run.dat, Run.t])
      (by rw [compare_track_s, Run.t]) (by rw [compare_track_s, Run.t, add_assoc])
      (fun a b => ?_) (fun a b => (hinc a b ω (L.k₀ + j) _ (hZ ω j hj)).1)
      (fun y a b => by rw [hB ω j hj]; simp only [Run.t])
    · rw [Real.sqrt_mul (by linarith), ← mul_assoc] at h1
      simpa only [Leg.uSize] using h1
    · unfold Spatial.stoppedRunSteps_R
      rw [of_apply, ite_eq_left (hact ω j hj), hst]
  · -- the square sum of the second-order parts
    have h1 := Spatial.stoppedRunSteps_budget_dd hN16 hV1 hlN hx hxN hK1 hμ n
      (fun j => L.g.stepVarN L.γ (L.k₀ + j))
      (fun j => gridTime L.g (L.k₀ + j + 1) - gridTime L.g (L.k₀ + j))
      (fun j => (hv (L.k₀ + j)).1) (fun j => (hv (L.k₀ + j)).2) (fun j => hΔμ (L.k₀ + j))
      ((Spatial.stoppedRunSteps_sumΔ L.g L.k₀ n).trans hspan)
    rw [Real.rpow_neg hNg0.le, ← one_div, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    simpa only [Spatial.stoppedRunSteps_ddc] using h1
  · -- the sum of the remainders
    have hkn := h.stop.2 ω
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have h0 : τ ω = 0 := by omega
      rw [h0, Finset.sum_range_zero]
      positivity
    have he := Spatial.stoppedRunSteps_tail (d := Fintype.card (Site l)) (x := L.x) hn
      Fintype.card_pos hNg1
      hA0 (by rw [hAdef, show AF - 13 + 17 = AF + 4 by ring]; exact htr)
    have h1 := Spatial.stoppedRunSteps_budget_ee (t := τ ω) (n := n)
      (d := (Fintype.card (Site l) : ℝ)) (x := L.x) hN16 (by rw [hcard]; exact hV1)
      (by rw [hcard]; exact hlN) hx hxN hK1 hμ (by omega) he
      (fun j => L.g.stepVarN L.γ (L.k₀ + j))
      (fun j => gridTime L.g (L.k₀ + j + 1) - gridTime L.g (L.k₀ + j))
      (fun j => (hv (L.k₀ + j)).1) (fun j => (hv (L.k₀ + j)).2) (fun j => hΔμ (L.k₀ + j))
      ((Spatial.stoppedRunSteps_sumv L.g hγ.le L.k₀ (τ ω)).trans hγ1)
      ((Spatial.stoppedRunSteps_sumΔ L.g L.k₀ (τ ω)).trans hspan)
    rw [Real.rpow_neg hNg0.le, ← one_div, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) h1
    have hj' := Finset.mem_range.1 hj
    have h2 := fun a b => Spatial.stoppedRunSteps_ee_le hγ hγ1 hNg0.le hx hsym hdom hcap hinc
      (hact ω j hj') (show L.k₀ + j < n by omega)
      ((hΔμ (L.k₀ + j)).trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))) a b
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h2 a b).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · have hg := hguard ω j hj
    have h1 := Spatial.stoppedRunSteps_mass_ge hγ hg.1 hg.2.1 hg.2.2 hlN a
    simpa only [Run.dat, Run.t] using h1
  · have h1 := (Spatial.stoppedRunSteps_dat_meas (E := L.E) (g := L.g) (x := L.x) hγ hsym
      h.adm.base.1
      h.adm.meas_z hGm j a a).1
    simpa only [hdat] using h1

end Steps

/-! ### The first primitive: windows, the frozen masses and the diagonal -/

section Primitive

/-- §15.4 [sub:continuation-4]: windows of time length at most `4`, at most `p + 2` of them, such
that every pair of nodes at time distance at most `2` lies in one of them, near its start. -/
private theorem compare_windows (t : ℕ → ℝ) (ht : Monotone t) (nT : ℕ) {p : ℝ} (hp1 : 1 ≤ p)
    (hp : t nT - t 0 ≤ p) (hstep : ∀ j < nT, t (j + 1) - t j ≤ 1) :
    ∃ (a b : ℕ → ℕ) (I : ℕ), (I : ℝ) ≤ p + 2 ∧
      (∀ r, a r ≤ b r ∧ b r ≤ nT ∧ t (b r) - t (a r) ≤ 4) ∧
      ∀ i j, i ≤ j → j ≤ nT → t j - t i ≤ 2 →
        ∃ r < I, a r ≤ i ∧ j ≤ b r ∧ t i - t (a r) ≤ 2 := by
  classical
  have hex : ∀ r : ℕ, ∃ j, j = nT ∨ (r : ℝ) ≤ t j - t 0 := fun r => ⟨nT, Or.inl rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, v = fun r => Nat.find (hex r) := ⟨_, rfl⟩
  have hspec : ∀ r, v r = nT ∨ (r : ℝ) ≤ t (v r) - t 0 := fun r => by
    rw [hv]; exact Nat.find_spec (hex r)
  have hmin : ∀ r j : ℕ, (j = nT ∨ (r : ℝ) ≤ t j - t 0) → v r ≤ j := fun r j h => by
    rw [hv]; exact Nat.find_min' (hex r) h
  have hle : ∀ r, v r ≤ nT := fun r => hmin r nT (Or.inl rfl)
  have hup : ∀ r : ℕ, t (v r) - t 0 ≤ r + 1 := fun r => by
    rcases Nat.eq_zero_or_pos (v r) with h | h
    · rw [h, sub_self]; positivity
    · obtain ⟨j, hj⟩ : ∃ j, v r = j + 1 := ⟨v r - 1, by omega⟩
      have h1 : ¬ (j = nT ∨ (r : ℝ) ≤ t j - t 0) := fun hc => by
        have := hmin r j hc; omega
      push Not at h1
      have h2 := hstep j (by have := hle r; omega)
      rw [hj]
      linarith [h1.2]
  refine ⟨v, fun r => v (r + 3), ⌊p⌋₊ + 1, ?_, fun r => ⟨?_, hle _, ?_⟩, fun i j hij hj hlen => ?_⟩
  · push_cast
    linarith [Nat.floor_le (show 0 ≤ p by linarith)]
  · refine hmin r _ ((hspec (r + 3)).imp_right fun h => ?_)
    push_cast at h
    linarith
  · rcases hspec r with h | h
    · have : t (v (r + 3)) ≤ t (v r) := ht (by rw [h]; exact hle _)
      linarith
    · have := hup (r + 3)
      push_cast at this
      linarith
  · have hi0 : 0 ≤ t i - t 0 := sub_nonneg.2 (ht (Nat.zero_le i))
    have hr1 := Nat.floor_le hi0
    have hr2 := Nat.lt_floor_add_one (t i - t 0)
    refine ⟨⌊t i - t 0⌋₊, ?_, hmin _ _ (Or.inr hr1), ?_, ?_⟩
    · refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      linarith [ht (hij.trans hj)]
    · by_contra hc
      push Not at hc
      rcases hspec (⌊t i - t 0⌋₊ + 3) with h | h
      · omega
      · push_cast at h
        linarith [ht hc.le]
    · rcases hspec ⌊t i - t 0⌋₊ with h | h
      · have : t i ≤ t (v ⌊t i - t 0⌋₊) := ht (by rw [h]; omega)
        linarith
      · linarith

/-- The Riemann sum `e^{−(t_k−t_i)} − 1 + ∑Δ_m e^{−(t_m−t_i)}` lies in `[0, δ(t_k − t_i)]` for steps
at most `δ ≤ 1`. -/
private theorem compare_riemann (t : ℕ → ℝ) (ht : Monotone t) {δ : ℝ} (hδ : δ ≤ 1) {i k : ℕ}
    (hik : i ≤ k) (hstep : ∀ m, i ≤ m → m < k → t (m + 1) - t m ≤ δ) :
    |Real.exp (-(t k - t i)) - 1 + ∑ m ∈ Finset.Ico i k,
      (t (m + 1) - t m) * Real.exp (-(t m - t i))| ≤ δ * (t k - t i) := by
  have key : 0 ≤ Real.exp (-(t k - t i)) - 1 + ∑ m ∈ Finset.Ico i k,
      (t (m + 1) - t m) * Real.exp (-(t m - t i)) ∧
      Real.exp (-(t k - t i)) - 1 + ∑ m ∈ Finset.Ico i k,
      (t (m + 1) - t m) * Real.exp (-(t m - t i)) ≤ δ * (t k - t i) := by
    induction k, hik using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      obtain ⟨h1, h2⟩ := ih fun m hm1 hm2 => hstep m hm1 (by omega)
      rw [Finset.sum_Ico_succ_top hk]
      have hΔ := hstep k hk (Nat.lt_succ_self k)
      have hΔ0 : 0 ≤ t (k + 1) - t k := sub_nonneg.2 (ht (Nat.le_succ k))
      obtain ⟨x, hx⟩ : ∃ x, x = t (k + 1) - t k := ⟨_, rfl⟩
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(t k - t i)) := ⟨_, rfl⟩
      have hE0 : 0 < E := hE ▸ Real.exp_pos _
      have hE1 : E ≤ 1 := by
        rw [hE]; exact Real.exp_le_one_iff.2 (by linarith [ht hk])
      have e1 : Real.exp (-(t (k + 1) - t i)) = E * Real.exp (-x) := by
        rw [hE, hx, ← Real.exp_add]; ring_nf
      have h3 := Real.add_one_le_exp (-x)
      have h4 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
        have h5 := Real.abs_exp_sub_one_sub_id_le (x := -x) (by
          rw [abs_neg, abs_of_nonneg (hx ▸ hΔ0)]; linarith)
        have h6 := (abs_le.1 h5).2
        nlinarith
      rw [e1, ← hx, ← hE]
      rw [← hE] at h1 h2
      rw [← hx] at hΔ hΔ0
      have e2 : δ * (t (k + 1) - t i) = δ * (t k - t i) + δ * x := by rw [hx]; ring
      rw [e2]
      constructor
      · nlinarith [mul_nonneg hE0.le (show 0 ≤ Real.exp (-x) - 1 + x by linarith)]
      · have h7 : E * (Real.exp (-x) - 1 + x) ≤ 1 * x ^ 2 :=
          mul_le_mul hE1 (by linarith) (by linarith) zero_le_one
        nlinarith
  rw [abs_of_nonneg key.1]
  exact key.2

/-- §15.4 [sub:continuation-4]: the diagonal noise at one site from the equation of `𝓛_aa`: if
`c_m = c_ie^{−(t_m−t_i)}(1 + O(θ))`, `𝓛_aa` and `(𝓛Γ⁻¹𝓛)_aa` are `c + O(κc_i)` and `ℛ_aa = O(κc_i)`,
the primitive of the noise is `O((θ + κ + δ)c_i)` up to the remainders. -/
private theorem compare_diag_scalar (t c Lp X R N dd ee : ℕ → ℝ) (ht : Monotone t)
    {δ θ κ ζ : ℝ} (hδ : δ ≤ 1) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hδ0 : 0 ≤ δ) {i k : ℕ} (hik : i ≤ k)
    (hc : 0 ≤ c i) (hlen : t k - t i ≤ 2) (hstep : ∀ m, i ≤ m → m < k → t (m + 1) - t m ≤ δ)
    (hcm : ∀ m, i ≤ m → m ≤ k → |c m - c i * Real.exp (-(t m - t i))| ≤ θ * c i)
    (hL : ∀ m, i ≤ m → m ≤ k → |Lp m - c m| ≤ κ * c i)
    (hX : ∀ m, i ≤ m → m < k → |X m - c m| ≤ κ * c i)
    (hR : ∀ m, i ≤ m → m < k → |R m| ≤ κ * c i)
    (heq : ∀ m, i ≤ m → m < k → Lp (m + 1) - Lp m + (t (m + 1) - t m) * X m =
      (t (m + 1) - t m) * R m + N m + dd m + ee m)
    (hdd : |∑ m ∈ Finset.Ico i k, dd m| ≤ ζ) (hee : |∑ m ∈ Finset.Ico i k, ee m| ≤ ζ) :
    |∑ m ∈ Finset.Ico i k, N m| ≤ (4 * θ + 6 * κ + 2 * δ) * c i + 2 * ζ := by
  have hsΔ : ∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) = t k - t i := by
    rw [Finset.sum_Ico_eq_sub _ hik, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hwt : ∀ (F : ℕ → ℝ) (K : ℝ), 0 ≤ K → (∀ m, i ≤ m → m < k → |F m| ≤ K) →
      |∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * F m| ≤ 2 * K := by
    intro F K hK hF
    calc _ ≤ ∑ m ∈ Finset.Ico i k, |(t (m + 1) - t m) * F m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * K := Finset.sum_le_sum fun m hm => by
          have hm' := Finset.mem_Ico.1 hm
          have h0 : 0 ≤ t (m + 1) - t m := sub_nonneg.2 (ht (Nat.le_succ m))
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (hF m hm'.1 hm'.2) h0
      _ = (t k - t i) * K := by rw [← Finset.sum_mul, hsΔ]
      _ ≤ 2 * K := mul_le_mul_of_nonneg_right hlen hK
  have hT : ∑ m ∈ Finset.Ico i k, (Lp (m + 1) - Lp m) = Lp k - Lp i := by
    rw [Finset.sum_Ico_eq_sub _ hik, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hN : ∑ m ∈ Finset.Ico i k, N m = Lp k - Lp i +
      (∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * X m) -
      (∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * R m) - (∑ m ∈ Finset.Ico i k, dd m) -
      ∑ m ∈ Finset.Ico i k, ee m := by
    rw [← hT, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ico.1 hm
    linarith [heq m hm'.1 hm'.2]
  have hX2 : ∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * X m =
      (∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * (X m - c m)) +
      (∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * (c m - c i * Real.exp (-(t m - t i)))) +
      c i * ∑ m ∈ Finset.Ico i k, (t (m + 1) - t m) * Real.exp (-(t m - t i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hκc : 0 ≤ κ * c i := mul_nonneg hκ hc
  have hθc : 0 ≤ θ * c i := mul_nonneg hθ hc
  have b1 := hwt (fun m => X m - c m) _ hκc hX
  have b2 := hwt (fun m => c m - c i * Real.exp (-(t m - t i))) _ hθc
    fun m hm1 hm2 => hcm m hm1 hm2.le
  have b3 := hwt R _ hκc hR
  have b4 := hL k hik le_rfl
  have b5 := hL i le_rfl hik
  have b6 := hcm k hik le_rfl
  have b7 : |c i * (Real.exp (-(t k - t i)) - 1 + ∑ m ∈ Finset.Ico i k,
      (t (m + 1) - t m) * Real.exp (-(t m - t i)))| ≤ 2 * δ * c i := by
    rw [abs_mul, abs_of_nonneg hc, mul_comm]
    refine mul_le_mul_of_nonneg_right ((compare_riemann t ht hδ hik hstep).trans ?_) hc
    nlinarith
  rw [hN, hX2]
  rw [abs_le] at b1 b2 b3 b4 b5 b6 b7 hdd hee ⊢
  constructor <;> nlinarith


/-- The diagonal entries of `𝓛` and of `𝓛Γ⁻¹𝓛`: with `c_a ≤ γ` and `∑_bc_bD_ab² ≤ J` they are
`c_a(1 + O(√(Jγ) + Jγ))`. -/
private theorem compare_site {l : ℕ} [NeZero l] (d : Spatial.SpatialData l) {γ J : ℝ}
    (hc : ∀ a, 0 < d.c a) (hD : ∀ a b, 0 ≤ d.D a b) (hsym : ∀ a b, d.D a b = d.D b a) (a : Site l)
    (hγ : d.c a ≤ γ) (hJ : ∑ b, d.c b * d.D a b ^ 2 ≤ J) :
    |d.Lap a a - d.c a| ≤ (2 * Real.sqrt (J * γ) + J * γ) * d.c a ∧
      |(d.Lap * d.Ginv * d.Lap) a a - d.c a| ≤ (2 * Real.sqrt (J * γ) + J * γ) * d.c a := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = d.c a * d.D a a := ⟨_, rfl⟩
  have hca := hc a
  have hq0 : 0 ≤ q := by rw [hq]; exact mul_nonneg hca.le (hD a a)
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hc b).le (sq_nonneg (d.D a b))).trans hJ
  have hγ0 : 0 < γ := hca.trans_le hγ
  have h1 : d.c a * d.D a a ^ 2 ≤ J :=
    (Finset.single_le_sum (f := fun b => d.c b * d.D a b ^ 2)
      (fun b _ => mul_nonneg (hc b).le (sq_nonneg _)) (Finset.mem_univ a)).trans hJ
  have hqs : q ≤ Real.sqrt (J * γ) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc q ^ 2 = d.c a * d.D a a ^ 2 * d.c a := by rw [hq]; ring
      _ ≤ J * γ := mul_le_mul h1 hγ hca.le hJ0
  have hL : ∀ b, d.Lap a b = (if a = b then d.c a else 0) - d.c a * d.D a b * d.c b := fun b => by
    simp only [Spatial.SpatialData.Lap, Matrix.sub_apply, diagonal_apply, of_apply]
  have hL' : ∀ b, d.Lap b a = d.Lap a b := fun b => by
    simp only [Spatial.SpatialData.Lap, Matrix.sub_apply, diagonal_apply, of_apply]
    rw [hsym b a]
    by_cases h : a = b
    · subst h; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  have hs := Real.sqrt_nonneg (J * γ)
  have hJγ : 0 ≤ J * γ := mul_nonneg hJ0 hγ0.le
  constructor
  · rw [hL a, ite_eq_left rfl]
    have e1 : d.c a - d.c a * d.D a a * d.c a - d.c a = -(q * d.c a) := by rw [hq]; ring
    rw [e1, abs_neg, abs_of_nonneg (mul_nonneg hq0 hca.le)]
    exact mul_le_mul_of_nonneg_right (by linarith) hca.le
  · have e2 : (d.Lap * d.Ginv * d.Lap) a a = ∑ b, d.Lap a b ^ 2 / d.c b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Spatial.SpatialData.Ginv, Matrix.mul_diagonal, hL' b]
      ring
    have e3 : ∀ b, d.Lap a b ^ 2 / d.c b = (if a = b then d.c a - 2 * q * d.c a else 0) +
        d.c a ^ 2 * (d.c b * d.D a b ^ 2) := fun b => by
      have hb := (hc b).ne'
      rw [hL b]
      by_cases h : a = b
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, hq]
        field_simp
        ring
      · rw [ite_eq_right h, ite_eq_right h]
        field_simp
        ring
    rw [e2, Finset.sum_congr rfl fun b _ => e3 b, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ a), ← Finset.mul_sum]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ b, d.c b * d.D a b ^ 2 := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (sq_nonneg _)
    rw [← hS] at hJ ⊢
    have h3 : d.c a ^ 2 * S ≤ J * γ * d.c a := by
      calc d.c a ^ 2 * S = d.c a * S * d.c a := by ring
        _ ≤ γ * J * d.c a :=
          mul_le_mul_of_nonneg_right (mul_le_mul hγ hJ hS0 hγ0.le) hca.le
        _ = J * γ * d.c a := by ring
    have h4 : 0 ≤ d.c a ^ 2 * S := by positivity
    have h5 : q * d.c a ≤ Real.sqrt (J * γ) * d.c a := mul_le_mul_of_nonneg_right hqs hca.le
    have h6 : 0 ≤ q * d.c a := mul_nonneg hq0 hca.le
    rw [abs_le]
    constructor <;> nlinarith

/-- One step of the diagonal noise: `|1_box√v_j∑_yg_yB_{y,aa}| ≤ x·l·√(2vc_aΔ_j)`. -/
private theorem compare_one_step {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) {γ x m κm κp v rrow rsm Cdisp : ℝ} {k₀ : ℕ}
    (T : Spatial.Track l) (Rm : Matrix (Site l) (Site l) ℝ)
    (B : Site l → Matrix (Site l) (Site l) ℝ) (j : ℕ) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hsv : 0 ≤ g.stepVarN γ (k₀ + j)) (hΔ : 0 ≤ T.s (j + 1) - T.s j)
    (hM : (T.dat j).IsMarkov)
    (hB : Spatial.StepBounds g γ k₀ T m κm κp v rrow rsm Cdisp Rm B j)
    (ω : GridSpace (Site l) n Ωs) (a : Site l) :
    |boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
        ∑ y, drawAt ω (k₀ + j) y * B y a a| ≤
      x * l * Real.sqrt (2 * v * (T.dat j).c a * (T.s (j + 1) - T.s j)) := by
  classical
  obtain ⟨hc, hsym, hD, hP⟩ := hM
  obtain ⟨d, hd⟩ : ∃ d, d = T.dat j := ⟨_, rfl⟩
  have hsym' : ∀ b b', d.D b b' = d.D b' b := fun b b' => by
    rw [hd]; exact (congrFun (congrFun hsym b') b)
  rw [← hd] at hc hD hP ⊢
  have hvar : ∀ b, 0 ≤ d.varAt (Pi.single a 1) b ∧ d.varAt (Pi.single a 1) b ≤ 1 := fun b => by
    have hP0 : ∀ b', 0 ≤ d.P b b' := fun b' => mul_nonneg (hD b b') (hc b').le
    refine ⟨Finset.sum_nonneg fun b' _ => mul_nonneg (hP0 b') (sq_nonneg _), ?_⟩
    refine le_trans ?_ (hP b).le
    refine Finset.sum_le_sum fun b' _ => mul_le_of_le_one_right (hP0 b') ?_
    by_cases h1 : b = a <;> by_cases h2 : b' = a <;> simp [h1, h2]
  have hvar' : ∀ b, b ≠ a → d.varAt (Pi.single a 1) b = d.D a b * d.c a := fun b hb => by
    unfold Spatial.SpatialData.varAt
    rw [Finset.sum_eq_single a]
    · simp [hb, Spatial.SpatialData.P, hsym' a b]
    · intro b' _ hb'
      simp [hb, hb']
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsum : ∑ b, d.c b * d.varAt (Pi.single a 1) b * d.varAt (Pi.single a 1) b ≤
      2 * d.c a := by
    calc _ ≤ ∑ b, ((if a = b then d.c a else 0) + d.c a * (d.D a b * d.c b)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          obtain ⟨h0, h1⟩ := hvar b
          have hcb := (hc b).le
          have h2 : 0 ≤ d.c a * (d.D a b * d.c b) :=
            mul_nonneg (hc a).le (mul_nonneg (hD a b) hcb)
          by_cases h : a = b
          · subst h
            rw [ite_eq_left rfl]
            have : d.c a * d.varAt (Pi.single a 1) a * d.varAt (Pi.single a 1) a ≤
              d.c a * 1 * 1 := by gcongr
            linarith
          · rw [ite_eq_right h, zero_add]
            calc _ ≤ d.c b * d.varAt (Pi.single a 1) b * 1 :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg hcb h0)
              _ = d.c a * (d.D a b * d.c b) := by rw [hvar' b (Ne.symm h)]; ring
      _ = 2 * d.c a := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a),
            ← Finset.mul_sum, hP a]
          ring
  have hbil := hB.2.2.2 (Pi.single a 1) (Pi.single a 1)
  rw [← hd] at hbil
  have hent : ∀ y, (Pi.single a 1 : Site l → ℝ) ⬝ᵥ (B y *ᵥ Pi.single a 1) = B y a a := fun y => by
    simp
  simp only [hent] at hbil
  have hb2 : g.stepVarN γ (k₀ + j) * ∑ y, B y a a ^ 2 ≤
      2 * v * d.c a * (T.s (j + 1) - T.s j) := by
    refine hbil.trans ?_
    calc _ ≤ v * (2 * d.c a) * (T.s (j + 1) - T.s j) := by gcongr
      _ = _ := by ring
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  have habs : ∑ y, |B y a a| ≤ l * Real.sqrt (∑ y, B y a a ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _), ← hcard]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l)))
      (f := fun y => |B y a a|)
    simpa only [sq_abs, Finset.card_univ] using this
  by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
  · rw [boxInd, ite_eq_left hbox, one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |∑ y, drawAt ω (k₀ + j) y * B y a a| ≤ x * ∑ y, |B y a a| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbox y) (abs_nonneg _)
    calc _ ≤ Real.sqrt (g.stepVarN γ (k₀ + j)) * (x * (l * Real.sqrt (∑ y, B y a a ^ 2))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left habs hx))
            (Real.sqrt_nonneg _)
      _ = x * l * Real.sqrt (g.stepVarN γ (k₀ + j) * ∑ y, B y a a ^ 2) := by
          rw [Real.sqrt_mul hsv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb2) (by positivity)
  · rw [boxInd, ite_eq_right hbox, zero_mul, zero_mul, abs_zero]
    positivity

/-- A mass pair at a small tolerance: `|c′ − ce^{−(t′−t)}| ≤ 6θc` for `t′ − t ≤ 2`, `3θ ≤ 1`. -/
private theorem compare_pair_exp {l : ℕ} [NeZero l] {d d' : RespData l} {t t' θ : ℝ}
    (h : MassPair d d' t t' θ) (hθ : 0 ≤ θ) (hθ1 : 3 * θ ≤ 1) (hle : t ≤ t') (hlen : t' - t ≤ 2)
    (hd : ∀ a, 0 < d.mass a) (hd' : ∀ a, 0 < d'.mass a) (a : Site l) :
    |d'.mass a - d.mass a * Real.exp (-(t' - t))| ≤ 6 * θ * d.mass a := by
  have h1 := h a
  obtain ⟨z, hz⟩ : ∃ z, z = Real.log (d'.mass a / d.mass a) + (t' - t) := ⟨_, rfl⟩
  rw [← hz] at h1
  have hz1 : |z| ≤ 3 * θ := h1.trans (by nlinarith)
  have hda := hd a
  have e1 : d'.mass a = d.mass a * Real.exp (-(t' - t)) * Real.exp z := by
    rw [mul_assoc, ← Real.exp_add, hz,
      show -(t' - t) + (Real.log (d'.mass a / d.mass a) + (t' - t)) =
        Real.log (d'.mass a / d.mass a) by ring, Real.exp_log (div_pos (hd' a) hda)]
    field_simp
  have h2 := Real.abs_exp_sub_one_le (x := z) (hz1.trans hθ1)
  have hE : Real.exp (-(t' - t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := Real.exp_pos (-(t' - t))
  have e2 : d'.mass a - d.mass a * Real.exp (-(t' - t)) =
      d.mass a * Real.exp (-(t' - t)) * (Real.exp z - 1) := by rw [e1]; ring
  rw [e2, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ d.mass a * 1 * (6 * θ) := by
        gcongr
        linarith
    _ = _ := by ring


/-- Removing the diagonal of a family of matrices with rate `K` costs a factor `4`. -/
private theorem compare_offdiag_cap {l : ℕ} [NeZero l] (W : Site l → Matrix (Site l) (Site l) ℂ)
    {K : ℝ} (hW : ∀ f : Site l → ℂ, ∑ j, ∑ a, ‖(W j *ᵥ f) a‖ ^ 2 ≤ K * ∑ a, ‖f a‖ ^ 2)
    (f : Site l → ℂ) :
    ∑ j, ∑ a, ‖((of fun a b => if a = b then 0 else W j a b : Matrix (Site l) (Site l) ℂ) *ᵥ f)
      a‖ ^ 2 ≤ 4 * K * ∑ a, ‖f a‖ ^ 2 := by
  classical
  have hdiag : ∀ a, ∑ j, ‖W j a a‖ ^ 2 ≤ K := fun a => by
    have h := hW (Pi.single a 1)
    have h1 : ∑ b, ‖(Pi.single a 1 : Site l → ℂ) b‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [h1, mul_one] at h
    refine (Finset.sum_le_sum fun j _ => ?_).trans h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun b => ‖(W j *ᵥ (Pi.single a 1 : Site l → ℂ)) b‖ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a))
    simp
  have hent : ∀ j a, ((of fun a b => if a = b then 0 else W j a b : Matrix (Site l) (Site l) ℂ) *ᵥ
      f) a = (W j *ᵥ f) a - W j a a * f a := fun j a => by
    simp only [mulVec, dotProduct, of_apply]
    rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (a := a) _ (fun b => W j a b * f b) (Finset.mem_univ a),
      ite_eq_left rfl, zero_mul, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hb).symm]
  have h2 : ∑ j, ∑ a, ‖W j a a * f a‖ ^ 2 ≤ K * ∑ a, ‖f a‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    calc _ = (∑ j, ‖W j a a‖ ^ 2) * ‖f a‖ ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdiag a) (sq_nonneg _)
  calc _ ≤ ∑ j, ∑ a, (2 * ‖(W j *ᵥ f) a‖ ^ 2 + 2 * ‖W j a a * f a‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
        rw [hent]
        have h3 := norm_sub_le ((W j *ᵥ f) a) (W j a a * f a)
        have h4 := norm_nonneg ((W j *ᵥ f) a - W j a a * f a)
        nlinarith [sq_nonneg (‖(W j *ᵥ f) a‖ - ‖W j a a * f a‖)]
    _ = 2 * (∑ j, ∑ a, ‖(W j *ᵥ f) a‖ ^ 2) + 2 * ∑ j, ∑ a, ‖W j a a * f a‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith [hW f]

/-- The off-diagonal form of a real matrix `S` from the operator bound of `S_ab/√(μ_aμ_b)`. -/
private theorem compare_offdiag_form {l : ℕ} [NeZero l] (S : Matrix (Site l) (Site l) ℝ)
    (μ : Site l → ℝ) (hμ : ∀ a, 0 < μ a) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ a b, M a b = ((if a = b then 0 else S a b / (Real.sqrt (μ a) * Real.sqrt (μ b)) : ℝ) :
      ℂ)) {r : ℝ} (hr : 0 ≤ r)
    (hop : ∀ v : Site l → ℂ, ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ r ^ 2 * ∑ a, ‖v a‖ ^ 2) (f h : Site l → ℝ) :
    |∑ a, ∑ b, (if a = b then 0 else f a * S a b * h b)| ≤
      r * Real.sqrt (∑ a, μ a * f a ^ 2) * Real.sqrt (∑ a, μ a * h a ^ 2) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun b => ((Real.sqrt (μ b) * h b : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs : ∀ a, 0 < Real.sqrt (μ a) := fun a => Real.sqrt_pos.2 (hμ a)
  have hent : ∀ a, (M *ᵥ v) a = ((∑ b, (if a = b then 0 else S a b * h b) /
      Real.sqrt (μ a) : ℝ) : ℂ) := fun a => by
    simp only [mulVec, dotProduct, hM, hv]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · have h1 : ((Real.sqrt (μ a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hs a).ne'
      have h2 : ((Real.sqrt (μ b) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hs b).ne'
      simp only [ite_eq_right hab]
      push_cast
      field_simp
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℝ, z = fun a => ∑ b, (if a = b then 0 else S a b * h b) /
      Real.sqrt (μ a) := ⟨_, rfl⟩
  have hnz : ∑ a, z a ^ 2 ≤ r ^ 2 * ∑ a, μ a * h a ^ 2 := by
    have h1 := hop v
    have e1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 = z a ^ 2 := fun a => by
      rw [hent, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e2 : ∀ a, ‖v a‖ ^ 2 = μ a * h a ^ 2 := fun a => by
      rw [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμ a).le]
    simpa only [e1, e2] using h1
  have e3 : ∑ a, ∑ b, (if a = b then 0 else f a * S a b * h b) =
      ∑ a, (Real.sqrt (μ a) * f a) * z a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hs a).ne'
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab, ite_eq_right hab]
      field_simp
  rw [e3]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => Real.sqrt (μ a) * f a) z
  have e4 : ∑ a, (Real.sqrt (μ a) * f a) ^ 2 = ∑ a, μ a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hμ a).le]
  rw [e4] at hcs
  have hF : 0 ≤ ∑ a, μ a * f a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ a).le (sq_nonneg _)
  have hH : 0 ≤ ∑ a, μ a * h a ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ a).le (sq_nonneg _)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hH]
  calc _ ≤ (∑ a, μ a * f a ^ 2) * ∑ a, z a ^ 2 := hcs
    _ ≤ (∑ a, μ a * f a ^ 2) * (r ^ 2 * ∑ a, μ a * h a ^ 2) := mul_le_mul_of_nonneg_left hnz hF
    _ = _ := by ring

/-- Along a pair with tolerance `1/8` the later mass is at most `16` times the earlier one, and
conversely at time distance at most `2`. -/
private theorem compare_pair_sixteen {l : ℕ} [NeZero l] {d d' : RespData l} {t t' η : ℝ}
    (h : MassPair d d' t t' η) (hη : η ≤ 1 / 8) (hle : t ≤ t')
    (hd : ∀ a, 0 < d.mass a) (hd' : ∀ a, 0 < d'.mass a) (a : Site l) :
    d'.mass a / 16 ≤ d.mass a ∧ (t' - t ≤ 2 → d.mass a ≤ 16 * d'.mass a) := by
  have h1 := (h a).trans (mul_le_mul_of_nonneg_right hη (by linarith))
  have hda := hd a
  have hda' := hd' a
  have he : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  rw [Real.log_div hda'.ne' hda.ne', abs_le] at h1
  constructor
  · rw [div_le_iff₀ (by norm_num), ← Real.log_le_log_iff hda' (by positivity),
      Real.log_mul hda.ne' (by norm_num), he]
    linarith [h1.2]
  · intro h2
    rw [← Real.log_le_log_iff hda (by positivity), Real.log_mul (by norm_num) hda'.ne', he]
    linarith [h1.1]


/-- §15.4 [sub:continuation-4]: the exponential inequality on one window of time length at most `4`
for the off-diagonal part of the noise, normalized by the masses at the start of the window. -/
private theorem compare_window {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (L : Leg l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ)
    (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hγ : 0 < L.γ) (hBm : ∀ j y a b, Measurable[gridPast (L.k₀ + j)] fun ω => B j y ω a b)
    (hBs : ∀ ω, ∀ j < τ ω, ∀ y a b, B j y ω a b = B j y ω b a)
    (hτ : ∀ j, MeasurableSet[gridPast (L.k₀ + j)] {ω | τ ω ≤ j})
    (hmm : ∀ j a, Measurable[gridPast (L.k₀ + j)] fun ω => (L.dat ω j).mass a)
    (hA : MeasurableSet[gridPast L.k₀] L.A) {Cw Mt : ℝ} (hCw : 0 ≤ Cw) (hMt : 0 ≤ Mt)
    {a b : ℕ} (hab : a ≤ b) (hbn : L.k₀ + b ≤ n) (hlen : L.t b - L.t a ≤ 4)
    (hcap : ∀ ω, ∀ j < τ ω, a ≤ j → ∀ v : Site l → ℂ,
      L.g.stepVarN L.γ (L.k₀ + j) * ∑ y, ∑ p, ‖((of fun p q => if p = q then 0 else
        ((B j y ω p q / (Real.sqrt ((L.dat ω a).mass p) * Real.sqrt ((L.dat ω a).mass q)) : ℝ) :
          ℂ) : Matrix (Site l) (Site l) ℂ) *ᵥ v) p‖ ^ 2 ≤
        4 * Cw * L.γ * (L.t (j + 1) - L.t j) * ∑ p, ‖v p‖ ^ 2)
    (htr : ∀ ω, ∀ j < τ ω, a ≤ j →
      L.g.stepVarN L.γ (L.k₀ + j) * ∑ y, ∑ p, ∑ q, ‖if p = q then (0 : ℂ) else
        ((B j y ω p q / (Real.sqrt ((L.dat ω a).mass p) * Real.sqrt ((L.dat ω a).mass q)) : ℝ) :
          ℂ)‖ ^ 2 ≤ Mt * (L.t (j + 1) - L.t j)) {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    gridMeasure P (L.A ∩ {ω | ∃ k, a ≤ k ∧ k ≤ b ∧ ¬ ∀ v : Site l → ℂ, ∑ p, ‖((of fun p q =>
        ((∑ j ∈ Finset.Ico a k, if j < τ ω then
          (boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j))) *
            ∑ y, drawAt ω (L.k₀ + j) y * (if p = q then 0 else B j y ω p q /
              (Real.sqrt ((L.dat ω a).mass p) * Real.sqrt ((L.dat ω a).mass q))) else 0 : ℝ) :
                ℂ) : Matrix (Site l) (Site l) ℂ) *ᵥ v) p‖ ^ 2 ≤
          r ^ 2 * ∑ p, ‖v p‖ ^ 2}) ≤
      ENNReal.ofReal (lam ^ 2 * (2 * Mt) * 2 * Real.exp (lam ^ 2 * (8 * Cw * L.γ) * 2 / 2) /
        (Real.cosh (lam * r) - 1)) * gridMeasure P L.A := by
  classical
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      B' = fun i y ω => if L.k₀ + a ≤ i ∧ i - L.k₀ < τ ω then of fun p q => if p = q then 0 else
        ((B (i - L.k₀) y ω p q / (Real.sqrt ((L.dat ω a).mass p) *
          Real.sqrt ((L.dat ω a).mass q)) : ℝ) : ℂ) else 0 := ⟨_, rfl⟩
  have hB'1 : ∀ j y ω, a ≤ j → j < τ ω → B' (L.k₀ + j) y ω = of fun p q => if p = q then 0 else
        ((B j y ω p q / (Real.sqrt ((L.dat ω a).mass p) *
          Real.sqrt ((L.dat ω a).mass q)) : ℝ) : ℂ) := fun j y ω h1 h2 => by
    rw [hB']
    simp only [Nat.add_sub_cancel_left]
    exact ite_eq_left ⟨by omega, h2⟩
  have hB'0 : ∀ i y ω, ¬ (L.k₀ + a ≤ i ∧ i - L.k₀ < τ ω) → B' i y ω = 0 := fun i y ω h => by
    rw [hB']; exact ite_eq_right h
  have hsv : ∀ j, 0 ≤ L.g.stepVarN L.γ j := fun j =>
    (Spatial.empiricalStep_stepVar_le L.g hγ.le j).1
  have hΔ : ∀ j, 0 ≤ L.t (j + 1) - L.t j := fun j =>
    sub_nonneg.2 (chain_time_mono L.g (by omega))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun i => (L.t (i - L.k₀ + 1) - L.t (i - L.k₀)) / 2 :=
    ⟨_, rfl⟩
  have hw0 : ∀ j, 0 ≤ w j := fun j => by rw [hw]; exact div_nonneg (hΔ _) zero_le_two
  have hmeas : ∀ i y, Measurable[gridPast i] (B' i y) := by
    intro i y
    by_cases hi : L.k₀ + a ≤ i
    · obtain ⟨j, rfl⟩ : ∃ j, i = L.k₀ + j := ⟨i - L.k₀, by omega⟩
      have hset : MeasurableSet[gridPast (L.k₀ + j)] {ω | L.k₀ + a ≤ L.k₀ + j ∧
          L.k₀ + j - L.k₀ < τ ω} := by
        have h1 := (hτ j).compl
        refine (congrArg _ ?_).mp h1
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Nat.add_sub_cancel_left]
        exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
      rw [hB']
      refine Measurable.ite hset ?_ measurable_const
      refine @Measurable.of_eval _ _ _ (gridPast (L.k₀ + j)) _ _ fun p =>
        @Measurable.of_eval _ _ _ (gridPast (L.k₀ + j)) _ _ fun q => ?_
      simp only [of_apply, Nat.add_sub_cancel_left]
      by_cases hpq : p = q
      · simp only [ite_eq_left hpq]; exact measurable_const
      · simp only [ite_eq_right hpq]
        have hm : ∀ p, Measurable[gridPast (L.k₀ + j)] fun ω =>
            Real.sqrt ((L.dat ω a).mass p) := fun p =>
          ((hmm a p).mono (gridPast_mono hi) le_rfl).sqrt
        exact Complex.measurable_ofReal.comp ((hBm j y p q).div ((hm p).mul (hm q)))
    · have : B' i y = fun _ => 0 := funext fun ω => hB'0 i y ω fun h => hi h.1
      rw [this]
      exact measurable_const
  have hherm : ∀ i y ω, (B' i y ω)ᴴ = B' i y ω := by
    intro i y ω
    by_cases h : L.k₀ + a ≤ i ∧ i - L.k₀ < τ ω
    · obtain ⟨j, rfl⟩ : ∃ j, i = L.k₀ + j := ⟨i - L.k₀, by omega⟩
      rw [Nat.add_sub_cancel_left] at h
      rw [hB'1 j y ω (by omega) h.2]
      ext p q
      simp only [conjTranspose_apply, of_apply]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq, ite_eq_left hpq.symm, star_zero]
      · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq), Complex.star_def, Complex.conj_ofReal,
          hBs ω j h.2 y q p, mul_comm (Real.sqrt _)]
    · rw [hB'0 i y ω h, conjTranspose_zero]
  have hb : ∀ i ω (v : Site l → ℂ), L.k₀ + a ≤ i →
      L.g.stepVarN L.γ i * ∑ y, ∑ p, ‖(B' i y ω *ᵥ v) p‖ ^ 2 ≤
        8 * Cw * L.γ * w i * ∑ p, ‖v p‖ ^ 2 := by
    intro i ω v hi
    obtain ⟨j, rfl⟩ : ∃ j, i = L.k₀ + j := ⟨i - L.k₀, by omega⟩
    by_cases h : j < τ ω
    · have h1 := hcap ω j h (by omega) v
      simp only [hB'1 j _ ω (by omega) h]
      refine h1.trans (le_of_eq ?_)
      rw [hw]
      simp only [Nat.add_sub_cancel_left]
      ring
    · simp only [hB'0 (L.k₀ + j) _ ω fun h' => h (by omega), zero_mulVec, Pi.zero_apply, norm_zero]
      have := hw0 (L.k₀ + j)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      positivity
  have hH : ∀ i ω, L.k₀ + a ≤ i →
      L.g.stepVarN L.γ i * ∑ y, ∑ p, ∑ q, ‖B' i y ω p q‖ ^ 2 ≤ 2 * Mt * w i := by
    intro i ω hi
    obtain ⟨j, rfl⟩ : ∃ j, i = L.k₀ + j := ⟨i - L.k₀, by omega⟩
    by_cases h : j < τ ω
    · have h1 := htr ω j h (by omega)
      simp only [hB'1 j _ ω (by omega) h, of_apply]
      refine h1.trans (le_of_eq ?_)
      rw [hw]
      simp only [Nat.add_sub_cancel_left]
      ring
    · simp only [hB'0 (L.k₀ + j) _ ω fun h' => h (by omega), Matrix.zero_apply, norm_zero]
      have := hw0 (L.k₀ + j)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      positivity
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun i => if i = 0 then L.k₀ + a else L.k₀ + b := ⟨_, rfl⟩
  have hu0 : u 0 = L.k₀ + a := by rw [hu]; simp
  have hu1 : ∀ i, u (i + 1) = L.k₀ + b := fun i => by rw [hu]; simp
  have hum : Monotone u := monotone_nat_of_le_succ fun i => by
    rw [hu1]
    rcases i with - | i
    · rw [hu0]; omega
    · rw [hu1]
  have hℓ : ∀ i : ℕ, i < 1 → ∑ j ∈ Finset.Ico (u i) (u (i + 1)), w j ≤ 2 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [hu0, hu1, add_comm L.k₀ a, add_comm L.k₀ b, ← Finset.sum_Ico_add']
    have : ∀ j, w (j + L.k₀) = (L.t (j + 1) - L.t j) / 2 := fun j => by
      rw [hw]; simp only [Nat.add_sub_cancel]
    simp only [this]
    rw [← Finset.sum_div, Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
    linarith
  have key := trace_maximal_windows P L.g (x := L.x) hγ B' hmeas 1 u hum
    (by rw [hu1]; exact hbn) (A := L.A) (by rw [hu0]; exact gridPast_mono (by omega) _ hA) w hw0
    (b := 8 * Cw * L.γ) (H := 2 * Mt) (ℓ := 2) (r := r) (lam := lam) (by positivity)
    (by positivity) hr hlam (fun i ω v hi => hb i ω v (hu0 ▸ hi))
    (fun i ω v hi => by simp only [hherm]; exact hb i ω v (hu0 ▸ hi))
    (fun i ω hi => hH i ω (hu0 ▸ hi)) hℓ
  rw [Nat.cast_one, one_mul] at key
  refine (measure_mono ?_).trans key
  rintro ω ⟨hωA, k, hak, hkb, hbad⟩
  refine ⟨hωA, 0, Nat.one_pos, L.k₀ + k, by rw [hu0]; omega, by rw [hu1]; omega, ?_⟩
  rw [hu0]
  have hgs : gaussSum L.g L.γ L.x B' (L.k₀ + a) (L.k₀ + k) ω = of fun p q =>
        ((∑ j ∈ Finset.Ico a k, if j < τ ω then
          (boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j))) *
            ∑ y, drawAt ω (L.k₀ + j) y * (if p = q then 0 else B j y ω p q /
              (Real.sqrt ((L.dat ω a).mass p) * Real.sqrt ((L.dat ω a).mass q))) else 0 : ℝ) :
                ℂ) := by
    unfold gaussSum
    rw [add_comm L.k₀ a, add_comm L.k₀ k, ← Finset.sum_Ico_add]
    ext p q
    rw [of_apply, Matrix.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Ico.1 hj
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    by_cases h : j < τ ω
    · simp only [hB'1 j _ ω hj'.1 h, of_apply, ite_eq_left h]
      by_cases hpq : p = q
      · simp only [ite_eq_left hpq, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]
      · simp only [ite_eq_right hpq]
        push_cast
        rfl
    · simp only [hB'0 (L.k₀ + j) _ ω fun h' => h (by omega), Matrix.zero_apply, ite_eq_right h,
        mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]
  rw [hgs]
  exact hbad


/-- The directional derivative of a real function read as a complex one. -/
private theorem compare_fderiv_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) :
    fderiv ℝ (fun z => ((f z : ℝ) : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := (Complex.ofRealCLM.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
    have h2 : fderiv ℝ (fun z => ((f z : ℝ) : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
      h.fderiv
    rw [h2]
    simp
  · have hc : ¬ DifferentiableAt ℝ (fun z => ((f z : ℝ) : ℂ)) x := fun h => hf (by
      have h1 : DifferentiableAt ℝ (fun z => ((f z : ℝ) : ℂ).re) x :=
        (Complex.reCLM.differentiableAt (x := ((f x : ℝ) : ℂ))).comp x h
      simpa only [Complex.ofReal_re] using h1)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hc]
    simp

/-- The bracket rate and the trace rate of the off-diagonal part of the noise, normalized by the
masses at an earlier node. -/
private theorem compare_window_caps {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    {Cw : ℝ} (j : ℕ) (μ : Site l → ℝ)
    (B : Site l → Matrix (Site l) (Site l) ℝ)
    (hB : ∀ y a b, B y a b = fderiv ℝ (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b)
      (L.st ω j).2 (Pi.single y 1))
    (hW :
      let W : Site l → Matrix (Site l) (Site l) ℂ := fun y => of fun a b =>
        noiseCoef L.γ (fun p' => (((stateData' (L.H0 ω) L.E L.γ p').T0 a b : ℝ) : ℂ))
          ((L.st ω j).2, L.t j) y / ((Real.sqrt (μ a) * Real.sqrt (μ b) : ℝ) : ℂ)
      (∀ f : Site l → ℂ, ∑ y, ∑ a, ‖(W y *ᵥ f) a‖ ^ 2 ≤ Cw * L.γ * ∑ a, ‖f a‖ ^ 2) ∧
        ∑ y, ∑ a, ∑ b, ‖W y a b‖ ^ 2 ≤ Cw * ∑ a, (L.dat ω j).mass a) :
    (∀ v : Site l → ℂ, L.g.stepVarN L.γ (L.k₀ + j) * ∑ y, ∑ p, ‖((of fun p q => if p = q then 0
        else ((B y p q / (Real.sqrt (μ p) * Real.sqrt (μ q)) : ℝ) : ℂ) :
          Matrix (Site l) (Site l) ℂ) *ᵥ v) p‖ ^ 2 ≤
        4 * Cw * L.γ * (L.t (j + 1) - L.t j) * ∑ p, ‖v p‖ ^ 2) ∧
      L.g.stepVarN L.γ (L.k₀ + j) * ∑ y, ∑ p, ∑ q, ‖if p = q then (0 : ℂ) else
        ((B y p q / (Real.sqrt (μ p) * Real.sqrt (μ q)) : ℝ) : ℂ)‖ ^ 2 ≤
        Cw * (∑ a, (L.dat ω j).mass a) * (L.t (j + 1) - L.t j) := by
  classical
  obtain ⟨W, hWd⟩ : ∃ W : Site l → Matrix (Site l) (Site l) ℂ, W = fun y => of fun a b =>
        noiseCoef L.γ (fun p' => (((stateData' (L.H0 ω) L.E L.γ p').T0 a b : ℝ) : ℂ))
          ((L.st ω j).2, L.t j) y / ((Real.sqrt (μ a) * Real.sqrt (μ b) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨hW1, hW2⟩ := hW
  rw [← hWd] at hW1 hW2
  obtain ⟨β, hβ⟩ : ∃ β, β = remVar L.γ (L.t j) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    rw [hβ]; unfold remVar; positivity
  have hΔ : 0 ≤ L.t (j + 1) - L.t j := sub_nonneg.2 (chain_time_mono L.g (by omega))
  have hsv0 := (Spatial.empiricalStep_stepVar_le L.g hγ.le (L.k₀ + j)).1
  have hsv : L.g.stepVarN L.γ (L.k₀ + j) ≤ β * (L.t (j + 1) - L.t j) := by
    rw [hβ]; exact Spatial.stoppedRunSteps_v_le L.g hγ.le (L.k₀ + j)
  -- the entries off the diagonal
  have hLT : ∀ (y a b : Site l), a ≠ b → fderiv ℝ
      (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b) (L.st ω j).2 (Pi.single y 1) =
      -fderiv ℝ (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).T0 a b) (L.st ω j).2
        (Pi.single y 1) := fun y a b hab => by
    have h1 : (fun Z => (stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).Lap a b) =
        fun Z => -(stateData' (L.H0 ω) L.E L.γ (Z, L.t j)).T0 a b := by
      funext Z
      simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply_ne _ hab, of_apply, zero_sub]
    rw [h1, fderiv_fun_neg]
    simp
  have hent : ∀ (y p q : Site l), p ≠ q → W y p q = ((-(Real.sqrt β) : ℝ) : ℂ) *
      ((B y p q / (Real.sqrt (μ p) * Real.sqrt (μ q)) : ℝ) : ℂ) := fun y p q hpq => by
    rw [hWd, hB, hLT y p q hpq]
    simp only [of_apply, noiseCoef, compare_fderiv_ofReal, ← hβ]
    push_cast
    ring
  obtain ⟨X, hX⟩ : ∃ X : Site l → Matrix (Site l) (Site l) ℂ, X = fun y => of fun p q =>
      if p = q then 0 else ((B y p q / (Real.sqrt (μ p) * Real.sqrt (μ q)) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hXW : ∀ y, (of fun p q => if p = q then 0 else W y p q : Matrix (Site l) (Site l) ℂ) =
      ((-(Real.sqrt β) : ℝ) : ℂ) • X y := fun y => by
    ext p q
    simp only [hX, Matrix.smul_apply, of_apply]
    by_cases hpq : p = q
    · rw [ite_eq_left hpq, ite_eq_left hpq, smul_zero]
    · rw [ite_eq_right hpq, ite_eq_right hpq, hent y p q hpq, smul_eq_mul]
  have hn : ∀ z : ℂ, ‖((-(Real.sqrt β) : ℝ) : ℂ) * z‖ ^ 2 = β * ‖z‖ ^ 2 := fun z => by
    rw [norm_mul, mul_pow, Complex.norm_real, norm_neg, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hβ0]
  constructor
  · intro v
    have h1 := compare_offdiag_cap W hW1 v
    simp only [hXW, smul_mulVec, Pi.smul_apply, smul_eq_mul, hn, ← Finset.mul_sum] at h1
    have h2 : 0 ≤ ∑ y, ∑ p, ‖(X y *ᵥ v) p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : L.g.stepVarN L.γ (L.k₀ + j) * ∑ y, ∑ p, ‖(X y *ᵥ v) p‖ ^ 2 ≤
        4 * Cw * L.γ * (L.t (j + 1) - L.t j) * ∑ p, ‖v p‖ ^ 2 := by
      calc _ ≤ β * (L.t (j + 1) - L.t j) * ∑ y, ∑ p, ‖(X y *ᵥ v) p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsv h2
        _ = (L.t (j + 1) - L.t j) * (β * ∑ y, ∑ p, ‖(X y *ᵥ v) p‖ ^ 2) := by ring
        _ ≤ (L.t (j + 1) - L.t j) * (4 * (Cw * L.γ) * ∑ p, ‖v p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hΔ
        _ = _ := by ring
    rw [hX] at h3
    exact h3
  · have h1 : β * ∑ y, ∑ p, ∑ q, ‖X y p q‖ ^ 2 ≤ Cw * ∑ a, (L.dat ω j).mass a := by
      refine le_trans ?_ hW2
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun q _ => ?_
      by_cases hpq : p = q
      · have h0 : X y p q = 0 := by rw [hX]; exact ite_eq_left hpq
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact sq_nonneg _
      · have h0 : X y p q = ((B y p q / (Real.sqrt (μ p) * Real.sqrt (μ q)) : ℝ) : ℂ) := by
          rw [hX]; exact ite_eq_right hpq
        rw [hent y p q hpq, h0, hn]
    have h2 : 0 ≤ ∑ y, ∑ p, ∑ q, ‖X y p q‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : L.g.stepVarN L.γ (L.k₀ + j) * ∑ y, ∑ p, ∑ q, ‖X y p q‖ ^ 2 ≤
        Cw * (∑ a, (L.dat ω j).mass a) * (L.t (j + 1) - L.t j) := by
      calc _ ≤ β * (L.t (j + 1) - L.t j) * ∑ y, ∑ p, ∑ q, ‖X y p q‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsv h2
        _ = (L.t (j + 1) - L.t j) * (β * ∑ y, ∑ p, ∑ q, ‖X y p q‖ ^ 2) := by ring
        _ ≤ (L.t (j + 1) - L.t j) * (Cw * ∑ a, (L.dat ω j).mass a) :=
            mul_le_mul_of_nonneg_left h1 hΔ
        _ = _ := by ring
    rw [hX] at h3
    simpa only [of_apply] using h3

/-- The total mass at a node before `τ` is at most `16|K_V|e^{2C_lab p}`. -/
private theorem compare_total {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {c : LegLow} {gp : GuardPar} {η ε N0 AF D : ℝ} (hε : 0 < ε)
    {L : Leg l n Ωs} {τ : GridSpace (Site l) n Ωs → ℕ} (h : LegRun c gp η ε N0 AF D L τ)
    (ω : GridSpace (Site l) n Ωs) {j : ℕ} (hj : j < τ ω) :
    ∑ a, (L.dat ω j).mass a ≤ 16 * |gp.KV| * Real.exp (2 * c.Clab * L.p) := by
  have hγ := h.adm.grid.1
  have hjT : j ≤ L.nT := hj.le.trans (h.le_nT ω)
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  obtain ⟨-, -, hel⟩ := Leg.sizes hε L h.adm
  have hj1 := (hel 0 j (Nat.zero_le _) hjT)
  have h0 := (hel 0 0 le_rfl (Nat.zero_le _)).2.2.2.1
  have hs := compare_state (h.adm.base.2 ω) hγ (h.alive ω j hj).2.1
  have hm : ∀ a, 0 ≤ (L.dat ω j).mass a := fun a => (hs.1 a).1.le
  have hg := (h.alive ω j hj).2.2.1
  rw [h.gp_eq] at hg
  have hℓj : 0 < Spatial.ellAt L.uSize (L.t j) := hu.trans_le hj1.2.2.2.1
  have hℓ0 : 0 < Spatial.ellAt L.uSize (L.t 0) := hu.trans_le h0
  have h1 := cells_total (κm := 1 / 2) (κp := 2) (by norm_num) hℓj
    (show 0 ≤ |gp.KV| * 2 ^ 2 by positivity) (L.Gs j) (h.adm.cells j hjT) (L.dat ω j).mass
    fun I => compare_cell_cap (κm := 1 / 2) (κp := 2) (L.dat ω j) (by norm_num) hs.2.1
      hg.2.2.2.2.1 hm (L.Gs j) (by rw [compare_ellOf L hγ]; exact h.adm.cells j hjT) I
  refine h1.trans ?_
  have hle : Spatial.ellAt L.uSize (L.t 0) ≤ Spatial.ellAt L.uSize (L.t j) := by
    unfold Spatial.ellAt
    have := chain_time_mono L.g (show L.k₀ + 0 ≤ L.k₀ + j by omega)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by unfold Run.t; linarith)) hu.le
  have hq : (l : ℝ) / Spatial.ellAt L.uSize (L.t j) ≤ l / Spatial.ellAt L.uSize (L.t 0) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg l) hℓ0 hle
  have hq0 : 0 ≤ (l : ℝ) / Spatial.ellAt L.uSize (L.t j) := by positivity
  have hside := h.adm.side
  rw [Real.log_le_iff_le_exp (by linarith)] at hside
  have e1 : (l : ℝ) / (1 / 2 * Spatial.ellAt L.uSize (L.t j)) =
      2 * (l / Spatial.ellAt L.uSize (L.t j)) := by field_simp
  have e2 : Real.exp (2 * c.Clab * L.p) = Real.exp (c.Clab * L.p) ^ 2 := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [e1, e2]
  have h2 : (1 + 2 * ((l : ℝ) / Spatial.ellAt L.uSize (L.t j))) ^ 2 ≤
      (2 * Real.exp (c.Clab * L.p)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc _ ≤ |gp.KV| * 2 ^ 2 * (2 * Real.exp (c.Clab * L.p)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring


/-- §15.4 [sub:continuation-4]: the off-diagonal part of the first primitive against two tests is at
most `C_D√(p/u)‖f‖_c‖h‖_c`, on all intervals of length at most `2 log 2`. -/
private theorem compare_offdiag (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ i ≤ j, L.t j - L.t i ≤ 2 * Real.log 2 ∧ ∃ f h : Site _ → ℝ,
        CD * Real.sqrt (L.p / L.uSize) * Real.sqrt (∑ a, (L.dat ω i).mass a * f a ^ 2) *
            Real.sqrt (∑ a, (L.dat ω i).mass a * h a ^ 2) <
          |∑ a, ∑ b, (if a = b then 0 else
            f a * (∑ m ∈ Finset.Ico i j, L.dLap ω m) a b * h b)| := by
  classical
  obtain ⟨Cw, hCw, HW⟩ := bracket_W gp.q gp.J gp.Ac gp.KV gp.K40 ⟨hgp.1.le, hgp.2.1⟩ hgp.2.2.1
    hgp.2.2.2
  obtain ⟨C, hCd⟩ : ∃ C, C = 8 * Cw + 32 * Cw * |gp.KV| := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCd]; positivity
  have hCw8 : 8 * Cw ≤ C := by
    rw [hCd]; exact le_add_of_nonneg_right (by positivity)
  have hCwK : 32 * Cw * |gp.KV| ≤ C := by
    rw [hCd]; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨K, ε1, hK, hε1, HT⟩ := trace_exponent (C := C) (Ctr := 2 * c.Clab) (D := D) hC
    (mul_nonneg zero_le_two hc.lab) hD
  obtain ⟨Cs, Cr, Cv, u₀, A4, hCs, hCr, hCv, H4⟩ := compare_steps c gp hgp 1 1 zero_le_one
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = max u₀ 1 := ⟨_, rfl⟩
  have hu₁0 : 0 < u₁ := by rw [hu₁]; positivity
  refine ⟨32 * K, by positivity, min ε1 (1 / u₁), by positivity, max A4 0, fun AF hAF => ?_⟩
  obtain ⟨N4, H4⟩ := H4 AF ((le_max_left _ _).trans hAF)
  have hAF0 : 0 ≤ AF := (le_max_right _ _).trans hAF
  refine ⟨N4, fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε1 (1 / u₁) := ⟨_, rfl⟩
  rw [← hε] at h
  have e1 : ε ≤ ε1 := hε ▸ min_le_left _ _
  have e5 : ε ≤ 1 / u₁ := hε ▸ min_le_right _ _
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨hγ, hγ1, -, -, -, -, -, -, -⟩ := id h.adm.grid
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  obtain ⟨hu1, -, -⟩ := Leg.sizes hε0 L h.adm
  have hu2 : u₁ ≤ L.uSize := by
    refine le_trans ?_ hu1
    rwa [le_div_iff₀ hε0, mul_comm, ← le_div_iff₀ hu₁0]
  have hp1 := h.adm.one_le_p
  obtain ⟨Rm, dd, ee, B, ddc, s1, s2, s3, -, -, -, -, -, -, -, s11⟩ :=
    H4 l n Ωs P L τ η ε D h ((hu₁ ▸ le_max_left _ _).trans hu2)
  have hstate := fun ω j (hj : j < τ ω) => compare_state (h.adm.base.2 ω) hγ (h.alive ω j hj).2.1
  have hmono : Monotone L.t := fun a b hab => chain_time_mono L.g (by omega)
  -- the windows
  obtain ⟨a, b, I, hI, hab, hcov⟩ := compare_windows L.t hmono L.nT hp1 h.adm.len fun j hj => by
    have h1 := h.adm.grid.2.2.2.2.2.1
    have h2 := (i9_probeSizes h.adm.grid).1
    exact (Spatial.empiricalStep_step_le_mesh L.g (L.k₀ + j)).trans
      (h1.trans (Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith)))
  obtain ⟨r, hr⟩ : ∃ r, r = K * Real.sqrt (L.p / L.uSize) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = r / (2 * (C / L.uSize)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  obtain ⟨Mt, hMt⟩ : ∃ Mt, Mt = Cw * (16 * |gp.KV| * Real.exp (2 * c.Clab * L.p)) := ⟨_, rfl⟩
  have hMt0 : 0 ≤ Mt := by rw [hMt]; positivity
  have hcaps := fun ω j (hj : j < τ ω) i (hij : i ≤ j) =>
    compare_window_caps L hγ ω j (L.dat ω i).mass (fun y => B j y ω)
      (fun y a b => s2 ω j hj y a b) (HW l (L.H0 ω) L.E L.γ ((L.st ω j).2, L.t j)
        (L.dat ω i).mass (h.adm.base.2 ω) hγ hγ1 (h.alive ω j hj).2.1
        (by have := (h.alive ω j hj).2.2.1; rwa [h.gp_eq] at this)
        fun p => (compare_pair_sixteen (h.pair ω j hj i hij) hη.2 (hmono hij)
          (fun q => ((hstate ω i (lt_of_le_of_lt hij hj)).1 q).1)
          (fun q => ((hstate ω j hj).1 q).1) p).1)
  have hwin := fun ρ => compare_window P L τ B hγ s1
    (fun ω j hj y p q => (congrFun (congrFun ((s3 ω j hj).2.2.1 y).1 q) p))
    h.stop.1 s11 h.adm.meas_A hCw.le hMt0 (hab ρ).1
    ((Nat.add_le_add_left (hab ρ).2.1 _).trans h.adm.nodes) (hab ρ).2.2
    (fun ω j hj haj => (hcaps ω j hj (a ρ) haj).1)
    (fun ω j hj haj => (hcaps ω j hj (a ρ) haj).2.trans (mul_le_mul_of_nonneg_right
      (hMt ▸ mul_le_mul_of_nonneg_left (compare_total hε0 h ω hj) hCw.le)
      (sub_nonneg.2 (hmono (Nat.le_succ j))))) hr0 hlam0
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = lam ^ 2 * (2 * Mt) * 2 *
      Real.exp (lam ^ 2 * (8 * Cw * L.γ) * 2 / 2) / (Real.cosh (lam * r) - 1) := ⟨_, rfl⟩
  rw [← hX] at hwin
  have hcosh : 0 < Real.cosh (lam * r) - 1 := by
    have := Real.one_lt_cosh.2 (mul_pos hlam0 hr0).ne'
    linarith
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hIX : I * X ≤ Real.exp (-(D * L.p)) := by
    have h1 := HT L.uSize L.p hp1
      (h.adm.p_small.trans (mul_le_mul_of_nonneg_right e1 hu.le))
      (h.adm.log_small.trans (mul_le_mul_of_nonneg_right e1 (by linarith)))
    simp only [← hr, ← hlam] at h1
    refine le_trans (mul_le_mul hI ?_ hX0 (by linarith)) h1
    rw [hX]
    have e2 : 2 * Mt ≤ C * Real.exp (2 * c.Clab * L.p) := by
      calc 2 * Mt = 32 * Cw * |gp.KV| * Real.exp (2 * c.Clab * L.p) := by rw [hMt]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCwK (Real.exp_pos _).le
    have e3 : 8 * Cw * L.γ ≤ C / L.uSize := by
      have : C / L.uSize = C * L.γ := by unfold Leg.uSize; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hCw8 hγ.le
    gcongr
  -- the union over the windows
  unfold CondFailP
  refine (measure_mono (t := ⋃ ρ ∈ Finset.range I, L.A ∩ {ω | ∃ k, a ρ ≤ k ∧ k ≤ b ρ ∧
      ¬ ∀ v : Site l → ℂ, ∑ p, ‖((of fun p q =>
        ((∑ j ∈ Finset.Ico (a ρ) k, if j < τ ω then
          (boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j))) *
            ∑ y, drawAt ω (L.k₀ + j) y * (if p = q then 0 else B j y ω p q /
              (Real.sqrt ((L.dat ω (a ρ)).mass p) * Real.sqrt ((L.dat ω (a ρ)).mass q))) else 0
                : ℝ) : ℂ) : Matrix (Site l) (Site l) ℂ) *ᵥ v) p‖ ^ 2 ≤
          r ^ 2 * ∑ p, ‖v p‖ ^ 2}) ?_).trans ?_
  · rintro ω ⟨hωA, -, j, hjτ, -, i, hij, hlen, f, g, hlt⟩
    rcases hij.eq_or_lt with rfl | hij'
    · rw [Finset.Ico_self, Finset.sum_empty] at hlt
      simp only [Matrix.zero_apply, mul_zero, zero_mul, ite_self, Finset.sum_const_zero,
        abs_zero] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    obtain ⟨ρ, hρ, haρ, hbρ, hta⟩ := hcov i j hij (hjτ.trans (h.le_nT ω)) (by linarith)
    refine Set.mem_biUnion (Finset.mem_range.2 hρ) ⟨hωA, ?_⟩
    by_contra hno
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hno
    have hiτ : i < τ ω := lt_of_lt_of_le hij' hjτ
    have hμ := fun p => ((hstate ω (a ρ) (lt_of_le_of_lt haρ hiτ)).1 p).1
    have hci := fun p => ((hstate ω i hiτ).1 p).1
    obtain ⟨F, hF⟩ : ∃ F : ℕ → Matrix (Site l) (Site l) ℂ, F = fun k => of fun p q =>
        ((∑ j ∈ Finset.Ico (a ρ) k, if j < τ ω then
          (boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j))) *
            ∑ y, drawAt ω (L.k₀ + j) y * (if p = q then 0 else B j y ω p q /
              (Real.sqrt ((L.dat ω (a ρ)).mass p) * Real.sqrt ((L.dat ω (a ρ)).mass q))) else 0
                : ℝ) : ℂ) := ⟨_, rfl⟩
    have hFi : ∀ v : Site l → ℂ, ∑ p, ‖(F i *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
      rw [hF]; exact hno i haρ (hij.trans hbρ)
    have hFj : ∀ v : Site l → ℂ, ∑ p, ‖(F j *ᵥ v) p‖ ^ 2 ≤ r ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
      rw [hF]; exact hno j (haρ.trans hij) hbρ
    have hop : ∀ v : Site l → ℂ, ∑ p, ‖((F j - F i) *ᵥ v) p‖ ^ 2 ≤
        (2 * r) ^ 2 * ∑ p, ‖v p‖ ^ 2 := fun v => by
      calc _ ≤ ∑ p, (2 * ‖(F j *ᵥ v) p‖ ^ 2 + 2 * ‖(F i *ᵥ v) p‖ ^ 2) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [sub_mulVec, Pi.sub_apply]
            have h3 := norm_sub_le ((F j *ᵥ v) p) ((F i *ᵥ v) p)
            have h4 := norm_nonneg ((F j *ᵥ v) p - (F i *ᵥ v) p)
            nlinarith [sq_nonneg (‖(F j *ᵥ v) p‖ - ‖(F i *ᵥ v) p‖)]
        _ = 2 * (∑ p, ‖(F j *ᵥ v) p‖ ^ 2) + 2 * ∑ p, ‖(F i *ᵥ v) p‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := by linarith [hFi v, hFj v]
    have hent : ∀ p q, (F j - F i) p q = ((if p = q then 0 else
        (∑ m ∈ Finset.Ico i j, L.dLap ω m) p q / (Real.sqrt ((L.dat ω (a ρ)).mass p) *
          Real.sqrt ((L.dat ω (a ρ)).mass q)) : ℝ) : ℂ) := fun p q => by
      rw [Matrix.sub_apply, hF]
      simp only [of_apply]
      rw [← Complex.ofReal_sub,
        ← Finset.sum_Ico_consecutive _ haρ hij, add_sub_cancel_left, Matrix.sum_apply]
      congr 1
      by_cases hpq : p = q
      · simp only [ite_eq_left hpq, mul_zero, Finset.sum_const_zero, ite_self]
      · simp only [ite_eq_right hpq]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m < τ ω := lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hjτ
        rw [ite_eq_left hm', compare_dLap L ω m (fun y => B m y ω) (s2 ω m hm'),
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_div_assoc, Finset.sum_div]
        simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
    have hfin := compare_offdiag_form (∑ m ∈ Finset.Ico i j, L.dLap ω m) (L.dat ω (a ρ)).mass hμ
      (F j - F i) hent (by positivity) hop f g
    have hle := fun p => (compare_pair_sixteen (h.pair ω i hiτ (a ρ) haρ) hη.2 (hmono haρ) hμ hci
      p).2 hta
    have hsq : ∀ f : Site l → ℝ, Real.sqrt (∑ p, (L.dat ω (a ρ)).mass p * f p ^ 2) ≤
        4 * Real.sqrt (∑ p, (L.dat ω i).mass p * f p ^ 2) := fun f => by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num), Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      norm_num
      exact hle p
    refine absurd (hfin.trans ?_) (not_le.2 hlt)
    calc _ ≤ 2 * r * (4 * Real.sqrt (∑ p, (L.dat ω i).mass p * f p ^ 2)) *
          (4 * Real.sqrt (∑ p, (L.dat ω i).mass p * g p ^ 2)) := by
          gcongr
          · exact hsq f
          · exact hsq g
      _ = _ := by rw [hr]; ring
  · refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun ρ _ => hwin ρ).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg I)]
    gcongr


/-- The masses are nonnegative at every node. -/
private theorem compare_legMass_nonneg {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (hγ : 0 < L.γ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) (a : Site l) : 0 ≤ (L.dat ω i).mass a := by
  have hβ : (L.dat ω i).β = remVar L.γ (L.t i) := rfl
  unfold RespData.mass RespData.h
  rw [compare_dat_m, hβ]
  refine mul_nonneg (div_nonneg ?_ (one_div_pos.2 hγ).le) (sq_nonneg _)
  unfold remVar
  positivity

/-- §15.4 [sub:continuation-4]: the partial sums of the diagonal second-chaos remainders are at most
`N_g^{−11}` at all sites and nodes, outside an event of conditional probability `e^{−Dp}`. -/
private theorem compare_dd_diag {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (τ : GridSpace (Site l) n Ωs → ℕ)
    (hτm : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (hτn : ∀ ω, k₀ + τ ω ≤ n)
    (dd : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hddm : ∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b)
    (hddmean : ∀ j a b, (gridMeasure P)[fun ω => dd j ω a b | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0)
    (ddc : ℕ → ℝ) (hddc : ∀ j ω, ∑ a, ∑ b, |dd j ω a b| ≤ ddc j) {Ng p D : ℝ} (hNg1 : 1 ≤ Ng)
    (hddsum : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ 1 / Ng ^ 24)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k₀] A) (hD : 0 ≤ D)
    (hlN : (l : ℝ) ^ 2 ≤ Ng) (hp : p ≤ pVol l) (hND : 8 * (D + 1) ≤ Ng) :
    CondFailP (gridMeasure P) p A {ω | ∃ a, ∃ k ≤ n, 1 / Ng ^ 11 ≤
      |∑ j ∈ Finset.Ico 0 k, (if j < τ ω then dd j ω a a else 0)|} D := by
  classical
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
    rw [Finset.card_univ]; simp [Site, ZMod.card, sq]
  have hent : ∀ a (M : Matrix (Site l) (Site l) ℝ), ∑ a', ∑ b',
      (Matrix.single a a (1 : ℝ)) a' b' * M a' b' = M a a := fun a M => by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hone := fun a => Spatial.stoppedSteps_azumaW P k₀ τ hτm hτn dd hddm hddmean ddc hddc hNg0
    hddsum A hA 0 n (Matrix.single a a (1 : ℝ)) (fun a' b' => by
      rw [Matrix.single_apply]; split_ifs <;> simp) (θ := 1 / Ng ^ 11) (by positivity)
  simp only [hent] at hone
  unfold CondFailP
  refine (measure_mono (t := ⋃ a ∈ (Finset.univ : Finset (Site l)), A ∩ {ω | ∃ k, 0 ≤ k ∧ k ≤ n ∧
    1 / Ng ^ 11 ≤ |∑ j ∈ Finset.Ico 0 k, (if j < τ ω then dd j ω a a else 0)|}) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun a _ => hone a).trans ?_))
  · rintro ω ⟨hωA, a, k, hk, hlt⟩
    exact Set.mem_biUnion (Finset.mem_univ a) ⟨hωA, k, Nat.zero_le _, hk, hlt⟩
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
    gcongr
    have e1 : -((1 / Ng ^ 11) ^ 2 * Ng ^ 24) / 8 = -(Ng ^ 2 / 8) := by field_simp
    have h1 : Ng ≤ Real.exp (Ng - 1) := by linarith [Real.add_one_le_exp (Ng - 1)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : p ≤ Ng := by
      have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (l : ℝ) ^ 2 by positivity)
      unfold pVol at hp
      linarith
    rw [e1]
    calc (l : ℝ) ^ 2 * (2 * Real.exp (-(Ng ^ 2 / 8))) ≤
          Real.exp (Ng - 1) * (Real.exp 1 * Real.exp (-(Ng ^ 2 / 8))) := by
          gcongr
          exact hlN.trans h1
      _ = Real.exp (Ng - 1 + (1 + -(Ng ^ 2 / 8))) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-(D * p)) := by
          refine Real.exp_le_exp.2 ?_
          have h5 : D * p ≤ D * Ng := mul_le_mul_of_nonneg_left h3 hD
          nlinarith

/-- §15.4 [sub:continuation-4]: at one node inside the guard the diagonal entries of `𝓛` and
`𝓛Γ⁻¹𝓛` are `c_a + O(√γ c_a)` and the one of `ℛ` is `O(√γ c_a)`. -/
private theorem compare_node {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs)
    (hH : RealSym (L.H0 ω)) (hγ : 0 < L.γ) (hγ1 : L.γ ≤ 1) {m : ℕ}
    (hroot : ((L.st ω m).2, L.t m) ∈ rootDomain' (L.H0 ω) L.E L.γ) {J Cs s ci κm κp rsm Cd : ℝ}
    (hJ : (L.dat ω m).J 0 ≤ J) (hJ0 : 0 ≤ J) (hCs : 0 ≤ Cs) (hsγ : Real.sqrt L.γ ≤ s)
    (hci : 0 ≤ ci) {a : Site l} (hc : (L.dat ω m).mass a ≤ 3 * ci)
    {Rm : Matrix (Site l) (Site l) ℝ}
    (hR : Spatial.DriftBounds (L.track ω) L.uSize κm κp (Cs * Real.sqrt L.γ) rsm Cd Rm m) :
    |((L.track ω).dat m).Lap a a - (L.dat ω m).mass a| ≤
        3 * (2 * Real.sqrt J + J + Cs) * s * ci ∧
      |(((L.track ω).dat m).Lap * ((L.track ω).dat m).Ginv * ((L.track ω).dat m).Lap) a a -
          (L.dat ω m).mass a| ≤ 3 * (2 * Real.sqrt J + J + Cs) * s * ci ∧
      |Rm a a| ≤ 3 * (2 * Real.sqrt J + J + Cs) * s * ci := by
  obtain ⟨h1, -, -, h4, h5⟩ := compare_state hH hγ hroot
  have hγs : L.γ ≤ Real.sqrt L.γ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hsγ
  have hz0 : 0 ≤ (L.dat ω m).mass a := (h1 a).1.le
  have hJs : 2 * Real.sqrt (J * L.γ) + J * L.γ ≤ (2 * Real.sqrt J + J) * s := by
    rw [Real.sqrt_mul hJ0]
    have h1 : Real.sqrt J * Real.sqrt L.γ ≤ Real.sqrt J * s :=
      mul_le_mul_of_nonneg_left hsγ (Real.sqrt_nonneg _)
    have h2 : J * L.γ ≤ J * s := mul_le_mul_of_nonneg_left (hγs.trans hsγ) hJ0
    linarith
  have hJ1 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg _
  have hsc : 0 ≤ s * ci := mul_nonneg hs0 hci
  have k1 : (2 * Real.sqrt (J * L.γ) + J * L.γ) * (L.dat ω m).mass a ≤
      3 * (2 * Real.sqrt J + J + Cs) * s * ci := by
    calc _ ≤ (2 * Real.sqrt J + J) * s * (3 * ci) := by gcongr
      _ = 3 * (2 * Real.sqrt J + J) * (s * ci) := by ring
      _ ≤ 3 * (2 * Real.sqrt J + J + Cs) * (s * ci) :=
          mul_le_mul_of_nonneg_right (by linarith) hsc
      _ = _ := by ring
  have k2 : Cs * Real.sqrt L.γ * (L.dat ω m).mass a ≤
      3 * (2 * Real.sqrt J + J + Cs) * s * ci := by
    calc _ ≤ Cs * s * (3 * ci) := by gcongr
      _ = 3 * Cs * (s * ci) := by ring
      _ ≤ 3 * (2 * Real.sqrt J + J + Cs) * (s * ci) :=
          mul_le_mul_of_nonneg_right (by linarith) hsc
      _ = _ := by ring
  have hJa : ∑ b, (L.dat ω m).mass b * (L.dat ω m).D a b ^ 2 ≤ J := by
    have h6 := (le_ciSup (f := fun a => ∑ b, (L.dat ω m).mass b * (L.dat ω m).rho a b ^ (2 * 0) *
      (L.dat ω m).D a b ^ 2) (Set.finite_range _).bddAbove a).trans hJ
    simpa only [mul_zero, pow_zero, mul_one] using h6
  have h7 := compare_site (Spatial.SpatialData.ofResp (L.dat ω m)) (γ := L.γ) (J := J)
    (fun b => (h1 b).1) h4 h5 a (h1 a).2 hJa
  refine ⟨?_, ?_, ?_⟩
  · rw [compare_track_dat]; exact h7.1.trans k1
  · rw [compare_track_dat]; exact h7.2.trans k1
  · have h8 := hR.2.2.1 a
    rw [compare_track_c] at h8
    have h9 := Finset.single_le_sum (f := fun b => (1 + Spatial.SpatialData.rho
      (Spatial.ellAt L.uSize ((L.track ω).s m)) a b) ^ 6 * |Rm a b|)
      (fun b _ => mul_nonneg (Even.pow_nonneg (by decide) _) (abs_nonneg _)) (Finset.mem_univ a)
    have h10 : Spatial.SpatialData.rho (Spatial.ellAt L.uSize ((L.track ω).s m)) a a = 0 := by
      simp [Spatial.SpatialData.rho, torusDist, cyclicDist]
    simp only [h10, add_zero, one_pow, one_mul] at h9
    exact (h9.trans h8).trans k2

/-- One step of the diagonal noise is negligible against the masses. -/
private theorem compare_step_num {x l Cv γ ck ci Δ Ng s : ℝ} (hx : x ^ 2 ≤ Ng) (hl : l ^ 2 ≤ Ng)
    (hN : 1 ≤ Ng) (hCv : 6 * Cv ≤ Ng) (hCv0 : 0 ≤ Cv) (hγ : 0 ≤ γ)
    (hs : Real.sqrt γ ≤ s) (hck : 0 ≤ ck) (hc : ck ≤ 3 * ci) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ 1 / Ng ^ 36) (hci : 1 / Ng ^ 8 ≤ ci) :
    x * l * Real.sqrt (2 * (Cv * γ) * ck * Δ) ≤ s * ci := by
  have hN0 : 0 < Ng := by linarith
  have hci0 : 0 ≤ ci := (by positivity : (0 : ℝ) ≤ 1 / Ng ^ 8).trans hci
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hci0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ]
  calc _ ≤ Ng * Ng * (2 * (Cv * γ) * (3 * ci) * (1 / Ng ^ 36)) := by gcongr
    _ = γ * ci * (6 * Cv * (1 / Ng ^ 34)) := by field_simp; ring
    _ ≤ γ * ci * (Ng * (1 / Ng ^ 34)) := by gcongr
    _ = γ * ci * (1 / Ng ^ 33) := by field_simp
    _ ≤ γ * ci * (1 / Ng ^ 8) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
        (by positivity) (pow_le_pow_right₀ hN (by norm_num))) (by positivity)
    _ ≤ γ * ci * ci := by gcongr
    _ = _ := by ring

/-- The diagonal sums of the remainders `e_m` from their total size. -/
private theorem compare_ee_diag {l : ℕ} [NeZero l] (ee : ℕ → Matrix (Site l) (Site l) ℝ)
    {Ng : ℝ} (hN : 1 ≤ Ng) {T : ℕ}
    (hee : ∑ j ∈ Finset.range T, ∑ a, ∑ b, |ee j a b| ≤ 1 / Ng ^ 14) (a : Site l) {i k : ℕ}
    (hk : k ≤ T) : |∑ m ∈ Finset.Ico i k, ee m a a| ≤ 2 * (1 / Ng ^ 11) := by
  have h1 : |∑ m ∈ Finset.Ico i k, ee m a a| ≤ 1 / Ng ^ 14 := by
    refine le_trans ?_ hee
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm => ?_) fun m _ _ => ?_)
    · exact (Finset.single_le_sum (f := fun b => |ee m a b|) (fun b _ => abs_nonneg _)
        (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun a' => ∑ b, |ee m a' b|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    · have := Finset.mem_Ico.1 hm
      exact Finset.mem_range.2 (by omega)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 1 / Ng ^ 14 ≤ 1 / Ng ^ 11 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN (by norm_num))
  have h3 : 0 < 1 / Ng ^ 11 := by positivity
  linarith

/-- The remainders and the mesh are negligible against `s·c`, `s ≥ 1/N_g`, `c ≥ N_g^{−8}`. -/
private theorem compare_rem_num {Ng s ci : ℝ} (hN : 8 ≤ Ng) (hs : 1 / Ng ≤ s)
    (hci : 1 / Ng ^ 8 ≤ ci) :
    2 * (2 * (1 / Ng ^ 11)) ≤ s * ci ∧ 2 * (1 / Ng ^ 36) * ci ≤ 2 * s * ci := by
  have hN0 : 0 < Ng := by linarith
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / Ng).trans hs
  have hci0 : 0 ≤ ci := (by positivity : (0 : ℝ) ≤ 1 / Ng ^ 8).trans hci
  have h36 : 1 / Ng ^ 36 ≤ 1 / Ng :=
    one_div_le_one_div_of_le hN0 (le_self_pow₀ (by linarith) (by norm_num))
  constructor
  · calc 2 * (2 * (1 / Ng ^ 11)) = 4 * (1 / Ng ^ 11) := by ring
      _ ≤ Ng ^ 2 * (1 / Ng ^ 11) := by gcongr; nlinarith
      _ = 1 / Ng * (1 / Ng ^ 8) := by field_simp
      _ ≤ s * ci := mul_le_mul hs hci (by positivity) hs0
  · have := h36.trans hs
    gcongr

/-- The sum of the bounds of the diagonal. -/
private theorem compare_total_num {X Y C2 K s ci δ ζ : ℝ}
    (h1 : X ≤ (4 * (6 * (C2 * s)) + 6 * (K * s) + 2 * δ) * ci + 2 * ζ) (h2 : Y ≤ s * ci)
    (h3 : 2 * ζ ≤ s * ci) (h4 : 2 * δ * ci ≤ 2 * s * ci) :
    X + Y ≤ (24 * C2 + 6 * K + 4) * s * ci := by
  linarith

/-- §15.4 [sub:continuation-4]: the diagonal entries of the first primitive are at most
`C_D√(p/u)c_a`, on all intervals of length at most `2 log 2`. -/
private theorem compare_diag (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ i ≤ j, L.t j - L.t i ≤ 2 * Real.log 2 ∧ ∃ a,
        CD * Real.sqrt (L.p / L.uSize) * (L.dat ω i).mass a <
          |(∑ m ∈ Finset.Ico i j, L.dLap ω m) a a| := by
  classical
  have hD3 : 0 < D + 3 := by linarith
  obtain ⟨C2, hC2, ε2, hε2, A2, H2⟩ := leg_pair c hc gp hgp η (D + 3) hD3
  obtain ⟨Cs, Cr, Cv, u₀, A4, hCs, hCr, hCv, H4⟩ := compare_steps c gp hgp 1 1 zero_le_one
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = max u₀ 1 := ⟨_, rfl⟩
  have hu₁0 : 0 < u₁ := by rw [hu₁]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (3 * C2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hJ0 : 0 ≤ gp.J := by linarith [hgp.2.2.1]
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * (2 * Real.sqrt gp.J + gp.J + Cs) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨24 * C2 + 6 * K + 4, by positivity, min ε2 (min (w ^ 2) (1 / u₁)), by positivity,
    max (max A2 A4) (D + 3), fun AF hAF => ?_⟩
  have a2 : A2 ≤ AF := ((le_max_left _ _).trans (le_max_left _ _)).trans hAF
  have a4 : A4 ≤ AF := ((le_max_right _ _).trans (le_max_left _ _)).trans hAF
  have a5 : D + 3 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨N2, H2⟩ := H2 AF a2
  obtain ⟨N4, H4⟩ := H4 AF a4
  refine ⟨max (max N2 N4) (max (6 * Cv) (8 * (D + 3 + 1))), fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε2 (min (w ^ 2) (1 / u₁)) := ⟨_, rfl⟩
  rw [← hε] at h
  have e2 : ε ≤ ε2 := hε ▸ min_le_left _ _
  have e4 : ε ≤ w ^ 2 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e5 : ε ≤ 1 / u₁ := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := by rw [hε]; positivity
  have b2 := H2 l n Ωs P L τ
    (compare_run_change e2 ((le_max_left _ _).trans (le_max_left _ _)) (by linarith) h) trivial
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, -, hxN⟩ := id h.adm.grid
  obtain ⟨hNg1, -, -⟩ := i9_probeSizes h.adm.grid
  have hNg0 : 0 < L.Ng := by linarith
  have hNv : 6 * Cv ≤ L.Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hND : 8 * (D + 3 + 1) ≤ L.Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  obtain ⟨hu1, -, -⟩ := Leg.sizes hε0 L h.adm
  have hu2 : u₁ ≤ L.uSize := by
    refine le_trans ?_ hu1
    rwa [le_div_iff₀ hε0, mul_comm, ← le_div_iff₀ hu₁0]
  have hp1 := h.adm.one_le_p
  obtain ⟨Rm, dd, ee, B, ddc, -, s2, s3, -, s5, s6, s7, s8, s9, s10, -⟩ :=
    H4 l n Ωs P L τ η ε D (compare_run_change le_rfl
      ((le_max_right _ _).trans (le_max_left _ _)) (by linarith) h)
      ((hu₁ ▸ le_max_left _ _).trans hu2)
  have hrp : ∀ k : ℕ, L.Ng ^ (-(k : ℝ)) = 1 / L.Ng ^ k := fun k => by
    rw [Real.rpow_neg hNg0.le, Real.rpow_natCast, one_div]
  have r24 : L.Ng ^ (-24 : ℝ) = 1 / L.Ng ^ 24 := by exact_mod_cast hrp 24
  have r14 : L.Ng ^ (-14 : ℝ) = 1 / L.Ng ^ 14 := by exact_mod_cast hrp 14
  have r8 : L.Ng ^ (-8 : ℝ) = 1 / L.Ng ^ 8 := by exact_mod_cast hrp 8
  have r36 : L.Ng ^ (-36 : ℝ) = 1 / L.Ng ^ 36 := by exact_mod_cast hrp 36
  have hτn := h.stop.2
  have hdd := compare_dd_diag P L.k₀ τ h.stop.1 hτn dd s5 s6 ddc s7 hNg1 (r24 ▸ s8) L.A h.adm.meas_A
    (p := L.p) hD3.le hlN h.adm.p_le hND
  have hstate := fun ω j (hj : j < τ ω) => compare_state (h.adm.base.2 ω) hγ (h.alive ω j hj).2.1
  have hmono : Monotone L.t := fun a b hab => chain_time_mono L.g (by omega)
  have hstep : ∀ j, L.t (j + 1) - L.t j ≤ 1 / L.Ng ^ 36 := fun j =>
    ((Spatial.empiricalStep_step_le_mesh L.g (L.k₀ + j)).trans hmesh).trans
      ((Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)).trans r36.le)
  -- the common size
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (L.p / L.uSize) := ⟨_, rfl⟩
  have hsγ : Real.sqrt L.γ ≤ s := by
    rw [hs]
    refine Real.sqrt_le_sqrt ?_
    have : L.p / L.uSize = L.p * L.γ := by unfold Leg.uSize; field_simp
    rw [this]
    nlinarith
  have hγs : L.γ ≤ Real.sqrt L.γ := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hNγ : 1 / L.Ng ≤ L.γ := by
    rw [one_div_le hNg0 hγ]
    exact hγl.trans hlN
  have hNs : 1 / L.Ng ≤ s := hNγ.trans (hγs.trans hsγ)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsw : s ≤ w := by
    rw [hs, Real.sqrt_le_left hw0.le, div_le_iff₀ hu]
    exact h.adm.p_small.trans (mul_le_mul_of_nonneg_right e4 hu.le)
  have hC2s : 3 * (C2 * s) ≤ 1 := by
    calc 3 * (C2 * s) ≤ 3 * (C2 * w) := by gcongr
      _ = 1 := by rw [hw]; field_simp
  refine compare_union (gridMeasure P) hp1 b2 b2 b2 hdd fun ω hωA hω => ?_
  obtain ⟨hωH, j, hjτ, halive, i, hij, hlen, a, hlt⟩ := hω
  by_contra hno
  push Not at hno
  obtain ⟨n1, -, -, n4⟩ := hno
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at n4
  rw [← hs] at hlt
  rcases hij.eq_or_lt with rfl | hij'
  · have h0 : 0 ≤ (24 * C2 + 6 * K + 4) * s * (L.dat ω i).mass a := by
      have hm := compare_legMass_nonneg L hγ ω i a
      positivity
    rw [Finset.Ico_self, Finset.sum_empty, Matrix.zero_apply, abs_zero] at hlt
    exact absurd hlt (not_lt.2 h0)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hik : i ≤ k := by omega
  have hkτ : k < τ ω := by omega
  have hiτ : i < τ ω := by omega
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlk : L.t k - L.t i ≤ 2 := by
    have := hmono (Nat.le_succ k)
    linarith
  obtain ⟨ci, hci⟩ : ∃ ci, ci = (L.dat ω i).mass a := ⟨_, rfl⟩
  have hci0 : 0 < ci := hci ▸ ((hstate ω i hiτ).1 a).1
  have hci8 : 1 / L.Ng ^ 8 ≤ ci := by rw [hci, ← r8]; exact s10 ω i hiτ a
  have hcm : ∀ m, i ≤ m → m ≤ k →
      |(L.dat ω m).mass a - ci * Real.exp (-(L.t m - L.t i))| ≤ 6 * (C2 * s) * ci := by
    intro m him hmk
    rw [hci]
    refine compare_pair_exp ?_ (by positivity) hC2s (hmono him)
      (by linarith [hmono hmk]) (fun b => ((hstate ω i hiτ).1 b).1)
      (fun b => ((hstate ω m (by omega)).1 b).1) a
    by_contra hcon
    refine n1 ⟨hωH, m, by omega, compare_alive L.toRun ω (show m ≤ k + 1 by omega) halive,
      i, him, hs ▸ hcon⟩
  have hc2 : ∀ m, i ≤ m → m ≤ k → (L.dat ω m).mass a ≤ 3 * ci := fun m him hmk => by
    have h1 := (abs_le.1 (hcm m him hmk)).2
    have h2 : Real.exp (-(L.t m - L.t i)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [hmono him])
    have h3 : ci * Real.exp (-(L.t m - L.t i)) ≤ ci * 1 := mul_le_mul_of_nonneg_left h2 hci0.le
    have h4 : 6 * (C2 * s) * ci ≤ 2 * ci := mul_le_mul_of_nonneg_right (by linarith) hci0.le
    linarith
  -- the bounds at one node
  have hnode : ∀ m, i ≤ m → m ≤ k →
      |((L.track ω).dat m).Lap a a - (L.dat ω m).mass a| ≤ K * s * ci ∧
        |(((L.track ω).dat m).Lap * ((L.track ω).dat m).Ginv * ((L.track ω).dat m).Lap) a a -
          (L.dat ω m).mass a| ≤ K * s * ci ∧ |Rm m ω a a| ≤ K * s * ci := fun m him hmk => by
    have hmτ : m < τ ω := by omega
    have hg := (h.alive ω m hmτ).2.2.1.2.1
    rw [h.gp_eq] at hg
    exact hK ▸ compare_node L ω (h.adm.base.2 ω) hγ hγ1 (h.alive ω m hmτ).2.1 hg hJ0 hCs.le hsγ
      hci0.le (hc2 m him hmk) (s3 ω m hmτ).2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, N = fun m => L.dLap ω m a a := ⟨_, rfl⟩
  have heq : ∀ m, i ≤ m → m < k →
      ((L.track ω).dat (m + 1)).Lap a a - ((L.track ω).dat m).Lap a a +
        (L.t (m + 1) - L.t m) * (((L.track ω).dat m).Lap * ((L.track ω).dat m).Ginv *
          ((L.track ω).dat m).Lap) a a =
      (L.t (m + 1) - L.t m) * Rm m ω a a + N m + dd m ω a a + ee m ω a a := by
    intro m him hmk
    have hmτ : m < τ ω := by omega
    have h1 := (s3 ω m hmτ).1
    unfold Spatial.StepDecomp at h1
    have h2 := congrFun (congrFun h1 a) a
    rw [← compare_dLap L ω m (fun y => B m y ω) (s2 ω m hmτ)] at h2
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      compare_track_s, compare_track_pre] at h2
    rw [compare_track_dat L ω (m + 1), hN]
    exact h2
  have h11 : 0 < 1 / L.Ng ^ 11 := by positivity
  have hddS : |∑ m ∈ Finset.Ico i k, dd m ω a a| ≤ 2 * (1 / L.Ng ^ 11) := by
    have hkn : k ≤ n := by have := hτn ω; omega
    have h1 := n4 a k hkn
    have h2 := n4 a i (hik.trans hkn)
    have h3 := Finset.sum_Ico_consecutive (fun j => if j < τ ω then dd j ω a a else 0)
      (Nat.zero_le i) hik
    have h4 : ∑ m ∈ Finset.Ico i k, (if m < τ ω then dd m ω a a else 0) =
        ∑ m ∈ Finset.Ico i k, dd m ω a a :=
      Finset.sum_congr rfl fun m hm => ite_eq_left (by have := Finset.mem_Ico.1 hm; omega)
    rw [h4] at h3
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have heeS := compare_ee_diag (fun m => ee m ω) hNg1 (r14 ▸ s9 ω) a (i := i) hkτ.le
  have hN2 : 8 ≤ L.Ng := by linarith
  have h36 : 1 / L.Ng ^ 36 ≤ 1 / L.Ng :=
    one_div_le_one_div_of_le hNg0 (le_self_pow₀ hNg1 (by norm_num))
  have h36' : 1 / L.Ng ^ 36 ≤ 1 := h36.trans (by rw [div_le_one hNg0]; exact hNg1)
  have hmain := compare_diag_scalar L.t (fun m => (L.dat ω m).mass a)
    (fun m => ((L.track ω).dat m).Lap a a)
    (fun m => (((L.track ω).dat m).Lap * ((L.track ω).dat m).Ginv * ((L.track ω).dat m).Lap) a a)
    (fun m => Rm m ω a a) N (fun m => dd m ω a a) (fun m => ee m ω a a) hmono h36'
    (κ := K * s) (θ := 6 * (C2 * s)) (by positivity) (by positivity) (by positivity) hik
    (hci ▸ hci0.le) hlk (fun m _ _ => hstep m) (by simpa only [← hci] using hcm)
    (by simpa only [← hci] using fun m h1 h2 => (hnode m h1 h2).1)
    (by simpa only [← hci] using fun m h1 h2 => (hnode m h1 (le_of_lt h2)).2.1)
    (by simpa only [← hci] using fun m h1 h2 => (hnode m h1 (le_of_lt h2)).2.2) heq hddS heeS
  simp only [← hci] at hmain
  -- the last step
  have hlast : |N k| ≤ s * ci := by
    have hsk := hstate ω k hkτ
    have h1 := compare_one_step L.g (L.track ω) (Rm k ω) (fun y => B k y ω) k
      (by linarith : (0 : ℝ) ≤ L.x) (v := Cv * L.γ) (by positivity)
      (Spatial.empiricalStep_stepVar_le L.g hγ.le (L.k₀ + k)).1
      (by rw [compare_track_s, compare_track_s]; exact sub_nonneg.2 (hmono (Nat.le_succ k)))
      (compare_legMarkov L hγ ω (h.adm.base.2 ω) (h.alive ω k hkτ).2.1).1 (s3 ω k hkτ).2 ω a
    rw [compare_track_s, compare_track_s, compare_track_c] at h1
    have h2 : N k = boxInd L.x (drawAt ω (L.k₀ + k)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + k)) *
        ∑ y, drawAt ω (L.k₀ + k) y * B k y ω a a := by
      rw [hN]
      simp only [compare_dLap L ω k (fun y => B k y ω) (s2 ω k hkτ), Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
    rw [h2]
    refine h1.trans ?_
    exact compare_step_num hxN hlN hNg1 hNv (by linarith) hγ.le hsγ
      ((hsk.1 a).1.le) (hc2 k hik le_rfl) (sub_nonneg.2 (hmono (Nat.le_succ k))) (hstep k) hci8
  have hrem := compare_rem_num hN2 hNs hci8
  refine absurd ?_ (not_le.2 hlt)
  have hsplit : (∑ m ∈ Finset.Ico i (k + 1), L.dLap ω m) a a =
      (∑ m ∈ Finset.Ico i k, N m) + N k := by
    rw [Matrix.sum_apply, Finset.sum_Ico_succ_top hik, hN]
  rw [hsplit, ← hci]
  exact (abs_add_le _ _).trans (compare_total_num hmain hlast hrem.1 hrem.2)

/-- §15.4 [sub:continuation-4], the first primitive: on windows of length at most `2 log 2` the
primitive of `d𝒩`, normalized by the masses at the start of the window, has norm at most
`C_D√(p/u)`; the trace of the bracket replaces the number of sites. -/
theorem leg_primitive (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ∃ i ≤ j, L.t j - L.t i ≤ 2 * Real.log 2 ∧ ∃ f h,
        CD * Real.sqrt (L.p / L.uSize) * Real.sqrt (∑ a, (L.dat ω i).mass a * f a ^ 2) *
            Real.sqrt (∑ a, (L.dat ω i).mass a * h a ^ 2) <
          |f ⬝ᵥ ((∑ m ∈ Finset.Ico i j, L.dLap ω m) *ᵥ h)| := by
  classical
  have hD3 : 0 < D + 3 := by linarith
  obtain ⟨C1, hC1, ε1, hε1, A1, H1⟩ := compare_offdiag c hc gp hgp η (D + 3) hη hD3
  obtain ⟨C2, hC2, ε2, hε2, A2, H2⟩ := compare_diag c hc gp hgp η (D + 3) hD3
  refine ⟨C1 + C2, by positivity, min ε1 ε2, by positivity, max (max A1 A2) (D + 3),
    fun AF hAF => ?_⟩
  have a5 : D + 3 ≤ AF := (le_max_right _ _).trans hAF
  obtain ⟨N1, H1⟩ := H1 AF (((le_max_left _ _).trans (le_max_left _ _)).trans hAF)
  obtain ⟨N2, H2⟩ := H2 AF (((le_max_right _ _).trans (le_max_left _ _)).trans hAF)
  refine ⟨max N1 N2, fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  have b1 := H1 l n Ωs P L τ
    (compare_run_change (min_le_left _ _) (le_max_left _ _) (by linarith) h) trivial
  have b2 := H2 l n Ωs P L τ
    (compare_run_change (min_le_right _ _) (le_max_right _ _) (by linarith) h) trivial
  refine compare_union (gridMeasure P) h.adm.one_le_p b1 b2 b1 b2 fun ω hωA hω => ?_
  obtain ⟨hωH, j, hjτ, halive, i, hij, hlen, f, g, hlt⟩ := hω
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, -, -⟩ := hno
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.Ico i j, L.dLap ω m := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (L.p / L.uSize) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  obtain ⟨c', hc'⟩ : ∃ c', c' = (L.dat ω i).mass := ⟨_, rfl⟩
  have hoff : |∑ a, ∑ b, (if a = b then 0 else f a * S a b * g b)| ≤
      C1 * s * Real.sqrt (∑ a, c' a * f a ^ 2) * Real.sqrt (∑ a, c' a * g a ^ 2) := by
    by_contra hcon
    push Not at hcon
    rw [hS, hs, hc'] at hcon
    exact n1 ⟨hωH, j, hjτ, halive, i, hij, hlen, f, g, hcon⟩
  have hdiag : ∀ a, |S a a| ≤ C2 * s * c' a := fun a => by
    by_contra hcon
    push Not at hcon
    rw [hS, hs, hc'] at hcon
    exact n2 ⟨hωH, j, hjτ, halive, i, hij, hlen, a, hcon⟩
  have hc0 : ∀ a, 0 ≤ c' a := hc' ▸ compare_legMass_nonneg L h.adm.grid.1 ω i
  have hcs : ∑ a, c' a * |f a| * |g a| ≤
      Real.sqrt (∑ a, c' a * f a ^ 2) * Real.sqrt (∑ a, c' a * g a ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => mul_nonneg (hc0 a) (sq_nonneg _))]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt (c' a) * |f a|) fun a => Real.sqrt (c' a) * |g a|
    simp only [mul_pow, sq_abs, Real.sq_sqrt (hc0 _)] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Real.mul_self_sqrt (hc0 a)
    calc c' a * |f a| * |g a| = (Real.sqrt (c' a) * Real.sqrt (c' a)) * |f a| * |g a| := by
          rw [this]
      _ = _ := by ring
  have hdg : |∑ a, f a * S a a * g a| ≤
      C2 * s * (Real.sqrt (∑ a, c' a * f a ^ 2) * Real.sqrt (∑ a, c' a * g a ^ 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs (by positivity))
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_mul]
    calc |f a| * |S a a| * |g a| ≤ |f a| * (C2 * s * c' a) * |g a| := by
          gcongr; exact hdiag a
      _ = _ := by ring
  have hsplit : f ⬝ᵥ (S *ᵥ g) = (∑ a, ∑ b, (if a = b then 0 else f a * S a b * g b)) +
      ∑ a, f a * S a a * g a := by
    rw [← Finset.sum_add_distrib]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase (a := a) _
      (fun b => if a = b then 0 else f a * S a b * g b) (Finset.mem_univ a), ite_eq_left rfl]
    have : ∑ b ∈ Finset.univ.erase a, f a * (S a b * g b) =
        ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else f a * S a b * g b) :=
      Finset.sum_congr rfl fun b hb => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hb).symm, mul_assoc]
    rw [this]
    ring
  rw [← hS, ← hs, ← hc', hsplit] at hlt
  refine absurd ((abs_add_le _ _).trans (add_le_add hoff hdg)) (not_le.2 (lt_of_eq_of_lt ?_ hlt))
  ring

end Primitive

/-- The pairs of masses up to the node `j` at a tolerance `e ≤ 1/4` give the mass drift of the path
up to `j`. -/
private theorem compare_drift {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) {e : ℝ}
    (he : e ≤ 1 / 4) {j : ℕ}
    (hp : ∀ w ≤ j, ∀ i ≤ w, MassPair (L.dat ω i) (L.dat ω w) (L.t i) (L.t w) e) :
    (L.track ω).MassDrift (1 / 4) j := by
  intro v w hvw hwj _ a
  have h1 := hp w hwj v hvw.le a
  have h2 : L.t v ≤ L.t w := chain_time_mono L.g (by omega)
  rw [compare_track_pre, compare_track_dat, compare_track_s, compare_track_s]
  simp only [Spatial.SpatialData.ofResp]
  exact h1.trans (mul_le_mul_of_nonneg_right he (by linarith))

/-- `C(√(vp) + r_row√p + r_sm p)` with `v = C_v/u`, `r_row = C_s/√u`, `r_sm = C_r/u` is at most
`C(√C_v + C_s + C_r)(√(p/u) + p/u)`. -/
private theorem compare_rates {C Cv Cs Cr γ p : ℝ} (hC : 0 ≤ C) (hCv : 0 ≤ Cv) (hCs : 0 ≤ Cs)
    (hCr : 0 ≤ Cr) (hγ : 0 < γ) (hp : 0 ≤ p) :
    C * (Real.sqrt (Cv * γ * p) + Cs * Real.sqrt γ * Real.sqrt p + Cr * γ * p) ≤
      C * (Real.sqrt Cv + Cs + Cr) * (Real.sqrt (p / (1 / γ)) + p / (1 / γ)) := by
  have e1 : p / (1 / γ) = γ * p := by field_simp
  have e2 : Real.sqrt (Cv * γ * p) = Real.sqrt Cv * Real.sqrt (γ * p) := by
    rw [mul_assoc, Real.sqrt_mul hCv]
  have e3 : Real.sqrt γ * Real.sqrt p = Real.sqrt (γ * p) := (Real.sqrt_mul hγ.le p).symm
  rw [e1, e2, mul_assoc Cs, e3, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 := Real.sqrt_nonneg (γ * p)
  have h2 := Real.sqrt_nonneg Cv
  have h3 : 0 ≤ γ * p := by positivity
  nlinarith [mul_nonneg h2 h3, mul_nonneg hCs h3, mul_nonneg hCr h1]

/-- (15.8) [eq:F4]: `|∫f^t(d𝒩 + ℛdv)g| ≤ C_D(√(p/u) + p/u)√(A_s(f)A_s(g))` for all paths of finite
action and every reached endpoint. -/
theorem leg_compare (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) :
    ∃ CD : ℝ, 0 < CD ∧ LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      0 < j ∧ ∃ f h, (L.track ω).Admissible j f ∧ (L.track ω).Admissible j h ∧
        CD * (Real.sqrt (L.p / L.uSize) + L.p / L.uSize) *
            Real.sqrt ((L.track ω).action j f * (L.track ω).action j h) <
          |(L.track ω).gridMart j f h| := by
  classical
  have hD3 : 0 < D + 3 := by linarith
  obtain ⟨hmlo, hmhi, hκm₀, hκm₁, hκp₀⟩ := compare_basic_const c hc
  obtain ⟨κm, hκm⟩ : ∃ κm, κm = kapW c.κm := ⟨_, rfl⟩
  obtain ⟨κp, hκp⟩ : ∃ κp, κp = kapE c.κp := ⟨_, rfl⟩
  have hκm₂ : κm ≤ c.κm := hκm ▸ min_le_left _ _
  have hκp₂ : c.κp ≤ κp := hκp ▸ le_max_left _ _
  obtain ⟨ε1, hε1, A1, H1⟩ := compare_basic c hc gp hgp η (D + 3) hη hD3
  obtain ⟨C2, hC2, ε2, hε2, A2, H2⟩ := leg_pair c hc gp hgp η (D + 3) hD3
  obtain ⟨C3, hC3, ε3, hε3, A3, H3⟩ := leg_primitive c hc gp hgp η (D + 3) hη hD3
  rw [← hκm, ← hκp] at H1
  rw [← hκm] at hκm₀ hκm₁
  rw [← hκp] at hκp₀
  obtain ⟨Cs, Cr, Cv, u₀, A4, hCs, hCr, hCv, H4⟩ :=
    compare_steps c gp hgp κm κp (by linarith)
  obtain ⟨C5, N5, hC5, H5⟩ := compare_core κm κp (mloM1 c.ym c.κm) (mhiM1 c.ym c.Yp c.κm c.κp)
    c.b c.B (c.K 0) (c.K 60) (|gp.KV| * κp ^ 2 + 1) gp.K40 (C3 ^ 2) c.Clab (D + 3)
    ⟨hκm₀, hκm₁, hκp₀⟩ ⟨hmlo, hmhi⟩ hc.form (by positivity) (by positivity) hc.lab hD3
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (4 * C2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = max u₀ 2 := ⟨_, rfl⟩
  have hu₁0 : 0 < u₁ := by rw [hu₁]; positivity
  refine ⟨C5 * (Real.sqrt Cv + Cs + Cr), by positivity,
    min (min ε1 ε2) (min ε3 (min (w ^ 2) (1 / u₁))), by positivity,
    max (max A1 A2) (max (max A3 A4) (D + 3)), fun AF hAF => ?_⟩
  have a1 : A1 ≤ AF := ((le_max_left _ _).trans (le_max_left _ _)).trans hAF
  have a2 : A2 ≤ AF := ((le_max_right _ _).trans (le_max_left _ _)).trans hAF
  have a3 : A3 ≤ AF :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hAF
  have a4 : A4 ≤ AF :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hAF
  have a5 : D + 3 ≤ AF := ((le_max_right _ _).trans (le_max_right _ _)).trans hAF
  obtain ⟨N1, H1⟩ := H1 AF a1
  obtain ⟨N2, H2⟩ := H2 AF a2
  obtain ⟨N3, H3⟩ := H3 AF a3
  obtain ⟨N4, H4⟩ := H4 AF a4
  refine ⟨max (max N1 N2) (max (max N3 N4) N5), fun l _ n Ωs _ P _ L τ h _ => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ε1 ε2) (min ε3 (min (w ^ 2) (1 / u₁))) := ⟨_, rfl⟩
  rw [← hε] at h
  have e1 : ε ≤ ε1 := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε2 := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ ε3 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ w ^ 2 :=
    hε ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : ε ≤ 1 / u₁ :=
    hε ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hDA : D + 3 + 2 ≤ AF + 4 := by linarith
  have b1 := H1 l n Ωs P L τ
    (compare_run_change e1 ((le_max_left _ _).trans (le_max_left _ _)) hDA h) trivial
  have b2 := H2 l n Ωs P L τ
    (compare_run_change e2 ((le_max_right _ _).trans (le_max_left _ _)) hDA h) trivial
  have b3 := H3 l n Ωs P L τ (compare_run_change e3
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hDA h) trivial
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, -, hxN⟩ := id h.adm.grid
  obtain ⟨hNg1, -, -⟩ := i9_probeSizes h.adm.grid
  have hNg0 : 0 < L.Ng := by linarith
  have hu : 0 < L.uSize := one_div_pos.2 hγ
  obtain ⟨hu1, -, hel⟩ := Leg.sizes hε0 L h.adm
  have hu2 : u₁ ≤ L.uSize := by
    refine le_trans ?_ hu1
    rwa [le_div_iff₀ hε0, mul_comm, ← le_div_iff₀ hu₁0]
  have hu3 : 2 ≤ L.uSize := (hu₁ ▸ le_max_right _ _).trans hu2
  have hp1 := h.adm.one_le_p
  have hell : ∀ i ≤ L.nT, L.uSize ≤ Spatial.ellAt L.uSize (L.t i) ∧
      Spatial.ellAt L.uSize (L.t i) ≤ l := fun i hi => (hel 0 i (Nat.zero_le _) hi).2.2.2
  have hpair : C2 * Real.sqrt (L.p / L.uSize) ≤ 1 / 4 := by
    have h1 : Real.sqrt (L.p / L.uSize) ≤ w := by
      rw [Real.sqrt_le_left hw0.le, div_le_iff₀ hu]
      exact h.adm.p_small.trans (mul_le_mul_of_nonneg_right e4 hu.le)
    refine (mul_le_mul_of_nonneg_left h1 hC2.le).trans (le_of_eq ?_)
    rw [hw]
    field_simp
  obtain ⟨Rm, dd, ee, B, ddc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ :=
    H4 l n Ωs P L τ η ε D (compare_run_change le_rfl
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (by linarith) h)
      ((hu₁ ▸ le_max_left _ _).trans hu2)
  have hroot : ∀ ω, ∀ j < τ ω, ((L.st ω j).2, L.t j) ∈ rootDomain' (L.H0 ω) L.E L.γ :=
    fun ω j hj => (h.alive ω j hj).2.1
  have t0 : L.t 0 = gridTime L.g L.k₀ := by unfold Run.t; rw [add_zero]
  have key := H5 l n Ωs P L.g L.γ L.uSize L.x L.Ng (Cv * L.γ) (Cs * Real.sqrt L.γ) (Cr * L.γ) L.p
    L.k₀ L.nT (fun ω => L.track ω) τ Rm dd ee B ddc L.A hγ hγ1 (by rw [Leg.uSize])
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN0)) hlN
    (hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))) hx
    (by
      have h1 : L.Ng⁻¹ ≤ L.γ := by
        rw [inv_le_comm₀ hNg0 hγ, ← one_div]
        exact hγl.trans hlN
      nlinarith)
    (by positivity) (by positivity) hp1 (by have := h.adm.p_le; rwa [pVol] at this)
    (by have := h.adm.len; rwa [Leg.el, t0, Run.t] at this) h.adm.nodes
    (by rw [← t0]; exact hu3.trans (hell 0 (Nat.zero_le _)).1) h.adm.range
    (by
      have h1 := h.adm.side
      have hℓ : 0 < Spatial.ellAt L.uSize (L.t 0) := hu.trans_le (hell 0 (Nat.zero_le _)).1
      have h2 : 0 ≤ (l : ℝ) / Spatial.ellAt L.uSize (L.t 0) := by positivity
      rw [Real.log_le_iff_le_exp (by linarith)] at h1
      rw [← t0, mul_comm, ← div_le_iff₀ hℓ]
      linarith)
    (fun ω j => by rw [compare_track_s, Run.t]) (fun ω => compare_track_ret L ω)
    (fun ω j _ => by rw [compare_track_pre, compare_track_dat])
    (fun j a => by simpa only [compare_track_c] using s11 j a) s1 h.stop.1 h.le_nT h.adm.meas_A
    (fun ω hω j hj => compare_basic_of hc h hκm₂ hκp₂ hω (hj.le.trans (h.le_nT ω)) hu3 hell
      (fun i hi => hroot ω i (lt_of_le_of_lt hi hj)) fun i hi G hG I => by
        have hij := lt_of_le_of_lt hi hj
        have hs := compare_state (h.adm.base.2 ω) hγ (hroot ω i hij)
        have hm : ∀ a, 0 ≤ (L.dat ω i).mass a := fun a => (hs.1 a).1.le
        have hg := (h.alive ω i hij).2.2.1
        rw [h.gp_eq] at hg
        refine ⟨Finset.sum_nonneg fun a _ => ?_, ?_⟩
        · split_ifs
          · exact hm a
          · exact le_rfl
        · have h1 := compare_cell_cap (κm := κm) (κp := κp) (L.dat ω i) (by linarith) hs.2.1
            hg.2.2.2.2.1 hm G
            (by rw [compare_ellOf L hγ]; exact hG) I
          linarith)
    (fun ω hω j hj => compare_drift L ω (by linarith) fun w hw i hi =>
      h.pair ω w (lt_of_le_of_lt hw hj) i hi)
    (fun ω _ j hj => s3 ω j hj) s4 s5 s6 s7 s8 (fun ω _ => s9 ω)
    (fun ω _ j hj a => by rw [compare_track_c]; exact s10 ω j hj a)
  refine compare_union (gridMeasure P) hp1 b1 b2 b3 key fun ω hωA hω => ?_
  obtain ⟨hωH, j, hjτ, halive, hj0, f, g, hf, hg, hlt⟩ := hω
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, n3, n4⟩ := hno
  have hal := fun i (hi : i ≤ j) => compare_alive L.toRun ω hi halive
  refine n4 ⟨j, hj0, hjτ, ?_, ?_, ?_, f, g, hf, hg, ?_⟩
  · by_contra hcon
    exact n1 ⟨hωH, j, hjτ, halive, hcon⟩
  · refine compare_drift L ω hpair fun w hw => ?_
    by_contra hcon
    push Not at hcon
    exact n2 ⟨hωH, w, hw.trans hjτ, hal w hw, hcon⟩
  · intro i k hik hkj hlen f' h'
    by_contra hcon
    push Not at hcon
    refine n3 ⟨hωH, k, hkj.trans hjτ, hal k hkj, i, hik, hlen, f', h', ?_⟩
    have hsum : ∑ m ∈ Finset.Ico i k, L.dLap ω m = ∑ j ∈ Finset.Ico i k,
        (boxInd L.x (drawAt ω (L.k₀ + j)) * Real.sqrt (L.g.stepVarN L.γ (L.k₀ + j))) •
          ∑ y, drawAt ω (L.k₀ + j) y • B j y ω :=
      Finset.sum_congr rfl fun m hm => compare_dLap L ω m _ (s2 ω m (by
        have := (Finset.mem_Ico.1 hm).2; omega))
    rw [hsum]
    refine lt_of_le_of_lt ?_ hcon
    simp only [compare_track_c]
    have h1 : C3 * Real.sqrt (L.p / L.uSize) ≤
        Real.sqrt (C3 ^ 2 * L.p) * Real.sqrt (Cv * L.γ) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC3.le, mul_assoc,
        ← Real.sqrt_mul (by linarith)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC3.le
      have : L.p / L.uSize = L.p * L.γ := by unfold Leg.uSize; field_simp
      rw [this]
      have : 0 ≤ L.p * L.γ := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hlt
    exact compare_rates hC5.le (by linarith) hCs.le hCr hγ (by linarith)

/-- §15.4 [sub:continuation-4]: (15.8) [eq:F4] with a prescribed accuracy `e`, for `p/u` small. -/
theorem leg_accuracy (c : LegLow) (hc : c.Ok) (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (η D e : ℝ) (hη : 0 < η ∧ η ≤ 1 / 8)
    (hD : 0 < D) (he : 0 < e) :
    LegFails c gp η D (fun _ _ _ _ _ _ _ => True) fun _ _ _ _ _ L ω j =>
      ¬ (L.track ω).CompareHyp e j := by
  obtain ⟨CD, hCD, ε, hε, AF0, H⟩ := leg_compare c hc gp hgp η D hη hD
  obtain ⟨w, hw⟩ : ∃ w, w = min 1 (e / (2 * CD)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  refine ⟨min ε (w ^ 2), by positivity, max AF0 D, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF ((le_max_left _ _).trans hAF)
  refine ⟨N0, fun l _ n Ωs _ P _ L τ h _ => (measure_mono ?_).trans (H l n Ωs P L τ
    (compare_run_change (min_le_left _ _) le_rfl
      (by linarith [(le_max_right AF0 D).trans hAF]) h) trivial)⟩
  rintro ω ⟨hωA, hωH, j, hjτ, halive, hbad⟩
  unfold Spatial.Track.CompareHyp at hbad
  push Not at hbad
  obtain ⟨t, ht0, htj, f, g, hf, hg, hlt⟩ := hbad
  refine ⟨hωA, hωH, t, htj.trans hjτ, compare_alive L.toRun ω htj halive, ht0, f, g, hf, hg, ?_⟩
  have hjump : (L.track ω).jumpPair t f g = 0 := by
    unfold Spatial.Track.jumpPair
    rw [compare_track_ret]
    simp
  rw [hjump, add_zero] at hlt
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hlt
  have hu : 0 < L.uSize := one_div_pos.2 h.adm.grid.1
  have h1 : Real.sqrt (L.p / L.uSize) ≤ w := by
    rw [Real.sqrt_le_left hw0.le, div_le_iff₀ hu]
    exact h.adm.p_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le)
  have h0 := Real.sqrt_nonneg (L.p / L.uSize)
  have h2 : L.p / L.uSize = Real.sqrt (L.p / L.uSize) ^ 2 :=
    (Real.sq_sqrt (div_nonneg (zero_le_one.trans h.adm.one_le_p) hu.le)).symm
  have h3 : w ≤ 1 := hw ▸ min_le_left _ _
  have h4 : w ≤ e / (2 * CD) := hw ▸ min_le_right _ _
  have h5 : L.p / L.uSize ≤ w := by rw [h2]; nlinarith
  calc CD * (Real.sqrt (L.p / L.uSize) + L.p / L.uSize) ≤ CD * (e / (2 * CD) + e / (2 * CD)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCD.le
    _ = e := by field_simp; ring

end AndersonEdge
