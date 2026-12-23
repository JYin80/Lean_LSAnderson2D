module

public import Anderson2D.Unif.Diagonal
public import Anderson2D.Unif.Extraction
public import Anderson2D.Return.JointSteps
public import Anderson2D.Flow.Entrance

/-!
# The diagonal along chains

(25.10) [low:A:10] and its form at the last time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Lists Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

/-- The partial chains of at most `n` forward steps from a root, with the sum over the closed
forward squares at most `B`. -/
def ChainLe (w : ℤ × ℤ → ℝ) (n h : ℕ) (σ : ℤ) (root : ℤ × ℤ) (B : ℝ) : Prop :=
  ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) →
    ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), w z ≤ B

/-- The forward square has at most `(2h + 2)²` sites. -/
private lemma card_fwdSq_le (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    (fwdSq h σ c).card ≤ (2 * h + 2) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Icc (0 : ℤ) (2 * h + 1) ×ˢ
    Finset.Icc (0 : ℤ) (2 * h + 1)) (fun x => (x.1 + x.2, x.1 - x.2)) ?_ ?_) (le_of_eq ?_)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    ext <;> omega
  · have hc : (Finset.Icc (0 : ℤ) (2 * h + 1)).card = 2 * h + 2 := by
      rw [Int.card_Icc]; omega
    rw [Finset.card_product, hc, sq]

/-- The sites of the forward squares of a chain of `m` forward steps: the oriented first
coordinate relative to the root lies in `[0, m (2h + 1)]`, the second in `[−m h, m h]`. -/
private lemma mem_box {h m : ℕ} {σ : ℤ} (hσ : σ * σ = 1) (root : ℤ × ℤ) {step : Fin m → ℤ × ℤ}
    (hst : ∀ i, ForwardStep h (step i)) (b : Fin m) {z : ℤ × ℤ}
    (hz : z ∈ fwdSq h σ (chainPt root σ step b)) :
    0 ≤ σ * (z.1 - root.1) ∧ σ * (z.1 - root.1) ≤ m * (2 * h + 1) ∧
      -(m * h : ℤ) ≤ z.2 - root.2 ∧ z.2 - root.2 ≤ m * h := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
  simp only [Finset.mem_filter] at he
  have hbd : ∀ i, (0 ≤ (step i).1 ∧ (step i).1 ≤ 2 * (h : ℤ) + 1) ∧
      -(h : ℤ) ≤ (step i).2 ∧ (step i).2 ≤ h := by
    intro i
    have := hst i
    unfold ForwardStep at this
    omega
  have hfil : Finset.univ.filter (fun i : Fin m => i < b) = Finset.Iio b := by
    ext i
    simp
  have hsum : (∑ i : Fin m, if i < b then step i else 0) = ∑ i ∈ Finset.Iio b, step i := by
    rw [← Finset.sum_filter, hfil]
  have h1 : 0 ≤ ∑ i ∈ Finset.Iio b, (step i).1 := Finset.sum_nonneg fun i _ => (hbd i).1.1
  have h2 : ∑ i ∈ Finset.Iio b, (step i).1 ≤ (b : ℕ) * (2 * (h : ℤ) + 1) := by
    have := Finset.sum_le_card_nsmul (Finset.Iio b) (fun i => (step i).1) (2 * (h : ℤ) + 1)
      fun i _ => (hbd i).1.2
    rwa [Fin.card_Iio, nsmul_eq_mul] at this
  have h3 : ∑ i ∈ Finset.Iio b, (step i).2 ≤ (b : ℕ) * (h : ℤ) := by
    have := Finset.sum_le_card_nsmul (Finset.Iio b) (fun i => (step i).2) (h : ℤ)
      fun i _ => (hbd i).2.2
    rwa [Fin.card_Iio, nsmul_eq_mul] at this
  have h4 : -((b : ℕ) * (h : ℤ)) ≤ ∑ i ∈ Finset.Iio b, (step i).2 := by
    have := Finset.card_nsmul_le_sum (Finset.Iio b) (fun i => (step i).2) (-(h : ℤ))
      fun i _ => (hbd i).2.1
    rwa [Fin.card_Iio, nsmul_eq_mul, mul_neg] at this
  have hb : ((b : ℕ) : ℤ) + 1 ≤ m := by exact_mod_cast b.isLt
  have hx : σ * ((chainPt root σ step b).1 + σ * e.1 - root.1) =
      (∑ i ∈ Finset.Iio b, (step i).1) + e.1 := by
    simp only [chainPt, hsum, Prod.fst_sum]
    linear_combination ((∑ i ∈ Finset.Iio b, (step i).1) + e.1) * hσ
  have hy : (chainPt root σ step b).2 + e.2 - root.2 =
      (∑ i ∈ Finset.Iio b, (step i).2) + e.2 := by
    simp only [chainPt, hsum, Prod.snd_sum]
    ring
  have hw : (((b : ℕ) : ℤ) + 1) * (2 * (h : ℤ) + 1) ≤ m * (2 * (h : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  have ht : (((b : ℕ) : ℤ) + 1) * (h : ℤ) ≤ m * (h : ℤ) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  change 0 ≤ σ * ((chainPt root σ step b).1 + σ * e.1 - root.1) ∧
    σ * ((chainPt root σ step b).1 + σ * e.1 - root.1) ≤ m * (2 * h + 1) ∧
    -(m * h : ℤ) ≤ (chainPt root σ step b).2 + e.2 - root.2 ∧
    (chainPt root σ step b).2 + e.2 - root.2 ≤ m * h
  rw [hx, hy]
  have he1 : 0 ≤ e.1 ∧ e.1 ≤ 2 * (h : ℤ) + 1 := by omega
  have he2 : -(h : ℤ) ≤ e.2 ∧ e.2 ≤ h := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · linarith [he1.2]
  · linarith [he2.1]
  · linarith [he2.2]

/-- Between two moves of a chain of forward steps the first coordinate advances by at least
`h/2` per move. -/
private lemma psum_gap {h m : ℕ} {step : Fin m → ℤ × ℤ} (hstep : ∀ i, ForwardStep h (step i))
    {b b' : Fin m} (hbb : b ≤ b') :
    (((b' : ℕ) - (b : ℕ) : ℕ) : ℤ) * h ≤
      2 * (diagonal_psum step b' - diagonal_psum step b) := by
  have hdiff : diagonal_psum step b' - diagonal_psum step b =
      ∑ i ∈ Finset.Ico b b', (step i).1 := by
    unfold diagonal_psum
    rw [← Finset.sum_sub_distrib]
    have : ∀ i : Fin m, ((if i < b' then (step i).1 else 0) - (if i < b then (step i).1 else 0)) =
        if i ∈ Finset.Ico b b' then (step i).1 else 0 := by
      intro i
      by_cases h1 : i < b
      · have h2 : i < b' := lt_of_lt_of_le h1 hbb
        simp [h1, h2, Finset.mem_Ico]
      · by_cases h2 : i < b'
        · simp [h1, h2, Finset.mem_Ico, not_lt.1 h1]
        · simp [h1, h2, Finset.mem_Ico]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hdiff, Finset.mul_sum]
  calc (((b' : ℕ) - (b : ℕ) : ℕ) : ℤ) * h = ∑ _i ∈ Finset.Ico b b', (h : ℤ) := by
        rw [Finset.sum_const, Fin.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Ico b b', 2 * (step i).1 :=
        Finset.sum_le_sum fun i _ => (hstep i).2.2.2.2

/-- Every site lies in the closed forward squares of at most seven moves of a chain. -/
private lemma card_mult_le {h : ℕ} (hh : 1 ≤ h) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (root : ℤ × ℤ) {m : ℕ} {step : Fin m → ℤ × ℤ} (hstep : ∀ i, ForwardStep h (step i))
    (z : ℤ × ℤ) :
    (Finset.univ.filter fun b : Fin m => z ∈ fwdSq h σ (chainPt root σ step b)).card ≤ 7 := by
  set B := Finset.univ.filter fun b : Fin m => z ∈ fwdSq h σ (chainPt root σ step b) with hB
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hwin : ∀ b ∈ B, diagonal_psum step b ≤ σ * (z.1 - root.1) ∧
      σ * (z.1 - root.1) ≤ diagonal_psum step b + (2 * (h : ℤ) + 1) := by
    intro b hb
    simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [fwdSq, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hb
    obtain ⟨e, ⟨_, he1, he2, he3, he4⟩, hez⟩ := hb
    have hfst : (chainPt root σ step b).1 = root.1 + σ * diagonal_psum step b := by
      simp [chainPt, diagonal_psum, Prod.fst_sum, apply_ite]
    have hz1 : z.1 = root.1 + σ * diagonal_psum step b + σ * e.1 := by
      have := congrArg Prod.fst hez
      rw [← this]
      simp only [hfst]
    have hW : σ * (z.1 - root.1) = diagonal_psum step b + e.1 := by
      linear_combination σ * hz1 + (diagonal_psum step b + e.1) * hσσ
    rw [hW]
    omega
  have hgap : ∀ b ∈ B, ∀ b' ∈ B, b ≤ b' → (b' : ℕ) ≤ (b : ℕ) + 6 := by
    intro b hb b' hb' hbb
    have h1 := psum_gap hstep hbb
    have h2 := hwin b hb
    have h3 := hwin b' hb'
    by_contra hcon
    have h7 : (7 : ℤ) ≤ (((b' : ℕ) - (b : ℕ) : ℕ) : ℤ) := by
      have : 7 ≤ (b' : ℕ) - (b : ℕ) := by omega
      exact_mod_cast this
    have h8 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    nlinarith
  rcases B.eq_empty_or_nonempty with hempty | hne
  · rw [hempty]; simp
  · obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image B (fun b : Fin m => (b : ℕ)) hne
    have hle : B.card ≤ (Finset.range 7).card := by
      refine Finset.card_le_card_of_injOn (fun b : Fin m => (b : ℕ) - (b0 : ℕ)) ?_ ?_
      · intro b hb
        have h1 := hmin b hb
        have h2 := hgap b0 hb0 b hb (Fin.le_def.2 h1)
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
      · intro b hb b' hb' hbb'
        have h1 := hmin b hb
        have h2 := hmin b' hb'
        simp only at hbb'
        exact Fin.ext (by omega)
    simpa using hle

/-- Cauchy–Schwarz on a chain with multiplicity at most seven, the last term of (25.10)
[low:A:10]. -/
theorem chain_cs {w : ℤ × ℤ → ℝ} (hw : ∀ z, 0 ≤ w z) {n h : ℕ} (hh : 1 ≤ h) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {root : ℤ × ℤ} {S : Finset (ℤ × ℤ)} {U : ℝ}
    (hS : ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) →
      ∀ b, fwdSq h σ (chainPt root σ step b) ⊆ S)
    (hU : ∑ z ∈ S, w z ^ 2 ≤ U) :
    ChainLe w n h σ root ((2 * h + 2) * Real.sqrt (7 * n * U)) := by
  intro m hm step hstep
  set Q : Fin m → Finset (ℤ × ℤ) := fun b => fwdSq h σ (chainPt root σ step b) with hQ
  change ∑ b, ∑ z ∈ Q b, w z ≤ _
  have hU0 : 0 ≤ U := (Finset.sum_nonneg fun z _ => sq_nonneg (w z)).trans hU
  have hsq : ∑ b, ∑ z ∈ Q b, w z ^ 2 ≤ 7 * U := by
    rw [Finset.sum_comm' (t' := S) (s' := fun z => Finset.univ.filter fun b => z ∈ Q b)
      (fun b z => by
        simp only [Finset.mem_univ, true_and, Finset.mem_filter, iff_self_and]
        exact fun hz => hS m hm step hstep b hz)]
    calc ∑ z ∈ S, ∑ _b ∈ Finset.univ.filter (fun b => z ∈ Q b), w z ^ 2
        ≤ ∑ z ∈ S, 7 * w z ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_mult_le hh hσ root hstep z
      _ = 7 * ∑ z ∈ S, w z ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 7 * U := by gcongr
  have hcard : ∑ b, ((Q b).card : ℝ) ≤ n * (2 * h + 2) ^ 2 := by
    calc ∑ b, ((Q b).card : ℝ) ≤ ∑ _b : Fin m, (2 * (h : ℝ) + 2) ^ 2 := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact_mod_cast card_fwdSq_le h σ (chainPt root σ step b)
      _ = m * (2 * h + 2) ^ 2 := by simp
      _ ≤ n * (2 * h + 2) ^ 2 := by gcongr
  have hcs : (∑ b, ∑ z ∈ Q b, w z) ^ 2 ≤
      (∑ b, ((Q b).card : ℝ)) * ∑ b, ∑ z ∈ Q b, w z ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.sigma Q) (fun _ => (1 : ℝ))
      (fun p => w p.2)
    simp only [one_mul, one_pow, Finset.sum_sigma, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sigma, Nat.cast_sum] at this
    exact this
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ => hw z)
    (by positivity) two_ne_zero).1 (hcs.trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc (∑ b, ((Q b).card : ℝ)) * ∑ b, ∑ z ∈ Q b, w z ^ 2
      ≤ (n * (2 * h + 2) ^ 2 : ℝ) * (7 * U) :=
        mul_le_mul hcard hsq
          (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ => sq_nonneg _) (by positivity)
    _ = (2 * (h : ℝ) + 2) ^ 2 * (7 * n * U) := by ring

/-- The sum over a forward square of a function on the torus depends on the base point only
through its projection to the torus. -/
private lemma sum_fwdSq_toSite {l h : ℕ} {σ : ℤ} (hσ : σ ≠ 0) (F : Site l → ℝ) {c c' : ℤ × ℤ}
    (hc : toSite l c = toSite l c') :
    ∑ z ∈ fwdSq h σ c, F (toSite l z) = ∑ z ∈ fwdSq h σ c', F (toSite l z) := by
  have himg : ∀ d : ℤ × ℤ, fwdSq h σ d = (extraction_sq h).image (extraction_site σ d) :=
    fun _ => rfl
  have hinj : ∀ d : ℤ × ℤ, Set.InjOn (extraction_site σ d) (extraction_sq h) := by
    intro d x _ y _ hxy
    simp only [extraction_site, Prod.mk.injEq] at hxy
    exact Prod.ext (mul_left_cancel₀ hσ (add_left_cancel hxy.1)) (add_left_cancel hxy.2)
  rw [himg, himg, Finset.sum_image (hinj c), Finset.sum_image (hinj c')]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [toSite, Prod.mk.injEq] at hc
  simp only [toSite, extraction_site]
  push_cast
  rw [hc.1, hc.2]

/-- The terminal form of (25.10) [low:A:10]: outside probability `V^{−D₀}` given the seeds, on
every chain of the torus the sum of squares of the native potential at the node `kT` is at most
`C(p + n(h+1)²)/M`. The number of chains is paid inside `diagonal_sq`; the roots cost `p`. -/
theorem diag_last (D₀ : ℝ) (hD₀ : 0 < D₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (M γ : ℝ)
      (kT nn h : ℕ), 2 < M → 0 < γ → γ ≤ 2 / M → 1 ≤ h → 10 * nn * h + 10 * h < l →
    JointFailureBound (gridMeasure P) (gridPast 0)
      {ω | ∃ root : ℤ × ℤ, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        ¬ ChainLe (fun z => gridX g γ kT ω (toSite l z) ^ 2) nn h σ root
          (C * (pVol l + nn * ((h : ℝ) + 1) ^ 2) / M)}
      (((l : ℝ) ^ 2) ^ (-D₀)) := by
  obtain ⟨Cs, hCs, Hsq⟩ := diagonal_sq
  refine ⟨2 * Cs * (D₀ + 1), by positivity, ?_⟩
  intro l _ n Ωs _ P _ g M γ kT nn h hM hγ hγM hh hl E hE
  have hM0 : 0 < M := by linarith
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    nlinarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hp1 : 1 ≤ pVol l := by
    unfold pVol
    linarith [Real.log_nonneg hV1]
  set p' : ℝ := (D₀ + 1) * pVol l with hp'
  have hp'1 : 1 ≤ p' := by
    rw [hp']
    nlinarith
  set T : ℝ := 2 * Cs * (D₀ + 1) * (pVol l + nn * ((h : ℝ) + 1) ^ 2) / M with hT
  -- The potential at the node `kT` is the grid field at the node `min kT n`.
  set i : Fin (n + 1) := ⟨min kT n, by omega⟩ with hi
  set X : GridSpace (Site l) n Ωs → Site l → ℝ := fun ω => gridX g γ i ω with hX
  have hXk : ∀ ω x, gridX g γ kT ω x = X ω x := by
    intro ω x
    refine Finset.sum_congr rfl fun j _ => ?_
    have := j.isLt
    refine if_congr ?_ rfl rfl
    change (j : ℕ) < kT ↔ (j : ℕ) < min kT n
    omega
  have hXm' : Measurable X := by
    refine Measurable.of_eval fun x => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · fun_prop
    · exact measurable_const
  have hXm : Measurable[gridFuture 0] X := by
    have hdraw : ∀ j : Fin n,
        Measurable[gridFuture 0] (fun ω : GridSpace (Site l) n Ωs => ω.2.1 j) := fun j =>
      Measurable.of_comap_le
        (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le j (Nat.zero_le _) le_rfl)))
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridFuture 0
    refine Measurable.of_eval fun x => Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact ((measurable_pi_apply x).comp (hdraw j)).const_mul _
    · exact measurable_const
  set v0 : NNReal := (γ - remVar γ (g.time i)).toNNReal with hv0
  have hlaw : (gridMeasure P).map X = Measure.pi fun _ : Site l => gaussianReal 0 v0 :=
    gridX_law P g hγ i
  have hv : (v0 : ℝ) ≤ 1 / (M / 2) := by
    have h0 : 0 ≤ remVar γ (g.time i) := mul_nonneg hγ.le (Real.exp_pos _).le
    rw [hv0, Real.coe_toNNReal', one_div_div]
    exact max_le (by linarith) (by positivity)
  -- One root of each class modulo the side.
  set rep : Site l → ℤ × ℤ := fun r => ((r.1.val : ℤ), (r.2.val : ℤ)) with hrep
  have hreps : ∀ r, toSite l (rep r) = r := by
    intro r
    simp [toSite, hrep]
  set A : Site l → ℤ → Set (Site l → ℝ) := fun r σ => {x | ∃ m ≤ nn, ∃ step : Fin m → ℤ × ℤ,
    (∀ i, ForwardStep h (step i)) ∧
      T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt (rep r) σ step b), x (toSite l z) ^ 2} with hA
  have hAm : ∀ r σ, MeasurableSet (A r σ) := by
    intro r σ
    have : A r σ = ⋃ m ∈ Set.Iic nn, ⋃ step : Fin m → ℤ × ℤ,
        ⋃ _ : ∀ i, ForwardStep h (step i),
          {x | T < ∑ b, ∑ z ∈ fwdSq h σ (chainPt (rep r) σ step b), x (toSite l z) ^ 2} := by
      ext x
      simp [hA]
    rw [this]
    refine MeasurableSet.biUnion (Set.to_countable _) fun m _ =>
      MeasurableSet.iUnion fun step => MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_lt measurable_const (by fun_prop)
  -- One root and one orientation: the field on the box of the chains, lifted to `ℤ²`.
  have hone : ∀ r : Site l, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      gridMeasure P (X ⁻¹' A r σ) ≤ ENNReal.ofReal (Real.exp (-p')) := by
    intro r σ hσ
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set R := rep r with hR
    set lift : Site l → ℤ × ℤ := fun s =>
      (R.1 + σ * ((((σ : ZMod l) * (s.1 - (R.1 : ZMod l))).val : ℕ) : ℤ),
        R.2 - nn * h + (((s.2 - (R.2 : ZMod l) + ((nn * h : ℤ) : ZMod l)).val : ℕ) : ℤ))
      with hlift
    have hls : ∀ s, toSite l (lift s) = s := by
      intro s
      have hσZ : (σ : ZMod l) * (σ : ZMod l) = 1 := by
        rw [← Int.cast_mul, hσσ, Int.cast_one]
      simp only [toSite, hlift]
      refine Prod.ext ?_ ?_
      · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        linear_combination (s.1 - (R.1 : ZMod l)) * hσZ
      · simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    have hwide : (nn : ℤ) * (2 * h + 1) < l := by
      have : nn * (2 * h + 1) < l := by nlinarith
      exact_mod_cast this
    have htall : 2 * ((nn : ℤ) * h) < l := by
      have : 2 * (nn * h) < l := by nlinarith
      exact_mod_cast this
    have hlz : ∀ z : ℤ × ℤ, 0 ≤ σ * (z.1 - R.1) → σ * (z.1 - R.1) ≤ nn * (2 * h + 1) →
        -(nn * h : ℤ) ≤ z.2 - R.2 → z.2 - R.2 ≤ nn * h → lift (toSite l z) = z := by
      intro z h1 h2 h3 h4
      have e1 : (σ : ZMod l) * ((z.1 : ZMod l) - (R.1 : ZMod l)) =
          ((σ * (z.1 - R.1) : ℤ) : ZMod l) := by
        rw [Int.cast_mul, Int.cast_sub]
      have e2 : (z.2 : ZMod l) - (R.2 : ZMod l) + ((nn * h : ℤ) : ZMod l) =
          ((z.2 - R.2 + nn * h : ℤ) : ZMod l) := by
        rw [Int.cast_add, Int.cast_sub]
      simp only [hlift, toSite]
      rw [e1, e2, ZMod.val_intCast, ZMod.val_intCast,
        Int.emod_eq_of_lt h1 (lt_of_le_of_lt h2 hwide),
        Int.emod_eq_of_lt (by omega) (by omega)]
      refine Prod.ext ?_ ?_
      · change R.1 + σ * (σ * (z.1 - R.1)) = z.1
        linear_combination (z.1 - R.1) * hσσ
      · change R.2 - nn * h + (z.2 - R.2 + nn * h) = z.2
        ring
    set ν : Measure (ℤ × ℤ → ℝ) :=
      Measure.infinitePi (fun _ : ℤ × ℤ => gaussianReal 0 v0) with hν
    have hinj : Function.Injective lift := Function.LeftInverse.injective (g := toSite l) hls
    have hind : iIndepFun (fun (z : ℤ × ℤ) (y : ℤ × ℤ → ℝ) => y z) ν :=
      iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
    have hmap : ν.map (fun y s => y (lift s)) =
        Measure.pi fun _ : Site l => gaussianReal 0 v0 := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map
        fun s => (measurable_pi_apply (lift s)).aemeasurable).1 (hind.precomp hinj)]
      exact congrArg Measure.pi (funext fun s => Measure.infinitePi_map_eval _ (lift s))
    rw [← Measure.map_apply hXm' (hAm r σ), hlaw, ← hmap,
      Measure.map_apply (by fun_prop) (hAm r σ)]
    refine le_trans (measure_mono ?_) ((Hsq ν (M / 2) p' nn h σ {R} (fun z y => y z)
      (fun _ => v0) (by linarith) hp'1 hh hσ hind
      (fun z => ⟨(measurable_pi_apply z).aemeasurable, Measure.infinitePi_map_eval _ z⟩)
      (fun _ => hv)).trans (le_of_eq (by simp)))
    intro y hy
    obtain ⟨m, hm, step, hst, hlt⟩ := hy
    refine ⟨R, Finset.mem_singleton_self _, m, hm, step, hst,
      lt_of_le_of_lt ?_ (lt_of_lt_of_eq hlt ?_)⟩
    · rw [hT, div_div_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      have hnk : 0 ≤ (nn : ℝ) * ((h : ℝ) + 1) ^ 2 := by positivity
      have : p' + nn * ((h : ℝ) + 1) ^ 2 ≤ (D₀ + 1) * (pVol l + nn * ((h : ℝ) + 1) ^ 2) := by
        rw [hp']
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * Cs by positivity)]
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨h1, h2, h3, h4⟩ := mem_box hσσ R hst b hz
      have hmn : (m : ℤ) ≤ nn := by exact_mod_cast hm
      have hw : (m : ℤ) * (2 * h + 1) ≤ nn * (2 * h + 1) := by gcongr
      have ht : (m : ℤ) * h ≤ nn * h := by gcongr
      change y (lift (toSite l z)) ^ 2 = y z ^ 2
      rw [hlz z h1 (h2.trans hw) (le_trans (neg_le_neg ht) h3) (h4.trans ht)]
  -- Union over the roots and orientations.
  set Bad0 : Set (GridSpace (Site l) n Ωs) :=
    ⋃ r : Site l, ⋃ σ ∈ ({1, -1} : Finset ℤ), X ⁻¹' A r σ with hBad0
  have hreal : (l : ℝ) ^ 2 * 2 * Real.exp (-p') ≤ ((l : ℝ) ^ 2) ^ (-D₀) := by
    have h2 : 2 * Real.exp (-(D₀ + 1)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (D₀ + 1)]
    have h3 : (l : ℝ) ^ 2 * Real.exp (-p') =
        Real.exp (-(D₀ + 1)) * ((l : ℝ) ^ 2) ^ (-D₀) := by
      rw [Real.rpow_def_of_pos hV0, ← Real.exp_add]
      nth_rw 1 [← Real.exp_log hV0]
      rw [← Real.exp_add, hp', pVol]
      congr 1
      ring
    calc (l : ℝ) ^ 2 * 2 * Real.exp (-p')
        = (2 * Real.exp (-(D₀ + 1))) * ((l : ℝ) ^ 2) ^ (-D₀) := by
          rw [mul_right_comm, h3]
          ring
      _ ≤ 1 * ((l : ℝ) ^ 2) ^ (-D₀) := by gcongr
      _ = ((l : ℝ) ^ 2) ^ (-D₀) := one_mul _
  have hcount : ∑ _r : Site l, ∑ _σ ∈ ({1, -1} : Finset ℤ), ENNReal.ofReal (Real.exp (-p')) =
      ENNReal.ofReal ((l : ℝ) ^ 2 * 2 * Real.exp (-p')) := by
    have hc : Fintype.card (Site l) = l ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    have h2 : ({1, -1} : Finset ℤ).card = 2 := by decide
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, hc, h2, smul_smul, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity), show (l : ℝ) ^ 2 * 2 = ((l ^ 2 * 2 : ℕ) : ℝ) by
        push_cast; ring, ENNReal.ofReal_natCast]
  have hB0 : gridMeasure P Bad0 ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D₀)) := by
    calc gridMeasure P Bad0
        ≤ ∑ r : Site l, gridMeasure P (⋃ σ ∈ ({1, -1} : Finset ℤ), X ⁻¹' A r σ) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _r : Site l, ∑ _σ ∈ ({1, -1} : Finset ℤ), ENNReal.ofReal (Real.exp (-p')) := by
          refine Finset.sum_le_sum fun r _ => (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun σ hσ => hone r σ ?_)
          simpa using hσ
      _ = ENNReal.ofReal ((l : ℝ) ^ 2 * 2 * Real.exp (-p')) := hcount
      _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D₀)) := ENNReal.ofReal_le_ofReal hreal
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ root : ℤ × ℤ, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ¬ ChainLe (fun z => gridX g γ kT ω (toSite l z) ^ 2) nn h σ root T} ⊆ Bad0 := by
    rintro ω ⟨root, σ, hσ, hnot⟩
    simp only [ChainLe, not_forall, not_le] at hnot
    obtain ⟨m, hm, step, hst, hlt⟩ := hnot
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [hBad0, Set.mem_iUnion]
    refine ⟨toSite l root, σ, by simpa using hσ, m, hm, step, hst, lt_of_lt_of_eq hlt ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hXk]
    refine sum_fwdSq_toSite hσ0 (fun s => X ω s ^ 2) ?_
    have h0 : toSite l root = toSite l (rep (toSite l root)) := (hreps _).symm
    generalize rep (toSite l root) = root' at h0 ⊢
    simp only [toSite, Prod.mk.injEq] at h0 ⊢
    simp only [chainPt, Int.cast_add, Int.cast_mul]
    rw [h0.1, h0.2]
    exact ⟨rfl, rfl⟩
  have hB0m : MeasurableSet[gridFuture 0] Bad0 := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridFuture 0
    exact MeasurableSet.iUnion fun r =>
      Finset.measurableSet_biUnion _ fun σ _ => hXm (hAm r σ)
  have hind := (Indep_iff _ _ _).1 (gridFuture_indep (ι := Site l) P 0) E Bad0 hE hB0m
  calc gridMeasure P (E ∩ _) ≤ gridMeasure P (E ∩ Bad0) :=
        measure_mono (Set.inter_subset_inter_right _ hsub)
    _ = gridMeasure P E * gridMeasure P Bad0 := hind
    _ ≤ gridMeasure P E * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D₀)) := by gcongr
    _ = ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D₀)) * gridMeasure P E := mul_comm _ _

end Anderson2D.RLists
