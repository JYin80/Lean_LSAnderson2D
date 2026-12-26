module

public import AndersonEdge.Shift.LocalVar
public import AndersonEdge.Shift.RowMean

/-!
# Localization of a scattering column

The comparison (63.3) [disp:localize:3] of the time-zero energies of a pure law on one torus and of
the same law, with or without a rare second alternative, on another torus. The radius `ρ`, the size
`κ`, the two sides and the probability of the second alternative are parameters: §64 uses it at the
levels `k` and `k^{0.95}`, §66 at the early and the late mesh.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

section Coupling

variable {q m₀ m : ℕ} [NeZero q] [NeZero m₀] [NeZero m] {s : TileScale} {t : Tile 100 q}
  {ν : Measure ℝ} {L D₁ c₁ κ ρ : ℝ}

/-- The premises of (63.3) [disp:localize:3] are those of the mixed law, with a smaller exponent of
the screen: the pure law that belongs to the mixed one is the given one. -/
private theorem localize_prem {p' σ' Λ' D₀ : ℝ} {rc : ℕ} {L₁ Lc : TileField (100 * q) → ℝ≥0∞}
    (hD : D₁ ≤ D₀) (hκ : 0 ≤ κ) (hρ : κ ^ 2 ≤ ρ)
    (h₀ : ((100 * m₀ * q : ℕ) : ℝ) ≤ Real.exp (L * κ))
    (h₁ : ((100 * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ)) (hM : 1 ≤ s.M)
    (hM' : s.M ≤ Real.exp (L * κ)) (hE : |s.E| ≤ 8) (r₀ : 8 * ρ ≤ (100 * m₀ : ℕ))
    (r₁ : 8 * ρ ≤ (100 * m : ℕ)) (hr : ρ ^ 4 * p' ≤ c₁) (hσ : σ' ≤ 1) (hs : t.IsTileLaw s)
    (hp : s.p' = 0) (hs' : (t.withLate L₁ Lc).IsTileLaw (s.withLate p' σ' Λ' rc))
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R)
    (hscr : ∀ x y : Site (100 * m₀ * q), ρ / (100 * ⌈κ⌉₊) ≤ unitDist x y →
      ∫ w, ‖startProbe s t m₀ x y w x y‖ ^ 2 ∂startLaw s t ν m₀ ≤ Real.exp (-(D₀ * κ))) :
    LocPrem L D₁ c₁ κ ρ m₀ m (s.withLate p' σ' Λ' rc) (t.withLate L₁ Lc) ν ∧
      startEnergy (s.withLate p' σ' Λ' rc).pure (t.withLate L₁ Lc) ν m₀ =
        startEnergy s t ν m₀ := by
  have e : (s.withLate p' σ' Λ' rc).pure = s.withLate 0 σ' Λ' rc := by
    simp only [TileScale.pure, TileScale.withLate]
  have eM : (s.withLate p' σ' Λ' rc).M = s.M := by simp only [TileScale.withLate]
  have eE : (s.withLate p' σ' Λ' rc).E = s.E := by simp only [TileScale.withLate]
  have eR : (s.withLate p' σ' Λ' rc).R = s.R := by simp only [TileScale.withLate]
  have ep : (s.withLate p' σ' Λ' rc).p' = p' := by simp only [TileScale.withLate]
  have eσ : (s.withLate p' σ' Λ' rc).σ' = σ' := by simp only [TileScale.withLate]
  refine ⟨⟨hρ, h₀, h₁, by rwa [eM], by rwa [eM], by rwa [eE], r₀, r₁, by rwa [ep], by rwa [eσ], hs',
    hν, by rwa [eR], fun x y hxy => ?_⟩, ?_⟩
  · rw [e, startProbe_withLate hs hp hν hR]
    exact (hscr x y hxy).trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hD hκ)))
  · rw [e, startEnergy_withLate hs hp hν hR]

/-- The squares of `⌈ρ/50⌉` tiles about a source fit in both tori. -/
private theorem localize_fit (hκ : 1000 ≤ κ) (h : LocPrem L D₁ c₁ κ ρ m₀ m s t ν) :
    2 * ⌈ρ / 50⌉₊ < m₀ ∧ 2 * ⌈ρ / 50⌉₊ < m := by
  have hρ : 1000 ≤ ρ := le_trans (by nlinarith) h.rad
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ρ / 50 by positivity)
  have h2 := h.rad₀
  have h3 := h.rad₁
  push_cast at h2 h3
  constructor
  · have : ((2 * ⌈ρ / 50⌉₊ : ℕ) : ℝ) < m₀ := by
      push_cast
      linarith
    exact_mod_cast this
  · have : ((2 * ⌈ρ / 50⌉₊ : ℕ) : ℝ) < m := by
      push_cast
      linarith
    exact_mod_cast this

/-- Under the product law of the coupling the row of the mixed law at a source is bounded and
measurable and has the mean `100²` times the energy per unit, §63.3 [ss:localize:3]. -/
private theorem localize_row (hκ : 1000 ≤ κ) (h : LocPrem L D₁ c₁ κ ρ m₀ m s t ν) (c : Site m) :
    Integrable (fun ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample) =>
        rowEnergy s t m c fun d => (ω d).1) (coupleLaw s t ν m₀ m) ∧
      ∫ ω, rowEnergy s t m c (fun d => (ω d).1) ∂coupleLaw s t ν m₀ m =
        (100 : ℝ) ^ 2 * startEnergy s t ν m := by
  obtain ⟨hk₀, hk⟩ := localize_fit hκ h
  obtain ⟨hμ, hm, -⟩ := coupleLaw_map (m₀ := m₀) h.law h.prob h.shift hk₀ hk
  have hf : Measurable fun (ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) d =>
      (ω d).1 := Measurable.of_eval fun d => measurable_fst.comp (measurable_pi_apply d)
  have hX := rowEnergy_measurable s t m c
  constructor
  · refine Integrable.of_bound (hX.comp hf).aestronglyMeasurable (((100 * m : ℕ) : ℝ) ^ 2)
      (ae_of_all _ fun ω => ?_)
    have h1 := (rowEnergy_mem (t := t) h.law.p_pos.le h.law.late_nonneg.2 m c 0
      fun d => (ω d).1).1
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2
  · rw [(startEnergy_row h.law h.prob h.shift m c).1, Nat.cast_ofNat,
      mul_inv_cancel_left₀ (by norm_num), ← hm]
    exact (integral_map hf.aemeasurable hX.aestronglyMeasurable).symm

/-- Under the product law of the coupling the restricted row of the pure law at a source is bounded
and measurable, and its mean does not depend on the source, §63.3 [ss:localize:3]. -/
private theorem localize_near (hκ : 1000 ≤ κ) (h : LocPrem L D₁ c₁ κ ρ m₀ m s t ν) (c : Site m) :
    Measurable (fun ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample) =>
        nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)) ∧
      (∀ ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample),
        0 ≤ nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) ∧
          nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) ≤ 8 * (⌈ρ⌉₊ : ℝ) ^ 2) ∧
      ∫ ω, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) ∂coupleLaw s t ν m₀ m =
        ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀ := by
  obtain ⟨hk₀, hk⟩ := localize_fit hκ h
  obtain ⟨hμ, -, hm⟩ := coupleLaw_map (m₀ := m₀) h.law h.prob h.shift hk₀ hk
  have hf := tileCouple_measurable_pureNear (t := t) (m₀ := m₀) ⌈ρ / 50⌉₊ c
  have hY := rowEnergy_measurable_near ⌈ρ⌉₊ s.pure t m₀ 0
  refine ⟨hY.comp hf, fun ω => ?_, ?_⟩
  · exact (rowEnergy_mem (t := t) h.law.pure.p_pos.le h.law.pure.late_nonneg.2 m₀ 0 ⌈ρ⌉₊ _).2.1
  · rw [← hm c]
    exact (integral_map hf.aemeasurable hY.aestronglyMeasurable).symm

/-- The triangle inequality for the distance of tiles. -/
private theorem localize_dist (x y z : Site m) : torusDist x z ≤ torusDist y x + torusDist y z := by
  have h1 : torusDist x y = torusDist y x := Anderson2D.Return.transferSquares_torusDist_comm x y
  rw [← h1]
  exact Anderson2D.Return.transferSquares_torusDist_triangle x y z

/-- The fluctuation of the restricted rows over a set of sources, §63.4 [ss:localize:4]: rows at
sources more than `2⌈ρ/50⌉` tiles apart are independent. -/
private theorem localize_sum (hκ : 1000 ≤ κ) (h : LocPrem L D₁ c₁ κ ρ m₀ m s t ν)
    (T : Finset (Site m)) :
    ∫ ω, |∑ c ∈ T, (nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) -
        ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀)| ∂coupleLaw s t ν m₀ m ≤
      8 * (⌈ρ⌉₊ : ℝ) ^ 2 * ((4 * ⌈ρ / 50⌉₊ + 1) * Real.sqrt T.card) := by
  obtain ⟨hk₀, hk⟩ := localize_fit hκ h
  have hμ := (coupleLaw_map (m₀ := m₀) h.law h.prob h.shift hk₀ hk).1
  have i1 := t.law_isProbability h.law h.prob h.shift
  have i2 := (swapLate_law h.law h.prob h.shift).1
  have hR : ∀ᵐ y ∂ν, |y| ≤ s.pure.R := by simpa only [TileScale.pure] using h.shift
  have i3 : IsProbabilityMeasure (startLaw s.pure t ν m₀) := by
    have := t.law_isProbability h.law.pure h.prob hR
    unfold startLaw
    infer_instance
  have eY := fun c => (localize_near hκ h c).2.2
  set k : ℕ := ⌈ρ / 50⌉₊
  have key := dep_sum_le (μ := coupleLaw s t ν m₀ m) T
    (Y := fun c ω => nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear k c ω))
    (fun c => (localize_near hκ h c).1) (B := 8 * (⌈ρ⌉₊ : ℝ) ^ 2)
    (fun c => (localize_near hκ h c).2.1) (K := (2 * (2 * k) + 1) ^ 2)
    (fun c => Finset.univ.filter fun d => torusDist d c ≤ 2 * k)
    (fun c => tile_ball_card c (2 * k)) fun c _ d _ hd => ?_
  · simp only [eY] at key
    refine key.trans_eq ?_
    rw [Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    push_cast
    ring
  · unfold coupleLaw
    refine indep_coords _ (localize_near hκ h c).1 (localize_near hκ h d).1
      (S := Finset.univ.filter fun e => torusDist e c ≤ k)
      (T := Finset.univ.filter fun e => torusDist e d ≤ k) ?_ ?_ ?_
    · refine Finset.disjoint_left.2 fun e he he' => hd ?_
      have h1 := (Finset.mem_filter.1 he).2
      have h2 := (Finset.mem_filter.1 he').2
      have h3 := localize_dist d e c
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      omega
    · exact fun ω ω' hω => nearEnergy_local hk₀ hk c fun e he =>
        hω e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    · exact fun ω ω' hω => nearEnergy_local hk₀ hk d fun e he =>
        hω e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)

open Classical in
/-- The average of the site energies over a square is the sum of the row energies at the centres in
it, §63.4 [ss:localize:4]. -/
private theorem localize_box (hs : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (l : ℕ) (z : Site (100 * m)) (w : Site m → t.Sample) :
    boxAvg (100 * m) l (siteEnergy (startUnits s t m w)) z =
      ((l : ℝ) ^ 2)⁻¹ * ∑ c ∈ Finset.univ.filter fun c : Site m =>
        unitCentre 100 m c ∈ boxSq (100 * m) l z, rowEnergy s t m c w := by
  have hinj : Function.Injective (unitCentre 100 m) := by
    have hval : ∀ c : ZMod m, (((c.val * 100 + 100 / 2 : ℕ) : ZMod (100 * m))).val =
        c.val * 100 + 100 / 2 := fun c =>
      ZMod.val_natCast_of_lt (by have := ZMod.val_lt c; omega)
    have hone : ∀ c d : ZMod m, ((c.val * 100 + 100 / 2 : ℕ) : ZMod (100 * m)) =
        ((d.val * 100 + 100 / 2 : ℕ) : ZMod (100 * m)) → c = d := fun c d hcd => by
      have h1 := congrArg ZMod.val hcd
      rw [hval, hval] at h1
      exact ZMod.val_injective m (by omega)
    exact fun c d hcd => Prod.ext (hone _ _ (congrArg Prod.fst hcd))
      (hone _ _ (congrArg Prod.snd hcd))
  unfold boxAvg rowEnergy
  refine congrArg (((l : ℝ) ^ 2)⁻¹ * ·) ?_
  rw [← Finset.sum_image (f := siteEnergy (startUnits s t m w)) fun x _ y _ hxy => hinj hxy]
  refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hc).2
  · refine (startEnergy_row hs hν hR m 0).2 w x ?_
    rintro ⟨c, rfl⟩
    exact hx' (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))

/-- The first line of (63.3) [disp:localize:3] from the row estimate and the mean of the restricted
row. -/
private theorem localize_first {C η ε : ℝ} (hκ : 1000 ≤ κ) (h : LocPrem L D₁ c₁ κ ρ m₀ m s t ν)
    (hC : 0 ≤ C) (hε : ε ≤ η) (hη : 0 ≤ η)
    (hrow : ∫ ω, |rowEnergy s t m 0 (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ 0 ω)| ∂coupleLaw s t ν m₀ m ≤ C * η)
    (hY : ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀ ≤
        (100 : ℝ) ^ 2 * startEnergy s.pure t ν m₀ ∧
      (100 : ℝ) ^ 2 * startEnergy s.pure t ν m₀ ≤
        ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀ + ε) :
    |startEnergy s t ν m - startEnergy s.pure t ν m₀| ≤ (C + 1) * η := by
  obtain ⟨hk₀, hk⟩ := localize_fit hκ h
  have hμ := (coupleLaw_map (m₀ := m₀) h.law h.prob h.shift hk₀ hk).1
  obtain ⟨iX, eX⟩ := localize_row hκ h 0
  obtain ⟨mY, bY, eY⟩ := localize_near hκ h 0
  have iY : Integrable (fun ω => nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ 0 ω))
      (coupleLaw s t ν m₀ m) :=
    Integrable.of_bound mY.aestronglyMeasurable (8 * (⌈ρ⌉₊ : ℝ) ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (bY ω).1]
      exact (bY ω).2)
  have h1 := (abs_integral_le_integral_abs (μ := coupleLaw s t ν m₀ m)
    (f := fun ω => rowEnergy s t m 0 (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ 0 ω))).trans hrow
  rw [integral_sub iX iY, eX, eY] at h1
  have h2 := abs_le.1 h1
  have h3 : 0 ≤ C * η := mul_nonneg hC hη
  rw [abs_le]
  constructor <;> linarith [hY.1, hY.2, h2.1, h2.2]

/-- The constants of §63.4 [ss:localize:4]: the fluctuation and the error of the number of centres
in a square of side `l ≥ ρ` are together at most `ρ³/l`. -/
private theorem localize_num {l n Y F : ℝ} (hκ : 1000 ≤ κ) (hρ : κ ^ 2 ≤ ρ) (hl : ρ ≤ l)
    (hA : |(100 : ℝ) ^ 2 * n / l ^ 2 - 1| ≤ 3 * 100 / l) (hY₀ : 0 ≤ Y)
    (hY : Y ≤ 8 * (⌈ρ⌉₊ : ℝ) ^ 2) (hF : Y ≤ (100 : ℝ) ^ 2 * F) :
    (l ^ 2)⁻¹ * n ≤ 1 ∧ (l ^ 2)⁻¹ * (8 * (⌈ρ⌉₊ : ℝ) ^ 2 * ((4 * ⌈ρ / 50⌉₊ + 1) * Real.sqrt n)) ≤
        ρ ^ 3 / l / 2 ∧ max ((l ^ 2)⁻¹ * (n * Y) - F) 0 ≤ ρ ^ 3 / l / 2 := by
  have hρ6 : 1000000 ≤ ρ := le_trans (by nlinarith) hρ
  have hρ0 : 0 < ρ := by linarith
  have hl0 : 0 < l := by linarith
  have hK : (⌈ρ⌉₊ : ℝ) ≤ 1.01 * ρ := by linarith [Nat.ceil_lt_add_one hρ0.le]
  have hK2 : (⌈ρ⌉₊ : ℝ) ^ 2 ≤ 1.03 * ρ ^ 2 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ρ)
  have hk : 4 * (⌈ρ / 50⌉₊ : ℝ) + 1 ≤ ρ / 10 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ ρ / 50 by positivity)]
  have hd : 3 * 100 / l ≤ 1 := (div_le_one hl0).2 (by linarith)
  have hx : (l ^ 2)⁻¹ * n = ((100 : ℝ) ^ 2 * n / l ^ 2) / 10000 := by
    field_simp
    norm_num
  have hA1 := (abs_le.1 hA).2
  have hnl : n ≤ (l / 50) ^ 2 := by
    have h1 : (l ^ 2)⁻¹ * n ≤ 1 / 2500 := by linarith
    rw [inv_mul_le_iff₀ (by positivity)] at h1
    linarith
  refine ⟨by linarith, ?_, max_le ?_ (by positivity)⟩
  · have h1 : Real.sqrt n ≤ l / 50 := Real.sqrt_le_iff.2 ⟨by positivity, hnl⟩
    calc (l ^ 2)⁻¹ * (8 * (⌈ρ⌉₊ : ℝ) ^ 2 * ((4 * ⌈ρ / 50⌉₊ + 1) * Real.sqrt n))
        ≤ (l ^ 2)⁻¹ * (8 * (1.03 * ρ ^ 2) * (ρ / 10 * (l / 50))) := by gcongr
      _ = 8 * 1.03 / 500 * (ρ ^ 3 / l) := by
          field_simp
          norm_num
      _ ≤ ρ ^ 3 / l / 2 := by
          have : 0 ≤ ρ ^ 3 / l := by positivity
          linarith
  · have h1 : (l ^ 2)⁻¹ * (n * Y) - F ≤
        ((100 : ℝ) ^ 2 * n / l ^ 2 - 1) * (Y / 10000) := by
      have h2 : (l ^ 2)⁻¹ * (n * Y) = ((100 : ℝ) ^ 2 * n / l ^ 2) * (Y / 10000) := by
        rw [← mul_assoc, hx]
        ring
      rw [h2, sub_mul]
      linarith
    refine h1.trans ?_
    calc ((100 : ℝ) ^ 2 * n / l ^ 2 - 1) * (Y / 10000)
        ≤ 3 * 100 / l * (8 * (1.03 * ρ ^ 2) / 10000) := by
          refine mul_le_mul hA1 (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity)
            (by positivity)
          linarith
      _ = 3 * 100 * 8 * 1.03 / 10000 * (ρ ^ 2 / l) := by ring
      _ ≤ ρ / 2 * (ρ ^ 2 / l) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ρ ^ 3 / l / 2 := by ring

/-- The second line of (63.3) [disp:localize:3], §63.4 [ss:localize:4], from the row estimate and
the upper bound of the mean of the restricted row. -/
private theorem localize_second {C η : ℝ} (hκ : 1000 ≤ κ) (h : LocPrem L D₁ c₁ κ ρ m₀ m s t ν)
    (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hrow : ∀ c, ∫ ω, |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)| ∂coupleLaw s t ν m₀ m ≤ C * η)
    (hY : ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀ ≤
      (100 : ℝ) ^ 2 * startEnergy s.pure t ν m₀) {l : ℕ} (z : Site (100 * m)) (hl : ρ ≤ l)
    (hl' : l ≤ 100 * m) :
    ∫ w, max (boxAvg (100 * m) l (siteEnergy (startUnits s t m w)) z -
      startEnergy s.pure t ν m₀) 0 ∂startLaw s t ν m ≤ (C + 1) * (η + ρ ^ 3 / l) := by
  classical
  obtain ⟨hk₀, hk⟩ := localize_fit hκ h
  obtain ⟨hμ, hm, -⟩ := coupleLaw_map (m₀ := m₀) h.law h.prob h.shift hk₀ hk
  set F := startEnergy s.pure t ν m₀
  set μ := coupleLaw s t ν m₀ m
  have hsum := localize_sum hκ h (Finset.univ.filter fun c : Site m =>
    unitCentre 100 m c ∈ boxSq (100 * m) l z)
  have hρ6 : 1000000 ≤ ρ := le_trans (by nlinarith) h.rad
  have hl100 : 100 ≤ l := by
    have : ((100 : ℕ) : ℝ) ≤ l := by
      push_cast
      linarith
    exact_mod_cast this
  have hcard := centres_card hl100 hl' z
  simp only [localize_box h.law h.prob h.shift l z]
  have bY := fun c => (localize_near hκ h c).2.1
  have eY := (localize_near hκ h 0).2.2
  set Y := ∫ w, nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 w ∂startLaw s.pure t ν m₀
  have iY : ∀ c, Integrable (fun ω => nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω))
      μ := fun c =>
    Integrable.of_bound (localize_near hκ h c).1.aestronglyMeasurable (8 * (⌈ρ⌉₊ : ℝ) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (bY c ω).1]
        exact (bY c ω).2)
  have hY₀ : 0 ≤ Y ∧ Y ≤ 8 * (⌈ρ⌉₊ : ℝ) ^ 2 := by
    rw [← eY]
    refine ⟨integral_nonneg fun ω => (bY 0 ω).1, ?_⟩
    have h1 := integral_mono (iY 0) (integrable_const (8 * (⌈ρ⌉₊ : ℝ) ^ 2)) fun ω => (bY 0 ω).2
    simpa using h1
  rw [Nat.cast_ofNat] at hcard
  obtain ⟨n1, n2, n3⟩ := localize_num (n := ((Finset.univ.filter fun c : Site m =>
    unitCentre 100 m c ∈ boxSq (100 * m) l z).card : ℝ)) hκ h.rad hl
    (by convert hcard) hY₀.1 hY₀.2 hY
  set T := Finset.univ.filter fun c : Site m => unitCentre 100 m c ∈ boxSq (100 * m) l z
  set a : ℝ := ((l : ℝ) ^ 2)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  -- The mean under the mixed law is the mean under the product law.
  have hf : Measurable fun (ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample)) d =>
      (ω d).1 := Measurable.of_eval fun d => measurable_fst.comp (measurable_pi_apply d)
  have hG : Measurable fun w : Site m → t.Sample =>
      max (a * (∑ c ∈ T, rowEnergy s t m c w) - F) 0 :=
    (((Finset.measurable_sum _ fun c _ => rowEnergy_measurable s t m c).const_mul a).sub
      measurable_const).max measurable_const
  rw [← hm, integral_map hf.aemeasurable hG.aestronglyMeasurable]
  have i1 : ∀ c, Integrable (fun ω => |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)|) μ := fun c =>
    ((localize_row hκ h c).1.sub (iY c)).abs
  have i2 : Integrable (fun ω => |∑ c ∈ T,
      (nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) - Y)|) μ :=
    (integrable_finsetSum _ fun c _ => (iY c).sub (integrable_const Y)).abs
  have i3 : Integrable (fun ω => a * ∑ c ∈ T, |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)|) μ :=
    (integrable_finsetSum _ fun c _ => i1 c).const_mul a
  have hpt : ∀ ω : Site m → t.Sample × t.Sample × (Site m₀ → t.Sample),
      max (a * (∑ c ∈ T, rowEnergy s t m c (fun d => (ω d).1)) - F) 0 ≤
        a * (∑ c ∈ T, |rowEnergy s t m c (fun d => (ω d).1) -
            nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)|) +
          a * |∑ c ∈ T, (nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) - Y)| +
          max (a * (T.card * Y) - F) 0 := by
    intro ω
    set A := ∑ c ∈ T, |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)| with hA
    set S := ∑ c ∈ T, (nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) - Y) with hS
    have h1 : ∑ c ∈ T, rowEnergy s t m c (fun d => (ω d).1) ≤ A + |S| + T.card * Y := by
      have h2 : ∑ c ∈ T, rowEnergy s t m c (fun d => (ω d).1) =
          (∑ c ∈ T, (rowEnergy s t m c (fun d => (ω d).1) -
            nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω))) + S + T.card * Y := by
        rw [hS, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      have h3 := Finset.sum_le_sum fun c (_ : c ∈ T) =>
        le_abs_self (rowEnergy s t m c (fun d => (ω d).1) -
          nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω))
      rw [h2]
      linarith [le_abs_self S]
    have h2 := mul_le_mul_of_nonneg_left h1 ha0
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun c _ => abs_nonneg _
    have h3 : 0 ≤ a * A := mul_nonneg ha0 hA0
    have h4 : 0 ≤ a * |S| := mul_nonneg ha0 (abs_nonneg _)
    rw [mul_add, mul_add] at h2
    refine max_le ?_ (by positivity)
    linarith [le_max_left (a * (T.card * Y) - F) 0]
  have i4 : Integrable (fun ω => a * (∑ c ∈ T, |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)|) +
        a * |∑ c ∈ T, (nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω) - Y)|) μ :=
    i3.add (i2.const_mul a)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _)
    (i4.add (integrable_const (max (a * (T.card * Y) - F) 0))) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' i4 (integrable_const _), integral_add i3 (i2.const_mul a),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun c _ => i1 c, integral_const,
    probReal_univ, one_smul]
  have h1 : a * ∑ c ∈ T, ∫ ω, |rowEnergy s t m c (fun d => (ω d).1) -
      nearEnergy ⌈ρ⌉₊ s.pure t m₀ 0 (pureNear ⌈ρ / 50⌉₊ c ω)| ∂μ ≤ C * η := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul T _ _ fun c _ => hrow c)
      ha0).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hC hη) n1
  have h2 := (mul_le_mul_of_nonneg_left hsum ha0).trans n2
  have h3 : 0 ≤ ρ ^ 3 / l := by positivity
  have h4 := mul_nonneg hC h3
  linarith

end Coupling

/-- (63.3) [disp:localize:3]: the time-zero energy of the mixed law on the side `100 m` against that
of the pure law on the side `100 m₀`, in either order of the sides, and the positive excess of its
averages over squares of side `l ≥ ρ`. The screen of the pure law is asked on its own torus only,
with an exponent `D₁` that depends on `L` and `D`. With `p' = 0` it compares two sides of one pure
law. -/
theorem localize (L D : ℝ) (hL : 0 < L) (hD : 0 < D) :
    ∃ D₁ C c₁ κ₀ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ κ ρ : ℝ, κ₀ ≤ κ → κ ^ 2 ≤ ρ →
    ∀ (q m₀ m rc : ℕ) [NeZero q] [NeZero m₀] [NeZero m] (s : TileScale) (t : Tile 100 q)
      (ν : Measure ℝ) (p' σ' Λ' : ℝ) (L₁ Lc : TileField (100 * q) → ℝ≥0∞),
      ((100 * m₀ * q : ℕ) : ℝ) ≤ Real.exp (L * κ) → ((100 * m * q : ℕ) : ℝ) ≤ Real.exp (L * κ) →
      1 ≤ s.M → s.M ≤ Real.exp (L * κ) → |s.E| ≤ 8 → 8 * ρ ≤ (100 * m₀ : ℕ) →
      8 * ρ ≤ (100 * m : ℕ) → ρ ^ 4 * p' ≤ c₁ → σ' ≤ 1 → t.IsTileLaw s → s.p' = 0 →
      (t.withLate L₁ Lc).IsTileLaw (s.withLate p' σ' Λ' rc) → IsProbabilityMeasure ν →
      (∀ᵐ y ∂ν, |y| ≤ s.R) →
      (∀ x y : Site (100 * m₀ * q), ρ / (100 * ⌈κ⌉₊) ≤ unitDist x y →
        ∫ w, ‖startProbe s t m₀ x y w x y‖ ^ 2 ∂startLaw s t ν m₀ ≤ Real.exp (-(D₁ * κ))) →
      let s' := s.withLate p' σ' Λ' rc
      let t' := t.withLate L₁ Lc
      let η := locError D κ ρ p' (100 * m₀) (100 * m)
      |startEnergy s' t' ν m - startEnergy s t ν m₀| ≤ C * η ∧
        ∀ (l : ℕ) (z : Site (100 * m)), ρ ≤ l → l ≤ 100 * m →
          ∫ w, max (boxAvg (100 * m) l (siteEnergy (startUnits s' t' m w)) z -
            startEnergy s t ν m₀) 0 ∂startLaw s' t' ν m ≤ C * (η + ρ ^ 3 / l) := by
  obtain ⟨D₁, C, c₁, κ₁, -, hC, hc₁, hrow⟩ := row_couple L D hL hD
  obtain ⟨D₂, κ₂, -, hmean⟩ := pure_mean L D hL hD
  refine ⟨max D₁ D₂, C + 1, c₁, max 1000 (max κ₁ κ₂), by linarith, hc₁, ?_⟩
  intro κ ρ hκ hρ q m₀ m rc _ _ _ s t ν p' σ' Λ' L₁ Lc h₀ h₁ hM hM' hE r₀ r₁ hr hσ hs hp hs' hν hR
    hscr
  have k0 : 1000 ≤ κ := (le_max_left _ _).trans hκ
  have k1 : κ₁ ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have k2 : κ₂ ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hκ0 : 0 ≤ κ := by linarith
  have hδ : 0 ≤ p' := by simpa only [TileScale.withLate] using hs'.late_nonneg.1
  obtain ⟨H₁, eF⟩ := localize_prem (le_max_left D₁ D₂) hκ0 hρ h₀ h₁ hM hM' hE r₀ r₁ hr hσ hs hp hs'
    hν hR hscr
  obtain ⟨H₂, -⟩ := localize_prem (le_max_right D₁ D₂) hκ0 hρ h₀ h₁ hM hM' hE r₀ r₁ hr hσ hs hp hs'
    hν hR hscr
  have hrow' := hrow κ ρ k1 q m₀ m _ _ ν H₁
  have hY := hmean c₁ κ ρ k2 q m₀ m _ _ ν H₂
  have ep : (s.withLate p' σ' Λ' rc).p' = p' := by simp only [TileScale.withLate]
  rw [ep] at hrow'
  dsimp only at hY ⊢
  rw [← eF]
  have hη : Real.exp (-(D * κ)) ≤ locError D κ ρ p' (100 * m₀) (100 * m) := by
    unfold locError
    have h1 : 0 ≤ ρ ^ 4 / ((min (100 * m₀) (100 * m) : ℕ) : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ p' * ρ ^ 4 := by positivity
    linarith
  have hη0 := (Real.exp_pos (-(D * κ))).le.trans hη
  exact ⟨localize_first k0 H₁ hC.le hη hη0 (hrow' 0) hY,
    fun l z hl hl' => localize_second k0 H₁ hC.le hη0 hrow' hY.1 z hl hl'⟩

end AndersonEdge
