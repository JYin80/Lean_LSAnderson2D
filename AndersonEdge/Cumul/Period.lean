module

public import AndersonEdge.Cumul.Cutoff
public import AndersonEdge.Cumul.Local

/-!
# The change of period

The comparison of the cumulative counts at one mesh on a large torus or the plane with those on a
torus of scaled side about `R`, in both directions, §74 [pow:sec]. The parameters `R` and `s` are
independent here.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The matrix of §74 at the energy `B_h`. -/
private theorem period_herm {l : ℕ} [NeZero l] (sg h : ℝ) (V : Site l → ℝ) :
    (torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) V).IsHermitian := torusK_isHermitian _ _ _ _ V

/-- The mean over the large torus of a function of the field in one square is its mean over the
torus with the side of the square. -/
private theorem period_mean_tile {L n q : ℕ} [NeZero L] [NeZero n] (hq : q * n ≤ L)
    (i : Fin q × Fin q) {F : (Site n → ℝ) → ℝ≥0∞} (hF : AEMeasurable F (noiseLaw n)) :
    AEMeasurable (fun V : Site L → ℝ => F fun b => V (tileSite L (b, i))) (noiseLaw L) ∧
      ∫⁻ V : Site L → ℝ, F (fun b => V (tileSite L (b, i))) ∂noiseLaw L =
        ∫⁻ W, F W ∂noiseLaw n := by
  have h := tileSite_noise hq i
  refine ⟨hF.comp_quasiMeasurePreserving h.quasiMeasurePreserving, ?_⟩
  have h2 : AEMeasurable F (Measure.map (fun (V : Site L → ℝ) (a : Site n) =>
    V (tileSite L (a, i))) (noiseLaw L)) := by rwa [h.map_eq]
  rw [← lintegral_map' h2 h.measurable.aemeasurable, h.map_eq]

/-- The count up to `v` is almost everywhere measurable in the field. -/
private theorem period_count_meas {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (v : ℝ) : AEMeasurable (fun V : Site l → ℝ => (specCount (period_herm sg h V) v : ℝ≥0∞))
      (noiseLaw l) := by
  have h1 := (specMass_aemeasurable (l := l) hsg hh (measurableSet_Iic (a := v))).1
  refine h1.congr (ae_of_all _ fun V => ?_)
  exact congrArg _ (specCount_split (period_herm sg h V) 0 v).1.symm

/-- The numbers of `η = R^{-1/5}`: `0 < η ≤ 1/2`, `η⁻² / R = R^{-3/5}` and `1/R ≤ R^{-3/5}`. -/
private theorem period_eta {R : ℝ} (hR : 32 ≤ R) :
    0 < R ^ (-(1 / 5) : ℝ) ∧ R ^ (-(1 / 5) : ℝ) ≤ 1 / 2 ∧
    ((R ^ (-(1 / 5) : ℝ)) ^ 2)⁻¹ * (1 / R) = R ^ (-(3 / 5) : ℝ) ∧
      1 / R ≤ R ^ (-(3 / 5) : ℝ) := by
  have hR0 : 0 < R := by linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hR (by norm_num)).trans (le_of_eq ?_)
    rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_neg hR0.le,
      show 1 / R = R ^ (-1 : ℝ) by rw [one_div, Real.rpow_neg_one], ← Real.rpow_add hR0]
    norm_num
  · rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- The numbers of the geometry: `n h ≥ R/2`, `n/L ≤ 2/R`. -/
private theorem period_side {h R : ℝ} {L n : ℕ} [NeZero n] (hh : 0 < h) (hh1 : h ≤ 1) (hR : 32 ≤ R)
    (hn : |n * h - R| ≤ 2 * h) (hL : R ^ 2 ≤ L * h) :
    R / 2 ≤ n * h ∧ n * h ≤ 2 * R ∧ n ≤ L ∧ (n : ℝ) / L ≤ 2 / R ∧ (0 : ℝ) < L := by
  have h1 := abs_le.1 hn
  have hL0 : (0 : ℝ) < L := by
    by_contra h0
    have : (L : ℝ) * h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hh.le
    nlinarith
  have h2 : (n : ℝ) * h ≤ 2 * R := by linarith [h1.2]
  have h3 : (n : ℝ) * R ≤ 2 * L := by
    refine le_of_mul_le_mul_right ?_ hh
    nlinarith
  refine ⟨by linarith [h1.1], h2, ?_, ?_, hL0⟩
  · have : (n : ℝ) ≤ L := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  · rw [div_le_div_iff₀ hL0 (by linarith)]
    exact h3

/-- From the large torus to the period, for both signs on the large torus and every parity: the
collar and the strips have the fraction `O(1/R)`, and the removed eigenspaces cost `O(s R^{-3/5})`,
§74 [pow:sec]. -/
theorem period_torus_le : ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ R₀ ∧ ∀ sg h R s v : ℝ,
    IsEdgeSign sg → 0 < h → h ≤ 1 → R₀ ≤ R → 1 ≤ s → 0 ≤ v → v ≤ 2 * s →
    ∀ (L n : ℕ) [NeZero L] [NeZero n], |n * h - R| ≤ 2 * h → R ^ 2 ≤ L * h →
      cumCount (Space.torus L (NeZero.pos L)) sg h v ≤
        cumCount (Space.torus n (NeZero.pos n)) 1 h (v + C * s * R ^ (-(1 / 5) : ℝ)) +
          ENNReal.ofReal (C * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(c * s)))) := by
  obtain ⟨c, C, r₀, hc, hC, hr₀, hap⟩ := cumCount_apriori
  obtain ⟨D, hD, hcol⟩ := collar_mean
  refine ⟨3 * c, C + 7 + D * 96, max 32 (2 * r₀), by positivity, by positivity, by
    linarith [le_max_left 32 (2 * r₀)], ?_⟩
  intro sg h R s v hsg hh hh1 hR hs hv hv2 L n _ _ hn hL
  have hR32 := (le_max_left _ _).trans hR
  have hRr := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  obtain ⟨g1, g2, g3, g4, hL0⟩ := period_side (L := L) hh hh1 hR32 hn hL
  obtain ⟨t1, t2, t3, t4⟩ := period_eta hR32
  set η := R ^ (-(1 / 5) : ℝ) with hη
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set q := L / n with hqd
  have hq : q * n ≤ L := Nat.div_mul_le_self L n
  have hqr : (q : ℝ) * n ≤ L := by exact_mod_cast hq
  have hLr : r₀ ≤ L * h := by nlinarith
  set w := periodLevel (3 * s) v η with hw
  have hwl : w ≤ v + 7 * s * η := periodLevel_le hs hv hv2 t1.le t2
  -- The inequality at every sample, with values in `[0, ∞]`.
  have pt : ∀ V : Site L → ℝ, (specCount (period_herm sg h V) v : ℝ≥0∞) ≤
      specCount (period_herm sg h V) (-(3 * s)) +
        ((∑ i : Fin q × Fin q,
          (specCount (period_herm 1 h fun b : Site n => V (tileSite L (b, i))) w : ℝ≥0∞)) +
        ENNReal.ofReal ((η ^ 2)⁻¹) * ∑ x ∈ torusCollar L n q h, ENNReal.ofReal
          (specMass (period_herm sg h V) (Set.Icc (-(3 * s)) v) x)) := fun V => by
    have k1 := (specCount_split (period_herm sg h V) (3 * s) v).2.2
    have k2 := period_down (η := η) hsg hh hq (shiftedEdge h) V (a := 3 * s) (by linarith) hv t1
      (by linarith)
    have k3 : (specIn (period_herm sg h V) (Set.Icc (-(3 * s)) v) : ℝ≥0∞) ≤ ENNReal.ofReal
        ((∑ i : Fin q × Fin q,
          (specCount (period_herm 1 h fun b : Site n => V (tileSite L (b, i))) w : ℝ)) +
          (η ^ 2)⁻¹ * ∑ x ∈ torusCollar L n q h,
            specMass (period_herm sg h V) (Set.Icc (-(3 * s)) v) x) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal k2
    have k4 : ∀ x, 0 ≤ specMass (period_herm sg h V) (Set.Icc (-(3 * s)) v) x := fun x =>
      ((specMass_sum (period_herm sg h V) _).2 x).1
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => k4 x)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun x _ => k4 x),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _] at k3
    simp only [ENNReal.ofReal_natCast] at k3
    calc (specCount (period_herm sg h V) v : ℝ≥0∞)
        ≤ ((specCount (period_herm sg h V) (-(3 * s)) +
            specIn (period_herm sg h V) (Set.Icc (-(3 * s)) v) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast k1
      _ ≤ _ := by push_cast; exact add_le_add_right k3 _
  have hmain := lintegral_mono (μ := noiseLaw L) pt
  have m1 := period_count_meas (l := L) hsg hh (-(3 * s))
  have m2 : ∀ i : Fin q × Fin q, AEMeasurable (fun V : Site L → ℝ =>
      (specCount (period_herm 1 h fun b : Site n => V (tileSite L (b, i))) w : ℝ≥0∞))
        (noiseLaw L) := fun i =>
    (period_mean_tile hq i (period_count_meas (l := n) (Or.inl rfl) hh w)).1
  rw [lintegral_add_left' m1, lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun i _ => m2 i),
    lintegral_finsetSum' _ (fun i _ => m2 i), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    at hmain
  have m3 : ∀ i : Fin q × Fin q, ∫⁻ V : Site L → ℝ,
      (specCount (period_herm 1 h fun b : Site n => V (tileSite L (b, i))) w : ℝ≥0∞) ∂noiseLaw L =
      ∫⁻ W : Site n → ℝ, (specCount (period_herm 1 h W) w : ℝ≥0∞) ∂noiseLaw n := fun i =>
    (period_mean_tile hq i (period_count_meas (l := n) (Or.inl rfl) hh w)).2
  simp only [m3, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at hmain
  have hmain' := mul_le_mul_right hmain (ENNReal.ofReal (((L * h) ^ 2)⁻¹))
  rw [← cumCount_torus hsg hh v, mul_add, mul_add, ← cumCount_torus hsg hh (-(3 * s))] at hmain'
  refine hmain'.trans ?_
  -- The deep levels, the squares and the collar.
  have b1 := (hap sg h hsg hh hh1 L hLr).1 (3 * s) (by linarith)
  have b2 : ENNReal.ofReal (((L * h) ^ 2)⁻¹) * (((q * q : ℕ) : ℝ≥0∞) *
      ∫⁻ W : Site n → ℝ, (specCount (period_herm 1 h W) w : ℝ≥0∞) ∂noiseLaw n) ≤
        cumCount (Space.torus n (NeZero.pos n)) 1 h w := by
    rw [cumCount_torus (Or.inl rfl) hh w, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [mul_pow, mul_pow, mul_inv, mul_inv]
    have : ((L : ℝ) ^ 2)⁻¹ * (q * q) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (q : ℝ) * q * (n : ℝ) ^ 2 = ((q : ℝ) * n) ^ 2 := by ring
        _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hqr 2
    calc ((L : ℝ) ^ 2)⁻¹ * (h ^ 2)⁻¹ * (q * q) = ((L : ℝ) ^ 2)⁻¹ * (q * q) * (h ^ 2)⁻¹ := by ring
      _ ≤ _ := by gcongr
  have b3 : ENNReal.ofReal (((L * h) ^ 2)⁻¹) * (ENNReal.ofReal ((η ^ 2)⁻¹) *
      ∫⁻ V : Site L → ℝ, ∑ x ∈ torusCollar L n q h, ENNReal.ofReal
        (specMass (period_herm sg h V) (Set.Icc (-(3 * s)) v) x) ∂noiseLaw L) ≤
        ENNReal.ofReal (D * 96 * (s * R ^ (-(3 / 5) : ℝ))) := by
    rw [mul_left_comm]
    refine (mul_le_mul_right (hcol sg h hsg hh hh1 L (hr₀.trans hLr) (torusCollar L n q h) (3 * s)
      v hv) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 := (collar_card (L := L) (n := n) hh hh1).2 g3
    have k2 : ((torusCollar L n q h).card : ℝ) / (L : ℝ) ^ 2 ≤ 32 / R := by
      calc ((torusCollar L n q h).card : ℝ) / (L : ℝ) ^ 2
          ≤ (14 * ((L : ℝ) ^ 2 / (n * h)) + 2 * (L * n)) / (L : ℝ) ^ 2 := by gcongr
        _ = 14 / (n * h) + 2 * ((n : ℝ) / L) := by field_simp
        _ ≤ 14 / (R / 2) + 2 * (2 / R) := by gcongr
        _ = 32 / R := by field_simp; norm_num
    calc (η ^ 2)⁻¹ * (D * (1 + v) * (((torusCollar L n q h).card : ℝ) / (L : ℝ) ^ 2))
        ≤ (η ^ 2)⁻¹ * (D * (3 * s) * (32 / R)) := by gcongr; linarith
      _ = D * 96 * (s * ((η ^ 2)⁻¹ * (1 / R))) := by ring
      _ = _ := by rw [t3]
  refine (add_le_add b1 (add_le_add b2 b3)).trans ?_
  have b4 := (cumCount_mono (Space.torus n (NeZero.pos n)) (Or.inl rfl : IsEdgeSign 1) hh).1
    (show w ≤ v + (C + 7 + D * 96) * s * η by
      have : 0 ≤ (C + D * 96) * (s * η) := by positivity
      nlinarith)
  rw [add_left_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add b4 (ENNReal.ofReal_le_ofReal ?_)
  have e1 : -(c * (3 * s)) = -(3 * c * s) := by ring
  rw [e1]
  have x1 : 0 ≤ (7 + D * 96) * Real.exp (-(3 * c * s)) := by positivity
  have x2 : 0 ≤ (C + 7) * (s * R ^ (-(3 / 5) : ℝ)) := by positivity
  nlinarith

/-- From the period to the large torus, §74 [pow:sec]. The missing area costs `O(s R / (L h))`,
which is at most `O(s R^{-1})`. -/
theorem period_torus_ge : ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ R₀ ∧ ∀ sg h R s v : ℝ,
    IsEdgeSign sg → 0 < h → h ≤ 1 → R₀ ≤ R → 1 ≤ s → 0 ≤ v → v ≤ 2 * s →
    ∀ (L n : ℕ) [NeZero L] [NeZero n], |n * h - R| ≤ 2 * h → R ^ 2 ≤ L * h →
      cumCount (Space.torus n (NeZero.pos n)) 1 h v ≤
        cumCount (Space.torus L (NeZero.pos L)) sg h (v + C * s * R ^ (-(1 / 5) : ℝ)) +
          ENNReal.ofReal (C * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(c * s)))) := by
  obtain ⟨c, C, r₀, hc, hC, hr₀, hap⟩ := cumCount_apriori
  obtain ⟨D, hD, hcol⟩ := collar_mean
  refine ⟨3 * c, 13 * C + 7 + D * 84, max 32 (2 * r₀), by positivity, by positivity, by
    linarith [le_max_left 32 (2 * r₀)], ?_⟩
  intro sg h R s v hsg hh hh1 hR hs hv hv2 L n _ _ hn hL
  have hR32 := (le_max_left _ _).trans hR
  have hRr := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  obtain ⟨g1, g2, g3, g4, hL0⟩ := period_side (L := L) hh hh1 hR32 hn hL
  obtain ⟨t1, t2, t3, t4⟩ := period_eta hR32
  set η := R ^ (-(1 / 5) : ℝ) with hη
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set q := L / n with hqd
  have hq : q * n ≤ L := Nat.div_mul_le_self L n
  have hqr : (q : ℝ) * n ≤ L := by exact_mod_cast hq
  have hqL : (L : ℝ) ≤ q * n + n := by
    have h1 := Nat.div_add_mod L n
    have h2 := Nat.mod_lt L (Nat.pos_of_ne_zero (NeZero.ne n))
    have h3 : L ≤ q * n + n := by rw [mul_comm q n, hqd]; omega
    exact_mod_cast h3
  have hnr : r₀ ≤ n * h := by linarith
  set w := periodLevel (3 * s) v η with hw
  have hwl : w ≤ v + 7 * s * η := periodLevel_le hs hv hv2 t1.le t2
  set F : (Site n → ℝ) → ℝ≥0∞ := fun W => (specCount (period_herm 1 h W) v : ℝ≥0∞) with hF
  set G : (Site n → ℝ) → ℝ≥0∞ := fun W => (specCount (period_herm 1 h W) (-(3 * s)) : ℝ≥0∞) with hG
  set P : (Site n → ℝ) → ℝ≥0∞ := fun W => ∑ b ∈ tileCollar n h, ENNReal.ofReal
    (specMass (period_herm 1 h W) (Set.Icc (-(3 * s)) v) b) with hP
  have mF : AEMeasurable F (noiseLaw n) := period_count_meas (Or.inl rfl) hh v
  have mG : AEMeasurable G (noiseLaw n) := period_count_meas (Or.inl rfl) hh _
  have mP : AEMeasurable P (noiseLaw n) := Finset.aemeasurable_fun_sum _ fun b _ =>
    (specMass_aemeasurable (l := n) (Or.inl rfl) hh measurableSet_Icc).2 b
  -- The inequality at every sample, with values in `[0, ∞]`.
  have pt : ∀ V : Site L → ℝ, ∑ i : Fin q × Fin q, F (fun b => V (tileSite L (b, i))) ≤
      (∑ i : Fin q × Fin q, G (fun b => V (tileSite L (b, i)))) +
        (ENNReal.ofReal ((η ^ 2)⁻¹) * (∑ i : Fin q × Fin q, P (fun b => V (tileSite L (b, i)))) +
          (specCount (period_herm sg h V) w : ℝ≥0∞)) := fun V => by
    have k1 : ∀ i : Fin q × Fin q, F (fun b => V (tileSite L (b, i))) ≤
        G (fun b => V (tileSite L (b, i))) + (specIn (period_herm 1 h fun b : Site n =>
          V (tileSite L (b, i))) (Set.Icc (-(3 * s)) v) : ℝ≥0∞) := fun i => by
      have := (specCount_split (period_herm 1 h fun b : Site n => V (tileSite L (b, i)))
        (3 * s) v).2.2
      simp only [hF, hG]
      exact_mod_cast this
    have k2 := period_up (η := η) (n := n) (q := q) hsg hh hq (shiftedEdge h) V (a := 3 * s)
      (by linarith) hv t1 (by linarith)
    have k4 : ∀ (i : Fin q × Fin q) x, 0 ≤ specMass (period_herm 1 h fun b : Site n =>
        V (tileSite L (b, i))) (Set.Icc (-(3 * s)) v) x := fun i x =>
      ((specMass_sum (period_herm 1 h _) _).2 x).1
    have k3 := ENNReal.ofReal_le_ofReal k2
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => k4 i x)),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun x _ => k4 i x),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _] at k3
    simp only [ENNReal.ofReal_natCast] at k3
    refine (Finset.sum_le_sum fun i _ => k1 i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add_right (k3.trans_eq ?_) _
    rw [add_comm]
    refine congrArg (· + _) (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    exact ENNReal.ofReal_sum_of_nonneg fun x _ => k4 i x
  have hmain := lintegral_mono (μ := noiseLaw L) pt
  have mm : ∀ {H : (Site n → ℝ) → ℝ≥0∞}, AEMeasurable H (noiseLaw n) →
      AEMeasurable (fun V : Site L → ℝ => ∑ i : Fin q × Fin q,
        H (fun b => V (tileSite L (b, i)))) (noiseLaw L) ∧
      ∫⁻ V : Site L → ℝ, ∑ i : Fin q × Fin q, H (fun b => V (tileSite L (b, i))) ∂noiseLaw L =
        ((q * q : ℕ) : ℝ≥0∞) * ∫⁻ W, H W ∂noiseLaw n := fun {H} mH => by
    refine ⟨Finset.aemeasurable_fun_sum _ fun i _ => (period_mean_tile hq i mH).1, ?_⟩
    rw [lintegral_finsetSum' _ (fun i _ => (period_mean_tile hq i mH).1)]
    simp only [(period_mean_tile hq _ mH).2, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
  rw [lintegral_add_left' (mm mG).1, lintegral_add_left' ((mm mP).1.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (mm mF).2, (mm mG).2, (mm mP).2] at hmain
  have hmain' := mul_le_mul_right hmain (ENNReal.ofReal (((L * h) ^ 2)⁻¹))
  rw [mul_add, mul_add, ← cumCount_torus hsg hh w] at hmain'
  -- The fraction `κ = (q n / L)²` of the area covered by the squares.
  set κ : ℝ := ((q * n : ℝ) / L) ^ 2 with hκ
  have hκ1 : κ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hL0).2 hqr)
  have hκ0 : 1 - 4 / R ≤ κ := by
    have h1 : 1 - (n : ℝ) / L ≤ (q * n : ℝ) / L := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL0]; linarith
    have h2 : 0 ≤ 1 - 2 / R := by
      rw [sub_nonneg, div_le_one hR0]; linarith
    have h3 : 1 - 2 / R ≤ (q * n : ℝ) / L := by linarith
    have h4 : (1 - 2 / R) ^ 2 ≤ κ := pow_le_pow_left₀ h2 h3 2
    have h5 : (1 - 2 / R) ^ 2 = 1 - 4 / R + (2 / R) ^ 2 := by ring
    linarith [sq_nonneg (2 / R)]
  have area : ∀ T : ℝ≥0∞, ENNReal.ofReal (((L * h) ^ 2)⁻¹) * (((q * q : ℕ) : ℝ≥0∞) * T) =
      ENNReal.ofReal κ * (ENNReal.ofReal (((n * h) ^ 2)⁻¹) * T) := fun T => by
    have e : ((L * h) ^ 2)⁻¹ * ((q * q : ℕ) : ℝ) = κ * ((n * h) ^ 2)⁻¹ := by
      rw [hκ]
      push_cast
      field_simp
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), e]
  have cF := cumCount_torus (l := n) (Or.inl rfl : IsEdgeSign 1) hh v
  have cG := cumCount_torus (l := n) (Or.inl rfl : IsEdgeSign 1) hh (-(3 * s))
  rw [area, area, ← cF, ← cG, mul_left_comm, area] at hmain'
  obtain ⟨a1, a2⟩ := hap 1 h (Or.inl rfl) hh hh1 n hnr
  have b1 := a1 (3 * s) (by linarith)
  have b5 := (a2 v hv).1
  have b3 : ENNReal.ofReal ((η ^ 2)⁻¹) * (ENNReal.ofReal κ * (ENNReal.ofReal (((n * h) ^ 2)⁻¹) *
      ∫⁻ W, P W ∂noiseLaw n)) ≤ ENNReal.ofReal (D * 84 * (s * R ^ (-(3 / 5) : ℝ))) := by
    refine (mul_le_mul_right ((mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hκ1)).trans
      (hcol 1 h (Or.inl rfl) hh hh1 n (hr₀.trans hnr) (tileCollar n h) (3 * s) v hv)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 := (collar_card (L := L) (n := n) hh hh1).1
    have k2 : ((tileCollar n h).card : ℝ) / (n : ℝ) ^ 2 ≤ 28 / R := by
      calc ((tileCollar n h).card : ℝ) / (n : ℝ) ^ 2 ≤ (14 * (n / h)) / (n : ℝ) ^ 2 := by gcongr
        _ = 14 / (n * h) := by field_simp
        _ ≤ 14 / (R / 2) := by gcongr
        _ = 28 / R := by field_simp; norm_num
    calc (η ^ 2)⁻¹ * (D * (1 + v) * (((tileCollar n h).card : ℝ) / (n : ℝ) ^ 2))
        ≤ (η ^ 2)⁻¹ * (D * (3 * s) * (28 / R)) := by gcongr; linarith
      _ = D * 84 * (s * ((η ^ 2)⁻¹ * (1 / R))) := by ring
      _ = _ := by rw [t3]
  -- The missing area.
  have b6 : cumCount (Space.torus n (NeZero.pos n)) 1 h v ≤
      ENNReal.ofReal κ * cumCount (Space.torus n (NeZero.pos n)) 1 h v +
        ENNReal.ofReal (4 / R * (C * (3 * s))) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal κ + ENNReal.ofReal (4 / R) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc cumCount (Space.torus n (NeZero.pos n)) 1 h v
        ≤ (ENNReal.ofReal κ + ENNReal.ofReal (4 / R)) *
            cumCount (Space.torus n (NeZero.pos n)) 1 h v := le_mul_of_one_le_left' h1
      _ ≤ _ := by
        rw [add_mul, ENNReal.ofReal_mul (by positivity)]
        refine add_le_add_right (mul_le_mul_right (b5.trans (ENNReal.ofReal_le_ofReal ?_)) _) _
        gcongr
        linarith
  refine b6.trans ((add_le_add_left (hmain'.trans (add_le_add
    ((mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hκ1)).trans b1)
      (add_le_add_left b3 _))) _).trans ?_)
  have b4 := (cumCount_mono (Space.torus L (NeZero.pos L)) hsg hh).1
    (show w ≤ v + (13 * C + 7 + D * 84) * s * η by
      have : 0 ≤ (13 * C + D * 84) * (s * η) := by positivity
      nlinarith)
  rw [← add_assoc, add_right_comm, add_comm, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add b4 (ENNReal.ofReal_le_ofReal ?_)
  have e1 : -(c * (3 * s)) = -(3 * c * s) := by ring
  rw [e1]
  have x1 : 0 ≤ (12 * C + 7 + D * 84) * Real.exp (-(3 * c * s)) := by positivity
  have x2 : 0 ≤ (C + 7) * (s * R ^ (-(3 / 5) : ℝ)) := by positivity
  have x3 : 4 / R * (C * (3 * s)) ≤ 12 * C * (s * R ^ (-(3 / 5) : ℝ)) := by
    calc 4 / R * (C * (3 * s)) = 12 * C * (s * (1 / R)) := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-- The change of period of §74 [pow:sec] in both directions, on every torus of scaled side at least
`R²` and on the plane, for both signs. -/
theorem period_change : ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ R₀ ∧ ∀ sg h R s v : ℝ,
    IsEdgeSign sg → 0 < h → h ≤ 1 → R₀ ≤ R → 1 ≤ s → 0 ≤ v → v ≤ 2 * s →
    ∀ (X : Space), X.SideGE (R ^ 2 / h) → ∀ (n : ℕ) [NeZero n], |n * h - R| ≤ 2 * h →
      cumCount X sg h v ≤
        cumCount (Space.torus n (NeZero.pos n)) 1 h (v + C * s * R ^ (-(1 / 5) : ℝ)) +
          ENNReal.ofReal (C * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(c * s)))) ∧
      cumCount (Space.torus n (NeZero.pos n)) 1 h v ≤
        cumCount X sg h (v + C * s * R ^ (-(1 / 5) : ℝ)) +
          ENNReal.ofReal (C * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(c * s)))) := by
  obtain ⟨c₁, C₁, R₁, hc₁, hC₁, hR₁, h1⟩ := period_torus_le
  obtain ⟨c₂, C₂, R₂, hc₂, hC₂, hR₂, h2⟩ := period_torus_ge
  have key : ∀ sg h R s v : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 → max R₁ R₂ ≤ R → 1 ≤ s → 0 ≤ v →
      v ≤ 2 * s → ∀ (L n : ℕ) [NeZero L] [NeZero n], |n * h - R| ≤ 2 * h → R ^ 2 ≤ L * h →
      cumCount (Space.torus L (NeZero.pos L)) sg h v ≤
        cumCount (Space.torus n (NeZero.pos n)) 1 h (v + max C₁ C₂ * s * R ^ (-(1 / 5) : ℝ)) +
          ENNReal.ofReal (max C₁ C₂ * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(min c₁ c₂ * s)))) ∧
      cumCount (Space.torus n (NeZero.pos n)) 1 h v ≤
        cumCount (Space.torus L (NeZero.pos L)) sg h (v + max C₁ C₂ * s * R ^ (-(1 / 5) : ℝ)) +
          ENNReal.ofReal (max C₁ C₂ * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(min c₁ c₂ * s)))) := by
    intro sg h R s v hsg hh hh1 hR hs hv hv2 L n _ _ hn hL
    have hR0 : 0 < R := by linarith [(le_max_left _ _).trans hR]
    have e1 : Real.exp (-(c₁ * s)) ≤ Real.exp (-(min c₁ c₂ * s)) :=
      Real.exp_le_exp.2 (neg_le_neg (by gcongr; exact min_le_left _ _))
    have e2 : Real.exp (-(c₂ * s)) ≤ Real.exp (-(min c₁ c₂ * s)) :=
      Real.exp_le_exp.2 (neg_le_neg (by gcongr; exact min_le_right _ _))
    refine ⟨(h1 sg h R s v hsg hh hh1 ((le_max_left _ _).trans hR) hs hv hv2 L n hn hL).trans
      (add_le_add ((cumCount_mono _ (Or.inl rfl) hh).1 ?_) (ENNReal.ofReal_le_ofReal ?_)),
      (h2 sg h R s v hsg hh hh1 ((le_max_right _ _).trans hR) hs hv hv2 L n hn hL).trans
      (add_le_add ((cumCount_mono _ hsg hh).1 ?_) (ENNReal.ofReal_le_ofReal ?_))⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
    · gcongr; exact le_max_right _ _
  refine ⟨min c₁ c₂, max C₁ C₂, max R₁ R₂, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁,
    hR₁.trans (le_max_left _ _), ?_⟩
  intro sg h R s v hsg hh hh1 hR hs hv hv2 X hX n _ hn
  cases X with
  | torus L hL =>
    have : NeZero L := ⟨hL.ne'⟩
    exact key sg h R s v hsg hh hh1 hR hs hv hv2 L n hn ((div_le_iff₀ hh).1 hX)
  | plane =>
    -- Exhaustion at the fixed mesh `h`.
    have hev : ∀ᶠ k : ℕ in atTop, R ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * h := by
      filter_upwards [eventually_ge_atTop ⌈R ^ 2 / h⌉₊] with k hk
      rw [← div_le_iff₀ hh]
      push_cast
      have : (⌈R ^ 2 / h⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
      linarith [Nat.le_ceil (R ^ 2 / h)]
    constructor
    · exact le_of_tendsto (cumCount_tendsto hsg hh v) (hev.mono fun k hk =>
        (key sg h R s v hsg hh hh1 hR hs hv hv2 (k + 1) n hn hk).1)
    · exact ge_of_tendsto ((cumCount_tendsto hsg hh _).add_const _) (hev.mono fun k hk =>
        (key sg h R s v hsg hh hh1 hR hs hv hv2 (k + 1) n hn hk).2)

end AndersonEdge
