module

public import AndersonEdge.Incoming.CellMass

/-!
# The mean of the mass at zero height

(53.4) [eq:G109].
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Transmission

noncomputable section

namespace AndersonEdge.Incoming

/-- There is at most one mark in a tile, so the number of marked sites is at most the number of
tiles. -/
private lemma tileMass_marks {P m : ℕ} [NeZero P] [NeZero m] (f : Site m → ℝ) :
    (Finset.univ.filter fun x => atCentres P 1 m f x ≠ 0).card ≤ Fintype.card (Site m) := by
  have hpos : ∀ x : Site (P * m * 1), atCentres P 1 m f x ≠ 0 → tilePos P 1 m x = tileCtr P 1 := by
    intro x hx
    by_contra h
    exact hx (masked_atCentres_off f h)
  refine Finset.card_le_card_of_injOn (tileOf P 1 m) (fun _ _ => Finset.mem_univ _) ?_
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  rw [← masked_site_tile x, ← masked_site_tile y, hxy, hpos x hx, hpos y hy]

/-- (53.4) [eq:G109] on every torus of independent tiles with `log N ≤ C_l u`: on one guard with
failure at most `e^{−32T}` the potential is small against `4 − A`, and the mean of `X = Tr Im F` is
at most `Cu³` per site. The constant `C` is free of `C_l`. -/
theorem tile_mass : ∃ C : ℝ, 0 < C ∧ ∀ Cl : ℝ, ∃ u₀ : ℝ, ∀ (M E η a₀ Bch CΘ C₀ : ℝ) (P m : ℕ)
    [NeZero P] [NeZero m] (t : Tile P 1) (ν : Measure ℝ), 1 < M → 7 / 2 ≤ E → E ≤ 4 →
    u₀ ≤ edgeU M E → IsPitch M P → t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀) →
    IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ (edgeTile M E η a₀ Bch CΘ C₀).R) →
    Real.log (P * m : ℕ) ≤ Cl * edgeU M E →
    let s := edgeTile M E η a₀ Bch CΘ C₀
    ∃ W : Set (Site m → t.Sample), MeasurableSet W ∧
      startLaw s t ν m Wᶜ ≤ ENNReal.ofReal (Real.exp (-(32 * upT (edgeU M E)))) ∧
      (∀ w ∈ W, PotForm (edgeU M E ^ (3 : ℝ) * edgeMesh M E ^ 2)
        (gluePot P 1 m M fun c => (w c).2.2)) ∧
      ∫⁻ w in W, ENNReal.ofReal (traceIm (startHam s t m w) (atCentres P 1 m (startStr s w)) E)
        ∂startLaw s t ν m ≤
          ENNReal.ofReal (C * edgeU M E ^ (3 : ℝ) * ((P * m : ℕ) : ℝ) ^ 2) := by
  obtain ⟨c, C, hc, hC, Hproj⟩ := mass_project
  obtain ⟨u₂, hu₂, Hpitch⟩ := pitch_rows
  refine ⟨96 / c + C, by positivity, fun Cl => ?_⟩
  obtain ⟨u₁, Hguard⟩ := tile_guard Cl
  refine ⟨max u₁ (max u₂ (max 100 (c ^ 2))), ?_⟩
  intro M E η a₀ Bch CΘ C₀ P m _ _ t ν hM hE hE4 hu hP ht hν hR hlog s
  simp only [max_le_iff] at hu
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  obtain ⟨W, hW, hW1, hW2⟩ := Hguard M E η a₀ Bch CΘ C₀ P m t ν hM hE hE4 hu1 hP ht hν hR hlog
  refine ⟨W, hW, hW1, hW2, ?_⟩
  obtain ⟨r1, -, r3, r4, -, r6, r7, -, -⟩ := Hpitch M E P hM hE hE4 hu2 hP
  have hsE : s.E = E := by simp only [s, edgeTile]
  have hsM : s.M = M := by simp only [s, edgeTile]
  have hsp : 0 ≤ s.p := ht.p_pos.le
  have hsσ : 0 ≤ s.σ' := ht.late_nonneg.2
  have hsp' : s.p' = 0 := by simp only [s, edgeTile]
  have hpr : IsProbabilityMeasure (t.law s ν) := t.law_isProbability ht hν hR
  have : IsProbabilityMeasure (startLaw s t ν m) := by
    unfold startLaw
    infer_instance
  set u := edgeU M E with hudef
  set h := edgeMesh M E with hh
  set K := u ^ (3 : ℝ) with hK
  have hu0 : 0 < u := by linarith
  have hKe : K = u ^ 3 := by
    rw [hK, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hK1 : 1 ≤ K := by
    rw [hKe]
    exact one_le_pow₀ (by linarith)
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hM0 : 0 < M := by linarith
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 (by linarith)
  -- the side of the cells
  set X := c / (h * Real.sqrt K) with hX
  have hX0 : 0 < X := by positivity
  have hXh : X ≤ h⁻¹ := by
    rw [hX, div_mul_eq_div_div_swap, div_eq_mul_inv _ h]
    refine mul_le_of_le_one_left (inv_pos.2 r3).le ((div_le_one hsK).2 ?_)
    refine Real.le_sqrt_of_sq_le (hu4.trans ?_)
    rw [hKe]
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  set ℓ := max 1 ⌊X⌋₊ with hℓ
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hℓX : X / 2 ≤ ℓ := by
    by_cases hX1 : 1 ≤ X
    · have h1 := Nat.lt_floor_add_one X
      have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
      have h3 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast le_max_right _ _
      linarith
    · have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
      linarith
  have hℓh : (ℓ : ℝ) ≤ h⁻¹ := by
    have h1 : (1 : ℝ) ≤ h⁻¹ := (one_le_inv₀ r3).2 r4
    rw [hℓ]
    push_cast
    exact max_le h1 ((Nat.floor_le hX0.le).trans hXh)
  have hℓP : 2 * ℓ ≤ P := by
    have h1 : (2 * ℓ : ℝ) ≤ P := by
      have h2 : 2 ≤ h * P := by linarith
      calc (2 * ℓ : ℝ) ≤ 2 * h⁻¹ := by gcongr
        _ ≤ h * P * h⁻¹ := by gcongr
        _ = P := by field_simp
    exact_mod_cast h1
  have hℓalt : ℓ = 1 ∨ h * ℓ ≤ c / Real.sqrt K := by
    by_cases hX1 : 1 ≤ ⌊X⌋₊
    · right
      have h1 : ℓ = ⌊X⌋₊ := max_eq_right hX1
      rw [h1]
      calc h * ((⌊X⌋₊ : ℕ) : ℝ) ≤ h * X := by
            gcongr
            exact Nat.floor_le hX0.le
        _ = _ := by
            rw [hX]
            field_simp
    · left
      exact max_eq_left (by omega)
  have hPN : P ≤ P * m * 1 := by
    rw [mul_one]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  obtain ⟨G, hG1, hG2, hG3⟩ := cell_grid (N := P * m * 1) hℓ1 (by omega)
  set N : ℝ := ((P * m : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * m))
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  -- the mean of one cell
  have hcell : ∀ I : Fin G.k₁ × Fin G.k₂, ∫⁻ w, ENNReal.ofReal (cellIm (startHam s t m w)
      (atCentres P 1 m (startStr s w)) s.E (Anderson2D.Probe.cellSet G I)) ∂startLaw s t ν m ≤
        ENNReal.ofReal (24 * ℓ * Real.sqrt M) := by
    intro I
    obtain ⟨x, m₁, m₂, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := hG3 I
    obtain ⟨J, hJ, hJ'⟩ := box_tiles (m := m) x (show m₁ ≤ P by omega) (show m₂ ≤ P by omega)
    have hne : (Anderson2D.Probe.cellSet G I).Nonempty := by
      rw [h7]
      exact ⟨x, Finset.mem_image.2 ⟨(0, 0), by simp; omega, by simp⟩⟩
    refine (cell_average ht hsp' hν hR hne hJ (by rw [h7]; exact hJ')).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hcd : ((Anderson2D.Probe.cellSet G I).card : ℝ) ≤ (2 * ℓ) ^ 2 := by
      have h8 : (Anderson2D.Probe.cellSet G I).card ≤ m₁ * m₂ := by
        rw [h7]
        unfold AndersonEdge.Packet.latBox
        refine Finset.card_image_le.trans (le_of_eq ?_)
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
      have h9 : m₁ * m₂ ≤ (2 * ℓ) * (2 * ℓ) := Nat.mul_le_mul (by omega) (by omega)
      calc ((Anderson2D.Probe.cellSet G I).card : ℝ) ≤ (((2 * ℓ) * (2 * ℓ) : ℕ) : ℝ) := by
            exact_mod_cast h8.trans h9
        _ = _ := by
            push_cast
            ring
    calc 12 * Real.sqrt ((Anderson2D.Probe.cellSet G I).card * s.M)
        ≤ 12 * Real.sqrt ((2 * ℓ) ^ 2 * M) := by
          rw [hsM]
          gcongr
      _ = 12 * (2 * ℓ * Real.sqrt M) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  -- the marks
  have hmark : ∀ w : Site m → t.Sample,
      ((Finset.univ.filter fun x => atCentres P 1 m (startStr s w) x ≠ 0).card : ℝ) ≤
        (m : ℝ) ^ 2 := by
    intro w
    have h1 := tileMass_marks (P := P) (m := m) (startStr s w)
    have h2 : (Fintype.card (Site m) : ℝ) = (m : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [← h2]
    exact_mod_cast h1
  -- measurability
  have hpair : Measurable fun w : Site m → t.Sample =>
      ((gluePot P 1 m s.M (fun c => (w c).2.2), atCentres P 1 m (startStr s w)) :
        (Site (P * m * 1) → ℝ) × (Site (P * m * 1) → ℝ)) := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun x => ?_
      exact ((measurable_pi_apply _).comp
        ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply _))).div_const _
    · refine Measurable.of_eval fun x => ?_
      unfold atCentres
      split_ifs
      · have h1 : Measurable fun w : Site m → t.Sample => (w (tileOf P 1 m x)).1 :=
          measurable_fst.comp (measurable_pi_apply _)
        exact (Measurable.of_discrete (f := fun i : Fin 3 =>
          if i = 1 then s.p else if i = 2 then s.σ' else 0)).comp h1
      · exact measurable_const
  have hcm : ∀ I : Fin G.k₁ × Fin G.k₂, Measurable fun w : Site m → t.Sample =>
      ENNReal.ofReal (cellIm (startHam s t m w) (atCentres P 1 m (startStr s w)) s.E
        (Anderson2D.Probe.cellSet G I)) := by
    intro I
    have hglob : ∀ x y : Site (P * m * 1),
        Measurable fun w : Site m → t.Sample => (scatResolvent (startHam s t m w)
          (atCentres P 1 m (startStr s w)) s.E 0 x y).im := by
      intro x y
      have h0 := ((scat_meas (N := P * m * 1) s.E 0).1 x y).comp hpair
      have h2 := Complex.measurable_im.comp h0
      have hH : ∀ w : Site m → t.Sample, startHam s t m w =
          Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M fun c => (w c).2.2) :=
        fun w => by simp only [startHam]
      simp only [hH]
      exact h2
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [cellIm]
    exact (Finset.measurable_sum _ fun x _ =>
      Finset.measurable_sum _ fun y _ => hglob x y).const_mul _
  -- the sum
  have hpt : ∀ᵐ w ∂(startLaw s t ν m).restrict W, ENNReal.ofReal (traceIm (startHam s t m w)
      (atCentres P 1 m (startStr s w)) E) ≤ ENNReal.ofReal 2 * (∑ I, ENNReal.ofReal
        (cellIm (startHam s t m w) (atCentres P 1 m (startStr s w)) s.E
          (Anderson2D.Probe.cellSet G I))) +
          ENNReal.ofReal (C * (ℓ : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
    filter_upwards [ae_restrict_mem hW,
      ae_restrict_of_ae (start_det_ae (m := m) ht hsp' hν hR)] with w hw hd
    have hstr : ∀ c, 0 ≤ startStr s w c := fun c => by
      unfold startStr
      split_ifs
      exacts [hsp, hsσ, le_rfl]
    have hat : ∀ x, 0 ≤ atCentres P 1 m (startStr s w) x := fun x => by
      unfold atCentres
      split_ifs
      exacts [hstr _, le_rfl]
    have hH : startHam s t m w =
        Anderson2D.Sampling.torusHam (P * m * 1) (gluePot P 1 m s.M fun c => (w c).2.2) := by
      simp only [startHam]
    rw [hH] at hd ⊢
    rw [hsE] at hd ⊢
    obtain ⟨h1, h2⟩ := Hproj (P * m * 1) E K h (gluePot P 1 m s.M fun c => (w c).2.2)
      (atCentres P 1 m (startStr s w)) ℓ G r3 r4 r7 hE4 hK1 (by rw [hsM]; exact hW2 w hw)
      hat hd hℓ1 hℓalt hG3
    refine (ENNReal.ofReal_le_ofReal (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (hmark w) (by positivity)) _))).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (Finset.sum_nonneg fun I _ => h1 I))
      (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun I _ => h1 I]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun I _ => hcm I, setLIntegral_const]
  have hsum : ∑ I, ∫⁻ w in W, ENNReal.ofReal (cellIm (startHam s t m w)
      (atCentres P 1 m (startStr s w)) s.E (Anderson2D.Probe.cellSet G I)) ∂startLaw s t ν m ≤
        ENNReal.ofReal ((G.k₁ * G.k₂ : ℕ) * (24 * ℓ * Real.sqrt M)) := by
    refine (Finset.sum_le_sum fun I _ => (setLIntegral_le_lintegral _ _).trans (hcell I)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hk : ((G.k₁ * G.k₂ : ℕ) : ℝ) * (ℓ : ℝ) ^ 2 ≤ N ^ 2 := by
    have h1 : (G.k₁ * ℓ) * (G.k₂ * ℓ) ≤ (P * m * 1) * (P * m * 1) := Nat.mul_le_mul hG1 hG2
    calc ((G.k₁ * G.k₂ : ℕ) : ℝ) * (ℓ : ℝ) ^ 2 = (((G.k₁ * ℓ) * (G.k₂ * ℓ) : ℕ) : ℝ) := by
          push_cast
          ring
      _ ≤ (((P * m * 1) * (P * m * 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by
          rw [hN]
          push_cast
          ring
  calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((G.k₁ * G.k₂ : ℕ) * (24 * ℓ * Real.sqrt M)) +
        ENNReal.ofReal (C * (ℓ : ℝ) ^ 2 * (m : ℝ) ^ 2) * 1 := by
        gcongr
        exact prob_le_one
    _ = ENNReal.ofReal (2 * ((G.k₁ * G.k₂ : ℕ) * (24 * ℓ * Real.sqrt M)) +
        C * (ℓ : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
        rw [mul_one (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsM' : Real.sqrt M * h = Real.sqrt u := by
          rw [← r6, Real.sqrt_mul (by positivity), Real.sqrt_sq r3.le]
          ring
        have huK : Real.sqrt u * Real.sqrt K ≤ K := by
          rw [← Real.sqrt_mul hu0.le]
          refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
          have : u ≤ K := by
            rw [hKe]
            calc u = u ^ 1 := (pow_one u).symm
              _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith
        have h1 : 2 * (((G.k₁ * G.k₂ : ℕ) : ℝ) * (24 * ℓ * Real.sqrt M)) ≤ 96 / c * K * N ^ 2 := by
          have h2 : Real.sqrt M * c ≤ 2 * ℓ * K := by
            have h3 : X * (h * Real.sqrt K) = c := by
              rw [hX]
              field_simp
            calc Real.sqrt M * c = X * (Real.sqrt M * h * Real.sqrt K) := by
                  rw [← h3]
                  ring
              _ ≤ (2 * ℓ) * K := by
                  rw [hsM']
                  gcongr
                  linarith
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
          calc 2 * (((G.k₁ * G.k₂ : ℕ) : ℝ) * (24 * ℓ * Real.sqrt M)) * c =
                48 * ((G.k₁ * G.k₂ : ℕ) : ℝ) * ℓ * (Real.sqrt M * c) := by ring
            _ ≤ 48 * ((G.k₁ * G.k₂ : ℕ) : ℝ) * ℓ * (2 * ℓ * K) := by gcongr
            _ = 96 * K * (((G.k₁ * G.k₂ : ℕ) : ℝ) * (ℓ : ℝ) ^ 2) := by ring
            _ ≤ _ := by gcongr
        have h2 : C * (ℓ : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ C * K * N ^ 2 := by
          have h3 : (ℓ : ℝ) ≤ P := by exact_mod_cast (by omega : ℓ ≤ P)
          calc C * (ℓ : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ C * (P : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = C * 1 * N ^ 2 := by
                rw [hN]
                push_cast
                ring
            _ ≤ _ := by gcongr
        calc _ ≤ 96 / c * K * N ^ 2 + C * K * N ^ 2 := add_le_add h1 h2
          _ = _ := by ring

end AndersonEdge.Incoming
