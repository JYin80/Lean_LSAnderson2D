module

public import AndersonEdge.Final.Probe
public import AndersonEdge.Shift.ClockTools
public import AndersonEdge.Removal.GaussReturn
public import AndersonEdge.Removal.Caps

/-!
# The measured entry for the Gaussian field

§65.4 [ss:last-scale:4]: the bound (65.4) [disp:last-scale:4] for the completed law gives the same
power for independent standard Gaussian fields, first for sites off the cores and then, by
translation, for all pairs of sites.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

/-- A cutoff of the shifts of the ordinary pieces exists (§37). -/
theorem exists_shiftCutoff : ∃ χ : ℝ → ℝ, IsShiftCutoff χ := by
  refine ⟨fun y => max 0 (min 1 (2 - 2 * |y|)), fun y => by simp only [abs_neg], ?_, ?_, ?_, ?_⟩
  · have h : LipschitzWith 2 fun y : ℝ => 2 - 2 * |y| :=
      LipschitzWith.of_dist_le_mul fun x y => by
        have e : (2 - 2 * |x|) - (2 - 2 * |y|) = 2 * (|y| - |x|) := by ring
        rw [Real.dist_eq, Real.dist_eq, e, abs_mul, abs_two, NNReal.coe_ofNat, abs_sub_comm x y]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y x) zero_le_two
    exact ⟨_, (h.const_min 1).const_max 0⟩
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    simp only [abs_of_nonneg ha, abs_of_nonneg hb]
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
  · intro y hy
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro y hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Two sites have a common translate off the squares of radius `12 q` about the centres of the
tiles of `100 q` sites, §65.4 [ss:last-scale:4]. -/
theorem exists_offCore (q m : ℕ) [NeZero q] [NeZero m] (i j : Site (100 * m * q)) :
    ∃ w : Site (100 * m * q), tilePos 100 q m (i + w) ∉ tileSquare 100 q (12 * q) ∧
      tilePos 100 q m (j + w) ∉ tileSquare 100 q (12 * q) := by
  have hq : 0 < q := Nat.pos_of_neZero q
  have hm : 0 < m := Nat.pos_of_neZero m
  have hP : 0 < 100 * q := by omega
  have hdvd : 100 * q ∣ 100 * m * q := ⟨m, by ring⟩
  have hpos : ∀ (x : Site (100 * m * q)) (t : ℕ), t < 100 * q →
      ((tilePos 100 q m (x + ((t : ZMod (100 * m * q)), 0))).1 : ℕ) =
        if x.1.val % (100 * q) + t < 100 * q then x.1.val % (100 * q) + t
        else x.1.val % (100 * q) + t - 100 * q := by
    intro x t ht
    have h0 := Nat.mod_lt x.1.val hP
    have h1 : ((tilePos 100 q m (x + ((t : ZMod (100 * m * q)), 0))).1 : ℕ) =
        (x.1.val + t) % (100 * q) := by
      simp only [tilePos, Prod.fst_add, Fin.val_ofNat]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
        Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]
    rw [h1, Nat.add_mod, Nat.mod_eq_of_lt ht]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hctr : ((tileCtr 100 q).1 : ℕ) = 50 * q := by
    simp only [tileCtr, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hin : ∀ (x : Site (100 * m * q)) (t : ℕ), t < 100 * q →
      tilePos 100 q m (x + ((t : ZMod (100 * m * q)), 0)) ∈ tileSquare 100 q (12 * q) →
      38 * q ≤ (if x.1.val % (100 * q) + t < 100 * q then x.1.val % (100 * q) + t
        else x.1.val % (100 * q) + t - 100 * q) ∧
      (if x.1.val % (100 * q) + t < 100 * q then x.1.val % (100 * q) + t
        else x.1.val % (100 * q) + t - 100 * q) ≤ 62 * q := by
    intro x t ht h
    have h1 := h.1
    rw [← hpos x t ht]
    have h2 := abs_le.1 h1
    have h3 : (((tileCtr 100 q).1 : ℕ) : ℤ) = 50 * q := by rw [hctr]; push_cast; ring
    push_cast at h2
    rw [h3] at h2
    omega
  -- among three shifts by a quarter of the tile each site excludes at most one
  have key : ∀ x : Site (100 * m * q), ∀ s t : ℕ, s ∈ ({0, 25 * q, 50 * q} : Finset ℕ) →
      t ∈ ({0, 25 * q, 50 * q} : Finset ℕ) → s < t →
      tilePos 100 q m (x + ((s : ZMod (100 * m * q)), 0)) ∈ tileSquare 100 q (12 * q) →
      tilePos 100 q m (x + ((t : ZMod (100 * m * q)), 0)) ∉ tileSquare 100 q (12 * q) := by
    intro x s t hs ht hst h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    have a1 := hin x s (by omega) h1
    have a2 := hin x t (by omega) h2
    have h0 := Nat.mod_lt x.1.val hP
    split_ifs at a1 a2 <;> omega
  by_contra hcon
  push Not at hcon
  have hb : ∀ t : ℕ,
      tilePos 100 q m (i + ((t : ZMod (100 * m * q)), 0)) ∈ tileSquare 100 q (12 * q) ∨
      tilePos 100 q m (j + ((t : ZMod (100 * m * q)), 0)) ∈ tileSquare 100 q (12 * q) := by
    intro t
    by_cases h : tilePos 100 q m (i + ((t : ZMod (100 * m * q)), 0)) ∈ tileSquare 100 q (12 * q)
    · exact Or.inl h
    · exact Or.inr (hcon _ h)
  have m1 : (0 : ℕ) ∈ ({0, 25 * q, 50 * q} : Finset ℕ) := by simp
  have m2 : 25 * q ∈ ({0, 25 * q, 50 * q} : Finset ℕ) := by simp
  have m3 : 50 * q ∈ ({0, 25 * q, 50 * q} : Finset ℕ) := by simp
  have l1 : 0 < 25 * q := by omega
  have l2 : 25 * q < 50 * q := by omega
  have l3 : 0 < 50 * q := by omega
  rcases hb 0 with h1 | h1 <;> rcases hb (25 * q) with h2 | h2 <;>
    rcases hb (50 * q) with h3 | h3 <;>
    first
    | exact key _ _ _ m1 m2 l1 h1 h2
    | exact key _ _ _ m2 m3 l2 h2 h3
    | exact key _ _ _ m1 m3 l3 h1 h3

/-- A translation of the potential reindexes the matrix of the torus. -/
private theorem gauss_trl_ham {L : ℕ} [NeZero L] (v : Site L → ℝ) (w : Site L) :
    torusHam L (fun x => v (x + w)) =
      (torusHam L v).submatrix (Equiv.addRight w) (Equiv.addRight w) := by
  ext x y
  have h : ∀ d : Site L, (y + w = x + w + d) = (y = x + d) := by
    intro d; rw [add_right_comm, add_left_inj]
  have h' : ∀ d : Site L, (y + w = x + w - d) = (y = x - d) := by
    intro d; rw [sub_eq_add_neg, sub_eq_add_neg, h]
  simp only [torusHam, Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply,
    Anderson2D.hopping, Matrix.of_apply, Equiv.coe_addRight, h, h', Matrix.diagonal_apply,
    add_left_inj]

/-- A reindexing of the sites reindexes the scattering matrix. -/
private theorem gauss_trl_scat {L : ℕ} [NeZero L] (H : Matrix (Site L) (Site L) ℝ)
    (b : Site L → ℝ) (E : ℝ) (e : Site L ≃ Site L) :
    scatMatrix (H.submatrix e e) (fun x => b (e x)) E 0 =
      (scatMatrix H b E 0).submatrix e e := by
  have hd : ∀ f : Site L → ℂ, Matrix.diagonal (fun x => f (e x)) =
      (Matrix.diagonal f).submatrix e e := fun f => (Matrix.submatrix_diagonal_equiv f e).symm
  have h1 : scatArg (H.submatrix e e) (fun x => b (e x)) E 0 =
      (scatArg H b E 0).submatrix e e := by
    ext x y
    simp only [scatArg, Matrix.sub_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  rw [scatMatrix, scatMatrix, scatResolvent_eq, scatResolvent_eq, h1, Matrix.inv_submatrix_equiv,
    hd fun x => ((Real.sqrt (b x) : ℝ) : ℂ), Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.injective.eq_iff]

/-- The Gaussian mean of the measured entry does not change under a common translation of the two
probes, §65.4 [ss:last-scale:4]. -/
theorem gauss_probe_translate {L : ℕ} [NeZero L] (M γ E : ℝ) (i j w : Site L) :
    ∫ g, ‖scatMatrix (torusHam L fun x => g x / Real.sqrt M) (probeStr γ {i + w, j + w}) E 0
        (i + w) (j + w)‖ ^ (1 / 2 : ℝ) ∂noiseLaw L =
      ∫ g, ‖scatMatrix (torusHam L fun x => g x / Real.sqrt M) (probeStr γ {i, j}) E 0 i j‖ ^
        (1 / 2 : ℝ) ∂noiseLaw L := by
  have hmp : MeasurePreserving (fun (g : Site L → ℝ) x => g (x + w)) (noiseLaw L)
      (noiseLaw L) := by
    have h := measurePreserving_piCongrLeft (α := fun _ : Site L => ℝ)
      (fun _ => ProbabilityTheory.gaussianReal 0 1) (Equiv.addRight w).symm
    have e' : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site L => ℝ) (Equiv.addRight w).symm) =
        fun (g : Site L → ℝ) x => g (x + w) := by
      funext g x
      have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site L => ℝ)
        (Equiv.addRight w).symm g ((Equiv.addRight w) x)
      simpa using h2
    rw [e'] at h
    exact h
  have hemb : MeasurableEmbedding fun (g : Site L → ℝ) x => g (x + w) := by
    have : (fun (g : Site L → ℝ) x => g (x + w)) =
        ⇑(MeasurableEquiv.arrowCongr' (Equiv.addRight w).symm (MeasurableEquiv.refl ℝ)) := by
      funext g x; simp [MeasurableEquiv.arrowCongr']
    rw [this]
    exact MeasurableEquiv.measurableEmbedding _
  rw [← hmp.integral_comp hemb fun g => ‖scatMatrix (torusHam L fun x => g x / Real.sqrt M)
    (probeStr γ {i, j}) E 0 i j‖ ^ (1 / 2 : ℝ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have h1 := gauss_trl_ham (fun x => g x / Real.sqrt M) w
  have h2 : (fun x => probeStr γ {i + w, j + w} ((Equiv.addRight w) x)) = probeStr γ {i, j} := by
    funext x
    simp [probeStr]
  have h3 := gauss_trl_scat (torusHam L fun x => g x / Real.sqrt M) (probeStr γ {i + w, j + w}) E
    (Equiv.addRight w)
  have h4 : scatMatrix (torusHam L fun x => g (x + w) / Real.sqrt M) (probeStr γ {i, j}) E 0 i j =
      scatMatrix (torusHam L fun x => g x / Real.sqrt M) (probeStr γ {i + w, j + w}) E 0
        (i + w) (j + w) := by
    have h5 := congrFun (congrFun h3 i) j
    rw [h2, ← h1, Matrix.submatrix_apply, Equiv.coe_addRight] at h5
    exact h5
  exact congrArg (fun z : ℂ => ‖z‖ ^ (1 / 2 : ℝ)) h4.symm

set_option maxHeartbeats 800000 in
-- many rows in one statement
/-- The error rows of the return to the Gaussian field (§65.3) for `L₁ = N^{B₀+4} q³`,
`B₀ = 10^6`. -/
private theorem gauss_rows {A C Cg a₀ κ N q r g ρ : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) (ha₀ : 1 < a₀)
    (hκ : 10 * ((10 ^ 6 + 4) * (C + 1) + 3 * (A + 1)) + 10 ≤ κ) (hCg : 4 * Cg ≤ N)
    (hCg0 : 0 < Cg) (hN1 : 1 ≤ N) (hN : N ≤ Real.exp ((C + 1) * κ)) (hq1 : 1 ≤ q)
    (hq : q ≤ Real.exp ((A + 1) * κ)) (hr0 : 0 ≤ r) (hr : r ≤ N)
    (hg : g ≤ 2 * Real.exp (-κ ^ 3 + 1))
    (hρ : ρ ≤ Cg * (N * q) ^ 2 * q / (N ^ (10 ^ 6 + 4) * q ^ 3)) :
    1 ≤ N ^ (10 ^ 6 + 4) * q ^ 3 ∧
    2 * (N ^ (10 ^ 6 + 4) * q ^ 3) * Real.exp (-(a₀ * κ ^ 2)) ≤ 1 ∧
    r ^ 2 * (g + Real.exp (-(a₀ * κ ^ 2))) + ρ +
      (8 * N ^ (-2 : ℝ) * (N ^ (10 ^ 6 + 4) * q ^ 3) ^ 2 * Real.exp (-(a₀ * κ ^ 2))) ^
        (1 / 2 : ℝ) ≤ N ^ (-(10 ^ 6 + 1) : ℝ) := by
  set Q := (10 ^ 6 + 4) * (C + 1) + 3 * (A + 1) with hQ
  have hN0 : 0 < N := by linarith
  have hq0 : 0 < q := by linarith
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith
  have hκ0 : 20 ≤ κ := by linarith
  set L := N ^ (10 ^ 6 + 4) * q ^ 3 with hL
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) (one_le_pow₀ hq1)
  have hLe : L ≤ Real.exp (Q * κ) := by
    calc N ^ (10 ^ 6 + 4) * q ^ 3
        ≤ Real.exp ((C + 1) * κ) ^ (10 ^ 6 + 4) * Real.exp ((A + 1) * κ) ^ 3 := by gcongr
      _ = _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, hQ]
        congr 1; push_cast; ring
  have hsq : Q * κ * 10 + 10 * κ ≤ κ ^ 2 := by nlinarith
  have hEa : Real.exp (-(a₀ * κ ^ 2)) ≤ Real.exp (-κ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg κ])
  have hW : N ^ (-(10 ^ 6 + 1) : ℝ) = (N ^ (10 ^ 6 + 1))⁻¹ := by
    have h : ((10 ^ 6 + 1 : ℕ) : ℝ) = 10 ^ 6 + 1 := by norm_num
    rw [Real.rpow_neg hN0.le, ← h, Real.rpow_natCast]
  have hWL : N ^ (10 ^ 6 + 1) * N ^ 2 ≤ L := by
    have h1 : N ^ (10 ^ 6 + 1) * N ^ 2 ≤ N ^ (10 ^ 6 + 4) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hN1 (by norm_num)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq1))
  have hW1 : (1 : ℝ) ≤ N ^ (10 ^ 6 + 1) := one_le_pow₀ hN1
  set W := N ^ (10 ^ 6 + 1) with hWd
  have hW0 : 0 < W := by linarith
  have hWL' : W ≤ L := le_trans (le_mul_of_one_le_right hW0.le (one_le_pow₀ hN1)) hWL
  have hWe : W * N ^ 2 ≤ Real.exp (Q * κ) := hWL.trans hLe
  have hWe' : W ≤ Real.exp (Q * κ) := hWL'.trans hLe
  clear_value L W Q
  -- a small exponential against the powers
  have small : ∀ c x : ℝ, 0 ≤ c → c ≤ Real.exp 5 → x ≤ -(Q * κ) - 7 → ∀ P : ℝ, 0 ≤ P →
      P ≤ Real.exp (Q * κ) → c * (P * Real.exp x) ≤ 1 / 4 := by
    intro c x hc hc' hx P hP hP'
    calc c * (P * Real.exp x) ≤ Real.exp 5 * (Real.exp (Q * κ) * Real.exp (-(Q * κ) - 7)) := by
          gcongr
      _ = Real.exp (-2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ 1 / 4 := by
          have h3 := Real.add_one_le_exp (1 : ℝ)
          have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by nlinarith)
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  refine ⟨hL1, ?_, ?_⟩
  · have := small 2 (-(a₀ * κ ^ 2)) (by norm_num) (by linarith) (by nlinarith [sq_nonneg κ]) L
      (by linarith) hLe
    linarith
  · have t1 : r ^ 2 * (g + Real.exp (-(a₀ * κ ^ 2))) ≤ W⁻¹ * (1 / 2) := by
      have e1 := small 2 (-κ ^ 3 + 1) (by norm_num) (by linarith) (by nlinarith [sq_nonneg κ])
        (W * N ^ 2) (by positivity) hWe
      have e2 := small 1 (-κ ^ 2) (by norm_num) (by linarith) (by nlinarith) (W * N ^ 2)
        (by positivity) hWe
      have e3 : r ^ 2 ≤ N ^ 2 := by gcongr
      have e4 : 0 ≤ 2 * Real.exp (-κ ^ 3 + 1) + Real.exp (-κ ^ 2) := by positivity
      rw [inv_mul_eq_div, le_div_iff₀ hW0]
      calc r ^ 2 * (g + Real.exp (-(a₀ * κ ^ 2))) * W ≤
          r ^ 2 * (2 * Real.exp (-κ ^ 3 + 1) + Real.exp (-κ ^ 2)) * W := by gcongr
        _ ≤ N ^ 2 * (2 * Real.exp (-κ ^ 3 + 1) + Real.exp (-κ ^ 2)) * W := by gcongr
        _ = 2 * (W * N ^ 2 * Real.exp (-κ ^ 3 + 1)) + 1 * (W * N ^ 2 * Real.exp (-κ ^ 2)) := by
          ring
        _ ≤ _ := by linarith
    have t2 : ρ ≤ W⁻¹ * (1 / 4) := by
      refine hρ.trans ?_
      have e1 : Cg * (N * q) ^ 2 * q / L = Cg / (W * N) := by
        rw [hL, hWd, show 10 ^ 6 + 4 = (10 ^ 6 + 1) + 3 by norm_num, pow_add N (10 ^ 6 + 1) 3]
        field_simp
      rw [e1, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have t3 : (8 * N ^ (-2 : ℝ) * L ^ 2 * Real.exp (-(a₀ * κ ^ 2))) ^ (1 / 2 : ℝ) ≤
        W⁻¹ * (1 / 4) := by
      have e1 : N ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      have e2 : 8 * N ^ (-2 : ℝ) * L ^ 2 * Real.exp (-(a₀ * κ ^ 2)) ≤
          (3 * (L * Real.exp (-κ ^ 2 / 2))) ^ 2 := by
        have e3 : Real.exp (-κ ^ 2 / 2) ^ 2 = Real.exp (-κ ^ 2) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        have e6 : (3 * (L * Real.exp (-κ ^ 2 / 2))) ^ 2 =
            9 * L ^ 2 * Real.exp (-κ ^ 2 / 2) ^ 2 := by
          ring
        rw [e6, e3]
        calc _ ≤ 8 * 1 * L ^ 2 * Real.exp (-κ ^ 2) := by gcongr
          _ ≤ _ := by nlinarith [mul_pos (pow_pos (by linarith : 0 < L) 2) (Real.exp_pos (-κ ^ 2))]
      have e4 : (8 * N ^ (-2 : ℝ) * L ^ 2 * Real.exp (-(a₀ * κ ^ 2))) ^ (1 / 2 : ℝ) ≤
          3 * (L * Real.exp (-κ ^ 2 / 2)) := by
        calc _ ≤ ((3 * (L * Real.exp (-κ ^ 2 / 2))) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
          _ = _ := by
            have : 0 ≤ 3 * (L * Real.exp (-κ ^ 2 / 2)) := by positivity
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq this]
      refine e4.trans ?_
      rw [inv_mul_eq_div, le_div_iff₀ hW0]
      have e5 := small 3 (Q * κ + -κ ^ 2 / 2) (by norm_num) (by linarith) (by nlinarith) W hW0.le
        hWe'
      calc _ ≤ 3 * (Real.exp (Q * κ) * Real.exp (-κ ^ 2 / 2)) * W := by gcongr
        _ = 3 * (W * Real.exp (Q * κ + -κ ^ 2 / 2)) := by rw [Real.exp_add]; ring
        _ ≤ _ := e5
    rw [hW]
    linarith

/-- The return to the Gaussian field, §65.4 [ss:last-scale:4]: from (65.4) [disp:last-scale:4] for
one number `n` of pieces to all pairs of sites at scaled distance at least `N/20`. -/
theorem gauss_half {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cout A C a₀ : ℝ) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (ha₀ : 1 < a₀) : ∃ κ₀ : ℝ, ∀ κ a u : ℝ, κ₀ ≤ κ → 0 < a → a ≤ 1 →
      Real.log (1 / a) ≤ A * κ → ∀ (q : ℕ) [NeZero q] (s : TileScale) (C₀ τ : ℝ) (n : ℕ),
      q = ⌈1 / a⌉₊ → s.M = (a ^ 2)⁻¹ → s.E = meshEnergy a u → s.p' = 0 → s.rc ≤ 8 * q →
      s.v = κ ^ 2 → s.a₀ = a₀ → s.R = κ ^ 3 * κ ^ (-C₀) → 0 < s.p → 4 * s.p ≤ κ ^ (-C₀) → 0 < τ →
      τ ≤ 1 → 1 ≤ n →
      let m := lastTiles C κ
      let N : ℝ := (100 * m : ℕ)
      ∀ t : Tile 100 q, t.IsTileLaw s →
      (∀ i j : Site (100 * m * q), tilePos 100 q m i ∉ tileSquare 100 q (s.rc + 4 * q) →
        tilePos 100 q m j ∉ tileSquare 100 q (s.rc + 4 * q) → N / 20 ≤ unitDist i j →
        ∫ ω, ‖maskState s τ t (probeStr (N ^ (-2 : ℝ)) {i, j}) ∅ (fun _ => 0) ω i j‖ ^ (1 / 2 : ℝ)
            ∂fullLaw χ s (κ ^ (-C₀)) τ t (cutShift χ (κ ^ (-C₀)) s.p τ n s.R) m n ≤
          Cout * N ^ (-(10 ^ 6 + 1) : ℝ)) →
      ∀ i j : Site (100 * m * q), N / 20 ≤ unitDist i j →
        ∫ g, ‖scatMatrix (torusHam (100 * m * q) fun x => g x / Real.sqrt (a ^ 2)⁻¹)
            (probeStr (N ^ (-2 : ℝ)) {i, j}) (meshEnergy a u) 0 i j‖ ^ (1 / 2 : ℝ)
            ∂noiseLaw (100 * m * q) ≤ (Cout + 1) * N ^ (-(10 ^ 6 + 1) : ℝ) := by
  obtain ⟨Cg, hCg, Hcap⟩ := gauss_cap
  refine ⟨max (10 * ((10 ^ 6 + 4) * (C + 1) + 3 * (A + 1)) + 10) (4 * Cg), ?_⟩
  intro κ a u hκ ha ha1 hlog q _ s C₀ τ n hq hM hE hp' hrc hv ha₀' hR hp0 hp hτ hτ1 hn m N t ht
    hmain i j hij
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  have hκ10 : 10 ≤ κ := by nlinarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hq1 : 1 / a ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) < 1 / a + 1 := hq ▸ Nat.ceil_lt_add_one (by positivity)
  have ha1' : 1 ≤ 1 / a := by rwa [one_le_div ha]
  have hqe : (q : ℝ) ≤ Real.exp ((A + 1) * κ) := by
    have h1 : 1 / a ≤ Real.exp (A * κ) := by
      rwa [← Real.log_le_iff_le_exp (by positivity)]
    have h2 : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    rw [add_mul, one_mul, Real.exp_add]
    nlinarith [Real.exp_pos (A * κ)]
  obtain ⟨hsize1, -, hsize2⟩ := lastTiles_size C κ
  have hNe : κ + 1 ≤ N := by
    have h1 := Real.add_one_le_exp (C * κ)
    have h2 : Real.exp (C * κ) ≤ N := hsize1
    nlinarith
  have hNe2 : N ≤ Real.exp ((C + 1) * κ) := by
    have h1 : N ≤ 2 * Real.exp (C * κ) := hsize2 (by nlinarith)
    have h2 : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    rw [add_mul, one_mul, Real.exp_add]
    nlinarith [Real.exp_pos (C * κ)]
  have hN0 : 0 < N := by linarith
  set As := κ ^ (-C₀) with hAs
  have hAs0 : 0 < As := by positivity
  have hRA : s.R / As = κ ^ 3 := by rw [hR]; field_simp
  have hmN : (m : ℝ) ≤ N := by
    have : m ≤ 100 * m := by omega
    change (m : ℝ) ≤ ((100 * m : ℕ) : ℝ)
    exact_mod_cast this
  -- two sites off the cores
  have hoff : ∀ i' j' : Site (100 * m * q), tilePos 100 q m i' ∉ tileSquare 100 q (12 * q) →
      tilePos 100 q m j' ∉ tileSquare 100 q (12 * q) → N / 20 ≤ unitDist i' j' →
      ∫ g, ‖scatMatrix (torusHam (100 * m * q) fun x => g x / Real.sqrt (a ^ 2)⁻¹)
        (probeStr (N ^ (-2 : ℝ)) {i', j'}) (meshEnergy a u) 0 i' j'‖ ^ (1 / 2 : ℝ)
        ∂noiseLaw (100 * m * q) ≤ (Cout + 1) * N ^ (-(10 ^ 6 + 1) : ℝ) := by
    intro i' j' hi' hj' hd
    have hsub : ∀ {r r' : ℕ}, r ≤ r' → tileSquare 100 q r ⊆ tileSquare 100 q r' := by
      intro r r' hr x hx
      have : (r : ℤ) ≤ r' := by exact_mod_cast hr
      exact ⟨hx.1.trans this, hx.2.trans this⟩
    have hne : i' ≠ j' := by
      rintro rfl
      have h2 : torusDist i' i' = 0 := by simp [torusDist, cyclicDist]
      rw [unitDist, h2, Nat.cast_zero, zero_div] at hd
      linarith
    have htail : (totalShift χ As s.p τ n).real {y | s.R < |y|} ≤
        2 * Real.exp (-κ ^ 3 + 1) := by
      refine (totalShift_tail hχ hp0 hp hτ hτ1 hn (by rw [hR]; positivity)).trans ?_
      rw [hRA]
      gcongr
      rw [div_le_one hAs0]
      linarith
    have hcap := Hcap (100 * m * q) s.M s.E (N ^ (10 ^ 6 + 4) * (q : ℝ) ^ 3)
      (probeStr (N ^ (-2 : ℝ)) {i', j'}) (by rw [hM]; positivity)
      (fun x => by unfold probeStr; split_ifs <;> positivity) (by positivity)
    have hrow := gauss_rows (A := A) (C := C) (Cg := Cg) (a₀ := a₀) (κ := κ) (N := N) (q := q)
      (r := m) (g := (totalShift χ As s.p τ n).real {y | s.R < |y|})
      (ρ := Cg * ((100 * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / (N ^ (10 ^ 6 + 4) * (q : ℝ) ^ 3))
      hA hC ha₀ hκ1 (by linarith) hCg (by linarith) hNe2 (by linarith) hqe (Nat.cast_nonneg _) hmN
      htail (by
        rw [Nat.cast_mul (100 * m) q, hM, Real.sqrt_inv, Real.sqrt_sq ha.le, ← one_div]
        gcongr)
    obtain ⟨r1, r2, r3⟩ := hrow
    have hE0 : s.a₀ * s.v = a₀ * κ ^ 2 := by rw [hv, ha₀']
    have h4A : 4 * As ≤ s.R := by
      rw [hR]
      have : (4 : ℝ) ≤ κ ^ 3 := by nlinarith [sq_nonneg κ]
      gcongr
    have key := gauss_return hχ (γ := N ^ (-2 : ℝ)) (L₁ := N ^ (10 ^ 6 + 4) * (q : ℝ) ^ 3)
      (i := i') (j := j') ht hp' hp h4A hτ hτ1 hn (by positivity)
      (fun h => hi' (hsub (by omega) h)) (fun h => hj' (hsub (by omega) h)) hne r1
      (by rw [hE0]; exact r2) hcap
    have hm := hmain i' j' (fun h => hi' (hsub (by omega) h))
      (fun h => hj' (hsub (by omega) h)) hd
    rw [hE0, hM, hE] at key
    refine key.trans ?_
    rw [hM] at r3
    linarith
  obtain ⟨w, hw1, hw2⟩ := exists_offCore q m i j
  have hd : unitDist (b := 100) (q := q) (m := m) (i + w) (j + w) = unitDist i j := by
    simp only [unitDist, torusDist, cyclicDist, Prod.fst_add, Prod.snd_add,
      add_sub_add_right_eq_sub]
  have := hoff (i + w) (j + w) hw1 hw2 (by rw [hd]; exact hij)
  rwa [gauss_probe_translate] at this

end AndersonEdge
