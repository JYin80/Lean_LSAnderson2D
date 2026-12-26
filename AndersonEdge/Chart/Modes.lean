module

public import AndersonEdge.Chart.Profile
public import AndersonEdge.Chart.Energy

/-!
# All Fourier blocks of a localized pair, §§27.3–27.4

The low blocks and the profile (27.7) [eq:P16], the middle blocks, and the joint
approximation (27.9) [eq:P18]. The diagonal norm of (27.1) [eq:P10] enters as an error term, not as
a hypothesis.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Chart

/-! ### Norms and finite supports -/

private lemma modes_l2_nonneg (δ : ℝ) (f : Plane → ℂ) : 0 ≤ l2Sq δ 1 f :=
  mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma modes_h1_mass (δ α : ℝ) (f : Plane → ℂ) :
    l2Sq δ 1 f ≤ h1Sq δ 1 0 f ∧ h1Sq δ 1 0 f ≤ h1Sq δ 1 α f ∧
      h1Sq δ 1 α f ≤ (1 + α ^ 2) * h1Sq δ 1 0 f := by
  have h0 := modes_l2_nonneg δ f
  have h1 : (0 : ℝ) ≤ ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ (1 : ℤ) : ℝ) * f (n + fwd j) -
      (wgt δ n ^ (1 : ℤ) : ℝ) * f n‖ ^ 2 :=
    tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 := mul_nonneg (sq_nonneg α) h0
  have h3 := mul_nonneg (sq_nonneg α) h1
  unfold h1Sq
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma modes_h1_nonneg (δ α : ℝ) (f : Plane → ℂ) : 0 ≤ h1Sq δ 1 α f :=
  (modes_l2_nonneg δ f).trans ((modes_h1_mass δ α f).1.trans (modes_h1_mass δ α f).2.1)

private lemma modes_abs_le (n : Plane) : |(n.1 : ℝ)| ≤ lenZ n ∧ |(n.2 : ℝ)| ≤ lenZ n :=
  ⟨Real.abs_le_sqrt (by linarith [sq_nonneg (n.2 : ℝ)]),
    Real.abs_le_sqrt (by linarith [sq_nonneg (n.1 : ℝ)])⟩

private lemma modes_finite {δ R : ℝ} (hδ : 0 < δ) {f : Plane → ℂ}
    (hf : ∀ n, R < δ * lenZ n → f n = 0) : f.support.Finite := by
  refine ((Finset.Icc (-⌊R / δ⌋) ⌊R / δ⌋ ×ˢ Finset.Icc (-⌊R / δ⌋) ⌊R / δ⌋).finite_toSet).subset
    fun n hn => ?_
  have h1 : lenZ n ≤ R / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact not_lt.1 fun h => hn (hf n h)
  have h2 : ∀ j : ℤ, |(j : ℝ)| ≤ lenZ n → j ∈ Finset.Icc (-⌊R / δ⌋) ⌊R / δ⌋ := fun j hj =>
    Finset.mem_Icc.2 (abs_le.1 (Int.le_floor.2 (by push_cast; exact hj.trans h1)))
  exact Finset.mem_product.2 ⟨h2 _ (modes_abs_le n).1, h2 _ (modes_abs_le n).2⟩

private lemma modes_summable (δ : ℝ) {f : Plane → ℂ} (hf : f.support.Finite) :
    Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖f n‖) ^ 2 :=
  summable_of_hasFiniteSupport (hf.subset fun n hn h => hn (by simp [h]))

/-- Each of two functions is bounded by the other one and the difference. -/
private lemma modes_l2_two {δ : ℝ} {f g : Plane → ℂ}
    (hf : Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖f n‖) ^ 2)
    (hg : Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖g n‖) ^ 2) :
    l2Sq δ 1 f ≤ 2 * l2Sq δ 1 g + 2 * l2Sq δ 1 (fun n => f n - g n) ∧
      l2Sq δ 1 g ≤ 2 * l2Sq δ 1 f + 2 * l2Sq δ 1 (fun n => f n - g n) := by
  have key : ∀ (c : ℝ) (a b : ℂ), (c * ‖a + b‖) ^ 2 ≤ 2 * (c * ‖a‖) ^ 2 + 2 * (c * ‖b‖) ^ 2 := by
    intro c a b
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    linarith [sq_nonneg (c * ‖a‖ - c * ‖b‖)]
  have hd : Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖f n - g n‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hf.mul_left 2).add (hg.mul_left 2))
    have h := key (wgt δ n ^ (1 : ℤ)) (f n) (-g n)
    rwa [norm_neg, ← sub_eq_add_neg] at h
  have sum : ∀ {F G H : Plane → ℝ}, Summable F → Summable G → Summable H →
      (∀ n, F n ≤ 2 * G n + 2 * H n) →
      δ ^ 2 * ∑' n, F n ≤ 2 * (δ ^ 2 * ∑' n, G n) + 2 * (δ ^ 2 * ∑' n, H n) := by
    intro F G H hF hG hH h
    have h1 := hF.tsum_le_tsum h ((hG.mul_left 2).add (hH.mul_left 2))
    rw [(hG.mul_left 2).tsum_add (hH.mul_left 2), tsum_mul_left, tsum_mul_left] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)]
  constructor
  · refine sum hf hg hd fun n => ?_
    have h := key (wgt δ n ^ (1 : ℤ)) (g n) (f n - g n)
    rwa [add_sub_cancel] at h
  · refine sum hg hf hd fun n => ?_
    have h := key (wgt δ n ^ (1 : ℤ)) (f n) (-(f n - g n))
    rwa [norm_neg, show f n + -(f n - g n) = g n by ring] at h

/-! ### Blocks and frequencies -/

section Pair

variable {N : ℕ} [NeZero N]

private lemma modes_block_zero {w : Site N → Plane → ℂ} {n : Plane} (h : ∀ x, w x n = 0)
    (κ : Site N) : block w κ n = 0 := by
  unfold block
  rw [Finset.sum_eq_zero fun x _ => by rw [h x, mul_zero], mul_zero]

/-- Parseval for the weighted second norm. -/
private lemma modes_parseval (δ : ℝ) {w : Site N → Plane → ℂ}
    (hw : ∀ x, (w x).support.Finite) (hb : ∀ κ, (block w κ).support.Finite) :
    pairL2Sq δ 1 w = ∑ κ, l2Sq δ 1 (block w κ) := by
  have h1 : ∀ n, ∑ κ, (wgt δ n ^ (1 : ℤ) * ‖block w κ n‖) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, (wgt δ n ^ (1 : ℤ) * ‖w x n‖) ^ 2 := fun n => by
    simp only [mul_pow, ← Finset.mul_sum, block_parseval]
    ring
  unfold pairL2Sq l2Sq
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun κ _ => modes_summable δ (hb κ),
    ← Summable.tsum_finsetSum fun x _ => modes_summable δ (hw x), tsum_congr h1, tsum_mul_left]
  ring

private lemma modes_side {u B : ℝ} : (N : ℝ) * parMesh u B N = parK u B / 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [parMesh]
  field_simp

/-- The length of a scaled frequency is `|k| / K`. -/
private lemma modes_freq {u B : ℝ} (hK : 0 < parK u B) (κ : Site N) :
    lenR (scaledFreq (parMesh u B N) κ) = 2 * Real.pi * lenZ (lift κ) / parK u B := by
  unfold lenR scaledFreq lenZ
  rw [modes_side]
  have e : (Real.pi * (lift κ).1 / (parK u B / 2)) ^ 2 +
      (Real.pi * (lift κ).2 / (parK u B / 2)) ^ 2 =
      (2 * Real.pi / parK u B) ^ 2 * (((lift κ).1 : ℝ) ^ 2 + ((lift κ).2 : ℝ) ^ 2) := by
    field_simp
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

private lemma modes_mem_low {u B : ℝ} (hK : 0 < parK u B) (κ : Site N) :
    κ ∈ lowSet N u B ↔ lenR (scaledFreq (parMesh u B N) κ) < parL u B / parK u B := by
  rw [modes_freq hK, div_lt_div_iff_of_pos_right hK]
  simp [lowSet]

private lemma modes_freq_comp {δ : ℝ} (hδ : 0 < δ) (κ : Site N) :
    δ * |(scaledFreq δ κ).1| ≤ Real.pi / 2 ∧ δ * |(scaledFreq δ κ).2| ≤ Real.pi / 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have key : ∀ z : ZMod N, δ * |Real.pi * z.valMinAbs / (N * δ)| ≤ Real.pi / 2 := by
    intro z
    have h2 := ZMod.natAbs_valMinAbs_le z
    have h3 : 2 * z.valMinAbs.natAbs ≤ N := by omega
    have h4 : 2 * |(z.valMinAbs : ℝ)| ≤ N := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h3
    have h5 : δ * |Real.pi * z.valMinAbs / (N * δ)| = Real.pi * |(z.valMinAbs : ℝ)| / N := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos hN0 hδ)]
      field_simp
    rw [h5, div_le_div_iff₀ hN0 two_pos]
    linarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]
  exact ⟨key κ.1, key κ.2⟩

/-- Supports and evenness of a localized pair and of its blocks. -/
private lemma modes_loc {A B u M d Γ : ℝ} {X : Site N → ℝ} {w : Site N → Plane → ℂ}
    {a : Plane → ℂ} (hL : Loc A B u M d Γ X w a) (hδ : 0 < parMesh u B N) :
    (∀ x, (w x).support.Finite) ∧ a.support.Finite ∧
      ∀ κ, (∀ n, 2 * parCut A u < parMesh u B N * lenZ n → block w κ n = 0) ∧
        (block w κ).support.Finite ∧ ∀ n, block w κ (-n) = block w κ n := by
  have h : ∀ κ n, 2 * parCut A u < parMesh u B N * lenZ n → block w κ n = 0 := fun κ n hn =>
    modes_block_zero (fun x => hL.supp_pair x n hn) κ
  exact ⟨fun x => modes_finite hδ (hL.supp_pair x), modes_finite hδ hL.supp_slot,
    fun κ => ⟨h κ, modes_finite hδ (h κ), block_even hL.symm κ⟩⟩

end Pair

/-! ### The parameters -/

private lemma modes_trace_le {B u₀ u₁ u M d : ℝ} {N : ℕ} (h : TracePar B u₁ u M d N)
    (hu : u₀ ≤ u₁) : TracePar B u₀ u M d N :=
  ⟨hu.trans h.large, h.one_le, h.log_le, h.shift_le, h.side, h.fine⟩

/-- The mesh is smaller than every power of `u` with exponent up to `B`. -/
private lemma modes_mesh (D : ℝ) {p B : ℝ} (hB : 1 ≤ B) (hp : p ≤ B) : ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
      D * u ^ p * parMesh u B N ≤ 1 := by
  refine ⟨max 1 D, fun u M d N _ h => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans h.large
  have hD : D ≤ u := (le_max_right _ _).trans h.large
  have hu0 : 0 < u := by linarith
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : u * u ^ p * parK u B ≤ N := by
    refine le_trans (le_of_eq ?_)
      ((Real.rpow_le_rpow_of_exponent_le hu1 (show 1 + p + 12 * B ≤ 1200000 * B by linarith)).trans
        h.fine)
    rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one, parK]
  have hK0 : 0 < parK u B := Real.rpow_pos_of_pos hu0 _
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu0 _
  have hδ0 : 0 < parMesh u B N := div_pos hK0 (by positivity)
  calc D * u ^ p * parMesh u B N ≤ u * u ^ p * parMesh u B N := by gcongr
    _ = u * u ^ p * parK u B / (2 * N) := by rw [parMesh]; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith

/-- The sizes of the parameters for large `u`. -/
private lemma modes_par {A B : ℝ} (hA : 20 < A) (hB : 1 ≤ B) : ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
      1 ≤ u ∧ u ≤ parCut A u ∧ 1 ≤ parL u B ∧ 0 < parK u B ∧ (parK u B)⁻¹ ≤ (parL u B)⁻¹ ∧
      parL u B / parK u B ≤ 1 ∧ (parL u B / parK u B) ^ 2 ≤ (parK u B)⁻¹ ∧
      0 < parMesh u B N ∧ parMesh u B N ≤ 1 / 2 ∧ parMesh u B N ≤ (parK u B)⁻¹ ∧
      Real.exp (-(10 * parCut A u)) ≤ (parK u B)⁻¹ ∧
      Real.sqrt (1 + Real.log (1 / parMesh u B N)) ≤ 3 * u ∧ 0 < parEps M N := by
  obtain ⟨u₁, h1⟩ := Filter.eventually_atTop.1
    ((isLittleO_rpow_exp_pos_mul_atTop (12 * B) (by norm_num : (0 : ℝ) < 10)).bound one_pos)
  refine ⟨max 1 u₁, fun u M d N _ h => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans h.large
  have hu0 : 0 < u := by linarith
  have hexp : parK u B ≤ Real.exp (10 * u) := by
    have h2 := h1 u ((le_max_right _ _).trans h.large)
    rw [one_mul] at h2
    exact (le_abs_self _).trans (h2.trans_eq (Real.norm_of_nonneg (Real.exp_pos _).le))
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hU : u ≤ parCut A u := by
    rw [parCut]
    exact le_mul_of_one_le_left hu0.le (by linarith)
  have hL1 : 1 ≤ parL u B := Real.one_le_rpow hu1 (by linarith)
  have hK1 : 1 ≤ parK u B := Real.one_le_rpow hu1 (by linarith)
  have hK0 : 0 < parK u B := by linarith
  have hL2 : parL u B ^ 2 ≤ parK u B := by
    rw [parL, parK, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have hLK : parL u B ≤ parK u B := (le_self_pow₀ hL1 two_ne_zero).trans hL2
  have hK2 : parK u B ^ 2 ≤ N := by
    refine le_trans ?_ h.fine
    rw [parK, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
  have hKN : parK u B ≤ N := (le_self_pow₀ hK1 two_ne_zero).trans hK2
  have hδ0 : 0 < parMesh u B N := div_pos hK0 (by positivity)
  have hM0 : 0 < M := by linarith [h.one_le]
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  refine ⟨hu1, hU, hL1, hK0, inv_anti₀ (by linarith) hLK, (div_le_one hK0).2 hLK, ?_, hδ0, ?_, ?_,
    ?_, ?_, div_pos hN0 hsM⟩
  · rw [div_pow, div_le_iff₀ (by positivity)]
    calc parL u B ^ 2 ≤ parK u B := hL2
      _ = (parK u B)⁻¹ * parK u B ^ 2 := by field_simp
  · rw [parMesh, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · rw [parMesh, inv_eq_one_div, div_le_div_iff₀ (by positivity) hK0]
    linarith
  · rw [Real.exp_neg]
    exact inv_anti₀ hK0 (hexp.trans (Real.exp_le_exp.2 (by linarith)))
  · have hNM : (N : ℝ) ≤ Real.sqrt M := by
      rw [h.side]
      refine (Nat.floor_le (by positivity)).trans ?_
      exact mul_le_of_le_one_right hsM.le
        (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
    have h2 : 1 / parMesh u B N ≤ 2 * Real.sqrt M := by
      rw [parMesh, one_div_div, div_le_iff₀ hK0]
      linarith [mul_le_mul hNM hK1 zero_le_one hsM.le]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul two_ne_zero hsM.ne', Real.log_sqrt hM0.le] at h3
    have h4 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have h5 := h.log_le
    have h6 : 1 + Real.log (1 / parMesh u B N) ≤ (3 * u) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_sq (by positivity))

/-- `U = 10⁵ (A + 100) u` in a power. -/
private lemma modes_cut_rpow {A u : ℝ} (hA : 20 < A) (hu : 1 ≤ u) (p : ℝ) :
    parCut A u ^ p = (10 ^ 5 * (A + 100)) ^ p * u ^ p :=
  Real.mul_rpow (by linarith) (by linarith)

/-! ### The low blocks and the profile -/

/-- The low blocks and the profile, (27.7) [eq:P16]. -/
theorem low_total (ℓ₀ : ℝ) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A C₀ : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧
    ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    let δ := parMesh u B N
    ∃ (c : Site N → ℤ → ℂ) (q : ℤ → ℂ), LowCoef u B c ∧
      ∑ κ ∈ lowSet N u B, h1Sq δ 1 0 (lowErr δ (parDeg A u) w c κ) ≤
        (C * u ^ ℓ / parK u B) ^ 2 ∧
      h1Sq δ 1 0 (fun n => a n - harmPoly (parDeg A u) q (latPt δ n)) ≤
        (C * u ^ ℓ * parEps M N / parK u B) ^ 2 := by
  obtain ⟨Cl, ℓl, hCl, hℓl, hlow⟩ := low_le
  obtain ⟨ℓb, hℓb, hb⟩ := loc_blocks ℓ₀
  obtain ⟨ℓe, hℓe, he⟩ := loc_energy ℓ₀
  refine ⟨ℓl + (ℓb + ℓe), by positivity, fun A C₀ hA => ?_⟩
  obtain ⟨Cb, B₁, hCb, hb⟩ := hb A C₀ hA
  obtain ⟨Ce, B₂, hCe, he⟩ := he A C₀ hA
  have hs0 : 0 < 10 ^ 5 * (A + 100) := by linarith
  refine ⟨5 * (Cl * (10 ^ 5 * (A + 100)) ^ ℓl) * (Cb + Ce), max (max B₁ B₂) (max 1 ℓl),
    by positivity, fun B hB => ?_⟩
  obtain ⟨⟨hB1, hB2⟩, hB3, hB4⟩ : (B₁ ≤ B ∧ B₂ ≤ B) ∧ 1 ≤ B ∧ ℓl ≤ B := by
    simpa only [max_le_iff] using hB
  obtain ⟨u₁, hb⟩ := hb B hB1
  obtain ⟨u₂, he⟩ := he B hB2
  obtain ⟨u₃, hpar⟩ := modes_par hA hB3
  obtain ⟨u₄, hmesh⟩ := modes_mesh (Cl * (10 ^ 5 * (A + 100)) ^ ℓl) hB3 hB4
  refine ⟨max (max u₁ u₂) (max u₃ u₄), fun u M d N _ hp X hX w a hL => ?_⟩
  intro δ
  have hp1 := modes_trace_le hp ((le_max_left u₁ u₂).trans (le_max_left _ _))
  have hp2 := modes_trace_le hp ((le_max_right u₁ u₂).trans (le_max_left _ _))
  have hp3 := modes_trace_le hp ((le_max_left u₃ u₄).trans (le_max_right _ _))
  have hp4 := modes_trace_le hp ((le_max_right u₃ u₄).trans (le_max_right _ _))
  obtain ⟨hu, hU, -, hK0, -, hLK, hLK2, hδ0, hδ2, hδK, hexp, -, hε0⟩ := hpar u M d N hp3
  obtain ⟨hH, τ, hτ, hτs⟩ := hb u M d N hp1 X hX w a hL
  obtain ⟨-, hHa, hDa, -, -⟩ := he u M d N hp2 X hX w a hL
  obtain ⟨-, -, hW⟩ := modes_loc hL hδ0
  have hu0 : 0 < u := by linarith
  have hsm : Cl * parCut A u ^ ℓl * δ ≤ 1 := by
    rw [modes_cut_rpow hA hu, ← mul_assoc]
    exact hmesh u M d N hp4
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Cl * parCut A u ^ ℓl := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (Cb + Ce) * u ^ (ℓb + ℓe) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (parK u B)⁻¹ := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact mul_pos hCl (Real.rpow_pos_of_pos (by linarith) _)
  have hT0 : 0 < T := by rw [hT]; positivity
  have hk0 : 0 < k := by rw [hk]; positivity
  have hC : 5 * (Cl * (10 ^ 5 * (A + 100)) ^ ℓl) * (Cb + Ce) * u ^ (ℓl + (ℓb + ℓe)) =
      5 * D * T := by
    rw [hD, hT, modes_cut_rpow hA hu, Real.rpow_add hu0 ℓl]
    ring
  have hTb : Cb * u ^ ℓb ≤ T := by
    rw [hT]
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hu (by linarith))
      (by positivity) (by positivity)
  have hTe : Ce * u ^ ℓe ≤ T := by
    rw [hT]
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hu (by linarith))
      (by positivity) (by positivity)
  rw [hC]
  simp only [div_eq_mul_inv, ← hk] at hτ hDa hδK hLK2 hexp ⊢
  -- one function at a low frequency
  have one : ∀ (b : ℝ × ℝ) (f : Plane → ℂ) (t H : ℝ), lenR b ≤ 1 → lenR b ^ 2 ≤ k →
      (∀ n, 2 * parCut A u < δ * lenZ n → f n = 0) → DualLe δ 1 (lenR b) (blkB δ b f) t →
      Real.sqrt (h1Sq δ 1 0 f) ≤ H →
      ∃ c : ℤ → ℂ, ((∀ n, f (-n) = f n) → ∀ l, Odd l → c l = 0) ∧
        h1Sq δ 1 0 (fun n => f n - harmPoly (parDeg A u) c (latPt δ n)) ≤
          D ^ 2 * (2 * t ^ 2 + 18 * k ^ 2 * H ^ 2) := by
    intro b f t H h1 h2 h3 h4 h5
    obtain ⟨c, hc, h6⟩ := hlow (parCut A u) δ t b (hu.trans hU) hδ0 hδ2 hsm h1 f h3 h4
    refine ⟨c, hc, ?_⟩
    have hH0 : 0 ≤ H := (Real.sqrt_nonneg _).trans h5
    have h7 : (δ + lenR b ^ 2 + Real.exp (-(10 * parCut A u))) * Real.sqrt (h1Sq δ 1 0 f) ≤
        3 * k * H :=
      mul_le_mul (by linarith) h5 (Real.sqrt_nonneg _) (by positivity)
    have h8 := h6.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl t) h7)
      (hD0.le.trans_eq hD))
    rw [← hD] at h8
    have h9 := (Real.sqrt_le_left (mul_nonneg hD0.le (add_nonneg h4.1 (by positivity)))).1 h8
    rw [mul_pow] at h9
    refine h9.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg D))
    linarith [sq_nonneg (t - 3 * k * H)]
  have hblk : ∀ κ, ∃ c : ℤ → ℂ, (κ ∉ lowSet N u B → ∀ l, c l = 0) ∧ (∀ l, Odd l → c l = 0) ∧
      (κ ∈ lowSet N u B →
        h1Sq δ 1 0 (fun n => block w κ n - harmPoly (parDeg A u) c (latPt δ n)) ≤
          D ^ 2 * (2 * τ κ ^ 2 + 18 * k ^ 2 * h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ))) := by
    intro κ
    by_cases hκ : κ ∈ lowSet N u B
    · have h1 := (modes_mem_low hK0 κ).1 hκ
      have h0 : 0 ≤ lenR (scaledFreq δ κ) := Real.sqrt_nonneg _
      have h2 : lenR (scaledFreq δ κ) ^ 2 ≤ k := by
        refine (pow_le_pow_left₀ h0 h1.le 2).trans ?_
        rw [div_eq_mul_inv, ← hk]
        exact hLK2
      obtain ⟨c, hc, h3⟩ := one _ _ _ _ (h1.le.trans hLK) h2 (hW κ).1 (hτs κ).1
        (Real.sqrt_le_sqrt (modes_h1_mass δ (lenR (scaledFreq δ κ)) (block w κ)).2.1)
      rw [Real.sq_sqrt (modes_h1_nonneg _ _ _)] at h3
      exact ⟨c, fun h => absurd hκ h, hc (hW κ).2.2, fun _ => h3⟩
    · exact ⟨0, fun _ _ => rfl, fun _ _ => rfl, fun h => absurd h hκ⟩
  choose c hc0 hcodd hc using hblk
  have hlen : lenR (0, 0) = 0 := by simp [lenR]
  obtain ⟨q, -, hq⟩ := one (0, 0) a (Ce * u ^ ℓe * parEps M N * k) (Ce * u ^ ℓe * parEps M N)
    (by rw [hlen]; exact zero_le_one) (by rw [hlen]; nlinarith) hL.supp_slot
    (by rw [hlen]; exact hDa)
    (Real.sqrt_le_iff.2 ⟨by positivity, hHa⟩)
  refine ⟨c, q, ⟨hc0, hcodd⟩, ?_, ?_⟩
  · have h1 : ∑ κ ∈ lowSet N u B, h1Sq δ 1 0 (lowErr δ (parDeg A u) w c κ) ≤
        ∑ κ, D ^ 2 * (2 * τ κ ^ 2 +
          18 * k ^ 2 * h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ)) :=
      (Finset.sum_le_sum fun κ hκ => hc κ hκ).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun κ _ _ => by
          have := modes_h1_nonneg δ (lenR (scaledFreq δ κ)) (block w κ)
          positivity)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : ∑ κ, τ κ ^ 2 ≤ (T * k) ^ 2 :=
      hτ.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hTb hk0.le) 2)
    have h3 : ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤ T ^ 2 :=
      hH.trans (pow_le_pow_left₀ (by positivity) hTb 2)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 18 * k ^ 2 by positivity)
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h2 zero_le_two) h4) (sq_nonneg D)).trans ?_)
    linarith [show 0 ≤ (D * T * k) ^ 2 by positivity]
  · refine hq.trans ?_
    have h1 : (Ce * u ^ ℓe * (parEps M N * k)) ^ 2 ≤ (T * (parEps M N * k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hTe (by positivity)) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 20 * D ^ 2 by positivity)
    linarith [show 0 ≤ (D * T * (parEps M N * k)) ^ 2 by positivity]

/-! ### The middle blocks -/

/-- The middle blocks `L ≤ |k| ≤ K (1 + 1/u)`, from (27.4) [eq:P13]. -/
theorem middle_total (ℓ₀ : ℝ) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ A C₀ : ℝ, 20 < A → ∃ C B₁ : ℝ, 0 < C ∧
    ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ, ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    let δ := parMesh u B N
    ∑ κ ∈ (lowSet N u B ∪ upSet N δ (1 + 1 / u))ᶜ,
        h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤
      (C * u ^ ℓ) ^ 2 * ((parL u B ^ 2)⁻¹ + diagSq w) := by
  obtain ⟨Cm, ℓm, hCm, hℓm, hmid⟩ := middle_le 1
  obtain ⟨Cu, hCu, hup⟩ := upper_le
  obtain ⟨ℓb, hℓb, hb⟩ := loc_blocks ℓ₀
  refine ⟨ℓm + 1 + ℓb, by positivity, fun A C₀ hA => ?_⟩
  obtain ⟨Cb, B₁, hCb, hb⟩ := hb A C₀ hA
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 10 ^ 5 * (A + 100) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  refine ⟨4 * (3 * Cm * s ^ ℓm + Cu * s) * (Cb + 1), max B₁ 1, by positivity, fun B hB => ?_⟩
  obtain ⟨hB1, hB3⟩ := max_le_iff.1 hB
  obtain ⟨u₁, hb⟩ := hb B hB1
  obtain ⟨u₃, hpar⟩ := modes_par hA hB3
  obtain ⟨u₄, hmesh⟩ := modes_mesh (Cu * s) hB3 hB3
  refine ⟨max u₁ (max u₃ u₄), fun u M d N _ hp X hX w a hL => ?_⟩
  intro δ
  have hp1 := modes_trace_le hp (le_max_left _ _)
  have hp3 := modes_trace_le hp ((le_max_left u₃ u₄).trans (le_max_right _ _))
  have hp4 := modes_trace_le hp ((le_max_right u₃ u₄).trans (le_max_right _ _))
  obtain ⟨hu, hU, hL1, hK0, hKL, hLK, -, hδ0, hδ2, hδK, -, hlog, -⟩ := hpar u M d N hp3
  obtain ⟨hH, τ, hτ, hτs⟩ := hb u M d N hp1 X hX w a hL
  obtain ⟨-, -, hW⟩ := modes_loc hL hδ0
  have hu0 : 0 < u := by linarith
  have hUs : parCut A u = s * u := by rw [hs, parCut]
  have hU1 : 1 ≤ parCut A u := hu.trans hU
  have hsm : Cu * parCut A u * δ ≤ 1 := by
    have h := hmesh u M d N hp4
    rwa [Real.rpow_one, mul_assoc Cu s u, ← hUs] at h
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (3 * Cm * s ^ ℓm + Cu * s) * u ^ (ℓm + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = parK u B / parL u B := ⟨_, rfl⟩
  have hL0 : 0 < parL u B := by linarith
  have hg1 : 1 ≤ g := by rw [hg, one_le_div hL0]; exact (div_le_one hK0).1 hLK
  have hD0 : 0 < D := by rw [hD]; positivity
  have hum : u ^ (ℓm + 1) = u ^ ℓm * u := by rw [Real.rpow_add hu0, Real.rpow_one]
  have hDm : Cm * parCut A u ^ ℓm * Real.sqrt (1 + Real.log (1 / δ)) ≤ D := by
    have h1 : 0 ≤ Cu * s * (u ^ ℓm * u) := by positivity
    rw [modes_cut_rpow hA hu, ← hs, hD, hum]
    have h2 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ Cm * (s ^ ℓm * u ^ ℓm) by positivity)
    linarith
  have hDu : Cu * parCut A u ≤ D := by
    have h1 : 0 ≤ 3 * Cm * s ^ ℓm * (u ^ ℓm * u) := by positivity
    have h2 : Cu * s * u ≤ Cu * s * (u ^ ℓm * u) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu0.le (Real.one_le_rpow hu hℓm))
        (by positivity)
    rw [hUs, hD, hum]
    linarith
  -- one block in the middle range
  have one : ∀ κ ∈ (lowSet N u B ∪ upSet N δ (1 + 1 / u))ᶜ,
      h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤ D ^ 2 * (12 * g ^ 2 * τ κ ^ 2 +
        3 * (parL u B ^ 2)⁻¹ * h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) +
          3 * ‖block w κ 0‖ ^ 2) := by
    intro κ hκ
    rw [Finset.mem_compl, Finset.mem_union, not_or, modes_mem_low hK0, not_lt] at hκ
    obtain ⟨hlo, -⟩ := hκ
    obtain ⟨hτB, hτC⟩ := hτs κ
    have hτ0 : 0 ≤ τ κ := hτB.1
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = lenR (scaledFreq δ κ) := ⟨_, rfl⟩
    rw [← hα] at hτB hτC ⊢
    replace hlo : parL u B / parK u B ≤ α := hα ▸ hlo
    have hα0 : 0 < α := lt_of_lt_of_le (div_pos hL0 hK0) hlo
    obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = Real.sqrt (h1Sq δ 1 α (block w κ)) := ⟨_, rfl⟩
    have hH0 : 0 ≤ H := hHdef ▸ Real.sqrt_nonneg _
    have hH2 : h1Sq δ 1 α (block w κ) = H ^ 2 := by
      rw [hHdef, Real.sq_sqrt (modes_h1_nonneg _ _ _)]
    have hgτ : τ κ ≤ g * τ κ := le_mul_of_one_le_left hτ0 hg1
    have key : H ≤ D * (2 * (g * τ κ) + (parL u B)⁻¹ * H + ‖block w κ 0‖) := by
      have hrest : 0 ≤ (parL u B)⁻¹ * H := by positivity
      rcases le_total α (1 + 1 / parCut A u) with h1 | h1
      · have h2 := hmid (parCut A u) (parCut A u) δ (τ κ) (τ κ) (scaledFreq δ κ) hU1 hU1
          (one_mul _).ge hδ0 hδ2 (hα ▸ hα0) (hα ▸ h1) (block w κ) (hW κ).2.2 (hW κ).1
          (hα ▸ hτB) (hα ▸ hτC)
        rw [← hα, ← hHdef] at h2
        have h3 : τ κ / α ≤ g * τ κ := by
          rw [div_le_iff₀ hα0]
          have h4 : 1 ≤ g * α := by
            have h5 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ g by linarith)
            refine le_trans (le_of_eq ?_) h5
            rw [hg]
            field_simp
          linarith [mul_le_mul_of_nonneg_right h4 hτ0]
        have h6 : δ * H ≤ (parL u B)⁻¹ * H :=
          mul_le_mul_of_nonneg_right (hδK.trans hKL) hH0
        have h7 : 0 ≤ τ κ + τ κ / α + δ * H + ‖block w κ 0‖ := by positivity
        exact h2.trans (mul_le_mul hDm (by linarith) h7 hD0.le)
      · obtain ⟨hc1, hc2⟩ := modes_freq_comp hδ0 κ
        have h2 := hup (parCut A u) δ (τ κ) (scaledFreq δ κ) 1 hU1 hδ0 hsm (hα ▸ h1) hc1 hc2
          (Or.inl rfl) (block w κ) (hW κ).2.1 (hα ▸ hτB)
        rw [← hα, ← hHdef] at h2
        exact h2.trans (mul_le_mul hDu (by linarith [norm_nonneg (block w κ 0)]) hτ0 hD0.le)
    rw [hH2]
    have h8 := pow_le_pow_left₀ hH0 key 2
    rw [mul_pow] at h8
    refine h8.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg D))
    rw [← inv_pow]
    linarith [sq_nonneg (2 * (g * τ κ) - (parL u B)⁻¹ * H),
      sq_nonneg (2 * (g * τ κ) - ‖block w κ 0‖),
      sq_nonneg ((parL u B)⁻¹ * H - ‖block w κ 0‖)]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Cb * u ^ ℓb := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have h1 := (Finset.sum_le_sum one).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun κ _ _ => by
      have := modes_h1_nonneg δ (lenR (scaledFreq δ κ)) (block w κ)
      positivity)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, block_parseval] at h1
  have hG : diagSq w = ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖w x 0‖ ^ 2 := by rw [diagSq]
  rw [← hG] at h1
  have hG0 : 0 ≤ diagSq w := by rw [hG]; positivity
  have hi0 : 0 ≤ (parL u B ^ 2)⁻¹ := by positivity
  have h2 : 12 * g ^ 2 * ∑ κ, τ κ ^ 2 ≤ 12 * T ^ 2 * (parL u B ^ 2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hτ (by positivity)).trans_eq ?_
    rw [← hT, hg]
    field_simp
  have h3 : 3 * (parL u B ^ 2)⁻¹ * ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ≤
      3 * (parL u B ^ 2)⁻¹ * T ^ 2 := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hC : D * (T + 1) * 4 ≤
      4 * (3 * Cm * s ^ ℓm + Cu * s) * (Cb + 1) * u ^ (ℓm + 1 + ℓb) := by
    have h4 : T + 1 ≤ (Cb + 1) * u ^ ℓb := by
      rw [hT]
      linarith [Real.one_le_rpow hu hℓb]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hD0.le)
      zero_le_four).trans_eq ?_
    rw [hD, Real.rpow_add hu0 (ℓm + 1)]
    ring
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hC 2) (add_nonneg hi0 hG0)))
  have h5 : 0 ≤ T * (parL u B ^ 2)⁻¹ := by positivity
  have h6 : 0 ≤ T ^ 2 * (parL u B ^ 2)⁻¹ := by positivity
  have h7 : 0 ≤ T * diagSq w := by positivity
  have h8 : 0 ≤ T ^ 2 * diagSq w := by positivity
  have h9 := mul_le_mul_of_nonneg_left (show 12 * g ^ 2 * (∑ κ, τ κ ^ 2) +
      3 * (parL u B ^ 2)⁻¹ * (∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ)) +
        3 * diagSq w ≤ 16 * (T + 1) ^ 2 * ((parL u B ^ 2)⁻¹ + diagSq w) by linarith) (sq_nonneg D)
  refine h9.trans_eq ?_
  ring

/-! ### The joint approximation -/

private lemma modes_harm_zero (J : ℕ) {c : ℤ → ℂ} (hc : ∀ l, c l = 0) (z : ℂ) :
    harmPoly J c z = 0 := by
  unfold harmPoly
  exact Finset.sum_eq_zero fun l _ => by rw [hc l, zero_mul]

/-- The two bounds of the coefficients from bounds of their squares. -/
private lemma modes_coef {c₁ C₂ V Y : ℝ} (hc : 0 < c₁) (hC : 0 < C₂) (hV : 0 ≤ V) (hY : 0 ≤ Y)
    (h1 : c₁ * V ^ 2 ≤ 2 + 4 * Y ^ 2) (h2 : 1 ≤ 4 * C₂ * V ^ 2 + 8 * Y ^ 2) :
    V ≤ (2 / c₁ + 4 * C₂ + 1) + (2 / c₁ + 4 * C₂ + 9) * Y ∧
      1 ≤ (2 / c₁ + 4 * C₂ + 1) * V + (2 / c₁ + 4 * C₂ + 9) * Y := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 / c₁ + 4 * C₂ + 1 := ⟨_, rfl⟩
  have h0 : 0 < 2 / c₁ := by positivity
  have e : 2 / c₁ + 4 * C₂ + 9 = C₁ + 8 := by rw [hC₁]; ring
  rw [e, ← hC₁]
  have g1 : 1 ≤ C₁ := by linarith
  have g2 : C₁ ≤ C₁ ^ 2 := le_self_pow₀ g1 two_ne_zero
  have hY2 := sq_nonneg Y
  have hV2 := sq_nonneg V
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h3 : V ^ 2 ≤ 2 / c₁ * (1 + 2 * Y ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have h4 : 2 / c₁ * (1 + 2 * Y ^ 2) ≤ C₁ * (1 + 2 * Y ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : 0 ≤ C₁ * Y := by positivity
    have h6 : 0 ≤ C₁ * (C₁ * Y) := by positivity
    have h7 : 0 ≤ C₁ * Y ^ 2 := by positivity
    have h8 : 0 ≤ C₁ ^ 2 * Y ^ 2 := by positivity
    linarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h3 : 4 * C₂ * V ^ 2 ≤ C₁ ^ 2 * V ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hV2
    have h5 : 0 ≤ C₁ * V * (C₁ + 8) * Y := by positivity
    have h7 : 0 ≤ C₁ * Y ^ 2 := by positivity
    have h8 : 0 ≤ C₁ ^ 2 * Y ^ 2 := by positivity
    linarith

/-- The joint approximation (27.9) [eq:P18], with the diagonal norm as an error term. The constant
`C₁` in the two bounds of the coefficients is absolute. -/
theorem joint_approx (ℓ₀ : ℝ) : ∃ ℓ C₁ : ℝ, 0 ≤ ℓ ∧ 0 < C₁ ∧ ∀ A C₀ : ℝ, 20 < A →
    ∃ C B₁ : ℝ, 0 < C ∧ ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a →
    let δ := parMesh u B N
    let J := parDeg A u
    ∃ (c : Site N → ℤ → ℂ) (q : ℤ → ℂ), LowCoef u B c ∧
      ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ) ≤
        (C * u ^ ℓ) ^ 2 * ((parL u B ^ 2)⁻¹ + diagSq w) ∧
      h1Sq δ 1 0 (fun n => a n - harmPoly J q (latPt δ n)) ≤
        (C * u ^ ℓ * parEps M N / parK u B) ^ 2 ∧
      let V := Real.sqrt ((∑ κ, coefSq J (c κ)) + coefSq J q / parEps M N ^ 2)
      V ≤ C₁ + C * u ^ ℓ * ((parL u B)⁻¹ + Real.sqrt (diagSq w)) ∧
        1 ≤ C₁ * V + C * u ^ ℓ * ((parL u B)⁻¹ + Real.sqrt (diagSq w)) := by
  obtain ⟨c₁, C₂, ℓ₂, hc₁, hC₂, hℓ₂, hsamp⟩ := harmPoly_sample_norm
  obtain ⟨ℓl, hℓl, hl⟩ := low_total ℓ₀
  obtain ⟨ℓm, hℓm, hm⟩ := middle_total ℓ₀
  obtain ⟨ℓu, hℓu, hup⟩ := upper_total ℓ₀
  refine ⟨ℓl + ℓm + ℓu, 2 / c₁ + 4 * C₂ + 1, by positivity, by positivity, fun A C₀ hA => ?_⟩
  obtain ⟨Cl, B₁, hCl, hl⟩ := hl A C₀ hA
  obtain ⟨Cm, B₂, hCm, hm⟩ := hm A C₀ hA
  obtain ⟨Cu, B₃, hCu, hup⟩ := hup A C₀ hA
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * Cl + Cm + Cu := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hE9 : 1 ≤ 2 / c₁ + 4 * C₂ + 9 := by linarith [show 0 < 2 / c₁ + 4 * C₂ by positivity]
  refine ⟨E * (2 / c₁ + 4 * C₂ + 9), max (max B₁ B₂) (max B₃ (max 1 ℓ₂)), by positivity,
    fun B hB => ?_⟩
  obtain ⟨⟨hB1, hB2⟩, hB3, hB4, hB5⟩ : (B₁ ≤ B ∧ B₂ ≤ B) ∧ B₃ ≤ B ∧ 1 ≤ B ∧ ℓ₂ ≤ B := by
    simpa only [max_le_iff] using hB
  obtain ⟨u₁, hl⟩ := hl B hB1
  obtain ⟨u₂, hm⟩ := hm B hB2
  obtain ⟨u₃, hup⟩ := hup B hB3
  obtain ⟨u₄, hpar⟩ := modes_par hA hB4
  obtain ⟨u₅, hmesh⟩ := modes_mesh (C₂ * (101 * (10 ^ 5 * (A + 100))) ^ ℓ₂) hB4 hB5
  refine ⟨max (max u₁ u₂) (max u₃ (max u₄ u₅)), fun u M d N _ hp X hX w a hL => ?_⟩
  intro δ J
  obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ : (u₁ ≤ u ∧ u₂ ≤ u) ∧ u₃ ≤ u ∧ u₄ ≤ u ∧ u₅ ≤ u := by
    simpa only [max_le_iff] using hp.large
  obtain ⟨hu, hU, hL1, hK0, hKL, hLK, -, hδ0, hδ2, -, -, -, hε0⟩ :=
    hpar u M d N { hp with large := g4 }
  obtain ⟨c, q, hc, hlow, hprof⟩ := hl u M d N { hp with large := g1 } X hX w a hL
  have hmid := hm u M d N { hp with large := g2 } X hX w a hL
  have hupp := (hup u M d N { hp with large := g3 } X hX w a hL).1
  obtain ⟨hwf, haf, hW⟩ := modes_loc hL hδ0
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < parL u B := by linarith
  have hG0 : 0 ≤ diagSq w := by unfold diagSq; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = diagSq w := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = (parL u B)⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (parK u B)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = parEps M N := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = u ^ (ℓl + ℓm + ℓu) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hi0 : 0 < i := by rw [hi]; positivity
  have hk0 : 0 < k := by rw [hk]; positivity
  have hvl : u ^ ℓl ≤ v := hv ▸ Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hvm : u ^ ℓm ≤ v := hv ▸ Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hvu : u ^ ℓu ≤ v := hv ▸ Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  simp only [div_eq_mul_inv, ← inv_pow] at hlow hprof hmid hupp ⊢
  simp only [← div_eq_mul_inv 2 c₁, ← hi, ← hk, ← hε, ← hG, ← hv]
    at hKL hε0 hG0 hlow hprof hmid hupp ⊢
  -- the three ranges, measured by `i² + G`
  have hiG : i ^ 2 ≤ i ^ 2 + G := le_add_of_nonneg_right hG0
  have small : ∀ x y : ℝ, 0 < x → 0 ≤ y → y ≤ v →
      (x * y * k) ^ 2 ≤ x ^ 2 * (v ^ 2 * (i ^ 2 + G)) := by
    intro x y hx hy hyv
    have h1 : x * y * k ≤ x * v * i :=
      mul_le_mul (mul_le_mul_of_nonneg_left hyv hx.le) hKL hk0.le (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hiG (show 0 ≤ x ^ 2 * v ^ 2 by positivity)
    linarith
  have hQ0 : 0 ≤ v ^ 2 * (i ^ 2 + G) := by positivity
  have hfirst : ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ) ≤
      (E * v) ^ 2 * (i ^ 2 + G) := by
    have h1 : ∑ κ ∈ lowSet N u B, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ) ≤
        2 * (Cl ^ 2 * (v ^ 2 * (i ^ 2 + G))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hlow.trans (small Cl _ hCl (by positivity) hvl)) zero_le_two)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun κ hκ => ?_
      refine (modes_h1_mass δ _ _).2.2.trans
        (mul_le_mul_of_nonneg_right ?_ (modes_h1_nonneg _ _ _))
      have h2 : lenR (scaledFreq δ κ) ≤ 1 :=
        ((modes_mem_low hK0 κ).1 hκ).le.trans hLK
      have h3 : lenR (scaledFreq δ κ) ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) h2
      linarith
    have h2 : ∑ κ ∈ (lowSet N u B)ᶜ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ) ≤
        Cu ^ 2 * (v ^ 2 * (i ^ 2 + G)) + (Cm * v) ^ 2 * (i ^ 2 + G) := by
      have h3 : ∀ κ ∈ (lowSet N u B)ᶜ, lowErr δ J w c κ = block w κ := fun κ hκ => by
        funext n
        unfold lowErr
        rw [modes_harm_zero J (hc.1 κ (Finset.mem_compl.1 hκ)), sub_zero]
      rw [Finset.sum_congr rfl fun κ hκ => by rw [h3 κ hκ]]
      have h4 : (lowSet N u B)ᶜ ⊆ upSet N δ (1 + 1 / u) ∪
          (lowSet N u B ∪ upSet N δ (1 + 1 / u))ᶜ := fun κ hκ => by
        simp only [Finset.mem_union, Finset.mem_compl] at hκ ⊢
        tauto
      have h0 : ∀ κ, 0 ≤ h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) := fun κ =>
        modes_h1_nonneg _ _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg h4 fun κ _ _ => h0 κ).trans ?_
      refine (le_add_of_nonneg_right (Finset.sum_nonneg fun κ _ => h0 κ)).trans
        ((Finset.sum_union_inter).le.trans (add_le_add ?_ ?_))
      · rw [div_eq_mul_inv 1 u]
        exact hupp.trans (small Cu _ hCu (by positivity) hvu)
      · rw [div_eq_mul_inv 1 u]
        exact hmid.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hvm hCm.le) 2) (by positivity))
    rw [← Finset.sum_add_sum_compl (lowSet N u B)]
    have h5 : 2 * Cl ^ 2 + Cu ^ 2 + Cm ^ 2 ≤ E ^ 2 := by
      rw [hE]
      linarith [mul_pos hCl hCm, mul_pos hCl hCu, mul_pos hCm hCu, sq_nonneg Cl]
    have h6 := mul_le_mul_of_nonneg_right h5 hQ0
    linarith
  have hE1 : E ≤ E * (2 / c₁ + 4 * C₂ + 9) := le_mul_of_one_le_right hE0.le hE9
  refine ⟨c, q, hc, ?_, ?_, ?_⟩
  · exact hfirst.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hE1 hv0.le) 2) (by positivity))
  · refine hprof.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε0.le) hk0.le
    refine mul_le_mul (le_trans ?_ hE1) hvl (by positivity) (by positivity)
    rw [hE]
    linarith
  -- the coefficients
  have hsm : C₂ * δ * (1 + (J : ℝ)) ^ ℓ₂ ≤ 1 := by
    have h1 : (1 + (J : ℝ)) ^ ℓ₂ ≤ (101 * (10 ^ 5 * (A + 100))) ^ ℓ₂ * u ^ ℓ₂ := by
      rw [← Real.mul_rpow (by linarith) hu0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hℓ₂
      have h2 : (J : ℝ) ≤ 100 * parCut A u := Nat.floor_le (by linarith)
      have h3 : parCut A u = 10 ^ 5 * (A + 100) * u := by rw [parCut]
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_trans (le_of_eq ?_)
      (hmesh u M d N { hp with large := g5 }))
    ring
  have hS := fun b : ℤ → ℂ => hsamp δ J b hδ0 (hδ2.trans (by norm_num)) hsm
  have hSs : ∀ b : ℤ → ℂ,
      Summable fun n => (wgt δ n ^ (1 : ℤ) * ‖harmPoly J b (latPt δ n)‖) ^ 2 := fun b => by
    simpa only [zpow_one] using (hS b).1
  have hcoef0 : ∀ b : ℤ → ℂ, 0 ≤ coefSq J b := fun b => by unfold coefSq; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℝ,
      V = Real.sqrt ((∑ κ, coefSq J (c κ)) + coefSq J q * ε⁻¹ ^ 2) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ Real.sqrt_nonneg _
  have hV2 : V ^ 2 = (∑ κ, coefSq J (c κ)) + coefSq J q * ε⁻¹ ^ 2 := by
    rw [hV, Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun κ _ => hcoef0 _)
      (mul_nonneg (hcoef0 q) (by positivity)))]
  -- the normalization
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = (∑ κ, l2Sq δ 1 (block w κ)) + l2Sq δ 1 a * ε⁻¹ ^ 2 := ⟨_, rfl⟩
  have hS12 : S ≤ 1 ∧ 1 ≤ 2 * S := by
    have h1 := hL.normal
    rw [modes_parseval _ hwf fun κ => (hW κ).2.1, ← hε] at h1
    have h2 := Real.sq_sqrt (Finset.sum_nonneg fun κ (_ : κ ∈ Finset.univ) =>
      modes_l2_nonneg δ (block w κ))
    have h3 := Real.sq_sqrt (modes_l2_nonneg δ a)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (∑ κ, l2Sq δ 1 (block w κ)) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ε⁻¹ * Real.sqrt (l2Sq δ 1 a) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hxy : x + y = 1 := by rw [hx, hy]; exact h1
    have hSxy : S = x ^ 2 + y ^ 2 := by
      rw [hSdef, hx, h2, hy, mul_pow, h3, mul_comm (l2Sq δ 1 a)]
    have h4 : x ^ 2 + y ^ 2 + 2 * (x * y) = 1 := by
      linear_combination (x + y + 1) * hxy
    rw [hSxy]
    exact ⟨by linarith [mul_nonneg hx0 hy0], by linarith [sq_nonneg (x - y)]⟩
  -- the error and the samples
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (∑ κ, l2Sq δ 1 (lowErr δ J w c κ)) +
      l2Sq δ 1 (fun n => a n - harmPoly J q (latPt δ n)) * ε⁻¹ ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (∑ κ, l2Sq δ 1 fun n => harmPoly J (c κ) (latPt δ n)) +
      l2Sq δ 1 (fun n => harmPoly J q (latPt δ n)) * ε⁻¹ ^ 2 := ⟨_, rfl⟩
  have hεi : 0 < ε⁻¹ ^ 2 := by positivity
  have he2 : e ≤ 2 * ((E * v) ^ 2 * (i ^ 2 + G)) := by
    have h1 : ∑ κ, l2Sq δ 1 (lowErr δ J w c κ) ≤ (E * v) ^ 2 * (i ^ 2 + G) :=
      (Finset.sum_le_sum fun κ _ => (modes_h1_mass δ (lenR (scaledFreq δ κ)) _).1.trans
        (modes_h1_mass δ (lenR (scaledFreq δ κ)) _).2.1).trans hfirst
    have h2 := mul_le_mul_of_nonneg_right ((modes_h1_mass δ 0 _).1.trans hprof) hεi.le
    have h3 : (Cl * u ^ ℓl * ε * k) ^ 2 * ε⁻¹ ^ 2 = (Cl * u ^ ℓl * k) ^ 2 := by
      field_simp
    have h4 := small Cl _ hCl (by positivity) hvl
    have h5 : Cl ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hCl.le (by rw [hE]; linarith) 2
    have h6 := mul_le_mul_of_nonneg_right h5 hQ0
    rw [h3] at h2
    rw [he]
    linarith
  have hPS : P ≤ 2 * S + 2 * e ∧ S ≤ 2 * P + 2 * e := by
    have h1 := fun κ => modes_l2_two (modes_summable δ (hW κ).2.1) (hSs (c κ))
    have h2 := modes_l2_two (modes_summable δ haf) (hSs q)
    have h3 := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) => (h1 κ).1
    have h4 := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) => (h1 κ).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3 h4
    have h5 := mul_le_mul_of_nonneg_right h2.1 hεi.le
    have h6 := mul_le_mul_of_nonneg_right h2.2 hεi.le
    have h7 : e = (∑ κ, l2Sq δ 1 (fun n => (block w κ n - harmPoly J (c κ) (latPt δ n)))) +
        l2Sq δ 1 (fun n => a n - harmPoly J q (latPt δ n)) * ε⁻¹ ^ 2 := he
    rw [h7, hSdef, hP]
    exact ⟨by linarith, by linarith⟩
  have hPV : c₁ * V ^ 2 ≤ P ∧ P ≤ C₂ * V ^ 2 := by
    have h1 := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) => (hS (c κ)).2.1
    have h2 := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) => (hS (c κ)).2.2.1
    have h3 := mul_le_mul_of_nonneg_right (hS q).2.1 hεi.le
    have h4 := mul_le_mul_of_nonneg_right (hS q).2.2.1 hεi.le
    rw [← Finset.mul_sum] at h1 h2
    rw [hV2, hP]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = E * v * (i + Real.sqrt G) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hY2 : (E * v) ^ 2 * (i ^ 2 + G) ≤ Y ^ 2 := by
    rw [hY, mul_pow (E * v)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : 0 ≤ i * Real.sqrt G := by positivity
    linarith [Real.sq_sqrt hG0]
  have hfin := modes_coef hc₁ hC₂ hV0 hY0 (by linarith) (by linarith)
  have hCY : E * (2 / c₁ + 4 * C₂ + 9) * v * (i + Real.sqrt G) =
      (2 / c₁ + 4 * C₂ + 9) * Y := by
    rw [hY]
    ring
  rw [← hV, hCY]
  exact hfin

end AndersonEdge.Chart
