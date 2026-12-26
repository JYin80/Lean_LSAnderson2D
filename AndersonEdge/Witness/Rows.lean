module

public import AndersonEdge.Lower.TestRows

/-!
# The exponent rows of §41

§41 [sec:witness] at the late round `s`: the rows in `R_s = θa_st_s/1000` and `t_s` that the
transfer of a failed test uses, with one constant `C` for the constants of the path and the
constant `c` of the dimension `ck_*/log(2 + k_*)` kept from a list.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

open AndersonEdge.Lower

/-- The cost `1 + L_{s−1} + log u + √t_s + t_s/√u + t_s√(k_*/u)` of the entries at the late round
`s`, (30.5) [eq:D6]. -/
def lateCost (u θ : ℝ) (s : ℕ) : ℝ :=
  1 + lateDepth u θ (s - 1) + Real.log u + √(lateScale u s) + lateScale u s / √u +
    lateScale u s * √(listCut u / u)

/-- **The rows of §41 [sec:witness]** at the late round `s` for the constant `C`, the smallness
`ε` of §40 [sec:det], and a dimension `k` of the lists: the entries, the sites, the weights and
the columns; the annuli of the lists; the source in the annuli; the time `θa_s < 1/2`; the product
`kR ≥ u^{3/2}`; the number of lists; the volume (30.4) [eq:D5]; the appended coordinates. -/
structure WitnessRows (u θ ε C : ℝ) (k s : ℕ) : Prop where
  /-- `CJ₀·cost ≤ εR_s`. -/
  cost : C * (varCost u * lateCost u θ s) ≤ ε * testRate u θ s
  /-- `C log u + 60(k_* + 3) ≤ R_s/10`. -/
  annuli : C * Real.log u + 60 * ((listCut u : ℝ) + 3) ≤ testRate u θ s / 10
  /-- `C·cost + R_s/10 ≤ t_s/2`. -/
  source : C * lateCost u θ s + testRate u θ s / 10 ≤ lateScale u s / 2
  /-- `1000R_s + C·cost ≤ t_s/2`. -/
  time : 1000 * testRate u θ s + C * lateCost u θ s ≤ lateScale u s / 2
  /-- `u^{3/2} ≤ kR_s`. -/
  product : u ^ (3 / 2 : ℝ) ≤ k * testRate u θ s
  /-- `Ck_*(H₀ + log u) ≤ εkR_s`. -/
  lists : C * (listCut u * (sizeCut u + Real.log u)) ≤ ε * (k * testRate u θ s)
  /-- `CJ₀(1 + 𝓗)(H₀ + log u) ≤ εkR_s`. -/
  volume : C * (varCost u * (1 + volCost u) * (sizeCut u + Real.log u)) ≤
    ε * (k * testRate u θ s)
  /-- `300(uD^{−1.20018} + 3) ≤ k`. -/
  added : 300 * (u * scaleD u ^ (-(120018 / 100000) : ℝ) + 3) ≤ k

/-! ### Powers of `u` -/

/-- A power of `D` is a power of `u`. -/
private theorem witRows_scaleD {u : ℝ} (hu : 0 < u) (e : ℝ) :
    scaleD u ^ e = u ^ (e / 10000) := by
  unfold scaleD
  rw [← Real.rpow_mul hu.le, one_div_mul_eq_div]

/-- `uD^e` is a power of `u`. -/
private theorem witRows_mul_scaleD {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u * scaleD u ^ e = u ^ (1 + e / 10000) := by
  rw [witRows_scaleD hu, Real.rpow_add hu, Real.rpow_one]

/-- `u²D^e` is a power of `u`. -/
private theorem witRows_sq_mul_scaleD {u : ℝ} (hu : 0 < u) (e : ℝ) :
    u ^ 2 * scaleD u ^ e = u ^ (2 + e / 10000) := by
  rw [witRows_scaleD hu, Real.rpow_add hu, Real.rpow_two]

/-- `J₀𝓗H₀` as a power of `u`. -/
private theorem witRows_volume_eq {u : ℝ} (hu : 0 < u) :
    varCost u * volCost u * sizeCut u = u ^ (2 - 3 / 10 ^ 5 + 1 / 10 ^ 9 : ℝ) := by
  unfold varCost volCost sizeCut fineExp
  rw [witRows_sq_mul_scaleD hu, ← Real.rpow_add hu, ← Real.rpow_add hu]
  norm_num

/-- `θa_s < 1/2` in the form `1000R_s ≤ t_s/4`, for `u ≥ 1` and `θ ≤ 1/4`. -/
private theorem witRows_rate_le {u θ : ℝ} (hu : 1 ≤ u) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (s : ℕ) :
    0 ≤ testRate u θ s ∧ 1000 * testRate u θ s ≤ lateScale u s / 4 := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have ha0 : 0 ≤ lateSlope u s := Real.rpow_nonneg (by linarith) _
  have ha1 : lateSlope u s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD (neg_nonpos.2 (by positivity))
  have ht : 0 ≤ lateScale u s := by
    have : 0 ≤ scaleD u := by linarith
    unfold lateScale ordScale; positivity
  have h1 : θ * lateSlope u s ≤ 1 / 4 := by nlinarith
  unfold testRate
  constructor
  · positivity
  · nlinarith

/-- The cost is at least `log u` and at least `1`, for `u ≥ 1` and `θ > 0`. -/
private theorem witRows_cost_ge {u θ : ℝ} (hu : 1 ≤ u) (hθ : 0 < θ) (s : ℕ) :
    1 ≤ lateCost u θ s ∧ Real.log u ≤ lateCost u θ s := by
  have hD : 0 ≤ scaleD u := Real.rpow_nonneg (by linarith) _
  have ht : ∀ n, 0 ≤ lateScale u n := fun n => by unfold lateScale ordScale; positivity
  have ha : ∀ n, 0 ≤ lateSlope u n := fun n => Real.rpow_nonneg hD _
  have hL : 0 ≤ lateDepth u θ (s - 1) := by
    unfold lateDepth
    split_ifs
    · exact ht 0
    · exact mul_nonneg (mul_nonneg hθ.le (ha _)) (ht _)
  have hl := Real.log_nonneg hu
  have h1 := Real.sqrt_nonneg (lateScale u s)
  have h2 : 0 ≤ lateScale u s / √u := div_nonneg (ht s) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ lateScale u s * √(listCut u / u) := mul_nonneg (ht s) (Real.sqrt_nonneg _)
  unfold lateCost
  constructor <;> linarith

/-- The dimension `k ≥ ck_*/log(2 + k_*)` satisfies `k ≥ (c/2)k_*/log u`, for `u ≥ 2`. -/
private theorem witRows_dim {u c : ℝ} (hu : 2 ≤ u) (hc : 0 < c) (hk : (listCut u : ℝ) ≤ u) {k : ℕ}
    (h : c * (listCut u / Real.log (2 + listCut u)) ≤ k) :
    c / 2 * listCut u / Real.log u ≤ k := by
  have hu0 : 0 < u := by linarith
  have hk0 : (0 : ℝ) ≤ listCut u := Nat.cast_nonneg _
  have hl0 : 0 < Real.log (2 + listCut u) := Real.log_pos (by linarith)
  have hl : 0 < Real.log u := Real.log_pos (by linarith)
  have hle : Real.log (2 + listCut u) ≤ 2 * Real.log u := by
    rw [show 2 * Real.log u = Real.log (u ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by nlinarith)
  refine le_trans ?_ h
  calc c / 2 * listCut u / Real.log u = c * (listCut u / (2 * Real.log u)) := by
        field_simp
    _ ≤ _ := by gcongr

/-! ### The rows -/

/-- **The rows hold for large `u`**, §41 [sec:witness]: for `0 < θ ≤ 1/4`, `ε > 0`, every `C`, and
every dimension `k ≥ ck_*/log(2 + k_*)` with `c > 0`; `θ`, `ε`, `C`, `c` are fixed before `u`. -/
theorem witnessRows_eventually {θ ε C c : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (hε : 0 < ε)
    (hc : 0 < c) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ s, 1 ≤ s → s ≤ numLate → ∀ k : ℕ,
      c * (listCut u / Real.log (2 + listCut u)) ≤ k → WitnessRows u θ ε C k s := by
  have hA : 0 < |C| + 1 := by positivity
  have hCA : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hm : 0 < min ε (1 / 40) := lt_min hε (by norm_num)
  have hθ1 : θ ≤ 1 := by linarith
  have hκ : 0 < c / 2 := by positivity
  have hp : 0 < c / 2 * θ / 2000 := by positivity
  obtain ⟨u1, H1⟩ := testRatios_eventually hθ hθ1
  obtain ⟨u2, H2⟩ := testCosts_eventually 0 hθ hθ1 (div_pos hm hA)
  obtain ⟨u3, H3⟩ := testProducts_eventually 0 hθ hθ1 hκ one_pos (div_pos hε hA)
  obtain ⟨u4, H4⟩ := log_pow_absorb (C := 9600) (g := 1 / 10 ^ 7) 0
    (show 0 < θ / 1000 by positivity) (by norm_num)
  obtain ⟨u5, H5⟩ := log_pow_absorb (C := 1) (g := 1 / 10 ^ 7) 1 hp (by norm_num)
  obtain ⟨u6, H6⟩ := log_pow_absorb (C := 4 * (|C| + 1)) (g := 1 / 10 ^ 7) 2 (mul_pos hε hp)
    (by norm_num)
  obtain ⟨u7, H7⟩ := log_pow_absorb (C := 1200) (g := 1 / 10 ^ 7) 1
    (show 0 < c / 4 by positivity) (by norm_num)
  refine ⟨max u1 (max u2 (max u3 (max u4 (max u5 (max u6 (max u7 (Real.exp 1))))))),
    fun u hu s hs hs' k hk => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hu
  have R1 := H1 u b1
  have R3 := H3 u b3
  have hu2 : 2 ≤ u := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hl : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have hl0 : 0 < Real.log u := by linarith
  obtain ⟨hR0, hRt⟩ := witRows_rate_le hu1 hθ hθ' s
  obtain ⟨hc1, hcl⟩ := witRows_cost_ge hu1 hθ s
  have hJ : 1 ≤ varCost u := Real.one_le_rpow hu1 (by unfold fineExp; norm_num)
  have hH : 1 ≤ sizeCut u := Real.one_le_rpow hu1 (by unfold fineExp; norm_num)
  have hcut : u * scaleD u ^ (-(5 / 100) : ℝ) = u ^ (1 - 5 / 1000000 : ℝ) := by
    rw [witRows_mul_scaleD hu0]; norm_num
  have k1 := R1.cut_ge
  have k2 := R1.cut_le
  rw [hcut] at k1 k2
  have hk0 : 0 < listCut u := by
    have : (0 : ℝ) < listCut u := lt_of_lt_of_le (by positivity) k1
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ listCut u := by exact_mod_cast hk0
  have hkH : listCut u * sizeCut u ≤ u := by
    calc listCut u * sizeCut u ≤ u ^ (1 - 5 / 1000000 : ℝ) * u ^ (4 * fineExp) :=
          mul_le_mul_of_nonneg_right k2 (by linarith)
      _ = u ^ (1 - 5 / 1000000 + 4 * fineExp : ℝ) := (Real.rpow_add hu0 _ _).symm
      _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by unfold fineExp; norm_num)
      _ = u := Real.rpow_one u
  have hku : (listCut u : ℝ) ≤ u := by nlinarith
  have hd := witRows_dim hu2 hc hku hk
  -- the cost against the smallness and against `1/40`
  have legs : (|C| + 1) * (varCost u * lateCost u θ s) ≤ min ε (1 / 40) * testRate u θ s := by
    have h := (H2 u b2).legs s hs hs'
    rw [pow_zero, one_mul, div_mul_eq_mul_div, le_div_iff₀ hA] at h
    unfold lateCost
    linarith
  have hJc : lateCost u θ s ≤ varCost u * lateCost u θ s := by nlinarith
  have hsmall : (|C| + 1) * lateCost u θ s ≤ testRate u θ s / 40 := by
    have h1 := mul_le_mul_of_nonneg_left hJc hA.le
    have h2 := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 40)) hR0
    linarith
  have hCc : C * lateCost u θ s ≤ testRate u θ s / 40 :=
    (mul_le_mul_of_nonneg_right hCA (by linarith)).trans hsmall
  -- the product
  have prod : c / 2 * θ / 2000 * u ^ (2 - 8998 / 10 ^ 9 : ℝ) ≤
      k * testRate u θ s * Real.log u := by
    have h := R3.product s hs hs' k hd
    rw [witRows_sq_mul_scaleD hu0, div_le_iff₀ hl0] at h
    norm_num at h ⊢
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hCA (show 0 ≤ varCost u * lateCost u θ s by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right (min_le_left ε (1 / 40)) hR0
    linarith
  · have h1 : C * Real.log u ≤ testRate u θ s / 40 := by
      have h2 := mul_le_mul_of_nonneg_right hCA hl0.le
      have h3 := mul_le_mul_of_nonneg_left hcl hA.le
      linarith
    have h2 : 9600 * (listCut u : ℝ) ≤ testRate u θ s := by
      refine le_trans ?_ (R1.rate_cut s hs hs')
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have h3 := H4 u b4 0 (1002 / 100000 / 10000) (by norm_num)
      rw [pow_zero, Real.rpow_zero, mul_one, mul_one] at h3
      rwa [witRows_scaleD hu0]
    linarith
  · linarith
  · linarith
  · have h := H5 u b5 (3 / 2) (2 - 8998 / 10 ^ 9) (by norm_num)
    rw [pow_one, one_mul] at h
    exact le_of_mul_le_mul_left (by linarith) hl0
  · have h := R3.lists s hs hs' k hd
    rw [pow_zero, one_mul, div_mul_eq_mul_div, le_div_iff₀ hA] at h
    have h0 : 0 ≤ listCut u * (sizeCut u + Real.log u) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hCA h0
    have h2 : (|C| + 1) * (listCut u * (sizeCut u + Real.log u)) ≤
        (|C| + 1) * (u + listCut u * Real.log u) :=
      mul_le_mul_of_nonneg_left (by linarith) hA.le
    linarith
  · have hV : 1 ≤ volCost u := by
      unfold volCost
      rw [witRows_sq_mul_scaleD hu0]
      exact Real.one_le_rpow hu1 (by norm_num)
    have h := H6 u b6 (2 - 3 / 10 ^ 5 + 1 / 10 ^ 9) (2 - 8998 / 10 ^ 9) (by norm_num)
    rw [← witRows_volume_eq hu0] at h
    have h0 : 0 ≤ varCost u * (1 + volCost u) * (sizeCut u + Real.log u) := by positivity
    have h1 : varCost u * (1 + volCost u) * (sizeCut u + Real.log u) ≤
        varCost u * (2 * volCost u) * (2 * (sizeCut u * Real.log u)) := by
      have h2 : sizeCut u + Real.log u ≤ 2 * (sizeCut u * Real.log u) := by nlinarith
      have h3 : 1 + volCost u ≤ 2 * volCost u := by linarith
      gcongr
    have h2 := mul_le_mul_of_nonneg_right hCA h0
    have h3 := mul_le_mul_of_nonneg_left h1 hA.le
    have h4 := mul_le_mul_of_nonneg_left prod hε.le
    refine le_of_mul_le_mul_left ?_ hl0
    have h5 := mul_le_mul_of_nonneg_left (h2.trans h3) hl0.le
    linarith
  · have h := H7 u b7 (1 - 120018 / 10 ^ 9) (1 - 5 / 1000000) (by norm_num)
    have hx : u * scaleD u ^ (-(120018 / 100000) : ℝ) = u ^ (1 - 120018 / 10 ^ 9 : ℝ) := by
      rw [witRows_mul_scaleD hu0]; norm_num
    have hx1 : 1 ≤ u ^ (1 - 120018 / 10 ^ 9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    rw [hx]
    refine le_trans ?_ hd
    rw [le_div_iff₀ hl0]
    have h1 := mul_le_mul_of_nonneg_left k1 hκ.le
    have h2 : 300 * (u ^ (1 - 120018 / 10 ^ 9 : ℝ) + 3) * Real.log u ≤
        1200 * u ^ (1 - 120018 / 10 ^ 9 : ℝ) * Real.log u :=
      mul_le_mul_of_nonneg_right (by linarith) hl0.le
    linarith

end AndersonEdge
