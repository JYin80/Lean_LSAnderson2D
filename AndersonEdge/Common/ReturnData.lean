module

public import AndersonEdge.Common.LegRun
public import AndersonEdge.Common.Orders
public import AndersonEdge.Returns.ElapsedRoot
public import Anderson2D.Host.Spatial
public import Anderson2D.Unif.DynGenR
public import Anderson2D.Unif.UniformEst

/-!
# The hypotheses of a return from the data of an interval

§25.6 [sub:common-path-6]: at the end `t` of an interval, the state, the sources and the success of
the selected eligible components give the hypotheses `ReturnHyp` of the restoration, with charge at
most `2r_t + 2`, `r_t = tu^{−.0001}`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Inner Anderson2D.Return

noncomputable section

namespace AndersonEdge

/-- The state `d` of the operator `H + diag(Z)` at the physical time `t`, before a return, §25.4
[sub:common-path-4]: the tests, the native potential, the positive root, the logarithm `αt/2` of the
entries, and the sources (24.6) [eq:G62] on two sites. -/
structure RetState {l : ℕ} [NeZero l] (p : GoodPar) (m₀ : ℂ) (e κ ε α : ℝ) (m : ℕ) (C : ℕ → ℝ)
    (u h E t : ℝ) (H : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (d : RespData l) : Prop where
  /-- The ranges of the parameters, with the clock `T = 32u^{9/10}`. -/
  scale : NatScale ε l u h E (upT u)
  /-- The time. -/
  time : u ^ (0.00016 : ℝ) ≤ t ∧ t ≤ upT u
  /-- (A) [eq:gap] and (B) [eq:regular], with half of the exponent `αt` that a return may use. -/
  good : StateGood p m₀ e (α * t / 2) d
  /-- The native potential. -/
  native : LocalGood h (u ^ κ) 0 (u ^ κ) Z
  /-- The positive root. -/
  root : IsPositiveRoot (respHam' H Z) E d.β d.ν
  /-- The resolvent at the root. -/
  res : d.G = (fieldPencil (respHam' H Z) E d.β d.ν)⁻¹
  /-- The size and the width at the time `t`. -/
  size : d.m = u ∧ d.β = h ^ 2 * Real.exp (-t) / u
  /-- The sources on two sites. -/
  sites : ∀ y z, SourceFirst d (Real.exp (-(t / 150))) m C (siteCol z) y

section Aux

/-- `e^{−X} = h²` and `e^{X/2} = 1/h` for `X = −2 log h`, (15.4) [eq:dictionary]. -/
private lemma returnData_unit {h : ℝ} (hh : 0 < h) :
    Real.exp (-(-(2 * Real.log h))) = h ^ 2 ∧ Real.exp (-(2 * Real.log h) / 2) = 1 / h ∧
      Real.exp (-(2 * Real.log h)) = 1 / h ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_neg, two_mul, Real.exp_add, Real.exp_log hh, sq]
  · rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh, one_div]
  · rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hh, sq, one_div]

/-- The start `u^{.00016}` of the returns is above every multiple of `1 + log u`, §25.1
[sub:common-path-1]. -/
private lemma returnData_large (M : ℝ) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    M * (1 + Real.log u) ≤ u ^ (0.00016 : ℝ) := by
  have hc : 0 < 1 / (2 * (|M| + 1)) := by positivity
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1
    (((isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.00016 by norm_num)).bound hc).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := H u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith [(le_max_right u₁ 2).trans hu]
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
    one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  have h3 : M * (1 + Real.log u) ≤ (|M| + 1) * (2 * Real.log u) :=
    mul_le_mul (by linarith [le_abs_self M]) (by linarith) (by linarith) (by positivity)
  linarith

/-- The rows of a return at a time `t ≥ M(1 + log u)`, §25.6 [sub:common-path-6]: `u ≤ e^t`, the
shift and the volume are at most `e^{t/2}`, and a power of `u` is absorbed by `e^{−t/600}`. -/
private lemma returnData_rows {u t M c : ℝ} (hu : 1 ≤ u) (hc : 0 ≤ c) (h8 : 8 ≤ M)
    (h6 : 600 * (c + 1) ≤ M) (ht : M * (1 + Real.log u) ≤ t) :
    1 ≤ t ∧ u ≤ Real.exp t ∧ 16 * u ≤ Real.exp (t / 2) ∧ 28 * u ≤ Real.exp (t / 2) ∧
      2 * u ^ c * Real.exp (-(t / 150)) ≤ Real.exp (-(1 / 200 * t)) := by
  have hu0 : 0 < u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have h1 : 8 * (1 + Real.log u) ≤ t := (mul_le_mul_of_nonneg_right h8 (by linarith)).trans ht
  have h2 : 600 * (c + 1) * (1 + Real.log u) ≤ t :=
    (mul_le_mul_of_nonneg_right h6 (by linarith)).trans ht
  have h3 : u ≤ Real.exp t := (Real.log_le_iff_le_exp hu0).1 (by linarith)
  have h4 : 28 * u ≤ Real.exp (t / 2) := by
    have e4 : (28 : ℝ) ≤ Real.exp 4 := by
      have h5 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h5]
      exact le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
    calc 28 * u ≤ Real.exp 4 * Real.exp (Real.log u) := by
          rw [Real.exp_log hu0]
          exact mul_le_mul_of_nonneg_right e4 hu0.le
      _ = Real.exp (4 + Real.log u) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine ⟨by linarith, h3, by linarith, h4, ?_⟩
  have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.rpow_def_of_pos hu0]
  calc 2 * Real.exp (Real.log u * c) * Real.exp (-(t / 150))
      ≤ Real.exp 1 * Real.exp (Real.log u * c) * Real.exp (-(t / 150)) := by gcongr
    _ = Real.exp (1 + Real.log u * c + -(t / 150)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc hl])

/-- Comparability of the arcs of a partition is monotone in the two bounds of the lengths. -/
private lemma returnData_arc {l k : ℕ} {cz : ZMod l → Fin k} {κm κp κm' κp' ℓ ℓ' : ℝ}
    (H : ArcComparable cz κm κp ℓ) (h1 : κm' * ℓ' ≤ κm * ℓ) (h2 : κp * ℓ ≤ κp' * ℓ') :
    ArcComparable cz κm' κp' ℓ' := fun i => by
  obtain ⟨a, len, a1, a2, a3, a4, a5⟩ := H i
  exact ⟨a, len, a1, a2, a3, a4.imp (fun h => h1.trans h) id, a5.trans h2⟩

variable {l : ℕ} [NeZero l]

/-- An operator bound weakens. -/
private lemma returnData_opNorm {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The residual of a set of tiles and its negative are signed parts, (25.3) [eq:G97]. -/
private lemma returnData_signed {M : Matrix (Site l) (Site l) ℂ} {a b h K : ℝ} (hh : 0 < h)
    (h0 : 0 ≤ a) (ha : a ≤ K) (hb : b ≤ K) (h1 : RealSym M) (h2 : OpNormLe M (a * h ^ 2))
    (h3 : ∀ x z, b < h * (Anderson2D.torusDist x z : ℝ) → M x z = 0) :
    SignedPart M K (-(2 * Real.log h)) ∧ SignedPart (-M) K (-(2 * Real.log h)) := by
  obtain ⟨e1, e2, -⟩ := returnData_unit hh
  have hn : OpNormLe M (K * h ^ 2) := returnData_opNorm (by positivity) (by gcongr) h2
  have hr : ∀ x z, K * Real.exp (-(2 * Real.log h) / 2) < (Anderson2D.torusDist x z : ℝ) →
      M x z = 0 := fun x z hxz => by
    rw [e2, mul_one_div, div_lt_iff₀ hh] at hxz
    exact h3 x z (by linarith)
  refine ⟨⟨h1, by rwa [e1], hr⟩, ⟨⟨h1.1.neg, fun x z => ?_⟩, fun v => ?_, fun x z hxz => ?_⟩⟩
  · rw [Matrix.neg_apply, Complex.neg_im, h1.2 x z, neg_zero]
  · rw [e1]
    simp only [neg_mulVec, Pi.neg_apply, norm_neg]
    exact hn v
  · rw [Matrix.neg_apply, hr x z hxz, neg_zero]

/-- The form bound weakens, and it holds for the potential zero. -/
private lemma returnData_pot {a b : ℝ} {Z : Site l → ℝ} (hab : a ≤ b) (h : PotForm a Z) :
    PotForm b Z ∧ PotForm b (fun _ : Site l => 0) := by
  have h1 : ∀ f : Site l → ℂ, a * ∑ x, ‖f x‖ ^ 2 ≤ b * ∑ x, ‖f x‖ ^ 2 := fun f =>
    mul_le_mul_of_nonneg_right hab (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨fun f => (h f).trans (by linarith [h1 f]), fun f => ?_⟩
  have h2 := (abs_nonneg _).trans (h f)
  simp only [zero_mul, Finset.sum_const_zero, abs_zero]
  linarith [h1 f]

/-- A real symmetric matrix of rank `r` has a factorization (42.1) [eq:L35] whose columns lie in its
range: with as many columns as the rank, the range of `W` is the range of the matrix. -/
private lemma returnData_factors {B : Matrix (Site l) (Site l) ℂ} {SS : Finset (Site l)} {K X : ℝ}
    (hK : 1 ≤ K) (hB : SignedPart B K X) (hsupp : ∀ x z, (x ∉ SS ∨ z ∉ SS) → B x z = 0)
    (hcard : (SS.card : ℝ) ≤ K * Real.exp X) :
    ∃ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
      (M : Matrix (Site l) (Fin n) ℝ), n ≤ B.rank ∧ Factors B W D (1 + B.rank * K ^ 2) ∧
        W = B.map Complex.re * M := by
  obtain ⟨-, n, hn, W, D, hF⟩ := factors_of_rank hK hB hsupp hcard le_rfl
  have e1 : B = toC W * toC (D * Wᵀ) := by
    rw [hF.eq, Matrix.mul_assoc]
    ext x z
    simp [toC, Matrix.mul_apply]
  have h1 : LinearMap.range B.mulVecLin ≤ LinearMap.range (toC W).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨toC (D * Wᵀ) *ᵥ v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, mulVec_mulVec, ← e1]
  have h2 : LinearMap.range B.mulVecLin = LinearMap.range (toC W).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le h1 ?_
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    refine (Matrix.rank_le_card_width _).trans ?_
    rwa [Fintype.card_fin]
  have h3 : ∀ j, ∃ m : Site l → ℂ, B *ᵥ m = toC W *ᵥ Pi.single j 1 := fun j => by
    have h4 : (toC W).mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin := h2 ▸ ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := h4
    exact ⟨m, hm⟩
  choose m hm using h3
  refine ⟨n, W, D, of fun x j => (m j x).re, hn, hF, ?_⟩
  ext x j
  have h5 := congrArg Complex.re (congrFun (hm j) x)
  rw [mulVec_single_one] at h5
  have h6 : (toC W).col j x = ((W x j : ℝ) : ℂ) := rfl
  rw [h6, Complex.ofReal_re, mulVec, dotProduct, Complex.re_sum] at h5
  rw [Matrix.mul_apply, ← h5]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.mul_re, hB.real.2 x z, zero_mul, sub_zero, map_apply, of_apply]

/-- The bounds of a factorization weaken. -/
private lemma returnData_factors_mono {n : ℕ} {B : Matrix (Site l) (Site l) ℂ}
    {W : Matrix (Site l) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} {K K' : ℝ} (h0 : 0 ≤ K)
    (hK : K ≤ K') (h : Factors B W D K) : Factors B W D K' :=
  ⟨h.symm, h.eq, fun v => (h.coeff_le v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h0 hK 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), h.cols_le.trans hK⟩

/-- The source bounds of the site `x` alone, from (24.6) [eq:G62] on two sites, are those of a zero
coefficient matrix. -/
private lemma returnData_src_zero {d : RespData l} {ϖ : ℝ} {m n : ℕ} {S : ℕ → ℝ} {x : Site l}
    (h : SourceFirst d ϖ m S (siteCol x) x) :
    SourceFirst d ϖ m S (0 : Matrix (Site l) (Fin n) ℝ) x := by
  have e1 : ∀ z : Fin n → ℂ, toC (0 : Matrix (Site l) (Fin n) ℝ) *ᵥ z = 0 := fun z => by
    have : toC (0 : Matrix (Site l) (Fin n) ℝ) = 0 := by ext; simp [toC]
    rw [this, zero_mulVec]
  have e2 : toC (siteCol x) *ᵥ (0 : Fin 1 → ℂ) = 0 := mulVec_zero _
  have e3 : ∀ (z : Fin n → ℂ) (a : ℂ),
      srcVec (0 : Matrix (Site l) (Fin n) ℝ) x z a = srcVec (siteCol x) x 0 a := fun z a => by
    unfold srcVec
    rw [e1, e2]
  intro i z a
  obtain ⟨h1, h2⟩ := h i 0 a
  simp only [e1, e3]
  simp only [e2] at h1 h2
  refine ⟨h1, fun j hj hjm z' a' => ?_⟩
  have := h2 j hj hjm 0 a'
  simpa only [e2] using this

/-- Every coefficient matrix has a finite charge. -/
private lemma returnData_charge_ex {n : ℕ} (d : RespData l) (ϖ : ℝ) (Δ : Matrix (Site l) (Site l) ℂ)
    (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ChargeCoeff d ϖ Δ W D κ := by
  refine ⟨∑ i, ∑ j, Real.sqrt (coeffSq d ϖ W (Pi.single j 1)) *
    Real.sqrt (coeffSq d ϖ W (Pi.single i 1)) * ‖scatJ d Δ W D j i‖, by positivity,
    fun M hM => ?_⟩
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := hM (Pi.single j 1) (Pi.single i 1)
  have e : star (Pi.single i (1 : ℂ) : Fin n → ℂ) = Pi.single i 1 := by
    rw [← Pi.single_star, star_one]
  rwa [e, single_one_dotProduct, mulVec_single_one] at h1

/-- The form `Im⟨ξ, Gξ⟩` is nonnegative on a positive root. -/
private lemma returnData_form {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    {d : RespData l} (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ξ : Site l → ℂ) :
    0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im := by
  rw [← Unif.dynGenR_ward_data hH d hβ hν hG]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The weighted cell bound of (B) [eq:regular] weakens in the constant. -/
private lemma returnData_cells {d : RespData l} (hc : ∀ x, 0 ≤ d.mass x) {k : ℕ} {C C' : ℝ}
    (hC : C ≤ C') {G : CellGrid l} (h : CellWeighted d k C G) : CellWeighted d k C' G :=
  fun S hS I x => (h S hS I x).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _))

variable {kt : ℕ} [NeZero kt] {Ω : Type*} {mp : MeasurableSpace Ω} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ Ca u h T : ℝ} {A : Set Ω} {Fa : TileIndex kt kt → Finset (Site l)}
  {R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ} {BA : Ω → TileIndex kt kt → ℝ}

/-- (25.3) [eq:G97] gives the coefficients (42.1) [eq:L35] of a set of tiles, with columns in the
range of its residual: at most `r` columns, and the bounds are a power of `u`. -/
private lemma returnData_comp (hR : TileSum mp μ κ Ca u h T A Fa R BA) (hu : 9 ≤ u) (hκ : 0 ≤ κ)
    (hh : 0 < h ∧ h ≤ 1) (ω : Ω) (S : Finset (TileIndex kt kt)) {r : ℝ} (hr : r ≤ u)
    (hrk : ((tilePt (R ω) S).rank : ℝ) ≤ r)
    (hct : (Nat.card {a // a ∈ S ∧ R ω a ≠ 0} : ℝ) ≤ r) :
    ∃ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
      (M : Matrix (Site l) (Fin n) ℝ), (n : ℝ) ≤ r ∧
        Factors (tilePt (R ω) S) W D (u ^ (4 * κ + 6)) ∧
        W = (tilePt (R ω) S).map Complex.re * M := by
  classical
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = u ^ (2 * κ + 2) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ Real.one_le_rpow hu1 (by linarith)
  have hKs : K = u ^ (2 * κ) * u ^ 2 := by
    rw [hK, Real.rpow_add hu0, Real.rpow_two]
  obtain ⟨s1, s2, s3⟩ := tilePt_size hR hu1 hκ ω S
  have hB := (returnData_signed (K := K) hh.1 (Real.rpow_nonneg hu0.le _)
    (hK ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
    (hK ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)) s1 s2 s3).1
  obtain ⟨SS, hSS⟩ : ∃ SS, SS = (S.filter fun a => R ω a ≠ 0).biUnion Fa := ⟨_, rfl⟩
  have hsupp : ∀ x z, (x ∉ SS ∨ z ∉ SS) → tilePt (R ω) S x z = 0 := fun x z hxz => by
    rw [tilePt, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_contra hne
    have h1 := hR.support ω a x z hne
    have h2 : a ∈ S.filter fun a => R ω a ≠ 0 :=
      Finset.mem_filter.2 ⟨ha, fun h0 => hne (by rw [h0]; rfl)⟩
    rw [hSS] at hxz
    exact hxz.elim (fun h => h (Finset.mem_biUnion.2 ⟨a, h2, h1.1⟩))
      fun h => h (Finset.mem_biUnion.2 ⟨a, h2, h1.2⟩)
  have hh2 : 0 < h ^ 2 := pow_pos hh.1 2
  have hcard : (SS.card : ℝ) ≤ K * Real.exp (-(2 * Real.log h)) := by
    rw [Nat.subtype_card (S.filter fun a => R ω a ≠ 0) fun a => Finset.mem_filter] at hct
    rw [(returnData_unit hh.1).2.2, mul_one_div, le_div_iff₀ hh2, hKs]
    have h1 : (SS.card : ℝ) ≤ ∑ a ∈ S.filter fun a => R ω a ≠ 0, ((Fa a).card : ℝ) := by
      rw [hSS]
      exact_mod_cast Finset.card_biUnion_le
    calc (SS.card : ℝ) * h ^ 2
        ≤ (∑ a ∈ S.filter fun a => R ω a ≠ 0, ((Fa a).card : ℝ)) * h ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hh2.le
      _ = ∑ a ∈ S.filter fun a => R ω a ≠ 0, h ^ 2 * ((Fa a).card : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ ≤ ∑ a ∈ S.filter fun a => R ω a ≠ 0, 9 * u ^ (2 * κ) :=
          Finset.sum_le_sum fun a _ => tileReg_area hR hu1 hκ hh a
      _ = ((S.filter fun a => R ω a ≠ 0).card : ℝ) * (9 * u ^ (2 * κ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ u * (u * u ^ (2 * κ)) := mul_le_mul (hct.trans hr)
          (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hu0.le _))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)) hu0.le
      _ = _ := by ring
  obtain ⟨n, W, D, M, hn, hF, hW⟩ := returnData_factors hK1 hB hsupp hcard
  refine ⟨n, W, D, M, le_trans (by exact_mod_cast hn) hrk,
    returnData_factors_mono (by positivity) ?_ hF, hW⟩
  have h1 : (1 : ℝ) ≤ u * K ^ 2 := one_le_mul_of_one_le_of_one_le hu1 (one_le_pow₀ hK1)
  calc 1 + ((tilePt (R ω) S).rank : ℝ) * K ^ 2 ≤ u * K ^ 2 + u * K ^ 2 :=
        add_le_add h1 (mul_le_mul_of_nonneg_right (hrk.trans hr) (sq_nonneg _))
    _ = 2 * (u * K ^ 2) := by ring
    _ ≤ u * (u * K ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = u ^ (4 * κ + 6) := by
        have e : u ^ (4 * κ + 6) = u ^ (2 * κ + 2) * u ^ (2 * κ + 2) * u ^ (2 : ℝ) := by
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
          congr 1
          ring
        rw [e, ← hK, Real.rpow_two]
        ring

/-- Two different components are not both near one cell, §25.6 [sub:common-path-6]: their scaled
distance is more than `e^{10t}`, and the cell has scaled diameter at most `2ue^{t/2}`. -/
private lemma returnData_unique {t : ℝ} (ht : 1 ≤ t) (hut : u ≤ Real.exp t)
    (hh : 0 < h) {G : CellGrid l} {κm : ℝ}
    (hG : G.Comparable κm 2 (u * Real.exp (t / 2) / h)) {I : Fin G.k₁ × Fin G.k₂}
    {X P P' : Finset (TileIndex kt kt)} (hP : P ∈ comps (joinG h Fa t) X)
    (hP' : P' ∈ comps (joinG h Fa t) X)
    (h1 : ∃ v ∈ Probe.cellSet G I, ∃ y ∈ tileReg Fa P,
      (Anderson2D.torusDist y v : ℝ) ≤ Real.exp (4 * t) * (1 / h))
    (h2 : ∃ v ∈ Probe.cellSet G I, ∃ y ∈ tileReg Fa P',
      (Anderson2D.torusDist y v : ℝ) ≤ Real.exp (4 * t) * (1 / h)) : P = P' := by
  obtain ⟨v, hv, y, hy, hyv⟩ := h1
  obtain ⟨v', hv', y', hy', hyv'⟩ := h2
  obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.1 hy
  obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy'
  by_contra hne
  have hbP : b ∉ P := fun h0 =>
    hne ((graphs_eq_compOf hP h0).symm.trans (graphs_eq_compOf hP' hb))
  have d1 : Real.exp (10 * t) < h * (Anderson2D.torusDist y y' : ℝ) :=
    comps_apart Fa hP ha (graphs_subset hP' hb) hbP hya hyb
  have d2 : (Anderson2D.torusDist y y' : ℝ) ≤ Anderson2D.torusDist y v +
      (Anderson2D.torusDist v v' + Anderson2D.torusDist v' y') := by
    have i1 := transferSquares_torusDist_triangle y v y'
    have i2 := transferSquares_torusDist_triangle v v' y'
    exact_mod_cast i1.trans (Nat.add_le_add_left i2 _)
  have d3 := Unif.uniform_cell_diam G hG I v hv v' hv'
  rw [transferSquares_torusDist_comm v' y'] at d2
  have d4 : (Anderson2D.torusDist y y' : ℝ) ≤
      (2 * Real.exp (4 * t) + 2 * (u * Real.exp (t / 2))) / h := by
    calc _ ≤ Real.exp (4 * t) * (1 / h) + (2 * (u * Real.exp (t / 2) / h) +
          Real.exp (4 * t) * (1 / h)) := by linarith
      _ = _ := by ring
  rw [le_div_iff₀ hh] at d4
  have d5 : u * Real.exp (t / 2) ≤ Real.exp (4 * t) := by
    refine (mul_le_mul_of_nonneg_right hut (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have d6 : 4 * Real.exp (4 * t) ≤ Real.exp (10 * t) := by
    rw [show 10 * t = 6 * t + 4 * t by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (6 * t)])
      (Real.exp_pos _).le
  linarith

end Aux

/-- The number of the changed directions at `t`, (25.3) [eq:G97]: the charge of a return is at most
`2r_t + 2`. -/
def retCharge (u t : ℝ) : ℝ := 2 * (t * u ^ (-(0.0001 : ℝ))) + 2

/-- The arcs of a partition are labelled in cyclic order, §25.6 [sub:common-path-6]. -/
def CyclicGrid {l : ℕ} (G : CellGrid l) : Prop :=
  (∀ s : ZMod l, (G.cx (s + 1)).val = (G.cx s).val ∨
    (G.cx (s + 1)).val = ((G.cx s).val + 1) % G.k₁) ∧
  ∀ s : ZMod l, (G.cy (s + 1)).val = (G.cy s).val ∨
    (G.cy (s + 1)).val = ((G.cy s).val + 1) % G.k₂

/-- A partition with sides comparable to a given length and with arcs in cyclic order,
§25.6 [sub:common-path-6]. -/
theorem cyclicGrid_exists (l : ℕ) [NeZero l] {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ l) :
    ∃ G : CellGrid l, G.Comparable (1 / 2) 2 a ∧ CyclicGrid G := by
  obtain ⟨G, hG, hx, hy⟩ := Host.grid_cyclic_exists (l := l) (2 * a) (by linarith)
  have h3 : a / 2 ≤ l := by linarith
  exact ⟨G, ⟨returnData_arc hG.1 (by linarith) (by linarith),
    returnData_arc hG.2 (by linarith) (by linarith)⟩, hx, hy⟩

/-- The hypotheses of the restoration of §25.6 [sub:common-path-6] for a set `Q` of eligible
components that passed their tests: the operator is `A − ∑_{a ∈ X} R_a + diag(Z)`, the change is the
sum of the residuals of `Q`, and the order `k` satisfies `4k ≤ k'` for the order `k'` of
the interval. For `Q = ∅` the change is zero, and there is no premise on sources and success. The
partition is any one with sides in `[ℓ/2, 2ℓ]` and arcs in cyclic order. -/
theorem returnHyp_tiles (p : GoodPar) (hO : p.O.Holds) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1)
    (k : ℕ) (hk : 120 ≤ k ∧ 4 * k ≤ p.k) (κ Ca : ℝ) (hκ : 3 ≤ κ) (C : ℕ → ℝ) (hC : Monotone C)
    (hC1 : ∀ j, 1 ≤ C j) : ∃ Cpol Hn An : ℝ, 0 < An ∧
      FixedConst (1 / 4) 4 p.O.mlo p.O.mhi k C p.q Hn Cpol ∧
    ∀ τ α : ℝ, TestExp k (1 / 200) τ α → ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt : ℕ) [NeZero l] [NeZero kt] (Ω : Type) (mp : MeasurableSpace Ω) [MeasurableSpace Ω]
      (μ : Measure Ω) (u h E t e : ℝ) (m₀ : ℂ) (A : Set Ω) (Fa : TileIndex kt kt → Finset (Site l))
      (R : Ω → TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (BA : Ω → TileIndex kt kt → ℝ)
      (ω : Ω) (X : Finset (TileIndex kt kt)) (Q : Finset (Finset (TileIndex kt kt)))
      (Z : Site l → ℝ) (d : RespData l) (cg : CellGrid l),
      cg.Comparable (1 / 2) 2 (ellOf d) → CyclicGrid cg →
      TileSum mp μ κ Ca u h (upT u) A Fa R BA → ω ∈ A →
      RetState p m₀ e κ ε α (k + 10) C u h E t (tileOp (R ω) X) Z d →
      (∀ S ∈ Q, EligComp u h t Fa (actCh A R BA ω) X S ∧
        (∀ (N : ℕ) (M : Matrix (Site l) (Fin N) ℝ) (y : Site l),
          SourceFirst d (Real.exp (-(t / 150))) (k + 10) C
            ((tilePt (R ω) S).map Complex.re * M) y) ∧
        Success d (tilePt (R ω) S) (tileReg Fa S) τ t (-(2 * Real.log h))) →
      ∃ (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
        (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (κc : ℝ),
        ReturnHyp (respHam' (tileOp (R ω) X) Z) E d cg (tilePt (R ω) (Q.biUnion id)) Δc Sc (1 / 4) 4
          p.O.mlo p.O.mhi k C p.q Hn An (1 / 200) τ α t (-(2 * Real.log h)) (d.m ^ Cpol) κc ∧
        (1 ≤ κc ∨ (κc = 0 ∧ tilePt (R ω) (Q.biUnion id) = 0)) ∧ κc ≤ retCharge u t := by
  classical
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨Cr, ur, hCr, HR⟩ := comp_rank κ (max Ca 0) hκ0 (le_max_right _ _)
  obtain ⟨Cpol, hCp⟩ : ∃ Cpol, Cpol = max Cr (4 * κ + 6) := ⟨_, rfl⟩
  have hCp1 : Cr ≤ Cpol := hCp ▸ le_max_left _ _
  have hCp2 : 4 * κ + 6 ≤ Cpol := hCp ▸ le_max_right _ _
  have hF : FixedConst (1 / 4) 4 p.O.mlo p.O.mhi k C p.q (max 1 (2 * p.O.K 0 + p.Ch)) Cpol :=
    ⟨by norm_num, hO.cells, hk.1, hC, hC1, hq, lt_max_of_lt_left one_pos, by linarith⟩
  obtain ⟨C₁, -, H1⟩ := frozen_tests hF
  obtain ⟨C₂, -, H2⟩ := scatter_norm hF
  refine ⟨Cpol, _, max 1 p.Ch, lt_max_of_lt_left one_pos, hF, fun τ α hex => ?_⟩
  have hα := hex.cap.1
  obtain ⟨M, m1, m2, m3, m4⟩ : ∃ M : ℝ, C₁ / α ≤ M ∧ C₂ / α ≤ M ∧ 8 ≤ M ∧ 600 * (Cpol + 1) ≤ M :=
    ⟨max (max (C₁ / α) (C₂ / α)) (max 8 (600 * (Cpol + 1))), by simp, by simp, by simp, by simp⟩
  obtain ⟨u₁, -, HL⟩ := returnData_large M
  obtain ⟨U, hU9, hUr, hU1⟩ : ∃ U : ℝ, 9 ≤ U ∧ ur ≤ U ∧ u₁ ≤ U :=
    ⟨max 9 (max ur u₁), by simp, by simp, by simp⟩
  obtain ⟨ε, hε, hε1, hεU⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ 1 / U :=
    ⟨min 1 (1 / U), lt_min one_pos (one_div_pos.2 (by linarith)), min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε, hε, ?_⟩
  intro l kt _ _ Ω mp _ μ u h E t e m₀ A Fa R BA ω X Q Z d cg hcg hcy hT hω hS hQ
  -- the sizes
  have hUu : U ≤ u := by
    have h1 := one_div_le_one_div_of_le hε hεU
    rw [one_div_one_div] at h1
    exact h1.trans hS.scale.large
  have hu9 : 9 ≤ u := hU9.trans hUu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hh, hh1⟩ := hS.scale.base.mesh
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hMt : M * (1 + Real.log u) ≤ t := (HL u (hU1.trans hUu)).trans hS.time.1
  have hTu : upT u ≤ u := hS.scale.clock.trans (mul_le_of_le_one_left hu0.le hε1)
  have htu : t ≤ u := hS.time.2.trans hTu
  obtain ⟨r1, r2, r3, r4, r5⟩ := returnData_rows hu1 (by linarith) m3 m4 hMt
  obtain ⟨e1, e2, -⟩ := returnData_unit hh
  obtain ⟨hm, hβ⟩ := hS.size
  have hm0 : 0 < d.m := by rw [hm]; exact hu0
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hwid : d.β = Real.exp (-(t + -(2 * Real.log h))) / d.m := by
    rw [hβ, hm, neg_add, Real.exp_add, e1, mul_comm]
  have hell : ellOf d = u * Real.exp (t / 2) / h := by
    rw [ellOf_elapsed d hm0 hwid, hm, add_div, Real.exp_add, e2]
    ring
  have hT' : TileSum mp μ κ (max Ca 0) u h (upT u) A Fa R BA :=
    { hT with charge := ⟨hT.charge.1, fun ω hω a => (hT.charge.2 ω hω a).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hS.time.2]))⟩ }
  obtain ⟨r, hr⟩ : ∃ r, r = t * u ^ (-(0.0001 : ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ mul_nonneg (by linarith) (Real.rpow_nonneg hu0.le _)
  have hru : r ≤ u := by
    rw [hr]
    exact (mul_le_of_le_one_right (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num))).trans htu
  -- the operator and the state
  have hsz := fun S => tilePt_size hT hu1 hκ0 ω S
  have hKK : ∀ a, a ≤ 2 * κ → u ^ a ≤ d.m ^ Cpol := fun a ha => by
    rw [hm]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hsg := fun S => returnData_signed (K := d.m ^ Cpol) hh (Real.rpow_nonneg hu0.le _)
    (hKK _ le_rfl) (hKK _ (by linarith)) (hsz S).1 (hsz S).2.1 (hsz S).2.2
  obtain ⟨hpZ, hp0⟩ := returnData_pot (b := d.m ^ Cpol * Real.exp (-(-(2 * Real.log h))))
    (by rw [e1]; exact mul_le_mul_of_nonneg_right (hKK κ (by linarith)) (sq_nonneg h))
    hS.native.full
  have hzero : (diagonal fun _ : Site l => (((0 : ℝ) : ℝ) : ℂ)) = 0 := by simp
  have hop : tileOp (R ω) X = Anderson2D.hopping l + -tilePt (R ω) X := sub_eq_add_neg _ _
  have hherm : (respHam' (tileOp (R ω) X) Z).IsHermitian := by
    refine (Unif.dynGenR_ham _ ?_ Z).1
    rw [hop]
    exact transferSquares_rs_add Probe.realSym_hopping (hsg X).2.real
  have hform := returnData_form hherm hβ0 hS.root hS.res
  have hy := hS.root.2.2
  have hν : ∀ x, d.ν x = d.G x x := fun x => by
    rw [hS.res]
    exact hS.root.2.1 x
  have hmass : ∀ x, 0 ≤ d.mass x := fun x =>
    mul_nonneg (div_nonneg hβ0.le hm0.le) (sq_nonneg _)
  have hℓ0 : 0 ≤ ellOf d := by rw [hell]; positivity
  have hcg4 : cg.Comparable (1 / 4) 4 (ellOf d) :=
    ⟨returnData_arc hcg.1 (by linarith) (by linarith),
      returnData_arc hcg.2 (by linarith) (by linarith)⟩
  -- the change of a cell
  have hPc : ∀ I : Fin cg.k₁ × Fin cg.k₂, ∃ P : Finset (TileIndex kt kt), (P = ∅ ∨ P ∈ Q) ∧
      ∀ P' ∈ Q, (∃ v ∈ Probe.cellSet cg I, ∃ y ∈ tileReg Fa P',
        (Anderson2D.torusDist y v : ℝ) ≤ Real.exp (4 * t) * (1 / h)) → P = P' := fun I => by
    by_cases hex : ∃ P ∈ Q, ∃ v ∈ Probe.cellSet cg I, ∃ y ∈ tileReg Fa P,
        (Anderson2D.torusDist y v : ℝ) ≤ Real.exp (4 * t) * (1 / h)
    · obtain ⟨P, hP, hPn⟩ := hex
      exact ⟨P, Or.inr hP, fun P' hP' hn => returnData_unique r1 r2 hh (hell ▸ hcg)
        (hQ P hP).1.1 (hQ P' hP').1.1 hPn hn⟩
    · exact ⟨∅, Or.inl rfl, fun P' hP' hn => absurd ⟨P', hP', hn⟩ hex⟩
  choose Pc hPQ hPu using hPc
  have hch : ∀ I, ∑ a ∈ Pc I, actCh A R BA ω a ≤ t * u ^ (0.00008 : ℝ) := fun I => by
    rcases hPQ I with h0 | h0
    · rw [h0, Finset.sum_empty]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hu0.le _)
    · exact (hQ _ h0).1.2
  have hrk := fun I => HR l kt Ω mp μ u h A Fa R BA (hUr.trans hUu) hh hh1 hT' ω hω (Pc I) t r1 htu
    (hch I)
  rw [← hr] at hrk
  -- the coefficients
  have hKp : (1 : ℝ) ≤ d.m ^ Cpol := by rw [hm]; exact Real.one_le_rpow hu1 (by linarith)
  have hreg : 2 * d.m ^ Cpol * Real.exp (-(t / 150)) ≤ Real.exp (-(1 / 200 * t)) := by
    rw [hm]; exact r5
  have hco : ∀ I, ∃ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
      (n : ℝ) ≤ r ∧ Factors (tilePt (R ω) (Pc I)) W D (d.m ^ Cpol) ∧
        ∀ x, SourceCoeff d (Real.exp (-(1 / 200 * t))) (k + 10) C W x := fun I => by
    obtain ⟨n, W, D, N, h1, h2, h3⟩ := returnData_comp hT hu9 hκ0 ⟨hh, hh1⟩ ω (Pc I) hru
      (hrk I).1 (hrk I).2.1
    have h4 : Factors (tilePt (R ω) (Pc I)) W D (d.m ^ Cpol) :=
      returnData_factors_mono (Real.rpow_nonneg hu0.le _)
        (by rw [hm]; exact Real.rpow_le_rpow_of_exponent_le hu1 hCp2) h2
    refine ⟨n, W, D, h1, h4, fun x => sources_of_first (fun j => by linarith [hC1 j]) hKp
      (Real.exp_pos _).le hreg h4.cols_le hform ?_⟩
    rcases hPQ I with h0 | h0
    · have h5 : W = 0 := by
        rw [h3, h0]
        ext x j
        simp [tilePt, Matrix.mul_apply]
      rw [h5]
      exact returnData_src_zero (hS.sites x x)
    · rw [h3]
      exact (hQ _ h0).2.1 n N x
  choose n W D hn hFac hSrc using hco
  have hsite : ∀ x z, SourceCoeff d (Real.exp (-(1 / 200 * t))) (k + 10) C (siteCol z) x :=
    fun x z => sources_of_first (fun j => by linarith [hC1 j]) hKp (Real.exp_pos _).le hreg (by
      rw [Fin.sum_univ_one]
      have : ∑ y, |siteCol z y 0| = 1 := by simp [siteCol, apply_ite abs]
      rw [this, one_pow]
      exact hKp) hform (hS.sites x z)
  -- all fields at any charge
  have mk : ∀ κc : ℝ, (∀ I, ChargeCoeff d (Real.exp (-(1 / 200 * t))) (tilePt (R ω) (Pc I)) (W I)
      (D I) κc) → ReturnHyp (respHam' (tileOp (R ω) X) Z) E d cg (tilePt (R ω) (Q.biUnion id))
        (fun I => tilePt (R ω) (Pc I)) (fun I => tileReg Fa (Pc I)) (1 / 4) 4 p.O.mlo p.O.mhi k C
        p.q (max 1 (2 * p.O.K 0 + p.Ch)) (max 1 p.Ch) (1 / 200) τ α t (-(2 * Real.log h))
        (d.m ^ Cpol) κc := fun κc hκc =>
    { native := ⟨Z, -tilePt (R ω) X, by rw [respHam', hop]; abel, hpZ, (hsg X).2⟩
      energy := by rw [e1]; exact hS.scale.base.energy
      root := hS.root
      resolvent := hS.res
      size_pos := hm0
      width := hwid
      shift := by
        have h1 := hS.scale.base.log_le
        rw [one_div, Real.log_inv] at h1
        have h2 := Real.log_nonpos hh.le hh1
        exact ⟨by linarith, by linarith⟩
      volume := by
        have h1 := hS.scale.base.log_le
        rw [one_div, Real.log_inv] at h1
        have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
        have h2 := (Real.log_le_iff_le_exp (mul_pos hh hl)).2 hS.scale.side.2
        rw [Real.log_mul hh.ne' hl.ne'] at h2
        rw [Real.log_pow]
        push_cast
        linarith
      grid := hcg4
      order_fst := hcy.1
      order_snd := hcy.2
      mass := hS.good.cells cg hcg4
      pre := by
        refine ⟨hS.good.gap, fun x x' z => ?_, ?_, ?_⟩
        · have hc := fun a b => (Real.log_le_iff_le_exp (add_pos two_pos
            (add_pos_of_nonneg_of_pos (norm_nonneg (d.G a b)) (one_div_pos.2 (hy a))))).1
              (hS.good.cap a b)
          have h1 : 2 + (‖d.G x x‖ + 1 / d.y x) ≤ Real.exp (α * t / 2) := hc x x
          have h2 : 2 + (‖d.G x' z‖ + 1 / d.y x') ≤ Real.exp (α * t / 2) := hc x' z
          have h3 : 0 < 1 / d.y x' := one_div_pos.2 (hy x')
          have h4 : Real.exp (α * t) = Real.exp (α * t / 2) ^ 2 := by
            rw [← Real.exp_natCast_mul]
            congr 1
            push_cast
            ring
          rw [hν x, h4]
          linarith [sq_nonneg (Real.exp (α * t / 2) - 1)]
        · have h1 := moment_between hmass (show 2 * (4 * k) ≤ 2 * p.k by omega)
          have h2 := hS.good.moments 0 hp
          have h3 := (hS.good.high cg hcg4).1
          exact le_trans (by linarith) (le_max_right _ _)
        · exact cellWeighted_anti hmass hk.2 (zero_le_one.trans (le_max_left _ _))
            (returnData_cells hmass (le_max_right _ _) (hS.good.high cg hcg4).2)
      change_all := ⟨fun _ => 0, _, by rw [hzero, zero_add], hp0, (hsg _).1⟩
      change := fun I => ⟨fun x z hxz => by
          rw [tilePt, Matrix.sum_apply]
          refine Finset.sum_eq_zero fun a ha => ?_
          by_contra hne
          have h1 := hT.support ω a x z hne
          exact hxz.elim (fun h => h (Finset.mem_biUnion.2 ⟨a, ha, h1.1⟩))
            fun h => h (Finset.mem_biUnion.2 ⟨a, ha, h1.2⟩),
        fun _ => 0, _, by rw [hzero, zero_add], hp0, (hsg _).1, (hrk I).2.2.trans (by
          rw [hm]; exact Real.rpow_le_rpow_of_exponent_le hu1 hCp1)⟩
      agree := fun I x z ⟨v, hv, hxv⟩ => by
        rw [e2] at hxv
        have hsub : ∀ a ∈ Pc I, a ∈ Q.biUnion id := fun a ha => by
          rcases hPQ I with h0 | h0
          · rw [h0] at ha
            exact absurd ha (Finset.notMem_empty a)
          · exact Finset.mem_biUnion.2 ⟨_, h0, ha⟩
        rw [tilePt, tilePt, Matrix.sum_apply, Matrix.sum_apply]
        refine (Finset.sum_subset hsub fun b hb hbP => ?_).symm
        by_contra hne
        obtain ⟨P', hP', hbP'⟩ := Finset.mem_biUnion.1 hb
        have h1 := hPu I P' hP' ⟨v, hv, x, Finset.mem_biUnion.2
          ⟨b, hbP', (hT.support ω b x z hne).1⟩, hxv⟩
        exact hbP (h1 ▸ hbP')
      coeff := fun I => ⟨n I, W I, D I, hFac I, hSrc I, hκc I⟩
      sites := hsite
      success := fun I => by
        rcases hPQ I with h0 | h0
        · intro x hx
          obtain ⟨s, hs, -⟩ := hx
          simp [h0, tileReg] at hs
        · exact (hQ _ h0).2.2 }
  -- the charge
  have hcex := fun I => returnData_charge_ex d (Real.exp (-(1 / 200 * t))) (tilePt (R ω) (Pc I))
    (W I) (D I)
  choose q₀ hq0 hq1 using hcex
  have hall : ∀ I, ChargeCoeff d (Real.exp (-(1 / 200 * t))) (tilePt (R ω) (Pc I)) (W I) (D I)
      (∑ J, q₀ J) := fun I N hN => (hq1 I N hN).trans
    (Finset.single_le_sum (fun J _ => hq0 J) (Finset.mem_univ I))
  have hlog : ∀ c, c / α ≤ M → c * Real.log (Real.exp 1 * d.m) ≤ α * t := fun c hc => by
    rw [hm, Real.log_mul (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
    rw [div_le_iff₀ hα] at hc
    calc c * (1 + Real.log u) ≤ M * α * (1 + Real.log u) :=
          mul_le_mul_of_nonneg_right hc (by linarith)
      _ = α * (M * (1 + Real.log u)) := by ring
      _ ≤ α * t := mul_le_mul_of_nonneg_left hMt hα.le
  have hm1 : 1 ≤ d.m := by rw [hm]; exact hu1
  have hft := (H1 _ _ τ α hex l _ _ E d cg _ _ t _ _ hm1 (hlog C₁ m1) (mk _ hall)).2
  have hcc : retCharge u t = 2 * r + 2 := by rw [retCharge, hr]
  refine ⟨_, _, retCharge u t, mk _ fun I N hN => ?_, Or.inl (by linarith), le_rfl⟩
  refine (charge_of_coeff (Real.exp_pos _) hform (H2 _ _ τ α hex l _ _ E d cg _ _ t _ _ hm1
    (hlog C₂ m2) (mk _ hall) I (hft I) _ _ _ ⟨hFac I, hSrc I, hall I⟩).2 N hN).trans ?_
  linarith [hn I]

/-- The charge is small against `u`, §25.6 [sub:common-path-6]: `(2r_t + 2)/u ≤ ε` for `t ≤ T`. -/
theorem retCharge_small (ε : ℝ) (hε : 0 < ε) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u t : ℝ, u₀ ≤ u → 0 ≤ t →
    t ≤ upT u → 2 ≤ retCharge u t ∧ retCharge u t / u ≤ ε := by
  obtain ⟨u₀, h1, H⟩ := legDim_small (ε / 2) (by linarith)
  refine ⟨u₀, h1, fun u t hu ht htT => ?_⟩
  have hu0 : 0 < u := by linarith
  have h2 := H u t hu ht htT
  have h3 := Nat.le_ceil (t * u ^ (-(0.0001 : ℝ)))
  have h4 : 0 ≤ t * u ^ (-(0.0001 : ℝ)) := mul_nonneg ht (Real.rpow_nonneg hu0.le _)
  unfold retCharge
  exact ⟨by linarith, (div_le_iff₀ hu0).2 (by linarith)⟩

end AndersonEdge
