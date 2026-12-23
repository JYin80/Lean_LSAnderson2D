module

public import Anderson2D.Resp.FrameDet
public import Anderson2D.Resp.Discard
public import Anderson2D.Resp.GaussFrame
public import Anderson2D.Resp.TransferUnif

/-!
# The response of a patch and of clusters

(30.1) [low:E:1], (30.8) [low:E:8], the clusters of §30.4 and the transfer of §30.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

/-- `s_n(RGP_S) = 0` when `|S| < n`. -/
theorem singLe_of_card {l : ℕ} [NeZero l] (d : RespData l) (S : Finset (Site l)) {n : ℕ}
    (hn : S.card < n) {ε : ℝ} (hε : 0 ≤ ε) : SingLe d S n ε := by
  unfold SingLe
  have hrk : (Rmat d * d.G * projOn S).rank ≤ S.card := by
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    unfold projOn
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    refine Finset.card_le_card fun x hx => ?_
    by_contra h
    simp [h] at hx
  have h0 : (Matrix.toEuclideanLin (Rmat d * d.G * projOn S)).singularValues (n - 1) = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    rw [Matrix.rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun (Site l) ℂ).toBasis
      (EuclideanSpace.basisFun (Site l) ℂ).toBasis] at hrk
    rw [toEuclideanLin_eq_toLin_orthonormal]
    omega
  rw [h0]
  exact hε

/-- The run-level input is monotone in the event, the threshold, the exponent and `c_vol`. -/
theorem RunInput.mono {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {p : RespPar} {D D' cv cv' Ng N0 N0' AF : ℝ} {r : Run l n Ωs}
    {τ : GridSpace (Site l) n Ωs → ℕ} {j' : ℕ} {Gs : ℕ → Spatial.CellGrid l}
    {A A' : Set (GridSpace (Site l) n Ωs)} (h : RunInput p D cv Ng N0 AF r τ j' Gs A)
    (hA : A' ⊆ A) (hAm : MeasurableSet[gridPast (r.k₀ + j')] A') (hN : N0' ≤ N0) (hc : cv ≤ cv')
    (hD : max (D' + 2) (AF + 4) ≤ max (D + 2) (AF + 4)) :
    RunInput p D' cv' Ng N0' AF r τ j' Gs A' := by
  obtain ⟨⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, h6, h7⟩, hv, hτ, hal, hlog, -,
    hst, hsb⟩ := h
  have hNg : 1 ≤ Ng := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    nlinarith
  refine ⟨⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5, s6, s7, le_trans ?_ s8, s9⟩, h6, h7⟩,
    hv.trans (div_le_div_of_nonneg_right hc s1.le), hτ, hal, hlog, hAm,
    fun ω hω => hst ω (hA hω), hsb⟩
  unfold truncCap
  refine Real.sqrt_le_sqrt ?_
  have := Real.log_nonneg hNg
  nlinarith

/-- `V ≥ 4` when `𝔪 ≤ V` and `p ≤ c_vol𝔪`, `c_vol ≤ 1/2`. -/
theorem vol_four {l : ℕ} [NeZero l] {γ cv : ℝ} (hγ : 0 < γ) (hV : 1 / γ ≤ (l : ℝ) ^ 2)
    (hp : pVol l ≤ cv / γ) (hc : cv ≤ 1 / 2) : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by
  have h0 : l ≠ 0 := NeZero.ne l
  have hl : 2 ≤ l := by
    by_contra h
    obtain rfl : l = 1 := by omega
    have h1 : pVol 1 = 1 := by simp [pVol]
    rw [h1] at hp
    simp only [Nat.cast_one, one_pow] at hV
    have : cv / γ ≤ 1 / 2 * (1 / γ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [one_div] at this
    linarith
  have : (2 : ℝ) ≤ l := by exact_mod_cast hl
  nlinarith

/-- (30.1) [low:E:1] on the grid: outside conditional probability `V^{−D}`, if the common stop
survives through the node `jT` and the entry logarithms are at most `ηaT` on `[T/2, T]`, then
`s_d(R_TG_TP_S) ≤ e^{−c_*aT}`, `d = ⌊a𝔪⌋`. -/
def RespSingularStmt (p : RespPar) (D : ℝ) : Prop :=
  ∃ cs η Ca amax cvol : ℝ, 0 < cs ∧ cs ≤ 1 ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧ amax ≤ 1 ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (S : GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput p D cvol Ng N0 AF r τ j' Gs A → ScaleOK r j' jT a η Ca amax →
      SetMeas (r.k₀ + j') S → (∀ ω ∈ A, PatchOK r.γ (r.t jT) a η (S ω)) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) (η * a * r.t jT) ∧
        ¬ SingLe (r.dat ω jT) (S ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t jT)))} D

/-- **S1**, (30.1) [low:E:1], from the prescribed frame (E5) and the Gaussian transfer (E6). -/
theorem resp_singular
    (hF : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → FrameLogDetStmt p D) (hT : FrameTransferStmt) :
    ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D := by
  intro p D hp hD
  obtain ⟨Cκ, lam, c₃, η, Ca, amax, cv, hCκ, hlam, hlam1, hc₃, hc₃1, hη, hCa, ham, ham1, hcv, AF0,
    H⟩ := hF p (D + 1) hp (by linarith)
  refine ⟨c₃ / 8, min η (c₃ / 40), max Ca (16 * 8 / c₃), amax, min cv (1 / 2), by positivity,
    by linarith, by positivity, hCa.trans (le_max_left _ _), ham, ham1, by positivity,
    max AF0 (D + 1), fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF ((le_max_left _ _).trans hAF)
  have hAFD : D + 1 ≤ AF := (le_max_right _ _).trans hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' jT Gs A a S hRI hSc hSm hPa
  classical
  obtain ⟨hjj, haγ, haM, haT, hsr⟩ := hSc
  have hγ : 0 < r.γ := hRI.1.2.2.2.2.1.1
  have hγ1 : r.γ ≤ 1 := hRI.1.2.2.2.2.1.2.1
  have hV4 := vol_four hγ hRI.1.2.2.2.2.1.2.2.1 hRI.2.1 (min_le_right _ _)
  rcases Set.eq_empty_or_nonempty A with hAe | ⟨ω₀, hω₀⟩
  · unfold CondFail
    rw [hAe]
    simp
  set T := r.t jT with hTdef
  have hT0 : 0 ≤ T := chain_time_nonneg _ _
  have hsγ : 0 < Real.sqrt r.γ := Real.sqrt_pos.2 hγ
  have hCa0 : 0 < max Ca (16 * 8 / c₃) := lt_max_of_lt_left (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hCa0 hsγ) haγ
  have ha1 : a ≤ 1 := haM.trans ham1
  set m := ⌊a / r.γ⌋₊ with hm
  have hm1 : 1 ≤ m := by
    rw [hm, Nat.one_le_floor_iff, one_le_div hγ]
    have h1 : r.γ ≤ Real.sqrt r.γ := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : (1 : ℝ) ≤ max Ca (16 * 8 / c₃) := hCa.trans (le_max_left _ _)
    nlinarith
  have hmK : (m : ℝ) ≤ 1 / r.γ := by
    refine (Nat.floor_le (by positivity)).trans ?_
    exact div_le_div_of_nonneg_right ha1 hγ.le
  -- the event with `d ≤ |S|`
  set A1 : Set (GridSpace (Site l) n Ωs) := A ∩ {ω | m ≤ (S ω).card} with hA1
  have hcm : MeasurableSet[gridPast (r.k₀ + j')] {ω | m ≤ (S ω).card} := by
    have : {ω : GridSpace (Site l) n Ωs | m ≤ (S ω).card} =
        ⋃ U ∈ (Finset.univ.filter fun U : Finset (Site l) => m ≤ U.card), {ω | S ω = U} := by
      ext ω
      simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun U _ => hSm U
  have hA1m : MeasurableSet[gridPast (r.k₀ + j')] A1 := hRI.2.2.2.2.2.1.inter hcm
  have hRI1 : RunInput p (D + 1) cv Ng N0 AF r τ j' Gs A1 :=
    hRI.mono Set.inter_subset_left hA1m le_rfl (min_le_left _ _)
      (by rw [max_eq_right (by linarith), max_eq_right (by linarith)])
  have hη' : min η (c₃ / 40) ≤ η := min_le_left _ _
  have hSc1 : ScaleOK r j' jT a η Ca amax :=
    ⟨hjj, (mul_le_mul_of_nonneg_right (le_max_left _ _) hsγ.le).trans haγ, haM,
      (le_max_left _ _).trans haT, hsr.trans (mul_le_mul_of_nonneg_right hη' hT0)⟩
  have haT0 : 0 ≤ a * T := by positivity
  have hP1 : ∀ ω ∈ A1, PatchOK r.γ T a η (S ω) := fun ω hω => by
    obtain ⟨h1, h2⟩ := hPa ω hω.1
    refine ⟨fun x hx z hz => (h1 x hx z hz).trans (mul_le_mul_of_nonneg_right hη' hT0), h2.trans ?_⟩
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hη' haT0
  set N : ℝ := Real.exp (c₃ / 40 * (a * T)) with hN
  have hlogK : 0 ≤ Real.log (1 / r.γ) := Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith)
  have hη40 : min η (c₃ / 40) * a * T ≤ c₃ / 40 * (a * T) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) haT0
  have hcard : ∀ ω ∈ A1, m ≤ (S ω).card ∧ ((S ω).card : ℝ) ≤ N := fun ω hω => by
    refine ⟨hω.2, ?_⟩
    have hpos : (0 : ℝ) < (S ω).card := by exact_mod_cast lt_of_lt_of_le hm1 hω.2
    rw [hN, ← Real.log_le_iff_le_exp hpos]
    linarith [(hPa ω hω.1).2]
  set ε : ℝ := Real.exp (-(c₃ / 2 * (a * T))) with hε
  set c : ℝ := min η (c₃ / 40) * a * T with hc
  have hfr := hT l n Ωs P r p.gp p.aH Ng N0 AF (D + 1) τ j' jT m A1 S (1 / 2) c ε N
    (ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * gridMeasure P A1) hRI1.1 hp.1.1
    (by linarith [hp.1.2.1]) hRI.2.2.1 hRI.2.2.2.1 hjj hA1m hSm hm1 (Real.exp_pos _).le hcard
    (fun U hUm hUf => by
      have h := H l n Ωs P r Ng τ j' jT Gs A1 a S U hRI1 hSc1 hSm hP1 hUm hUf
      refine (measure_mono ?_).trans h
      rintro ω ⟨hω, hτω, hcap, hns⟩
      refine ⟨hω, hτω, fun j hj hθ x x' z => (hcap j hj hθ x x' z).trans ?_, fun hle => hns ?_⟩
      · refine Real.exp_le_exp.2 ?_
        rw [hc, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hη' haT0
      · have hst := hRI.2.2.2.1 ω jT hτω
        have hroot : StatePt (respHam' (r.H0 ω) (r.st ω jT).2) r.E (r.dat ω jT) := by
          have hH := hRI.1.2.1.2 ω
          have hdom : ((r.st ω jT).2, r.t jT) ∈ rootDomain' (r.H0 ω) r.E r.γ := hst.2.1
          obtain ⟨ν, q, hνq⟩ := hdom
          have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω jT).2, r.t jT) = ν :=
            (rootField_eq' hH hνq hγ).2
          refine ⟨⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
            (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩, one_div_pos.2 hγ,
            mul_pos hγ (Real.exp_pos _), ?_, rfl⟩
          · by_cases h : x = z
            · subst h
              simp [respHam', hH.2 x x]
            · simp [respHam', hH.2 x z, diagonal_apply_ne _ h]
          · change IsPositiveRoot _ _ _ (rootField' (r.H0 ω) r.E r.γ ((r.st ω jT).2, r.t jT))
            rw [e]
            exact hνq.1
        have h2 := frame_small_of_log hroot (b := c₃ / 2 * (a * T)) (κ₀ := frameK0 r j' Cκ lam)
          (lam := lam) (mul_pos hγ (Real.exp_pos _)) hm1 (U ω) (hle.trans (le_of_eq ?_))
        · exact h2
        · ring)
  -- the numerical factor
  have hnum : 8 * Real.sqrt N * (m : ℝ) ^ 2 * ε ≤ Real.exp (-(c₃ / 8 * a * T)) := by
    have haT' : 16 * 8 / c₃ ≤ a * T := by
      have h1 := (le_max_right Ca (16 * 8 / c₃)).trans haT
      nlinarith [mul_nonneg ha0.le hT0]
    have h8 : (8 : ℝ) ≤ Real.exp (c₃ / 16 * (a * T)) := by
      have h1 : 8 ≤ c₃ / 16 * (a * T) := by
        have := mul_le_mul_of_nonneg_left haT' (show 0 ≤ c₃ / 16 by positivity)
        have e : c₃ / 16 * (16 * 8 / c₃) = 8 := by field_simp
        linarith
      linarith [Real.add_one_le_exp (c₃ / 16 * (a * T))]
    have hsN : Real.sqrt N ≤ Real.exp (c₃ / 40 * (a * T)) := by
      refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
      rw [hN, ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; nlinarith [mul_nonneg hc₃.le haT0])
    have hmN : (m : ℝ) ≤ Real.exp (c₃ / 40 * (a * T)) := by
      refine hmK.trans ?_
      rw [← Real.log_le_iff_le_exp (by positivity)]
      have h1 := (hPa ω₀ hω₀).2
      have h2 := Real.log_natCast_nonneg (S ω₀).card
      linarith
    have hx : 0 ≤ c₃ * (a * T) := by positivity
    calc 8 * Real.sqrt N * (m : ℝ) ^ 2 * ε ≤ Real.exp (c₃ / 16 * (a * T)) *
          Real.exp (c₃ / 40 * (a * T)) * Real.exp (c₃ / 40 * (a * T)) ^ 2 * ε := by
          gcongr
      _ = Real.exp (c₃ / 16 * (a * T) + c₃ / 40 * (a * T) + 2 * (c₃ / 40 * (a * T)) +
          -(c₃ / 2 * (a * T))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, two_mul, Real.exp_add, hε, sq]
      _ ≤ Real.exp (-(c₃ / 8 * a * T)) := Real.exp_le_exp.2 (by linarith)
  -- the event off `d ≤ |S|` is empty
  have hsub : A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) c ∧
      ¬ SingLe (r.dat ω jT) (S ω) m (Real.exp (-(c₃ / 8 * a * T)))} ⊆
      A1 ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) c ∧
        ¬ SingLe (r.dat ω jT) (S ω) m (8 * Real.sqrt N * (m : ℝ) ^ 2 * ε)} := by
    rintro ω ⟨hω, hτω, hcap, hns⟩
    have hmS : m ≤ (S ω).card := by
      by_contra h
      exact hns (singLe_of_card _ _ (not_le.1 h) (Real.exp_pos _).le)
    exact ⟨⟨hω, hmS⟩, hτω, hcap, fun h => hns (le_trans h hnum)⟩
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h2V : 2 * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(D + 1) = -D + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    have h1 : 2 * ((l : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hV0]
      linarith
    nlinarith [Real.rpow_pos_of_pos hV0 (-D)]
  unfold CondFail
  calc gridMeasure P (A ∩ _) ≤ _ := measure_mono hsub
    _ ≤ 2 * (ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * gridMeasure P A1) := hfr
    _ = 2 * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 1))) * gridMeasure P A1 := by ring
    _ ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * gridMeasure P A :=
        mul_le_mul' h2V (measure_mono Set.inter_subset_left)

/-! ### Norms on a frozen state -/

section Norms

variable {l : ℕ} [NeZero l]

/-- `Im G = (RG)ᴴ(RG)` on a frozen state, and `Im (v*Gv) = ‖RGv‖²`. -/
private theorem sources_imForm {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) :
    (∀ x z, (((Rmat d * d.G)ᴴ * (Rmat d * d.G)) x z).im = 0) ∧
      ∀ v, (star v ⬝ᵥ (d.G *ᵥ v)).im = Rq d v := by
  have hsym : ∀ a b, d.G b a = d.G a b := by
    obtain ⟨hH, -, -, hroot, hG⟩ := hd
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hroot.1
  obtain ⟨hH, hm, hβ, hroot, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hPG : fieldPencil H E d.β d.ν * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hroot.1
  have hGP : d.Gᴴ * (fieldPencil H E d.β d.ν)ᴴ = 1 := by
    rw [← conjTranspose_mul, hPG, conjTranspose_one]
  have hdiff : (fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν =
      (2 * Complex.I) • diagonal (fun a => ((d.β * d.y a : ℝ) : ℂ)) := by
    ext a b
    have hHab : (starRingEnd ℂ) (H b a) = H a b := hH.1.apply a b
    by_cases h : a = b
    · subst h
      have hz := Complex.sub_conj (d.ν a)
      simp only [fieldPencil, Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, diagonal_apply_eq, smul_eq_mul, star_sub, star_mul', mul_one,
        Complex.star_def, Complex.conj_ofReal, hHab, RespData.y]
      push_cast at hz ⊢
      linear_combination (d.β : ℂ) * hz
    · simp [fieldPencil, h, hHab]
  have hkey : d.Gᴴ * ((fieldPencil H E d.β d.ν)ᴴ - fieldPencil H E d.β d.ν) * d.G =
      d.G - d.Gᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hGP, Matrix.one_mul, Matrix.mul_assoc, hPG, Matrix.mul_one]
  have hR : (Rmat d)ᴴ * Rmat d = diagonal (fun a => ((d.β * d.y a : ℝ) : ℂ)) := by
    rw [Rmat, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext a
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_pos hβ (hy a)).le]
  have hXX : (2 * Complex.I) • ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) = d.G - d.Gᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rmat d)ᴴ, hR, ← hkey, hdiff]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have hgram : ∀ x z, ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) x z = ((d.G x z).im : ℂ) := by
    intro x z
    have h := congrFun (congrFun hXX x) z
    rw [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, hsym x z, Complex.star_def,
      Complex.sub_conj, smul_eq_mul] at h
    apply mul_left_cancel₀ h2I
    rw [h]
    push_cast
    ring
  refine ⟨fun x z => by rw [hgram, Complex.ofReal_im], fun v => ?_⟩
  have h1 : (star v ⬝ᵥ ((d.G - d.Gᴴ) *ᵥ v)) = (2 * Complex.I) * ((Rq d v : ℝ) : ℂ) := by
    rw [← hXX, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_mulVec, Rq, l2sq]
    congr 1
    rw [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have h2 : star v ⬝ᵥ (d.Gᴴ *ᵥ v) = star (star v ⬝ᵥ (d.G *ᵥ v)) := by
    rw [dotProduct_mulVec, ← star_mulVec, ← star_dotProduct]
  rw [sub_mulVec, dotProduct_sub, h2, Complex.star_def, Complex.sub_conj] at h1
  have h3 := congrArg Complex.im h1
  simp at h3
  linarith

/-- The source norm as a seminorm. -/
private theorem sources_bNorm {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {reg : ℝ} (h0 : 0 ≤ reg) :
    ∃ N : Seminorm ℂ (Site l → ℂ), ∀ v, N v = bNorm d reg v := by
  let L : (Site l → ℂ) →ₗ[ℂ] WithLp 2 (EuclideanSpace ℂ (Site l) × EuclideanSpace ℂ (Site l)) :=
    { toFun := fun v => WithLp.toLp 2 (WithLp.toLp 2 ((Rmat d * d.G) *ᵥ v),
        ((Real.sqrt reg : ℝ) : ℂ) • WithLp.toLp 2 v)
      map_add' := fun v w => by
        rw [mulVec_add, WithLp.toLp_add, WithLp.toLp_add, smul_add]
        rfl
      map_smul' := fun c v => by
        rw [mulVec_smul, WithLp.toLp_smul, WithLp.toLp_smul, smul_comm]
        rfl }
  refine ⟨(normSeminorm ℂ _).comp L, fun v => ?_⟩
  change ‖L v‖ = _
  rw [WithLp.prod_norm_eq_of_L2, bNorm, bNormSq, (sources_imForm hd).2 v]
  congr 1
  change ‖(WithLp.toLp 2 ((Rmat d * d.G) *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ^ 2 +
    ‖((Real.sqrt reg : ℝ) : ℂ) • (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h0, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rfl

/-- `‖Bv‖₂ + ‖Bv‖_{4,c}` as a seminorm in `v`. -/
private theorem sources_outNorm (B : Matrix (Site l) (Site l) ℂ) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) :
    ∃ N : Seminorm ℂ (Site l → ℂ), ∀ v, N v = Real.sqrt (l2sq (B *ᵥ v)) + wNorm 4 c (B *ᵥ v) := by
  let L2 : (Site l → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site l) :=
    (WithLp.linearEquiv 2 ℂ (Site l → ℂ)).symm.toLinearMap ∘ₗ B.mulVecLin
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  let L4 : (Site l → ℂ) →ₗ[ℂ] PiLp 4 (fun _ : Site l => ℂ) :=
    (WithLp.linearEquiv 4 ℂ (Site l → ℂ)).symm.toLinearMap ∘ₗ
      (diagonal fun a => ((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)).mulVecLin ∘ₗ B.mulVecLin
  refine ⟨(normSeminorm ℂ _).comp L2 + (normSeminorm ℂ _).comp L4, fun v => ?_⟩
  change ‖L2 v‖ + ‖L4 v‖ = _
  congr 1
  · rw [EuclideanSpace.norm_eq]
    rfl
  · rw [PiLp.norm_eq_sum (by norm_num), wNorm]
    have e : ENNReal.toReal 4 = 4 := by simp
    rw [e]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    change ‖((diagonal fun a => ((c a ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *ᵥ (B *ᵥ v)) a‖ ^ (4 : ℝ) = _
    rw [mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hc a) _),
      Real.mul_rpow (Real.rpow_nonneg (hc a) _) (norm_nonneg _), ← Real.rpow_mul (hc a)]
    norm_num

omit [NeZero l] in
/-- A seminorm of a linear combination. -/
private theorem sources_semi_sum (N : Seminorm ℂ (Site l → ℂ)) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (u : ι → Site l → ℂ) :
    N (∑ i ∈ s, c i • u i) ≤ ∑ i ∈ s, ‖c i‖ * N (u i) := by
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s _).trans ?_
  exact Finset.sum_le_sum fun i _ => (map_smul_eq_mul N (c i) (u i)).le

end Norms

/-! ### The passage to the full space -/

section Decomp

variable {l : ℕ} [NeZero l]

open scoped ComplexOrder in
/-- `ran(Π + v_yv_yᵀ + v_zv_zᵀ)` contains `ran Π`, `v_y` and `v_z`. -/
private theorem sources_mem {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (hPr : IsProjOn S Pr) (y z x : Site l) (p : Site l → ℂ) (q0 q1 t : ℂ) :
    Pr.map (fun t => (t : ℂ)) *ᵥ p + q0 • realVec (discVec S Pr y) +
      q1 • realVec (discVec S Pr z) + Pi.single x t ∈ srcSpace (splitMat S Pr y z) x := by
  let W : Matrix (Site l ⊕ Fin 2) (Site l) ℂ :=
    Matrix.of fun i b => Sum.elim (fun a => ((Pr a b : ℝ) : ℂ))
      (fun k => ![((discVec S Pr y b : ℝ) : ℂ), ((discVec S Pr z b : ℝ) : ℂ)] k) i
  have hW : Wᴴ * W = splitMat S Pr y z := by
    ext a b
    have h1 : ∑ i, Pr i a * Pr i b = Pr a b := by
      have h := congrFun (congrFun hPr.2.1 a) b
      rw [Matrix.mul_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← congrFun (congrFun hPr.1 a) i, Matrix.transpose_apply]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [conjTranspose_apply, W, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Complex.star_def, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [splitMat, Matrix.map_apply, Matrix.add_apply, vecMulVec_apply]
    rw [← h1]
    push_cast
    ring
  have hrange : LinearMap.range (Wᴴ * W).mulVecLin = LinearMap.range Wᴴ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]
  have hmem : Wᴴ *ᵥ Sum.elim p ![q0, q1] ∈ LinearMap.range (Wᴴ * W).mulVecLin := by
    rw [hrange]
    exact ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, t, ?_⟩
  rw [← hW]
  change _ = (Wᴴ * W).mulVecLin u + _
  rw [hu]
  congr 1
  funext a
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, conjTranspose_apply, W,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Complex.star_def, Complex.conj_ofReal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    realVec, Matrix.map_apply]
  rw [← add_assoc, mul_comm q0, mul_comm q1]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← congrFun (congrFun hPr.1 a) i, Matrix.transpose_apply]

/-- The decomposition of `v ∈ ran P_S + ℂe_x`: a sum of terms, any two of which lie in one
prescribed space, with total size at most `(3/2)‖v‖`. -/
private theorem sources_decomp {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (hPr : IsProjOn S Pr) {reg₀ reg' : ℝ} (h0 : 0 < reg₀) (h01 : reg₀ ≤ reg') (x : Site l)
    (hs : ∀ y, 16 * (S.card : ℝ) * bNormSq d reg₀ (realVec (discVec S Pr y)) ≤ reg')
    {v : Site l → ℂ} (hv : v ∈ srcSpace (projOn S) x) :
    ∃ (c : Option (Site l) → ℂ) (u : Option (Site l) → Site l → ℂ),
      v = ∑ i, c i • u i ∧
      (∀ i a b, (i = none ∨ i = some a ∨ i = some b) → u i ∈ srcSpace (splitMat S Pr a b) x) ∧
      ∑ i, ‖c i‖ * bNorm d reg₀ (u i) ≤ 3 / 2 * bNorm d reg' v := by
  classical
  obtain ⟨u₀, t, hut⟩ := hv
  obtain ⟨N, hN⟩ := sources_bNorm hd h0.le
  set w : Site l → ℂ := fun a => if a ∈ S then v a else 0 with hw
  have hwS : ∀ a ∈ S, w a = v a := fun a ha => ite_eq_left ha
  have hwn : ∀ a ∉ S, w a = 0 := fun a ha => ite_eq_right ha
  set s : ℂ := if x ∈ S then 0 else t with hs'
  have hvw : v = w + Pi.single x s := by
    funext a
    have ha := congrFun hut a
    rw [Pi.add_apply, projOn, mulVec_diagonal] at ha
    rw [Pi.add_apply, hw]
    by_cases haS : a ∈ S
    · by_cases hax : a = x
      · subst hax
        simp [haS, hs']
      · simp [haS, hax]
    · by_cases hax : a = x
      · subst hax
        rw [ite_eq_right haS, zero_mul] at ha
        simpa [haS, hs'] using ha
      · rw [ite_eq_right haS, zero_mul] at ha
        simpa [haS, hax] using ha
  set vs : Site l → ℂ := Pr.map (fun t => (t : ℂ)) *ᵥ w + Pi.single x s with hvs
  have hsum : v = vs + ∑ y, w y • realVec (discVec S Pr y) := by
    rw [hvs, hvw, add_right_comm]
    congr 1
    funext a
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, realVec, discVec, mulVec, dotProduct, Matrix.map_apply]
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
    · by_cases haS : a ∈ S
      · simp only [haS, and_self, ite_true]
        push_cast
        ring
      · simp [hw, haS]
    · intro y _ hya
      rw [ite_eq_right fun h => hya h.1.symm]
      push_cast
      ring
    · exact fun h => absurd (Finset.mem_univ a) h
  -- the discarded part
  have hreg' : 0 < reg' := h0.trans_le h01
  have hRq0 : ∀ z, 0 ≤ Rq d z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl0 : ∀ z : Site l → ℂ, 0 ≤ l2sq z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbsq : ∀ ρ z, bNormSq d ρ z = Rq d z + ρ * l2sq z := fun ρ z => by
    rw [bNormSq, (sources_imForm hd).2]
  have hb0 : ∀ z, 0 ≤ bNormSq d reg₀ z := fun z => by
    rw [hbsq]
    exact add_nonneg (hRq0 z) (mul_nonneg h0.le (hl0 z))
  have hdisc : ∑ y, ‖w y‖ * bNorm d reg₀ (realVec (discVec S Pr y)) ≤ 1 / 4 * bNorm d reg' v := by
    have e1 : ∑ y, ‖w y‖ * bNorm d reg₀ (realVec (discVec S Pr y)) =
        ∑ y ∈ S, ‖w y‖ * bNorm d reg₀ (realVec (discVec S Pr y)) :=
      (Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by
        rw [hwn y hy, norm_zero, zero_mul]).symm
    rw [e1]
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans ?_
    have e2 : ∑ y ∈ S, ‖w y‖ ^ 2 ≤ l2sq v := by
      rw [l2sq]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _)
      rw [hwS y hy]
    have e3 : 16 * ∑ y ∈ S, bNorm d reg₀ (realVec (discVec S Pr y)) ^ 2 ≤ reg' := by
      rcases S.eq_empty_or_nonempty with hS | hS
      · simp [hS, hreg'.le]
      · have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
        have h1 : ∑ y ∈ S, bNorm d reg₀ (realVec (discVec S Pr y)) ^ 2 ≤
            ∑ _y ∈ S, reg' / (16 * S.card) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [bNorm, Real.sq_sqrt (hb0 _), le_div_iff₀ (mul_pos (by norm_num) hc)]
          linarith [hs y]
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : (S.card : ℝ) * (reg' / (16 * S.card)) = reg' / 16 := by
          rw [mul_comm (16 : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
        linarith
    have e4 : bNorm d reg' v ^ 2 = Rq d v + reg' * l2sq v := by
      rw [bNorm, Real.sq_sqrt, hbsq]
      rw [hbsq]
      exact add_nonneg (hRq0 v) (mul_nonneg hreg'.le (hl0 v))
    have e5 : 0 ≤ ∑ y ∈ S, bNorm d reg₀ (realVec (discVec S Pr y)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, e4]
    have e6 := mul_le_mul e2 e3 (by positivity) (hl0 v)
    linarith [hRq0 v]
  have hvsN : bNorm d reg₀ vs ≤ 5 / 4 * bNorm d reg' v := by
    have e1 : vs = v + ∑ y, (-w y) • realVec (discVec S Pr y) := by
      conv_rhs => rw [hsum]
      simp [neg_smul, Finset.sum_neg_distrib]
    have e2 : bNorm d reg₀ vs ≤ bNorm d reg₀ v +
        ∑ y, ‖w y‖ * bNorm d reg₀ (realVec (discVec S Pr y)) := by
      rw [e1, ← hN, ← hN]
      refine (map_add_le_add N _ _).trans (add_le_add le_rfl ?_)
      refine (sources_semi_sum N _ _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun y _ => by rw [norm_neg, hN]
    have e3 : bNorm d reg₀ v ≤ bNorm d reg' v := by
      refine Real.sqrt_le_sqrt ?_
      rw [hbsq, hbsq]
      linarith [mul_le_mul_of_nonneg_right h01 (hl0 v)]
    linarith
  refine ⟨fun i => i.elim 1 w, fun i => i.elim vs fun y => realVec (discVec S Pr y), ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    simpa using hsum
  · rintro i a b (rfl | rfl | rfl)
    · have h := sources_mem hPr a b x w 0 0 s
      simpa only [zero_smul, add_zero, Option.elim_none] using h
    · have h := sources_mem hPr a b x 0 1 0 0
      simpa only [mulVec_zero, zero_add, one_smul, zero_smul, add_zero, Pi.single_zero,
        Option.elim_some] using h
    · have h := sources_mem hPr a b x 0 0 1 0
      simpa only [mulVec_zero, zero_add, one_smul, zero_smul, add_zero, Pi.single_zero,
        Option.elim_some] using h
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, norm_one, one_mul]
    linarith

end Decomp


/-! ### Singular values and measurability -/

section Meas

variable {l : ℕ} [NeZero l]

/-- The rank does not grow when a real matrix is read over `ℂ`. -/
private theorem sources_rank_map (M : Matrix (Site l) (Site l) ℝ) :
    (M.map fun t => (t : ℂ)).rank ≤ M.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  have hV' := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hU' := (Matrix.isUnit_iff_isUnit_det U).1 hU
  set P₀ : Matrix (Site l) (Fin M.rank) ℝ := Matrix.of fun a k =>
    Sum.elim (fun k' => if k' = k then (1 : ℝ) else 0) (fun _ => 0) (e a) with hP₀
  set Q₀ : Matrix (Fin M.rank) (Site l) ℝ := Matrix.of fun k b =>
    Sum.elim (fun k' => if k = k' then (1 : ℝ) else 0) (fun _ => 0) (e b) with hQ₀
  set P : Matrix (Site l) (Fin M.rank) ℝ := V⁻¹ * P₀ with hP
  set Q : Matrix (Fin M.rank) (Site l) ℝ := Q₀ * U⁻¹ with hQ
  have hM : M = P * Q := by
    have h1 : M = V⁻¹ * (V * M * U) * U⁻¹ := by
      rw [Matrix.mul_assoc V, nonsing_inv_mul_cancel_left _ _ hV',
        mul_nonsing_inv_cancel_right _ _ hU']
    have h2 : (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) ℝ) 0 0
        (0 : Matrix (Fin (Fintype.card (Site l) - M.rank)) (Fin (Fintype.card (Site l) - M.rank))
          ℝ)).submatrix e e = P₀ * Q₀ := by
      ext a b
      rw [Matrix.mul_apply, submatrix_apply]
      cases ha : e a <;> cases hb : e b <;>
        simp [hP₀, hQ₀, ha, hb, Matrix.one_apply]
    rw [hP, hQ, Matrix.mul_assoc V⁻¹, ← Matrix.mul_assoc _ _ U⁻¹, ← h2, ← h, ← Matrix.mul_assoc]
    exact h1
  have hMc : (M.map fun t => (t : ℂ)) = (P.map fun t => (t : ℂ)) * Q.map fun t => (t : ℂ) := by
    conv_lhs => rw [hM]
    ext a b
    simp [Matrix.mul_apply]
  rw [hMc]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  exact Fintype.card_fin _

private theorem sources_rank_add (M N : Matrix (Site l) (Site l) ℝ) :
    (M + N).rank ≤ M.rank + N.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_add]
  exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩

/-- The rank of `Π + v_yv_yᵀ + v_zv_zᵀ` is at most `rank Π + 2`. -/
private theorem sources_rank_split (S : Finset (Site l)) (Pr : Matrix (Site l) (Site l) ℝ)
    (y z : Site l) : (splitMat S Pr y z).rank ≤ Pr.rank + 2 := by
  refine (sources_rank_map _).trans ?_
  have h1 := sources_rank_add (Pr + vecMulVec (discVec S Pr y) (discVec S Pr y))
    (vecMulVec (discVec S Pr z) (discVec S Pr z))
  have h2 := sources_rank_add Pr (vecMulVec (discVec S Pr y) (discVec S Pr y))
  have h3 := Matrix.rank_vecMulVec_le (discVec S Pr y) (discVec S Pr y)
  have h4 := Matrix.rank_vecMulVec_le (discVec S Pr z) (discVec S Pr z)
  omega

/-- The entries bound the Euclidean operator. -/
private theorem sources_entry (M : Matrix (Site l) (Site l) ℂ) (v : EuclideanSpace ℂ (Site l)) :
    ‖toEuclideanLin M v‖ ≤ (∑ a, ∑ b, ‖M a b‖) * ‖v‖ := by
  have hv : ∀ b, ‖v.ofLp b‖ ≤ ‖v‖ := fun b => PiLp.norm_apply_le v b
  have h1 : ‖toEuclideanLin M v‖ ≤ ∑ a, ‖(M *ᵥ v.ofLp) a‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hv b) (norm_nonneg _)

private theorem sources_sv_le (A B : Matrix (Site l) (Site l) ℂ) (k : ℕ) :
    (toEuclideanLin A).singularValues k ≤
      (toEuclideanLin B).singularValues k + ∑ a, ∑ b, ‖(A - B) a b‖ := by
  have h0 : 0 ≤ ∑ a, ∑ b, ‖(A - B) a b‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hk : k < Module.finrank ℂ (EuclideanSpace ℂ (Site l))
  · obtain ⟨W, hW, hle⟩ := TwoGauss.singularValues_exists_le (toEuclideanLin B) k
    obtain ⟨v, hv, hv0, hge⟩ := TwoGauss.singularValues_exists_ge (toEuclideanLin A) hk W hW
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv0)
    refine hge.trans ?_
    have e : toEuclideanLin A v = toEuclideanLin B v + toEuclideanLin (A - B) v := by
      rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hle v hv) (sources_entry _ v))
  · rw [LinearMap.singularValues_of_finrank_le _ (not_lt.1 hk)]
    exact add_nonneg (LinearMap.singularValues_nonneg _ _) h0

private theorem sources_sv_cont (k : ℕ) :
    Continuous fun M : Matrix (Site l) (Site l) ℂ => (toEuclideanLin M).singularValues k := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  have hg : ∀ s : ℝ, Filter.Tendsto (fun A : Matrix (Site l) (Site l) ℂ =>
      (toEuclideanLin B).singularValues k + s * ∑ a, ∑ b, ‖(A - B) a b‖) (nhds B)
      (nhds ((toEuclideanLin B).singularValues k)) := fun s => by
    have hc : Continuous fun A : Matrix (Site l) (Site l) ℂ =>
        (toEuclideanLin B).singularValues k + s * ∑ a, ∑ b, ‖(A - B) a b‖ := by
      refine continuous_const.add (continuous_const.mul ?_)
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact ((continuous_id.matrix_elem a b).sub continuous_const).norm
    have h := hc.tendsto B
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hg (-1)) (hg 1) (fun A => ?_) fun A => ?_
  · have h := sources_sv_le B A k
    have e : ∑ a, ∑ b, ‖(B - A) a b‖ = ∑ a, ∑ b, ‖(A - B) a b‖ :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
    rw [e] at h
    dsimp only
    linarith
  · have h := sources_sv_le A B k
    dsimp only
    linarith

/-- A measurable function of a finite-valued measurable set and a measurable matrix. -/
private theorem sources_meas_fin {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {S : Ω → Finset (Site l)} (hS : ∀ U, MeasurableSet {ω | S ω = U})
    {f : Finset (Site l) → Ω → β} (hf : ∀ U, Measurable (f U)) : Measurable fun ω => f (S ω) ω := by
  intro t ht
  have e : (fun ω => f (S ω) ω) ⁻¹' t = ⋃ U, {ω | S ω = U} ∩ f U ⁻¹' t := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun U => (hS U).inter (hf U ht)

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
private theorem sources_state_meas {Ω : Type*} [MeasurableSpace Ω] (E γ : ℝ) (hγ : 0 < γ)
    (θ : Ω → {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (Z : Ω → Site l → ℝ) (s : ℝ)
    (hθ : Measurable θ) (hZ : Measurable Z) :
    (∀ a, Measurable fun ω => (stateData' (θ ω).val E γ (Z ω, s)).ν a) ∧
      (∀ a b, Measurable fun ω => (stateData' (θ ω).val E γ (Z ω, s)).G a b) ∧
      Measurable fun ω => Rmat (stateData' (θ ω).val E γ (Z ω, s)) *
        (stateData' (θ ω).val E γ (Z ω, s)).G := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun ω => (θ ω, (Z ω, s)) := hθ.prodMk (hZ.prodMk measurable_const)
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  have h2a : ∀ a, Measurable fun ω => (stateData' (θ ω).val E γ (Z ω, s)).ν a :=
    fun a => (measurable_pi_apply a).comp h2
  have h1a : ∀ a b, Measurable fun ω => (stateData' (θ ω).val E γ (Z ω, s)).G a b :=
    fun a b => h1.eval_matrix
  refine ⟨h2a, h1a, Measurable.of_eval fun a => Measurable.of_eval fun b => ?_⟩
  simp only [Rmat, diagonal_mul]
  refine (Complex.measurable_ofReal.comp (Measurable.sqrt ?_)).mul (h1a a b)
  exact Measurable.const_mul (Complex.measurable_im.comp (h2a a)) (remVar γ s)

/-- The field, the resolvent and `RG` at the node `j` are measurable at `k₀ + j`. -/
private theorem sources_dat_meas {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    (∀ a, Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).ν a) ∧
      (∀ a b, Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G a b) ∧
      Measurable[gridPast (r.k₀ + j)] fun ω => Rmat (r.dat ω j) * (r.dat ω j).G := by
  have hZ := (run_adapted gp aH D l n Ωs r Ng N0 AF (fun _ => 0) j hR measurable_const).1
  obtain ⟨-, hB, -, -, hGS, -, -⟩ := hR
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  exact @sources_state_meas l _ (GridSpace (Site l) n Ωs) (gridPast (r.k₀ + j)) r.E r.γ hGS.1
    (fun ω => ⟨r.H0 ω, hB.2 ω⟩) (fun ω => (r.st ω j).2) (r.t j) hθ hZ

end Meas

/-! ### The direct sum of the retained spaces of the pieces -/

section Pieces

variable {l : ℕ} [NeZero l]

/-- The sum of projections on disjoint pieces is a projection on the union, and a discarded vector
is the one of its piece. -/
private theorem sources_pieces {M : ℕ} {Sc : Fin M → Finset (Site l)}
    (hdis : ∀ c c', c ≠ c' → Disjoint (Sc c) (Sc c'))
    {Pr : Fin M → Matrix (Site l) (Site l) ℝ} (hPr : ∀ c, IsProjOn (Sc c) (Pr c)) :
    IsProjOn (Finset.univ.biUnion Sc) (∑ c, Pr c) ∧
      ∀ c, ∀ y ∈ Sc c,
        discVec (Finset.univ.biUnion Sc) (∑ c, Pr c) y = discVec (Sc c) (Pr c) y := by
  have hcol : ∀ c, ∀ y ∈ Sc c, ∀ x, (∑ c, Pr c) x y = Pr c x y := by
    intro c y hy x
    rw [Matrix.sum_apply, Finset.sum_eq_single c]
    · intro c' _ hc'
      exact (hPr c').2.2 x y (Or.inr fun h => Finset.disjoint_left.1 (hdis c' c hc') h hy)
    · exact fun h => absurd (Finset.mem_univ c) h
  refine ⟨⟨?_, ?_, fun x z h => ?_⟩, fun c y hy => ?_⟩
  · rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun c _ => (hPr c).1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    · exact (hPr c).2.1
    · intro c' _ hc'
      ext x z
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ Sc c
      · rw [(hPr c').2.2 i z (Or.inl fun h => Finset.disjoint_left.1 (hdis c' c hc') h hi),
          mul_zero]
      · rw [(hPr c).2.2 x i (Or.inr hi), zero_mul]
    · exact fun h => absurd (Finset.mem_univ c) h
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun c _ => (hPr c).2.2 x z ?_
    refine h.imp (fun h' hx => h' ?_) fun h' hz => h' ?_ <;>
      exact Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, by assumption⟩
  · funext x
    have hyS : y ∈ Finset.univ.biUnion Sc := Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, hy⟩
    simp only [discVec, hcol c y hy, hyS, hy]

/-- The discarded vectors have norm at most `1` and vanish off the piece. -/
private theorem sources_disc {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (hPr : IsProjOn S Pr) (y : Site l) :
    l2sq (realVec (discVec S Pr y)) ≤ 1 ∧ (∀ x ∉ S, realVec (discVec S Pr y) x = 0) ∧
      (y ∉ S → discVec S Pr y = 0) := by
  have h0 : y ∉ S → discVec S Pr y = 0 := fun hy => by
    funext x
    simp [discVec, hy, hPr.2.2 x y (Or.inr hy)]
  refine ⟨?_, fun x hx => ?_, h0⟩
  · by_cases hy : y ∈ S
    · have h1 : ∑ x, Pr x y ^ 2 = Pr y y := by
        have h := congrFun (congrFun hPr.2.1 y) y
        rw [Matrix.mul_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq]
        congr 1
        rw [← congrFun (congrFun hPr.1 y) x, Matrix.transpose_apply]
      have h2 : l2sq (realVec (discVec S Pr y)) = 1 - Pr y y := by
        have e : ∀ x, ‖realVec (discVec S Pr y) x‖ ^ 2 =
            (if x = y then 1 - 2 * Pr x y else 0) + Pr x y ^ 2 := fun x => by
          rw [realVec, Complex.norm_real, Real.norm_eq_abs, sq_abs, discVec]
          by_cases hxy : x = y
          · simp [hxy, hy]
            ring
          · simp [hxy]
        rw [l2sq, Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, h1,
          Finset.sum_ite_eq' Finset.univ y]
        simp
        ring
      have h3 : 0 ≤ Pr y y := by
        rw [← h1]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · rw [h0 hy]
      simp [l2sq, realVec]
  · have hxy : ¬ (x = y ∧ y ∈ S) := fun h => hx (h.1 ▸ h.2)
    simp [realVec, discVec, hxy, hPr.2.2 x y (Or.inl hx)]

/-- The rank of the retained space. -/
private theorem sources_rank_sum {M k : ℕ} (Pr : Fin M → Matrix (Site l) (Site l) ℝ)
    (h : ∀ c, (Pr c).rank ≤ k) : (∑ c, Pr c).rank ≤ M * k := by
  have h1 : ∀ s : Finset (Fin M), (∑ c ∈ s, Pr c).rank ≤ ∑ c ∈ s, (Pr c).rank := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (sources_rank_add _ _).trans (by omega)
  refine (h1 _).trans ((Finset.sum_le_sum fun c _ => h c).trans ?_)
  simp

end Pieces

/-! ### The restart -/

section Restart

/-- The envelope read from a later restart: `s` the first restart, `e` the time between the two,
`w` the time after the second. -/
private theorem sources_env {CX s e w g : ℝ} (hCX : 0 < CX) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hg0 : 0 ≤ g) (hg : 2 * CX * g ≤ 1) :
    2 * s + CX * (Real.sqrt (1 + (w + e)) + (w + e) * g) ≤
        2 * (s + e) + (CX + CX ^ 2) * (Real.sqrt (1 + w) + w * g) ∧
      2 * s + CX * (Real.sqrt (1 + (w + e)) + (w + e) * g) + CX * (1 + Real.log (2 + (w + e))) ≤
        2 * (s + e) + (CX + CX ^ 2) * (Real.sqrt (1 + w) + w * g) +
          (CX + CX ^ 2) * (1 + Real.log (2 + w)) := by
  set q := Real.sqrt e with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqe : q ^ 2 = e := Real.sq_sqrt he
  have h1 : 1 ≤ Real.sqrt (1 + w) := Real.one_le_sqrt.2 (by linarith)
  have h2 : Real.sqrt (1 + (w + e)) ≤ Real.sqrt (1 + w) + q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : Real.sqrt (1 + w) ^ 2 = 1 + w := Real.sq_sqrt (by linarith)
    nlinarith [mul_nonneg hq0 (zero_le_one.trans h1)]
  have h4 : Real.log (2 + (w + e)) ≤ Real.log (2 + w) + 2 * q := by
    have h5 : 2 + (w + e) ≤ (2 + w) * Real.exp (2 * q) := by
      have h6 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * q by positivity)
      have h7 : 1 + e ≤ Real.exp (2 * q) := by nlinarith
      nlinarith
    calc Real.log (2 + (w + e)) ≤ Real.log ((2 + w) * Real.exp (2 * q)) :=
          Real.log_le_log (by linarith) h5
      _ = Real.log (2 + w) + 2 * q := by
          rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hlog : 0 ≤ Real.log (2 + w) := Real.log_nonneg (by linarith)
  have hC2 : 0 ≤ CX ^ 2 := sq_nonneg _
  have h5 : CX * (e * g) ≤ e / 2 := by nlinarith [mul_le_mul_of_nonneg_left hg he]
  have h6 : CX * Real.sqrt (1 + (w + e)) ≤ CX * Real.sqrt (1 + w) + CX * q := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h2 hCX.le
  have h7 : CX * Real.log (2 + (w + e)) ≤ CX * Real.log (2 + w) + 2 * (CX * q) := by
    have := mul_le_mul_of_nonneg_left h4 hCX.le
    linarith
  have h8 : 2 * (CX * q) ≤ e + CX ^ 2 := by nlinarith [sq_nonneg (CX - q)]
  have h9 : CX ^ 2 ≤ CX ^ 2 * Real.sqrt (1 + w) := le_mul_of_one_le_right hC2 h1
  have h10 : 0 ≤ CX ^ 2 * (w * g) := mul_nonneg hC2 (mul_nonneg hw hg0)
  have h11 : 0 ≤ CX ^ 2 * Real.log (2 + w) := mul_nonneg hC2 hlog
  constructor <;> linarith

variable {l : ℕ} [NeZero l]

private theorem sources_env_mono {d : RespData l} {t c t' c' : ℝ} (h : EnvLe d t c) (ht : t ≤ t')
    (hc : t + c ≤ t' + c') : EnvLe d t' c' := fun x =>
  ⟨(h x).1.trans (Real.exp_le_exp.2 ht), (h x).2.trans (Real.exp_le_exp.2 hc)⟩

/-- The entry bound gives the envelope. -/
private theorem sources_env_cap {d : RespData l} (hy : ∀ x, 0 < d.y x) {c t : ℝ}
    (h : LogCapLe d c) (hct : c ≤ t) : EnvLe d t 0 := by
  intro x
  have h1 := h x x x
  have h2 : ‖d.ν x‖ + 1 / d.y x ≤ Real.exp t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (h1.trans (Real.exp_le_exp.2 hct))
  have h3 : (2 : ℝ) ≤ Real.exp t := (le_max_left _ _).trans (h1.trans (Real.exp_le_exp.2 hct))
  have h4 : d.y x ≤ ‖d.ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h5 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
  have h6 := norm_nonneg (d.ν x)
  rw [add_zero]
  exact ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A node before the stop is a frozen state. -/
private theorem sources_state {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) {τ : GridSpace (Site l) n Ωs → ℕ} (hal : r.AliveBefore τ)
    {ω : GridSpace (Site l) n Ωs} {j : ℕ} (hj : j < τ ω) :
    StatePt (respHam' (r.H0 ω) (r.st ω j).2) r.E (r.dat ω j) := by
  have hγ : 0 < r.γ := hR.2.2.2.2.1.1
  have hH := hR.2.1.2 ω
  have hdom : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := (hal ω j hj).2.1
  obtain ⟨ν, q, hνq⟩ := hdom
  have e : rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) = ν := (rootField_eq' hH hνq hγ).2
  refine ⟨⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩, one_div_pos.2 hγ,
    mul_pos hγ (Real.exp_pos _), ?_, rfl⟩
  · by_cases h : x = z
    · subst h
      simp [respHam', hH.2 x x]
    · simp [respHam', hH.2 x z, diagonal_apply_ne _ h]
  · change IsPositiveRoot _ _ _ (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j))
    rw [e]
    exact hνq.1

/-- `RunHyps` at a larger failure exponent, for `A_F` large. -/
private theorem sources_exponent {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D D' : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) (hAF : D' ≤ AF + 2) :
    RunHyps r gp aH Ng N0' AF D' := by
  obtain ⟨hgp, hB, hz, hBM, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, hE, hT⟩ := hR
  refine ⟨hgp, hB, hz, hBM, ⟨g1, g2, g3, hN.trans g4, g5, g6, g7, le_trans ?_ g8, g9⟩, hE, hT⟩
  rw [max_eq_right (by linarith : D' + 2 ≤ AF + 4)]
  unfold truncCap
  refine Real.sqrt_le_sqrt ?_
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have := Real.log_nonneg (hl1.trans g5)
  have h2 := le_max_right (D + 2) (AF + 4)
  nlinarith

omit [NeZero l] in
/-- A finite union of failure events. -/
private theorem sources_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (A bad : Set Ω) (B : ι → Set Ω) {D D' : ℝ} (hsub : A ∩ bad ⊆ ⋃ i, B i)
    (hB : ∀ i, CondFail l μ A (B i) D')
    (hc : (Fintype.card ι : ℝ) * ((l : ℝ) ^ 2) ^ (-D') ≤ ((l : ℝ) ^ 2) ^ (-D)) :
    CondFail l μ A bad D := by
  unfold CondFail at hB ⊢
  calc μ (A ∩ bad) ≤ μ (⋃ i, A ∩ B i) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hsub hω)
        exact Set.mem_iUnion.2 ⟨i, hω.1, hi⟩
    _ ≤ ∑ i, μ (A ∩ B i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D')) * μ A :=
        Finset.sum_le_sum fun i _ => hB i
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * ((l : ℝ) ^ 2) ^ (-D')) * μ A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _

end Restart
section Rows

/-- The exponent rows of §30.2: `u = c_*δ₀aT`, `w = c_*at₀`, `e = ηaT`. -/
private theorem sources_rows {u w e c' h₀ T t₀ Cκ γ : ℝ} (hh : 0 < h₀) (hu : 32 ≤ u)
    (huh : 8 * |Real.log h₀| ≤ u) (hw : u / 2 ≤ w) (he : e ≤ u / 32) (hc : c' ≤ u / 16)
    (heT : e ≤ T / 1600) (hcT : c' ≤ T / 1600) (hT : 1600 * (1 + Cκ) ≤ T) (hCκ : 0 ≤ Cκ)
    (ht : (Cκ + 1) * t₀ ≤ T / 400) (ht0 : 0 ≤ t₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Real.exp (4 * e) * Real.exp (-w) ^ 2 ≤ h₀ * Real.exp (-(3 / 4 * w)) ^ 2 ∧
      32 * Real.exp e * (Real.exp (-(3 / 4 * w)) * Real.exp (u / 8)) ≤ Real.exp (-c') ∧
      32 * Real.exp e * (kappaRegL Cκ t₀ (1 / 100) T * γ) ≤ Real.exp (-c') := by
  have h32 : (32 : ℝ) ≤ Real.exp 5 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h2]
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have hlog : -|Real.log h₀| ≤ Real.log h₀ := neg_abs_le _
  refine ⟨?_, ?_, ?_⟩
  · have e1 : h₀ = Real.exp (Real.log h₀) := (Real.exp_log hh).symm
    rw [e1, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  · calc _ ≤ Real.exp 5 * Real.exp e * (Real.exp (-(3 / 4 * w)) * Real.exp (u / 8)) := by gcongr
      _ = Real.exp (5 + e + (-(3 / 4 * w) + u / 8)) := by
          rw [Real.exp_add (5 + e), Real.exp_add 5, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · have h1 : kappaRegL Cκ t₀ (1 / 100) T * γ ≤
        Real.exp (Cκ * (1 + t₀) + -(1 / 100 * (T - t₀))) := by
      rw [kappaRegL, ← Real.exp_add]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hγ1
    calc _ ≤ Real.exp 5 * Real.exp e * Real.exp (Cκ * (1 + t₀) + -(1 / 100 * (T - t₀))) := by
          have h2 : 0 ≤ kappaRegL Cκ t₀ (1 / 100) T * γ :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hγ.le
          gcongr
      _ = Real.exp (5 + e + (Cκ * (1 + t₀) + -(1 / 100 * (T - t₀)))) := by
          rw [Real.exp_add (5 + e), Real.exp_add 5]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The count `V³ + V` against `V^{−(D+4)}`. -/
private theorem sources_count {V D : ℝ} (hV : 4 ≤ V) :
    (V ^ 3 + V) * V ^ (-(D + 4)) ≤ V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  have e : V ^ (-(D + 4)) = V ^ (-D) / V ^ 4 := by
    rw [show -(D + 4) = -D - (4 : ℕ) by push_cast; ring, Real.rpow_sub_natCast hV0.ne']
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hV0.le _)
  nlinarith [pow_pos hV0 3, pow_pos hV0 2]

end Rows

section Lift

variable {l : ℕ} [NeZero l]

/-- The passage from the prescribed spaces `L + ℂe_x + ℂv_y + ℂv_z` to `ran P_S + ℂe_x` (§30.2):
the source constants at most triple, whatever the regularizer `reg' ≥ reg₀`. -/
theorem source_lift {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hd : StatePt H E d) {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (hPr : IsProjOn S Pr) {reg₀ reg' : ℝ} (h0 : 0 < reg₀) (h01 : reg₀ ≤ reg') {m₀ : ℕ}
    {Sf : ℕ → ℝ} (hSf : ∀ j, 0 ≤ Sf j) (x : Site l)
    (hb : ∀ y z, SourceBoundOn d (srcSpace (splitMat S Pr y z) x) reg₀ m₀ Sf)
    (hs : ∀ y, 16 * (S.card : ℝ) * bNormSq d reg₀ (realVec (discVec S Pr y)) ≤ reg') :
    SourceBoundOn d (srcSpace (projOn S) x) reg' m₀ fun j => 3 * Sf j := by
  have hmass : ∀ a, 0 ≤ d.mass a := fun a =>
    mul_nonneg (div_pos hd.2.2.1 hd.2.1).le (sq_nonneg _)
  have hN0 : ∀ v, 0 ≤ bNorm d reg' v := fun v => Real.sqrt_nonneg _
  intro i ξ hξ
  obtain ⟨c, u, hc, hu, hcu⟩ := sources_decomp hd hPr h0 h01 x hs hξ
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj ζ hζ => ?_⟩
  · obtain ⟨N, hN⟩ := sources_outNorm (Rmat d * derIter (chord (ellOf d) i) j A) hmass
    rw [← hN, hc]
    refine (sources_semi_sum N _ _ _).trans ?_
    rw [← hc]
    calc ∑ k, ‖c k‖ * N (u k) ≤ ∑ k, Sf j * (‖c k‖ * bNorm d reg₀ (u k)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h := (hb (k.getD x) x i (u k) (hu k _ _ (by cases k <;> simp))).1 j hj A hA
          rw [← hN] at h
          have h1 := mul_le_mul_of_nonneg_left h (norm_nonneg (c k))
          linarith
      _ ≤ Sf j * (3 / 2 * bNorm d reg' ξ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hcu (hSf j)
      _ ≤ 3 * Sf j * bNorm d reg' ξ := by
          linarith [mul_nonneg (hSf j) (hN0 ξ)]
  · obtain ⟨c', u', hc', hu', hcu'⟩ := sources_decomp hd hPr h0 h01 x hs hζ
    set B := derIter (chord (ellOf d) i) j d.G with hB
    have hexp : star ζ ⬝ᵥ (B *ᵥ ξ) =
        ∑ k', ∑ k, star (c' k') * (c k * (star (u' k') ⬝ᵥ (B *ᵥ u k))) := by
      conv_lhs => rw [hc, hc']
      rw [star_sum, sum_dotProduct, mulVec_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hpair : ∀ k' k, ‖star (u' k') ⬝ᵥ (B *ᵥ u k)‖ ≤
        Sf j * bNorm d reg₀ (u k) * bNorm d reg₀ (u' k') := by
      intro k' k
      exact (hb (k.getD x) (k'.getD x) i (u k) (hu k _ _ (by cases k <;> simp))).2 j hj1 hj (u' k')
        (hu' k' _ _ (by cases k' <;> simp))
    set X := ∑ k, ‖c k‖ * bNorm d reg₀ (u k) with hX
    set X' := ∑ k, ‖c' k‖ * bNorm d reg₀ (u' k) with hX'
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ =>
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    calc ‖star ζ ⬝ᵥ (B *ᵥ ξ)‖
        ≤ ∑ k', ∑ k, Sf j * ((‖c' k'‖ * bNorm d reg₀ (u' k')) * (‖c k‖ * bNorm d reg₀ (u k))) := by
          rw [hexp]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, norm_mul, norm_star]
          have h1 := mul_le_mul_of_nonneg_left (hpair k' k)
            (mul_nonneg (norm_nonneg (c' k')) (norm_nonneg (c k)))
          linarith
      _ = Sf j * (X' * X) := by
          rw [hX, hX', Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ ≤ Sf j * ((3 / 2 * bNorm d reg' ζ) * (3 / 2 * bNorm d reg' ξ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hcu' hcu hX0
            (mul_nonneg (by norm_num) (hN0 ζ))) (hSf j)
      _ ≤ 3 * Sf j * bNorm d reg' ξ * bNorm d reg' ζ := by
          linarith [mul_nonneg (hSf j) (mul_nonneg (hN0 ζ) (hN0 ξ))]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The singular value test and the entry test at the node `j` are measurable at `k₀ + j`. -/
theorem resp_adapted {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (hR : RunHyps r gp aH Ng N0 AF D) (hq : 0 < gp.q ∧ gp.q < 1) (j : ℕ)
    {S : GridSpace (Site l) n Ωs → Finset (Site l)} (hS : SetMeas (r.k₀ + j) S) (d : ℕ)
    (ε c : ℝ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | SingLe (r.dat ω j) (S ω) d ε} ∧
      MeasurableSet[gridPast (r.k₀ + j)] {ω | LogCapLe (r.dat ω j) c} := by
  obtain ⟨-, -⟩ := hq
  obtain ⟨hν, hG, hRG⟩ := sources_dat_meas hR j
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  constructor
  · have h : Measurable fun ω => (toEuclideanLin (Rmat (r.dat ω j) * (r.dat ω j).G *
        projOn (S ω))).singularValues (d - 1) := by
      refine sources_meas_fin (f := fun U ω => (toEuclideanLin (Rmat (r.dat ω j) *
        (r.dat ω j).G * projOn U)).singularValues (d - 1)) hS fun U => ?_
      refine (sources_sv_cont (d - 1)).measurable.comp ?_
      have hc : Continuous fun M : Matrix (Site l) (Site l) ℂ => M * projOn U :=
        continuous_id.matrix_mul continuous_const
      exact hc.measurable.comp hRG
    exact measurableSet_le h measurable_const
  · have e : {ω | LogCapLe (r.dat ω j) c} = ⋂ x, ⋂ x', ⋂ z, {ω | max 2
        (max (‖(r.dat ω j).ν x‖ + 1 / (r.dat ω j).y x) ‖(r.dat ω j).G x' z‖) ≤ Real.exp c} := by
      ext ω
      simp [LogCapLe]
    rw [e]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun x' =>
      MeasurableSet.iInter fun z => measurableSet_le
        (measurable_const.max (Measurable.max ?_ (hG x' z).norm)) measurable_const
    exact (hν x).norm.add (measurable_const.div (Complex.measurable_im.comp (hν x)))

/-- The clusters of §30.4 at time `T` with charge `a`: disjoint pieces of diameter `log(1 + diam)
≤ ηT` and total size `log|S| + log M + log 𝔪 ≤ ηaT`. The diameter of the union is free. -/
def ClusterOK {M : ℕ} (γ T a η : ℝ) (Sc : Fin M → Finset (Site l)) : Prop :=
  (∀ c, ∀ x ∈ Sc c, ∀ z ∈ Sc c, Real.log (1 + (torusDist x z : ℝ)) ≤ η * T) ∧
    (∀ c c', c ≠ c' → Disjoint (Sc c) (Sc c')) ∧
    Real.log ((Finset.univ.biUnion Sc).card : ℝ) + Real.log M + Real.log (1 / γ) ≤ η * a * T

end Lift

/-- The restart of §30.2 at `t₀ ≈ δ₀T`: if at `t₀` the `d`-th singular value on every piece is at
most `e^{−c_*at₀}`, then at `T` the source bounds hold on `ran P_S + ℂe_x` for every `x` with
regularizer `e^{−c_{**}aT}`. The constants `S_j` do not depend on `c_*, c_{**}, a, M`. -/
def SourceRestartStmt (gp : GuardPar) (aH D CX K0 K60 K120 : ℝ) : Prop :=
  ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧ ∀ m₀ k : ℕ, 32 ≤ m₀ → 2 * m₀ + 200 < k →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Sf : ℕ → ℝ, Monotone Sf ∧ (∀ j, 1 ≤ Sf j) ∧ (∀ j ≤ (30 : ℕ), Sf j = Slo j) ∧
    ∀ (κm κp : ℝ) (sc : Schedule) (Amin : ℝ), 0 < κm → κm ≤ κp → sc.Valid δ Amin → sc.k = k →
    ∃ a1 : ℝ, 0 < a1 ∧ ∀ cs : ℝ, 0 < cs → cs ≤ 1 →
    ∃ cs' η Ca cvol : ℝ, 0 < cs' ∧ 10 * cs' ≤ cs ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' j0 jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A A0 : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
      (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ D cvol Ng N0 AF r τ j' Gs A →
      ScaleOK r j' jT a η Ca 1 → (M : ℝ) * a ≤ a1 → j' ≤ j0 → j0 ≤ jT →
      δ₀ / 2 * r.t jT ≤ r.t j0 → r.t j0 ≤ δ₀ * r.t jT → (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
      (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) → A0 ⊆ A →
      MeasurableSet[gridPast (r.k₀ + j0)] A0 →
      (∀ ω ∈ A0, j0 < τ ω ∧ LogCapLe (r.dat ω j0) (η * a * r.t jT) ∧
        ∀ c, SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0)))) →
      CondFail l (gridMeasure P) A0 {ω | jT < τ ω ∧ ¬ ∀ x, SourceBoundOn (r.dat ω jT)
        (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
        (Real.exp (-(cs' * a * r.t jT))) m₀ Sf} D

/-- The restart of §30.2 at `t₀ ≈ δ₀T`: if at `t₀` the `d`-th singular value on every piece is at
most `e^{−c_*at₀}`, then at `T` the source bounds hold on `ran P_S + ℂe_x` for every `x` with
regularizer `e^{−c_{**}aT}`. The constants `S_j` do not depend on `c_*, c_{**}, a, M`. -/
def SourceRestartStmt' (q aH D KV K0 K60 K120 : ℝ) : Prop :=
  ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧ ∀ (J : ℝ) (m₀ k : ℕ), 1 ≤ J → 32 ≤ m₀ → 2 * m₀ + 200 < k →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Sf : ℕ → ℝ, Monotone Sf ∧ (∀ j, 1 ≤ Sf j) ∧ (∀ j ≤ (30 : ℕ), Sf j = Slo j) ∧
    ∀ gp : GuardPar, gp.q = q → gp.KV = KV → gp.J = J → 1 ≤ gp.Ac → ∀ CX : ℝ, 0 < CX →
    ∀ (κm κp : ℝ) (sc : Schedule) (Amin : ℝ), 0 < κm → κm ≤ κp → sc.Valid δ Amin → sc.k = k →
    ∃ a1 : ℝ, 0 < a1 ∧ ∀ cs : ℝ, 0 < cs → cs ≤ 1 →
    ∃ cs' η Ca cvol : ℝ, 0 < cs' ∧ 10 * cs' ≤ cs ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' j0 jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A A0 : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
      (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ D cvol Ng N0 AF r τ j' Gs A →
      ScaleOK r j' jT a η Ca 1 → (M : ℝ) * a ≤ a1 → j' ≤ j0 → j0 ≤ jT →
      δ₀ / 2 * r.t jT ≤ r.t j0 → r.t j0 ≤ δ₀ * r.t jT → (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
      (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) → A0 ⊆ A →
      MeasurableSet[gridPast (r.k₀ + j0)] A0 →
      (∀ ω ∈ A0, j0 < τ ω ∧ LogCapLe (r.dat ω j0) (η * a * r.t jT) ∧
        ∀ c, SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0)))) →
      CondFail l (gridMeasure P) A0 {ω | jT < τ ω ∧ ¬ ∀ x, SourceBoundOn (r.dat ω jT)
        (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
        (Real.exp (-(cs' * a * r.t jT))) m₀ Sf} D

set_option maxHeartbeats 1000000 in
-- one proof: the events of the restart and of the discarded vectors share the run and the constants
/-- The restart of §30.2. -/
theorem source_restart' (hD : DiscardStmt) :
    ∀ (q aH D KV K0 K60 K120 : ℝ), 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      SourceRestartStmt' q aH D KV K0 K60 K120 := by
  intro q aH D KV K0 K60 K120 hq hD0
  obtain ⟨Slo, hSlo, HR⟩ := restart_sources'' q KV ⟨hq.1, by linarith [hq.2]⟩ aH (D + 4)
    (by linarith) K0 K60 K120
  refine ⟨fun j => 3 * Slo j, fun j => by linarith [hSlo j], fun J m₀ k hJ hm₀ hk => ?_⟩
  obtain ⟨Cκ, hCκ, HR⟩ := HR J m₀ k hm₀ hk
  set δ₀ : ℝ := 1 / (400 * (Cκ + 1)) with hδ₀
  have hδ0 : 0 < δ₀ := by positivity
  have hδC : (Cκ + 1) * δ₀ = 1 / 400 := by
    rw [hδ₀]
    field_simp
  have hδ1 : δ₀ ≤ 1 / 400 := by nlinarith
  refine ⟨δ₀, hδ0, by linarith, fun δ Ck hδ hδle => ?_⟩
  obtain ⟨Sf, hSm, hS1, hSl, HR⟩ := HR δ Ck hδ hδle
  refine ⟨fun j => 3 * Sf j, fun i j hij => by
    have := hSm hij
    dsimp only
    linarith, fun j => by linarith [hS1 j], fun j hj => by
    dsimp only
    rw [hSl j hj], fun gp e1 e2 e3 hAc CX hCX κm κp sc Amin hκm hκp hv hkk => ?_⟩
  replace HR := HR gp e1 e2 e3 (CX + CX ^ 2) (by positivity)
  have hgp' : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac :=
    ⟨by rw [e1]; exact hq.1, by rw [e1]; linarith [hq.2], by rw [e3]; exact hJ, hAc⟩
  clear e1 e2 e3 hq hJ
  obtain ⟨h₀, Cd, cvd, hh₀, hCd, hcvd, AFd, HD⟩ := hD gp aH (D + 4) hgp' (by linarith)
  obtain ⟨a0, cvr, ha0, hcvr, AFr, HR⟩ := HR κm κp hκm hκp sc Amin hv hkk
  refine ⟨a0 / 2, by positivity, fun cs hcs hcs1 => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = cs * δ₀ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 / 400 := by rw [hσ]; nlinarith
  obtain ⟨cs', hcs'⟩ : ∃ c, c = min (σ / 16) (1 / 1600) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (min (σ / 32) (δ₀ / 4)) (1 / 1600) := ⟨_, rfl⟩
  obtain ⟨Ca, hCa⟩ : ∃ C, C = 1 + 1600 * (1 + Cκ) + 8 * |Real.log h₀| / σ + 8 * Cd / σ +
    Cd * (8 / σ) ^ 2 + 32 / σ := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ c, c = min (min (min cvr cvd) (min (1 / 2) (a0 / 6))) (1 / (4 * CX ^ 2)) :=
    ⟨_, rfl⟩
  have hcs'0 : 0 < cs' := by rw [hcs']; positivity
  have hcsa : cs' ≤ σ / 16 := by rw [hcs']; exact min_le_left _ _
  have hcsb : cs' ≤ 1 / 1600 := by rw [hcs']; exact min_le_right _ _
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηa : η ≤ σ / 32 := by rw [hη]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ δ₀ / 4 := by rw [hη]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ 1 / 1600 := by rw [hη]; exact min_le_right _ _
  have hp1 : 0 ≤ 8 * |Real.log h₀| / σ := by positivity
  have hp2 : 0 ≤ 8 * Cd / σ := by positivity
  have hp3 : 0 ≤ Cd * (8 / σ) ^ 2 := by positivity
  have hp4 : 0 ≤ 32 / σ := by positivity
  have hCa1 : 1 ≤ Ca := by rw [hCa]; linarith
  have hcv0 : 0 < cv := by rw [hcv]; positivity
  have hcva : cv ≤ cvr := by
    rw [hcv]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcvb : cv ≤ cvd := by
    rw [hcv]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcvc : cv ≤ 1 / 2 := by
    rw [hcv]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcvd' : cv ≤ a0 / 6 := by
    rw [hcv]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcve : cv ≤ 1 / (4 * CX ^ 2) := by rw [hcv]; exact min_le_right _ _
  refine ⟨cs', η, Ca, cv, hcs'0, ?_, hη0, hCa1, hcv0, max (max AFr AFd) (D + 2), fun AF hAF => ?_⟩
  · have : σ ≤ cs * 1 := by rw [hσ]; exact mul_le_mul_of_nonneg_left (by linarith) hcs.le
    linarith
  obtain ⟨N1, HR⟩ := HR AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N2, HD⟩ := HD AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF))
  have hAFD : D + 2 ≤ AF := (le_max_right _ _).trans hAF
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' j0 jT Gs A A0 a M Sc hRI hSc hMa hj'0 hj0T ht0 ht0' hSm' hCl hA0
    hA0m hA0ev
  classical
  obtain ⟨hRH, hvol, hτ, hal, hlog203, hAm, hent, hstop⟩ := hRI
  obtain ⟨hjj, haγ, ha1', haT2, hsr⟩ := hSc
  -- the scalars of the run
  have hγ : 0 < r.γ := hRH.2.2.2.2.1.1
  have hγ1 : r.γ ≤ 1 := hRH.2.2.2.2.1.2.1
  have hV4 := vol_four hγ hRH.2.2.2.2.1.2.2.1 hvol hcvc
  obtain ⟨T, hT⟩ : ∃ T, T = r.t jT := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t, t = r.t j0 := ⟨_, rfl⟩
  rw [← hT] at haT2 hsr ht0 ht0'
  rw [← ht₀] at ht0 ht0'
  simp only [← hT, ← ht₀] at hCl hA0ev ⊢
  have hTp : T ≤ pVol l := by
    rw [hT]
    exact (i9_time_le_end _ _).trans hRH.2.2.2.2.2.2
  have hlogV : 1 ≤ Real.log ((l : ℝ) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hpV : pVol l = 1 + Real.log ((l : ℝ) ^ 2) := rfl
  have hγcv : r.γ ≤ cv := by
    rw [le_div_iff₀ hγ] at hvol
    have : 1 * r.γ ≤ pVol l * r.γ := mul_le_mul_of_nonneg_right (by linarith) hγ.le
    linarith
  have hsγ : 0 < Real.sqrt r.γ := Real.sqrt_pos.2 hγ
  have hapos : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hsγ) haγ
  have hTnn : 0 ≤ T := by rw [hT]; exact chain_time_nonneg _ _
  have ht₀nn : 0 ≤ t₀ := by rw [ht₀]; exact chain_time_nonneg _ _
  have haT : Ca ≤ a * T := haT2.trans (by nlinarith [mul_nonneg hapos.le hTnn])
  have haTT : a * T ≤ T := mul_le_of_le_one_left hTnn ha1'
  have hCaT : Ca ≤ T := haT.trans haTT
  have haT0 : 0 ≤ a * T := mul_nonneg hapos.le hTnn
  obtain ⟨u, hu⟩ : ∃ u, u = σ * (a * T) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = cs * a * t₀ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = η * a * T := ⟨_, rfl⟩
  have huC : σ * Ca ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_left haT hσ0.le
  have hu32 : 32 ≤ u := by
    refine le_trans ?_ huC
    have h1 : σ * (32 / σ) = 32 := mul_div_cancel₀ _ hσ0.ne'
    have h2 : σ * (32 / σ) ≤ σ * Ca := mul_le_mul_of_nonneg_left (by rw [hCa]; linarith) hσ0.le
    linarith
  have huh : 8 * |Real.log h₀| ≤ u := by
    refine le_trans ?_ huC
    have h1 : σ * (8 * |Real.log h₀| / σ) = 8 * |Real.log h₀| := mul_div_cancel₀ _ hσ0.ne'
    have h2 : σ * (8 * |Real.log h₀| / σ) ≤ σ * Ca :=
      mul_le_mul_of_nonneg_left (by rw [hCa]; linarith) hσ0.le
    linarith
  have hw2 : u / 2 ≤ w := by
    have h1 := mul_le_mul_of_nonneg_left ht0 (mul_nonneg hcs.le hapos.le)
    rw [hu, hw, hσ]
    linarith
  have hw0 : 0 ≤ w := by linarith
  have he0 : 0 ≤ e := by rw [he, mul_assoc]; exact mul_nonneg hη0.le haT0
  have heu : e ≤ u / 32 := by
    have h1 := mul_le_mul_of_nonneg_right hηa haT0
    rw [he, hu]
    linarith
  have heT : e ≤ T / 1600 := by
    have h1 := mul_le_mul_of_nonneg_right hηc haT0
    rw [he]
    linarith
  have hcu : cs' * a * T ≤ u / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hcsa haT0
    rw [hu]
    linarith
  have hcT : cs' * a * T ≤ T / 1600 := by
    have h1 := mul_le_mul_of_nonneg_right hcsb haT0
    linarith
  have hTC : 1600 * (1 + Cκ) ≤ T := le_trans (by rw [hCa]; linarith) hCaT
  have htC : (Cκ + 1) * t₀ ≤ T / 400 := by
    have h1 := mul_le_mul_of_nonneg_left ht0' (show 0 ≤ Cκ + 1 by linarith)
    have h2 : (Cκ + 1) * (δ₀ * T) = 1 / 400 * T := by rw [← mul_assoc, hδC]
    linarith
  have ht0T : t₀ ≤ T / 400 := by
    have := mul_le_mul_of_nonneg_right hδ1 hTnn
    linarith
  obtain ⟨R2, R5, R6⟩ := sources_rows (γ := r.γ) hh₀ hu32 huh hw2 heu hcu heT hcT hTC hCκ htC ht₀nn
    hγ hγ1
  have he2t : e ≤ 2 * t₀ := by
    have h1 : e ≤ δ₀ / 4 * T := by
      rw [he, mul_assoc]
      exact mul_le_mul hηb haTT haT0 (by positivity)
    have h2 : 0 ≤ δ₀ * T := mul_nonneg hδ0.le hTnn
    linarith
  -- the retained spaces
  set RG : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun ω =>
    Rmat (r.dat ω j0) * (r.dat ω j0).G with hRG
  have hRGm : Measurable[gridPast (r.k₀ + j0)] RG := (sources_dat_meas hRH j0).2.2
  choose PU hPUm hPU using fun U : Finset (Site l) => resp_split l U (Real.exp (-w))
    (Real.exp_pos _).le
  set Pr : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ := fun ω =>
    ∑ c, PU (Sc c ω) (RG ω) with hPrd
  set Sg : GridSpace (Site l) n Ωs → Finset (Site l) := fun ω =>
    Finset.univ.biUnion fun c => Sc c ω with hSg
  have hScm : ∀ c U, MeasurableSet[gridPast (r.k₀ + j0)] {ω | Sc c ω = U} := fun c U =>
    gridPast_mono (by omega) _ (hSm' c U)
  have hPrm : ∀ x z, Measurable[gridPast (r.k₀ + j0)] fun ω => Pr ω x z := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j0)
    intro x z
    have h1 : ∀ c, Measurable fun ω => PU (Sc c ω) (RG ω) x z := fun c =>
      sources_meas_fin (f := fun U ω => PU U (RG ω) x z) (hScm c) fun U =>
        ((hPUm U).comp hRGm).eval_matrix
    have h2 : (fun ω => Pr ω x z) = fun ω => ∑ c, PU (Sc c ω) (RG ω) x z := by
      funext ω
      rw [hPrd]
      exact Matrix.sum_apply _ _ _ _
    rw [h2]
    exact Finset.measurable_sum _ fun c _ => h1 c
  have hdvm : ∀ y x, Measurable[gridPast (r.k₀ + j0)] fun ω => discVec (Sg ω) (Pr ω) y x := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j0)
    intro y x
    have h1 : MeasurableSet {ω | x = y ∧ y ∈ Sg ω} := by
      have h2 : {ω | x = y ∧ y ∈ Sg ω} = {ω | x = y} ∩ ⋃ c, ⋃ U : Finset (Site l),
          ({ω | y ∈ U} ∩ {ω | Sc c ω = U}) := by
        ext ω
        simp [hSg]
      rw [h2]
      exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun c => MeasurableSet.iUnion
        fun U => (MeasurableSet.const _).inter (hScm c U))
    exact (Measurable.ite h1 measurable_const measurable_const).sub (hPrm x y)
  have hproj : ∀ ω, ω ∈ A0 → IsProjOn (Sg ω) (Pr ω) ∧ ∀ c, ∀ y ∈ Sc c ω,
      discVec (Sg ω) (Pr ω) y = discVec (Sc c ω) (PU (Sc c ω) (RG ω)) y := fun ω hω =>
    sources_pieces (hCl ω (hA0 hω)).2.1 fun c => (hPU (Sc c ω) (RG ω)).1
  have hstate : ∀ ω j, j < τ ω → StatePt (respHam' (r.H0 ω) (r.st ω j).2) r.E (r.dat ω j) :=
    fun ω j hj => sources_state hRH hal hj
  have hreal : ∀ ω ∈ A0, ∀ x z, (((RG ω)ᴴ * RG ω) x z).im = 0 := fun ω hω =>
    (sources_imForm (hstate ω j0 (hA0ev ω hω).1)).1
  have hRq0 : ∀ ω ∈ A0, ∀ y, Rq (r.dat ω j0) (realVec (discVec (Sg ω) (Pr ω) y)) ≤
      Real.exp (-w) ^ 2 := by
    intro ω hω y
    by_cases hy : y ∈ Sg ω
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hy
      rw [(hproj ω hω).2 c y hc]
      exact ((hPU (Sc c ω) (RG ω)).2 (hreal ω hω)).1 y
    · rw [(sources_disc (hproj ω hω).1 y).2.2 hy]
      have h0 : realVec (0 : Site l → ℝ) = 0 := by
        funext x
        simp [realVec]
      rw [h0, Rq, mulVec_zero]
      simp only [l2sq, Pi.zero_apply, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
  -- the size of the patch
  have hK1 : 1 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ]; linarith
  have hcard : ∀ ω ∈ A0, 1 / r.γ * (Sg ω).card ≤ Real.exp e ∧ ((Sg ω).card : ℝ) ≤ Real.exp e := by
    intro ω hω
    have h1 := (hCl ω (hA0 hω)).2.2
    have h2 : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
    have h3 : 1 / r.γ * ((Sg ω).card : ℝ) ≤ Real.exp e := by
      rcases Nat.eq_zero_or_pos (Sg ω).card with h | h
      · rw [h, Nat.cast_zero, mul_zero]
        exact (Real.exp_pos _).le
      · have h4 : (0 : ℝ) < (Sg ω).card := by exact_mod_cast h
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) h4.ne', he]
        linarith
    refine ⟨h3, le_trans ?_ h3⟩
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hK1
  -- the dimension
  have hrank : ∀ ω ∈ A0, ∀ y z, ((splitMat (Sg ω) (Pr ω) y z).rank : ℝ) + 1 ≤ a0 / r.γ := by
    intro ω hω y z
    have h1 : (Pr ω).rank ≤ M * (⌊a / r.γ⌋₊ - 1) := sources_rank_sum _ fun c =>
      ((hPU (Sc c ω) (RG ω)).2 (hreal ω hω)).2 _ (by
        have h := (hA0ev ω hω).2.2 c
        rw [← hw] at h
        exact h)
    have h2 := (sources_rank_split (Sg ω) (Pr ω) y z).trans (Nat.add_le_add_right h1 2)
    have h3 : ((splitMat (Sg ω) (Pr ω) y z).rank : ℝ) ≤ M * ((⌊a / r.γ⌋₊ - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast h2
    have h4 : ((⌊a / r.γ⌋₊ - 1 : ℕ) : ℝ) ≤ a / r.γ :=
      le_trans (by exact_mod_cast Nat.sub_le _ _) (Nat.floor_le (by positivity))
    have h5 : (M : ℝ) * ((⌊a / r.γ⌋₊ - 1 : ℕ) : ℝ) ≤ a0 / 2 / r.γ := by
      refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg M)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hMa hγ.le
    have h6 : 3 ≤ a0 / 2 / r.γ := by
      rw [le_div_iff₀ hγ]
      linarith
    have h7 : a0 / r.γ = a0 / 2 / r.γ + a0 / 2 / r.γ := by ring
    linarith
  -- the events
  set Δ : Site l → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun y z ω =>
    if ω ∈ A0 then splitMat (Sg ω) (Pr ω) y z else 0 with hΔ
  set vv : Site l → GridSpace (Site l) n Ωs → Site l → ℝ := fun y ω =>
    if ω ∈ A0 then discVec (Sg ω) (Pr ω) y else 0 with hvv
  have hΔm : ∀ y z, Measurable[gridPast (r.k₀ + j0)] (Δ y z) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j0)
    intro y z
    refine Measurable.ite hA0m ?_ measurable_const
    refine Measurable.of_eval fun x => Measurable.of_eval fun x' => ?_
    simp only [splitMat, Matrix.map_apply, Matrix.add_apply, vecMulVec_apply]
    exact Complex.measurable_ofReal.comp (((hPrm x x').add ((hdvm y x).mul (hdvm y x'))).add
      ((hdvm z x).mul (hdvm z x')))
  have hvvm : ∀ y, Measurable[gridPast (r.k₀ + j0)] (vv y) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j0)
    intro y
    exact Measurable.ite hA0m (measurable_pi_iff.2 fun x => hdvm y x) measurable_const
  obtain ⟨reg₀, hreg₀⟩ : ∃ ρ, ρ = kappaRegL Cκ t₀ (1 / 100) T * r.γ := ⟨_, rfl⟩
  have hreg0 : 0 < reg₀ := by
    rw [hreg₀]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hγ
  set θ := σ * a / 8 with hθ
  have hθT : θ * T = u / 8 := by rw [hθ, hu]; ring
  have hRH4 : ∀ N0' ≤ max N1 N2, RunHyps r gp aH Ng N0' AF (D + 4) := fun N0' h =>
    sources_exponent hRH h (by linarith)
  have htmono : r.t j' ≤ r.t j0 := chain_time_mono r.g (by omega)
  -- the restart at `j0`
  have hEv1 : ∀ q : Site l × Site l × Site l, CondFail l (gridMeasure P) A0 {ω | ∃ j, j0 ≤ j ∧
      j < τ ω ∧ ¬ SourceBoundOn (r.dat ω j) (srcSpace (Δ q.2.1 q.2.2 ω) q.1)
        (kappaRegL Cκ (r.t j0) (1 / 100) (r.t j) * r.γ) m₀ Sf} (D + 4) := by
    intro q
    refine HR l n Ωs P r Ng τ j0 (Real.log (1 / r.γ)) (1 / 100) Gs (Δ q.2.1 q.2.2) q.1 A0
      (hRH4 _ (le_max_left _ _)) (hvol.trans (div_le_div_of_nonneg_right hcva hγ.le)) hτ hal
      (by norm_num) le_rfl (hlog203.trans htmono) le_rfl (hΔm _ _) (fun ω => ?_) hA0m
      (fun ω hω => ⟨(hA0ev ω hω).1, ?_⟩) fun ω j hj hjτ => ?_
    · by_cases hω : ω ∈ A0
      · simp only [hΔ, ite_eq_left hω]
        exact hrank ω hω _ _
      · simp only [hΔ, ite_eq_right hω, Matrix.rank_zero, Nat.cast_zero, zero_add]
        rw [le_div_iff₀ hγ]
        linarith
    · refine sources_env_cap (hstate ω j0 (hA0ev ω hω).1).2.2.2.1.2.2 (hA0ev ω hω).2.1 ?_
      rw [← he, ← ht₀]
      exact he2t
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hstop ω j (hj'0.trans hj) hjτ
      dsimp only at b1 b2 b3 b4 b5 b6 b7
      rw [hkk] at b5
      refine ⟨b1, b2, b3, b4, b5, b6, ?_⟩
      have ht2 : r.t j0 ≤ r.t j := chain_time_mono r.g (by omega)
      have hg : 2 * CX * Real.sqrt r.γ ≤ 1 := by
        have h1 : Real.sqrt r.γ ≤ 1 / (2 * CX) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          have h2 : (1 / (2 * CX)) ^ 2 = 1 / (4 * CX ^ 2) := by
            field_simp
            norm_num
          rw [h2]
          exact hγcv.trans hcve
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have h := sources_env (s := r.t j') (e := r.t j0 - r.t j') (w := r.t j - r.t j0) hCX
        (by linarith) (by linarith) hsγ.le hg
      have e1 : r.t j - r.t j0 + (r.t j0 - r.t j') = r.t j - r.t j' := by ring
      have e2 : r.t j' + (r.t j0 - r.t j') = r.t j0 := by ring
      rw [e1, e2] at h
      exact sources_env_mono b7 h.1 h.2
  -- the discarded vectors
  have hEv2 : ∀ y : Site l, CondFail l (gridMeasure P) A0 {ω | ∃ j, j0 ≤ j ∧ j ≤ jT ∧ j < τ ω ∧
      Real.exp (-(3 / 4 * w)) * Real.exp (θ * r.t jT) < Rq (r.dat ω j) (realVec (vv y ω))}
      (D + 4) := by
    intro y
    refine HD l n Ωs P r Ng τ j0 jT A0 (vv y) (Real.exp (-(3 / 4 * w))) θ
      (hRH4 _ (le_max_right _ _)) (hvol.trans (div_le_div_of_nonneg_right hcvb hγ.le)) hτ hal
      hA0m (hvvm y) hj0T ?_ ?_ ?_ ?_ fun ω hω => ?_
    · have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
      rw [Real.rpow_def_of_pos hV0]
      refine Real.exp_le_exp.2 ?_
      have h1 : w ≤ t₀ := by
        rw [hw]
        refine mul_le_of_le_one_left ht₀nn ?_
        nlinarith
      linarith
    · have h1 : 8 * Cd / σ * Real.sqrt r.γ ≤ a :=
        (mul_le_mul_of_nonneg_right (by rw [hCa]; linarith) hsγ.le).trans haγ
      have h2 := mul_le_mul_of_nonneg_left h1 hσ0.le
      have h3 : σ * (8 * Cd / σ * Real.sqrt r.γ) = 8 * (Cd * Real.sqrt r.γ) := by field_simp
      rw [hθ]
      linarith
    · rw [hθ]
      nlinarith
    · rw [← hT, hθ]
      have h1 : Cd * (8 / σ) ^ 2 ≤ a ^ 2 * T := le_trans (by rw [hCa]; linarith) haT2
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (σ / 8))
      have h3 : (σ / 8) ^ 2 * (Cd * (8 / σ) ^ 2) = Cd := by field_simp
      rw [h3] at h2
      linarith
    · simp only [hvv, ite_eq_left hω]
      obtain ⟨g1, g2, -⟩ := sources_disc (hproj ω hω).1 y
      have hR0 := hRq0 ω hω y
      refine ⟨(hA0ev ω hω).1, g1, hR0.trans ?_, ?_⟩
      · rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      · refine (fourth_init (hstate ω j0 (hA0ev ω hω).1) (hA0ev ω hω).2.1 _ g2).trans ?_
        rw [← he]
        have hRnn : 0 ≤ Rq (r.dat ω j0) (realVec (discVec (Sg ω) (Pr ω) y)) :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hlnn : 0 ≤ l2sq (realVec (discVec (Sg ω) (Pr ω) y)) :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hm : (r.dat ω j0).m = 1 / r.γ := rfl
        rw [hm]
        calc 1 / r.γ * Real.exp (3 * e) * ((Sg ω).card : ℝ) *
              l2sq (realVec (discVec (Sg ω) (Pr ω) y)) *
              Rq (r.dat ω j0) (realVec (discVec (Sg ω) (Pr ω) y))
            = (1 / r.γ * ((Sg ω).card : ℝ)) * Real.exp (3 * e) *
              l2sq (realVec (discVec (Sg ω) (Pr ω) y)) *
              Rq (r.dat ω j0) (realVec (discVec (Sg ω) (Pr ω) y)) := by ring
          _ ≤ Real.exp e * Real.exp (3 * e) * 1 * Real.exp (-w) ^ 2 := by
              have := (hcard ω hω).1
              gcongr
          _ = Real.exp (4 * e) * Real.exp (-w) ^ 2 := by
              rw [mul_one, ← Real.exp_add]
              congr 2
              ring
          _ ≤ _ := R2
  -- the union
  refine sources_union (ι := (Site l × Site l × Site l) ⊕ Site l) (D' := D + 4) (gridMeasure P) A0 _
    (Sum.elim (fun q => {ω | ∃ j, j0 ≤ j ∧
      j < τ ω ∧ ¬ SourceBoundOn (r.dat ω j) (srcSpace (Δ q.2.1 q.2.2 ω) q.1)
        (kappaRegL Cκ (r.t j0) (1 / 100) (r.t j) * r.γ) m₀ Sf})
      fun y => {ω | ∃ j, j0 ≤ j ∧ j ≤ jT ∧ j < τ ω ∧
      Real.exp (-(3 / 4 * w)) * Real.exp (θ * r.t jT) < Rq (r.dat ω j) (realVec (vv y ω))})
    ?_ (fun i => ?_) ?_
  · rintro ω ⟨hω, hτω, hbad⟩
    by_contra hcon
    refine hbad fun x => ?_
    simp only [Set.mem_iUnion, not_exists] at hcon
    have hsrc : ∀ y z, SourceBoundOn (r.dat ω jT) (srcSpace (splitMat (Sg ω) (Pr ω) y z) x) reg₀ m₀
        Sf := fun y z => by
      by_contra hn
      refine hcon (Sum.inl (x, y, z)) ⟨jT, hj0T, hτω, ?_⟩
      simp only [hΔ, ite_eq_left hω]
      rw [← ht₀, ← hT, ← hreg₀]
      exact hn
    have hdis : ∀ y, Rq (r.dat ω jT) (realVec (discVec (Sg ω) (Pr ω) y)) ≤
        Real.exp (-(3 / 4 * w)) * Real.exp (u / 8) := fun y => by
      by_contra hn
      refine hcon (Sum.inr y) ⟨jT, hj0T, le_rfl, hτω, ?_⟩
      simp only [hvv, ite_eq_left hω]
      rw [← hT, hθT]
      exact not_le.1 hn
    have hS1e : 1 ≤ Real.exp e := Real.one_le_exp he0
    rw [← hreg₀] at R6
    have h01 : reg₀ ≤ Real.exp (-(cs' * a * T)) := by
      refine le_trans ?_ R6
      exact le_mul_of_one_le_left hreg0.le (by linarith)
    refine source_lift (hstate ω jT hτω) (hproj ω hω).1 hreg0 h01
      (fun j => zero_le_one.trans (hS1 j)) x hsrc fun y => ?_
    have h1 : bNormSq (r.dat ω jT) reg₀ (realVec (discVec (Sg ω) (Pr ω) y)) ≤
        Real.exp (-(3 / 4 * w)) * Real.exp (u / 8) + reg₀ := by
      rw [bNormSq, (sources_imForm (hstate ω jT hτω)).2]
      exact add_le_add (hdis y) (mul_le_of_le_one_right hreg0.le
        (sources_disc (hproj ω hω).1 y).1)
    have h2 := (hcard ω hω).2
    calc 16 * ((Sg ω).card : ℝ) * bNormSq (r.dat ω jT) reg₀ (realVec (discVec (Sg ω) (Pr ω) y))
        ≤ 16 * Real.exp e * (Real.exp (-(3 / 4 * w)) * Real.exp (u / 8) + reg₀) := by
          have h3 : 0 ≤ Real.exp (-(3 / 4 * w)) * Real.exp (u / 8) + reg₀ := by positivity
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) h3
      _ ≤ _ := by linarith
  · cases i with
    | inl q => exact hEv1 q
    | inr y => exact hEv2 y
  · have hs : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [show Fintype.card (Site l) = l * l by simp [Site, Fintype.card_prod, ZMod.card]]
      push_cast
      ring
    have hc : (Fintype.card ((Site l × Site l × Site l) ⊕ Site l) : ℝ) =
        ((l : ℝ) ^ 2) ^ 3 + (l : ℝ) ^ 2 := by
      rw [Fintype.card_sum, Fintype.card_prod (Site l), Fintype.card_prod (Site l) (Site l)]
      push_cast
      rw [hs]
      ring
    rw [hc]
    exact sources_count hV4

/-- (30.8) [low:E:8] and §30.4 on the grid: outside conditional probability `V^{−D}`, if the
common stop survives through `jT` and the entry logarithms are at most `ηaT` on `[θT, T]`, then on
`ran P_S + ℂe_x`, every `x`, the source bounds through order `m₀` hold with regularizer
`e^{−c_{**}aT}`, and `s_d(R_TG_TP_{S_c}) ≤ e^{−10c_{**}aT}` on every piece. `M` is quantified
after all constants, under `Ma ≤ a₁`. -/
def RespSourcesStmt' (q aH D KV K0 K60 K120 : ℝ) : Prop :=
  ∃ Slo : ℕ → ℝ, (∀ j, 1 ≤ Slo j) ∧ ∀ (J : ℝ) (m₀ k : ℕ), 1 ≤ J → 32 ≤ m₀ → 2 * m₀ + 200 < k →
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ δ Ck : ℝ, 0 < δ → δ ≤ 1 →
    ∃ Sf : ℕ → ℝ, Monotone Sf ∧ (∀ j, 1 ≤ Sf j) ∧ (∀ j ≤ (30 : ℕ), Sf j = Slo j) ∧
    ∀ gp : GuardPar, gp.q = q → gp.KV = KV → gp.J = J → 1 ≤ gp.Ac → ∀ CX : ℝ, 0 < CX →
    ∀ (κm κp : ℝ) (sc : Schedule) (Amin : ℝ), 0 < κm → κm ≤ κp → sc.Valid δ Amin → sc.k = k →
    ∃ a1 cs' η Ca amax cvol : ℝ, 0 < a1 ∧ 0 < cs' ∧ cs' ≤ 1 ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧
      amax ≤ 1 ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
      (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ D cvol Ng N0 AF r τ j' Gs A →
      ScaleOK r j' jT a η Ca amax → (M : ℝ) * a ≤ a1 → (M : ℝ) ≤ (l : ℝ) ^ 2 →
      (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
      (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ CapOn r ω jT θ (η * a * r.t jT) ∧
        ¬ ((∀ x, SourceBoundOn (r.dat ω jT)
            (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
            (Real.exp (-(cs' * a * r.t jT))) m₀ Sf) ∧
          ∀ c, SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊
            (Real.exp (-(10 * cs' * a * r.t jT))))} D

/-- A grid step is at most the mesh. -/
theorem step_le_mesh {n : ℕ} (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  by_cases h : k < n
  · have h1 : gridTime g (k + 1) - gridTime g k =
        g.time (⟨k, h⟩ : Fin n).succ - g.time (⟨k, h⟩ : Fin n).castSucc := by
      unfold gridTime
      congr 2
      · exact Fin.ext (by simp; omega)
      · exact Fin.ext (by simp; omega)
    rw [h1]
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove ⟨k, h⟩
  · have h1 : gridTime g (k + 1) = gridTime g k := by
      unfold gridTime
      congr 1
      exact Fin.ext (by simp; omega)
    rw [h1, sub_self]
    exact Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ k))

/-- A node with time in `[δ₀T/2, δ₀T]`. -/
theorem node_exists {n : ℕ} (g : GridNodes n) (k₀ j' jT : ℕ) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hδ1 : δ₀ ≤ 1 / 2) (hj : j' ≤ jT) (hmesh : g.mesh ≤ 1)
    (hT : 2 / δ₀ ≤ gridTime g (k₀ + jT))
    (hj' : gridTime g (k₀ + j') ≤ δ₀ * gridTime g (k₀ + jT)) :
    ∃ j0, j' ≤ j0 ∧ j0 ≤ jT ∧ δ₀ / 2 * gridTime g (k₀ + jT) ≤ gridTime g (k₀ + j0) ∧
      gridTime g (k₀ + j0) ≤ δ₀ * gridTime g (k₀ + jT) := by
  classical
  set T := gridTime g (k₀ + jT) with hTd
  have hT2 : 2 ≤ δ₀ * T := by rwa [div_le_iff₀ hδ, mul_comm] at hT
  have hT0 : 0 < T := (mul_pos_iff_of_pos_left hδ).1 (by linarith)
  let Q : ℕ → Prop := fun j => gridTime g (k₀ + j) ≤ δ₀ * T
  have hQ : Q (Nat.findGreatest Q jT) := Nat.findGreatest_spec hj hj'
  have hle := Nat.findGreatest_le (P := Q) jT
  refine ⟨Nat.findGreatest Q jT, Nat.le_findGreatest hj hj', hle, ?_, hQ⟩
  have hne : Nat.findGreatest Q jT ≠ jT := fun h => by
    rw [h] at hQ
    change T ≤ δ₀ * T at hQ
    nlinarith
  have hnot : ¬ Q (Nat.findGreatest Q jT + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
  change ¬ gridTime g (k₀ + (Nat.findGreatest Q jT + 1)) ≤ δ₀ * T at hnot
  have hs := step_le_mesh g (k₀ + Nat.findGreatest Q jT)
  rw [add_assoc] at hs
  linarith

set_option maxHeartbeats 1000000 in
-- one proof: the events at `t₀` and at `T` share the run and the constants
/-- The step from the restart of §30.2 to (30.8) [low:E:8] at one guard, one `C_X`, one order and
one schedule: S1 at `t₀` and at `T` and the restart at threshold `δ₀` give the source bounds with
the entry logarithms controlled on `[δ₀T/4, T]`. -/
private theorem sources_of_restart
    (h1 : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D)
    (gp : GuardPar) (aH D CX K0 K60 K120 : ℝ)
    (hgp : 0 < gp.q ∧ gp.q ≤ 1 / 8 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (hD : 0 < D) (hCX : 0 < CX) (m₀ k : ℕ)
    (hm₀ : 32 ≤ m₀) (hk : 2 * m₀ + 200 < k) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2)
    (δ Ck : ℝ) (hδ1 : δ ≤ 1) (Sf : ℕ → ℝ) (κm κp : ℝ) (sc : Schedule) (Amin : ℝ) (hκm : 0 < κm)
    (hκp : κm ≤ κp) (hv : sc.Valid δ Amin) (hkk : sc.k = k)
    (H2 : ∃ a1 : ℝ, 0 < a1 ∧ ∀ cs : ℝ, 0 < cs → cs ≤ 1 →
      ∃ cs' η Ca cvol : ℝ, 0 < cs' ∧ 10 * cs' ≤ cs ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < cvol ∧
      ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
        (τ : GridSpace (Site l) n Ωs → ℕ) (j' j0 jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
        (A A0 : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
        (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
        RunInput ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ (D + 2) cvol Ng N0 AF r τ j'
          Gs A →
        ScaleOK r j' jT a η Ca 1 → (M : ℝ) * a ≤ a1 → j' ≤ j0 → j0 ≤ jT →
        δ₀ / 2 * r.t jT ≤ r.t j0 → r.t j0 ≤ δ₀ * r.t jT → (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
        (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) → A0 ⊆ A →
        MeasurableSet[gridPast (r.k₀ + j0)] A0 →
        (∀ ω ∈ A0, j0 < τ ω ∧ LogCapLe (r.dat ω j0) (η * a * r.t jT) ∧
          ∀ c, SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0)))) →
        CondFail l (gridMeasure P) A0 {ω | jT < τ ω ∧ ¬ ∀ x, SourceBoundOn (r.dat ω jT)
          (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
          (Real.exp (-(cs' * a * r.t jT))) m₀ Sf} (D + 2)) :
    ∃ a1 cs' η Ca amax cvol : ℝ, 0 < a1 ∧ 0 < cs' ∧ cs' ≤ 1 ∧ 0 < η ∧ 1 ≤ Ca ∧ 0 < amax ∧
      amax ≤ 1 ∧ 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' jT : ℕ) (Gs : ℕ → Spatial.CellGrid l)
      (A : Set (GridSpace (Site l) n Ωs)) (a : ℝ) (M : ℕ)
      (Sc : Fin M → GridSpace (Site l) n Ωs → Finset (Site l)),
      RunInput ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ D cvol Ng N0 AF r τ j' Gs A →
      ScaleOK r j' jT a η Ca amax → (M : ℝ) * a ≤ a1 → (M : ℝ) ≤ (l : ℝ) ^ 2 →
      (∀ c, SetMeas (r.k₀ + j') (Sc c)) →
      (∀ ω ∈ A, ClusterOK r.γ (r.t jT) a η fun c => Sc c ω) →
      CondFail l (gridMeasure P) A {ω | jT < τ ω ∧ CapOn r ω jT (δ₀ / 4) (η * a * r.t jT) ∧
        ¬ ((∀ x, SourceBoundOn (r.dat ω jT)
            (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
            (Real.exp (-(cs' * a * r.t jT))) m₀ Sf) ∧
          ∀ c, SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊
            (Real.exp (-(10 * cs' * a * r.t jT))))} D := by
  obtain ⟨a1, ha1, H2⟩ := H2
  set p : RespPar := ⟨gp, aH, CX, K0, K60, K120, κm, κp, sc, δ, Amin, Ck⟩ with hp
  have hpOK : p.OK := ⟨hgp, hCX, hκm, hκp, hv, hδ1, by change 264 < sc.k; omega⟩
  obtain ⟨cs, η₁, Ca₁, amax, cv₁, hcs, hcs1, hη₁, hCa₁, ham, ham1, hcv₁, AF1, H1⟩ :=
    h1 p (D + 2) hpOK (by linarith)
  obtain ⟨cs', η₂, Ca₂, cv₂, hcs', hcs10, hη₂, hCa₂, hcv₂, AF2, H2⟩ := H2 cs hcs hcs1
  refine ⟨a1, cs', min (min (η₁ * δ₀ / 2) η₂) (δ₀ / 4), max (max (2 * Ca₁ / δ₀) Ca₂) (2 / δ₀),
    amax, min (min cv₁ cv₂) (1 / 2), ha1, hcs', by linarith, by positivity,
    hCa₂.trans ((le_max_right _ _).trans (le_max_left _ _)), ham, ham1, by positivity,
    max (max AF1 AF2) D, fun AF hAF => ?_⟩
  obtain ⟨N1, H1⟩ := H1 AF ((le_max_left _ _).trans ((le_max_left _ _).trans hAF))
  obtain ⟨N2, H2⟩ := H2 AF ((le_max_right _ _).trans ((le_max_left _ _).trans hAF))
  have hAFD : D ≤ AF := (le_max_right _ _).trans hAF
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' jT Gs A a M Sc hRI hSc hMa hMV hSm hCl
  classical
  obtain ⟨hjj, haγ, haM, haT, hsr⟩ := hSc
  set η := min (min (η₁ * δ₀ / 2) η₂) (δ₀ / 4) with hη
  have hηa : η ≤ η₁ * δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ δ₀ / 4 := min_le_right _ _
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ η₁ := by nlinarith
  have hγ : 0 < r.γ := hRI.1.2.2.2.2.1.1
  have hV4 := vol_four hγ hRI.1.2.2.2.2.1.2.2.1 hRI.2.1 (min_le_right _ _)
  have hNg1 : 1 ≤ Ng := by linarith [hRI.1.2.2.2.2.1.2.2.2.2.1]
  have hmesh : r.g.mesh ≤ 1 :=
    hRI.1.2.2.2.2.1.2.2.2.2.2.1.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  set T := r.t jT with hTdef
  have hsγ : 0 < Real.sqrt r.γ := Real.sqrt_pos.2 hγ
  have hCa₂' : Ca₂ ≤ max (max (2 * Ca₁ / δ₀) Ca₂) (2 / δ₀) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hCa₁' : 2 * Ca₁ / δ₀ ≤ max (max (2 * Ca₁ / δ₀) Ca₂) (2 / δ₀) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hCa₃' : 2 / δ₀ ≤ max (max (2 * Ca₁ / δ₀) Ca₂) (2 / δ₀) := le_max_right _ _
  have hCa1le : Ca₁ ≤ 2 * Ca₁ / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hsγ) haγ
  have ha1' : a ≤ 1 := haM.trans ham1
  have hT0 : 0 ≤ T := chain_time_nonneg _ _
  have haaT : a ^ 2 * T ≤ T := by
    have : a ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hT0 this
  have hT2 : 2 / δ₀ ≤ T := hCa₃'.trans (haT.trans haaT)
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT2
  obtain ⟨j0, hj'0, hj0T, ht0, ht0'⟩ := node_exists r.g r.k₀ j' jT hδ₀ hδ₀1 hjj hmesh hT2
    (hsr.trans (mul_le_mul_of_nonneg_right (by linarith) hT0))
  change δ₀ / 2 * T ≤ r.t j0 at ht0
  change r.t j0 ≤ δ₀ * T at ht0'
  have hηT0 : η * T ≤ η₁ * r.t j0 := by
    have e1 := mul_le_mul_of_nonneg_right hηa hT0
    have e2 := mul_le_mul_of_nonneg_left ht0 hη₁.le
    nlinarith
  have hηaT0 : η * a * T ≤ η₁ * a * r.t j0 := by
    have := mul_le_mul_of_nonneg_left hηT0 ha0.le
    nlinarith
  have hηaT : η * a * T ≤ η₁ * a * T := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hη1 (by positivity)
  have hηaT2 : η * a * T ≤ η₂ * a * T := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hηb (by positivity)
  have hAm := hRI.2.2.2.2.2.1
  have hmx : max (D + 2 + 2) (AF + 4) ≤ max (D + 2) (AF + 4) := by
    rw [max_eq_right (by linarith)]
    exact le_max_right _ _
  have hRI1 : RunInput p (D + 2) cv₁ Ng N1 AF r τ j' Gs A :=
    hRI.mono subset_rfl hAm (le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _)) hmx
  have hRI2 : RunInput p (D + 2) cv₂ Ng N2 AF r τ j' Gs A :=
    hRI.mono subset_rfl hAm (le_max_right _ _) ((min_le_left _ _).trans (min_le_right _ _)) hmx
  have hcapmono : ∀ {d : RespData l} {s t : ℝ}, LogCapLe d s → s ≤ t → LogCapLe d t :=
    fun h hst x x' z => (h x x' z).trans (Real.exp_le_exp.2 hst)
  -- the patch conditions of each piece
  have hPatch : ∀ c, ∀ ω ∈ A, ∀ t, η * T ≤ η₁ * t → η * a * T ≤ η₁ * a * t →
      PatchOK r.γ t a η₁ (Sc c ω) := fun c ω hω t e1 e2 => by
    obtain ⟨q1, -, q3⟩ := hCl ω hω
    refine ⟨fun x hx z hz => (q1 c x hx z hz).trans e1, ?_⟩
    have hcard : Real.log ((Sc c ω).card : ℝ) ≤
        Real.log ((Finset.univ.biUnion fun c => Sc c ω).card : ℝ) := by
      rcases Nat.eq_zero_or_pos (Sc c ω).card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · refine Real.log_le_log (by exact_mod_cast h) ?_
        exact_mod_cast Finset.card_le_card
          (Finset.subset_biUnion_of_mem (fun c => Sc c ω) (Finset.mem_univ c))
    have := Real.log_natCast_nonneg M
    linarith
  -- S1 at `T` and at `t₀`
  have B1 := fun c => H1 l n Ωs P r Ng τ j' jT Gs A a (Sc c) hRI1
    ⟨hjj, (mul_le_mul_of_nonneg_right (hCa1le.trans hCa₁') hsγ.le).trans haγ, haM,
      (hCa1le.trans hCa₁').trans haT, hsr.trans (mul_le_mul_of_nonneg_right hη1 hT0)⟩ (hSm c)
    (fun ω hω => hPatch c ω hω T (mul_le_mul_of_nonneg_right hη1 hT0) hηaT)
  have B2 := fun c => H1 l n Ωs P r Ng τ j' j0 Gs A a (Sc c) hRI1
    ⟨hj'0, (mul_le_mul_of_nonneg_right (hCa1le.trans hCa₁') hsγ.le).trans haγ, haM, by
      have e1 : 2 * Ca₁ / δ₀ ≤ a ^ 2 * T := hCa₁'.trans haT
      rw [div_le_iff₀ hδ₀] at e1
      have e2 := mul_le_mul_of_nonneg_left ht0 (sq_nonneg a)
      nlinarith, hsr.trans hηT0⟩ (hSm c)
    (fun ω hω => hPatch c ω hω (r.t j0) hηT0 hηaT0)
  -- the event at `t₀`
  set A0 : Set (GridSpace (Site l) n Ωs) := A ∩ {ω | j0 < τ ω} ∩
    {ω | LogCapLe (r.dat ω j0) (η₂ * a * T)} ∩
    ⋂ c, {ω | SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0)))} with hA0
  have hmono : gridPast (ι := Site l) (Ωs := Ωs) (r.k₀ + j') ≤ gridPast (r.k₀ + j0) :=
    gridPast_mono (by omega)
  have hq : 0 < gp.q ∧ gp.q < 1 := ⟨hgp.1, by linarith [hgp.2.1]⟩
  have hSm0 : ∀ c, SetMeas (r.k₀ + j0) (Sc c) := fun c U => hmono _ (hSm c U)
  have hA0m : MeasurableSet[gridPast (r.k₀ + j0)] A0 := by
    have m1 : MeasurableSet[gridPast (r.k₀ + j0)] {ω | j0 < τ ω} := by
      have := (hRI.2.2.1.1 j0).compl
      convert this using 1
      ext ω
      simp
    have m2 : MeasurableSet[gridPast (r.k₀ + j0)] {ω | LogCapLe (r.dat ω j0) (η₂ * a * T)} :=
      (resp_adapted hRI.1 hq j0 (S := fun _ => ∅) (fun U => MeasurableSet.const _) 1 0 _).2
    exact ((((hmono _ hAm).inter m1).inter m2).inter
      (MeasurableSet.iInter fun c => (resp_adapted hRI.1 hq j0 (hSm0 c) _ _ 0).1))
  have B3 := H2 l n Ωs P r Ng τ j' j0 jT Gs A A0 a M Sc hRI2
    ⟨hjj, (mul_le_mul_of_nonneg_right hCa₂' hsγ.le).trans haγ, ha1', hCa₂'.trans haT,
      hsr.trans (mul_le_mul_of_nonneg_right hηb hT0)⟩ hMa hj'0 hj0T ht0 ht0' hSm
    (fun ω hω => ⟨fun c x hx z hz => ((hCl ω hω).1 c x hx z hz).trans
      (mul_le_mul_of_nonneg_right hηb hT0), (hCl ω hω).2.1, (hCl ω hω).2.2.trans hηaT2⟩)
    (fun ω hω => hω.1.1.1) hA0m
    (fun ω hω => ⟨hω.1.1.2, hω.1.2, fun c => Set.mem_iInter.1 hω.2 c⟩)
  -- the inclusion of the bad event
  have hsub : A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (δ₀ / 4) (η * a * T) ∧
        ¬ ((∀ x, SourceBoundOn (r.dat ω jT)
            (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
            (Real.exp (-(cs' * a * T))) m₀ Sf) ∧
          ∀ c, SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(10 * cs' * a * T))))} ⊆
      (⋃ c, A ∩ {ω | jT < τ ω ∧ CapOn r ω jT (1 / 2) (η₁ * a * T) ∧
          ¬ SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * T)))}) ∪
        (⋃ c, A ∩ {ω | j0 < τ ω ∧ CapOn r ω j0 (1 / 2) (η₁ * a * r.t j0) ∧
          ¬ SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0)))}) ∪
        (A0 ∩ {ω | jT < τ ω ∧ ¬ ∀ x, SourceBoundOn (r.dat ω jT)
          (srcSpace (projOn (Finset.univ.biUnion fun c => Sc c ω)) x)
          (Real.exp (-(cs' * a * T))) m₀ Sf}) := by
    rintro ω ⟨hω, hτω, hcap, hbad⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    have hj0τ : j0 < τ ω := lt_of_le_of_lt hj0T hτω
    have hcapT : CapOn r ω jT (1 / 2) (η₁ * a * T) := fun j hj hθ =>
      hcapmono (hcap j hj (by
        refine le_trans ?_ hθ
        exact mul_le_mul_of_nonneg_right (by linarith) hT0)) hηaT
    have hcap0 : CapOn r ω j0 (1 / 2) (η₁ * a * r.t j0) := fun j hj hθ =>
      hcapmono (hcap j (hj.trans hj0T) (by
        refine le_trans ?_ hθ
        linarith)) hηaT0
    have s1 : ∀ c, SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * T))) :=
      fun c => by
        by_contra h
        exact c1 c ⟨hω, hτω, hcapT, h⟩
    have s2 : ∀ c, SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0))) :=
      fun c => by
        by_contra h
        exact c2 c ⟨hω, hj0τ, hcap0, h⟩
    have hcj0 : LogCapLe (r.dat ω j0) (η₂ * a * T) :=
      hcapmono (hcap j0 hj0T (by
        refine le_trans ?_ ht0
        exact mul_le_mul_of_nonneg_right (by linarith) hT0)) hηaT2
    have hωA0 : ω ∈ A0 := ⟨⟨⟨hω, hj0τ⟩, hcj0⟩, Set.mem_iInter.2 s2⟩
    refine hbad ⟨?_, fun c => (s1 c).trans (Real.exp_le_exp.2 ?_)⟩
    · by_contra h
      exact c3 ⟨hωA0, hτω, h⟩
    · have := mul_le_mul_of_nonneg_right hcs10 (mul_nonneg ha0.le hT0)
      nlinarith
  -- the union bound
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  set q := ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 2))) * gridMeasure P A with hqd
  have hcount : ((2 * M + 1 : ℕ) : ENNReal) * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 2))) ≤
      ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((l : ℝ) ^ 2) ^ (-D) = ((l : ℝ) ^ 2) ^ 2 * ((l : ℝ) ^ 2) ^ (-(D + 2)) := by
      rw [← Real.rpow_natCast ((l : ℝ) ^ 2) 2, ← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
    push_cast
    nlinarith
  unfold CondFail at B1 B2 B3 ⊢
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have u1 := (measure_iUnion_fintype_le (gridMeasure P) fun c => A ∩ {ω | jT < τ ω ∧
    CapOn r ω jT (1 / 2) (η₁ * a * T) ∧
      ¬ SingLe (r.dat ω jT) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * T)))}).trans
    (Finset.sum_le_sum fun c _ => B1 c)
  have u2 := (measure_iUnion_fintype_le (gridMeasure P) fun c => A ∩ {ω | j0 < τ ω ∧
    CapOn r ω j0 (1 / 2) (η₁ * a * r.t j0) ∧
      ¬ SingLe (r.dat ω j0) (Sc c ω) ⌊a / r.γ⌋₊ (Real.exp (-(cs * a * r.t j0)))}).trans
    (Finset.sum_le_sum fun c _ => B2 c)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u1 u2
  have u3 := B3.trans (mul_le_mul_right (measure_mono (μ := gridMeasure P)
    (show A0 ⊆ A from fun ω hω => hω.1.1.1)) _)
  calc _ ≤ (M * q + M * q) + q :=
        add_le_add ((measure_union_le _ _).trans (add_le_add u1 u2)) u3
    _ = ((2 * M + 1 : ℕ) : ENNReal) * ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-(D + 2))) *
          gridMeasure P A := by
        rw [hqd]
        push_cast
        ring
    _ ≤ _ := mul_le_mul_left hcount _

/-- **S4** (and S2 at `M = 1`), (30.8) [low:E:8] on clusters, from S1 at `t₀` and at `T` and the
restart of §30.2. -/
theorem resp_sources'
    (h1 : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D)
    (h2 : ∀ (q aH D KV K0 K60 K120 : ℝ), 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      SourceRestartStmt' q aH D KV K0 K60 K120) :
    ∀ (q aH D KV K0 K60 K120 : ℝ), 0 < q ∧ q ≤ 1 / 8 → 0 < D →
      RespSourcesStmt' q aH D KV K0 K60 K120 := by
  intro q aH D KV K0 K60 K120 hq hD
  obtain ⟨Slo, hSlo, H2⟩ := h2 q aH (D + 2) KV K0 K60 K120 hq (by linarith)
  refine ⟨Slo, hSlo, fun J m₀ k hJ hm₀ hk => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₀1, H2⟩ := H2 J m₀ k hJ hm₀ hk
  refine ⟨δ₀ / 4, by positivity, by linarith, fun δ Ck hδ hδ1 => ?_⟩
  obtain ⟨Sf, hSm, hS1, hSl, H2⟩ := H2 δ Ck hδ hδ1
  refine ⟨Sf, hSm, hS1, hSl, fun gp e1 e2 e3 hAc CX hCX κm κp sc Amin hκm hκp hv hkk => ?_⟩
  subst e1 e2 e3
  replace H2 := H2 gp rfl rfl rfl hAc CX hCX
  have hgp : 0 < gp.q ∧ gp.q ≤ 1 / 8 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac := ⟨hq.1, hq.2, hJ, hAc⟩
  exact sources_of_restart h1 gp aH D CX K0 K60 K120 hgp hD hCX m₀ k hm₀ hk δ₀ hδ₀ hδ₀1 δ Ck hδ1 Sf
    κm κp sc Amin hκm hκp hv hkk (H2 κm κp sc Amin hκm hκp hv hkk)

/-- §30.3 assembled: the conclusions (10.9)–(10.12) with the small parameter `(2Mn + 1)/𝔪` in
place of the rank over `𝔪`; `C, s, A'_k` do not depend on `a, b', M`. -/
theorem resp_transfer (hE : TransferRootStmt) (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn Cpol cvol ε₁ : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol →
      cvol ≤ 1 → 0 < ε₁ →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ Ak C s m₀ : ℝ, 0 < Ak ∧ 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T : ℝ) (M n : ℕ), 1 ≤ n →
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * T → Real.log M ≤ b / 8 * T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHypResp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) M n →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (2 * M * n + 1 : ℝ) / d.m ≤ s →
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        TransferConcl cg d (restored H Δall E d ν') k C ((2 * M * n + 1) / d.m) ρ₀ τ T
          (fun j => Cj j * (1 + S j) ^ (2 * j + 6)) Ak ε₁ := by
  obtain ⟨Cj, hCj, h⟩ := hE κm κp clo chi hκ hc
  refine ⟨Cj, hCj, ?_⟩
  intro k S hk hSm hS1 ρ₀ q Hn Cpol cvol ε₁ hρ₀ hq hq1 hHn hCpol hcv hcv1 hε₁
  obtain ⟨C₀, hC₀, h⟩ := h k S hk hSm hS1 ρ₀ q Hn Cpol cvol ε₁ hρ₀ hq hq1 hHn hCpol hcv hcv1 hε₁
  refine ⟨max C₀ (8 + 4 * Cpol), le_max_of_le_left hC₀, fun An hAn => ?_⟩
  obtain ⟨Ak, C, s, m₀, hAk, hC, hs, h⟩ := h An hAn
  refine ⟨Ak, C, s, max m₀ 1, hAk, hC, hs, ?_⟩
  intro b τ α hb hb1 hτ hτb hα hατ l _ H Δall E d cg Δc Sc T M n hn hm hT hMT hTp hp hTH hx hy hκs
  have hm1 : 1 ≤ d.m := (le_max_right _ _).trans hm
  have hlm : 0 ≤ Real.log d.m := Real.log_nonneg hm1
  have hle : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
  rw [hle] at hT
  have hT1 : C₀ * (1 + Real.log d.m) ≤ α * T :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hT
  have hT2 : (8 + 4 * Cpol) * (1 + Real.log d.m) ≤ α * T :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hT
  have hαT : 0 ≤ α * T := le_trans (by positivity) hT2
  have hT0 : 0 ≤ T := nonneg_of_mul_nonneg_right hαT hα
  have hτb' : τ ≤ b / 200 := hτb.trans (min_le_left _ _)
  refine h b τ α hb hb1 hτ hτb hα hατ l H Δall E d cg Δc Sc T (2 * M * n + 1)
    ((le_max_left _ _).trans hm) (by rw [hle]; exact hT1) hTp hp
    (transferHyp_of_resp hc.1 hTH hn (Real.one_le_rpow hm1 hCpol.le) hT0 hb hb1 hτ hτb' hα hατ ?_
      hMT) hx hy (Or.inl (by have : (0 : ℝ) ≤ 2 * M * n := by positivity
                             linarith)) hκs
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith)]
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h5 : α * T ≤ τ * T := mul_le_mul_of_nonneg_right (by linarith) hT0
  nlinarith [mul_nonneg hCpol.le hlm]

/-- S1 from the units. -/
theorem resp_singular_chain : ∀ (p : RespPar) (D : ℝ), p.OK → 0 < D → RespSingularStmt p D :=
  resp_singular
    (frame_logDet (frame_rate frame_gen) (frame_drift frame_gen frame_contact)
      (frame_step frame_gen) (frame_F_small (frame_rate frame_gen) (frame_step frame_gen)))
    (frame_transfer gauss_frame)

/-- The sources of the response on every guarded run. -/
theorem resp_sources_chain' : ∀ (q aH D KV K0 K60 K120 : ℝ), 0 < q ∧ q ≤ 1 / 8 → 0 < D →
    RespSourcesStmt' q aH D KV K0 K60 K120 :=
  resp_sources' resp_singular_chain (source_restart' discard_prop)

end Anderson2D.Resp
