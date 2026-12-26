module

public import AndersonEdge.Select.Clip
public import AndersonEdge.Sets.RankFactor

/-!
# Rank and factor form of the signed residuals

(32.2) [eq:L7] and (32.3) [eq:L8] on a cell of the host for the metric summed over all states, for
every retained part of the spectrum at a threshold between `t_c/4` and `t_c`, and on a tile in
physical units.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign
open Anderson2D.CommonJump Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-! ### Matrices carried by an injection -/

section Embed

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] {f : ι → μ}

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- The extension of `g` by `0` along `f` vanishes off the range of `f`. -/
private theorem factor_ext_ne {g : ι → ℝ} {y : μ} (h : Function.extend f g 0 y ≠ 0) :
    ∃ i, f i = y := by
  by_contra hy
  exact h (by rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply])

omit [DecidableEq ι] in
/-- `Eᵗ(EX) = X` for the matrix `E` of an injection. -/
private theorem factor_cancel {m : Type*} (hf : Function.Injective f) (X : Matrix ι m ℝ) :
    ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * ((1 : Matrix μ μ ℝ).submatrix id f * X) = X := by
  classical
  rw [← Matrix.mul_assoc, resid_emb_isometry hf, Matrix.one_mul]

omit [Fintype μ] in
/-- The diagonal of an extension by `0` is carried by `E`. -/
private theorem factor_diag [Finite μ] (hf : Function.Injective f) (g : ι → ℝ) :
    diagonal (Function.extend f g 0) = (1 : Matrix μ μ ℝ).submatrix id f * diagonal g *
      ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ := by
  have := Fintype.ofFinite μ
  have e : (diagonal (Function.extend f g 0)).submatrix f f = diagonal g := by
    rw [submatrix_diagonal _ _ hf]
    exact congrArg diagonal (funext fun i => hf.extend_apply g 0 i)
  refine (resid_emb_ext hf _ fun x z h => ?_).trans (by rw [e])
  obtain ⟨rfl, hx⟩ : x = z ∧ Function.extend f g 0 x ≠ 0 := by
    rw [diagonal_apply] at h
    split_ifs at h with hxz
    · exact ⟨hxz, h⟩
    · exact absurd rfl h
  exact ⟨factor_ext_ne hx, factor_ext_ne hx⟩

/-- `S = V^{1/2}[g]V^{1/2}` is carried by `E`. -/
private theorem factor_scaled (hf : Function.Injective f) (V : Matrix ι ι ℝ) (g : ι → ℝ) :
    scaled ((1 : Matrix μ μ ℝ).submatrix id f * V * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ)
        (Function.extend f g 0) =
      (1 : Matrix μ μ ℝ).submatrix id f * scaled V g * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ := by
  unfold scaled
  rw [resid_cfc_conj _ (resid_emb_isometry hf) _ Real.sqrt_zero, factor_diag hf]
  simp only [Matrix.mul_assoc, factor_cancel hf]

/-- A retained part of the spectrum is carried up by `E`. -/
private theorem factor_up {r : ℕ} (hf : Function.Injective f) {V : Matrix ι ι ℝ} {g : ι → ℝ}
    {t₀ : ℝ} {U : Matrix ι (Fin r) ℝ} {lam : Fin r → ℝ} (h : RankRetained V g t₀ U lam) :
    RankRetained
      ((1 : Matrix μ μ ℝ).submatrix id f * V * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ)
      (Function.extend f g 0) t₀ ((1 : Matrix μ μ ℝ).submatrix id f * U) lam := by
  obtain ⟨hU, hSU, hlam⟩ := h
  refine ⟨?_, ?_, hlam⟩
  · rw [transpose_mul, Matrix.mul_assoc, factor_cancel hf, hU]
  · rw [factor_scaled hf]
    simp only [Matrix.mul_assoc, factor_cancel hf]
    rw [hSU]

/-- A retained part of the spectrum of a matrix carried by `E` is carried by `E`. -/
private theorem factor_down {r : ℕ} (hf : Function.Injective f) {V : Matrix ι ι ℝ} {g : ι → ℝ}
    {t₀ : ℝ} (ht : 0 < t₀) {U : Matrix μ (Fin r) ℝ} {lam : Fin r → ℝ}
    (h : RankRetained
      ((1 : Matrix μ μ ℝ).submatrix id f * V * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ)
      (Function.extend f g 0) t₀ U lam) :
    ∃ U' : Matrix ι (Fin r) ℝ, U = (1 : Matrix μ μ ℝ).submatrix id f * U' ∧
      RankRetained V g t₀ U' lam := by
  obtain ⟨hU, hSU, hlam⟩ := h
  rw [factor_scaled hf] at hSU
  have hΛ : diagonal lam * diagonal (fun k => (lam k)⁻¹) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun k => mul_inv_cancel₀ (abs_pos.1 (ht.trans (hlam k))))
  have hP : (1 : Matrix μ μ ℝ).submatrix id f * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * U =
      U := by
    have h1 : (1 : Matrix μ μ ℝ).submatrix id f * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ *
        (U * diagonal lam) = U * diagonal lam := by
      rw [← hSU]
      simp only [Matrix.mul_assoc, factor_cancel hf]
    have h2 := congrArg (fun M => M * diagonal (fun k => (lam k)⁻¹)) h1
    simpa only [Matrix.mul_assoc, hΛ, Matrix.mul_one] using h2
  refine ⟨((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * U, by rw [← Matrix.mul_assoc, hP], ?_, ?_, hlam⟩
  · have e : (((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * U)ᵀ *
          (((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * U) =
        Uᵀ * ((1 : Matrix μ μ ℝ).submatrix id f * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * U) := by
      rw [transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [e, hP, hU]
  · have h2 := congrArg (fun M => ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ * M) hSU
    simp only [Matrix.mul_assoc, factor_cancel hf] at h2
    exact h2.trans (Matrix.mul_assoc _ _ _).symm

/-- The factor `W` is carried by `E`. -/
private theorem factor_ret {r : ℕ} (hf : Function.Injective f) (V : Matrix ι ι ℝ) (g : ι → ℝ)
    (U : Matrix ι (Fin r) ℝ) (lam : Fin r → ℝ) :
    retFactor ((1 : Matrix μ μ ℝ).submatrix id f * V * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ)
        (Function.extend f g 0) ((1 : Matrix μ μ ℝ).submatrix id f * U) lam =
      (1 : Matrix μ μ ℝ).submatrix id f * retFactor V g U lam := by
  unfold retFactor
  rw [resid_cfc_conj _ (resid_emb_isometry hf) _ Real.sqrt_zero, factor_diag hf]
  simp only [Matrix.mul_assoc, factor_cancel hf]

/-- The installation is carried by `E`. -/
private theorem factor_install (hf : Function.Injective f) (V X : Matrix ι ι ℝ) :
    install ((1 : Matrix μ μ ℝ).submatrix id f * V * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ)
        ((1 : Matrix μ μ ℝ).submatrix id f * X * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ) =
      (1 : Matrix μ μ ℝ).submatrix id f * install V X *
        ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ := by
  rw [resid_install_conj _ (resid_emb_isometry hf)]
  have e : ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ *
        ((1 : Matrix μ μ ℝ).submatrix id f * X * ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ) *
        (1 : Matrix μ μ ℝ).submatrix id f = X := by
    simp only [Matrix.mul_assoc, factor_cancel hf]
    rw [resid_emb_isometry hf, Matrix.mul_one]
  rw [e]

omit [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
/-- The spectral part of a carried block. -/
private theorem factor_mid {m : Type*} {r : ℕ} (E : Matrix m ι ℝ) (U : Matrix ι (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) : E * U * D * (E * U)ᵀ = E * (U * D * Uᵀ) * Eᵀ := by
  rw [transpose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- The `ℓ¹` norm of a vector carried by `E`. -/
private theorem factor_one (hf : Function.Injective f) (c : ι → ℝ) :
    ∑ y, |((1 : Matrix μ μ ℝ).submatrix id f *ᵥ c) y| = ∑ i, |c i| := by
  classical
  have h1 : ∀ i, ((1 : Matrix μ μ ℝ).submatrix id f *ᵥ c) (f i) = c i := fun i => by
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, Matrix.one_apply, hf.eq_iff, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h0 : ∀ y, y ∉ Set.range f → ((1 : Matrix μ μ ℝ).submatrix id f *ᵥ c) y = 0 :=
    fun y hy => by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h2 : (1 : Matrix μ μ ℝ).submatrix id f y i = 0 :=
        resid_emb_row (fun j e => hy ⟨j, e⟩) i
      dsimp only
      rw [h2, zero_mul]
  refine (Fintype.sum_of_injective f hf _ _ (fun y hy => ?_) fun i => ?_).symm
  · rw [h0 y hy, abs_zero]
  · rw [h1]

omit [Fintype ι] [DecidableEq ι] in
/-- `Eᵗw` is the restriction of `w`. -/
private theorem factor_tr (w : μ → ℝ) :
    ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ *ᵥ w = w ∘ f := by
  funext i
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Function.comp_apply]

omit [DecidableEq ι] in
/-- The `ℓ¹` norm of the image under a carried matrix. -/
private theorem factor_l1 (hf : Function.Injective f) (M : Matrix ι ι ℝ) (w : μ → ℝ) :
    ∑ y, |(((1 : Matrix μ μ ℝ).submatrix id f * M *
        ((1 : Matrix μ μ ℝ).submatrix id f)ᵀ) *ᵥ w) y| = ∑ i, |(M *ᵥ (w ∘ f)) i| := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, factor_tr, factor_one hf]

omit [DecidableEq ι] [DecidableEq μ] in
/-- The sum of squares of an extension by `0`. -/
private theorem factor_sq (hf : Function.Injective f) (g : ι → ℝ) :
    ∑ y, Function.extend f g 0 y ^ 2 = ∑ i, g i ^ 2 := by
  refine (Fintype.sum_of_injective f hf _ _ (fun y hy => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply, zero_pow two_ne_zero]
  · rw [hf.extend_apply]

end Embed

/-! ### The number of retained directions and the rows of the exponent table -/

/-- The number of retained directions is at most the number of eigenvalues outside `[−δ, δ]`. -/
private theorem factor_count {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) {U : Matrix ι (Fin r) ℝ} {lam : Fin r → ℝ} {δ : ℝ} (hU : Uᵀ * U = 1)
    (hSU : S * U = U * diagonal lam) (hlam : ∀ k, δ < |lam k|) :
    r ≤ Fintype.card {k // δ < |hS.eigenvalues k|} := by
  set Q : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ) with hQ
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hQS : Qᵀ * S = diagonal hS.eigenvalues * Qᵀ := by
    have h := hS.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simp only [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    have h2 : Qᵀ * S * Q = diagonal hS.eigenvalues := by
      rw [hQ]
      simpa using h
    rw [← h2, Matrix.mul_assoc _ Q, hQ1, Matrix.mul_one]
  set X : Matrix ι (Fin r) ℝ := Qᵀ * U with hX
  have hXX : Xᵀ * X = 1 := by
    rw [hX, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      hQ1, Matrix.one_mul, hU]
  have hcomm : diagonal hS.eigenvalues * X = X * diagonal lam := by
    rw [hX, ← Matrix.mul_assoc, ← hQS, Matrix.mul_assoc, hSU, Matrix.mul_assoc]
  have hsupp : ∀ i, ¬ δ < |hS.eigenvalues i| → ∀ c, X i c = 0 := by
    intro i hi c
    have h := congrFun (congrFun hcomm i) c
    rw [diagonal_mul, mul_diagonal] at h
    by_contra h0
    have h1 : hS.eigenvalues i = lam c := mul_right_cancel₀ h0 (h.trans (mul_comm _ _))
    exact hi (h1 ▸ hlam c)
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι {k // δ < |hS.eigenvalues k|} ℝ,
      E = (1 : Matrix ι ι ℝ).submatrix id Subtype.val := ⟨_, rfl⟩
  have hXE : X = E * X.submatrix Subtype.val id := by
    ext i c
    rw [Matrix.mul_apply]
    by_cases hi : δ < |hS.eigenvalues i|
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : {k // δ < |hS.eigenvalues k|})]
      · simp [hE, Matrix.one_apply]
      · intro b _ hb
        have : i ≠ b.val := fun h => hb (Subtype.ext h.symm)
        simp [hE, this]
      · simp
    · rw [hsupp i hi c]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have : i ≠ b.val := fun h => hi (h ▸ b.property)
      simp [hE, this]
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank ≤
      Fintype.card {k // δ < |hS.eigenvalues k|} := by
    rw [← hXX, hXE]
    refine (rank_mul_le_right _ _).trans ?_
    refine (rank_mul_le_right _ _).trans ?_
    exact rank_le_card_height _
  rwa [rank_one, Fintype.card_fin] at h1

/-- A count bounded with `ρ = trRho Ξ (H/u)` is bounded at the floor `Ξ^{−.003}` of `ρ`. -/
private theorem factor_row {u Ξ H r : ℝ} (hu : 0 < u) (hΞ : 1 ≤ Ξ) (hH0 : 0 ≤ H)
    (h : r ≤ H * trRho Ξ (H / u) ^ (63 / 950 : ℝ))
    (hH : Ξ ^ (0.0035 : ℝ) * H ≤ Ξ ^ (-(0.003 : ℝ)) * u) :
    r ≤ H * Ξ ^ (-(0.003 : ℝ) * (63 / 950)) := by
  have hΞ0 : 0 < Ξ := one_pos.trans_le hΞ
  have h1 : trRho Ξ (H / u) ≤ Ξ ^ (-(0.003 : ℝ)) := by
    unfold trRho
    refine (min_le_right _ _).trans (max_le ?_ le_rfl)
    rw [mul_div_assoc', div_le_iff₀ hu]
    exact hH
  have h0 : 0 ≤ trRho Ξ (H / u) := by
    unfold trRho
    exact le_min zero_le_one (le_max_of_le_right (Real.rpow_nonneg hΞ0.le _))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hH0)
  rw [Real.rpow_mul hΞ0.le]
  exact Real.rpow_le_rpow h0 h1 (by norm_num)

/-- `C𝔟^a ≤ 𝔟^c` when `C ≤ 𝔟^{1e−7}` and `1e−7 + a ≤ c`. -/
private theorem factor_pow {𝔟 C a c : ℝ} (h𝔟 : 1 ≤ 𝔟) (hC : C ≤ 𝔟 ^ (1e-7 : ℝ))
    (h : 1e-7 + a ≤ c) : C * 𝔟 ^ a ≤ 𝔟 ^ c := by
  have h0 : 0 < 𝔟 := one_pos.trans_le h𝔟
  refine (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg h0.le _)).trans ?_
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h𝔟 h

/-! ### The metric of a cell in one primary square -/

/-- `v_I`, the restriction of `w` to the cell `q`, is an extension by `0` from the cell. -/
private theorem factor_cut {l : ℕ} {κ : Type} (cell : Site l → κ) (q : κ) (w : Site l → ℝ) :
    cut cell q w =
      Function.extend (Subtype.val : {z // cell z = q} → Site l) (fun z => w z.val) 0 := by
  classical
  funext z
  unfold cut
  by_cases h : cell z = q
  · rw [ite_eq_left h]
    exact (Subtype.val_injective.extend_apply (fun z : {z // cell z = q} => w z.val) 0
      ⟨z, h⟩).symm
  · rw [ite_eq_right h, Function.extend_apply', Pi.zero_apply]
    rintro ⟨a, ha⟩
    exact h (ha ▸ a.property)

/-- `v_I` vanishes off the cell. -/
private theorem factor_cut_zero {l : ℕ} {κ : Type} (cell : Site l → κ) (q : κ) (w : Site l → ℝ)
    {z : Site l} (h : cell z ≠ q) : cut cell q w z = 0 := by
  classical
  unfold cut
  exact ite_eq_right h

/-- `Z` of one copy on a cell is supported on the cell. -/
private theorem factor_cellZ {l : ℕ} [NeZero l] {κ : Type} (d : RespData l) (cell : Site l → κ)
    (q : κ) {x z : Site l} (h : cellZ d cell q x z ≠ 0) : cell x = q ∧ cell z = q := by
  classical
  unfold cellZ at h
  rw [resid_cellBlock_eq, resid_cfc_conj _ (resid_emb_isometry Subtype.val_injective)
    (fun t : ℝ => t ^ (3 / 4 : ℝ)) (Real.zero_rpow (by norm_num))] at h
  by_contra hc
  rw [not_and_or] at hc
  refine h (resid_emb_zero _ (hc.imp (fun hx i e => hx ?_) fun hz i e => hz ?_))
  all_goals
    rw [← e]
    exact i.property

/-- The sum of copies on a cell is supported on the cell. -/
private theorem factor_copy {l : ℕ} [NeZero l] {τ κ : Type} [Fintype τ] (ds : τ → RespData l)
    (cell : Site l → κ) (q : κ) (β : ℝ) {x z : Site l} (h : copyMetric ds cell q β x z ≠ 0) :
    cell x = q ∧ cell z = q := by
  simp only [copyMetric, cellMetric, of_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact factor_cellZ (ds t) cell q (div_ne_zero_iff.1 ht).1

/-- The metric of a host cell is the block, on an isometric image of the cell, of a sum of at most
`9·2⁹` copies in one primary square, all with the bounds of the states. -/
private theorem factor_cell {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k]
    {Ωs : Fin (n + 1) → Type} [∀ i, MeasurableSpace (Ωs i)] {κ : Type} [DecidableEq κ]
    {u γ CP C₁ L₀ : ℝ} {F : Fr n} {R : Reg L k np n (GridSpace (Site L) n Ωs) κ}
    {ω : GridSpace (Site L) n Ωs} (pt : RegPt u γ CP C₁ L₀ F R ω) {j : ℕ} (hj : j ≤ F.N)
    (x : Site L) :
    ∃ (τ : Type) (_ : Fintype τ) (ds : τ → RespData np) (cP : Site np → κ)
      (f : {z // R.cell j z = R.cell j x} → Site np),
      0 < Fintype.card τ ∧ Fintype.card τ ≤ 9 * 2 ^ 9 ∧ Function.Injective f ∧
      (∀ z, cP (f z) = R.cell j x) ∧
      (∀ t, RankCopy (ds t) (u / F.m.im) (F.bet j) CP ∧ TrSets (ds t) u C₁ ∧
        TrSets (ds t) F.𝔟 C₁) ∧
      copyMetric ds cP (R.cell j x) (F.bet j) =
        (1 : Matrix (Site np) (Site np) ℝ).submatrix id f *
          (R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val *
          ((1 : Matrix (Site np) (Site np) ℝ).submatrix id f)ᵀ := by
  obtain ⟨hk, hkL, hnp⟩ := pt.tiles
  obtain ⟨h1, h2⟩ : (R.read ∅).c.cell = R.cell ∧ (R.read ∅).c.V = R.V := by
    simp only [Reg.read, and_self]
  have hA := reg_sum hk (by omega) hnp pt.rule ∅ ω
  obtain ⟨a₀, h0⟩ : ∃ a₀, InTile L k a₀ x := ⟨_, run_tile_mem hk x⟩
  obtain ⟨inc, τ, ha0, hcard, hmet⟩ := host_metric hk hkL hnp (u := u)
    ⟨pt.frame.var.1, pt.frame.var.2.2⟩ hA j a₀ x h0
  rw [h1, h2] at hmet
  have hc := hA.win.cells j
  rw [h1] at hc
  obtain ⟨cP, hcP⟩ : ∃ cP : Site np → κ, cP = ((R.read ∅).cp a₀).cell j := ⟨_, rfl⟩
  have hc1 := hc.1
  have hc2 : ∀ z, Host.inWindow L k (ix a₀) z → cP (Host.primEmb L k np (ix a₀) z) =
      R.cell j z := fun z hz => hcP ▸ hc.2.1 a₀ z hz
  have hc3 : ∀ y, (∀ z, Host.inWindow L k (ix a₀) z → Host.primEmb L k np (ix a₀) z ≠ y) →
      ∀ z, cP y ≠ R.cell j z := fun y hy => hcP ▸ hc.2.2 a₀ y hy
  rw [← hcP] at hmet
  have hwin : ∀ z : {z // R.cell j z = R.cell j x}, Host.inWindow L k (ix a₀) z.val :=
    fun z => resid_window_self hk (hc1 x z.val z.property.symm a₀ h0)
  obtain ⟨f, hfd⟩ : ∃ f : {z // R.cell j z = R.cell j x} → Site np,
      f = fun z => Host.primEmb L k np (ix a₀) z.val := ⟨_, rfl⟩
  have hf : Function.Injective f := fun z z' h => by
    rw [hfd] at h
    exact Subtype.ext
      (Host.primEmb_injOn hk (by omega) hnp (ix a₀) (hwin z) (hwin z') h)
  have hrange : ∀ y, cP y = R.cell j x → ∃ z, f z = y := fun y hy => by
    by_contra h
    refine hc3 y (fun z hz he => h ?_) x hy
    have h' : R.cell j z = R.cell j x := by
      rw [← hc2 z hz, he]
      exact hy
    exact ⟨⟨z, h'⟩, by rw [hfd]; exact he⟩
  obtain ⟨d, hd⟩ : ∃ d : inc × Bits → RespData np,
      d = fun p => shiftData (edgePre u γ F (R.hs ω p.1.val p.2) j) (τ p.1.val) := ⟨_, rfl⟩
  have hBits := (window_tiles hk (by omega : k ≤ L) a₀).1
  refine ⟨inc × Bits, inferInstance, d, cP, f, ?_, ?_, hf, fun z => ?_, fun p => ?_, ?_⟩
  · have : Nonempty inc := ⟨⟨a₀, ha0⟩⟩
    exact Fintype.card_pos
  · rw [Fintype.card_prod, Fintype.card_coe, hBits]
    exact Nat.mul_le_mul_right _ hcard
  · rw [hfd]
    exact (hc2 z.val (hwin z)).trans z.property
  · rw [hd]
    exact ⟨(shift_copy _ _).1 _ _ _ (pt.states.1 p.1.val p.2 j hj).1,
      (shift_copy _ _).2.1 _ _ (pt.states.1 p.1.val p.2 j hj).2,
      (shift_copy _ _).2.1 _ _ (pt.states.2 p.1.val p.2 j hj).2⟩
  · have hsub : (copyMetric d cP (R.cell j x) (F.bet j)).submatrix f f =
        (R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val := by
      ext z z'
      rw [hd, hfd]
      exact (hmet z.val z'.val z.property z'.property).symm
    rw [← hsub]
    exact resid_emb_ext hf _ fun y y' h =>
      ⟨hrange y (factor_copy d cP _ _ h).1, hrange y' (factor_copy d cP _ _ h).2⟩

/-! ### The residual of one cell -/

/-- The residual of the cell `q` in the read-out of the empty mask, in terms of the register. -/
private theorem factor_res {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}
    (R : Reg L k np n Ω κ) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (ω : Ω) (j : ℕ) (q : κ) :
    (R.read ∅).res F nat ω j q =
      diagonal (cut (R.cell j) q fun z => F.sig j * R.dv F nat ω j z) -
        install (cellBlock (R.cell j) q (R.V j ω q)) (R.Φ false j ω q) := by
  have h1 : (R.read ∅).c.cell = R.cell := by simp only [Reg.read]
  have h2 : (R.read ∅).c.V = R.V := by simp only [Reg.read]
  have h3 : (R.read ∅).c.Φ j ω q = R.Φ false j ω q := by
    classical
    simp only [Reg.read]
    exact congrArg (fun b => R.Φ b j ω q) (decide_eq_false_iff_not.2 (by simp))
  unfold Asg.res
  rw [h1, h2, h3, (reg_read R F nat ∅).1 ω j]

/-- The residual of a cell vanishes on the rows outside the cell. -/
private theorem factor_res_zero {L k np n : ℕ} [NeZero L] [NeZero np] [NeZero k] {Ω κ : Type}
    (R : Reg L k np n Ω κ) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ) (ω : Ω) (j : ℕ) (q : κ)
    {x : Site L} (hx : R.cell j x ≠ q) (z : Site L) : (R.read ∅).res F nat ω j q x z = 0 := by
  classical
  rw [factor_res, Matrix.sub_apply, resid_cellBlock_eq,
    resid_install_conj _ (resid_emb_isometry Subtype.val_injective),
    resid_emb_zero _ (Or.inl fun i e => hx (by rw [← e]; exact i.property)), sub_zero,
    diagonal_apply]
  split_ifs with h
  · exact factor_cut_zero _ _ _ hx
  · rfl

/-! ### The count and the factor form on a cell -/

/-- (32.2) [eq:L7]: the number of retained directions on a cell of cost `b` at a threshold between
`t_c/4` and `t_c`, for each base `Ξ = u, 𝔟`, and its three rows: no direction for
`b ≤ H_act = u^{.00014}`, at most `𝔟^{.000016}b` directions for every `b`, and at most
`𝔟^{−.00018}b` for `b ≤ u𝔟^{−.0105}`. -/
theorem reg_count (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ C u₀ : ℝ,
    0 < C ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω → ∀ j ≤ F.N, ∀ x : Site L,
      let V := cellBlock (R.cell j) (R.cell j x) (R.V j ω (R.cell j x))
      let v := cut (R.cell j) (R.cell j x) fun z => F.sig j * R.dv F natD ω j z
      let b := ∑ z, cut (R.cell j) (R.cell j x) (R.dv F natD ω j) z ^ 2
      ∀ t₀ : ℝ, F.dl / 4 ≤ t₀ → t₀ ≤ F.dl → ∀ (r : ℕ) (U₀ : Matrix (Site L) (Fin r) ℝ)
        (lam : Fin r → ℝ), RankRetained V v t₀ U₀ lam →
        (∀ Ξ, CapBase u F.𝔟 Ξ → (r : ℝ) ≤ C * F.𝔟 ^ (2 * bcExp + bjExp) * b *
          trRho Ξ (C * F.𝔟 ^ (2 * bcExp + bjExp) * b / u) ^ (63 / 950 : ℝ)) ∧
        (b ≤ selAct u → r = 0) ∧ (r : ℝ) ≤ F.𝔟 ^ (0.000016 : ℝ) * b ∧
        (b ≤ u * F.𝔟 ^ (-(0.0105 : ℝ)) → (r : ℝ) ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * b) := by
  obtain ⟨C, hC, hcount⟩ := rankCount_card C₁ CP (9 * 2 ^ 9) hC₁ hCP
  obtain ⟨u₁, hu₁, hframe⟩ := frame_ok L₀ hL
  obtain ⟨u₂, hu₂⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1e-11 by norm_num)).eventually_ge_atTop (2 * C))
  refine ⟨C, max u₁ u₂, hC, fun u γ hu => ?_⟩
  intro n L k np _ _ _ Ωs _ κ F R ω pt j hj x V v b t₀ ht1 ht2 r U₀ lam hR
  classical
  have h1 : 1 ≤ u := hu₁.trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := one_pos.trans_le h1
  have hbig : 2 * C ≤ u ^ (1e-11 : ℝ) := hu₂ u ((le_max_right _ _).trans hu)
  obtain ⟨hOK, -, hsig⟩ := hframe u γ n F ((le_max_left _ _).trans hu) pt.frame
  have h𝔟1 : 1 ≤ F.𝔟 := hOK.2.1
  have h𝔟0 : 0 < F.𝔟 := one_pos.trans_le h𝔟1
  have hY : 0 < F.m.im := lt_of_lt_of_le (by norm_num) pt.frame.root.1
  have hβ : 0 < F.bet j := (hsig j hj).2.2.1
  have hratio : F.sig j ^ 2 ≤ F.𝔟 ^ bjExp * F.bet j := hOK.2.2.2.2.2.2.2 j hj
  have ht0 : 0 < t₀ :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos h𝔟0 _) four_pos) ht1
  -- the cell and its copies in one primary square
  obtain ⟨τ, _, ds, cP, f, hτ0, hτ, hf, -, hds, hcm⟩ := factor_cell pt hj x
  have hV : V = (1 : Matrix (Site L) (Site L) ℝ).submatrix id
        (Subtype.val : {z // R.cell j z = R.cell j x} → Site L) *
      (R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val *
      ((1 : Matrix (Site L) (Site L) ℝ).submatrix id
        (Subtype.val : {z // R.cell j z = R.cell j x} → Site L))ᵀ := resid_cellBlock_eq _ _ _
  have hv : v = Function.extend (Subtype.val : {z // R.cell j z = R.cell j x} → Site L)
      (fun z => F.sig j * R.dv F natD ω j z.val) 0 := factor_cut _ _ _
  rw [hV, hv] at hR
  obtain ⟨U', -, hR'⟩ := factor_down Subtype.val_injective ht0 hR
  have hR2 := factor_up hf hR'
  rw [← hcm] at hR2
  have hker := rankCount_kernel hτ0 ds cP (R.cell j x) (K := u / F.m.im) (β := F.bet j)
    (CP := CP) (div_pos hu0 hY) hβ (fun t => (hds t).1)
    (Function.extend f (fun z => F.sig j * R.dv F natD ω j z.val) 0)
  have hr := factor_count hker.2.2 hR2.1 hR2.2.1 hR2.2.2
  have hb : b = ∑ z : {z // R.cell j z = R.cell j x}, R.dv F natD ω j z.val ^ 2 := by
    refine Eq.trans ?_ (factor_sq (μ := Site L) Subtype.val_injective _)
    rw [← factor_cut]
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∑ y, Function.extend f (fun z => F.sig j * R.dv F natD ω j z.val) 0 y ^ 2 =
      F.sig j ^ 2 * b := by
    rw [factor_sq hf, hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_pow _ _ _
  have hH0 : 0 ≤ C * F.𝔟 ^ (2 * bcExp + bjExp) * b :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg h𝔟0.le _)) hb0
  have hmain : ∀ Ξ, CapBase u F.𝔟 Ξ → (r : ℝ) ≤ C * F.𝔟 ^ (2 * bcExp + bjExp) * b *
      trRho Ξ (C * F.𝔟 ^ (2 * bcExp + bjExp) * b / u) ^ (63 / 950 : ℝ) := by
    intro Ξ hΞ
    have hK : u ≤ u / F.m.im := by
      rw [le_div_iff₀ hY]
      exact mul_le_of_le_one_right hu0.le (by linarith only [pt.frame.root.2])
    have hT : ∀ t, TrSets (ds t) Ξ C₁ := fun t => by
      rcases hΞ with h | h
      · rw [h]; exact (hds t).2.1
      · rw [h]; exact (hds t).2.2
    have hΞ0 : 0 ≤ Ξ := by
      rcases hΞ with h | h
      · rw [h]; exact hu0.le
      · rw [h]; exact h𝔟0.le
    have h := hcount u F.𝔟 Ξ h1 h𝔟1 hΞ np _ _ hτ0 hτ ds cP (R.cell j x) (u / F.m.im)
      (F.bet j) t₀ _ hK hβ (fun t => ⟨(hds t).1, hT t⟩) ht1 ht2 hker.2.2
    dsimp only at h
    rw [hsum] at h
    have h𝒜0 : 0 ≤ F.sig j ^ 2 * b / F.bet j :=
      div_nonneg (mul_nonneg (sq_nonneg _) hb0) hβ.le
    have h𝒜 : F.sig j ^ 2 * b / F.bet j ≤ F.𝔟 ^ bjExp * b := by
      rw [div_le_iff₀ hβ]
      exact (mul_le_mul_of_nonneg_right hratio hb0).trans_eq (by ring)
    have hle : C * F.𝔟 ^ (2 * bcExp) * (F.sig j ^ 2 * b / F.bet j) ≤
        C * F.𝔟 ^ (2 * bcExp + bjExp) * b := by
      refine (mul_le_mul_of_nonneg_left h𝒜
        (mul_nonneg hC.le (Real.rpow_nonneg h𝔟0.le _))).trans_eq ?_
      rw [Real.rpow_add h𝔟0 (2 * bcExp)]
      ring
    refine (Nat.cast_le.2 hr).trans (h.trans ?_)
    have h0 : ∀ y, 0 ≤ trRho Ξ y := fun y => by
      unfold trRho
      exact le_min zero_le_one (le_max_of_le_right (Real.rpow_nonneg hΞ0 _))
    exact mul_le_mul hle (Real.rpow_le_rpow (h0 _)
      (trRho_mono hΞ0 (div_le_div_of_nonneg_right hle hu0.le)) (by norm_num))
      (Real.rpow_nonneg (h0 _) _) hH0
  -- the rows of the exponent table, all in powers of the base
  have hu𝔟 : u = F.𝔟 ^ (10000 : ℝ) := by
    rw [pt.frame.base, glueBase, ← Real.rpow_mul hu0.le]
    norm_num
  have hsel : selAct u = F.𝔟 ^ (1.4 : ℝ) := by
    rw [selAct, pt.frame.base, glueBase, ← Real.rpow_mul hu0.le]
    exact congrArg (fun t : ℝ => u ^ t) (by norm_num)
  have hC𝔟 : 2 * C ≤ F.𝔟 ^ (1e-7 : ℝ) := by
    rw [pt.frame.base, glueBase, ← Real.rpow_mul hu0.le]
    exact hbig.trans_eq (congrArg (fun t : ℝ => u ^ t) (by norm_num))
  have hC1 : C ≤ F.𝔟 ^ (1e-7 : ℝ) := le_trans (show C ≤ 2 * C by linarith only [hC]) hC𝔟
  refine ⟨hmain, fun hbA => ?_, ?_, fun hbC => ?_⟩
  · have hH : C * F.𝔟 ^ (2 * bcExp + bjExp) * b ≤ C * F.𝔟 ^ (2 * bcExp + bjExp + 1.4) := by
      rw [Real.rpow_add h𝔟0 (2 * bcExp + bjExp), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbA.trans_eq hsel)
        (mul_nonneg hC.le (Real.rpow_nonneg h𝔟0.le _))
    have h := factor_row (Ξ := u) hu0 h1 hH0 (hmain u (Or.inl rfl)) (by
      have e1 : u ^ (0.0035 : ℝ) = F.𝔟 ^ (35 : ℝ) := by
        conv_lhs => rw [hu𝔟]
        rw [← Real.rpow_mul h𝔟0.le]
        norm_num
      have e2 : u ^ (-(0.003 : ℝ)) * u = F.𝔟 ^ (9970 : ℝ) := by
        conv_lhs => rw [hu𝔟]
        rw [← Real.rpow_mul h𝔟0.le, ← Real.rpow_add h𝔟0]
        norm_num
      rw [e1, e2]
      refine (mul_le_mul_of_nonneg_left (hH.trans (factor_pow h𝔟1 hC1 le_rfl))
        (Real.rpow_nonneg h𝔟0.le _)).trans ?_
      rw [← Real.rpow_add h𝔟0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [bcExp, bjExp]))
    have e : u ^ (-(0.003 : ℝ) * (63 / 950)) = F.𝔟 ^ (-(30 * (63 / 950)) : ℝ) := by
      conv_lhs => rw [hu𝔟]
      rw [← Real.rpow_mul h𝔟0.le]
      exact congrArg (fun t : ℝ => F.𝔟 ^ t) (by norm_num)
    rw [e] at h
    have h2 : (r : ℝ) ≤ C * F.𝔟 ^ (2 * bcExp + bjExp + 1.4 + -(30 * (63 / 950))) := by
      refine h.trans ?_
      rw [Real.rpow_add h𝔟0 (2 * bcExp + bjExp + 1.4), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg h𝔟0.le _)
    have h3 : C * F.𝔟 ^ (2 * bcExp + bjExp + 1.4 + -(30 * (63 / 950))) ≤ 1 / 2 := by
      have hC2 : C ≤ F.𝔟 ^ (1e-7 : ℝ) / 2 := by linarith only [hC𝔟]
      refine (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg h𝔟0.le _)).trans ?_
      rw [div_mul_eq_mul_div, ← Real.rpow_add h𝔟0]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num [bcExp, bjExp])
    have h4 : (r : ℝ) < 1 := (h2.trans h3).trans_lt (by norm_num)
    exact Nat.cast_lt_one.1 h4
  · have h := hmain u (Or.inl rfl)
    have h0 : trRho u (C * F.𝔟 ^ (2 * bcExp + bjExp) * b / u) ^ (63 / 950 : ℝ) ≤ 1 := by
      have hfl := trRho_floor (h := C * F.𝔟 ^ (2 * bcExp + bjExp) * b / u) h1
      exact Real.rpow_le_one ((Real.rpow_nonneg hu0.le _).trans hfl.1) hfl.2 (by norm_num)
    refine (h.trans (mul_le_of_le_one_right hH0 h0)).trans
      (mul_le_mul_of_nonneg_right ?_ hb0)
    exact factor_pow h𝔟1 hC1 (by norm_num [bcExp, bjExp])
  · have hH : C * F.𝔟 ^ (2 * bcExp + bjExp) * b ≤
        C * F.𝔟 ^ (2 * bcExp + bjExp + 10000 + -(0.0105 : ℝ)) := by
      rw [add_assoc (2 * bcExp + bjExp), Real.rpow_add h𝔟0 (2 * bcExp + bjExp), ← mul_assoc,
        Real.rpow_add h𝔟0 10000, ← hu𝔟]
      exact mul_le_mul_of_nonneg_left hbC (mul_nonneg hC.le (Real.rpow_nonneg h𝔟0.le _))
    have h := factor_row (Ξ := F.𝔟) hu0 h𝔟1 hH0 (hmain F.𝔟 (Or.inr rfl)) (by
      have e : F.𝔟 ^ (-(0.003 : ℝ)) * u = F.𝔟 ^ (-(0.003 : ℝ) + 10000) := by
        rw [Real.rpow_add h𝔟0, ← hu𝔟]
      rw [e]
      refine (mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg h𝔟0.le _)).trans ?_
      rw [mul_left_comm, ← Real.rpow_add h𝔟0]
      exact factor_pow h𝔟1 hC1 (by norm_num [bcExp, bjExp]))
    refine h.trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hb0
    rw [mul_assoc, ← Real.rpow_add h𝔟0]
    exact factor_pow h𝔟1 hC1 (by norm_num [bcExp, bjExp])

/-- (32.3) [eq:L8] on a cell with `𝒜 = ‖v_I‖²/β_j ≤ u²`, for every retained part at a threshold
between `t_c/4` and `t_c`: `T = W sgn(Λ₀)Wᵗ`, `‖W‖²_{2→1} ≤ C𝔟^{b_c}𝒜`, `‖T‖_{∞→1} ≤ C𝔟^{b_c}𝒜` and
`‖T‖ ≤ β_ju^{15}`; the residual of an unmarked cell is of this form at `t_c`. -/
theorem reg_factor (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ C u₀ : ℝ,
    0 < C ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω → ∀ j ≤ F.N, ∀ x : Site L,
      let V := cellBlock (R.cell j) (R.cell j x) (R.V j ω (R.cell j x))
      let v := cut (R.cell j) (R.cell j x) fun z => F.sig j * R.dv F natD ω j z
      let 𝒜 := (∑ z, v z ^ 2) / F.bet j
      (∃ (r : ℕ) (U₀ : Matrix (Site L) (Fin r) ℝ) (lam : Fin r → ℝ), RankRetained V v F.dl U₀ lam ∧
        (R.read ∅).res F natD ω j (R.cell j x) = install V (U₀ * diagonal lam * U₀ᵀ)) ∧
      (𝒜 ≤ u ^ 2 → ∀ t₀ : ℝ, F.dl / 4 ≤ t₀ → t₀ ≤ F.dl → ∀ (r : ℕ)
        (U₀ : Matrix (Site L) (Fin r) ℝ) (lam : Fin r → ℝ), RankRetained V v t₀ U₀ lam →
        let T := install V (U₀ * diagonal lam * U₀ᵀ)
        T = retFactor V v U₀ lam * diagonal (fun i => SignType.sign (lam i) : Fin r → ℝ) *
            (retFactor V v U₀ lam)ᵀ ∧
          (∀ w : Fin r → ℝ, (∑ z, |(retFactor V v U₀ lam *ᵥ w) z|) ^ 2 ≤
            C * F.𝔟 ^ bcExp * 𝒜 * ∑ i, w i ^ 2) ∧
          (∀ w : Site L → ℝ, (∀ z, |w z| ≤ 1) → ∑ z, |(T *ᵥ w) z| ≤ C * F.𝔟 ^ bcExp * 𝒜) ∧
          SymOpLe T (F.bet j * u ^ 15)) := by
  obtain ⟨C, u₁, hC, hnorm⟩ := rankFactor_norm CP 10000 (9 * 2 ^ 9) hCP (by norm_num)
  obtain ⟨u₂, hu₂, hframe⟩ := frame_ok L₀ hL
  refine ⟨C, max u₁ u₂, hC, fun u γ hu => ?_⟩
  intro n L k np _ _ _ Ωs _ κ F R ω pt j hj x V v 𝒜
  classical
  have h1 : 1 ≤ u := hu₂.trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := one_pos.trans_le h1
  obtain ⟨hOK, -, hsig⟩ := hframe u γ n F ((le_max_right _ _).trans hu) pt.frame
  have h𝔟1 : 1 ≤ F.𝔟 := hOK.2.1
  have h𝔟0 : 0 < F.𝔟 := one_pos.trans_le h𝔟1
  have hY : 0 < F.m.im := lt_of_lt_of_le (by norm_num) pt.frame.root.1
  have hβ : 0 < F.bet j := (hsig j hj).2.2.1
  have hdl : 0 < F.dl := Real.rpow_pos_of_pos h𝔟0 _
  have hV : V = (1 : Matrix (Site L) (Site L) ℝ).submatrix id
        (Subtype.val : {z // R.cell j z = R.cell j x} → Site L) *
      (R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val *
      ((1 : Matrix (Site L) (Site L) ℝ).submatrix id
        (Subtype.val : {z // R.cell j z = R.cell j x} → Site L))ᵀ := resid_cellBlock_eq _ _ _
  have hv : v = Function.extend (Subtype.val : {z // R.cell j z = R.cell j x} → Site L)
      (fun z => F.sig j * R.dv F natD ω j z.val) 0 := factor_cut _ _ _
  -- the metric of the cell
  obtain ⟨hpsd, hker⟩ : V.PosSemidef ∧ ∀ w : Site L → ℝ, V *ᵥ w = 0 → ∀ z, v z ≠ 0 → w z = 0 := by
    obtain ⟨hk, hkL, hnp⟩ := pt.tiles
    obtain ⟨e1, e2⟩ : (R.read ∅).c.cell = R.cell ∧ (R.read ∅).c.V = R.V := by
      simp only [Reg.read, and_self]
    have h := metric_norm hk hkL hnp hu0 ⟨pt.frame.var.1, pt.frame.var.2.2⟩ hY
      (A := R.read ∅) (σ := Bits) (m₀ := Fintype.card Bits) le_rfl
      (reg_sum hk (by omega) hnp pt.rule ∅ ω) pt.states.1 hj hβ x
    rw [e1, e2] at h
    refine ⟨h.1, fun w hw z hz => h.2.2 w hw z ?_⟩
    by_contra hc
    exact hz (factor_cut_zero _ _ _ hc)
  refine ⟨?_, fun h𝒜 t₀ ht1 ht2 r U₀ lam hR => ?_⟩
  · obtain ⟨r, U₀, lam, hR, he⟩ := (rankFactor_split hpsd hker hdl).2
    refine ⟨r, U₀, lam, hR, Eq.trans ?_ he⟩
    have hfree : R.Φ false j ω (R.cell j x) = phi V F.dl v := by
      rw [pt.rule.phi]
      unfold primPhi
      exact ite_eq_right fun h' => Bool.false_ne_true h'.1
    rw [factor_res, hfree]
    unfold rest
    rfl
  intro T
  have ht0 : 0 < t₀ := lt_of_lt_of_le (div_pos hdl four_pos) ht1
  have hid := (rankFactor_split hpsd hker ht0).1 r U₀ lam hR
  -- the cell and its copies in one primary square
  obtain ⟨τ, _, ds, cP, f, hτ0, hτ, hf, hcPf, hds, hcm⟩ := factor_cell pt hj x
  rw [hV, hv] at hR
  obtain ⟨U', hU, hR'⟩ := factor_down Subtype.val_injective ht0 hR
  have hR2 := factor_up hf hR'
  rw [← hcm] at hR2
  have h𝒜eq : (∑ y, Function.extend f (fun z => F.sig j * R.dv F natD ω j z.val) 0 y ^ 2) /
      F.bet j = 𝒜 := by
    have : 𝒜 = (∑ z, v z ^ 2) / F.bet j := rfl
    rw [this, hv, factor_sq hf, factor_sq Subtype.val_injective]
  have h𝔟u : F.𝔟 ≤ 2 * u := by
    have : F.𝔟 ≤ u := by
      rw [pt.frame.base, glueBase]
      exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one u)
    linarith only [this, hu0]
  have hu𝔟 : u ≤ F.𝔟 ^ (10000 : ℝ) := by
    rw [pt.frame.base, glueBase, ← Real.rpow_mul hu0.le,
      show (1 / 10000 : ℝ) * 10000 = 1 by norm_num, Real.rpow_one]
  have hK : 0 < u / F.m.im := div_pos hu0 hY
  have hsupp : ∀ y, cP y ≠ R.cell j x →
      Function.extend f (fun z => F.sig j * R.dv F natD ω j z.val) 0 y = 0 := fun y hy => by
    by_contra h
    obtain ⟨z, hz⟩ := factor_ext_ne h
    exact hy (hz ▸ hcPf z)
  obtain ⟨hN1, hN2, hN3⟩ := hnorm u F.𝔟 ((le_max_left _ _).trans hu) h𝔟0 h𝔟u hu𝔟 np _ _ hτ0 hτ
    ds cP (R.cell j x) (u / F.m.im) (F.bet j) t₀ _ hK hβ (fun t => (hds t).1) hsupp
    (h𝒜eq.trans_le h𝒜) ht1 ht2 r _ lam hR2
  rw [h𝒜eq] at hN1 hN2
  have hret : retFactor V v U₀ lam =
      (1 : Matrix (Site L) (Site L) ℝ).submatrix id
          (Subtype.val : {z // R.cell j z = R.cell j x} → Site L) *
        retFactor ((R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val)
          (fun z => F.sig j * R.dv F natD ω j z.val) U' lam := by
    rw [hV, hv, hU]
    exact factor_ret Subtype.val_injective _ _ _ _
  have hT : T = (1 : Matrix (Site L) (Site L) ℝ).submatrix id
          (Subtype.val : {z // R.cell j z = R.cell j x} → Site L) *
        install ((R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val)
          (U' * diagonal lam * U'ᵀ) *
        ((1 : Matrix (Site L) (Site L) ℝ).submatrix id
          (Subtype.val : {z // R.cell j z = R.cell j x} → Site L))ᵀ := by
    have : T = install V (U₀ * diagonal lam * U₀ᵀ) := rfl
    rw [this, hV, hU, factor_mid, factor_install Subtype.val_injective]
  have hT' := factor_install hf ((R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val)
    (U' * diagonal lam * U'ᵀ)
  rw [hcm, factor_mid, hT'] at hN2 hN3
  rw [hcm, factor_ret hf] at hN1
  refine ⟨hid, fun w => ?_, fun w hw => ?_, ?_⟩
  · have h := hN1 w
    rw [← mulVec_mulVec, factor_one hf] at h
    rw [hret, ← mulVec_mulVec, factor_one Subtype.val_injective]
    exact h
  · have hw' : ∀ y, |Function.extend f (fun z => w z.val) 0 y| ≤ 1 := fun y => by
      by_cases hy : ∃ z, f z = y
      · obtain ⟨z, rfl⟩ := hy
        rw [hf.extend_apply]
        exact hw _
      · rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply, abs_zero]
        exact zero_le_one
    have h := hN2 _ hw'
    rw [factor_l1 hf] at h
    rw [hT, factor_l1 Subtype.val_injective]
    have e : Function.extend f (fun z => w z.val) 0 ∘ f =
        w ∘ (Subtype.val : {z // R.cell j z = R.cell j x} → Site L) :=
      funext fun z => hf.extend_apply (fun z => w z.val) 0 z
    rwa [e] at h
  · have h := resid_symOpLe_compress hf hN3
    have e : ((1 : Matrix (Site np) (Site np) ℝ).submatrix id f *
          install ((R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val)
            (U' * diagonal lam * U'ᵀ) *
          ((1 : Matrix (Site np) (Site np) ℝ).submatrix id f)ᵀ).submatrix f f =
        install ((R.V j ω (R.cell j x)).submatrix Subtype.val Subtype.val)
          (U' * diagonal lam * U'ᵀ) := by
      ext a c
      exact resid_emb_apply hf _ a c
    rw [e] at h
    rw [hT]
    exact resid_symOpLe_emb Subtype.val_injective h

/-! ### The factor form on a tile -/

/-- The factor form (32.3) [eq:L8] of a signed residual `D` on one tile in physical units: signs,
one cell for every column, the rank rows of (32.2) [eq:L7] for the cost `b` of the tile, and
`‖W‖²_{2→1} ≤ C𝔟^{b_c+b_j}b/Y`. -/
def TileFactor {L k : ℕ} [NeZero L] {κ : Type} (C u 𝔟 Y b : ℝ) (cell : Site L → κ) (a : Tl k)
    (D : Matrix (Site L) (Site L) ℂ) : Prop :=
  ∃ (r : ℕ) (W : Matrix (Site L) (Fin r) ℝ) (sg : Fin r → ℝ), (∀ i, sg i = 1 ∨ sg i = -1) ∧
    D = (W * diagonal sg * Wᵀ).map Complex.ofReal ∧
    (∀ x i, W x i ≠ 0 → InTile L k a x) ∧
    (∀ x z i, W x i ≠ 0 → W z i ≠ 0 → cell x = cell z) ∧
    (b ≤ selAct u → r = 0) ∧ (r : ℝ) ≤ 𝔟 ^ (0.000016 : ℝ) * b ∧
    (b ≤ u * 𝔟 ^ (-(0.0105 : ℝ)) → (r : ℝ) ≤ 𝔟 ^ (-(0.00018 : ℝ)) * b) ∧
    ∀ w : Fin r → ℝ, (∑ x, |(W *ᵥ w) x|) ^ 2 ≤
      C * 𝔟 ^ (bcExp + bjExp) * b / Y * ∑ i, w i ^ 2

/-- (32.2) [eq:L7] and (32.3) [eq:L8] on a tile in physical units: the signed residual of the stage
`j` on the tile `a` is a direct sum over its cells, so costs and ranks add. -/
theorem reg_tile (CP C₁ L₀ : ℝ) (hCP : 0 < CP) (hC₁ : 0 < C₁) (hL : 1 ≤ L₀) : ∃ C u₀ : ℝ,
    0 < C ∧ ∀ (u γ : ℝ), u₀ ≤ u →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] [NeZero k] (Ωs : Fin (n + 1) → Type)
      [∀ i, MeasurableSpace (Ωs i)] (κ : Type) (F : Fr n)
      (R : Reg L k np n (GridSpace (Site L) n Ωs) κ) (ω : GridSpace (Site L) n Ωs),
    RegPt u γ CP C₁ L₀ F R ω → ∀ j ≤ F.N, ∀ a : Tl k,
      tcost L k (R.dv F natD ω j) a ≤ u ^ (1.9 : ℝ) →
        TileFactor C u F.𝔟 F.m.im (tcost L k (R.dv F natD ω j) a) (R.cell j) a
          (signRes F R ω j a) := by
  obtain ⟨C, u₁, hC, hfac⟩ := reg_factor CP C₁ L₀ hCP hC₁ hL
  obtain ⟨C', u₂, -, hcnt⟩ := reg_count CP C₁ L₀ hCP hC₁ hL
  obtain ⟨u₃, hu₃, hframe⟩ := frame_ok L₀ hL
  refine ⟨C, max (max u₁ u₂) u₃, hC, fun u γ hu => ?_⟩
  intro n L k np _ _ _ Ωs _ κ F R ω pt j hj a hcost
  classical
  have hfac := hfac u γ ((le_max_left _ _).trans ((le_max_left _ _).trans hu)) n L k np Ωs κ F R
    ω pt j hj
  have hcnt := hcnt u γ ((le_max_right _ _).trans ((le_max_left _ _).trans hu)) n L k np Ωs κ F
    R ω pt j hj
  have h1 : 1 ≤ u := hu₃.trans ((le_max_right _ _).trans hu)
  have hu0 : 0 < u := one_pos.trans_le h1
  obtain ⟨hOK, -, hsig⟩ := hframe u γ n F ((le_max_right _ _).trans hu) pt.frame
  have h𝔟1 : 1 ≤ F.𝔟 := hOK.2.1
  have h𝔟0 : 0 < F.𝔟 := one_pos.trans_le h𝔟1
  have hY : 0 < F.m.im := lt_of_lt_of_le (by norm_num) pt.frame.root.1
  have hβ : 0 < F.bet j := (hsig j hj).2.2.1
  have hratio : F.sig j ^ 2 ≤ F.𝔟 ^ bjExp * F.bet j := hOK.2.2.2.2.2.2.2 j hj
  have hdl : 0 < F.dl := Real.rpow_pos_of_pos h𝔟0 _
  -- the cells of the tile
  obtain ⟨T, hTd⟩ : ∃ T : Finset (Site L), T = Finset.univ.filter (InTile L k a) := ⟨_, rfl⟩
  have hmemT : ∀ x, x ∈ T ↔ InTile L k a x := fun x => by
    rw [hTd, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset κ, Q = T.image (R.cell j) := ⟨_, rfl⟩
  obtain ⟨bq, hbq⟩ : ∃ bq : κ → ℝ,
      bq = fun q => ∑ z, cut (R.cell j) q (R.dv F natD ω j) z ^ 2 := ⟨_, rfl⟩
  have hrep : ∀ q : Q, ∃ x, InTile L k a x ∧ R.cell j x = q.val := fun q => by
    have h := q.property
    simp only [hQ, Finset.mem_image] at h
    obtain ⟨x, hx, hxq⟩ := h
    exact ⟨x, (hmemT x).1 hx, hxq⟩
  have hincl : ∀ q : Q, ∀ z, R.cell j z = q.val → InTile L k a z := fun q z hz => by
    obtain ⟨x, hx, hxq⟩ := hrep q
    exact (pt.rule.cells j fun _ => ∅).1 x z (hxq.trans hz.symm) a hx
  have htc : tcost L k (R.dv F natD ω j) a = ∑ z ∈ T, R.dv F natD ω j z ^ 2 := by
    rw [hTd]
    unfold tcost
    exact Finset.sum_congr (Finset.ext fun x => by simp only [Finset.mem_filter]) fun _ _ => rfl
  have hbsum : ∑ q : Q, bq q.val = tcost L k (R.dv F natD ω j) a := by
    have hq : ∀ q : Q, bq q.val = ∑ z ∈ T with R.cell j z = q.val, R.dv F natD ω j z ^ 2 := by
      intro q
      have e : (T.filter fun z => R.cell j z = q.val) =
          Finset.univ.filter fun z => R.cell j z = q.val := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨(hmemT z).2 (hincl q z h), h⟩⟩
      rw [hbq, e, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : R.cell j z = q.val
      · rw [ite_eq_left h]
        unfold cut
        rw [ite_eq_left h]
      · rw [ite_eq_right h, factor_cut_zero _ _ _ h, zero_pow two_ne_zero]
    rw [htc, Finset.sum_congr rfl fun q _ => hq q,
      Finset.sum_coe_sort Q fun p => ∑ z ∈ T with R.cell j z = p, R.dv F natD ω j z ^ 2]
    exact Finset.sum_fiberwise_of_maps_to
      (fun z hz => hQ ▸ Finset.mem_image_of_mem _ hz) _
  have hbq0 : ∀ q, 0 ≤ bq q := fun q => by
    rw [hbq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hble : ∀ q : Q, bq q.val ≤ tcost L k (R.dv F natD ω j) a := fun q =>
    hbsum ▸ Finset.single_le_sum (f := fun q : Q => bq q.val) (fun p _ => hbq0 p.val)
      (Finset.mem_univ q)
  -- one factor for each cell
  have hone : ∀ q : Q, ∃ (r : ℕ) (W : Matrix (Site L) (Fin r) ℝ) (s : Fin r → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      (R.read ∅).res F natD ω j q.val = W * diagonal s * Wᵀ ∧
      (∀ x i, W x i ≠ 0 → R.cell j x = q.val) ∧
      (∀ w : Fin r → ℝ, (∑ x, |(W *ᵥ w) x|) ^ 2 ≤
        C * F.𝔟 ^ (bcExp + bjExp) * bq q.val * ∑ i, w i ^ 2) ∧
      (bq q.val ≤ selAct u → r = 0) ∧ (r : ℝ) ≤ F.𝔟 ^ (0.000016 : ℝ) * bq q.val ∧
      (bq q.val ≤ u * F.𝔟 ^ (-(0.0105 : ℝ)) → (r : ℝ) ≤ F.𝔟 ^ (-(0.00018 : ℝ)) * bq q.val) := by
    intro q
    obtain ⟨x, -, hxq⟩ := hrep q
    have hF := hfac x
    have hN := hcnt x
    dsimp only at hF hN
    rw [hxq] at hF hN
    obtain ⟨⟨r, U₀, lam, hR, hres⟩, hF2⟩ := hF
    have hvsq : ∑ z, cut (R.cell j) q.val (fun z => F.sig j * R.dv F natD ω j z) z ^ 2 =
        F.sig j ^ 2 * bq q.val := by
      rw [hbq]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold cut
      split_ifs
      · exact mul_pow _ _ _
      · rw [zero_pow two_ne_zero, mul_zero]
    have h𝒜 : (∑ z, cut (R.cell j) q.val (fun z => F.sig j * R.dv F natD ω j z) z ^ 2) / F.bet j ≤
        F.𝔟 ^ bjExp * bq q.val := by
      rw [hvsq, div_le_iff₀ hβ]
      exact (mul_le_mul_of_nonneg_right hratio (hbq0 _)).trans_eq (by ring)
    have h𝒜u : (∑ z, cut (R.cell j) q.val (fun z => F.sig j * R.dv F natD ω j z) z ^ 2) / F.bet j ≤
        u ^ 2 := by
      refine h𝒜.trans ?_
      have hbj : F.𝔟 ^ bjExp ≤ u ^ (0.1 : ℝ) := by
        rw [pt.frame.base, glueBase, ← Real.rpow_mul hu0.le]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [bjExp])
      refine (mul_le_mul hbj ((hble q).trans hcost) (hbq0 _)
        (Real.rpow_nonneg hu0.le _)).trans_eq ?_
      rw [← Real.rpow_add hu0, ← Real.rpow_natCast]
      exact congrArg (fun t : ℝ => u ^ t) (by norm_num)
    obtain ⟨hid, hW, -, -⟩ := hF2 h𝒜u F.dl (by linarith only [hdl]) le_rfl r U₀ lam hR
    obtain ⟨-, hr0, hr1, hr2⟩ := hN F.dl (by linarith only [hdl]) le_rfl r U₀ lam hR
    have hbq' : (∑ z, cut (R.cell j) q.val (R.dv F natD ω j) z ^ 2) = bq q.val := by rw [hbq]
    rw [hbq'] at hr0 hr1 hr2
    refine ⟨r, retFactor (cellBlock (R.cell j) q.val (R.V j ω q.val))
        (cut (R.cell j) q.val fun z => F.sig j * R.dv F natD ω j z) U₀ lam,
      fun i => (SignType.sign (lam i) : ℝ), fun i => ?_, hres.trans hid, fun y i h => ?_,
      fun w => (hW w).trans ?_, ?_, ?_, ?_⟩
    · have h0 : lam i ≠ 0 := abs_pos.1 (hdl.trans (hR.2.2 i))
      dsimp only
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inr (by rw [sign_neg h, SignType.coe_neg_one])
      · exact Or.inl (by rw [sign_pos h, SignType.coe_one])
    · by_contra hy
      refine h ?_
      unfold retFactor
      rw [Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul, factor_cut_zero _ _ _ hy, zero_mul]
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h𝒜
        (mul_nonneg hC.le (Real.rpow_nonneg h𝔟0.le _))).trans_eq ?_
      rw [Real.rpow_add h𝔟0 bcExp]
      ring
    · exact hr0
    · exact hr1
    · exact hr2
  choose r W s hs hres hsupp hnorm h0 hr1 hr2 using hone
  -- the direct sum over the cells
  obtain ⟨e, -⟩ : ∃ e : (Σ q : Q, Fin (r q)) ≃ Fin (Fintype.card (Σ q : Q, Fin (r q))),
      True := ⟨Fintype.equivFin _, trivial⟩
  obtain ⟨W', hW'⟩ : ∃ W' : Matrix (Site L) (Fin (Fintype.card (Σ q : Q, Fin (r q)))) ℝ,
      W' = of fun x i => (Real.sqrt F.m.im)⁻¹ * W (e.symm i).1 x (e.symm i).2 := ⟨_, rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ sg : Fin (Fintype.card (Σ q : Q, Fin (r q))) → ℝ,
      sg = fun i => s (e.symm i).1 (e.symm i).2 := ⟨_, rfl⟩
  have hsq : (Real.sqrt F.m.im)⁻¹ * (Real.sqrt F.m.im)⁻¹ = F.m.im⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hY.le]
  have hW0 : ∀ x i, W' x i ≠ 0 → R.cell j x = (e.symm i).1.val := fun x i h => by
    rw [hW', of_apply] at h
    exact hsupp _ x _ (right_ne_zero_of_mul h)
  have hent : ∀ x z, (W' * diagonal sg * W'ᵀ) x z =
      F.m.im⁻¹ * ∑ q : Q, (R.read ∅).res F natD ω j q.val x z := fun x z => by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hres q, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW', hsg]
    simp only [of_apply]
    rw [Equiv.symm_apply_apply, mul_diagonal, transpose_apply, ← hsq]
    ring
  have hres0 : ∀ q : Q, ∀ x z, ¬ (InTile L k a x ∧ InTile L k a z) →
      (R.read ∅).res F natD ω j q.val x z = 0 := fun q x z h => by
    rw [hres q, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_diagonal, transpose_apply]
    by_contra h'
    exact h ⟨hincl q x (hsupp q x i (left_ne_zero_of_mul (left_ne_zero_of_mul h'))),
      hincl q z (hsupp q z i (right_ne_zero_of_mul h'))⟩
  have hD : signRes F R ω j a = (W' * diagonal sg * W'ᵀ).map Complex.ofReal := by
    ext x z
    rw [Matrix.map_apply, hent]
    unfold signRes tilePart
    rw [of_apply]
    by_cases h : InTile L k a x ∧ InTile L k a z
    · have hx : R.cell j x ∈ Q := hQ ▸ Finset.mem_image_of_mem _ ((hmemT x).2 h.1)
      have e1 : (R.read ∅).c.cell = R.cell := by simp only [Reg.read]
      have e2 : ∑ q : Q, (R.read ∅).res F natD ω j q.val x z =
          ∑ q ∈ Finset.univ.image (R.cell j), (R.read ∅).res F natD ω j q x z := by
        rw [Finset.sum_coe_sort Q fun p => (R.read ∅).res F natD ω j p x z]
        refine Finset.sum_subset (fun q hq => ?_) fun q _ hq => ?_
        · simp only [hQ, Finset.mem_image] at hq
          obtain ⟨y, -, hy⟩ := hq
          exact hy ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)
        · exact factor_res_zero R F natD ω j q (fun c => hq (c ▸ hx)) z
      rw [ite_eq_left h, e2]
      unfold glueLayer
      rw [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul, e1,
        Complex.ofReal_mul]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun q _ => hres0 q x z h, mul_zero,
        Complex.ofReal_zero]
  have hcard : (Fintype.card (Σ q : Q, Fin (r q)) : ℝ) = ∑ q : Q, (r q : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [Fintype.card_fin]
  have hrows : ∀ c : ℝ, (∀ q : Q, (r q : ℝ) ≤ c * bq q.val) →
      (Fintype.card (Σ q : Q, Fin (r q)) : ℝ) ≤ c * tcost L k (R.dv F natD ω j) a :=
    fun c h => by
      rw [hcard, ← hbsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => h q
  refine ⟨_, W', sg, fun i => ?_, hD, fun x i h => hincl _ x (hW0 x i h),
    fun x z i hx hz => (hW0 x i hx).trans (hW0 z i hz).symm, fun h => ?_, hrows _ hr1,
    fun h => hrows _ fun q => hr2 q ((hble q).trans h), fun w => ?_⟩
  · rw [hsg]
    exact hs _ _
  · rw [Fintype.card_sigma]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Fintype.card_fin]
    exact h0 q ((hble q).trans h)
  -- the norm: the `ℓ¹` norms of the cells add and Cauchy–Schwarz
  obtain ⟨wq, hwq⟩ : ∃ wq : ∀ q : Q, Fin (r q) → ℝ, wq = fun q i => w (e ⟨q, i⟩) := ⟨_, rfl⟩
  have hmv : ∀ x, (W' *ᵥ w) x = (Real.sqrt F.m.im)⁻¹ * ∑ q : Q, (W q *ᵥ wq q) x := fun x => by
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW', hwq]
    simp only [of_apply]
    rw [Equiv.symm_apply_apply]
    ring
  have hl1 : ∑ x, |(W' *ᵥ w) x| ≤ (Real.sqrt F.m.im)⁻¹ * ∑ q : Q, ∑ x, |(W q *ᵥ wq q) x| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hmv, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hcs : (∑ q : Q, ∑ x, |(W q *ᵥ wq q) x|) ^ 2 ≤
      (∑ q : Q, C * F.𝔟 ^ (bcExp + bjExp) * bq q.val) * ∑ q : Q, ∑ i, wq q i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun q _ => mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg h𝔟0.le _)) (hbq0 _))
      (fun q _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun q _ => hnorm q (wq q)
  have hwsum : ∑ q : Q, ∑ i, wq q i ^ 2 = ∑ i, w i ^ 2 := by
    rw [← Equiv.sum_comp e, Fintype.sum_sigma, hwq]
  rw [← Finset.mul_sum, hbsum, hwsum] at hcs
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 2).trans ?_
  rw [mul_pow, sq (Real.sqrt F.m.im)⁻¹, hsq]
  refine (mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hY.le)).trans_eq ?_
  ring

end AndersonEdge
