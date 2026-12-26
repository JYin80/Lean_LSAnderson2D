module

public import AndersonEdge.Sources.Stop
public import AndersonEdge.Sources.Block
public import AndersonEdge.Sources.QuotPair
public import AndersonEdge.Sources.Caps
public import Anderson2D.Flow.SourcesSteps

/-!
# One coefficient space on one unit of time

§16.3 [sub:sources-3], last step: for one space, a start at half of the ceilings at a reset node
gives the ceilings on the whole coefficient space for one unit of time, and half of them again near
its end, outside a probability `C e^{C dim − 2b₀u}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The numbers of §16.3 [sub:sources-3] for a net of radius `1/1000`: a bound
`H/8 + (3H/8)e^{−τ/5} + H/200` at the points for `τ ≥ 7/10`, extended to the space with the caps
`(21/20)H`, is at most `H/2`, and at every time of the unit the same extension stays below `H`. -/
theorem unit_numbers {H τ : ℝ} (hH : 0 < H) (hτ : 0 ≤ τ) :
    H / 8 + 3 * H / 8 * Real.exp (-τ / 5) + H / 200 + 16 / 1000 * (21 / 20 * H) < H ∧
      (7 / 10 ≤ τ →
        H / 8 + 3 * H / 8 * Real.exp (-τ / 5) + H / 200 + 16 / 1000 * (21 / 20 * H) < H / 2) := by
  have h1 : Real.exp (-τ / 5) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨by nlinarith, fun h => ?_⟩
  have h2 : Real.exp (-τ / 5) ≤ 1 / (1 + 7 / 50) := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (τ / 5)])
  nlinarith

section State

variable {l : ℕ} [NeZero l]

/-! ### The form at a state -/

/-- Ward's identity `N₀ = Im ξ*Gξ` at a state of the root domain, both orientations. -/
private theorem unit_ward {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (rev : Bool) (ξ : Site l → ℂ) :
    outN (stateData' H0 E γ p) φ 0 rev ξ = (star ξ ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ ξ)).im := by
  obtain ⟨Z, s⟩ := p
  obtain ⟨-, -, hm, -⟩ := commOps_root hH hγ hp
  have hw := srcR_ward hH hγ hp (lipW (stateData' H0 E γ (Z, s)) φ) φ rev
    (((Real.sqrt (stateData' H0 E γ (Z, s)).m)⁻¹ : ℂ) • ξ) 0 le_rfl
  have hdic := srcOut_dictionary (stateData' H0 E γ (Z, s)) hm φ 0 rev ξ ξ
  rw [hdic.1, hdic.2.2] at hw
  exact hw.1

/-- `Im ξ*Gξ ≥ 0` at every state: Ward's identity on the root domain; off it the field is `0` and
`G` is the inverse of a Hermitian matrix. -/
private theorem unit_im {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (ξ : Site l → ℂ) :
    0 ≤ (star ξ ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ ξ)).im := by
  classical
  by_cases hp : p ∈ rootDomain' H0 E γ
  · rw [← unit_ward hH hγ hp 0 false ξ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have h0 : rootField' H0 E γ p = 0 := by
      unfold rootField'
      exact dite_eq_right hp
    have hG : (stateData' H0 E γ p).G = (respHam' H0 p.1 - (E : ℂ) • 1)⁻¹ := by
      simp only [stateData', stateG', h0, fieldPencil]
      rw [show (diagonal (0 : Site l → ℂ)) = 0 from diagonal_zero, smul_zero, sub_zero]
    have hh : (respHam' H0 p.1 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
      refine (hH.1.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal (p.1 x)))).sub ?_
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [hG]
    exact (hh.inv.im_star_dotProduct_mulVec_self ξ).ge

/-- `κ|f|² ≤ B(f)` at every state. -/
private theorem unit_form_ge {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (f : Fin n → ℂ) : κ * ∑ i, ‖f i‖ ^ 2 ≤ mapForm (stateData' H0 E γ p) κ D f := by
  unfold mapForm
  linarith [unit_im hH hγ p (E := E) (D *ᵥ f)]

/-- The form is nonnegative at every state, and positive off zero. -/
private theorem unit_form {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) :
    (∀ f, 0 ≤ mapForm (stateData' H0 E γ p) κ D f) ∧
      ∀ f, f ≠ 0 → 0 < mapForm (stateData' H0 E γ p) κ D f := by
  refine ⟨fun f => le_trans (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (unit_form_ge hH hγ p κ D f), fun f hf => lt_of_lt_of_le (mul_pos hκ ?_)
    (unit_form_ge hH hγ p κ D f)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- The generator and the bracket rate of a functional depend only on its values at the states near
`(Z, s)`. -/
private theorem unit_congr {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    {Φ Ψ : RespData l → ℝ}
    (h : ∀ᶠ p in nhds (Z, s), Φ (stateData' H0 E γ p) = Ψ (stateData' H0 E γ p)) :
    genAt H0 E γ Φ Z s = genAt H0 E γ Ψ Z s ∧
      bracketAt H0 E γ Φ Z s = bracketAt H0 E γ Ψ Z s := by
  have hZ : fOf H0 E γ Φ s =ᶠ[nhds Z] fOf H0 E γ Ψ s :=
    ((continuous_id.prodMk continuous_const).tendsto' Z (Z, s) rfl).eventually h
  have hs : (fun t => fOf H0 E γ Φ t Z) =ᶠ[nhds s] fun t => fOf H0 E γ Ψ t Z :=
    ((continuous_const.prodMk continuous_id).tendsto' s (Z, s) rfl).eventually h
  constructor
  · simp only [genAt, laplacianAt, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]
  · simp only [bracketAt, hZ.fderiv_eq]

/-- `N₀` and `(Df)*(Im G)Df` have the same drift and the same bracket rate on the root domain. -/
private theorem unit_form_rate {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (f : Fin n → ℂ) :
    genAt H0 E γ (fun d => mapForm d 0 D f) Z s =
        genAt H0 E γ (fun d => outN d φ 0 false (D *ᵥ f)) Z s ∧
      bracketAt H0 E γ (fun d => mapForm d 0 D f) Z s =
        bracketAt H0 E γ (fun d => outN d φ 0 false (D *ᵥ f)) Z s := by
  refine unit_congr ?_
  filter_upwards [(((rootField_smooth' E γ hγ).1 H0 hH).1).mem_nhds hp] with p hp'
  rw [unit_ward hH hγ hp' φ false]
  unfold mapForm
  rw [zero_mul, add_zero]

/-! ### The tests and the tested variables -/

/-- At coefficients of positive form the tests with the ceilings `θH^N_j`, `θH^F_j`, `θ` are the
bounds `X ≤ θH` of the tested variables. -/
private theorem unit_point (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (j : ℕ) (rev : Bool) {g f : Fin n → ℂ}
    (hg : 0 < mapForm d κ D g) (hf : 0 < mapForm d κ D f) (HN HF : ℕ → ℝ) (θ : ℝ) :
    (outN d φ j rev (D *ᵥ f) ≤ θ * HN j * mapForm d κ D f ↔
        mapVar d κ φ D j rev g f 0 ≤ θ * varCeil HN HF j 0) ∧
      (outF d φ j rev (D *ᵥ f) ≤ θ * HF j * mapForm d κ D f ^ 2 ↔
        mapVar d κ φ D j rev g f 1 ≤ θ * varCeil HN HF j 1) ∧
      ((∀ im : Bool, |partC im (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f))| ≤
          θ * Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)) ↔
        ∀ k : Fin 6, 2 ≤ k.val → mapVar d κ φ D j rev g f k ≤ θ * varCeil HN HF j k) := by
  have hb : 0 < Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f) :=
    mul_pos (Real.sqrt_pos.2 hg) (Real.sqrt_pos.2 hf)
  have e0 : mapVar d κ φ D j rev g f 0 = outN d φ j rev (D *ᵥ f) / mapForm d κ D f := rfl
  have e1 : mapVar d κ φ D j rev g f 1 = outF d φ j rev (D *ᵥ f) / mapForm d κ D f ^ 2 := rfl
  have e2 : mapVar d κ φ D j rev g f 2 = (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)).re /
      (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)) := rfl
  have e3 : mapVar d κ φ D j rev g f 3 = -(srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)).re /
      (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)) := rfl
  have e4 : mapVar d κ φ D j rev g f 4 = (srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)).im /
      (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)) := rfl
  have e5 : mapVar d κ φ D j rev g f 5 = -(srcPair d φ j rev (D *ᵥ g) (D *ᵥ f)).im /
      (Real.sqrt (mapForm d κ D g) * Real.sqrt (mapForm d κ D f)) := rfl
  have c0 : varCeil HN HF j 0 = HN j := rfl
  have c1 : varCeil HN HF j 1 = HF j := rfl
  have c2 : varCeil HN HF j 2 = 1 := rfl
  have c3 : varCeil HN HF j 3 = 1 := rfl
  have c4 : varCeil HN HF j 4 = 1 := rfl
  have c5 : varCeil HN HF j 5 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, c0, div_le_iff₀ hf]
  · rw [e1, c1, div_le_iff₀ (pow_pos hf 2)]
  · intro h k hk
    have h1 := abs_le.1 (h false)
    have h2 := abs_le.1 (h true)
    simp only [partC, Bool.false_eq_true, ite_false, ite_true, mul_assoc] at h1 h2
    fin_cases k
    · exact absurd hk (by norm_num)
    · exact absurd hk (by norm_num)
    · exact (e2.trans_le ((div_le_iff₀ hb).2 h1.2)).trans_eq (mul_one θ).symm
    · exact (e3.trans_le ((div_le_iff₀ hb).2 (neg_le.1 h1.1))).trans_eq (mul_one θ).symm
    · exact (e4.trans_le ((div_le_iff₀ hb).2 h2.2)).trans_eq (mul_one θ).symm
    · exact (e5.trans_le ((div_le_iff₀ hb).2 (neg_le.1 h2.1))).trans_eq (mul_one θ).symm
  · intro h im
    have h2 := h 2 le_rfl
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    rw [e2, c2, mul_one, div_le_iff₀ hb] at h2
    rw [e3, c3, mul_one, div_le_iff₀ hb] at h3
    rw [e4, c4, mul_one, div_le_iff₀ hb] at h4
    rw [e5, c5, mul_one, div_le_iff₀ hb] at h5
    rw [mul_assoc]
    cases im
    · simp only [partC, Bool.false_eq_true, ite_false]
      exact abs_le.2 ⟨neg_le.1 h3, h2⟩
    · simp only [partC, ite_true]
      exact abs_le.2 ⟨neg_le.1 h5, h4⟩

/-- The three groups of tested variables. -/
private theorem unit_fin (j : ℕ) {P : Fin 6 → Prop} (h0 : 1 ≤ j → P 0) (h1 : P 1)
    (h2 : 1 ≤ j → ∀ k : Fin 6, 2 ≤ k.val → P k) (k : Fin 6) (hk : k = 1 ∨ 1 ≤ j) : P k := by
  rcases hk with rfl | hj
  · exact h1
  · by_cases h : 2 ≤ k.val
    · exact h2 hj k h
    · have : k = 0 ∨ k = 1 := by
        rcases k with ⟨k, hk6⟩
        have : k < 2 := not_le.1 h
        interval_cases k
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Fin.ext rfl)
      rcases this with rfl | rfl
      exacts [h0 hj, h1]

/-- The tests with the ceilings `θH` on the whole space are the bounds `X ≤ θH` of all tested
variables at nonzero coefficients. -/
private theorem unit_tests (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m : ℕ) {n : ℕ}
    (D : Matrix (Site l) (Fin n) ℂ) (hB : ∀ f, f ≠ 0 → 0 < mapForm d κ D f) (HN HF : ℕ → ℝ)
    (θ : ℝ) :
    MapTests d κ φ m (fun j => θ * HN j) (fun j => θ * HF j) (fun _ => θ) D ↔
      ∀ (rev : Bool) (g f : Fin n → ℂ), g ≠ 0 → f ≠ 0 → ∀ j ≤ m, ∀ k : Fin 6, (k = 1 ∨ 1 ≤ j) →
        mapVar d κ φ D j rev g f k ≤ θ * varCeil HN HF j k := by
  constructor
  · intro h rev g f hg hf j hj
    obtain ⟨p0, p1, p2⟩ := unit_point d κ φ D j rev (hB g hg) (hB f hf) HN HF θ
    obtain ⟨h0, h1, h2⟩ := h rev f j hj
    exact unit_fin j (fun h' => p0.1 (h0 h')) (p1.1 h1) fun h' => p2.1 (h2 h' g)
  · intro h rev f j hj
    have z1 : mapForm d κ D 0 = 0 := by simp [mapForm]
    have z2 : ∀ x, srcOut d φ j rev 0 x = 0 := by simp [srcOut]
    by_cases hf : f = 0
    · subst hf
      have z3 : outN d φ j rev (D *ᵥ 0) = 0 := by simp [outN, z2, l2sq]
      have z4 : outF d φ j rev (D *ᵥ 0) = 0 := by simp [outF, z2, wNorm]
      have z5 : ∀ g, srcPair d φ j rev (D *ᵥ g) (D *ᵥ 0) = 0 := fun g => by simp [srcPair]
      refine ⟨fun _ => by rw [z3, z1, mul_zero], by rw [z4, z1]; simp, fun _ g im => ?_⟩
      rw [z5, z1]
      cases im <;> simp [partC]
    · obtain ⟨p0, p1, -⟩ := unit_point d κ φ D j rev (hB f hf) (hB f hf) HN HF θ
      refine ⟨fun h' => p0.2 (h rev f f hf hf j hj 0 (Or.inr h')),
        p1.2 (h rev f f hf hf j hj 1 (Or.inl rfl)), fun h' g im => ?_⟩
      by_cases hg : g = 0
      · subst hg
        have z5 : srcPair d φ j rev (D *ᵥ 0) (D *ᵥ f) = 0 := by simp [srcPair]
        rw [z5, z1]
        cases im <;> simp [partC]
      · exact (unit_point d κ φ D j rev (hB g hg) (hB f hf) HN HF θ).2.2.2
          (fun k _ => h rev g f hg hf j hj k (Or.inr h')) im

/-- The tests are monotone in the ceilings. -/
private theorem unit_mono {d : RespData l} {κ : ℝ} {φ : Site l → ℝ} {m n : ℕ}
    {D : Matrix (Site l) (Fin n) ℂ} (hB : ∀ f, 0 ≤ mapForm d κ D f) {AN AF AA BN BF BA : ℕ → ℝ}
    (h : MapTests d κ φ m AN AF AA D) (h1 : ∀ j, AN j ≤ BN j) (h2 : ∀ j, AF j ≤ BF j)
    (h3 : ∀ j, AA j ≤ BA j) : MapTests d κ φ m BN BF BA D := by
  intro rev f j hj
  obtain ⟨a, b, c⟩ := h rev f j hj
  exact ⟨fun h' => (a h').trans (mul_le_mul_of_nonneg_right (h1 j) (hB f)),
    b.trans (mul_le_mul_of_nonneg_right (h2 j) (sq_nonneg _)),
    fun h' g im => (c h' g im).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h3 j) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))⟩

/-- `1 ≤ H` for every ceiling. -/
private theorem unit_ceil {HN HF : ℕ → ℝ} (hH : ∀ j, 1 ≤ HN j ∧ 1 ≤ HF j) (j : ℕ) (k : Fin 6) :
    1 ≤ varCeil HN HF j k := by
  fin_cases k
  exacts [(hH j).1, (hH j).2, le_rfl, le_rfl, le_rfl, le_rfl]

/-- The conclusion at one node, §16.3 [sub:sources-3]: the oscillation `1/200` of the form and the
bounds `(1/8 + (3/8)e^{−τ/5} + 1/200)H` at the points, with the caps `(21/20)H` on the space, give
the comparison of the metrics within `1/50`, the ceilings `H` on the space, and `H/2` for
`τ ≥ 7/10`. -/
private theorem unit_extend (dr ds : RespData l) {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ ∧ τ ≤ 1)
    (hR : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (dr.G *ᵥ ξ)).im) (hmass : ∀ a, 0 < ds.mass a)
    (φ : Site l → ℝ) (m : ℕ) {n N : ℕ} (D : Matrix (Site l) (Fin n) ℂ) (pt : Fin N → Fin n → ℂ)
    (hnet : IsCoeffNet (mapForm dr κ D) (1 / 1000) pt) {HN HF : ℕ → ℝ}
    (hH : ∀ j, 1 ≤ HN j ∧ 1 ≤ HF j)
    (hBs : ∀ f, f ≠ 0 → 0 < mapForm ds (κ * Real.exp (-τ / 100)) D f)
    (hosc : ∀ i, |mapForm ds 0 D (pt i) - mapForm dr 0 D (pt i)| ≤ 1 / 200)
    (hcap : ∀ (rev : Bool) (g f : Fin n → ℂ), g ≠ 0 → f ≠ 0 → ∀ j ≤ m, ∀ k : Fin 6,
      (k = 1 ∨ 1 ≤ j) → mapVar ds (κ * Real.exp (-τ / 100)) φ D j rev g f k ≤
        21 / 20 * varCeil HN HF j k)
    (hpt : ∀ (rev : Bool) (i' i : Fin N), ∀ j ≤ m, ∀ k : Fin 6, (k = 1 ∨ 1 ≤ j) →
      mapVar ds (κ * Real.exp (-τ / 100)) φ D j rev (pt i') (pt i) k ≤
        (1 / 8 + 3 / 8 * Real.exp (-τ / 5) + 1 / 200) * varCeil HN HF j k) :
    (∀ f, 49 / 50 * mapForm dr κ D f ≤ mapForm ds (κ * Real.exp (-τ / 100)) D f ∧
      mapForm ds (κ * Real.exp (-τ / 100)) D f ≤ 51 / 50 * mapForm dr κ D f) ∧
    MapTests ds (κ * Real.exp (-τ / 100)) φ m HN HF (fun _ => 1) D ∧
    (7 / 10 ≤ τ → MapTests ds (κ * Real.exp (-τ / 100)) φ m (fun j => HN j / 2)
      (fun j => HF j / 2) (fun _ => 1 / 2) D) := by
  obtain ⟨κs, hκs⟩ : ∃ κs, κs = κ * Real.exp (-τ / 100) := ⟨_, rfl⟩
  have hcmp := mapForm_compare dr ds hκ hτ ⟨by norm_num, by norm_num⟩ hR D pt hnet hosc
  rw [← hκs] at hBs hcap hpt hcmp ⊢
  have hBr : ∀ f, 0 ≤ mapForm dr κ D f := fun f => by
    unfold mapForm
    exact add_nonneg (hR _) (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hBs0 : ∀ f, 0 ≤ mapForm ds κs D f := fun f =>
    le_trans (mul_nonneg (by norm_num) (hBr f)) (hcmp f).1
  have hpt0 : ∀ i, pt i ≠ 0 := fun i h => by
    have h1 := hnet.1 i
    rw [h] at h1
    simp [mapForm] at h1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / 8 + 3 / 8 * Real.exp (-τ / 5) + 1 / 200 := ⟨_, rfl⟩
  rw [← hθ] at hpt
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hcapT := (unit_tests ds κs φ m D hBs HN HF (21 / 20)).2 hcap
  have hext := mapTests_extend dr ds hκ (by norm_num) hR hmass φ m D pt hnet
    (fun f => ⟨by linarith [(hcmp f).1, hBr f], by linarith [(hcmp f).2, hBr f]⟩)
    (fun j => 21 / 20 * HN j) (fun j => 21 / 20 * HF j) (fun _ => 21 / 20)
    (fun j => θ * HN j) (fun j => θ * HF j) (fun _ => θ) hcapT (fun rev i j hj => by
      have hi := hBs _ (hpt0 i)
      obtain ⟨p0, p1, -⟩ := unit_point ds κs φ D j rev hi hi HN HF θ
      exact ⟨fun h' => p0.2 (hpt rev i i j hj 0 (Or.inr h')),
        p1.2 (hpt rev i i j hj 1 (Or.inl rfl)),
        fun h' i' => (unit_point ds κs φ D j rev (hBs _ (hpt0 i')) hi HN HF θ).2.2.2
          fun k _ => hpt rev i' i j hj k (Or.inr h')⟩)
  have hnum := unit_numbers (H := 1) one_pos hτ.1
  have hθ' : θ + 16 / 1000 * (21 / 20) < 1 := by rw [hθ]; linarith [hnum.1]
  -- the extension with a bound `c` of the number
  have hfin : ∀ c : ℝ, θ + 16 / 1000 * (21 / 20) ≤ c →
      MapTests ds κs φ m (fun j => c * HN j) (fun j => c * HF j) (fun _ => c) D := by
    intro c hc
    refine unit_mono hBs0 hext (fun j => ?_) (fun j => ?_) fun j => ?_
    · nlinarith [(hH j).1]
    · nlinarith [(hH j).2]
    · linarith
  refine ⟨hcmp, ?_, fun h => ?_⟩
  · have h1 := hfin 1 hθ'.le
    simpa only [one_mul] using h1
  · have h1 := hfin (1 / 2) (by rw [hθ]; linarith [hnum.2 h])
    exact unit_mono hBs0 h1 (fun j => by linarith) (fun j => by linarith) fun _ => le_rfl

end State

/-! ### One step of the grid -/

/-- One step of the grid moves a tested variable by at most `1/20`: from a guard point the step has
size at most `N_g^{−(A_F+17)}` in `(Z, s)`, inside the ball of the joint caps. -/
private theorem unit_step (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (m : ℕ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng Dt : ℝ),
      GridSizes l r.γ r.g Ng r.x N0 AF Dt → |r.E| ≤ 4 → r.gp.q = q →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      ∀ ω i, (r.st ω (i + 1)).1 = true →
      ∀ (dim : ℕ) (D : Matrix (Site l) (Fin dim) ℂ) (K₀ s₀ : ℝ), 0 < K₀ →
        (∀ f, l2sq (D *ᵥ f) ≤ (l : ℝ) ^ 4 * srcKap K₀ s₀ (r.t i) * ∑ i, ‖f i‖ ^ 2) →
      ∀ (φ : Site l → ℝ) (g f : Fin dim → ℂ) (j : ℕ) (rev : Bool) (k : Fin 6), IsLip φ → j ≤ m →
        g ≠ 0 → f ≠ 0 →
        mapVar (r.dat ω (i + 1)) (srcKap K₀ s₀ (r.t (i + 1))) φ D j rev g f k ≤
          mapVar (r.dat ω i) (srcKap K₀ s₀ (r.t i)) φ D j rev g f k + 1 / 20 := by
  obtain ⟨c, hc, a₀, a₂, C, h⟩ := mapVar_jointCap q hq aH m
  refine ⟨max a₀ 0 + max a₂ 0 + 2, fun AF hAF => ⟨max 1 (max (1 / c) (20 * |C|)), ?_⟩⟩
  intro l _ n Ωs _ r Ng Dt hsz hE hgp hB hT ω i hi dim D K₀ s₀ hK₀ hsize φ g f j rev k hφ hj hg hf
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, hx1, -, hxN⟩ := hsz
  obtain ⟨-, hguard, hdraw, hstep⟩ := sourcesSteps_alive_succ r ω i hi
  obtain ⟨A0, hA0d⟩ : ∃ A, A = max a₀ 0 := ⟨_, rfl⟩
  obtain ⟨A2, hA2d⟩ : ∃ A, A = max a₂ 0 := ⟨_, rfl⟩
  rw [← hA0d, ← hA2d] at hAF
  have hA0 : 0 ≤ A0 := hA0d ▸ le_max_right _ _
  have hA2 : 0 ≤ A2 := hA2d ▸ le_max_right _ _
  have ha0 : a₀ ≤ A0 := hA0d ▸ le_max_left _ _
  have ha2 : a₂ ≤ A2 := hA2d ▸ le_max_left _ _
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  obtain ⟨V, hV⟩ : ∃ V, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := hV ▸ one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  have hNg1 : 1 ≤ Ng := (le_max_left _ _).trans hN0
  have hNg0 : 0 < Ng := by linarith
  have hcN : 1 / c ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hCN : 20 * |C| ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN0
  rw [← hV] at hlN hγV
  have hexp : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → Ng ^ e₁ ≤ Ng ^ e₂ := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le hNg1 h
  -- the caps at the guard point
  have hcp := derivCaps_guard_capped r ω (r.k₀ + i) _ hguard
  rw [hgp, ← hV] at hcp
  have hcap := h l (r.H0 ω) r.E r.γ V (r.t i) (r.st ω i).2 (hV ▸ hB ω) hE hγ hγ1 hV1 hγV hV.ge
    (sourcesSteps_time_nonneg _ _) (by
      have h1 := (sourcesSteps_time_le r.g (r.k₀ + i)).trans hT
      rw [hV]
      exact h1) hcp dim D K₀ s₀ hK₀ (fun f => by
      rw [hV, ← pow_mul]
      exact hsize f) φ g f j rev k hφ hj hg hf
  -- the size of the step
  obtain ⟨hΔ0, hΔm, hv⟩ := sourcesSteps_step r.g r.γ hγ hγ1 (r.k₀ + i)
  have hΔN := hΔm.trans hmesh
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Ng ^ (-(AF + 17)) := ⟨_, rfl⟩
  have hs' : |r.t (i + 1) - r.t i| ≤ δ := by
    have e : r.t (i + 1) = gridTime r.g (r.k₀ + i + 1) := by simp only [Run.t, Nat.add_assoc]
    have e' : r.t i = gridTime r.g (r.k₀ + i) := by simp only [Run.t]
    rw [e, e', abs_of_nonneg hΔ0, hδ]
    exact hΔN.trans (hexp _ _ (by linarith))
  have hx0 : 0 < r.x := by linarith
  have hZ' : ‖(r.st ω (i + 1)).2 - (r.st ω i).2‖ ≤ δ := by
    have hxs : r.x ≤ Ng ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hxN
    have hvs : Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) ≤ Ng ^ (-(AF + 18)) := by
      calc Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) ≤ Real.sqrt (Ng ^ (-(2 * AF + 36))) :=
            Real.sqrt_le_sqrt (hv.trans hΔN)
        _ = Ng ^ (-(AF + 18)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNg0.le]
            ring_nf
    rw [hstep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ Ng ^ (-(AF + 18)) * Ng ^ (1 / 2 : ℝ) :=
          mul_le_mul hvs (((pi_norm_le_iff_of_nonneg hx0.le).2 fun y => by
            rw [Real.norm_eq_abs]
            exact hdraw y).trans hxs) (norm_nonneg _) (Real.rpow_nonneg hNg0.le _)
      _ = Ng ^ (-(AF + 18) + 1 / 2) := (Real.rpow_add hNg0 _ _).symm
      _ ≤ δ := by rw [hδ]; exact hexp _ _ (by linarith)
  have hNi : Ng ^ (-1 : ℝ) = Ng⁻¹ := Real.rpow_neg_one Ng
  -- the step lies in the ball of the caps
  have hδr : δ ≤ c * V ^ (-a₀) := by
    have h1 : δ ≤ Ng ^ (-A0) * Ng⁻¹ := by
      rw [hδ, ← hNi, ← Real.rpow_add hNg0]
      exact hexp _ _ (by linarith)
    have h2 : Ng ^ (-A0) ≤ V ^ (-A0) := Real.rpow_le_rpow_of_nonpos hV0 hlN (by linarith)
    have h3 : V ^ (-A0) ≤ V ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h4 : Ng⁻¹ ≤ c := by
      rw [div_le_iff₀ hc] at hcN
      rw [inv_le_iff_one_le_mul₀ hNg0]
      linarith
    calc δ ≤ Ng ^ (-A0) * Ng⁻¹ := h1
      _ ≤ V ^ (-a₀) * c := mul_le_mul (h2.trans h3) h4 (by positivity) (by positivity)
      _ = c * V ^ (-a₀) := mul_comm _ _
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hKδ : C * V ^ a₂ * δ ≤ 1 / 20 := by
    have h1 : C * V ^ a₂ ≤ |C| * Ng ^ A2 := mul_le_mul (le_abs_self C)
      ((Real.rpow_le_rpow_of_exponent_le hV1 ha2).trans (Real.rpow_le_rpow hV0.le hlN hA2))
      (by positivity) (abs_nonneg _)
    have h2 : Ng ^ A2 * δ ≤ Ng⁻¹ := by
      rw [hδ, ← hNi, ← Real.rpow_add hNg0]
      exact hexp _ _ (by linarith)
    calc C * V ^ a₂ * δ ≤ |C| * Ng ^ A2 * δ := mul_le_mul_of_nonneg_right h1 hδ0
      _ = |C| * (Ng ^ A2 * δ) := by ring
      _ ≤ |C| * Ng⁻¹ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ 1 / 20 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hNg0]
          linarith
  -- the mean value inequality
  obtain ⟨F, hF⟩ : ∃ F : (Site l → ℝ) × ℝ → ℝ, F = fun p =>
    mapVar (stateData' (r.H0 ω) r.E r.γ p) (srcKap K₀ s₀ p.2) φ D j rev g f k := ⟨_, rfl⟩
  rw [← hF] at hcap
  have hball : ∀ p ∈ Metric.closedBall ((r.st ω i).2, r.t i) δ, ContDiffAt ℝ 3 F p ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F p‖ ≤ C * V ^ a₂ := by
    rintro ⟨Z, s⟩ hp
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq] at hp
    exact hcap Z s (hp.1.trans hδr) (hp.2.trans hδr)
  have hmem : ((r.st ω (i + 1)).2, r.t (i + 1)) ∈ Metric.closedBall ((r.st ω i).2, r.t i) δ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
    exact ⟨hZ', hs'⟩
  have hmv := (convex_closedBall ((r.st ω i).2, r.t i) δ).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := F) (C := C * V ^ a₂)
    (fun p hp => (hball p hp).1.differentiableAt (by norm_num)) (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hball p hp).2 1 (by simp)) (Metric.mem_closedBall_self hδ0) hmem
  have hK0 : 0 ≤ C * V ^ a₂ :=
    (norm_nonneg _).trans ((hball _ (Metric.mem_closedBall_self hδ0)).2 1 (by simp))
  have hd := hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at hd
  have h1 := (le_abs_self _).trans (hmv.trans ((mul_le_mul_of_nonneg_left hd hK0).trans hKδ))
  have e1 : F ((r.st ω (i + 1)).2, r.t (i + 1)) =
      mapVar (r.dat ω (i + 1)) (srcKap K₀ s₀ (r.t (i + 1))) φ D j rev g f k := by
    rw [hF]
    simp only [Run.dat]
  have e2 : F ((r.st ω i).2, r.t i) =
      mapVar (r.dat ω i) (srcKap K₀ s₀ (r.t i)) φ D j rev g f k := by
    rw [hF]
    simp only [Run.dat]
  rw [e1, e2] at h1
  linarith

section Meas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-! ### Measurability at the reset -/

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem unit_drawAt (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run is adapted: the potential and the alive event at the relative index `m` are
measurable at the node `k₀ + m`. -/
private theorem unit_st (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  have hguard := stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV
    r.gp.K40 ((l : ℝ) ^ 2) 40 r.g
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      unit_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The Gram matrix is Borel in the resolvent and the map. -/
private theorem unit_gram_state {α : Type*} [MeasurableSpace α] {d : α → RespData l} (κ : ℝ)
    {dim : ℕ} {D : α → Matrix (Site l) (Fin dim) ℂ} (hG : Measurable fun a => (d a).G)
    (hD : Measurable D) : Measurable fun a => mapGram (d a) κ (D a) := by
  have hGe : ∀ x z, Measurable fun a => (d a).G x z := fun x z => hG.eval_matrix
  have hDe : ∀ x z, Measurable fun a => D a x z := fun x z => hD.eval_matrix
  have hst : ∀ {F : α → ℂ}, Measurable F → Measurable fun a => star (F a) :=
    fun hF => continuous_star.measurable.comp hF
  refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
  have e : ∀ ω, mapGram (d ω) κ (D ω) a b = (∑ x, (∑ z, star (D ω z a) *
      ((2 * Complex.I)⁻¹ * ((d ω).G z x - star ((d ω).G x z)))) * D ω x b) +
        (κ : ℂ) * (1 : Matrix (Fin dim) (Fin dim) ℂ) a b := fun ω => by
    simp only [mapGram, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      conjTranspose_apply, smul_eq_mul]
  simp only [e]
  refine Measurable.add (Finset.measurable_sum _ fun x _ => Measurable.mul
    (Finset.measurable_sum _ fun z _ => (hst (hDe _ _)).mul (measurable_const.mul
      ((hGe _ _).sub (hst (hGe _ _))))) (hDe _ _)) measurable_const

/-- The Gram matrix of the form at the relative index `j` is measurable at its node for a map which
is. -/
private theorem unit_gram (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (j : ℕ) (κ : ℝ) {dim : ℕ}
    {D : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin dim) ℂ}
    (hD : Measurable[gridPast (r.k₀ + j)] D) :
    Measurable[gridPast (r.k₀ + j)] fun ω => mapGram (r.dat ω j) κ (D ω) := by
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hZ := (unit_st r hγ hbase hz j).1
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) :=
    hH.prodMk (hZ.prodMk measurable_const)
  have h1 : Measurable fun ω => (r.dat ω j).G := by
    have h2 := hG.comp hq
    simp only [Function.comp_def] at h2
    simp only [Run.dat, stateData']
    exact h2
  exact unit_gram_state κ h1 hD

/-! ### The nodes up to the first contact -/

/-- The regularizer at `s` from the one at `a`. -/
private theorem unit_kap (K₀ r a s : ℝ) :
    srcKap K₀ r s = srcKap K₀ r a * Real.exp (-(s - a) / 100) := by
  unfold srcKap
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- For one history: with the ceilings before `σ`, one step of size `1/20`, and the bounds at the
points up to `σ`, the comparison of the metrics, the ceilings, and the half ceilings from `7/10` on
hold at every alive node of the unit up to `σ`, §16.3 [sub:sources-3]. -/
private theorem unit_node (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (hH0 : RealSym (r.H0 ω))
    (hγ : 0 < r.γ) (φ : Site l → ℝ) (m dim jb σ N : ℕ) (D : Matrix (Site l) (Fin dim) ℂ)
    {K₀ s₀ : ℝ} (hK₀ : 0 < K₀) {HN HF : ℕ → ℝ} (hH : ∀ j, 1 ≤ HN j ∧ 1 ≤ HF j)
    (pt : Fin N → Fin dim → ℂ)
    (hnet : IsCoeffNet (mapForm (r.dat ω jb) (srcKap K₀ s₀ (r.t jb)) D) (1 / 1000) pt)
    (hdom : ∀ i, (r.st ω (i + 1)).1 = true →
      ((r.st ω (i + 1)).2, r.t (i + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ)
    (hstep : ∀ i < σ, (r.st ω (i + 1)).1 = true → ∀ (g f : Fin dim → ℂ) (j : ℕ) (rev : Bool)
      (k : Fin 6), j ≤ m → g ≠ 0 → f ≠ 0 →
        mapVar (r.dat ω (i + 1)) (srcKap K₀ s₀ (r.t (i + 1))) φ D j rev g f k ≤
          mapVar (r.dat ω i) (srcKap K₀ s₀ (r.t i)) φ D j rev g f k + 1 / 20)
    (htests : ∀ i < σ, jb ≤ i →
      MapTests (r.dat ω i) (srcKap K₀ s₀ (r.t i)) φ m HN HF (fun _ => 1) D)
    (hosc : ∀ j ≤ σ, jb ≤ j → r.t j ≤ r.t jb + 1 → (r.st ω j).1 = true → ∀ i,
      |mapForm (r.dat ω j) 0 D (pt i) - mapForm (r.dat ω jb) 0 D (pt i)| ≤ 1 / 200)
    (hpt : ∀ j ≤ σ, jb ≤ j → r.t j ≤ r.t jb + 1 → (r.st ω j).1 = true →
      ∀ (rev : Bool) (i' i : Fin N), ∀ a ≤ m, ∀ k : Fin 6, (k = 1 ∨ 1 ≤ a) →
        mapVar (r.dat ω j) (srcKap K₀ s₀ (r.t j)) φ D a rev (pt i') (pt i) k ≤
          varCeil HN HF a k / 8 + 3 * varCeil HN HF a k / 8 *
            Real.exp (-(r.t j - r.t jb) / 5) + 3 * (1 / 600) * varCeil HN HF a k)
    (hstart : MapTests (r.dat ω jb) (srcKap K₀ s₀ (r.t jb)) φ m (fun j => HN j / 2)
      (fun j => HF j / 2) (fun _ => 1 / 2) D) :
    ∀ j ≤ σ, jb ≤ j → r.t j ≤ r.t jb + 1 → (r.st ω j).1 = true →
      (∀ f, 49 / 50 * mapForm (r.dat ω jb) (srcKap K₀ s₀ (r.t jb)) D f ≤
          mapForm (r.dat ω j) (srcKap K₀ s₀ (r.t j)) D f ∧
        mapForm (r.dat ω j) (srcKap K₀ s₀ (r.t j)) D f ≤
          51 / 50 * mapForm (r.dat ω jb) (srcKap K₀ s₀ (r.t jb)) D f) ∧
      MapTests (r.dat ω j) (srcKap K₀ s₀ (r.t j)) φ m HN HF (fun _ => 1) D ∧
      (r.t jb + 7 / 10 ≤ r.t j → MapTests (r.dat ω j) (srcKap K₀ s₀ (r.t j)) φ m
        (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) D) := by
  have hκ : ∀ s, 0 < srcKap K₀ s₀ s := fun s => mul_pos hK₀ (Real.exp_pos _)
  have hB := fun j => unit_form (E := r.E) hH0 hγ ((r.st ω j).2, r.t j) (hκ (r.t j)) D
  have hB' : ∀ j, (∀ f, 0 ≤ mapForm (r.dat ω j) (srcKap K₀ s₀ (r.t j)) D f) ∧
      ∀ f, f ≠ 0 → 0 < mapForm (r.dat ω j) (srcKap K₀ s₀ (r.t j)) D f := hB
  intro j hjσ hjb htj halive
  rcases hjb.eq_or_lt with rfl | hlt
  · refine ⟨fun f => ⟨by linarith [(hB' jb).1 f], by linarith [(hB' jb).1 f]⟩, ?_, fun _ => hstart⟩
    exact unit_mono (hB' jb).1 hstart (fun j => by linarith [(hH j).1])
      (fun j => by linarith [(hH j).2]) fun _ => by norm_num
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hiσ : i < σ := by omega
  have htest := htests i hiσ (by omega)
  have hvar := (unit_tests (r.dat ω i) _ φ m D (hB' i).2 HN HF 1).1
    (by simpa only [one_mul] using htest)
  have ht0 : 0 ≤ r.t (i + 1) - r.t jb :=
    sub_nonneg.2 (sourcesSteps_time_mono r.g (Nat.add_le_add_left hjb _))
  have hmass : ∀ a, 0 < (r.dat ω (i + 1)).mass a :=
    sourcesSteps_mass_pos hH0 hγ (hdom i halive)
  have h := unit_extend (r.dat ω jb) (r.dat ω (i + 1)) (hκ (r.t jb))
    (τ := r.t (i + 1) - r.t jb) ⟨ht0, by linarith⟩
    (unit_im (E := r.E) hH0 hγ ((r.st ω jb).2, r.t jb)) hmass φ m D pt hnet hH
  rw [← unit_kap] at h
  obtain ⟨h1, h2, h3⟩ := h (hB' (i + 1)).2 (hosc (i + 1) hjσ hjb htj halive)
    (fun rev g f hg hf a ha k hk => by
      have b1 := hstep i hiσ halive g f a rev k ha hg hf
      have b2 := hvar rev g f hg hf a ha k hk
      have b3 := unit_ceil hH a k
      linarith)
    (fun rev i' i₁ a ha k hk =>
      (hpt (i + 1) hjσ hjb htj halive rev i' i₁ a ha k hk).trans_eq (by ring))
  exact ⟨h1, h2, fun h => h3 (by linarith)⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An alive node has only alive nodes before it. -/
private theorem unit_alive (r : Run l n Ωs)
    (ω : GridSpace (Site l) n Ωs) {i j : ℕ} (hij : i ≤ j) (h : (r.st ω j).1 = true) :
    (r.st ω i).1 = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih (sourcesSteps_alive_succ r ω j h).1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A bad node of the unit up to `τ` is impossible when the bounds of `unit_node` hold up to the
first contact `σ`: at `σ` the ceilings and the comparison would be strict, §16.3
[sub:sources-3]. -/
private theorem unit_contact (L : Leg l n Ωs) (τ : GridSpace (Site l) n Ωs → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hH0 : RealSym (L.H0 ω)) (hγ : 0 < L.γ) (φ : Site l → ℝ)
    (m dim jb : ℕ) (D : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin dim) ℂ) {K₀ s₀ : ℝ}
    (hK₀ : 0 < K₀) {HN HF : ℕ → ℝ} (hτ : τ ω ≤ L.nT)
    (hgood : ∀ j ≤ firstBad (mapStopBad L τ K₀ s₀ φ m HN HF (fun _ => 1) D jb) L.nT ω, jb ≤ j →
      L.t j ≤ L.t jb + 1 → (L.st ω j).1 = true →
      (∀ f, 49 / 50 * mapForm (L.dat ω jb) (srcKap K₀ s₀ (L.t jb)) (D ω) f ≤
          mapForm (L.dat ω j) (srcKap K₀ s₀ (L.t j)) (D ω) f ∧
        mapForm (L.dat ω j) (srcKap K₀ s₀ (L.t j)) (D ω) f ≤
          51 / 50 * mapForm (L.dat ω jb) (srcKap K₀ s₀ (L.t jb)) (D ω) f) ∧
      MapTests (L.dat ω j) (srcKap K₀ s₀ (L.t j)) φ m HN HF (fun _ => 1) (D ω) ∧
      (L.t jb + 7 / 10 ≤ L.t j → MapTests (L.dat ω j) (srcKap K₀ s₀ (L.t j)) φ m
        (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) (D ω))) {j : ℕ} (hjτ : j ≤ τ ω)
    (hjb : jb ≤ j) (htj : L.t j ≤ L.t jb + 1) (halive : (L.st ω j).1 = true) :
    MapTests (L.dat ω j) (srcKap K₀ s₀ (L.t j)) φ m HN HF (fun _ => 1) (D ω) ∧
      (L.t jb + 7 / 10 ≤ L.t j → MapTests (L.dat ω j) (srcKap K₀ s₀ (L.t j)) φ m
        (fun j => HN j / 2) (fun j => HF j / 2) (fun _ => 1 / 2) (D ω)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = firstBad (mapStopBad L τ K₀ s₀ φ m HN HF (fun _ => 1) D jb) L.nT ω :=
    ⟨_, rfl⟩
  rw [← hσ] at hgood
  by_cases hj : j ≤ σ
  · exact (hgood j hj hjb htj halive).2
  exfalso
  have hσj : σ < j := not_le.1 hj
  rcases (firstBad_le_iff (mapStopBad L τ K₀ s₀ φ m HN HF (fun _ => 1) D jb) L.nT ω σ).1 hσ.ge
    with h | ⟨i, hiσ, hiT, hbad⟩
  · omega
  have hi : i = σ := le_antisymm hiσ
    (hσ ▸ (firstBad_le_iff _ _ ω i).2 (Or.inr ⟨i, le_rfl, hiT, hbad⟩))
  subst hi
  rcases hbad with h | ⟨hjbi, h⟩
  · omega
  obtain ⟨h1, h2, -⟩ := hgood i le_rfl hjbi
    ((sourcesSteps_time_mono L.g (Nat.add_le_add_left hσj.le _)).trans htj)
    (unit_alive L.toRun ω hσj.le halive)
  refine h ⟨h2, fun f => ?_⟩
  have h3 : 0 ≤ mapForm (L.dat ω jb) (srcKap K₀ s₀ (L.t jb)) (D ω) f :=
    (unit_form (E := L.E) hH0 hγ ((L.st ω jb).2, L.t jb) (mul_pos hK₀ (Real.exp_pos _)) (D ω)).1 f
  exact ⟨by linarith [(h1 f).1], by linarith [(h1 f).2]⟩

end Meas

/-! ### Sizes and counts -/

/-- The high tests of an admissible stop satisfy the conditions of the library on the schedule. -/
private theorem unit_valid {S : LegStop} {low : Finset ℕ} (hS : S.Ok low) : S.sc.Valid S.δ 1 :=
  ⟨hS.order.1, Or.inl rfl, hS.weight.1, fun _ => rfl,
    fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne,
    fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne, continuous_const,
    fun _ _ _ => le_rfl, ⟨S.Amp, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩, le_rfl, fun _ => hS.amp.1,
    hS.weight.2.1, hS.weight.2.2⟩

/-- The number of events of one unit, `12(m+1)N² + N` with `N ≤ (2001²)^{dim}` points, against
`C_n e^{C_n dim}`. -/
private theorem unit_count (m dim N : ℕ) (hN : (N : ℝ) ≤ ((1 + 2 / (1 / 1000 : ℝ)) ^ 2) ^ dim) :
    12 * ((m : ℝ) + 1) * (N : ℝ) ^ 2 * 2 + N * 2 ≤
      (26 * ((m : ℝ) + 1) + 31) * Real.exp ((26 * ((m : ℝ) + 1) + 31) * dim) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h) two_ne_zero
  have h2 : (N : ℝ) ^ 2 ≤ Real.exp (31 * dim) := by
    have h3 : ((1 + 2 / (1 / 1000 : ℝ)) ^ 2) ^ 2 ≤ Real.exp 31 := by
      rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 31)
      norm_num
    calc (N : ℝ) ^ 2 ≤ (((1 + 2 / (1 / 1000 : ℝ)) ^ 2) ^ dim) ^ 2 := pow_le_pow_left₀ hN0 hN 2
      _ = (((1 + 2 / (1 / 1000 : ℝ)) ^ 2) ^ 2) ^ dim := pow_right_comm _ _ _
      _ ≤ Real.exp 31 ^ dim := pow_le_pow_left₀ (by positivity) h3 dim
      _ = Real.exp (31 * dim) := by rw [← Real.exp_natCast_mul, mul_comm]
  have h4 : Real.exp (31 * dim) ≤ Real.exp ((26 * ((m : ℝ) + 1) + 31) * dim) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  calc 12 * ((m : ℝ) + 1) * (N : ℝ) ^ 2 * 2 + N * 2 ≤ 26 * ((m : ℝ) + 1) * (N : ℝ) ^ 2 := by
        nlinarith
    _ ≤ (26 * ((m : ℝ) + 1) + 31) * Real.exp ((26 * ((m : ℝ) + 1) + 31) * dim) :=
        mul_le_mul (by linarith) (h2.trans h4) (sq_nonneg _) (by positivity)

/-- The size condition at the last node of the interval gives the one of the caps at every time up
to `1 + log L²`, for `L² ≥ 4`. -/
private theorem unit_size {l : ℕ} (hl : (4 : ℝ) ≤ (l : ℝ) ^ 2) {K₀ r T s q S : ℝ} (hK₀ : 0 < K₀)
    (hT : 0 ≤ T) (hs : s ≤ pVol l) (hS : 0 ≤ S) (h : q ≤ (l : ℝ) ^ 2 * srcKap K₀ r T * S) :
    q ≤ (l : ℝ) ^ 4 * srcKap K₀ r s * S := by
  obtain ⟨V, hV⟩ : ∃ V, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  unfold pVol at hs
  rw [show (l : ℝ) ^ 4 = ((l : ℝ) ^ 2) ^ 2 by ring]
  rw [← hV] at hl h hs ⊢
  have hV0 : 0 < V := by linarith
  have hlog : 1 ≤ Real.log V := by
    rw [Real.le_log_iff_exp_le hV0]
    linarith [Real.exp_one_lt_d9]
  have h1 : srcKap K₀ r T ≤ V * srcKap K₀ r s := by
    unfold srcKap
    have e : V * (K₀ * Real.exp (-(s - r) / 100)) =
        K₀ * Real.exp (Real.log V + -(s - r) / 100) := by
      rw [Real.exp_add, Real.exp_log hV0]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK₀.le
  calc q ≤ V * srcKap K₀ r T * S := h
    _ ≤ V * (V * srcKap K₀ r s) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hV0.le) hS
    _ = V ^ 2 * srcKap K₀ r s * S := by ring

/-- One coefficient space on one unit of time, §16.3 [sub:sources-3]: `b₀` and `C` depend on the
constants of the stop, the low bounds and the order `m`, not on the dimension, the map, `K₀`, or the
power `Dt` of the grid. The tests are on the whole coefficient space, both orientations. -/
theorem src_unit (S : LegStop) (low : Finset ℕ) (hS : S.Ok low) (KV KJ : ℝ) (ν m : ℕ)
    (hk : 2 * m + 200 < S.k) (HN HF : ℕ → ℝ) (hH : ∀ j, 1 ≤ HN j ∧ 1 ≤ HF j)
    (hc : CeilOK S.gp S.sc KV KJ ν m HN HF) :
    ∃ b₀ Cn ε : ℝ, 0 < b₀ ∧ 0 < Cn ∧ 0 < ε ∧ ∀ (c : LegLow) (Dt : ℝ), 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (τ : GridSpace (Site l) n Ωs → ℕ), L.Adm c ε N0 AF Dt → SrcStop S KV KJ ν L τ →
      ∀ φ : Site l → ℝ, IsLip φ → ∀ (dim jb : ℕ)
        (D : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin dim) ℂ) (K₀ r : ℝ), jb ≤ L.nT →
        Measurable[gridPast (L.k₀ + jb)] D → 0 < K₀ →
        (∀ ω f, l2sq (D ω *ᵥ f) ≤ (l : ℝ) ^ 2 * srcKap K₀ r (L.t L.nT) * ∑ i, ‖f i‖ ^ 2) →
      gridMeasure P (L.A ∩ {ω | (L.st ω jb).1 = true ∧
          MapTests (L.dat ω jb) (srcKap K₀ r (L.t jb)) φ m (fun j => HN j / 2) (fun j => HF j / 2)
            (fun _ => 1 / 2) (D ω) ∧
          ∃ j ≤ τ ω, jb ≤ j ∧ L.t j ≤ L.t jb + 1 ∧ (L.st ω j).1 = true ∧
            ¬ (MapTests (L.dat ω j) (srcKap K₀ r (L.t j)) φ m HN HF (fun _ => 1) (D ω) ∧
              (L.t jb + 7 / 10 ≤ L.t j →
                MapTests (L.dat ω j) (srcKap K₀ r (L.t j)) φ m (fun j => HN j / 2)
                  (fun j => HF j / 2) (fun _ => 1 / 2) (D ω)))}) ≤
        ENNReal.ofReal (Cn * Real.exp (Cn * dim - 2 * b₀ * L.uSize)) * gridMeasure P L.A := by
  have hq : 0 ≤ S.gp.q ∧ S.gp.q < 1 := ⟨hS.guard.1.le, hS.guard.2.1⟩
  obtain ⟨γc, CH, hγc, hCH, hQ⟩ := hc
  obtain ⟨C0, hC0, hrate⟩ := srcN0_rate KV KJ ν S.gp S.sc S.δ 1 (unit_valid hS) hq
  have hHF : 0 < HF 0 := lt_of_lt_of_le one_pos (hH 0).2
  obtain ⟨co, γo, hco, hγo, h2⟩ := map_osc (C0 * (21 / 20)) (C0 * (HF 0 * (21 / 20) ^ 2))
    (by positivity) (by positivity)
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = min ((1 / 600 : ℝ) ^ 2 / (4 * CH)) co := ⟨_, rfl⟩
  have hbb0 : 0 < bb := hbb ▸ lt_min (by positivity) hco
  have hbb1 : bb ≤ (1 / 600 : ℝ) ^ 2 / (4 * CH) := hbb ▸ min_le_left _ _
  have hbb2 : bb ≤ co := hbb ▸ min_le_right _ _
  refine ⟨bb / 2, 26 * ((m : ℝ) + 1) + 31, min (min γc γo) (1 / 2), by positivity, by positivity,
    lt_min (lt_min hγc hγo) (by norm_num), fun c Dt hDt => ?_⟩
  -- the constants of the grid
  obtain ⟨A1, h1⟩ := map_block (1 + 2 * m) CH (1 / 600) Dt (by positivity) hCH (by norm_num) hDt
  obtain ⟨A2, h2⟩ := h2 c.aH S.gp.q Dt hq hDt
  obtain ⟨A3, h3⟩ := mapVar_derivCap S.gp.q hq c.aH m
  obtain ⟨A4, h4⟩ := sourcesSteps_dom S.gp.q c.aH hq
  obtain ⟨A5, h5⟩ := unit_step S.gp.q hq c.aH m
  refine ⟨max (max A1 A2) (max A3 (max A4 A5)), fun AF hAF => ?_⟩
  obtain ⟨⟨hA1, hA2⟩, hA3, hA4, hA5⟩ : (A1 ≤ AF ∧ A2 ≤ AF) ∧ A3 ≤ AF ∧ A4 ≤ AF ∧ A5 ≤ AF := by
    simpa only [max_le_iff] using hAF
  obtain ⟨N1, h1⟩ := h1 AF hA1
  obtain ⟨N2, h2⟩ := h2 AF hA2
  obtain ⟨N3, h3⟩ := h3 AF hA3
  obtain ⟨N4, h4⟩ := h4 AF hA4
  obtain ⟨N5, h5⟩ := h5 AF hA5
  refine ⟨max (max N1 N2) (max N3 (max N4 N5)), ?_⟩
  intro l _ n Ωs _ P _ L τ hL hτ φ hφ dim jb D K₀ r hjb hDm hK₀ hsize
  -- the sizes
  have hsz := hL.grid
  obtain ⟨⟨hN1, hN2⟩, hN3, hN4, hN5⟩ :
      (N1 ≤ L.Ng ∧ N2 ≤ L.Ng) ∧ N3 ≤ L.Ng ∧ N4 ≤ L.Ng ∧ N5 ≤ L.Ng := by
    simpa only [max_le_iff] using hsz.2.2.2.1
  have hG : ∀ N, N ≤ L.Ng → GridSizes l L.γ L.g L.Ng L.x N AF Dt := fun N hN =>
    ⟨hsz.1, hsz.2.1, hsz.2.2.1, hN, hsz.2.2.2.2⟩
  have hγ : 0 < L.γ := hsz.1
  have hε : (0 : ℝ) < min (min γc γo) (1 / 2) := lt_min (lt_min hγc hγo) (by norm_num)
  obtain ⟨hu1, hu2, -⟩ := L.sizes hε hL
  have hγε : L.γ ≤ min (min γc γo) (1 / 2) := by
    unfold Leg.uSize at hu1
    exact (one_div_le_one_div hε hγ).1 hu1
  have hγ1 : L.γ ≤ γc := hγε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 : L.γ ≤ γo := hγε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hl4 : (4 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have h6 : (2 : ℝ) ≤ L.uSize := by
      refine le_trans ?_ hu1
      rw [le_div_iff₀ hε]
      linarith [min_le_right (min γc γo) (1 / 2)]
    nlinarith
  have hgp : L.gp.q = S.gp.q := by rw [hτ.gp_eq]
  have hsum : ∀ f : Fin dim → ℂ, 0 ≤ ∑ i, ‖f i‖ ^ 2 := fun f =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hκ : ∀ s, 0 < srcKap K₀ r s := fun s => mul_pos hK₀ (Real.exp_pos _)
  have hsize4 : ∀ ω k f, l2sq (D ω *ᵥ f) ≤
      (l : ℝ) ^ 4 * srcKap K₀ r (gridTime L.g k) * ∑ i, ‖f i‖ ^ 2 := fun ω k f =>
    unit_size hl4 hK₀ (sourcesSteps_time_nonneg L.g _)
      ((sourcesSteps_time_le L.g k).trans hL.time) (hsum f) (hsize ω f)
  -- the net at the reset
  obtain ⟨N, pt, hN, hptm, hnet⟩ := mapNet_exists (ϱ := 1 / 1000) (by norm_num) dim
  obtain ⟨f, hf⟩ : ∃ f : Fin N → GridSpace (Site l) n Ωs → Fin dim → ℂ, f = fun i ω =>
    pt i (mapGram (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω)) := ⟨_, rfl⟩
  have hfm : ∀ i, Measurable[gridPast (L.k₀ + jb)] (f i) := fun i => by
    rw [hf]
    exact (hptm i).comp (unit_gram L.toRun hγ hL.base hL.meas_z jb _ hDm)
  have hfnet : ∀ ω, IsCoeffNet (mapForm (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω)) (1 / 1000)
      fun i => f i ω := fun ω => by
    rw [hf]
    exact hnet l (L.dat ω jb) _ (D ω) (hκ _)
      (unit_im (E := L.E) (hL.base.2 ω) hγ ((L.st ω jb).2, L.t jb))
  have hf1 : ∀ i ω, mapForm (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω) (f i ω) = 1 :=
    fun i ω => (hfnet ω).1 i
  have hf0 : ∀ i ω, f i ω ≠ 0 := fun i ω h => by
    have h6 := hf1 i ω
    rw [h] at h6
    simp [mapForm] at h6
  have hfsize : ∀ i ω, l2sq (D ω *ᵥ f i ω) ≤ (l : ℝ) ^ 2 := fun i ω => by
    have h6 : srcKap K₀ r (L.t L.nT) * ∑ a, ‖f i ω a‖ ^ 2 ≤ 1 := by
      have h7 : srcKap K₀ r (L.t L.nT) ≤ srcKap K₀ r (L.t jb) := by
        have h8 := sourcesSteps_time_mono L.g (Nat.add_le_add_left hjb L.k₀)
        have h9 : L.t jb ≤ L.t L.nT := h8
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK₀.le
      have h8 := unit_form_ge (E := L.E) (hL.base.2 ω) hγ ((L.st ω jb).2, L.t jb)
        (srcKap K₀ r (L.t jb)) (D ω) (f i ω)
      have h9 : mapForm (stateData' (L.H0 ω) L.E L.γ ((L.st ω jb).2, L.t jb))
        (srcKap K₀ r (L.t jb)) (D ω) (f i ω) = 1 := hf1 i ω
      rw [h9] at h8
      exact (mul_le_mul_of_nonneg_right h7 (hsum _)).trans h8
    refine (hsize ω (f i ω)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) h6
  -- the first contact
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = firstBad (mapStopBad L τ K₀ r φ m HN HF (fun _ => 1) D jb) L.nT :=
    ⟨_, rfl⟩
  have hσs : L.IsStop σ := hσ ▸ mapStop_isStop L hL hτ.stop K₀ r φ m HN HF _ jb hDm
  have hσb : ∀ ω j, j < σ ω → j < L.nT ∧ j < τ ω ∧ (jb ≤ j →
      MapTests (L.dat ω j) (srcKap K₀ r (L.t j)) φ m HN HF (fun _ => 1) (D ω) ∧
      ∀ f, 19 / 20 * mapForm (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω) f ≤
          mapForm (L.dat ω j) (srcKap K₀ r (L.t j)) (D ω) f ∧
        mapForm (L.dat ω j) (srcKap K₀ r (L.t j)) (D ω) f ≤
          21 / 20 * mapForm (L.dat ω jb) (srcKap K₀ r (L.t jb)) (D ω) f) := fun ω j hj => by
    rw [hσ] at hj
    obtain ⟨h6, h7⟩ := sourcesSteps_lt_firstBad _ _ ω j hj
    unfold mapStopBad at h7
    rw [not_or, not_and, not_not] at h7
    exact ⟨h6, not_le.1 h7.1, h7.2⟩
  have hσa : L.AliveBefore σ := fun ω j hj => hτ.alive ω j (hσb ω j hj).2.1
  have hAm : MeasurableSet[gridPast (L.k₀ + jb)] L.A :=
    gridPast_mono (Nat.le_add_right _ _) _ hL.meas_A
  have hkj : L.k₀ + jb - L.k₀ = jb := Nat.add_sub_cancel_left _ _
  have htb : gridTime L.g (L.k₀ + jb) = L.t jb := by simp only [Run.t]
  have hle : ∀ j, L.k₀ + jb ≤ L.k₀ + j → jb ≤ j := fun j h => Nat.le_of_add_le_add_left h
  -- the events at the points
  obtain ⟨e, he⟩ : ∃ e, e = 2 * Real.exp (-bb / L.γ) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hexp : ∀ b, bb ≤ b → ENNReal.ofReal (2 * Real.exp (-b / L.γ)) ≤ ENNReal.ofReal e := by
    intro b hb
    rw [he]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (div_le_div_of_nonneg_right (neg_le_neg hb) hγ.le)) zero_le_two)
  obtain ⟨EB, hEB⟩ : ∃ EB : (Fin N × Fin N) × (Fin (m + 1) × Bool × Fin 6) →
      Set (GridSpace (Site l) n Ωs), EB = fun x => L.A ∩ {ω |
        (x.2.2.2 = 1 ∨ 1 ≤ x.2.1.val) ∧
        mapVar (L.dat ω jb) (srcKap K₀ r (L.t jb)) φ (D ω) x.2.1.val x.2.2.1 (f x.1.1 ω) (f x.1.2 ω)
          x.2.2.2 ≤ varCeil HN HF x.2.1.val x.2.2.2 / 2 ∧
        ∃ j ≤ σ ω, jb ≤ j ∧ L.t j ≤ L.t jb + 1 ∧ (L.st ω j).1 = true ∧
          varCeil HN HF x.2.1.val x.2.2.2 / 8 + 3 * varCeil HN HF x.2.1.val x.2.2.2 / 8 *
              Real.exp (-(L.t j - L.t jb) / 5) + 3 * (1 / 600) * varCeil HN HF x.2.1.val x.2.2.2 <
            mapVar (L.dat ω j) (srcKap K₀ r (L.t j)) φ (D ω) x.2.1.val x.2.2.1 (f x.1.1 ω)
              (f x.1.2 ω) x.2.2.2} := ⟨_, rfl⟩
  obtain ⟨EO, hEO⟩ : ∃ EO : Fin N → Set (GridSpace (Site l) n Ωs), EO = fun i => L.A ∩ {ω |
        ∃ j ≤ σ ω, jb ≤ j ∧ L.t j ≤ L.t jb + 1 ∧ (L.st ω j).1 = true ∧
          1 / 200 < |mapForm (L.dat ω j) 0 (D ω) (f i ω) -
            mapForm (L.dat ω jb) 0 (D ω) (f i ω)|} := ⟨_, rfl⟩
  have hPB : ∀ x, gridMeasure P (EB x) ≤ ENNReal.ofReal e * gridMeasure P L.A := by
    rintro ⟨⟨i', i⟩, a, rev, k⟩
    by_cases hak : k = 1 ∨ 1 ≤ a.val
    swap
    · rw [hEB]
      refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      rintro ω ⟨-, h6, -⟩
      exact hak h6
    have h6 := h1 l n Ωs P L.toRun L.Ng (varCeil HN HF a.val k) K₀ r φ a.val rev k σ (L.k₀ + jb)
      L.A dim D (f i') (f i) (hG N1 hN1) hL.time hL.base hL.meas_z hσs hσa (Nat.le_add_right _ _)
      hAm hDm (hfm i') (hfm i) (unit_ceil hH _ _) hK₀
      (fun ω g' f' hg' hf' => h3 l n Ωs L.toRun L.Ng Dt (hG N3 hN3) hL.energy hgp hL.base hL.norm
        hL.time dim (D ω) K₀ r hK₀ (fun k _ f => hsize4 ω k f) φ g' f' a.val rev k hφ
          (Nat.lt_succ_iff.1 a.isLt) hg' hf')
      (fun ω j hj hkbj _ hg' hf' => by
        obtain ⟨-, h7, h8⟩ := hσb ω j hj
        exact hQ l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) (hτ.node hL h7) hγ1 (L.dat ω j)
          rfl φ hφ dim (D ω) K₀ r hK₀ (h8 (hle j hkbj)).1 rev (f i' ω) (f i ω) hg' hf' a.val
          (Nat.lt_succ_iff.1 a.isLt) k hak)
    rw [hkj, htb] at h6
    refine (measure_mono ?_).trans (h6.trans (mul_le_mul_left (hexp _ hbb1) _))
    rw [hEB]
    rintro ω ⟨hA, -, h7, j, hj, hjb', h8⟩
    exact ⟨hA, hf0 i' ω, hf0 i ω, h7, j, hj, Nat.add_le_add_left hjb' _, h8⟩
  have hPO : ∀ i, gridMeasure P (EO i) ≤ ENNReal.ofReal e * gridMeasure P L.A := by
    intro i
    have h6 := h2 l n Ωs P L.toRun L.Ng σ (L.k₀ + jb) L.A dim D (f i) (hG N2 hN2) hγ2 hL.time
      hL.base hL.norm hL.energy hgp hL.meas_z hσs hσa (Nat.le_add_right _ _) hAm hDm (hfm i)
      (hfsize i)
      (fun ω j hj hkbj _ => by
        obtain ⟨-, h7, h8⟩ := hσb ω j hj
        obtain ⟨h9, h10⟩ := h8 (hle j hkbj)
        have hnode := hτ.node hL h7
        obtain ⟨g1, g2⟩ := unit_form_rate hnode.sym hγ hnode.dom φ (D ω) (f i ω)
        obtain ⟨r1, r2⟩ := hrate l (L.H0 ω) L.E L.γ (L.t j) (L.st ω j).2 (L.Gs j) hnode _ rfl φ hφ
          false (D ω *ᵥ f i ω)
        have hB1 : mapForm (L.dat ω j) (srcKap K₀ r (L.t j)) (D ω) (f i ω) ≤ 21 / 20 := by
          have h11 := (h10 (f i ω)).2
          rwa [hf1 i ω, mul_one] at h11
        have hB0 : 0 ≤ mapForm (L.dat ω j) (srcKap K₀ r (L.t j)) (D ω) (f i ω) :=
          (unit_form (E := L.E) hnode.sym hγ ((L.st ω j).2, L.t j) (hκ _) (D ω)).1 _
        have hN0 : outN (L.dat ω j) φ 0 false (D ω *ᵥ f i ω) ≤ 21 / 20 := by
          have h11 : outN (L.dat ω j) φ 0 false (D ω *ᵥ f i ω) =
              (star (D ω *ᵥ f i ω) ⬝ᵥ ((L.dat ω j).G *ᵥ (D ω *ᵥ f i ω))).im :=
            unit_ward hnode.sym hγ hnode.dom φ false _
          have h12 := mul_nonneg (hκ (L.t j)).le (hsum (f i ω))
          unfold mapForm at hB1
          linarith
        have hF0 : ∀ rev, Real.sqrt (outF (L.dat ω j) φ 0 rev (D ω *ᵥ f i ω)) ≤
            Real.sqrt (HF 0 * (21 / 20) ^ 2) := fun rev =>
          Real.sqrt_le_sqrt (((h9 rev (f i ω) 0 (Nat.zero_le _)).2.1).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB1 2) hHF.le))
        rw [g1, g2]
        constructor
        · refine r1.trans ((mul_le_mul_of_nonneg_left hN0 (by positivity)).trans_eq ?_)
          ring
        · refine r2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (hF0 false) (hF0 (!false))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).trans_eq ?_)
          rw [Real.mul_self_sqrt (by positivity)]
          ring)
    rw [hkj, htb] at h6
    refine (measure_mono ?_).trans (h6.trans (mul_le_mul_left (hexp _ hbb2) _))
    rw [hEO]
    rintro ω ⟨hA, j, hj, hjb', h8⟩
    exact ⟨hA, j, hj, Nat.add_le_add_left hjb' _, h8⟩
  -- outside the events every node of the unit is good
  have hincl : L.A ∩ {ω | (L.st ω jb).1 = true ∧
          MapTests (L.dat ω jb) (srcKap K₀ r (L.t jb)) φ m (fun j => HN j / 2) (fun j => HF j / 2)
            (fun _ => 1 / 2) (D ω) ∧
          ∃ j ≤ τ ω, jb ≤ j ∧ L.t j ≤ L.t jb + 1 ∧ (L.st ω j).1 = true ∧
            ¬ (MapTests (L.dat ω j) (srcKap K₀ r (L.t j)) φ m HN HF (fun _ => 1) (D ω) ∧
              (L.t jb + 7 / 10 ≤ L.t j →
                MapTests (L.dat ω j) (srcKap K₀ r (L.t j)) φ m (fun j => HN j / 2)
                  (fun j => HF j / 2) (fun _ => 1 / 2) (D ω)))} ⊆ (⋃ x, EB x) ∪ ⋃ i, EO i := by
    rintro ω ⟨hA, -, hstart, j, hjτ, hjb', htj, halive, hbad⟩
    by_contra hout
    rw [Set.mem_union, not_or, Set.mem_iUnion, Set.mem_iUnion, not_exists, not_exists] at hout
    obtain ⟨hoB, hoO⟩ := hout
    refine hbad (unit_contact L τ ω (hL.base.2 ω) hγ φ m dim jb D hK₀ (hτ.le_nT ω) ?_ hjτ hjb' htj
      halive)
    have hσω := congrFun hσ ω
    rw [← hσω]
    have hBr := (unit_form (E := L.E) (hL.base.2 ω) hγ ((L.st ω jb).2, L.t jb) (hκ (L.t jb))
      (D ω)).2
    have eN : (fun j => HN j / 2) = fun j => 1 / 2 * HN j := funext fun j => by ring
    have eF : (fun j => HF j / 2) = fun j => 1 / 2 * HF j := funext fun j => by ring
    have hhalf := (unit_tests (L.dat ω jb) _ φ m (D ω) hBr HN HF (1 / 2)).1
      (by rw [← eN, ← eF]; exact hstart)
    refine unit_node L.toRun ω (hL.base.2 ω) hγ φ m dim jb (σ ω) N (D ω) hK₀ hH (fun i => f i ω)
      (hfnet ω) (h4 l n Ωs L.toRun L.Ng Dt (hG N4 hN4) hL.energy hgp hL.base hL.norm hL.time ω)
      (fun i _ hi g f' a rev k ha hg hf' => h5 l n Ωs L.toRun L.Ng Dt (hG N5 hN5) hL.energy hgp
        hL.norm hL.time ω i hi dim (D ω) K₀ r hK₀ (hsize4 ω _) φ g f' a rev k hφ ha hg hf')
      (fun i hi hjbi => ((hσb ω i hi).2.2 hjbi).1) ?_ ?_ hstart
    · intro j' hj' hjbj htj' hal i
      by_contra h6
      refine hoO i ?_
      rw [hEO]
      exact ⟨hA, j', hj', hjbj, htj', hal, not_le.1 h6⟩
    · intro j' hj' hjbj htj' hal rev i' i a ha k hak
      by_contra h6
      refine hoB ((i', i), (⟨a, Nat.lt_succ_of_le ha⟩, rev, k)) ?_
      rw [hEB]
      refine ⟨hA, hak, ?_, j', hj', hjbj, htj', hal, not_le.1 h6⟩
      exact (hhalf rev (f i' ω) (f i ω) (hf0 i' ω) (hf0 i ω) a ha k hak).trans_eq (by ring)
  -- the count
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hU1 := sourcesSteps_union (gridMeasure P) EB L.A e (12 * ((m : ℝ) + 1) * (N : ℝ) ^ 2) he0 (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    exact le_of_eq (by ring)) hPB
  have hU2 := sourcesSteps_union (gridMeasure P) EO L.A e N he0 (by simp) hPO
  have hU := sourcesSteps_union2 (gridMeasure P) (⋃ x, EB x) (⋃ i, EO i) L.A _ _ (by positivity)
    (by positivity) hU1 hU2
  refine (measure_mono hincl).trans (hU.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  have hcount := mul_le_mul_of_nonneg_right (unit_count m dim N hN)
    (Real.exp_pos (-bb / L.γ)).le
  rw [he]
  refine le_trans (le_of_eq (by ring)) (hcount.trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  unfold Leg.uSize
  congr 2
  ring

end AndersonEdge
