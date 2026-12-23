module

public import Anderson2D.Inner.ExactEq
public import Anderson2D.Inner.Host
public import Anderson2D.Legs.Keep
public import Anderson2D.Legs.LastFloor
public import Anderson2D.ListTests.Frames
public import Anderson2D.ListTests.Geometry
public import Anderson2D.TwoGauss.Truncation

/-!
# The frames of the last test

The protected spaces of the last family in the buffer of a component, and the frames on a sixth of
a list, §33.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### The frames on a sixth of a list, (33.11) [low:I:7] -/

/-- A lower bound of `‖Mv‖/‖v‖` on all vectors is a lower bound for every singular value. -/
private lemma lastFrames_le_sv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {k : ℕ} (hk : k < n)
    {c : ℝ} (h : ∀ v, c * ‖v‖ ≤ ‖Matrix.toEuclideanLin M v‖) : c ≤ sv M k := by
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le (Matrix.toEuclideanLin M) k
  rw [finrank_euclideanSpace_fin] at hW
  have hne : W ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hW
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact le_of_mul_le_mul_right ((h v).trans (hle v hv)) (norm_pos_iff.mpr hv0)

/-- For a symmetric matrix `Im(ξ*Gξ) = ξ*(Im G)ξ` at every complex vector `ξ`. -/
private lemma lastFrames_form {ι : Type*} [Fintype ι] {G : Matrix ι ι ℂ} (hG : Gᵀ = G)
    (ξ : ι → ℂ) : (star ξ ⬝ᵥ (G *ᵥ ξ)).im =
      (star ξ ⬝ᵥ (((G.map Complex.im).map Complex.ofReal) *ᵥ ξ)).re := by
  have hsym : ∀ x z, G z x = G x z := fun x z => by
    conv_lhs => rw [← hG]
    rfl
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ x, ∑ z, star (ξ x) * G x z * ξ z := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ x, ∑ z, star (ξ x) * ((G x z).im : ℂ) * ξ z := ⟨_, rfl⟩
  have e1 : star ξ ⬝ᵥ (G *ᵥ ξ) = S := by
    rw [hS]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have e2 : star ξ ⬝ᵥ (((G.map Complex.im).map Complex.ofReal) *ᵥ ξ) = T := by
    rw [hT]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, map_apply, mul_assoc]
  have hS' : star S = ∑ x, ∑ z, star (ξ x) * star (G x z) * ξ z := by
    rw [hS]
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym]
    ring
  have key : S - star S = 2 * Complex.I * T := by
    rw [hS', hS, hT, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h : G x z - star (G x z) = 2 * Complex.I * ((G x z).im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    linear_combination (star (ξ x) * ξ z) * h
  have k1 := congrArg Complex.im key
  rw [Complex.sub_im] at k1
  have k2 : (star S).im = -S.im := by rw [Complex.star_def, Complex.conj_im]
  have k3 : (2 * Complex.I * T).im = 2 * T.re := by simp [Complex.mul_im]
  rw [e1, e2]
  linarith

/-- (33.11) [low:I:7]. A protected space on a list `s` in the patch and a subset `t` of at least a
sixth of it give a frame on `t` of size `k_0` with `s_{k_0}(B_G^FU) ≥ e^{−MD^{−.00022}/2}`. -/
theorem inner_frames : ∀ᶠ M in atTop, ∀ (L : ℕ) [NeZero L] (H : Matrix (Site L) (Site L) ℂ)
    (E : ℝ) (d : RespData L), StatePt H E d → ∀ (N : ℕ) (e : Fin N → Site L), Function.Injective e →
    ∀ (s : Finset (Site L)) (t : Finset (Fin N)) (W : Submodule ℝ (Site L → ℝ)), W ≤ coordSp s →
    t.image e ⊆ s → lastLen M ≤ 1000 * s.card → s.card ≤ 6 * t.card →
    (1 - 1 / 50) * (s.card : ℝ) ≤ Module.finrank ℝ W →
    (∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
      v ⬝ᵥ (d.G.map Complex.im *ᵥ v)) → 1 ≤ lastLen0 M →
    ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ, TwoGauss.IsFrame U t ∧
      Real.exp (-(M * dPow M (-(22 / 100000)) / 2)) ≤ sv (bF d e * U) (lastLen0 M - 1) := by
  filter_upwards [last_frames] with M hM L _ H E d hst N e he s t W hW hts hlen hs6 hdim hfloor h1
  obtain ⟨hH, -, hβ, hν, hG⟩ := hst
  have hGs : d.Gᵀ = d.G := dynGenR_G_symm hH.1 hH.2 d hν hG
  have hc : (t.image e).card = t.card := Finset.card_image_of_injective _ he
  obtain ⟨V, hV1, hV0, hVf⟩ :=
    hM L d hGs s (t.image e) W hW hts hlen (by rw [hc]; exact hs6) hdim hfloor
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin N) (Fin (lastLen0 M)) ℂ, U = of fun i j => V (e i) j :=
    ⟨_, rfl⟩
  have hinc : inc e * U = V := by
    ext z j
    rw [Matrix.mul_apply]
    by_cases hz : ∃ i, e i = z
    · obtain ⟨i, rfl⟩ := hz
      rw [Finset.sum_eq_single i]
      · simp [inc, hU]
      · intro i' _ hi'
        simp [inc, he.ne hi']
      · simp
    · have h2 : z ∉ t.image e := fun h => hz <| by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact ⟨i, hi⟩
      rw [hV0 z h2 j]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [inc, show e i ≠ z from fun h => hz ⟨i, h⟩]
  have hinc1 : (inc e)ᴴ * inc e = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i i'
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · by_cases h : i = i'
      · subst h
        simp [inc, conjTranspose_apply]
      · have : e i' ≠ e i := fun h' => h (he h'.symm)
        simp [inc, conjTranspose_apply, one_apply_ne h, this]
    · intro z _ hz
      simp [inc, conjTranspose_apply, Ne.symm hz]
    · simp
  have hUU : Uᴴ * U = 1 := by
    have h2 : (inc e * U)ᴴ * (inc e * U) = Uᴴ * U := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (inc e)ᴴ, hinc1, Matrix.one_mul]
    rw [← h2, hinc, hV1]
  refine ⟨U, ⟨hUU, fun i hi a => ?_⟩, ?_⟩
  · rw [hU]
    refine hV0 (e i) (fun h => hi ?_) a
    obtain ⟨i', hi', h'⟩ := Finset.mem_image.1 h
    exact he h' ▸ hi'
  have hbF : bF d e * U = (Rmat d * d.G * V).submatrix (Fintype.equivFin (Site L)).symm id := by
    have h2 : bF d e * U =
        (Rmat d * d.G * inc e * U).submatrix (Fintype.equivFin (Site L)).symm id := by
      ext a j
      simp only [bF, Matrix.mul_apply, submatrix_apply, id]
    rw [h2, Matrix.mul_assoc (Rmat d * d.G), hinc]
  refine lastFrames_le_sv _ (by omega) fun v => ?_
  have key : ‖Matrix.toEuclideanLin (bF d e * U) v‖ ^ 2 = Rq d (V *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, hbF]
    unfold Rq l2sq
    rw [mulVec_mulVec]
    exact Fintype.sum_equiv (Fintype.equivFin (Site L)).symm _ _ fun a => rfl
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [key, dynGenR_ward_data hH.1 d hβ hν hG, lastFrames_form hGs, mul_pow, ← Real.exp_natCast_mul,
    EuclideanSpace.norm_sq_eq]
  refine le_trans (le_of_eq ?_) (hVf v.ofLp)
  congr 2
  push_cast
  ring

/-! ### Frames chosen measurably -/

/-- Gram–Schmidt for a measurable family of semidefinite forms: the output vectors are measurable,
lie in the span of the inputs, are pairwise orthogonal and are zero or of norm one; where the form
is definite they span the inputs. -/
private lemma lastFrames_gs {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Finite ι]
    (B : Ω → LinearMap.BilinForm ℝ (ι → ℝ)) (hs : ∀ ω u w, B ω u w = B ω w u)
    (hn : ∀ ω u, 0 ≤ B ω u u)
    (hm : ∀ u w : Ω → ι → ℝ, Measurable u → Measurable w → Measurable fun ω => B ω (u ω) (w ω))
    (k : ℕ) (s : Fin k → Ω → ι → ℝ) (hsm : ∀ i, Measurable (s i)) :
    ∃ u : Fin k → Ω → ι → ℝ, (∀ i, Measurable (u i)) ∧ ∀ ω,
      (∀ i, u i ω ∈ Submodule.span ℝ (Set.range fun j => s j ω)) ∧
      (∀ i j, i ≠ j → B ω (u i ω) (u j ω) = 0) ∧
      (∀ i, u i ω = 0 ∨ B ω (u i ω) (u i ω) = 1) ∧
      ((∀ w, B ω w w = 0 → w = 0) →
        ∀ i, s i ω ∈ Submodule.span ℝ (Set.range fun j => u j ω)) := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun ω => ⟨fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨u, hum, hu⟩ := ih (fun i => s i.castSucc) fun i => hsm _
    obtain ⟨w, hw⟩ : ∃ w : Ω → ι → ℝ, w = fun ω => s (Fin.last k) ω -
        ∑ i, B ω (s (Fin.last k) ω) (u i ω) • u i ω := ⟨_, rfl⟩
    have hwm : Measurable w := by
      rw [hw]
      exact (hsm _).sub (Finset.measurable_sum _ fun i _ =>
        (hm _ _ (hsm _) (hum i)).smul (hum i))
    obtain ⟨z, hz⟩ : ∃ z : Ω → ι → ℝ, z = fun ω => (Real.sqrt (B ω (w ω) (w ω)))⁻¹ • w ω :=
      ⟨_, rfl⟩
    have hzm : Measurable z := by
      rw [hz]
      exact ((hm _ _ hwm hwm).sqrt.inv).smul hwm
    refine ⟨Fin.snoc u z, fun i => ?_, fun ω => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact hum i
    · obtain ⟨h1, h2, h3, h4⟩ := hu ω
      have hsub : Submodule.span ℝ (Set.range fun j : Fin k => s j.castSucc ω) ≤
          Submodule.span ℝ (Set.range fun j => s j ω) :=
        Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
      have hwu : ∀ i, B ω (w ω) (u i ω) = 0 := by
        intro i
        rw [hw]
        simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 j i hj, mul_zero])
          (fun h => absurd (Finset.mem_univ i) h)]
        rcases h3 i with h | h
        · rw [h]; simp
        · rw [h]; ring
      have hzu : ∀ i, B ω (z ω) (u i ω) = 0 := fun i => by
        rw [hz]; simp [hwu i]
      refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, fun hd i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, hz, hw]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsub (h1 i))))
        · rw [Fin.snoc_castSucc]; exact hsub (h1 i)
      · refine Fin.lastCases (fun hj => ?_) (fun i hj => ?_) i
        · revert hj
          refine Fin.lastCases (fun hj => absurd rfl hj) (fun j _ => ?_) j
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact hzu j
        · revert hj
          refine Fin.lastCases (fun _ => ?_) (fun j hj => ?_) j
          · rw [Fin.snoc_last, Fin.snoc_castSucc, hs]
            exact hzu i
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact h2 i j fun h => hj (by rw [h])
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]
          rcases (hn ω (w ω)).eq_or_lt with h | h
          · left
            rw [hz]
            simp [← h]
          · right
            rw [hz]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            have h5 := Real.sqrt_pos.2 h
            have h6 := Real.sq_sqrt h.le
            field_simp
            exact h6.symm
        · rw [Fin.snoc_castSucc]; exact h3 i
      · have hsub' : Submodule.span ℝ (Set.range fun j : Fin k => u j ω) ≤
            Submodule.span ℝ (Set.range fun j : Fin (k + 1) =>
              (Fin.snoc u z : Fin (k + 1) → Ω → ι → ℝ) j ω) :=
          Submodule.span_mono (by
            rintro _ ⟨j, rfl⟩
            exact ⟨j.castSucc, by simp only [Fin.snoc_castSucc]⟩)
        refine Fin.lastCases ?_ (fun i => ?_) i
        · have h5 : s (Fin.last k) ω = Real.sqrt (B ω (w ω) (w ω)) • z ω +
              ∑ i, B ω (s (Fin.last k) ω) (u i ω) • u i ω := by
            have h6 : Real.sqrt (B ω (w ω) (w ω)) • z ω = w ω := by
              rcases (hn ω (w ω)).eq_or_lt with h | h
              · rw [hd _ h.symm, hz]
                simp [hd _ h.symm]
              · rw [hz]
                simp only
                rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
            rw [h6, hw]
            simp
          rw [h5]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨Fin.last k, by simp only [Fin.snoc_last]⟩)) (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (hsub' (Submodule.subset_span ⟨i, rfl⟩)))
        · exact hsub' (h4 hd i)

/-- For every choice of columns there is, measurably, a family spanning their span whose nonzero
members are orthonormal. -/
private lemma lastFrames_frame {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {k : ℕ} (S : Ω → Matrix ι (Fin k) ℝ) (hS : ∀ x i, Measurable fun ω => S ω x i) :
    ∃ u : Fin k → Ω → ι → ℝ, (∀ i, Measurable (u i)) ∧ ∀ ω,
      (∀ i j, i ≠ j → u i ω ⬝ᵥ u j ω = 0) ∧ (∀ i, u i ω = 0 ∨ u i ω ⬝ᵥ u i ω = 1) ∧
      Submodule.span ℝ (Set.range fun i => u i ω) = LinearMap.range (S ω).mulVecLin := by
  classical
  have hB : ∀ u w : ι → ℝ, Matrix.toBilin' (1 : Matrix ι ι ℝ) u w = u ⬝ᵥ w := fun u w => by
    rw [Matrix.toBilin'_apply', one_mulVec]
  obtain ⟨u, hum, hu⟩ := lastFrames_gs (Ω := Ω) (ι := ι) (fun _ => Matrix.toBilin' 1)
    (fun _ u w => by rw [hB, hB, dotProduct_comm])
    (fun _ u => by
      rw [hB]
      exact Finset.sum_nonneg fun x _ => mul_self_nonneg _)
    (fun u w hu hw => by
      simp only [hB, dotProduct]
      exact Finset.measurable_sum _ fun x _ =>
        ((measurable_pi_apply x).comp hu).mul ((measurable_pi_apply x).comp hw))
    k (fun i ω x => S ω x i) fun i => Measurable.of_eval fun x => hS x i
  refine ⟨u, hum, fun ω => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hu ω
  simp only [hB] at h2 h3 h4
  refine ⟨h2, h3, ?_⟩
  have h5 := h4 fun w hw => dotProduct_self_eq_zero.1 hw
  have e : LinearMap.range (S ω).mulVecLin =
      Submodule.span ℝ (Set.range fun j => fun x => S ω x j) := Matrix.range_mulVecLin _
  rw [e]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h1 i
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h5 i

/-! ### States of the run -/

section States

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A state of a run inside the guard is the positive root of `H₀ + diag Z`, with positive
masses. -/
private lemma lastFrames_state (r : Run l n Ωs) (hH : ∀ ω, RealSym (r.H0 ω)) (hγ : 0 < r.γ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hg : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    ∃ H : Matrix (Site l) (Site l) ℂ, H.IsHermitian ∧ 0 < (r.dat ω j).m ∧ 0 < (r.dat ω j).β ∧
      IsPositiveRoot H r.E (r.dat ω j).β (r.dat ω j).ν ∧
      (r.dat ω j).G = (fieldPencil H r.E (r.dat ω j).β (r.dat ω j).ν)⁻¹ ∧
      ∀ a, 0 < (r.dat ω j).mass a := by
  have hp : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := hg.1
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state (r.H0 ω) r.E r.γ _ _ (hH ω) hγ hp
  refine ⟨respHam' (r.H0 ω) (r.st ω j).2, ?_, hm, hβ, hν, hG, fun a => ?_⟩
  · exact (hH ω).1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _))
  · have hy : 0 < (r.dat ω j).y a := hν.2.2 a
    exact mul_pos (div_pos hβ hm) (pow_pos hy 2)

/-- The `ℓ²` and `ℓ⁴` parts of (10.22) for two positive roots with the same width and mass
scale, `β𝔪 ≤ 1`, and resolvents close on the support of the input. -/
private lemma lastFrames_jump {H Hs : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d ds : RespData l}
    (hH : H.IsHermitian) (hHs : Hs.IsHermitian) (hβ : 0 < d.β) (hm : 0 < d.m)
    (hββ : ds.β = d.β) (hmm : ds.m = d.m) (hβm : d.β * d.m ≤ 1)
    (hν : IsPositiveRoot H E d.β d.ν) (hνs : IsPositiveRoot Hs E ds.β ds.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hGs : ds.G = (fieldPencil Hs E ds.β ds.ν)⁻¹)
    (hmass : ∀ a, 0 < d.mass a) (hmasss : ∀ a, 0 < ds.mass a)
    {F : Finset (Site l)} {t : ℝ} (ht : 0 ≤ t) (hop : OpNormLe ((ds.G - d.G) * projOn F) t)
    {v : Site l → ℂ} (hv : ∀ a ∉ F, v a = 0) :
    |Rq ds v - Rq d v| ≤ t * l2sq v ∧
      |Fq ds v ^ (1 / 4 : ℝ) - Fq d v ^ (1 / 4 : ℝ)| ≤ t * Real.sqrt (l2sq v) := by
  have hL : 0 ≤ l2sq v := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpv : projOn F *ᵥ v = v := by
    funext a
    rw [projOn, mulVec_diagonal]
    split_ifs with h
    · rw [one_mul]
    · rw [hv a h, mul_zero]
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℂ, w = (ds.G - d.G) *ᵥ v := ⟨_, rfl⟩
  have hwn : ∑ a, ‖w a‖ ^ 2 ≤ t ^ 2 * l2sq v := by
    have h := hop v
    rwa [← mulVec_mulVec, hpv, ← hw] at h
  have hwv : w = ds.G *ᵥ v - d.G *ᵥ v := by rw [hw, sub_mulVec]
  constructor
  · rw [dynGenR_ward_data hHs ds (hββ ▸ hβ) hνs hGs, dynGenR_ward_data hH d hβ hν hG,
      ← Complex.sub_im, ← dotProduct_sub, ← hwv]
    refine (Complex.abs_im_le_norm _).trans ?_
    have h1 : ‖star v ⬝ᵥ w‖ ≤ ∑ a, ‖v a‖ * ‖w a‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖v a‖) (fun a => ‖w a‖)
    have h3 : (∑ a, ‖v a‖ * ‖w a‖) ^ 2 ≤ (t * l2sq v) ^ 2 := by
      refine h2.trans ?_
      have h4 : (∑ a, ‖v a‖ ^ 2) = l2sq v := rfl
      rw [h4]
      calc l2sq v * ∑ a, ‖w a‖ ^ 2 ≤ l2sq v * (t ^ 2 * l2sq v) :=
            mul_le_mul_of_nonneg_left hwn hL
        _ = (t * l2sq v) ^ 2 := by ring
    exact h1.trans ((sq_le_sq₀ (Finset.sum_nonneg fun a _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ht hL)).1 h3)
  · refine fourthC_root_close d ds v t ht hmass hmasss ?_
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (d.β * d.m) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hβm0 : 0 ≤ d.β * d.m := (mul_pos hβ hm).le
    have hκ0 : 0 ≤ κ := hκ ▸ Real.rpow_nonneg hβm0 _
    have hκ4 : κ ^ 4 = d.β * d.m := by
      rw [hκ, ← Real.rpow_mul_natCast hβm0, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hq : ∀ (e : RespData l), e.β = d.β → e.m = d.m → (∀ a, 0 < e.y a) →
        (∀ a, 0 < e.mass a) → ∀ a,
        ((Rmat e * e.G) *ᵥ v) a / ((e.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
          (κ : ℂ) * (e.G *ᵥ v) a := by
      intro e he1 he2 hy he3 a
      have hmp : 0 < e.mass a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (he3 a) _
      have hy0 : 0 ≤ e.β * e.y a := he1 ▸ (mul_pos hβ (hy a)).le
      have hmass4 : (e.mass a ^ (1 / 4 : ℝ)) ^ 4 = e.mass a := by
        rw [← Real.rpow_mul_natCast (he3 a).le,
          show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hsq : Real.sqrt (e.β * e.y a) = κ * e.mass a ^ (1 / 4 : ℝ) := by
        refine (pow_left_inj₀ (Real.sqrt_nonneg _) (mul_nonneg hκ0 hmp.le)
          (show (4 : ℕ) ≠ 0 by norm_num)).1 ?_
        rw [mul_pow, hκ4, hmass4, show Real.sqrt (e.β * e.y a) ^ 4 =
          (Real.sqrt (e.β * e.y a) ^ 2) ^ 2 by ring, Real.sq_sqrt hy0]
        unfold RespData.mass RespData.h
        rw [he1, he2]
        field_simp
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hsq, Complex.ofReal_mul,
        div_eq_iff (Complex.ofReal_ne_zero.2 hmp.ne')]
      ring
    have h1 : ∀ a, ‖((Rmat ds * ds.G) *ᵥ v) a / ((ds.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
        ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 =
        κ ^ 4 * ‖w a‖ ^ 4 := fun a => by
      rw [hq ds hββ hmm hνs.2.2 hmasss a, hq d rfl rfl hν.2.2 hmass a, ← mul_sub, norm_mul,
        Complex.norm_real,
        Real.norm_of_nonneg hκ0, mul_pow, hwv, Pi.sub_apply]
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum, hκ4]
    have h2 : ∑ a, ‖w a‖ ^ 4 ≤ (∑ a, ‖w a‖ ^ 2) ^ 2 := by
      have h3 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a => ‖w a‖ ^ 2)
        fun a _ => sq_nonneg _
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h3
      ring
    have h4 : (∑ a, ‖w a‖ ^ 2) ^ 2 ≤ (t ^ 2 * l2sq v) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => sq_nonneg _) hwn 2
    calc d.β * d.m * ∑ a, ‖w a‖ ^ 4 ≤ 1 * ∑ a, ‖w a‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hβm (Finset.sum_nonneg fun a _ => pow_nonneg (norm_nonneg _) 4)
      _ ≤ (t ^ 2 * l2sq v) ^ 2 := by rw [one_mul]; exact h2.trans h4
      _ = t ^ 4 * l2sq v ^ 2 := by ring

/-- The assumptions on a run hold for every smaller grid size threshold. -/
lemma lastFrames_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (hN : N0' ≤ N0) (h : RunHyps r gp aH Ng N0 AF D) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN.trans g4, g5⟩, h6, h7⟩

end States

/-- The stops of the legs: each leg stops at the first node outside the guard, and a leg that stays
inside the guard is not stopped. -/
lemma lastFrames_stops (h : CenHost) {lo : LowPar} {pr : CenPar} {e M Ng : ℝ}
    (hOK : h.OK lo pr e M)
    (hRH : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow) :
    ∃ τs : ℕ → h.Ω → ℕ, (∀ i ≤ pr.J M, (h.R.leg i).IsStop (τs i) ∧
        (h.R.leg i).AliveBefore (τs i)) ∧
      ∀ i ≤ pr.J M, ∀ ω, (∀ j ≤ legLen h.R i, ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) →
          legLen h.R i < τs i ω := by
  obtain ⟨hmono, hk0, -⟩ := hOK.coh
  have hlt : ∀ i ≤ pr.J M, h.R.ret (i + 1) < h.n := fun i hi =>
    (hmono.monotone (by omega : i + 1 ≤ pr.J M + 1)).trans_lt hOK.nodes.2.2
  have hle : ∀ i ≤ pr.J M, h.R.ret i < h.n := fun i hi =>
    (hmono (Nat.lt_succ_self i)).trans (hlt i hi)
  obtain ⟨bad, hbad⟩ : ∃ bad : ℕ → ℕ → h.Ω → Prop, bad = fun i j ω =>
      ¬ (((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) := ⟨_, rfl⟩
  refine ⟨fun i ω => firstBad (bad i) (h.n - h.R.ret i) ω, fun i hi => ⟨⟨fun j => ?_, fun ω => ?_⟩,
    fun ω j hj => ?_⟩, fun i hi ω hg => ?_⟩
  · refine firstBad_measurable gridPast gridPast_mono (bad i) _ (h.R.leg i).k₀ (fun j => ?_) j
    obtain ⟨-, h1, -⟩ := run_adapted lo.gp lo.aH lo.pow h.L h.n h.Ωs (h.R.leg i) Ng pr.N0 pr.AF
      (fun _ _ => 1) j (hRH i) measurable_const
    have e : {ω | bad i j ω} = {ω | ((h.R.leg i).st ω j).1 = true ∧
        ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)}ᶜ := by
      rw [hbad]
      rfl
    rw [e]
    exact h1.compl
  · have h1 := firstBad_le (bad i) (h.n - h.R.ret i) ω
    have h2 := hle i hi
    dsimp only
    rw [hk0 i]
    omega
  · dsimp only at hj ⊢
    by_contra hc
    have hj' : j ≤ h.n - h.R.ret i := (le_of_lt hj).trans (firstBad_le _ _ _)
    have h1 : bad i j ω := by
      rw [hbad]
      exact hc
    have h2 := (firstBad_le_iff (bad i) (h.n - h.R.ret i) ω j).2 (Or.inr ⟨j, le_rfl, hj', h1⟩)
    omega
  · by_contra hc
    rcases (firstBad_le_iff (bad i) (h.n - h.R.ret i) ω _).1 (not_lt.1 hc) with h1 | ⟨j, hj, -, hb⟩
    · have h2 := hlt i hi
      have h3 := hmono (Nat.lt_succ_self i)
      simp only [Nat.succ_eq_add_one] at h3
      unfold legLen at h1
      omega
    · rw [hbad] at hb
      exact hb (hg j hj)

/-! ### The supertiles around a list, (33.5) [inner:loss] -/

/-- The distance of supertile indices is symmetric and satisfies the triangle inequality. -/
private lemma lastFrames_indexDist {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (a b c : TileIndex n₁ n₂) : indexDist a b = indexDist b a ∧
      indexDist a c ≤ indexDist a b + indexDist b c := by
  have h1 := transferSquares_cyclicDist_triangle a.1 b.1 c.1
  have h2 := transferSquares_cyclicDist_triangle a.2 b.2 c.2
  refine ⟨?_, ?_⟩
  · unfold indexDist
    rw [transferSquares_cyclicDist_comm a.1, transferSquares_cyclicDist_comm a.2]
  · unfold indexDist
    omega

/-- The supertiles of the unmarked window cost of a list in the neighbourhood of a last component
lie in that component, so the window cost is at most the unmarked cost of the component. -/
private lemma lastFrames_window (h : CenHost) {lo : LowPar} {pr : CenPar} {e M : ℝ}
    (hOK : h.OK lo pr e M) (ω : h.Ω) {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : S ∈ h.last pr M ω) (hW : h.WarmCand pr M ω S) {D : List (ℤ × ℤ)}
    (hD : listSet h.L D ⊆ h.nb M ω S)
    (hsM : M ^ 2 < M ^ (30 * pr.C₁) * Real.log M ^ 2)
    (hsT : ∀ j, 2 ≤ j → j ≤ pr.J M + 1 →
      6 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ Real.exp (10 * tN h.R j)) :
    h.winCost pr M ω D ≤ M * dPow M (-(35 / 100000)) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = M ^ (30 * pr.C₁) * Real.log M ^ 2 := ⟨_, rfl⟩
  rw [← hs] at hsM hsT
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg M) hsM
  have hB0 : ∀ A, 0 ≤ (h.rs ω).B A := fun A => (hOK.resid ω A).1
  have hpos : ∀ (A : TileIndex h.N₁ h.N₂) (z : Site h.L), z ∈ (h.rs ω).cells A →
      0 < (h.rs ω).B A := fun A z hz => by
    refine (hB0 A).lt_of_ne fun h0 => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hBc, -, -⟩ := hOK.resid ω A
    rw [hBc h0.symm] at hz
    simp at hz
  change S ∈ comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) at hS
  have hSO : S ⊆ h.out pr M ω (pr.J M) := graphs_subset hS
  refine le_trans ?_ hW.2.2.2.2.2.1
  unfold CenHost.winCost
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => hB0 A
  obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
  obtain ⟨-, hAm, x, hx, hxA⟩ := Finset.mem_filter.1 hA1
  refine Finset.mem_filter.2 ⟨?_, hAm⟩
  have hABpos : 0 < (h.rs ω).B A := (hB0 A).lt_of_ne (Ne.symm hA2)
  have hxnb := hD hx
  unfold CenHost.nb at hxnb
  obtain ⟨-, z, hz, hxz⟩ := Finset.mem_filter.1 hxnb
  obtain ⟨A₀, hA₀, hzA⟩ := Finset.mem_biUnion.1 hz
  have htz : h.tile z = A₀ := (hOK.resid ω A₀).2.2.1 z hzA
  have hxA₀ : indexDist (h.tile x) A₀ ≤ 1 := by
    by_contra hc
    have h1 := (hOK.tiles (h.tile x) A₀ x z rfl htz).1
    rw [← hs] at h1
    have h2 : (2 : ℝ) ≤ (indexDist (h.tile x) A₀ : ℝ) := by exact_mod_cast not_le.1 hc
    have h3 : s ≤ ((indexDist (h.tile x) A₀ : ℝ) - 1) * s :=
      le_mul_of_one_le_left hs0.le (by linarith)
    linarith
  have hAA : indexDist A₀ A ≤ 2 := by
    have h1 := (lastFrames_indexDist A₀ (h.tile x) A).2
    rw [(lastFrames_indexDist A₀ (h.tile x) A).1] at h1
    omega
  have hA₀J : A₀ ∈ h.out pr M ω (pr.J M) := hSO hA₀
  by_cases hAeq : A = A₀
  · exact hAeq ▸ hA₀
  have hadj : ∀ j, 1 ≤ j → j ≤ pr.J M + 1 → ((h.gd pr M ω).act j).Adj A₀ A := by
    intro j hj1 hj
    refine Or.inl ?_
    change (h.Ga j).Adj A₀ A
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · exact (hOK.first A₀ A).2.2 ⟨Ne.symm hAeq, by omega⟩
    · refine (hOK.edges j hj2 A₀ A).2.2 ⟨Ne.symm hAeq, ?_⟩
      obtain ⟨z', hz'⟩ := hOK.onto A
      refine ⟨z, z', htz, hz', ?_⟩
      have h1 := (hOK.tiles A₀ A z z' htz hz').2
      rw [← hs] at h1
      have h2 : (indexDist A₀ A : ℝ) ≤ 2 := by exact_mod_cast hAA
      have h3 : 2 * ((indexDist A₀ A : ℝ) + 1) * s ≤ 6 * s :=
        mul_le_mul_of_nonneg_right (by linarith) hs0.le
      exact h1.trans (h3.trans (hsT j hj2 hj))
  have hAi : ∀ i ≤ pr.J M, A ∈ h.out pr M ω i := by
    intro i
    induction i with
    | zero => exact fun _ => ((h.gd pr M ω).graphs_mem_out_zero _).2 hABpos
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : A₀ ∈ h.out pr M ω i :=
        (h.gd pr M ω).graphs_out_anti _ (by omega : i ≤ pr.J M) hA₀J
      have h3 : A₀ ∈ h.out pr M ω (i + 1) := (h.gd pr M ω).graphs_out_anti _ hi hA₀J
      have h4 := ((h.gd pr M ω).graphs_mem_out_succ _ i).1 h3
      have h5 := graphs_compOf_adj h2 h1 (hadj (i + 1) (by omega) (by omega))
      refine ((h.gd pr M ω).graphs_mem_out_succ _ i).2 ⟨h1, ?_⟩
      exact (congrArg (fun Q => ¬(h.gd pr M ω).Light (i + 1) Q ∨
        failR h.R h.rs pr.τ ω (i + 1) Q) h5).mpr h4.2
  have h1 := hAi (pr.J M) le_rfl
  rw [← graphs_eq_compOf hS hA₀,
    ← graphs_compOf_adj hA₀J h1 (hadj (pr.J M + 1) (by omega) le_rfl)]
  exact graphs_self_mem _ h1

/-- The accepted change at the return `j` lies at distance at least `e^{8T_j}` from the
neighbourhood of a last component: its supertiles passed their test, so they are not those of the
component and have no edge to them. -/
private lemma lastFrames_far (h : CenHost) {lo : LowPar} {pr : CenPar} {e M : ℝ}
    (hOK : h.OK lo pr e M) (ω : h.Ω) {S : Finset (TileIndex h.N₁ h.N₂)}
    (hS : S ∈ h.last pr M ω) {F : Finset (Site h.L)} (hF : F ⊆ h.nb M ω S)
    (hsM : M ^ 2 < M ^ (30 * pr.C₁) * Real.log M ^ 2)
    (hT1 : Real.exp (8 * tN h.R 1) ≤ 4 * (M ^ (30 * pr.C₁) * Real.log M ^ 2))
    (hTj : ∀ j, 2 ≤ j → j ≤ pr.J M →
      M ^ 2 + Real.exp (8 * tN h.R j) ≤ Real.exp (10 * tN h.R j))
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ pr.J M) {x z u : Site h.L}
    (hΔ : h.R.Δacc (j - 1) ω x z ≠ 0 ∨ h.R.Δacc (j - 1) ω z x ≠ 0) (hu : u ∈ F) :
    Real.exp (8 * tN h.R j) ≤ torusDist x u := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = M ^ (30 * pr.C₁) * Real.log M ^ 2 := ⟨_, rfl⟩
  rw [← hs] at hsM hT1
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg M) hsM
  have key : ∀ a b, h.R.Δacc (j - 1) ω a b ≠ 0 → ∃ P,
      (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧ ¬ failR h.R h.rs pr.τ ω j P ∧
        ∃ A ∈ P, a ∈ (h.rs ω).cells A ∧ b ∈ (h.rs ω).cells A := by
    intro a b hab
    rw [LegRun.Δacc, Matrix.sum_apply] at hab
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hclt, hacc⟩ := hc
    obtain ⟨-, -, hcomp⟩ := hOK.comp
    obtain ⟨hnc, hP⟩ := hcomp j hj1 hj
    obtain ⟨P, hPc⟩ : ∃ P : Finset (TileIndex h.N₁ h.N₂),
        (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) P : ℕ) = c :=
      ⟨(Fintype.equivFin _).symm ⟨c, hnc ▸ hclt⟩, by rw [Equiv.apply_symm_apply]⟩
    have h0 := hP P ω
    dsimp only at h0
    rw [hPc] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    by_cases hE : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P
    · rw [ite_eq_left hE] at h1 h2
      have hT : Tests h.R h.rs pr.τ ω j P := by
        intro y
        have h4 := h3.1 hacc y
        rwa [h1, h2] at h4
      refine ⟨P, hE, fun hf => hf hT, ?_⟩
      rw [h1, Resid.Δ, Matrix.sum_apply] at hne
      obtain ⟨A, hA, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨-, -, -, hlr, hdg, -, -, -, -, -, -, -⟩ := hOK.resid ω A
      have hcells : ∀ y : Site h.L, (a ∉ (h.rs ω).cells A ∨ b ∉ (h.rs ω).cells A) → False := by
        intro _ hab'
        apply hAne
        rw [Matrix.add_apply, hlr a b hab', zero_add, rdiag, diagonal_apply]
        split_ifs with hab''
        · have : a ∉ (h.rs ω).cells A := by
            rcases hab' with h5 | h5
            · exact h5
            · exact hab'' ▸ h5
          rw [hdg a this, Complex.ofReal_zero]
        · rfl
      refine ⟨A, hA, ?_, ?_⟩
      · by_contra h5
        exact hcells a (Or.inl h5)
      · by_contra h5
        exact hcells a (Or.inr h5)
    · rw [ite_eq_right hE] at h1
      rw [h1] at hne
      simp at hne
  obtain ⟨P, hE, hnf, A, hA, hxA⟩ : ∃ P, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧
      ¬ failR h.R h.rs pr.τ ω j P ∧ ∃ A ∈ P, x ∈ (h.rs ω).cells A := by
    rcases hΔ with hxz | hzx
    · obtain ⟨P, hE, hnf, A, hA, hx, -⟩ := key x z hxz
      exact ⟨P, hE, hnf, A, hA, hx⟩
    · obtain ⟨P, hE, hnf, A, hA, -, hx⟩ := key z x hzx
      exact ⟨P, hE, hnf, A, hA, hx⟩
  have htx : h.tile x = A := (hOK.resid ω A).2.2.1 x hxA
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hPc, hPl⟩ := hE
  have hPsub : P ⊆ h.out pr M ω i := graphs_subset hPc
  have hAi : A ∈ h.out pr M ω i := hPsub hA
  have hPA : compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) A = P := graphs_eq_compOf hPc hA
  have hnot : ∀ B, compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) B = P →
      B ∉ h.out pr M ω (i + 1) := by
    intro B hB hmem
    have h1 := (((h.gd pr M ω).graphs_mem_out_succ _ i).1 hmem).2
    change ¬(h.gd pr M ω).Light (i + 1) (compOf ((h.gd pr M ω).act (i + 1))
      (h.out pr M ω i) B) ∨ failR h.R h.rs pr.τ ω (i + 1)
      (compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) B) at h1
    rw [hB] at h1
    rcases h1 with h2 | h2
    · exact h2 hPl
    · exact hnf h2
  have hunb := hF hu
  unfold CenHost.nb at hunb
  obtain ⟨-, z₀, hz₀, huz⟩ := Finset.mem_filter.1 hunb
  obtain ⟨A₀, hA₀, hzA⟩ := Finset.mem_biUnion.1 hz₀
  have htz : h.tile z₀ = A₀ := (hOK.resid ω A₀).2.2.1 z₀ hzA
  change S ∈ comps ((h.gd pr M ω).act (pr.J M + 1)) (h.out pr M ω (pr.J M)) at hS
  have hA₀J : A₀ ∈ h.out pr M ω (pr.J M) := graphs_subset hS hA₀
  have hA₀j : A₀ ∈ h.out pr M ω (i + 1) := (h.gd pr M ω).graphs_out_anti _ hj hA₀J
  have hA₀i : A₀ ∈ h.out pr M ω i := (h.gd pr M ω).graphs_out_anti _ (Nat.le_succ i) hA₀j
  have hne : A ≠ A₀ := fun hAA => hnot A hPA (hAA ▸ hA₀j)
  have hnadj : ¬ (h.Ga (i + 1)).Adj A A₀ := fun hadj => by
    have h1 : ((h.gd pr M ω).act (i + 1)).Adj A A₀ := Or.inl hadj
    exact hnot A₀ ((graphs_compOf_adj hAi hA₀i h1).trans hPA) hA₀j
  have htri : (torusDist x z₀ : ℝ) ≤ torusDist x u + torusDist u z₀ := by
    exact_mod_cast transferSquares_torusDist_triangle x u z₀
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h6 : 6 ≤ indexDist A A₀ := by
      by_contra hc
      exact hnadj ((hOK.first A A₀).2.2 ⟨hne, by omega⟩)
    have h7 := (hOK.tiles A A₀ x z₀ htx htz).1
    rw [← hs] at h7
    have h8 : (6 : ℝ) ≤ indexDist A A₀ := by exact_mod_cast h6
    have h9 : 5 * s ≤ ((indexDist A A₀ : ℝ) - 1) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    exact hT1.trans (by linarith)
  · have hj2 : 2 ≤ i + 1 := by omega
    have h6 : Real.exp (10 * tN h.R (i + 1)) < torusDist x z₀ := by
      by_contra hc
      exact hnadj ((hOK.edges (i + 1) hj2 A A₀).2.2 ⟨hne, x, z₀, htx, htz, not_lt.1 hc⟩)
    have h7 := hTj (i + 1) hj2 hj
    linarith

/-! ### One list -/

/-- When the entries of `G` are bounded by `b`, the form of `Im G` at a real vector supported on
`F` is at most `b·|F|` times its square norm. -/
private lemma lastFrames_upper {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (F : Finset ι)
    (v : ι → ℝ) (hv : ∀ x ∉ F, v x = 0) {b : ℝ} (hb : 0 ≤ b) (hG : ∀ x z, ‖G x z‖ ≤ b) :
    v ⬝ᵥ (G.map Complex.im *ᵥ v) ≤ b * F.card * ∑ x, v x ^ 2 := by
  have h1 : v ⬝ᵥ (G.map Complex.im *ᵥ v) ≤ b * (∑ x, |v x|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [dotProduct, mulVec, map_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    have h2 : |(G x z).im| ≤ b := (Complex.abs_im_le_norm _).trans (hG x z)
    calc v x * ((G x z).im * v z) ≤ |v x * ((G x z).im * v z)| := le_abs_self _
      _ = |(G x z).im| * (|v x| * |v z|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ b * (|v x| * |v z|) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h3 : ∑ x, |v x| = ∑ x ∈ F, |v x| :=
    (Finset.sum_subset (Finset.subset_univ F) fun x _ hx => by rw [hv x hx, abs_zero]).symm
  have h4 : (∑ x ∈ F, |v x|) ^ 2 ≤ F.card * ∑ x ∈ F, |v x| ^ 2 := sq_sum_le_card_mul_sum_sq
  have h5 : ∑ x ∈ F, |v x| ^ 2 ≤ ∑ x, v x ^ 2 := by
    simp only [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun x _ _ => sq_nonneg _
  refine h1.trans ?_
  rw [h3, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h4.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _))) hb

set_option maxHeartbeats 800000 in
-- The bound keeps the frames on all sets of nonzero directions and both estimates in one context.
/-- On the event of the legs, the measure of the event that a last component with the warm
requirements has the sites of the list `D` in its neighbourhood while they carry no protected space
is at most the sum of the exceptional probabilities of `LegKeepStmt` and `LastFloorStmt`, with any
coefficient `H_k ≥ 2H₁` of the kept bound. -/
theorem lastFrames_list' (h : CenHost) {lo : LowPar} {pr : CenPar} {e M Ng : ℝ}
    (hOK : h.OK lo pr e M)
    (hRH : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng pr.N0 pr.AF lo.pow)
    {τs : ℕ → h.Ω → ℕ}
    (hτ : ∀ i ≤ pr.J M, ∀ ω, (∀ j ≤ legLen h.R i, ((h.R.leg i).st ω j).1 = true ∧
      ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j)) → legLen h.R i < τs i ω)
    {Ce ce CF cF Tj b x u lam Hk : ℝ} (hHk : pr.H₁ ≤ Hk / 2) {root : ℤ × ℤ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root (lastCount M) (h.step M) (listBlock M) D)
    (hKeep : ∀ (md : ℕ) (S : h.Ω → Matrix (Site h.L) (Fin md) ℝ) (b : ℝ) (A : Set h.Ω),
      Measurable[gridPast (h.R.ret 0)] S → Real.exp (-(1 / 80 * legEnd h.R 0 / 4)) ≤ b →
      (∀ ω ∈ A, KeptBound ((h.R.leg 0).dat ω 0) (S ω) b (Hk / 2)) →
      ∀ i ≤ pr.J M - 1, JointFailureBound (gridMeasure h.P) (gridPast (h.R.ret i))
        (A ∩ {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
          (∀ i' < i, JumpClose h.R (S ω) (1 / 20) i' ω) ∧
          (∀ i' < i, LegKept h.R (S ω) Hk (1 / 80) i' ω) ∧
          ¬ LegKept h.R (S ω) Hk (1 / 80) i ω})
        (Ce * (1 + legEnd h.R i) * Real.exp (Ce * md - ce / (h.R.leg 0).γ)))
    (hFloor : ∀ (md : ℕ) (S : h.Ω → Matrix (Site h.L) (Fin md) ℝ) (b x u lam : ℝ)
      (A : Set h.Ω), Measurable[gridPast (h.R.leg (pr.J M)).k₀] S → 0 < b → b ≤ 1 → 0 < x →
      0 ≤ u → 0 < lam →
      (∀ ω ∈ A, (S ω)ᵀ * S ω = 1 ∧
        KeptBound ((h.R.leg (pr.J M)).dat ω 0) (S ω) b (Hk / 2)) →
      JointFailureBound (gridMeasure h.P) (gridPast (h.R.leg (pr.J M)).k₀)
        (A ∩ {ω | legLen h.R (pr.J M) < τs (pr.J M) ω ∧
          (∀ θ : Fin md → ℝ, Rq ((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M)))
            (colVec (S ω) θ) ≤ Real.exp u * ∑ i, θ i ^ 2) ∧
          ¬ ∃ W : Submodule ℝ (Fin md → ℝ),
            ((md : ℝ) - Module.finrank ℝ W) * lam ≤ md * (Real.log (1 / b) + CF *
              (((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0) *
                  Real.sqrt (h.R.leg (pr.J M)).γ +
                ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0) * md *
                  (h.R.leg (pr.J M)).γ) + x + u) ∧
            ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤
              Rq ((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M))) (colVec (S ω) θ)})
        (Real.exp (-(cF * x ^ 2 / ((h.R.leg (pr.J M)).γ *
            ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0)))) +
          CF * (1 + ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0)) *
            Real.exp (CF * md - cF / (h.R.leg (pr.J M)).γ)))
    (hH1 : 1 ≤ pr.H₁) (hY : 0 < h.Y) (hγ : 0 < (h.R.leg 0).γ)
    (hbv : b = 1 / (pr.H₁ ^ 2 * h.Y))
    (hb : Real.exp (-(1 / 80 * legEnd h.R 0 / 4)) ≤ b)
    (hJ : 2 ≤ pr.J M)
    (hjump : ∀ T : ℝ, Tj ≤ T → ∀ (l : ℕ) [NeZero l] (d ds : RespData l) {md : ℕ}
      (Pm : Matrix (Site l) (Fin md) ℝ), (∀ a, 0 < d.mass a) → (∀ a, 0 < ds.mass a) →
      (∀ θ, |Rq ds (colVec Pm θ) - Rq d (colVec Pm θ)| ≤
        Real.exp (-(1 / 20 * Real.exp T)) * l2sq (colVec Pm θ)) →
      (∀ θ, |Fq ds (colVec Pm θ) ^ (1 / 4 : ℝ) - Fq d (colVec Pm θ) ^ (1 / 4 : ℝ)| ≤
        Real.exp (-(1 / 20 * Real.exp T)) * Real.sqrt (l2sq (colVec Pm θ))) →
      KeptBound d Pm (Real.exp (-(1 / 80 * T / 2))) (2 * Hk / 5) →
      KeptBound ds Pm (Real.exp (-(1 / 80 * T))) (Hk / 2))
    (hTjJ : Tj ≤ tN h.R (pr.J M))
    (hTpos : ∀ j, 1 ≤ j → j ≤ pr.J M → 0 < tN h.R j)
    (hx : 0 < x) (hlam : lam = M * dPow M (-(22 / 100000)))
    (hu : u = h.logZ pr M + Real.log M) (hlogZ : 0 ≤ h.logZ pr M)
    (hlM : (D.length : ℝ) ≤ Real.exp (Real.log M)) (hM0 : 0 < lam) (hLam : 0 ≤ Real.log M)
    (hsM : M ^ 2 < M ^ (30 * pr.C₁) * Real.log M ^ 2)
    (hsT : ∀ j, 2 ≤ j → j ≤ pr.J M + 1 →
      6 * (M ^ (30 * pr.C₁) * Real.log M ^ 2) ≤ Real.exp (10 * tN h.R j))
    (hT1 : Real.exp (8 * tN h.R 1) ≤ 4 * (M ^ (30 * pr.C₁) * Real.log M ^ 2))
    (hTj2 : ∀ j, 2 ≤ j → j ≤ pr.J M →
      M ^ 2 + Real.exp (8 * tN h.R j) ≤ Real.exp (10 * tN h.R j))
    (hdef : ∀ md : ℕ, md ≤ D.length → 1 / 80 * tN h.R (pr.J M) + CF *
      (((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0) *
          Real.sqrt (h.R.leg (pr.J M)).γ +
        ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0) * md *
          (h.R.leg (pr.J M)).γ) + x + u ≤ 3 / 199 * lam) :
    h.μ {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧ LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
        (∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ listSet h.L D ⊆ h.nb M ω S) ∧
        ¬ ∃ W : Submodule ℝ (Site h.L → ℝ), W ≤ coordSp (listSet h.L D) ∧
          (1 - 1 / 50) * ((listSet h.L D).card : ℝ) ≤ Module.finrank ℝ W ∧
          ∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
            v ⬝ᵥ ((h.dT pr M ω).G.map Complex.im *ᵥ v)} ≤
      (∑ i ∈ Finset.range (pr.J M), ENNReal.ofReal
          (Ce * (1 + legEnd h.R i) * Real.exp (Ce * D.length - ce / (h.R.leg 0).γ))) +
        ∑ J' ∈ (Finset.univ : Finset (Fin D.length)).powerset, ENNReal.ofReal
          (Real.exp (-(cF * x ^ 2 / ((h.R.leg (pr.J M)).γ *
              ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0)))) +
            CF * (1 + ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0)) *
              Real.exp (CF * J'.card - cF / (h.R.leg (pr.J M)).γ)) := by
  classical
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site h.L) h.P) := by
    unfold gridMeasure
    infer_instance
  obtain ⟨hmono, hk0, hpar, -⟩ := hOK.coh
  have hH0 : ∀ i ω, RealSym ((h.R.leg i).H0 ω) := fun i => (hRH i).2.1.2
  have hγi : ∀ i, 0 < (h.R.leg i).γ := fun i => (hpar i).2.1 ▸ hγ
  obtain ⟨E, hE⟩ : ∃ E : Set h.Ω, E = {ω | ω ∈ h.warm ∧ h.GrowGood lo pr M ω ∧
      LogCapLe (h.dT pr M ω) (h.logZ pr M) ∧
      (∃ S ∈ h.last pr M ω, h.WarmCand pr M ω S ∧ listSet h.L D ⊆ h.nb M ω S) ∧
      ¬ ∃ W : Submodule ℝ (Site h.L → ℝ), W ≤ coordSp (listSet h.L D) ∧
        (1 - 1 / 50) * ((listSet h.L D).card : ℝ) ≤ Module.finrank ℝ W ∧
        ∀ v ∈ W, Real.exp (-(M * dPow M (-(22 / 100000)))) * ∑ z, v z ^ 2 ≤
          v ⬝ᵥ ((h.dT pr M ω).G.map Complex.im *ᵥ v)} := ⟨_, rfl⟩
  rw [← hE]
  -- the sources of the list
  obtain ⟨-, hW⟩ := hOK.lists.2
  obtain ⟨-, q, hq, hqW⟩ := hW root D hD
  have hguard : ∀ ω ∈ E, ∀ i ≤ pr.J M, ∀ j ≤ legLen h.R i, ((h.R.leg i).st ω j).1 = true ∧
      ((h.R.leg i).st ω j).2 ∈ (h.R.leg i).guard ω ((h.R.leg i).k₀ + j) := by
    intro ω hω i hi j hj
    rw [hE] at hω
    have h1 := hω.2.1.1.1 i (by omega) j hj
    exact ⟨h1.1, h1.2.1⟩
  have hwarm : ∀ ω ∈ E, WarmEnd ((h.R.leg 0).dat ω 0) (Stage.listSite h.L D) pr.H₁ h.Y
      ((1 - 1 / 200) * D.length) (q ω) := by
    intro ω hω
    have hω' := hω
    rw [hE] at hω'
    obtain ⟨S, hS, hSW, hSD⟩ := hω'.2.2.2.1
    have h1 : WarmEnd (h.R.datAt ω 0 (h.R.ret 0)) (Stage.listSite h.L D) pr.H₁ h.Y
        ((1 - 1 / 200) * D.length) (q ω) :=
      hqW ω ⟨hω'.1, lastFrames_window h hOK ω hS hSW hSD hsM hsT⟩
    have e : h.R.datAt ω 0 (h.R.ret 0) = (h.R.leg 0).dat ω 0 := by
      rw [LegRun.datAt, Nat.sub_self]
    rwa [e] at h1
  have hstart : ∀ ω ∈ E, KeptBound ((h.R.leg 0).dat ω 0) (q ω).1 b (Hk / 2) := by
    intro ω hω
    have h1 := (hguard ω hω 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2
    obtain ⟨H, hH, -, hβ, hν, hG, -⟩ := lastFrames_state (h.R.leg 0) (hH0 0) (hγi 0) ω 0 h1
    have h2 := warmEnd_kept hH _ hβ hν hG (by linarith : (0 : ℝ) < pr.H₁) hY (hwarm ω hω)
    rw [hbv]
    exact keptBound_mono le_rfl hHk h2
  have hSm : Measurable[gridPast (h.R.ret 0)] fun ω => (q ω).1 := measurable_fst.comp hq
  have hSm' : ∀ x i, Measurable[gridPast (h.R.ret 0)] fun ω => (q ω).1 x i := fun x i => by
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    have h1 : Measurable fun ω => (q ω).1 := hSm
    exact (measurable_pi_apply i).comp ((measurable_pi_apply x).comp h1)
  obtain ⟨u', hum, hu'⟩ := @lastFrames_frame h.Ω (gridPast (h.R.ret 0)) (Site h.L) _ D.length
    (fun ω => (q ω).1) hSm'
  -- the frames on the nonzero directions
  obtain ⟨S', hS'⟩ : ∃ S' : ∀ J' : Finset (Fin D.length), h.Ω →
      Matrix (Site h.L) (Fin J'.card) ℝ, S' = fun J' ω => of fun x j =>
        u' (J'.equivFin.symm j).val ω x := ⟨_, rfl⟩
  have hS'm : ∀ J', Measurable[gridPast (h.R.leg (pr.J M)).k₀] (S' J') := by
    intro J'
    have h1 : gridPast (ι := Site h.L) (n := h.n) (Ωs := h.Ωs) (h.R.ret 0) ≤
        gridPast (h.R.leg (pr.J M)).k₀ :=
      gridPast_mono (hk0 (pr.J M) ▸ hmono.monotone (Nat.zero_le _))
    have h2 : ∀ x i, Measurable[gridPast (h.R.leg (pr.J M)).k₀] fun ω => u' i ω x := fun x i => by
      have h3 : Measurable[gridPast (h.R.ret 0)] fun ω => u' i ω x := by
        let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
        exact (measurable_pi_apply x).comp (hum i)
      exact h3.mono h1 le_rfl
    let _ : MeasurableSpace h.Ω := gridPast (h.R.leg (pr.J M)).k₀
    rw [hS']
    exact Measurable.of_eval fun x => Measurable.of_eval fun j => h2 x _
  obtain ⟨Bad, hBad⟩ : ∃ Bad : ℕ → Set h.Ω, Bad = fun i => E ∩
      {ω | (∀ i' ≤ i, legLen h.R i' < τs i' ω) ∧
        (∀ i' < i, JumpClose h.R ((q ω).1) (1 / 20) i' ω) ∧
        (∀ i' < i, LegKept h.R ((q ω).1) Hk (1 / 80) i' ω) ∧
        ¬ LegKept h.R ((q ω).1) Hk (1 / 80) i ω} := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin D.length) → Set h.Ω, A = fun J' => E ∩
      {ω | (S' J' ω)ᵀ * S' J' ω = 1 ∧ KeptBound ((h.R.leg (pr.J M)).dat ω 0) (S' J' ω)
        (Real.exp (-(1 / 80 * tN h.R (pr.J M)))) (Hk / 2)} := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr : Finset (Fin D.length) → Set h.Ω, Fr = fun J' => A J' ∩
      {ω | legLen h.R (pr.J M) < τs (pr.J M) ω ∧
        (∀ θ : Fin J'.card → ℝ, Rq ((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M)))
          (colVec (S' J' ω) θ) ≤ Real.exp u * ∑ i, θ i ^ 2) ∧
        ¬ ∃ W : Submodule ℝ (Fin J'.card → ℝ),
          ((J'.card : ℝ) - Module.finrank ℝ W) * lam ≤ J'.card * (Real.log (1 /
              Real.exp (-(1 / 80 * tN h.R (pr.J M)))) + CF *
            (((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0) *
                Real.sqrt (h.R.leg (pr.J M)).γ +
              ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0) * J'.card *
                (h.R.leg (pr.J M)).γ) + x + u) ∧
          ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤
            Rq ((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M))) (colVec (S' J' ω) θ)} := ⟨_, rfl⟩
  have hBadμ : ∀ i ∈ Finset.range (pr.J M), h.μ (Bad i) ≤ ENNReal.ofReal
      (Ce * (1 + legEnd h.R i) * Real.exp (Ce * D.length - ce / (h.R.leg 0).γ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := hKeep D.length (fun ω => (q ω).1) b E hSm hb hstart i (by omega) Set.univ
      MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at h1
    rw [hBad]
    exact h1
  have hFrμ : ∀ J' ∈ (Finset.univ : Finset (Fin D.length)).powerset, h.μ (Fr J') ≤
      ENNReal.ofReal (Real.exp (-(cF * x ^ 2 / ((h.R.leg (pr.J M)).γ *
            ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0)))) +
          CF * (1 + ((h.R.leg (pr.J M)).t (legLen h.R (pr.J M)) - (h.R.leg (pr.J M)).t 0)) *
            Real.exp (CF * J'.card - cF / (h.R.leg (pr.J M)).γ)) := by
    intro J' _
    have hA' : ∀ ω ∈ A J', (S' J' ω)ᵀ * S' J' ω = 1 ∧
        KeptBound ((h.R.leg (pr.J M)).dat ω 0) (S' J' ω)
          (Real.exp (-(1 / 80 * tN h.R (pr.J M)))) (Hk / 2) := fun ω hω => by
      rw [hA] at hω
      exact hω.2
    have h1 := hFloor J'.card (S' J') (Real.exp (-(1 / 80 * tN h.R (pr.J M)))) x u lam (A J')
      (hS'm J') (Real.exp_pos _) (Real.exp_le_one_iff.2 (by
        have := hTpos (pr.J M) (by omega) le_rfl
        linarith)) hx (hu ▸ add_nonneg hlogZ hLam) hM0 hA' Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at h1
    rw [hFr]
    exact h1
  have hcover : E ⊆ (⋃ i ∈ Finset.range (pr.J M), Bad i) ∪
      ⋃ J' ∈ (Finset.univ : Finset (Fin D.length)).powerset, Fr J' := by
    intro ω hω
    have hω' := hω
    rw [hE] at hω'
    obtain ⟨S, hS, hSW, hSD⟩ := hω'.2.2.2.1
    have hτω : ∀ i ≤ pr.J M, legLen h.R i < τs i ω := fun i hi => hτ i hi ω (hguard ω hω i hi)
    have hsupp : ∀ i x, x ∉ listSet h.L D → (q ω).1 x i = 0 := by
      intro i x hx'
      have h1 := (hwarm ω hω).1.1 x (fun k hk => hx' (Finset.mem_image.2
        ⟨D.get k, List.mem_toFinset.2 (List.get_mem _ _), hk⟩)) i
      exact h1
    -- the returns keep the columns
    have hclose : ∀ i < pr.J M, JumpClose h.R ((q ω).1) (1 / 20) i ω := by
      intro i hi θ
      have hjl := hω'.2.1.1.2.2.1 (i + 1) (by omega) (by omega)
      have hfar : ∀ x z y, (h.R.Δacc (i + 1 - 1) ω x z ≠ 0 ∨ h.R.Δacc (i + 1 - 1) ω z x ≠ 0) →
          y ∈ listSet h.L D → Real.exp (8 * tN h.R (i + 1)) ≤ torusDist x y :=
        fun x z y hxz hy => lastFrames_far h hOK ω hS hSD hsM hT1 hTj2 (by omega) (by omega)
          hxz hy
      have hop := hjl (listSet h.L D) hfar
      have eds : gOut h.R ω (i + 1) = (h.R.leg (i + 1)).dat ω 0 := by
        rw [gOut, LegRun.datAt, Nat.sub_self]
      have ed : gIn h.R ω (i + 1) = (h.R.leg i).dat ω (legLen h.R i) := rfl
      rw [eds, ed] at hop
      have g1 := (hguard ω hω i (by omega) (legLen h.R i) le_rfl).2
      have g2 := (hguard ω hω (i + 1) (by omega) 0 (Nat.zero_le _)).2
      obtain ⟨H, hH, hm, hβ, hν, hG, hmass⟩ :=
        lastFrames_state (h.R.leg i) (hH0 i) (hγi i) ω _ g1
      obtain ⟨Hs, hHs, -, -, hνs, hGs, hmasss⟩ :=
        lastFrames_state (h.R.leg (i + 1)) (hH0 (i + 1)) (hγi (i + 1)) ω 0 g2
      have hγ1 : (h.R.leg i).γ = (h.R.leg 0).γ := (hpar i).2.1
      have hγ2 : (h.R.leg (i + 1)).γ = (h.R.leg 0).γ := (hpar (i + 1)).2.1
      have ht1 : (h.R.leg i).t (legLen h.R i) = tN h.R (i + 1) := by
        unfold Run.t tN legLen
        rw [(hpar i).2.2.2.1, hk0 i]
        congr 1
        have := hmono (Nat.lt_succ_self i)
        simp only [Nat.succ_eq_add_one] at this
        omega
      have ht2 : (h.R.leg (i + 1)).t 0 = tN h.R (i + 1) := by
        unfold Run.t tN
        rw [(hpar (i + 1)).2.2.2.1, hk0 (i + 1), add_zero]
      have hE2 : (h.R.leg (i + 1)).E = (h.R.leg i).E := (hpar (i + 1)).1.trans (hpar i).1.symm
      have hββ : ((h.R.leg (i + 1)).dat ω 0).β = ((h.R.leg i).dat ω (legLen h.R i)).β := by
        change remVar (h.R.leg (i + 1)).γ ((h.R.leg (i + 1)).t 0) =
          remVar (h.R.leg i).γ ((h.R.leg i).t (legLen h.R i))
        rw [hγ1, hγ2, ht1, ht2]
      have hmm : ((h.R.leg (i + 1)).dat ω 0).m = ((h.R.leg i).dat ω (legLen h.R i)).m := by
        change 1 / (h.R.leg (i + 1)).γ = 1 / (h.R.leg i).γ
        rw [hγ1, hγ2]
      have hβm : ((h.R.leg i).dat ω (legLen h.R i)).β *
          ((h.R.leg i).dat ω (legLen h.R i)).m ≤ 1 := by
        change remVar (h.R.leg i).γ ((h.R.leg i).t (legLen h.R i)) * (1 / (h.R.leg i).γ) ≤ 1
        rw [ht1, remVar, mul_comm, ← mul_assoc, one_div_mul_cancel (hγi i).ne', one_mul]
        exact Real.exp_le_one_iff.2 (by
          have := hTpos (i + 1) (by omega) (by omega)
          linarith)
      rw [hE2] at hνs hGs
      have hv : ∀ a ∉ listSet h.L D, colVec ((q ω).1) θ a = 0 := by
        intro a ha
        unfold colVec
        rw [mulVec, dotProduct, Finset.sum_eq_zero fun k _ => by rw [hsupp k a ha, zero_mul],
          Complex.ofReal_zero]
      have h1 := lastFrames_jump hH hHs hβ hm hββ hmm hβm hν hνs hG hGs hmass hmasss
        (Real.exp_pos _).le hop hv
      have h2 : Real.exp (-(Real.exp (tN h.R (i + 1)) / 10)) ≤
          Real.exp (-(1 / 20 * Real.exp (legEnd h.R i))) := by
        have e : legEnd h.R i = tN h.R (i + 1) := rfl
        rw [e]
        exact Real.exp_le_exp.2 (by
          have := Real.exp_pos (tN h.R (i + 1))
          linarith)
      refine ⟨h1.1.trans (mul_le_mul_of_nonneg_right h2 ?_),
        h1.2.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))⟩
      exact Finset.sum_nonneg fun a _ => sq_nonneg _
    by_cases hex : ∃ i, i < pr.J M ∧ ¬ LegKept h.R ((q ω).1) Hk (1 / 80) i ω
    · left
      obtain ⟨hi, hbadi⟩ := Nat.find_spec hex
      refine Set.mem_biUnion (Finset.mem_range.2 hi) ?_
      rw [hBad]
      refine ⟨hω, fun i' hi' => hτω i' (by omega), fun i' hi' => hclose i' (by omega),
        fun i' hi' => ?_, hbadi⟩
      by_contra hc
      exact Nat.find_min hex hi' ⟨by omega, hc⟩
    · right
      have hall : ∀ i < pr.J M, LegKept h.R ((q ω).1) Hk (1 / 80) i ω := fun i hi => by
        by_contra hc
        exact hex ⟨i, hi, hc⟩
      obtain ⟨j, hj⟩ : ∃ j, pr.J M = j + 1 := ⟨pr.J M - 1, by omega⟩
      have hend : legEnd h.R j = tN h.R (pr.J M) := by
        rw [hj]
        rfl
      have hk2 : KeptBound ((h.R.leg (pr.J M)).dat ω 0) ((q ω).1)
          (Real.exp (-(1 / 80 * tN h.R (pr.J M)))) (Hk / 2) := by
        have g1 := (hguard ω hω j (by omega) (legLen h.R j) le_rfl).2
        have g2 := (hguard ω hω (j + 1) (by omega) 0 (Nat.zero_le _)).2
        obtain ⟨-, -, -, -, -, -, hmass⟩ := lastFrames_state (h.R.leg j) (hH0 j) (hγi j) ω _ g1
        obtain ⟨-, -, -, -, -, -, hmasss⟩ :=
          lastFrames_state (h.R.leg (j + 1)) (hH0 (j + 1)) (hγi (j + 1)) ω 0 g2
        have hkept := (hall j (by omega)).2
        have hcl := hclose j (by omega)
        rw [← hend, hj]
        exact hjump (legEnd h.R j) (hTjJ.trans_eq hend.symm) h.L _ _ ((q ω).1) hmass hmasss
          (fun θ => (hcl θ).1) (fun θ => (hcl θ).2) hkept
      obtain ⟨J', hJ'⟩ : ∃ J' : Finset (Fin D.length),
          J' = Finset.univ.filter fun i => u' i ω ≠ 0 := ⟨_, rfl⟩
      refine Set.mem_biUnion (Finset.mem_powerset.2 (Finset.subset_univ J')) ?_
      obtain ⟨horth, hnorm, hspan⟩ := hu' ω
      have hcol : ∀ k : Fin J'.card, u' (J'.equivFin.symm k).val ω ≠ 0 := fun k => by
        have h1 := (J'.equivFin.symm k).property
        rw [Finset.mem_def] at h1
        have h2 : (J'.equivFin.symm k).val ∈ Finset.univ.filter fun i => u' i ω ≠ 0 := by
          rw [← hJ']
          exact (J'.equivFin.symm k).property
        exact (Finset.mem_filter.1 h2).2
      have hgram : (S' J' ω)ᵀ * S' J' ω = 1 := by
        ext a c
        have e : ((S' J' ω)ᵀ * S' J' ω) a c =
            u' (J'.equivFin.symm a).val ω ⬝ᵥ u' (J'.equivFin.symm c).val ω := by
          rw [hS']
          rfl
        rw [e]
        by_cases hac : a = c
        · subst hac
          rw [one_apply_eq]
          exact (hnorm _).resolve_left (hcol a)
        · rw [one_apply_ne hac]
          refine horth _ _ fun h1 => hac ?_
          have h2 := J'.equivFin.symm.injective (Subtype.ext h1)
          exact h2
      have hrange : LinearMap.range (S' J' ω).mulVecLin = LinearMap.range ((q ω).1).mulVecLin := by
        rw [← hspan]
        have e : LinearMap.range (S' J' ω).mulVecLin =
            Submodule.span ℝ (Set.range fun k => u' (J'.equivFin.symm k).val ω) := by
          rw [Matrix.range_mulVecLin, hS']
          rfl
        rw [e]
        apply le_antisymm
        · exact Submodule.span_mono (by
            rintro _ ⟨k, rfl⟩
            exact ⟨_, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hi : u' i ω = 0
          · change u' i ω ∈ _
            rw [hi]
            exact Submodule.zero_mem _
          · have hiJ : i ∈ J' := by
              rw [hJ']
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
            refine Submodule.subset_span ⟨J'.equivFin ⟨i, hiJ⟩, ?_⟩
            dsimp only
            rw [Equiv.symm_apply_apply]
      have hcv : ∀ θ : Fin J'.card → ℝ, ∃ θ' : Fin D.length → ℝ,
          (S' J' ω) *ᵥ θ = (q ω).1 *ᵥ θ' := fun θ => by
        have h1 : (S' J' ω) *ᵥ θ ∈ LinearMap.range ((q ω).1).mulVecLin :=
          hrange ▸ ⟨θ, rfl⟩
        obtain ⟨θ', hθ'⟩ := h1
        exact ⟨θ', hθ'.symm⟩
      have hsupp' : ∀ (θ : Fin J'.card → ℝ), ∀ x ∉ listSet h.L D, ((S' J' ω) *ᵥ θ) x = 0 := by
        intro θ x hx'
        obtain ⟨θ', hθ'⟩ := hcv θ
        rw [hθ', mulVec, dotProduct]
        exact Finset.sum_eq_zero fun k _ => by rw [hsupp k x hx', zero_mul]
      have hnorm' : ∀ θ : Fin J'.card → ℝ,
          ∑ x, ((S' J' ω) *ᵥ θ) x ^ 2 = ∑ i, θ i ^ 2 := by
        intro θ
        have h1 : (S' J' ω *ᵥ θ) ⬝ᵥ (S' J' ω *ᵥ θ) = θ ⬝ᵥ θ := by
          rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hgram, one_mulVec]
        simp only [dotProduct, ← sq] at h1
        exact h1
      have hkJ : KeptBound ((h.R.leg (pr.J M)).dat ω 0) (S' J' ω)
          (Real.exp (-(1 / 80 * tN h.R (pr.J M)))) (Hk / 2) := by
        intro θ
        obtain ⟨θ', hθ'⟩ := hcv θ
        have e : colVec (S' J' ω) θ = colVec ((q ω).1) θ' := by
          unfold colVec
          rw [hθ']
        rw [e]
        exact hk2 θ'
      have gJ := (hguard ω hω (pr.J M) le_rfl (legLen h.R (pr.J M)) le_rfl).2
      obtain ⟨H, hH, -, hβ, hν, hG, -⟩ :=
        lastFrames_state (h.R.leg (pr.J M)) (hH0 _) (hγi _) ω _ gJ
      have hrq : ∀ θ : Fin J'.card → ℝ,
          Rq ((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M))) (colVec (S' J' ω) θ) =
            (S' J' ω *ᵥ θ) ⬝ᵥ (((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M))).G.map
              Complex.im *ᵥ (S' J' ω *ᵥ θ)) := fun θ => by
        rw [rq_colVec_src hH _ hβ hν hG, Stage.srcGram, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose]
      have edT : h.dT pr M ω = (h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M)) := rfl
      have hup : ∀ θ : Fin J'.card → ℝ,
          Rq ((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M))) (colVec (S' J' ω) θ) ≤
            Real.exp u * ∑ i, θ i ^ 2 := by
        intro θ
        have hL := hω'.2.2.1
        rw [edT] at hL
        have h1 : ∀ x z : Site h.L, ‖((h.R.leg (pr.J M)).dat ω (legLen h.R (pr.J M))).G x z‖ ≤
            Real.exp (h.logZ pr M) := fun x z =>
          (le_max_right _ _).trans ((le_max_right _ _).trans (hL x x z))
        have h2 := lastFrames_upper _ (listSet h.L D) (S' J' ω *ᵥ θ) (hsupp' θ)
          (Real.exp_pos _).le h1
        have h3 : ((listSet h.L D).card : ℝ) ≤ Real.exp (Real.log M) := by
          refine le_trans ?_ hlM
          exact_mod_cast Finset.card_image_le.trans (List.toFinset_card_le D)
        rw [hrq, hu, Real.exp_add]
        refine h2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
          (Finset.sum_nonneg fun x _ => sq_nonneg _)) ?_)
        rw [hnorm']
      refine hFr ▸ ⟨?_, hτω (pr.J M) le_rfl, hup, ?_⟩
      · rw [hA]
        exact ⟨hω, hgram, hkJ⟩
      rintro ⟨W, hW1, hW2⟩
      refine hω'.2.2.2.2 ⟨W.map (S' J' ω).mulVecLin, ?_, ?_, ?_⟩
      · rintro v ⟨θ, -, rfl⟩ x hx'
        exact hsupp' θ x hx'
      · have hinj : Function.Injective (S' J' ω).mulVecLin := by
          intro θ₁ θ₂ h12
          have h1 := congrArg ((S' J' ω)ᵀ *ᵥ ·) h12
          simpa only [mulVecLin_apply, mulVec_mulVec, hgram, one_mulVec] using h1
        have hfr : Module.finrank ℝ (W.map (S' J' ω).mulVecLin) = Module.finrank ℝ W :=
          (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
        have hcard : J'.card = ((q ω).1).rank := by
          have h1 := LinearMap.finrank_range_of_inj hinj
          rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
          exact h1.symm.trans (Matrix.finrank_range_mulVecLin _)
        have hrank : (1 - 1 / 200) * (D.length : ℝ) ≤ J'.card := by
          obtain ⟨⟨-, -, -, hsrc, -, hdim⟩, -⟩ := hwarm ω hω
          have h1 : (q ω).2.rank ≤ ((q ω).1).rank := by
            rw [← hsrc, Stage.srcGram]
            exact Matrix.rank_mul_le_right _ _
          rw [hcard]
          exact hdim.trans (by exact_mod_cast h1)
        have hmd : J'.card ≤ D.length := by
          have h1 := Finset.card_le_univ J'
          rwa [Fintype.card_fin] at h1
        have hb' : Real.log (1 / Real.exp (-(1 / 80 * tN h.R (pr.J M)))) =
            1 / 80 * tN h.R (pr.J M) := by
          rw [one_div (Real.exp _), Real.log_inv, Real.log_exp, neg_neg]
        rw [hb'] at hW1
        have h1 := hW1.trans (mul_le_mul_of_nonneg_left (hdef J'.card hmd) (Nat.cast_nonneg _))
        have h2 : (J'.card : ℝ) - Module.finrank ℝ W ≤ J'.card * (3 / 199) := by
          refine le_of_mul_le_mul_right ?_ hM0
          rwa [mul_assoc]
        have h3 : ((listSet h.L D).card : ℝ) ≤ D.length := by
          exact_mod_cast Finset.card_image_le.trans (List.toFinset_card_le D)
        rw [hfr]
        linarith
      · rintro v ⟨θ, hθ, rfl⟩
        have h1 := hW2 θ hθ
        rw [hrq] at h1
        rw [← hlam, mulVecLin_apply, hnorm', edT]
        exact h1
  refine le_trans (measure_mono hcover) ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hBadμ)
  · exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hFrμ)

/-! ### All lists of the family -/

/-- Up to translation by the period, there are at most `L²·6(4(h+1)^4)^n` lists from all roots,
and each list has a representative with the same torus sites. -/
lemma lastFrames_reps (L : ℕ) [NeZero L] (n h H : ℕ) :
    ∃ Ds : Finset (List (ℤ × ℤ)), Ds.card ≤ L ^ 2 * (6 * (4 * (h + 1) ^ 4) ^ n) ∧
      (∀ D ∈ Ds, ∃ root, IsListFrom root n h H D) ∧
      ∀ root D, IsListFrom root n h H D →
        ∃ D' ∈ Ds, listSet L D' = listSet L D ∧ D'.length = D.length := by
  classical
  have hfin : ∀ r : ℤ × ℤ, {D | IsListFrom r n h H D}.Finite ∧
      {D | IsListFrom r n h H D}.ncard ≤ 6 * (4 * (h + 1) ^ 4) ^ n := fun r =>
    Set.encard_le_coe_iff_finite_ncard_le.1 (card_listFrom_le r n h H)
  refine ⟨(Finset.range L ×ˢ Finset.range L).biUnion fun p =>
    ((hfin ((p.1 : ℤ), (p.2 : ℤ))).1).toFinset, ?_, fun D hD => ?_, fun root D hD => ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (6 * (4 * (h + 1) ^ 4) ^ n) fun p _ => ?_).trans ?_
    · rw [← Set.ncard_eq_toFinset_card _ (hfin _).1]
      exact (hfin _).2
    · rw [Finset.card_product, Finset.card_range, smul_eq_mul, sq]
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hD
    rw [Set.Finite.mem_toFinset] at hp
    exact ⟨_, hp⟩
  · have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = root.1 % L :=
      ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = root.2 % L :=
      ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hL.ne')⟩
    have haL : a < L := by
      have := Int.emod_lt_of_pos root.1 hL
      omega
    have hcL : c < L := by
      have := Int.emod_lt_of_pos root.2 hL
      omega
    obtain ⟨f, hf⟩ : ∃ f : ℤ × ℤ → ℤ × ℤ, f = fun y =>
        (y.1 - L * (root.1 / L), y.2 - L * (root.2 / L)) := ⟨_, rfl⟩
    have hD' : IsListFrom ((a : ℤ), (c : ℤ)) n h H (D.map f) := by
      obtain ⟨σ, step, ray, sel, qs, lo, hi, h1, h2, h3, h4, rfl⟩ := hD
      refine ⟨σ, step, ray, sel, qs, lo, hi, h1, h2, h3, h4, ?_⟩
      unfold listSites
      rw [List.map_flatMap]
      congr 1
      funext j
      rw [List.map_map]
      congr 1
      funext q
      have e1 : root.1 - L * (root.1 / L) = a := by rw [ha, Int.emod_def]
      have e2 : root.2 - L * (root.2 / L) = c := by rw [hc, Int.emod_def]
      simp only [hf, Function.comp_apply, Prod.mk.injEq]
      constructor
      · rw [← e1]; ring
      · rw [← e2]; ring
    refine ⟨D.map f, Finset.mem_biUnion.2 ⟨(a, c), Finset.mem_product.2
      ⟨Finset.mem_range.2 haL, Finset.mem_range.2 hcL⟩, ?_⟩, ?_, List.length_map _⟩
    · rw [Set.Finite.mem_toFinset]
      exact hD'
    have hto : ∀ y, toSite L (f y) = toSite L y := fun y => by
      simp [hf, toSite]
    have e : (D.map f).toFinset = D.toFinset.image f := by
      ext y
      simp [List.mem_toFinset]
    unfold listSet
    rw [e, Finset.image_image]
    exact Finset.image_congr fun y _ => hto y

/-! ### The sizes of `M` -/

/-- `Λ²M^{−3·10⁻⁹}` tends to zero, so every multiple of it is eventually at most one, above any
thresholds for `M` and `Λ = log M`. -/
lemma lastFrames_rows (A K0 L0 : ℝ) : ∀ᶠ M : ℝ in atTop,
    K0 ≤ M ∧ L0 ≤ Real.log M ∧ A * (Real.log M ^ 2 * M ^ (-(3 / 10 ^ 9) : ℝ)) ≤ 1 := by
  have h1 : Tendsto (fun M : ℝ => Real.log M ^ 2 * M ^ (-(3 / 10 ^ 9) : ℝ)) atTop (𝓝 0) := by
    have h2 := (isLittleO_log_rpow_rpow_atTop (s := 3 / 10 ^ 9) 2
      (by norm_num)).tendsto_div_nhds_zero
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, Real.rpow_two]
  have h3 := h1.const_mul A
  rw [mul_zero] at h3
  filter_upwards [eventually_ge_atTop K0, Real.tendsto_log_atTop.eventually_ge_atTop L0,
    h3.eventually_le_const zero_lt_one] with M hK hL hA
  exact ⟨hK, hL, hA⟩

end Anderson2D.Inner
