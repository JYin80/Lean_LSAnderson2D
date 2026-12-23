module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.Source.StageEst
public import Anderson2D.Source.PairJoin
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.Stage.PropAssemblyPath

/-!
# The propagation of a source

The propagation of one prescribed source over all stages and corrections, §16.4 and §24.5
[rg:sources].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### One stage and one join for a fixed history -/

section Step

/-- The rank of an idempotent matrix is its trace. -/
private theorem sr_rank {M : Matrix (Fin kk) (Fin kk) ℝ} (h : M * M = M) :
    (M.rank : ℝ) = M.trace := by
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' M)) (Matrix.toLin' M) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by
      rintro x ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]⟩
  have ht := hp.trace
  rw [Matrix.trace_toLin'_eq] at ht
  rw [ht, Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]

/-- The form of an orthogonal projection is the square norm of the projection. -/
private theorem sr_proj_form {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : v ⬝ᵥ (P *ᵥ v) = ∑ j, (P *ᵥ v) j ^ 2 := by
  have h0 : ∀ w : Fin kk → ℝ, ∑ j, w j ^ 2 = w ⬝ᵥ w := fun w => by simp only [dotProduct, sq]
  rw [h0, dotProduct_mulVec (P *ᵥ v), ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2,
    dotProduct_comm]

/-- An orthogonal projection does not increase the square norm. -/
private theorem sr_proj_le {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (v : Fin kk → ℝ) :
    ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h0 : ∀ w : Fin kk → ℝ, ∑ j, w j ^ 2 = w ⬝ᵥ w := fun w => by simp only [dotProduct, sq]
  have h1 := sr_proj_form hP v
  have h2 : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := by
    rw [← h0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_comm (P *ᵥ v) v, h1,
    ← h0 (P *ᵥ v)] at h2
  rw [h0 v]
  linarith

/-- The Gram of a restricted source. -/
private theorem sr_gram_mul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ)
    (P : Matrix (Fin kk) (Fin kk) ℝ) : srcGram d (S * P) = Pᵀ * srcGram d S * P := by
  simp only [srcGram, transpose_mul, Matrix.mul_assoc]

/-- The Gram matrix is symmetric when `G` is. -/
private theorem sr_gram_symm {d : RespData l} (hG : d.Gᵀ = d.G) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcGram d S).IsSymm := by
  have h : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by
    rw [← transpose_map, hG]
  rw [IsSymm, srcGram, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]

/-- The resolvent of a positive solution is symmetric. -/
private theorem sr_root_symm {d : RespData l} (hd : SrcRoot d) : d.Gᵀ = d.G := by
  obtain ⟨-, hβ, hy, -, hL, hroot⟩ := hd
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [Matrix.nonsing_inv_apply_not_isUnit d.C hn] at hroot
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hroot
    simp at this
  have hCT : d.Cᵀ = d.C := by
    have h1 : (d.C⁻¹)ᵀ = d.C⁻¹ := by
      rw [hroot, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
    rw [transpose_nonsing_inv] at h1
    have h2 := congrArg Inv.inv h1
    rwa [nonsing_inv_nonsing_inv _ hu, nonsing_inv_nonsing_inv _ (by rwa [det_transpose])] at h2
  ext a b
  have h := congrFun (congrFun hCT a) b
  simp only [transpose_apply, RespData.C, of_apply] at h ⊢
  have ha : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
  have hb : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy b)).ne'
  have hβ' : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have h3 : ((d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y b) : ℂ)) * d.G b a =
      ((d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y b) : ℂ)) * d.G a b := by
    linear_combination h
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hβ' ha) hb) h3

/-- The projections of a stage are orthogonal projections. -/
private theorem sr_run_proj {ds : ℕ → RespData l} {q : Src l kk} {θ : ℝ} (hθ : 0 < θ)
    (hP : IsOrthProj q.2) : ∀ r, (∀ i ≤ r, (ds i).Gᵀ = (ds i).G) →
      IsOrthProj (srcRun (1 - θ) (1 + θ) ds q r)
  | 0, _ => hP
  | r + 1, hG => by
    have ih := sr_run_proj hθ hP r fun i hi => hG i (by omega)
    refine (srcDel_spec (sr_gram_symm (hG (r + 1) le_rfl) _) ih ?_ (show 1 - θ < 1 by linarith)
      (show 1 < 1 + θ by linarith)).1
    rw [sr_gram_mul, ih.1.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ih.2]

/-- The end of a stage: after at least one deletion the Gram of the restricted source is within `θ`
of the identity on the range of the projection. -/
private theorem sr_run_gram {ds : ℕ → RespData l} {q : Src l kk} {θ : ℝ} (hθ : 0 < θ)
    (hP : IsOrthProj q.2) {r : ℕ} (hr : 1 ≤ r) (hG : ∀ i ≤ r, (ds i).Gᵀ = (ds i).G)
    (v : Fin kk → ℝ) :
    let P := srcRun (1 - θ) (1 + θ) ds q r
    |v ⬝ᵥ ((srcGram (ds r) (q.1 * P) - P) *ᵥ v)| ≤ θ * ∑ j, (P *ᵥ v) j ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  intro P
  have ih := sr_run_proj hθ hP r fun i hi => hG i (by omega)
  set P₀ := srcRun (1 - θ) (1 + θ) ds q r with hP₀
  obtain ⟨h1, h2, -, h4, -⟩ := srcDel_spec (sr_gram_symm (hG (r + 1) le_rfl) (q.1 * P₀)) ih (by
    rw [sr_gram_mul, ih.1.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ih.2])
    (show 1 - θ < 1 by linarith) (show 1 < 1 + θ by linarith)
  change IsOrthProj P at h1
  change P₀ * P = P at h2
  have hSP : q.1 * P₀ * P = q.1 * P := by rw [Matrix.mul_assoc, h2]
  have hgr : srcGram (ds (r + 1)) (q.1 * P) = P * srcGram (ds (r + 1)) (q.1 * P₀) * P := by
    rw [← hSP, sr_gram_mul, h1.1.eq]
  have h5 : (1 - θ) * ∑ j, (P *ᵥ v) j ^ 2 ≤
      v ⬝ᵥ ((P * srcGram (ds (r + 1)) (q.1 * P₀) * P) *ᵥ v) := (h4 v).1
  have h6 : v ⬝ᵥ ((P * srcGram (ds (r + 1)) (q.1 * P₀) * P) *ᵥ v) ≤
      (1 + θ) * ∑ j, (P *ᵥ v) j ^ 2 := (h4 v).2
  rw [hgr, sub_mulVec, dotProduct_sub, sr_proj_form h1, abs_le]
  constructor
  · linarith
  · linarith

/-- The restriction of a source by a projection keeps the norm bound. -/
private theorem sr_src_norm {S : Matrix (Site l) (Fin kk) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ v : Fin kk → ℝ, ∑ x, (S *ᵥ v) x ^ 2 ≤ M * ∑ j, v j ^ 2)
    {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P) (v : Fin kk → ℝ) :
    ∑ x, ((S * P) *ᵥ v) x ^ 2 ≤ M * ∑ j, v j ^ 2 := by
  rw [← mulVec_mulVec]
  exact (hS _).trans (mul_le_mul_of_nonneg_left (sr_proj_le hP v) hM)

/-- `F ≥ 0`. -/
private theorem sr_F_nonneg {d : RespData l} (hβ : 0 ≤ d.β) (S : Matrix (Site l) (Fin kk) ℝ) :
    0 ≤ srcF d S :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hβ (sq_nonneg _)))

/-- `SrcGood` is monotone in the bounds. -/
private theorem sr_good_mono {d : RespData l} {p : Fin kk → Site l} {B B' f f' dim dim' : ℝ}
    {q : Src l kk} (hB : B ≤ B') (hf : f ≤ f') (hd : dim' ≤ dim) (h : SrcGood d p B f dim q) :
    SrcGood d p B' f' dim' q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, fun v => (h5 v).trans (mul_le_mul_of_nonneg_right hB
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)), h6.trans hf, hd.trans h7⟩

end Step

/-! ### Borel property -/

section Meas

open Filter Topology Polynomial
open Anderson2D.PathWarm

omit [NeZero l] in
/-- The functional calculus of a continuous function on real matrices is Borel. -/
private theorem sr_cfc_meas {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → ℝ}
    (hf : Continuous f) : Measurable fun V : Matrix ι ι ℝ => cfc f V := by
  obtain ⟨p, hp⟩ := tsEventMeas_poly_approx hf
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · have e : ∀ g : ℝ → ℝ, cfc g V = (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
          diagonal (fun i => g (hV.eigenvalues i)) * star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
        fun g => by
          rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
          rfl
      simp only [e]
      have hc : Continuous fun D : ι → ℝ =>
          (hV.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal D * star (hV.eigenvectorUnitary :
            Matrix ι ι ℝ) :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal)).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of a product of real matrices. -/
private theorem sr_mul_meas {α β γ : Type*} [Fintype β] {A : Ω → Matrix α β ℝ}
    {B : Ω → Matrix β γ ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ => (hA.eval_matrix).mul hB.eval_matrix

/-- Measurability of the Gram. -/
private theorem sr_gram_meas {D : Ω → RespData l} {S : Ω → Matrix (Site l) (Fin kk) ℝ}
    (hG : Measurable fun ω => (D ω).G) (hS : Measurable S) :
    Measurable fun ω => srcGram (D ω) (S ω) := by
  have hT : Measurable fun ω => (S ω)ᵀ := Measurable.of_eval_matrix _ fun x z => hS.eval_matrix
  have hI : Measurable fun ω => (D ω).G.map Complex.im :=
    Measurable.of_eval_matrix _ fun x z => Complex.measurable_im.comp hG.eval_matrix
  exact sr_mul_meas (sr_mul_meas hT hI) hS

/-- Measurability of `F`. -/
private theorem sr_F_meas {D : Ω → RespData l} {m₀ β₀ : ℝ} (hD : TsEvent_DatOK D m₀ β₀)
    {S : Ω → Matrix (Site l) (Fin kk) ℝ} (hS : Measurable S) :
    Measurable fun ω => srcF (D ω) (S ω) := by
  have hg : ∀ x z, Measurable fun ω => (D ω).G x z := fun x z => hD.G.eval_matrix
  have hs : ∀ x z, Measurable fun ω => S ω x z := fun x z => hS.eval_matrix
  have hy := tsEvent_y hD
  have hU : ∀ x j, Measurable fun ω => srcU (D ω) (S ω) x j := fun x j => by
    have e : ∀ ω, srcU (D ω) (S ω) x j = ∑ a, ((Real.sqrt (β₀ * (D ω).y x) : ℝ) : ℂ) *
        (D ω).G x a * (S ω a j : ℂ) := fun ω => by
      rw [srcU, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [diagonal_mul, map_apply, hD.β]
    simp only [e]
    exact Finset.measurable_sum _ fun a _ => ((Complex.measurable_ofReal.comp
      (((hy x).const_mul β₀).sqrt)).mul (hg x a)).mul (Complex.measurable_ofReal.comp (hs a j))
  simp only [srcF, fourth, jumpW, hD.β]
  exact Finset.measurable_sum _ fun x _ => ((Finset.measurable_sum _ fun j _ =>
    ((hU x j).norm.pow_const 2)).pow_const 2).div
      ((((hy x).pow_const 2).const_mul β₀).const_mul (kk : ℝ))

/-- Measurability of the projections along a stage. -/
private theorem sr_run_meas {D : Ω → ℕ → RespData l} {q : Ω → Src l kk} (lo hi : ℝ)
    (hq : Measurable q) : ∀ i, (∀ i' ≤ i, Measurable fun ω => (D ω i').G) →
    Measurable fun ω => srcRun lo hi (D ω) (q ω) i
  | 0, _ => hq.snd
  | i + 1, h => by
    have ih := sr_run_meas lo hi hq i fun i' hi' => h i' (by omega)
    exact (srcOps_measurable lo hi 0).1.comp
      ((sr_gram_meas (h (i + 1) le_rfl) (sr_mul_meas hq.fst ih)).prodMk ih)

/-- The source after a join is a Borel function of the two states and the source before it. -/
private theorem sr_join_meas (τ : ℝ) {D D' : Ω → RespData l} {m₀ β₀ : ℝ}
    (hD : TsEvent_DatOK D m₀ β₀) (hG' : Measurable fun ω => (D' ω).G)
    {q : Ω → Src l kk} (hq : Measurable q) :
    Measurable fun ω => srcJoin τ (D ω) (D' ω) (q ω) := by
  have hy := tsEvent_y hD
  have hC : Measurable fun ω => (D ω).C := Measurable.of_eval_matrix _ (tsEvent_C hD)
  have hL : Measurable fun ω => realL (D ω) := Measurable.of_eval_matrix _ fun x z => by
    simp only [realL, of_apply]
    exact Complex.measurable_re.comp (tsEvent_inv_meas hC).eval_matrix
  have hpw : Measurable fun ω => dpow 1.02 (realL (D ω)) := by
    refine (sr_cfc_meas ?_).comp hL
    exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)
  have hR : Measurable fun ω => (diagonal (jumpRinv (D ω)) * (q ω).1 :
      Matrix (Site l) (Fin kk) ℝ) := Measurable.of_eval_matrix _ fun x z => by
    simp only [diagonal_mul, jumpRinv, hD.β]
    exact (((hy x).const_mul β₀).sqrt.inv).mul hq.fst.eval_matrix
  have hRT : Measurable fun ω => (diagonal (jumpRinv (D ω)) * (q ω).1 :
      Matrix (Site l) (Fin kk) ℝ)ᵀ := Measurable.of_eval_matrix _ fun x z => hR.eval_matrix
  have hP : Measurable fun ω => srcCut τ (D ω) (q ω) :=
    sr_mul_meas hq.snd ((srcOps_measurable (kk := kk) 0 0 τ).2.2.comp
      (sr_mul_meas (sr_mul_meas hRT hpw) hR))
  have hSP := sr_mul_meas hq.fst hP
  exact (sr_mul_meas hSP ((srcOps_measurable (kk := kk) 0 0 0).2.1.comp
    ((sr_gram_meas hG' hSP).prodMk hP))).prodMk hP

end Meas

/-! ### The states of the process -/

section States

open Anderson2D.PathWarm

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κ : Type*}
  (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
  {k : ℕ → ℕ}

/-- The incoming states are measurable for the past at the join. -/
private theorem sr_pre_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j : ℕ) :
    ∃ m₀ β₀ : ℝ, @TsEvent_DatOK l _ _ (gridPast (k j))
      (fun ω => stagePre' E 𝔪 𝔟 ρ m g c k ω j) m₀ β₀ := by
  have hs := stageCorrE'_isSymm c
  have hm := stageCorrE'_measurable k c hΦ hV
  obtain ⟨-, h2, h3⟩ := stagePre_measurable E 𝔪 𝔟 ρ m g (oneCell (stageCorrE' c)) k hk
    (fun j _ => hm j) (fun _ _ => measurable_const) j
  simp only [← stagePreE_oneCell E 𝔪 𝔟 ρ m g (stageCorrE' c) k hs] at h2 h3
  exact ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j)),
    @TsEvent_DatOK.mk l _ _ (gridPast (k j)) _ _ _ (fun _ => rfl) (fun _ => rfl) h2 h3⟩

/-- The states at the nodes are measurable for the past. -/
private theorem sr_data_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (i : ℕ) :
    Measurable[gridPast i] (fun ω => (stageData' E 𝔪 𝔟 ρ m g c k ω i).G) := by
  have hs := stageCorrE'_isSymm c
  have hm := stageCorrE'_measurable k c hΦ hV
  obtain ⟨-, h2, -⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell (stageCorrE' c)) k hk
    (fun j _ => hm j) (fun _ _ => measurable_const) i
  simp only [← stageDataE_oneCell E 𝔪 𝔟 ρ m g (stageCorrE' c) k hs] at h2
  exact h2

/-- The states of a stage are measurable for the past at its end. -/
private theorem sr_ds_meas (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j i : ℕ) :
    Measurable[gridPast (k (j + 1))] (fun ω => (stageDs E 𝔪 𝔟 ρ m g c k ω j i).G) := by
  by_cases h : i < k (j + 1) - k j
  · simp only [stageDs, h, ↓reduceIte]
    exact (sr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (k j + i)).mono
      (gridPast_mono (by omega)) le_rfl
  · simp only [stageDs, h, ↓reduceIte]
    obtain ⟨m₀, β₀, h1⟩ := sr_pre_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (j + 1)
    exact @TsEvent_DatOK.G l _ _ (gridPast (k (j + 1))) _ _ _ h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The last state of a stage is the incoming state of the next join. -/
private theorem sr_ds_end (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j (k (j + 1) - k j) = stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1) := by
  simp only [stageDs, lt_irrefl, ↓reduceIte]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first state of a stage is the outgoing state of its join. -/
private theorem sr_ds_zero (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j 0 = stageData' E 𝔪 𝔟 ρ m g c k ω (k j) := by
  have h : 0 < k (j + 1) - k j := by
    have := hk (Nat.lt_add_one j)
    omega
  simp only [stageDs, h, ↓reduceIte, Nat.add_zero]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Two families that agree at the joins `≤ j` have the same installed corrections there. -/
private theorem sr_corr_congr {c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ} {j : ℕ}
    {ω : GridSpace (Site l) n Ωs}
    (h : ∀ j' ≤ j, c.cell j' = c'.cell j' ∧ c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    ∀ j' ≤ j, stageCorrE' c j' ω = stageCorrE' c' j' ω := fun j' hj' => by
  obtain ⟨h1, h2, h3⟩ := h j' hj'
  simp only [stageCorrE', h1, h2, h3]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of stage `j` read the corrections at the joins `≤ j`. -/
private theorem sr_ds_congr (hk : StrictMono k)
    {c c' : StageCorr' l (GridSpace (Site l) n Ωs) κ} {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (h : ∀ j' ≤ j, stageCorrE' c j' ω = stageCorrE' c' j' ω) :
    stageDs E 𝔪 𝔟 ρ m g c k ω j = stageDs E 𝔪 𝔟 ρ m g c' k ω j := by
  funext i
  unfold stageDs
  split_ifs with hi
  · exact prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk (by omega) h
  · exact prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => h j' (by omega)

end States

/-! ### The parameters -/

section Params

/-- For large `𝔪` a negative power beats four powers of the logarithm. -/
private theorem sr_size {a K : ℝ} (ha : 0 < a) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    1 ≤ Real.log 𝔪 → K * 𝔪 ^ (-a) * Real.log 𝔪 ^ 4 ≤ 1 := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 4 ha).bound (show 0 < (|K| + 1)⁻¹ by positivity)
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h1.and (Filter.eventually_ge_atTop 1))
  refine ⟨m₀, fun 𝔪 h𝔪 hL => ?_⟩
  obtain ⟨h2, h3⟩ := h 𝔪 h𝔪
  have hm0 : 0 < 𝔪 := by linarith
  have hL0 : 0 < Real.log 𝔪 := by linarith
  have hp : 0 < 𝔪 ^ a := Real.rpow_pos_of_pos hm0 a
  have h4 : Real.log 𝔪 ^ (4 : ℝ) = Real.log 𝔪 ^ 4 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg hp.le,
    inv_mul_eq_div, le_div_iff₀ (by positivity), h4] at h2
  rw [Real.rpow_neg hm0.le, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
  have h5 : 0 < Real.log 𝔪 ^ 4 := by positivity
  nlinarith [le_abs_self K]

/-- The cube root undoes the cube. -/
private theorem sr_cbrt {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The fourth root undoes the fourth power. -/
private theorem sr_qrt {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The partial geometric sums at `.9985`. -/
private theorem sr_geom (j : ℕ) :
    ∑ i ∈ Finset.range j, (0.9985 : ℝ) ^ i ≤ 667 * (1 - 0.9985 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) < 0.9985 ^ j := by positivity
    linarith

/-- The parameter rows of §16.4 and §24.5 [rg:sources]: for given constants there is `f_*` such that
for large `𝔪` the barriers are small, the product of the norm factors is at most `exp(1.2)`, the
deletions and the trace losses are at most `δ/2` each, and the norm stays below `𝔪`. -/
private theorem sr_params {C Cs C₁ B₁ CY Ab δ : ℝ} (hC : 1 ≤ C) (hCs : 1 ≤ Cs) (hC₁ : 1 ≤ C₁)
    (hB₁ : 1 ≤ B₁) (hCY : 1 ≤ CY) (hAb : 1 ≤ Ab) (hδ : 0 < δ) :
    ∃ fs 𝔪₀ : ℝ, 0 < fs ∧ fs ≤ δ ∧ ∀ 𝔪 𝔟 Y : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      0 < Y → Y ≤ CY * Real.log 𝔪 →
      1 ≤ Real.log 𝔪 ∧ 1 ≤ 𝔟 ∧ C * 𝔟 ^ (-(3 * bsExp / 4)) * Real.log 𝔪 ≤ 0.0005 ∧
      (∀ j, srcFj 𝔪 fs j ≤ 1 / 64 ∧ C * srcFj 𝔪 fs j ^ (1 / 3 : ℝ) ≤ 0.001) ∧
      4 * B₁ * Y ≤ 𝔪 ∧
      ∀ N : ℕ, (N : ℝ) ≤ 60 * Real.log 𝔪 →
        (∀ j ≤ N, C * ((∑ i ∈ Finset.range j, srcFj 𝔪 fs i ^ (1 / 3 : ℝ)) +
          (j + 1) * 𝔟 ^ (-(3 * bsExp / 4))) ≤ 0.6) ∧
        (∀ j ≤ N, Cs * ∑ i ∈ Finset.range j, srcFj 𝔪 fs i ^ (1 / 3 : ℝ) ≤ δ / 2) ∧
        ∀ j ≤ N, (j + 1) * (8 * C₁ * B₁ * Y / 𝔟 ^ (bsExp / 2)) ≤ δ / 2 := by
  have hbs : 0 < bsExp := by unfold bsExp; norm_num
  have ha : 0 < bsExp / 2 / Ab := by positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (0.0005 / C) (min (0.004 * δ / Cs) (δ / (1000 * C₁ * B₁ * CY))) :=
    ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hκ1 : C * κ ≤ 0.0005 := by
    have : κ ≤ 0.0005 / C := hκ ▸ min_le_left _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hκ2 : Cs * κ ≤ 0.004 * δ := by
    have : κ ≤ 0.004 * δ / Cs := hκ ▸ (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hκ3 : κ * (1000 * C₁ * B₁ * CY) ≤ δ := by
    have : κ ≤ δ / (1000 * C₁ * B₁ * CY) := hκ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / (3000 * C)) (δ / (3000 * Cs)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by positivity) (by positivity)
  have hη1 : C * η ≤ 1 / 3000 := by
    have : η ≤ 1 / (3000 * C) := hη ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη2 : Cs * η ≤ δ / 3000 := by
    have : η ≤ δ / (3000 * Cs) := hη ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨m₁, h₁⟩ := sr_size (K := 1 / κ) ha
  obtain ⟨m₂, h₂⟩ := sr_size (K := 4 * B₁ * CY) one_pos
  refine ⟨min δ (η ^ 3 / 16), max (max m₁ m₂) (Real.exp (max 1 (2 / κ ^ 3))),
    lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  obtain ⟨fs, hfs⟩ : ∃ fs, fs = min δ (η ^ 3 / 16) := ⟨_, rfl⟩
  rw [← hfs]
  have hfs0 : 0 < fs := by rw [hfs]; exact lt_min hδ (by positivity)
  have hfs1 : 16 * fs ≤ η ^ 3 := by
    have : fs ≤ η ^ 3 / 16 := hfs ▸ min_le_right _ _
    linarith
  intro 𝔪 𝔟 Y h𝔪 h𝔟 h𝔪𝔟 hY0 hY
  have h𝔪e : Real.exp (max 1 (2 / κ ^ 3)) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := (Real.exp_pos _).trans_le h𝔪e
  have hL := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪e
  have hL1 := (le_max_left _ _).trans hL
  have hL2 := (le_max_right _ _).trans hL
  have h₁ := h₁ 𝔪 (((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪) hL1
  have h₂ := h₂ 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪) hL1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log 𝔪 := ⟨_, rfl⟩
  have h𝔪1 : 1 < 𝔪 := (Real.log_pos_iff h𝔪0.le).1 (by linarith)
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟.le (not_le.1 h).le (show 0 ≤ Ab by linarith)
    linarith
  obtain ⟨e, he⟩ : ∃ e, e = 𝔪 ^ (-(bsExp / 2 / Ab)) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ Real.rpow_pos_of_pos h𝔪0 _
  have hτe : 𝔟 ^ (-(bsExp / 2)) ≤ e := by
    rw [he]
    calc 𝔟 ^ (-(bsExp / 2)) = (𝔟 ^ Ab) ^ (-(bsExp / 2 / Ab)) := by
          rw [← Real.rpow_mul h𝔟.le]
          congr 1
          field_simp
      _ ≤ 𝔪 ^ (-(bsExp / 2 / Ab)) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by
          rw [Left.neg_nonpos_iff]; exact ha.le)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 𝔟 ^ (-(3 * bsExp / 4)) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := hζ ▸ Real.rpow_pos_of_pos h𝔟 _
  have hζe : ζ ≤ e := by
    rw [hζ]
    exact (Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)).trans hτe
  rw [← he, ← hΛ] at h₁
  rw [← hΛ] at h₂ hL1 hL2 hY
  rw [← hΛ, ← hζ]
  have hΛ0 : 0 < Λ := by linarith
  have heΛ : e * Λ ^ 4 ≤ κ := by
    have h : 1 / κ * e * Λ ^ 4 = e * Λ ^ 4 / κ := by ring
    rwa [h, div_le_one hκ0] at h₁
  have hp1 : Λ ≤ Λ ^ 2 := by nlinarith
  have hp2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have heΛ2 : e * Λ ^ 2 ≤ κ := (mul_le_mul_of_nonneg_left hp2 he0.le).trans heΛ
  have heΛ1 : e * Λ ≤ κ := (mul_le_mul_of_nonneg_left hp1 he0.le).trans heΛ2
  -- the barriers
  have hz4 : Real.log 𝔪 ^ (-4 : ℤ) = 1 / Λ ^ 4 := by
    rw [← hΛ, _root_.zpow_neg, one_div]
    norm_cast
  have hσ : 2 * (1 / Λ ^ 4) ≤ (κ / Λ) ^ 3 := by
    rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hL2
    have : 0 < Λ ^ 3 := by positivity
    calc 2 * Λ ^ 3 ≤ Λ * κ ^ 3 * Λ ^ 3 := mul_le_mul_of_nonneg_right hL2 this.le
      _ = κ ^ 3 * Λ ^ 4 := by ring
  have hz0 : 0 < 1 / Λ ^ 4 := by positivity
  have hf0 : ∀ j, 0 < srcFj 𝔪 fs j := fun j => by
    unfold srcFj
    rw [hz4]
    positivity
  have hf3 : ∀ j, srcFj 𝔪 fs j ≤ (κ / Λ + 0.9985 ^ j * η) ^ 3 := fun j => by
    unfold srcFj
    rw [hz4]
    have h1 : (0.995 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0.995 : ℝ) ^ j ≤ (0.9985 ^ j) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h3 : (0 : ℝ) < 0.995 ^ j := by positivity
    have h4 : (0.995 : ℝ) ^ j * (16 * fs) ≤ (0.9985 ^ j * η) ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul h2 hfs1 (by positivity) (by positivity)
    have h5 : (0.995 : ℝ) ^ j * (1 / Λ ^ 4) ≤ 1 / Λ ^ 4 := mul_le_of_le_one_left hz0.le h1
    have h6 : 0 < κ / Λ := by positivity
    have h7 : 0 < 0.9985 ^ j * η := by positivity
    have h8 : (κ / Λ) ^ 3 + (0.9985 ^ j * η) ^ 3 ≤ (κ / Λ + 0.9985 ^ j * η) ^ 3 := by
      have : 0 ≤ 3 * (κ / Λ) * (0.9985 ^ j * η) * (κ / Λ + 0.9985 ^ j * η) := by positivity
      linarith [this, show (κ / Λ + 0.9985 ^ j * η) ^ 3 = (κ / Λ) ^ 3 + (0.9985 ^ j * η) ^ 3 +
        3 * (κ / Λ) * (0.9985 ^ j * η) * (κ / Λ + 0.9985 ^ j * η) by ring]
    linarith
  have hθ : ∀ j, srcFj 𝔪 fs j ^ (1 / 3 : ℝ) ≤ κ / Λ + 0.9985 ^ j * η := fun j => by
    have h := Real.rpow_le_rpow (hf0 j).le (hf3 j) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rwa [sr_cbrt (by positivity)] at h
  have hκΛ : κ / Λ ≤ κ := div_le_self hκ0.le hL1
  have hgj : ∀ j : ℕ, (0.9985 : ℝ) ^ j * η ≤ η := fun j =>
    mul_le_of_le_one_left hη0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hCθ : ∀ j, C * srcFj 𝔪 fs j ^ (1 / 3 : ℝ) ≤ 0.001 := fun j => by
    have h1 := mul_le_mul_of_nonneg_left ((hθ j).trans (add_le_add hκΛ (hgj j)))
      (show 0 ≤ C by linarith)
    rw [mul_add] at h1
    linarith
  have hsum : ∀ N : ℕ, (N : ℝ) ≤ 60 * Λ → ∀ j ≤ N,
      ∑ i ∈ Finset.range j, srcFj 𝔪 fs i ^ (1 / 3 : ℝ) ≤ 60 * κ + 667 * η := by
    intro N hN j hj
    have hjN : (j : ℝ) ≤ 60 * Λ := (Nat.cast_le.2 hj).trans hN
    calc ∑ i ∈ Finset.range j, srcFj 𝔪 fs i ^ (1 / 3 : ℝ)
        ≤ ∑ i ∈ Finset.range j, (κ / Λ + 0.9985 ^ i * η) := Finset.sum_le_sum fun i _ => hθ i
      _ = j * (κ / Λ) + (∑ i ∈ Finset.range j, (0.9985 : ℝ) ^ i) * η := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          simp
      _ ≤ 60 * Λ * (κ / Λ) + 667 * η := by
          refine add_le_add (mul_le_mul_of_nonneg_right hjN (by positivity))
            (mul_le_mul_of_nonneg_right ((sr_geom j).trans ?_) hη0.le)
          have : (0 : ℝ) < 0.9985 ^ j := by positivity
          linarith
      _ = 60 * κ + 667 * η := by field_simp
  have hCζ : C * ζ * Λ ≤ 0.0005 := by
    have h1 : ζ * Λ ≤ κ := (mul_le_mul_of_nonneg_right hζe hΛ0.le).trans heΛ1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C by linarith)
    rw [mul_assoc]
    linarith
  refine ⟨hL1, h𝔟1, hCζ, fun j => ⟨?_, hCθ j⟩, ?_, fun N hN => ⟨fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_⟩⟩
  · have h1 : κ / Λ + 0.9985 ^ j * η ≤ 0.001 := by
      have h2 := (add_le_add hκΛ (hgj j))
      have h3 : κ ≤ C * κ := le_mul_of_one_le_left hκ0.le hC
      have h4 : η ≤ C * η := le_mul_of_one_le_left hη0.le hC
      linarith
    exact (hf3 j).trans ((pow_le_pow_left₀ (by positivity) h1 3).trans (by norm_num))
  · rw [Real.rpow_neg h𝔪0.le, Real.rpow_one, mul_right_comm, ← div_eq_mul_inv,
      div_le_one h𝔪0] at h₂
    calc 4 * B₁ * Y ≤ 4 * B₁ * (CY * Λ) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = 4 * B₁ * CY * Λ := by ring
      _ ≤ 4 * B₁ * CY * Λ ^ 4 := mul_le_mul_of_nonneg_left (hp1.trans hp2) (by positivity)
      _ ≤ 𝔪 := h₂
  · have h1 := mul_le_mul_of_nonneg_left (hsum N hN j hj) (show 0 ≤ C by linarith)
    have hjN : (j : ℝ) + 1 ≤ 61 * Λ := by
      have : (j : ℝ) ≤ N := Nat.cast_le.2 hj
      linarith
    have h2 : C * ((j + 1) * ζ) ≤ 61 * (C * ζ * Λ) := by
      have := mul_le_mul_of_nonneg_right hjN (show 0 ≤ C * ζ by positivity)
      linarith
    rw [mul_add]
    rw [mul_add] at h1
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hsum N hN j hj) (show 0 ≤ Cs by linarith)
    rw [mul_add] at h1
    linarith
  · have hjN : (j : ℝ) + 1 ≤ 61 * Λ := by
      have : (j : ℝ) ≤ N := Nat.cast_le.2 hj
      linarith
    have h1 : 8 * C₁ * B₁ * Y / 𝔟 ^ (bsExp / 2) ≤ 8 * C₁ * B₁ * (CY * Λ) * e := by
      rw [div_eq_mul_inv, ← Real.rpow_neg h𝔟.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by positivity)) hτe
        (Real.rpow_nonneg h𝔟.le _) (by positivity)
    calc (j + 1) * (8 * C₁ * B₁ * Y / 𝔟 ^ (bsExp / 2))
        ≤ 61 * Λ * (8 * C₁ * B₁ * (CY * Λ) * e) :=
          mul_le_mul hjN h1 (by have := Real.rpow_pos_of_pos h𝔟 (bsExp / 2); positivity)
            (by positivity)
      _ = 488 * (C₁ * B₁ * CY) * (e * Λ ^ 2) := by ring
      _ ≤ 488 * (C₁ * B₁ * CY) * κ := mul_le_mul_of_nonneg_left heΛ2 (by positivity)
      _ ≤ δ / 2 := by
          have : 0 < κ * (C₁ * B₁ * CY) := by positivity
          linarith

/-- One stage and one join lower the level from `f` to `.995f`: the factors of (15.18)
[co:sourceout] against the test `F ≤ .985f`. -/
private theorem sr_factor {C θ ζ f Λ : ℝ} (hΛ : 0 < Λ) (hCθ0 : 0 ≤ C * θ) (hCθ : C * θ ≤ 0.001)
    (hCζ0 : 0 ≤ C * ζ) (hCζ : C * ζ * Λ ≤ 0.0005) (hΛ1 : 1 ≤ Λ) (hf : (1 / Λ) ^ 4 ≤ f) :
    ((1 + C * (θ + ζ)) * ((0.985 * f) ^ (1 / 4 : ℝ) + C * ζ)) ^ 4 ≤ 0.995 * f := by
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  obtain ⟨x, hx⟩ : ∃ x, x = f ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ Real.rpow_pos_of_pos hf0 _
  have hx4 : x ^ 4 = f := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hf0.le]
    norm_num
  have hxΛ : 1 / Λ ≤ x := by
    rw [hx]
    have := Real.rpow_le_rpow (by positivity) hf (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [sr_qrt (by positivity)] at this
  have h1 : (0.985 * f) ^ (1 / 4 : ℝ) ≤ 0.99623 * x := by
    have h : 0.985 * f ≤ (0.99623 * x) ^ 4 := by
      rw [mul_pow, hx4]
      exact mul_le_mul_of_nonneg_right (by norm_num) hf0.le
    have := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [sr_qrt (by positivity)] at this
  have h2 : C * ζ ≤ 0.0005 * x := by
    have : C * ζ ≤ 0.0005 * (1 / Λ) := by
      rw [mul_one_div, le_div_iff₀ hΛ]
      exact hCζ
    linarith
  have h3 : C * ζ ≤ 0.0005 := by nlinarith
  have h4 : 0 ≤ (0.985 * f) ^ (1 / 4 : ℝ) := by positivity
  have h5 : (1 + C * (θ + ζ)) * ((0.985 * f) ^ (1 / 4 : ℝ) + C * ζ) ≤ 1.0015 * (0.99673 * x) := by
    refine mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  calc ((1 + C * (θ + ζ)) * ((0.985 * f) ^ (1 / 4 : ℝ) + C * ζ)) ^ 4
      ≤ (1.0015 * (0.99673 * x)) ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h5 4
    _ = (1.0015 * 0.99673) ^ 4 * f := by rw [← hx4]; ring
    _ ≤ 0.995 * f := mul_le_mul_of_nonneg_right (by norm_num) hf0.le

/-- The level after the first join: `16f + Λ⁻⁴` bounds the output of (15.18) [co:sourceout] at
`θ = 0`. -/
private theorem sr_factor_zero {C ζ f Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hCζ0 : 0 ≤ C * ζ)
    (hCζ : C * ζ * Λ ≤ 0.0005) (hf : 0 ≤ f) :
    ((1 + C * (0 + ζ)) * (f ^ (1 / 4 : ℝ) + C * ζ)) ^ 4 ≤ 16 * f + (1 / Λ) ^ 4 := by
  obtain ⟨x, hx⟩ : ∃ x, x = f ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg hf _
  have hx4 : x ^ 4 = f := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hf]
    norm_num
  have hΛ : 0 < Λ := by linarith
  have h2 : C * ζ ≤ 0.0005 * (1 / Λ) := by
    rw [mul_one_div, le_div_iff₀ hΛ]
    exact hCζ
  have h3 : C * ζ ≤ 0.0005 := by nlinarith
  rw [← hx, zero_add, mul_pow, ← hx4]
  have h4 : (1 + C * ζ) ^ 4 ≤ 2 :=
    (pow_le_pow_left₀ (by linarith) (show 1 + C * ζ ≤ 1.0005 by linarith) 4).trans (by norm_num)
  have h5 : (x + C * ζ) ^ 4 ≤ 8 * (x ^ 4 + (C * ζ) ^ 4) := by
    have := add_pow_le hx0 hCζ0 4
    norm_num at this
    exact this
  have h7 : 0 < (1 / Λ) ^ 4 := by positivity
  have h6 : (C * ζ) ^ 4 ≤ 1 / 16 * (1 / Λ) ^ 4 := by
    refine (pow_le_pow_left₀ hCζ0 h2 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) h7.le
  calc (1 + C * ζ) ^ 4 * (x + C * ζ) ^ 4 ≤ 2 * (8 * (x ^ 4 + (C * ζ) ^ 4)) :=
        mul_le_mul h4 h5 (by positivity) (by norm_num)
    _ ≤ 16 * x ^ 4 + (1 / Λ) ^ 4 := by linarith

/-- A stage division has at most `(s_w − s₀)/L₀` stages. -/
private theorem sr_count {n : ℕ} {g : GridNodes n} {L₀ s₀ sw : ℝ} {N : ℕ} {k : ℕ → ℕ}
    (h : IsStageDiv g L₀ s₀ sw N k) : (N : ℝ) * L₀ ≤ sw - s₀ := by
  obtain ⟨-, -, h0, hN, hlen⟩ := h
  have key : ∀ j ≤ N, (j : ℝ) * L₀ ≤ gridTime g (k j) - gridTime g (k 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (hlen j (by omega)).1
      push_cast
      linarith
  rw [← h0, ← hN]
  exact key N le_rfl

/-- One norm factor of (15.18) [co:sourceout] as an exponential. -/
private theorem sr_exp {A x y : ℝ} (hA : 0 ≤ A) (hy : 0 ≤ y) :
    A * Real.exp (2 * x) * (1 + y) ^ 2 ≤ A * Real.exp (2 * (x + y)) := by
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : (1 + y) ^ 2 ≤ Real.exp y ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  calc A * Real.exp (2 * x) * (1 + y) ^ 2 ≤ A * Real.exp (2 * x) * Real.exp y ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = A * Real.exp (2 * (x + y)) := by
        rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- `exp(1.2) ≤ 4`: the norm at most doubles. -/
private theorem sr_exp_le {x : ℝ} (hx : x ≤ 0.6) : Real.exp (2 * x) ≤ 4 := by
  have h1 : Real.exp (2 * x) ≤ Real.exp 1 * Real.exp (1 / 5) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (1 / 5) ≤ 5 / 4 := by
    have h := Real.add_one_le_exp (-(1 / 5) : ℝ)
    rw [Real.exp_neg] at h
    have h3 := Real.exp_pos (1 / 5 : ℝ)
    rw [le_inv_comm₀ (by norm_num) h3] at h
    refine h.trans (by norm_num)
  have h3 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 5 : ℝ), Real.exp_pos (1 : ℝ)]

end Params

/-! ### A join at the scales of base `𝔟` -/

section Join

/-- Lemma 10 [co:source] for pairs at `ε = 𝔟^{−b_s}`, `τ = 𝔟^{b_s/2}`, `ζ = 𝔟^{−3b_s/4}`, for a
source with `F ≤ f` whose Gram is within `θ` of the identity. -/
private theorem sr_join (h10 : SourcePairStmt) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (kk : ℕ) (p : Fin kk → Site l) (d d' : RespData l) (q : Src l kk)
      (𝔟 B θ f dim : ℝ), 1 ≤ kk → 0 < 𝔟 → SrcJoinOK d d' 𝔟 C₁ →
      C * 𝔟 ^ (-(3 * bsExp / 4)) ≤ 1 / 4 → 0 ≤ B → 0 ≤ θ → θ ≤ 1 / 4 →
      (∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0) → IsOrthProj q.2 → q.1 * q.2 = q.1 →
      (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
      (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤ θ * ∑ j, (q.2 *ᵥ v) j ^ 2) →
      srcF d q.1 ≤ f → dim ≤ (q.2.rank : ℝ) →
      SrcGood d' p (B * (1 + C * (θ + 𝔟 ^ (-(3 * bsExp / 4)))) ^ 2)
        (((1 + C * (θ + 𝔟 ^ (-(3 * bsExp / 4)))) *
          (f ^ (1 / 4 : ℝ) + C * 𝔟 ^ (-(3 * bsExp / 4)))) ^ 4)
        (dim - 2 * C₁ * B * kk / 𝔟 ^ (bsExp / 2)) (srcJoin (𝔟 ^ (bsExp / 2)) d d' q) := by
  obtain ⟨C, hC, h⟩ := h10 C₁ hC₁
  refine ⟨C, hC, ?_⟩
  intro l _ kk p d d' q 𝔟 B θ f dim hkk h𝔟 hj hCζ hB hθ hθ4 hsupp hP hSP hnorm hgram hF hdim
  obtain ⟨hd, hd', hy, hdiag, hsand⟩ := hj
  have hζ : 𝔟 ^ (-bsExp) * Real.sqrt (𝔟 ^ (bsExp / 2)) = 𝔟 ^ (-(3 * bsExp / 4)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
    congr 1
    ring
  have h1 := h l kk p d d' q B θ (𝔟 ^ (bsExp / 2)) (𝔟 ^ (-bsExp)) hkk hd hd' hy hdiag
    (Real.rpow_pos_of_pos h𝔟 _) (Real.rpow_nonneg h𝔟.le _)
  rw [hζ] at h1
  have h2 := h1 hCζ hsand hB hθ hθ4 hsupp hP hSP hnorm hgram
  have hF0 : 0 ≤ srcF d q.1 := sr_F_nonneg hd.2.1.le _
  have hζ0 : 0 < 𝔟 ^ (-(3 * bsExp / 4)) := Real.rpow_pos_of_pos h𝔟 _
  have hC0 : 0 ≤ C := by linarith
  refine sr_good_mono le_rfl ?_ (by linarith) h2
  have h3 := Real.rpow_le_rpow hF0 hF (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have h4 : 0 ≤ srcF d q.1 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hF0 _
  gcongr

end Join

/-! ### The run -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κ : Type*}

/-- The barrier `θ_j = f_j^{1/3}` of §16.4. -/
def run_theta (𝔪 fs : ℝ) (j : ℕ) : ℝ := srcFj 𝔪 fs j ^ (1 / 3 : ℝ)

/-- The source after join `j`, §16.4: `q₀` after the first join, then along each stage the deletions
at the barriers `1 ± θ_j` and at the next join the restriction and normalization of Lemma 10
[co:source]. -/
def run_src (E 𝔪 𝔟 ρ τ fs : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (q₀ : GridSpace (Site l) n Ωs → Src l kk) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) : ℕ → Src l kk
  | 0 => srcJoin τ (stagePre' E 𝔪 𝔟 ρ m g c k ω 0) (stageData' E 𝔪 𝔟 ρ m g c k ω (k 0)) (q₀ ω)
  | j + 1 =>
    let q := run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j
    let P := srcRun (1 - run_theta 𝔪 fs j) (1 + run_theta 𝔪 fs j) (stageDs E 𝔪 𝔟 ρ m g c k ω j) q
      (k (j + 1) - k j)
    srcJoin τ (stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1)) (stageData' E 𝔪 𝔟 ρ m g c k ω (k (j + 1)))
      (q.1 * P, P)

/-- The projection at the end of stage `j`. -/
def run_proj (E 𝔪 𝔟 ρ τ fs : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (q₀ : GridSpace (Site l) n Ωs → Src l kk) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Matrix (Fin kk) (Fin kk) ℝ :=
  srcRun (1 - run_theta 𝔪 fs j) (1 + run_theta 𝔪 fs j) (stageDs E 𝔪 𝔟 ρ m g c k ω j)
    (run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) (k (j + 1) - k j)

/-- The source test of stage `j`, §16.4: `F_end ≤ .985f_j` and at most `C_* kk f_j^{1/3}` deletions,
counted by the traces of the two projections. -/
def run_test (Cs E 𝔪 𝔟 ρ τ fs : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (q₀ : GridSpace (Site l) n Ωs → Src l kk) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | srcF (stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1))
      ((run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j).1 * run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) ≤
        0.985 * srcFj 𝔪 fs j ∧
    (run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j).2.trace - (run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j).trace ≤
      Cs * kk * run_theta 𝔪 fs j}

variable (Cs E 𝔪 𝔟 ρ τ fs : ℝ) (m : ℂ) (g : GridNodes n) {k : ℕ → ℕ}
  (q₀ : GridSpace (Site l) n Ωs → Src l kk)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The source after join `j` reads the corrections at the joins `≤ j`. -/
private theorem sr_src_causal (hk : StrictMono k) :
    SrcCausal (fun (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) j ω =>
      run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) := by
  intro c c' j ω h
  replace h := sr_corr_congr h
  beta_reduce
  induction j with
  | zero =>
    have h1 : stagePre' E 𝔪 𝔟 ρ m g c k ω 0 = stagePre' E 𝔪 𝔟 ρ m g c' k ω 0 :=
      prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => h j' (by omega)
    have h2 : stageData' E 𝔪 𝔟 ρ m g c k ω (k 0) = stageData' E 𝔪 𝔟 ρ m g c' k ω (k 0) :=
      prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk (hk (Nat.lt_add_one 0)) h
    simp only [run_src, h1, h2]
  | succ j ih =>
    have h1 : stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1) = stagePre' E 𝔪 𝔟 ρ m g c' k ω (j + 1) :=
      prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => h j' (by omega)
    have h2 : stageData' E 𝔪 𝔟 ρ m g c k ω (k (j + 1)) =
        stageData' E 𝔪 𝔟 ρ m g c' k ω (k (j + 1)) :=
      prop_asm_dataE_congr E 𝔪 𝔟 ρ m g hk (hk (Nat.lt_add_one (j + 1))) h
    have h3 := sr_ds_congr E 𝔪 𝔟 ρ m g hk (j := j) fun j' hj' => h j' (by omega)
    simp only [run_src, h1, h2, h3, ih fun j' hj' => h j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The source test of stage `j` reads the corrections at the joins `≤ j`. -/
private theorem sr_test_causal (hk : StrictMono k) :
    TestCausal' (run_test (κ := κ) Cs E 𝔪 𝔟 ρ τ fs m g k q₀) := by
  intro c c' j ω h
  have h0 := sr_src_causal E 𝔪 𝔟 ρ τ fs m g q₀ hk c c' j ω h
  beta_reduce at h0
  replace h := sr_corr_congr h
  have h1 : stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1) = stagePre' E 𝔪 𝔟 ρ m g c' k ω (j + 1) :=
    prop_asm_preE_congr E 𝔪 𝔟 ρ m g k fun j' hj' => h j' (by omega)
  have h3 := sr_ds_congr E 𝔪 𝔟 ρ m g hk (j := j) h
  simp only [run_test, run_proj, Set.mem_ofPred_eq, h0, h1, h3]

variable (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)

/-- The projection at the end of a stage is measurable for the past there. -/
private theorem sr_projEnd_meas (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) {j : ℕ}
    (h : Measurable[gridPast (k j)] fun ω => run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) :
    Measurable[gridPast (k (j + 1))] (fun ω => run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) :=
  @sr_run_meas l _ kk _ (gridPast (k (j + 1))) _ _ _ _
    (h.mono (gridPast_mono (hk.monotone (Nat.le_succ j))) le_rfl) _
    fun i _ => sr_ds_meas E 𝔪 𝔟 ρ m g c hk hΦ hV j i

/-- The source after join `j` is measurable for the past there. -/
private theorem sr_src_meas (hk : StrictMono k) (hq₀ : Measurable[gridPast (k 0)] q₀)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j : ℕ) :
    Measurable[gridPast (k j)] (fun ω => run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) := by
  induction j with
  | zero =>
    obtain ⟨m₀, β₀, h1⟩ := sr_pre_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV 0
    exact @sr_join_meas l _ kk _ (gridPast (k 0)) τ _ _ m₀ β₀ h1
      (sr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (k 0)) _ hq₀
  | succ j ih =>
    obtain ⟨m₀, β₀, h1⟩ := sr_pre_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (j + 1)
    have hP := sr_projEnd_meas E 𝔪 𝔟 ρ τ fs m g q₀ c hk hΦ hV ih
    have hS := ih.mono (gridPast_mono (hk.monotone (Nat.le_succ j))) le_rfl
    refine @sr_join_meas l _ kk _ (gridPast (k (j + 1))) τ _ _ m₀ β₀ h1
      (sr_data_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (k (j + 1)))
      (fun ω => ((run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j).1 * run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j,
        run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j)) ?_
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    exact (sr_mul_meas hS.fst hP).prodMk hP

/-- The source test of stage `j` is an event of the past at its end. -/
private theorem sr_test_meas (hk : StrictMono k) (hq₀ : Measurable[gridPast (k 0)] q₀)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) (j : ℕ) :
    MeasurableSet[gridPast (k (j + 1))] (run_test Cs E 𝔪 𝔟 ρ τ fs m g k q₀ c j) := by
  have h0 := sr_src_meas E 𝔪 𝔟 ρ τ fs m g q₀ c hk hq₀ hΦ hV j
  have hP := sr_projEnd_meas E 𝔪 𝔟 ρ τ fs m g q₀ c hk hΦ hV h0
  have hS := h0.mono (gridPast_mono (hk.monotone (Nat.le_succ j))) le_rfl
  obtain ⟨m₀, β₀, h1⟩ := sr_pre_meas E 𝔪 𝔟 ρ m g c hk.monotone hΦ hV (j + 1)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
  have htr : ∀ {M : GridSpace (Site l) n Ωs → Matrix (Fin kk) (Fin kk) ℝ}, Measurable M →
      Measurable fun ω => (M ω).trace := fun hM => by
    simp only [trace, diag_apply]
    exact Finset.measurable_sum _ fun i _ => hM.eval_matrix
  exact (measurableSet_le (sr_F_meas h1 (sr_mul_meas hS.fst hP)) measurable_const).inter
    (measurableSet_le ((htr hS.snd).sub (htr hP)) measurable_const)

end Run

/-! ### The propagation over all joins -/

section Main

/-- `SrcGood` after a join in the running form: norm bound `B₁Y·exp(2C(Σθ + (j+1)ζ))` and dimension
loss `C_* kk Σθ + (j+1)·8C₁B₁Y kk/τ`, for `Σθ` the sum of the barriers of the earlier stages. -/
def run_good (C Cs C₁ B₁ 𝔪 𝔟 fs dim Y : ℝ) (d : RespData l) (p : Fin kk → Site l) (j : ℕ)
    (q : Src l kk) : Prop :=
  SrcGood d p (B₁ * Y * Real.exp (2 * (C * ((∑ i ∈ Finset.range j, run_theta 𝔪 fs i) +
      (j + 1) * 𝔟 ^ (-(3 * bsExp / 4)))))) (srcFj 𝔪 fs j)
    (dim - Cs * kk * (∑ i ∈ Finset.range j, run_theta 𝔪 fs i) -
      (j + 1) * (8 * C₁ * B₁ * Y * kk / 𝔟 ^ (bsExp / 2))) q

/-- The propagation of one prescribed source, §16.4 and §24.5 [rg:sources]. -/
theorem source_run (_h10 : SourcePairStmt) (_hst : StageEstStmt) : SourceRunStmt := by
  intro r₁ hr₁
  obtain ⟨L₀s, hL₀s, hst⟩ := _hst r₁ hr₁
  refine ⟨L₀s, hL₀s, ?_⟩
  intro C₁ CY Ab B₀ aρ ab B₁ L₀ δ hC₁ hCY hAb hB₀ haρ hab hB₁ hL₀ hδ
  obtain ⟨Cs, Ag, m₁, hCs, hst⟩ := hst C₁ CY Ab B₀ aρ ab L₀ hC₁ hCY hAb hB₀ haρ hab hL₀
  obtain ⟨C, hC, hjoin⟩ := sr_join _h10 hC₁
  obtain ⟨fs, m₂, hfs0, hfsδ, hpar⟩ := sr_params hC hCs hC₁ hB₁ hCY hAb hδ
  refine ⟨fs, Ag, max m₁ m₂, hfs0, hfsδ, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr κ kk p q₀ hkk hq₀ ρ
  obtain ⟨h𝔟, -, h𝔪𝔟, -, -, -, -, hY, hY', -, -, hdiv⟩ := id hfr
  have hY0 : 0 < m.im := lt_of_lt_of_le (by positivity) hY
  obtain ⟨hΛ, h𝔟1, hCζΛ, hfj, hB𝔪, hN⟩ := hpar 𝔪 𝔟 m.im ((le_max_right _ _).trans h𝔪) h𝔟 h𝔪𝔟 hY0 hY'
  have hk : StrictMono k := hdiv.1
  have hNΛ : (N : ℝ) ≤ 60 * Real.log 𝔪 := by
    have h1 := sr_count hdiv
    have h2 : 0 ≤ dExp * Real.log 𝔟 :=
      mul_nonneg (by unfold dExp; norm_num) (Real.log_nonneg h𝔟1)
    have h3 : (N : ℝ) ≤ N * L₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) (hL₀s.trans hL₀)
    linarith
  obtain ⟨hprod, hdel, hloss⟩ := hN N hNΛ
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 𝔟 ^ (-(3 * bsExp / 4)) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := hζ ▸ Real.rpow_pos_of_pos h𝔟 _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 𝔟 ^ (bsExp / 2) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.rpow_pos_of_pos h𝔟 _
  have hC0 : 0 < C := by linarith
  have hkk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  have hz4 : Real.log 𝔪 ^ (-4 : ℤ) = (1 / Real.log 𝔪) ^ 4 := by
    rw [_root_.zpow_neg, one_div, inv_pow]
    norm_cast
  have hz0 : 0 < Real.log 𝔪 ^ (-4 : ℤ) := by rw [hz4]; positivity
  have hfge : ∀ j, Real.log 𝔪 ^ (-4 : ℤ) ≤ srcFj 𝔪 fs j := fun j => by
    unfold srcFj
    have : 0 ≤ (0.995 : ℝ) ^ j * (16 * fs + Real.log 𝔪 ^ (-4 : ℤ)) := by positivity
    linarith
  have hθ0 : ∀ j, 0 < run_theta 𝔪 fs j := fun j =>
    Real.rpow_pos_of_pos (hz0.trans_le (hfge j)) _
  have hCθ : ∀ j, C * run_theta 𝔪 fs j ≤ 0.001 := fun j => (hfj j).2
  have hθ4 : ∀ j, run_theta 𝔪 fs j ≤ 1 / 4 := fun j => by
    have h1 : run_theta 𝔪 fs j ≤ C * run_theta 𝔪 fs j := le_mul_of_one_le_left (hθ0 j).le hC
    linarith [hCθ j]
  rw [← hζ] at hCζΛ hprod
  rw [← hτ] at hloss
  have hCζ : C * ζ ≤ 1 / 4 := by
    have h1 : C * ζ ≤ C * ζ * Real.log 𝔪 := le_mul_of_one_le_right (by positivity) hΛ
    linarith
  refine ⟨run_test Cs E 𝔪 𝔟 ρ τ fs m g k q₀, fun c j ω => run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j,
    sr_test_causal Cs E 𝔪 𝔟 ρ τ fs m g q₀ hk, sr_src_causal E 𝔪 𝔟 ρ τ fs m g q₀ hk, ?_⟩
  intro c hΦ hV Start Pass r₀ dim hr₀ hreach hstart hjoinOK hstate hrej Pass'
  have hQm := sr_src_meas E 𝔪 𝔟 ρ τ fs m g q₀ c hk hq₀ hΦ hV
  have hTm := sr_test_meas Cs E 𝔪 𝔟 ρ τ fs m g q₀ c hk hq₀ hΦ hV
  -- the reached histories of the two runs
  have hsub : ∀ j, stageReached Start Pass' j ⊆ stageReached Start Pass j := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ j ih => exact Set.inter_subset_inter ih Set.inter_subset_left
  have hreach' : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass' j) := by
    intro j
    induction j with
    | zero => exact hreach 0
    | succ j ih =>
      intro hj
      have e : stageReached Start Pass' (j + 1) = stageReached Start Pass' j ∩
          (stageReached Start Pass (j + 1) ∩ run_test Cs E 𝔪 𝔟 ρ τ fs m g k q₀ c j) := by
        ext ω
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, ⟨hsub j h1, h2⟩, h3⟩
        · rintro ⟨h1, ⟨-, h2⟩, h3⟩
          exact ⟨h1, h2, h3⟩
      rw [e]
      exact MeasurableSet.inter (gridPast_mono (hk.monotone (Nat.le_succ j)) _ (ih (by omega)))
        (MeasurableSet.inter (hreach (j + 1) hj) (hTm j))
  -- the norm bounds
  have hBle : ∀ j ≤ N, B₁ * m.im * Real.exp (2 * (C * ((∑ i ∈ Finset.range j, run_theta 𝔪 fs i) +
      (j + 1) * ζ))) ≤ 4 * B₁ * m.im := fun j hj => by
    have h1 := mul_le_mul_of_nonneg_left (sr_exp_le (hprod j hj))
      (show 0 ≤ B₁ * m.im by positivity)
    refine h1.trans (le_of_eq (by ring))
  -- the source after every join
  have hgood : ∀ j ≤ N, ∀ ω ∈ stageReached Start Pass' j,
      run_good C Cs C₁ B₁ 𝔪 𝔟 fs dim m.im (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) p j
        (run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) := by
    intro j
    induction j with
    | zero =>
      intro _ ω hω
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hstart ω hω
      have h8 := hjoin l kk p _ _ (q₀ ω) 𝔟 (B₁ * m.im) 0 fs dim hkk h𝔟
        (hjoinOK 0 (Nat.zero_le _) ω hω) (by rwa [← hζ]) (by positivity) le_rfl (by norm_num)
        h1 h2 h3 h5 (fun v => by simp [h4]) h6 h7
      rw [← hζ, ← hτ] at h8
      unfold run_good
      rw [← hζ, ← hτ]
      refine sr_good_mono ?_ ?_ ?_ h8
      · have h9 := sr_exp (x := 0) (y := C * (0 + ζ)) (show 0 ≤ B₁ * m.im by positivity)
          (by positivity)
        simpa using h9
      · refine (sr_factor_zero hΛ (by positivity) hCζΛ hfs0.le).trans ?_
        rw [← hz4]
        simp only [srcFj, pow_zero, one_mul]
        linarith
      · have h9 : 2 * C₁ * (B₁ * m.im) * kk / τ ≤ 8 * C₁ * B₁ * m.im * kk / τ := by
          refine div_le_div_of_nonneg_right ?_ hτ0.le
          have : 0 ≤ C₁ * B₁ * m.im * kk := by positivity
          linarith
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_add, one_mul,
          sub_zero]
        linarith
    | succ j ih =>
      rintro hj ω ⟨hω, hpass, hF, hdelj⟩
      have hωO : ω ∈ stageReached Start Pass (j + 1) := ⟨hsub j hω, hpass⟩
      have hst' := hstate j (by omega) ω hωO
      have hB := hBle j (by omega)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega) ω hω
      rw [← hζ] at h5
      set q := run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j with hq
      set P := run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j with hP
      have hG : ∀ i ≤ k (j + 1) - k j, (stageDs E 𝔪 𝔟 ρ m g c k ω j i).Gᵀ =
          (stageDs E 𝔪 𝔟 ρ m g c k ω j i).G := fun i hi => sr_root_symm (hst' i hi).1
      have hr : 1 ≤ k (j + 1) - k j := by
        have := hk (Nat.lt_add_one j)
        omega
      have hPP : IsOrthProj P := sr_run_proj (hθ0 j) h2 _ hG
      have hgr := sr_run_gram (q := q) (hθ0 j) h2 hr hG
      rw [sr_ds_end] at hgr
      set B := B₁ * m.im * Real.exp (2 * (C * ((∑ i ∈ Finset.range j, run_theta 𝔪 fs i) +
        (j + 1) * ζ))) with hBdef
      have hB0 : 0 ≤ B := by positivity
      have h8 := hjoin l kk p _ _ (q.1 * P, P) 𝔟 B (run_theta 𝔪 fs j) (0.985 * srcFj 𝔪 fs j)
        (dim - Cs * kk * (∑ i ∈ Finset.range (j + 1), run_theta 𝔪 fs i) -
          (j + 1) * (8 * C₁ * B₁ * m.im * kk / τ)) hkk h𝔟
        (hjoinOK (j + 1) hj ω hωO) (by rwa [← hζ]) hB0 (hθ0 j).le (hθ4 j)
        (fun x hx i => by
          change (q.1 * P) x i = 0
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun a _ => by rw [h1 x hx a, zero_mul])
        hPP (by rw [Matrix.mul_assoc, hPP.2]) (sr_src_norm hB0 h5 hPP) hgr hF (by
          rw [sr_rank h2.2] at h7
          rw [sr_rank hPP.2, Finset.sum_range_succ, mul_add]
          rw [← hτ] at h7
          linarith)
      rw [← hζ, ← hτ] at h8
      unfold run_good
      rw [← hζ, ← hτ]
      refine sr_good_mono ?_ ?_ ?_ h8
      · refine (sr_exp (by positivity) (mul_nonneg hC0.le (add_nonneg (hθ0 j).le hζ0.le))).trans
          (le_of_eq ?_)
        rw [Finset.sum_range_succ]
        congr 3
        push_cast
        ring
      · refine (sr_factor (by linarith) (mul_nonneg hC0.le (hθ0 j).le) (hCθ j) (by positivity)
          hCζΛ hΛ (hz4 ▸ hfge j)).trans ?_
        simp only [srcFj, pow_succ]
        linarith
      · have h9 : 2 * C₁ * B * kk / τ ≤ 8 * C₁ * B₁ * m.im * kk / τ := by
          refine div_le_div_of_nonneg_right ?_ hτ0.le
          calc 2 * C₁ * B * kk ≤ 2 * C₁ * (4 * B₁ * m.im) * kk := by gcongr
            _ = 8 * C₁ * B₁ * m.im * kk := by ring
        push_cast
        linarith
  refine ⟨fun j _ => hTm j, fun j _ => hQm j, fun j hj A hA => ?_, fun j hj ω hω => ?_⟩
  · -- the rejection
    have hH := hreach' j hj.le
    have hest := hst 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) l E m n Ωs P g N k hfr κ c hΦ hV kk j
      (fun ω => run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) (srcFj 𝔪 fs j) (stageReached Start Pass' j)
      hkk hj (hQm j) (hfge j) (hfj j).1 hH (fun ω hω => by
        obtain ⟨-, h2, h3, h4, h5, h6, -⟩ := hgood j hj.le ω hω
        rw [← sr_ds_zero E 𝔪 𝔟 ρ m g c hk] at h4 h6
        refine ⟨h2, h3, h4, h6, fun v => (h5 v).trans (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
        rw [← hζ]
        exact (hBle j hj.le).trans hB𝔪)
    have hcov : A ∩ stageRej Start Pass' j ⊆
        ((A ∩ stageReached Start Pass' j) ∩ stageRej Start Pass j) ∪
        (A ∩ (stageReached Start Pass' j ∩ {ω | (∀ i ≤ k (j + 1) - k j,
          SrcState (stageDs E 𝔪 𝔟 ρ m g c k ω j i) C₁ (𝔟 ^ (-ab)) kk) ∧
          ¬ srcTest Cs (srcFj 𝔪 fs j) (stageDs E 𝔪 𝔟 ρ m g c k ω j)
            (run_src E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) (k (j + 1) - k j)})) := by
      rintro ω ⟨hωA, hωR, hωP⟩
      by_cases hp : ω ∈ Pass j
      · refine Or.inr ⟨hωA, hωR, ?_⟩
        have hst' := hstate j hj ω ⟨hsub j hωR, hp⟩
        refine ⟨hst', fun ht => hωP ⟨hp, ?_⟩⟩
        have h2 := (hgood j hj.le ω hωR).2.1
        have hPP : IsOrthProj (run_proj E 𝔪 𝔟 ρ τ fs m g k q₀ c ω j) :=
          sr_run_proj (hθ0 j) h2 _ fun i hi => sr_root_symm (hst' i hi).1
        obtain ⟨ht1, ht2⟩ := ht
        rw [sr_ds_end] at ht1
        rw [sr_rank h2.2] at ht2
        exact ⟨ht1, by rw [← sr_rank hPP.2]; exact ht2⟩
      · exact Or.inl ⟨⟨hωA, hωR⟩, hsub j hωR, hp⟩
    calc gridMeasure P (A ∩ stageRej Start Pass' j) ≤ _ := measure_mono hcov
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal r₀ * gridMeasure P A + ENNReal.ofReal r₁ * gridMeasure P A := by
          refine add_le_add ((hrej j hj _ (MeasurableSet.inter hA hH)).trans ?_) (hest A hA)
          exact mul_le_mul_right (measure_mono Set.inter_subset_left) _
      _ = ENNReal.ofReal (r₀ + r₁) * gridMeasure P A := by
          rw [← add_mul, ENNReal.ofReal_add hr₀ hr₁.le]
  · -- the source after join `j`
    have h1 := hgood j hj ω hω
    unfold run_good at h1
    rw [← hζ, ← hτ] at h1
    refine sr_good_mono (hBle j hj) le_rfl ?_ h1
    have h2 := mul_le_mul_of_nonneg_right (hdel j hj) hkk0
    have h3 := mul_le_mul_of_nonneg_right (hloss j hj) hkk0
    have h4 : (j + 1) * (8 * C₁ * B₁ * m.im * kk / τ) =
        (j + 1) * (8 * C₁ * B₁ * m.im / τ) * kk := by ring
    rw [h4]
    have h5 : Cs * kk * ∑ i ∈ Finset.range j, run_theta 𝔪 fs i =
        Cs * (∑ i ∈ Finset.range j, srcFj 𝔪 fs i ^ (1 / 3 : ℝ)) * kk := by
      simp only [run_theta]
      ring
    rw [h5]
    linarith

end Main

end Anderson2D.Stage
