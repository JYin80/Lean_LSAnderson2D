module

public import Anderson2D.Resp.Defs

/-!
# The generators of the frame functionals

The generator and the bracket of `log det B` and of `F`, (30.3) [low:E:3] and (30.4) [low:E:4].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif

noncomputable section

namespace Anderson2D.Resp

open Filter Topology

/-! ### Second order calculus of functions of the state -/

section Calculus

variable {l : ℕ} [NeZero l]

/-- `F` is `C²` at the state `p`, with noise coefficients `n_j` and generator `g`. -/
def frameGen_jet (γ : ℝ) (p : (Site l → ℝ) × ℝ) (F : (Site l → ℝ) × ℝ → ℂ) (n : Site l → ℂ)
    (g : ℂ) : Prop :=
  ContDiffAt ℝ 2 F p ∧ (∀ j, noiseCoef γ F p j = n j) ∧ gen γ F p = g

/-- The entries of a matrix function `F` are `C²` at the state `p`, with the entries of `N_j` as
noise coefficients and those of `D` as generators. -/
def frameGen_mat {a b : Type*} (γ : ℝ) (p : (Site l → ℝ) × ℝ)
    (F : (Site l → ℝ) × ℝ → Matrix a b ℂ) (N : Site l → Matrix a b ℂ) (D : Matrix a b ℂ) : Prop :=
  ∀ i k, frameGen_jet γ p (fun q => F q i k) (fun j => N j i k) (D i k)

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ}

private theorem fg_sliceZ {F : (Site l → ℝ) × ℝ → ℂ} (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem fg_sliceS {F : (Site l → ℝ) × ℝ → ℂ} (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- Noise and generator depend on the germ only. -/
private theorem fg_congr {F G : (Site l → ℝ) × ℝ → ℂ} {n : Site l → ℂ} {g : ℂ}
    (hF : frameGen_jet γ p F n g) (h : G =ᶠ[𝓝 p] F) : frameGen_jet γ p G n g := by
  have hZ : (fun Z => G (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => F (Z, p.2) :=
    ((continuous_id.prodMk continuous_const).tendsto' p.1 p (by simp)).eventually h
  have hs : (fun s => G (p.1, s)) =ᶠ[𝓝 p.2] fun s => F (p.1, s) :=
    ((continuous_const.prodMk continuous_id).tendsto' p.2 p (by simp)).eventually h
  refine ⟨hF.1.congr_of_eventuallyEq h, fun j => ?_, ?_⟩
  · rw [← hF.2.1 j]
    simp only [noiseCoef, hZ.fderiv_eq]
  · rw [← hF.2.2]
    simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- A `C²` function has the jet of its own noise and generator. -/
private theorem fg_self {F : (Site l → ℝ) × ℝ → ℂ} (hF : ContDiffAt ℝ 2 F p) :
    frameGen_jet γ p F (noiseCoef γ F p) (gen γ F p) := ⟨hF, fun _ => rfl, rfl⟩

/-- A jet is determined by the function. -/
private theorem fg_unique {F : (Site l → ℝ) × ℝ → ℂ} {n n' : Site l → ℂ} {g g' : ℂ}
    (h : frameGen_jet γ p F n g) (h' : frameGen_jet γ p F n' g') : (∀ j, n j = n' j) ∧ g = g' :=
  ⟨fun j => (h.2.1 j).symm.trans (h'.2.1 j), h.2.2.symm.trans h'.2.2⟩

/-- A smooth function of `s` alone. -/
private theorem fg_sfun {f : ℝ → ℂ} (hf : ContDiffAt ℝ 2 f p.2) {f' : ℂ}
    (hd : HasDerivAt f f' p.2) :
    frameGen_jet γ p (fun q => f q.2) (fun _ => 0) f' := by
  refine ⟨hf.comp p contDiffAt_snd, fun i => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero, hd.deriv]

private theorem fg_const (c : ℂ) : frameGen_jet γ p (fun _ => c) (fun _ => 0) 0 :=
  fg_sfun contDiffAt_const (hasDerivAt_const _ _)

private theorem fg_mul (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ} {n m : Site l → ℂ} {g h : ℂ}
    (hF : frameGen_jet γ p F n g) (hG : frameGen_jet γ p G m h) :
    frameGen_jet γ p (fun q => F q * G q) (fun j => n j * G p + F p * m j)
      (g * G p + F p * h + ∑ j, n j * m j) := by
  have P := gen_prod_rule hγ hF.1 hG.1
  refine ⟨hF.1.mul hG.1, fun j => ?_, ?_⟩
  · rw [P.1 j, hF.2.1 j, hG.2.1 j]
  · rw [P.2, hF.2.2, hG.2.2]
    simp only [hF.2.1, hG.2.1]

private theorem fg_add {F G : (Site l → ℝ) × ℝ → ℂ} {n m : Site l → ℂ} {g h : ℂ}
    (hF : frameGen_jet γ p F n g) (hG : frameGen_jet γ p G m h) :
    frameGen_jet γ p (fun q => F q + G q) (fun j => n j + m j) (g + h) := by
  have hFZ := fg_sliceZ hF.1
  have hGZ := fg_sliceZ hG.1
  refine ⟨hF.1.add hG.1, fun j => ?_, ?_⟩
  · beta_reduce
    rw [← hF.2.1 j, ← hG.2.1 j]
    simp only [noiseCoef]
    rw [fderiv_fun_add (hFZ.differentiableAt (by norm_num)) (hGZ.differentiableAt (by norm_num)),
      add_apply]
    ring
  · rw [← hF.2.2, ← hG.2.2]
    simp only [gen]
    rw [deriv_fun_add (fg_sliceS hF.1) (fg_sliceS hG.1),
      show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
        from rfl, iteratedFDeriv_add_apply hFZ hGZ]
    simp only [add_apply, Finset.sum_add_distrib]
    ring

private theorem fg_sum {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {n : ι → Site l → ℂ} {g : ι → ℂ} (hF : ∀ i, frameGen_jet γ p (F i) (n i) (g i)) :
    frameGen_jet γ p (fun q => ∑ i ∈ s, F i q) (fun j => ∑ i ∈ s, n i j) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fg_const (γ := γ) (p := p) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact fg_add (hF i) ih

private theorem fg_clm (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ} {n : Site l → ℂ} {g : ℂ}
    (hF : frameGen_jet γ p F n g) :
    frameGen_jet γ p (fun q => L (F q)) (fun j => L (n j)) (L g) := by
  have hZ := fg_sliceZ hF.1
  have hr : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = (r : ℂ) * L z := fun r z => by
    rw [← Complex.real_smul, map_smul, Complex.real_smul]
  refine ⟨L.contDiff.contDiffAt.comp p hF.1, fun j => ?_, ?_⟩
  · beta_reduce
    rw [← hF.2.1 j]
    simp only [noiseCoef]
    rw [show (fun Z => L (F (Z, p.2))) = L ∘ fun Z => F (Z, p.2) from rfl,
      fderiv_comp _ L.differentiableAt (hZ.differentiableAt (by norm_num)), L.fderiv]
    simp [hr]
  · rw [← hF.2.2]
    simp only [gen]
    have h1 : deriv (fun s => L (F (p.1, s))) p.2 = L (deriv (fun s => F (p.1, s)) p.2) :=
      (L.hasFDerivAt.comp_hasDerivAt p.2 (fg_sliceS hF.1).hasDerivAt).deriv
    have h2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => L (F (Z, p.2))) p.1
        (fun _ => Pi.single j 1) =
        L (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1)) := fun j => by
      rw [show (fun Z => L (F (Z, p.2))) = L ∘ fun Z => F (Z, p.2) from rfl,
        L.iteratedFDeriv_comp_left hZ le_rfl]
      rfl
    rw [h1, map_add, hr, map_sum]
    simp only [h2]

/-- `n_j|F|² = 2Re(F̄ n_jF)` and `𝓛|F|² = 2Re(F̄ 𝓛F) + ∑_j |n_jF|²`. -/
private theorem fg_normSq (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ} {n : Site l → ℂ} {g : ℂ}
    (hF : frameGen_jet γ p F n g) :
    frameGen_jet γ p (fun q => ((‖F q‖ ^ 2 : ℝ) : ℂ))
      (fun j => ((2 * (star (F p) * n j).re : ℝ) : ℂ))
      ((2 * (star (F p) * g).re + ∑ j, ‖n j‖ ^ 2 : ℝ) : ℂ) := by
  have h := fg_mul hγ (fg_clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hF) hF
  have h2 : ∀ z w : ℂ, (starRingEnd ℂ) w * z + (starRingEnd ℂ) z * w =
      ((2 * (star z * w).re : ℝ) : ℂ) := fun z w => by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have e : (fun q => ((‖F q‖ ^ 2 : ℝ) : ℂ)) =
      fun q => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (F q) * F q := by
    funext q
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  rw [e]
  refine ⟨h.1, fun j => (h.2.1 j).trans (h2 _ _), h.2.2.trans ?_⟩
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_mul']
  rw [h2]
  push_cast
  ring

/-- If `df = ∑_i F_i dG_i` near the state, then `n_jf = ∑_i F_i n_jG_i` and
`𝓛f = ∑_i F_i 𝓛G_i + ½∑_j∑_i n_jF_i n_jG_i`. -/
private theorem fg_dual (hγ : 0 < γ) {ι : Type*} [Fintype ι] {f : (Site l → ℝ) × ℝ → ℂ}
    {F G : ι → (Site l → ℝ) × ℝ → ℂ} {n m : ι → Site l → ℂ} {g h : ι → ℂ}
    (hf : ContDiffAt ℝ 2 f p) (hF : ∀ i, frameGen_jet γ p (F i) (n i) (g i))
    (hG : ∀ i, frameGen_jet γ p (G i) (m i) (h i))
    (hd : ∀ᶠ q in 𝓝 p, ∀ v, fderiv ℝ f q v = ∑ i, F i q * fderiv ℝ (G i) q v) :
    frameGen_jet γ p f (fun j => ∑ i, F i p * m i j)
      ((∑ i, F i p * h i) + (1 / 2 : ℂ) * ∑ j, ∑ i, n i j * m i j) := by
  have hslZ : ∀ {K : (Site l → ℝ) × ℝ → ℂ} {q : (Site l → ℝ) × ℝ}, DifferentiableAt ℝ K q →
      ∀ v, fderiv ℝ (fun Z => K (Z, q.2)) q.1 v = fderiv ℝ K q (v, 0) := fun {K q} hK v => by
    have h1 : HasFDerivAt (fun Z : Site l → ℝ => (Z, q.2))
        ((ContinuousLinearMap.id ℝ (Site l → ℝ)).prod 0) q.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have h2 : HasFDerivAt K (fderiv ℝ K q) (q.1, q.2) := hK.hasFDerivAt
    have := (h2.comp q.1 h1).fderiv
    rw [show (fun Z => K (Z, q.2)) = K ∘ fun Z : Site l → ℝ => (Z, q.2) from rfl, this]
    simp
  have hslS : ∀ {K : (Site l → ℝ) × ℝ → ℂ}, DifferentiableAt ℝ K p →
      deriv (fun s => K (p.1, s)) p.2 = fderiv ℝ K p (0, 1) := fun {K} hK => by
    have h1 : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : Site l → ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 : HasFDerivAt K (fderiv ℝ K p) (p.1, p.2) := hK.hasFDerivAt
    exact (h2.comp_hasDerivAt p.2 h1).deriv
  have hdf : ∀ {K : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 K p → DifferentiableAt ℝ K p :=
    fun hK => hK.differentiableAt (by norm_num)
  have hdev : ∀ {K : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 K p →
      ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ K q := fun hK =>
    (hK.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have h0 := hd.self_of_nhds
  have hZ1 : ∀ j : Site l, fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1) =
      ∑ i, F i p * fderiv ℝ (fun Z => G i (Z, p.2)) p.1 (Pi.single j 1) := fun j => by
    rw [hslZ (hdf hf), h0]
    exact Finset.sum_congr rfl fun i _ => by rw [hslZ (hdf (hG i).1)]
  -- the first derivative along `e_j` near the point
  have hZev : ∀ j : Site l, (fun Z => fderiv ℝ (fun Z' => f (Z', p.2)) Z (Pi.single j 1)) =ᶠ[𝓝 p.1]
      fun Z => ∑ i, F i (Z, p.2) * fderiv ℝ (fun Z' => G i (Z', p.2)) Z (Pi.single j 1) :=
    fun j => by
    have hall : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q ∧ (∀ i, DifferentiableAt ℝ (G i) q) ∧
        ∀ v, fderiv ℝ f q v = ∑ i, F i q * fderiv ℝ (G i) q v :=
      (hdev hf).and ((eventually_all.2 fun i => hdev (hG i).1).and hd)
    have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [ht.eventually hall] with Z hZ
    obtain ⟨a1, a2, a3⟩ := hZ
    have b1 := hslZ (q := (Z, p.2)) a1 (Pi.single j 1)
    refine b1.trans ((a3 _).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact congrArg _ (hslZ (q := (Z, p.2)) (a2 i) (Pi.single j 1)).symm
  have hsec : ∀ {K : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 K p → ∀ j : Site l,
      HasFDerivAt (fun Z => fderiv ℝ (fun Z' => K (Z', p.2)) Z (Pi.single j 1))
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).comp
          (fderiv ℝ (fderiv ℝ (fun Z' => K (Z', p.2))) p.1)) p.1 := fun {K} hK j => by
    have h1 : DifferentiableAt ℝ (fderiv ℝ (fun Z' => K (Z', p.2))) p.1 :=
      ((fg_sliceZ hK).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).hasFDerivAt.comp p.1
      h1.hasFDerivAt
  have hit : ∀ {K : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 K p → ∀ j : Site l,
      iteratedFDeriv ℝ 2 (fun Z => K (Z, p.2)) p.1 (fun _ => Pi.single j 1) =
        fderiv ℝ (fun Z => fderiv ℝ (fun Z' => K (Z', p.2)) Z (Pi.single j 1)) p.1
          (Pi.single j 1) := fun {K} hK j => by
    rw [iteratedFDeriv_two_apply, (hsec hK j).fderiv]
    rfl
  have hZ2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => f (Z, p.2)) p.1 (fun _ => Pi.single j 1) =
      ∑ i, (F i p * iteratedFDeriv ℝ 2 (fun Z => G i (Z, p.2)) p.1 (fun _ => Pi.single j 1) +
        fderiv ℝ (fun Z => F i (Z, p.2)) p.1 (Pi.single j 1) *
          fderiv ℝ (fun Z => G i (Z, p.2)) p.1 (Pi.single j 1)) := fun j => by
    rw [hit hf, (hZev j).fderiv_eq]
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      ((fg_sliceZ (hF i).1).differentiableAt (by norm_num)).hasFDerivAt.mul (hsec (hG i).1 j)
    have hs' := congrArg (fun A : (Site l → ℝ) →L[ℝ] ℂ => A (Pi.single j 1)) hs.fderiv
    refine hs'.trans ?_
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hit (hG i).1, (hsec (hG i).1 j).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Prod.mk.eta]
    ring
  have hS : deriv (fun s => f (p.1, s)) p.2 = ∑ i, F i p * deriv (fun s => G i (p.1, s)) p.2 := by
    rw [hslS (hdf hf), h0]
    exact Finset.sum_congr rfl fun i _ => by rw [hslS (hdf (hG i).1)]
  have hβ : 0 ≤ remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  refine ⟨hf, fun j => ?_, ?_⟩
  · simp only [← (hG _).2.1]
    simp only [noiseCoef]
    rw [hZ1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [← (hG _).2.1, ← (hF _).2.1, ← (hG _).2.2]
    simp only [gen, noiseCoef, hS, hZ2]
    rw [Finset.mul_sum, Finset.mul_sum]
    have e1 : ∀ j : Site l, (1 / 2 : ℂ) * ∑ i, (Real.sqrt (remVar γ p.2) : ℂ) *
        fderiv ℝ (fun Z => F i (Z, p.2)) p.1 (Pi.single j 1) *
        ((Real.sqrt (remVar γ p.2) : ℂ) * fderiv ℝ (fun Z => G i (Z, p.2)) p.1 (Pi.single j 1)) =
        ∑ i, ((remVar γ p.2 / 2 : ℝ) : ℂ) * (fderiv ℝ (fun Z => F i (Z, p.2)) p.1 (Pi.single j 1) *
          fderiv ℝ (fun Z => G i (Z, p.2)) p.1 (Pi.single j 1)) := fun j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [← hsq]
      ring
    simp only [e1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_assoc, Finset.sum_comm (s := (Finset.univ : Finset (Site l)))]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-! #### Matrix functions -/

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

omit [Fintype a] [Fintype b] in
private theorem fgm_const (M : Matrix a b ℂ) :
    frameGen_mat γ p (fun _ => M) (fun _ => 0) 0 := fun i k => fg_const (M i k)

omit [Fintype a] [Fintype b] in
private theorem fgm_congr {F G : (Site l → ℝ) × ℝ → Matrix a b ℂ} {N N' : Site l → Matrix a b ℂ}
    {D D' : Matrix a b ℂ} (hF : frameGen_mat γ p F N D) (h : ∀ᶠ q in 𝓝 p, G q = F q)
    (hN : ∀ j, N j = N' j) (hD : D = D') : frameGen_mat γ p G N' D' := fun i k => by
  have h1 := fg_congr (G := fun q => G q i k) (hF i k)
    (h.mono fun q hq => congrFun (congrFun hq i) k)
  subst hD
  exact ⟨h1.1, fun j => (h1.2.1 j).trans (congrFun (congrFun (hN j) i) k), h1.2.2⟩

omit [Fintype a] [Fintype b] in
private theorem fgm_transpose {F : (Site l → ℝ) × ℝ → Matrix a b ℂ} {N : Site l → Matrix a b ℂ}
    {D : Matrix a b ℂ} (hF : frameGen_mat γ p F N D) :
    frameGen_mat γ p (fun q => (F q)ᵀ) (fun j => (N j)ᵀ) Dᵀ := fun i k => hF k i

omit [Fintype a] [Fintype c] in
/-- The product rule for matrix functions. -/
private theorem fgm_mul (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → Matrix a b ℂ}
    {G : (Site l → ℝ) × ℝ → Matrix b c ℂ} {N : Site l → Matrix a b ℂ} {M : Site l → Matrix b c ℂ}
    {D : Matrix a b ℂ} {K : Matrix b c ℂ} (hF : frameGen_mat γ p F N D)
    (hG : frameGen_mat γ p G M K) :
    frameGen_mat γ p (fun q => F q * G q) (fun j => N j * G p + F p * M j)
      (D * G p + F p * K + ∑ j, N j * M j) := fun i k => by
  have h := fg_sum (Finset.univ : Finset b) fun r => fg_mul hγ (hF i r) (hG r k)
  have e : (fun q => (F q * G q) i k) = fun q => ∑ r, F q i r * G q r k :=
    funext fun q => Matrix.mul_apply
  rw [e]
  refine ⟨h.1, fun j => (h.2.1 j).trans ?_, h.2.2.trans ?_⟩
  · simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset b))]

omit [Fintype a] [Fintype c] in
/-- Multiplication by a constant matrix on the right. -/
private theorem fgm_mul_const (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → Matrix a b ℂ}
    {N : Site l → Matrix a b ℂ} {D : Matrix a b ℂ} (hF : frameGen_mat γ p F N D)
    (M : Matrix b c ℂ) : frameGen_mat γ p (fun q => F q * M) (fun j => N j * M) (D * M) :=
  fgm_congr (fgm_mul hγ hF (fgm_const M)) (Eventually.of_forall fun _ => rfl)
    (fun j => by simp) (by simp)

omit [Fintype a] [Fintype c] in
/-- Multiplication by a constant matrix on the left. -/
private theorem fgm_const_mul (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → Matrix b c ℂ}
    {N : Site l → Matrix b c ℂ} {D : Matrix b c ℂ} (hF : frameGen_mat γ p F N D)
    (M : Matrix a b ℂ) : frameGen_mat γ p (fun q => M * F q) (fun j => M * N j) (M * D) :=
  fgm_congr (fgm_mul hγ (fgm_const M) hF) (Eventually.of_forall fun _ => rfl)
    (fun j => by simp) (by simp)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of a matrix function: `n_jB⁻¹ = −B⁻¹N_jB⁻¹` and
`𝓛B⁻¹ = −B⁻¹DB⁻¹ + ∑_j B⁻¹N_jB⁻¹N_jB⁻¹`. -/
private theorem fgm_inv (hγ : 0 < γ) {F I : (Site l → ℝ) × ℝ → Matrix n n ℂ}
    {N : Site l → Matrix n n ℂ} {D : Matrix n n ℂ} (hF : frameGen_mat γ p F N D)
    (hI : ∀ i k, ContDiffAt ℝ 2 (fun q => I q i k) p) (h1 : ∀ᶠ q in 𝓝 p, I q * F q = 1) :
    frameGen_mat γ p I (fun j => -(I p * N j * I p))
      ((∑ j, I p * N j * I p * N j * I p) - I p * D * I p) := by
  have hIj : frameGen_mat γ p I (fun j => of fun i k => noiseCoef γ (fun q => I q i k) p j)
      (of fun i k => gen γ (fun q => I q i k) p) := fun i k => fg_self (hI i k)
  set NI : Site l → Matrix n n ℂ := fun j => of fun i k => noiseCoef γ (fun q => I q i k) p j
  set DI : Matrix n n ℂ := of fun i k => gen γ (fun q => I q i k) p
  have hP := fgm_mul hγ hIj hF
  have hC : frameGen_mat γ p (fun q => I q * F q) (fun _ => 0) 0 :=
    fgm_congr (fgm_const 1) h1 (fun _ => rfl) rfl
  have hu := fun i k => fg_unique (hP i k) (hC i k)
  have h2 : F p * I p = 1 := mul_eq_one_comm.1 h1.self_of_nhds
  have hN : ∀ j, NI j = -(I p * N j * I p) := fun j => by
    have h3 : NI j * F p + I p * N j = 0 := Matrix.ext fun i k => (hu i k).1 j
    have h4 := congrArg (· * I p) (eq_neg_of_add_eq_zero_left h3)
    simpa [Matrix.mul_assoc, h2] using h4
  have hD : DI = (∑ j, I p * N j * I p * N j * I p) - I p * D * I p := by
    have h3 : DI * F p + I p * D + ∑ j, NI j * N j = 0 := Matrix.ext fun i k => (hu i k).2
    have h4 : DI * F p = -(I p * D) - ∑ j, NI j * N j := by
      rw [← sub_eq_zero, ← h3]
      abel
    have h5 := congrArg (· * I p) h4
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one] at h5
    rw [h5, Matrix.sub_mul, Finset.sum_mul]
    simp only [hN, Matrix.neg_mul, Finset.sum_neg_distrib, Matrix.mul_assoc]
    abel
  exact fgm_congr hIj (Eventually.of_forall fun _ => rfl) hN hD

end Calculus

/-! ### The differential of `log det` -/

section LogDet

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

private theorem fg_det_contDiffAt {M : V → Matrix n n ℝ} {q : V} {k : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y => M y i j) q) : ContDiffAt ℝ k (fun y => (M y).det) q := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hM _ _)

private theorem fg_inv_contDiffAt {M : V → Matrix n n ℝ} {q : V} {k : WithTop ℕ∞}
    (hM : ∀ i j, ContDiffAt ℝ k (fun y => M y i j) q) (h0 : (M q).det ≠ 0) (i j : n) :
    ContDiffAt ℝ k (fun y => (M y)⁻¹ i j) q := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine ((fg_det_contDiffAt hM).inv h0).mul (fg_det_contDiffAt fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hM k l

/-- `d log det M = ∑_{ik} (M⁻¹)_{ik} dM_{ki}`. -/
private theorem fg_logdet_fderiv {M : V → Matrix n n ℝ} {q : V}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) q) (h0 : (M q).det ≠ 0) (v : V) :
    DifferentiableAt ℝ (fun y => Real.log (M y).det) q ∧
      fderiv ℝ (fun y => Real.log (M y).det) q v =
        ∑ r : n × n, (M q)⁻¹ r.1 r.2 * fderiv ℝ (fun y => M y r.2 r.1) q v := by
  set dt : (n → n → ℝ) → ℝ := fun A => (Matrix.of A).det with hdt
  have hdc : ∀ A, DifferentiableAt ℝ dt A := fun A => by
    have : ContDiffAt ℝ 1 (fun A : n → n → ℝ => (Matrix.of A).det) A :=
      fg_det_contDiffAt fun i j => by
        simp only [Matrix.of_apply]
        fun_prop
    exact this.differentiableAt (by norm_num)
  set A₀ : n → n → ℝ := fun i j => M q i j with hA
  have hof : (Matrix.of A₀) = M q := rfl
  have hu : IsUnit (M q).det := isUnit_iff_ne_zero.2 h0
  -- the derivative of `det` at `A₀`
  have hdir : ∀ N : n → n → ℝ, fderiv ℝ dt A₀ N = (M q).det * ((M q)⁻¹ * Matrix.of N).trace := by
    intro N
    have h1 : HasDerivAt (fun t : ℝ => A₀ + t • N) N 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add A₀
    have h2 : HasFDerivAt dt (fderiv ℝ dt A₀) (A₀ + (0 : ℝ) • N) := by
      rw [zero_smul, add_zero]
      exact (hdc A₀).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have e : (dt ∘ fun t : ℝ => A₀ + t • N) = fun t : ℝ => (M q).det *
        (1 + ((M q)⁻¹ * Matrix.of N).trace * t +
          (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
            ((M q)⁻¹ * Matrix.of N).map Polynomial.C)).divX.divX.eval t * t ^ 2) := by
      funext t
      rw [← Matrix.det_one_add_smul, ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
      rfl
    have h4 : HasDerivAt (fun t : ℝ => (M q).det * (1 + ((M q)⁻¹ * Matrix.of N).trace * t +
          (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
            ((M q)⁻¹ * Matrix.of N).map Polynomial.C)).divX.divX.eval t * t ^ 2))
        ((M q).det * ((M q)⁻¹ * Matrix.of N).trace) 0 := by
      set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
            ((M q)⁻¹ * Matrix.of N).map Polynomial.C)).divX.divX
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul ((M q)⁻¹ * Matrix.of N).trace).const_add
        1).add ((P.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))).const_mul (M q).det
      convert this using 1
      all_goals simp
    rw [e] at h3
    exact h3.unique h4
  have hAq : HasFDerivAt (fun y => (fun i j => M y i j : n → n → ℝ))
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        fderiv ℝ (fun y => M y i j) q) q :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (hM i j).hasFDerivAt
  have hD : HasFDerivAt (dt ∘ fun y => (fun i j => M y i j : n → n → ℝ)) _ q :=
    HasFDerivAt.comp q (hdc A₀).hasFDerivAt hAq
  replace hD : HasFDerivAt (fun y => (M y).det) _ q := hD
  have hL := hD.log h0
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hdir, inv_mul_cancel_left₀ h0, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    ContinuousLinearMap.coe_pi']

end LogDet

/-! ### The state along the root -/

section State

variable {l : ℕ} [NeZero l] {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

private theorem fg_pos (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).β ∧ (∀ a, 0 < (stateData' H0 E γ p).y a) ∧
      (stateData' H0 E γ p).Gᵀ = (stateData' H0 E γ p).G := by
  obtain ⟨-, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ p.1 p.2 hH hγ hp
  exact ⟨hβ, hν.2.2, dynGenR_G_symm (dynGenR_ham H0 hH p.1).1 (dynGenR_ham H0 hH p.1).2 _ hν hG⟩

/-- `R diag(z) R = diag(βyz)`. -/
private theorem fg_RzR (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 < d.y a) (z : Site l → ℂ) :
    Rmat d * diagonal z * Rmat d = diagonal fun a => ((d.β * d.y a : ℝ) : ℂ) * z a := by
  rw [Rmat, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  have h : ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) =
      ((d.β * d.y a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ (hy a).le)]
  rw [← h]
  ring

/-- `C = RGR`. -/
private theorem fg_C_eq (d : RespData l) (hβ : 0 ≤ d.β) : d.C = Rmat d * d.G * Rmat d := by
  ext a b
  have h : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  simp only [RespData.C, Rmat, of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Real.sqrt_mul hβ, Complex.ofReal_mul]
  rw [← h]
  ring

/-- The resolvent: `n_jG = −GR[ξ_j]RG` and `𝓛G = GR𝒱RG`. -/
private theorem fg_G (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    frameGen_mat γ p (fun q => (stateData' H0 E γ q).G)
      (fun j => -((stateData' H0 E γ p).G * (Rmat (stateData' H0 E γ p) *
        diagonal ((stateData' H0 E γ p).ξ j) * Rmat (stateData' H0 E γ p)) *
          (stateData' H0 E γ p).G))
      ((stateData' H0 E γ p).G * (Rmat (stateData' H0 E γ p) * (stateData' H0 E γ p).Vc *
        Rmat (stateData' H0 E γ p)) * (stateData' H0 E γ p).G) := by
  intro i k
  obtain ⟨hβ, hy, -⟩ := fg_pos hH hγ hp
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hg : ∀ M : Matrix (Site l) (Site l) ℂ, (M *ᵥ Pi.single k 1) i = M i k := fun M => by
    simp
  have hs := sgen_gEnt_smooth (H0 := H0) (E := E) (γ := γ) hH hγ hp 0 0 false (Pi.single k 1) i
  have h := fg_mul hγ (fg_const (γ := γ) (p := p) (γ : ℂ)) (fg_self (γ := γ) hs)
  have hn := fun j => gEnt_noise H0 E γ p.1 p.2 hH hγ hp 0 0 false (Pi.single k 1) i j
  have hL := gEnt_gen H0 E γ p.1 p.2 hH hγ hp 0 0 false (Pi.single k 1) i
  simp only [Function.iterate_zero, id, Bool.false_eq_true, ↓reduceIte, Prod.mk.eta, hg,
    Nat.cast_zero, zero_div, neg_zero, zero_mul, zero_add] at hn hL
  have hm : (stateData' H0 E γ p).m = 1 / γ := rfl
  have hh : (stateData' H0 E γ p).h = γ * (stateData' H0 E γ p).β := by
    rw [RespData.h, hm]
    field_simp
  have hfun : (fun q => (stateData' H0 E γ q).G i k) =
      fun q => (γ : ℂ) * gEnt H0 E γ 0 0 false (Pi.single k 1) i q := by
    funext q
    rw [dynGenF_gEnt, hg, gPr, Matrix.smul_apply, show (stateData' H0 E γ q).m = 1 / γ from rfl]
    push_cast
    rw [smul_eq_mul, ← mul_assoc, mul_one_div_cancel hγc, one_mul]
  have hmγ : ((stateData' H0 E γ p).m : ℂ) = (γ : ℂ)⁻¹ := by
    rw [hm]
    push_cast
    rw [one_div]
  rw [hfun]
  refine ⟨h.1, fun j => (h.2.1 j).trans ?_, h.2.2.trans ?_⟩
  · beta_reduce
    rw [zero_mul, zero_add, hn j, fg_RzR _ hβ.le hy, noiseG]
    have e : (diagonal fun a => (((stateData' H0 E γ p).h * (stateData' H0 E γ p).y a : ℝ) : ℂ) *
        (stateData' H0 E γ p).ξ j a) = (γ : ℂ) • diagonal fun a =>
          (((stateData' H0 E γ p).β * (stateData' H0 E γ p).y a : ℝ) : ℂ) *
            (stateData' H0 E γ p).ξ j a := by
      rw [← diagonal_smul]
      congr 1
      funext a
      rw [hh, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e, gPr, hmγ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
  · rw [hL, driftG]
    have e : rootR (stateData' H0 E γ p) =
        ((Real.sqrt γ : ℝ) : ℂ) • Rmat (stateData' H0 E γ p) := by
      rw [rootR, Rmat, ← diagonal_smul]
      congr 1
      funext a
      rw [hh, mul_assoc, Real.sqrt_mul hγ.le, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have e2 : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ.le]
    rw [e, gPr, hmγ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, zero_mul,
      zero_add, Finset.sum_const_zero, add_zero, Matrix.mul_assoc]
    rw [← mul_assoc ((Real.sqrt γ : ℝ) : ℂ), e2]
    field_simp

/-- The regularizer `κ₀e^{−λs}`: no noise, and `𝓛κ = −λκ`. -/
private theorem fg_reg (hγ : 0 < γ) (κ₀ lam : ℝ) (p : (Site l → ℝ) × ℝ) :
    frameGen_jet γ p (fun q => ((regOf κ₀ lam (stateData' H0 E γ q) : ℝ) : ℂ)) (fun _ => 0)
      (((-(lam * regOf κ₀ lam (stateData' H0 E γ p)) : ℝ)) : ℂ) := by
  have e : ∀ q : (Site l → ℝ) × ℝ, regOf κ₀ lam (stateData' H0 E γ q) =
      κ₀ * Real.exp (-q.2 * lam) := fun q => by
    have : (stateData' H0 E γ q).m * (stateData' H0 E γ q).β = Real.exp (-q.2) := by
      change 1 / γ * (γ * Real.exp (-q.2)) = _
      field_simp
    rw [regOf, this, ← Real.exp_mul]
  simp only [e]
  have hd : HasDerivAt (fun s => ((κ₀ * Real.exp (-s * lam) : ℝ) : ℂ))
      (((κ₀ * (Real.exp (-p.2 * lam) * (-1 * lam)) : ℝ)) : ℂ) p.2 :=
    ((((hasDerivAt_neg p.2).mul_const lam).exp).const_mul κ₀).ofReal_comp
  have h := fg_sfun (γ := γ) (p := p) (f := fun s => ((κ₀ * Real.exp (-s * lam) : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (by fun_prop :
      ContDiff ℝ 2 fun s : ℝ => κ₀ * Real.exp (-s * lam))).contDiffAt hd
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  congr 1
  ring

variable (U : Matrix (Site l) (Fin n) ℝ)

/-- `UᵀGRzRGU = XᵀzX`. -/
private theorem fg_sandwich (d : RespData l) (hG : d.Gᵀ = d.G) (z : Matrix (Site l) (Site l) ℂ) :
    (U.map fun t => (t : ℂ))ᵀ * (d.G * (Rmat d * z * Rmat d) * d.G * U.map fun t => (t : ℂ)) =
      (frameX U d)ᵀ * z * frameX U d := by
  have hR : (Rmat d)ᵀ = Rmat d := by rw [Rmat, diagonal_transpose]
  rw [frameX, transpose_mul, transpose_mul, hG, hR]
  simp only [Matrix.mul_assoc]

/-- The matrix `B`: noise `N_j` and drift `Im(Xᵀ𝒱X) − λκI`. -/
private theorem fg_B (hH : RealSym H0) (hγ : 0 < γ) (κ₀ lam : ℝ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    frameGen_mat γ p (fun q => (frameB κ₀ lam U (stateData' H0 E γ q)).map fun t => (t : ℂ))
      (fun j => (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map fun t => (t : ℂ))
      ((frameDr κ₀ lam U (stateData' H0 E γ p)).map fun t => (t : ℂ)) := by
  obtain ⟨hβ, hy, hGs⟩ := fg_pos hH hγ hp
  have hQ := fgm_const_mul hγ (fgm_mul_const hγ (fg_G hH hγ hp) (U.map fun t => (t : ℂ)))
    (U.map fun t => (t : ℂ))ᵀ
  simp only [Matrix.neg_mul, Matrix.mul_neg, fg_sandwich U _ hGs] at hQ
  intro i k
  have h1 := fg_clm (Complex.ofRealCLM.comp Complex.imCLM) (hQ i k)
  have h2 := fg_mul hγ (fg_reg (H0 := H0) (E := E) hγ κ₀ lam p)
    (fg_const (γ := γ) (p := p) ((1 : Matrix (Fin n) (Fin n) ℂ) i k))
  have h := fg_add h1 h2
  have hone : (((1 : Matrix (Fin n) (Fin n) ℝ) i k : ℝ) : ℂ) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i k := by
    by_cases hik : i = k
    · subst hik; simp
    · simp [Matrix.one_apply_ne hik]
  have hfun : (fun q => ((frameB κ₀ lam U (stateData' H0 E γ q)).map fun t => (t : ℂ)) i k) =
      fun q => (Complex.ofRealCLM.comp Complex.imCLM)
        (((U.map fun t => (t : ℂ))ᵀ * ((stateData' H0 E γ q).G * U.map fun t => (t : ℂ))) i k) +
        ((regOf κ₀ lam (stateData' H0 E γ q) : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i k := by
    funext q
    rw [← hone]
    simp only [frameB, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply]
    push_cast
    congr 2
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Complex.im_sum,
      Complex.im_ofReal_mul, Complex.im_mul_ofReal]
  rw [hfun]
  refine ⟨h.1, fun j => (h.2.1 j).trans ?_, h.2.2.trans ?_⟩
  · simp [frameN]
  · rw [← hone]
    simp [frameDr, sub_eq_add_neg]

/-- `B > 0` on the domain. -/
private theorem fg_B_pos (hH : RealSym H0) (hγ : 0 < γ) {κ₀ : ℝ} (hκ : 0 < κ₀) (lam : ℝ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    (frameB κ₀ lam U (stateData' H0 E γ p)).PosDef := by
  obtain ⟨hβ, hy, hGs⟩ := fg_pos hH hγ hp
  obtain ⟨hm, -, hν, hG, -⟩ := dynGenR_state H0 E γ p.1 p.2 hH hγ hp
  have hreg : 0 < regOf κ₀ lam (stateData' H0 E γ p) :=
    mul_pos hκ (Real.rpow_pos_of_pos (mul_pos hm hβ) _)
  refine Matrix.PosDef.posSemidef_add ?_ (Matrix.PosDef.one.smul hreg)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, ← transpose_map, hGs, Matrix.mul_assoc]
  · have hw := dynGenR_ward_data (dynGenR_ham H0 hH p.1).1 _ hβ hν hG (realVec (U *ᵥ v))
    have hr := dynGenR_Rq_nonneg (stateData' H0 E γ p) (realVec (U *ᵥ v))
    have e : star v ⬝ᵥ ((Uᵀ * (stateData' H0 E γ p).G.map Complex.im * U) *ᵥ v) =
        (star (realVec (U *ᵥ v)) ⬝ᵥ ((stateData' H0 E γ p).G *ᵥ realVec (U *ᵥ v))).im := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [dotProduct, mulVec, realVec, Matrix.map_apply, Complex.im_sum, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal, Complex.im_ofReal_mul, Complex.im_mul_ofReal]
    rw [e, ← hw]
    exact hr

/-- The complex lift of `B⁻¹`. -/
private theorem fg_Bi (hH : RealSym H0) (hγ : 0 < γ) {κ₀ : ℝ} (hκ : 0 < κ₀) (lam : ℝ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    (∀ i k, ContDiffAt ℝ 2 (fun q => frameB κ₀ lam U (stateData' H0 E γ q) i k) p) ∧
    (∀ᶠ q in 𝓝 p, (frameB κ₀ lam U (stateData' H0 E γ q)).PosDef) ∧
    frameGen_mat γ p (fun q => frameBi κ₀ lam U (stateData' H0 E γ q))
      (fun j => -(frameBi κ₀ lam U (stateData' H0 E γ p) *
        (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map (fun t => (t : ℂ)) *
        frameBi κ₀ lam U (stateData' H0 E γ p)))
      ((∑ j, frameBi κ₀ lam U (stateData' H0 E γ p) *
        (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map (fun t => (t : ℂ)) *
        frameBi κ₀ lam U (stateData' H0 E γ p) *
        (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map (fun t => (t : ℂ)) *
        frameBi κ₀ lam U (stateData' H0 E γ p)) -
        frameBi κ₀ lam U (stateData' H0 E γ p) *
          (frameDr κ₀ lam U (stateData' H0 E γ p)).map (fun t => (t : ℂ)) *
          frameBi κ₀ lam U (stateData' H0 E γ p)) := by
  have hB := fg_B U hH hγ κ₀ lam hp
  have hc : ∀ i k, ContDiffAt ℝ 2 (fun q => frameB κ₀ lam U (stateData' H0 E γ q) i k) p :=
    fun i k => Complex.reCLM.contDiff.contDiffAt.comp p (hB i k).1
  have hev : ∀ᶠ q in 𝓝 p, (frameB κ₀ lam U (stateData' H0 E γ q)).PosDef :=
    Filter.mem_of_superset (((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp)
      fun q hq => fg_B_pos U hH hγ hκ lam hq
  refine ⟨hc, hev, fgm_inv hγ hB (fun i k => ?_) (hev.mono fun q hq => ?_)⟩
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (fg_inv_contDiffAt hc hev.self_of_nhds.det_pos.ne' i k)
  · have h := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hq.det_pos.ne')
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map (Complex.ofRealHom)) h
    simp only [Matrix.map_mul] at h2
    refine Eq.trans h2 ?_
    exact Matrix.map_one _ (map_zero _) (map_one _)

/-- A functional whose lift has a real jet. -/
private theorem fg_bridge (hH : RealSym H0) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (Φ : RespData l → ℝ) {r : Site l → ℝ} {g : ℝ}
    (h : frameGen_jet γ (Z, s) (fun q => ((Φ (stateData' H0 E γ q) : ℝ) : ℂ))
      (fun j => ((r j : ℝ) : ℂ)) ((g : ℝ) : ℂ)) :
    genAt H0 E γ Φ Z s = g ∧ bracketAt H0 E γ Φ Z s = ∑ j, r j ^ 2 := by
  have hΦ : ContDiffAt ℝ 2 (fun q => Φ (stateData' H0 E γ q)) (Z, s) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ h.1
  refine ⟨?_, ?_⟩
  · rw [(genAt_eq_gen H0 E γ Φ Z s hH hγ hp hΦ).1, h.2.2, Complex.ofReal_re]
  · rw [bracketAt_eq_noise H0 E γ Φ Z s hH hγ hp]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h.2.1 j, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end State

/-! ### `log det B` -/

section Log

variable {l : ℕ} [NeZero l] {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

private theorem fg_lift_mul (M N : Matrix (Fin n) (Fin n) ℝ) :
    (M * N).map (fun t => (t : ℂ)) = M.map (fun t => (t : ℂ)) * N.map fun t => (t : ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- `∑_{ik} M_{ik}N_{ki} = Tr MN` on real matrices. -/
private theorem fg_lift_trace (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∑ r : Fin n × Fin n, (M.map fun t => (t : ℂ)) r.1 r.2 * (N.map fun t => (t : ℂ)) r.2 r.1 =
      (((M * N).trace : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast
  rfl

/-- `n_j log det B = Tr B⁻¹N_j` and `𝓛 log det B = Tr B⁻¹Dr − ½∑_j Tr B⁻¹N_jB⁻¹N_j`. -/
private theorem fg_log (U : Matrix (Site l) (Fin n) ℝ) (hH : RealSym H0) (hγ : 0 < γ) {κ₀ : ℝ}
    (hκ : 0 < κ₀) (lam : ℝ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    frameGen_jet γ p (fun q => ((frameLog κ₀ lam U (stateData' H0 E γ q) : ℝ) : ℂ))
      (fun j => ((((frameB κ₀ lam U (stateData' H0 E γ p))⁻¹ *
        frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).trace : ℝ) : ℂ))
      ((((frameB κ₀ lam U (stateData' H0 E γ p))⁻¹ *
        frameDr κ₀ lam U (stateData' H0 E γ p)).trace -
          frameQV κ₀ lam U (stateData' H0 E γ p) / 2 : ℝ) : ℂ) := by
  obtain ⟨hc, hpos, hBi⟩ := fg_Bi U hH hγ hκ lam hp
  have hB := fg_B U hH hγ κ₀ lam hp
  have hf : ContDiffAt ℝ 2 (fun q => frameLog κ₀ lam U (stateData' H0 E γ q)) p :=
    (fg_det_contDiffAt hc).log hpos.self_of_nhds.det_pos.ne'
  have hdiff : ∀ᶠ q in 𝓝 p, ∀ i k, DifferentiableAt ℝ
      (fun q => frameB κ₀ lam U (stateData' H0 E γ q) i k) q :=
    eventually_all.2 fun i => eventually_all.2 fun k =>
      ((hc i k).eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have h := fg_dual hγ (ι := Fin n × Fin n)
    (F := fun r q => frameBi κ₀ lam U (stateData' H0 E γ q) r.1 r.2)
    (G := fun r q => ((frameB κ₀ lam U (stateData' H0 E γ q)).map fun t => (t : ℂ)) r.2 r.1)
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf) (fun r => hBi r.1 r.2)
    (fun r => hB r.2 r.1) (by
      filter_upwards [hpos, hdiff] with q hq hdq v
      obtain ⟨h1, h2⟩ := fg_logdet_fderiv hdq hq.det_pos.ne' v
      have h3 := (Complex.ofRealCLM.hasFDerivAt.comp q h1.hasFDerivAt).fderiv
      have h4 := congrArg (fun A : ((Site l → ℝ) × ℝ) →L[ℝ] ℂ => A v) h3
      refine h4.trans ?_
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      rw [h2]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      have h5 := congrArg (fun A : ((Site l → ℝ) × ℝ) →L[ℝ] ℂ => A v)
        (Complex.ofRealCLM.hasFDerivAt.comp q (hdq r.2 r.1).hasFDerivAt).fderiv
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at h5
      simp only [frameBi, Matrix.map_apply]
      exact congrArg _ h5.symm)
  refine ⟨h.1, fun j => (h.2.1 j).trans (fg_lift_trace _ _), h.2.2.trans ?_⟩
  have e : ∀ j, ∑ r : Fin n × Fin n, (-(frameBi κ₀ lam U (stateData' H0 E γ p) *
        (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map (fun t => (t : ℂ)) *
        frameBi κ₀ lam U (stateData' H0 E γ p))) r.1 r.2 *
      ((frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map fun t => (t : ℂ)) r.2 r.1 =
      ((-((frameB κ₀ lam U (stateData' H0 E γ p))⁻¹ *
        frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j) *
        ((frameB κ₀ lam U (stateData' H0 E γ p))⁻¹ *
          frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j))).trace : ℝ) : ℂ) :=
    fun j => by
    rw [← Matrix.mul_assoc ((frameB κ₀ lam U (stateData' H0 E γ p))⁻¹ * _), Complex.ofReal_neg,
      ← fg_lift_trace, fg_lift_mul, fg_lift_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [Matrix.neg_apply, neg_mul]; rfl
  have e2 := fg_lift_trace (frameB κ₀ lam U (stateData' H0 E γ p))⁻¹
    (frameDr κ₀ lam U (stateData' H0 E γ p))
  refine (congrArg₂ (· + ·) e2 (congrArg _ (Finset.sum_congr rfl fun j _ => e j))).trans ?_
  rw [frameQV]
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

end Log

/-! ### The functional `F` -/

section FFun

variable {l : ℕ} [NeZero l] {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

/-- `(RA M (RB)ᵀ)_xx = βy_x (A M Bᵀ)_xx`. -/
private theorem fg_diag_scale (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 < d.y a)
    (A B : Matrix (Site l) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Site l) :
    (Rmat d * A * M * (Rmat d * B)ᵀ) x x = ((d.β * d.y x : ℝ) : ℂ) * (A * M * Bᵀ) x x := by
  have hR : (Rmat d)ᵀ = Rmat d := by rw [Rmat, diagonal_transpose]
  have h : ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) =
      ((d.β * d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ (hy x).le)]
  rw [transpose_mul, hR, show Rmat d * A * M * (Bᵀ * Rmat d) = Rmat d * (A * M * Bᵀ) * Rmat d by
    simp only [Matrix.mul_assoc], Rmat, Matrix.mul_diagonal, Matrix.diagonal_mul, ← h]
  ring

omit [NeZero l] in
/-- A diagonal entry is invariant under transposition. -/
private theorem fg_diag_symm (A B : Matrix (Site l) (Fin n) ℂ) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : Mᵀ = M) (x : Site l) : (A * M * Bᵀ) x x = (B * M * Aᵀ) x x := by
  rw [← Matrix.transpose_apply (A * M * Bᵀ), transpose_mul, transpose_mul, transpose_transpose, hM,
    Matrix.mul_assoc]

/-- The diagonal entries of `TMTᵀ` for a symmetric `M`: the noise is `2n_jT M Tᵀ + T n_jM Tᵀ`, the
drift is `2𝓛T M Tᵀ + T 𝓛M Tᵀ + ∑_j n_jT M n_jTᵀ + 2∑_j n_jT n_jM Tᵀ`. -/
private theorem fg_quad (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    {T : (Site l → ℝ) × ℝ → Matrix (Site l) (Fin n) ℂ}
    {M : (Site l → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℂ} {NT : Site l → Matrix (Site l) (Fin n) ℂ}
    {NM : Site l → Matrix (Fin n) (Fin n) ℂ} {DT : Matrix (Site l) (Fin n) ℂ}
    {DM : Matrix (Fin n) (Fin n) ℂ} (hT : frameGen_mat γ p T NT DT) (hM : frameGen_mat γ p M NM DM)
    (hs : (M p)ᵀ = M p) (hNs : ∀ j, (NM j)ᵀ = NM j) (x : Site l) :
    frameGen_jet γ p (fun q => (T q * M q * (T q)ᵀ) x x)
      (fun j => 2 * (NT j * M p * (T p)ᵀ) x x + (T p * NM j * (T p)ᵀ) x x)
      (2 * (DT * M p * (T p)ᵀ) x x + (T p * DM * (T p)ᵀ) x x +
        (∑ j, (NT j * M p * (NT j)ᵀ) x x) + 2 * ∑ j, (NT j * NM j * (T p)ᵀ) x x) := by
  have h := fgm_mul hγ (fgm_mul hγ hT hM) (fgm_transpose hT) x x
  refine ⟨h.1, fun j => (h.2.1 j).trans ?_, h.2.2.trans ?_⟩
  · simp only [Matrix.add_mul, Matrix.add_apply]
    rw [fg_diag_symm (T p) (NT j) hs]
    ring
  · simp only [Matrix.add_mul, Matrix.add_apply, Matrix.sum_mul, Matrix.sum_apply,
      Finset.sum_add_distrib]
    rw [fg_diag_symm (T p) DT hs]
    simp only [fun j => fg_diag_symm (T p) (NT j) (hNs j) x]
    ring

/-- `N_j` is symmetric. -/
private theorem fg_N_symm (U : Matrix (Site l) (Fin n) ℝ) (d : RespData l) (z : Site l → ℂ) :
    (frameN U d z)ᵀ = frameN U d z := by
  rw [frameN, transpose_neg, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- The jet of `q_x = ((GU)B⁻¹(GU)ᵀ)_xx`: after multiplication by `βy_x` its noise is `N_x` and its
drift is `D'_x` of (30.4) [low:E:4]. -/
private theorem fg_q (U : Matrix (Site l) (Fin n) ℝ) (hH : RealSym H0) (hγ : 0 < γ) {κ₀ : ℝ}
    (hκ : 0 < κ₀) (lam : ℝ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (x : Site l) :
    ∃ (m : Site l → ℂ) (g : ℂ), frameGen_jet γ p
        (fun q => ((stateData' H0 E γ q).G * (U.map fun t => (t : ℂ)) *
          frameBi κ₀ lam U (stateData' H0 E γ q) *
            ((stateData' H0 E γ q).G * U.map fun t => (t : ℂ))ᵀ) x x) m g ∧
      (∀ j, frameNx κ₀ lam U (stateData' H0 E γ p) j x =
        (((stateData' H0 E γ p).β * (stateData' H0 E γ p).y x : ℝ) : ℂ) * m j) ∧
      frameDx κ₀ lam U (stateData' H0 E γ p) x =
        (((stateData' H0 E γ p).β * (stateData' H0 E γ p).y x : ℝ) : ℂ) * g := by
  obtain ⟨hβ, hy, hGs⟩ := fg_pos hH hγ hp
  obtain ⟨-, hpos, hBi⟩ := fg_Bi U hH hγ hκ lam hp
  have hT := fgm_mul_const hγ (fg_G hH hγ hp) (U.map fun t => (t : ℂ))
  have hs : (frameBi κ₀ lam U (stateData' H0 E γ p))ᵀ = frameBi κ₀ lam U (stateData' H0 E γ p) := by
    have h1 : (frameB κ₀ lam U (stateData' H0 E γ p))ᵀ = frameB κ₀ lam U (stateData' H0 E γ p) := by
      have := hpos.self_of_nhds.isHermitian
      rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [frameBi, ← transpose_map, transpose_nonsing_inv, h1]
  have hNs : ∀ j, (-(frameBi κ₀ lam U (stateData' H0 E γ p) *
        (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map (fun t => (t : ℂ)) *
        frameBi κ₀ lam U (stateData' H0 E γ p)))ᵀ = -(frameBi κ₀ lam U (stateData' H0 E γ p) *
        (frameN U (stateData' H0 E γ p) ((stateData' H0 E γ p).ξ j)).map (fun t => (t : ℂ)) *
        frameBi κ₀ lam U (stateData' H0 E γ p)) := fun j => by
    rw [transpose_neg, transpose_mul, transpose_mul, hs, ← transpose_map, fg_N_symm,
      Matrix.mul_assoc]
  refine ⟨_, _, fg_quad hγ hT hBi hs hNs x, fun j => ?_, ?_⟩
  all_goals
    set d := stateData' H0 E γ p
    set Bi := frameBi κ₀ lam U d
    set Uc : Matrix (Site l) (Fin n) ℂ := U.map fun t => (t : ℂ) with hUc
    have hX : frameX U d = Rmat d * (d.G * Uc) := by rw [frameX, Matrix.mul_assoc]
    have hL : ∀ j, -(d.C * diagonal (d.ξ j) * frameX U d) =
        Rmat d * (-(d.G * (Rmat d * diagonal (d.ξ j) * Rmat d) * d.G) * Uc) := fun j => by
      rw [hX, fg_C_eq d hβ.le, Matrix.neg_mul, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    have hV : d.C * d.Vc * frameX U d =
        Rmat d * (d.G * (Rmat d * d.Vc * Rmat d) * d.G * Uc) := by
      rw [hX, fg_C_eq d hβ.le]
      simp only [Matrix.mul_assoc]
  · rw [frameNx, hL, hX, Matrix.sub_apply, Matrix.smul_apply, fg_diag_scale d hβ.le hy,
      fg_diag_scale d hβ.le hy, Matrix.mul_neg, Matrix.neg_mul _ (d.G * Uc)ᵀ, Matrix.neg_apply,
      smul_eq_mul]
    ring
  · simp only [frameDx]
    simp only [hL]
    rw [hV, hX]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      fg_diag_scale d hβ.le hy, smul_eq_mul, ← Finset.mul_sum]
    simp only [Matrix.mul_neg, Matrix.neg_mul _ (d.G * Uc)ᵀ, Matrix.neg_apply,
      Finset.sum_neg_distrib]
    ring

/-- The jet of `F = e^{−s}∑_x|q_x|²`. -/
private theorem fg_F (U : Matrix (Site l) (Fin n) ℝ) (hH : RealSym H0) (hγ : 0 < γ) {κ₀ : ℝ}
    (hκ : 0 < κ₀) (lam : ℝ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    frameGen_jet γ p (fun q => ((frameF κ₀ lam U (stateData' H0 E γ q) : ℝ) : ℂ))
      (fun j => ((2 * ∑ x, (star (frameu κ₀ lam U (stateData' H0 E γ p) x) *
        frameNx κ₀ lam U (stateData' H0 E γ p) j x).re / (stateData' H0 E γ p).mass x : ℝ) : ℂ))
      ((-frameF κ₀ lam U (stateData' H0 E γ p) +
          2 * (∑ x, (star (frameu κ₀ lam U (stateData' H0 E γ p) x) *
            frameDx κ₀ lam U (stateData' H0 E γ p) x).re / (stateData' H0 E γ p).mass x) +
          ∑ j, ∑ x, ‖frameNx κ₀ lam U (stateData' H0 E γ p) j x‖ ^ 2 /
            (stateData' H0 E γ p).mass x : ℝ) : ℂ) := by
  choose m g hJ hN hD using fg_q U hH hγ hκ lam hp
  set w : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q =>
    ((stateData' H0 E γ q).G * (U.map fun t => (t : ℂ)) *
      frameBi κ₀ lam U (stateData' H0 E γ q) *
        ((stateData' H0 E γ q).G * U.map fun t => (t : ℂ))ᵀ) x x with hw
  have hdom : ∀ᶠ q in 𝓝 p, q ∈ rootDomain' H0 E γ :=
    ((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp
  have hu : ∀ q ∈ rootDomain' H0 E γ, ∀ x, frameu κ₀ lam U (stateData' H0 E γ q) x =
      (((stateData' H0 E γ q).β * (stateData' H0 E γ q).y x : ℝ) : ℂ) * w x q := fun q hq x => by
    obtain ⟨hβ, hy, -⟩ := fg_pos hH hγ hq
    rw [frameu, frameX, Matrix.mul_assoc (Rmat _), fg_diag_scale _ hβ.le hy]
  -- `(βy_x)²/c_x = 𝔪β = e^{−s}`
  have hr : ∀ q ∈ rootDomain' H0 E γ, ∀ x, ∀ t : ℝ,
      ((stateData' H0 E γ q).β * (stateData' H0 E γ q).y x) ^ 2 * t /
        (stateData' H0 E γ q).mass x = Real.exp (-q.2) * t := fun q hq x t => by
    obtain ⟨hβ, hy, -⟩ := fg_pos hH hγ hq
    have hy' := (hy x).ne'
    have hb : (stateData' H0 E γ q).β = γ * Real.exp (-q.2) := rfl
    have hm : (stateData' H0 E γ q).m = 1 / γ := rfl
    have he := (Real.exp_pos (-q.2)).ne'
    rw [RespData.mass, RespData.h, hm, hb]
    field_simp
  have hsq : ∀ (r : ℝ) (z : ℂ), ‖((r : ℝ) : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := fun r z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hre : ∀ (r : ℝ) (z z' : ℂ), (star (((r : ℝ) : ℂ) * z) * (((r : ℝ) : ℂ) * z')).re =
      r ^ 2 * (star z * z').re := fun r z z' => by
    have : star (((r : ℝ) : ℂ) * z) * (((r : ℝ) : ℂ) * z') = ((r ^ 2 : ℝ) : ℂ) * (star z * z') := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [this, Complex.re_ofReal_mul]
  have hFq : ∀ q ∈ rootDomain' H0 E γ, frameF κ₀ lam U (stateData' H0 E γ q) =
      Real.exp (-q.2) * ∑ x, ‖w x q‖ ^ 2 := fun q hq => by
    rw [frameF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hu q hq x, hsq, hr q hq]
  have hE : frameGen_jet γ p (fun q => ((Real.exp (-q.2) : ℝ) : ℂ)) (fun _ => 0)
      (((Real.exp (-p.2) * -1 : ℝ)) : ℂ) :=
    fg_sfun (f := fun s => ((Real.exp (-s) : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_neg)).contDiffAt
      (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).ofReal_comp)
  have h := fg_congr (G := fun q => ((frameF κ₀ lam U (stateData' H0 E γ q) : ℝ) : ℂ))
    (fg_mul hγ hE (fg_sum Finset.univ fun x => fg_normSq hγ (hJ x)))
    (hdom.mono fun q hq => by
      beta_reduce
      rw [hFq q hq]
      push_cast
      rfl)
  refine ⟨h.1, fun j => (h.2.1 j).trans ?_, h.2.2.trans ?_⟩
  · simp only [hu p hp, hN, hre, hr p hp]
    rw [zero_mul, zero_add, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    congr 1
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · simp only [hu p hp, hN, hD, hre, hsq, hr p hp, hFq p hp]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset (Site l)))]
    simp only [← Finset.mul_sum]
    ring

end FFun

/-- (30.3) [low:E:3], (30.4) [low:E:4] as exact identities for the generator and the bracket of
`log det B` and `F` at a state of the root domain. -/
def FrameGenStmt : Prop :=
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ₀ lam : ℝ)
    (Z : Site l → ℝ) (U : Matrix (Site l) (Fin n) ℝ),
    RealSym H0 → 0 < γ → (Z, s) ∈ rootDomain' H0 E γ → 0 < κ₀ →
    let d := stateData' H0 E γ (Z, s)
    genAt H0 E γ (frameLog κ₀ lam U) Z s =
        ((frameB κ₀ lam U d)⁻¹ * frameDr κ₀ lam U d).trace - frameQV κ₀ lam U d / 2 ∧
      bracketAt H0 E γ (frameLog κ₀ lam U) Z s =
        ∑ j, ((frameB κ₀ lam U d)⁻¹ * frameN U d (d.ξ j)).trace ^ 2 ∧
      genAt H0 E γ (frameF κ₀ lam U) Z s =
        -frameF κ₀ lam U d +
          2 * (∑ x, (star (frameu κ₀ lam U d x) * frameDx κ₀ lam U d x).re / d.mass x) +
          ∑ j, ∑ x, ‖frameNx κ₀ lam U d j x‖ ^ 2 / d.mass x ∧
      bracketAt H0 E γ (frameF κ₀ lam U) Z s =
        ∑ j, (2 * ∑ x, (star (frameu κ₀ lam U d x) * frameNx κ₀ lam U d j x).re / d.mass x) ^ 2

/-- The generators (30.3) [low:E:3] and (30.4) [low:E:4]. -/
theorem frame_gen : FrameGenStmt := by
  intro l _ n H0 E γ s κ₀ lam Z U hH hγ hp hκ d
  have h1 := fg_bridge hH hγ hp (frameLog κ₀ lam U) (fg_log U hH hγ hκ lam hp)
  have h2 := fg_bridge hH hγ hp (frameF κ₀ lam U) (fg_F U hH hγ hκ lam hp)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end Anderson2D.Resp
