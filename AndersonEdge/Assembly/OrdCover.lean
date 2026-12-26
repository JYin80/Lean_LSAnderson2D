module

public import AndersonEdge.Assembly.OrdLists
public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Common.FailJoint
public import AndersonEdge.Common.CoverAt
public import AndersonEdge.Density.Past
public import AndersonEdge.Restoration.Rates

/-!
# A failed part at an ordinary level

§43.4 [sub:joint-4]: the finite cover (25.8) [eq:G102] of the failures of one part on a section of
the native field, at every ordinary level of the path.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- Two histories on one section of the level `r`, §43.4 [sub:joint-4]: the same past at the node
`ka`, and native fields that differ by at most `2h²e^{−7θτ_r/16}`. -/
structure AsmPath.SameSection (Q : AsmPath l kt n Ωs) (H : HostPar) (θ : ℝ) (ka r : ℕ)
    (ω₀ ω : GridSpace (Site l) n Ωs) : Prop where
  /-- The same past. -/
  past : ∀ G, MeasurableSet[gridPast ka] G → (ω ∈ G ↔ ω₀ ∈ G)
  /-- The difference of the fields. -/
  near : ∀ x, |nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ x -
    nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω x| ≤ 2 * H.h ^ 2 * Real.exp (-(7 * θ * Q.τ r / 16))

/-- What a vector `ξ₀` of the cover gives for the failure of the part `S`, (25.8) [eq:G102] and
after it: with `w = G⁰ξ₀` at the base `ω₀` a list near `S` of the rule on which `w` is near its
means on the cells and these are not small, and `‖R⁰G⁰(ξ₀ + (Z⁰ − Z)1_D w)‖ ≤ e^{−3θτ_r/4}`. -/
def AsmPath.Candidate (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (𝒟 : OrdData)
    (cl : ℝ) (r : ℕ) (S : Finset (TileIndex kt kt)) (ω₀ ω : GridSpace (Site l) n Ωs)
    (ξ₀ : Site l → ℂ) : Prop :=
  let d := Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀
  let D := freezeReg H.h (Q.τ r) (tileReg Q.Fa S)
  let cell : Site l → Option ℕ := fun y => some (𝒟.cell H l r y)
  let w := d.G *ᵥ ξ₀
  ∃ c ∈ 𝒟.net H l r, (∃ s ∈ tileReg Q.Fa S, H.h * torusDist c s ≤ 1 / 2) ∧
    ∃ L : Fin ⌊cl * (ordScale H.u r + 1)⌋₊ → Finset (Site l),
      IsList H.h H.u 1 1 (𝒟.sets H l r) c L ∧ (∀ i, L i ⊆ D) ∧
      H.h ^ 2 * ∑ x ∈ Finset.univ.biUnion L, ‖w x - cellMean cell w x‖ ^ 2 ≤
        Real.exp (-(K.θ * Q.τ r / 100)) ∧
      (∀ i, H.h ^ 2 * (Nat.card {x // x ∈ L i ∧
          ‖cellMean cell w x‖ < Real.exp (-(K.θ * Q.τ r / 50000))} : ℝ) ≤
        Real.exp (-(K.θ * Q.τ r / 3))) ∧
      Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x => ξ₀ x + if x ∈ D then
        ((nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ x -
          nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω x : ℝ) : ℂ) * w x else 0)) ≤
        Real.exp (-(3 * K.θ * Q.τ r / 4))

/-- **The cover of the failures of one part**, (25.8) [eq:G102] at every ordinary level: at a base
`ω₀` in the guard finitely many vectors, at most `e^{δτ²/log(2 + τ)}` with `δ` a function of the
constants of the path, such that for every history of the same section in the guard at which the
part `S` fails, and whose field differs from that of the base only within the scaled distance `4τ`
of `S` or far from it, one of them is a candidate. -/
def CoverClaim (𝒟 : ℝ → OrdData) (cl cρ Cf : ℝ → ℝ) (Cc : ℝ) (δ : StageConst → ℝ) : PathClaim :=
  @fun _ _ K H _ _ l _ _ _ _ _ _ Q =>
  (𝒟 K.θ).In K.θ (cl K.θ) (cρ K.θ) (Cf K.θ) K.rule H l → ∀ ka, Q.MidNodes H K.θ ka →
    ∀ r, 1 ≤ r → r ≤ numOrd → ∀ ω₀ ∈ Q.Reach K H (r + 1), Q.NatAt H (𝒟 K.θ) K.θ Cc (ka r) r ω₀ →
    ∀ S, Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω₀) r S →
      S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω₀) r) (Q.out K H ω₀ (r - 1)) →
    ∃ 𝒳 : Finset (Site l → ℂ),
      (𝒳.card : ℝ) ≤ Real.exp (δ K * (schedLevels H.u Q.τ).cost r) ∧
      ∀ ω ∈ Q.Reach K H (r + 1), Q.NatAt H (𝒟 K.θ) K.θ Cc (ka r) r ω →
        Q.SameSection H K.θ (ka r) r ω₀ ω → ω ∈ Q.Fail K H r S →
        (∀ x ∉ freezeReg H.h (Q.τ r) (tileReg Q.Fa S),
          nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ x ≠
            nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω x →
          ∀ s ∈ tileReg Q.Fa S, Real.exp (4 * Q.τ r) ≤ H.h * torusDist x s) →
        ∃ ξ₀ ∈ 𝒳, Q.Candidate K H (𝒟 K.θ) (cl K.θ) r S ω₀ ω ξ₀

/-! ### A positive solution -/

section Solution

variable {l : ℕ} [NeZero l]

/-- The Euclidean norm of a vector on the sites, §25.5 [sub:common-path-5]. -/
private theorem ordCover_lp (v : Site l → ℂ) : Real.sqrt (l2sq v) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- At a positive solution the resolvent is invertible and symmetric, the Ward identity holds column
by column, and `RGR` is a contraction, `R = diag √(βy)`, §25.5 [sub:common-path-5]. -/
private theorem ordCover_state {d : RespData l} (hd : SrcRoot d) :
    IsUnit d.G.det ∧ (∀ x z, d.G x z = d.G z x) ∧
      (∀ x, ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 = d.y x) ∧
      ∀ v, l2sq ((Rmat d * d.G * Rmat d) *ᵥ v) ≤ l2sq v := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = (realL d).map Complex.ofReal - Complex.I • 1 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hsq : ∀ x, (Real.sqrt (d.y x) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCu : IsUnit d.C.det := by
    by_contra h
    rw [nonsing_inv_apply_not_isUnit _ h, hM] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp at this
  have hCM : d.C * M = 1 := by rw [← hC]; exact mul_nonsing_inv _ hCu
  have hMC : M * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hCu
  have hR : ∀ x, Rmat d x x = ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) := fun x => by
    rw [Rmat, diagonal_apply_eq]
  have hCR : d.C = Rmat d * d.G * Rmat d := by
    ext a b
    have h2 : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [Rmat, mul_diagonal, diagonal_mul]
    simp only [RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * h2
  have hMs : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hCs : d.Cᵀ = d.C := by
    have h1 : M⁻¹ = d.C := Matrix.inv_eq_left_inv hCM
    rw [← h1, transpose_nonsing_inv, hMs]
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    have h1 := congrFun (congrFun hCs z) x
    simp only [transpose_apply, RespData.C, of_apply] at h1
    have h2 : (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y z) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') (hsq x)) (hsq z)
    exact mul_left_cancel₀ h2 (by linear_combination h1)
  have hGu : IsUnit d.G.det := by
    rw [hCR, det_mul, det_mul] at hCu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hCu)
  have hward : ∀ v, l2sq v = (star (M *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hLH : ((realL d).map Complex.ofReal).IsHermitian := by
      refine IsHermitian.ext fun x z => ?_
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hL.apply]
    have e2 : (star (((realL d).map Complex.ofReal) *ᵥ v) ⬝ᵥ v).im = 0 := by
      have h := hLH.im_star_dotProduct_mulVec_self v
      rw [star_mulVec, hLH.eq, ← dotProduct_mulVec]
      exact h
    have e3 : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul, sub_dotProduct,
      smul_dotProduct, e3, Complex.sub_im, e2, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  have hcontr : ∀ v, l2sq (d.C *ᵥ v) ≤ l2sq v := fun w => by
    have h0 : ∀ f : Site l → ℂ, 0 ≤ l2sq f := fun f => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : l2sq (d.C *ᵥ w) = (star w ⬝ᵥ (d.C *ᵥ w)).im := by
      rw [hward, mulVec_mulVec, hMC, one_mulVec]
    have h2 : l2sq (d.C *ᵥ w) ≤ Real.sqrt (l2sq w) * Real.sqrt (l2sq (d.C *ᵥ w)) := by
      refine h1.trans_le ((Complex.im_le_norm _).trans ((norm_sum_le _ _).trans ?_))
      have h3 : ∀ x, ‖star w x * (d.C *ᵥ w) x‖ = ‖w x‖ * ‖(d.C *ᵥ w) x‖ := fun x => by
        rw [norm_mul, Pi.star_apply, norm_star]
      rw [Finset.sum_congr rfl fun x _ => h3 x]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h4 : Real.sqrt (l2sq (d.C *ᵥ w)) ≤ Real.sqrt (l2sq w) := by
      rcases (Real.sqrt_nonneg (l2sq (d.C *ᵥ w))).eq_or_lt with h5 | h5
      · rw [← h5]; exact Real.sqrt_nonneg _
      · refine le_of_mul_le_mul_right ?_ h5
        rw [Real.mul_self_sqrt (h0 _)]
        exact h2
    exact (Real.sqrt_le_sqrt_iff (h0 _)).1 h4
  refine ⟨hGu, hGs, fun x => ?_, fun v => hCR ▸ hcontr v⟩
  have h1 : M *ᵥ (d.C *ᵥ Pi.single x 1) = Pi.single x 1 := by
    rw [mulVec_mulVec, hMC, one_mulVec]
  have h2 := hward (d.C *ᵥ Pi.single x 1)
  rw [h1, ← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h2
  have h3 : ∀ z, ‖d.C.col x z‖ ^ 2 = d.β * d.y x * (d.β * d.y z * ‖d.G z x‖ ^ 2) := fun z => by
    have e : d.C.col x z =
        (d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * d.G z x * (Real.sqrt (d.y x) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy x).le]
    ring
  have h4 : (d.C.col x x).im = d.β * d.y x * d.y x := by
    have e : d.C.col x x =
        (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) := rfl
    have e' : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have e'' : (d.G x x).im = d.y x := by rw [← hν x]; rfl
    rw [e, show (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) =
        ((d.β * d.y x : ℝ) : ℂ) * d.G x x by push_cast; rw [← e']; ring,
      Complex.im_ofReal_mul, e'']
  have h5 : l2sq (d.C.col x) = d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 := by
    unfold l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => h3 z
  rw [h5, h4] at h2
  exact mul_left_cancel₀ (mul_pos hβ (hy x)).ne' h2

/-- The caps on the field, `|ν| ≤ e^{αt}` and `e^{−αt} ≤ y ≤ e^{αt}`, §25.5 [sub:common-path-5]. -/
private theorem ordCover_cap {d : RespData l} {α t : ℝ} (hd : SrcRoot d)
    (hc : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) (x : Site l) :
    ‖d.ν x‖ ≤ Real.exp (α * t) ∧ d.y x ≤ Real.exp (α * t) ∧ Real.exp (-(α * t)) ≤ d.y x := by
  have hy : 0 < d.y x := hd.2.2.1 x
  have h1 := hc x x
  have h2 : 0 ≤ 1 / d.y x := (one_div_pos.2 hy).le
  have h3 : ‖d.ν x‖ ≤ Real.exp (α * t) := by rw [hd.2.2.2.1 x]; linarith
  refine ⟨h3, (Complex.im_le_norm _).trans h3, ?_⟩
  have h4 : 1 / d.y x ≤ Real.exp (α * t) := by linarith [norm_nonneg (d.G x x)]
  rw [one_div] at h4
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hy h4

/-- One exponential term against a target, with a margin that absorbs a power of `u`,
(25.8) [eq:G102]. -/
private theorem ordCover_piece {c X Y s P : ℝ} (hP : 4 * P ^ 2 ≤ Real.exp (s / 50) / 25)
    (hc : c ≤ 4 * P ^ 2) (h : X + s / 50 ≤ Y) : c * Real.exp X ≤ Real.exp Y / 25 := by
  refine (mul_le_mul_of_nonneg_right (hc.trans hP) (Real.exp_pos _).le).trans ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
  linarith

/-- The sizes of `u` and `t` that the first part of (25.8) [eq:G102] uses at `t ≥ u^{e₀}`: with
`n = ⌈1/e₀⌉` one has `u ≤ t^n`, and every power of `u` and the number of sites are absorbed by
exponentials in `t`. -/
private theorem ordCover_diffLarge (e₀ θ K : ℝ) (he : 0 < e₀) (hθ : 0 < θ) (hK : 0 ≤ K) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u t : ℝ, u₀ ≤ u → u ^ e₀ ≤ t →
      2 ≤ t ∧ 100 * (u ^ K) ^ 2 ≤ Real.exp (θ * t / 50) ∧ 200 ≤ Real.exp t ∧
        28 * u + 50 * t + 10 ≤ Real.exp (11 * t / 4) / 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈1 / e₀⌉₊ := ⟨_, rfl⟩
  have hne : 1 ≤ e₀ * n := by
    have h1 : 1 / e₀ ≤ n := hn ▸ Nat.le_ceil _
    rwa [div_le_iff₀' he] at h1
  have hn0 : n ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hne
    linarith
  have hKn : 0 ≤ K * n := mul_nonneg hK (Nat.cast_nonneg _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = θ / (200 * (K * n + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ div_pos hθ (by positivity)
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).eventually_lt_const
      (show (0 : ℝ) < 1 / 200 by norm_num)).and ((Real.isLittleO_log_id_atTop.bound hc0).and
        ((Filter.eventually_ge_atTop (6 : ℝ)).and
          (Filter.eventually_ge_atTop (100 * Real.log 100 / θ)))))
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop he).eventually_ge_atTop T0).and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u t hu ht => ?_⟩
  obtain ⟨hue, hu2⟩ := hu₁ u ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨h1, h2, ht6, h3⟩ := hT0 t (hue.trans ht)
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have huQ : u ≤ t ^ n := by
    have h4 : u ^ (1 : ℝ) ≤ u ^ (e₀ * n) := Real.rpow_le_rpow_of_exponent_le hu1 hne
    rw [Real.rpow_one, Real.rpow_mul_natCast hu0.le] at h4
    exact h4.trans (pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) ht n)
  have htQ : t ≤ t ^ n := le_self_pow₀ ht1 hn0
  have hQ1 : 1 ≤ t ^ n := one_le_pow₀ ht1
  have hQe : 200 * t ^ n ≤ Real.exp t := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h1
    linarith
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · have hlt : Real.log t ≤ c * t := by
      rwa [id_eq, Real.norm_of_nonneg (Real.log_nonneg ht1), Real.norm_of_nonneg ht0.le] at h2
    have hlu : Real.log u ≤ n * (c * t) := by
      refine (Real.log_le_log hu0 huQ).trans ?_
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)
    have h5 : 2 * K * Real.log u ≤ θ * t / 100 := by
      have h6 : (K * n) * c ≤ θ / 200 := by
        rw [hc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc 2 * K * Real.log u ≤ 2 * K * (n * (c * t)) :=
            mul_le_mul_of_nonneg_left hlu (by positivity)
        _ = 2 * ((K * n) * c) * t := by ring
        _ ≤ 2 * (θ / 200) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 zero_le_two) ht0.le
        _ = θ * t / 100 := by ring
    have h7 : Real.log 100 ≤ θ * t / 100 := by
      rw [div_le_iff₀ hθ] at h3
      linarith
    have e : 100 * (u ^ K) ^ 2 = Real.exp (Real.log 100 + 2 * K * Real.log u) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hu0,
        ← Real.exp_natCast_mul]
      push_cast; ring_nf
    rw [e]
    exact Real.exp_le_exp.2 (by linarith)
  · have h4 : Real.exp (11 * t / 4) = Real.exp t * Real.exp (7 * t / 4) := by
      rw [← Real.exp_add]; ring_nf
    have h5 : 2 ≤ Real.exp (7 * t / 4) := by linarith [Real.add_one_le_exp (7 * t / 4)]
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos t).le
    rw [h4]
    linarith

/-- The first part of (25.8) [eq:G102] before the net, at every time `t ≥ u^{e₀}`: on the region
`D` of the component `|W − G⁰ξ| ≤ e^{−2θt/5}`, and `‖R⁰G⁰(ξ + [(Z⁰ − Z)1_D]G⁰ξ)‖ ≤ e^{−4θt/5}`. -/
private theorem ordCover_outputs (e₀ θ Cd : ℝ) (he : 0 < e₀) (hθ : 0 < θ ∧ θ ≤ 1 / 1000) : ∃ u₀ :
    ℝ, 1 < u₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h t α μ : ℝ) (H Δ : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (Z Z' : Site l → ℝ) (d d' : RespData l) (F D : Finset (Site l)) (j : Site l)
      (W ξ : Site l → ℂ), u₀ ≤ u → 0 < h → h ≤ 1 → u ^ e₀ ≤ t → 0 < α → α ≤ θ / 1000 → SrcRoot d →
          SrcRoot d' →
      d.β = h ^ 2 * Real.exp (-t) / u → d'.β = d.β →
      d.G = (fieldPencil (respHam' H Z) E d.β d.ν)⁻¹ →
      d'.G = (fieldPencil (respHam' H Z') E d'.β d'.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) →
      (∀ x z, ‖d'.G x z‖ + 1 / d'.y x ≤ Real.exp (α * t)) →
      FailCol d Δ F θ (5 * α * t) h t j μ W ξ → h ^ 2 * (D.card : ℝ) ≤ u ^ Cd →
      (∀ x, |Z' x - Z x| ≤ 2 * h ^ 2 * Real.exp (-(7 * θ * t / 16))) →
      (∑ z, ‖if z ∈ D then 0 else ((Z' z - Z z : ℝ) : ℂ) * W z‖ ≤ Real.exp (-(40 * t))) →
      (∀ x ∈ D, ‖W x - (d'.G *ᵥ ξ) x‖ ≤ Real.exp (-(2 * θ * t / 5))) ∧
      Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ fun x =>
        ξ x + if x ∈ D then ((Z' x - Z x : ℝ) : ℂ) * (d'.G *ᵥ ξ) x else 0)) ≤
          Real.exp (-(4 * θ * t / 5)) := by
  obtain ⟨u₀, hu₀, hbig⟩ := ordCover_diffLarge e₀ θ (max Cd 0) he hθ.1 (le_max_right _ _)
  refine ⟨u₀, hu₀, ?_⟩
  intro l _ u h t α μ H Δ E Z Z' d d' F D j W ξ hu hh0 hh1 ht hα0 hα hd hd' _ hβ' hr hr'
    hc hc' hfail hD hZ hfar
  obtain ⟨ht2, hQ, -, -⟩ := hbig u t hu ht
  have ht0 : 0 < t := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = u ^ (max Cd 0) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_rpow hu1 (le_max_right _ _)
  have hDP : h ^ 2 * (D.card : ℝ) ≤ P :=
    hD.trans (hP ▸ Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _))
  obtain ⟨a, ha⟩ : ∃ a, a = α * t := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = θ * t := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ mul_pos hα0 ht0
  have has : a ≤ s / 1000 := by
    rw [ha, hs, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hα ht0.le
  have hst : s ≤ t / 1000 := by
    have := mul_le_mul_of_nonneg_right hθ.2 ht0.le
    rw [hs]; linarith
  have hs0 : 0 < s := hs ▸ mul_pos hθ.1 ht0
  have hP2 : 4 * P ^ 2 ≤ Real.exp (s / 50) / 25 := by
    rw [hs, hP]
    linarith
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP1 two_ne_zero
  have h1P : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hβ0 : 0 < d.β := hd.2.1
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hy' : ∀ x, 0 < d'.y x := hd'.2.2.1
  have hcap := ordCover_cap hd hc
  have hcap' := ordCover_cap hd' hc'
  rw [← ha] at hcap hcap'
  have hG' : ∀ x z, ‖d'.G x z‖ ≤ Real.exp a := fun x z => by
    have h1 := hc' x z
    have h2 : 0 ≤ 1 / d'.y x := (one_div_pos.2 (hy' x)).le
    rw [ha]; linarith
  obtain ⟨-, hGs', hward', hcontr'⟩ := ordCover_state hd'
  rw [hβ'] at hward'
  obtain ⟨δ, hδ⟩ : ∃ δ : Site l → ℂ, δ = fun x => ((Z' x - Z x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hδn : ∀ x, ‖δ x‖ ≤ 2 * h ^ 2 * Real.exp (-(7 * s / 16)) := fun x => by
    have e : -(7 * s / 16) = -(7 * θ * t / 16) := by rw [hs]; ring
    rw [hδ, e, Complex.norm_real, Real.norm_eq_abs]
    exact hZ x
  have hδ2 : ∀ x, ‖δ x‖ ≤ 2 := fun x => by
    refine (hδn x).trans ?_
    have h1 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
    have h2 : Real.exp (-(7 * s / 16)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    linarith
  obtain ⟨b, hb⟩ : ∃ b : Site l → ℂ,
      b = fun x => (d.β : ℂ) * (d'.ν x - d.ν x) * W x := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : Site l → ℂ, g = fun x => if x ∈ D then δ x * W x else 0 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ g : Site l → ℂ, g = fun x => if x ∈ D then 0 else δ x * W x := ⟨_, rfl⟩
  have hdec : W = d'.G *ᵥ ξ + d'.G *ᵥ g1 + d'.G *ᵥ f - d'.G *ᵥ b := by
    have h1 := diff_equation hd hd' hβ' hr hr' hfail.eq
    have h2 : (fun x => ξ x + ((Z' x - Z x : ℝ) : ℂ) * W x -
        (d.β : ℂ) * (d'.ν x - d.ν x) * W x) = ξ + g1 + f - b := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, hg1, hf, hb, hδ]
      split_ifs <;> ring
    rw [h2, mulVec_sub, mulVec_add, mulVec_add] at h1
    exact h1
  have hWa : ∀ x, ‖W x‖ ≤ Real.exp (5 * a) := fun x => by
    have e : Real.exp (5 * a) = Real.exp (5 * α * t) := by rw [ha]; ring_nf
    rw [e]; exact hfail.size.1 x
  -- the change of the potential off the region
  have hτ : ∑ z, ‖f z‖ ≤ Real.exp (-(40 * t)) := by
    rw [hf, hδ]
    exact hfar
  -- the sup norm of the image of a source
  have hsup : ∀ (g : Site l → ℂ) x, ‖(d'.G *ᵥ g) x‖ ≤ Real.exp a * ∑ z, ‖g z‖ := fun g x => by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hG' x z) (norm_nonneg _)
  -- the sum over the region
  have hsumD : ∀ (g : Site l → ℂ) (B : ℝ), 0 ≤ B → (∀ x ∈ D, ‖g x‖ ≤ B) →
      ∑ x, ‖if x ∈ D then δ x * g x else 0‖ ≤ 2 * P * Real.exp (-(7 * s / 16)) * B := by
    intro g B hB hg
    have h1 : ∀ x, ‖if x ∈ D then δ x * g x else 0‖ =
        if x ∈ D then ‖δ x * g x‖ else 0 := fun x => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∀ x ∈ D, ‖δ x * g x‖ ≤ 2 * h ^ 2 * Real.exp (-(7 * s / 16)) * B := fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hδn x) (hg x hx) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right hDP
      (show 0 ≤ 2 * Real.exp (-(7 * s / 16)) * B by positivity)
    linear_combination h3
  have hg1s : ∑ x, ‖g1 x‖ ≤ 2 * P * Real.exp (-(7 * s / 16)) * Real.exp (5 * a) := by
    rw [hg1]
    exact hsumD W _ (Real.exp_pos _).le fun x _ => hWa x
  -- the optical term
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ,
      v = fun z => b z / ((Real.sqrt (d.β * d'.y z) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsq' : ∀ z, 0 < Real.sqrt (d.β * d'.y z) := fun z => Real.sqrt_pos.2 (mul_pos hβ0 (hy' z))
  have hRv : Rmat d' *ᵥ v = b := by
    funext z
    rw [Rmat, mulVec_diagonal, hβ', hv]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hsq' z).ne')
  have hRn : ∀ (e : RespData l) (g : Site l → ℂ) z, ‖(Rmat e *ᵥ g) z‖ =
      Real.sqrt (e.β * e.y z) * ‖g z‖ := fun e g z => by
    rw [Rmat, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hRW : Real.sqrt (l2sq (Rmat d *ᵥ W)) ≤ Real.exp (5 * a - s) := by
    have e : Real.exp (5 * a - s) = Real.exp (-(θ * t) + 5 * α * t) := by rw [ha, hs]; ring_nf
    rw [e]; exact hfail.small
  have hscale : ∀ (p q : Site l → ℂ) (c : ℝ), 0 ≤ c → (∀ z, ‖p z‖ ≤ c * ‖q z‖) →
      Real.sqrt (l2sq p) ≤ c * Real.sqrt (l2sq q) := fun p q c hc0 hpq => by
    rw [Real.sqrt_le_left (mul_nonneg hc0 (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt (show 0 ≤ l2sq q from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    unfold l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpq z) 2
  have hvn : Real.sqrt (l2sq v) ≤ 2 * Real.exp (7 * a - s) := by
    have h1 : ∀ z, ‖v z‖ ≤ 2 * Real.exp (2 * a) * ‖(Rmat d *ᵥ W) z‖ := fun z => by
      have h2 := field_change hd hd' hβ' hc hc' z
      have e : Real.exp (2 * α * t) = Real.exp (2 * a) := by rw [ha]; ring_nf
      rw [e] at h2
      rw [hv, hb]
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_le_iff₀ (hsq' z), hRn]
      exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (le_of_eq (by ring))
    refine (hscale _ _ _ (by positivity) h1).trans ?_
    refine (mul_le_mul_of_nonneg_left hRW (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hsy : ∀ x, Real.sqrt (d'.y x) ≤ Real.exp (a / 2) := fun x => by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hcap' x).2.1
  have hBx : ∀ x, ‖(d'.G *ᵥ b) x‖ ≤ 2 * Real.exp (15 * a / 2 - s) := fun x => by
    have h1 : ‖(d'.G *ᵥ b) x‖ ≤
        ∑ z, (‖d'.G x z‖ * Real.sqrt (d.β * d'.y z)) * ‖v z‖ := by
      rw [← hRv]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
      rw [norm_mul, hRn, hβ', mul_assoc]
    have h2 : ∑ z, (‖d'.G x z‖ * Real.sqrt (d.β * d'.y z)) ^ 2 = d'.y x := by
      rw [← hward' x]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ0.le (hy' z).le), hGs' x z, mul_comm]
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    rw [h2]
    refine (mul_le_mul (hsy x) hvn (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- the first conclusion
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * P * Real.exp (6 * a - 7 * s / 16) + Real.exp (a - 40 * t) +
      2 * Real.exp (15 * a / 2 - s) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hfirst : ∀ x, ‖W x - (d'.G *ᵥ ξ) x‖ ≤ A := fun x => by
    have h1 : W x - (d'.G *ᵥ ξ) x = (d'.G *ᵥ g1) x + (d'.G *ᵥ f) x - (d'.G *ᵥ b) x := by
      have := congrFun hdec x
      simp only [Pi.add_apply, Pi.sub_apply] at this
      linear_combination this
    have h2 : ‖(d'.G *ᵥ g1) x‖ ≤ 2 * P * Real.exp (6 * a - 7 * s / 16) := by
      refine (hsup g1 x).trans ((mul_le_mul_of_nonneg_left hg1s (Real.exp_pos _).le).trans
        (le_of_eq ?_))
      have e : Real.exp (6 * a - 7 * s / 16) =
          Real.exp a * Real.exp (-(7 * s / 16)) * Real.exp (5 * a) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [e]; ring
    have h3 : ‖(d'.G *ᵥ f) x‖ ≤ Real.exp (a - 40 * t) := by
      refine (hsup f x).trans ((mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le).trans
        (le_of_eq ?_))
      rw [← Real.exp_add]; ring_nf
    rw [h1, hA]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h2 h3)) (hBx x))
  have hfirst' : A ≤ Real.exp (-(2 * s / 5)) := by
    have p1 := ordCover_piece (c := 2 * P) (X := 6 * a - 7 * s / 16) (Y := -(2 * s / 5)) hP2
      (by linarith) (by linarith)
    have p2 := ordCover_piece (c := 1) (X := a - 40 * t) (Y := -(2 * s / 5)) hP2
      (by linarith) (by linarith)
    have p3 := ordCover_piece (c := 2) (X := 15 * a / 2 - s) (Y := -(2 * s / 5)) hP2
      (by linarith) (by linarith)
    rw [hA]
    linarith [Real.exp_pos (-(2 * s / 5))]
  refine ⟨fun x _ => ?_, ?_⟩
  · have e : -(2 * θ * t / 5) = -(2 * s / 5) := by rw [hs]; ring
    rw [e]
    exact (hfirst x).trans hfirst'
  -- the second conclusion
  obtain ⟨g2, hg2⟩ : ∃ g : Site l → ℂ,
      g = fun x => if x ∈ D then δ x * (W x - (d'.G *ᵥ ξ) x) else 0 := ⟨_, rfl⟩
  have hη : (fun x => ξ x + if x ∈ D then ((Z' x - Z x : ℝ) : ℂ) * (d'.G *ᵥ ξ) x else 0) =
      ξ + g1 - g2 := by
    funext x
    have e : ((Z' x - Z x : ℝ) : ℂ) = δ x := by rw [hδ]
    simp only [Pi.add_apply, Pi.sub_apply, hg1, hg2, e]
    split_ifs <;> ring
  have hGη : d'.G *ᵥ (ξ + g1 - g2) = W - d'.G *ᵥ g2 - d'.G *ᵥ f + d'.G *ᵥ b := by
    rw [mulVec_sub, mulVec_add]
    conv_rhs => arg 1; arg 1; arg 1; rw [hdec]
    abel
  have hsplit : (Rmat d' * d'.G) *ᵥ (ξ + g1 - g2) =
      Rmat d' *ᵥ W - (Rmat d' * d'.G) *ᵥ g2 - (Rmat d' * d'.G) *ᵥ f +
        (Rmat d' * d'.G * Rmat d') *ᵥ v := by
    have e : (Rmat d' * d'.G) *ᵥ (ξ + g1 - g2) = Rmat d' *ᵥ (d'.G *ᵥ (ξ + g1 - g2)) :=
      (mulVec_mulVec _ _ _).symm
    rw [e, hGη, mulVec_add, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← hRv, mulVec_mulVec]
  have hcol : ∀ g : Site l → ℂ, Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ g)) ≤
      Real.exp (a / 2) * ∑ z, ‖g z‖ := fun g => by
    have h1 : WithLp.toLp 2 ((Rmat d' * d'.G) *ᵥ g) =
        ∑ z, g z • WithLp.toLp 2 ((Rmat d' * d'.G).col z) := by
      simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum]
      congr 1
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact mul_comm _ _
    have h2 : ∀ z, ‖WithLp.toLp 2 ((Rmat d' * d'.G).col z)‖ ≤ Real.exp (a / 2) := fun z => by
      have h3 : l2sq ((Rmat d' * d'.G).col z) = d'.y z := by
        rw [← hward' z]
        refine Finset.sum_congr rfl fun x _ => ?_
        have e : (Rmat d' * d'.G).col z x =
            ((Real.sqrt (d'.β * d'.y x) : ℝ) : ℂ) * d'.G x z := by
          rw [col_apply, Rmat, diagonal_mul]
        rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hβ', Real.sq_sqrt (mul_nonneg hβ0.le (hy' x).le)]
      rw [← ordCover_lp, h3]
      exact hsy z
    rw [ordCover_lp, h1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2 z) (norm_nonneg _)
  have T1 : Real.sqrt (l2sq (Rmat d' *ᵥ W)) ≤ Real.exp (6 * a - s) := by
    have h1 : ∀ z, ‖(Rmat d' *ᵥ W) z‖ ≤ Real.exp a * ‖(Rmat d *ᵥ W) z‖ := fun z => by
      rw [hRn, hRn, hβ', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.sqrt_le_left (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (mul_nonneg hβ0.le (hy z).le)]
      have h2 : d'.y z ≤ Real.exp a ^ 2 * d.y z := by
        refine (hcap' z).2.1.trans ?_
        have e : Real.exp a = Real.exp a ^ 2 * Real.exp (-a) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
        calc Real.exp a = Real.exp a ^ 2 * Real.exp (-a) := e
          _ ≤ Real.exp a ^ 2 * d.y z :=
            mul_le_mul_of_nonneg_left (hcap z).2.2 (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left h2 hβ0.le).trans (le_of_eq (by ring))
    refine (hscale _ _ _ (Real.exp_pos _).le h1).trans ?_
    refine (mul_le_mul_of_nonneg_left hRW (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; ring_nf
  have T2 : Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ g2)) ≤
      4 * P ^ 2 * Real.exp (13 * a / 2 - 7 * s / 8) +
      2 * P * Real.exp (3 * a / 2 - 40 * t - 7 * s / 16) +
      4 * P * Real.exp (8 * a - 23 * s / 16) := by
    have h1 : ∑ z, ‖g2 z‖ ≤ 2 * P * Real.exp (-(7 * s / 16)) * A := by
      rw [hg2]
      exact hsumD (fun x => W x - (d'.G *ᵥ ξ) x) A hA0 fun x _ => hfirst x
    refine (hcol g2).trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      (le_of_eq ?_))
    have e1 : Real.exp (13 * a / 2 - 7 * s / 8) =
        Real.exp (a / 2) * Real.exp (-(7 * s / 16)) * Real.exp (6 * a - 7 * s / 16) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (3 * a / 2 - 40 * t - 7 * s / 16) =
        Real.exp (a / 2) * Real.exp (-(7 * s / 16)) * Real.exp (a - 40 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (8 * a - 23 * s / 16) =
        Real.exp (a / 2) * Real.exp (-(7 * s / 16)) * Real.exp (15 * a / 2 - s) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1, e2, e3, hA]; ring
  have T3 : Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ f)) ≤ Real.exp (a / 2 - 40 * t) := by
    refine (hcol f).trans ((mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]; ring_nf
  have T4 : Real.sqrt (l2sq ((Rmat d' * d'.G * Rmat d') *ᵥ v)) ≤ 2 * Real.exp (7 * a - s) :=
    (Real.sqrt_le_sqrt (hcontr' v)).trans hvn
  have e : -(4 * θ * t / 5) = -(4 * s / 5) := by rw [hs]; ring
  have htri : ∀ p q r w : Site l → ℂ, Real.sqrt (l2sq (p - q - r + w)) ≤
      Real.sqrt (l2sq p) + Real.sqrt (l2sq q) + Real.sqrt (l2sq r) + Real.sqrt (l2sq w) :=
    fun p q r w => by
      simp only [ordCover_lp, WithLp.toLp_add, WithLp.toLp_sub]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [hη, hsplit, e]
  refine (htri _ _ _ _).trans ?_
  have q1 := ordCover_piece (c := 1) (X := 6 * a - s) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  have q2 := ordCover_piece (c := 4 * P ^ 2) (X := 13 * a / 2 - 7 * s / 8) (Y := -(4 * s / 5)) hP2
    le_rfl (by linarith)
  have q3 := ordCover_piece (c := 2 * P) (X := 3 * a / 2 - 40 * t - 7 * s / 16)
    (Y := -(4 * s / 5)) hP2 (by linarith) (by linarith)
  have q4 := ordCover_piece (c := 4 * P) (X := 8 * a - 23 * s / 16) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  have q5 := ordCover_piece (c := 1) (X := a / 2 - 40 * t) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  have q6 := ordCover_piece (c := 2) (X := 7 * a - s) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  linarith [Real.exp_pos (-(4 * s / 5))]

end Solution

/-! ### The far part of a column -/

/-- `∑_{n < N} (1 + n/ℓ)^{−2} ≤ 1 + ℓ`, and no term is the inverse of zero. -/
private lemma ordCover_line {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (N : ℕ) :
    (∀ n : ℕ, (1 + (n : ℝ) / ℓ) ^ 2 ≠ 0) ∧
      ∑ n ∈ Finset.range N, ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤ 1 + ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun n => by positivity, ?_⟩
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤
      1 + ℓ - ℓ ^ 2 / (ℓ + N) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      have : ℓ ^ 2 / (ℓ + ((0 : ℕ) : ℝ)) = ℓ := by
        rw [Nat.cast_zero, add_zero]
        field_simp
      rw [this]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a0 : 0 < ℓ + n := by positivity
      have e : ((1 + ((n + 1 : ℕ) : ℝ) / ℓ) ^ 2)⁻¹ = ℓ ^ 2 / (ℓ + n + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      have s : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) ≤ ℓ ^ 2 / (ℓ + n) := by
        have e2 : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) =
            ℓ ^ 2 * (ℓ + n + 2) / (ℓ + n + 1) ^ 2 := by
          field_simp
          ring
        rw [e2, div_le_div_iff₀ (by positivity) a0]
        nlinarith [sq_nonneg ℓ]
      have e3 : ℓ + ((n + 1 : ℕ) : ℝ) = ℓ + n + 1 := by
        push_cast
        ring
      rw [e, e3]
      linarith
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith
  | succ n =>
    refine (key n).trans (sub_le_self _ ?_)
    positivity

/-- The sum of `(1 + dist/ℓ)^{−2}` over a circle is at most `4ℓ`, and no term is the inverse of
zero. -/
private lemma ordCover_cycle {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : ZMod l) :
    (∀ t : ZMod l, (1 + (cyclicDist x t : ℝ) / ℓ) ^ 2 ≠ 0) ∧
      ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ ≤ 4 * ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun t => by positivity, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    exact inv_nonneg.2 (sq_nonneg _)
  have line : ∑ t : ZMod l, f t.val ≤ 1 + ℓ := by
    have h1 : ∑ t : ZMod l, f t.val = ∑ n ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), f n := by
      rw [Finset.sum_image fun a _ b _ h => ZMod.val_injective l h]
    have h2 : Finset.univ.image (ZMod.val : ZMod l → ℕ) ⊆ Finset.range l := fun n hn => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (ZMod.val_lt t)
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun n _ _ => f0 n).trans ?_
    rw [hf]
    exact (ordCover_line hℓ l).2
  have split : ∀ t : ZMod l, f (cyclicDist x t) ≤ f (x - t).val + f (t - x).val := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (f0 _)
    · exact le_add_of_nonneg_left (f0 _)
  have h2 := (Equiv.subLeft x).sum_comp fun t : ZMod l => f t.val
  have h3 := (Equiv.subRight x).sum_comp fun t : ZMod l => f t.val
  simp only [Equiv.subLeft_apply, Equiv.subRight_apply] at h2 h3
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun t _ => split t
  rw [Finset.sum_add_distrib, h2, h3] at h4
  have e : ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ = ∑ t, f (cyclicDist x t) := by
    rw [hf]
  rw [e]
  linarith

/-- The sum of `(1 + dist/ℓ)^{−4}` over the torus is at most `16ℓ²`, and no term is the inverse of
zero. -/
private lemma ordCover_torus {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : Site l) :
    (∀ z : Site l, (1 + (torusDist x z : ℝ) / ℓ) ^ 4 ≠ 0) ∧
      ∑ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤ 16 * ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun z => by positivity, ?_⟩
  have h1 : ∀ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist x.1 z.1 : ℝ) / ℓ) ^ 2)⁻¹ *
        ((1 + (cyclicDist x.2 z.2 : ℝ) / ℓ) ^ 2)⁻¹ := fun z => by
    have a1 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
    have a2 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
    have e : (1 + (torusDist x z : ℝ) / ℓ) ^ 4 =
        (1 + (torusDist x z : ℝ) / ℓ) ^ 2 * (1 + (torusDist x z : ℝ) / ℓ) ^ 2 := by ring
    rw [← mul_inv, e]
    refine inv_anti₀ (by positivity) (mul_le_mul
      (pow_le_pow_left₀ (by positivity) ?_ 2) (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by positivity) (by positivity))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a1 hℓ0.le)
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a2 hℓ0.le)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul (ordCover_cycle hℓ x.1).2 (ordCover_cycle hℓ x.2).2
    (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (sq_nonneg _)) (by linarith)).trans_eq (by ring)

/-- On a set of sites at scaled distance at least one the sum of the inverse fourth powers of the
scaled distance is bounded, for a mesh at most one, §25.5 [sub:common-path-5]. -/
private theorem ordCover_quart {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h ∧ h ≤ 1) (x : Site l)
    (P : Site l → Prop) [DecidablePred P] (hP : ∀ z, P z → 1 ≤ h * torusDist x z) :
    h ^ 2 * ∑ z with P z, ((h * torusDist x z) ^ 4)⁻¹ ≤ 256 := by
  obtain ⟨hh0, hh1⟩ := hh
  have h1 := (ordCover_torus (l := l) (ℓ := 1 / h) (by rwa [le_div_iff₀ hh0, one_mul]) x).2
  have h2 : ∀ z, P z → ((h * torusDist x z) ^ 4)⁻¹ ≤
      16 * ((1 + (torusDist x z : ℝ) / (1 / h)) ^ 4)⁻¹ := fun z hz => by
    have h3 := hP z hz
    have h4 : (1 + (torusDist x z : ℝ) / (1 / h)) ≤ 2 * (h * torusDist x z) := by
      rw [div_div_eq_mul_div, div_one, mul_comm _ h]; linarith
    have h5 : (1 + (torusDist x z : ℝ) / (1 / h)) ^ 4 ≤ 16 * (h * torusDist x z) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) h4 4).trans_eq (by ring)
    have h6 : 0 < (1 + (torusDist x z : ℝ) / (1 / h)) ^ 4 := by positivity
    have h7 : 0 < (h * torusDist x z) ^ 4 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h7 h6]
    linarith
  have h3 : ∑ z with P z, ((h * torusDist x z) ^ 4)⁻¹ ≤ 16 * (16 * (1 / h) ^ 2) := by
    calc ∑ z with P z, ((h * torusDist x z) ^ 4)⁻¹
        ≤ ∑ z with P z, 16 * ((1 + (torusDist x z : ℝ) / (1 / h)) ^ 4)⁻¹ :=
          Finset.sum_le_sum fun z hz => h2 z (Finset.mem_filter.1 hz).2
      _ ≤ ∑ z, 16 * ((1 + (torusDist x z : ℝ) / (1 / h)) ^ 4)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg h)).trans_eq ?_
  field_simp
  norm_num

/-- The max distance of the two libraries. -/
private theorem ordCover_dist {l : ℕ} (x y : Site l) :
    torusDist x y = Anderson2D.torusDist x y := by
  unfold AndersonEdge.torusDist Anderson2D.torusDist AndersonEdge.cyclicDist Anderson2D.cyclicDist
  rfl

/-- The high moment (15.1) [eq:F35] as a bound of the fourth powers of a row of the resolvent. -/
private theorem ordCover_moment {l : ℕ} [NeZero l] {d : RespData l} {h t u C : ℝ} {k : ℕ}
    (hd : SrcRoot d) (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u) (hJ : d.J (2 * k) ≤ C)
    (hh : 0 < h) (a : Site l) :
    h ^ 2 * ∑ z, (h * torusDist a z * Real.exp (-(t / 2)) / u) ^ (4 * k) * ‖d.G a z‖ ^ 4 ≤
      C * Real.exp t * d.y a ^ 2 := by
  obtain ⟨hm0, hβ0, hy, -, -, -⟩ := hd
  have hu : 0 < u := hm ▸ hm0
  have h1 : ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) * d.D a b ^ 2 ≤ C :=
    (le_ciSup (Finite.bddAbove_range fun a => ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) *
      d.D a b ^ 2) a).trans hJ
  have hs : Real.sqrt d.h = h * Real.exp (-(t / 2)) / u := by
    have e0 : d.h = d.β / d.m := rfl
    rw [e0, Real.sqrt_eq_iff_mul_self_eq (div_nonneg hβ0.le hm0.le) (by positivity)]
    have e : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hβ, hm, e]
    field_simp
  have h2 : ∀ z, d.mass z * d.rho a z ^ (2 * (2 * k)) * d.D a z ^ 2 =
      (h ^ 2 * Real.exp (-t) / d.y a ^ 2) *
        ((h * torusDist a z * Real.exp (-(t / 2)) / u) ^ (4 * k) * ‖d.G a z‖ ^ 4) := fun z => by
    have e1 : d.rho a z = h * torusDist a z * Real.exp (-(t / 2)) / u := by
      have e0 : d.rho a z = (torusDist a z : ℝ) * Real.sqrt d.h := by
        rw [ordCover_dist]; rfl
      rw [e0, hs]; ring
    have e2 : ‖d.C a z‖ ^ 2 = d.β ^ 2 * d.y a * d.y z * ‖d.G a z‖ ^ 2 := by
      have e : d.C a z =
        (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a z * (Real.sqrt (d.y z) : ℂ) := rfl
      rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hβ0.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy z).le]
      ring
    have ha := (hy a).ne'
    have hz := (hy z).ne'
    have e3 : d.D a z = u * ‖d.G a z‖ ^ 2 / (d.y a * d.y z) := by
      unfold RespData.D RespData.mass RespData.h
      rw [e2, hm]
      have := hβ0.ne'
      field_simp
    have e4 : d.β * u = h ^ 2 * Real.exp (-t) := by rw [hβ]; field_simp
    rw [e1, e3, show 2 * (2 * k) = 4 * k by ring, ← e4]
    unfold RespData.mass RespData.h
    rw [hm]
    field_simp
  simp only [h2] at h1
  rw [← Finset.mul_sum] at h1
  have h3 : (h ^ 2 * Real.exp (-t) / d.y a ^ 2) * (Real.exp t * d.y a ^ 2) = h ^ 2 := by
    have := (hy a).ne'
    have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination e
  have h4 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ Real.exp t * d.y a ^ 2 from mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  rw [mul_right_comm, h3] at h4
  linarith

/-- The first norm of a row of the resolvent at scaled distance at least `Re^{t/2}u`, `R ≥ 1`, from
the high moment (15.1) [eq:F35]. -/
private theorem ordCover_row {l : ℕ} [NeZero l] {d : RespData l} {h t u C R : ℝ} {k : ℕ}
    (hd : SrcRoot d) (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u) (hJ : d.J (2 * k) ≤ C)
    (hh : 0 < h ∧ h ≤ 1) (ht : 0 ≤ t) (hu : 1 ≤ u) (hk : 4 ≤ k) (hR : 1 ≤ R) (a : Site l)
    (P : Site l → Prop) [DecidablePred P]
    (hP : ∀ z, P z → R ≤ h * torusDist a z * Real.exp (-(t / 2)) / u) :
    h ^ 2 * ∑ z with P z, ‖d.G a z‖ ≤
      (R ^ (k - 4))⁻¹ * (256 * (u ^ 4 * Real.exp (2 * t)) + C * Real.exp t * d.y a ^ 2) := by
  have hu0 : 0 < u := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Site l → ℝ, ρ = fun z => h * torusDist a z * Real.exp (-(t / 2)) / u :=
    ⟨_, rfl⟩
  have hPρ : ∀ z, P z → R ≤ ρ z := fun z hz => by rw [hρ]; exact hP z hz
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => by
    have := hh.1.le
    rw [hρ]; positivity
  have hdist : ∀ z, h * torusDist a z = ρ z * (Real.exp (t / 2) * u) := fun z => by
    have e : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
    rw [hρ]
    field_simp
    linear_combination -(h * torusDist a z : ℝ) * e
  have hP1 : ∀ z, P z → 1 ≤ h * torusDist a z := fun z hz => by
    rw [hdist]
    have h1 : 1 ≤ ρ z := hR.trans (hPρ z hz)
    have h2 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 hu)
  have h1 := ordCover_quart hh a P hP1
  have h2 := ordCover_moment (k := k) hd hm hβ hJ hh.1 a
  have hpt : ∀ z, P z → ‖d.G a z‖ ≤ (R ^ (k - 4))⁻¹ *
      (((h * torusDist a z) ^ 4)⁻¹ * (u ^ 4 * Real.exp (2 * t)) +
        ρ z ^ (4 * k) * ‖d.G a z‖ ^ 4) := fun z hz => by
    have hz1 := hPρ z hz
    have hz0 : 0 < ρ z := hR0.trans_le hz1
    have hz2 : 1 ≤ ρ z := hR.trans hz1
    obtain ⟨g, hg⟩ : ∃ g, g = ‖d.G a z‖ := ⟨_, rfl⟩
    have hg0 : 0 ≤ g := hg ▸ norm_nonneg _
    have e1 : ((h * torusDist a z) ^ 4)⁻¹ * (u ^ 4 * Real.exp (2 * t)) = (ρ z ^ 4)⁻¹ := by
      have e : Real.exp (2 * t) = Real.exp (t / 2) ^ 4 := by
        rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      have := Real.exp_pos (t / 2)
      rw [hdist, e]
      field_simp
    have hRk : R ^ (k - 4) ≤ ρ z ^ (k - 4) := pow_le_pow_left₀ hR0.le hz1 _
    have hRk0 : 0 < R ^ (k - 4) := pow_pos hR0 _
    rw [e1, ← hg, inv_mul_eq_div, le_div_iff₀ hRk0]
    have e2 : ρ z ^ k = ρ z ^ (k - 4) * ρ z ^ 4 := by rw [← pow_add]; congr 1; omega
    rcases le_total (g * ρ z ^ k) 1 with hc | hc
    · have h3 : g * R ^ (k - 4) ≤ (ρ z ^ 4)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
        refine le_trans ?_ hc
        rw [e2, mul_assoc]
        gcongr
      have : 0 ≤ ρ z ^ (4 * k) * g ^ 4 := by positivity
      linarith
    · have h3 : g * R ^ (k - 4) ≤ ρ z ^ (4 * k) * g ^ 4 := by
        have h4 : g * R ^ (k - 4) ≤ g * ρ z ^ k :=
          mul_le_mul_of_nonneg_left (hRk.trans (pow_le_pow_right₀ hz2 (by omega))) hg0
        have h5 : g * ρ z ^ k ≤ (g * ρ z ^ k) ^ 4 := le_self_pow₀ hc (by norm_num)
        have e3 : (g * ρ z ^ k) ^ 4 = ρ z ^ (4 * k) * g ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm k 4]; ring
        rw [← e3]; exact h4.trans h5
      have : 0 ≤ (ρ z ^ 4)⁻¹ := by positivity
      linarith
  have hRi : 0 ≤ (R ^ (k - 4))⁻¹ := by positivity
  have h3 : ∑ z with P z, ‖d.G a z‖ ≤ (R ^ (k - 4))⁻¹ *
      ((∑ z with P z, ((h * torusDist a z) ^ 4)⁻¹) * (u ^ 4 * Real.exp (2 * t)) +
        ∑ z, ρ z ^ (4 * k) * ‖d.G a z‖ ^ 4) := by
    refine (Finset.sum_le_sum fun z hz => hpt z (Finset.mem_filter.1 hz).2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hRi
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun z _ _ => mul_nonneg (pow_nonneg (hρ0 z) _) (pow_nonneg (norm_nonneg _) _)
  have hu4 : 0 ≤ u ^ 4 * Real.exp (2 * t) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h1 hu4
  have h2' : h ^ 2 * ∑ z, ρ z ^ (4 * k) * ‖d.G a z‖ ^ 4 ≤ C * Real.exp t * d.y a ^ 2 := by
    rw [hρ]; exact h2
  calc h ^ 2 * ∑ z with P z, ‖d.G a z‖ ≤ h ^ 2 * _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg h)
    _ = (R ^ (k - 4))⁻¹ * (h ^ 2 * (∑ z with P z, ((h * torusDist a z) ^ 4)⁻¹) *
          (u ^ 4 * Real.exp (2 * t)) + h ^ 2 * ∑ z, ρ z ^ (4 * k) * ‖d.G a z‖ ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h4 h2') hRi

/-- The change of the potential off the region acts on the column with a small first norm,
§25.5 [sub:common-path-5]: the column at scaled distance `e^{4t}/2` from its source is bounded by
the high moment (15.1) [eq:F35]. -/
private theorem ordCover_far {l : ℕ} [NeZero l] {d : RespData l} {h t u C a : ℝ} {k : ℕ}
    (hd : SrcRoot d) (hm : d.m = u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u) (hJ : d.J (2 * k) ≤ C)
    (hh : 0 < h ∧ h ≤ 1) (hu : 1 ≤ u) (hk : 34 ≤ k) (ha : 0 ≤ a ∧ 10 * a ≤ t)
    (ht : 40 ≤ Real.exp t) (hut : 2 * u ≤ Real.exp (t / 2)) (hC : C ≤ Real.exp t)
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp a) {W ξ : Site l → ℂ} (hW : W = d.G *ᵥ ξ)
    (hξ : ∑ x, ‖ξ x‖ ≤ Real.exp (5 * a)) {D : Finset (Site l)} {q : Site l → ℝ}
    (hq : ∀ x, |q x| ≤ 2 * h ^ 2)
    (hfar : ∀ z ∉ D, q z ≠ 0 → ∀ x, ξ x ≠ 0 → Real.exp (4 * t) / 2 ≤ h * torusDist x z) :
    ∑ z, ‖if z ∈ D then 0 else ((q z : ℝ) : ℂ) * W z‖ ≤ Real.exp (-(40 * t)) := by
  classical
  have ht0 : 0 ≤ t := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨-, hGs, -, -⟩ := ordCover_state hd
  obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (3 * t) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ Real.one_le_exp (by linarith)
  obtain ⟨P, hP⟩ : ∃ P : Site l → Prop, P = fun z => z ∉ D ∧ q z ≠ 0 := ⟨_, rfl⟩
  have hrow : ∀ x, ξ x ≠ 0 → h ^ 2 * ∑ z with P z, ‖d.G x z‖ ≤ Real.exp (-(45 * t)) := by
    intro x hx
    have h1 : ∀ z, P z → R ≤ h * torusDist x z * Real.exp (-(t / 2)) / u := fun z hz => by
      rw [hP] at hz
      have h2 := hfar z hz.1 hz.2 x hx
      rw [le_div_iff₀ hu0]
      have h3 : R * u ≤ Real.exp (4 * t) / 2 * Real.exp (-(t / 2)) := by
        have e : Real.exp (4 * t) / 2 * Real.exp (-(t / 2)) = R * (Real.exp (t / 2) / 2) := by
          rw [hR, div_mul_eq_mul_div, ← Real.exp_add, mul_div_assoc', ← Real.exp_add]; ring_nf
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact h3.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    refine (ordCover_row hd hm hβ hJ hh ht0 hu (by omega) hR1 x P h1).trans ?_
    have hy : d.y x ≤ Real.exp a := (ordCover_cap (α := a) (t := 1) hd (by simpa using hcap) x).2.1
      |>.trans_eq (by rw [mul_one])
    have hy0 : 0 < d.y x := hd.2.2.1 x
    have h4 : (R ^ (k - 4))⁻¹ ≤ Real.exp (-(90 * t)) := by
      have h5 : R ^ 30 ≤ R ^ (k - 4) := pow_le_pow_right₀ hR1 (by omega)
      have e : R ^ 30 = Real.exp (90 * t) := by
        rw [hR, ← Real.exp_natCast_mul]; push_cast; ring_nf
      rw [Real.exp_neg, ← e]
      exact inv_anti₀ (by positivity) h5
    have h6 : u ^ 4 ≤ Real.exp (2 * t) := by
      have h7 : u ≤ Real.exp (t / 2) := by linarith
      refine (pow_le_pow_left₀ hu0.le h7 4).trans_eq ?_
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have h8 : 256 * (u ^ 4 * Real.exp (2 * t)) + C * Real.exp t * d.y x ^ 2 ≤
        Real.exp (6 * t) := by
      have e1 : Real.exp (2 * t) * Real.exp (2 * t) = Real.exp (4 * t) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (6 * t) = Real.exp (4 * t) * (Real.exp t * Real.exp t) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h9 : u ^ 4 * Real.exp (2 * t) ≤ Real.exp (4 * t) := by
        rw [← e1]; exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      have h10 : d.y x ^ 2 ≤ Real.exp t := by
        refine (pow_le_pow_left₀ hy0.le hy 2).trans ?_
        rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      have h11 : C * Real.exp t * d.y x ^ 2 ≤ Real.exp (4 * t) := by
        have h12 : C * Real.exp t ≤ Real.exp t * Real.exp t :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        have h13 : C * Real.exp t * d.y x ^ 2 ≤ Real.exp t * Real.exp t * Real.exp t :=
          (mul_le_mul_of_nonneg_right h12 (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h10 (by positivity))
        refine h13.trans ?_
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h14 : 1600 ≤ Real.exp t * Real.exp t := by nlinarith
      have h15 := mul_le_mul_of_nonneg_left h14 (Real.exp_pos (4 * t)).le
      rw [e2]
      linarith [Real.exp_pos (4 * t)]
    have h9 : 0 ≤ Real.exp (6 * t) := (Real.exp_pos _).le
    calc _ ≤ (R ^ (k - 4))⁻¹ * Real.exp (6 * t) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ Real.exp (-(90 * t)) * Real.exp (6 * t) := mul_le_mul_of_nonneg_right h4 h9
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h1 : ∀ z, ‖if z ∈ D then 0 else ((q z : ℝ) : ℂ) * W z‖ ≤
      if P z then 2 * h ^ 2 * ∑ x, ‖d.G x z‖ * ‖ξ x‖ else 0 := fun z => by
    have hs : 0 ≤ 2 * h ^ 2 * ∑ x, ‖d.G x z‖ * ‖ξ x‖ := by positivity
    by_cases hz : P z
    · rw [ite_eq_left hz]
      rw [hP] at hz
      rw [ite_eq_right hz.1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hq z) ?_ (norm_nonneg _) (by positivity)
      rw [hW]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul]
      exact (congrArg (fun g => ‖g‖ * ‖ξ x‖) (hGs z x)).le
    · rw [ite_eq_right hz]
      rw [hP, not_and_or, not_not, not_not] at hz
      rcases hz with hz | hz
      · rw [ite_eq_left hz, norm_zero]
      · rw [hz]; simp
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ x, h ^ 2 * ∑ z with P z, ‖d.G x z‖ * ‖ξ x‖ ≤ Real.exp (-(45 * t)) * ‖ξ x‖ :=
    fun x => by
      by_cases hx : ξ x = 0
      · simp [hx]
      · rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrow x hx) (norm_nonneg _)
  calc 2 * h ^ 2 * ∑ x, ∑ z with P z, ‖d.G x z‖ * ‖ξ x‖
      = 2 * ∑ x, h ^ 2 * ∑ z with P z, ‖d.G x z‖ * ‖ξ x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * ∑ x, Real.exp (-(45 * t)) * ‖ξ x‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h2 x) zero_le_two
    _ = 2 * (Real.exp (-(45 * t)) * ∑ x, ‖ξ x‖) := by rw [← Finset.mul_sum]
    _ ≤ Real.exp t * (Real.exp (-(45 * t)) * Real.exp (5 * a)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hξ (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

section Charts

open AndersonEdge.Annular

/-! ### Charts of the torus -/

section Torus

open AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-- The cyclic distance is the size of the centred difference. -/
private theorem ordCover_cyc_eq (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality of the cyclic distance. -/
private theorem ordCover_cyc_tri (a b c : ZMod N) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  simp only [ordCover_cyc_eq]
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The triangle inequality at mesh `h`. -/
private theorem ordCover_tri {h : ℝ} (hh : 0 ≤ h) (x y z : Site N) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((ordCover_cyc_tri x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((ordCover_cyc_tri x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

omit [NeZero N] in
/-- The max distance is symmetric. -/
private theorem ordCover_dist_comm (x y : Site N) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero N] in
/-- A site is at distance zero from itself. -/
private theorem ordCover_dist_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

omit [NeZero N] in
/-- A step of `m` to either side has cyclic length at most `m`. -/
private theorem ordCover_cyc_step (s : ZMod N) (m : ℕ) :
    cyclicDist s (s + (m : ZMod N)) ≤ m ∧ cyclicDist s (s - (m : ZMod N)) ≤ m := by
  have h : (m : ZMod N).val ≤ m := by
    rw [ZMod.val_natCast]
    exact Nat.mod_le _ _
  constructor
  · refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  · refine (min_le_left _ _).trans ?_
    rwa [sub_sub_cancel]

/-- A cyclic ball of `J` bonds has at most `2J + 1` residues. -/
private theorem ordCover_arc_le (s : ZMod N) (J : ℕ) :
    (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J).card ≤ 2 * J + 1 := by
  have hsub : (Finset.univ.filter fun t : ZMod N => cyclicDist s t ≤ J) ⊆
      (Finset.range (2 * J + 1)).image fun k : ℕ => s - (J : ZMod N) + (k : ZMod N) := by
    intro t ht
    have hd := (Finset.mem_filter.1 ht).2
    rw [ordCover_cyc_eq] at hd
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (s - t).valMinAbs = m := ⟨_, rfl⟩
    rw [hm] at hd
    have e : (m : ZMod N) = s - t := by rw [← hm, ZMod.coe_valMinAbs]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = J - m := ⟨(J - m).toNat, by omega⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
    have e' : (k : ZMod N) = (J : ZMod N) - (m : ZMod N) := by
      have := congrArg (fun z : ℤ => (z : ZMod N)) hk
      simpa using this
    rw [e', e]
    ring
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- The mass of a ball from above, with mass `h²` per site. -/
private theorem ordCover_ball_le (x : Site N) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    h ^ 2 * ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * r + h) ^ 2 := by
  set J : ℕ := ⌊r / h⌋₊ with hJ
  have hsub : (Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r) ⊆
      (Finset.univ.filter fun t : ZMod N => cyclicDist x.1 t ≤ J) ×ˢ
        (Finset.univ.filter fun t : ZMod N => cyclicDist x.2 t ≤ J) := by
    intro y hy
    have hy' := (Finset.mem_filter.1 hy).2
    have h1 : torusDist x y ≤ J := Nat.le_floor (by rwa [le_div_iff₀ hh, mul_comm])
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_left _ _).trans h1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (le_max_right _ _).trans h1⟩⟩
  have h2 := ((Finset.card_le_card hsub).trans (Finset.card_product _ _).le).trans
    (Nat.mul_le_mul (ordCover_arc_le x.1 J) (ordCover_arc_le x.2 J))
  have h3 : h * J ≤ r := by
    rw [mul_comm, ← le_div_iff₀ hh]
    exact Nat.floor_le (by positivity)
  have h4 : ((Finset.univ.filter fun y : Site N => h * torusDist x y ≤ r).card : ℝ) ≤
      (2 * J + 1) * (2 * J + 1) := by exact_mod_cast h2
  calc _ ≤ h ^ 2 * ((2 * (J : ℝ) + 1) * (2 * J + 1)) := by gcongr
    _ = (2 * (h * J) + h) ^ 2 := by ring
    _ ≤ (2 * r + h) ^ 2 := by gcongr

end Torus

section Chart

open AndersonEdge.Annular

variable {N L : ℕ} [NeZero N] [NeZero L]

/-- The distance of a residue from zero is the size of its centred representative. -/
private theorem ordCover_cyc_zero (x : ZMod N) : cyclicDist 0 x = x.valMinAbs.natAbs := by
  rw [ordCover_cyc_eq, zero_sub, ZMod.natAbs_valMinAbs_neg]

/-- The centred coordinates of a site are at most its distance from zero. -/
private theorem ordCover_cen (x : Site N) :
    |(Packet.cen x).1| ≤ (torusDist 0 x : ℤ) ∧ |(Packet.cen x).2| ≤ (torusDist 0 x : ℤ) := by
  have h1 : cyclicDist 0 x.1 ≤ torusDist 0 x := le_max_left _ _
  have h2 : cyclicDist 0 x.2 ≤ torusDist 0 x := le_max_right _ _
  rw [ordCover_cyc_zero] at h1 h2
  simp only [Packet.cen, Int.abs_eq_natAbs]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A residue of the host near `p` has a centred preimage in the chart. -/
private theorem ordCover_pre_coord (p q : ZMod L) (h : 2 * cyclicDist p q < N) :
    ∃ a : ZMod N, p + (a.valMinAbs : ZMod L) = q ∧ cyclicDist 0 a = cyclicDist p q := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (q - p).valMinAbs := ⟨_, rfl⟩
  have h1 : cyclicDist p q = m.natAbs := by
    rw [ordCover_cyc_eq, ← neg_sub q p, ZMod.natAbs_valMinAbs_neg, hm]
  have h2 : ((m : ℤ) : ZMod N).valMinAbs = m :=
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  refine ⟨(m : ZMod N), ?_, ?_⟩
  · rw [h2, hm, ZMod.coe_valMinAbs, add_sub_cancel]
  · rw [ordCover_cyc_zero, h2, h1]

/-- A site of the host within half a side of the centre lies in the chart. -/
private theorem ordCover_pre (p q : Site L) (h : 2 * torusDist p q < N) :
    ∃ a : Site N, chartMap p a = q ∧ torusDist 0 a = torusDist p q := by
  have h1 : cyclicDist p.1 q.1 ≤ torusDist p q := le_max_left _ _
  have h2 : cyclicDist p.2 q.2 ≤ torusDist p q := le_max_right _ _
  obtain ⟨a, ha, ha'⟩ := ordCover_pre_coord (N := N) p.1 q.1 (by omega)
  obtain ⟨b, hb, hb'⟩ := ordCover_pre_coord (N := N) p.2 q.2 (by omega)
  exact ⟨(a, b), Prod.ext ha hb, congrArg₂ max ha' hb'⟩

omit [NeZero N] in
/-- The pencil at a site depends on the function at distance at most one only. -/
private theorem ordCover_pen_congr {w m₀ : ℝ} {Z : Site N → ℝ} {v v' : Site N → ℂ} {x : Site N}
    (h : ∀ y, torusDist x y ≤ 1 → v y = v' y) : annPen w 1 m₀ Z v x = annPen w 1 m₀ Z v' x := by
  have s1 := fun s : ZMod N => ordCover_cyc_step s 1
  simp only [Nat.cast_one] at s1
  have s0 : ∀ s : ZMod N, cyclicDist s s ≤ 1 := fun s => by simp [cyclicDist]
  have e0 : v x = v' x := h x (by rw [ordCover_dist_self]; norm_num)
  have e1 : v (x + (1, 0)) = v' (x + (1, 0)) :=
    h _ (max_le (s1 x.1).1 (by simpa using s0 x.2))
  have e2 : v (x - (1, 0)) = v' (x - (1, 0)) :=
    h _ (max_le (s1 x.1).2 (by simpa using s0 x.2))
  have e3 : v (x + (0, 1)) = v' (x + (0, 1)) :=
    h _ (max_le (by simpa using s0 x.1) (s1 x.2).1)
  have e4 : v (x - (0, 1)) = v' (x - (0, 1)) :=
    h _ (max_le (by simpa using s0 x.1) (s1 x.2).2)
  simp only [annPen, annLap, e0, e1, e2, e3, e4]

/-- The second norm on a ball of a bounded function. -/
private theorem ordCover_ball_sup {w r F : ℝ} (hw : 0 < w) (hr : 0 ≤ r) (hF : 0 ≤ F) (a : Site N)
    {f : Site N → ℂ} (hf : ∀ x, ‖f x‖ ≤ F) : Real.sqrt (ballSq w a r f) ≤ (2 * r + w) * F := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 : ballSq w a r f ≤ w ^ 2 * (((Finset.univ.filter fun y : Site N =>
      w * torusDist a y ≤ r).card : ℝ) * F ^ 2) := by
    unfold ballSq
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hf y) 2
  calc _ ≤ _ := h2
    _ = w ^ 2 * ((Finset.univ.filter fun y : Site N => w * torusDist a y ≤ r).card : ℝ) *
        F ^ 2 := by ring
    _ ≤ (2 * r + w) ^ 2 * F ^ 2 := by gcongr; exact ordCover_ball_le a hw hr
    _ = _ := by ring

/-- The pencil of the annular theorem for the native operator, §25.5 [sub:common-path-5]:
`𝒫 = −w⁻²(H − E)` at the mesh `w = √(u/M)`, `E = 4 − d`. -/
private theorem ordCover_pencil {u M dd : ℝ} (hu : 0 < u) (hM : 0 < M) (Z : Site L → ℝ)
    (W : Site L → ℂ) (y : Site L) :
    annPen (annH u M) 1 (dd / annH u M ^ 2) (fun y => Z y / annH u M ^ 2) W y =
      -((annH u M : ℂ) ^ 2)⁻¹ * ((respHam Z *ᵥ W) y - ((4 - dd : ℝ) : ℂ) * W y) := by
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt u = annH u M * Real.sqrt M := by
    unfold annH
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hM.ne']
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have h := annPen_pencil (d := dd) (γ := 1) hM hu (rfl : annH u M = Real.sqrt (u / M))
    (fun y => Real.sqrt M * Z y) W y
  have e1 : noiseZ (annH u M) u 1 (fun y => Real.sqrt M * Z y) = fun y => Z y / annH u M ^ 2 := by
    funext y
    rw [noiseZ, hs, Real.sqrt_one]
    field_simp
  have e2 : hamiltonian M (fun y => Real.sqrt 1 * (Real.sqrt M * Z y)) = respHam Z := by
    have e3 : ∀ x, Real.sqrt 1 * (Real.sqrt M * Z x) / Real.sqrt M = Z x := fun x => by
      rw [Real.sqrt_one]
      field_simp
    unfold hamiltonian respHam
    simp only [e3]
    rfl
  rw [e1, e2] at h
  exact h

/-- The equation of a column on a chart, §25.5 [sub:common-path-5], after (25.7) [eq:G101]: a point
source at the preimage of `j`, if there is one, and the force `f`. -/
private theorem ordCover_eq (hNL : N ≤ L) {u M dd μ : ℝ} (hu : 0 < u) (hM : 0 < M)
    {Z : Site L → ℝ} {W q : Site L → ℂ} {j c : Site L} {D : Site N → Prop}
    (hD : ∀ x, D x → 2 * |(Packet.cen x).1| + 2 < N ∧ 2 * |(Packet.cen x).2| + 2 < N)
    (hrow : ∀ x, D x → (respHam Z *ᵥ W) (chartMap c x) - ((4 - dd : ℝ) : ℂ) * W (chartMap c x) =
      (Pi.single j (μ : ℂ) : Site L → ℂ) (chartMap c x) + q (chartMap c x)) :
    ∃ (z : Site N) (b : ℂ), (∀ z₀ : Site N, chartMap c z₀ = j → z = z₀) ∧ ∀ x, D x →
      annPen (annH u M) 1 (dd / annH u M ^ 2) (fun x : Site N => Z (chartMap c x) / annH u M ^ 2)
        (fun x => W (chartMap c x)) x = b * pointMass (annH u M) z x +
          -((annH u M : ℂ) ^ 2)⁻¹ * q (chartMap c x) := by
  have hinj := (chartMap_dist hNL c).1
  have key : ∀ x, D x → annPen (annH u M) 1 (dd / annH u M ^ 2)
      (fun x : Site N => Z (chartMap c x) / annH u M ^ 2) (fun x => W (chartMap c x)) x =
      -((annH u M : ℂ) ^ 2)⁻¹ * (Pi.single j (μ : ℂ) : Site L → ℂ) (chartMap c x) +
        -((annH u M : ℂ) ^ 2)⁻¹ * q (chartMap c x) := fun x hx => by
    rw [annPen_chart (annH u M) (dd / annH u M ^ 2) (fun y => Z y / annH u M ^ 2) W c (hD x hx).1
      (hD x hx).2, ordCover_pencil hu hM, hrow x hx, mul_add]
  by_cases hj : ∃ z : Site N, chartMap c z = j
  · obtain ⟨z, hz⟩ := hj
    refine ⟨z, -(μ : ℂ), fun z₀ h₀ => hinj (hz.trans h₀.symm), fun x hx => ?_⟩
    rw [key x hx]
    refine congrArg (· + _) ?_
    by_cases hxz : x = z
    · rw [hxz, hz, Pi.single_eq_same, pointMass, ite_eq_left rfl]
      ring
    · have h1 : chartMap c x ≠ j := fun h => hxz (hinj (h.trans hz.symm))
      rw [Pi.single_eq_of_ne h1, pointMass, ite_eq_right hxz, mul_zero, mul_zero]
  · refine ⟨0, 0, fun z₀ h₀ => absurd ⟨z₀, h₀⟩ hj, fun x hx => ?_⟩
    have h1 : chartMap c x ≠ j := fun h => hj ⟨x, h⟩
    rw [key x hx, Pi.single_eq_of_ne h1, mul_zero, zero_mul]

end Chart

/-- The mesh `√(u/M)` and the mesh `h` of the physical path, (15.4) [eq:dictionary]:
`√(u/M) ≤ h`, and `h ≤ (5/4)√(u/M)` for `T ≥ 2`. -/
private theorem ordCover_mesh {u T M dd h : ℝ} (hu : 0 < u) (hT : 1 ≤ T)
    (hg : EdgeGrid u T M dd h) : 0 < annH u M ∧ annH u M ^ 2 = u / M ∧ 0 < h ∧
      h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 ∧ annH u M ≤ h ∧
      (2 ≤ T → h ≤ 5 / 4 * annH u M) := by
  have hM0 : 0 < M := by linarith [hg.one_le]
  have hq : 0 < 1 - Real.exp (-T) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -T < 0)
    linarith
  have huγ : 0 < u * edgeVar M T := mul_pos hu (one_div_pos.2 (mul_pos hM0 hq))
  have hh0 : 0 < h := hg.mesh ▸ Real.exp_pos _
  have hsq : h ^ 2 = u / (M * (1 - Real.exp (-T))) := by
    rw [hg.mesh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ, edgeVar, mul_one_div]
  have hw : annH u M ^ 2 = u / M := Real.sq_sqrt (by positivity)
  have hw0 : 0 < annH u M := Real.sqrt_pos.2 (by positivity)
  have e : h ^ 2 * (1 - Real.exp (-T)) = annH u M ^ 2 := by
    rw [hsq, hw]
    field_simp
  refine ⟨hw0, hw, hh0, e, ?_, fun hT2 => ?_⟩
  · refine (pow_le_pow_iff_left₀ hw0.le hh0.le two_ne_zero).1 ?_
    rw [← e]
    have := Real.exp_pos (-T)
    nlinarith [sq_nonneg h]
  · refine (pow_le_pow_iff_left₀ hh0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, ← e]
    have h1 : Real.exp (-T) ≤ 9 / 25 := by
      have h2 : Real.exp (-T) ≤ Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h3 := Real.exp_neg_one_lt_d9
      have h4 := Real.exp_pos (-1)
      nlinarith
    nlinarith [sq_nonneg h]

/-- The thresholds for the time in the list of a failure, §25.5 [sub:common-path-5]. -/
private theorem ordCover_large {Ca θ η δ₁ : ℝ} (hCa : 0 < Ca) (hη : 0 < η) (hηθ : η ≤ θ / 100000)
    (hθ : θ ≤ 1 / 1000) (hδ : 0 < δ₁) (hδη : δ₁ ≤ η / 100) : ∃ t₀ : ℝ, 14 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      (2 * t + 1) * (8 / 5 * Real.exp (-t + 2 * (δ₁ * t))) ≤ Real.exp (-(η * t)) ∧
      Real.exp (-(θ * t / 32)) ≤ 1 / 4 ∧
      8 * Ca * (Real.exp (δ₁ * t) + 1) * Real.sqrt (Real.exp (-(θ * t / 32))) ≤
        Real.exp (-(θ * t / 100)) := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨max 14 (max (64 / θ) (200 * (16 * Ca) / θ)), le_max_left _ _, fun t ht => ?_⟩
  have h14 : 14 ≤ t := (le_max_left _ _).trans ht
  have h1 : 64 / θ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have h2 : 200 * (16 * Ca) / θ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  rw [div_le_iff₀ hθ0] at h1 h2
  have ht0 : 0 < t := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h3 : (2 * t + 1) * (8 / 5) ≤ Real.exp (t / 2) := by
      have h4 : 1 + t / 2 + (t / 2) ^ 2 / 2 ≤ Real.exp (t / 2) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have h5 : Real.exp (t / 2) = Real.exp (t / 4) * Real.exp (t / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h6 : 1 + t / 4 + (t / 4) ^ 2 / 2 ≤ Real.exp (t / 4) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have h7 : 9 ≤ Real.exp (t / 4) := by nlinarith
      rw [h5]
      nlinarith
    calc (2 * t + 1) * (8 / 5 * Real.exp (-t + 2 * (δ₁ * t)))
        = (2 * t + 1) * (8 / 5) * Real.exp (-t + 2 * (δ₁ * t)) := by ring
      _ ≤ Real.exp (t / 2) * Real.exp (-t + 2 * (δ₁ * t)) := by gcongr
      _ = Real.exp (t / 2 + (-t + 2 * (δ₁ * t))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(η * t)) := by
          refine Real.exp_le_exp.2 ?_
          have : (2 * δ₁ + η) * t ≤ 1 / 2 * t := by gcongr; linarith
          linarith
  · have h3 : 4 ≤ Real.exp (θ * t / 32) := by
      have h4 : 1 + θ * t / 32 + (θ * t / 32) ^ 2 / 2 ≤ Real.exp (θ * t / 32) :=
        Real.quadratic_le_exp_of_nonneg (by positivity)
      have h5 : 2 ≤ θ * t / 32 := by linarith
      nlinarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  · have h3 : Real.sqrt (Real.exp (-(θ * t / 32))) = Real.exp (-(θ * t / 64)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    have h4 : 16 * Ca ≤ Real.exp (θ * t / 200) := by
      have := Real.add_one_le_exp (θ * t / 200)
      linarith
    have h5 : 1 ≤ Real.exp (δ₁ * t) := Real.one_le_exp (by positivity)
    rw [h3]
    calc 8 * Ca * (Real.exp (δ₁ * t) + 1) * Real.exp (-(θ * t / 64))
        ≤ 8 * Ca * (Real.exp (δ₁ * t) + Real.exp (δ₁ * t)) * Real.exp (-(θ * t / 64)) := by gcongr
      _ = 16 * Ca * (Real.exp (δ₁ * t) * Real.exp (-(θ * t / 64))) := by ring
      _ ≤ Real.exp (θ * t / 200) * (Real.exp (δ₁ * t) * Real.exp (-(θ * t / 64))) := by gcongr
      _ = Real.exp (θ * t / 200 + (δ₁ * t + -(θ * t / 64))) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h6 : δ₁ * t ≤ θ / 10000000 * t := by gcongr; linarith
          have h7 : 0 < θ * t := by positivity
          linarith

/-- Disjoint small sets about separated points form a primary list, §25.5 [sub:common-path-5]. -/
private theorem ordCover_primary {l k : ℕ} [NeZero l] {h u : ℝ} (hh : 0 < h)
    {L : Fin k → Finset (Site l)} {y : Fin k → Site l} (hy : ∀ i, y i ∈ L i)
    (hr : ∀ i, ∀ x ∈ L i, h * torusDist (y i) x ≤ 1 / 10)
    (hsep : ∀ i i' : Fin k, (i : ℕ) ≠ i' →
      5 * |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| ≤ h * torusDist (y i) (y i'))
    (hdiam : ∀ i i', 5 / 4 * (h * torusDist (y i) (y i')) ≤ u) :
    PrimaryList (5 / 4 * h) u 1 1 (listMat L) := by
  have e : ∀ x z : Site l, Anderson2D.torusDist x z = torusDist x z := fun x z => by
    simp only [torusDist, cyclicDist, Anderson2D.torusDist, Anderson2D.cyclicDist]
  refine ⟨fun x i => ?_, fun i => ?_, y, fun x i hx => ?_, fun i i' => ⟨?_, ?_⟩⟩
  · unfold listMat
    split_ifs
    · positivity
    · exact le_rfl
  · unfold listMat
    have h1 : ((L i).card : ℝ) ≠ 0 := by
      have := Finset.card_pos.2 ⟨_, hy i⟩
      exact_mod_cast this.ne'
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1]
  · have hxL : x ∈ L i := by
      by_contra hn
      exact hx (ite_eq_right hn)
    have h1 := hr i x hxL
    rw [e, ordCover_dist_comm]
    linarith
  · rw [e]
    have h0 : 0 ≤ h * (torusDist (y i) (y i') : ℝ) := by positivity
    by_cases hii : (i : ℕ) = i'
    · rw [hii, sub_self, abs_zero]
      linarith
    · have h1 := hsep i i' hii
      have h2 := abs_nonneg (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ))
      linarith
  · rw [e]
    have h1 := hdiam i i'
    linarith

set_option maxHeartbeats 400000 in
-- the equation on the chart, the covering and the selected sets are one construction
/-- The list of a failure, §25.5 [sub:common-path-5] after (25.7) [eq:G101]: the column of a
component is at least `e^{−ηt}` on `⌊c_l t⌋` sets of the family at a center near its maximum, all at
scaled distance at least one from the source `j` and within `3t` of the center; on these sets the
oscillation on the cells is at most `e^{−θt/100}`. -/
private theorem ordCover_list (e₀ Ca : ℝ) (he : 0 < e₀) (hCa : 0 < Ca) : ∀ θ η : ℝ,
    0 < η → η ≤ θ / 100000 → θ ≤ 1 / 1000 → ∃ cl cρ : ℝ, 0 < cl ∧ cl ≤ 1 ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧
    ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ ≤ η / 100 → ∀ C : ℝ, 1 ≤ C → ∃ ε : ℝ, 0 < ε ∧
    ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (u T M dd h t t' μ : ℝ) (j : Site l)
      (Fa : TileIndex kt kt → Finset (Site l)) (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (X S : Finset (TileIndex kt kt)) (Z : Site l → ℝ) (d : RespData l) (W ξ : Site l → ℂ)
      (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l))),
      NatScale ε l u h (4 - dd) T → EdgeGrid u T M dd h → annH u M ≤ 1 / 200 →
      u ^ e₀ ≤ t → t ≤ T → t ≤ t' → t' ≤ t + 1 → 5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤
          l →
      (∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) → S ⊆ X →
      (∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S), Real.exp (10 * t) < h * torusDist x z) →
      Anderson2D.Stage.SrcRoot d → d.β = h ^ 2 * Real.exp (-t) / u →
      d.G = (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)⁻¹ →
      (∀ x, ‖d.ν x‖ ≤ Real.exp (δ₁ * t)) → ChartsGood N Ca u M dd net Z →
      (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) →
      ChartFam C cρ h t' cell net 𝒬 →
      FailCol d (tilePt R S) (tileReg Fa S) θ (δ₁ * t) h t j μ W ξ →
      ∃ c ∈ net, (∃ s ∈ tileReg Fa S, h * torusDist c s ≤ 1 / 2) ∧
        ∃ L : Fin ⌊cl * t'⌋₊ → Finset (Site l), IsList h u 1 1 𝒬 c L ∧
          ∀ i, ∀ x ∈ L i, Real.exp (-(η * t)) ≤ ‖W x‖ ∧ 1 ≤ h * torusDist x j ∧
            h * torusDist c x ≤ 3 * t ∧
            ∀ y, cell x = cell y → ‖W x - W y‖ ≤ Real.exp (-(θ * t / 100)) := by
  classical
  intro θ η hη hηθ hθ
  obtain ⟨cl, cρ, C₁, hcl, hcρ, hcρ', hC₁, H⟩ := physical_list hCa (B := 1) zero_le_one
    (η := η / 4) (by positivity)
  refine ⟨min 1 (2 * cl), cρ / 4, by positivity, min_le_left _ _, by positivity, by linarith,
    fun δ₁ hδ hδη C hC => ?_⟩
  obtain ⟨t₀, ht₀, Ht⟩ := ordCover_large hCa hη hηθ hθ hδ hδη
  have hU1 := (tendsto_rpow_atTop
    he).eventually_ge_atTop (max t₀ (C₁ / 2))
  have hU2 : ∀ᶠ u : ℝ in Filter.atTop, C₁ * Real.log u ≤ 2 * u ^ e₀ := by
    have := (isLittleO_log_rpow_atTop he).bound
      (show (0 : ℝ) < 2 / C₁ by positivity)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with u hu h0
    rw [Real.norm_of_nonneg (Real.log_nonneg h0),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), div_mul_eq_mul_div,
      le_div_iff₀ hC₁] at hu
    linarith
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 (hU1.and hU2)
  obtain ⟨V, hV⟩ : ∃ V, V = max U 8 := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; positivity
  refine ⟨min (1 / 8) (1 / V), lt_min (by norm_num) (by positivity), ?_⟩
  intro l kt N _ _ _ u T M dd h t t' μ j Fa R X S Z d W ξ cell net 𝒬 hs hg hw2 ht1 ht2 htt htt'
    hN1 hN2 hNl hRF
    hSX hsep hroot hβ hres hν hgood hcell hfam hW
  -- sizes
  have hε : 0 < min (1 / 8) (1 / V) := lt_min (by norm_num) (by positivity)
  have hVu : V ≤ u := by
    refine le_trans ?_ hs.large
    rw [le_div_iff₀ hε]
    calc V * min (1 / 8) (1 / V) ≤ V * (1 / V) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hu8 : 8 ≤ u := ((le_max_right _ _).trans hV.ge).trans hVu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hU1, hU2⟩ := hU u (((le_max_left _ _).trans hV.ge).trans hVu)
  have ht3 : t₀ ≤ t := ((le_max_left _ _).trans hU1).trans ht1
  have ht4 : C₁ / 2 ≤ t := ((le_max_right _ _).trans hU1).trans ht1
  have ht14 : 14 ≤ t := ht₀.trans ht3
  have ht0 : 0 < t := by linarith
  have htu : t + 1 ≤ u / 4 := by
    have h1 : T ≤ 1 / 8 * u :=
      hs.clock.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0.le)
    linarith
  obtain ⟨Ht1, Ht2, Ht3⟩ := Ht t ht3
  have hM0 : 0 < M := by linarith [hg.one_le]
  obtain ⟨hw0, -, hh0, -, hwh, hhw⟩ := ordCover_mesh hu0 (by linarith) hg
  have hhw := hhw (by linarith)
  obtain ⟨w, hwdef⟩ : ∃ w, w = annH u M := ⟨_, rfl⟩
  have hgood' : ∀ c ∈ net, ∃ Y : Site N → ℝ, AnnGood Ca w u (dd / w ^ 2) Y
      fun x => Z (chartMap c x) / w ^ 2 := by rw [hwdef]; exact hgood
  have hpen := fun (c : Site l) (D : Site N → Prop) hD hrow =>
    ordCover_eq (N := N) (dd := dd) (μ := μ) (Z := Z) (W := W)
      (q := fun y => (d.β : ℂ) * d.ν y * W y) (j := j) (c := c) (D := D) hNl hu0 hM0 hD hrow
  rw [← hwdef] at hw0 hw2 hwh hhw hN1 hN2 hpen
  -- distances at the two meshes
  have hle : ∀ x y : Site l, w * torusDist x y ≤ h * torusDist x y := fun x y =>
    mul_le_mul_of_nonneg_right hwh (Nat.cast_nonneg _)
  have hge : ∀ x y : Site l, h * torusDist x y ≤ 5 / 4 * (w * torusDist x y) := fun x y => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhw (Nat.cast_nonneg _)
  -- the chart at the maximum
  obtain ⟨⟨s, hsF, hs1⟩, -⟩ := hW.max
  obtain ⟨c, hcn, hcs⟩ := hfam.dense s
  obtain ⟨hinj, hiso⟩ := chartMap_dist (N := N) hNl c
  have hiso' : ∀ x y : Site N, 4 * torusDist 0 x ≤ N → 4 * torusDist 0 y ≤ N →
      torusDist (chartMap c x) (chartMap c y) = torusDist x y := fun x y hx hy => by
    have h1 := ordCover_cen x
    have h2 := ordCover_cen y
    exact hiso x y (by omega) (by omega) (by omega) (by omega)
  have hpre : ∀ q : Site l, w * torusDist c q ≤ t + 7 / 2 → ∃ x : Site N, chartMap c x = q ∧
      4 * torusDist 0 x ≤ N ∧ torusDist 0 x = torusDist c q := fun q hq => by
    have h1 : 4 * torusDist c q ≤ N := by
      have h2 : w * ((4 * torusDist c q : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_left h2 hw0
    have h3 : 0 < N := NeZero.pos N
    obtain ⟨x, hx, hx'⟩ := ordCover_pre (N := N) c q (by omega)
    exact ⟨x, hx, by omega, hx'⟩
  have hcs' : w * torusDist c s ≤ 1 / 2 := (hle c s).trans hcs
  obtain ⟨a, haψ, ha4, ha0⟩ := hpre s (by linarith)
  have hin : ∀ x : Site N, w * torusDist a x ≤ t + 3 → 4 * torusDist 0 x ≤ N := fun x hx => by
    have h1 := ordCover_tri hw0.le 0 a x
    rw [ha0] at h1
    have h2 : w * ((4 * torusDist 0 x : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left h2 hw0
  have hN5 : 5 ≤ N := by
    have h1 : w * ((5 : ℕ) : ℝ) ≤ w * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hw0
  -- the equation on the chart
  obtain ⟨z, b, hz, heq⟩ := hpen c (fun x => w * torusDist a x ≤ t + 2)
    (fun x hx => by
      have h1 := ordCover_cen x
      have h2 := hin x (by linarith)
      constructor <;> omega)
    (fun x hx => by
      have h1 := failCol_rows hRF hSX hroot hres hW (x := chartMap c x) fun hmem => by
        have h2 := hsep s hsF _ hmem
        rw [← haψ] at h2
        have h3 := hge (chartMap c a) (chartMap c x)
        rw [hiso' a x ha4 (hin x (by linarith))] at h2 h3
        linarith [Real.add_one_le_exp (10 * t)]
      exact h1)
  obtain ⟨f, hf⟩ : ∃ f : Site N → ℂ, f = fun x => -((w : ℂ) ^ 2)⁻¹ *
      ((d.β : ℂ) * d.ν (chartMap c x) * W (chartMap c x)) := ⟨_, rfl⟩
  have heq' : ∀ x, w * torusDist a x ≤ t + 2 → annPen w 1 (dd / w ^ 2)
      (fun x : Site N => Z (chartMap c x) / w ^ 2) (fun x => W (chartMap c x)) x =
      b * pointMass w z x + f x := fun x hx => by rw [hf]; exact heq x hx
  obtain ⟨F, hF⟩ : ∃ F, F = 8 / 5 * Real.exp (-t + 2 * (δ₁ * t)) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hfF : ∀ x, ‖f x‖ ≤ F := fun x => by
    have h1 := failCol_force hW hh0 hu1 hβ hν (chartMap c x)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [hf, hF]
    simp only
    rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le,
      inv_mul_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : h ^ 2 ≤ 8 / 5 * w ^ 2 := by nlinarith
    calc Real.exp (-t + 2 * (δ₁ * t)) * h ^ 2
        ≤ Real.exp (-t + 2 * (δ₁ * t)) * (8 / 5 * w ^ 2) := by gcongr
      _ = _ := by ring
  have hFt : (2 * t + w) * F ≤ Real.exp (-(η * t)) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hF0) (hF ▸ Ht1)
    linarith
  -- the column with a cutoff
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℂ, v = fun x =>
      if w * torusDist a x ≤ t + 1 then W (chartMap c x) else 0 := ⟨_, rfl⟩
  have hv1 : ∀ x, w * torusDist a x ≤ t + 1 → v x = W (chartMap c x) := fun x hx => by
    rw [hv]; exact ite_eq_left hx
  have hv2 : ∀ x, ¬ w * torusDist a x ≤ t + 1 → v x = 0 := fun x hx => by
    rw [hv]; exact ite_eq_right hx
  have hself : w * torusDist a a ≤ t + 1 := by
    rw [ordCover_dist_self, Nat.cast_zero, mul_zero]
    linarith
  -- the sets on the chart
  have hQ : ∀ y : Site N, w * torusDist a y ≤ t + 1 → ∃ Q ∈ 𝒬 c, chartMap c y ∈ Q ∧
      ∀ x ∈ Q, h * torusDist (chartMap c y) x ≤ cρ / 4 / t := fun y hy => by
    obtain ⟨Q, hQ, hyQ, hQ'⟩ := hfam.cover c (chartMap c y) (by
      have h1 := ordCover_tri hh0.le c s (chartMap c y)
      have h2 := hge s (chartMap c y)
      nth_rewrite 2 [← haψ] at h2
      rw [hiso' a y ha4 (hin y (by linarith))] at h2
      linarith)
    refine ⟨Q, hQ, hyQ, fun x hx => (hQ' x hx).trans ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) ht0 htt
  choose! Q hQ1 hQ2 hQ3 using hQ
  have hρ1 : cρ / 4 / t ≤ 1 / 1600 :=
    (div_le_self (by positivity) (by linarith)).trans (by linarith)
  have hback : ∀ y : Site N, w * torusDist a y ≤ t + 1 → ∀ x ∈ Q y, ∃ x' : Site N,
      chartMap c x' = x ∧ 4 * torusDist 0 x' ≤ N ∧ w * torusDist y x' ≤ cρ / 4 / t := by
    intro y hy x hx
    have h1 := hQ3 y hy x hx
    have h2 := (hle (chartMap c y) x).trans h1
    have h3 := ordCover_tri hw0.le c s x
    have h4 := ordCover_tri hw0.le s (chartMap c y) x
    have h5 : torusDist s (chartMap c y) = torusDist a y := by
      rw [← haψ]
      exact hiso' a y ha4 (hin y (by linarith))
    rw [h5] at h4
    obtain ⟨x', hx', hx4, -⟩ := hpre x (by linarith)
    refine ⟨x', hx', hx4, ?_⟩
    rwa [← hx', hiso' y x' (hin y (by linarith)) hx4] at h2
  obtain ⟨P, hP⟩ : ∃ P : Site N → Finset (Site N), P = fun y =>
      if w * torusDist a y ≤ t + 1 then Finset.univ.filter fun x => chartMap c x ∈ Q y
      else {y} := ⟨_, rfl⟩
  have hP1 : ∀ y, w * torusDist a y ≤ t + 1 → ∀ x, x ∈ P y ↔ chartMap c x ∈ Q y := fun y hy x => by
    rw [hP]
    simp only [ite_eq_left hy, Finset.mem_filter, Finset.mem_univ, true_and]
  have hP2 : ∀ y, ¬ w * torusDist a y ≤ t + 1 → P y = {y} := fun y hy => by
    rw [hP]
    simp only [ite_eq_right hy]
  have hPy : ∀ y, y ∈ P y := fun y => by
    by_cases hy : w * torusDist a y ≤ t + 1
    · exact (hP1 y hy y).2 (hQ2 y hy)
    · rw [hP2 y hy]; exact Finset.mem_singleton_self y
  obtain ⟨Y, hY⟩ := hgood' c hcn
  have h1u : Real.exp (δ₁ * t) ≤ Real.exp (1 * (4 * t)) := Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨S', -, hS1, hS2⟩ := H N w u (dd / w ^ 2) (4 * t) Y
    (fun x => Z (chartMap c x) / w ^ 2) a z z b v f (Finset.univ.image P) hY hw0 hw2 hu1
    (by linarith) (by linarith) (by linarith)
    (fun x hx => by
      rw [← heq' x (by linarith)]
      refine ordCover_pen_congr fun y hy => hv1 y ?_
      have h1 := ordCover_tri hw0.le a x y
      have h2 : w * (torusDist x y : ℝ) ≤ w * 1 := by gcongr; exact_mod_cast hy
      linarith)
    (fun x hx => by
      rw [hv1 x (by linarith)]
      exact (hW.size.1 _).trans h1u)
    (by
      refine (ordCover_ball_sup hw0 (by linarith) hF0 a hfF).trans (le_trans (le_of_eq ?_)
        (hFt.trans (le_of_eq ?_)))
      · ring
      · ring_nf)
    (by rw [hv1 a hself, haψ, hs1])
    (fun y _ => by
      refine ⟨P y, Finset.mem_image_of_mem _ (Finset.mem_univ y), hPy y, fun x hx => ?_⟩
      by_cases hy : w * torusDist a y ≤ t + 1
      · obtain ⟨x', h1, -, h2⟩ := hback y hy _ ((hP1 y hy x).1 hx)
        rw [← hinj h1]
        exact h2.trans (le_of_eq (by field_simp))
      · rw [hP2 y hy] at hx
        rw [Finset.mem_singleton.1 hx, ordCover_dist_self, Nat.cast_zero, mul_zero]
        positivity)
  have hexp : Real.exp (-(η / 4 * (4 * t))) = Real.exp (-(η * t)) := by ring_nf
  rw [hexp] at hS2
  -- the number of sets
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊min 1 (2 * cl) * t'⌋₊ := ⟨_, rfl⟩
  have hkk : k ≤ ⌊cl * (4 * t)⌋₊ := by
    rw [hk]
    refine Nat.floor_le_floor ?_
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (2 * cl)) (show 0 ≤ t' by linarith)
    nlinarith
  have hS3 : ∀ i < k, ∃ y, P y = S' i := fun i hi => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hS1 i (hi.trans_le hkk))
    exact ⟨y, hy⟩
  choose! y hy using hS3
  have hlow : ∀ i < k, ∀ x ∈ P (y i), w * torusDist a x ≤ t + 1 ∧
      Real.exp (-(η * t)) ≤ ‖W (chartMap c x)‖ := fun i hi x hx => by
    have h1 := hS2.low i (hi.trans_le hkk) x (hy i hi ▸ hx)
    by_cases h2 : w * torusDist a x ≤ t + 1
    · rw [hv1 x h2] at h1
      exact ⟨h2, h1⟩
    · rw [hv2 x h2, norm_zero] at h1
      exact absurd h1 (not_le.2 (Real.exp_pos _))
  have hyg : ∀ i < k, w * torusDist a (y i) ≤ t + 1 := fun i hi => (hlow i hi _ (hPy _)).1
  -- the points of the selected sets
  have hpt : ∀ i < k, ∀ x ∈ Q (y i), ∃ x' : Site N, chartMap c x' = x ∧ x' ∈ S' i ∧
      w * torusDist a x' ≤ t + 1 ∧ Real.exp (-(η * t)) ≤ ‖W x‖ := fun i hi x hx => by
    obtain ⟨x', h1, -, -⟩ := hback (y i) (hyg i hi) x hx
    have h2 : x' ∈ P (y i) := (hP1 _ (hyg i hi) x').2 (h1.symm ▸ hx)
    obtain ⟨h3, h4⟩ := hlow i hi x' h2
    exact ⟨x', h1, hy i hi ▸ h2, h3, h1 ▸ h4⟩
  refine ⟨c, hcn, ⟨s, hsF, hcs⟩, ?_⟩
  rw [← hk]
  refine ⟨fun i => Q (y i), ⟨fun i => hQ1 _ (hyg i i.isLt), fun i i' hii => ?_,
    ordCover_primary hh0 (y := fun i => chartMap c (y i)) (fun i => hQ2 _ (hyg i i.isLt))
      (fun i x hx => (hQ3 _ (hyg i i.isLt) x hx).trans (by linarith)) (fun i i' hii => ?_)
      fun i i' => ?_⟩, fun i x hx => ?_⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨x₁, h1, h2, -, -⟩ := hpt i i.isLt x hx
    obtain ⟨x₂, h3, h4, -, -⟩ := hpt i' i'.isLt x hx'
    rw [← hinj (h1.trans h3.symm)] at h4
    have hne : (i : ℕ) ≠ i' := fun h => hii (Fin.ext h)
    have h5 := hS2.separate i (i.isLt.trans_le hkk) i' (i'.isLt.trans_le hkk) hne x₁ h2 x₁ h4
    rw [ordCover_dist_self, Nat.cast_zero, mul_zero] at h5
    have h6 : 0 < |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| :=
      abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne))
    linarith
  · refine le_trans ?_ (hle (chartMap c (y i)) (chartMap c (y i')))
    rw [hiso' _ _ (hin _ (by linarith [hyg i i.isLt])) (hin _ (by linarith [hyg i' i'.isLt]))]
    exact hS2.separate i (i.isLt.trans_le hkk) i' (i'.isLt.trans_le hkk) hii (y i)
      (hy i i.isLt ▸ hPy _) (y i') (hy i' i'.isLt ▸ hPy _)
  · have h1 := hge (chartMap c (y i)) (chartMap c (y i'))
    rw [hiso' _ _ (hin _ (by linarith [hyg i i.isLt]))
      (hin _ (by linarith [hyg i' i'.isLt]))] at h1 ⊢
    have h2 := ordCover_tri hw0.le (y i) a (y i')
    rw [ordCover_dist_comm (y i) a] at h2
    linarith [hyg i i.isLt, hyg i' i'.isLt]
  · obtain ⟨x', hxx, hxS, hxa, hxW⟩ := hpt i i.isLt x hx
    have hx4 := hin x' (by linarith)
    have hzx := (hS2.source i (i.isLt.trans_le hkk) x' hxS).1
    have hsx : torusDist s x = torusDist a x' := by
      rw [← haψ, ← hxx]
      exact hiso' a x' ha4 hx4
    have hcx := ordCover_tri hw0.le c s x
    rw [hsx] at hcx
    refine ⟨hxW, ?_, ?_, fun x₁ hx₁ => ?_⟩
    · by_contra hcon
      push Not at hcon
      have h1 := ordCover_tri hw0.le c x j
      have h2 := hle x j
      obtain ⟨z₀, hz₀, hz4, -⟩ := hpre j (by linarith)
      rw [← hxx, ← hz₀, hiso' x' z₀ hx4 hz4, ← hz z₀ hz₀, ordCover_dist_comm] at h2 hcon
      linarith
    · have h1 := ordCover_tri hh0.le c s x
      have h2 := hge s x
      rw [hsx] at h1 h2
      linarith
    · have h1 := hcell x x₁ hx₁
      have h2 := (hle x x₁).trans h1
      have h3 := ordCover_tri hw0.le c x x₁
      obtain ⟨y', hy', hy4, -⟩ := hpre x₁ (by linarith)
      rw [← hxx, ← hy', hiso' x' y' hx4 hy4] at h2
      have h4 := AnnGood.oscillation hY hCa.le hw0 hw2 (x := x') (y := y')
        (v := fun x => W (chartMap c x)) (f := f) (A := Real.exp (δ₁ * t)) (B := 1)
        (fun x₂ hx₂ => by
          have h5 := ordCover_tri hw0.le a x' x₂
          rw [heq' x₂ (by linarith), pointMass, ite_eq_right, mul_zero, zero_add]
          intro h6
          rw [h6, ordCover_dist_comm] at hx₂
          linarith)
        (fun x₂ _ => hW.size.1 _)
        (by
          refine (ordCover_ball_sup hw0 zero_le_one hF0 x' hfF).trans (le_trans ?_
            (hFt.trans (Real.exp_le_one_iff.2 (by linarith [mul_pos hη ht0]))))
          exact mul_le_mul_of_nonneg_right (by linarith) hF0)
        (by linarith)
      rw [← hxx, ← hy']
      refine h4.trans (le_trans ?_ Ht3)
      gcongr

end Charts

/-! ### The path at an ordinary level -/

section Path

variable {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {A₀ κ a ε N0 AF D : ℝ}
  {𝒞 : SiteFam}

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private theorem ordCover_mono (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

/-- The residual of a tile after the change at `i` is known at `i`. -/
private theorem ordCover_resid (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (x : TileIndex kt kt) :
    Measurable[gridPast (Q.nd 1)] fun ω => Q.R 1 ω x := by
  have h1 := (hQ.resid.meas.1 x).mono (gridPast_mono (ordCover_mono hQ (Nat.zero_le 1))) le_rfl
  have h2 := hQ.resid.meas.2.2 x
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
  refine Measurable.of_eval_matrix _ fun y z => ?_
  simp only [AsmPath.R, one_ne_zero, ite_false, Matrix.add_apply, Matrix.diagonal_apply]
  refine h1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply y).comp h2)
  · exact measurable_const

omit [NeZero l] in
/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem ordCover_sym_add {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

/-- The operator `A − ∑ R_a` after the change at `i` is real symmetric, §25.4
[sub:common-path-4]. -/
private theorem ordCover_sym (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : RealSym (tileOp (Q.R 1 ω) A) := by
  have hR : ∀ x, RealSym (Q.R 1 ω x) := fun x => by
    refine ordCover_sym_add (hQ.resid.real ω x).1 ⟨Matrix.IsHermitian.ext fun y z => ?_,
      fun y z => ?_⟩
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]
  have hS : RealSym (∑ x ∈ A, Q.R 1 ω x) :=
    Finset.sum_induction _ (RealSym (l := l)) (fun _ _ => ordCover_sym_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun x _ => hR x
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  unfold tileOp
  exact ⟨h0.1.sub hS.1, fun y z => by rw [Matrix.sub_apply, Complex.sub_im, h0.2, hS.2, sub_zero]⟩

/-- Two histories with the same past have the same values of every function of the past,
§25.5 [sub:common-path-5]. -/
private theorem ordCover_same {Ω β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {mp : MeasurableSpace Ω} {ω ω₀ : Ω} (h : ∀ B, MeasurableSet[mp] B → (ω ∈ B ↔ ω₀ ∈ B))
    {f : Ω → β} (hf : Measurable[mp] f) : f ω = f ω₀ :=
  (h _ (hf (measurableSet_singleton (f ω₀)))).2 rfl

/-- Two histories with the same past at a node from `i` on have the same residuals after the change
at `i`, §43.4 [sub:joint-4]. -/
private theorem ordCover_resid_eq (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {k : ℕ} (hk : Q.nd 1 ≤ k)
    {ω ω₀ : GridSpace (Site l) n Ωs} (h : ∀ G, MeasurableSet[gridPast k] G → (ω ∈ G ↔ ω₀ ∈ G)) :
    Q.R 1 ω = Q.R 1 ω₀ := by
  funext b
  ext x z
  have h1 : Measurable[gridPast k] fun ω => Q.R 1 ω b x z := by
    have h2 := (ordCover_resid hQ b).mono (gridPast_mono hk) le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact h2.eval_matrix
  exact ordCover_same h h1

/-- Two histories with the same past at a node from the level `r` on have the same outstanding set
before the level, §31.2. -/
private theorem ordCover_out_eq (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ}
    (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) {k : ℕ} (hk : Q.nd r ≤ k) {ω ω₀ : GridSpace (Site l) n Ωs}
    (h : ∀ G, MeasurableSet[gridPast k] G → (ω ∈ G ↔ ω₀ ∈ G)) :
    Q.out K H ω (r - 1) = Q.out K H ω₀ (r - 1) := by
  have h1 := AsmPath.out_past hQ hu (r := r - 1) (by omega) (Q.out K H ω₀ (r - 1))
  rw [Nat.sub_add_cancel hr1] at h1
  exact (h _ (gridPast_mono hk _ h1)).2 rfl

/-- The outstanding tiles after every level have a positive charge, §31.2. -/
private theorem ordCover_out_pos (ω : GridSpace (Site l) n Ωs) :
    ∀ k, ∀ b ∈ Q.out K H ω k, 0 < Q.B ω b := by
  classical
  intro k
  induction k with
  | zero =>
    intro b hb
    simp only [AsmPath.out, Finset.mem_filter] at hb
    exact hb.2
  | succ k ih =>
    intro b hb
    simp only [AsmPath.out] at hb
    exact ih b (Finset.mem_filter.1 hb).1

/-- The operator of the leg that ends at the level `r`, §43.4 [sub:joint-4]. -/
private theorem ordCover_op {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ lastLevel)
    (ω : GridSpace (Site l) n Ωs) :
    Q.op K H r ω = tileOp (Q.R 1 ω) (Q.out K H ω (r - 1)) := by
  rw [AsmPath.op, AsmPath.left, min_eq_right hr1]
  simp only [hr, ↓reduceIte]

/-- The width, the mass and the resolvent of a state of the path, §25.4 [sub:common-path-4]. -/
private theorem ordCover_st (j : ℕ) (A : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    (Q.stAt H 1 j A ω).β = 1 / H.u * Real.exp (-gridTime Q.g j) ∧
      (Q.stAt H 1 j A ω).m = 1 / (1 / H.u) ∧
      (Q.stAt H 1 j A ω).G = (fieldPencil (respHam' (tileOp (Q.R 1 ω) A)
        (nativeX Q.g (1 / H.u) Q.n₀ j ω)) (4 - H.d) (Q.stAt H 1 j A ω).β
          (Q.stAt H 1 j A ω).ν)⁻¹ :=
  ⟨rfl, rfl, rfl⟩

/-- The width of a state of the path at the physical time `t` is `h²e^{−t}/u`, (15.4)
[eq:dictionary]. -/
private theorem ordCover_beta (hh : 0 < H.h) {j : ℕ} {t : ℝ} (ht : physTime Q.g H.h j = t)
    (A : Finset (TileIndex kt kt)) (ω : GridSpace (Site l) n Ωs) :
    (Q.stAt H 1 j A ω).β = H.h ^ 2 * Real.exp (-t) / H.u := by
  rw [(ordCover_st j A ω).1, ← ht, physTime]
  have e : Real.exp (-(gridTime Q.g j + 2 * Real.log H.h)) * H.h ^ 2 =
      Real.exp (-gridTime Q.g j) := by
    have e2 : H.h ^ 2 = Real.exp (2 * Real.log H.h) := by
      rw [← Real.log_rpow hh, Real.exp_log (by positivity)]; norm_cast
    rw [e2, ← Real.exp_add]; ring_nf
  rw [← e]
  ring

/-- The mass scale of a state of the path is `u`. -/
private theorem ordCover_m (j : ℕ) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : (Q.stAt H 1 j A ω).m = H.u := by
  rw [(ordCover_st j A ω).2.1, one_div_one_div]

/-- At a state of the domain the root is positive and `G` is its resolvent, so the state is a
positive solution, §25.5 [sub:common-path-5]. -/
private theorem ordCover_src (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {j : ℕ}
    {A : Finset (TileIndex kt kt)} {ω : GridSpace (Site l) n Ωs}
    (h : nodePt Q.g H.u Q.n₀ j ω ∈ rootDomain' (tileOp (Q.R 1 ω) A) (4 - H.d) (1 / H.u)) :
    SrcRoot (Q.stAt H 1 j A ω) := by
  have hH := ordCover_sym hQ A ω
  have hZ : RealSym (respHam' (tileOp (Q.R 1 ω) A) (nativeX Q.g (1 / H.u) Q.n₀ j ω)) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases hxz : x = z
    · subst hxz
      simp
    · simp [diagonal_apply_ne _ hxz]
  obtain ⟨q, hq⟩ := h.choose_spec
  have hν : (Q.stAt H 1 j A ω).ν = h.choose := by
    unfold AsmPath.stAt nodeSt stateData' rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  have hroot : IsPositiveRoot (respHam' (tileOp (Q.R 1 ω) A) (nativeX Q.g (1 / H.u) Q.n₀ j ω))
      (4 - H.d) (Q.stAt H 1 j A ω).β (Q.stAt H 1 j A ω).ν := by
    rw [hν]
    exact hq.1
  have hβ : 0 < (Q.stAt H 1 j A ω).β := by
    rw [(ordCover_st j A ω).1]
    positivity
  have hm : 0 < (Q.stAt H 1 j A ω).m := by
    rw [ordCover_m]
    exact hu
  have hres := (ordCover_st (Q := Q) (H := H) j A ω).2.2
  obtain ⟨hL, hC⟩ := Anderson2D.Stage.conjPassiveCol_lap (Q.stAt H 1 j A ω)
    ⟨hβ, hm, _, _, hZ, hroot, hres⟩
  refine ⟨hm, hβ, fun x => hroot.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hres]
    exact hroot.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- What the left limit at the level `r` gives at the node of the level: the root, the cap and the
high moment (15.1) [eq:F35], §43.4 [sub:joint-4]. -/
private theorem ordCover_left {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ lastLevel)
    {ω : GridSpace (Site l) n Ωs}
    (h : Q.LeftState K H r ω) :
    nodePt Q.g H.u Q.n₀ (Q.nd (r + 1)) ω ∈
        rootDomain' (tileOp (Q.R 1 ω) (Q.out K H ω (r - 1))) (4 - H.d) (1 / H.u) ∧
      (∀ x z, Real.log (2 + (‖(Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G x z‖ +
        1 / (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).y x)) ≤
          K.bl H.u Q.τ r (Q.t H (r + 1))) ∧
      (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).J (2 * K.k r) ≤ K.Chl r := by
  unfold AsmPath.LeftState at h
  rw [ordCover_op hr1 hr] at h
  exact ⟨h.root, h.cap, h.high.1⟩

/-- The residual of a tile after the change at `i` is real symmetric, §25.4 [sub:common-path-4]. -/
private theorem ordCover_realR (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    (b : TileIndex kt kt) : RealSym (Q.R 1 ω b) := by
  have h := ordCover_sym hQ {b} ω
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  have e : Q.R 1 ω b = Anderson2D.hopping l - tileOp (Q.R 1 ω) {b} := by
    rw [tileOp, Finset.sum_singleton, sub_sub_cancel]
  rw [e]
  exact ⟨h0.1.sub h.1, fun y z => by rw [Matrix.sub_apply, Complex.sub_im, h0.2, h.2, sub_zero]⟩

/-- The residual of a set of tiles is real symmetric. -/
private theorem ordCover_realPt (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    (S : Finset (TileIndex kt kt)) : RealSym (tilePt (Q.R 1 ω) S) :=
  Finset.sum_induction _ (RealSym (l := l)) (fun _ _ => ordCover_sym_add)
    ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun b _ => ordCover_realR hQ ω b

/-- The residual of a tile is supported on the tile. -/
private theorem ordCover_suppR (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    (b : TileIndex kt kt) (x z : Site l) (h : Q.R 1 ω b x z ≠ 0) :
    x ∈ Q.Fa b ∧ z ∈ Q.Fa b := by
  obtain ⟨h1, h2, -⟩ := hQ.resid.supp ω b
  simp only [AsmPath.R, one_ne_zero, ite_false, Matrix.add_apply] at h
  by_cases hR : Q.Rs ω b x z = 0
  · rw [hR, zero_add] at h
    by_cases hxz : x = z
    · subst hxz
      rw [Matrix.diagonal_apply_eq] at h
      have h3 : Q.Pe ω b x ≠ 0 := fun h4 => h (by rw [h4, Complex.ofReal_zero])
      have h4 := h2 x (Or.inr h3)
      exact ⟨h4, h4⟩
    · exact absurd (Matrix.diagonal_apply_ne _ hxz) h
  · exact h1 x z hR

end Path

/-- An ordinary scale is a power of `u`, (31.3) [eq:R3]. -/
private theorem ordCover_scale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ordScale u n = u ^ ((1 / 10000 : ℝ) * (13 / 10 + ordRate * ((n : ℝ) - 1))) := by
  unfold ordScale scaleD
  rw [← Real.rpow_mul hu.le]

/-- The first ordinary scale, (31.3) [eq:R3]. -/
private theorem ordCover_scale_one {u : ℝ} (hu : 0 < u) :
    ordScale u 1 = u ^ (13 / 100000 : ℝ) := by
  rw [ordCover_scale_eq hu]
  congr 1
  norm_num

/-- The last ordinary scale is `uD^{−0.04}`, (31.3) [eq:R3]. -/
private theorem ordCover_scale_top {u : ℝ} (hu : 0 < u) :
    ordScale u numOrd = u ^ (1 - 4 / 1000000 : ℝ) := by
  rw [ordCover_scale_eq hu]
  congr 1
  unfold ordRate numOrd
  push_cast
  norm_num

/-- The ordinary scales increase, (31.3) [eq:R3]. -/
private theorem ordCover_scale_mono {u : ℝ} (hu : 1 ≤ u) {m n : ℕ} (h : m ≤ n) :
    ordScale u m ≤ ordScale u n := by
  have h1 : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu (by norm_num)
  have h2 : (0 : ℝ) ≤ ordRate := by unfold ordRate; norm_num
  have h3 : (m : ℝ) ≤ n := by exact_mod_cast h
  have h4 : ordRate * ((m : ℝ) - 1) ≤ ordRate * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  unfold ordScale
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- The last ordinary time, rounded up, is below every fixed part of `u`, (31.3) [eq:R3]. -/
private theorem ordCover_top_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, ordScale u numOrd + 1 ≤ c * u := by
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 1000000 by norm_num)).eventually
    (ge_mem_nhds (half_pos hc))
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop (2 / c)]
    with u h2 h3 h4
  have hu : 0 < u := by linarith
  have e : ordScale u numOrd = u * u ^ (-(4 / 1000000) : ℝ) := by
    rw [ordCover_scale_top hu, sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
  have h5 : u * u ^ (-(4 / 1000000) : ℝ) ≤ u * (c / 2) := mul_le_mul_of_nonneg_left h2 hu.le
  have h6 : 2 ≤ u * c := (div_le_iff₀ hc).1 h4
  rw [e]
  linarith

/-- The chart of side `chartNum` has a scaled side in `[6t, 8t]` for a mesh at most one, §43.4
[sub:joint-4]. -/
private theorem ordCover_side {u M t : ℝ} (ha0 : 0 < annH u M) (ha1 : annH u M ≤ 1) (ht : 1 ≤ t) :
    6 * t ≤ annH u M * chartNum u M t ∧ annH u M * chartNum u M t ≤ 8 * t := by
  have h0 : 0 ≤ 6 * t / annH u M := div_nonneg (by linarith) ha0.le
  have h1 := Nat.le_ceil (6 * t / annH u M)
  have h2 := Nat.ceil_lt_add_one h0
  have e : annH u M * (6 * t / annH u M) = 6 * t := mul_div_cancel₀ _ ha0.ne'
  have hN : (chartNum u M t : ℝ) = (⌈6 * t / annH u M⌉₊ : ℝ) + 1 := by
    rw [chartNum, Nat.cast_add, Nat.cast_one]
  rw [hN]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [e] at h3
    linarith
  · have h3 := mul_le_mul_of_nonneg_left h2.le ha0.le
    rw [mul_add, e, mul_one] at h3
    linarith

/-- A part of `A` is the part of each of its elements. -/
private theorem ordCover_part_eq {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a : α} (ha : a ∈ P) : partOf G A a = P := by
  classical
  have := Fintype.ofFinite α
  have haA : a ∈ A := ((partsIn_partition G A).1 a).2 ⟨P, hP, ha⟩
  have hself : a ∈ partOf G A a := by
    unfold partOf
    exact Finset.mem_filter.2 ⟨haA, haA, haA, SimpleGraph.Reachable.refl _⟩
  have hQ : partOf G A a ∈ partsIn G A := by
    unfold partsIn
    exact Finset.mem_image_of_mem _ haA
  by_contra h
  exact Finset.disjoint_left.1 ((partsIn_partition G A).2.1 hQ hP h) hself ha

/-- A part of `A` holds the neighbours in `A` of its elements. -/
private theorem ordCover_part_adj {α : Type*} [Finite α] {G : SimpleGraph α} {A P : Finset α}
    (hP : P ∈ partsIn G A) {a b : α} (ha : a ∈ P) (hb : b ∈ A) (h : G.Adj a b) : b ∈ P := by
  classical
  have := Fintype.ofFinite α
  have haA : a ∈ A := ((partsIn_partition G A).1 a).2 ⟨P, hP, ha⟩
  rw [← ordCover_part_eq hP ha]
  unfold partOf
  have hind : (G.induce (A : Set α)).Adj ⟨a, haA⟩ ⟨b, hb⟩ := h
  exact Finset.mem_filter.2 ⟨hb, haA, hb, hind.reachable⟩

/-- An element of `A` outside a part of the graph of the level `m` is at distance more than
`e^{10T_m}` from the part, §25.4 [sub:common-path-4]. -/
private theorem ordCover_apart {α : Type*} [Fintype α] {Λ : LevelData} {ds : α → α → ℝ} {B : α → ℝ}
    {m : ℕ} {A P : Finset α} (hP : P ∈ partsIn (actGraph Λ ds B m) A) {a b : α} (ha : a ∈ P)
    (hb : b ∈ A) (hbP : b ∉ P) : Real.exp (10 * Λ.time m) < ds a b := by
  by_contra h
  have hab : a ≠ b := fun e => hbP (e ▸ ha)
  have hadj : (actGraph Λ ds B m).Adj a b := by
    unfold actGraph distGraph
    rw [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
    exact Or.inl ⟨hab, Or.inl (not_lt.1 h)⟩
  exact hbP (ordCover_part_adj hP ha hb hadj)

/-- The first norm of a signed block with columns of squared first norms summing to at most `M` is
at most `M`, (32.3) [eq:L8]. -/
private theorem ordCover_block {N : ℕ} {M : ℝ} {F : Finset (Site l)}
    {R : Matrix (Site l) (Site l) ℂ}
    {W : Matrix (Site l) (Fin N) ℝ} {s : Fin N → ℝ} {r : ℕ} (h : BlockCols M F R W s r) :
    ∑ x, ∑ z, ‖R x z‖ ≤ M := by
  have e : ∀ x z, R x z = ∑ i, ((W x i * s i * W z i : ℝ) : ℂ) := fun x z => by
    rw [h.eq, toC, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have h1 : ∀ x z, ‖R x z‖ ≤ ∑ i, |W x i| * |W z i| := fun x z => by
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    have := h.coeff i
    have h2 := abs_nonneg (W x i)
    have h3 := abs_nonneg (W z i)
    nlinarith [mul_nonneg h2 h3]
  calc ∑ x, ∑ z, ‖R x z‖ ≤ ∑ x, ∑ z, ∑ i, |W x i| * |W z i| :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => h1 x z
    _ = ∑ i, (∑ x, |W x i|) ^ 2 := by
        symm
        simp only [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ M := h.cols

/-- At `t ≥ u^{e₀}` and large `u`, a constant, a power of `u` and `t + 1` are below the exponential
`e^{ct}`, (25.8) [eq:G102]. -/
private theorem ordCover_pow (e₀ c K B : ℝ) (he : 0 < e₀) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u t : ℝ, u₀ ≤ u → u ^ e₀ ≤ t →
      1 ≤ t ∧ B ≤ c * t ∧ u ^ K ≤ Real.exp (c * t) ∧ t + 1 ≤ Real.exp (c * t) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈1 / e₀⌉₊ := ⟨_, rfl⟩
  have hne : 1 ≤ e₀ * n := by
    have h1 : 1 / e₀ ≤ n := hn ▸ Nat.le_ceil _
    rwa [div_le_iff₀' he] at h1
  have hn0 : n ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, mul_zero] at hne
    linarith
  have hKn : 0 ≤ K * n := mul_nonneg hK (Nat.cast_nonneg _)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = c / (2 * (K * n + 1)) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := hc₁ ▸ div_pos hc (by positivity)
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_log_id_atTop.bound hc₁0).and
      ((Filter.eventually_ge_atTop (2 / c)).and ((Filter.eventually_ge_atTop (B / c)).and
        (Filter.eventually_ge_atTop (1 : ℝ)))))
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop he).eventually_ge_atTop T0).and (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨max u₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun u t hu ht => ?_⟩
  obtain ⟨hue, hu2⟩ := hu₁ u ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨h1, h2, h3, ht1⟩ := hT0 t (hue.trans ht)
  have ht0 : 0 < t := by linarith
  have hlt : Real.log t ≤ c₁ * t := by
    rwa [id_eq, Real.norm_of_nonneg (Real.log_nonneg ht1), Real.norm_of_nonneg ht0.le] at h1
  have huQ : u ≤ t ^ n := by
    have h4 : u ^ (1 : ℝ) ≤ u ^ (e₀ * n) := Real.rpow_le_rpow_of_exponent_le hu1 hne
    rw [Real.rpow_one, Real.rpow_mul_natCast hu0.le] at h4
    exact h4.trans (pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) ht n)
  have hlu : Real.log u ≤ n * (c₁ * t) := by
    refine (Real.log_le_log hu0 huQ).trans ?_
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg _)
  have hc₁c : (K * n + 1) * c₁ = c / 2 := by
    rw [hc₁]; field_simp
  have hct : 2 ≤ c * t := by rwa [div_le_iff₀ hc, mul_comm] at h2
  refine ⟨ht1, by rwa [div_le_iff₀ hc, mul_comm] at h3, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 ?_
    have h5 : Real.log u * K ≤ n * (c₁ * t) * K := mul_le_mul_of_nonneg_right hlu hK
    have h6 : n * (c₁ * t) * K ≤ c * t / 2 := by
      have h7 : K * n * c₁ ≤ c / 2 := by nlinarith
      nlinarith
    linarith
  · have h5 : t ≤ Real.exp (c * t / 2) := by
      have h6 : Real.log t ≤ c * t / 2 := by
        refine hlt.trans ?_
        have h7 : c₁ ≤ c / 2 := by nlinarith
        nlinarith
      calc t = Real.exp (Real.log t) := (Real.exp_log ht0).symm
        _ ≤ _ := Real.exp_le_exp.2 h6
    have h6 : 2 ≤ Real.exp (c * t / 2) := by linarith [Real.add_one_le_exp (c * t / 2)]
    have e : Real.exp (c * t) = Real.exp (c * t / 2) * Real.exp (c * t / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    nlinarith

/-- The logarithm of the net against the cost of a level: `C(τ + τ²u^{−a} + log u) ≤ δτ²/log(2 + τ)`
for `u^{0.0001} ≤ τ ≤ u` and large `u`, (31.3) [eq:R3]. -/
private theorem ordCover_cost (C δ a : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (ha : 0 < a)
    (ha1 : a ≤ 1 / 10000) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u τ : ℝ, u₀ ≤ u → u ^ (1 / 10000 : ℝ) ≤ τ → τ ≤ u →
      C * (τ + τ * (τ * u ^ (-a)) + Real.log u) ≤ δ * (τ ^ 2 / Real.log (2 + τ)) := by
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min δ 1 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := hδ' ▸ lt_min hδ one_pos
  have hδ'1 : δ' ≤ δ := hδ' ▸ min_le_left _ _
  have hδ'2 : δ' ≤ 1 := hδ' ▸ min_le_right _ _
  obtain ⟨k, hk⟩ : ∃ k, k = δ' / (6 * (C + 1)) := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ div_pos hδ'0 (by positivity)
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one (by positivity)]
    linarith
  have hkC : 6 * (C + 1) * k = δ' := by rw [hk]; field_simp
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (((isLittleO_log_rpow_atTop ha).bound hk0).and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨max u₁ 3, by linarith [le_max_right u₁ 3], fun u τ hu hτ hτu => ?_⟩
  obtain ⟨h1, hu3⟩ := hu₁ u ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hL3 : Real.log 3 ≤ Real.log u := Real.log_le_log (by norm_num) hu3
  have hL31 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hL : 1 ≤ Real.log u := hL31.trans hL3
  have hua : 0 < u ^ a := Real.rpow_pos_of_pos hu0 _
  have hLk : Real.log u ≤ k * u ^ a := by
    rwa [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hua.le] at h1
  have huaτ : u ^ a ≤ τ := (Real.rpow_le_rpow_of_exponent_le hu1 ha1).trans hτ
  have hτ0 : 0 < τ := hua.trans_le huaτ
  have hLτ : Real.log u ≤ k * τ := hLk.trans (mul_le_mul_of_nonneg_left huaτ hk0.le)
  have hl2 : 0 < Real.log (2 + τ) := Real.log_pos (by linarith)
  have hl2L : Real.log (2 + τ) ≤ 2 * Real.log u := by
    have h2 : Real.log (2 + τ) ≤ Real.log (3 * u) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hu0.ne'] at h2
    linarith
  have hneg : u ^ (-a) * u ^ a = 1 := by
    rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero]
  have hun : 0 < u ^ (-a) := Real.rpow_pos_of_pos hu0 _
  rw [mul_div_assoc', le_div_iff₀ hl2]
  have hC1 : C ≤ C + 1 := by linarith
  have hS : 0 ≤ τ + τ * (τ * u ^ (-a)) + Real.log u := by positivity
  calc C * (τ + τ * (τ * u ^ (-a)) + Real.log u) * Real.log (2 + τ)
      ≤ (C + 1) * (τ + τ * (τ * u ^ (-a)) + Real.log u) * (2 * Real.log u) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hC1 hS) hl2L hl2.le (by positivity)
    _ = 2 * (C + 1) * (τ * Real.log u + τ * τ * (u ^ (-a) * Real.log u) +
          Real.log u * Real.log u) := by ring
    _ ≤ 2 * (C + 1) * (τ * (k * τ) + τ * τ * k + (k * τ) * (k * τ)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left hLτ hτ0.le
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc u ^ (-a) * Real.log u ≤ u ^ (-a) * (k * u ^ a) :=
                mul_le_mul_of_nonneg_left hLk hun.le
            _ = k := by rw [mul_left_comm, hneg, mul_one]
        · exact mul_self_le_mul_self (by linarith) hLτ
    _ ≤ 2 * (C + 1) * (3 * k * τ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : k * k ≤ k := by nlinarith
        nlinarith [sq_nonneg τ]
    _ = δ' * τ ^ 2 := by rw [← hkC]; ring
    _ ≤ δ * τ ^ 2 := mul_le_mul_of_nonneg_right hδ'1 (sq_nonneg τ)

/-- The net of §25.5 [sub:common-path-5] for one part at the state of the base: its logarithm is at
most `C(t + tr + log u)` for a residual of rank at most `r`, and it contains a vector within
`e^{−2t}` of every source of a failure. -/
private theorem ordCover_net (e₀ Cc Cd κ : ℝ) (he : 0 < e₀) (hCc : 0 < Cc) (hκ : 0 ≤ κ) :
    ∃ C ε u₀ : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N]
      (u T M dd h t α r : ℝ) (Fa : TileIndex kt kt → Finset (Site l))
      (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ) (X S : Finset (TileIndex kt kt))
      (Z : Site l → ℝ) (d : RespData l) (net : Finset (Site l)),
      u₀ ≤ u → NatScale ε l u h (4 - dd) T → EdgeGrid u T M dd h → u ^ e₀ ≤ t → 1 ≤ t → t ≤ T →
      5 * t ≤ annH u M * N → annH u M * N ≤ 8 * t → N ≤ l → 0 < α → α ≤ 1 / 100 →
      (∀ a, RealSym (R a)) → (∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) → S ⊆ X →
      (∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S), Real.exp (10 * t) < h * torusDist x z) →
      SrcRoot d → d.β = h ^ 2 * Real.exp (-t) / u →
      d.G = (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) → ChartsGood N Cc u M dd net Z →
      (∀ x, ∃ c ∈ net, h * torusDist c x ≤ 1 / 2) →
      h ^ 2 * ((freezeReg h t (tileReg Fa S)).card : ℝ) ≤ u ^ Cd →
      RealSym (tilePt R S) → ((tilePt R S).rank : ℝ) ≤ r →
      (∀ a, h ^ 2 * ((Fa a).card : ℝ) ≤ 9 * u ^ (2 * κ)) →
      (∀ a, ∀ x ∈ Fa a, ∀ y ∈ Fa a, h * torusDist x y ≤ u ^ κ) → (S.card : ℝ) ≤ u →
      ∃ 𝒩 : Finset (Site l → ℂ),
        (𝒩.card : ℝ) ≤ Real.exp (C * (t + t * r + Real.log u)) ∧
        ∀ j, (∃ s ∈ tileReg Fa S, h * torusDist j s ≤ 10 * Real.exp (3 * t)) →
          ∀ (μ' : ℝ) (W' : Site l → ℂ), 0 ≤ μ' → μ' ≤ Real.exp (t / 2) →
            ∑ x, ‖(Pi.single j (μ' : ℂ) - tilePt R S *ᵥ W' : Site l → ℂ) x‖ ≤
              Real.exp (t / 2) →
            ∃ ξ₀ ∈ 𝒩, pairSq d h (freezeReg h t (tileReg Fa S))
              (Pi.single j (μ' : ℂ) - tilePt R S *ᵥ W' - ξ₀) ≤ Real.exp (-(4 * t)) := by
  classical
  obtain ⟨C, u₁, hC, hu₁, RN⟩ := range_net' e₀ (2 * κ + 90) Cd he
  obtain ⟨ε, hε, QH⟩ := quotient_holder' e₀ Cc Cd he hCc
  refine ⟨C, ε, max u₁ 1, hC, hε, ?_⟩
  intro l kt N _ _ _ u T M dd h t α r Fa R X S Z d net hu hs hg hte ht1 htT hN5 hN8 hNl hα hα1
    hreal hsupp hSX hsep hd hβ hG hcap hCG hdense harea hΔ hrk hFa hdiam hS
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hh0, hh1⟩ := hs.base.mesh
  obtain ⟨N₀, hN₀, -, hN₀'⟩ := site_net (Fa := Fa) ⟨hh0, hh1⟩ hu1 hκ ht1 hFa hdiam S
  have hNc : (N₀.card : ℝ) ≤ Real.exp ((2 * κ + 90) * (t + Real.log u)) := by
    refine hN₀.trans ?_
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
    calc (S.card : ℝ) * (9 * u ^ (2 * κ) * Real.exp (80 * t))
        ≤ Real.exp (Real.log u) * (Real.exp 8 * Real.exp (Real.log u * (2 * κ)) *
            Real.exp (80 * t)) := by
          rw [Real.exp_log hu0, ← Real.rpow_def_of_pos hu0]
          gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_nonneg hκ (by linarith : (0 : ℝ) ≤ t)]
  obtain ⟨𝒩, h𝒩, hnet⟩ := RN l u h t r α (tilePt R S) d (freezeReg h t (tileReg Fa S)) N₀
    (Finset.univ.filter fun j => ∃ s ∈ tileReg Fa S, h * torusDist j s ≤ 10 * Real.exp (3 * t))
    ((le_max_left _ _).trans hu) hh0 hh1 hte hα hα1 hd hcap harea hΔ hrk hNc
    fun j hj => by
      have hj' := (Finset.mem_filter.1 hj).2
      obtain ⟨y, hy, hjy⟩ := hN₀' j hj'
      refine ⟨y, hy, fun o p' hop hker => ?_⟩
      exact QH l kt N u T M dd h t α Fa R X S Z d net (freezeReg h t (tileReg Fa S)) o p' j y
        hs hg hte htT hN5 hN8 hNl hα hα1 hreal hsupp hSX hsep hd hβ hG hcap hCG hdense harea hop
        hker hj' hjy
  exact ⟨𝒩, h𝒩, fun j hj => hnet j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩

/-- The square root of `l2sq` is the Euclidean norm, §25.5 [sub:common-path-5]. -/
private theorem ordCover_jlp {l : ℕ} [NeZero l] (v : Site l → ℂ) :
    Real.sqrt (l2sq v) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The triangle inequality for the scaled distance on the torus, §2 [sec:results]. -/
private theorem ordCover_jtri {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 ≤ h) (x y z : Site l) :
    h * torusDist x z ≤ h * torusDist x y + h * torusDist y z := by
  have hc : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  have ht : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [hc a b, hc b c, hc a c]
    refine (ZMod.natAbs_min_of_le_div_two l _ ((a - b).valMinAbs + (b - c).valMinAbs)
      (by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]; ring)
      (ZMod.natAbs_valMinAbs_le _)).trans (Int.natAbs_add_le _ _)
  have h1 : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le ((ht x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((ht x.2 y.2 z.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hh

/-- The distance on the torus is symmetric, §2 [sec:results]. -/
private theorem ordCover_jcomm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- At most `2m + 1` classes are within distance `m` of a class, §2 [sec:results]. -/
private theorem ordCover_jcyc_ball {l : ℕ} [NeZero l] (x : ZMod l) (m : ℕ) (s : Finset (ZMod l))
    (hs : ∀ z ∈ s, cyclicDist x z ≤ m) : s.card ≤ 2 * m + 1 := by
  classical
  have h1 : ∀ z ∈ s, z ∈ ((Finset.range (m + 1)).image fun j : ℕ => x - (j : ZMod l)) ∪
      ((Finset.range m).image fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l)) := fun z hz => by
    have h2 := hs z hz
    unfold cyclicDist at h2
    rcases min_le_iff.1 h2 with h3 | h3
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x - z).val,
        Finset.mem_range.2 (by omega), ?_⟩)
      rw [ZMod.natCast_zmod_val]; ring
    · by_cases h0 : (z - x).val = 0
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩)
        rw [ZMod.val_eq_zero, sub_eq_zero] at h0
        rw [h0]; simp
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(z - x).val - 1,
          Finset.mem_range.2 (by omega), ?_⟩)
        rw [show (z - x).val - 1 + 1 = (z - x).val by omega, ZMod.natCast_zmod_val]; ring
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_image_le (s := Finset.range (m + 1)) (f := fun j : ℕ => x - (j : ZMod l))
  have h3 := Finset.card_image_le (s := Finset.range m)
    (f := fun j : ℕ => x + ((j + 1 : ℕ) : ZMod l))
  rw [Finset.card_range] at h2 h3
  omega

/-- A set in a ball of scaled radius `ρ ≥ h` has scaled area at most `9ρ²`, §2 [sec:results]. -/
private theorem ordCover_jball {l : ℕ} [NeZero l] {h ρ : ℝ} (hh : 0 < h) (hρ : h ≤ ρ) (x : Site l)
    (F : Finset (Site l)) (hF : ∀ z ∈ F, h * torusDist x z ≤ ρ) :
    h ^ 2 * (F.card : ℝ) ≤ 9 * ρ ^ 2 := by
  have hD : 1 ≤ ρ / h := (one_le_div hh).2 hρ
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.le_floor (by exact_mod_cast hD)
  have hmD : (m : ℝ) ≤ ρ / h := hm ▸ Nat.floor_le (by linarith)
  have hd : ∀ z ∈ F, torusDist x z ≤ m := fun z hz => by
    rw [hm]
    exact Nat.le_floor ((le_div_iff₀ hh).2 (by linarith [hF z hz]))
  have h1 : (F.image Prod.fst).card ≤ 2 * m + 1 := ordCover_jcyc_ball x.1 m _ fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact le_trans (le_max_left _ _) (hd y hy)
  have h2 : (F.image Prod.snd).card ≤ 2 * m + 1 := ordCover_jcyc_ball x.2 m _ fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact le_trans (le_max_right _ _) (hd y hy)
  have h3 : F.card ≤ (3 * m) * (3 * m) := by
    refine (Finset.card_le_card Finset.subset_product).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (h1.trans (by omega)) (h2.trans (by omega))
  have h4 : (F.card : ℝ) ≤ 9 * (ρ / h) ^ 2 := by
    refine (show (F.card : ℝ) ≤ 9 * (m : ℝ) ^ 2 by exact_mod_cast h3.trans_eq (by ring)).trans ?_
    gcongr
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg h)).trans_eq ?_
  field_simp

/-- The set of the sites within `4t` of the region, §25.5 [sub:common-path-5]. -/
private theorem ordCover_jmem {l : ℕ} [NeZero l] {h t : ℝ} {F : Finset (Site l)} {x : Site l} :
    x ∈ freezeReg h t F ↔ ∃ s ∈ F, h * torusDist x s ≤ 4 * t := by
  classical
  simp [freezeReg]

/-- The Ward identity, column by column, at a positive solution, §25.5 [sub:common-path-5]. -/
private theorem ordCover_jward {l : ℕ} [NeZero l] {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    (x : Site l) : ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 = d.y x := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = (Anderson2D.Stage.realL d).map Complex.ofReal - Complex.I • 1 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hCu : IsUnit d.C.det := by
    by_contra h
    rw [nonsing_inv_apply_not_isUnit _ h, hM] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp at this
  have hMC : M * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hCu
  have hward : ∀ v, l2sq v = (star (M *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hLH : ((Anderson2D.Stage.realL d).map Complex.ofReal).IsHermitian := by
      refine IsHermitian.ext fun x z => ?_
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hL.apply]
    have e2 : (star (((Anderson2D.Stage.realL d).map Complex.ofReal) *ᵥ v) ⬝ᵥ v).im = 0 := by
      have h := hLH.im_star_dotProduct_mulVec_self v
      rw [star_mulVec, hLH.eq, ← dotProduct_mulVec]
      exact h
    have e3 : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul, sub_dotProduct,
      smul_dotProduct, e3, Complex.sub_im, e2, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  have h1 : M *ᵥ (d.C *ᵥ Pi.single x 1) = Pi.single x 1 := by
    rw [mulVec_mulVec, hMC, one_mulVec]
  have h2 := hward (d.C *ᵥ Pi.single x 1)
  rw [h1, ← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h2
  have h3 : ∀ z, ‖d.C.col x z‖ ^ 2 = d.β * d.y x * (d.β * d.y z * ‖d.G z x‖ ^ 2) := fun z => by
    have e : d.C.col x z =
        (d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * d.G z x * (Real.sqrt (d.y x) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy x).le]
    ring
  have h4 : (d.C.col x x).im = d.β * d.y x * d.y x := by
    have e : d.C.col x x =
        (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) := rfl
    have e' : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have e'' : (d.G x x).im = d.y x := by rw [← hν x]; rfl
    rw [e, show (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) =
        ((d.β * d.y x : ℝ) : ℂ) * d.G x x by push_cast; rw [← e']; ring,
      Complex.im_ofReal_mul, e'']
  have h5 : l2sq (d.C.col x) = d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 := by
    unfold l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => h3 z
  rw [h5, h4] at h2
  exact mul_left_cancel₀ (mul_pos hβ (hy x)).ne' h2

/-- The map `f ↦ R⁰G⁰f` from the first norm: `‖R⁰G⁰f‖ ≤ a^{1/2}∑|f_x|` for entries at most `a`,
§25.5 [sub:common-path-5]. -/
private theorem ordCover_jrg {l : ℕ} [NeZero l] {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    {a : ℝ} (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ a) (f : Site l → ℂ) :
    Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ f)) ≤ Real.sqrt a * ∑ x, ‖f x‖ := by
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hcol : ∀ x, Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ Pi.single x 1)) ≤ Real.sqrt a := fun x => by
    refine Real.sqrt_le_sqrt ?_
    have h1 : l2sq ((Rmat d * d.G) *ᵥ Pi.single x 1) = d.y x := by
      rw [← ordCover_jward hd x]
      unfold l2sq
      refine Finset.sum_congr rfl fun b _ => ?_
      have e : ((Rmat d * d.G) *ᵥ Pi.single x 1) b =
          ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) * d.G b x := by
        rw [mulVec_single_one]
        unfold Rmat
        exact diagonal_mul _ _ _ _
      rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_pos hd.2.1 (hy b)).le]
    have h2 : d.y x ≤ ‖d.G x x‖ := by
      rw [← hd.2.2.2.1 x]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 := one_div_pos.2 (hy x)
    rw [h1]
    linarith [hcap x x]
  have e : f = ∑ x, f x • (Pi.single x 1 : Site l → ℂ) := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ordCover_jlp]
  have e2 : WithLp.toLp 2 ((Rmat d * d.G) *ᵥ f) = ∑ x, f x •
      WithLp.toLp 2 ((Rmat d * d.G) *ᵥ (Pi.single x 1 : Site l → ℂ)) := by
    conv_lhs => rw [e]
    rw [mulVec_sum, WithLp.toLp_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mulVec_smul, WithLp.toLp_smul]
  rw [e2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_smul, ← ordCover_jlp, mul_comm]
  exact mul_le_mul_of_nonneg_right (hcol x) (norm_nonneg _)

/-- The projection at a site depends on the cell of the site only, §25.5 [sub:common-path-5]. -/
private theorem ordCover_jmean {l : ℕ} [NeZero l] {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    {cell : Site l → Option ι} {cell' : Site l → Option ι'} {x : Site l}
    (hx : ∀ y, cell y = cell x ↔ cell' y = cell' x) (w : Site l → ℂ) :
    cellMean cell w x = cellMean cell' w x := by
  unfold cellMean
  have e : Nat.card {y // cell y = cell x} = Nat.card {y // cell' y = cell' x} :=
    Nat.card_congr (Equiv.subtypeEquivRight hx)
  rw [e]
  refine congrArg (fun z => z / _) (Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : cell y = cell x
  · rw [ite_eq_left h, ite_eq_left ((hx y).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hx y).2 h')]

/-- The sets of a permitted list have scaled area at most one, §25.5 [sub:common-path-5]. -/
private theorem ordCover_jlist {l k : ℕ} [NeZero l] {h u cs Cs : ℝ} (hh : 0 < h) (hh3 : h ≤ 1 / 3)
    {𝒬 : Site l → Finset (Finset (Site l))} {c : Site l} {L : Fin k → Finset (Site l)}
    (hL : IsList h u cs Cs 𝒬 c L) (i : Fin k) : h ^ 2 * ((L i).card : ℝ) ≤ 1 := by
  obtain ⟨z, hz, -⟩ := hL.2.2.2.2
  refine (ordCover_jball hh hh3 (z i) (L i) fun x hx => ?_).trans (by norm_num)
  have h1 : listMat L x i ≠ 0 := by
    have h2 : 0 < (L i).card := Finset.card_pos.2 ⟨x, hx⟩
    simp only [listMat, hx, ite_true]
    positivity
  have h3 : 5 / 4 * h * (torusDist x (z i) : ℝ) ≤ 1 / 8 := hz x i h1
  rw [ordCover_jcomm]
  have h4 : 0 ≤ h * torusDist x (z i) := by positivity
  linarith

/-- The column and its approximation `w = G⁰ξ₀` on a part `U` of the region `D`,
§25.5 [sub:common-path-5] before (25.8) [eq:G102]: `‖W − w‖ ≤ e^{−s/3}` from the sup norm of
`W − G⁰ξ` on `D` and the second part of the norm of `ξ − ξ₀`. -/
private theorem ordCover_jnear {l : ℕ} [NeZero l] {G : Matrix (Site l) (Site l) ℂ}
    {W ξ ξ₀ : Site l → ℂ} {D U : Finset (Site l)} {h s t : ℝ} (hs : 10000 ≤ s) (hst : s ≤ t)
    (hU : U ⊆ D) (hD : h ^ 2 * (D.card : ℝ) ≤ Real.exp (s / 100))
    (h1 : ∀ x ∈ D, ‖W x - (G *ᵥ ξ) x‖ ≤ Real.exp (-(2 * s / 5)))
    (h2 : h ^ 2 * ∑ x ∈ D, ‖(G *ᵥ (ξ - ξ₀)) x‖ ^ 2 ≤ Real.exp (-(4 * t))) :
    h ^ 2 * ∑ x ∈ U, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2 ≤ Real.exp (-(2 * s / 3)) := by
  obtain ⟨v, hv⟩ : ∃ v, v = G *ᵥ (ξ - ξ₀) := ⟨_, rfl⟩
  have hG0 : ∀ x, (G *ᵥ ξ₀) x = (G *ᵥ ξ) x - v x := fun x => by
    rw [hv, mulVec_sub, Pi.sub_apply, sub_sub_cancel]
  rw [← hv] at h2
  have h3 : Real.exp (-(2 * s / 5)) ^ 2 = Real.exp (-(4 * s / 5)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : ∀ x ∈ D, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2 ≤
      2 * Real.exp (-(4 * s / 5)) + 2 * ‖v x‖ ^ 2 := fun x hx => by
    have h5 : ‖W x - (G *ᵥ ξ₀) x‖ ≤ Real.exp (-(2 * s / 5)) + ‖v x‖ := by
      rw [hG0 x, ← sub_add]
      exact (norm_add_le _ _).trans (add_le_add_left (h1 x hx) _)
    rw [← h3]
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
    nlinarith [sq_nonneg (Real.exp (-(2 * s / 5)) - ‖v x‖)]
  have h5 : h ^ 2 * (D.card : ℝ) * Real.exp (-(4 * s / 5)) ≤
      Real.exp (s / 100) * Real.exp (-(4 * s / 5)) :=
    mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
  have h6 : Real.exp (-(4 * t)) ≤ Real.exp (s / 100) * Real.exp (-(4 * s / 5)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h7 : 4 * (Real.exp (s / 100) * Real.exp (-(4 * s / 5))) ≤ Real.exp (-(2 * s / 3)) := by
    calc 4 * (Real.exp (s / 100) * Real.exp (-(4 * s / 5)))
        ≤ Real.exp (s / 100) * (Real.exp (s / 100) * Real.exp (-(4 * s / 5))) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s / 100)]) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc h ^ 2 * ∑ x ∈ U, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2
      ≤ h ^ 2 * ∑ x ∈ D, ‖W x - (G *ᵥ ξ₀) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hU
          fun _ _ _ => sq_nonneg _) (sq_nonneg h)
    _ ≤ h ^ 2 * ∑ x ∈ D, (2 * Real.exp (-(4 * s / 5)) + 2 * ‖v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h4) (sq_nonneg h)
    _ = 2 * ((h ^ 2 * (D.card : ℝ)) * Real.exp (-(4 * s / 5))) +
          2 * (h ^ 2 * ∑ x ∈ D, ‖v x‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ _ := by linarith

/-- The first norm of `1_Dqv` for a potential `|q| ≤ 2h²`, by Cauchy–Schwarz on the region `D`,
§25.5 [sub:common-path-5]. -/
private theorem ordCover_jfirst {l : ℕ} [NeZero l] {D : Finset (Site l)} {h a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {q : Site l → ℝ} {v ψ : Site l → ℂ} (hq : ∀ x, |q x| ≤ 2 * h ^ 2)
    (hψ : ∀ x, ψ x = if x ∈ D then (q x : ℂ) * v x else 0) (hD : h ^ 2 * (D.card : ℝ) ≤ a ^ 2)
    (hv : h ^ 2 * ∑ x ∈ D, ‖v x‖ ^ 2 ≤ b ^ 2) : ∑ x, ‖ψ x‖ ≤ 2 * (a * b) := by
  classical
  have h1 : ∑ x, ‖ψ x‖ = ∑ x ∈ D, ‖ψ x‖ :=
    (Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by
      rw [hψ, ite_eq_right hx, norm_zero]).symm
  have h2 : ∀ x ∈ D, ‖ψ x‖ ≤ 2 * h ^ 2 * ‖v x‖ := fun x hx => by
    rw [hψ, ite_eq_left hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq x) (norm_nonneg _)
  have h3 : (∑ x ∈ D, ‖v x‖) ^ 2 ≤ D.card * ∑ x ∈ D, ‖v x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have h4 : h ^ 2 * ∑ x ∈ D, ‖v x‖ ≤ a * b := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (h ^ 2 * ∑ x ∈ D, ‖v x‖) ^ 2 = h ^ 2 * h ^ 2 * (∑ x ∈ D, ‖v x‖) ^ 2 := by ring
      _ ≤ h ^ 2 * h ^ 2 * (D.card * ∑ x ∈ D, ‖v x‖ ^ 2) := by gcongr
      _ = (h ^ 2 * (D.card : ℝ)) * (h ^ 2 * ∑ x ∈ D, ‖v x‖ ^ 2) := by ring
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hD hv (by positivity) (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  calc ∑ x, ‖ψ x‖ ≤ ∑ x ∈ D, 2 * h ^ 2 * ‖v x‖ := h1.trans_le (Finset.sum_le_sum h2)
    _ = 2 * (h ^ 2 * ∑ x ∈ D, ‖v x‖) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := by linarith

/-- The last bound of (25.8) [eq:G102] passes from the source `ξ` to a member `ξ₀` of the net. -/
private theorem ordCover_jout {l : ℕ} [NeZero l] {d : RespData l}
    (hd : Anderson2D.Stage.SrcRoot d) {α t h s : ℝ}
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) {ξ ξ₀ : Site l → ℂ} {q : Site l → ℝ}
    {D : Finset (Site l)} (hs : 10000 ≤ s) (hst : s ≤ t) (hα : α * t ≤ s / 100)
    (hD : h ^ 2 * (D.card : ℝ) ≤ Real.exp (s / 100)) (hq : ∀ x, |q x| ≤ 2 * h ^ 2)
    (h1 : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
      ξ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ) x else 0)) ≤ Real.exp (-(4 * s / 5)))
    (h2 : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ (ξ - ξ₀))) ≤ Real.exp (-(2 * t)))
    (h3 : h ^ 2 * ∑ x ∈ D, ‖(d.G *ᵥ (ξ - ξ₀)) x‖ ^ 2 ≤ Real.exp (-(4 * t))) :
    Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
      ξ₀ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ₀) x else 0)) ≤ Real.exp (-(3 * s / 4)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = ξ - ξ₀ := ⟨_, rfl⟩
  rw [← hg] at h2 h3
  have hG0 : ∀ x, (d.G *ᵥ ξ₀) x = (d.G *ᵥ ξ) x - (d.G *ᵥ g) x := fun x => by
    rw [hg, mulVec_sub, Pi.sub_apply, sub_sub_cancel]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Site l → ℂ, ∀ x, ψ x =
      if x ∈ D then (q x : ℂ) * (d.G *ᵥ g) x else 0 := ⟨_, fun _ => rfl⟩
  have hsplit : (fun x => ξ₀ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ₀) x else 0) =
      (fun x => ξ x + if x ∈ D then (q x : ℂ) * (d.G *ᵥ ξ) x else 0) - g - ψ := by
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, hψ, hG0 x, hg, Pi.sub_apply]
    split_ifs <;> ring
  have h4 := ordCover_jfirst (a := Real.exp (s / 200)) (b := Real.exp (-(2 * t)))
    (Real.exp_pos _).le (Real.exp_pos _).le hq hψ
    (hD.trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring))
    (h3.trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring))
  have h5 := ordCover_jrg hd hcap ψ
  have hsq : Real.sqrt (Real.exp (α * t)) = Real.exp (α * t / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  rw [hsq] at h5
  have h8 : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ ψ)) ≤ 2 * Real.exp (-(4 * s / 5)) := by
    refine (h5.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)).trans ?_
    rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) two_pos.le
  have h9 : Real.exp (-(2 * t)) ≤ Real.exp (-(4 * s / 5)) := Real.exp_le_exp.2 (by linarith)
  have h10 : 4 * Real.exp (-(4 * s / 5)) ≤ Real.exp (-(3 * s / 4)) := by
    calc 4 * Real.exp (-(4 * s / 5)) ≤ Real.exp (s / 100) * Real.exp (-(4 * s / 5)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s / 100)])
            (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  rw [ordCover_jlp] at h1 h2 h8
  rw [hsplit, mulVec_sub, mulVec_sub, ordCover_jlp, WithLp.toLp_sub, WithLp.toLp_sub]
  refine ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans ?_
  linarith

omit [NeZero l] [NeZero kt] in
/-- The residual of a set of tiles is supported on its region. -/
private theorem ordCover_suppPt' {Fa : TileIndex kt kt → Finset (Site l)}
    {R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ} {S : Finset (TileIndex kt kt)}
    (hsupp : ∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) (x z : Site l)
    (h : tilePt R S x z ≠ 0) : x ∈ tileReg Fa S ∧ z ∈ tileReg Fa S := by
  rw [tilePt, Matrix.sum_apply] at h
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hsupp b x z hne
  exact ⟨Finset.mem_biUnion.2 ⟨b, hb, h1.1⟩, Finset.mem_biUnion.2 ⟨b, hb, h1.2⟩⟩

/-- (25.8) [eq:G102] for a member of a net, at two states on one section: `d` with the failure of
the part `S` at the time `t`, and the base `d'`. One of the vectors `ξ₀` of a net at the base
gives with `w = G⁰ξ₀` a list of the family at the time `t' ∈ [t, t + 1]` inside `D_S`, the two
conditions on the means, and `‖R⁰G⁰(ξ₀ + (Z⁰ − Z)1_D w)‖ ≤ e^{−3θt/4}`. -/
private theorem ordCover_contain (e₀ Cc : ℝ) (he : 0 < e₀) (hCc : 0 < Cc) :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 1000 → ∃ cl cρ : ℝ, 0 < cl ∧ cl ≤ 1 ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧
    ∀ Cd Cf : ℝ, 1 ≤ Cf → ∃ ε u₀ : ℝ, 0 < ε ∧
    ∀ (l kt N : ℕ) [NeZero l] [NeZero kt] [NeZero N] (u T M dd h t t' C : ℝ) (k : ℕ)
      (Fa : TileIndex kt kt → Finset (Site l)) (R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ)
      (X S : Finset (TileIndex kt kt)) (Z Z' : Site l → ℝ) (d d' : RespData l)
      (cell : Site l → ℕ) (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l)))
      (𝒩 : Finset (Site l → ℂ)),
      u₀ ≤ u → NatScale ε l u h (4 - dd) T → EdgeGrid u T M dd h → annH u M ≤ 1 / 200 →
      u ^ e₀ ≤ t → t ≤ T → t ≤ t' → t' ≤ t + 1 → 5 * t ≤ annH u M * N →
      annH u M * N ≤ 8 * t → N ≤ l →
      (∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) → RealSym (tilePt R S) → S ⊆ X →
      (tileReg Fa S).Nonempty →
      (∀ x ∈ tileReg Fa S, ∀ z ∈ tileReg Fa (X \ S), Real.exp (10 * t) < h * torusDist x z) →
      SrcRoot d → SrcRoot d' → d.m = u → d.β = h ^ 2 * Real.exp (-t) / u → d'.β = d.β →
      d.G = (fieldPencil (respHam' (tileOp R X) Z) (4 - dd) d.β d.ν)⁻¹ →
      d'.G = (fieldPencil (respHam' (tileOp R X) Z') (4 - dd) d'.β d'.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (θ / 10 ^ 9 * t)) →
      (∀ x z, ‖d'.G x z‖ + 1 / d'.y x ≤ Real.exp (θ / 10 ^ 9 * t)) →
      ∑ x, ∑ z, ‖tilePt R S x z‖ ≤ Real.exp (θ / 10 ^ 9 * t) →
      d.J (2 * k) ≤ C → 34 ≤ k → C ≤ Real.exp t →
      ChartsGood N Cc u M dd net Z → ChartFam Cf cρ h t' cell net 𝒬 →
      (∀ x y, cell x = cell y → h * torusDist x y ≤ Real.exp (-(θ * t / 32))) →
      h ^ 2 * ((freezeReg h t (tileReg Fa S)).card : ℝ) ≤ u ^ Cd →
      (∀ x, |Z' x - Z x| ≤ 2 * h ^ 2 * Real.exp (-(7 * θ * t / 16))) →
      (∀ x ∉ freezeReg h t (tileReg Fa S), Z' x ≠ Z x →
        ∀ s ∈ tileReg Fa S, Real.exp (4 * t) ≤ h * torusDist x s) →
      ¬ Success d (tilePt R S) (tileReg Fa S) θ t (-(2 * Real.log h)) →
      (∀ j, (∃ s ∈ tileReg Fa S, h * torusDist j s ≤ 10 * Real.exp (3 * t)) →
        ∀ (μ' : ℝ) (W' : Site l → ℂ), 0 ≤ μ' → μ' ≤ Real.exp (t / 2) →
          ∑ x, ‖(Pi.single j (μ' : ℂ) - tilePt R S *ᵥ W' : Site l → ℂ) x‖ ≤ Real.exp (t / 2) →
          ∃ ξ₀ ∈ 𝒩, pairSq d' h (freezeReg h t (tileReg Fa S))
            (Pi.single j (μ' : ℂ) - tilePt R S *ᵥ W' - ξ₀) ≤ Real.exp (-(4 * t))) →
      ∃ ξ₀ ∈ 𝒩, ∃ c ∈ net, (∃ s ∈ tileReg Fa S, h * torusDist c s ≤ 1 / 2) ∧
        ∃ L : Fin ⌊cl * t'⌋₊ → Finset (Site l), IsList h u 1 1 𝒬 c L ∧
          (∀ i, L i ⊆ freezeReg h t (tileReg Fa S)) ∧
          h ^ 2 * ∑ x ∈ Finset.univ.biUnion L,
              ‖(d'.G *ᵥ ξ₀) x - cellMean (fun y => some (cell y)) (d'.G *ᵥ ξ₀) x‖ ^ 2 ≤
            Real.exp (-(θ * t / 100)) ∧
          (∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧
              ‖cellMean (fun y => some (cell y)) (d'.G *ᵥ ξ₀) x‖ < Real.exp (-(θ * t / 50000))} : ℝ)
            ≤ Real.exp (-(θ * t / 3))) ∧
          Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ fun x =>
            ξ₀ x + if x ∈ freezeReg h t (tileReg Fa S) then
              ((Z' x - Z x : ℝ) : ℂ) * (d'.G *ᵥ ξ₀) x else 0)) ≤
              Real.exp (-(3 * θ * t / 4)) := by
  classical
  intro θ hθ hθ1
  obtain ⟨η, hη⟩ : ∃ η, η = θ / 100000 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, FL⟩ := ordCover_list e₀ Cc he hCc θ η hη0 hη.le hθ1
  refine ⟨cl, cρ, hcl, hcl1, hcρ, hcρ1, fun Cd Cf hCf => ?_⟩
  obtain ⟨α, hαd⟩ : ∃ α, α = θ / 10 ^ 9 := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαd]; positivity
  obtain ⟨ε, hε, FL⟩ := FL (5 * α) (by positivity) (by rw [hη, hαd]; linarith) Cf hCf
  obtain ⟨u₁, hu₁, DO⟩ := ordCover_outputs e₀ θ Cd he ⟨hθ, hθ1⟩
  obtain ⟨u₂, hu₂, PW⟩ := ordCover_pow e₀ α (max Cd 1) 4 he hα
      (le_max_right _ _ |>.trans' zero_le_one)
  refine ⟨ε, max u₁ u₂, hε, ?_⟩
  intro l kt N _ _ _ u T M dd h t t' C k Fa R X S Z Z' d d' cell net 𝒬 𝒩 hu hs hg hann hte htT
    htt' ht't hN5 hN8 hNl hsupp hΔ hSX hF hsep hd hd' hm hβ hβ' hG hG' hcap hcap' hsum hJ hk hC
    hCG hfam hcell hDa hZ hfar hfail hnet
  rw [← hαd] at hcap hcap' hsum
  -- the sizes
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu2' : u₂ ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨ht1, hαt4, huK, ht1e⟩ := PW u t hu2' hte
  have ht0 : 0 < t := by linarith
  have hαt : α * t = θ * t / 10 ^ 9 := by rw [hαd]; ring
  have hθt : 4 * 10 ^ 9 ≤ θ * t := by linarith
  have hηt : η * t = θ * t / 100000 := by rw [hη]; ring
  have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hθtt : θ * t ≤ t / 1000 := by nlinarith
  have htbig : 4 * 10 ^ 12 ≤ t := by linarith
  obtain ⟨hh0, hh1⟩ := hs.base.mesh
  have hT2 : 2 ≤ T := by linarith
  obtain ⟨ha0, -, -, -, -, hh54⟩ := ordCover_mesh hu0 (by linarith) hg
  have hann0 : h ≤ 1 / 3 := by linarith [hh54 hT2]
  have huC : u ^ Cd ≤ Real.exp (α * t) :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)).trans huK
  have hu1K : u ≤ Real.exp (α * t) := by
    have := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right Cd 1)
    rw [Real.rpow_one] at this
    exact this.trans huK
  have hαs : α * t ≤ θ * t / 100 := by rw [hαt]; linarith
  have hDS : h ^ 2 * ((freezeReg h t (tileReg Fa S)).card : ℝ) ≤ Real.exp (θ * t / 100) :=
    hDa.trans (huC.trans (Real.exp_le_exp.2 hαs))
  -- the column of the failure
  obtain ⟨j, μ', W, ξ, hW⟩ := fail_column hd hh0 hΔ hF (ordCover_suppPt' hsupp)
      ⟨hα, by rw [hαd]; linarith⟩
    (by linarith) hcap hsum hfail
  -- its list
  obtain ⟨c, hc, hcs', L, hL, hLW⟩ := FL l kt N u T M dd h t t' μ' j Fa R X S Z d W ξ cell net 𝒬
    hs hg hann hte htT htt' ht't hN5 hN8 hNl hsupp hSX hsep hd hβ hG
    (fun x => ((ordCover_cap hd hcap x).1).trans (Real.exp_le_exp.2 (by
        have := mul_pos hα ht0; linarith))) hCG hcell
    hfam hW
  -- the far part of the field
  have hfar' : ∑ z, ‖if z ∈ freezeReg h t (tileReg Fa S) then 0 else
      ((Z' z - Z z : ℝ) : ℂ) * W z‖ ≤ Real.exp (-(40 * t)) := by
    have h20 : 20 * Real.exp (3 * t) ≤ Real.exp (4 * t) := by
      have h1 : Real.exp (4 * t) = Real.exp t * Real.exp (3 * t) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : 20 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have ha10 : 10 * (α * t) ≤ t := by rw [hαt]; linarith
    have hξ5 : ∑ x, ‖ξ x‖ ≤ Real.exp (5 * (α * t)) :=
      (hW.size.2).trans (Real.exp_le_exp.2 (le_of_eq (by ring)))
    refine ordCover_far (a := α * t) (q := fun x => Z' x - Z x) hd hm hβ hJ ⟨hh0, hh1⟩ hu1 hk
      ⟨by positivity, ha10⟩ (by linarith [Real.add_one_le_exp t]) ?_ hC hcap hW.eq hξ5
      (fun x => (hZ x).trans ?_) ?_
    · have h1 : Real.exp (t / 2) = Real.exp (t / 4) * Real.exp (t / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h2 : 2 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
      have h3 : u ≤ Real.exp (t / 4) :=
        hu1K.trans (Real.exp_le_exp.2 (by rw [hαt]; linarith))
      rw [h1]
      have := mul_le_mul h2 h3 (by linarith) (by positivity); linarith
    · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))
    · intro z hz hq x hx
      have hsrc := hW.src
      by_cases hxj : x = j
      · subst hxj
        obtain ⟨s', hs'F, hjs'⟩ := hW.near
        have h1 := hfar z hz (fun e => hq (by rw [e, sub_self])) s' hs'F
        have h2 := ordCover_jtri hh0.le z x s'
        rw [ordCover_jcomm z x] at h2
        have h3 : 0 ≤ Real.exp (3 * t) := (Real.exp_pos _).le
        linarith
      · have hxF : x ∈ tileReg Fa S := by
          by_contra hxF
          apply hx
          rw
              [hsrc, Pi.sub_apply, Pi.single_apply, ite_eq_right_iff.2 (fun
                  e => absurd e hxj), zero_sub, neg_eq_zero]
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hxy : tilePt R S x y = 0
          · rw [hxy, zero_mul]
          · exact absurd ((ordCover_suppPt' hsupp x y hxy).1) hxF
        have h1 := hfar z hz (fun e => hq (by rw [e, sub_self])) x hxF
        rw [ordCover_jcomm x z]
        have h2 := Real.exp_pos (4 * t)
        linarith
  -- the two outputs at the base
  obtain ⟨hO1, hO2⟩ := DO l u h t α μ' (tileOp R X) (tilePt R S) (4 - dd) Z Z' d d'
    (tileReg Fa S) (freezeReg h t (tileReg Fa S)) j W ξ hu1' hh0 hh1 hte hα
    (by rw [hαd]; linarith) hd hd' hβ hβ' hG hG' hcap hcap' hW hDa hZ hfar'
  -- the member of the net
  have h5α : Real.exp (5 * α * t) ≤ Real.exp (t / 2) :=
    Real.exp_le_exp.2 (by rw [mul_assoc, hαt]; linarith)
  obtain ⟨ξ₀, hξ₀, hpair⟩ := hnet j hW.near μ' W hW.coef.1.le (hW.coef.2.trans h5α) (by
    rw [← hW.src]; exact hW.size.2.trans h5α)
  rw [← hW.src] at hpair
  obtain ⟨g, hgd⟩ : ∃ g, g = ξ - ξ₀ := ⟨_, rfl⟩
  rw [← hgd] at hpair
  have hpa : Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ g)) ≤ Real.exp (-(2 * t)) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * -(2 * t) = -(4 * t) by push_cast; ring]
    refine le_trans ?_ hpair
    exact le_add_of_nonneg_right (by positivity)
  have hpb : h ^ 2 * ∑ x ∈ freezeReg h t (tileReg Fa S), ‖(d'.G *ᵥ g) x‖ ^ 2 ≤
      Real.exp (-(4 * t)) := by
    refine le_trans ?_ hpair
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => sq_nonneg _)
  -- the list lies in the region
  have hLD : ∀ i, L i ⊆ freezeReg h t (tileReg Fa S) := fun i x hx => by
    obtain ⟨s, hsF, hs1⟩ := hcs'
    refine ordCover_jmem.2 ⟨s, hsF, ?_⟩
    have h1 := ordCover_jtri hh0.le x c s
    rw [ordCover_jcomm x c] at h1
    linarith [(hLW i x hx).2.2.1]
  have hUD : Finset.univ.biUnion L ⊆ freezeReg h t (tileReg Fa S) :=
    Finset.biUnion_subset.2 fun i _ => hLD i
  have hw := ordCover_jnear (G := d'.G) (W := W) (ξ := ξ) (ξ₀ := ξ₀) (h := h) (s := θ * t) (t := t)
    (by linarith) (by linarith) hUD hDS (fun x hx => (hO1 x hx).trans_eq (by ring_nf))
    (by rw [← hgd]; exact hpb)
  -- the cells that occur
  obtain ⟨I, hI⟩ : ∃ I, I = Finset.univ.image cell := ⟨_, rfl⟩
  obtain ⟨cell', hcell'⟩ : ∃ cell' : Site l → Option {i // i ∈ I}, ∀ x, cell' x =
      some ⟨cell x, hI ▸ Finset.mem_image_of_mem cell (Finset.mem_univ x)⟩ := ⟨_, fun _ => rfl⟩
  have hiff : ∀ x y, cell' x = cell' y ↔ cell x = cell y := fun x y => by
    rw [hcell', hcell', Option.some_inj, Subtype.mk.injEq]
  have hmean : ∀ x, cellMean cell' (d'.G *ᵥ ξ₀) x =
      cellMean (fun y => some (cell y)) (d'.G *ᵥ ξ₀) x := fun x =>
    ordCover_jmean (fun y => by rw [hiff, Option.some_inj]) _
  have h2η : 2 * η * t = θ * t / 50000 := by rw [hη]; ring
  obtain ⟨hc1, hc2⟩ := candidate_rows (θ := θ) (η := η) (t := t) (h := h)
    ⟨hη0, by rw [hη]; linarith⟩
    (by linarith) (by rw [hηt]; linarith) hh0 (cell := cell') (L := L)
    (fun i x hx => ⟨by rw [hcell']; exact Option.some_ne_none _, fun y hxy =>
      (hfam.mass c (L i) (hL.1 i)).2 x hx y ((hiff x y).1 hxy)⟩) hL.2.1
    (ordCover_jlist hh0 hann0 hL) (by
      refine (Nat.floor_le (mul_nonneg hcl.le (by linarith))).trans ?_
      have h1 : cl * t' ≤ t' := mul_le_of_le_one_left (by linarith) hcl1
      refine h1.trans (ht't.trans (ht1e.trans (Real.exp_le_exp.2 ?_)))
      rw [hαt]; linarith) (W := W) (w := d'.G *ᵥ ξ₀)
    (fun i x hx => ⟨(hLW i x hx).1, fun y hxy => (hLW i x hx).2.2.2 y ((hiff x y).1 hxy)⟩)
    (hw.trans_eq (by ring_nf))
  simp only [hmean, h2η] at hc1 hc2
  refine ⟨ξ₀, hξ₀, c, hc, hcs', L, hL, hLD, hc1, hc2, ?_⟩
  refine (ordCover_jout hd' hcap' (ξ := ξ) (ξ₀ := ξ₀) (q := fun x => Z' x - Z x)
    (D := freezeReg h t (tileReg Fa S)) (s := θ * t) (by linarith) (by linarith) hαs hDS
    (fun x => (hZ x).trans ?_) (hO2.trans_eq (by ring_nf)) (by rw [← hgd]; exact hpa)
    (by rw [← hgd]; exact hpb)).trans_eq (by ring_nf)
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))

/-! ### A part at an ordinary level -/

section Part

variable {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar} {A₀ κ a ε N0 AF D : ℝ}
  {𝒞 : SiteFam}

/-- An unmarked tile carries only its blocks after the change at `i`, (33.1) [eq:L11]. -/
private theorem ordCover_unmarked (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    {b : TileIndex kt kt} (hb : b ∉ markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)) :
    Q.R 1 ω b = Q.Rs ω b := by
  have h := ((hQ.resid.split ω b).2 hb).2
  unfold AsmPath.R
  rw [h]
  simp

/-- The first norm of the residual of an unmarked set of tiles is at most `|S|u^κ`, (32.3)
[eq:L8]. -/
private theorem ordCover_entries (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    {S : Finset (TileIndex kt kt)}
        (hS : Disjoint S (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω))) :
    ∑ x, ∑ z, ‖tilePt (Q.R 1 ω) S x z‖ ≤ S.card * H.u ^ κ := by
  have hb : ∀ b ∈ S, ∑ x, ∑ z, ‖Q.R 1 ω b x z‖ ≤ H.u ^ κ := fun b hbS => by
    rw [ordCover_unmarked hQ ω (Finset.disjoint_left.1 hS hbS)]
    obtain ⟨N, W, s, r, -, hW⟩ := hQ.resid.factor b
    exact ordCover_block (hW ω).1
  calc ∑ x, ∑ z, ‖tilePt (Q.R 1 ω) S x z‖ ≤ ∑ x, ∑ z, ∑ b ∈ S, ‖Q.R 1 ω b x z‖ := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
        simp only [tilePt, Matrix.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ x, ∑ b ∈ S, ∑ z, ‖Q.R 1 ω b x z‖ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ b ∈ S, ∑ x, ∑ z, ‖Q.R 1 ω b x z‖ := Finset.sum_comm
    _ ≤ ∑ _b ∈ S, H.u ^ κ := Finset.sum_le_sum hb
    _ = S.card * H.u ^ κ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The rank of the residual of an unmarked set of tiles of small charges, (31.2) [eq:R2]. -/
private theorem ordCover_rank (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    {S : Finset (TileIndex kt kt)}
        (hS : Disjoint S (markedTiles (schedLevels H.u Q.τ) Q.ds (Q.B ω)))
    (hB : ∀ b ∈ S, Q.B ω b ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ))) :
    ((tilePt (Q.R 1 ω) S).rank : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * ∑ b ∈ S, Q.B ω b := by
  have h1 := rank_sum_le' S (Q.R 1 ω)
  rw [← tilePt] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hbS => ?_
  rw [ordCover_unmarked hQ ω (Finset.disjoint_left.1 hS hbS)]
  exact (hQ.resid.rank ω b).2 (hB b hbS)

/-- The number of outstanding tiles of a part is at most its charge. -/
private theorem ordCover_count (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 1 ≤ H.u)
    (ω : GridSpace (Site l) n Ωs) {S : Finset (TileIndex kt kt)} (hS : ∀ b ∈ S, 0 < Q.B ω b) :
    (S.card : ℝ) ≤ ∑ b ∈ S, Q.B ω b := by
  have h1 : 1 ≤ actFloor H.u := by
    unfold actFloor scaleD
    exact Real.one_le_rpow (Real.one_le_rpow hu (by norm_num)) (by norm_num)
  calc (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ b ∈ S, Q.B ω b :=
        Finset.sum_le_sum fun b hb => h1.trans (hQ.charge.2.2 ω b (hS b hb))

/-- A tile has scaled diameter at most `2u^κ`, §31.1. -/
private theorem ordCover_diam (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (b : TileIndex kt kt) :
    ∀ x ∈ Q.Fa b, ∀ y ∈ Q.Fa b, H.h * torusDist x y ≤ 2 * H.u ^ κ := fun x hx y hy => by
  have h1 := (hQ.tiles.2.2.2.2 b b x hx y hy).2
  rw [hQ.tiles.2.1.self b, zero_add] at h1
  exact h1

/-- Two tiles of the outstanding set, one in a part of the graph of the level and one outside it,
are at scaled distance more than `e^{10τ_r}`, §25.4 [sub:common-path-4]. -/
private theorem ordCover_sep (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (ω : GridSpace (Site l) n Ωs)
    {r : ℕ}
    {X S : Finset (TileIndex kt kt)}
    (hS : S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) r) X) :
    ∀ x ∈ tileReg Q.Fa S, ∀ z ∈ tileReg Q.Fa (X \ S),
      Real.exp (10 * Q.τ r) < H.h * torusDist x z := fun x hx z hz => by
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨hcX, hcS⟩ := Finset.mem_sdiff.1 hc
  have h1 := ordCover_apart hS hb hcX hcS
  exact h1.trans_le (hQ.tiles.2.2.2.2 b c x hxb z hzc).1

/-- The region of a part has a site. -/
private theorem ordCover_reg_ne (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) {S : Finset (TileIndex kt kt)}
    (hS : S.Nonempty) : (tileReg Q.Fa S).Nonempty := by
  obtain ⟨b, hb⟩ := hS
  obtain ⟨x, hx⟩ := hQ.tiles.1 b
  exact ⟨x, Finset.mem_biUnion.2 ⟨b, hb, hx⟩⟩

/-- The area of a tile, §31.1. -/
private theorem ordCover_area (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 2 ≤ H.u) (hκ : 0 ≤ κ)
    (hh : 0 < H.h ∧ H.h ≤ 1) (b : TileIndex kt kt) :
    H.h ^ 2 * ((Q.Fa b).card : ℝ) ≤ 9 * H.u ^ (2 * (κ + 1)) := by
  obtain ⟨x, hx⟩ := hQ.tiles.1 b
  have hu1 : 1 ≤ H.u ^ κ := Real.one_le_rpow (by linarith) hκ
  have h1 := ordCover_jball hh.1 (by linarith) x (Q.Fa b) fun y hy => ordCover_diam hQ b x hx y hy
  refine h1.trans ?_
  have hu0 : 0 < H.u := by linarith
  have e : H.u ^ (2 * (κ + 1)) = (H.u ^ κ) ^ 2 * H.u ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
    push_cast; ring_nf
  rw [e]
  have h2 : 4 ≤ H.u ^ 2 := by nlinarith
  nlinarith [sq_nonneg (H.u ^ κ)]

/-- The area of the region within `4t` of a part with at most `u` tiles is at most `u^{2κ+4}` for
`t ≤ u` and `u ≥ 324`, §25.5 [sub:common-path-5]. -/
private theorem ordCover_freeze (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 324 ≤ H.u) (hκ : 0 ≤ κ)
    (hh : 0 < H.h ∧ H.h ≤ 1) {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ H.u) {S : Finset (TileIndex kt kt)}
    (hS : (S.card : ℝ) ≤ H.u) :
    H.h ^ 2 * ((freezeReg H.h t (tileReg Q.Fa S)).card : ℝ) ≤ H.u ^ (2 * κ + 4) := by
  classical
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  choose x hx using hQ.tiles.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * H.u ^ κ + 4 * t := ⟨_, rfl⟩
  have huκ : 1 ≤ H.u ^ κ := Real.one_le_rpow hu1 hκ
  have hρh : H.h ≤ ρ := by rw [hρ]; linarith
  have hsub : freezeReg H.h t (tileReg Q.Fa S) ⊆
      S.biUnion fun b => Finset.univ.filter fun y => H.h * torusDist (x b) y ≤ ρ := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := ordCover_jmem.1 hy
    obtain ⟨b, hb, hsb⟩ := Finset.mem_biUnion.1 hs
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h1 := ordCover_jtri hh.1.le (x b) s y
    have h2 := ordCover_diam hQ b (x b) (hx b) s hsb
    rw [ordCover_jcomm s y] at h1
    rw [hρ]
    linarith
  have h1 : H.h ^ 2 * ((freezeReg H.h t (tileReg Q.Fa S)).card : ℝ) ≤ S.card * (9 * ρ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((Finset.card_le_card hsub).trans
      Finset.card_biUnion_le)) (by positivity)).trans ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    calc ∑ b ∈ S, H.h ^ 2 * ((Finset.univ.filter fun y => H.h * torusDist (x b) y ≤ ρ).card : ℝ)
        ≤ ∑ _b ∈ S, 9 * ρ ^ 2 := Finset.sum_le_sum fun b _ =>
          ordCover_jball hh.1 hρh (x b) _ fun z hz => (Finset.mem_filter.1 hz).2
      _ = S.card * (9 * ρ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  refine h1.trans ?_
  have huκ1 : H.u ≤ H.u ^ (κ + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ κ + 1 by linarith)
    rwa [Real.rpow_one] at this
  have hκκ : H.u ^ κ ≤ H.u ^ (κ + 1) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hρ6 : ρ ≤ 6 * H.u ^ (κ + 1) := by rw [hρ]; linarith
  have e1 : (H.u ^ (κ + 1)) ^ 2 = H.u ^ (2 * (κ + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; ring_nf
  have e2 : H.u ^ (2 * κ + 4) = H.u ^ (1 : ℝ) * (H.u ^ (1 : ℝ) * H.u ^ (2 * (κ + 1))) := by
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; ring_nf
  have e : H.u ^ (2 * κ + 4) = H.u * (H.u * (H.u ^ (κ + 1)) ^ 2) := by
    rw [e2, e1, Real.rpow_one]
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h2 : ρ ^ 2 ≤ 36 * (H.u ^ (κ + 1)) ^ 2 := by nlinarith
  calc (S.card : ℝ) * (9 * ρ ^ 2) ≤ H.u * (9 * (36 * (H.u ^ (κ + 1)) ^ 2)) :=
        mul_le_mul hS (by linarith) (by positivity) hu0.le
    _ = 324 * (H.u * (H.u ^ (κ + 1)) ^ 2) := by ring
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_right hu (by positivity)

end Part

/-! ### The cap at an ordinary level -/

/-- The record with another `θ` and another `C_b`. -/
def ordCover_rec (K : StageConst) (θ Cb : ℝ) : StageConst := { K with θ := θ, Cb := Cb }

/-- The fields of `ordCover_rec`. -/
private theorem ordCover_rec_fields (K : StageConst) (θ Cb : ℝ) :
    (ordCover_rec K θ Cb).θ = θ ∧ (ordCover_rec K θ Cb).Cb = Cb ∧
      (ordCover_rec K θ Cb).Cl = K.Cl ∧ (ordCover_rec K θ Cb).CD = K.CD :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The rate `b` after a change at a stage grows with `C_b` when `C_bθ` is fixed, after (42.4)
[eq:L38]. -/
private theorem ordCover_b_le (K : StageConst) {θ Cb u : ℝ} (τ : ℕ → ℝ) (hu : 1 ≤ u)
    (h1 : K.Cb ≤ Cb) (h2 : Cb * θ = K.Cb * K.θ) (m : ℕ) :
    K.b u τ m ≤ (ordCover_rec K θ Cb).b u τ m := by
  obtain ⟨e1, e2, -, -⟩ := ordCover_rec_fields K θ Cb
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  rcases m with _ | _ | m
  · simp only [StageConst.b, e2]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  · simp only [StageConst.b, e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · simp only [StageConst.b, e1, e2]
    have e : Cb * (1 + θ * levelSlope u (m + 1) * τ (m + 1)) =
        Cb + Cb * θ * (levelSlope u (m + 1) * τ (m + 1)) := by ring
    have e' : K.Cb * (1 + K.θ * levelSlope u (m + 1) * τ (m + 1)) =
        K.Cb + K.Cb * K.θ * (levelSlope u (m + 1) * τ (m + 1)) := by ring
    rw [e, e', h2]
    linarith

/-- The logarithm of the entries at the end of a leg grows with `b`, (34.1) [eq:L15]. -/
private theorem ordCover_bl_le (K : StageConst) {θ Cb u : ℝ} (τ : ℕ → ℝ) (hu : 1 ≤ u)
    (h1 : K.Cb ≤ Cb) (h2 : Cb * θ = K.Cb * K.θ) {m : ℕ} (hCl : 0 ≤ K.Cl m) (t : ℝ) :
    K.bl u τ m t ≤ (ordCover_rec K θ Cb).bl u τ m t := by
  obtain ⟨-, -, e3, e4⟩ := ordCover_rec_fields K θ Cb
  unfold StageConst.bl
  rw [e3, e4]
  have := ordCover_b_le K τ hu h1 h2 m
  have h5 := mul_le_mul_of_nonneg_left (add_le_add_left this 1) hCl
  linarith

/-- The cap at an ordinary level: `b_l + 1 ≤ θτ_m/10⁹` for large `u`, by `start_row` at the rate
`θ/(5·10⁶)`, §43.4 [sub:joint-4]. -/
private theorem ordCover_capRow (θ Cb Cl CD : ℝ) (hθ : 0 < θ) (hCb : 0 ≤ Cb) (hCl : 0 ≤ Cl)
    (hCD : 0 ≤ CD) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u : ℝ) (τ : ℕ → ℝ) (K : StageConst) (m : ℕ),
      u₀ ≤ u → RoundedTimes u τ → K.θ = θ → K.Cb = Cb → 1 ≤ m → m ≤ numOrd → 0 ≤ K.Cl m →
      K.Cl m ≤ Cl → 0 ≤ K.CD m → K.CD m ≤ CD → K.bl u τ m (τ m) + 1 ≤ θ / 10 ^ 9 * τ m := by
  obtain ⟨u₀, hu₀, h⟩ := start_row (θ / (5 * 10 ^ 6)) (Cb * (5 * 10 ^ 6)) Cl CD 0 (by positivity)
    (by positivity) hCl hCD
  refine ⟨u₀, hu₀, fun u τ K m hu hτ hKθ hKCb hm1 hm hCl0 hCl1 hCD0 hCD1 => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := ordCover_rec_fields K (θ / (5 * 10 ^ 6)) (Cb * (5 * 10 ^ 6))
  have hmL : m ≤ lastLevel := hm.trans (Nat.le_add_right _ _)
  have h1 := (h u τ (ordCover_rec K (θ / (5 * 10 ^ 6)) (Cb * (5 * 10 ^ 6))) m hu hτ e1 e2 hm1 hmL
    (by rw [e3]; exact hCl0) (by rw [e3]; exact hCl1) (by rw [e4]; exact hCD0)
    (by rw [e4]; exact hCD1)).1
  have h2 := ordCover_bl_le K (θ := θ / (5 * 10 ^ 6)) (Cb := Cb * (5 * 10 ^ 6)) τ (hu₀.trans hu)
    (by rw [hKCb]; linarith)
    (by rw [hKCb, hKθ]; ring) hCl0 (τ m)
  have h3 : retT (θ / (5 * 10 ^ 6)) u m / 200 = θ / 10 ^ 9 := by
    rw [retT, levelSlope]
    simp only [hm, ↓reduceIte]
    ring
  rw [h3] at h1
  linarith

/-! ### The sizes of an ordinary level -/

/-- The scale `D^{−0.00006}` as a power of `u`, (31.3) [eq:R3]. -/
private theorem ordCover_rankScale {u : ℝ} (hu : 0 < u) (r : ℕ) :
    scaleD u ^ (-(0.00018 : ℝ)) * ordCut u r = ordScale u r * u ^ (-(6 / 10 ^ 9 : ℝ)) := by
  have hD : 0 < scaleD u := by unfold scaleD; positivity
  unfold ordCut
  have e : scaleD u ^ (-(0.00018 : ℝ)) * scaleD u ^ (12 / 100000 : ℝ) = u ^ (-(6 / 10 ^ 9 : ℝ)) :=
      by
    rw [← Real.rpow_add hD, scaleD, ← Real.rpow_mul hu.le]
    norm_num
  rw [← e]
  ring

/-- The threshold of an ordinary level is at most `uD^{−0.0105}`, and this is at most `u`, (31.3)
[eq:R3] and (31.2) [eq:R2]. -/
private theorem ordCover_cut_le {u : ℝ} (hu : 1 ≤ u) {r : ℕ} (hr : r ≤ numOrd) :
    ordCut u r ≤ u * scaleD u ^ (-(0.0105 : ℝ)) ∧ u * scaleD u ^ (-(0.0105 : ℝ)) ≤ u := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < scaleD u := by linarith
  refine ⟨?_, mul_le_of_le_one_right hu0.le (Real.rpow_le_one_of_one_le_of_nonpos hD
    (by norm_num))⟩
  have h1 : ordCut u r ≤ ordCut u numOrd := by
    unfold ordCut
    exact mul_le_mul_of_nonneg_right (ordCover_scale_mono hu hr) (by positivity)
  refine h1.trans ?_
  unfold ordCut
  have e1 : ordScale u numOrd * scaleD u ^ (12 / 100000 : ℝ) =
      u ^ ((1 - 4 / 1000000) + 1 / 10000 * (12 / 100000) : ℝ) := by
    rw [ordCover_scale_top hu0, scaleD, ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0]
  have e2 : u * scaleD u ^ (-(0.0105 : ℝ)) = u ^ ((1 : ℝ) + 1 / 10000 * (-(0.0105))) := by
    rw [scaleD, ← Real.rpow_mul hu0.le, Real.rpow_add hu0, Real.rpow_one]
  rw [e1, e2]
  exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)

/-- The time of an ordinary level lies in `[T_r, T_r + 1]`, §31.1. -/
private theorem ordCover_tau {u : ℝ} {τ : ℕ → ℝ} (h : RoundedTimes u τ) {r : ℕ} (hr : r ≤ numOrd) :
    ordScale u r ≤ τ r ∧ τ r ≤ ordScale u r + 1 := by
  have h1 := h r
  simp only [levelScale, hr, ↓reduceIte] at h1
  exact h1

/-- The threshold of an ordinary level. -/
private theorem ordCover_levelCut {u : ℝ} {r : ℕ} (hr : r ≤ numOrd) : levelCut u r = ordCut u r :=
    by
  rw [levelCut]
  simp only [hr, ↓reduceIte]

/-- The slope of an ordinary level is one. -/
private theorem ordCover_slope {u : ℝ} {r : ℕ} (hr : r ≤ numOrd) : levelSlope u r = 1 := by
  rw [levelSlope]
  simp only [hr, ↓reduceIte]

/-- The fields of the schedule of the levels. -/
private theorem ordCover_sched (u : ℝ) (τ : ℕ → ℝ) :
    (schedLevels u τ).time = τ ∧ (schedLevels u τ).cut = levelCut u := ⟨rfl, rfl⟩

/-- The cost of a level is `τ²/log(2 + τ)`. -/
private theorem ordCover_cost_eq (u : ℝ) (τ : ℕ → ℝ) (r : ℕ) :
    (schedLevels u τ).cost r = τ r ^ 2 / Real.log (2 + τ r) := by
  rw [LevelData.cost, (ordCover_sched u τ).1]

/-- The fields of the record of the stages. -/
private theorem ordCover_stage (w : WarmConst) (x : ℕ → LegPar) (CG θ Cb : ℝ) (𝒲 : ListRule)
    (cV CL : ℝ) (C4 : ℕ → ℝ) (m : ℕ) :
    (stageOf w x CG θ Cb 𝒲 cV CL C4).θ = θ ∧ (stageOf w x CG θ Cb 𝒲 cV CL C4).Cb = Cb ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).k m = (x m).k ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).Chl m = (x m).Ch ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).Cl m = (x m).O.C ∧
      (stageOf w x CG θ Cb 𝒲 cV CL C4).CD m = (x m).CD :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The size `u` of the edge at the gap `d`, (2.13) [eq:fullscale]. -/
private theorem ordCover_edgeU {u M d : ℝ} (hg : u = M * d + Real.log M / (4 * Real.pi))
    (hd4 : d ≤ 4) : edgeU M (4 - d) = u := by
  rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
  exact hg.symm

/-- The chart of side `chartNum` at a time `t ∈ [1, T]` has a scaled side in `[6t, 8t]` and fits in
the torus, §43.4 [sub:joint-4]. -/
private theorem ordCover_charts {l : ℕ} {ε u T M dd h t : ℝ} (hs : NatScale ε l u h (4 - dd) T)
    (hg : EdgeGrid u T M dd h) (hann : annH u M ≤ 1 / 200) (hu : 0 < u) (hT : 2 ≤ T)
    (ht : 1 ≤ t) (htT : t ≤ T) :
    6 * t ≤ annH u M * chartNum u M t ∧ annH u M * chartNum u M t ≤ 8 * t ∧ chartNum u M t ≤ l := by
  obtain ⟨ha0, -, -, -, -, hh54⟩ := ordCover_mesh hu (by linarith) hg
  have hside := ordCover_side ha0 (by linarith) ht
  refine ⟨hside.1, hside.2, ?_⟩
  have h1 := hs.side.1
  have h2 := hh54 hT
  have h3 : 10 * T ≤ Real.exp (4 * T) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 4 * T) (by linarith)
    nlinarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h4 : 8 * T ≤ annH u M * l := by nlinarith
  have h5 : annH u M * chartNum u M t ≤ annH u M * l := by linarith
  exact_mod_cast le_of_mul_le_mul_left h5 ha0

/-- The rule with no list and no test. -/
def ordCover_rule : ListRule := ⟨1, fun _ _ => ∅, fun _ _ _ _ => ∅⟩

/-- The rule with no list and no test is admissible. -/
private theorem ordCover_rule_ok : ordCover_rule.Ok := by
  refine ⟨le_rfl, 0, fun H l _ _ => ⟨fun s hs => absurd hs (Set.notMem_empty s),
    fun s hs => absurd hs (Set.notMem_empty s), fun ρ _ x₀ k => ?_, fun τ _ _ c => ?_⟩⟩
  · have e : {s | s ∈ ordCover_rule.fam H l ∧ s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => Set.notMem_empty s hs.1
    rw [e, Set.ncard_empty]
    exact ⟨Set.finite_empty, by simp only [Nat.cast_zero]; positivity⟩
  · refine ⟨MeasurableSet.empty, ?_, fun X X' _ => Iff.rfl⟩
    rw [show ordCover_rule.bad H τ l c = ∅ from rfl, measure_empty]
    exact bot_le

/-- The nodes of the stages from `i` on are at least the node of `i`. -/
private theorem ordCover_nd {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
    {A₀ κ a ε N0 AF D : ℝ}
    {𝒞 : SiteFam} (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) :
    ∀ r, 1 ≤ r → r ≤ lastLevel + 1 → Q.nd 1 ≤ Q.nd r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact le_rfl
    · exact (ih h0 (by omega)).trans (hQ.nodes.2.1 m (by omega)).le

/-- A choice of the constants of the lists as functions of `θ`. -/
private theorem ordCover_choose {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 1000 → ∃ cl cρ : ℝ, 0 < cl ∧ cl ≤ 1 ∧ 0 < cρ ∧ cρ ≤ 1 / 400 ∧
      P θ cl cρ) :
    ∃ cl cρ : ℝ → ℝ, (∀ θ, (0 < cl θ ∧ cl θ ≤ 1) ∧ 0 < cρ θ ∧ cρ θ ≤ 1 / 400) ∧
      ∀ θ, 0 < θ → θ ≤ 1 / 1000 → P θ (cl θ) (cρ θ) := by
  have h' : ∀ θ : ℝ, ∃ p : ℝ × ℝ, ((0 < p.1 ∧ p.1 ≤ 1) ∧ 0 < p.2 ∧ p.2 ≤ 1 / 400) ∧
      (0 < θ → θ ≤ 1 / 1000 → P θ p.1 p.2) := by
    intro θ
    by_cases hθ : 0 < θ ∧ θ ≤ 1 / 1000
    · obtain ⟨cl, cρ, h1, h2, h3, h4, h5⟩ := h θ hθ.1 hθ.2
      exact ⟨(cl, cρ), ⟨⟨h1, h2⟩, h3, h4⟩, fun _ _ => h5⟩
    · exact ⟨(1, 1 / 400), ⟨⟨one_pos, le_rfl⟩, by norm_num, le_rfl⟩,
        fun h1 h2 => absurd ⟨h1, h2⟩ hθ⟩
  choose p hp using h'
  exact ⟨fun θ => (p θ).1, fun θ => (p θ).2, fun θ => (hp θ).1, fun θ => (hp θ).2⟩

/-- The cap from the logarithm: `log(2 + X) ≤ B` and `B + 1 ≤ A` give `X ≤ e^A`. -/
private theorem ordCover_capOf {X B A : ℝ} (h : Real.log (2 + X) ≤ B) (h' : B + 1 ≤ A)
    (hX : 0 ≤ X) :
    X ≤ Real.exp A := by
  have h1 : 2 + X ≤ Real.exp B := by
    rwa [Real.log_le_iff_le_exp (by linarith)] at h
  have h2 : Real.exp B ≤ Real.exp A := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The gate of the cover, (25.8) [eq:G102] and §43.4 [sub:joint-4]: the constants of the lists are
functions of `θ` after the constant `C_c` of Lemma 20 [lem:annular], and the exponent `δ` of the
cover is an arbitrary positive function of the constants of the path, because the rank of an
eligible part is at most `τD^{−0.00006}`, (31.2) [eq:R2]. -/
theorem level_cover (Cc : ℝ) (hCc : 0 < Cc) :
    ∃ cl cρ : ℝ → ℝ, (∀ θ, (0 < cl θ ∧ cl θ ≤ 1) ∧ 0 < cρ θ ∧ cρ θ ≤ 1 / 400) ∧
    ∀ (𝒟 : ℝ → OrdData) (Cf : ℝ → ℝ) (δ : StageConst → ℝ), (∀ θ, 1 ≤ Cf θ) → (∀ K, 0 < δ K) →
      GateStmt (CoverClaim 𝒟 cl cρ Cf Cc δ) := by
  classical
  have he : (0 : ℝ) < 1 / 10000 := by norm_num
  obtain ⟨cl, cρ, hclρ, hP⟩ := ordCover_choose (ordCover_contain (1 / 10000) Cc he hCc)
  refine ⟨cl, cρ, hclρ, fun 𝒟 Cf δ hCf hδ A₀ J _ hJ => ?_⟩
  refine ⟨0, fun _ => 0, fun D up _ _ a κ 𝒞 w _ hκ _ _ _ _ _ _ => ⟨0, fun CG _ =>
    ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ _ => ?_⟩⟩⟩
  refine ⟨1 / 1000, by norm_num, fun θ hθ hθ1 => ⟨0, fun Cb hCb => ⟨1, one_pos, fun x hx => ?_⟩⟩⟩
  refine ⟨ordCover_rule, ordCover_rule_ok, fun 𝒲 _ _ cV _ => ⟨0, 0, id, fun CL C4 _ _ _ =>
    ⟨1, one_pos, fun b _ _ => ⟨1, one_pos, fun ε _ _ => ?_⟩⟩⟩⟩
  -- the constants before `c_*`
  obtain ⟨ε₁, u₁, hε₁, HCt⟩ := hP θ hθ hθ1 (2 * κ + 4) (Cf θ) (hCf θ)
  obtain ⟨Cn, ε₂, u₂, hCn, hε₂, HN⟩ := ordCover_net (1 / 10000) Cc (2 * κ + 4) (κ + 1) he hCc
    (by linarith)
  have hJ0 : 0 < 11 + 2 * J := by linarith
  refine ⟨min (min ε₁ ε₂) (1 / (2 * (11 + 2 * J))), lt_min (lt_min hε₁ hε₂) (by positivity),
    fun cs hcs hcs0 => ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ?_⟩⟩⟩
  have hcsε : cs ≤ min ε₁ ε₂ := hcs0.trans (min_le_left _ _)
  have hcsJ : (11 + 2 * J) * cs ≤ 1 / 2 := by
    have h1 := hcs0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcs1 : cs ≤ 1 / 26 := by nlinarith
  -- the constants of the legs
  obtain ⟨Clm, hClm⟩ : ∃ C, C = ∑ m ∈ Finset.range (numOrd + 1), |(x m).O.C| := ⟨_, rfl⟩
  obtain ⟨CDm, hCDm⟩ : ∃ C, C = ∑ m ∈ Finset.range (numOrd + 1), |(x m).CD| := ⟨_, rfl⟩
  obtain ⟨Chm, hChm⟩ : ∃ C, C = ∑ m ∈ Finset.range (numOrd + 1), |(x m).Ch| := ⟨_, rfl⟩
  have hbd : ∀ (f : ℕ → ℝ) (m : ℕ), m ≤ numOrd →
      |f m| ≤ ∑ m ∈ Finset.range (numOrd + 1), |f m| := fun f m hm =>
    Finset.single_le_sum (f := fun m => |f m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hClm0 : 0 ≤ Clm := hClm ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCDm0 : 0 ≤ CDm := hCDm ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hxL : ∀ m, m ≤ numOrd → (x m).Ok (11 + 2 * J) D := fun m hm =>
    hx.1.2.1 m (by unfold lastLevel at *; omega)
  -- the thresholds in `d` and `u`
  obtain ⟨u₃, -, HS⟩ := host_scale hJ (lt_min hε₁ hε₂) hcs hcsε hcsJ
  obtain ⟨d₀, u₄, hd₀, Hm⟩ := Annular.mesh_small (h₀ := 1 / 200) (by norm_num)
  obtain ⟨u₅, -, HB⟩ := ordCover_capRow θ Cb Clm CDm hθ hCb hClm0 hCDm0
  obtain ⟨u₆, -, PW⟩ := ordCover_pow (1 / 10000) (θ / 10 ^ 9) (1 + κ) Chm he (by positivity)
    (by linarith)
  obtain ⟨u₇, -, CO⟩ := ordCover_cost Cn (δ (stageOf w x CG θ Cb 𝒲 cV CL C4)) (6 / 10 ^ 9)
    hCn.le (hδ _) (by norm_num) (by norm_num)
  obtain ⟨u₈, TL⟩ := Filter.eventually_atTop.1 (ordCover_top_le hcs)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = max (max (max u₁ u₂) (max u₃ u₄)) (max (max u₅ u₆) (max u₇ u₈)) :=
    ⟨_, rfl⟩
  refine ⟨min d₀ (1 / 2), max (max U 324) (2 / cs), lt_min hd₀ (by norm_num), ?_⟩
  intro H l kt n _ _ Ωs _ Q hu hH hQ
  set K := stageOf w x CG θ Cb 𝒲 cV CL C4 with hK
  obtain ⟨hKθ, hKCb, -, -, -, -⟩ := ordCover_stage w x CG θ Cb 𝒲 cV CL C4 0
  -- the sizes of `u`
  have hUu : U ≤ H.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu324 : 324 ≤ H.u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hucs : 2 / cs ≤ H.u := (le_max_right _ _).trans hu
  rw [hU] at hUu
  have hu1' : u₁ ≤ H.u := le_trans (by simp) hUu
  have hu2' : u₂ ≤ H.u := le_trans (by simp) hUu
  have hu3' : u₃ ≤ H.u := le_trans (by simp) hUu
  have hu4' : u₄ ≤ H.u := le_trans (by simp) hUu
  have hu5' : u₅ ≤ H.u := le_trans (by simp) hUu
  have hu6' : u₆ ≤ H.u := le_trans (by simp) hUu
  have hu7' : u₇ ≤ H.u := le_trans (by simp) hUu
  have hu8' : u₈ ≤ H.u := le_trans (by simp) hUu
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  -- the host
  have hT : H.T = cs * H.u := hH.time
  have hT2 : 2 ≤ H.T := by
    rw [hT]
    have := (div_le_iff₀ hcs).1 hucs
    linarith
  have hs := (HS H l (min d₀ (1 / 2)) (min_le_right _ _) hu3' hH).1
  have hs₁ : NatScale ε₁ l H.u H.h (4 - H.d) H.T :=
    hs.mono (lt_min hε₁ hε₂) (min_le_left _ _) (by linarith)
  have hs₂ : NatScale ε₂ l H.u H.h (4 - H.d) H.T :=
    hs.mono (lt_min hε₁ hε₂) (min_le_right _ _) (by linarith)
  obtain ⟨hh0, hh1⟩ := hs.base.mesh
  have hg : EdgeGrid H.u H.T H.M H.d H.h :=
    ⟨hH.mass_gt.le, hH.gap_nonneg, hH.size, by rw [HostPar.h]⟩
  have hdd : H.d ≤ min d₀ (1 / 2) := hH.gap_le
  have hann : annH H.u H.M ≤ 1 / 200 := by
    have e := ordCover_edgeU hH.size (show H.d ≤ 4 by linarith [min_le_right d₀ (1 / 2)])
    have h1 := Hm H.M H.d hH.mass_gt.le hH.gap_nonneg (hdd.trans (min_le_left _ _))
      (by rw [e]; exact hu4')
    rw [e] at h1
    exact h1
  obtain ⟨-, -, hRT, htτ⟩ := hQ.times
  -- the claim
  intro hIn ka hmid r hr1 hr ω₀ hω₀ hnat₀ S hel hpart
  rw [hKθ] at hIn hnat₀ ⊢
  have hrL : r ≤ lastLevel := hr.trans (Nat.le_add_right _ _)
  obtain ⟨hKθ', -, hKk, hKCh, hKCl, hKCD⟩ := ordCover_stage w x CG θ Cb 𝒲 cV CL C4 r
  have hτ := ordCover_tau hRT hr
  have hos1 : H.u ^ (13 / 100000 : ℝ) ≤ ordScale H.u r :=
    (ordCover_scale_one hu0) ▸ ordCover_scale_mono hu1 hr1
  have hτe : H.u ^ (1 / 10000 : ℝ) ≤ Q.τ r :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans (hos1.trans hτ.1)
  have htop : ordScale H.u numOrd + 1 ≤ cs * H.u := TL H.u hu8'
  have hτT : Q.τ r ≤ H.T := by rw [hT]; linarith [hτ.2, ordCover_scale_mono hu1 hr]
  have hτu : Q.τ r ≤ H.u := hτT.trans (by rw [hT]; nlinarith)
  have hτ1 : 1 ≤ Q.τ r := (Real.one_le_rpow hu1 (by norm_num)).trans hτe
  have htime : physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r := htτ r hr1 hrL
  obtain ⟨hPW1, hPW2, hPW3, -⟩ := PW H.u (Q.τ r) hu6' hτe
  have hAt := (hIn r hr1 hr).1
  -- the constants of the leg at the level
  have hxr := hxL r hr
  have hCl0 : 0 ≤ K.Cl r := by rw [hKCl]; exact hxr.out.entry.le
  have hCl1 : K.Cl r ≤ Clm := by
    rw [hKCl, hClm]; exact (le_abs_self _).trans (hbd (fun m => (x m).O.C) r hr)
  have hCD0 : 0 ≤ K.CD r := by rw [hKCD]; exact hxr.pos.1.le
  have hCD1 : K.CD r ≤ CDm := by
    rw [hKCD, hCDm]; exact (le_abs_self _).trans (hbd (fun m => (x m).CD) r hr)
  have hCh : K.Chl r ≤ Real.exp (Q.τ r) := by
    have h1 : K.Chl r ≤ Chm := by
      rw [hKCh, hChm]; exact (le_abs_self _).trans (hbd (fun m => (x m).Ch) r hr)
    have h2 : θ / 10 ^ 9 * Q.τ r ≤ Q.τ r := by
      have : θ / 10 ^ 9 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact mul_le_of_le_one_left (by linarith) this
    linarith [Real.add_one_le_exp (Q.τ r)]
  have hk34 : 34 ≤ K.k r := by rw [hKk]; linarith [hxr.stop.2.2.2]
  have hbl : K.bl H.u Q.τ r (Q.τ r) + 1 ≤ θ / 10 ^ 9 * Q.τ r :=
    HB H.u Q.τ K r hu5' hRT hKθ hKCb hr1 hr hCl0 hCl1 hCD0 hCD1
  -- the state at the base
  have hL₀ := ordCover_left hr1 hrL ((hω₀ (r + 1) le_rfl).left r rfl).state
  rw [htτ r hr1 hrL] at hL₀
  have hsrc₀ := ordCover_src hQ hu0 hL₀.1
  have hst₀ := ordCover_st (Q := Q) (H := H) (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀
  have hβ₀ := ordCover_beta (Q := Q) hh0 htime (Q.out K H ω₀ (r - 1)) ω₀
  have hcap₀ : ∀ x z, ‖(Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀).G x z‖ +
      1 / (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀).y x ≤
        Real.exp (θ / 10 ^ 9 * Q.τ r) := fun x z =>
    ordCover_capOf (hL₀.2.1 x z) hbl (add_nonneg (norm_nonneg _)
      (one_div_pos.2 (hsrc₀.2.2.1 x)).le)
  -- the part at the base
  have hSX : S ⊆ Q.out K H ω₀ (r - 1) := partsIn_subset hpart
  have hSne : S.Nonempty := partsIn_nonempty hpart
  have hpos : ∀ b ∈ S, 0 < Q.B ω₀ b := fun b hb => ordCover_out_pos ω₀ (r - 1) b (hSX hb)
  have hsumB : ∑ b ∈ S, Q.B ω₀ b ≤ ordCut H.u r := by
    have h1 := hel.2
    rwa [(ordCover_sched _ _).2, ordCover_levelCut hr] at h1
  have hcut := ordCover_cut_le hu1 hr
  have hSc : (S.card : ℝ) ≤ H.u :=
    (ordCover_count hQ hu1 ω₀ hpos).trans (hsumB.trans (hcut.1.trans hcut.2))
  have hBb : ∀ b ∈ S, Q.B ω₀ b ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) := fun b hb =>
    (Finset.single_le_sum (fun c _ => hQ.charge.2.1 ω₀ c) hb).trans (hsumB.trans hcut.1)
  have hrk : ((tilePt (Q.R 1 ω₀) S).rank : ℝ) ≤ Q.τ r * H.u ^ (-(6 / 10 ^ 9 : ℝ)) := by
    refine (ordCover_rank hQ ω₀ hel.1 hBb).trans ?_
    have hD0 : 0 ≤ scaleD H.u ^ (-(0.00018 : ℝ)) := by unfold scaleD; positivity
    calc scaleD H.u ^ (-(0.00018 : ℝ)) * ∑ b ∈ S, Q.B ω₀ b
        ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * ordCut H.u r := mul_le_mul_of_nonneg_left hsumB hD0
      _ = ordScale H.u r * H.u ^ (-(6 / 10 ^ 9 : ℝ)) := ordCover_rankScale hu0 r
      _ ≤ Q.τ r * H.u ^ (-(6 / 10 ^ 9 : ℝ)) :=
          mul_le_mul_of_nonneg_right hτ.1 (by positivity)
  have hsep := ordCover_sep hQ ω₀ hpart
  have hFa := ordCover_area hQ (by linarith) hκ.le ⟨hh0, hh1⟩
  have hdiam : ∀ b, ∀ y ∈ Q.Fa b, ∀ z ∈ Q.Fa b, H.h * torusDist y z ≤ H.u ^ (κ + 1) :=
    fun b y hy z hz => by
      have h1 := ordCover_diam hQ b y hy z hz
      have e : H.u ^ (κ + 1) = H.u ^ κ * H.u := by rw [Real.rpow_add hu0, Real.rpow_one]
      have h2 : 0 ≤ H.u ^ κ := by positivity
      rw [e]
      calc H.h * torusDist y z ≤ 2 * H.u ^ κ := h1
        _ = H.u ^ κ * 2 := by ring
        _ ≤ H.u ^ κ * H.u := mul_le_mul_of_nonneg_left (by linarith) h2
  have hDS := ordCover_freeze hQ hu324 hκ.le ⟨hh0, hh1⟩ (t := Q.τ r) (by linarith) hτu hSc
  have hch := ordCover_charts hs₂ hg hann hu0 hT2 hτ1 hτT
  have hent : ∑ y, ∑ z, ‖tilePt (Q.R 1 ω₀) S y z‖ ≤ Real.exp (θ / 10 ^ 9 * Q.τ r) := by
    refine (ordCover_entries hQ ω₀ hel.1).trans ?_
    have e : H.u ^ (1 + κ) = H.u * H.u ^ κ := by rw [Real.rpow_add hu0, Real.rpow_one]
    refine le_trans ?_ (e ▸ hPW3)
    exact mul_le_mul_of_nonneg_right hSc (by positivity)
  -- the net at the base
  obtain ⟨𝒩, h𝒩c, hnet⟩ := HN l kt (chartNum H.u H.M (Q.τ r)) H.u H.T H.M H.d H.h (Q.τ r)
    (θ / 10 ^ 9) (Q.τ r * H.u ^ (-(6 / 10 ^ 9 : ℝ))) Q.Fa (Q.R 1 ω₀) (Q.out K H ω₀ (r - 1)) S
    (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀)
    (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀) ((𝒟 θ).net H l r) hu2' hs₂ hg hτe hτ1
    hτT (by linarith [hch.1]) hch.2.1 hch.2.2 (by positivity) (by
      rw [div_le_iff₀ (by positivity)]; linarith) (ordCover_realR hQ ω₀) (ordCover_suppR hQ ω₀)
    hSX hsep hsrc₀ hβ₀ hst₀.2.2 hcap₀ hnat₀.1 hAt.fam.dense hDS (ordCover_realPt hQ ω₀ S) hrk hFa
    hdiam hSc
  refine ⟨𝒩, h𝒩c.trans (Real.exp_le_exp.2 ?_), fun ω hω hnat hsec hfail hfarω => ?_⟩
  · rw [ordCover_cost_eq]
    exact CO H.u (Q.τ r) hu7' hτe hτu
  -- the history of the same section
  have hka := (hmid r hr1 hr).1.1
  have hRω : Q.R 1 ω = Q.R 1 ω₀ :=
    ordCover_resid_eq hQ ((ordCover_nd hQ r hr1 (by omega)).trans hka) hsec.past
  have hout : Q.out K H ω (r - 1) = Q.out K H ω₀ (r - 1) :=
    ordCover_out_eq hQ hu0 hr1 hrL hka hsec.past
  have hLω := ordCover_left hr1 hrL ((hω (r + 1) le_rfl).left r rfl).state
  rw [htτ r hr1 hrL, hout] at hLω
  have hsrc := ordCover_src hQ hu0 hLω.1
  have hst := ordCover_st (Q := Q) (H := H) (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω
  have hG := hst.2.2
  rw [hRω] at hG
  have hβ := ordCover_beta (Q := Q) hh0 htime (Q.out K H ω₀ (r - 1)) ω
  have hcap : ∀ x z, ‖(Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω).G x z‖ +
      1 / (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω).y x ≤
        Real.exp (θ / 10 ^ 9 * Q.τ r) := fun x z =>
    ordCover_capOf (hLω.2.1 x z) hbl (add_nonneg (norm_nonneg _)
      (one_div_pos.2 (hsrc.2.2.1 x)).le)
  have hf : ¬ Q.passes K H r (Q.out K H ω (r - 1)) S ω := hfail
  rw [hout] at hf
  unfold AsmPath.passes at hf
  rw [hRω, ordCover_slope hr, mul_one, hKθ] at hf
  have hnear : ∀ y, |nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀ y -
      nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω y| ≤
        2 * H.h ^ 2 * Real.exp (-(7 * θ * Q.τ r / 16)) := hsec.near
  obtain ⟨ξ₀, hξ₀, c, hc, hcs, L, hL, hLD, hm1, hm2, hres⟩ := HCt l kt
    (chartNum H.u H.M (Q.τ r)) H.u H.T H.M H.d H.h (Q.τ r) (ordScale H.u r + 1) (K.Chl r) (K.k r)
    Q.Fa (Q.R 1 ω₀) (Q.out K H ω₀ (r - 1)) S (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω)
    (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω₀)
    (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω)
    (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω₀ (r - 1)) ω₀) ((𝒟 θ).cell H l r) ((𝒟 θ).net H l r)
    ((𝒟 θ).sets H l r) 𝒩 hu1' hs₁ hg hann hτe hτT hτ.2 (by linarith [hτ.1])
    (by linarith [hch.1]) hch.2.1 hch.2.2 (ordCover_suppR hQ ω₀) (ordCover_realPt hQ ω₀ S) hSX
    (ordCover_reg_ne hQ hSne) hsep hsrc hsrc₀ (ordCover_m _ _ _) hβ (by rw [hβ₀, hβ]) hG
    hst₀.2.2 hcap hcap₀ hent hLω.2.2 hk34 hCh hnat.1 hAt.fam (fun y z hyz =>
      (hAt.small y z hyz).trans
          (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hτ.2 hθ.le]))) hDS hnear
              hfarω hf hnet
  refine ⟨ξ₀, hξ₀, c, hc, hcs, L, hL, hLD, ?_, ?_, ?_⟩
  · rw [hKθ]; exact hm1
  · rw [hKθ]; exact hm2
  · rw [hKθ]; exact hres

end AndersonEdge
