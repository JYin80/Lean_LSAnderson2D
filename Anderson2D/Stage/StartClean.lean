module

public import Anderson2D.Stage.StepTestsE
public import Anderson2D.Stage.StartProb
public import Anderson2D.Evol.ComparisonStep

/-!
# The start event with the clean tests

Draw bounds and chaos sums of the clean observables on the last clean half `[s₀/2, s₀]`, the
start event `startEvent'` that adds them, its failure bound, and the smoothing and row steps on
it (Proposition 8 [wa:prop]).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The clean chaos observables: `Q`, `𝒫^♮` and `diag(𝒬^j1)` for `1 ≤ j < j_max`. -/
def cleanObs (jmax : ℕ) : List (RespData l → Matrix (Site l) (Site l) ℂ) :=
  [fun d => analyticQ d.G d.β, pNat] ++
    (List.range (jmax - 1)).map (fun j => fun d => diagonal (d.Qd ^ (j + 1) *ᵥ fun _ => 1))

/-- The clean tests on a grid: draw bounds at every node, and chaos sums of the clean observables
with the regularized Hessian `comparisonStep_quadProc` on windows after `s₀/2`. -/
def cleanTests (E 𝔪 𝔟 cg ρ : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω |
    let γ := 1 / 𝔪
    let s₀ := dExp * Real.log 𝔟
    let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
    (∀ i, i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
    ∀ X ∈ cleanObs (l := l) jmax, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
      ∀ a a' : Site l,
        ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (comparisonStep_quadProc E 𝔪 cg ρ m g X i a a' ω *ᵥ w i) -
            (comparisonStep_quadProc E 𝔪 cg ρ m g X i a a' ω).trace)‖ ≤
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ))}

/-- The start event with the clean tests: `startEvent ∩ π_{k₀}⁻¹(cleanTests)`. -/
def startEvent' (E 𝔪 𝔟 cg ρ Ca Cs Bs : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) (k₀ : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  startEvent E 𝔪 𝔟 ρ Ca Cs Bs jmax m g k₀ ∩
    truncSpace k₀ ⁻¹' cleanTests (l := l) (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 cg ρ jmax m
      (truncNodes g k₀)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- `startEvent'` is contained in `startEvent`. -/
theorem startEvent'_sub (E 𝔪 𝔟 cg ρ Ca Cs Bs : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n)
    (k₀ : ℕ) :
    startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca Cs Bs jmax m g k₀ ⊆
      startEvent E 𝔪 𝔟 ρ Ca Cs Bs jmax m g k₀ :=
  Set.inter_subset_left

/-! ### Second-order caps at a point (§13.9, the clean powers `𝒬^j1`) -/

section PointCaps

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- `f` is `C³` on the open set `U` and its derivatives of order `0`, `1`, `2` at `p` are at most
`M`. -/
def startClean_cap {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (U : Set S) (p : S) (M : ℝ)
    (f : S → A) : Prop :=
  ContDiffOn ℝ 3 f U ∧ ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f p‖ ≤ M

/-- A cap is nonnegative. -/
private theorem sclCap_nonneg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {U : Set S} {p : S}
    {M : ℝ} {f : S → A} (h : startClean_cap U p M f) : 0 ≤ M :=
  (norm_nonneg _).trans (h.2 0 (by norm_num))

/-- A cap passes to larger bounds. -/
private theorem sclCap_mono {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {U : Set S} {p : S}
    {M M' : ℝ} {f : S → A} (h : startClean_cap U p M f) (hM : M ≤ M') : startClean_cap U p M' f :=
  ⟨h.1, fun i hi => (h.2 i hi).trans hM⟩

/-- The constant `1` has cap `1`. -/
private theorem sclCap_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    (U : Set S) (p : S) : startClean_cap U p 1 (fun _ => (1 : A)) := by
  refine ⟨contDiffOn_const, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero, norm_one]
  · rw [iteratedFDeriv_const_of_ne hi0.ne', Pi.zero_apply, norm_zero]
    exact zero_le_one

/-- The cap of a product: `‖D^i(fg)‖ ≤ ∑ C(i,j)‖D^jf‖‖D^{i−j}g‖ ≤ 4MN` for `i ≤ 2`. -/
private theorem sclCap_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {U : Set S}
    (hU : IsOpen U) {p : S} (hp : p ∈ U) {M N : ℝ} {f g : S → A} (hf : startClean_cap U p M f)
    (hg : startClean_cap U p N g) : startClean_cap U p (4 * M * N) (fun q => f q * g q) := by
  have hM := sclCap_nonneg hf
  have hN := sclCap_nonneg hg
  refine ⟨hf.1.mul hg.1, fun i hi => ?_⟩
  have h := norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hU.uniqueDiffOn hp
    (n := i) (by exact_mod_cast (show i ≤ 3 by omega))
  rw [iteratedFDerivWithin_of_isOpen i hU hp] at h
  refine h.trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDerivWithin ℝ j f U p‖ * ‖iteratedFDerivWithin ℝ (i - j) g U p‖ ≤
        (i.choose j : ℝ) * (M * N) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [iteratedFDerivWithin_of_isOpen j hU hp, iteratedFDerivWithin_of_isOpen (i - j) hU hp,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 j (by omega)) (hg.2 (i - j) (by omega))
      (norm_nonneg _) hM) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hc : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [hc]
  have h2 : (2 : ℝ) ^ i ≤ 4 := by
    calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hi
      _ = 4 := by norm_num
  nlinarith [mul_nonneg hM hN]

/-- The cap of a finite sum: `‖D^i ∑_b f_b‖ ≤ |s|M`. -/
private theorem sclCap_sum {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {U : Set S}
    (hU : IsOpen U) {p : S} (hp : p ∈ U) {ι : Type*} (s : Finset ι) {M : ℝ} {f : ι → S → A}
    (hf : ∀ b ∈ s, startClean_cap U p M (f b)) :
    startClean_cap U p (s.card * M) (fun q => ∑ b ∈ s, f b q) := by
  refine ⟨ContDiffOn.sum fun b hb => (hf b hb).1, fun i hi => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun b hb =>
    (((hf b hb).1.contDiffAt (hU.mem_nhds hp)).of_le (by exact_mod_cast (show i ≤ 3 by omega)))]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ s, ‖iteratedFDeriv ℝ i (f b) p‖ ≤ ∑ _b ∈ s, M :=
        Finset.sum_le_sum fun b hb => (hf b hb).2 i hi
    _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The cap of a real function cast to `ℂ` is unchanged. -/
private theorem sclCap_ofReal {U : Set S} (hU : IsOpen U) {p : S} (hp : p ∈ U) {M : ℝ}
    {f : S → ℝ} (hf : startClean_cap U p M f) : startClean_cap U p M (fun q => (f q : ℂ)) := by
  have e : (fun q => (f q : ℂ)) = Complex.ofRealLI ∘ f := rfl
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hf.1, fun i hi => ?_⟩
  rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
    (hf.1.contDiffAt (hU.mem_nhds hp)) (by exact_mod_cast (show i ≤ 3 by omega))]
  exact hf.2 i hi

/-- `|D^i(x⁻¹)| = i!x^{−1−i} ≤ 16` at `x ≥ 1/2` for `i ≤ 2`. -/
private theorem scl_inv_deriv {x : ℝ} (hx : 1 / 2 ≤ x) {i : ℕ} (hi : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => t⁻¹) x‖ ≤ 16 := by
  have hx0 : 0 < x := by linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have e : (fun t : ℝ => t⁻¹) = Inv.inv := rfl
  rw [e, iter_deriv_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_natCast, norm_zpow, Real.norm_of_nonneg hx0.le]
  have hxi : x⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hx0 (by norm_num)]
    linarith
  have hxi0 : 0 ≤ x⁻¹ := (inv_pos.2 hx0).le
  have ez : x ^ (-1 - (i : ℤ)) = (x⁻¹) ^ (i + 1) := by
    rw [← zpow_natCast, _root_.inv_zpow', show -((i + 1 : ℕ) : ℤ) = -1 - (i : ℤ) by push_cast; ring]
  rw [ez]
  have h := pow_le_pow_left₀ hxi0 hxi (i + 1)
  interval_cases i <;> norm_num [Nat.factorial] at h ⊢ <;> linarith

/-- The cap of `1/f` for a real `f ≥ 1/2` at `p`, positive on `U`, with cap `D ≥ 1`:
`‖D^i(1/f)‖ ≤ i!·16·D^i ≤ 32D²`. -/
private theorem sclCap_inv {U : Set S} (hU : IsOpen U) {p : S} (hp : p ∈ U) {D : ℝ} (hD : 1 ≤ D)
    {f : S → ℝ} (hf : startClean_cap U p D f) (hpos : ∀ q ∈ U, 0 < f q) (hfp : 1 / 2 ≤ f p) :
    startClean_cap U p (32 * D ^ 2) (fun q => (f q)⁻¹) := by
  have hinv : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ioi 0) := fun t ht =>
    (contDiffAt_inv ℝ (ne_of_gt ht)).contDiffWithinAt
  refine ⟨hf.1.inv fun q hq => (hpos q hq).ne', fun i hi => ?_⟩
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := i) hinv hf.1
    (by exact_mod_cast (show i ≤ 3 by omega)) (isOpen_Ioi.uniqueDiffOn) hU.uniqueDiffOn
    (fun q hq => hpos q hq) hp (C := 16) (D := D)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioi (show f p ∈ Set.Ioi 0 from hpos p hp)]
      exact scl_inv_deriv hfp (by omega))
    (fun j hj1 hj2 => by
      rw [iteratedFDerivWithin_of_isOpen j hU hp]
      exact (hf.2 j (by omega)).trans (le_self_pow₀ hD (by omega)))
  rw [iteratedFDerivWithin_of_isOpen i hU hp] at h
  refine h.trans ?_
  have hD0 : 0 ≤ D := by linarith
  have hfac : (i.factorial : ℝ) ≤ 2 := by
    interval_cases i <;> norm_num
  have hDi : D ^ i ≤ D ^ 2 := pow_le_pow_right₀ hD hi
  calc (i.factorial : ℝ) * 16 * D ^ i ≤ 2 * 16 * D ^ 2 := by gcongr
    _ = 32 * D ^ 2 := by ring

end PointCaps

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex, and contains the norm
ball of the same radius. -/
private theorem scl_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      ∀ q : (Site l → ℝ) × ℝ, ‖q - p‖ ≤ ‖q.1 - p.1‖ + |q.2 - p.2| := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, fun q => ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
      simp only [Prod.fst_add, Prod.smul_fst]; module
    have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
      rw [e1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
      rw [e2]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
    · nlinarith
    · nlinarith
  · refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [Prod.fst_sub]; linarith [abs_nonneg (q.2 - p.2)]
    · rw [Prod.snd_sub, Real.norm_eq_abs]; linarith [norm_nonneg (q.1 - p.1)]

/-- The derivative caps of the clean powers `diag(𝒬^k1)`, `k ≤ K`, on a step ball (§13.9, the
analytic powers of (14.6) [wa:triangular]): at a state of the prefix `0 ≤ s ≤ C_T log 𝔪` where
the node conditions hold, the entries of `diag(𝒬^k1)` along the continuation step from `ν₀` are
`C³` on the ball `‖Z' − Z‖_∞ + |s' − s| < V^{−A}/C`, `V = l²`, and their second derivative at the
state is at most `CV^A`. -/
private theorem scl_powCaps (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) (K : ℕ) :
    ∃ C A 𝔪₁ : ℝ, 1 ≤ C ∧ 0 ≤ A ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    ∀ k : ℕ, k ≤ K → ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ))
        (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀ q a b)
        {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C * ((l : ℝ) ^ 2) ^ (-A)} ∧
      ‖iteratedFDeriv ℝ 2 (fun q => comparisonNode_fn E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ))
        (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀ q a b) p‖ ≤ C * ((l : ℝ) ^ 2) ^ A := by
  classical
  obtain ⟨C₁, A₁, 𝔪c, hC₁, hA₁, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, h𝔪b0, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨max (4 * C₁) ((2048 * 256 * C₁ ^ 4) ^ K), max A₁ (K * (4 * A₁ + 1)), max 𝔪c 𝔪b,
    le_trans (by linarith) (le_max_left _ _), le_trans hA₁ (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg k hk a b
  set V : ℝ := (l : ℝ) ^ 2 with hV
  set ρ : ℝ := V ^ (-aρ) with hρ
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  obtain ⟨-, hc⟩ := hcaps 𝔪 (le_trans (le_max_left _ _) h𝔪) l hl hlC E hE m hm hgap p ν₀ hs0 hsT
    hmarg
  obtain ⟨-, hνp, -, hy, -, -⟩ := hbranch 𝔪 (le_trans (le_max_right _ _) h𝔪) l hl hlC E hE m hm
    hgap p ν₀ hs0 hsT hmarg
  have hνp' : (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ := hνp
  have h𝔪0 : 0 < 𝔪 := lt_of_lt_of_le h𝔪b0 (le_trans (le_max_right _ _) h𝔪)
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add] at h
    exact pos_of_mul_pos_right h hγ.le
  -- the balls
  have hC₁0 : 0 < C₁ := by linarith
  set K₁ : ℝ := C₁ * V ^ A₁ with hK₁
  have hVA : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 hA₁
  have hK₁1 : 1 ≤ K₁ := by nlinarith
  set r : ℝ := 1 / C₁ * V ^ (-A₁) with hr
  have hr0 : 0 < r := by positivity
  have hK₁r : K₁ * (r / 4) = 1 / 4 := by
    rw [hK₁, hr, Real.rpow_neg hV0.le]
    field_simp
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r / 4} with hU
  obtain ⟨hUo, hUc, hUn⟩ := scl_W p (r / 4)
  have hUW : U ⊆ W := fun q hq => by
    simp only [hU, hW, Set.mem_ofPred_eq] at hq ⊢
    linarith
  have hpU : p ∈ U := by
    simp only [hU, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    positivity
  have hWo : IsOpen W := (scl_W p r).1
  -- the entries of `Q` and the field along the step
  have hQmem : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  have hDmem : (fun d : RespData l => diagonal d.ν) ∈ comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  set qf : Site l → Site l → (Site l → ℝ) × ℝ → ℂ := fun a b q =>
    comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => analyticQ d.G d.β) ν₀ q a b with hqf
  set df : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q =>
    comparisonNode_fn E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x with hdf
  set yf : Site l → (Site l → ℝ) × ℝ → ℝ := fun x q => (df x q).im with hyf
  have hyf' : ∀ x, yf x = Complex.imCLM ∘ df x := fun x => rfl
  have hyC : ∀ x, ContDiffOn ℝ 3 (yf x) W := fun x => by
    rw [hyf']
    exact Complex.imCLM.contDiff.comp_contDiffOn (hc _ hDmem x x).1
  have hyD : ∀ x, ∀ q ∈ W, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (yf x) q‖ ≤ K₁ := by
    intro x q hq i hi1 hi3
    rw [hyf']
    refine (Complex.imCLM.norm_iteratedFDeriv_comp_left
      ((hc _ hDmem x x).1.contDiffAt (hWo.mem_nhds hq)) (by exact_mod_cast hi3)).trans ?_
    have hn : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun z => by simpa using Complex.abs_im_le_norm z
    refine (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact (hc _ hDmem x x).2 q hq i (Finset.mem_Icc.2 ⟨hi1, hi3⟩)
  have hyp : ∀ x, yf x p = (clData E (1 / 𝔪) m.im p ν₀).y x := fun x => by
    simp only [hyf, hdf, comparisonNode_fn, diagonal_apply_eq, RespData.y]
    rw [hνp']
  -- the field stays above `1/4` on the small ball
  have hypos : ∀ x, ∀ q ∈ U, 0 < yf x q := by
    intro x q hq
    have hmv := hUc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := yf x)
      (fun z hz => ((hyC x).contDiffAt (hWo.mem_nhds (hUW hz))).differentiableAt (by norm_num))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one]
        exact hyD x z (hUW hz) 1 le_rfl (by norm_num)) hpU hq
    have hqp : ‖q - p‖ < r / 4 := lt_of_le_of_lt (hUn q) hq
    have h1 : ‖yf x q - yf x p‖ ≤ 1 / 4 := by
      refine hmv.trans ?_
      rw [← hK₁r]
      exact mul_le_mul_of_nonneg_left hqp.le (by linarith)
    rw [Real.norm_eq_abs] at h1
    have h2 := (abs_le.1 h1).1
    have h3 := (hy x).1
    rw [← hyp x] at h3
    linarith
  -- the caps at the state
  set T : ℝ := 4 * K₁ with hT
  have hT1 : 1 ≤ T := by linarith
  have hT4 : 4 ≤ T := by linarith
  have hycap : ∀ x, startClean_cap U p T (yf x) := by
    intro x
    refine ⟨(hyC x).mono hUW, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, hyp x, Real.norm_eq_abs,
        abs_of_pos (by linarith [(hy x).1])]
      linarith [(hy x).2]
    · exact (hyD x p (hUW hpU) i hi0 (by omega)).trans (by linarith)
  have hQp : ∀ x z, ‖qf x z p‖ ≤ 4 := by
    intro x z
    have hβ : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ (Real.exp_pos _)
    obtain ⟨-, hw⟩ := typicalImproveSteps_ward hβ hmarg.1
    set G := (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹ with hG
    have hyx : ∀ w, (ν₀ w).im = m.im * (clData E (1 / 𝔪) m.im p ν₀).y w := fun w => by
      simp only [RespData.y, clData, Complex.div_ofReal_im]
      field_simp
    have hsingle : remVar (1 / 𝔪) p.2 * (‖G x z‖ ^ 2 * (ν₀ z).im) ≤ (ν₀ x).im := by
      rw [hw x]
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      exact Finset.single_le_sum (f := fun c => ‖G x c‖ ^ 2 * (ν₀ c).im)
        (fun c _ => mul_nonneg (sq_nonneg _) (by rw [hyx c]; nlinarith [(hy c).1]))
        (Finset.mem_univ z)
    have e : ‖qf x z p‖ = remVar (1 / 𝔪) p.2 * ‖G x z‖ ^ 2 := by
      simp only [hqf, comparisonNode_fn]
      rw [hνp']
      simp only [analyticQ, clData, of_apply, Matrix.smul_apply, smul_eq_mul, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, ← hG]
      rw [abs_of_pos hY, abs_of_pos hβ, abs_of_pos (inv_pos.2 hY)]
      field_simp
    rw [e]
    rw [hyx x, hyx z] at hsingle
    have h1 := (hy z).1
    have h2 := (hy x).2
    have hG0 : 0 ≤ remVar (1 / 𝔪) p.2 * ‖G x z‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hG0]
  have hqcap : ∀ x z, startClean_cap U p T (qf x z) := by
    intro x z
    refine ⟨(hc _ hQmem x z).1.mono hUW, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
      exact (hQp x z).trans hT4
    · exact ((hc _ hQmem x z).2 p (hUW hpU) i (Finset.mem_Icc.2 ⟨hi0, by omega⟩)).trans
        (by linarith)
  -- the matrix `𝒬` along the step
  have hQd : ∀ q x z, (clData E (1 / 𝔪) m.im q ((contStep E (1 / 𝔪) ρ q ν₀).getD 0)).Qd x z =
      qf x z q * (((yf z q * (yf x q)⁻¹ : ℝ)) : ℂ) := by
    intro q x z
    simp only [RespData.Qd, of_apply, hqf, hyf, hdf, comparisonNode_fn, analyticQ,
      diagonal_apply_eq, RespData.y, div_eq_mul_inv]
  have hQdcap : ∀ x z, startClean_cap U p (512 * T ^ 4)
      (fun q => (clData E (1 / 𝔪) m.im q ((contStep E (1 / 𝔪) ρ q ν₀).getD 0)).Qd x z) := by
    intro x z
    have h1 := sclCap_inv hUo hpU hT1 (hycap x) (hypos x) (by rw [hyp x]; exact (hy x).1)
    have h2 := sclCap_ofReal hUo hpU (sclCap_mul hUo hpU (hycap z) h1)
    have h3 := sclCap_mul hUo hpU (hqcap x z) h2
    have e : (fun q => (clData E (1 / 𝔪) m.im q ((contStep E (1 / 𝔪) ρ q ν₀).getD 0)).Qd x z) =
        fun q => qf x z q * (((yf z q * (yf x q)⁻¹ : ℝ)) : ℂ) := funext fun q => hQd q x z
    rw [e]
    exact sclCap_mono h3 (le_of_eq (by ring))
  -- the powers
  set vf : ℕ → (Site l → ℝ) × ℝ → Site l → ℂ := fun j q =>
    (clData E (1 / 𝔪) m.im q ((contStep E (1 / 𝔪) ρ q ν₀).getD 0)).Qd ^ j *ᵥ fun _ => 1
    with hvf
  have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) = V := by
    rw [Finset.card_univ]
    exact typicalImproveSteps_card
  have hvcap : ∀ j x, startClean_cap U p ((2048 * V * T ^ 4) ^ j) (fun q => vf j q x) := by
    intro j
    induction j with
    | zero =>
      intro x
      have e : (fun q => vf 0 q x) = fun _ => (1 : ℂ) := by
        funext q
        simp only [hvf, pow_zero, one_mulVec]
      rw [e, pow_zero]
      exact sclCap_one U p
    | succ j ih =>
      intro x
      have e : (fun q => vf (j + 1) q x) = fun q => ∑ z ∈ (Finset.univ : Finset (Site l)),
          (clData E (1 / 𝔪) m.im q ((contStep E (1 / 𝔪) ρ q ν₀).getD 0)).Qd x z * vf j q z := by
        funext q
        simp only [hvf, pow_succ', ← mulVec_mulVec]
        rfl
      rw [e]
      have h := sclCap_sum hUo hpU Finset.univ (M := 4 * (512 * T ^ 4) * (2048 * V * T ^ 4) ^ j)
        (f := fun z q => (clData E (1 / 𝔪) m.im q ((contStep E (1 / 𝔪) ρ q ν₀).getD 0)).Qd x z *
          vf j q z) fun z _ => sclCap_mul hUo hpU (hQdcap x z) (ih z)
      rw [hcard] at h
      exact sclCap_mono h (le_of_eq (by ring))
  -- the entries of `diag(𝒬^k1)`
  set C : ℝ := max (4 * C₁) ((2048 * 256 * C₁ ^ 4) ^ K) with hC
  set A : ℝ := max A₁ (K * (4 * A₁ + 1)) with hA
  have hC4 : 4 * C₁ ≤ C := le_max_left _ _
  have hUA : {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C * V ^ (-A)} ⊆ U := by
    intro q hq
    simp only [hU, Set.mem_ofPred_eq] at hq ⊢
    refine lt_of_lt_of_le hq ?_
    have h1 : 1 / C ≤ 1 / (4 * C₁) := one_div_le_one_div_of_le (by positivity) hC4
    have h2 : V ^ (-A) ≤ V ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [le_max_left A₁ (K * (4 * A₁ + 1))])
    calc 1 / C * V ^ (-A) ≤ 1 / (4 * C₁) * V ^ (-A₁) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = r / 4 := by rw [hr]; ring
  have hbase1 : 1 ≤ 2048 * V * T ^ 4 := by
    have : 1 ≤ T ^ 4 := one_le_pow₀ hT1
    nlinarith
  have hbound : (2048 * V * T ^ 4) ^ k ≤ C * V ^ A := by
    have h1 : (2048 * V * T ^ 4) ^ k ≤ (2048 * V * T ^ 4) ^ K := pow_le_pow_right₀ hbase1 hk
    have e : 2048 * V * T ^ 4 = (2048 * 256 * C₁ ^ 4) * V ^ (4 * A₁ + 1) := by
      rw [hT, hK₁, Real.rpow_add hV0, Real.rpow_one, mul_comm 4 A₁, Real.rpow_mul hV0.le]
      norm_cast
      ring
    have e2 : (2048 * V * T ^ 4) ^ K = (2048 * 256 * C₁ ^ 4) ^ K * V ^ (K * (4 * A₁ + 1)) := by
      rw [e, mul_pow, mul_comm (K : ℝ), Real.rpow_mul hV0.le, Real.rpow_natCast]
    rw [e2] at h1
    refine h1.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hV1
      (le_max_right _ _)) (by positivity) (by positivity))
  by_cases hab : a = b
  · subst hab
    have e : (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ
        (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀ q a a) = fun q => vf k q a := by
      funext q
      simp only [comparisonNode_fn, diagonal_apply_eq, hvf]
    rw [e]
    exact ⟨(hvcap k a).1.mono hUA, ((hvcap k a).2 2 le_rfl).trans hbound⟩
  · have e : (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ
        (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀ q a b) = fun _ => (0 : ℂ) := by
      funext q
      simp only [comparisonNode_fn, diagonal_apply_ne _ hab]
    rw [e, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, norm_zero]
    exact ⟨contDiffOn_const, by positivity⟩

/-! ### Measurability of the clean second-order coefficients -/

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem scl_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

/-- A second directional derivative, taken where the function is differentiable near the
point and its derivative is differentiable at the point, and `0` elsewhere, is measurable
when every translate along the two directions is. -/
private theorem scl_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u v : E') {r : ℝ} (hr : 0 < r)
    (hf : ∀ t t' : ℝ, Measurable fun ω => f ω (x ω + t • u + t' • v))
    (hd : ∀ ω ∈ S, ∀ z, ‖z - x ω‖ < r → DifferentiableAt ℝ (f ω) z)
    (hd2 : ∀ ω ∈ S, DifferentiableAt ℝ (fderiv ℝ (f ω)) (x ω)) :
    Measurable (S.indicator fun ω => iteratedFDeriv ℝ 2 (f ω) (x ω) ![u, v]) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖u‖ / r)
  have hc : ∀ N : ℕ, ‖((N : ℝ) + N₀ + 1)⁻¹ • u‖ < r := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + N₀ + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at hN₀
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmeas : ∀ c : ℝ, ‖c • u‖ < r →
      Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω + c • u) v) := fun c hcu =>
    scl_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
  have h0 : Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) v) := by
    simpa using hmeas 0 (by simpa using hr)
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => fun ω =>
    ((N : ℝ) + N₀ + 1) • (S.indicator (fun ω => fderiv ℝ (f ω)
      (x ω + ((N : ℝ) + N₀ + 1)⁻¹ • u) v) ω - S.indicator (fun ω => fderiv ℝ (f ω) (x ω) v) ω))
    (fun N => ((hmeas _ (hc N)).sub h0).const_smul ((N : ℝ) + N₀ + 1)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    rw [iteratedFDeriv_two_apply]
    have hlim := ((hd2 ω hω).hasFDerivAt.lim_real u).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_atTop_add_const_right _ (N₀ : ℝ) tendsto_natCast_atTop_atTop))
    have happ := ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp hlim
    refine happ.congr fun N => ?_
    simp [Function.comp_def]
  · simp only [Set.indicator_of_notMem hω, sub_zero, smul_zero]
    exact tendsto_const_nhds

end Limits

/-- Complex matrix inversion is Borel. -/
private theorem scl_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- The clean power `diag(𝒬^k1)` along the continuation step is a Borel function of the state
and the previous root. -/
private theorem scl_pow_fn_meas (E γ Y ρ : ℝ) (k : ℕ) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) q.2 q.1 := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).G := by
    simp only [clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (scl_meas_inv hP.measurable)
  have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).β := by
    simp only [clData, remVar]
    fun_prop
  have hν : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).ν := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [clData]
    fun_prop
  have hy : ∀ a, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y q.1 q.2).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hQd : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).Qd := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [RespData.Qd, of_apply]
    have h1 := hG.eval_matrix (i := a) (j := b)
    have h2 := Complex.measurable_ofReal.comp ((hy b).div (hy a))
    exact ((Complex.measurable_ofReal.comp hβ).mul (h1.pow_const 2)).mul h2
  have hc : Continuous fun M : Matrix (Site l) (Site l) ℂ =>
      diagonal (M ^ k *ᵥ fun _ => (1 : ℂ)) :=
    ((continuous_pow k).matrix_mulVec continuous_const).matrix_diagonal
  exact hc.measurable.comp (hQd.comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2))

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem scl_gridX_meas {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- A function of the state that is `C³` on a step ball is `C³` in `Z` at fixed `s` inside it. -/
private theorem scl_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 3 F {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) {Z : Site l → ℝ}
    (hZ : ‖Z - p.1‖ < r) : ContDiffAt ℝ 3 (fun Z' => F (Z', p.2)) Z := by
  have hW := (scl_W p r).1
  have hmem : (Z, p.2) ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
    simpa using hZ
  exact (hF.contDiffAt (hW.mem_nhds hmem)).comp Z (contDiffAt_id.prodMk contDiffAt_const)

/-- The stopped second-order coefficients of the clean powers `diag(𝒬^k1)`, `k ≤ K`, at node `j`
are measurable for the past at `j` and at most `CV^A` (§13.9, the analytic powers of (14.6)
[wa:triangular]). -/
private theorem scl_powProc (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) (K : ℕ) :
    ∃ C A 𝔪₁ : ℝ, 1 ≤ C ∧ 0 ≤ A ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    ∀ k : ℕ, k ≤ K → ∀ a b : Site l, ∀ j : ℕ,
      Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg
        (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) j a b) ∧
      ∀ (ω : GridSpace (Site l) n Ωs) (y y' : Site l),
        ‖comparisonStep_quadProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
          (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) j a b ω y y'‖ ≤ C * ((l : ℝ) ^ 2) ^ A := by
  obtain ⟨C, A, 𝔪c, hC, hA, hcaps⟩ := scl_powCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ K
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨C, A, max 𝔪c 𝔪s, hC, hA, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT k hk a b j
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  set X : RespData l → Matrix (Site l) (Site l) ℂ := fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)
    with hX
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hr0 : 0 < 1 / C * ((l : ℝ) ^ 2) ^ (-A) := by
    have : 0 < C := by linarith
    positivity
  have hnode : ∀ ω : GridSpace (Site l) n Ωs, comparisonStep_good E 𝔪 cg ρ m g ω j →
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ X
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
          |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C * ((l : ℝ) ^ 2) ^ (-A)} ∧
      ‖iteratedFDeriv ℝ 2 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ X
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b) (gridX g (1 / 𝔪) j ω, gridTime g j)‖ ≤
        C * ((l : ℝ) ^ 2) ^ A := fun ω hω =>
    hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (typicalImproveSteps_time g j).1
      ((typicalImproveSteps_time g j).2.1.trans hT) hω.2 k hk a b
  refine ⟨?_, fun ω y y' => ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
      scl_gridX_meas g _ le_rfl
    obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
    have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
        Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
          (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
      fun z hz => (hz.prodMk measurable_const).prodMk hν
    set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
    have hS : MeasurableSet[gridPast j] S :=
      (hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).1
    have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
        Measurable[gridPast j] (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
      fun z hz => ((scl_pow_fn_meas E (1 / 𝔪) m.im ρ k).comp (hpν z hz)).eval_matrix
    refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine scl_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (scl_slice (hnode ω hω).1 hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((scl_slice (hnode ω hω).1 (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  · by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
    · have e : comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y' =
          iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
            (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1] := by
        simp only [comparisonStep_quadProc, h, ↓reduceIte, comparisonStep_quad, of_apply]
      rw [e]
      have hpW : (gridX g (1 / 𝔪) j ω, gridTime g j) ∈ {q : (Site l → ℝ) × ℝ |
          ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
            |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C * ((l : ℝ) ^ 2) ^ (-A)} := by
        simpa using hr0
      exact (typicalImproveSteps_quad_le (scl_W _ _).1 (hnode ω h).1 hpW y y').trans
        (hnode ω h).2
    · simp only [comparisonStep_quadProc, h, ↓reduceIte, Matrix.zero_apply, norm_zero]
      positivity

/-- The stopped second-order coefficients of the clean observables `Q`, `𝒫^♮` and `diag(𝒬^j1)`,
`1 ≤ j < j_max`, are measurable for the past at their node and at most `CV^A`, `V = l²`, at every
node of a grid of final time at most `log 𝔪` (§13.9, (13.12) [cl:analytic] and the analytic
powers of (14.6) [wa:triangular]). -/
private theorem scl_cleanCaps (aE cg Cg CL aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (haρ : 19 ≤ aρ) (jmax : ℕ) :
    ∃ C A 𝔪₁ : ℝ, 1 ≤ C ∧ 0 ≤ A ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    ∀ X ∈ cleanObs (l := l) jmax, ∀ a a' : Site l, ∀ j : ℕ,
      Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg
        (((l : ℝ) ^ 2) ^ (-aρ)) m g X j a a') ∧
      ∀ (ω : GridSpace (Site l) n Ωs) (y y' : Site l),
        ‖comparisonStep_quadProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j a a' ω y y'‖ ≤
          C * ((l : ℝ) ^ 2) ^ A := by
  obtain ⟨C₁, A₁, C₃, C₄, 𝔪₁, hC₁, hA₁, -, -, hNC⟩ :=
    lateSmoothSteps_nodeCaps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨C₂, A₂, 𝔪₂, hC₂, hA₂, hPow⟩ :=
    scl_powProc aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ jmax
  obtain ⟨𝔪₃, hMs⟩ := comparisonStep_measurable aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪₄, hMp⟩ := lateSmoothSteps_pNatMeas aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  refine ⟨max C₁ C₂, max A₁ A₂, max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄), le_trans hC₁ (le_max_left _ _),
    le_trans hA₁ (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT X hX a a' j
  have hT1 : g.time (Fin.last n) ≤ 1 * Real.log 𝔪 := by rwa [one_mul]
  have h1 : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h2 : 𝔪₂ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h3 : 𝔪₃ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h4 : 𝔪₄ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hmono : ∀ {C' A' : ℝ}, C' ≤ max C₁ C₂ → A' ≤ max A₁ A₂ → 0 ≤ C' →
      C' * ((l : ℝ) ^ 2) ^ A' ≤ max C₁ C₂ * ((l : ℝ) ^ 2) ^ max A₁ A₂ := fun hC hA hC0 =>
    mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hV1 hA) (by positivity) (hC0.trans hC)
  have hQmem : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  simp only [cleanObs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hX
  rcases hX with (rfl | rfl) | ⟨i, hi, rfl⟩
  · refine ⟨((hMs 𝔪 h3 l hl hlC E hE m hm hgap n Ωs g hT1 j).2 _ hQmem).2 a a', fun ω y y' => ?_⟩
    exact ((hNC 𝔪 h1 l hl hlC E hE m hm hgap n Ωs g hT1 ω j _ (Or.inl rfl)).1 a a' y y').trans
      (hmono (le_max_left _ _) (le_max_left _ _) (by linarith))
  · refine ⟨(hMp 𝔪 h4 l hl hlC E hE m hm hgap n Ωs g hT1 j).2 a a', fun ω y y' => ?_⟩
    exact ((hNC 𝔪 h1 l hl hlC E hE m hm hgap n Ωs g hT1 ω j _ (Or.inr rfl)).1 a a' y y').trans
      (hmono (le_max_left _ _) (le_max_left _ _) (by linarith))
  · obtain ⟨hme, hcap⟩ := hPow 𝔪 h2 l hl hlC E hE m hm hgap n Ωs g hT1 (i + 1) (by omega) a a' j
    exact ⟨hme, fun ω y y' => (hcap ω y y').trans
      (hmono (le_max_right _ _) (le_max_right _ _) (by linarith))⟩

/-- The chaos rate of the clean tests: `L·V²` sums at tolerance `V^{−4}`, each of bracket at most
`γ²·mesh·V²(CV^A)²`, `γ = 1/𝔪`, fail with total rate at most `𝔪^{−D_S}/2` when
`16LC² ≤ 𝔪²`, `𝔪 ≤ V`, `mesh ≤ V^{−A_g}` and `A_g ≥ 2A + 12 + D_S`. -/
private theorem scl_rate_chaos {V 𝔪 DS C A Ag M L : ℝ} (h𝔪 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hL : 0 ≤ L)
    (hLC : 16 * L * C ^ 2 ≤ 𝔪 ^ 2) (hM : M ≤ V ^ (-Ag))
    (hAg : 2 * A + 12 + DS ≤ Ag) (hDS : 0 ≤ DS) :
    L * V ^ 2 * (8 * (1 / 𝔪 * M * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2) ≤
      𝔪 ^ (-DS) / 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  have hpow : V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 * V ^ (-Ag) =
      V ^ (2 * A + 12 - Ag) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le]
    simp only [← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have hfin : V ^ (2 * A + 12 - Ag) ≤ 𝔪 ^ (-DS) :=
    (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith))
  have hX : 0 ≤ V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 := by positivity
  have e : L * V ^ 2 * (8 * (1 / 𝔪 * M * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2) /
      (V ^ (-(4 : ℝ))) ^ 2) =
      8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * (M * (V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) := by
    ring
  rw [e]
  have h8 : 0 ≤ 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) := by positivity
  calc 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * (M * (V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) ≤
      8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * (V ^ (-Ag) *
        (V ^ 2 * V ^ 2 * (V ^ A) ^ 2 / (V ^ (-(4 : ℝ))) ^ 2)) := by gcongr
    _ = 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * V ^ (2 * A + 12 - Ag) := by rw [← hpow]; ring
    _ ≤ 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) * 𝔪 ^ (-DS) := by gcongr
    _ ≤ 𝔪 ^ (-DS) / 2 := by
        have h1 : 8 * L * C ^ 2 * (1 / 𝔪 ^ 2) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
        nlinarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The failure bound of the start event with the clean tests: the constants of `startTests_prob`,
rate `3𝔪^{−D_S}`. -/
theorem startTests_prob' (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ca Bs : ℝ, 0 < Ca ∧ 0 < Bs ∧
    ∀ CL DS Ab aρ : ℝ, 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → ∀ jmax : ℕ,
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    1 - 3 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real
      (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g ∩
        startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g ∩
        cleanTests E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g) := by
  classical
  obtain ⟨Ca, Bs, hCa, hBs, hst⟩ := startTests_prob aE cg Cg haE hcg hCg
  refine ⟨Ca, Bs, hCa, hBs, fun CL DS Ab aρ hCL hDS hAb haρ jmax => ?_⟩
  obtain ⟨Cs, Ag₀, 𝔪₀, hCs, h0⟩ := hst CL DS Ab aρ hCL hDS hAb haρ jmax
  obtain ⟨C, A, 𝔪₁, hC, hA, hcl⟩ := scl_cleanCaps aE cg Cg CL aρ haE hcg hCL haρ jmax
  set c₀ : ℝ := 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) with hc₀
  refine ⟨Cs, max Ag₀ (max (1 + DS) (2 * A + 12 + DS)),
    max (max 𝔪₀ 𝔪₁) (max c₀ (4 * ((jmax : ℝ) + 2) * C)), hCs, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hl hlC E hE m hm hgapR n Ωs _ P _ g hT hmesh
  have h𝔪₀ : 𝔪₀ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪c : c₀ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 4 * ((jmax : ℝ) + 2) * C ≤ 𝔪 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have hc₀2 : 2 ≤ c₀ := by rw [hc₀]; norm_num [Nat.factorial]
  have h𝔪2 : 2 ≤ 𝔪 := le_trans hc₀2 h𝔪c
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  -- the history and the start tests
  have hmesh₀ := stageStep_mesh_mono g (le_max_left _ _) hmesh
  have hA := h0 𝔪 𝔟 h𝔪₀ h𝔟 h𝔟𝔪 h𝔪𝔟 l hl hlC E hE m hm hgapR n Ωs P g hT hmesh₀
  -- the caps of the clean observables
  have h𝔪3 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h𝔪3 le_rfl m hm
  have hTm : g.time (Fin.last n) ≤ Real.log 𝔪 := by
    have h1 := Real.log_le_log h𝔟 h𝔟𝔪
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ g.time (Fin.last n) := (typicalImproveSteps_time g n).1.trans
      (typicalImproveSteps_time g n).2.1
    nlinarith
  have hcaps := hcl 𝔪 h𝔪₁ l hl hlC E hE m hm hgap n Ωs g hTm
  set V : ℝ := (l : ℝ) ^ 2 with hV
  set ρ : ℝ := V ^ (-aρ) with hρ
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hVm : 𝔪 ≤ V := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := le_self_pow₀ h𝔪1 (by norm_num)
    have h2 : (l : ℝ) ≤ V := by rw [hV]; nlinarith
    linarith
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hmeshV : g.mesh ≤ V ^ (-max Ag₀ (max (1 + DS) (2 * A + 12 + DS))) := hmesh
  have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
    ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
  -- the draw bound
  have hDr := condDraw_test (l := l) P g hγ 0 n
  -- the chaos sums
  set L : ℕ := (cleanObs (l := l) jmax).length with hL
  have hLj : (L : ℝ) ≤ (jmax : ℝ) + 2 := by
    have : L ≤ jmax + 2 := by
      simp only [hL, cleanObs, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]
      omega
    exact_mod_cast this
  have hσ0 : 0 ≤ 1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2 := by positivity
  set σ₂ : ℝ := Real.sqrt (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2) with hσ₂
  have hσ₂2 : σ₂ ^ 2 = 1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2 := Real.sq_sqrt hσ0
  have hr : (0 : ℝ) < V ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hV0 _
  have hτ : IsStopIdx (ι := Site l) (Ωs := Ωs) 0 (fun _ => n) := fun j => MeasurableSet.const _
  have hv0 : ∀ i, 0 ≤ g.stepVarN (1 / 𝔪) i := fun i => (stb_stepVar g hγ.le i).1
  have hCh : ∀ i : Fin L × Site l × Site l,
      Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast 0)
      {ω | ∃ k₁ k₂ : ℕ, 0 ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (0 + n) n ∧
        V ^ (-(4 : ℝ)) ≤ ‖∑ j ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quadProc E 𝔪 cg ρ m g ((cleanObs jmax).get i.1) j i.2.1 i.2.2 ω *ᵥ
              fun y => ((drawAt ω j y : ℝ) : ℂ)) -
            (comparisonStep_quadProc E 𝔪 cg ρ m g ((cleanObs jmax).get i.1) j i.2.1
              i.2.2 ω).trace)‖}
      (8 * σ₂ ^ 2 / (V ^ (-(4 : ℝ))) ^ 2) := by
    intro i
    have hX : (cleanObs (l := l) jmax).get i.1 ∈ cleanObs (l := l) jmax := List.get_mem _ _
    refine condChaos_test P g hγ hr 0 _ (fun j => (hcaps _ hX i.2.1 i.2.2 j).1) _ hτ
      fun ω => ?_
    have hKK : ∀ j, ∑ y, ∑ y', ‖comparisonStep_quadProc E 𝔪 cg ρ m g
        ((cleanObs jmax).get i.1) j i.2.1 i.2.2 ω y y'‖ ^ 2 ≤ V ^ 2 * (C * V ^ A) ^ 2 := by
      intro j
      calc ∑ y, ∑ y', ‖comparisonStep_quadProc E 𝔪 cg ρ m g
            ((cleanObs jmax).get i.1) j i.2.1 i.2.2 ω y y'‖ ^ 2 ≤
          ∑ _y : Site l, ∑ _y' : Site l, (C * V ^ A) ^ 2 :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
              pow_le_pow_left₀ (norm_nonneg _) ((hcaps _ hX i.2.1 i.2.2 j).2 ω y y') 2
        _ = V ^ 2 * (C * V ^ A) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stb_card]
            ring
    calc ∑ j ∈ Finset.Ico 0 (min (0 + n) n), g.stepVarN (1 / 𝔪) j ^ 2 *
          ∑ y, ∑ y', ‖comparisonStep_quadProc E 𝔪 cg ρ m g
            ((cleanObs jmax).get i.1) j i.2.1 i.2.2 ω y y'‖ ^ 2 ≤
        ∑ j ∈ Finset.Ico 0 (min (0 + n) n), g.stepVarN (1 / 𝔪) j *
          (1 / 𝔪 * g.mesh * (V ^ 2 * (C * V ^ A) ^ 2)) :=
          Finset.sum_le_sum fun j _ => by
            rw [sq, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hv0 j)
            exact mul_le_mul (stb_stepVar_mesh g hγ.le j) (hKK j)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
      _ = (∑ j ∈ Finset.Ico 0 (min (0 + n) n), g.stepVarN (1 / 𝔪) j) *
          (1 / 𝔪 * g.mesh * (V ^ 2 * (C * V ^ A) ^ 2)) := by rw [Finset.sum_mul]
      _ ≤ (1 / 𝔪) * (1 / 𝔪 * g.mesh * (V ^ 2 * (C * V ^ A) ^ 2)) :=
          mul_le_mul_of_nonneg_right (stb_sum_stepVar g hγ.le _ _) (by positivity)
      _ = σ₂ ^ 2 := by rw [hσ₂2]; ring
  -- the union of the failure sets
  have hBad := stb_jfb_union (by positivity) (Finset.sum_nonneg fun _ _ => by positivity) hDr
    (stb_jfb_iUnion (fun _ => by positivity) hCh)
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set Bad := {ω : GridSpace (Site l) n Ωs | ∃ i, 0 ≤ i ∧ i < n ∧ i < n ∧ ∃ y,
      g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|} ∪
    ⋃ i : Fin L × Site l × Site l, {ω | ∃ k₁ k₂ : ℕ, 0 ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (0 + n) n ∧
        V ^ (-(4 : ℝ)) ≤ ‖∑ j ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quadProc E 𝔪 cg ρ m g ((cleanObs jmax).get i.1) j i.2.1 i.2.2 ω *ᵥ
              fun y => ((drawAt ω j y : ℝ) : ℂ)) -
            (comparisonStep_quadProc E 𝔪 cg ρ m g ((cleanObs jmax).get i.1) j i.2.1
              i.2.2 ω).trace)‖} with hBaddef
  set rate : ℝ := 2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico 0 (min n n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
    ∑ _i : Fin L × Site l × Site l, 8 * σ₂ ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 with hrate
  have hrate0 : 0 ≤ rate := by positivity
  have hPB : (gridMeasure P).real Bad ≤ rate := by
    have h := hBad Set.univ MeasurableSet.univ
    rw [Set.univ_inter, measure_univ, mul_one] at h
    exact ENNReal.toReal_le_of_le_ofReal hrate0 h
  -- the rates
  have hr1 : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico 0 (min n n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 12 := by
    refine stb_rate_draw g h𝔪1 ?_ hVm (hmeshV.trans (Real.rpow_le_rpow_of_exponent_le hV1
      (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))) le_rfl hDS.le 0 n
    have : c₀ ≤ 𝔪 ^ 2 := h𝔪c.trans (le_self_pow₀ h𝔪1 (by norm_num))
    rw [hc₀] at this
    exact this
  have hr2 : ∑ _i : Fin L × Site l × Site l, 8 * σ₂ ^ 2 / (V ^ (-(4 : ℝ))) ^ 2 ≤
      𝔪 ^ (-DS) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, hσ₂2]
    push_cast
    rw [stb_card]
    have e : (L : ℝ) * (V * V) * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 * (C * V ^ A) ^ 2) /
        (V ^ (-(4 : ℝ))) ^ 2) = (L : ℝ) * V ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 *
          (C * V ^ A) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2) := by ring
    rw [← hV, e]
    refine scl_rate_chaos h𝔪1 hVm (Nat.cast_nonneg _) ?_ (hmeshV.trans
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg ((le_max_right _ _).trans
        (le_max_right _ _))))) le_rfl hDS.le
    have h1 : 16 * (L : ℝ) * C ^ 2 ≤ (4 * ((jmax : ℝ) + 2) * C) ^ 2 := by
      have hj : (1 : ℝ) ≤ (jmax : ℝ) + 2 := by
        have := Nat.cast_nonneg (α := ℝ) jmax
        linarith
      have hC0 : 0 ≤ C ^ 2 := sq_nonneg C
      have h3 : (L : ℝ) ≤ ((jmax : ℝ) + 2) ^ 2 := hLj.trans (le_self_pow₀ hj (by norm_num))
      have e : (4 * ((jmax : ℝ) + 2) * C) ^ 2 = 16 * ((jmax : ℝ) + 2) ^ 2 * C ^ 2 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h3 hC0
      linarith
    have h2 : (4 * ((jmax : ℝ) + 2) * C) ^ 2 ≤ 𝔪 ^ 2 :=
      pow_le_pow_left₀ (by positivity) h𝔪C 2
    linarith
  -- the clean tests hold off the failure sets
  have hsub : (cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g)ᶜ ⊆ Bad := by
    intro ω hω
    by_contra hB
    apply hω
    refine ⟨fun i hi y => ?_, fun X hX k₁ k₂ h12 h2n _ a a' => ?_⟩
    · by_contra h
      exact hB (Or.inl ⟨i, Nat.zero_le _, hi, hi, y, not_le.1 h⟩)
    · by_contra h
      obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hX
      refine hB (Or.inr (Set.mem_iUnion.2 ⟨(t, a, a'), k₁, k₂, Nat.zero_le _, h12, ?_,
        (not_le.1 h).le⟩))
      simpa using h2n
  -- the bound
  set Gd := ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g ∩ startTests E 𝔪 𝔟 ρ jmax m g
    with hGd
  have hsplit := measureReal_union_le (μ := gridMeasure P)
    (Gd ∩ cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g)
    (Gd \ cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g)
  rw [Set.inter_union_sdiff] at hsplit
  have hdiff : (gridMeasure P).real (Gd \ cleanTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ jmax m g) ≤
      (gridMeasure P).real Bad :=
    measureReal_mono (fun ω hω => hsub hω.2)
  linarith

/-- The smoothing path piece on the start event `startEvent'`. -/
def SmPathStmtE' (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∃ CP₁ : ℝ, 0 < CP₁ ∧
    ∀ CP Bs : ℝ, CP₁ ≤ CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ,
    ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, C₀ ≤ C → 0 < ϑ → ϑ ≤ ϑ₀ →
    ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    let s₀ := dExp * Real.log 𝔟
    let K := 𝔪 / m.im
    let A := capA K 𝔟 s₀
    let B := capB Bs K 𝔟 s₀
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    let ξ := 𝔟 ^ (-bjExp)
    let Ord : RespData l → ℝ → Prop := fun d s =>
      OrdScalar d d₀ c₀ s m 𝔟 (Real.log 𝔪) (B s) CP C Δ
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    let Join : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
      JumpOk (Pre ω j) (ℰ j ω) (tStar 𝔟) ∧ JumpActive (Pre ω j) (D ω (k j)) ξ ∧
      ∀ x, wNorm 4 (Pre ω j).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j)) ∧
        wNorm 4 (D ω (k j)).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j))
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N →
      ω ∈ startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) →
      (∀ j' ≤ j, ω ∈ smTestsE E 𝔪 𝔟 aρ CP Bs C ϑ m g k ℰ j') → (∀ j' ≤ j + 1, Join ω j') →
      (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
        (∀ i', k 0 ≤ i' → i' < i → Ord (D ω i') (gridTime g i')) →
        (∀ j', k j' ≤ i → Ord (Pre ω j') (gridTime g (k j'))) →
        SmoothLine (D ω i) 𝔟 CP) ∧
      ∀ j', 1 ≤ j' → j' ≤ j + 1 →
        (∀ i', k 0 ≤ i' → i' < k j' → Ord (D ω i') (gridTime g i')) →
        (∀ j'' < j', Ord (Pre ω j'') (gridTime g (k j''))) →
        SmoothLine (Pre ω j') 𝔟 CP

/-- The row path piece (normalized row tests) on the start event `startEvent'`. -/
def RowPathStmtE' (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP : ℝ, 0 < CP → ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ Bs : ℝ, B₁ ≤ Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ jstar : ℕ, ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ, jstar ≤ jmax →
    ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, C₀ ≤ C → 0 < ϑ → ϑ ≤ ϑ₀ →
    ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    let s₀ := dExp * Real.log 𝔟
    let K := 𝔪 / m.im
    let A := capA K 𝔟 s₀
    let B := capB Bs K 𝔟 s₀
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    let ξ := 𝔟 ^ (-bjExp)
    let Ord : RespData l → ℝ → Prop := fun d s =>
      OrdScalar d d₀ c₀ s m 𝔟 (Real.log 𝔪) (B s) CP C Δ
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    let Join : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
      JumpOk (Pre ω j) (ℰ j ω) (tStar 𝔟) ∧ JumpActive (Pre ω j) (D ω (k j)) ξ ∧
      ∀ x, wNorm 4 (Pre ω j).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j)) ∧
        wNorm 4 (D ω (k j)).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j))
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N →
      ω ∈ startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) →
      (∀ j' ≤ j, ω ∈ rowTestsE E 𝔪 𝔟 aρ CP Bs C ϑ jstar m g k ℰ j') → (∀ j' ≤ j + 1, Join ω j') →
      (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
        (∀ i', k 0 ≤ i' → i' < i → Ord (D ω i') (gridTime g i')) →
        (∀ j', k j' ≤ i → Ord (Pre ω j') (gridTime g (k j'))) →
        ScalarLines (D ω i) d₀ c₀ (gridTime g i) m 𝔟 Δ →
        RowLines (D ω i) 𝔟 (Real.log 𝔪) (B (gridTime g i)) C Δ) ∧
      ∀ j', 1 ≤ j' → j' ≤ j + 1 →
        (∀ i', k 0 ≤ i' → i' < k j' → Ord (D ω i') (gridTime g i')) →
        (∀ j'' < j', Ord (Pre ω j'') (gridTime g (k j''))) →
        ScalarLines (Pre ω j') d₀ c₀ (gridTime g (k j')) m 𝔟 Δ →
        RowLines (Pre ω j') 𝔟 (Real.log 𝔪) (B (gridTime g (k j'))) C Δ

end Anderson2D.Stage
