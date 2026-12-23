module

public import Anderson2D.Profiles.LinkWeights
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.JumpVariance
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Profiles.Retained
public import Anderson2D.Variation.VectorData

/-!
# Rows of the spatial lower bound, §44.1.1–§44.1.2

The row objects of (44.1)–(44.6), the data `FSData` of one step of the sequence in (44.7),
the row radius, the broad annulus, the uniform row tail, the charge to a tagged row, and the
offset integral of §44.1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Rows

open scoped Classical

variable {N : ℕ} [NeZero N]

/-- `E_i = Σ_k P_{ik} Q(r_{ik})` of (44.1), with `r_{ik} = ‖X_i − X_k‖`. -/
def fsE (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) : ℝ :=
  ∑ k, scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖

/-- `l_i^ψ = Σ_k P_{ik} √Q(r_{ik})` of (44.1). -/
def fsL (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) : ℝ :=
  ∑ k, scatP S i k * Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖)

/-- The row `i` is `a`-broad: `l_i^ψ ≥ a √E_i > 0` (§44.1.1). -/
def IsBroad (S : Matrix (Site N) (Site N) ℂ) (β b a : ℝ) (i : Site N) : Prop :=
  0 < fsE S β b i ∧ a * Real.sqrt (fsE S β b i) ≤ fsL S β b i

/-- The row radius `R_i`: the largest dyadic `2^k` with `Q(2^k) ≤ E_i` (§44.1.1). -/
def rowRadius (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (i : Site N) : ℝ :=
  (2 : ℝ) ^ sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i}

/-- The rows of `𝒥(a)`: `a`-broad with `|log₂ R_i − b| ≤ 16h²` (§44.1.1). -/
def IsWindowRow (S : Matrix (Site N) (Site N) ℂ) (β b a h : ℝ) (i : Site N) : Prop :=
  IsBroad S β b a i ∧ |Real.logb 2 (rowRadius S β b i) - b| ≤ 16 * h ^ 2

/-- The integrand of the broad part of (44.2): `Σ_{i c₀-broad} G_i α_i E_i`. -/
def fsBroadMass (S : Matrix (Site N) (Site N) ℂ) (G : Site N → ℝ) (β b c₀ : ℝ) : ℝ :=
  ∑ i, if IsBroad S β b c₀ i then G i * scatAlpha S i * fsE S β b i else 0

/-- The integrand of (44.4). -/
def fsAnnulus (S : Matrix (Site N) (Site N) ℂ) (G : Site N → ℝ)
    (β b h a σ₀ A Af εf : ℝ) : ℝ :=
  ∑ j, if IsWindowRow S β b a h j then G j * fsQ β b (rowRadius S β b j) *
    ∑ i ∈ Finset.univ.filter (fun i => σ₀ * rowRadius S β b j ≤ ‖siteVec N j - siteVec N i‖ ∧
      ‖siteVec N j - siteVec N i‖ ≤ A * rowRadius S β b j ∧ wH (scatW S) j i ≤ Af * εf),
      scatW S j i else 0

/-- The integrand of (44.5), with `𝒩_j(A, δ) = localAp W R_j A δ j`. -/
def fsCrowd (S : Matrix (Site N) (Site N) ℂ) (G : Site N → ℝ) (β b h a A δ Kap D : ℝ) : ℝ :=
  ∑ j, if IsWindowRow S β b a h j ∧ Kap * D < localAp (scatW S) (rowRadius S β b j) A δ j then
    G j * scatAlpha S j * fsE S β b j else 0

end Rows

/-- The variation `𝒵` of (44.6) for the tags `χ` and the squared entries
`Y2 i k = |Y'_{ik}|²` (so `|D'_i|² = Y2 i i`), with `h_{ij} = wH (scatW S) i j`. -/
def fsVar {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (χ : ι → ℝ)
    (Y2 : ι → ι → ℝ) : ℝ :=
  (∑ i, χ i * Y2 i i / scatAlpha S i) +
    (∑ i, ∑ j, max (χ i) (χ j) * wH (scatW S) i j * Y2 i j) +
    ∑ i, ∑ j, ∑ k, χ j * scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k * Y2 i k

/-- The data of one step of the sequence in (44.7) (§44.1.1): the side `N`,
the index `m` (`R_m = 2^m`), the sample space `Ω`, the finite measure `κ` on (sample, time), the
event on (sample, time) × centres, `𝓑`, `D`, `Z`, the floor `ε_f`, the deterministic `b₀`, the
kernel `g` and the matrices `S`. -/
structure FSData : Type 1 where
  /-- The side of the torus. -/
  N : ℕ
  /-- `N ≠ 0`. -/
  [neZero : NeZero N]
  /-- The test index, `R_m = 2^m`. -/
  m : ℕ
  /-- The sample space. -/
  Ω : Type
  /-- Its σ-algebra. -/
  [mΩ : MeasurableSpace Ω]
  /-- The measure on (sample, time). -/
  κ : Measure (Ω × ℝ)
  /-- The event `𝒜_y` on (sample, time) × centres. -/
  ev : Set ((Ω × ℝ) × (ℝ × ℝ))
  /-- The precision parameter `𝓑`. -/
  Bp : ℝ
  /-- The crowding scale `D`. -/
  D : ℝ
  /-- The offset length `Z`. -/
  Z : ℝ
  /-- The clipping floor `ε_f`. -/
  εf : ℝ
  /-- The deterministic `b₀(s)`. -/
  b₀ : ℝ → ℝ
  /-- The probability kernel `g`. -/
  g : ℝ × ℝ → ℝ
  /-- The matrix at each (sample, time). -/
  S : Ω × ℝ → Matrix (Site N) (Site N) ℂ

attribute [instance] FSData.neZero FSData.mΩ

namespace FSData

variable (X : FSData)

/-- `h = log 𝓑`. -/
def h : ℝ := Real.log X.Bp

/-- `β = 1/h`. -/
def beta : ℝ := 1 / X.h

/-- The profile `v ↦ (β/2) e^{−β|v|}`, so that `profU X.psi b r = fsQ X.beta b r`. -/
def psi (v : ℝ) : ℝ := X.beta / 2 * Real.exp (-(X.beta * |v|))

/-- `G_i = (g ∗ P_m)(y − i)` of §44.1.1. -/
def G (y : ℝ × ℝ) (i : Site X.N) : ℝ := gKer X.N (X.m + 1) X.g y (siteEmb i)

/-- The weight `w_{ik} = G_i Q(r_{ik})` at (sample, time, centre) `q` and offset `z`. -/
def wt (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) : Site X.N → Site X.N → ℝ :=
  oneWeight X.psi (fun s => X.b₀ s + z) X.G q.1.2 q.2

/-- `⟨U⟩ = V⁻¹ ∫ 1_𝒜 U d(κ ⊗ dy)` of §44.1.1. -/
def avg (U : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ) : ℝ :=
  ((X.N : ℝ) ^ 2)⁻¹ * ∫ q in X.ev, U q ∂(X.κ.prod (volume.restrict (torusBox X.N)))

/-- The bracket of `U`: `⟨∫_0^Z U dz⟩` of §44.1.1. -/
def brk (U : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ) : ℝ :=
  X.avg fun q => ∫ z in (0 : ℝ)..X.Z, U q z

/-- `𝓕 = [Σ_i G_i α_i E_i]` of (44.1). -/
def FF : ℝ := X.brk fun q z => wEnergy (X.S q.1) (X.wt q z)

/-- The tag `χ_i = 1{e_i ≥ 2^{2(b₀(s) − 40h²)}}` of §44.1.1. -/
def chi (p : X.Ω × ℝ) (i : Site X.N) : ℝ :=
  if (2 : ℝ) ^ (2 * (X.b₀ p.2 - 40 * X.h ^ 2)) ≤
      rowEn (scatW (X.S p)) (siteVec X.N) i / scatAlpha (X.S p) i then 1 else 0

/-- `⟨𝒵⟩`, with `𝒵` of (44.6) for the test `X'_{m,y}` of (42.13). -/
def Zavg : ℝ :=
  X.avg fun q => testAt X.N X.m X.g q.2 fun f => fsVar (X.S q.1) (X.chi q.1) (vecYsq (X.S q.1) f)

/-- The structural assumptions of §44.1.1 at one step. -/
structure Admissible : Prop where
  /-- `κ` is finite. -/
  fin : IsFiniteMeasure X.κ
  /-- `ε_f > 0`. -/
  εf_pos : 0 < X.εf
  /-- `b₀` is measurable. -/
  b₀_meas : Measurable X.b₀
  /-- The event is measurable. -/
  ev_meas : MeasurableSet X.ev
  /-- `g` is a probability density on the torus. -/
  density : ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ TorusDensity X.N C L X.g
  /-- `S` is unitary. -/
  unitary : ∀ p, X.S p ∈ unitaryGroup (Site X.N) ℂ
  /-- `S` is symmetric. -/
  symm : ∀ p, (X.S p)ᵀ = X.S p
  /-- `S` is measurable. -/
  meas : ∀ i k, Measurable fun p => X.S p i k

/-- The ambient bounds of §44.1.1 at one step. -/
structure Ambient : Prop where
  /-- `1 ≤ D`. -/
  D_ge : 1 ≤ X.D
  /-- `D ≤ 𝓑`. -/
  D_le : X.D ≤ X.Bp
  /-- `Z > 0`. -/
  Z_pos : 0 < X.Z
  /-- `Z ≤ 𝓑`. -/
  Z_le : X.Z ≤ X.Bp
  /-- `1 + log N ≤ 𝓑`. -/
  logN : 1 + Real.log X.N ≤ X.Bp
  /-- `R_m ≤ N`. -/
  scale : (2 : ℝ) ^ X.m ≤ X.N
  /-- `V⁻¹ ∫ E d(s) ds ≤ 𝓑`. -/
  energy : ((X.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ i, rowEn (scatW (X.S p)) (siteVec X.N) i ∂X.κ ≤ X.Bp
  /-- `h³ ≤ b₀(s) + z ≤ m − h³` on `[0, Z]`. -/
  window : ∀ s z, 0 ≤ z → z ≤ X.Z → X.h ^ 3 ≤ X.b₀ s + z ∧ X.b₀ s + z ≤ X.m - X.h ^ 3

end FSData

section RowsFacts

open scoped Classical

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `W_{ik} ≥ 0`. -/
private theorem sr_W_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatW S i k := by
  unfold scatW
  positivity

/-- `P_{ik} ≥ 0`. -/
private theorem sr_P_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatP S i k :=
  div_nonneg (sr_W_nonneg S i k) (Finset.sum_nonneg fun l _ => sr_W_nonneg S i l)

/-- `Σ_k P_{ik} ≤ 1`. -/
private theorem sr_sumP_le (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

/-- `ψ ≥ 0`. -/
private theorem sr_psi_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsPsi β b r := by
  unfold fsPsi
  split_ifs <;> positivity

/-- `Q ≥ 0`. -/
private theorem sr_Q_nonneg {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) : 0 ≤ fsQ β b r :=
  mul_nonneg (sq_nonneg r) (sr_psi_nonneg hβ b r)

/-- `Q(r) > 0` for `r > 0`. -/
private theorem sr_Q_pos {β : ℝ} (hβ : 0 < β) (b : ℝ) {r : ℝ} (hr : 0 < r) : 0 < fsQ β b r := by
  unfold fsQ fsPsi
  simp only [hr, ↓reduceIte]
  positivity

/-- `Q(r) = 0` for `r ≤ 0`. -/
private theorem sr_Q_zero (β b : ℝ) {r : ℝ} (hr : r ≤ 0) : fsQ β b r = 0 := by
  unfold fsQ fsPsi
  simp only [not_lt.2 hr, ↓reduceIte]
  ring

/-- §44.1.2: for `γ ≤ 1/8` and `v ≥ 1`, `v^{15/8} Q(r) ≤ Q(vr) ≤ v^{17/8} Q(r)`. -/
private theorem sr_ratio {β b r v : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hr : 0 < r)
    (hv : 1 ≤ v) :
    v ^ ((15 : ℝ) / 8) * fsQ β b r ≤ fsQ β b (v * r) ∧
      fsQ β b (v * r) ≤ v ^ ((17 : ℝ) / 8) * fsQ β b r := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ : β / Real.log 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ hl2]
    linarith
  obtain ⟨h1, h2⟩ := fsQ_ratio (b := b) hβ hr hv
  have hQ := sr_Q_nonneg hβ.le b r
  exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hv (by linarith)) hQ) h1,
    h2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hv (by linarith)) hQ)⟩

/-- For `0 < r ≤ R`: `(r/R)^{17/8} Q(R) ≤ Q(r) ≤ (r/R)^{15/8} Q(R)`. -/
private theorem sr_below {β b r R : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hr : 0 < r)
    (hrR : r ≤ R) :
    (r / R) ^ ((17 : ℝ) / 8) * fsQ β b R ≤ fsQ β b r ∧
      fsQ β b r ≤ (r / R) ^ ((15 : ℝ) / 8) * fsQ β b R := by
  have hR : 0 < R := hr.trans_le hrR
  have hv : 1 ≤ R / r := (one_le_div hr).2 hrR
  obtain ⟨h1, h2⟩ := sr_ratio (b := b) hβ hβ8 hr hv
  rw [div_mul_cancel₀ R hr.ne'] at h1 h2
  have hu : 0 ≤ r / R := by positivity
  have key : ∀ e : ℝ, (r / R) ^ e * (R / r) ^ e = 1 := fun e => by
    rw [← Real.mul_rpow hu (by positivity), show r / R * (R / r) = 1 by field_simp,
      Real.one_rpow]
  constructor
  · calc (r / R) ^ ((17 : ℝ) / 8) * fsQ β b R
        ≤ (r / R) ^ ((17 : ℝ) / 8) * ((R / r) ^ ((17 : ℝ) / 8) * fsQ β b r) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = fsQ β b r := by rw [← mul_assoc, key, one_mul]
  · calc fsQ β b r = (r / R) ^ ((15 : ℝ) / 8) * ((R / r) ^ ((15 : ℝ) / 8) * fsQ β b r) := by
          rw [← mul_assoc, key, one_mul]
      _ ≤ (r / R) ^ ((15 : ℝ) / 8) * fsQ β b R := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- For `0 < R ≤ r`: `(r/R)^{15/8} Q(R) ≤ Q(r) ≤ (r/R)^{17/8} Q(R)`. -/
private theorem sr_above {β b r R : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hR : 0 < R)
    (hRr : R ≤ r) :
    (r / R) ^ ((15 : ℝ) / 8) * fsQ β b R ≤ fsQ β b r ∧
      fsQ β b r ≤ (r / R) ^ ((17 : ℝ) / 8) * fsQ β b R := by
  have hv : 1 ≤ r / R := (one_le_div hR).2 hRr
  have := sr_ratio (b := b) hβ hβ8 hR hv
  rwa [div_mul_cancel₀ r hR.ne'] at this

/-- `Q(r) ≤ τ^{15/8} Q(R)` for `0 ≤ r ≤ τR`, `τ ≤ 1`. -/
private theorem sr_smallQ {β b r R τ : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hR : 0 < R)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ τ * R) :
    fsQ β b r ≤ τ ^ ((15 : ℝ) / 8) * fsQ β b R := by
  rcases hr0.eq_or_lt with h | h
  · rw [← h, sr_Q_zero β b le_rfl]
    exact mul_nonneg (Real.rpow_nonneg hτ0 _) (sr_Q_nonneg hβ.le b R)
  · have hrR : r ≤ R := hr.trans (mul_le_of_le_one_left hR.le hτ1)
    refine (sr_below hβ hβ8 h hrR).2.trans (mul_le_mul_of_nonneg_right ?_ (sr_Q_nonneg hβ.le b R))
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hR).2 hr) (by norm_num)

/-- `A^{15/8} Q(R) ≤ Q(r)` for `r ≥ AR`, `A ≥ 1`. -/
private theorem sr_largeQ {β b r R A : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hR : 0 < R)
    (hA : 1 ≤ A) (hr : A * R ≤ r) :
    A ^ ((15 : ℝ) / 8) * fsQ β b R ≤ fsQ β b r := by
  have hRr : R ≤ r := le_trans (le_mul_of_one_le_left hR.le hA) hr
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sr_Q_nonneg hβ.le b R)) (sr_above hβ hβ8 hR hRr).1
  exact Real.rpow_le_rpow (by linarith) ((le_div_iff₀ hR).2 hr) (by norm_num)

/-- `Q(r) ≤ A^{17/8} Q(R)` for `r ≤ AR`, `A ≥ 1`. -/
private theorem sr_upperQ {β b r R A : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hR : 0 < R)
    (hA : 1 ≤ A) (hr : r ≤ A * R) :
    fsQ β b r ≤ A ^ ((17 : ℝ) / 8) * fsQ β b R := by
  have hQR := sr_Q_nonneg hβ.le b R
  rcases le_or_gt r 0 with h | h
  · rw [sr_Q_zero β b h]
    exact mul_nonneg (by positivity) hQR
  rcases le_or_gt r R with h' | h'
  · calc fsQ β b r ≤ (r / R) ^ ((15 : ℝ) / 8) * fsQ β b R := (sr_below hβ hβ8 h h').2
      _ ≤ 1 * fsQ β b R := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one (by positivity) ((div_le_one hR).2 h') (by norm_num)) hQR
      _ ≤ A ^ ((17 : ℝ) / 8) * fsQ β b R :=
          mul_le_mul_of_nonneg_right (Real.one_le_rpow hA (by norm_num)) hQR
  · refine (sr_above hβ hβ8 hR h'.le).2.trans (mul_le_mul_of_nonneg_right ?_ hQR)
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hR).2 hr) (by norm_num)

/-- `τ^{17/8} Q(R) ≤ Q(r)` for `r ≥ τR`, `0 < τ ≤ 1`. -/
private theorem sr_lowerQ {β b r R τ : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) (hR : 0 < R)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : τ * R ≤ r) :
    τ ^ ((17 : ℝ) / 8) * fsQ β b R ≤ fsQ β b r := by
  have hQR := sr_Q_nonneg hβ.le b R
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  rcases le_or_gt R r with h | h
  · calc τ ^ ((17 : ℝ) / 8) * fsQ β b R ≤ 1 * fsQ β b R :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one hτ0.le hτ1 (by norm_num)) hQR
      _ ≤ (r / R) ^ ((15 : ℝ) / 8) * fsQ β b R := mul_le_mul_of_nonneg_right
          (Real.one_le_rpow ((one_le_div hR).2 h) (by norm_num)) hQR
      _ ≤ fsQ β b r := (sr_above hβ hβ8 hR h).1
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hQR) (sr_below hβ hβ8 hr0 h.le).1
    exact Real.rpow_le_rpow hτ0.le ((le_div_iff₀ hR).2 hr) (by norm_num)

/-- `√x ≤ c √y` from `x ≤ c² y`, `c ≥ 0`. -/
private theorem sr_sqrt_le {x c y : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2 * y) :
    Real.sqrt x ≤ c * Real.sqrt y := by
  calc Real.sqrt x ≤ Real.sqrt (c ^ 2 * y) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt y := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `c √y ≤ √x` from `c² y ≤ x`, `c ≥ 0`. -/
private theorem sr_le_sqrt {x c y : ℝ} (hc : 0 ≤ c) (h : c ^ 2 * y ≤ x) :
    c * Real.sqrt y ≤ Real.sqrt x := by
  calc c * Real.sqrt y = Real.sqrt (c ^ 2 * y) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h

/-- §44.1.1: for `E_i > 0` the row radius is attained, `R_i > 0` and
`Q(R_i) ≤ E_i < Q(2R_i)`. -/
private theorem sr_radius (S : Matrix (Site N) (Site N) ℂ) {β b : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) {i : Site N} (hE : 0 < fsE S β b i) :
    0 < rowRadius S β b i ∧ fsQ β b (rowRadius S β b i) ≤ fsE S β b i ∧
      fsE S β b i < fsQ β b (2 * rowRadius S β b i) := by
  have hQ1 : 0 < fsQ β b 1 := sr_Q_pos hβ b one_pos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (max (fsE S β b i / fsQ β b 1) (fsQ β b 1 / fsE S β b i)) (one_lt_two : (1 : ℝ) < 2)
  have hn1 : fsE S β b i / fsQ β b 1 < 2 ^ n := (le_max_left _ _).trans_lt hn
  have hn2 : fsQ β b 1 / fsE S β b i < 2 ^ n := (le_max_right _ _).trans_lt hn
  have grow : ∀ m : ℕ, (2 : ℝ) ^ m * fsQ β b 1 ≤ fsQ β b ((2 : ℝ) ^ m) := by
    intro m
    have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have := (sr_above (b := b) hβ hβ8 one_pos h1).1
    rw [div_one] at this
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hQ1.le) this
    calc (2 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((2 : ℝ) ^ m) ^ ((15 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hmem : -(n : ℤ) ∈ {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i} := by
    change fsQ β b ((2 : ℝ) ^ (-(n : ℤ))) ≤ fsE S β b i
    have hu0 : (0 : ℝ) < 2 ^ (-(n : ℤ)) := by positivity
    have hu1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have := (sr_below (b := b) hβ hβ8 hu0 hu1).2
    rw [div_one] at this
    refine this.trans ?_
    have hpow : ((2 : ℝ) ^ (-(n : ℤ))) ^ ((15 : ℝ) / 8) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      calc ((2 : ℝ) ^ (-(n : ℤ))) ^ ((15 : ℝ) / 8) ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
        _ = _ := Real.rpow_one _
    refine (mul_le_mul_of_nonneg_right hpow hQ1.le).trans ?_
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hE] at hn2
    linarith
  have hbdd : BddAbove {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i} := by
    refine ⟨n, fun k hk => ?_⟩
    simp only [Set.mem_ofPred_eq] at hk
    by_contra hlt
    push Not at hlt
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [zpow_natCast] at hk
    have hmn : n < m := by exact_mod_cast hlt
    have h2 := grow m
    have h3 : (2 : ℝ) ^ n < 2 ^ m := pow_lt_pow_right₀ one_lt_two hmn
    rw [div_lt_iff₀ hQ1] at hn1
    nlinarith [mul_lt_mul_of_pos_right h3 hQ1]
  have hk0 := Int.csSup_mem ⟨_, hmem⟩ hbdd
  have hk1 : sSup {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i} + 1 ∉
      {k : ℤ | fsQ β b ((2 : ℝ) ^ k) ≤ fsE S β b i} := fun h => by
    have := le_csSup hbdd h
    omega
  simp only [Set.mem_ofPred_eq, not_le] at hk0 hk1
  rw [zpow_add_one₀ two_ne_zero, mul_comm] at hk1
  exact ⟨by unfold rowRadius; positivity, hk0, hk1⟩

/-- §44.1.2: for `E_i > 0` and `γ = β/log 2 ≤ 1/8`, `Q(R_i) ≤ E_i ≤ 5Q(R_i)` and the
row law has moment of order `2 − γ` at most `6` in units of `R_i`. -/
theorem rowRadius_spec (S : Matrix (Site N) (Site N) ℂ) {β b : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) {i : Site N} (hE : 0 < fsE S β b i) :
    0 < rowRadius S β b i ∧ fsQ β b (rowRadius S β b i) ≤ fsE S β b i ∧
      fsE S β b i ≤ 5 * fsQ β b (rowRadius S β b i) ∧
      ∑ k, scatP S i k * (‖siteVec N i - siteVec N k‖ / rowRadius S β b i) ^
        (2 - β / Real.log 2) ≤ 6 := by
  obtain ⟨hR0, hQle, hlt⟩ := sr_radius S hβ hβ8 hE
  set R := rowRadius S β b i
  have hQR : 0 < fsQ β b R := sr_Q_pos hβ b hR0
  have h2 : fsQ β b (2 * R) ≤ 5 * fsQ β b R := by
    refine (sr_ratio (b := b) hβ hβ8 hR0 one_le_two).2.trans (mul_le_mul_of_nonneg_right ?_ hQR.le)
    have h8 : ((2 : ℝ) ^ ((17 : ℝ) / 8)) ^ (8 : ℕ) ≤ 5 ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h8
  have hE5 : fsE S β b i ≤ 5 * fsQ β b R := hlt.le.trans h2
  refine ⟨hR0, hQle, hE5, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ : 0 ≤ 2 - β / Real.log 2 := by
    have : β / Real.log 2 ≤ 1 / 8 := by
      rw [div_le_iff₀ hl2]
      linarith
    linarith
  have hterm : ∀ k, scatP S i k * (‖siteVec N i - siteVec N k‖ / R) ^ (2 - β / Real.log 2) ≤
      scatP S i k + (fsQ β b R)⁻¹ * (scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖) := by
    intro k
    have hP := sr_P_nonneg S i k
    have hX : 0 ≤ (fsQ β b R)⁻¹ * (scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖) :=
      mul_nonneg (inv_nonneg.2 hQR.le) (mul_nonneg hP (sr_Q_nonneg hβ.le b _))
    rcases le_or_gt ‖siteVec N i - siteVec N k‖ R with h | h
    · have h1 : (‖siteVec N i - siteVec N k‖ / R) ^ (2 - β / Real.log 2) ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one hR0).2 h) hγ
      nlinarith [mul_le_mul_of_nonneg_left h1 hP]
    · have hv : 1 ≤ ‖siteVec N i - siteVec N k‖ / R := (one_le_div hR0).2 h.le
      have h1 := (fsQ_ratio (b := b) hβ hR0 hv).1
      rw [div_mul_cancel₀ _ hR0.ne'] at h1
      have h3 : (‖siteVec N i - siteVec N k‖ / R) ^ (2 - β / Real.log 2) ≤
          (fsQ β b R)⁻¹ * fsQ β b ‖siteVec N i - siteVec N k‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hQR]
        exact h1
      nlinarith [mul_le_mul_of_nonneg_left h3 hP]
  calc ∑ k, scatP S i k * (‖siteVec N i - siteVec N k‖ / R) ^ (2 - β / Real.log 2)
      ≤ ∑ k, (scatP S i k +
          (fsQ β b R)⁻¹ * (scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k, scatP S i k) + (fsQ β b R)⁻¹ * fsE S β b i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
    _ ≤ 1 + 5 := by
        gcongr
        · exact sr_sumP_le S i
        · rw [inv_mul_le_iff₀ hQR]
          linarith
    _ = 6 := by norm_num

/-- §44.1.2: an `a`-broad row has probability at least `p(a) = (a/2)A^{−17/16}` in
the annulus `[σ₀R_i, AR_i]`, `σ₀ = (a/4)^{16/15}`, `A = (20/a)^{16/15}`, and
`q_i(R_i) ≥ σ₀² p(a)`. -/
theorem broad_annulus (S : Matrix (Site N) (Site N) ℂ) {β b a : ℝ} (hβ : 0 < β)
    (hβ8 : β ≤ Real.log 2 / 8) (ha : 0 < a) (ha1 : a < 1) {i : Site N}
    (hi : IsBroad S β b a i) :
    a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16) ≤
        ∑ k ∈ Finset.univ.filter (fun k =>
          (a / 4) ^ ((16 : ℝ) / 15) * rowRadius S β b i ≤ ‖siteVec N i - siteVec N k‖ ∧
          ‖siteVec N i - siteVec N k‖ ≤ (20 / a) ^ ((16 : ℝ) / 15) * rowRadius S β b i),
          scatP S i k ∧
      ((a / 4) ^ ((16 : ℝ) / 15)) ^ 2 * (a / 2 * ((20 / a) ^ ((16 : ℝ) / 15)) ^ (-(17 : ℝ) / 16))
        ≤ rowQR (scatW S) (rowRadius S β b i) i := by
  obtain ⟨hE, hbroad⟩ := hi
  obtain ⟨hR0, hQle, hE5, -⟩ := rowRadius_spec S hβ hβ8 hE
  set R := rowRadius S β b i
  set σ₀ := (a / 4) ^ ((16 : ℝ) / 15) with hσdef
  set A := (20 / a) ^ ((16 : ℝ) / 15) with hAdef
  have hQR : 0 < fsQ β b R := sr_Q_pos hβ b hR0
  have hs0 : 0 < Real.sqrt (fsQ β b R) := Real.sqrt_pos.2 hQR
  have hss : Real.sqrt (fsQ β b R) * Real.sqrt (fsQ β b R) = fsQ β b R :=
    Real.mul_self_sqrt hQR.le
  have hσ0 : 0 < σ₀ := by positivity
  have hσ1 : σ₀ ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
  have hσ15 : σ₀ ^ ((15 : ℝ) / 8) = (a / 4) ^ 2 := by
    rw [hσdef, ← Real.rpow_mul (by positivity),
      show (16 : ℝ) / 15 * (15 / 8) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h20 : 1 ≤ 20 / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hA1 : 1 ≤ A := Real.one_le_rpow h20 (by norm_num)
  have hA0 : 0 < A := by linarith
  have hA15 : A ^ ((15 : ℝ) / 8) = (20 / a) ^ 2 := by
    rw [hAdef, ← Real.rpow_mul (by positivity),
      show (16 : ℝ) / 15 * (15 / 8) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set M := A ^ ((17 : ℝ) / 16) with hMdef
  have hM0 : 0 < M := by positivity
  have hA17 : A ^ ((17 : ℝ) / 8) = M ^ 2 := by
    rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num
  have hpa : A ^ (-(17 : ℝ) / 16) = M⁻¹ := by
    rw [neg_div, Real.rpow_neg hA0.le]
  rw [hpa]
  have hterm : ∀ k, scatP S i k * Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) ≤
      a / 4 * Real.sqrt (fsQ β b R) * scatP S i k +
        a / (20 * Real.sqrt (fsQ β b R)) * (scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖) +
        M * Real.sqrt (fsQ β b R) * (if σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
          ‖siteVec N i - siteVec N k‖ ≤ A * R then scatP S i k else 0) := by
    intro k
    have hP := sr_P_nonneg S i k
    have hQr := sr_Q_nonneg hβ.le b ‖siteVec N i - siteVec N k‖
    have hr0 : 0 ≤ ‖siteVec N i - siteVec N k‖ := norm_nonneg _
    have hsq := Real.sqrt_nonneg (fsQ β b ‖siteVec N i - siteVec N k‖)
    have hX : 0 ≤ a / (20 * Real.sqrt (fsQ β b R)) *
        (scatP S i k * fsQ β b ‖siteVec N i - siteVec N k‖) := by positivity
    have hY : 0 ≤ M * Real.sqrt (fsQ β b R) * (if σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
          ‖siteVec N i - siteVec N k‖ ≤ A * R then scatP S i k else 0) := by
      split_ifs <;> positivity
    have hZ : 0 ≤ a / 4 * Real.sqrt (fsQ β b R) * scatP S i k := by positivity
    by_cases hlo : σ₀ * R ≤ ‖siteVec N i - siteVec N k‖
    · by_cases hhi : ‖siteVec N i - siteVec N k‖ ≤ A * R
      · simp only [hlo, hhi, and_self, ↓reduceIte]
        have h1 : Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) ≤ M * Real.sqrt (fsQ β b R) :=
          sr_sqrt_le hM0.le (by rw [← hA17]; exact sr_upperQ hβ hβ8 hR0 hA1 hhi)
        nlinarith [mul_le_mul_of_nonneg_left h1 hP]
      · push Not at hhi
        have hbig := sr_largeQ (b := b) hβ hβ8 hR0 hA1 hhi.le
        rw [hA15] at hbig
        have hge : 20 / a * Real.sqrt (fsQ β b R) ≤
            Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) := sr_le_sqrt (by positivity) hbig
        have h2 : a / (20 * Real.sqrt (fsQ β b R)) * (20 / a * Real.sqrt (fsQ β b R)) = 1 := by
          field_simp
        have h3 : 1 ≤ a / (20 * Real.sqrt (fsQ β b R)) *
            Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left hge (by positivity)
        have hle : Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) ≤
            a / (20 * Real.sqrt (fsQ β b R)) * fsQ β b ‖siteVec N i - siteVec N k‖ := by
          calc Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖)
              = 1 * Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) := (one_mul _).symm
            _ ≤ (a / (20 * Real.sqrt (fsQ β b R)) *
                Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖)) *
                  Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) :=
                mul_le_mul_of_nonneg_right h3 hsq
            _ = a / (20 * Real.sqrt (fsQ β b R)) * fsQ β b ‖siteVec N i - siteVec N k‖ := by
                rw [mul_assoc, Real.mul_self_sqrt hQr]
        nlinarith [mul_le_mul_of_nonneg_left hle hP]
    · push Not at hlo
      have hsm := sr_smallQ (b := b) hβ hβ8 hR0 hσ0.le hσ1 hr0 hlo.le
      rw [hσ15] at hsm
      have h1 : Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) ≤ a / 4 * Real.sqrt (fsQ β b R) :=
        sr_sqrt_le (by positivity) hsm
      nlinarith [mul_le_mul_of_nonneg_left h1 hP]
  have hPmid : ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
      ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k =
      ∑ k, if σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
        ‖siteVec N i - siteVec N k‖ ≤ A * R then scatP S i k else 0 := Finset.sum_filter _ _
  set Pmid := ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
      ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k
  have hsum : fsL S β b i ≤ a / 4 * Real.sqrt (fsQ β b R) * (∑ k, scatP S i k) +
      a / (20 * Real.sqrt (fsQ β b R)) * fsE S β b i + M * Real.sqrt (fsQ β b R) * Pmid := by
    rw [hPmid]
    calc fsL S β b i = ∑ k, scatP S i k * Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) := rfl
      _ ≤ _ := Finset.sum_le_sum fun k _ => hterm k
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        rfl
  have hl : a * Real.sqrt (fsQ β b R) ≤ fsL S β b i :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQle) ha.le).trans hbroad
  have h3 : a / 4 * Real.sqrt (fsQ β b R) * (∑ k, scatP S i k) ≤
      a / 4 * Real.sqrt (fsQ β b R) :=
    mul_le_of_le_one_right (by positivity) (sr_sumP_le S i)
  have h4 : a / (20 * Real.sqrt (fsQ β b R)) * fsE S β b i ≤ a / 4 * Real.sqrt (fsQ β b R) := by
    calc a / (20 * Real.sqrt (fsQ β b R)) * fsE S β b i
        ≤ a / (20 * Real.sqrt (fsQ β b R)) *
          (5 * (Real.sqrt (fsQ β b R) * Real.sqrt (fsQ β b R))) := by
          rw [hss]
          exact mul_le_mul_of_nonneg_left hE5 (by positivity)
      _ = a / 4 * Real.sqrt (fsQ β b R) := by
          field_simp
          ring
  have key : a / 2 * Real.sqrt (fsQ β b R) ≤ M * Pmid * Real.sqrt (fsQ β b R) := by
    nlinarith
  have key' : a / 2 ≤ M * Pmid := le_of_mul_le_mul_right key hs0
  have hmass : a / 2 * M⁻¹ ≤ Pmid := by
    rw [← div_eq_mul_inv, div_le_iff₀ hM0]
    linarith
  refine ⟨hmass, ?_⟩
  have hq : σ₀ ^ 2 * Pmid ≤ rowQR (scatW S) R i := by
    rw [hPmid, Finset.mul_sum]
    unfold rowQR
    refine Finset.sum_le_sum fun k _ => ?_
    have hwP : wP (scatW S) i k = scatP S i k := rfl
    rw [hwP]
    have hP := sr_P_nonneg S i k
    split_ifs with h
    · have hr2 : σ₀ ^ 2 ≤ ‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2 := by
        rw [le_div_iff₀ (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h.1 2
      have hσ2 : σ₀ ^ 2 ≤ 1 := pow_le_one₀ hσ0.le hσ1
      have := le_min hσ2 hr2
      nlinarith [mul_le_mul_of_nonneg_left this hP]
    · rw [mul_zero]
      exact mul_nonneg hP (le_min zero_le_one (by positivity))
  exact (mul_le_mul_of_nonneg_left hmass (by positivity)).trans hq

/-- §44.1.2: at a radius `R` with `E_i ≤ C Q(R)` and `q_i(R) ≥ c`, the row is
broad with a fixed parameter, `R_i ≍ R` and `E_i ≍ Q(R)`, uniformly in the side `N`. -/
theorem unif_row (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ a K : ℝ, 0 < a ∧ a < 1 ∧ 1 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
      (β b R : ℝ) (i : Site N), 0 < β →
      β ≤ Real.log 2 / 8 → 0 < R → fsE S β b i ≤ C * fsQ β b R →
      c ≤ rowQR (scatW S) R i →
      IsBroad S β b a i ∧ R ≤ K * rowRadius S β b i ∧ rowRadius S β b i ≤ K * R ∧
        fsQ β b R ≤ K * fsE S β b i := by
  set τ : ℝ := min c 1 / 2 with hτdef
  have hτ0 : 0 < τ := by
    have := lt_min hc one_pos
    positivity
  have hτ1 : τ ≤ 1 / 2 := by
    have := min_le_right c 1
    linarith
  have hτc : 2 * τ ≤ c := by
    have := min_le_left c 1
    linarith
  set L : ℝ := τ ^ ((17 : ℝ) / 8) with hLdef
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 := Real.rpow_le_one hτ0.le (by linarith) (by norm_num)
  set c₁ : ℝ := L * τ with hc₁def
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 := by nlinarith
  have hK2 : 2 ≤ 2 / c₁ := by
    rw [le_div_iff₀ hc₁0]
    linarith
  refine ⟨min (1 / 2) (τ * Real.sqrt L / Real.sqrt C), C + 2 / c₁,
    lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num),
    by linarith, ?_⟩
  intro N _ S β b R i hβ hβ8 hR hEC hq
  have hQR : 0 < fsQ β b R := sr_Q_pos hβ b hR
  have hPfar : ∑ k ∈ Finset.univ.filter (fun k => τ * R ≤ ‖siteVec N i - siteVec N k‖),
      scatP S i k = ∑ k, if τ * R ≤ ‖siteVec N i - siteVec N k‖ then scatP S i k else 0 :=
    Finset.sum_filter _ _
  set Pfar := ∑ k ∈ Finset.univ.filter (fun k => τ * R ≤ ‖siteVec N i - siteVec N k‖),
      scatP S i k
  have hfar : τ ≤ Pfar := by
    have hqle : rowQR (scatW S) R i ≤ τ * (∑ k, scatP S i k) + Pfar := by
      rw [hPfar, Finset.mul_sum, ← Finset.sum_add_distrib]
      unfold rowQR
      refine Finset.sum_le_sum fun k _ => ?_
      have hwP : wP (scatW S) i k = scatP S i k := rfl
      rw [hwP]
      have hP := sr_P_nonneg S i k
      split_ifs with h
      · have : min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤ 1 := min_le_left _ _
        nlinarith [mul_le_mul_of_nonneg_left this hP]
      · push Not at h
        have hm : min 1 (‖siteVec N i - siteVec N k‖ ^ 2 / R ^ 2) ≤ τ := by
          refine (min_le_right _ _).trans ?_
          rw [div_le_iff₀ (by positivity)]
          have hr0 := norm_nonneg (siteVec N i - siteVec N k)
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hm hP]
    have := sr_sumP_le S i
    nlinarith
  have hEfar : L * fsQ β b R * Pfar ≤ fsE S β b i := by
    rw [hPfar, Finset.mul_sum]
    unfold fsE
    refine Finset.sum_le_sum fun k _ => ?_
    have hP := sr_P_nonneg S i k
    split_ifs with h
    · have := sr_lowerQ (b := b) hβ hβ8 hR hτ0 (by linarith) h
      rw [← hLdef] at this
      nlinarith [mul_le_mul_of_nonneg_left this hP]
    · rw [mul_zero]
      exact mul_nonneg hP (sr_Q_nonneg hβ.le b _)
  have hE1 : c₁ * fsQ β b R ≤ fsE S β b i := by
    have : c₁ * fsQ β b R ≤ L * fsQ β b R * Pfar := by
      rw [hc₁def]
      nlinarith [mul_pos hL0 hQR]
    linarith
  have hlfar : τ * (Real.sqrt L * Real.sqrt (fsQ β b R)) ≤ fsL S β b i := by
    have : Real.sqrt L * Real.sqrt (fsQ β b R) * Pfar ≤ fsL S β b i := by
      rw [hPfar, Finset.mul_sum]
      unfold fsL
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with h
      · have h1 := sr_lowerQ (b := b) hβ hβ8 hR hτ0 (by linarith) h
        rw [← hLdef] at h1
        have hsq : Real.sqrt L * Real.sqrt (fsQ β b R) ≤
            Real.sqrt (fsQ β b ‖siteVec N i - siteVec N k‖) := by
          rw [← Real.sqrt_mul hL0.le]
          exact Real.sqrt_le_sqrt h1
        nlinarith [mul_le_mul_of_nonneg_left hsq (sr_P_nonneg S i k)]
      · rw [mul_zero]
        exact mul_nonneg (sr_P_nonneg S i k) (Real.sqrt_nonneg _)
    refine le_trans ?_ this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hfar (by positivity)
  have hE0 : 0 < fsE S β b i := lt_of_lt_of_le (by positivity) hE1
  obtain ⟨hRi0, hQRi, hlt⟩ := sr_radius S hβ hβ8 hE0
  set Ri := rowRadius S β b i
  refine ⟨⟨hE0, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : Real.sqrt (fsE S β b i) ≤ Real.sqrt C * Real.sqrt (fsQ β b R) := by
      rw [← Real.sqrt_mul hC.le]
      exact Real.sqrt_le_sqrt hEC
    have hC0 : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
    calc min (1 / 2) (τ * Real.sqrt L / Real.sqrt C) * Real.sqrt (fsE S β b i)
        ≤ τ * Real.sqrt L / Real.sqrt C * Real.sqrt (fsE S β b i) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ τ * Real.sqrt L / Real.sqrt C * (Real.sqrt C * Real.sqrt (fsQ β b R)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = τ * (Real.sqrt L * Real.sqrt (fsQ β b R)) := by
          field_simp
      _ ≤ fsL S β b i := hlfar
  · rcases le_or_gt R (2 * Ri) with h | h
    · nlinarith
    · have h2R : 0 < 2 * Ri := by positivity
      have hv : 1 ≤ R / (2 * Ri) := (one_le_div h2R).2 h.le
      have h1 := sr_largeQ (b := b) hβ hβ8 h2R hv (div_mul_cancel₀ R h2R.ne').le
      have h2 : R / (2 * Ri) ≤ (R / (2 * Ri)) ^ ((15 : ℝ) / 8) := by
        calc R / (2 * Ri) = (R / (2 * Ri)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      have h3 : R / (2 * Ri) * (c₁ * fsQ β b R) ≤ fsQ β b R :=
        calc R / (2 * Ri) * (c₁ * fsQ β b R)
            ≤ (R / (2 * Ri)) ^ ((15 : ℝ) / 8) * fsQ β b (2 * Ri) :=
              mul_le_mul h2 (hE1.trans hlt.le) (by positivity) (by positivity)
          _ ≤ fsQ β b R := h1
      have h4 : R / (2 * Ri) * c₁ ≤ 1 := by nlinarith
      have h5 : R ≤ 2 / c₁ * Ri := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁0]
        rw [div_mul_eq_mul_div, div_le_one h2R] at h4
        linarith
      nlinarith
  · rcases le_or_gt Ri R with h | h
    · nlinarith
    · have hv : 1 ≤ Ri / R := (one_le_div hR).2 h.le
      have h1 := sr_largeQ (b := b) hβ hβ8 hR hv (div_mul_cancel₀ Ri hR.ne').le
      have h2 : Ri / R ≤ (Ri / R) ^ ((15 : ℝ) / 8) := by
        calc Ri / R = (Ri / R) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      have h3 : Ri / R * fsQ β b R ≤ C * fsQ β b R :=
        calc Ri / R * fsQ β b R ≤ (Ri / R) ^ ((15 : ℝ) / 8) * fsQ β b R :=
              mul_le_mul_of_nonneg_right h2 hQR.le
          _ ≤ fsQ β b Ri := h1
          _ ≤ fsE S β b i := hQRi
          _ ≤ C * fsQ β b R := hEC
      have h4 : Ri / R ≤ C := le_of_mul_le_mul_right h3 hQR
      rw [div_le_iff₀ hR] at h4
      have : 0 ≤ 2 / c₁ * R := by positivity
      nlinarith
  · have h1 : fsQ β b R ≤ 2 / c₁ * fsE S β b i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁0]
      nlinarith
    nlinarith

/-- §44.1.2, first part of (44.8): a row with probability `p` in
`[σ₀R, AR]` and `|log₂ R − b_z| ≤ 17h²` has `χ_i = 1` and `ψ_z(R) ≤ (2/p) Σ_k P_{ik} ψ_z(r_{ik})`,
when `2^{−46h²} ≤ pσ₀²` and `β log₂ max(A, 1/σ₀) ≤ log 2`. -/
theorem tagged_charge (S : Matrix (Site N) (Site N) ℂ) {h b₀ z p σ₀ A R : ℝ} (hh : 0 < h)
    (hz : 0 ≤ z) (hp : 0 < p) (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ ≤ 1) (hA : 1 ≤ A) (hR : 0 < R)
    (hAl : Real.logb 2 A ≤ h * Real.log 2) (hσl : Real.logb 2 σ₀⁻¹ ≤ h * Real.log 2)
    (hwin : |Real.logb 2 R - (b₀ + z)| ≤ 17 * h ^ 2)
    (hpσ : (2 : ℝ) ^ (-(46 * h ^ 2)) ≤ p * σ₀ ^ 2) {i : Site N}
    (hmass : p ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
      ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k) :
    (2 : ℝ) ^ (2 * (b₀ - 40 * h ^ 2)) ≤ rowEn (scatW S) (siteVec N) i / scatAlpha S i ∧
      fsPsi (1 / h) (b₀ + z) R ≤
        2 / p * ∑ k, scatP S i k * fsPsi (1 / h) (b₀ + z) ‖siteVec N i - siteVec N k‖ := by
  have hβ0 : 0 < 1 / h := by positivity
  have hrowEn : rowEn (scatW S) (siteVec N) i / scatAlpha S i =
      ∑ k, scatP S i k * ‖siteVec N i - siteVec N k‖ ^ 2 := by
    unfold rowEn scatP
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hRlow : (2 : ℝ) ^ (b₀ - 17 * h ^ 2) ≤ R := by
    have hlog : b₀ - 17 * h ^ 2 ≤ Real.logb 2 R := by
      have := (abs_le.1 hwin).1
      linarith
    calc (2 : ℝ) ^ (b₀ - 17 * h ^ 2) ≤ (2 : ℝ) ^ Real.logb 2 R :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hlog
      _ = R := Real.rpow_logb two_pos (by norm_num) hR
  have hsplit : (2 : ℝ) ^ (2 * (b₀ - 40 * h ^ 2)) =
      (2 : ℝ) ^ (-(46 * h ^ 2)) * ((2 : ℝ) ^ (b₀ - 17 * h ^ 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (b₀ - 17 * h ^ 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have hmid : p * (σ₀ * R) ^ 2 ≤ ∑ k, scatP S i k * ‖siteVec N i - siteVec N k‖ ^ 2 := by
    calc p * (σ₀ * R) ^ 2
        ≤ (∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
            ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k) * (σ₀ * R) ^ 2 :=
          mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
      _ = ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
            ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k * (σ₀ * R) ^ 2 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
            ‖siteVec N i - siteVec N k‖ ≤ A * R),
            scatP S i k * ‖siteVec N i - siteVec N k‖ ^ 2 :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (Finset.mem_filter.1 hk).2.1 2) (sr_P_nonneg S i k)
      _ ≤ ∑ k, scatP S i k * ‖siteVec N i - siteVec N k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => mul_nonneg (sr_P_nonneg S i k) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [hrowEn, hsplit]
    refine le_trans ?_ hmid
    calc (2 : ℝ) ^ (-(46 * h ^ 2)) * ((2 : ℝ) ^ (b₀ - 17 * h ^ 2)) ^ 2 ≤ (p * σ₀ ^ 2) * R ^ 2 :=
          mul_le_mul hpσ (pow_le_pow_left₀ (by positivity) hRlow 2) (by positivity)
            (by positivity)
      _ = p * (σ₀ * R) ^ 2 := by ring
  · have hψR : fsPsi (1 / h) (b₀ + z) R =
        1 / h / 2 * Real.exp (-(1 / h * |Real.logb 2 R - (b₀ + z)|)) := by
      unfold fsPsi
      simp only [hR, ↓reduceIte]
    have hterm : ∀ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
        ‖siteVec N i - siteVec N k‖ ≤ A * R),
        fsPsi (1 / h) (b₀ + z) R / 2 ≤ fsPsi (1 / h) (b₀ + z) ‖siteVec N i - siteVec N k‖ := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.1 hk).2
      have hr0 : 0 < ‖siteVec N i - siteVec N k‖ := lt_of_lt_of_le (by positivity) hlo
      have hψr : fsPsi (1 / h) (b₀ + z) ‖siteVec N i - siteVec N k‖ =
          1 / h / 2 *
            Real.exp (-(1 / h * |Real.logb 2 ‖siteVec N i - siteVec N k‖ - (b₀ + z)|)) := by
        unfold fsPsi
        simp only [hr0, ↓reduceIte]
      rw [hψR, hψr]
      have hdiff : |Real.logb 2 ‖siteVec N i - siteVec N k‖ - Real.logb 2 R| ≤ h * Real.log 2 := by
        rw [← Real.logb_div hr0.ne' hR.ne', abs_le]
        constructor
        · have : Real.logb 2 σ₀ ≤ Real.logb 2 (‖siteVec N i - siteVec N k‖ / R) :=
            Real.logb_le_logb_of_le one_lt_two hσ₀ (by rw [le_div_iff₀ hR]; exact hlo)
          rw [Real.logb_inv] at hσl
          linarith
        · have : Real.logb 2 (‖siteVec N i - siteVec N k‖ / R) ≤ Real.logb 2 A :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) (by rw [div_le_iff₀ hR]; exact hhi)
          linarith
      have habs : |Real.logb 2 ‖siteVec N i - siteVec N k‖ - (b₀ + z)| ≤
          |Real.logb 2 R - (b₀ + z)| + h * Real.log 2 := by
        calc |Real.logb 2 ‖siteVec N i - siteVec N k‖ - (b₀ + z)|
            = |(Real.logb 2 ‖siteVec N i - siteVec N k‖ - Real.logb 2 R) +
                (Real.logb 2 R - (b₀ + z))| := by ring_nf
          _ ≤ |Real.logb 2 ‖siteVec N i - siteVec N k‖ - Real.logb 2 R| +
                |Real.logb 2 R - (b₀ + z)| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hexp : Real.exp (-(1 / h * |Real.logb 2 R - (b₀ + z)|)) / 2 ≤
          Real.exp (-(1 / h * |Real.logb 2 ‖siteVec N i - siteVec N k‖ - (b₀ + z)|)) := by
        rw [show Real.exp (-(1 / h * |Real.logb 2 R - (b₀ + z)|)) / 2 =
            Real.exp (-(1 / h * |Real.logb 2 R - (b₀ + z)|) - Real.log 2) by
          rw [Real.exp_sub, Real.exp_log two_pos]]
        apply Real.exp_le_exp.2
        have h1 := mul_le_mul_of_nonneg_left habs hβ0.le
        rw [mul_add, show 1 / h * (h * Real.log 2) = Real.log 2 by field_simp] at h1
        linarith
      calc 1 / h / 2 * Real.exp (-(1 / h * |Real.logb 2 R - (b₀ + z)|)) / 2
          = 1 / h / 2 * (Real.exp (-(1 / h * |Real.logb 2 R - (b₀ + z)|)) / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
    have hsum : p * (fsPsi (1 / h) (b₀ + z) R / 2) ≤
        ∑ k, scatP S i k * fsPsi (1 / h) (b₀ + z) ‖siteVec N i - siteVec N k‖ := by
      calc p * (fsPsi (1 / h) (b₀ + z) R / 2)
          ≤ (∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
              ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k) *
              (fsPsi (1 / h) (b₀ + z) R / 2) :=
            mul_le_mul_of_nonneg_right hmass
              (by have := sr_psi_nonneg hβ0.le (b₀ + z) R; positivity)
        _ = ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
              ‖siteVec N i - siteVec N k‖ ≤ A * R), scatP S i k * (fsPsi (1 / h) (b₀ + z) R / 2) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k => σ₀ * R ≤ ‖siteVec N i - siteVec N k‖ ∧
              ‖siteVec N i - siteVec N k‖ ≤ A * R),
              scatP S i k * fsPsi (1 / h) (b₀ + z) ‖siteVec N i - siteVec N k‖ :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hterm k hk) (sr_P_nonneg S i k)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => mul_nonneg (sr_P_nonneg S i k) (sr_psi_nonneg hβ0.le _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith

/-- Second part of (44.8): the integral of `ψ` in the offset at a fixed positive length
is at most one. -/
theorem offset_integral {β c r Z : ℝ} (hβ : 0 < β) (hr : 0 < r) (hZ : 0 ≤ Z) :
    ∫ z in (0 : ℝ)..Z, fsPsi β (c + z) r ≤ 1 := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.logb 2 r - c := ⟨_, rfl⟩
  have hf : ∀ z, fsPsi β (c + z) r = β / 2 * Real.exp (-(β * |u - z|)) := by
    intro z
    unfold fsPsi
    simp only [hr, ↓reduceIte]
    rw [hu, show Real.logb 2 r - (c + z) = Real.logb 2 r - c - z by ring]
  simp only [hf]
  have hcont : Continuous fun z => β / 2 * Real.exp (-(β * |u - z|)) := by fun_prop
  have hright : ∀ a b, u ≤ a → a ≤ b →
      ∫ z in a..b, β / 2 * Real.exp (-(β * |u - z|)) ≤ 1 / 2 := by
    intro a b ha hab
    have heq : ∫ z in a..b, β / 2 * Real.exp (-(β * |u - z|)) =
        ∫ z in a..b, β / 2 * Real.exp (-β * (z - u)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hab] at hz
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hz.1]), neg_mul]
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun z => -(1 / 2) * Real.exp (-β * (z - u)))
        (β / 2 * Real.exp (-β * (x - u))) x := by
      intro x _
      have := ((((hasDerivAt_id' x).sub_const u).const_mul (-β)).exp).const_mul (-(1 / 2 : ℝ))
      convert this using 1
      ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x => β / 2 * Real.exp (-β * (x - u))).intervalIntegrable
        _ _)]
    have h1 : 0 ≤ Real.exp (-β * (b - u)) := (Real.exp_pos _).le
    have h2 : Real.exp (-β * (a - u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have hleft : ∀ a b, a ≤ b → b ≤ u →
      ∫ z in a..b, β / 2 * Real.exp (-(β * |u - z|)) ≤ 1 / 2 := by
    intro a b hab hb
    have heq : ∫ z in a..b, β / 2 * Real.exp (-(β * |u - z|)) =
        ∫ z in a..b, β / 2 * Real.exp (-β * (u - z)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hab] at hz
      rw [abs_of_nonneg (by linarith [hz.2]), neg_mul]
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun z => 1 / 2 * Real.exp (-β * (u - z)))
        (β / 2 * Real.exp (-β * (u - x))) x := by
      intro x _
      have := ((((hasDerivAt_id' x).const_sub u).const_mul (-β)).exp).const_mul (1 / 2 : ℝ)
      convert this using 1
      ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x => β / 2 * Real.exp (-β * (u - x))).intervalIntegrable
        _ _)]
    have h1 : 0 ≤ Real.exp (-β * (u - a)) := (Real.exp_pos _).le
    have h2 : Real.exp (-β * (u - b)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  rcases le_or_gt u 0 with h0 | h0
  · exact (hright 0 Z h0 hZ).trans (by norm_num)
  rcases le_or_gt Z u with h1 | h1
  · exact (hleft 0 Z hZ h1).trans (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := u) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  linarith [hleft 0 u h0.le le_rfl, hright u Z le_rfl h1.le]

end RowsFacts

end Anderson2D.Variation
