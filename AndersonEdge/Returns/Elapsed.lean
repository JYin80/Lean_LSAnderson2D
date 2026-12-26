module

public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.Return.TransferData

/-!
# The hypotheses of a delayed return in elapsed time (§§24.2, 25.4–25.6, 42.1–42.3)

The elapsed time is `t`. With `X = log(1/(uγ))` the width is `β = e^{−(t+X)}/u`, lengths are
measured in units of `e^{X/2}`, and `t + X` is the time of the bulk paper in (15.4)
[eq:dictionary].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Units -/

/-- `X = log(1/(uγ))`, so that `e^{−X} = uγ`; the shift of time in (15.4) [eq:dictionary]. -/
def edgeLog (u γ : ℝ) : ℝ := -Real.log (u * γ)

/-- (15.4) [eq:dictionary]: `e^{−X} = uγ`, and the width `β = e^{−(t+X)}/u` is the remaining
variance `γe^{−t}` at the elapsed time `t`. -/
theorem edgeLog_width {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) (t : ℝ) :
    Real.exp (-edgeLog u γ) = u * γ ∧ Real.exp (-(t + edgeLog u γ)) / u = remVar γ t := by
  have h : Real.exp (-edgeLog u γ) = u * γ := by
    rw [edgeLog, neg_neg, Real.exp_log (by positivity)]
  refine ⟨h, ?_⟩
  rw [neg_add, Real.exp_add, h, remVar]
  field_simp

/-- For the variance `γ = 1/(M(1 − e^{−T}))` of §17.1: `X = log(M/u) + log(1 − e^{−T})`, which
differs from `log(M/u)` by at most `1/2` for `T ≥ 1`. -/
theorem edgeLog_edgeVar {u M T : ℝ} (hu : 0 < u) (hM : 0 < M) (hT : 1 ≤ T) :
    edgeLog u (edgeVar M T) = Real.log (M / u) + Real.log (1 - Real.exp (-T)) ∧
      0 ≤ Real.log (M / u) - edgeLog u (edgeVar M T) ∧
      Real.log (M / u) - edgeLog u (edgeVar M T) ≤ 1 / 2 := by
  have he : Real.exp (-T) ≤ 2 / 5 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos T) (by norm_num)]
    have := Real.exp_le_exp.2 hT
    linarith [Real.exp_one_gt_d9]
  have he' : Real.exp (-T) ≤ 37 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos T) (by norm_num)]
    have := Real.exp_le_exp.2 hT
    refine le_trans ?_ this
    refine le_trans ?_ Real.exp_one_gt_d9.le
    norm_num
  have h0 := Real.exp_pos (-T)
  have hf : 0 < 1 - Real.exp (-T) := by linarith
  have h1 : edgeLog u (edgeVar M T) = Real.log (M / u) + Real.log (1 - Real.exp (-T)) := by
    rw [edgeLog, edgeVar, ← Real.log_mul (by positivity) hf.ne', ← Real.log_inv]
    congr 1
    field_simp
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; linarith [Real.log_nonpos hf.le (by linarith)]
  · rw [h1]
    have h2 : Real.exp (-(1 / 2)) ≤ 1 - Real.exp (-T) := by
      have h3 : Real.exp (-(1 / 2)) ^ 2 ≤ (63 / 100) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        refine le_trans (Real.exp_le_exp.2 (by norm_num : ((2 : ℕ) : ℝ) * -(1 / 2) ≤ -1)) ?_
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        exact le_trans (by norm_num) Real.exp_one_gt_d9.le
      have := (abs_le_of_sq_le_sq' h3 (by norm_num)).2
      linarith
    have := (Real.le_log_iff_exp_le hf).2 h2
    linarith

variable {l : ℕ} [NeZero l]

/-- The diffusion length at the elapsed time `t`: `ℓ = u e^{(t+X)/2}`, that is `u e^{t/2}` in units
of `e^{X/2}`. -/
theorem ellOf_elapsed (d : RespData l) {t X : ℝ} (hm : 0 < d.m)
    (hβ : d.β = Real.exp (-(t + X)) / d.m) : ellOf d = d.m * Real.exp ((t + X) / 2) := by
  have hh : 0 < d.h := by rw [RespData.h, hβ]; positivity
  have e : d.h = (1 / (d.m * Real.exp ((t + X) / 2))) ^ 2 := by
    have h2 : Real.exp ((t + X) / 2) ^ 2 * Real.exp (-(t + X)) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    rw [RespData.h, hβ, div_pow, mul_pow, one_pow, div_div, div_eq_div_iff (by positivity)
      (by positivity)]
    calc _ = Real.exp ((t + X) / 2) ^ 2 * Real.exp (-(t + X)) * d.m ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  rw [ellOf, e, Real.sqrt_sq (by positivity), one_div_one_div]

/-! ### Changes of the operator -/

/-- A sum of signed blocks: real symmetric, `‖B‖ ≤ K e^{−X}`, and of range at most `K e^{X/2}`;
(24.1) [eq:G59] and (25.3) [eq:G97]. -/
structure SignedPart (B : Matrix (Site l) (Site l) ℂ) (K X : ℝ) : Prop where
  /-- Real and symmetric. -/
  real : RealSym B
  /-- The scaled operator norm. -/
  norm_le : OpNormLe B (K * Real.exp (-X))
  /-- The scaled range. -/
  range_le : ∀ x z, K * Real.exp (X / 2) < (torusDist x z : ℝ) → B x z = 0

/-- `Δ = diag Z + B` with a real diagonal `Z` small against the form of `4 − A`, (22.3) [eq:G29],
and
signed blocks `B`. -/
def FormChange (Δ : Matrix (Site l) (Site l) ℂ) (K X : ℝ) : Prop :=
  ∃ (Z : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ),
    Δ = diagonal (fun x => ((Z x : ℝ) : ℂ)) + B ∧ PotForm (K * Real.exp (-X)) Z ∧ SignedPart B K X

/-- The change of one component: `FormChange`, supported in `S`, with `∑_{x,z}|B_xz| ≤ K` for the
signed part; (25.3) [eq:G97] and (42.2) [eq:L36]. -/
def PatchChange (Δ : Matrix (Site l) (Site l) ℂ) (S : Finset (Site l)) (K X : ℝ) : Prop :=
  (∀ x z, (x ∉ S ∨ z ∉ S) → Δ x z = 0) ∧
  ∃ (Z : Site l → ℝ) (B : Matrix (Site l) (Site l) ℂ),
    Δ = diagonal (fun x => ((Z x : ℝ) : ℂ)) + B ∧ PotForm (K * Real.exp (-X)) Z ∧
      SignedPart B K X ∧ ∑ x, ∑ z, ‖B x z‖ ≤ K

/-! ### The coefficient space of one component -/

variable {n : ℕ}

/-- A real matrix as a complex one. -/
def toC {m : Type*} {n : Type*} (W : Matrix m n ℝ) : Matrix m n ℂ := W.map Complex.ofReal

/-- `Δ = W D Wᵗ` with `D` real symmetric, `‖D‖ ≤ K` and `∑_j ‖W e_j‖₁² ≤ K`, (42.1) [eq:L35]. -/
structure Factors (Δ : Matrix (Site l) (Site l) ℂ) (W : Matrix (Site l) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) : Prop where
  /-- The coefficient matrix is symmetric. -/
  symm : D.IsSymm
  /-- The factorization. -/
  eq : Δ = toC (W * D * Wᵀ)
  /-- The norm of the coefficient matrix. -/
  coeff_le : ∀ v : Fin n → ℝ, ∑ i, (D *ᵥ v) i ^ 2 ≤ K ^ 2 * ∑ i, v i ^ 2
  /-- The first norms of the columns. -/
  cols_le : ∑ j, (∑ x, |W x j|) ^ 2 ≤ K

/-- The source `W z + a e_x` of (24.6) [eq:G62] and (42.3) [eq:L37]. -/
def srcVec (W : Matrix (Site l) (Fin n) ℝ) (x : Site l) (z : Fin n → ℂ) (a : ℂ) : Site l → ℂ :=
  toC W *ᵥ z + Pi.single x a

/-- `⟨ξ, (Im G)ξ⟩ + ϖ(‖z‖² + |a|²)` at `ξ = W z + a e_x`, the form (42.3) [eq:L37] with the
regularizer `ϖ`. -/
def srcForm (d : RespData l) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ) (x : Site l) (z : Fin n → ℂ)
    (a : ℂ) : ℝ :=
  (star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im + ϖ * ((∑ i, ‖z i‖ ^ 2) + ‖a‖ ^ 2)

/-- The source bounds (24.6) [eq:G62] through order `m` on `W z + a e_x`, for the four chords and
both orientations, with the form `srcForm`. -/
def SourceCoeff (d : RespData l) (ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ) (W : Matrix (Site l) (Fin n) ℝ)
    (x : Site l) : Prop :=
  ∀ (i : Fin 4) (z : Fin n → ℂ) (a : ℂ),
    (∀ j ≤ m, ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      Real.sqrt (l2sq ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec W x z a)) +
          wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) j A) *ᵥ srcVec W x z a) ≤
        S j * Real.sqrt (srcForm d ϖ W x z a)) ∧
    ∀ j, 1 ≤ j → j ≤ m → ∀ (z' : Fin n → ℂ) (a' : ℂ),
      ‖star (srcVec W x z' a') ⬝ᵥ (derIter (chord (ellOf d) i) j d.G *ᵥ srcVec W x z a)‖ ≤
        S j * Real.sqrt (srcForm d ϖ W x z a) * Real.sqrt (srcForm d ϖ W x z' a')

/-- The one column `e_z`: `SourceCoeff` with it is the two-site bound of (24.6) [eq:G62], the maps
`D_xz(a, b) = a e_x + b e_z`. -/
def siteCol (z : Site l) : Matrix (Site l) (Fin 1) ℝ := fun y _ => if y = z then 1 else 0

/-- The scattering matrix `J = D − D Wᵗ G^b W D` of (42.5) [eq:L39], `G^b = (G⁻¹ + Δ)⁻¹`. -/
def scatJ (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (W : Matrix (Site l) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  toC D - toC D * (toC W)ᵀ * gB d Δ * toC W * toC D

/-- `‖B_e z‖² = ⟨W z, (Im G)W z⟩ + ϖ‖z‖²`, the norm of (42.5) [eq:L39]. -/
def coeffSq (d : RespData l) (ϖ : ℝ) (W : Matrix (Site l) (Fin n) ℝ) (z : Fin n → ℂ) : ℝ :=
  (star (toC W *ᵥ z) ⬝ᵥ (d.G *ᵥ (toC W *ᵥ z))).im + ϖ * ∑ i, ‖z i‖ ^ 2

/-- The trace norm of `B_e J B_e` is at most `κ`, §42.2 before (42.6) [eq:L41], in dual form:
`|tr(MJ)| ≤ κ` for every `M` with `|⟨z', Mz⟩| ≤ ‖B_e z‖‖B_e z'‖`. -/
def ChargeCoeff (d : RespData l) (ϖ : ℝ) (Δ : Matrix (Site l) (Site l) ℂ)
    (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ,
    (∀ z z' : Fin n → ℂ, ‖star z' ⬝ᵥ (M *ᵥ z)‖ ≤
      Real.sqrt (coeffSq d ϖ W z) * Real.sqrt (coeffSq d ϖ W z')) →
    ‖(M * scatJ d Δ W D).trace‖ ≤ κ

/-- The data of one component in coefficients: the factorization (42.1) [eq:L35], the sources
(24.6) [eq:G62] and (42.3) [eq:L37] through order `m` at every site, and the charge `κ`. -/
structure PatchCoeff (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (K ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ)
    (κ : ℝ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The factorization. -/
  factors : Factors Δ W D K
  /-- The sources on `ran W + ℂe_x`. -/
  sources : ∀ x, SourceCoeff d ϖ m S W x
  /-- The charge. -/
  charge : ChargeCoeff d ϖ Δ W D κ

/-- The tests of §25.6 at all sites: `|G^b_xz| ≤ 2e^{5τt}` and `Im G^b_xx ≥ ½e^{−2τt}`. -/
def FrozenTests (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (τ t : ℝ) : Prop :=
  ∀ x, Real.exp (-(2 * τ * t)) / 2 ≤ (gB d Δ x x).im ∧
    ∀ z, ‖gB d Δ x z‖ ≤ 2 * Real.exp (5 * τ * t)

/-- The success tests of §25.5 on `F'_S`, the sites within `10e^{3t}` scaled units of `S`:
`|G^b_xz| ≤ e^{5τt}` and `Im G^b_xx ≥ e^{−2τt}`; see (25.5) [eq:G99]. -/
def Success (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (S : Finset (Site l)) (τ t X : ℝ) :
    Prop :=
  ∀ x, (∃ s ∈ S, (torusDist x s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)) →
    Real.exp (-(2 * τ * t)) ≤ (gB d Δ x x).im ∧
    ∀ z, (∃ s ∈ S, (torusDist z s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)) →
      ‖gB d Δ x z‖ ≤ Real.exp (5 * τ * t)

/-! ### The hypotheses of a return -/

/-- The constants fixed before the exponents: the grid, the masses, the order `k`, the source
constants, the gap, the moments, and the power `C_pol` of `u`. -/
structure FixedConst (κm κp clo chi : ℝ) (k : ℕ) (S : ℕ → ℝ) (q Hn Cpol : ℝ) : Prop where
  /-- The comparison constants of the grid. -/
  grid : 0 < κm ∧ κm ≤ κp
  /-- The bounds of the masses. -/
  mass : 0 < clo ∧ clo ≤ chi
  /-- The order. -/
  order : 120 ≤ k
  /-- The source constants increase with the order. -/
  sources_mono : Monotone S
  /-- The source constants are at least one. -/
  sources_one : ∀ j, 1 ≤ S j
  /-- The gap. -/
  gap : 0 ≤ q ∧ q < 1
  /-- The moments. -/
  moments : 0 < Hn
  /-- The power of `u`. -/
  pol : 0 < Cpol

/-- The exponents of the tests: `b ≤ 1/200`, `τ ≤ min(b/200, 1/(1000(k+15)))`, `α ≤ τ/100`. They
may tend to zero, as in §42. -/
structure TestExp (k : ℕ) (b τ α : ℝ) : Prop where
  /-- The regularizer. -/
  reg : 0 < b ∧ b ≤ 1 / 200
  /-- The success thresholds. -/
  test : 0 < τ ∧ τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15)))
  /-- The cap before the return. -/
  cap : 0 < α ∧ α ≤ τ / 100

/-- The hypotheses of a return at the elapsed time `t`, order `k`, with the change `Δc I` on the
support `Sc I` for the cell `I`, and the sum `Δall` of all changes restored together (§25.6,
§42.3). The size `K` is a fixed power of `u`. -/
structure ReturnHyp (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l) (cg : CellGrid l)
    (Δall : Matrix (Site l) (Site l) ℂ) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
    (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (κm κp clo chi : ℝ) (k : ℕ) (S : ℕ → ℝ)
    (q Hn An b τ α t X K κ : ℝ) : Prop where
  /-- The native operator: `H = A + diag Z + B`, with the signed blocks not yet restored in `B`. -/
  native : FormChange (H - hopping l) K X
  /-- The energy is within `e^{−X}` of the edge. -/
  energy : 4 - Real.exp (-X) ≤ E ∧ E ≤ 4
  /-- The positive root. -/
  root : IsPositiveRoot H E d.β d.ν
  /-- The resolvent at the root. -/
  resolvent : d.G = (fieldPencil H E d.β d.ν)⁻¹
  /-- The size `u` is positive. -/
  size_pos : 0 < d.m
  /-- The width at the elapsed time `t`, (15.4) [eq:dictionary]. -/
  width : d.β = Real.exp (-(t + X)) / d.m
  /-- The shift of time is nonnegative and at most `e^{t/2}`. -/
  shift : 0 ≤ X ∧ X ≤ Real.exp (t / 2)
  /-- The volume, from (30.1) [eq:realvolume]. -/
  volume : Real.log ((l : ℝ) ^ 2) ≤ Real.exp (t / 2)
  /-- The grid is comparable to the diffusion length. -/
  grid : cg.Comparable κm κp (ellOf d)
  /-- The arcs of the first coordinate are labelled in cyclic order. -/
  order_fst : ∀ s : ZMod l, (cg.cx (s + 1)).val = (cg.cx s).val ∨
    (cg.cx (s + 1)).val = ((cg.cx s).val + 1) % cg.k₁
  /-- The arcs of the second coordinate are labelled in cyclic order. -/
  order_snd : ∀ s : ZMod l, (cg.cy (s + 1)).val = (cg.cy s).val ∨
    (cg.cy (s + 1)).val = ((cg.cy s).val + 1) % cg.k₂
  /-- The masses of the cells. -/
  mass : ∀ I, clo ≤ cg.cellMass d.mass I ∧ cg.cellMass d.mass I ≤ chi
  /-- The gap, the entry cap `e^{αt}`, the moments and the weighted cells before the return,
  (24.2) [eq:G60] and (34.1) [eq:L15]. -/
  pre : PreReturn d cg q (Real.exp (α * t)) Hn An (4 * k)
  /-- The sum of the changes. -/
  change_all : FormChange Δall K X
  /-- The change of one component. -/
  change : ∀ I, PatchChange (Δc I) (Sc I) K X
  /-- On the rows within `e^{4t}` scaled units of the cell `I` the sum is the change of `I`; it
  follows from the distance `e^{10t}` of two components in §25.4. -/
  agree : ∀ I x z, (∃ v ∈ Probe.cellSet cg I,
    (torusDist x v : ℝ) ≤ Real.exp (4 * t) * Real.exp (X / 2)) → Δall x z = Δc I x z
  /-- The coefficients of one component, with the regularizer `e^{−bt}` and the charge `κ`. -/
  coeff : ∀ I, ∃ (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
    PatchCoeff d (Δc I) K (Real.exp (-(b * t))) (k + 10) S κ W D
  /-- The sources on two sites, (24.6) [eq:G62]. -/
  sites : ∀ x z, SourceCoeff d (Real.exp (-(b * t))) (k + 10) S (siteCol z) x
  /-- The component of each cell passed its tests. -/
  success : ∀ I, Success d (Δc I) (Sc I) τ t X

end AndersonEdge
