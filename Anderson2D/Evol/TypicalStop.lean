module

public import Anderson2D.Evol.ComparisonClaim
public import Anderson2D.Evol.Columns
public import Anderson2D.Evol.ColumnsTwo
public import Anderson2D.Evol.Physical
public import Anderson2D.Evol.Projection
public import Anderson2D.Evol.RootShift
public import Anderson2D.Grid.Chaos
public import Anderson2D.Grid.Tools

/-!
# The common stop of §13.6

The objects of §13.4–§13.6 along the continued positive solution (the physical data at the
nodes, the node and state tests of (13.24), the common stop `τ₁` and its instance at the levels of
(13.24), the improved tests, the drift of `G̃`, the stopped indicators and maxima), and the
structure of the stop: translation invariance, prefix tests, the failing test, and the stopping
property from node `0` in the window.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

section Objects

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The physical data at node `k` along the continued positive solution `ν`: `𝔪`,
`β̃ = γe^{−s}`, `G̃ = (H − E − β̃ diag ν)⁻¹` and `ν`, with `γ = 1/𝔪` (§13.4). -/
def typData (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    RespData l :=
  branchData 𝔪 E (1 / 𝔪) (fun _ => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    (gridX g (1 / 𝔪) k ω, gridTime g k)

/-- The node tests of the column argument at node `k`: the node is good (the solution
continues and the node conditions of the claim after (13.7) hold with margin
`1/8`), and the three column tests (13.18) hold for `G̃` at levels
`L_b, H_b, U_b`. -/
def typNode (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub : ℝ)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  comparisonStep_good E 𝔪 cg ρ m g ω k ∧
    ColTests l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) (typData E 𝔪 ρ m g ω k).G Lb Hb Ub

/-- The state tests of the common stop (13.24) at node `k`: the node tests at
levels `L_b, H_b, U_b`, `‖ν̃ − m‖_∞ ≤ ν_b`, and `Z'_i ≤ Z_b` at every site. -/
def typTests (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub νb Zb : ℝ)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  typNode E 𝔪 cg ρ m g Lb Hb Ub ω k ∧
    supNorm (fun x => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 x - m) ≤ νb ∧
    ∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g k))
      (typData E 𝔪 ρ m g ω k).G i ≤ Zb

/-- The last node `k_{T₀}` with `s_k ≤ log T₀`. -/
def nodeT0 (g : GridNodes n) (T₀ : ℝ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀).sup id

/-- The first node at which a state test of (13.24) fails, and `n` if none
fails. -/
def typTestStop (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub νb Zb : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k =>
    ∀ j < k, typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j).sup id

/-- The common stop `τ₁` of (13.24) at levels `L_b, H_b, U_b, ν_b, Z_b` and
tolerances `d_M, b_M`: the first failure of a state test, the stopped prefix of the two
sums of (13.7), and `k_{T₀}`, whichever comes first. -/
def typStop (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (T₀ Lb Hb Ub νb Zb dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ :=
  min (min (typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω)
    (comparisonStop E (1 / 𝔪) ρ m g dM bM ω)) (nodeT0 g T₀)

/-- `τ₁` at the levels of (13.24): `L_b = H_b = U_b = T₀`, `ν_b = Y^{.7}`,
`Z_b = Y^{−.44}`, `d_M = Y^{−.4}`, `b_M = Y^{−1.3}`, `Y = Im m`. -/
def earlyStop (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (T₀ : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ :=
  typStop E 𝔪 cg ρ m g T₀ T₀ T₀ T₀ (m.im ^ (0.7 : ℝ)) (m.im ^ (-0.44 : ℝ))
    (m.im ^ (-0.4 : ℝ)) (m.im ^ (-1.3 : ℝ)) ω

/-- The non-column tests of (13.24) with room at node `k`: the node is good,
`‖ν̃ − m‖_∞ ≤ Y^{.7}/2`, `Z'_i ≤ Y^{−.44}/2`, and the two sums of (13.7)
over the nodes `j ≤ k` are at most `Y^{−.4}/2` and `Y^{−1.3}/2`. -/
def typImproved (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : Prop :=
  comparisonStep_good E 𝔪 cg ρ m g ω k ∧
    supNorm (fun x => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 x - m) ≤ m.im ^ (0.7 : ℝ) / 2 ∧
    (∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g k))
      (typData E 𝔪 ρ m g ω k).G i ≤ m.im ^ (-0.44 : ℝ) / 2) ∧
    (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).1 ≤ m.im ^ (-0.4 : ℝ) / 2 ∧
    (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).2 ≤ m.im ^ (-1.3 : ℝ) / 2

/-- The drift `D₁ = a_s𝖠𝒵G̃ = a_sηG̃𝒵G̃` of `G̃` at node `k`, `η = γY`, in the closed form of
(13.21). -/
def typDrift (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  ((Real.exp (-gridTime g k) * (1 / 𝔪 * m.im) : ℝ) : ℂ) •
    ((typData E 𝔪 ρ m g ω k).G * physZ (typData E 𝔪 ρ m g ω k) m.im *
      (typData E 𝔪 ρ m g ω k).G)

/-- Node `k` lies before the stop `τ` and the node tests at levels `L_b, H_b, U_b` hold at
every node `j ≤ k`: the coefficients at node `k` of the solution stopped at `τ` and at the
first failed node test. -/
def typLive (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  k < τ ω ∧ ∀ j ≤ k, typNode E 𝔪 cg ρ m g Lb Hb Ub ω j

/-- Node `k` is reached by the solution stopped at `τ`, at the first failed node test and at
the first step of size at least `r`: `k ≤ τ`, and every node `j < k` passes the node tests
and moves by `‖X_{j+1} − X_j‖_∞ + (s_{j+1} − s_j) < r`. -/
def typReach (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub r : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  k ≤ τ ω ∧ ∀ j < k, typNode E 𝔪 cg ρ m g Lb Hb Ub ω j ∧
    ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ + (gridTime g (j + 1) - gridTime g j) < r

/-- The maximum of `Φ ω k` over the nodes `k ≤ k₀` reached in the sense of `typReach`, and
`0` at the nodes not reached. -/
def typSup (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub r : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (k₀ : ℕ) (Φ : GridSpace (Site l) n Ωs → ℕ → ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℝ := by
  classical
  exact ⨆ k : Fin (k₀ + 1), if typReach E 𝔪 cg ρ m g Lb Hb Ub r τ ω k then Φ ω k else 0

/-- `F₁φ` at node `k`, for the operator `F₁` of `μ`-kernel `|(G̃ − F)_ij|²` of §13.4,
`μ = η` times counting measure. -/
def typF1 (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ)
    (φ : Site l → ℝ) : Site l → ℂ :=
  fun i => (((1 / 𝔪 * m.im) * ∑ j, ‖(typData E 𝔪 ρ m g ω k).G i j -
    freeKernel l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) i j‖ ^ 2 * φ j : ℝ) : ℂ)

/-- The squared Hilbert–Schmidt norm in `μ` of `p_o(𝖠 − A_*)p_x` at node `k`, the operator
of `μ`-kernel `p_o(i)(G̃ − F)_ij p_x(j)` (§13.4, (13.28)). -/
def typHS (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ)
    (o x : Site l) : ℝ :=
  (1 / 𝔪 * m.im) ^ 2 * ∑ i, ∑ j, ‖weightedKernel l
    (colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) o) (colProfile l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) x)
    ((typData E 𝔪 ρ m g ω k).G - freeKernel l (E + ((1 / 𝔪 : ℝ) : ℂ) * m)) i j‖ ^ 2

end Objects

/-! ### Relabelling the sites -/

section Relabel

variable {e : Site l ≃ Site l}

omit [NeZero l] in
/-- Relabelling commutes with differences. -/
private theorem ts_sub {R : Type*} [Sub R] (r c : Site l → Site l)
    (A B : Matrix (Site l) (Site l) R) :
    (A - B).submatrix r c = A.submatrix r c - B.submatrix r c := rfl

omit [NeZero l] in
/-- Relabelling commutes with sums. -/
private theorem ts_add {R : Type*} [Add R] (r c : Site l → Site l)
    (A B : Matrix (Site l) (Site l) R) :
    (A + B).submatrix r c = A.submatrix r c + B.submatrix r c := rfl

omit [NeZero l] in
/-- Relabelling commutes with scalar multiples. -/
private theorem ts_smul {R S : Type*} [SMul S R] (r c : Site l → Site l) (t : S)
    (A : Matrix (Site l) (Site l) R) :
    (t • A).submatrix r c = t • A.submatrix r c := rfl

omit [NeZero l] in
/-- Relabelling the sites does not change the supremum norm of a field. -/
private theorem ts_supNorm_comp (e : Site l ≃ Site l) (v : Site l → ℂ) :
    supNorm (v ∘ e) = supNorm v :=
  congrArg sSup (e.surjective.range_comp fun x => ‖v x‖)

/-- Relabelling the sites does not change the norm `‖f‖_{p,μ}`. -/
private theorem ts_muNorm_comp (e : Site l ≃ Site l) (η p : ℝ) (f : Site l → ℂ) :
    muNorm l η p (f ∘ e) = muNorm l η p f := by
  unfold muNorm
  rw [show (∑ x, ‖(f ∘ e) x‖ ^ p) = ∑ x, ‖f x‖ ^ p from
    Equiv.sum_comp e fun x => ‖f x‖ ^ p]

/-- `(I − A)⁻¹` commutes with relabelling the sites. -/
private theorem ts_inv_one_sub (e : Site l ≃ Site l) (A : Matrix (Site l) (Site l) ℂ) :
    (1 - A.submatrix e e)⁻¹ = (1 - A)⁻¹.submatrix e e := by
  have h1 : (1 : Matrix (Site l) (Site l) ℂ) - A.submatrix e e = (1 - A).submatrix e e := by
    rw [ts_sub, submatrix_one_equiv]
  rw [h1, inv_submatrix_equiv]

/-- The inverse of a relabelled real matrix is the relabelled inverse. -/
private theorem ts_invR (e : Site l ≃ Site l) (A : Matrix (Site l) (Site l) ℝ) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e :=
  inv_submatrix_equiv A e e

/-- A relabelled vector under a relabelled matrix. -/
private theorem ts_mulVec (e : Site l ≃ Site l) {R : Type*} [CommRing R]
    (A : Matrix (Site l) (Site l) R) (v : Site l → R) :
    A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

section Data

variable {d d' : RespData l}

/-- The mass scale of relabelled data. -/
private theorem ts_m (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) : d'.m = d.m := by
  subst hd
  rfl

/-- The mass of relabelled data. -/
private theorem ts_mass (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (a : Site l) :
    d'.mass a = d.mass (e a) := by
  subst hd
  rfl

/-- The matrix `C` of relabelled data. -/
private theorem ts_C (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.C = d.C.submatrix e e := by
  subst hd
  ext a b
  rfl

/-- The matrix `𝒬` of relabelled data. -/
private theorem ts_Qd (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.Qd = d.Qd.submatrix e e := by
  subst hd
  ext a b
  rfl

/-- The matrix `𝒮` of relabelled data. -/
private theorem ts_S (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.S = d.S.submatrix e e := by
  rw [RespData.S, RespData.S, ts_Qd hd, ts_inv_one_sub]

/-- The noise direction of relabelled data. -/
private theorem ts_Zdir (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (j : Site l) :
    d'.Zdir j = d.Zdir (e j) ∘ e := by
  funext a
  simp only [RespData.Zdir, Function.comp_apply, e.apply_eq_iff_eq, ts_mass hd, ts_m hd]

/-- The vector `u(j)` of relabelled data. -/
private theorem ts_u (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (j : Site l) :
    d'.u j = d.u (e j) ∘ e := by
  rw [RespData.u, RespData.u, ts_S hd, ts_Qd hd, ts_Zdir hd, submatrix_mul_equiv, ts_mulVec]
  rfl

/-- The drift matrix `B` of relabelled data. -/
private theorem ts_B (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.B = d.B.submatrix e e := by
  have hsum : ∀ F : Site l → Matrix (Site l) (Site l) ℂ,
      ∑ j, (F (e j)).submatrix e e = (∑ j, F j).submatrix e e := by
    intro F
    rw [Equiv.sum_comp e fun j => (F j).submatrix e e]
    ext a b
    simp only [submatrix_apply, Matrix.sum_apply]
  rw [RespData.B, RespData.B, ← hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ts_u hd, ts_Zdir hd, ts_C hd, ← submatrix_diagonal_equiv, submatrix_mul_equiv,
    ts_sub]

/-- The vector `g` of relabelled data. -/
private theorem ts_gd (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (a : Site l) :
    d'.gd a = d.gd (e a) := by
  simp only [RespData.gd, ts_C hd, ts_B hd, submatrix_mul_equiv, submatrix_apply, ts_mass hd,
    ts_m hd]

/-- The vector `v = 𝒮g` of relabelled data. -/
private theorem ts_v (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.v = d.v ∘ e := by
  have hg : d'.gd = d.gd ∘ e := funext fun a => ts_gd hd a
  rw [RespData.v, RespData.v, ts_S hd, hg, ts_mulVec]

/-- `J₀` of relabelled data. -/
private theorem ts_J0 (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.J 0 = d.J 0 := by
  have hD : ∀ a b, d'.D a b = d.D (e a) (e b) := by subst hd; intro a b; rfl
  simp only [RespData.J, mul_zero, pow_zero, mul_one, ts_mass hd, hD]
  have hin : ∀ a, ∑ b, d.mass (e b) * d.D (e a) (e b) ^ 2 = ∑ b, d.mass b * d.D (e a) b ^ 2 :=
    fun a => Equiv.sum_comp e fun b => d.mass b * d.D (e a) b ^ 2
  simp only [hin]
  exact congrArg sSup (e.surjective.range_comp fun a => ∑ b, d.mass b * d.D a b ^ 2)

/-- The matrix `𝓛` of relabelled data. -/
private theorem ts_Lap (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.Lap = d.Lap.submatrix e e := by
  have hmass : d'.mass = d.mass ∘ e := funext fun a => ts_mass hd a
  have hT : of d'.T0 = (of d.T0).submatrix e e := by subst hd; ext a b; rfl
  rw [RespData.Lap, RespData.Lap, ts_sub, submatrix_diagonal_equiv, hmass, hT]

/-- `S = (I − Q)⁻¹` of relabelled data. -/
private theorem ts_physS (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    physS d' = (physS d).submatrix e e := by
  have hQ : analyticQ d'.G d'.β = (analyticQ d.G d.β).submatrix e e := by
    subst hd; ext a b; rfl
  rw [physS, physS, hQ, ts_inv_one_sub]

/-- `𝒵` of (13.21) [cl:physical] of relabelled data. -/
private theorem ts_physZ (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (Y : ℝ) :
    physZ d' Y = (physZ d Y).submatrix e e := by
  have hG : d'.G = d.G.submatrix e e := by subst hd; rfl
  have hdiag : (diagonal fun a => ((d'.y a / Y : ℝ) : ℂ) * d'.v a) =
      (diagonal fun a => ((d.y a / Y : ℝ) : ℂ) * d.v a).submatrix e e := by
    rw [submatrix_diagonal_equiv, ts_v hd]
    subst hd
    rfl
  have hone : (physS d * physS d).submatrix e e - 1 = (physS d * physS d - 1).submatrix e e := by
    rw [ts_sub, submatrix_one_equiv]
  rw [physZ, physZ, physZ0, physZ0, hdiag, ts_physS hd, hG, submatrix_mul_equiv, hone,
    ← submatrix_hadamard, ← ts_smul, ← ts_add]

end Data

/-- The counting projection onto constants is invariant under relabelling. -/
private theorem ts_constProj (e : Site l ≃ Site l) :
    (constProj : Matrix (Site l) (Site l) ℝ).submatrix e e = constProj := by
  ext a b
  rfl

/-- The inverse off constants commutes with relabelling. -/
private theorem ts_offConstInv (e : Site l ≃ Site l) (X : Matrix (Site l) (Site l) ℝ) :
    offConstInv (X.submatrix e e) = (offConstInv X).submatrix e e := by
  rw [offConstInv, offConstInv, ts_sub, ← ts_invR, ts_add, ts_constProj]

/-- `𝓛̄_s` of (13.1) commutes with relabelling. -/
private theorem ts_refL (e : Site l ≃ Site l) (L₀ : Matrix (Site l) (Site l) ℝ) (c₀ s : ℝ) :
    refL (L₀.submatrix e e) c₀ s = (refL L₀ c₀ s).submatrix e e := by
  have hoff : (offConst : Matrix (Site l) (Site l) ℝ).submatrix e e = offConst := by
    rw [offConst, ts_sub, submatrix_one_equiv, ts_constProj]
  have h1 : (offConstInv L₀).submatrix e e + (c₀⁻¹ * (Real.exp s - 1)) • offConst =
      (offConstInv L₀ + (c₀⁻¹ * (Real.exp s - 1)) • offConst).submatrix e e := by
    rw [ts_add, ts_smul, hoff]
  rw [refL, refL, refU, refU, ts_offConstInv e L₀, h1, ts_offConstInv]

/-- `Q̄_s` of (13.1) commutes with relabelling. -/
private theorem ts_refQ (e : Site l ≃ Site l) (Q₀ : Matrix (Site l) (Site l) ℂ) (s : ℝ) :
    refQ (Q₀.submatrix e e) s = (refQ Q₀ s).submatrix e e := by
  rw [refQ, refQ, ← ts_smul, ← ts_smul, ts_inv_one_sub, submatrix_mul_equiv]

/-- The operator bound is invariant under relabelling. -/
private theorem ts_opNormLe (e : Site l ≃ Site l) (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) :
    OpNormLe (M.submatrix e e) t ↔ OpNormLe M t := by
  have key : ∀ x : Site l → ℂ, (∑ a, ‖(M.submatrix e e *ᵥ (x ∘ e)) a‖ ^ 2 ≤
      t ^ 2 * ∑ a, ‖(x ∘ e) a‖ ^ 2) ↔ (∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2) := by
    intro x
    rw [ts_mulVec]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e fun a => ‖(M *ᵥ x) a‖ ^ 2,
      Equiv.sum_comp e fun a => ‖x a‖ ^ 2]
  constructor
  · intro h x
    exact (key x).1 (h _)
  · intro h x
    have hx : x = (x ∘ e.symm) ∘ e := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rw [hx]
    exact (key _).2 (h _)

/-- The quadratic form order is invariant under relabelling. -/
private theorem ts_loewner (e : Site l ≃ Site l) (A B : Matrix (Site l) (Site l) ℝ) :
    LoewnerLe (A.submatrix e e) (B.submatrix e e) ↔ LoewnerLe A B := by
  have hq : ∀ (C : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ),
      (f ∘ e) ⬝ᵥ (C.submatrix e e *ᵥ (f ∘ e)) = f ⬝ᵥ (C *ᵥ f) := by
    intro C f
    rw [ts_mulVec]
    simp only [dotProduct, Function.comp_apply]
    exact Equiv.sum_comp e fun a => f a * (C *ᵥ f) a
  constructor
  · intro h f
    have := h (f ∘ e)
    rwa [hq, hq] at this
  · intro h f
    have hf : f = (f ∘ e.symm) ∘ e := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rw [hf, hq, hq]
    exact h _

/-- The integral operator of a relabelled kernel. -/
private theorem ts_muApply (e : Site l ≃ Site l) (η : ℝ) (K : Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℂ) : muApply l η (K.submatrix e e) f = muApply l η K (f ∘ e.symm) ∘ e := by
  funext x
  simp only [muApply, submatrix_apply, Function.comp_apply]
  congr 1
  rw [← Equiv.sum_comp e fun y => K (e x) y * f (e.symm y)]
  simp only [Equiv.symm_apply_apply]

/-- The `L^p(μ) → L^q(μ)` bound is invariant under relabelling. -/
private theorem ts_muBounded (e : Site l ≃ Site l) (η p q C : ℝ)
    (K : Matrix (Site l) (Site l) ℂ) :
    MuBounded l η p q C (K.submatrix e e) ↔ MuBounded l η p q C K := by
  have hf : ∀ f : Site l → ℂ, muNorm l η p (f ∘ e.symm) = muNorm l η p f := fun f =>
    ts_muNorm_comp e.symm η p f
  constructor
  · intro h f
    have := h (f ∘ e)
    rw [ts_muApply, ts_muNorm_comp, ts_muNorm_comp, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id] at this
    exact this
  · intro h f
    rw [ts_muApply, ts_muNorm_comp, ← hf]
    exact h _

end Relabel

/-! ### Translation covariance of the objects -/

section Shift

/-- The free kernel is invariant under translation. -/
private theorem ts_freeKernel (z : ℂ) (a x y : Site l) :
    freeKernel l z (x + a) (y + a) = freeKernel l z x y := by
  simp only [freeKernel, of_apply, add_sub_add_right_eq_sub]

omit [NeZero l] in
/-- The cyclic distance is invariant under translation. -/
private theorem ts_cyclicDist (c x y : ZMod l) : cyclicDist (x + c) (y + c) = cyclicDist x y := by
  simp only [cyclicDist, add_sub_add_right_eq_sub]

/-- The column profile is invariant under translation. -/
private theorem ts_colProfile (z : ℂ) (a o j : Site l) :
    colProfile l z (o + a) (j + a) = colProfile l z o j := by
  have h1 : ∀ x : Site l, (x + a).1 + (x + a).2 = (x.1 + x.2) + (a.1 + a.2) := fun x => by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  have h2 : ∀ x : Site l, (x + a).1 - (x + a).2 = (x.1 - x.2) + (a.1 - a.2) := fun x => by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  simp only [colProfile, crossWeight, h1, h2, ts_cyclicDist]

/-- The character is multiplicative in the site. -/
private theorem ts_phase_add (k x y : Site l) : phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- The character times its conjugate is one. -/
private theorem ts_phase_star (k x : Site l) : phase l k x * star (phase l k x) = 1 := by
  have hn : ‖phase l k x‖ = 1 := by simp [phase, ZMod.stdAddChar_apply]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- The projection `Π` of §13.5 is invariant under translation. -/
private theorem ts_highProj (z : ℂ) (Y : ℝ) (a : Site l) :
    (highProj l z Y).submatrix (Equiv.addRight a) (Equiv.addRight a) = highProj l z Y := by
  ext x y
  simp only [highProj, submatrix_apply, Equiv.coe_addRight, of_apply]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [ts_phase_add, ts_phase_add, star_mul', show ∀ p q r s : ℂ, p * q * (r * s) = p * r * (q * s)
    from fun _ _ _ _ => by ring, ts_phase_star, mul_one]

/-- The column tests (13.18) [cl:three] are invariant under translating the resolvent. -/
private theorem ts_colTests (z : ℂ) (G : Matrix (Site l) (Site l) ℂ) (Lb Hb Ub : ℝ) (a : Site l) :
    ColTests l z (G.submatrix (Equiv.addRight a) (Equiv.addRight a)) Lb Hb Ub ↔
      ColTests l z G Lb Hb Ub := by
  set e := Equiv.addRight a with he
  have hw : ∀ x, wCol l z (G.submatrix e e) x = wCol l z G (x + a) ∘ e := fun x => by
    funext j
    simp only [wCol, submatrix_apply, Function.comp_apply, he, Equiv.coe_addRight, ts_freeKernel]
  have hp : ∀ o x, (fun j => (colProfile l z o j : ℂ) * wCol l z (G.submatrix e e) x j) =
      (fun j => (colProfile l z (o + a) j : ℂ) * wCol l z G (x + a) j) ∘ e := fun o x => by
    funext j
    rw [hw]
    simp only [Function.comp_apply, he, Equiv.coe_addRight, ts_colProfile]
  have hk : ∀ o x, weightedKernel l (colProfile l z o) (colProfile l z x) (G.submatrix e e) =
      (weightedKernel l (colProfile l z (o + a)) (colProfile l z (x + a)) G).submatrix e e :=
    fun o x => by
      ext i j
      simp only [weightedKernel, of_apply, submatrix_apply, he, Equiv.coe_addRight, ts_colProfile]
  simp only [ColTests]
  simp only [hp, hk, ts_muNorm_comp, ts_muBounded]
  simp only [hw, ts_muNorm_comp]
  refine and_congr ⟨fun h x => ?_, fun h x => h (x + a)⟩ (and_congr
    ⟨fun h o x => ?_, fun h o x => h (o + a) (x + a)⟩
    ⟨fun h o x => ?_, fun h o x => h (o + a) (x + a)⟩)
  · simpa using h (x - a)
  · simpa using h (o - a) (x - a)
  · simpa using h (o - a) (x - a)

/-- `Z'_i` of §13.5 for the translated resolvent is `Z'_{i+a}`. -/
private theorem ts_projMass (z : ℂ) (Y βt : ℝ) (G : Matrix (Site l) (Site l) ℂ) (a i : Site l) :
    projMass l z Y βt (G.submatrix (Equiv.addRight a) (Equiv.addRight a)) i =
      projMass l z Y βt G (i + a) := by
  set e := Equiv.addRight a with he
  have hv : (fun j => ((Real.sqrt βt : ℝ) : ℂ) * G.submatrix e e j i) =
      (fun j => ((Real.sqrt βt : ℝ) : ℂ) * G j (i + a)) ∘ e := by
    funext j
    simp only [submatrix_apply, Function.comp_apply, he, Equiv.coe_addRight]
  unfold projMass
  rw [hv, ← ts_highProj z Y a, ← he, ts_mulVec, ts_highProj z Y a]
  exact Equiv.sum_comp e fun x => ‖(highProj l z Y *ᵥ
    fun j => ((Real.sqrt βt : ℝ) : ℂ) * G j (i + a)) x‖ ^ 2

/-- The data of §13 at the translated state and field are the relabelled data. -/
private theorem ts_clData (E γ Y : ℝ) (X : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (a : Site l) :
    clData E γ Y (fun y => X (y + a), s) (fun y => ν (y + a)) =
      ⟨(clData E γ Y (X, s) ν).m, (clData E γ Y (X, s) ν).β,
        (clData E γ Y (X, s) ν).G.submatrix (Equiv.addRight a) (Equiv.addRight a),
        (clData E γ Y (X, s) ν).ν ∘ Equiv.addRight a⟩ := by
  obtain ⟨-, -, hinv⟩ := fieldPencil_shift X E (remVar γ s) ν a
  simp only [clData, RespData.mk.injEq, true_and]
  refine ⟨?_, rfl⟩
  rw [hinv]
  rfl

/-- The physical data of a branch at the translated state and field are the relabelled data. -/
private theorem ts_branchData (𝔪 E γ : ℝ) (X : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ)
    (a : Site l) :
    branchData 𝔪 E γ (fun _ => fun y => ν (y + a)) (fun y => X (y + a), s) =
      ⟨(branchData 𝔪 E γ (fun _ => ν) (X, s)).m, (branchData 𝔪 E γ (fun _ => ν) (X, s)).β,
        (branchData 𝔪 E γ (fun _ => ν) (X, s)).G.submatrix (Equiv.addRight a) (Equiv.addRight a),
        (branchData 𝔪 E γ (fun _ => ν) (X, s)).ν ∘ Equiv.addRight a⟩ := by
  obtain ⟨-, -, hinv⟩ := fieldPencil_shift X E (remVar γ s) ν a
  simp only [branchData, RespData.mk.injEq, true_and]
  refine ⟨?_, rfl⟩
  rw [hinv]
  rfl

/-- A positive root is transported by translation. -/
private theorem ts_root_iff (Z : Site l → ℝ) (E β : ℝ) (μ : Site l → ℂ) (a : Site l) :
    IsPositiveRoot (respHam fun y => Z (y + a)) E β (fun y => μ (y + a)) ↔
      IsPositiveRoot (respHam Z) E β μ := by
  obtain ⟨-, hdet, hinv⟩ := fieldPencil_shift Z E β μ a
  simp only [IsPositiveRoot]
  rw [hdet, hinv]
  simp only [submatrix_apply]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact ⟨fun h x => by simpa using h (x - a), fun h x => h (x + a)⟩
  · exact ⟨fun h x => by simpa using h (x - a), fun h x => h (x + a)⟩

/-- The node conditions after (13.7) [cl:integrals] are invariant under translating the state
and the root. -/
private theorem ts_margin (E 𝔪 cg : ℝ) (m : ℂ) (X : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ)
    (a : Site l) :
    comparisonNode_margin E 𝔪 cg m (fun y => X (y + a), s) (fun y => ν (y + a)) ↔
      comparisonNode_margin E 𝔪 cg m (X, s) ν := by
  set e := Equiv.addRight a with he
  set d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), (0 : ℝ)) (fun _ => m) with hd0
  have h0 : d0 = ⟨d0.m, d0.β, d0.G.submatrix e e, d0.ν ∘ e⟩ :=
    ts_clData E (1 / 𝔪) m.im 0 0 (fun _ => m) a
  have hG0 : d0.G.submatrix e e = d0.G := (congrArg RespData.G h0).symm
  have hQ0 : refQ (analyticQ d0.G d0.β) s = (refQ (analyticQ d0.G d0.β) s).submatrix e e := by
    rw [← ts_refQ]
    congr 1
    conv_lhs => rw [← hG0]
    ext x y
    rfl
  have hL0 : refL d0.Lap (d0.β / d0.m) s = (refL d0.Lap (d0.β / d0.m) s).submatrix e e := by
    rw [← ts_refL, ← ts_Lap h0]
  set d := clData E (1 / 𝔪) m.im (X, s) ν with hd
  have hd' := ts_clData E (1 / 𝔪) m.im X s ν a
  rw [← hd, ← he] at hd'
  have hQ : analyticQ (clData E (1 / 𝔪) m.im (fun y => X (y + a), s) (fun y => ν (y + a))).G
      (clData E (1 / 𝔪) m.im (fun y => X (y + a), s) (fun y => ν (y + a))).β =
      (analyticQ d.G d.β).submatrix e e := by
    rw [hd']
    ext x y
    rfl
  have hν : (fun x => (clData E (1 / 𝔪) m.im (fun y => X (y + a), s)
      (fun y => ν (y + a))).ν x - m / (m.im : ℂ)) = (fun x => d.ν x - m / (m.im : ℂ)) ∘ e := by
    rw [hd']
    rfl
  simp only [comparisonNode_margin]
  rw [← hd0, ← hd, ts_root_iff, hν, ts_supNorm_comp, hQ, ts_Lap hd']
  conv_lhs => rw [hQ0, hL0]
  rw [← ts_sub, ts_opNormLe, ← ts_smul, ← ts_smul, ts_loewner, ts_loewner]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The continued solution on the shifted sample: success and value. -/
private theorem ts_rootPath (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (a : Site l)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    (rootPath E γ ρ m g (siteShift a ω) k).isSome = (rootPath E γ ρ m g ω k).isSome ∧
      (rootPath E γ ρ m g (siteShift a ω) k).getD 0 =
        fun y => (rootPath E γ ρ m g ω k).getD 0 (y + a) := by
  rw [rootPath_siteShift]
  cases rootPath E γ ρ m g ω k with
  | none => exact ⟨rfl, rfl⟩
  | some ν => exact ⟨rfl, rfl⟩

/-- The physical data at node `k` on the shifted sample are the relabelled data. -/
private theorem ts_typData (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (a : Site l)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    typData E 𝔪 ρ m g (siteShift a ω) k =
      ⟨(typData E 𝔪 ρ m g ω k).m, (typData E 𝔪 ρ m g ω k).β,
        (typData E 𝔪 ρ m g ω k).G.submatrix (Equiv.addRight a) (Equiv.addRight a),
        (typData E 𝔪 ρ m g ω k).ν ∘ Equiv.addRight a⟩ := by
  unfold typData
  rw [(ts_rootPath E (1 / 𝔪) ρ m g a ω k).2, gridX_siteShift]
  exact ts_branchData 𝔪 E (1 / 𝔪) _ _ _ a

end Shift

/-! ### Symmetry of the physical data -/

section Symm

/-- The hopping matrix is symmetric. -/
private theorem ts_hopping_transpose : (hopping l)ᵀ = hopping l := by
  ext x y
  simp only [transpose_apply, hopping, of_apply]
  have h1 : ∀ c : Site l, (x = y + c ↔ y = x - c) := fun c =>
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h2 : ∀ c : Site l, (x = y - c ↔ y = x + c) := fun c =>
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [h1, h2]
  ring

/-- The pencil of (4.2) is symmetric. -/
private theorem ts_pencil_transpose (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    (fieldPencil (respHam Z) E β ν)ᵀ = fieldPencil (respHam Z) E β ν := by
  simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul, transpose_one,
    diagonal_transpose, ts_hopping_transpose]

/-- `S = (I − Q)⁻¹` is symmetric for a symmetric resolvent. -/
private theorem ts_physS_transpose {d : RespData l} (hG : d.Gᵀ = d.G) :
    (physS d)ᵀ = physS d := by
  have hQ : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
    ext x y
    simp only [transpose_apply, analyticQ, of_apply]
    rw [← transpose_apply d.G x y, hG]
  rw [physS, transpose_nonsing_inv, transpose_sub, transpose_one, hQ]

/-- `𝒵` of (13.21) [cl:physical] is symmetric for a symmetric resolvent. -/
private theorem ts_physZ_transpose {d : RespData l} (hG : d.Gᵀ = d.G) (Y : ℝ) :
    (physZ d Y)ᵀ = physZ d Y := by
  rw [physZ, physZ0, transpose_add, transpose_smul, transpose_hadamard, transpose_sub,
    transpose_one, transpose_mul, ts_physS_transpose hG, hG, diagonal_transpose]

end Symm

/-! ### The common stop: structure -/

section Structure

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- Translation invariance of the tests of (13.24) (§13.6): on the shifted sample
the node tests and the state tests hold at node `k` exactly when they hold on the sample,
and the two sums of (13.7) are unchanged. -/
theorem typTests_shift (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (Lb Hb Ub νb Zb : ℝ)
    (a : Site l) (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    (typNode E 𝔪 cg ρ m g Lb Hb Ub (siteShift a ω) k ↔ typNode E 𝔪 cg ρ m g Lb Hb Ub ω k) ∧
      (typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb (siteShift a ω) k ↔
        typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω k) ∧
      comparisonInts E (1 / 𝔪) ρ m g (siteShift a ω) k = comparisonInts E (1 / 𝔪) ρ m g ω k :=
  by
  set r := (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 with hr
  have hX := gridX_siteShift (Ωs := Ωs) g (1 / 𝔪) k a ω
  obtain ⟨hS, hV⟩ := ts_rootPath E (1 / 𝔪) ρ m g a ω k
  have hD := ts_typData E 𝔪 ρ m g a ω k
  have hnode : typNode E 𝔪 cg ρ m g Lb Hb Ub (siteShift a ω) k ↔
      typNode E 𝔪 cg ρ m g Lb Hb Ub ω k := by
    unfold typNode comparisonStep_good
    rw [hS, hV, hX, ts_margin, hD, ts_colTests]
  have hsup : supNorm (fun x => (rootPath E (1 / 𝔪) ρ m g (siteShift a ω) k).getD 0 x - m) =
      supNorm (fun x => r x - m) := by
    rw [hV]
    exact ts_supNorm_comp (Equiv.addRight a) fun x => r x - m
  refine ⟨hnode, ?_, ?_⟩
  · unfold typTests
    rw [hnode, hsup]
    simp only [hD, ts_projMass]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun h i => by simpa using h (i - a), fun h i => h (i + a)⟩)
  · have hj : ∀ j, clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j (siteShift a ω), gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g (siteShift a ω) j).getD 0) =
        ⟨(clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m,
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).β,
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).G.submatrix (Equiv.addRight a)
            (Equiv.addRight a),
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).ν ∘ Equiv.addRight a⟩ := fun j => by
      rw [gridX_siteShift, (ts_rootPath E (1 / 𝔪) ρ m g a ω j).2]
      exact ts_clData _ _ _ _ _ _ a
    simp only [comparisonInts, Prod.mk.injEq]
    refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_⟩
    · rw [ts_J0 (hj j), ts_m (hj j), ts_v (hj j), ts_supNorm_comp]
    · rw [ts_J0 (hj j), ts_m (hj j)]

/-- Translation covariance and symmetry of the drift `D₁` of (13.25): on
the shifted sample `D₁` is the translated matrix, and `D₁` is complex symmetric. -/
theorem typDrift_shift (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (a : Site l)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    typDrift E 𝔪 ρ m g (siteShift a ω) k = (typDrift E 𝔪 ρ m g ω k).submatrix (· + a) (· + a) ∧
      (typDrift E 𝔪 ρ m g ω k)ᵀ = typDrift E 𝔪 ρ m g ω k :=
  by
  refine ⟨?_, ?_⟩
  · have hD := ts_typData E 𝔪 ρ m g a ω k
    unfold typDrift
    rw [ts_physZ hD, hD]
    simp only [submatrix_mul_equiv]
    rfl
  · have hG : (typData E 𝔪 ρ m g ω k).Gᵀ = (typData E 𝔪 ρ m g ω k).G := by
      simp only [typData, branchData]
      rw [transpose_nonsing_inv, ts_pencil_transpose]
    unfold typDrift
    rw [transpose_smul, transpose_mul, transpose_mul, hG, ts_physZ_transpose hG, Matrix.mul_assoc]

/-- The common stop of (13.24) is invariant under translating the lattice. -/
theorem typStop_shift (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (T₀ Lb Hb Ub νb Zb dM bM : ℝ)
    (a : Site l) (ω : GridSpace (Site l) n Ωs) :
    typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM (siteShift a ω) =
      typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω :=
  by
  classical
  have hT : ∀ j, typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb (siteShift a ω) j ↔
      typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j := fun j =>
    (typTests_shift E 𝔪 cg ρ m g Lb Hb Ub νb Zb a ω j).2.1
  have hI : ∀ j, comparisonInts E (1 / 𝔪) ρ m g (siteShift a ω) j =
      comparisonInts E (1 / 𝔪) ρ m g ω j := fun j =>
    (typTests_shift E 𝔪 cg ρ m g Lb Hb Ub νb Zb a ω j).2.2
  have hTT : typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb (siteShift a ω) =
      typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω := by
    unfold typTestStop
    rw [Finset.filter_congr fun k _ => forall₂_congr fun j _ => hT j]
  unfold typStop
  rw [hTT]
  simp only [comparisonStop, hI]

/-- Before the common stop of (13.24): `τ₁ ≤ k_{T₀}`, the state tests hold at every
node `j < τ₁`, and for nonnegative tolerances both sums of (13.7) stay within
`d_M, b_M` at every node `k ≤ min(τ₁, n)`. -/
theorem typStop_prefix (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (T₀ Lb Hb Ub νb Zb dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) :
    typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω ≤ nodeT0 g T₀ ∧
      (∀ j < typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω,
        typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j) ∧
      (0 ≤ dM → 0 ≤ bM → ∀ k ≤ min (typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω) n,
        (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bM) :=
  by
  classical
  have hτ : typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω =
      min (min (typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω)
        (comparisonStop E (1 / 𝔪) ρ m g dM bM ω)) (nodeT0 g T₀) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hτ]
    exact min_le_right _ _
  · set S := (Finset.range (n + 1)).filter fun k =>
      ∀ j < k, typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j with hS
    have h0 : 0 ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
    have hT : typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω = k₁ := by
      unfold typTestStop
      exact he
    intro j hj
    rw [hτ, hT] at hj
    exact (Finset.mem_filter.1 hk₁).2 j (lt_of_lt_of_le hj ((min_le_left _ _).trans
      (min_le_left _ _)))
  · intro hdM hbM k hk
    refine comparisonStop_prefix E (1 / 𝔪) ρ m g hdM hbM ω k (hk.trans (min_le_min ?_ le_rfl))
    rw [hτ]
    exact (min_le_left _ _).trans (min_le_right _ _)

/-- The contact at the common stop of (13.24): if `τ₁ < k_{T₀}`, then a state test
fails at node `τ₁`, or one of the two sums of (13.7) over the nodes `j ≤ τ₁`
exceeds its tolerance. -/
theorem typStop_cases (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (T₀ Lb Hb Ub νb Zb dM bM : ℝ)
    (hdM : 0 ≤ dM) (hbM : 0 ≤ bM) (ω : GridSpace (Site l) n Ωs) :
    typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω < nodeT0 g T₀ →
      ¬ typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω (typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω) ∨
        ¬ ((comparisonInts E (1 / 𝔪) ρ m g ω
            (typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω + 1)).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω
            (typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω + 1)).2 ≤ bM) :=
  by
  classical
  intro hlt
  set T := typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω with hTdef
  set C := comparisonStop E (1 / 𝔪) ρ m g dM bM ω with hCdef
  have hτ : typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω = min (min T C) (nodeT0 g T₀) := rfl
  have hN : nodeT0 g T₀ ≤ n := by
    unfold nodeT0
    exact Finset.sup_le fun k hk =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
  have hlt' : min T C < nodeT0 g T₀ := by
    rw [hτ] at hlt
    exact (min_lt_iff.1 hlt).resolve_right (lt_irrefl _)
  have hτ' : typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω = min T C := by
    rw [hτ]
    exact min_eq_left hlt'.le
  have htests : ∀ j < min T C, typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j := by
    have h := (typStop_prefix E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω).2.1
    rwa [hτ'] at h
  rw [hτ']
  rcases le_total T C with hTC | hCT
  · left
    rw [min_eq_left hTC] at hlt' htests ⊢
    intro hT
    have hmem : T + 1 ∈ (Finset.range (n + 1)).filter fun k =>
        ∀ j < k, typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact htests j h
      · rw [h]
        exact hT
    have h : T + 1 ≤ T := Finset.le_sup (f := id) hmem
    omega
  · right
    rw [min_eq_right hCT] at hlt' ⊢
    rintro ⟨h1, h2⟩
    have hpre := comparisonStop_prefix E (1 / 𝔪) ρ m g hdM hbM ω
    have hmem : C + 1 ∈ (Finset.range (n + 1)).filter fun k => ∀ i ≤ k,
        (comparisonInts E (1 / 𝔪) ρ m g ω i).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω i).2 ≤ bM := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (C + 1) with h | h
      · exact hpre i (le_min (Nat.lt_succ_iff.1 h) (by omega))
      · obtain rfl : i = C + 1 := by omega
        exact ⟨h1, h2⟩
    have h : C + 1 ≤ C := Finset.le_sup (f := id) hmem
    omega

end Structure

/-! ### Measurability of the tests -/

section Measurable

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- Complex matrix inversion is Borel. -/
private theorem ts_meas_inv {α : Type*} {mα : MeasurableSpace α}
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

/-- The norm `‖f‖_{p,μ}` is continuous for `p > 0`. -/
private theorem ts_muNorm_continuous (η p : ℝ) (hp : 0 < p) :
    Continuous fun f : Site l → ℂ => muNorm l η p f := by
  unfold muNorm
  exact (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_apply x).norm.rpow_const fun _ => Or.inr hp.le)).rpow_const
    fun _ => Or.inr (one_div_nonneg.2 hp.le)

/-- The column tests (13.18) [cl:three] form a closed set of resolvents. -/
private theorem ts_colTests_closed (z : ℂ) (Lb Hb Ub : ℝ) :
    IsClosed {G : Matrix (Site l) (Site l) ℂ | ColTests l z G Lb Hb Ub} := by
  have hw : ∀ x, Continuous fun G : Matrix (Site l) (Site l) ℂ => wCol l z G x := fun x =>
    continuous_pi fun j => (continuous_id.matrix_elem j x).sub continuous_const
  have hp : ∀ o x, Continuous fun G : Matrix (Site l) (Site l) ℂ =>
      fun j => (colProfile l z o j : ℂ) * wCol l z G x j := fun o x =>
    continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp (hw x))
  have hk : ∀ (o x : Site l) (f : Site l → ℂ), Continuous fun G : Matrix (Site l) (Site l) ℂ =>
      muApply l z.im (weightedKernel l (colProfile l z o) (colProfile l z x) G) f :=
    fun o x f => by
      simp only [weightedKernel]
      exact continuous_pi fun i => continuous_const.mul (continuous_finsetSum _ fun j _ =>
        ((continuous_const.mul (continuous_id.matrix_elem i j)).mul continuous_const).mul
          continuous_const)
  have h4 := ts_muNorm_continuous (l := l) z.im 4 (by norm_num)
  have h2 := ts_muNorm_continuous (l := l) z.im 2 (by norm_num)
  simp only [ColTests, MuBounded, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_le (h4.comp (hw x)) continuous_const).inter
    ((isClosed_iInter fun o => isClosed_iInter fun x => isClosed_le (h2.comp (hp o x))
      continuous_const).inter
    (isClosed_iInter fun o => isClosed_iInter fun x => isClosed_iInter fun f =>
      isClosed_le (h2.comp (hk o x f)) continuous_const))

/-- `Z'_i` of §13.5 is continuous in the resolvent. -/
private theorem ts_projMass_continuous (z : ℂ) (Y βt : ℝ) (i : Site l) :
    Continuous fun G : Matrix (Site l) (Site l) ℂ => projMass l z Y βt G i := by
  unfold projMass
  exact continuous_finsetSum _ fun x _ => ((continuous_apply x).comp
    (continuous_const.matrix_mulVec (continuous_pi fun j =>
      continuous_const.mul (continuous_id.matrix_elem j i)))).norm.pow 2

omit [NeZero l] in
/-- The native diagonal at node `k` is measurable for the past at `k`. -/
private theorem ts_gridX_measurable (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ k ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i h le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The resolvent `G̃` at node `k` is measurable for the past at `k`. -/
private theorem ts_G_measurable (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G := by
  have hX := ts_gridX_measurable (Ωs := Ωs) (l := l) g (1 / 𝔪) k
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k).2
  have hP : Continuous fun q : (Site l → ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1) E (remVar (1 / 𝔪) (gridTime g k)) q.2 := by
    simp only [fieldPencil, respHam]
    fun_prop
  have e : (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) =
      fun ω => (fieldPencil (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0))⁻¹ := by
    funext ω
    rfl
  rw [e]
  have hpair : Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs =>
      (gridX g (1 / 𝔪) k ω, (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) := hX.prodMk hν
  have h1 : Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs =>
      fieldPencil (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact Continuous.measurable2 (c := fun (Z : Site l → ℝ) (ν : Site l → ℂ) =>
      fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g k)) ν) hP hX hν
  exact ts_meas_inv h1

/-- The node tests and the state tests of (13.24) [cl:early] at node `k` are measurable for the
past at `k` once the good set at node `k` is. -/
private theorem ts_tests_measurable (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (Lb Hb Ub νb Zb : ℝ) (k : ℕ)
    (hgood : MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω k}) :
    MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
        typNode E 𝔪 cg ρ m g Lb Hb Ub ω k} ∧
      MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
        typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω k} := by
  have hG := ts_G_measurable (Ωs := Ωs) (l := l) E 𝔪 ρ m g k
  have hnode : MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
      typNode E 𝔪 cg ρ m g Lb Hb Ub ω k} :=
    hgood.inter (hG (ts_colTests_closed _ Lb Hb Ub).measurableSet)
  refine ⟨hnode, ?_⟩
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k).2
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hsup : Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs =>
      supNorm (fun x => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 x - m) :=
    Measurable.iSup fun x => (((measurable_pi_apply x).comp hν).sub_const m).norm
  have hZ : MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs | ∀ i,
      projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g k))
        (typData E 𝔪 ρ m g ω k).G i ≤ Zb} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((ts_projMass_continuous _ _ _ i).measurable.comp hG) measurable_const
  exact hnode.inter ((measurableSet_le hsup measurable_const).inter hZ)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The first failed state test is at most `j` exactly when `j ≥ n` or a state test fails at
some node `i ≤ j`. -/
private theorem ts_testStop_le_iff (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (Lb Hb Ub νb Zb : ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    typTestStop E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω ≤ j ↔
      n ≤ j ∨ ∃ i : Fin (j + 1), ¬ typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω i := by
  classical
  unfold typTestStop
  rw [Finset.sup_le_iff]
  constructor
  · intro h
    by_cases hn : n ≤ j
    · exact Or.inl hn
    · refine Or.inr ?_
      by_contra hall
      push Not at hall
      have hmem := h (j + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        fun i hi => hall ⟨i, hi⟩⟩)
      simp only [id] at hmem
      omega
  · rintro (hn | ⟨i, hi⟩) k hk
    · have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      simp only [id]
      omega
    · obtain ⟨-, hall⟩ := Finset.mem_filter.1 hk
      simp only [id]
      by_contra hkj
      exact hi (hall i (by have := i.isLt; omega))

end Measurable

/-- In the window, the node tests and the state tests at node `k` are decided by the past of
node `k`, and the common stop of (13.24) is a stopping index from node `0`. -/
theorem typStop_isStopIdx (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ T₀ Lb Hb Ub νb Zb dM bM : ℝ,
      (∀ k, MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
          typNode E 𝔪 cg ρ m g Lb Hb Ub ω k} ∧
        MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
          typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω k}) ∧
      IsStopIdx (ι := Site l) 0 (typStop (Ωs := Ωs) E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM) :=
  by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪₁, h⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨𝔪₁, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ρ T₀ Lb Hb Ub νb Zb dM bM
  have hgood : ∀ k, MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
      comparisonStep_good E 𝔪 cg ρ m g ω k} :=
    fun k => (h 𝔪 h𝔪 l hl hlC E hE m hm hgap n Ωs g hT k).1
  have htests := fun k => ts_tests_measurable E 𝔪 cg ρ m g Lb Hb Ub νb Zb k (hgood k)
  refine ⟨htests, fun j => ?_⟩
  rw [Nat.zero_add]
  have e : {ω : GridSpace (Site l) n Ωs | typStop E 𝔪 cg ρ m g T₀ Lb Hb Ub νb Zb dM bM ω ≤ j} =
      (({ω | n ≤ j} ∪ ⋃ i : Fin (j + 1), {ω | ¬ typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω i}) ∪
        {ω | comparisonStop E (1 / 𝔪) ρ m g dM bM ω ≤ j}) ∪ {ω | nodeT0 g T₀ ≤ j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, typStop, min_le_iff,
      ts_testStop_le_iff]
  rw [e]
  refine (((MeasurableSet.const _).union (MeasurableSet.iUnion fun i => ?_)).union ?_).union
    (MeasurableSet.const _)
  · exact gridPast_mono (Nat.lt_succ_iff.1 i.isLt) _ (htests i).2.compl
  · have := comparisonStop_isStopIdx (Ωs := Ωs) (l := l) E (1 / 𝔪) ρ m g dM bM j
    rwa [Nat.zero_add] at this

end Anderson2D.Evol
