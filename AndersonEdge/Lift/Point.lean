module

public import AndersonEdge.Lift.Close
public import AndersonEdge.Lift.Residual
public import AndersonEdge.Lift.Scale
public import AndersonEdge.Restart.Decay

/-!
# The deterministic setting after the comparison

§23.3 [sub:warm-lift-3]: one pair of endpoint potentials with the event (23.4) [eq:G43], a residual
and a positive root on the primed grid, and the trial point on the physical grid. The predicate
`LiftFor` records the order of choices of §23.3 and §23.4 [sub:warm-lift-4]: the accuracy `D` and
`b`, then `B`, then the order of a moment, then `u`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The constants fixed before `b` and `B` in §23.1 [sub:warm-lift-1]. -/
structure LiftPar where
  /-- The power `κ` of the bounds on the residual, on `1/(1 − ‖Q'‖)` and on the thresholds. -/
  κ : ℝ
  /-- The constant `C_*` of (23.1) [eq:localdiag]. -/
  Cq : ℝ
  /-- The constant in `log L ≤ C_lu`. -/
  Cl : ℝ
  /-- The lower bound of `Im m'₀`. -/
  ym : ℝ
  /-- The upper bound of `Im m'₀`. -/
  Yp : ℝ

/-- The ranges of the constants of §23.1 [sub:warm-lift-1]. -/
structure LiftPar.Ok (c : LiftPar) : Prop where
  /-- `κ ≥ 1`. -/
  power : 1 ≤ c.κ
  /-- `C_* ≥ 0`. -/
  diag : 0 ≤ c.Cq
  /-- `C_l > 0`. -/
  vol : 0 < c.Cl
  /-- `0 < y₋ ≤ Y_p`. -/
  center : 0 < c.ym ∧ c.ym ≤ c.Yp

/-- The data of §23.3 [sub:warm-lift-3] at one pair of endpoint potentials. -/
structure LiftData (l l' : ℕ) where
  /-- The size `u`. -/
  u : ℝ
  /-- The distance `d` of the physical energy `4 − d` to the edge. -/
  d : ℝ
  /-- The physical mesh. -/
  h : ℝ
  /-- The distance `d'` of (23.2) [eq:G41]. -/
  d' : ℝ
  /-- The primed mesh. -/
  h' : ℝ
  /-- The side `δ` of the squares. -/
  δ : ℝ
  /-- The tolerance of the map of the grids. -/
  η : ℝ
  /-- The map of the grids in one coordinate. -/
  a₀ : ZMod l → ZMod l'
  /-- The physical endpoint potential. -/
  X : Site l → ℝ
  /-- The primed endpoint potential. -/
  X' : Site l' → ℝ
  /-- The number of layers of signed blocks. -/
  nl : ℕ
  /-- The partitions of the layers. -/
  cg : Fin nl → CellGrid l'
  /-- The signed blocks `∑T'_I` of each layer. -/
  Bl : Fin nl → Matrix (Site l') (Site l') ℂ
  /-- The real diagonal `q'`. -/
  q : Site l' → ℝ
  /-- The bound of `‖Q'‖`. -/
  q₀ : ℝ
  /-- The primed root `ν'`. -/
  ν : Site l' → ℂ
  /-- The primed center `m'₀`. -/
  m : ℂ
  /-- The bound of `sup|ν' − m'₀|`. -/
  e : ℝ

/-- The time of the warm endpoint in the clock (15.4) [eq:dictionary] with size `u`:
`X + s_w = −2 log h + 60 log u`. -/
def liftTime (u h : ℝ) : ℝ := -(2 * Real.log h) + 60 * Real.log u

/-- `b_w = e^{−s_w}/u` of §23 [sec:warm-lift], in the normalization `h² = uγ`. -/
def liftBw (u : ℝ) : ℝ := Real.exp (-(60 * Real.log u)) / u

namespace LiftData

variable {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')

/-- The constant `c` of (23.2) [eq:G41]. -/
def c : ℝ := liftShift P.h P.h'

/-- The scalar `a_*` of §23.2 [sub:warm-lift-2]. -/
def aS : ℝ := liftScalar P.u P.d P.h P.c

/-- The primed base matrix `A' − T'`. -/
def base' : Matrix (Site l') (Site l') ℂ := Anderson2D.hopping l' - residSum P.Bl P.q

/-- The physical residual `T_*` of (23.3) [eq:G42]. -/
def resid : Matrix (Site l) (Site l) ℂ :=
  residSum (fun j => liftMat P.a₀ (P.Bl j)) (liftDiag P.a₀ P.q)

/-- The physical base matrix `A − T_*`. -/
def base : Matrix (Site l) (Site l) ℂ := Anderson2D.hopping l - P.resid

/-- The kernel `F` of §23.4 [sub:warm-lift-4], at the height `H = u⁷`. -/
def F : Matrix (Site l) (Site l) ℂ := unitG 4 (stdHt P.h (P.u ^ 7) P.aS) P.X

/-- The kernel `F'` of §23.4 [sub:warm-lift-4], at the height `H = u⁷`. -/
def F' : Matrix (Site l') (Site l') ℂ := unitG 4 (stdHt P.h' (P.u ^ 7) (P.d' / P.h' ^ 2)) P.X'

/-- The trial field `ν⁰ = Pν' + c1` of §23.3 [sub:warm-lift-3]. -/
def ν₀ (x : Site l) : ℂ := P.ν (fibreSite P.a₀ x) + (P.c : ℂ)

/-- The change `V = −T_* + h²[iH − b_wPν']` before (23.11) [eq:G50]. -/
def V : Matrix (Site l) (Site l) ℂ :=
  -P.resid + diagonal fun x => ((P.h ^ 2 : ℝ) : ℂ) *
    (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν (fibreSite P.a₀ x))

/-- The change `V' = −T' + (h')²[iH − b_wν']` before (23.11) [eq:G50]. -/
def V' : Matrix (Site l') (Site l') ℂ :=
  -residSum P.Bl P.q + diagonal fun b => ((P.h' ^ 2 : ℝ) : ℂ) *
    (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν b)

/-- The pencil of the primed root. -/
def pen' : Matrix (Site l') (Site l') ℂ :=
  fieldPencil (respHam' P.base' P.X') (4 - P.d') (warmBeta P.u P.h') P.ν

/-- The physical pencil with the field `ν`. -/
def pen (ν : Site l → ℂ) : Matrix (Site l) (Site l) ℂ :=
  fieldPencil (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) ν

/-- The trial inverse `G⁰` of §23.3 [sub:warm-lift-3]. -/
def G₀ : Matrix (Site l) (Site l) ℂ := (P.pen P.ν₀)⁻¹

/-- The primed state at `s_w`, with size `u`. -/
def dat' : RespData l' := stateData' P.base' (4 - P.d') (1 / P.u) (P.X', liftTime P.u P.h')

/-- The physical state at `s_w`, with size `u`: the operator is exactly the native one minus the
lifted residual. -/
def dat : RespData l := stateData' P.base (4 - P.d) (1 / P.u) (P.X, liftTime P.u P.h)

/-- The two grids of §23.1 [sub:warm-lift-1] in the ranges used after the comparison; the direct
mesh `h = h'` is included. -/
structure Grid (c : LiftPar) (b B : ℝ) : Prop where
  /-- The physical grid. -/
  scale : RestartScale l P.u P.h 4
  /-- The primed grid. -/
  scale' : RestartScale l' P.u P.h' 4
  /-- `log L ≤ C_lu` on both grids. -/
  vol : Real.log l ≤ c.Cl * P.u ∧ Real.log l' ≤ c.Cl * P.u
  /-- The scaled side is above the diffusion length `u^{31}`. -/
  side : P.u ^ 40 ≤ P.h * l
  /-- The primed mesh. -/
  mesh : P.h' ≤ 2 * P.u ^ (-B)
  /-- The side of the squares. -/
  square : P.u ^ (-b) / 2 ≤ P.δ ∧ P.δ ≤ 2 * P.u ^ (-b)
  /-- The map of the grids. -/
  map : LiftMap P.h P.h' P.η P.a₀
  /-- The tolerance of the map. -/
  tol : P.η ≤ 8 * P.u ^ (-B)
  /-- `0 ≤ d ≤ h²` on both grids. -/
  energy : 0 ≤ P.d ∧ P.d ≤ P.h ^ 2 ∧ 0 ≤ P.d' ∧ P.d' ≤ P.h' ^ 2
  /-- `0 ≤ a_* ≤ 1` and `|c| ≤ u`. -/
  scalar : 0 ≤ P.aS ∧ P.aS ≤ 1 ∧ |P.c| ≤ P.u

/-- The two inputs of Lemma 21 [lem:warm-lift] on the primed grid: the residual, and the positive
root with a gap near the center. -/
structure Host (c : LiftPar) : Prop where
  /-- The signed blocks. -/
  layers : SignedLayers P.h' (P.u ^ c.κ) P.cg P.Bl
  /-- (23.1) [eq:localdiag]. -/
  diag : LocalDiag P.h' c.Cq P.q
  /-- The positive root. -/
  root : IsPositiveRoot (respHam' P.base' P.X') (4 - P.d') (warmBeta P.u P.h') P.ν
  /-- `‖Q'‖ ≤ q₀`. -/
  gap : OpNormLe (analyticQ P.pen'⁻¹ (warmBeta P.u P.h')) P.q₀
  /-- `0 ≤ q₀` and `1 − q₀ ≥ u^{−κ}`. -/
  gap_lt : 0 ≤ P.q₀ ∧ P.u ^ (-c.κ) ≤ 1 - P.q₀
  /-- The center. -/
  center : c.ym ≤ P.m.im ∧ P.m.im ≤ c.Yp ∧ ‖P.m‖ ≤ P.u
  /-- `sup|ν' − m'₀| ≤ e ≤ y₋/2`. -/
  near : 0 ≤ P.e ∧ P.e ≤ c.ym / 2 ∧ ∀ b, ‖P.ν b - P.m‖ ≤ P.e

/-- All hypotheses of §23.3 [sub:warm-lift-3]: the grids, the event (23.4) [eq:G43] at the height
`u⁷` and accuracy `u^{−D}`, and the primed inputs. -/
structure Ok (c : LiftPar) (b B D : ℝ) : Prop where
  /-- The grids. -/
  grid : P.Grid c b B
  /-- The event of the two potentials. -/
  close : LiftClose P.u P.h P.h' P.δ D (P.u ^ 7) P.c P.aS (P.d' / P.h' ^ 2) P.a₀ P.X P.X'
  /-- The primed inputs. -/
  host : P.Host c

/-- The incoming moments `J_0, J_{2k}` of the primed state are at most `u^κ`, §23.4
[sub:warm-lift-4]; this holds for fixed thresholds and large `u`. -/
def MomIn (c : LiftPar) (k : ℕ) : Prop := P.dat'.J 0 ≤ P.u ^ c.κ ∧ P.dat'.J (2 * k) ≤ P.u ^ c.κ

end LiftData

/-- The order of choices of §23.3 [sub:warm-lift-3] and §23.4 [sub:warm-lift-4]: `S j` holds at
every point for an accuracy `D` and every large `b`, every `B` large after `b`, then every order
`j`, and `u` large after all of them. A statement without an order ignores `j`. -/
def LiftFor (c : LiftPar)
    (S : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop) : Prop :=
  ∃ D b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∀ j : ℕ, ∃ u₀ : ℝ,
    ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l'), u₀ ≤ P.u → P.Ok c b B D → S j l l' P

/-- The event (23.4) [eq:G43] at accuracy `u^{−D}` implies it at any smaller exponent. -/
private lemma point_ok_mono {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B D D' : ℝ} (hD : D' ≤ D) (hu : 1 ≤ P.u) (h : P.Ok c b B D) : P.Ok c b B D' := by
  have hε : P.u ^ (-D) ≤ P.u ^ (-D') := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  exact ⟨h.grid, ⟨h.close.form, h.close.form', ⟨fun x => (h.close.entries.diag x).trans hε,
    fun x y => (h.close.entries.im x y).trans hε,
    fun x y hxy => (h.close.entries.off x y hxy).trans hε⟩⟩, h.host⟩

/-- The adjacency matrix plus a real symmetric residual is real symmetric. -/
private lemma point_base_sym {l : ℕ} [NeZero l] {nl : ℕ} {D : Fin nl → Matrix (Site l) (Site l) ℂ}
    (hD : ∀ j, RealSym (D j)) (q : Site l → ℝ) :
    RealSym (Anderson2D.hopping l - residSum D q) := by
  have hhop : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  have hdiag : (diagonal fun x => ((q x : ℝ) : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (q x))
  have hsum : (∑ j, D j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (hD j).1
  refine ⟨hopping_isHermitian.sub (hsum.add hdiag), fun x y => ?_⟩
  have h1 : ((diagonal fun x => ((q x : ℝ) : ℂ)) x y).im = 0 := by
    by_cases h : x = y
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have h2 : ((∑ j, D j) x y).im = 0 := by
    rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => (hD j).2 x y
  unfold residSum
  rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, hhop, h1, h2, add_zero,
    sub_zero]

/-- Two statements with the order of choices of §23.3 [sub:warm-lift-3] hold together. -/
theorem liftFor_and {c : LiftPar}
    {S₁ S₂ : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h₁ : LiftFor c S₁)
    (h₂ : LiftFor c S₂) : LiftFor c fun j l l' _ _ P => S₁ j l l' P ∧ S₂ j l l' P := by
  obtain ⟨D₁, b₁, h₁⟩ := h₁
  obtain ⟨D₂, b₂, h₂⟩ := h₂
  refine ⟨max D₁ D₂, max b₁ b₂, fun b hb => ?_⟩
  obtain ⟨B₁, h₁⟩ := h₁ b ((le_max_left _ _).trans hb)
  obtain ⟨B₂, h₂⟩ := h₂ b ((le_max_right _ _).trans hb)
  refine ⟨max B₁ B₂, fun B hB j => ?_⟩
  obtain ⟨u₁, h₁⟩ := h₁ B ((le_max_left _ _).trans hB) j
  obtain ⟨u₂, h₂⟩ := h₂ B ((le_max_right _ _).trans hB) j
  refine ⟨max (max u₁ u₂) 1, fun l l' _ _ P hu hP => ?_⟩
  have hu1 : 1 ≤ P.u := (le_max_right _ _).trans hu
  have hu12 := (le_max_left _ _).trans hu
  exact ⟨h₁ l l' P ((le_max_left _ _).trans hu12) (point_ok_mono (le_max_left _ _) hu1 hP),
    h₂ l l' P ((le_max_right _ _).trans hu12) (point_ok_mono (le_max_right _ _) hu1 hP)⟩

/-- The scales at `s_w`, §23.3 [sub:warm-lift-3]: `β_w = h²b_w` is the remaining variance at the
time `X + s_w` for `γ = 1/u`, and `hℓ = u^{31}`. -/
theorem point_scale {l : ℕ} [NeZero l] {u h : ℝ} (hu : 1 ≤ u) (hh : 0 < h) :
    warmBeta u h = h ^ 2 * liftBw u ∧ warmBeta u h = remVar (1 / u) (liftTime u h) ∧
      ∀ d : RespData l, d.m = u → d.β = warmBeta u h → h * ellOf d = u ^ 31 := by
  have hu0 : 0 < u := by linarith
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu0]
  have hβ : warmBeta u h = h ^ 2 * liftBw u := by
    unfold warmBeta liftBw
    ring
  refine ⟨hβ, ?_, fun d hm hd => ?_⟩
  · have e : -liftTime u h = Real.log h + Real.log h + -(60 * Real.log u) := by
      unfold liftTime
      ring
    unfold remVar warmBeta
    rw [e, Real.exp_add, Real.exp_add, Real.exp_log hh]
    ring
  · have hdh : d.h = (h / u ^ 31) ^ 2 := by
      unfold RespData.h
      rw [hd, hm]
      unfold warmBeta
      rw [hexp]
      field_simp
    unfold ellOf
    rw [hdh, Real.sqrt_sq (by positivity)]
    field_simp

/-- The two pencils of §23.3 [sub:warm-lift-3] are the modifications of the pencils of (23.4)
[eq:G43] by `V` and `V'`; the scalar `a_*` has absorbed the shift by `c`. -/
theorem point_pencil {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l') (hu : 0 < P.u)
    (hh : 0 < P.h) (hh' : 0 < P.h') :
    P.pen P.ν₀ = fieldPencil (respHam P.X) 4 1 (stdHt P.h (P.u ^ 7) P.aS) + P.V ∧
      P.pen' = fieldPencil (respHam P.X') 4 1 (stdHt P.h' (P.u ^ 7) (P.d' / P.h' ^ 2)) + P.V' := by
  have hβ : ∀ k : ℝ, warmBeta P.u k = k ^ 2 * liftBw P.u := fun k => by
    unfold warmBeta liftBw
    ring
  have haS : P.h ^ 2 * P.aS = P.d - P.h ^ 2 * liftBw P.u * P.c := by
    unfold LiftData.aS liftScalar liftBw
    field_simp
  have hd' : P.h' ^ 2 * (P.d' / P.h' ^ 2) = P.d' := by
    field_simp
  have haSC : (P.h : ℂ) ^ 2 * (P.aS : ℂ) =
      (P.d : ℂ) - (P.h : ℂ) ^ 2 * (liftBw P.u : ℂ) * (P.c : ℂ) := by
    exact_mod_cast haS
  have hdC : (P.h' : ℂ) ^ 2 * ((P.d' / P.h' ^ 2 : ℝ) : ℂ) = (P.d' : ℂ) := by
    exact_mod_cast hd'
  constructor
  · ext x y
    simp only [LiftData.pen, LiftData.base, LiftData.V, LiftData.ν₀, fieldPencil, respHam',
      respHam, stdHt, hβ, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, diagonal_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      push_cast
      linear_combination -haSC
    · simp only [ite_eq_right hxy]
      ring
  · ext x y
    simp only [LiftData.pen', LiftData.base', LiftData.V', fieldPencil, respHam', respHam, stdHt,
      hβ, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, diagonal_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      push_cast at hdC ⊢
      linear_combination -hdC
    · simp only [ite_eq_right hxy]
      ring

/-- `V' − PᵗVP` is diagonal with entries `((h')² − h²N_a)(iH − b_wν'_a)`, before (23.11)
[eq:G50]. -/
theorem point_diag {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')
    (ha : Function.Surjective P.a₀) :
    P.V' - (liftP P.a₀)ᵀ * P.V * liftP P.a₀ = diagonal fun b =>
      ((P.h' ^ 2 - P.h ^ 2 * fibreCard P.a₀ b : ℝ) : ℂ) *
        (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν b) := by
  obtain ⟨-, hPtP, hmat, hdg, -⟩ := lift_algebra ha
  have hres : (liftP P.a₀)ᵀ * P.resid * liftP P.a₀ = residSum P.Bl P.q := by
    unfold LiftData.resid residSum
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, hdg]
    simp only [hmat]
  have hcomm : ∀ f : Site l' → ℂ, diagonal (fun x => f (fibreSite P.a₀ x)) * liftP P.a₀ =
      liftP P.a₀ * diagonal f := fun f => by
    ext x b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [liftP, Matrix.of_apply]
    split_ifs with h
    · rw [h, mul_one, one_mul]
    · rw [mul_zero, zero_mul]
  have hfib : ∀ f : Site l' → ℂ,
      (liftP P.a₀)ᵀ * diagonal (fun x => f (fibreSite P.a₀ x)) * liftP P.a₀ =
        diagonal fun b => (fibreCard P.a₀ b : ℂ) * f b := fun f => by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hPtP, diagonal_mul_diagonal]
  unfold LiftData.V LiftData.V'
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, hres,
    hfib fun b => ((P.h ^ 2 : ℝ) : ℂ) *
      (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν b),
    add_sub_add_left_eq_sub, diagonal_sub]
  refine congrArg diagonal (funext fun b => ?_)
  push_cast
  ring

/-- The primed state is the state of the evolution at `s_w`: the root field of the domain is `ν'`,
so the primed data of §23.3 [sub:warm-lift-3] are those of the record. -/
theorem point_host {l l' : ℕ} [NeZero l] [NeZero l'] {c : LiftPar} (hc : c.Ok) {b B : ℝ}
    {P : LiftData l l'} (hu : 1 ≤ P.u) (hg : P.Grid c b B) (hP : P.Host c) :
    RealSym P.base' ∧ (P.X', liftTime P.u P.h') ∈ rootDomain' P.base' (4 - P.d') (1 / P.u) ∧
      P.dat'.ν = P.ν ∧ P.dat'.G = P.pen'⁻¹ ∧ P.dat'.m = P.u ∧
      P.dat'.β = warmBeta P.u P.h' := by
  have hreal : RealSym P.base' := point_base_sym hP.layers.real P.q
  have hu0 : 0 < P.u := by linarith
  have hrem : remVar (1 / P.u) (liftTime P.u P.h') = warmBeta P.u P.h' :=
    (point_scale (l := l') hu hg.scale'.mesh.1).2.1.symm
  have hq1 : P.q₀ < 1 := by
    have h1 := Real.rpow_pos_of_pos hu0 (-c.κ)
    have h2 := hP.gap_lt.2
    linarith
  have hgap : IsGappedRoot (respHam' P.base' P.X') (4 - P.d')
      (remVar (1 / P.u) (liftTime P.u P.h')) P.q₀ P.ν := by
    rw [hrem]
    exact ⟨hP.root, hP.gap_lt.1, hq1, hP.gap⟩
  obtain ⟨hmem, hfield⟩ := rootField_eq' (p := (P.X', liftTime P.u P.h')) hreal hgap
    (one_div_pos.2 hu0)
  refine ⟨hreal, hmem, hfield, ?_, one_div_one_div _, hrem⟩
  unfold LiftData.dat' stateData' stateG' LiftData.pen'
  simp only [hfield, hrem]

end AndersonEdge
