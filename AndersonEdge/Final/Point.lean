module

public import AndersonEdge.Final.Probe
public import AndersonEdge.Shift.ClockTools
public import AndersonEdge.Mesh.Inverse
public import AndersonEdge.Mesh.Tiles
public import AndersonEdge.Shift.TileForms
public import AndersonEdge.Well.Crude

/-!
# The point bound of the Gaussian inverse

§65.4 [ss:last-scale:4]: outside a probability `N^{-b}` the matrix `D` is invertible and every entry
of `(H - E)⁻¹` is at most `N^{4b}`, with a power that does not depend on the mesh exponent.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Sampling Packet

/-! ### The glued field -/

/-- The sites are the pairs of a tile and a position. -/
private theorem pnt_bijective (q m : ℕ) [NeZero q] [NeZero m] :
    Function.Bijective fun x : Site (100 * m * q) => (tileOf 100 q m x, tilePos 100 q m x) := by
  have hn : 0 < 100 * q := Nat.pos_of_neZero _
  have hM : 100 * m * q = m * (100 * q) := by ring
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have key : ∀ a b : ZMod (100 * m * q),
        ((a.val / (100 * q) : ℕ) : ZMod m) = (b.val / (100 * q) : ℕ) →
        Fin.ofNat (100 * q) a.val = Fin.ofNat (100 * q) b.val → a = b := by
      intro a b h1 h2
      have hlt : ∀ c : ZMod (100 * m * q), c.val / (100 * q) < m := fun c => by
        rw [Nat.div_lt_iff_lt_mul hn, ← hM]; exact ZMod.val_lt c
      have e1 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at e1
      have e2 := congrArg Fin.val h2
      rw [Fin.val_ofNat, Fin.val_ofNat] at e2
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod a.val (100 * q), ← Nat.div_add_mod b.val (100 * q), e1, e2]
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (key _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (key _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2))
  · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring

private theorem pnt_glue_measurable (q m : ℕ) [NeZero q] [NeZero m] :
    Measurable (gluePot 100 q m 1) :=
  Measurable.of_eval fun _ =>
    ((measurable_pi_apply _).comp (measurable_pi_apply _)).div_const _

/-- The tiles with independent standard Gaussian fields form the standard Gaussian field of the
torus, §65.4 [ss:last-scale:4]. -/
theorem gluePot_measurePreserving (q m : ℕ) [NeZero q] [NeZero m] :
    MeasurePreserving (gluePot 100 q m 1) (Measure.pi fun _ : Site m => tileGauss (100 * q))
      (noiseLaw (100 * m * q)) := by
  refine ⟨pnt_glue_measurable q m, ?_⟩
  unfold noiseLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (pnt_glue_measurable q m) (MeasurableSet.univ_pi hs)]
  let e := Equiv.ofBijective _ (pnt_bijective q m)
  have h1 : gluePot 100 q m 1 ⁻¹' Set.univ.pi s =
      Set.univ.pi fun t : Site m => Set.univ.pi fun p => s (e.symm (t, p)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h t p
      have h2 := h (e.symm (t, p))
      have h3 : (tileOf 100 q m (e.symm (t, p)), tilePos 100 q m (e.symm (t, p))) = (t, p) :=
        e.apply_symm_apply (t, p)
      have h4 : tileOf 100 q m (e.symm (t, p)) = t := congrArg Prod.fst h3
      have h5 : tilePos 100 q m (e.symm (t, p)) = p := congrArg Prod.snd h3
      rw [gluePot, Real.sqrt_one, div_one, h4, h5] at h2
      exact h2
    · intro h x
      have h2 := h (tileOf 100 q m x) (tilePos 100 q m x)
      rw [gluePot, Real.sqrt_one, div_one]
      have h3 : e.symm (tileOf 100 q m x, tilePos 100 q m x) = x := e.symm_apply_apply x
      rwa [h3] at h2
  have hsf : SigmaFinite (tileGauss (100 * q)) := by
    unfold tileGauss; infer_instance
  rw [h1, Measure.pi_pi]
  simp only [tileGauss, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv e.symm _ _ fun x => by rw [Prod.mk.eta]

private theorem pnt_glue_embedding (q m : ℕ) [NeZero q] [NeZero m] :
    MeasurableEmbedding (gluePot 100 q m 1) := by
  refine (pnt_glue_measurable q m).measurableEmbedding fun w w' h => ?_
  funext t p
  obtain ⟨x, hx⟩ := (pnt_bijective q m).surjective (t, p)
  have h1 := congrFun h x
  have h2 := congrArg Prod.fst hx
  have h3 := congrArg Prod.snd hx
  dsimp only at h2 h3
  rwa [gluePot, gluePot, Real.sqrt_one, div_one, div_one, h2, h3] at h1

/-! ### The moment of the inverse -/

/-- (8.11) [disp:proxy:11] for one mesh with a Gaussian field: the moment of order one half of the
Hilbert–Schmidt norm of `D⁻¹` on a torus of scaled side comparable to `R`. -/
theorem gauss_inverse_moment {A : ℝ} (hA : 16 ≤ A) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h : ℝ) (N : ℕ) [NeZero N], IsMesh A R h N → ∀ u : ℝ,
      ∫⁻ V, ENNReal.ofReal (hsOn (meshK h u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ))
        ∂noiseLaw N ≤ ENNReal.ofReal (C * R ^ (4 : ℕ) * (1 + |u|) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, H⟩ :=
    mesh_inverse_moment (A := A) (q := 1 / 2) (by linarith) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun R h N _ hM u => ?_⟩
  obtain ⟨n, k, S, c, c', tile, hS, hc, -, hT, hν⟩ := exists_refTiling hM.two_le N N
  have hT' : IsTiling A R S tile :=
    ⟨fun i j hij p hp q hq => (hT.diam i j hij p hp q hq).trans hA, fun p => (hT.count p).trans hA⟩
  have h1 := H R h N hM S c tile _ hS hc hT' hν u
  rwa [← (meshField_measurePreserving hS hc).lintegral_comp
    ((measurable_meshBlock h u Finset.univ Finset.univ).pow_const _).ennreal_ofReal]

/-! ### The form of `D` -/

private theorem pnt_energy {a : ℝ} (u : ℝ) :
    shiftedEdge a - a ^ 2 * u = meshEnergy a u := by
  unfold shiftedEdge edgeShift invDisorder meshEnergy
  rw [Real.log_inv, Real.log_pow, one_div a, Real.log_inv]
  have := Real.pi_ne_zero
  field_simp
  push_cast
  ring

private theorem pnt_field {a : ℝ} (ha : 0 < a) (v : ℝ) : v / Real.sqrt (a ^ 2)⁻¹ = a * v := by
  rw [Real.sqrt_inv, Real.sqrt_sq ha.le, div_inv_eq_mul, mul_comm]

private theorem pnt_grad {L : ℕ} [NeZero L] (f : Site L → ℝ) :
    latGrad f = 4 * (∑ x, f x ^ 2) -
      ∑ x, f x * (((Anderson2D.hopping L).map Complex.re).mulVec f) x := by
  have hs : ∀ (d : Site L) (φ : Site L → ℝ), ∑ x, φ (x + d) = ∑ x, φ x := fun d φ =>
    Equiv.sum_comp (Equiv.addRight d) φ
  have hhop : ∀ x, (((Anderson2D.hopping L).map Complex.re).mulVec f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
    intro x
    have e1 : ∀ y, ((Anderson2D.hopping L).map Complex.re) x y =
        (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
          (if y = x + (0, 1) then 1 else 0) + (if y = x - (0, 1) then 1 else 0) := by
      intro y
      simp only [Matrix.map_apply, Anderson2D.hopping, Matrix.of_apply]
      split_ifs <;> simp
    simp only [Matrix.mulVec, dotProduct, e1, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hd : ∀ d : Site L, ∑ x, (f (x + d) - f x) ^ 2 =
      2 * (∑ x, f x ^ 2) - (∑ x, f x * f (x + d)) - ∑ x, f x * f (x - d) := by
    intro d
    have e1 := hs d fun x => f x ^ 2
    have e2 : ∑ x, f x * f (x - d) = ∑ x, f x * f (x + d) := by
      rw [← hs d fun x => f x * f (x - d)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [add_sub_cancel_right]; ring
    have e3 : ∑ x, (f (x + d) - f x) ^ 2 =
        (∑ x, f (x + d) ^ 2) - 2 * (∑ x, f x * f (x + d)) + ∑ x, f x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e3, e2]; linarith
  simp only [hhop, mul_add, Finset.sum_add_distrib]
  rw [latGrad, Finset.sum_add_distrib, hd, hd]
  ring

private theorem pnt_form {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (u : ℝ) (V f : Site L → ℝ)
    {B : Matrix (Site L) (Site L) ℝ}
    (hBdef : B = meshEnergy a u • 1 - torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) :
    f ⬝ᵥ B.mulVec f = latGrad f + (edgeShift a - u) * latMass a f -
      latPair a f (fun x => V x / a * f x) := by
  have hE : meshEnergy a u = 4 + a ^ 2 * (edgeShift a - u) := by
    rw [← pnt_energy]; unfold shiftedEdge; ring
  have h1 : ∀ x, (torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹).mulVec f x =
      (((Anderson2D.hopping L).map Complex.re).mulVec f) x + a * V x * f x := by
    intro x
    rw [torusHam, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, pnt_field ha]
  subst hBdef
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Pi.sub_apply, Pi.smul_apply, h1, smul_eq_mul]
  rw [pnt_grad, latMass, latPair, hE]
  have h2 : ∑ x, f x * ((4 + a ^ 2 * (edgeShift a - u)) * f x -
      (((Anderson2D.hopping L).map Complex.re).mulVec f x + a * V x * f x)) =
      (4 + a ^ 2 * (edgeShift a - u)) * (∑ x, f x ^ 2) -
        (∑ x, f x * ((Anderson2D.hopping L).map Complex.re).mulVec f x) -
          ∑ x, a * V x * f x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 : a ^ 2 * ∑ x, f x * (V x / a * f x) = ∑ x, a * V x * f x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by field_simp
  rw [h2, h3]
  ring

/-- The argument of the scattering matrix is `-B` for the real matrix `B = E - H`. -/
private theorem pnt_scatArg {L : ℕ} [NeZero L] (a u : ℝ) (V : Site L → ℝ)
    {B : Matrix (Site L) (Site L) ℝ}
    (hBdef : B = meshEnergy a u • 1 - torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) :
    scatArg (torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹) 0 (meshEnergy a u) 0 =
      -(B.map fun t => (t : ℂ)) := by
  subst hBdef
  ext s t
  simp only [scatArg, Matrix.neg_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Pi.zero_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private theorem pnt_green {L : ℕ} [NeZero L] (a u : ℝ) (V : Site L → ℝ)
    {B : Matrix (Site L) (Site L) ℝ}
    (hBdef : B = meshEnergy a u • 1 - torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹)
    (hu : IsUnit B.det) (x y : Site L) :
    meshGreen a u V x y = -((B⁻¹ x y : ℝ) : ℂ) := by
  have h2 : (B⁻¹.map fun t => (t : ℂ)) * (B.map fun t => (t : ℂ)) = 1 := by
    have h3 := congrArg (Complex.ofRealHom.mapMatrix) (Matrix.nonsing_inv_mul _ hu)
    rw [map_mul, map_one] at h3
    exact h3
  rw [meshGreen, scatResolvent_eq, pnt_scatArg a u V hBdef]
  rw [Matrix.inv_eq_left_inv (B := -(B⁻¹.map fun t => (t : ℂ)))
    (by rw [neg_mul_neg, h2])]
  simp

private theorem pnt_unit {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (u : ℝ) (V : Site L → ℝ)
    {B : Matrix (Site L) (Site L) ℝ}
    (hBdef : B = meshEnergy a u • 1 - torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹)
    (hu : IsUnit (meshK a u V).det) : IsUnit B.det := by
  have h := (meshK_isUnit_iff ha u V).1 hu
  rw [pnt_scatArg a u V hBdef, Matrix.det_neg] at h
  have h2 := isUnit_of_mul_isUnit_right h
  have h3 : (B.map fun t => (t : ℂ)).det = ((B.det : ℝ) : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  rw [h3] at h2
  rw [isUnit_iff_ne_zero] at h2 ⊢
  exact_mod_cast h2

open scoped Matrix.Norms.L2Operator in
private theorem pnt_op_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ‖M‖ ≤ Real.sqrt (∑ x, ∑ y, M x y ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine le_trans (Real.sqrt_le_sqrt ?_) (Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) _).le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => M x y) fun y => v.ofLp y
  simp only [Real.norm_eq_abs, sq_abs]
  exact h2

/-! ### The entries on the good event -/

/-- On the event of the norm bound and of the form bound, every entry of `(H - E)⁻¹` is bounded,
§65.4 [ss:last-scale:4]. -/
private theorem pnt_entry {L : ℕ} [NeZero L] {a u κ Cf Cs Γ : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hqL : q ≤ L) (ha : 0 < a) (hqa : 1 ≤ a * q) (hκ : 1 ≤ κ) (hd : -κ ^ 2 ≤ edgeShift a - u)
    (hCf : 0 ≤ Cf) (hCs : 0 < Cs) {V : Site L → ℝ}
    (hsup : ∀ (N : ℕ) [NeZero N] (m : ℕ) (h : ℝ), 1 ≤ m → m ≤ N → 0 < h →
      ∀ (f : Site N → ℝ) (x : Site N),
        f x ^ 2 ≤ Cs * (1 + Real.log m) * (latGrad f + ((h * m) ^ 2)⁻¹ * latMass h f))
    (hu : IsUnit (meshK a u V).det) (hΓ : hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ ≤ Γ)
    (hform : FormGood a 1 κ Cf ∅ V) (x y : Site L) :
    ‖meshGreen a u V x y‖ ≤
      4 * (1 + (4 * Cf + 2) * κ ^ 2 * Γ) * (Cs * (1 + Real.log q)) := by
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Site L) (Site L) ℝ,
      B = meshEnergy a u • 1 - torusHam L fun x => V x / Real.sqrt (a ^ 2)⁻¹ := ⟨_, rfl⟩
  have hB := pnt_unit ha u V hBdef hu
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hsym : B.transpose = B := by
    rw [hBdef, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      torusHam_transpose]
  have hent : ∀ s t, ‖(meshK a u V)⁻¹ s t‖ = a ^ 2 * |B⁻¹ s t| := by
    intro s t
    rw [meshK_inv ha, Matrix.smul_apply, norm_smul, pnt_green a u V hBdef hB, norm_neg, norm_neg,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hΓ' : a ^ 2 * Real.sqrt (∑ s, ∑ t, B⁻¹ s t ^ 2) ≤ Γ := by
    refine le_trans (le_of_eq ?_) hΓ
    rw [hsOn]
    simp only [hent, mul_pow, sq_abs, ← Finset.mul_sum]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  set T := Real.sqrt (Cs * (1 + Real.log q)) with hT
  have hTT : T * T = Cs * (1 + Real.log q) := Real.mul_self_sqrt (by positivity)
  have hpt : ∀ (z : Site L) (g : Site L → ℝ),
      |g ⬝ᵥ Pi.single z (1 : ℝ)| ≤ T * Real.sqrt (latH1 a g) := by
    intro z g
    rw [dotProduct_single, mul_one, hT, ← Real.sqrt_mul (by positivity)]
    refine Real.abs_le_sqrt ((hsup L q a hq hqL ha g z).trans ?_)
    have hM : 0 ≤ latMass a g := by unfold latMass; positivity
    have h1 : ((a * q) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hqa)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold latH1
    nlinarith
  have hβ : 0 ≤ (4 * Cf + 2) * κ ^ 2 := by positivity
  have key := inverse_dual (h := a) (β := (4 * Cf + 2) * κ ^ 2) (Γ := Γ) (T := T) (T' := T) ha hβ
    hsym hB ((mul_le_mul_of_nonneg_left (pnt_op_le _) (by positivity)).trans hΓ')
    (fun f => (form_coercive hform hκ hd le_rfl f).trans_eq (by rw [pnt_form ha u V f hBdef]; ring))
    (hpt x) (hpt y)
  rw [hTT] at key
  rw [pnt_green a u V hBdef hB, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rwa [Matrix.mulVec_single_one, single_dotProduct, one_mul] at key

/-! ### The numbers -/

/-- The failure of the norm bound: the power `4 - 3b/2` against `-b`. -/
private theorem pnt_row_norm {b N Ci v : ℝ} (hb : 10 ≤ b) (hN : 1 ≤ N) (h1 : 4 * Ci * v ≤ N)
    (hv : 0 ≤ v) (hCi : 0 < Ci) :
    Ci * N ^ (4 : ℕ) * v / N ^ (3 * b / 2) ≤ N ^ (-b) / 2 := by
  have hN0 : 0 < N := by linarith
  have hsplit : N ^ (3 * b / 2) = N ^ b * N ^ (b / 2) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have h5' : N ^ (5 : ℕ) ≤ N ^ (b / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  have hNb : 0 < N ^ b := by positivity
  rw [hsplit, Real.rpow_neg hN0.le, div_le_iff₀ (by positivity)]
  have e : (N ^ b)⁻¹ / 2 * (N ^ b * N ^ (b / 2)) = N ^ (b / 2) / 2 := by field_simp
  rw [e]
  have : 4 * (Ci * N ^ (4 : ℕ) * v) ≤ N ^ (5 : ℕ) := by
    calc _ = 4 * Ci * v * N ^ (4 : ℕ) := by ring
      _ ≤ N * N ^ (4 : ℕ) := by gcongr
      _ = _ := by ring
  have : 0 ≤ Ci * N ^ (4 : ℕ) * v := by positivity
  linarith

/-- The failure of the form bound at the tail `(b + 3) log N`: the power `-b - 1`. -/
private theorem pnt_row_form {b N Cf : ℝ} (hN : 1 ≤ N) (h2 : 4 * Cf ≤ N) :
    Cf * N ^ (2 : ℕ) * Real.exp (-((b + 3) * Real.log N)) ≤ N ^ (-b) / 2 := by
  have hN0 : 0 < N := by linarith
  have hNb : 0 < N ^ b := by positivity
  have e : Real.exp (-((b + 3) * Real.log N)) = (N ^ b)⁻¹ * (N ^ (3 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hN0.le, ← Real.rpow_neg hN0.le,
      ← Real.rpow_add hN0, Real.rpow_def_of_pos hN0]
    congr 1; push_cast; ring
  rw [e, Real.rpow_neg hN0.le]
  calc Cf * N ^ (2 : ℕ) * ((N ^ b)⁻¹ * (N ^ (3 : ℕ))⁻¹) = Cf / N * (N ^ b)⁻¹ := by field_simp
    _ ≤ 1 / 4 * (N ^ b)⁻¹ := by
        have h7 : Cf / N ≤ 1 / 4 := by rw [div_le_iff₀ hN0]; linarith
        exact mul_le_mul_of_nonneg_right h7 (by positivity)
    _ ≤ _ := by
        have : 0 < (N ^ b)⁻¹ := by positivity
        linarith

/-- The entry bound: the power `3b + 7` against `4b`. -/
private theorem pnt_row_entry {b N Cf Cs x l : ℝ} (hb : 10 ≤ b) (hN : 1 ≤ N)
    (h3 : 4 * Cf + 3 ≤ N) (h4 : 4 * Cs ≤ N) (h5 : x ≤ N ^ 2) (hx : 0 ≤ x) (h6 : 1 + l ≤ N)
    (hCf : 0 ≤ Cf) (hCs : 0 < Cs) (hl : 0 ≤ l) :
    4 * (1 + (4 * Cf + 2) * x ^ 2 * N ^ (3 * b)) * (Cs * (1 + l)) ≤ N ^ (4 * b) := by
  have hN0 : 0 < N := by linarith
  have e3 : 1 ≤ N ^ (3 * b) := Real.one_le_rpow hN (by linarith)
  have e4 : 1 + (4 * Cf + 2) * x ^ 2 * N ^ (3 * b) ≤ N ^ (5 : ℕ) * N ^ (3 * b) := by
    have f1 : x ^ 2 ≤ N ^ (4 : ℕ) := by
      calc x ^ 2 ≤ (N ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    have f2 : (1 : ℝ) ≤ N ^ (4 : ℕ) := one_le_pow₀ hN
    calc _ ≤ N ^ (4 : ℕ) * N ^ (3 * b) + (4 * Cf + 2) * N ^ (4 : ℕ) * N ^ (3 * b) := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le f2 e3
      _ = (4 * Cf + 3) * N ^ (4 : ℕ) * N ^ (3 * b) := by ring
      _ ≤ N * N ^ (4 : ℕ) * N ^ (3 * b) := by gcongr
      _ = _ := by ring
  calc _ ≤ 4 * (N ^ (5 : ℕ) * N ^ (3 * b)) * (Cs * N) := by gcongr
    _ = 4 * Cs * N ^ (6 : ℕ) * N ^ (3 * b) := by ring
    _ ≤ N * N ^ (6 : ℕ) * N ^ (3 * b) := by gcongr
    _ = N ^ (7 : ℕ) * N ^ (3 * b) := by ring
    _ ≤ N ^ b * N ^ (3 * b) := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

/-- The side of the unit cell, `q = ⌈1/a⌉`: `1 ≤ q a ≤ 2` and `log q ≤ (A + 1) κ`, §65.4
[ss:last-scale:4]. -/
private theorem pnt_cell {A κ a : ℝ} {q : ℕ} (hκ : 1 ≤ κ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlog : Real.log (1 / a) ≤ A * κ) (hq : q = ⌈1 / a⌉₊) (hq0' : 0 < q) :
    1 ≤ (q : ℝ) * a ∧ (q : ℝ) * a ≤ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ (A + 1) * κ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0'
  have hqn : 1 ≤ q := hq0'
  have hq1 : 1 / a ≤ q := hq ▸ Nat.le_ceil _
  have hq2 : (q : ℝ) < 1 / a + 1 := hq ▸ Nat.ceil_lt_add_one (by positivity)
  have hqa1 : 1 ≤ (q : ℝ) * a := by rwa [div_le_iff₀ ha] at hq1
  have hqa2 : (q : ℝ) * a ≤ 2 := by
    calc _ ≤ (1 / a + 1) * a := by gcongr
      _ = 1 + a := by field_simp
      _ ≤ 2 := by linarith
  refine ⟨hqa1, hqa2, Real.log_nonneg (by exact_mod_cast hqn), ?_⟩
  rw [Real.log_le_iff_le_exp hq0]
  have h1 : 1 / a ≤ Real.exp (A * κ) := by
    rwa [← Real.log_le_iff_le_exp (by positivity)]
  have ha1' : 1 ≤ 1 / a := by rwa [one_le_div ha]
  have h2 : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
  rw [add_mul, one_mul, Real.exp_add]
  have h3 : (q : ℝ) ≤ Real.exp (A * κ) * 2 := by linarith
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

/-- The side `N` at a large level: `κ + 1 ≤ N`, `e^κ ≤ N` and `κ ≤ log N ≤ (C + 1) κ`, §65.4
[ss:last-scale:4]. -/
private theorem pnt_side {C κ N : ℝ} (hC : 1 ≤ C) (k1 : 100 ≤ κ)
    (hNe0 : Real.exp (C * κ) ≤ N) (hN2 : 100 ≤ C * κ → N ≤ 2 * Real.exp (C * κ)) :
    κ + 1 ≤ N ∧ Real.exp κ ≤ N ∧ κ ≤ Real.log N ∧ Real.log N ≤ (C + 1) * κ := by
  have hCκ : κ ≤ C * κ := le_mul_of_one_le_left (by linarith) hC
  have hNe : κ + 1 ≤ N := by
    linarith [Real.add_one_le_exp (C * κ)]
  have hN0 : 0 < N := by linarith
  have hNe2 : N ≤ Real.exp ((C + 1) * κ) := by
    have h1 : N ≤ Real.exp (C * κ) * 2 := by linarith [hN2 (by linarith)]
    have h2 : (2 : ℝ) ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    rw [add_mul, one_mul, Real.exp_add]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hk : Real.exp κ ≤ N := (Real.exp_le_exp.2 hCκ).trans hNe0
  exact ⟨hNe, hk, (Real.le_log_iff_exp_le hN0).2 hk, (Real.log_le_iff_le_exp hN0).2 hNe2⟩

/-- The square of a level above 100 is below its exponential. -/
private theorem pnt_exp {κ : ℝ} (hκ : 100 ≤ κ) : 1 + κ * κ ≤ Real.exp κ := by
  have h3 := Real.sum_le_exp_of_nonneg (show 0 ≤ κ by linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
  norm_num [Nat.factorial] at h3
  nlinarith [sq_nonneg κ]

/-- The sizes at a large level `κ`: the ranges of the size `x` of the form bound and of the three
power bounds, §65.4 [ss:last-scale:4]. -/
private theorem pnt_scales {b A C Ci Cf Cs κ a u N l : ℝ} (hb : 10 ≤ b) (hA : 1 ≤ A)
    (hCi : 0 < Ci) (hCf : 0 < Cf) (hCs : 0 < Cs) (k1 : 100 ≤ κ)
    (k2 : 16 * Ci ^ 2 * (A + 1) ≤ κ) (k3 : 2 * (A + 1) + (b + 3) * (C + 1) ≤ κ)
    (k4 : 4 * Cf + 3 ≤ κ) (k5 : 4 * Cs ≤ κ) (k6 : A + 1 ≤ κ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : |u| ≤ A * κ) (hNe : κ + 1 ≤ N) (hkN : Real.exp κ ≤ N) (hlN' : κ ≤ Real.log N)
    (hlN : Real.log N ≤ (C + 1) * κ) (hl0 : 0 ≤ l) (hl : l ≤ (A + 1) * κ) :
    let x : ℝ := 1 + l + (b + 3) * Real.log N
    1 ≤ (b + 3) * Real.log N ∧ 1 ≤ x ∧ -x ^ 2 ≤ edgeShift a - u ∧
      Ci * N ^ (4 : ℕ) * (1 + |u|) ^ (1 / 2 : ℝ) / N ^ (3 * b / 2) ≤ N ^ (-b) / 2 ∧
      Cf * N ^ (2 : ℕ) * Real.exp (-((b + 3) * Real.log N)) ≤ N ^ (-b) / 2 ∧
      4 * (1 + (4 * Cf + 2) * x ^ 2 * N ^ (3 * b)) * (Cs * (1 + l)) ≤ N ^ (4 * b) := by
  intro x
  have hx : x = 1 + l + (b + 3) * Real.log N := rfl
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hp1 : 13 * κ ≤ (b + 3) * Real.log N :=
    mul_le_mul (by linarith) hlN' (by linarith) (by linarith)
  have hx1 : κ ≤ x := by linarith
  have hxQ : x ≤ (2 * (A + 1) + (b + 3) * (C + 1)) * κ := by
    have h1 : (b + 3) * Real.log N ≤ (b + 3) * ((C + 1) * κ) :=
      mul_le_mul_of_nonneg_left hlN (by linarith)
    have h2 : 1 ≤ (A + 1) * κ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h3 : (2 * (A + 1) + (b + 3) * (C + 1)) * κ =
        (A + 1) * κ + (A + 1) * κ + (b + 3) * ((C + 1) * κ) := by ring
    linarith
  have hκN : κ * κ ≤ N ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) hN0.le
  have hxN : x ≤ N ^ 2 := hxQ.trans ((mul_le_mul_of_nonneg_right k3 (by linarith)).trans hκN)
  have hedge : 0 ≤ edgeShift a := by
    unfold edgeShift invDisorder
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ ha.le ha1)
  have hd : -x ^ 2 ≤ edgeShift a - u := by
    have h1 : u ≤ A * κ := (le_abs_self u).trans hu
    have h2 : A * κ ≤ x ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith) hx1 (by linarith) (by linarith)
    linarith
  have hv0 : 0 ≤ (1 + |u|) ^ (1 / 2 : ℝ) := by positivity
  have hvN : 4 * Ci * (1 + |u|) ^ (1 / 2 : ℝ) ≤ N := by
    refine (abs_le_of_sq_le_sq' ?_ hN0.le).2
    have h1 : ((1 + |u|) ^ (1 / 2 : ℝ)) ^ 2 = 1 + |u| := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    rw [mul_pow, h1]
    have h2 : 1 + |u| ≤ (A + 1) * κ := by
      rw [add_mul, one_mul]; linarith
    calc (4 * Ci) ^ 2 * (1 + |u|) ≤ (4 * Ci) ^ 2 * ((A + 1) * κ) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 16 * Ci ^ 2 * (A + 1) * κ := by ring
      _ ≤ κ * κ := mul_le_mul_of_nonneg_right k2 (by linarith)
      _ ≤ _ := hκN
  have hlq2 : 1 + l ≤ N := by
    have h1 : (A + 1) * κ ≤ κ * κ := mul_le_mul_of_nonneg_right k6 (by linarith)
    have h2 := pnt_exp k1
    linarith
  exact ⟨by linarith, by linarith, hd, pnt_row_norm hb hN1 hvN hv0 hCi,
    pnt_row_form hN1 (by linarith),
    pnt_row_entry hb hN1 (by linarith) (by linarith) hxN (by linarith) hlq2 hCf.le hCs hl0⟩

/-! ### The three exceptional sets -/

/-- `D` is almost surely invertible. -/
private theorem pnt_null {L : ℕ} [NeZero L] {a : ℝ} (ha : 0 < a) (u : ℝ) :
    noiseLaw L {V | ¬ IsUnit (meshK a u V).det} = 0 := by
  have h1 := torusK_ae_isUnit (l := L) 1 (shiftedEdge a - a ^ 2 * u) ha.ne'
    (inv_ne_zero (pow_ne_zero 2 ha.ne'))
  exact ae_iff.1 (h1.mono fun V hV => hV.1)

/-- Markov's inequality for the moment of order one half of the norm of `D⁻¹`. -/
private theorem pnt_norm_tail {L : ℕ} [NeZero L] {a u b N M : ℝ} (hN0 : 0 < N)
    (hinv : ∫⁻ V, ENNReal.ofReal (hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ))
        ∂noiseLaw L ≤ ENNReal.ofReal M)
    (r1 : M / N ^ (3 * b / 2) ≤ N ^ (-b) / 2) :
    noiseLaw L {V | N ^ (3 * b) < hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ} ≤
      ENNReal.ofReal (N ^ (-b) / 2) := by
  have h1 : {V : Site L → ℝ | N ^ (3 * b) < hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ} ⊆
      {V | ENNReal.ofReal (N ^ (3 * b / 2)) ≤
        ENNReal.ofReal (hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ ^ (1 / 2 : ℝ))} := by
    intro V hV
    refine ENNReal.ofReal_le_ofReal ?_
    calc N ^ (3 * b / 2) = (N ^ (3 * b)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hN0.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_of_lt hV) (by norm_num)
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div
    ((measurable_meshBlock a u _ _).pow_const _).ennreal_ofReal.aemeasurable
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
    ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hinv _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal r1

/-- The form bound fails at size `1 + log q + p` with a probability at most `C N² e^{-p}`, for the
Gaussian field of the torus of `100 m q` sites on a side. -/
private theorem pnt_form_tail : ∃ C : ℝ, 0 < C ∧ ∀ (q m : ℕ) [NeZero q] [NeZero m] (a p : ℝ),
    0 < a → a ≤ 1 → 1 ≤ (q : ℝ) * a → (q : ℝ) * a ≤ 2 → 1 ≤ p →
      noiseLaw (100 * m * q) {V | ¬ FormGood a 1 (1 + Real.log q + p) C ∅ V} ≤
        ENNReal.ofReal (C * ((100 * m : ℕ) : ℝ) ^ 2 * Real.exp (-p)) := by
  obtain ⟨C, hC, H⟩ := form_event
  refine ⟨C, hC, fun q m _ _ a p ha ha1 hqa1 hqa2 hp => ?_⟩
  have hprob : IsProbabilityMeasure (tileGauss (100 * q)) := by unfold tileGauss; infer_instance
  have h1 := H q m a 1 p ∅ (tileGauss (100 * q)) hprob (by
      refine Measure.le_iff.2 fun s _ => ?_
      simp only [smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left (zero_le) (by rw [← ENNReal.ofReal_one]; gcongr; norm_num)) ha
    hqa1 hqa2 ha1 le_rfl hp
  rw [← (gluePot_measurePreserving q m).map_eq, (pnt_glue_embedding q m).map_apply]
  refine h1.trans_eq ?_
  rw [Finset.card_empty, Nat.cast_zero, add_zero]

/-! ### The point bound -/

/-- The point bound of §65.4 [ss:last-scale:4]: for every power `b ≥ 10` all entries of the inverse
are at most `N^{4b}` outside a probability `N^{-b}`. The power precedes the mesh exponent `A`, the
threshold does not. -/
theorem point_bound (b A C : ℝ) (hb : 10 ≤ b) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ κ₀ : ℝ, ∀ κ a u : ℝ, κ₀ ≤ κ → 0 < a → a ≤ 1 → Real.log (1 / a) ≤ A * κ → |u| ≤ A * κ →
      ∀ (q : ℕ) [NeZero q], q = ⌈1 / a⌉₊ →
      let N : ℝ := (100 * lastTiles C κ : ℕ)
      noiseLaw (100 * lastTiles C κ * q) {V | ¬ (IsUnit (meshK a u V).det ∧
        ∀ x y, ‖meshGreen a u V x y‖ ≤ N ^ (4 * b))} ≤ ENNReal.ofReal (N ^ (-b)) := by
  obtain ⟨Cs, hCs, hsup⟩ := Well.sup_le_side
  obtain ⟨Cf, hCf, hform⟩ := pnt_form_tail
  obtain ⟨Ci, hCi, hmom⟩ := gauss_inverse_moment (A := 16) le_rfl
  refine ⟨max (max 100 (16 * Ci ^ 2 * (A + 1)))
    (max (max (2 * (A + 1) + (b + 3) * (C + 1)) (4 * Cf + 3)) (max (4 * Cs) (A + 1))), ?_⟩
  intro κ a u hκ ha ha1 hlog hu q _ hq N
  simp only [max_le_iff] at hκ
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩ := hκ
  have hNe0 : Real.exp (C * κ) ≤ N := (lastTiles_size C κ).1
  obtain ⟨hNe, hkN, hlN', hlN⟩ := pnt_side hC k1 hNe0 (lastTiles_size C κ).2.2
  obtain ⟨hqa1, hqa2, hl0, hl⟩ :=
    pnt_cell (by linarith) ha ha1 hlog hq (Nat.pos_of_neZero q)
  obtain ⟨hp1, hx1, hd, r1, r2, r3⟩ := pnt_scales hb hA hCi hCf hCs k1 k2 k3 k4 k5 k6 ha
    ha1 hu hNe hkN hlN' hlN hl0 hl
  have hN0 : 0 < N := by linarith
  have hqn : 1 ≤ q := Nat.pos_of_neZero q
  set x : ℝ := 1 + Real.log q + (b + 3) * Real.log N with hx
  set m := lastTiles C κ with hm
  set μ := noiseLaw (100 * m * q) with hμ
  have hside : ((100 * m * q : ℕ) : ℝ) * a = N * (q * a) := by
    rw [Nat.cast_mul, mul_assoc]
  have hside1 : N ≤ N * (q * a) := le_mul_of_one_le_right hN0.le hqa1
  have hside2 : N * (q * a) ≤ N * 2 := mul_le_mul_of_nonneg_left hqa2 hN0.le
  have hmesh : IsMesh 16 N a (100 * m * q) :=
    ⟨by linarith, ha, ha1, by rw [hside]; linarith, by rw [hside]; linarith⟩
  -- the three exceptional sets
  set E1 : Set (Site (100 * m * q) → ℝ) := {V | ¬ IsUnit (meshK a u V).det} with hE1
  set E2 : Set (Site (100 * m * q) → ℝ) :=
    {V | N ^ (3 * b) < hsOn (meshK a u V)⁻¹ Finset.univ Finset.univ} with hE2
  set E3 : Set (Site (100 * m * q) → ℝ) := {V | ¬ FormGood a 1 x Cf ∅ V} with hE3
  have m1 : μ E1 = 0 := pnt_null ha u
  have m2 : μ E2 ≤ ENNReal.ofReal (N ^ (-b) / 2) :=
    pnt_norm_tail hN0 (hmom N a (100 * m * q) hmesh u) r1
  have m3 : μ E3 ≤ ENNReal.ofReal (N ^ (-b) / 2) :=
    (hform q m a _ ha ha1 hqa1 hqa2 hp1).trans (ENNReal.ofReal_le_ofReal r2)
  have hsub : {V : Site (100 * m * q) → ℝ | ¬ (IsUnit (meshK a u V).det ∧
      ∀ x y, ‖meshGreen a u V x y‖ ≤ N ^ (4 * b))} ⊆ E1 ∪ (E2 ∪ E3) := by
    intro V hV
    by_contra hcon
    simp only [Set.mem_union, not_or, hE1, hE2, hE3, Set.mem_ofPred_eq, not_not, not_lt] at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    refine hV ⟨c1, fun s t => ?_⟩
    have hqL : q ≤ 100 * m * q := Nat.le_mul_of_pos_left q (Nat.pos_of_neZero _)
    exact (pnt_entry (κ := x) (Cf := Cf) (Cs := Cs) (Γ := N ^ (3 * b)) hqn hqL ha
      (by rw [mul_comm]; exact hqa1) hx1 hd hCf.le hCs hsup c1 c2 c3 s t).trans r3
  calc _ ≤ μ (E1 ∪ (E2 ∪ E3)) := measure_mono hsub
    _ ≤ μ E1 + (μ E2 + μ E3) := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 0 + (ENNReal.ofReal (N ^ (-b) / 2) + ENNReal.ofReal (N ^ (-b) / 2)) := by
        gcongr
        exact m1.le
    _ = _ := by rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end AndersonEdge
