module

public import Anderson2D.Return.RootCorrect

/-!
# The quadratic form at the restored root, §10.2.3

The Dirichlet form of the restored Laplacian against the form of the original Laplacian
composed with the jump map, with an error `C_*ρ` times the cell form and no factor of `T`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

section Algebra

variable {ι : Type*} [Fintype ι]

/-- The reduced quadratic form `∑ₓ uₓ² − ∑ₓ∑_z K_{xz} uₓ u_z` with `K = (β|G_{xz}|²)`, so that
`fᵀ𝓛f = Q_K(af)` (§10.2.3, proof of (10.10)). -/
def transferForm_Q (K : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  (∑ x, u x ^ 2) - ∑ x, ∑ z, K x z * u x * u z

/-- For a symmetric `K` with `Ka = a`: `Q_K(aF) = ½∑∑ K_{xz} aₓ a_z (Fₓ − F_z)²`, the identity
of the pure mean term in the proof of (10.10), §10.2.3. -/
theorem transferForm_Q_mean (K : ι → ι → ℝ) (a F : ι → ℝ) (hs : ∀ x z, K x z = K z x)
    (ha : ∀ x, ∑ z, K x z * a z = a x) :
    transferForm_Q K (fun x => a x * F x) =
      (1 / 2) * ∑ x, ∑ z, K x z * a x * a z * (F x - F z) ^ 2 := by
  unfold transferForm_Q
  have h1 : ∑ x, ∑ z, K x z * a x * a z * F x ^ 2 = ∑ x, a x ^ 2 * F x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ z, K x z * a x * a z * F x ^ 2 = (a x * F x ^ 2) * ∑ z, K x z * a z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = a x ^ 2 * F x ^ 2 := by rw [ha x]; ring
  have h2 : ∑ x, ∑ z, K x z * a x * a z * F z ^ 2 = ∑ x, a x ^ 2 * F x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc ∑ x, K x z * a x * a z * F z ^ 2 = (a z * F z ^ 2) * ∑ x, K z x * a x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [hs x z]; ring
      _ = a z ^ 2 * F z ^ 2 := by rw [ha z]; ring
  have h3 : ∀ x z, K x z * a x * a z * (F x - F z) ^ 2 =
      K x z * a x * a z * F x ^ 2 + K x z * a x * a z * F z ^ 2 -
        2 * (K x z * (a x * F x) * (a z * F z)) := fun x z => by ring
  simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  have h4 : ∑ x, (a x * F x) ^ 2 = ∑ x, a x ^ 2 * F x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [h4]
  ring

/-- For a symmetric `K`: `Q_K(u + v) = Q_K(u) + 2(∑ₓ uₓ vₓ − ∑ₓ∑_z K_{xz} u_z vₓ) + Q_K(v)`. -/
theorem transferForm_Q_expand (K : ι → ι → ℝ) (u v : ι → ℝ) (hs : ∀ x z, K x z = K z x) :
    transferForm_Q K (fun x => u x + v x) =
      transferForm_Q K u + 2 * ((∑ x, u x * v x) - ∑ x, ∑ z, K x z * u z * v x) +
        transferForm_Q K v := by
  unfold transferForm_Q
  have e1 : ∑ x, (u x + v x) ^ 2 = (∑ x, u x ^ 2) + 2 * (∑ x, u x * v x) + ∑ x, v x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : ∑ x, ∑ z, K x z * u x * v z = ∑ x, ∑ z, K x z * u z * v x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [hs x z]
  have e4 : ∑ x, ∑ z, K x z * (u x + v x) * (u z + v z) =
      (∑ x, ∑ z, K x z * u x * u z) + (∑ x, ∑ z, K x z * u x * v z) +
        (∑ x, ∑ z, K x z * u z * v x) + ∑ x, ∑ z, K x z * v x * v z := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e1, e4, e3]
  ring

/-- For a symmetric `K` with `Ka = a`:
`Q_K(aF + v) = Q_K(aF) + 2∑ₓ vₓ ∑_z K_{xz} a_z (Fₓ − F_z) + Q_K(v)`, the cross term in the
proof of (10.10), §10.2.3. -/
theorem transferForm_Q_add (K : ι → ι → ℝ) (a F v : ι → ℝ) (hs : ∀ x z, K x z = K z x)
    (ha : ∀ x, ∑ z, K x z * a z = a x) :
    transferForm_Q K (fun x => a x * F x + v x) =
      transferForm_Q K (fun x => a x * F x) +
        2 * (∑ x, v x * ∑ z, K x z * a z * (F x - F z)) + transferForm_Q K v := by
  have hmid : (∑ x, a x * F x * v x) - ∑ x, ∑ z, K x z * (a z * F z) * v x =
      ∑ x, v x * ∑ z, K x z * a z * (F x - F z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∑ z, K x z * (a z * F z) * v x = v x * ∑ z, K x z * (a z * F z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    have h2 : ∑ z, K x z * a z * (F x - F z) = F x * a x - ∑ z, K x z * (a z * F z) := by
      have : ∀ z, K x z * a z * (F x - F z) = F x * (K x z * a z) - K x z * (a z * F z) :=
        fun z => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ha x]
    rw [h1, h2]
    ring
  rw [transferForm_Q_expand K (fun x => a x * F x) v hs, hmid]

/-- The three-term expansion of the difference of the two forms in the proof of (10.10),
§10.2.3: with `v = a^#(f − F)`, the remainder `vᵀ(K − K^#)v`, twice the mixed
term and the pure mean term. -/
theorem transferForm_diff (K K' : ι → ι → ℝ) (a a' f F v : ι → ℝ)
    (hs : ∀ x z, K x z = K z x) (hs' : ∀ x z, K' x z = K' z x)
    (ha : ∀ x, ∑ z, K x z * a z = a x) (ha' : ∀ x, ∑ z, K' x z * a' z = a' x)
    (hv : ∀ x, v x = a' x * (f x - F x)) :
    transferForm_Q K' (fun x => a' x * f x) - transferForm_Q K (fun x => a x * F x + v x) =
      (∑ x, ∑ z, (K x z - K' x z) * v x * v z) +
        2 * (∑ x, v x * ∑ z, (K' x z * a' z - K x z * a z) * (F x - F z)) +
        (1 / 2) * ∑ x, ∑ z, (K' x z * a' x * a' z - K x z * a x * a z) * (F x - F z) ^ 2 := by
  have hf : (fun x => a' x * f x) = fun x => a' x * F x + v x := funext fun x => by
    rw [hv x]; ring
  rw [hf, transferForm_Q_add K' a' F v hs' ha', transferForm_Q_add K a F v hs ha,
    transferForm_Q_mean K' a' F hs' ha', transferForm_Q_mean K a F hs ha]
  have hR : transferForm_Q K' v - transferForm_Q K v = ∑ x, ∑ z, (K x z - K' x z) * v x * v z := by
    unfold transferForm_Q
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hM : ∑ x, v x * ∑ z, (K' x z * a' z - K x z * a z) * (F x - F z) =
      (∑ x, v x * ∑ z, K' x z * a' z * (F x - F z)) -
        ∑ x, v x * ∑ z, K x z * a z * (F x - F z) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
    ring
  have hP : ∑ x, ∑ z, (K' x z * a' x * a' z - K x z * a x * a z) * (F x - F z) ^ 2 =
      (∑ x, ∑ z, K' x z * a' x * a' z * (F x - F z) ^ 2) -
        ∑ x, ∑ z, K x z * a x * a z * (F x - F z) ^ 2 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hM, hP, ← hR]
  ring

end Algebra

section Resp

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- `√c_x = √h y_x`, `c = h y²` (5.9) for `y > 0`. -/
theorem transferForm_sqrt_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (x : Site l) : Real.sqrt (d.mass x) = Real.sqrt d.h * d.y x := by
  have hh : 0 < d.h := div_pos hβ hm
  rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq (hy x).le]

/-- `T⁰_{xz} = √c_x √c_z β|G_{xz}|²`: the Laplacian of (5.9) is `a(I − K)a` with `a = √c`,
`K_{xz} = β|G_{xz}|²`. -/
theorem transferForm_T0 (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (x z : Site l) :
    d.T0 x z = Real.sqrt (d.mass x) * Real.sqrt (d.mass z) * (d.β * ‖d.G x z‖ ^ 2) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hC : ‖d.C x z‖ ^ 2 = d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy z).le]
    ring
  have hs : Real.sqrt d.h ^ 2 = d.h := Real.sq_sqrt hh.le
  have hhd : d.h = d.β / d.m := rfl
  rw [transferForm_sqrt_mass d hm hβ hy, transferForm_sqrt_mass d hm hβ hy, RespData.T0, hC]
  have : Real.sqrt d.h * d.y x * (Real.sqrt d.h * d.y z) * (d.β * ‖d.G x z‖ ^ 2) =
      d.h * d.y x * d.y z * (d.β * ‖d.G x z‖ ^ 2) := by
    linear_combination (d.y x * d.y z * (d.β * ‖d.G x z‖ ^ 2)) * hs
  rw [this, hhd]
  field_simp

/-- For a Markov response state with symmetric `G`: the matrix `K_{xz} = β|G_{xz}|²` is
symmetric, `K a = a` for `a = √c` (§10.2.3, proof of (10.10)), and
`fᵀ𝓛f = Q_K(af)`. -/
theorem transferForm_data (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGs : d.Gᵀ = d.G) (hmk : ∀ a, ∑ b, d.mass b * d.D a b = 1) :
    (∀ x z, d.β * ‖d.G x z‖ ^ 2 = d.β * ‖d.G z x‖ ^ 2) ∧
    (∀ x, ∑ z, d.β * ‖d.G x z‖ ^ 2 * Real.sqrt (d.mass z) = Real.sqrt (d.mass x)) ∧
    ∀ f : Site l → ℝ, f ⬝ᵥ (d.Lap *ᵥ f) =
      transferForm_Q (fun x z => d.β * ‖d.G x z‖ ^ 2) (fun x => Real.sqrt (d.mass x) * f x) := by
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    have : 0 < d.h := div_pos hβ hm
    positivity
  refine ⟨fun x z => ?_, fun x => ?_, fun f => ?_⟩
  · have h1 : d.G z x = d.G x z := by
      have := congrFun (congrFun hGs x) z
      simpa using this
    rw [h1]
  · have h1 : ∀ z, d.β * ‖d.G x z‖ ^ 2 * Real.sqrt (d.mass z) =
        Real.sqrt (d.mass x) * (d.mass z * d.D x z) := fun z => by
      rw [rootCorrect_K_eq d hm hβ hy x z]
      have := Real.mul_self_sqrt (hc z).le
      linear_combination (Real.sqrt (d.mass x) * d.D x z) * this
    simp only [h1, ← Finset.mul_sum, hmk x, mul_one]
  · unfold transferForm_Q
    have hT : ∀ x z, d.T0 x z * f x * f z =
        d.β * ‖d.G x z‖ ^ 2 * (Real.sqrt (d.mass x) * f x) * (Real.sqrt (d.mass z) * f z) :=
      fun x z => by rw [transferForm_T0 d hm hβ hy]; ring
    have e1 : ∑ x, f x * ∑ z, d.Lap x z * f z =
        (∑ x, d.mass x * f x ^ 2) - ∑ x, ∑ z, d.T0 x z * f x * f z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, sub_mul,
        Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [mul_sub, Finset.mul_sum]
      exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun z _ => by ring)
    simp only [dotProduct, mulVec]
    rw [e1]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (hc x).le]
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => hT x z

end Resp

section Cells

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The cells partition the sites: `∑ₓ g(x) = ∑_I ∑_{x ∈ I} g(x)`. -/
theorem transferForm_cells_sum (cg : CellGrid l) (g : Site l → ℝ) :
    ∑ x, g x = ∑ I, ∑ x ∈ Probe.cellSet cg I, g x :=
  (Finset.sum_fiberwise Finset.univ cg.cell g).symm

/-- A double sum over sites whose weight depends on the cells of the two sites, regrouped by
pairs of cells. -/
theorem transferForm_regroup (cg : CellGrid l)
    (φ : Fin cg.k₁ × Fin cg.k₂ → Fin cg.k₁ × Fin cg.k₂ → ℝ) (ψ : Site l → Site l → ℝ) :
    ∑ x, ∑ z, φ (cg.cell x) (cg.cell z) * ψ x z =
      ∑ I, ∑ J, φ I J * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, ψ x z := by
  refine (transferForm_cells_sum cg _).trans (Finset.sum_congr rfl fun I _ => ?_)
  have h : ∀ x ∈ Probe.cellSet cg I, ∑ z, φ (cg.cell x) (cg.cell z) * ψ x z =
      ∑ J, ∑ z ∈ Probe.cellSet cg J, φ I J * ψ x z := by
    intro x hx
    have hxI : cg.cell x = I := (Finset.mem_filter.1 hx).2
    refine (transferForm_cells_sum cg _).trans (Finset.sum_congr rfl fun J _ => ?_)
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hxI, (Finset.mem_filter.1 hz).2]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- The bilinear form of a cell block of a real matrix of block norm `≤ t`:
`|∑_{x ∈ I}∑_{z ∈ J} uₓ M_{xz} w_z| ≤ t ‖u‖_I ‖w‖_J`. -/
theorem transferForm_block (cg : CellGrid l) (I J : Fin cg.k₁ × Fin cg.k₂)
    (M : Site l → Site l → ℝ) (Mc : Matrix (Site l) (Site l) ℂ)
    (hMc : ∀ x z, Mc x z = (M x z : ℂ)) {t : ℝ} (ht : 0 ≤ t)
    (hM : OpNormLe (projOn (Probe.cellSet cg I) * Mc * projOn (Probe.cellSet cg J)) t)
    (u w : Site l → ℝ) :
    |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, u x * M x z * w z| ≤
      t * Real.sqrt (∑ x ∈ Probe.cellSet cg I, u x ^ 2) *
        Real.sqrt (∑ z ∈ Probe.cellSet cg J, w z ^ 2) := by
  set u₀ : Site l → ℂ := fun x => ((u x : ℝ) : ℂ) with hu₀
  set w₀ : Site l → ℂ := fun x => ((w x : ℝ) : ℂ) with hw₀
  have h := rootFixed_pair ht hM (projOn (Probe.cellSet cg I) *ᵥ u₀)
    (projOn (Probe.cellSet cg J) *ᵥ w₀)
  rw [transferSquares_block_sum, rootFixed_proj_idem, rootFixed_proj_idem, rootFixed_l2_proj,
    rootFixed_l2_proj] at h
  have e1 : ∑ a, ∑ b, Mc a b * ((projOn (Probe.cellSet cg I) *ᵥ u₀) a *
      (projOn (Probe.cellSet cg J) *ᵥ w₀) b) =
      ((∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, u x * M x z * w z : ℝ) : ℂ) := by
    simp only [transferSquares_proj_apply, hu₀, hw₀, hMc]
    push_cast
    have hsub : ∀ (s : Finset (Site l)) (g : Site l → ℂ), (∀ x ∉ s, g x = 0) →
        ∑ x, g x = ∑ x ∈ s, g x := fun s g hg =>
      (Finset.sum_subset (Finset.subset_univ s) fun x _ hx => hg x hx).symm
    refine (hsub _ _ fun a ha => Finset.sum_eq_zero fun b _ => by simp [ha]).trans
      (Finset.sum_congr rfl fun a ha => ?_)
    refine (hsub _ _ fun b hb => by simp [hb]).trans
      (Finset.sum_congr rfl fun b hb => ?_)
    simp only [ha, hb, ite_true]
    ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs] at h
  have e2 : ∀ (s : Finset (Site l)) (v : Site l → ℝ),
      ∑ a ∈ s, ‖(fun x => ((v x : ℝ) : ℂ)) a‖ ^ 2 = ∑ a ∈ s, v a ^ 2 := fun s v =>
    Finset.sum_congr rfl fun a _ => by simp [Complex.norm_real, sq_abs]
  rw [hu₀, hw₀] at h
  rw [e2, e2] at h
  exact h

/-- `√a √b ≤ (a + b)/2` for nonnegative `a, b`. -/
theorem transferForm_amgm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- `s ≤ A²` gives `√s ≤ A` for `A ≥ 0`. -/
theorem transferForm_sqrt_le {s A : ℝ} (hA : 0 ≤ A) (h : s ≤ A ^ 2) : Real.sqrt s ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

omit [NeZero l] in
/-- The row sums of the decay weight `p_{IJ} = (1 + dist_grid(I, J))^{−65}` against a nonnegative
function of the first cell are at most `16` times its sum. -/
theorem transferForm_psum_row (cg : CellGrid l) (g : Fin cg.k₁ × Fin cg.k₂ → ℝ)
    (hg : ∀ I, 0 ≤ g I) :
    ∑ I, ∑ J, rootFixed_P cg 65 I J * g I ≤ 16 * ∑ I, g I := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.sum_mul]
  nlinarith [rootFixed_P_sum cg (by norm_num : 4 ≤ 65) I, hg I]

omit [NeZero l] in
/-- The column sums of the decay weight against a nonnegative function of the second cell are at
most `16` times its sum. -/
theorem transferForm_psum_col (cg : CellGrid l) (g : Fin cg.k₁ × Fin cg.k₂ → ℝ)
    (hg : ∀ I, 0 ≤ g I) :
    ∑ I, ∑ J, rootFixed_P cg 65 I J * g J ≤ 16 * ∑ J, g J := by
  rw [Finset.sum_comm]
  have := transferForm_psum_row cg g hg
  simpa only [rootFixed_P_comm cg 65 _ _] using this

/-- The remainder term in the proof of (10.10), §10.2.3:
`|∑∑ (K − K^#)_{xz} vₓ v_z| ≤ 16 e ‖v‖²` from the block bounds `‖P_I(K^# − K)P_J‖ ≤ e p_{IJ}`. -/
theorem transferForm_rem (cg : CellGrid l) (K K' : Site l → Site l → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => ((K' x z - K x z : ℝ) : ℂ)) * projOn (Probe.cellSet cg J))
      (e * rootFixed_P cg 65 I J)) (v : Site l → ℝ) :
    |∑ x, ∑ z, (K x z - K' x z) * v x * v z| ≤ 16 * e * ∑ x, v x ^ 2 := by
  have h1 := transferForm_regroup cg (fun _ _ => 1) (fun x z => (K x z - K' x z) * v x * v z)
  simp only [one_mul] at h1
  rw [h1]
  set V : Fin cg.k₁ × Fin cg.k₂ → ℝ := fun I => ∑ x ∈ Probe.cellSet cg I, v x ^ 2 with hV
  have hV0 : ∀ I, 0 ≤ V I := fun I => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hIJ : ∀ I J, |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
      (K x z - K' x z) * v x * v z| ≤ e * rootFixed_P cg 65 I J * ((V I + V J) / 2) := by
    intro I J
    have hp := rootFixed_P_pos cg 65 I J
    have hb := transferForm_block cg I J (fun x z => K' x z - K x z) _ (fun x z => rfl)
      (mul_nonneg he hp.le) (hΔ I J) v v
    have e1 : ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, (K x z - K' x z) * v x * v z =
        -∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, v x * (K' x z - K x z) * v z := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e1, abs_neg]
    refine hb.trans ?_
    have := transferForm_amgm (V I) (V J) (hV0 I) (hV0 J)
    have hep : 0 ≤ e * rootFixed_P cg 65 I J := mul_nonneg he hp.le
    calc e * rootFixed_P cg 65 I J * Real.sqrt (V I) * Real.sqrt (V J)
        = (e * rootFixed_P cg 65 I J) * (Real.sqrt (V I) * Real.sqrt (V J)) := by ring
      _ ≤ (e * rootFixed_P cg 65 I J) * ((V I + V J) / 2) :=
        mul_le_mul_of_nonneg_left this hep
  calc |∑ I, ∑ J, ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, (K x z - K' x z) * v x * v z|
      ≤ ∑ I, ∑ J, |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
          (K x z - K' x z) * v x * v z| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ I, ∑ J, e * rootFixed_P cg 65 I J * ((V I + V J) / 2) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hIJ I J
    _ = (e / 2) * (∑ I, ∑ J, rootFixed_P cg 65 I J * V I) +
          (e / 2) * ∑ I, ∑ J, rootFixed_P cg 65 I J * V J := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
    _ ≤ (e / 2) * (16 * ∑ I, V I) + (e / 2) * (16 * ∑ J, V J) := by
        gcongr
        · exact transferForm_psum_row cg V hV0
        · exact transferForm_psum_col cg V hV0
    _ = 16 * e * ∑ x, v x ^ 2 := by
        rw [transferForm_cells_sum cg (fun x => v x ^ 2)]
        ring

/-- The bilinear form of a cell block with the norms of both vectors capped. -/
theorem transferForm_block_cap (cg : CellGrid l) (I J : Fin cg.k₁ × Fin cg.k₂)
    (M : Site l → Site l → ℝ) (Mc : Matrix (Site l) (Site l) ℂ)
    (hMc : ∀ x z, Mc x z = (M x z : ℂ)) {t : ℝ} (ht : 0 ≤ t)
    (hM : OpNormLe (projOn (Probe.cellSet cg I) * Mc * projOn (Probe.cellSet cg J)) t)
    (u w : Site l → ℝ) {Cu Cw : ℝ} (hCu : 0 ≤ Cu) (hCw : 0 ≤ Cw)
    (hu : ∑ x ∈ Probe.cellSet cg I, u x ^ 2 ≤ Cu ^ 2)
    (hw : ∑ z ∈ Probe.cellSet cg J, w z ^ 2 ≤ Cw ^ 2) :
    |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, u x * M x z * w z| ≤ t * Cu * Cw := by
  refine (transferForm_block cg I J M Mc hMc ht hM u w).trans ?_
  have h1 := transferForm_sqrt_le hCu hu
  have h2 := transferForm_sqrt_le hCw hw
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ht) h2 (Real.sqrt_nonneg _)
    (mul_nonneg ht hCu)

/-- The mixed term in the proof of (10.10), §10.2.3:
`|∑ₓ vₓ ∑_z (K^#_{xz} a^#_z − K_{xz} a_z)(F_{I(x)} − F_{I(z)})| ≤ ½ e (A + B)(16‖v‖² + W)`,
with `W = ∑∑ p_{IJ}(F_I − F_J)²`. -/
theorem transferForm_mix (cg : CellGrid l) (K K' : Site l → Site l → ℝ) (a a' v : Site l → ℝ)
    (Fc : Fin cg.k₁ × Fin cg.k₂ → ℝ) (e A B : ℝ) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => ((K' x z - K x z : ℝ) : ℂ)) * projOn (Probe.cellSet cg J))
      (e * rootFixed_P cg 65 I J))
    (hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => ((K x z : ℝ) : ℂ)) * projOn (Probe.cellSet cg J))
      (B * rootFixed_P cg 65 I J))
    (ha' : ∀ I, ∑ x ∈ Probe.cellSet cg I, a' x ^ 2 ≤ A ^ 2)
    (hda : ∀ I, ∑ x ∈ Probe.cellSet cg I, (a' x - a x) ^ 2 ≤ e ^ 2) :
    |∑ x, v x * ∑ z, (K' x z * a' z - K x z * a z) * (Fc (cg.cell x) - Fc (cg.cell z))| ≤
      e * (A + B) / 2 * (16 * (∑ x, v x ^ 2) +
        ∑ I, ∑ J, rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2) := by
  have h1 : ∑ x, v x * ∑ z, (K' x z * a' z - K x z * a z) * (Fc (cg.cell x) - Fc (cg.cell z)) =
      ∑ x, ∑ z, (Fc (cg.cell x) - Fc (cg.cell z)) *
        (v x * (K' x z * a' z - K x z * a z)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h1, transferForm_regroup cg (fun I J => Fc I - Fc J)
    (fun x z => v x * (K' x z * a' z - K x z * a z))]
  set V : Fin cg.k₁ × Fin cg.k₂ → ℝ := fun I => ∑ x ∈ Probe.cellSet cg I, v x ^ 2 with hV
  have hV0 : ∀ I, 0 ≤ V I := fun I => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hBm : ∀ I J, |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
      v x * (K' x z * a' z - K x z * a z)| ≤
      e * (A + B) * rootFixed_P cg 65 I J * Real.sqrt (V I) := by
    intro I J
    have hp := rootFixed_P_pos cg 65 I J
    have hsplit : ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
        v x * (K' x z * a' z - K x z * a z) =
        (∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, v x * (K' x z - K x z) * a' z) +
        ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, v x * K x z * (a' z - a z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hb1 := transferForm_block cg I J (fun x z => K' x z - K x z) _ (fun x z => rfl)
      (mul_nonneg he hp.le) (hΔ I J) v a'
    have hb2 := transferForm_block cg I J K _ (fun x z => rfl) (mul_nonneg hB hp.le) (hK I J) v
      (fun z => a' z - a z)
    have c1 := transferForm_sqrt_le hA (ha' J)
    have c2 := transferForm_sqrt_le he (hda J)
    have hs0 := Real.sqrt_nonneg (V I)
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have t1 : e * rootFixed_P cg 65 I J * Real.sqrt (V I) *
        Real.sqrt (∑ z ∈ Probe.cellSet cg J, a' z ^ 2) ≤
        e * rootFixed_P cg 65 I J * Real.sqrt (V I) * A :=
      mul_le_mul_of_nonneg_left c1 (mul_nonneg (mul_nonneg he hp.le) hs0)
    have t2 : B * rootFixed_P cg 65 I J * Real.sqrt (V I) *
        Real.sqrt (∑ z ∈ Probe.cellSet cg J, (a' z - a z) ^ 2) ≤
        B * rootFixed_P cg 65 I J * Real.sqrt (V I) * e :=
      mul_le_mul_of_nonneg_left c2 (mul_nonneg (mul_nonneg hB hp.le) hs0)
    nlinarith [hb1, hb2, t1, t2]
  have hIJ : ∀ I J, |(Fc I - Fc J) * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
      v x * (K' x z * a' z - K x z * a z)| ≤
      e * (A + B) / 2 * (rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2 +
        rootFixed_P cg 65 I J * V I) := by
    intro I J
    have hp := rootFixed_P_pos cg 65 I J
    have hs0 := Real.sqrt_nonneg (V I)
    have hAB : 0 ≤ e * (A + B) * rootFixed_P cg 65 I J :=
      mul_nonneg (mul_nonneg he (by linarith)) hp.le
    have hm := transferForm_amgm ((Fc I - Fc J) ^ 2) (V I) (sq_nonneg _) (hV0 I)
    rw [Real.sqrt_sq_eq_abs] at hm
    rw [abs_mul]
    calc |Fc I - Fc J| * |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
          v x * (K' x z * a' z - K x z * a z)|
        ≤ |Fc I - Fc J| * (e * (A + B) * rootFixed_P cg 65 I J * Real.sqrt (V I)) :=
          mul_le_mul_of_nonneg_left (hBm I J) (abs_nonneg _)
      _ = (e * (A + B) * rootFixed_P cg 65 I J) * (|Fc I - Fc J| * Real.sqrt (V I)) := by ring
      _ ≤ (e * (A + B) * rootFixed_P cg 65 I J) * (((Fc I - Fc J) ^ 2 + V I) / 2) :=
          mul_le_mul_of_nonneg_left hm hAB
      _ = _ := by ring
  calc |∑ I, ∑ J, (Fc I - Fc J) * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
        v x * (K' x z * a' z - K x z * a z)|
      ≤ ∑ I, ∑ J, |(Fc I - Fc J) * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
          v x * (K' x z * a' z - K x z * a z)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ I, ∑ J, e * (A + B) / 2 * (rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2 +
          rootFixed_P cg 65 I J * V I) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hIJ I J
    _ = e * (A + B) / 2 * ((∑ I, ∑ J, rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2) +
          ∑ I, ∑ J, rootFixed_P cg 65 I J * V I) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ e * (A + B) / 2 * ((∑ I, ∑ J, rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2) +
          16 * ∑ I, V I) := by
        exact mul_le_mul_of_nonneg_left (add_le_add_right (transferForm_psum_row cg V hV0) _)
          (by positivity)
    _ = _ := by
        rw [transferForm_cells_sum cg (fun x => v x ^ 2)]
        ring

/-- The pure mean term in the proof of (10.10), §10.2.3:
`|∑∑ (K^#_{xz} a^#ₓ a^#_z − K_{xz} aₓ a_z)(F_{I(x)} − F_{I(z)})²| ≤ e (A + B)² W`. -/
theorem transferForm_pure (cg : CellGrid l) (K K' : Site l → Site l → ℝ) (a a' : Site l → ℝ)
    (Fc : Fin cg.k₁ × Fin cg.k₂ → ℝ) (e A B : ℝ) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => ((K' x z - K x z : ℝ) : ℂ)) * projOn (Probe.cellSet cg J))
      (e * rootFixed_P cg 65 I J))
    (hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => ((K x z : ℝ) : ℂ)) * projOn (Probe.cellSet cg J))
      (B * rootFixed_P cg 65 I J))
    (ha : ∀ I, ∑ x ∈ Probe.cellSet cg I, a x ^ 2 ≤ A ^ 2)
    (ha' : ∀ I, ∑ x ∈ Probe.cellSet cg I, a' x ^ 2 ≤ A ^ 2)
    (hda : ∀ I, ∑ x ∈ Probe.cellSet cg I, (a' x - a x) ^ 2 ≤ e ^ 2) :
    |∑ x, ∑ z, (K' x z * a' x * a' z - K x z * a x * a z) *
        (Fc (cg.cell x) - Fc (cg.cell z)) ^ 2| ≤
      e * (A + B) ^ 2 * ∑ I, ∑ J, rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2 := by
  have h1 : ∑ x, ∑ z, (K' x z * a' x * a' z - K x z * a x * a z) *
        (Fc (cg.cell x) - Fc (cg.cell z)) ^ 2 =
      ∑ x, ∑ z, (Fc (cg.cell x) - Fc (cg.cell z)) ^ 2 *
        (K' x z * a' x * a' z - K x z * a x * a z) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [h1, transferForm_regroup cg (fun I J => (Fc I - Fc J) ^ 2)
    (fun x z => K' x z * a' x * a' z - K x z * a x * a z)]
  have hBm : ∀ I J, |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
      (K' x z * a' x * a' z - K x z * a x * a z)| ≤
      e * (A + B) ^ 2 * rootFixed_P cg 65 I J := by
    intro I J
    have hp := rootFixed_P_pos cg 65 I J
    have hsplit : ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
        (K' x z * a' x * a' z - K x z * a x * a z) =
        (∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, a' x * (K' x z - K x z) * a' z) +
        (∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, (a' x - a x) * K x z * a' z) +
        ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J, a x * K x z * (a' z - a z) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hb1 := transferForm_block_cap cg I J (fun x z => K' x z - K x z) _ (fun x z => rfl)
      (mul_nonneg he hp.le) (hΔ I J) a' a' hA hA (ha' I) (ha' J)
    have hb2 := transferForm_block_cap cg I J K _ (fun x z => rfl) (mul_nonneg hB hp.le) (hK I J)
      (fun x => a' x - a x) a' he hA (hda I) (ha' J)
    have hb3 := transferForm_block_cap cg I J K _ (fun x z => rfl) (mul_nonneg hB hp.le) (hK I J)
      a (fun z => a' z - a z) hA he (ha I) (hda J)
    rw [hsplit]
    refine (abs_add_three _ _ _).trans ?_
    have hpe : 0 ≤ e * rootFixed_P cg 65 I J := mul_nonneg he hp.le
    nlinarith [hb1, hb2, hb3, mul_nonneg (mul_nonneg hB hp.le) (mul_nonneg hA he),
      mul_nonneg (mul_nonneg he hp.le) (sq_nonneg B),
      mul_nonneg hp.le (mul_nonneg he (sq_nonneg B))]
  have hIJ : ∀ I J, |(Fc I - Fc J) ^ 2 * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
      (K' x z * a' x * a' z - K x z * a x * a z)| ≤
      e * (A + B) ^ 2 * (rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2) := by
    intro I J
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (Fc I - Fc J) ^ 2 * |∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
          (K' x z * a' x * a' z - K x z * a x * a z)|
        ≤ (Fc I - Fc J) ^ 2 * (e * (A + B) ^ 2 * rootFixed_P cg 65 I J) :=
          mul_le_mul_of_nonneg_left (hBm I J) (sq_nonneg _)
      _ = _ := by ring
  calc |∑ I, ∑ J, (Fc I - Fc J) ^ 2 * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
        (K' x z * a' x * a' z - K x z * a x * a z)|
      ≤ ∑ I, ∑ J, |(Fc I - Fc J) ^ 2 * ∑ x ∈ Probe.cellSet cg I, ∑ z ∈ Probe.cellSet cg J,
          (K' x z * a' x * a' z - K x z * a x * a z)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ I, ∑ J, e * (A + B) ^ 2 * (rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hIJ I J
    _ = _ := by simp only [Finset.mul_sum]

end Cells

section Grid

open Anderson2D.Host

/-- Minkowski's inequality for sums of squares: `∑ uᵢ² ≤ A²`, `∑ wᵢ² ≤ B²` give
`∑ (uᵢ + wᵢ)² ≤ (A + B)²`. -/
theorem transferForm_mink {ι : Type*} (s : Finset ι) (u w : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hu : ∑ i ∈ s, u i ^ 2 ≤ A ^ 2) (hw : ∑ i ∈ s, w i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, (u i + w i) ^ 2 ≤ (A + B) ^ 2 := by
  have h1 : ∑ i ∈ s, u i * w i ≤ A * B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s u w
    exact h.trans (mul_le_mul (transferForm_sqrt_le hA hu) (transferForm_sqrt_le hB hw)
      (Real.sqrt_nonneg _) hA)
  have e1 : ∑ i ∈ s, (u i + w i) ^ 2 =
      (∑ i ∈ s, u i ^ 2) + 2 * (∑ i ∈ s, u i * w i) + ∑ i ∈ s, w i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  nlinarith

variable {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]

/-- `S_F(g) = ∑_I (F_I − F_{I+g})²`, the squared `ℓ²` size of the difference of a cell function
with its translate on the cyclic cell grid. -/
def transferForm_S (F : Fin k₁ × Fin k₂ → ℝ) (g : Fin k₁ × Fin k₂) : ℝ :=
  ∑ I, (F I - F (I + g)) ^ 2

/-- `S_F(0) = 0`. -/
theorem transferForm_S_zero (F : Fin k₁ × Fin k₂ → ℝ) : transferForm_S F 0 = 0 := by
  simp [transferForm_S]

/-- `S_F(−g) = S_F(g)`, by the translation `I ↦ I + g`. -/
theorem transferForm_S_neg (F : Fin k₁ × Fin k₂ → ℝ) (g : Fin k₁ × Fin k₂) :
    transferForm_S F (-g) = transferForm_S F g := by
  unfold transferForm_S
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight g)]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Equiv.coe_addRight, add_assoc, add_neg_cancel, add_zero]
  ring

/-- Triangle inequality for the translation size: `S_F(g + g') ≤ (A + B)²`. -/
theorem transferForm_S_add (F : Fin k₁ × Fin k₂ → ℝ) (g g' : Fin k₁ × Fin k₂) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : transferForm_S F g ≤ A ^ 2)
    (hg' : transferForm_S F g' ≤ B ^ 2) : transferForm_S F (g + g') ≤ (A + B) ^ 2 := by
  have h2 : ∑ I, (F (I + g) - F (I + g + g')) ^ 2 = transferForm_S F g' :=
    Equiv.sum_comp (Equiv.addRight g) (fun J => (F J - F (J + g')) ^ 2)
  have h := transferForm_mink Finset.univ (fun I => F I - F (I + g))
    (fun I => F (I + g) - F (I + g + g')) hA hB hg (h2 ▸ hg')
  calc transferForm_S F (g + g')
      = ∑ I, ((F I - F (I + g)) + (F (I + g) - F (I + g + g'))) ^ 2 := by
        unfold transferForm_S
        exact Finset.sum_congr rfl fun I _ => by rw [← add_assoc]; ring_nf
    _ ≤ (A + B) ^ 2 := h

/-- Along an axis: if `S_F(φ 1) ≤ N`, then `S_F(φ i) ≤ (dist(0, i)√N)²` for an additive map `φ`
from a cyclic group, by `i.val` steps one way or `(−i).val` steps the other. -/
theorem transferForm_S_axis {k : ℕ} [NeZero k] (F : Fin k₁ × Fin k₂ → ℝ)
    (φ : Fin k →+ Fin k₁ × Fin k₂) {N : ℝ} (hN0 : 0 ≤ N) (hN : transferForm_S F (φ 1) ≤ N)
    (i : Fin k) :
    transferForm_S F (φ i) ≤ ((finDist 0 i : ℕ) * Real.sqrt N) ^ 2 := by
  have hN' : transferForm_S F (φ 1) ≤ Real.sqrt N ^ 2 := by rwa [Real.sq_sqrt hN0]
  have hsq := Real.sqrt_nonneg N
  have steps : ∀ (n : ℕ) (i : Fin k), i.val = n →
      transferForm_S F (φ i) ≤ ((n : ℝ) * Real.sqrt N) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i = 0 := Fin.ext (by simpa using hi)
      subst this
      simp [transferForm_S_zero]
    | succ n ih =>
      intro i hi
      have hlt : n < k := by have := i.isLt; omega
      have h1 := ih ⟨n, hlt⟩ rfl
      have hnk : n + 1 < k := by have := i.isLt; omega
      have hi' : i = (⟨n, hlt⟩ : Fin k) + 1 := Fin.ext (by
        rw [Fin.val_add, Fin.val_one', Fin.val_mk, Nat.add_mod_mod, Nat.mod_eq_of_lt hnk]
        exact hi)
      rw [hi', map_add]
      have h := transferForm_S_add F _ _ (by positivity) hsq h1 hN'
      calc transferForm_S F (φ ⟨n, hlt⟩ + φ 1) ≤ ((n : ℝ) * Real.sqrt N + Real.sqrt N) ^ 2 := h
        _ = (((n + 1 : ℕ) : ℝ) * Real.sqrt N) ^ 2 := by push_cast; ring
  have h1 := steps i.val i rfl
  have h2 : transferForm_S F (φ i) ≤ (((-i).val : ℝ) * Real.sqrt N) ^ 2 := by
    rw [← transferForm_S_neg, ← map_neg]
    exact steps (-i).val (-i) rfl
  have hfd : finDist 0 i = min (-i).val i.val := by simp [finDist]
  rw [hfd]
  rcases le_total (-i).val i.val with h | h
  · rw [min_eq_left h]
    exact h2
  · rw [min_eq_right h]
    exact h1

/-- The translation size of an arbitrary shift `(i, j)`:
`S_F((i,j)) ≤ 4 max(dist(0,i), dist(0,j))² N` when the two unit shifts have `S_F ≤ N`. -/
theorem transferForm_S_pair (F : Fin k₁ × Fin k₂ → ℝ) {N : ℝ} (hN0 : 0 ≤ N)
    (hx : transferForm_S F (1, 0) ≤ N) (hy : transferForm_S F (0, 1) ≤ N)
    (i : Fin k₁) (j : Fin k₂) :
    transferForm_S F (i, j) ≤ 4 * ((max (finDist 0 i) (finDist 0 j) : ℕ) : ℝ) ^ 2 * N := by
  have h1 := transferForm_S_axis F (AddMonoidHom.inl (Fin k₁) (Fin k₂)) hN0 hx i
  have h2 := transferForm_S_axis F (AddMonoidHom.inr (Fin k₁) (Fin k₂)) hN0 hy j
  simp only [AddMonoidHom.inl_apply, AddMonoidHom.inr_apply] at h1 h2
  have hsq := Real.sqrt_nonneg N
  have h := transferForm_S_add F (i, 0) (0, j) (by positivity) (by positivity) h1 h2
  have e : ((i, 0) : Fin k₁ × Fin k₂) + (0, j) = (i, j) := by simp
  rw [e] at h
  refine h.trans ?_
  set d : ℝ := ((max (finDist 0 i) (finDist 0 j) : ℕ) : ℝ) with hd
  have hi : ((finDist 0 i : ℕ) : ℝ) ≤ d := by rw [hd]; exact_mod_cast le_max_left _ _
  have hj : ((finDist 0 j : ℕ) : ℝ) ≤ d := by rw [hd]; exact_mod_cast le_max_right _ _
  have h0i : (0 : ℝ) ≤ (finDist 0 i : ℕ) := Nat.cast_nonneg _
  have h0j : (0 : ℝ) ≤ (finDist 0 j : ℕ) := Nat.cast_nonneg _
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0
  have : (((finDist 0 i : ℕ) : ℝ) * Real.sqrt N + ((finDist 0 j : ℕ) : ℝ) * Real.sqrt N) ≤
      2 * d * Real.sqrt N := by nlinarith
  calc (((finDist 0 i : ℕ) : ℝ) * Real.sqrt N + ((finDist 0 j : ℕ) : ℝ) * Real.sqrt N) ^ 2
      ≤ (2 * d * Real.sqrt N) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    _ = 4 * d ^ 2 * N := by rw [mul_pow, mul_pow, hs2]; ring

/-- The grid distance is invariant under a common translation. -/
theorem transferForm_cellDist_shift (cg : CellGrid l) [NeZero cg.k₁] [NeZero cg.k₂]
    (I δ : Fin cg.k₁ × Fin cg.k₂) : cellDist cg I (I + δ) = cellDist cg 0 δ := by
  simp [cellDist, finDist]

/-- `p₆₅(d) d² ≤ p₄(d)`: the decay weight absorbs the square of the distance. -/
theorem transferForm_p_sq (cg : CellGrid l) (I J : Fin cg.k₁ × Fin cg.k₂) :
    rootFixed_P cg 65 I J * (cellDist cg I J : ℝ) ^ 2 ≤ rootFixed_P cg 4 I J := by
  unfold rootFixed_P
  have h0 : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + (cellDist cg I J : ℝ) := by linarith
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h2 : (cellDist cg I J : ℝ) ^ 2 ≤ (1 + (cellDist cg I J : ℝ)) ^ 2 := by
    gcongr; linarith
  calc (cellDist cg I J : ℝ) ^ 2 * (1 + (cellDist cg I J : ℝ)) ^ 4
      ≤ (1 + (cellDist cg I J : ℝ)) ^ 2 * (1 + (cellDist cg I J : ℝ)) ^ 4 := by gcongr
    _ = (1 + (cellDist cg I J : ℝ)) ^ 6 := by ring
    _ ≤ (1 + (cellDist cg I J : ℝ)) ^ 65 := pow_le_pow_right₀ h1 (by norm_num)

/-- The weighted sum of squared differences of a cell function against the decay weight is at
most `64 N`, when both unit shifts have `S_F ≤ N`: the telescoping along the axes of the cyclic
grid in the proof of (10.10), §10.2.3. -/
theorem transferForm_W (cg : CellGrid l) [NeZero cg.k₁] [NeZero cg.k₂]
    (F : Fin cg.k₁ × Fin cg.k₂ → ℝ) {N : ℝ} (hN0 : 0 ≤ N)
    (hx : transferForm_S F (1, 0) ≤ N) (hy : transferForm_S F (0, 1) ≤ N) :
    ∑ I, ∑ J, rootFixed_P cg 65 I J * (F I - F J) ^ 2 ≤ 64 * N := by
  have h1 : ∀ I, ∑ J, rootFixed_P cg 65 I J * (F I - F J) ^ 2 =
      ∑ δ, rootFixed_P cg 65 0 δ * (F I - F (I + δ)) ^ 2 := by
    intro I
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft I)]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [rootFixed_P, rootFixed_P, transferForm_cellDist_shift]
  have h2 : ∀ δ : Fin cg.k₁ × Fin cg.k₂, rootFixed_P cg 65 0 δ * transferForm_S F δ ≤
      4 * N * rootFixed_P cg 4 0 δ := by
    intro δ
    have hS := transferForm_S_pair F hN0 hx hy δ.1 δ.2
    rw [Prod.mk.eta] at hS
    have hd : ((max (finDist 0 δ.1) (finDist 0 δ.2) : ℕ) : ℝ) = (cellDist cg 0 δ : ℝ) := by
      simp [cellDist]
    rw [hd] at hS
    have hp := rootFixed_P_pos cg 65 0 δ
    have := transferForm_p_sq cg 0 δ
    calc rootFixed_P cg 65 0 δ * transferForm_S F δ
        ≤ rootFixed_P cg 65 0 δ * (4 * (cellDist cg 0 δ : ℝ) ^ 2 * N) :=
          mul_le_mul_of_nonneg_left hS hp.le
      _ = 4 * N * (rootFixed_P cg 65 0 δ * (cellDist cg 0 δ : ℝ) ^ 2) := by ring
      _ ≤ 4 * N * rootFixed_P cg 4 0 δ := mul_le_mul_of_nonneg_left this (by positivity)
  calc ∑ I, ∑ J, rootFixed_P cg 65 I J * (F I - F J) ^ 2
      = ∑ I, ∑ δ, rootFixed_P cg 65 0 δ * (F I - F (I + δ)) ^ 2 :=
        Finset.sum_congr rfl fun I _ => h1 I
    _ = ∑ δ, rootFixed_P cg 65 0 δ * transferForm_S F δ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [transferForm_S, Finset.mul_sum]
    _ ≤ ∑ δ, 4 * N * rootFixed_P cg 4 0 δ := Finset.sum_le_sum fun δ _ => h2 δ
    _ = 4 * N * ∑ δ, rootFixed_P cg 4 0 δ := by rw [Finset.mul_sum]
    _ ≤ 4 * N * 16 := mul_le_mul_of_nonneg_left (rootFixed_P_sum cg (le_refl 4) 0)
        (by positivity)
    _ = 64 * N := by ring

end Grid

section Steps

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- Every label of an arc partition is attained. -/
theorem transferForm_surj {k : ℕ} (cz : ZMod l → Fin k) {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) : Function.Surjective cz := fun i => by
  obtain ⟨a, len, hlen, -, hmem, -⟩ := h i
  exact ⟨a, (hmem a).2 (by simpa using hlen)⟩

/-- In a cyclically ordered labelling of `ZMod l` by `Fin k` that attains every label, each label
`i` with `i + 1 ≠ i` is followed by `i + 1` at some site. -/
theorem transferForm_step {k : ℕ} [NeZero k] (cz : ZMod l → Fin k)
    (hsurj : Function.Surjective cz)
    (hcyc : ∀ t : ZMod l, (cz (t + 1)).val = (cz t).val ∨
      (cz (t + 1)).val = ((cz t).val + 1) % k)
    (i : Fin k) (hne : i + 1 ≠ i) : ∃ t, cz t = i ∧ cz (t + 1) = i + 1 := by
  by_contra hno
  push Not at hno
  have hi1 : (i + 1 : Fin k).val = (i.val + 1) % k := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hall : ∀ t, cz t = i → cz (t + 1) = i := by
    intro t ht
    rcases hcyc t with h | h
    · exact Fin.ext (by rw [h, ht])
    · exact absurd (Fin.ext (by rw [h, ht, hi1])) (hno t ht)
  obtain ⟨t₀, ht₀⟩ := hsurj i
  have hn : ∀ n : ℕ, cz (t₀ + n) = i := by
    intro n
    induction n with
    | zero => simpa using ht₀
    | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hall _ ih
  have hconst : ∀ t, cz t = i := fun t => by
    have := hn (t - t₀).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  obtain ⟨t', ht'⟩ := hsurj (i + 1)
  exact hne (by rw [← ht', hconst t'])

/-- Two sites at consecutive positions of one coordinate and equal in the other are at torus
distance one, when `1 ≠ 0` in `ZMod l`. -/
theorem transferForm_torus_one (t s : ZMod l) (h : (1 : ZMod l) ≠ 0) :
    torusDist (t, s) (t + 1, s) = 1 ∧ torusDist (s, t) (s, t + 1) = 1 := by
  have hl : 2 ≤ l := by
    have h1 := ZMod.val_pos.2 h
    rw [ZMod.val_one_eq_one_mod] at h1
    by_contra hlt
    have : l = 1 := by have := NeZero.pos l; omega
    subst this
    simp at h1
  have hc : cyclicDist t (t + 1) = 1 := by
    have h1 : (1 : ZMod l).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt hl
    have h2 : 0 < (-1 : ZMod l).val := ZMod.val_pos.2 (neg_ne_zero.2 h)
    simp only [cyclicDist, sub_add_cancel_left, add_sub_cancel_left, h1]
    omega
  have hz : cyclicDist s s = 0 := by simp [cyclicDist]
  exact ⟨by simp [torusDist, hc, hz], by simp [torusDist, hc, hz]⟩

/-- Cells at consecutive labels in the first direction are neighbours. -/
theorem transferForm_adj_x (cg : CellGrid l) [NeZero cg.k₁] [NeZero cg.k₂]
    (hx : Function.Surjective cg.cx) (hy : Function.Surjective cg.cy)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (I : Fin cg.k₁ × Fin cg.k₂) (hne : I.1 + 1 ≠ I.1) : cg.Adj I (I + (1, 0)) := by
  obtain ⟨t, ht0, ht1⟩ := transferForm_step cg.cx hx hox I.1 hne
  obtain ⟨s, hs⟩ := hy I.2
  have h1 : (1 : ZMod l) ≠ 0 := fun h0 => hne (by
    rw [← ht1, ← ht0, h0, add_zero])
  refine ⟨fun h => hne (by simpa using congrArg Prod.fst h.symm), (t, s), (t + 1, s), ?_, ?_,
    (transferForm_torus_one t s h1).1⟩
  · simp [CellGrid.cell, ht0, hs]
  · simp only [CellGrid.cell, ht1, hs]
    exact Prod.ext rfl (add_zero _).symm

/-- Cells at consecutive labels in the second direction are neighbours. -/
theorem transferForm_adj_y (cg : CellGrid l) [NeZero cg.k₁] [NeZero cg.k₂]
    (hx : Function.Surjective cg.cx) (hy : Function.Surjective cg.cy)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    (I : Fin cg.k₁ × Fin cg.k₂) (hne : I.2 + 1 ≠ I.2) : cg.Adj I (I + (0, 1)) := by
  obtain ⟨t, ht0, ht1⟩ := transferForm_step cg.cy hy hoy I.2 hne
  obtain ⟨s, hs⟩ := hx I.1
  have h1 : (1 : ZMod l) ≠ 0 := fun h0 => hne (by
    rw [← ht1, ← ht0, h0, add_zero])
  refine ⟨fun h => hne (by simpa using congrArg Prod.snd h.symm), (s, t), (s, t + 1), ?_, ?_,
    (transferForm_torus_one t s h1).2⟩
  · simp [CellGrid.cell, ht0, hs]
  · simp only [CellGrid.cell, ht1, hs]
    exact Prod.ext (add_zero _).symm rfl

end Steps

section WAdj

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

open scoped Classical in
/-- The weighted sum of squared differences of the cell means is controlled by the neighbour sum
of the form: `∑_{I,J} p_{IJ}(F_I − F_J)² ≤ 64 ∑_{I ~ I'} (F_I − F_{I'})²`, on a grid whose arcs
are labelled in cyclic order (§10.2.3, proof of (10.10)). -/
theorem transferForm_W_adj (cg : CellGrid l) (hx : Function.Surjective cg.cx)
    (hy : Function.Surjective cg.cy)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    (F : Fin cg.k₁ × Fin cg.k₂ → ℝ) :
    ∑ I, ∑ J, rootFixed_P cg 65 I J * (F I - F J) ^ 2 ≤
      64 * ∑ I, ∑ I', if cg.Adj I I' then (F I - F I') ^ 2 else 0 := by
  have : NeZero cg.k₁ := ⟨by have := (cg.cx 0).pos; omega⟩
  have : NeZero cg.k₂ := ⟨by have := (cg.cy 0).pos; omega⟩
  set N : ℝ := ∑ I, ∑ I', if cg.Adj I I' then (F I - F I') ^ 2 else 0 with hN
  have hin : ∀ I, 0 ≤ ∑ I', if cg.Adj I I' then (F I - F I') ^ 2 else 0 := fun I =>
    Finset.sum_nonneg fun I' _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun I _ => hin I
  have key : ∀ I I'', (I'' = I ∨ cg.Adj I I'') →
      (F I - F I'') ^ 2 ≤ ∑ I', if cg.Adj I I' then (F I - F I') ^ 2 else 0 := by
    intro I I'' h
    rcases h with rfl | h
    · rw [sub_self, zero_pow two_ne_zero]
      exact hin _
    · have := Finset.single_le_sum (f := fun I' => if cg.Adj I I' then (F I - F I') ^ 2 else 0)
        (fun I' _ => by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl) (Finset.mem_univ I'')
      simpa [h] using this
  refine transferForm_W cg F hN0 ?_ ?_
  · refine Finset.sum_le_sum fun I _ => key I _ ?_
    by_cases h : I.1 + 1 = I.1
    · exact Or.inl (Prod.ext h (add_zero _))
    · exact Or.inr (transferForm_adj_x cg hx hy hox I h)
  · refine Finset.sum_le_sum fun I _ => key I _ ?_
    by_cases h : I.2 + 1 = I.2
    · exact Or.inl (Prod.ext (add_zero _) h)
    · exact Or.inr (transferForm_adj_y cg hx hy hoy I h)

end WAdj

section Core

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The form comparison (10.10) of §10.2.3 from the block bounds: for two Markov
response states `d`, `d^#` of the same `𝔪, β` with positive `y`, symmetric `G`, block bounds
`e p_{IJ}` for
`K^# − K`, `B p_{IJ}` for `K`, cell masses at most `A²` and the cell mass difference at most `e`,
`|fᵀ𝓛^#f − (𝒯f)ᵀ𝓛(𝒯f)| ≤ e(16 + 64(A + B) + 32(A + B)²)𝒟_{c^#}(f)`, on a grid whose arcs are
labelled in cyclic order. -/
theorem transferForm_core (d ds : RespData l) (cg : CellGrid l)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hm' : ds.m = d.m) (hβ' : ds.β = d.β)
    (hy : ∀ a, 0 < d.y a) (hy' : ∀ a, 0 < ds.y a)
    (hGs : d.Gᵀ = d.G) (hGs' : ds.Gᵀ = ds.G)
    (hmk : ∀ a, ∑ b, d.mass b * d.D a b = 1) (hmk' : ∀ a, ∑ b, ds.mass b * ds.D a b = 1)
    (hx : Function.Surjective cg.cx) (hyc : Function.Surjective cg.cy)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    (e A B : ℝ) (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * (kMat ds - kMat d) *
      projOn (Probe.cellSet cg J)) (e * rootFixed_P cg 65 I J))
    (hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) (B * rootFixed_P cg 65 I J))
    (ha : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ A ^ 2)
    (ha' : ∀ I, ∑ x ∈ Probe.cellSet cg I, ds.mass x ≤ A ^ 2)
    (hda : ∀ I, ∑ x ∈ Probe.cellSet cg I, (Real.sqrt (ds.mass x) - Real.sqrt (d.mass x)) ^ 2 ≤
      e ^ 2)
    (f : Site l → ℝ) :
    |f ⬝ᵥ (ds.Lap *ᵥ f) -
        cg.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ cg.jumpMap d.mass ds.mass f)| ≤
      e * (16 + 64 * (A + B) + 32 * (A + B) ^ 2) * cg.form ds.mass f := by
  have hm'' : 0 < ds.m := hm' ▸ hm
  have hβ'' : 0 < ds.β := hβ' ▸ hβ
  obtain ⟨hs, hKa, hlap⟩ := transferForm_data d hm hβ hy hGs hmk
  obtain ⟨hs', hKa', hlap'⟩ := transferForm_data ds hm'' hβ'' hy' hGs' hmk'
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    have := hy x
    unfold RespData.mass
    have : 0 < d.h := div_pos hβ hm
    positivity
  have hmass' : ∀ x, 0 < ds.mass x := fun x => by
    have := hy' x
    unfold RespData.mass
    have : 0 < ds.h := div_pos hβ'' hm''
    positivity
  have hmat : kMat ds - kMat d =
      of fun x z => (((ds.β * ‖ds.G x z‖ ^ 2) - (d.β * ‖d.G x z‖ ^ 2) : ℝ) : ℂ) := by
    ext x z
    simp [kMat]
  rw [hmat] at hΔ
  have ha2 : ∀ I, ∑ x ∈ Probe.cellSet cg I, Real.sqrt (d.mass x) ^ 2 ≤ A ^ 2 := fun I =>
    (Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hmass x).le).trans_le (ha I)
  have ha2' : ∀ I, ∑ x ∈ Probe.cellSet cg I, Real.sqrt (ds.mass x) ^ 2 ≤ A ^ 2 := fun I =>
    (Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hmass' x).le).trans_le (ha' I)
  set Fc : Fin cg.k₁ × Fin cg.k₂ → ℝ := fun I => cg.cellMean ds.mass f I with hFc
  set v : Site l → ℝ := fun x => Real.sqrt (ds.mass x) * (f x - Fc (cg.cell x)) with hv
  have hg : ∀ x, Real.sqrt (d.mass x) * cg.jumpMap d.mass ds.mass f x =
      Real.sqrt (d.mass x) * Fc (cg.cell x) + v x := by
    intro x
    have h0 : Real.sqrt (d.mass x) ≠ 0 := (Real.sqrt_pos.2 (hmass x)).ne'
    simp only [CellGrid.jumpMap, hv]
    field_simp
    rfl
  have hL2 : cg.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ cg.jumpMap d.mass ds.mass f) =
      transferForm_Q (fun x z => d.β * ‖d.G x z‖ ^ 2)
        (fun x => Real.sqrt (d.mass x) * Fc (cg.cell x) + v x) := by
    rw [hlap]
    congr 1
    funext x
    exact hg x
  rw [hlap' f, hL2, transferForm_diff (fun x z => d.β * ‖d.G x z‖ ^ 2)
    (fun x z => ds.β * ‖ds.G x z‖ ^ 2) (fun x => Real.sqrt (d.mass x))
    (fun x => Real.sqrt (ds.mass x)) f (fun x => Fc (cg.cell x)) v hs hs' hKa hKa'
    (fun x => rfl)]
  have hΔ' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => (((ds.β * ‖ds.G x z‖ ^ 2) - (d.β * ‖d.G x z‖ ^ 2) : ℝ) : ℂ)) *
      projOn (Probe.cellSet cg J)) (e * rootFixed_P cg 65 I J) := hΔ
  have hK' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (of fun x z => ((d.β * ‖d.G x z‖ ^ 2 : ℝ) : ℂ)) *
      projOn (Probe.cellSet cg J)) (B * rootFixed_P cg 65 I J) := hK
  have hR := transferForm_rem cg (fun x z => d.β * ‖d.G x z‖ ^ 2)
    (fun x z => ds.β * ‖ds.G x z‖ ^ 2) e he hΔ' v
  have hM := transferForm_mix cg (fun x z => d.β * ‖d.G x z‖ ^ 2)
    (fun x z => ds.β * ‖ds.G x z‖ ^ 2) (fun x => Real.sqrt (d.mass x))
    (fun x => Real.sqrt (ds.mass x)) v Fc e A B he hA hB hΔ' hK' ha2' hda
  have hP := transferForm_pure cg (fun x z => d.β * ‖d.G x z‖ ^ 2)
    (fun x z => ds.β * ‖ds.G x z‖ ^ 2) (fun x => Real.sqrt (d.mass x))
    (fun x => Real.sqrt (ds.mass x)) Fc e A B he hA hB hΔ' hK' ha2 ha2' hda
  have hW0 : 0 ≤ ∑ I, ∑ J, rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2 :=
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ =>
      mul_nonneg (rootFixed_P_pos cg 65 I J).le (sq_nonneg _)
  have hV0 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hWN := transferForm_W_adj cg hx hyc hox hoy Fc
  classical
  have hN0 : 0 ≤ ∑ I, ∑ I', if cg.Adj I I' then (Fc I - Fc I') ^ 2 else 0 :=
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hform : cg.form ds.mass f =
      (∑ x, v x ^ 2) + ∑ I, ∑ I', if cg.Adj I I' then (Fc I - Fc I') ^ 2 else 0 := by
    unfold CellGrid.form
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hv]
    simp only [mul_pow, Real.sq_sqrt (hmass' x).le]
    rfl
  rw [hform]
  set V : ℝ := ∑ x, v x ^ 2 with hV
  set W : ℝ := ∑ I, ∑ J, rootFixed_P cg 65 I J * (Fc I - Fc J) ^ 2 with hW
  set N : ℝ := ∑ I, ∑ I', if cg.Adj I I' then (Fc I - Fc I') ^ 2 else 0 with hN
  set u : ℝ := A + B with hu
  have hu0 : 0 ≤ u := add_nonneg hA hB
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [h2, h12]
  have hWu : u * W ≤ u * (64 * N) := mul_le_mul_of_nonneg_left hWN hu0
  have hWu2 : u ^ 2 * W ≤ u ^ 2 * (64 * N) := mul_le_mul_of_nonneg_left hWN (sq_nonneg _)
  have key : 16 * V + u * (16 * V + W) + 1 / 2 * (u ^ 2 * W) ≤
      (16 + 64 * u + 32 * u ^ 2) * (V + N) := by
    nlinarith [mul_nonneg hu0 hV0, mul_nonneg (sq_nonneg u) hV0, mul_nonneg hu0 hN0,
      mul_nonneg (sq_nonneg u) hN0]
  calc _ ≤ 16 * e * V + 2 * (e * u / 2 * (16 * V + W)) + 1 / 2 * (e * u ^ 2 * W) := by
        gcongr
    _ = e * (16 * V + u * (16 * V + W) + 1 / 2 * (u ^ 2 * W)) := by ring
    _ ≤ e * ((16 + 64 * u + 32 * u ^ 2) * (V + N)) := mul_le_mul_of_nonneg_left key he
    _ = _ := by ring

end Core

section Main

open Anderson2D.Host

/-- (10.10) at the restored root, with no factor of `T`:
`|fᵀ𝓛^#f − (𝒯f)ᵀ𝓛(𝒯f)| ≤ C_*ρ 𝒟_{c^#}(f)`, on a grid whose arcs are labelled in
cyclic order. -/
theorem transfer_form (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn An b τ α Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < An → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ C s Clog m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        ∀ f : Site l → ℝ, |f ⬝ᵥ (ds.Lap *ᵥ f) -
            cg.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ cg.jumpMap d.mass ds.mass f)| ≤
          C * (κ / d.m) * cg.form ds.mass f := by
  intro k S hk hSm hS1 q Hn An b τ α Cpol cvol hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol
    hcvol1
  obtain ⟨C₁, s₁, Clog₁, m₁, hC₁, hs₁, hR⟩ := root_correct κm κp clo chi hκ hc k S hk hSm hS1 1
    q Hn An b τ α Cpol cvol one_pos hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  have hκm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  have hchi : 0 < chi := lt_of_lt_of_le hc.1 hc.2
  have hc₀ : 0 < κm / (2 * (κm + κp + 1)) := by positivity
  have hBK0 : 0 ≤ (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := by
    positivity
  have hA0 : 0 ≤ Real.sqrt chi + 1 := by positivity
  have hu0 : 0 ≤ Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := add_nonneg hA0 hBK0
  refine ⟨C₁ * (16 + 64 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) +
      32 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) ^ 2),
    min s₁ (min (1 / C₁) ((1 - q) / (2 * C₁))), Clog₁, m₁,
    mul_pos hC₁ (by nlinarith [sq_nonneg (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn))]),
    lt_min hs₁ (lt_min (by positivity) (div_pos (by linarith) (by positivity))), ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs ν' hν' ds f
  have hρ1 : κ / d.m ≤ s₁ := hκs.trans (min_le_left _ _)
  have hρ2 : κ / d.m ≤ 1 / C₁ := hκs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : κ / d.m ≤ (1 - q) / (2 * C₁) :=
    hκs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, hrest⟩ := hR l H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hρ1
  obtain ⟨-, -, -, -, -, hKgrid, hQop, hmassc, -, -⟩ := hrest ν' hν'
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, -, -, -⟩ := id hTH
  obtain ⟨hQ, -, hJ, -⟩ := hpre
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hy' : ∀ a, 0 < ds.y a := hν'.2.2
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hGs' : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | ⟨h, -⟩
    · linarith
    · exact h.ge
  have hρ0 : 0 ≤ κ / d.m := div_nonneg hκ0 hm.le
  have he0 : 0 ≤ C₁ * (κ / d.m) := mul_nonneg hC₁.le hρ0
  have he1 : C₁ * (κ / d.m) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hρ2 hC₁.le
    rwa [mul_one_div_cancel hC₁.ne'] at this
  have he2 : C₁ * (κ / d.m) ≤ (1 - q) / 2 := by
    have := mul_le_mul_of_nonneg_left hρ3 hC₁.le
    have h2 : C₁ * ((1 - q) / (2 * C₁)) = (1 - q) / 2 := by field_simp
    rwa [h2] at this
  -- the Markov rows of `d` and of the restored state
  obtain ⟨-, -, -, -, -, hmk, -⟩ := resp_markov hH.1 hH.2 d hm hβ hroot hG ⟨hq, hq1⟩ hQ
  have hQ' : OpNormLe (analyticQ ds.G ds.β) ((1 + q) / 2) := by
    have h := rootFixed_op_add he0 hq hQop hQ
    rw [sub_add_cancel] at h
    exact rootFixed_op_mono (add_nonneg he0 hq) (by linarith) h
  obtain ⟨-, -, -, -, -, hmk', -⟩ := resp_markov hHΔ.1 hHΔ.2 ds hm hβ hν' rfl
    (q := (1 + q) / 2) ⟨by linarith, by linarith⟩ hQ'
  -- the block bounds at the decay `p_{IJ} = (1 + dist_grid(I, J))^{−65}`
  have hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * (kMat ds - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * (κ / d.m) * rootFixed_P cg 65 I J) := fun I J => by
    refine rootFixed_op_mono (by positivity) ?_ (hKgrid I J)
    have h0 : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
    have h1 : (1 + (cellDist cg I J : ℝ)) ^ (65 : ℕ) ≤
        (1 + (cellDist cg I J : ℝ)) ^ (((k : ℝ) + 10) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (120 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    unfold rootFixed_P
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left he0 (by positivity) h1
  have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
    rw [show 8 * k = 2 * (4 * k) by ring]
    exact hJ
  have hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) *
        Real.sqrt (chi * Hn) * rootFixed_P cg 65 I J) := fun I J => by
    have h := rootCorrect_ref_block d cg hm hβ hy hGs hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0 (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0) h
  -- the cell masses
  have hcm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ chi := fun I => by
    have := (hmass I).2
    unfold CellGrid.cellMass at this
    rwa [← Finset.sum_filter] at this
  have hsq : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I =>
    (hcm I).trans (by nlinarith [Real.sq_sqrt hchi.le, Real.sqrt_nonneg chi])
  have hdm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x = ∑ x ∈ Probe.cellSet cg I,
      Real.sqrt (d.mass x) ^ 2 := fun I =>
    Finset.sum_congr rfl fun x _ => (Real.sq_sqrt (by
      have := hy x
      unfold RespData.mass
      have : 0 < d.h := div_pos hβ hm
      positivity)).symm
  have hsq' : ∀ I, ∑ x ∈ Probe.cellSet cg I, ds.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I => by
    have hmink := transferForm_mink (Probe.cellSet cg I) (fun x => Real.sqrt (d.mass x))
      (fun x => Real.sqrt (ds.mass x) - Real.sqrt (d.mass x)) (A := Real.sqrt chi)
      (B := C₁ * (κ / d.m)) (Real.sqrt_nonneg _) he0
      (by rw [← hdm I]; exact (hcm I).trans (Real.sq_sqrt hchi.le).symm.le) (hmassc I)
    have hmass' : ∀ x, 0 < ds.mass x := fun x => by
      have := hy' x
      unfold RespData.mass
      have : 0 < ds.h := div_pos hβ hm
      positivity
    have e1 : ∑ x ∈ Probe.cellSet cg I, ds.mass x = ∑ x ∈ Probe.cellSet cg I,
        (Real.sqrt (d.mass x) + (Real.sqrt (ds.mass x) - Real.sqrt (d.mass x))) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [add_sub_cancel, Real.sq_sqrt (hmass' x).le]
    rw [e1]
    refine hmink.trans ?_
    have := Real.sqrt_nonneg chi
    nlinarith
  have hcore := transferForm_core d ds cg hm hβ rfl rfl hy hy' hGs hGs' hmk hmk'
    (transferForm_surj cg.cx hcomp.1) (transferForm_surj cg.cy hcomp.2) hox hoy
    (C₁ * (κ / d.m)) (Real.sqrt chi + 1)
    ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) he0 hA0 hBK0 hΔ hK
    hsq hsq' hmassc f
  refine hcore.trans (le_of_eq ?_)
  ring

end Main

end Anderson2D.Return

namespace Anderson2D.Return

open Anderson2D.Host

/-- (10.10) at the restored root (§10.2.3), with `C_log` fixed before the operator bound `A_n`:
`|fᵀ𝓛^#f − (𝒯f)ᵀ𝓛(𝒯f)| ≤ C_*ρ 𝒟_{c^#}(f)`, on a grid whose arcs are labelled in cyclic
order. -/
theorem transfer_form' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn b τ α Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < b → b ≤ 1 / 200 →
      0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
      0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ Clog : ℝ, ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → Clog * Real.log (Real.exp 1 * d.m) ≤ T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        ∀ f : Site l → ℝ, |f ⬝ᵥ (ds.Lap *ᵥ f) -
            cg.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ cg.jumpMap d.mass ds.mass f)| ≤
          C * (κ / d.m) * cg.form ds.mass f := by
  intro k S hk hSm hS1 q Hn b τ α Cpol cvol hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  obtain ⟨Clog₁, hRA⟩ := root_correct' κm κp clo chi hκ hc k S hk hSm hS1 1 q Hn b τ α Cpol cvol
    one_pos hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  refine ⟨Clog₁, fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hR⟩ := hRA An hAn
  have hκm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  have hchi : 0 < chi := lt_of_lt_of_le hc.1 hc.2
  have hc₀ : 0 < κm / (2 * (κm + κp + 1)) := by positivity
  have hBK0 : 0 ≤ (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := by
    positivity
  have hA0 : 0 ≤ Real.sqrt chi + 1 := by positivity
  have hu0 : 0 ≤ Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn) := add_nonneg hA0 hBK0
  refine ⟨C₁ * (16 + 64 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) +
      32 * (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) ^ 2),
    min s₁ (min (1 / C₁) ((1 - q) / (2 * C₁))), m₁,
    mul_pos hC₁ (by nlinarith [sq_nonneg (Real.sqrt chi + 1 +
      (2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn))]),
    lt_min hs₁ (lt_min (by positivity) (div_pos (by linarith) (by positivity))), ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs ν' hν' ds f
  have hρ1 : κ / d.m ≤ s₁ := hκs.trans (min_le_left _ _)
  have hρ2 : κ / d.m ≤ 1 / C₁ := hκs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : κ / d.m ≤ (1 - q) / (2 * C₁) :=
    hκs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, hrest⟩ := hR l H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hρ1
  obtain ⟨-, -, -, -, -, hKgrid, hQop, hmassc, -, -⟩ := hrest ν' hν'
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, -, -, -⟩ := id hTH
  obtain ⟨hQ, -, hJ, -⟩ := hpre
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hy' : ∀ a, 0 < ds.y a := hν'.2.2
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hGs' : ds.Gᵀ = ds.G := transferSquares_G_symm hHΔ
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | ⟨h, -⟩
    · linarith
    · exact h.ge
  have hρ0 : 0 ≤ κ / d.m := div_nonneg hκ0 hm.le
  have he0 : 0 ≤ C₁ * (κ / d.m) := mul_nonneg hC₁.le hρ0
  have he1 : C₁ * (κ / d.m) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hρ2 hC₁.le
    rwa [mul_one_div_cancel hC₁.ne'] at this
  have he2 : C₁ * (κ / d.m) ≤ (1 - q) / 2 := by
    have := mul_le_mul_of_nonneg_left hρ3 hC₁.le
    have h2 : C₁ * ((1 - q) / (2 * C₁)) = (1 - q) / 2 := by field_simp
    rwa [h2] at this
  -- the Markov rows of `d` and of the restored state
  obtain ⟨-, -, -, -, -, hmk, -⟩ := resp_markov hH.1 hH.2 d hm hβ hroot hG ⟨hq, hq1⟩ hQ
  have hQ' : OpNormLe (analyticQ ds.G ds.β) ((1 + q) / 2) := by
    have h := rootFixed_op_add he0 hq hQop hQ
    rw [sub_add_cancel] at h
    exact rootFixed_op_mono (add_nonneg he0 hq) (by linarith) h
  obtain ⟨-, -, -, -, -, hmk', -⟩ := resp_markov hHΔ.1 hHΔ.2 ds hm hβ hν' rfl
    (q := (1 + q) / 2) ⟨by linarith, by linarith⟩ hQ'
  -- the block bounds at the decay `p_{IJ} = (1 + dist_grid(I, J))^{−65}`
  have hΔ : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * (kMat ds - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * (κ / d.m) * rootFixed_P cg 65 I J) := fun I J => by
    refine rootFixed_op_mono (by positivity) ?_ (hKgrid I J)
    have h0 : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
    have h1 : (1 + (cellDist cg I J : ℝ)) ^ (65 : ℕ) ≤
        (1 + (cellDist cg I J : ℝ)) ^ (((k : ℝ) + 10) / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (120 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    unfold rootFixed_P
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left he0 (by positivity) h1
  have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
    rw [show 8 * k = 2 * (4 * k) by ring]
    exact hJ
  have hK : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) *
        Real.sqrt (chi * Hn) * rootFixed_P cg 65 I J) := fun I J => by
    have h := rootCorrect_ref_block d cg hm hβ hy hGs hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0 (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0) h
  -- the cell masses
  have hcm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ chi := fun I => by
    have := (hmass I).2
    unfold CellGrid.cellMass at this
    rwa [← Finset.sum_filter] at this
  have hsq : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I =>
    (hcm I).trans (by nlinarith [Real.sq_sqrt hchi.le, Real.sqrt_nonneg chi])
  have hdm : ∀ I, ∑ x ∈ Probe.cellSet cg I, d.mass x = ∑ x ∈ Probe.cellSet cg I,
      Real.sqrt (d.mass x) ^ 2 := fun I =>
    Finset.sum_congr rfl fun x _ => (Real.sq_sqrt (by
      have := hy x
      unfold RespData.mass
      have : 0 < d.h := div_pos hβ hm
      positivity)).symm
  have hsq' : ∀ I, ∑ x ∈ Probe.cellSet cg I, ds.mass x ≤ (Real.sqrt chi + 1) ^ 2 := fun I => by
    have hmink := transferForm_mink (Probe.cellSet cg I) (fun x => Real.sqrt (d.mass x))
      (fun x => Real.sqrt (ds.mass x) - Real.sqrt (d.mass x)) (A := Real.sqrt chi)
      (B := C₁ * (κ / d.m)) (Real.sqrt_nonneg _) he0
      (by rw [← hdm I]; exact (hcm I).trans (Real.sq_sqrt hchi.le).symm.le) (hmassc I)
    have hmass' : ∀ x, 0 < ds.mass x := fun x => by
      have := hy' x
      unfold RespData.mass
      have : 0 < ds.h := div_pos hβ hm
      positivity
    have e1 : ∑ x ∈ Probe.cellSet cg I, ds.mass x = ∑ x ∈ Probe.cellSet cg I,
        (Real.sqrt (d.mass x) + (Real.sqrt (ds.mass x) - Real.sqrt (d.mass x))) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [add_sub_cancel, Real.sq_sqrt (hmass' x).le]
    rw [e1]
    refine hmink.trans ?_
    have := Real.sqrt_nonneg chi
    nlinarith
  have hcore := transferForm_core d ds cg hm hβ rfl rfl hy hy' hGs hGs' hmk hmk'
    (transferForm_surj cg.cx hcomp.1) (transferForm_surj cg.cy hcomp.2) hox hoy
    (C₁ * (κ / d.m)) (Real.sqrt chi + 1)
    ((2 / (κm / (2 * (κm + κp + 1)))) ^ (8 * k) * Real.sqrt (chi * Hn)) he0 hA0 hBK0 hΔ hK
    hsq hsq' hmassc f
  refine hcore.trans (le_of_eq ?_)
  ring

end Anderson2D.Return
