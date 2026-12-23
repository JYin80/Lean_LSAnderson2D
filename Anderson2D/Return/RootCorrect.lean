module

public import Anderson2D.Return.RootFixed
public import Anderson2D.Return.TransferData

/-!
# The root correction, §10.2.3

The restored matrix has a unique positive root; the correction is a fixed point of the correction
map, and the restored data satisfy (10.9) with `ρ = κ/𝔪`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

section Crude

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- An entry is bounded by the operator norm. -/
theorem rootCorrect_entry {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hM : OpNormLe M t)
    (ht : 0 ≤ t) (u v : Site l) : ‖M u v‖ ≤ t := by
  have h := hM (Pi.single v 1)
  rw [mulVec_single_one] at h
  have h1 : ∑ a, ‖(Pi.single v (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h1, mul_one] at h
  have h2 : ‖M u v‖ ^ 2 ≤ t ^ 2 := by
    refine le_trans ?_ h
    have := Finset.single_le_sum (f := fun a => ‖(M.col v) a‖ ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ u)
    simpa using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by norm_num)).1 h2

/-- The crude operator bound `‖M‖ ≤ |Λ| max|M_ab|`. -/
theorem rootCorrect_op_crude {M : Matrix (Site l) (Site l) ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ a b, ‖M a b‖ ≤ η) : OpNormLe M ((Fintype.card (Site l) : ℝ) * η) := by
  refine transferSquares_schur M _ (by positivity) (fun a => ?_) (fun b => ?_)
  · calc ∑ b, ‖M a b‖ ≤ ∑ _b : Site l, η := Finset.sum_le_sum fun b _ => h a b
      _ = _ := by simp
  · calc ∑ a, ‖M a b‖ ≤ ∑ _a : Site l, η := Finset.sum_le_sum fun a _ => h a b
      _ = _ := by simp

/-- The crude bound `‖v‖_{4,c} ≤ |Λ| max|v|/c_min` for `c_min ≤ 1`. -/
theorem rootCorrect_w4_crude (c : Site l → ℝ) (hc : ∀ a, 0 < c a) {cm η : ℝ} (hcm : 0 < cm)
    (hcm1 : cm ≤ 1) (hcl : ∀ a, cm ≤ c a) (hη : 0 ≤ η) (v : Site l → ℂ) (hv : ∀ a, ‖v a‖ ≤ η) :
    wNorm 4 c v ≤ (Fintype.card (Site l) : ℝ) * η / cm := by
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have h4 : wNorm 4 c v ^ 4 ≤ (N * η / cm) ^ 4 := by
    rw [transferSquares_w4_pow c hc]
    calc ∑ a, ‖v a‖ ^ 4 / c a ≤ ∑ _a : Site l, η ^ 4 / cm := Finset.sum_le_sum fun a _ =>
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hv a) 4) hcm (hcl a)
      _ = N * (η ^ 4 / cm) := by simp [hN]
      _ ≤ (N * η / cm) ^ 4 := by
          rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
          have h1 : cm ^ 4 ≤ cm := by
            calc cm ^ 4 = cm * cm ^ 3 := by ring
              _ ≤ cm * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hcm.le hcm1) hcm.le
              _ = cm := mul_one cm
          have h2 : N ≤ N ^ 4 := by
            calc N = N ^ 1 := (pow_one N).symm
              _ ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
          calc N * (η ^ 4 / cm) * cm ^ 4 = N * η ^ 4 * (cm ^ 4 / cm) := by ring
            _ ≤ N * η ^ 4 * 1 := by
                gcongr
                rw [div_le_one hcm]
                exact h1
            _ ≤ N ^ 4 * η ^ 4 := by nlinarith [pow_nonneg hη 4]
  exact (pow_le_pow_iff_left₀ (transferSquares_w4_nonneg c hc v) (by positivity)
    (by norm_num)).1 h4

/-- The torus distance is at most `L`. -/
theorem rootCorrect_torus_le (a b : Site l) : (torusDist a b : ℝ) ≤ l := by
  have h : ∀ x y : ZMod l, cyclicDist x y ≤ l := fun x y =>
    (min_le_left _ _).trans (ZMod.val_lt (x - y)).le
  have : torusDist a b ≤ l := max_le (h _ _) (h _ _)
  exact_mod_cast this

/-- Cells of a grid of arcs in cyclic order comparable to `ℓ ≥ 1` are at grid distance
`≤ (L + κ₊ℓ)/(κ₋ℓ) ≤ K₀L`, `K₀ = 1 + (1 + κ₊)/κ₋`. -/
theorem rootCorrect_cellDist_le (cg : CellGrid l)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp ℓ : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hℓ : 1 ≤ ℓ) (hG : cg.Comparable κm κp ℓ)
    (u v : Site l) :
    1 + (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ (1 + (1 + κp) / κm) * l := by
  have h1 := transferSquares_cell_far cg hox hoy hκ (by linarith) hG u v
  have h2 := rootCorrect_torus_le u v
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have h3 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) * κm ≤ l + κp := by
    have h4 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) * κm * ℓ ≤ (l + κp) * ℓ := by
      nlinarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have h5 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ (l + κp) / κm := by
    rw [le_div_iff₀ hκ]
    exact h3
  have h6 : (l + κp) / κm ≤ (1 + κp) / κm * l := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκ]
    nlinarith
  nlinarith

/-- `e^{−X²}e^{NX} ≤ a` once `X ≥ N + |log a| + 1`. -/
theorem rootCorrect_tiny (X a : ℝ) (N : ℕ) (ha : 0 < a) (hX : (N : ℝ) + |Real.log a| + 1 ≤ X) :
    Real.exp (-X ^ 2) * Real.exp X ^ N ≤ a := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_log ha]
  refine Real.exp_le_exp.2 ?_
  have h1 := neg_abs_le (Real.log a)
  have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h3 : 0 ≤ |Real.log a| := abs_nonneg _
  nlinarith

end Crude

section Reference

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- `β|G_xz|² = √c_x √c_z D_xz` (5.9). -/
theorem rootCorrect_K_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (x z : Site l) :
    d.β * ‖d.G x z‖ ^ 2 = Real.sqrt (d.mass x) * Real.sqrt (d.mass z) * d.D x z := by
  have hh : 0 < d.h := div_pos hβ hm
  have hyx := hy x
  have hyz := hy z
  have ex : Real.sqrt (d.mass x) = Real.sqrt d.h * d.y x := by
    rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq hyx.le]
  have ez : Real.sqrt (d.mass z) = Real.sqrt d.h * d.y z := by
    rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq hyz.le]
  have hC : ‖d.C x z‖ ^ 2 = d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hyx.le, Real.sq_sqrt hyz.le]
    ring
  have hs : Real.sqrt d.h ^ 2 = d.h := Real.sq_sqrt hh.le
  rw [ex, ez, RespData.D, hC, RespData.mass, RespData.mass]
  have hhd : d.h = d.β / d.m := rfl
  field_simp
  rw [hs, hhd]
  field_simp

/-- `D` is symmetric for symmetric `G`. -/
theorem rootCorrect_D_symm (d : RespData l) (hGs : d.Gᵀ = d.G) (x z : Site l) :
    d.D x z = d.D z x := by
  have hG : d.G x z = d.G z x := by
    conv_rhs => rw [← hGs]
    rfl
  simp only [RespData.D, RespData.C, of_apply, hG]
  ring_nf

/-- `(1 + ρ)^{2n} ≤ 4^n(1 + ρ^{2n})`. -/
theorem rootCorrect_pow_split (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    (1 + ρ) ^ (2 * n) ≤ 4 ^ n * (1 + ρ ^ (2 * n)) := by
  have h1 : 1 + ρ ≤ 2 * max 1 ρ := by
    have := le_max_left 1 ρ
    have := le_max_right 1 ρ
    linarith
  have h2 : max 1 ρ ^ (2 * n) ≤ 1 + ρ ^ (2 * n) := by
    rcases le_total 1 ρ with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h, one_pow]
      linarith [pow_nonneg hρ (2 * n)]
  calc (1 + ρ) ^ (2 * n) ≤ (2 * max 1 ρ) ^ (2 * n) :=
        pow_le_pow_left₀ (by linarith) h1 _
    _ = 4 ^ n * max 1 ρ ^ (2 * n) := by rw [mul_pow, pow_mul]; norm_num
    _ ≤ 4 ^ n * (1 + ρ ^ (2 * n)) := by gcongr

/-- (5.10): `∫_b c_b ρ_ab^{2j} D_ab² ≤ J_j`. -/
theorem rootCorrect_J_le (d : RespData l) (j : ℕ) (a : Site l) :
    ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2 ≤ d.J j := by
  unfold RespData.J
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- The reference row bound of §10.2.3 from `J₀ + J_n ≤ H_n` and the cell masses:
`∑_{z ∈ J} c_z D_xz ≤ (2/c₀)^n √(χ H_n) p_n(I_x, J)`, `c₀ = κ₋/(2(κ₋ + κ₊ + 1))`. -/
theorem rootCorrect_ref_row (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hG : cg.Comparable κm κp (ellOf d))
    (n : ℕ) (Hn chi : ℝ) (hJ : d.J 0 + d.J n ≤ Hn)
    (hchi : ∀ I, cg.cellMass d.mass I ≤ chi) (hc : ∀ a, 0 < d.mass a)
    (x : Site l) (J : Fin cg.k₁ × Fin cg.k₂) :
    ∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z ≤
      (2 / (κm / (2 * (κm + κp + 1)))) ^ n * Real.sqrt (chi * Hn) *
        rootFixed_P cg n (cg.cell x) J := by
  set c₀ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  set g : ℝ := (cellDist cg (cg.cell x) J : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b => by
    unfold RespData.D
    have := hc a
    have := hc b
    positivity
  have hρ0 : ∀ z, 0 ≤ d.rho x z := fun z => by unfold RespData.rho; positivity
  -- the lower bound `c₀(1 + g) ≤ 1 + ρ_xz` on `J`
  have hlow : ∀ z ∈ Probe.cellSet cg J, c₀ * (1 + g) ≤ 1 + d.rho x z := fun z hz => by
    have hz' : cg.cell z = J := (Finset.mem_filter.1 hz).2
    have hℓ : 0 < ellOf d := by unfold ellOf; positivity
    have h1 := transferSquares_cell_far cg hox hoy hκ hℓ hG x z
    rw [hz'] at h1
    have h2 : g * κm ≤ d.rho x z + κp := by
      have e : d.rho x z = (torusDist x z : ℝ) / ellOf d := by
        unfold RespData.rho ellOf
        field_simp
      rw [e, ← sub_le_iff_le_add, le_div_iff₀ hℓ]
      nlinarith
    exact transferSquares_rho_lower hκ hκp g _ (hρ0 z) h2
  -- Cauchy–Schwarz with the weights `c`
  set F : ℝ := ∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z * (1 + d.rho x z) ^ n with hF
  have hstep : ∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z ≤ F / (c₀ * (1 + g)) ^ n := by
    rw [hF, Finset.sum_div]
    refine Finset.sum_le_sum fun z hz => ?_
    have h1 := hlow z hz
    have hp : 0 < (c₀ * (1 + g)) ^ n := by positivity
    rw [le_div_iff₀ hp]
    have h2 : (c₀ * (1 + g)) ^ n ≤ (1 + d.rho x z) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    have h3 : 0 ≤ d.mass z * d.D x z := mul_nonneg (hc z).le (hD0 x z)
    exact mul_le_mul_of_nonneg_left h2 h3
  have hCS : F ≤ Real.sqrt (∑ z ∈ Probe.cellSet cg J, d.mass z) *
      Real.sqrt (∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z ^ 2 * (1 + d.rho x z) ^ (2 * n))
      := by
    rw [hF]
    have := Real.sum_mul_le_sqrt_mul_sqrt (Probe.cellSet cg J) (fun z => Real.sqrt (d.mass z))
      (fun z => Real.sqrt (d.mass z) * d.D x z * (1 + d.rho x z) ^ n)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (hc z).le]
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        exact Real.sq_sqrt (hc z).le
      · congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (hc z).le, ← pow_mul, mul_comm n 2]
  have hmass : ∑ z ∈ Probe.cellSet cg J, d.mass z ≤ chi := by
    refine le_trans (le_of_eq ?_) (hchi J)
    rw [CellGrid.cellMass, Probe.cellSet, Finset.sum_filter]
  have hmom : ∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z ^ 2 * (1 + d.rho x z) ^ (2 * n) ≤
      4 ^ n * Hn := by
    calc ∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z ^ 2 * (1 + d.rho x z) ^ (2 * n)
        ≤ ∑ z, d.mass z * d.D x z ^ 2 * (1 + d.rho x z) ^ (2 * n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => by
            have := hc z
            have := hρ0 z
            positivity
      _ ≤ ∑ z, d.mass z * d.D x z ^ 2 * (4 ^ n * (1 + d.rho x z ^ (2 * n))) :=
          Finset.sum_le_sum fun z _ => by
            have := hc z
            gcongr
            exact rootCorrect_pow_split _ (hρ0 z) n
      _ = 4 ^ n * ((∑ z, d.mass z * d.rho x z ^ (2 * 0) * d.D x z ^ 2) +
            ∑ z, d.mass z * d.rho x z ^ (2 * n) * d.D x z ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
      _ ≤ 4 ^ n * Hn := by
          gcongr
          exact (add_le_add (rootCorrect_J_le d 0 x) (rootCorrect_J_le d n x)).trans hJ
  have hHn : 0 ≤ Hn := by
    have h5 : 0 ≤ 4 ^ n * Hn := le_trans (Finset.sum_nonneg fun z _ => by
      have := hc z
      have := hρ0 z
      positivity) hmom
    exact nonneg_of_mul_nonneg_right (by linarith [h5]) (by positivity : (0 : ℝ) < 4 ^ n)
  have hF2 : F ≤ Real.sqrt chi * (2 ^ n * Real.sqrt Hn) := by
    refine hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hmass) ?_ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    calc Real.sqrt (∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z ^ 2 *
          (1 + d.rho x z) ^ (2 * n)) ≤ Real.sqrt (4 ^ n * Hn) := Real.sqrt_le_sqrt hmom
      _ = 2 ^ n * Real.sqrt Hn := by
          rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  refine hstep.trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine hF2.trans (le_of_eq ?_)
  unfold rootFixed_P
  rw [← hg, Real.sqrt_mul' _ hHn, div_pow, mul_pow]
  field_simp

/-- The reference block bound of §10.2.3: if `|M_xz| ≤ β|G_xz|²` (for `M = Q, K`), then
`‖P_I M P_J‖ ≤ B_K p_n(I, J)`, `B_K = (2/c₀)^n √(χ H_n)`. -/
theorem rootCorrect_ref_block (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hGs : d.Gᵀ = d.G)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hG : cg.Comparable κm κp (ellOf d))
    (n : ℕ) (Hn chi : ℝ) (hJ : d.J 0 + d.J n ≤ Hn)
    (hchi : ∀ I, cg.cellMass d.mass I ≤ chi) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ x z, ‖M x z‖ ≤ d.β * ‖d.G x z‖ ^ 2) (I J : Fin cg.k₁ × Fin cg.k₂) :
    OpNormLe (projOn (Probe.cellSet cg I) * M * projOn (Probe.cellSet cg J))
      ((2 / (κm / (2 * (κm + κp + 1)))) ^ n * Real.sqrt (chi * Hn) * rootFixed_P cg n I J) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have hB0 : 0 ≤ (2 / (κm / (2 * (κm + κp + 1)))) ^ n * Real.sqrt (chi * Hn) := by
    have : 0 < κm / (2 * (κm + κp + 1)) := by positivity
    positivity
  refine rootFixed_wschur _ _ M (fun x z => Real.sqrt (d.mass x) * Real.sqrt (d.mass z) * d.D x z)
    (fun a => Real.sqrt (d.mass a)) _ (fun a => Real.sqrt_pos.2 (hc a))
    (mul_nonneg hB0 (rootFixed_P_pos cg n I J).le)
    (fun x z => (hM x z).trans (le_of_eq (rootCorrect_K_eq d hm hβ hy x z))) ?_ ?_
  · intro x hx
    have hx' : cg.cell x = I := (Finset.mem_filter.1 hx).2
    have h := rootCorrect_ref_row d cg hm hβ hox hoy hκ hκp hG n Hn chi hJ hchi hc x J
    rw [hx'] at h
    calc ∑ z ∈ Probe.cellSet cg J, Real.sqrt (d.mass x) * Real.sqrt (d.mass z) * d.D x z *
          Real.sqrt (d.mass z)
        = Real.sqrt (d.mass x) * ∑ z ∈ Probe.cellSet cg J, d.mass z * d.D x z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have := Real.mul_self_sqrt (hc z).le
          linear_combination (Real.sqrt (d.mass x) * d.D x z) * this
      _ ≤ Real.sqrt (d.mass x) * ((2 / (κm / (2 * (κm + κp + 1)))) ^ n *
            Real.sqrt (chi * Hn) * rootFixed_P cg n I J) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = _ := by ring
  · intro z hz
    have hz' : cg.cell z = J := (Finset.mem_filter.1 hz).2
    have h := rootCorrect_ref_row d cg hm hβ hox hoy hκ hκp hG n Hn chi hJ hchi hc z I
    rw [hz', rootFixed_P_comm] at h
    calc ∑ x ∈ Probe.cellSet cg I, Real.sqrt (d.mass x) * Real.sqrt (d.mass z) * d.D x z *
          Real.sqrt (d.mass x)
        = Real.sqrt (d.mass z) * ∑ x ∈ Probe.cellSet cg I, d.mass x * d.D z x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have := Real.mul_self_sqrt (hc x).le
          rw [rootCorrect_D_symm d hGs x z]
          linear_combination (Real.sqrt (d.mass z) * d.D z x) * this
      _ ≤ Real.sqrt (d.mass z) * ((2 / (κm / (2 * (κm + κp + 1)))) ^ n *
            Real.sqrt (chi * Hn) * rootFixed_P cg n I J) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = _ := by ring

end Reference

section Passage

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The projection on an empty cell vanishes. -/
theorem rootCorrect_proj_empty (cg : CellGrid l) (I : Fin cg.k₁ × Fin cg.k₂)
    (h : ¬∃ x, cg.cell x = I) : projOn (Probe.cellSet cg I) = 0 := by
  ext a b
  simp only [projOn, Probe.cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have : cg.cell a ≠ I := fun h' => h ⟨a, h'⟩
  simp [this, diagonal_apply]

/-- The entries of `R X R`. -/
theorem rootCorrect_RXR (d : RespData l) (X : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    (Rmat d * X * Rmat d) a b =
      ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * X a b * ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) := by
  simp only [Rmat, diagonal_mul, mul_diagonal]

/-- `c₀(1 + dist_grid(I_a, I_b)) ≤ 1 + ρ_ab`, `c₀ = κ₋/(2(κ₋ + κ₊ + 1))`, on a grid of arcs in
cyclic order comparable to `ℓ`. -/
theorem rootCorrect_rho_low (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hG : cg.Comparable κm κp (ellOf d)) (a b : Site l) :
    κm / (2 * (κm + κp + 1)) * (1 + (cellDist cg (cg.cell a) (cg.cell b) : ℝ)) ≤
      1 + d.rho a b := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hℓ : 0 < ellOf d := by unfold ellOf; positivity
  have hρ0 : 0 ≤ d.rho a b := by unfold RespData.rho; positivity
  have h1 := transferSquares_cell_far cg hox hoy hκ hℓ hG a b
  have h2 : (cellDist cg (cg.cell a) (cg.cell b) : ℝ) * κm ≤ d.rho a b + κp := by
    have e : d.rho a b = (torusDist a b : ℝ) / ellOf d := by
      unfold RespData.rho ellOf
      field_simp
    rw [e, ← sub_le_iff_le_add, le_div_iff₀ hℓ]
    nlinarith
  exact transferSquares_rho_lower hκ hκp _ _ hρ0 h2

/-- The passage of the mixed cell bound from the patches to the restored resolvent:
`‖P_I RG^bR P_K‖_{4/3,c→4,c} ≤ (L₀ + 1)p_e(I, K)` when every patch satisfies it with `L₀` on its
own cell rows and `G^b` is `ε`-close to the patch resolvent on those rows. -/
theorem rootCorrect_glob_C (d : RespData l) (cg : CellGrid l) (hc : ∀ a, 0 < d.mass a)
    (Gb : Matrix (Site l) (Site l) ℂ) (Gp : Site l → Matrix (Site l) (Site l) ℂ) (e : ℕ)
    (L₀ Y ε cm P0 : ℝ) (hL₀ : 0 ≤ L₀) (hY : 0 ≤ Y) (hε : 0 ≤ ε) (hcm : 0 < cm) (hcm1 : cm ≤ 1)
    (hcl : ∀ a, cm ≤ d.mass a) (hRy : ∀ a, d.β * d.y a ≤ Y) (hRy0 : ∀ a, 0 ≤ d.β * d.y a)
    (hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg e (cg.cell x) K * wNorm (4 / 3) d.mass w)
    (hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v, ‖Gb u v - Gp x u v‖ ≤ ε)
    (hP0 : ∀ u v, P0 ≤ rootFixed_P cg e (cg.cell u) (cg.cell v))
    (htiny : (Fintype.card (Site l) : ℝ) ^ 2 * (Y * ε) / cm ^ 2 ≤ P0)
    (I K : Fin cg.k₁ × Fin cg.k₂) (w : Site l → ℂ) (hw : ∀ a ∉ Probe.cellSet cg K, w a = 0) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
      (L₀ + 1) * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w := by
  have hW0 := transferSquares_wp_nonneg (4 / 3) d.mass hc w
  have hPIK := (rootFixed_P_pos cg e I K).le
  by_cases hI : ∃ x, cg.cell x = I
  swap
  · rw [rootCorrect_proj_empty cg I hI, zero_mulVec, transferSquares_w4_zero]
    exact mul_nonneg (mul_nonneg (by linarith) hPIK) hW0
  obtain ⟨x, hx⟩ := hI
  by_cases hK : ∃ v, cg.cell v = K
  swap
  · have hw0 : w = 0 := funext fun a => hw a (by
      simp only [Probe.cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hK ⟨a, h⟩)
    have h0 : wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) = 0
        := by rw [hw0, mulVec_zero, mulVec_zero, transferSquares_w4_zero]
    rw [h0]
    exact mul_nonneg (mul_nonneg (by linarith) hPIK) hW0
  obtain ⟨v₀, hv₀⟩ := hK
  set N : Matrix (Site l) (Site l) ℂ :=
    projOn (Probe.cellSet cg I) * (Rmat d * (Gb - Gp x) * Rmat d) with hN
  have hsplit : projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w) =
      projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gp x * Rmat d) *ᵥ w) + N *ᵥ w := by
    rw [hN, mulVec_mulVec, mulVec_mulVec, ← add_mulVec]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hNe : ∀ a b, ‖N a b‖ ≤ Y * ε := fun a b => by
    rw [hN, projOn, diagonal_mul, rootCorrect_RXR]
    by_cases ha : a ∈ Probe.cellSet cg I
    · have ha' : cg.cell a = cg.cell x := by
        rw [hx]
        exact (Finset.mem_filter.1 ha).2
      simp only [ha, ite_true, one_mul, Matrix.sub_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := hrest x a ha' b
      have h2 : Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) ≤ Y := by
        rw [← Real.sqrt_mul (hRy0 a)]
        calc Real.sqrt (d.β * d.y a * (d.β * d.y b)) ≤ Real.sqrt (Y * Y) :=
              Real.sqrt_le_sqrt (mul_le_mul (hRy a) (hRy b) (hRy0 b) hY)
          _ = Y := Real.sqrt_mul_self hY
      calc Real.sqrt (d.β * d.y a) * ‖Gb a b - Gp x a b‖ * Real.sqrt (d.β * d.y b)
          = Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) * ‖Gb a b - Gp x a b‖ := by ring
        _ ≤ Y * ε := mul_le_mul h2 h1 (norm_nonneg _) hY
    · simp only [ha, ite_false, zero_mul, norm_zero]
      positivity
  rw [hsplit]
  refine (transferSquares_w4_add d.mass hc _ _).trans ?_
  have h1 := hpC x K w hw
  rw [hx] at h1
  have h2 := rootFixed_crude_mixed d.mass hc cm hcm hcm1 hcl N (Y * ε) (by positivity) hNe w
  have h3 : P0 ≤ rootFixed_P cg e I K := by
    have := hP0 x v₀
    rwa [hx, hv₀] at this
  have h4 : (Fintype.card (Site l) : ℝ) ^ 2 * (Y * ε) / cm ^ 2 * wNorm (4 / 3) d.mass w ≤
      rootFixed_P cg e I K * wNorm (4 / 3) d.mass w :=
    mul_le_mul_of_nonneg_right (htiny.trans h3) hW0
  nlinarith

/-- The passage of the local bound: `‖√h(G^b_zz − ν_z)‖_loc ≤ t₁ + t₂` when every patch
satisfies `‖√h(G^{(x)}_zz − ν_z)‖_loc ≤ t₁` and `|Λ|(√h ε)² ≤ t₂²`. -/
theorem rootCorrect_glob_loc (d : RespData l) (cg : CellGrid l) (Gb : Matrix (Site l) (Site l) ℂ)
    (Gp : Site l → Matrix (Site l) (Site l) ℂ) (t₁ t₂ ε : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hploc : ∀ x, LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gp x z z - d.ν z)) t₁)
    (hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v, ‖Gb u v - Gp x u v‖ ≤ ε)
    (htiny : (Fintype.card (Site l) : ℝ) * (Real.sqrt d.h * ε) ^ 2 ≤ t₂ ^ 2) :
    LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gb z z - d.ν z)) (t₁ + t₂) := by
  intro I
  by_cases hI : ∃ x, cg.cell x = I
  swap
  · have : Probe.cellSet cg I = ∅ := by
      ext a
      simp only [Probe.cellSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      exact fun h => hI ⟨a, h⟩
    rw [this, Finset.sum_empty]
    positivity
  obtain ⟨x, hx⟩ := hI
  set A : Site l → ℂ := fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gp x z z - d.ν z)
  set B : Site l → ℂ := fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gb z z - Gp x z z)
  have hAB : (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gb z z - d.ν z)) = A + B := by
    funext z
    simp only [A, B, Pi.add_apply]
    ring
  rw [hAB, ← rootFixed_l2_proj cg I, mulVec_add]
  have hA : l2sq (projOn (Probe.cellSet cg I) *ᵥ A) ≤ t₁ ^ 2 := by
    rw [rootFixed_l2_proj]
    exact hploc x I
  have hB : l2sq (projOn (Probe.cellSet cg I) *ᵥ B) ≤ t₂ ^ 2 := by
    rw [rootFixed_l2_proj]
    refine le_trans ?_ htiny
    calc ∑ a ∈ Probe.cellSet cg I, ‖B a‖ ^ 2 ≤ ∑ _a : Site l, (Real.sqrt d.h * ε) ^ 2 :=
          (Finset.sum_le_sum fun a ha => by
            have ha' : cg.cell a = cg.cell x := by
              rw [hx]
              exact (Finset.mem_filter.1 ha).2
            simp only [B, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hrest x a ha' a) (Real.sqrt_nonneg _)) 2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity)
      _ = _ := by simp
  have h1 := transferSquares_nrm_add (projOn (Probe.cellSet cg I) *ᵥ A)
    (projOn (Probe.cellSet cg I) *ᵥ B)
  have h2 : Real.sqrt (l2sq (projOn (Probe.cellSet cg I) *ᵥ A)) ≤ t₁ := by
    rw [← Real.sqrt_sq ht₁]
    exact Real.sqrt_le_sqrt hA
  have h3 : Real.sqrt (l2sq (projOn (Probe.cellSet cg I) *ᵥ B)) ≤ t₂ := by
    rw [← Real.sqrt_sq ht₂]
    exact Real.sqrt_le_sqrt hB
  have h4 := transferSquares_l2_nonneg (projOn (Probe.cellSet cg I) *ᵥ A +
    projOn (Probe.cellSet cg I) *ᵥ B)
  have h5 : Real.sqrt (l2sq (projOn (Probe.cellSet cg I) *ᵥ A +
      projOn (Probe.cellSet cg I) *ᵥ B)) ≤ t₁ + t₂ := h1.trans (add_le_add h2 h3)
  calc l2sq (projOn (Probe.cellSet cg I) *ᵥ A + projOn (Probe.cellSet cg I) *ᵥ B)
      = Real.sqrt (l2sq (projOn (Probe.cellSet cg I) *ᵥ A +
          projOn (Probe.cellSet cg I) *ᵥ B)) ^ 2 := (Real.sq_sqrt h4).symm
    _ ≤ (t₁ + t₂) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2

/-- The entrywise map `X ↦ (βφ(X_uv))_uv`, `φ(a) = a²` for `Q` and `φ(a) = |a|²` for `K`. -/
def rootCorrect_Fm (β : ℝ) (φ : ℂ → ℂ) (X : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  of fun u v => (β : ℂ) * φ (X u v)

/-- `K = (β|G_uv|²)_uv` in the form `rootCorrect_Fm`. -/
theorem rootCorrect_Fm_K (d : RespData l) :
    kMat d = rootCorrect_Fm d.β (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) d.G := by
  ext u v
  simp [kMat, rootCorrect_Fm]

/-- `|a² − b²| ≤ |a − b|(|a| + |b|)`. -/
theorem rootCorrect_phiQ (a b : ℂ) : ‖a ^ 2 - b ^ 2‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

/-- `||a|² − |b|²| ≤ |a − b|(|a| + |b|)`. -/
theorem rootCorrect_phiK (a b : ℂ) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ + ‖b‖)]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

/-- The passage of the cell blocks of `Q^b − Q` and `K^b − K` (10.17): from
`‖P_{I_x}(F(G^{(x)}) − F_ref)P_J‖ ≤ t₁ p_e` on every patch and `|G^b − G^{(x)}| ≤ ε` on its cell
rows to `‖P_I(F(G^b) − F_ref)P_J‖ ≤ (t₁ + t₂)p_e`. -/
theorem rootCorrect_glob_F (cg : CellGrid l) (β : ℝ) (hβ : 0 < β) (φ : ℂ → ℂ)
    (hφ : ∀ a b, ‖φ a - φ b‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖)) (Fref : Matrix (Site l) (Site l) ℂ)
    (Gb : Matrix (Site l) (Site l) ℂ) (Gp : Site l → Matrix (Site l) (Site l) ℂ) (e : ℕ)
    (t₁ t₂ ε Γ P0 : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hε : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hp : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm β φ (Gp x) - Fref) * projOn (Probe.cellSet cg J))
      (t₁ * rootFixed_P cg e (cg.cell x) J))
    (hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v, ‖Gb u v - Gp x u v‖ ≤ ε)
    (hGb : ∀ u v, ‖Gb u v‖ ≤ Γ)
    (hP0 : ∀ u v, P0 ≤ rootFixed_P cg e (cg.cell u) (cg.cell v))
    (htiny : (Fintype.card (Site l) : ℝ) * (β * (ε * (2 * Γ + ε))) ≤ t₂ * P0)
    (I J : Fin cg.k₁ × Fin cg.k₂) :
    OpNormLe (projOn (Probe.cellSet cg I) * (rootCorrect_Fm β φ Gb - Fref) *
      projOn (Probe.cellSet cg J)) ((t₁ + t₂) * rootFixed_P cg e I J) := by
  have hPIJ := (rootFixed_P_pos cg e I J).le
  by_cases hI : ∃ x, cg.cell x = I
  swap
  · rw [rootCorrect_proj_empty cg I hI, Matrix.zero_mul, Matrix.zero_mul]
    exact rootFixed_op_zero _
  by_cases hJ : ∃ v, cg.cell v = J
  swap
  · rw [rootCorrect_proj_empty cg J hJ, Matrix.mul_zero]
    exact rootFixed_op_zero _
  obtain ⟨x, hx⟩ := hI
  obtain ⟨v₀, hv₀⟩ := hJ
  have hsplit : projOn (Probe.cellSet cg I) * (rootCorrect_Fm β φ Gb - Fref) *
      projOn (Probe.cellSet cg J) =
      projOn (Probe.cellSet cg I) * (rootCorrect_Fm β φ (Gp x) - Fref) *
        projOn (Probe.cellSet cg J) +
      projOn (Probe.cellSet cg I) * (rootCorrect_Fm β φ Gb - rootCorrect_Fm β φ (Gp x)) *
        projOn (Probe.cellSet cg J) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit, add_mul]
  refine rootFixed_op_add (mul_nonneg ht₁ hPIJ) (mul_nonneg ht₂ hPIJ) ?_ ?_
  · have := hp x J
    rwa [hx] at this
  · have hη : 0 ≤ β * (ε * (2 * Γ + ε)) := by positivity
    have hent : ∀ a b, ‖(projOn (Probe.cellSet cg I) *
        (rootCorrect_Fm β φ Gb - rootCorrect_Fm β φ (Gp x)) *
        projOn (Probe.cellSet cg J)) a b‖ ≤ β * (ε * (2 * Γ + ε)) := fun a b => by
      rw [transferSquares_block_apply]
      by_cases ha : a ∈ Probe.cellSet cg I
      · have ha' : cg.cell a = cg.cell x := by
          rw [hx]
          exact (Finset.mem_filter.1 ha).2
        have h1 := hrest x a ha' b
        have h2 : ‖Gp x a b‖ ≤ Γ + ε := by
          have := norm_sub_norm_le (Gp x a b) (Gb a b)
          rw [norm_sub_rev] at this
          linarith [hGb a b]
        have h3 : ‖φ (Gb a b) - φ (Gp x a b)‖ ≤ ε * (2 * Γ + ε) :=
          (hφ _ _).trans (mul_le_mul h1 (by linarith [hGb a b]) (by positivity) hε)
        simp only [ha, ite_true, one_mul, Matrix.sub_apply, rootCorrect_Fm, of_apply]
        rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
        split_ifs
        · rw [norm_one, mul_one]
          exact mul_le_mul_of_nonneg_left h3 hβ.le
        · rw [norm_zero, mul_zero]
          exact hη
      · simp only [ha, ite_false, zero_mul, norm_zero]
        exact hη
    refine rootFixed_op_mono (by positivity) ?_ (rootCorrect_op_crude hη hent)
    have h3 : P0 ≤ rootFixed_P cg e I J := by
      have := hP0 x v₀
      rwa [hx, hv₀] at this
    exact htiny.trans (mul_le_mul_of_nonneg_left h3 ht₂)

/-- The passage of the column bound: from `‖(1 + ρ_{·x})⁴ RG^{(x)}e_x‖_{4,c} ≤ D₄ √Im G^{(x)}_xx`
on every patch, `|G^b − G^{(x)}| ≤ ε` on the cell rows of `x` and `ε ≤ y_l ≤ Im G^b_xx` to
`‖P_K RG^be_x‖_{4,c} ≤ (√2 D₄/c₀⁴ + 1) √Im G^b_xx p_4(K, I_x)`. -/
theorem rootCorrect_glob_col (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hc : ∀ a, 0 < d.mass a)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hG : cg.Comparable κm κp (ellOf d))
    (Gb : Matrix (Site l) (Site l) ℂ) (Gp : Site l → Matrix (Site l) (Site l) ℂ)
    (hGs : Gbᵀ = Gb) (hGps : ∀ x, (Gp x)ᵀ = Gp x) (D₄ Y ε cm yl P0 : ℝ) (hD₄ : 0 ≤ D₄)
    (hε : 0 ≤ ε) (hcm : 0 < cm) (hcm1 : cm ≤ 1) (hcl : ∀ a, cm ≤ d.mass a)
    (hRy : ∀ a, d.β * d.y a ≤ Y)
    (hpcol : ∀ x, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ 4 : ℝ) *
      ((Rmat d * Gp x) *ᵥ Pi.single x 1) a) ≤ D₄ * Real.sqrt (Gp x x x).im)
    (hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v, ‖Gb u v - Gp x u v‖ ≤ ε)
    (hεy : ε ≤ yl) (hyl : ∀ x, yl ≤ (Gb x x).im)
    (hP0 : ∀ u v, P0 ≤ rootFixed_P cg 4 (cg.cell u) (cg.cell v)) (hP0nn : 0 ≤ P0)
    (htiny : (Fintype.card (Site l) : ℝ) * (Real.sqrt Y * ε) / cm ≤ Real.sqrt yl * P0)
    (x : Site l) (K : Fin cg.k₁ × Fin cg.k₂) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ ((Rmat d * Gb) *ᵥ Pi.single x 1)) ≤
      (Real.sqrt 2 * D₄ / (κm / (2 * (κm + κp + 1))) ^ 4 + 1) *
        Real.sqrt (Gb x x).im * rootFixed_P cg 4 K (cg.cell x) := by
  set c₀ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hPK := (rootFixed_P_pos cg 4 K (cg.cell x)).le
  have hyb0 : 0 ≤ Real.sqrt (Gb x x).im := Real.sqrt_nonneg _
  by_cases hK : ∃ v, cg.cell v = K
  swap
  · rw [rootCorrect_proj_empty cg K hK, zero_mulVec, transferSquares_w4_zero]
    positivity
  obtain ⟨v₀, hv₀⟩ := hK
  set z : Site l → ℂ := (Rmat d * Gp x) *ᵥ Pi.single x 1 with hz
  set r : Site l → ℂ := (Rmat d * (Gb - Gp x)) *ᵥ Pi.single x 1 with hr
  have hsplit : projOn (Probe.cellSet cg K) *ᵥ ((Rmat d * Gb) *ᵥ Pi.single x 1) =
      projOn (Probe.cellSet cg K) *ᵥ z + projOn (Probe.cellSet cg K) *ᵥ r := by
    rw [← mulVec_add, hz, hr, ← add_mulVec]
    congr 2
    rw [Matrix.mul_sub]
    abel
  rw [hsplit]
  refine (transferSquares_w4_add d.mass hc _ _).trans ?_
  -- the patch column, restricted to `K`
  have hGpx : (Gp x x x).im ≤ 2 * (Gb x x).im := by
    have h1 := hrest x x rfl x
    have h2 : (Gp x x x).im - (Gb x x).im ≤ ε := by
      have := Complex.abs_im_le_norm (Gb x x - Gp x x x)
      rw [Complex.sub_im] at this
      have h3 := neg_abs_le ((Gb x x).im - (Gp x x x).im)
      linarith
    linarith [hyl x]
  have hmain : wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ z) ≤
      Real.sqrt 2 * D₄ / c₀ ^ 4 * Real.sqrt (Gb x x).im * rootFixed_P cg 4 K (cg.cell x) := by
    set g : ℝ := (cellDist cg K (cg.cell x) : ℝ) with hg
    have hg0 : 0 ≤ g := Nat.cast_nonneg _
    have hw : ∀ a, ‖(projOn (Probe.cellSet cg K) *ᵥ z) a‖ ≤
        ‖(((1 / (c₀ * (1 + g)) ^ 4 : ℝ) : ℂ) • fun a => (((1 + d.rho a x) ^ 4 : ℝ) : ℂ) * z a) a‖
        := fun a => by
      rw [rootFixed_proj_cell]
      split_ifs with ha
      · have h1 := rootCorrect_rho_low d cg hm hβ hox hoy hκ hκp hG a x
        rw [ha, ← hc₀, ← hg] at h1
        have hρ0 : 0 ≤ d.rho a x := by
          unfold RespData.rho
          have : 0 < d.h := div_pos hβ hm
          positivity
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        have h2 : (c₀ * (1 + g)) ^ 4 ≤ (1 + d.rho a x) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        have h3 : 1 ≤ 1 / (c₀ * (1 + g)) ^ 4 * (1 + d.rho a x) ^ 4 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
          exact h2
        calc ‖z a‖ = 1 * ‖z a‖ := (one_mul _).symm
          _ ≤ (1 / (c₀ * (1 + g)) ^ 4 * (1 + d.rho a x) ^ 4) * ‖z a‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = _ := by ring
      · simp only [norm_zero]
        exact norm_nonneg _
    calc wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ z)
        ≤ wNorm 4 d.mass ((((1 / (c₀ * (1 + g)) ^ 4 : ℝ) : ℂ)) •
            fun a => (((1 + d.rho a x) ^ 4 : ℝ) : ℂ) * z a) :=
          transferSquares_w4_mono d.mass hc _ _ hw
      _ = 1 / (c₀ * (1 + g)) ^ 4 * wNorm 4 d.mass
            (fun a => (((1 + d.rho a x) ^ 4 : ℝ) : ℂ) * z a) := by
          rw [transferSquares_w4_smul d.mass hc, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
      _ ≤ 1 / (c₀ * (1 + g)) ^ 4 * (D₄ * Real.sqrt (Gp x x x).im) :=
          mul_le_mul_of_nonneg_left (hpcol x) (by positivity)
      _ ≤ 1 / (c₀ * (1 + g)) ^ 4 * (D₄ * (Real.sqrt 2 * Real.sqrt (Gb x x).im)) := by
          gcongr
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt hGpx
      _ = _ := by
          unfold rootFixed_P
          rw [← hg, mul_pow]
          field_simp
  -- the remainder
  have hrem : wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ r) ≤
      Real.sqrt (Gb x x).im * rootFixed_P cg 4 K (cg.cell x) := by
    have hent : ∀ a, ‖(projOn (Probe.cellSet cg K) *ᵥ r) a‖ ≤ Real.sqrt Y * ε := fun a => by
      rw [transferSquares_proj_apply]
      split_ifs
      · rw [hr, ← mulVec_mulVec, mulVec_single_one]
        simp only [Rmat, mulVec_diagonal, Matrix.col_apply, Matrix.sub_apply, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h1 : ‖Gb a x - Gp x a x‖ ≤ ε := by
          have e1 : Gb a x = Gb x a := by
            conv_lhs => rw [← hGs]
            rfl
          have e2 : Gp x a x = Gp x x a := by
            conv_lhs => rw [← hGps x]
            rfl
          rw [e1, e2]
          exact hrest x x rfl a
        exact mul_le_mul (Real.sqrt_le_sqrt (hRy a)) h1 (norm_nonneg _) (Real.sqrt_nonneg _)
      · simp only [norm_zero]
        positivity
    refine (rootCorrect_w4_crude d.mass hc hcm hcm1 hcl (by positivity) _ hent).trans
      (htiny.trans ?_)
    have h3 : P0 ≤ rootFixed_P cg 4 K (cg.cell x) := by
      have := hP0 v₀ x
      rwa [hv₀] at this
    exact mul_le_mul (Real.sqrt_le_sqrt (hyl x)) h3 hP0nn (Real.sqrt_nonneg _)
  calc wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ z) +
        wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ r)
      ≤ Real.sqrt 2 * D₄ / c₀ ^ 4 * Real.sqrt (Gb x x).im * rootFixed_P cg 4 K (cg.cell x) +
        Real.sqrt (Gb x x).im * rootFixed_P cg 4 K (cg.cell x) := add_le_add hmain hrem
    _ = _ := by ring

end Passage

section Core

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The difference matrix `(βG(d)_xz G(d′)_xz)_xz` of the correction map, (10.19). -/
def rootCorrect_M (d : RespData l) (X Y : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  of fun x z => (d.β : ℂ) * X x z * Y x z

/-- `βX_xzY_xz = (RXR)_xz(RYR)_xz/(𝔪a_xa_z)`, `a = √c`. -/
theorem rootCorrect_entry_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (X Y : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    (d.β : ℂ) * X x z * Y x z = (Rmat d * X * Rmat d) x z * (Rmat d * Y * Rmat d) x z /
      ((d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) : ℝ) : ℂ) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hyx := hy x
  have hyz := hy z
  have e3 : d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) = d.β * d.y x * d.y z := by
    rw [RespData.mass, RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_mul hh.le,
      Real.sqrt_sq hyx.le, Real.sqrt_sq hyz.le]
    have : Real.sqrt d.h * Real.sqrt d.h = d.h := Real.mul_self_sqrt hh.le
    have hh' : d.m * d.h = d.β := by
      rw [RespData.h]
      field_simp
    linear_combination (d.y x * d.y z * d.m) * this + d.y x * d.y z * hh'
  have e1 : ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) =
      ((d.β * d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ hyx).le]
  have e2 : ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) =
      ((d.β * d.y z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ hyz).le]
  have hne : ((d.β * d.y x * d.y z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (mul_pos hβ hyx) hyz).ne'
  rw [rootCorrect_RXR, rootCorrect_RXR, e3, eq_div_iff hne]
  push_cast at e1 e2 ⊢
  linear_combination (-(X x z * Y x z) * (((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) *
    ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ))) * e1 + (-(X x z * Y x z) * ((d.β : ℂ) * (d.y x : ℂ))) * e2

/-- `√h · √(𝔪β) = β`. -/
theorem rootCorrect_sqrt_hs (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) :
    Real.sqrt d.h * Real.sqrt (d.m * d.β) = d.β := by
  rw [RespData.h, ← Real.sqrt_mul (div_pos hβ hm).le,
    show d.β / d.m * (d.m * d.β) = d.β ^ 2 by field_simp, Real.sqrt_sq hβ.le]

/-- (10.19): `𝓕(u) − 𝓕(v) = M(u, v)(u − v)`, `M(u, v)_xz = βG(u)_xzG(v)_xz`. -/
theorem rootCorrect_corr_diff (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (Gb : Matrix (Site l) (Site l) ℂ) (hGs : Gbᵀ = Gb) (u v : Site l → ℂ)
    (hu : IsUnit (rootFixed_Pd d Gb u).det) (hv : IsUnit (rootFixed_Pd d Gb v).det) :
    corrMap d Gb u - corrMap d Gb v =
      rootCorrect_M d (gField d Gb u) (gField d Gb v) *ᵥ (u - v) := by
  set s : ℂ := ((Real.sqrt (d.m * d.β) : ℝ) : ℂ)
  have h1 : gField d Gb u - gField d Gb v =
      s • (gField d Gb u * diagonal (u - v) * gField d Gb v) := by
    rw [rootFixed_gField_eq, rootFixed_gField_eq, transferSquares_resolvent _ _ hu hv]
    have : rootFixed_Pd d Gb v - rootFixed_Pd d Gb u = s • diagonal (u - v) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [rootFixed_Pd, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          diagonal_apply_eq, Pi.sub_apply, s]
        ring
      · simp [rootFixed_Pd, diagonal_apply_ne _ hab]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hsym : ∀ a b, gField d Gb v a b = gField d Gb v b a := fun a b => by
    have := rootFixed_G_symm d Gb hGs v
    conv_lhs => rw [← this]
    rfl
  have hk : ((Real.sqrt d.h : ℝ) : ℂ) * s = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, rootCorrect_sqrt_hs d hm hβ]
  funext x
  have h2 := congrFun (congrFun h1 x) x
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h2
  rw [Matrix.mul_apply] at h2
  simp only [mul_diagonal, Pi.sub_apply] at h2
  simp only [Pi.sub_apply, corrMap, mulVec, dotProduct, rootCorrect_M, of_apply]
  rw [show ((Real.sqrt d.h : ℝ) : ℂ) * (gField d Gb u x x - d.ν x) -
      ((Real.sqrt d.h : ℝ) : ℂ) * (gField d Gb v x x - d.ν x) =
      ((Real.sqrt d.h : ℝ) : ℂ) * (gField d Gb u x x - gField d Gb v x x) by ring, h2,
    ← mul_assoc, hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsym a x]
  ring

/-- The diagonal of the resolvent identity: `|G(d)_xx − G^b_xx| ≤ ∑_a |d_a||z^b_a||z_a|/a_a`,
`z^b = RG^be_x`, `z = RG(d)e_x`. -/
theorem rootCorrect_diag (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (hGs : Gbᵀ = Gb) (dd : Site l → ℂ)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) (x : Site l) :
    ‖gField d Gb dd x x - Gb x x‖ ≤ ∑ a, ‖dd a‖ * ‖((Rmat d * Gb) *ᵥ Pi.single x 1) a‖ *
      ‖((Rmat d * gField d Gb dd) *ᵥ Pi.single x 1) a‖ / Real.sqrt (d.mass a) := by
  have hh : 0 < d.h := div_pos hβ hm
  have h1 := congrFun (congrFun (rootFixed_G_eq d Gb hGb dd hP) x) x
  rw [Matrix.add_apply, ← sub_eq_iff_eq_add'] at h1
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [mul_diagonal]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => le_of_eq ?_
  have hya := hy a
  have hGsym : Gb x a = Gb a x := by
    conv_lhs => rw [← hGs]
    rfl
  have hz1 : ((Rmat d * Gb) *ᵥ Pi.single x 1) a =
      ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * Gb a x := by
    rw [← mulVec_mulVec, mulVec_single_one, Rmat, mulVec_diagonal, Matrix.col_apply]
  have hz2 : ((Rmat d * gField d Gb dd) *ᵥ Pi.single x 1) a =
      ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * gField d Gb dd a x := by
    rw [← mulVec_mulVec, mulVec_single_one, Rmat, mulVec_diagonal, Matrix.col_apply]
  rw [hz1, hz2, hGsym]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hc1 : Real.sqrt (d.mass a) = Real.sqrt d.h * d.y a := by
    rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq hya.le]
  have hk := rootCorrect_sqrt_hs d hm hβ
  have hsq : Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y a) = d.β * d.y a :=
    Real.mul_self_sqrt (mul_pos hβ hya).le
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  rw [hc1, eq_div_iff (by positivity)]
  calc Real.sqrt (d.m * d.β) * (‖Gb a x‖ * ‖dd a‖ * ‖gField d Gb dd a x‖) *
        (Real.sqrt d.h * d.y a)
      = (Real.sqrt d.h * Real.sqrt (d.m * d.β)) * d.y a *
          (‖Gb a x‖ * ‖dd a‖ * ‖gField d Gb dd a x‖) := by ring
    _ = (Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y a)) *
          (‖Gb a x‖ * ‖dd a‖ * ‖gField d Gb dd a x‖) := by rw [hk, hsq]
    _ = _ := by ring

/-- The cell splitting of `∑_a |f_a||Y_a||X_a|/a_a` and Hölder on each cell. -/
theorem rootCorrect_cells_cs3 (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (f Y X : Site l → ℂ) :
    ∑ a, ‖f a‖ * ‖Y a‖ * ‖X a‖ / Real.sqrt (c a) ≤
      ∑ K, Real.sqrt (l2sq (projOn (Probe.cellSet cg K) *ᵥ f)) *
        wNorm 4 c (projOn (Probe.cellSet cg K) *ᵥ Y) *
          wNorm 4 c (projOn (Probe.cellSet cg K) *ᵥ X) := by
  have e : ∑ a, ‖f a‖ * ‖Y a‖ * ‖X a‖ / Real.sqrt (c a) =
      ∑ K, ∑ a, ‖(projOn (Probe.cellSet cg K) *ᵥ f) a‖ *
        ‖(projOn (Probe.cellSet cg K) *ᵥ Y) a‖ * ‖(projOn (Probe.cellSet cg K) *ᵥ X) a‖ /
          Real.sqrt (c a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (cg.cell a) (fun K _ hK => by
      simp only [rootFixed_proj_cell, Ne.symm hK, ite_false, norm_zero, mul_zero,
        zero_div]) (by simp)]
    simp only [rootFixed_proj_cell, ite_true]
  rw [e]
  exact Finset.sum_le_sum fun K _ => transferSquares_cs3 c hc _ _ _

end Core

section Blocks

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- `β|X_xz|² = (RXR)_xz (RXR)*_xz/(𝔪a_xa_z)`. -/
theorem rootCorrect_entry_eqK (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (X : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ((d.β * ‖X x z‖ ^ 2 : ℝ) : ℂ) = (Rmat d * X * Rmat d) x z * star ((Rmat d * X * Rmat d) x z) /
      ((d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) : ℝ) : ℂ) := by
  have h := rootCorrect_entry_eq d hm hβ hy X (of fun a b => star (X a b)) x z
  have hR : (Rmat d * (of fun a b => star (X a b)) * Rmat d) x z =
      star ((Rmat d * X * Rmat d) x z) := by
    rw [rootCorrect_RXR, rootCorrect_RXR, of_apply]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [hR, of_apply] at h
  rw [← h, Complex.star_def, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- The block bound of `M(d, d′) − Q^b` of (10.19):
`‖P_I(M(d, d′) − Q^b)P_J‖ ≤ (2a + a′)B′p_e(I, J)`, `a = 2LrZ`, `a′ = 2Lr′Z`, `Z = 2^e·32`. -/
theorem rootCorrect_blockM (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det)
    (hGs : Gbᵀ = Gb) (e : ℕ) (he : 8 ≤ e) (L B' : ℝ) (hL : 0 ≤ L) (hB' : 0 ≤ B')
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (hKb : ∀ I K, OpNormLe (projOn (Probe.cellSet cg I) * kMat ⟨d.m, d.β, Gb, d.ν⟩ *
      projOn (Probe.cellSet cg K)) (B' * rootFixed_P cg e I K))
    (dd dd' : Site l → ℂ) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (hdd : LocLe cg dd r)
    (hdd' : LocLe cg dd' r') (hsm : L * r * (2 ^ e * 32) ≤ 1 / 2)
    (hsm' : L * r' * (2 ^ e * 32) ≤ 1 / 2)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) (hP' : IsUnit (rootFixed_Pd d Gb dd').det)
    (I J : Fin cg.k₁ × Fin cg.k₂) :
    OpNormLe (projOn (Probe.cellSet cg I) *
      (rootCorrect_M d (gField d Gb dd) (gField d Gb dd') - analyticQ Gb d.β) *
      projOn (Probe.cellSet cg J))
      ((2 * (2 * L * r * (2 ^ e * 32)) + 2 * L * r' * (2 ^ e * 32)) * B' *
        rootFixed_P cg e I J) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have hPIJ := (rootFixed_P_pos cg e I J).le
  refine rootFixed_block_gen d hm hc _ _ _ (Rmat d * gField d Gb dd * Rmat d)
    (Rmat d * gField d Gb dd' * Rmat d) (Rmat d * Gb * Rmat d) (Rmat d * Gb * Rmat d) _ B'
    (2 * L * r * (2 ^ e * 32)) (2 * L * r' * (2 ^ e * 32)) hPIJ hB' (by positivity)
    (by positivity) (by linarith) ?_ ?_ ?_ ?_ ?_
  · intro x z
    rw [Matrix.sub_apply, sub_div, ← rootCorrect_entry_eq d hm hβ hy,
      ← rootCorrect_entry_eq d hm hβ hy]
    simp only [rootCorrect_M, analyticQ, of_apply]
    ring
  · intro f g hf hg
    refine Real.sqrt_le_sqrt ?_
    rw [rootFixed_hs_C d hm hβ hy Gb f g]
    have := rootFixed_kpair d Gb _ _ _ (mul_nonneg hB' hPIJ) (hKb I J) f g hf hg
    calc d.m * ∑ x, ∑ z, ‖f x‖ * (d.β * ‖Gb x z‖ ^ 2) * ‖g z‖
        ≤ d.m * (B' * rootFixed_P cg e I J * Real.sqrt (l2sq f) * Real.sqrt (l2sq g)) :=
          mul_le_mul_of_nonneg_left this hm.le
      _ = _ := by ring
  · intro f g hf hg
    refine Real.sqrt_le_sqrt ?_
    rw [rootFixed_hs_C d hm hβ hy Gb f g]
    have := rootFixed_kpair d Gb _ _ _ (mul_nonneg hB' hPIJ) (hKb I J) f g hf hg
    calc d.m * ∑ x, ∑ z, ‖f x‖ * (d.β * ‖Gb x z‖ ^ 2) * ‖g z‖
        ≤ d.m * (B' * rootFixed_P cg e I J * Real.sqrt (l2sq f) * Real.sqrt (l2sq g)) :=
          mul_le_mul_of_nonneg_left this hm.le
      _ = _ := by ring
  · intro f g hf hg
    exact rootFixed_hs_X d cg hm hβ hy Gb hGb hGs e he L r B' hL hr hB' hCb hKb dd hdd hsm hP
      I J f g hf hg
  · intro f g hf hg
    exact rootFixed_hs_X d cg hm hβ hy Gb hGb hGs e he L r' B' hL hr' hB' hCb hKb dd' hdd' hsm'
      hP' I J f g hf hg

/-- The block bound of `K(d) − K^b` of (10.20):
`‖P_I(K(G(d)) − K^b)P_J‖ ≤ 3aB′p_e(I, J)`, `a = 2LrZ`. -/
theorem rootCorrect_blockK (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det)
    (hGs : Gbᵀ = Gb) (e : ℕ) (he : 8 ≤ e) (L B' : ℝ) (hL : 0 ≤ L) (hB' : 0 ≤ B')
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (hKb : ∀ I K, OpNormLe (projOn (Probe.cellSet cg I) * kMat ⟨d.m, d.β, Gb, d.ν⟩ *
      projOn (Probe.cellSet cg K)) (B' * rootFixed_P cg e I K))
    (dd : Site l → ℂ) (r : ℝ) (hr : 0 ≤ r) (hdd : LocLe cg dd r)
    (hsm : L * r * (2 ^ e * 32) ≤ 1 / 2) (hP : IsUnit (rootFixed_Pd d Gb dd).det)
    (I J : Fin cg.k₁ × Fin cg.k₂) :
    OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, gField d Gb dd, d.ν⟩ - kMat ⟨d.m, d.β, Gb, d.ν⟩) *
      projOn (Probe.cellSet cg J))
      ((2 * (2 * L * r * (2 ^ e * 32)) + 2 * L * r * (2 ^ e * 32)) * B' *
        rootFixed_P cg e I J) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have hPIJ := (rootFixed_P_pos cg e I J).le
  set A := Rmat d * gField d Gb dd * Rmat d
  set Cb := Rmat d * Gb * Rmat d
  have hsB : ∀ f g : Site l → ℂ, (∀ a ∉ Probe.cellSet cg I, f a = 0) →
      (∀ a ∉ Probe.cellSet cg J, g a = 0) →
      Real.sqrt (rootFixed_hs d.mass f Cb g) ≤
        Real.sqrt (d.m * B' * rootFixed_P cg e I J * (Real.sqrt (l2sq f) * Real.sqrt (l2sq g)))
      := fun f g hf hg => by
    refine Real.sqrt_le_sqrt ?_
    rw [rootFixed_hs_C d hm hβ hy Gb f g]
    have := rootFixed_kpair d Gb _ _ _ (mul_nonneg hB' hPIJ) (hKb I J) f g hf hg
    calc d.m * ∑ x, ∑ z, ‖f x‖ * (d.β * ‖Gb x z‖ ^ 2) * ‖g z‖
        ≤ d.m * (B' * rootFixed_P cg e I J * Real.sqrt (l2sq f) * Real.sqrt (l2sq g)) :=
          mul_le_mul_of_nonneg_left this hm.le
      _ = _ := by ring
  have hX := fun f g hf hg =>
    rootFixed_hs_X d cg hm hβ hy Gb hGb hGs e he L r B' hL hr hB' hCb hKb dd hdd hsm hP
      I J f g hf hg
  refine rootFixed_block_gen d hm hc _ _ _ A (of fun x z => star (A x z)) Cb
    (of fun x z => star (Cb x z)) _ B' (2 * L * r * (2 ^ e * 32)) (2 * L * r * (2 ^ e * 32))
    hPIJ hB' (by positivity) (by positivity) (by linarith) ?_ hsB ?_ hX ?_
  · intro x z
    rw [Matrix.sub_apply, sub_div]
    simp only [kMat, of_apply]
    rw [rootCorrect_entry_eqK d hm hβ hy, rootCorrect_entry_eqK d hm hβ hy]
  · intro f g hf hg
    rw [rootFixed_hs_congr d.mass f g _ Cb fun x z => by simp]
    exact hsB f g hf hg
  · intro f g hf hg
    rw [rootFixed_hs_congr d.mass f g _ (A - Cb) fun x z => by
      simp only [Matrix.sub_apply, of_apply, ← star_sub, norm_star]]
    exact hX f g hf hg

end Blocks

section Fixed

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- `LocLe` is monotone in the bound. -/
theorem rootCorrect_loc_mono {cg : CellGrid l} {f : Site l → ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (h : t ≤ t') (hf : LocLe cg f t) : LocLe cg f t' := fun I =>
  (hf I).trans (pow_le_pow_left₀ ht h 2)

/-- `‖td‖_loc ≤ ‖d‖_loc` for `0 ≤ t ≤ 1`. -/
theorem rootCorrect_loc_smul {cg : CellGrid l} {f : Site l → ℂ} {r t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hf : LocLe cg f r) : LocLe cg (fun x => (t : ℂ) * f x) r := fun I => by
  refine le_trans ?_ (hf I)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) ht1) 2

/-- The row and column sums `∑_K t p_e(J, K) ≤ 16t`, giving `‖M‖ ≤ 16t` from cell blocks
`≤ t p_e`. -/
theorem rootCorrect_op_of_blocks (cg : CellGrid l) (e : ℕ) (he : 4 ≤ e)
    (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hM : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * M * projOn (Probe.cellSet cg J))
      (t * rootFixed_P cg e I J)) : OpNormLe M (16 * t) := by
  refine rootFixed_block_schur cg M (fun I J => t * rootFixed_P cg e I J) (16 * t)
    (fun I J => mul_nonneg ht (rootFixed_P_pos cg e I J).le) hM (fun J => ?_) (fun K => ?_)
  · rw [← Finset.mul_sum]
    nlinarith [rootFixed_P_sum cg he J]
  · rw [← Finset.mul_sum]
    have : ∑ J, rootFixed_P cg e J K ≤ 16 := by
      simp_rw [rootFixed_P_comm cg e _ K]
      exact rootFixed_P_sum cg he K
    nlinarith

/-- The fixed point of the root correction, §10.2.3, (10.18)–(10.20),
from the reference bounds and the restored bounds (10.17) at one state: the correction map has
a fixed point `d_*` with `‖d_*‖_loc ≤ K_*ρ`,
`Q_{A(td_*)}` has norm `≤ (1 + q)/2` on the segment, `|G(d_*)_xx − G^b_xx| ≤ Im G^b_xx/2`, and
the cell blocks of `Q(G(d_*)) − Q`, `K(G(d_*)) − K` are at most `β₁p_e`. -/
theorem rootCorrect_core (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det)
    (hGs : Gbᵀ = Gb) (e : ℕ) (he : 8 ≤ e) (q BK A₁ L Dc ρ εd Kst : ℝ) (hq : 0 ≤ q)
    (hq1 : q < 1) (hBK : 0 ≤ BK) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hεd : 0 < εd) (hεd1 : εd ≤ 1) (hεq : 112 * εd * BK ≤ (1 - q) / 4) (hKst : 0 ≤ Kst)
    (hball : 4 / εd ^ 3 * A₁ ≤ (1 - q) / 2 * Kst)
    (hs1 : L * (Kst * ρ) * (2 ^ e * 32) ≤ 1 / 2)
    (hs2 : 32 * Dc ^ 2 * (Kst * ρ) ≤ 1 / 2)
    (hs3 : 16 * (A₁ * ρ + 6 * L * (2 ^ e * 32) * (BK + A₁) * (Kst * ρ)) ≤ (1 - q) / 4)
    (hQ : OpNormLe (analyticQ d.G d.β) q)
    (hQref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * analyticQ d.G d.β *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg e I J))
    (hKref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg e I J))
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (hloc0 : LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gb z z - d.ν z)) (A₁ * ρ))
    (hQb : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (analyticQ Gb d.β - analyticQ d.G d.β) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg e I J))
    (hKb : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, Gb, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg e I J))
    (hcol : ∀ x K, wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ
      ((Rmat d * Gb) *ᵥ Pi.single x 1)) ≤
        Dc * Real.sqrt (Gb x x).im * rootFixed_P cg 4 K (cg.cell x))
    (hyb : ∀ x, 0 < (Gb x x).im) :
    ∃ ds : Site l → ℂ, corrMap d Gb ds = ds ∧ LocLe cg ds (Kst * ρ) ∧
      IsUnit (rootFixed_Pd d Gb ds).det ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
        (analyticQ (gField d Gb (fun x => (t : ℂ) * ds x)) d.β) ((1 + q) / 2)) ∧
      (∀ x, ‖gField d Gb ds x x - Gb x x‖ ≤ (Gb x x).im / 2) ∧
      (∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
        (analyticQ (gField d Gb ds) d.β - analyticQ d.G d.β) * projOn (Probe.cellSet cg J))
        ((A₁ * ρ + 6 * L * (2 ^ e * 32) * (BK + A₁) * (Kst * ρ)) * rootFixed_P cg e I J)) ∧
      (∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
        (kMat ⟨d.m, d.β, gField d Gb ds, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg J))
        ((A₁ * ρ + 6 * L * (2 ^ e * 32) * (BK + A₁) * (Kst * ρ)) * rootFixed_P cg e I J)) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  set Zc : ℝ := 2 ^ e * 32 with hZc
  set R : ℝ := Kst * ρ with hRdef
  set B' : ℝ := BK + A₁ with hB'def
  set β₁ : ℝ := A₁ * ρ + 6 * L * Zc * B' * R with hβ₁
  have hR : 0 ≤ R := mul_nonneg hKst hρ
  have hB' : 0 ≤ B' := by positivity
  have hβ₁0 : 0 ≤ β₁ := by positivity
  have he4 : 4 ≤ e := by omega
  have hZ16 : 16 ≤ Zc := by
    rw [hZc]
    have : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    linarith
  have hunit : ∀ dd r, 0 ≤ r → r ≤ R → LocLe cg dd r → IsUnit (rootFixed_Pd d Gb dd).det :=
    fun dd r hr hrR hdd => rootFixed_unit d cg hm hβ hy Gb hGb e he4 L r Zc hL hr hZ16 hCb dd hdd
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR hL) (by positivity)).trans
        hs1)
  have hsmR : L * R * Zc ≤ 1 / 2 := hs1
  have hKbB : ∀ I K, OpNormLe (projOn (Probe.cellSet cg I) * kMat ⟨d.m, d.β, Gb, d.ν⟩ *
      projOn (Probe.cellSet cg K)) (B' * rootFixed_P cg e I K) := fun I K => by
    have e1 : projOn (Probe.cellSet cg I) * kMat ⟨d.m, d.β, Gb, d.ν⟩ *
        projOn (Probe.cellSet cg K) = projOn (Probe.cellSet cg I) * kMat d *
        projOn (Probe.cellSet cg K) + projOn (Probe.cellSet cg I) *
        (kMat ⟨d.m, d.β, Gb, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg K) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hP := (rootFixed_P_pos cg e I K).le
    rw [e1]
    refine rootFixed_op_mono (by positivity) ?_ (rootFixed_op_add (mul_nonneg hBK hP)
      (by positivity) (hKref I K) (hKb I K))
    rw [hB'def]
    have h2 : A₁ * ρ * rootFixed_P cg e I K ≤ A₁ * rootFixed_P cg e I K := by
      have := mul_le_mul_of_nonneg_left hρ1 (mul_nonneg hA₁ hP)
      nlinarith
    nlinarith
  -- the difference identity and the contraction
  have hMdec : ∀ X Y : Matrix (Site l) (Site l) ℂ, rootCorrect_M d X Y =
      analyticQ d.G d.β + ((analyticQ Gb d.β - analyticQ d.G d.β) +
        (rootCorrect_M d X Y - analyticQ Gb d.β)) := fun X Y => by abel
  have hNblk : ∀ dd dd', LocLe cg dd R → LocLe cg dd' R → ∀ I J,
      OpNormLe (projOn (Probe.cellSet cg I) * ((analyticQ Gb d.β - analyticQ d.G d.β) +
        (rootCorrect_M d (gField d Gb dd) (gField d Gb dd') - analyticQ Gb d.β)) *
        projOn (Probe.cellSet cg J)) (β₁ * rootFixed_P cg e I J) :=
    fun dd dd' hdd hdd' I J => by
      have hP := (rootFixed_P_pos cg e I J).le
      have h1 := rootCorrect_blockM d cg hm hβ hy Gb hGb hGs e he L B' hL hB' hCb hKbB dd dd' R R
        hR hR hdd hdd' hsmR hsmR (hunit dd R hR le_rfl hdd) (hunit dd' R hR le_rfl hdd') I J
      rw [Matrix.mul_add, Matrix.add_mul]
      refine rootFixed_op_mono (by positivity) (le_of_eq ?_)
        (rootFixed_op_add (by positivity) (by positivity) (hQb I J) h1)
      rw [hβ₁]
      ring
  set lam : ℝ := (1 + q) / 2 with hlam
  have hcontr : ∀ u v, rootFixed_DL cg εd u R → rootFixed_DL cg εd v R → ∀ t, 0 ≤ t →
      rootFixed_DL cg εd (u - v) t →
      rootFixed_DL cg εd (corrMap d Gb u - corrMap d Gb v) (lam * t) :=
    fun u v hu hv t ht huv => by
      have hu' := rootFixed_DL_loc hu
      have hv' := rootFixed_DL_loc hv
      rw [rootCorrect_corr_diff d hm hβ Gb hGs u v (hunit u R hR le_rfl hu')
        (hunit v R hR le_rfl hv'), hMdec]
      have h1 := rootFixed_DL_mul hεd.le hεd1 e (by omega) (analyticQ d.G d.β) _ q BK β₁ hq hBK
        hβ₁0 hQ hQref (hNblk u v hu' hv') (u - v) t ht huv
      refine rootFixed_DL_mono (by positivity) ?_ h1
      have : 16 * β₁ ≤ (1 - q) / 4 := hs3
      exact mul_le_mul_of_nonneg_right (by rw [hlam]; linarith) ht
  have hG0 : gField d Gb 0 = Gb := by
    have hz : (diagonal (0 : Site l → ℂ)) = 0 := by
      ext a b
      simp [diagonal_apply]
    rw [rootFixed_gField_eq, rootFixed_Pd, hz, smul_zero, sub_zero,
      nonsing_inv_nonsing_inv _ hGb]
  have h0 : rootFixed_DL cg εd (corrMap d Gb 0) (4 / εd ^ 3 * (A₁ * ρ)) := by
    have : corrMap d Gb 0 = fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gb z z - d.ν z) := by
      funext z
      rw [corrMap, hG0]
    rw [this]
    exact rootFixed_DL_of_loc hεd hεd1 hloc0
  obtain ⟨ds, hdsR, hfix⟩ := rootFixed_fixed hεd.le (corrMap d Gb) R (4 / εd ^ 3 * (A₁ * ρ)) lam
    hR (by positivity) (by positivity) (by rw [hlam]; linarith)
    (by
      have : 4 / εd ^ 3 * (A₁ * ρ) ≤ (1 - q) / 2 * Kst * ρ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hball hρ
      rw [hlam, hRdef]
      nlinarith)
    h0 hcontr
  have hloc := rootFixed_DL_loc hdsR
  have hPds := hunit ds R hR le_rfl hloc
  refine ⟨ds, hfix, hloc, hPds, ?_, ?_, ?_, ?_⟩
  · -- the segment
    rintro t ⟨ht0, ht1⟩
    have hlt := rootCorrect_loc_smul ht0 ht1 hloc
    have hQe : analyticQ (gField d Gb (fun x => (t : ℂ) * ds x)) d.β =
        rootCorrect_M d (gField d Gb (fun x => (t : ℂ) * ds x))
          (gField d Gb (fun x => (t : ℂ) * ds x)) := by
      ext x z
      simp only [analyticQ, rootCorrect_M, of_apply]
      ring
    rw [hQe, hMdec]
    have h1 := rootCorrect_op_of_blocks cg e he4 _ β₁ hβ₁0 (hNblk _ _ hlt hlt)
    refine rootFixed_op_mono (by positivity) ?_ (rootFixed_op_add hq (by positivity) hQ h1)
    have : 16 * β₁ ≤ (1 - q) / 4 := hs3
    rw [hlam]
    linarith
  · -- the diagonal
    intro x
    set yb := (Gb x x).im
    have hyb0 := hyb x
    have hd := rootCorrect_diag d hm hβ hy Gb hGb hGs ds hPds x
    refine hd.trans ((rootCorrect_cells_cs3 cg d.mass hc _ _ _).trans ?_)
    have hcolG : ∀ K, wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ
        ((Rmat d * gField d Gb ds) *ᵥ Pi.single x 1)) ≤
        2 * (Dc * Real.sqrt yb) * rootFixed_P cg 4 K (cg.cell x) := fun K =>
      rootFixed_apriori cg d.mass hc (Rmat d * Gb * Rmat d) e L R Zc (Dc * Real.sqrt yb) hL hR
        hCb ds hloc (fun K => rootFixed_P cg 4 K (cg.cell x))
        (fun K => rootFixed_P_pos cg 4 K (cg.cell x)) (fun I => by
          calc ∑ K, rootFixed_P cg e I K * rootFixed_P cg 4 K (cg.cell x)
              ≤ ∑ K, rootFixed_P cg 4 I K * rootFixed_P cg 4 K (cg.cell x) :=
                Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_right
                  (rootFixed_P_anti cg he4 I K) (rootFixed_P_pos cg 4 K _).le
            _ ≤ 2 ^ 4 * 32 * rootFixed_P cg 4 I (cg.cell x) := rootFixed_P_conv cg le_rfl I _
            _ ≤ Zc * rootFixed_P cg 4 I (cg.cell x) := by
                refine mul_le_mul_of_nonneg_right ?_ (rootFixed_P_pos cg 4 _ _).le
                rw [hZc]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he4)
                  (by norm_num))
        hsmR _ ((Rmat d * Gb) *ᵥ Pi.single x 1) (fun K => hcol x K)
        (rootFixed_col_eq d hm hβ hy Gb hGb ds hPds _) K
    have hDc0 : 0 ≤ Dc * Real.sqrt yb := by
      have h1 := hcol x (cg.cell x)
      have h2 := transferSquares_w4_nonneg d.mass hc (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gb) *ᵥ Pi.single x 1))
      have h3 := rootFixed_P_pos cg 4 (cg.cell x) (cg.cell x)
      exact nonneg_of_mul_nonneg_left (h2.trans h1) h3
    have hdsK : ∀ K, Real.sqrt (l2sq (projOn (Probe.cellSet cg K) *ᵥ ds)) ≤ R := fun K => by
      rw [rootFixed_l2_proj, ← Real.sqrt_sq hR]
      exact Real.sqrt_le_sqrt (hloc K)
    have hsq : Real.sqrt yb * Real.sqrt yb = yb := Real.mul_self_sqrt hyb0.le
    calc ∑ K, Real.sqrt (l2sq (projOn (Probe.cellSet cg K) *ᵥ ds)) *
          wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ ((Rmat d * Gb) *ᵥ Pi.single x 1)) *
          wNorm 4 d.mass (projOn (Probe.cellSet cg K) *ᵥ
            ((Rmat d * gField d Gb ds) *ᵥ Pi.single x 1))
        ≤ ∑ K, R * (Dc * Real.sqrt yb * rootFixed_P cg 4 K (cg.cell x)) *
            (2 * (Dc * Real.sqrt yb) * rootFixed_P cg 4 K (cg.cell x)) :=
          Finset.sum_le_sum fun K _ => mul_le_mul (mul_le_mul (hdsK K) (hcol x K)
            (transferSquares_w4_nonneg d.mass hc _) hR) (hcolG K)
            (transferSquares_w4_nonneg d.mass hc _)
            (mul_nonneg hR (mul_nonneg hDc0 (rootFixed_P_pos cg 4 _ _).le))
      _ = 2 * R * (Dc * Real.sqrt yb) ^ 2 * ∑ K, rootFixed_P cg 4 K (cg.cell x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          ring
      _ ≤ 2 * R * (Dc * Real.sqrt yb) ^ 2 * 16 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ K, rootFixed_P cg 4 K (cg.cell x) ^ 2 ≤ ∑ K, rootFixed_P cg 4 (cg.cell x) K :=
                Finset.sum_le_sum fun K _ => by
                  rw [sq, rootFixed_P_comm cg 4 K]
                  exact mul_le_of_le_one_left (rootFixed_P_pos cg 4 _ _).le
                    (rootFixed_P_le_one cg 4 _ _)
            _ ≤ 16 := rootFixed_P_sum cg le_rfl _
      _ = 32 * Dc ^ 2 * R * yb := by rw [mul_pow, sq (Real.sqrt yb), hsq]; ring
      _ ≤ 1 / 2 * yb := mul_le_mul_of_nonneg_right hs2 hyb0.le
      _ = yb / 2 := by ring
  · -- the blocks of `Q`
    intro I J
    have hQe : analyticQ (gField d Gb ds) d.β =
        rootCorrect_M d (gField d Gb ds) (gField d Gb ds) := by
      ext x z
      simp only [analyticQ, rootCorrect_M, of_apply]
      ring
    have := hNblk ds ds hloc hloc I J
    rw [hQe, hMdec, add_sub_cancel_left]
    exact this
  · -- the blocks of `K`
    intro I J
    have hP := (rootFixed_P_pos cg e I J).le
    have h1 := rootCorrect_blockK d cg hm hβ hy Gb hGb hGs e he L B' hL hB' hCb hKbB ds R hR hloc
      hsmR hPds I J
    have e1 : kMat ⟨d.m, d.β, gField d Gb ds, d.ν⟩ - kMat d =
        (kMat ⟨d.m, d.β, Gb, d.ν⟩ - kMat d) +
        (kMat ⟨d.m, d.β, gField d Gb ds, d.ν⟩ - kMat ⟨d.m, d.β, Gb, d.ν⟩) := by abel
    rw [e1, Matrix.mul_add, Matrix.add_mul]
    refine rootFixed_op_mono (by positivity) (le_of_eq ?_)
      (rootFixed_op_add (by positivity) (by positivity) (hKb I J) h1)
    rw [hβ₁]
    ring

end Fixed

section Restored

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- Two sites of a lattice square of side `R` are at cyclic distance `≤ R` in each coordinate. -/
theorem rootCorrect_cyc_le (x y x₀ : ZMod l) (R : ℕ) (hx : (x - x₀).val < R)
    (hy : (y - x₀).val < R) : cyclicDist x y ≤ R := by
  have ex : x - x₀ = (((x - x₀).val : ℕ) : ZMod l) := (ZMod.natCast_zmod_val _).symm
  have ey : y - x₀ = (((y - x₀).val : ℕ) : ZMod l) := (ZMod.natCast_zmod_val _).symm
  rcases le_total (y - x₀).val (x - x₀).val with h | h
  · have e : x - y = (((x - x₀).val - (y - x₀).val : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← ex, ← ey]
      ring
    have hv : (x - y).val ≤ (x - x₀).val - (y - x₀).val := by
      rw [e, ZMod.val_natCast]
      exact Nat.mod_le _ _
    exact (min_le_left _ _).trans (by omega)
  · have e : y - x = (((y - x₀).val - (x - x₀).val : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ← ex, ← ey]
      ring
    have hv : (y - x).val ≤ (y - x₀).val - (x - x₀).val := by
      rw [e, ZMod.val_natCast]
      exact Nat.mod_le _ _
    exact (min_le_right _ _).trans (by omega)

/-- Two sites of `sqrW x₀ y₀ R` are at torus distance `≤ R`. -/
theorem rootCorrect_sqW_dist (x₀ y₀ : ZMod l) (R : ℕ) (a b : Site l) (ha : a ∈ sqrW x₀ y₀ R)
    (hb : b ∈ sqrW x₀ y₀ R) : torusDist a b ≤ R := by
  simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact max_le (rootCorrect_cyc_le _ _ _ R ha.1 hb.1) (rootCorrect_cyc_le _ _ _ R ha.2 hb.2)

/-- The squares of (10.9): a square of side `R` meets at most `(2g₀ + 2)²` cells,
`g₀ = ⌊(R + κ₊ℓ)/(κ₋ℓ)⌋`, so `∑_{a ∈ U} |f_a|² ≤ (2g₀ + 2)² ‖f‖²_loc`. -/
theorem rootCorrect_sqW_sum (cg : CellGrid l)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp ℓ : ℝ} (hκ : 0 < κm) (hℓ : 0 < ℓ) (hG : cg.Comparable κm κp ℓ) (f : Site l → ℂ)
    (r : ℝ) (hf : LocLe cg f r) (x₀ y₀ : ZMod l) (R : ℕ) :
    ∑ a ∈ sqrW x₀ y₀ R, ‖f a‖ ^ 2 ≤
      ((2 * ⌊((R : ℝ) + κp * ℓ) / (κm * ℓ)⌋₊ + 2 : ℕ) : ℝ) ^ 2 * r ^ 2 := by
  classical
  rcases (sqrW x₀ y₀ R).eq_empty_or_nonempty with hW | ⟨a₀, ha₀⟩
  · rw [hW, Finset.sum_empty]
    positivity
  set g₀ := ⌊((R : ℝ) + κp * ℓ) / (κm * ℓ)⌋₊ with hg₀
  set S := Finset.univ.filter fun J : Fin cg.k₁ × Fin cg.k₂ => cellDist cg (cg.cell a₀) J ≤ g₀
  have hmaps : ∀ a ∈ sqrW x₀ y₀ R, cg.cell a ∈ S := fun a ha => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := transferSquares_cell_far cg hox hoy hκ hℓ hG a₀ a
    have h2 : (torusDist a₀ a : ℝ) ≤ R := by exact_mod_cast rootCorrect_sqW_dist x₀ y₀ R a₀ a ha₀ ha
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (mul_pos hκ hℓ)]
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ J ∈ S, ∑ a ∈ sqrW x₀ y₀ R with cg.cell a = J, ‖f a‖ ^ 2
      ≤ ∑ _J ∈ S, r ^ 2 := Finset.sum_le_sum fun J _ => by
        refine le_trans ?_ (hf J)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => by positivity
        simp only [Finset.mem_filter] at ha
        simp only [Probe.cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha.2
    _ = (S.card : ℝ) * r ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * g₀ + 2 : ℕ) : ℝ) ^ 2 * r ^ 2 := by
        gcongr
        exact_mod_cast rootFixed_cell_count cg (cg.cell a₀) g₀

/-- The square clause of (10.9) for `d_*/√h`: `‖1_U d_*/√h‖₂ ≤ C_sq ‖d_*‖_loc R` on squares of
side `R ≥ ρ₀ℓ`, `C_sq = 2/κ₋ + (2κ₊/κ₋ + 2)/ρ₀`. -/
theorem rootCorrect_sqW (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hG : cg.Comparable κm κp (ellOf d)) (ρ₀ : ℝ)
    (hρ₀ : 0 < ρ₀) (ds : Site l → ℂ) (r : ℝ) (hr : 0 ≤ r) (hloc : LocLe cg ds r)
    (x₀ y₀ : ZMod l) (R : ℕ) (hR : ρ₀ * ellOf d ≤ R) :
    Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ds a / ((Real.sqrt d.h : ℝ) : ℂ)‖ ^ 2) ≤
      (2 / κm + (2 * κp / κm + 2) / ρ₀) * r * R := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef]; unfold ellOf; positivity
  have hℓh : ℓ * Real.sqrt d.h = 1 := by rw [hℓdef]; unfold ellOf; field_simp
  set g₀ := ⌊((R : ℝ) + κp * ℓ) / (κm * ℓ)⌋₊ with hg₀
  have h1 := rootCorrect_sqW_sum cg hox hoy hκ hℓ hG ds r hloc x₀ y₀ R
  rw [← hg₀] at h1
  have e1 : ∑ a ∈ sqrW x₀ y₀ R, ‖ds a / ((Real.sqrt d.h : ℝ) : ℂ)‖ ^ 2 =
      ℓ ^ 2 * ∑ a ∈ sqrW x₀ y₀ R, ‖ds a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsh.le, div_pow,
      div_eq_iff (by positivity)]
    have h2 : ℓ ^ 2 * Real.sqrt d.h ^ 2 = 1 := by rw [← mul_pow, hℓh, one_pow]
    linear_combination (-‖ds a‖ ^ 2) * h2
  have hfl : (g₀ : ℝ) ≤ ((R : ℝ) + κp * ℓ) / (κm * ℓ) :=
    Nat.floor_le (by positivity)
  have hℓR : ℓ ≤ R / ρ₀ := by rw [le_div_iff₀ hρ₀]; linarith
  have hcnt : ((2 * g₀ + 2 : ℕ) : ℝ) * ℓ ≤ (2 / κm + (2 * κp / κm + 2) / ρ₀) * R := by
    push_cast
    have h2 : (g₀ : ℝ) * ℓ ≤ (R + κp * ℓ) / κm := by
      calc (g₀ : ℝ) * ℓ ≤ ((R : ℝ) + κp * ℓ) / (κm * ℓ) * ℓ :=
            mul_le_mul_of_nonneg_right hfl hℓ.le
        _ = (R + κp * ℓ) / κm := by field_simp
    have h3 : (2 * κp / κm + 2) * ℓ ≤ (2 * κp / κm + 2) * (R / ρ₀) :=
      mul_le_mul_of_nonneg_left hℓR (by positivity)
    calc (2 * (g₀ : ℝ) + 2) * ℓ = 2 * ((g₀ : ℝ) * ℓ) + 2 * ℓ := by ring
      _ ≤ 2 * ((R + κp * ℓ) / κm) + 2 * ℓ := by linarith
      _ = 2 / κm * R + (2 * κp / κm + 2) * ℓ := by field_simp; ring
      _ ≤ 2 / κm * R + (2 * κp / κm + 2) * (R / ρ₀) := by linarith
      _ = _ := by ring
  rw [e1]
  calc Real.sqrt (ℓ ^ 2 * ∑ a ∈ sqrW x₀ y₀ R, ‖ds a‖ ^ 2)
      ≤ Real.sqrt (ℓ ^ 2 * (((2 * g₀ + 2 : ℕ) : ℝ) ^ 2 * r ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = ((2 * g₀ + 2 : ℕ) : ℝ) * ℓ * r := by
        rw [show ℓ ^ 2 * (((2 * g₀ + 2 : ℕ) : ℝ) ^ 2 * r ^ 2) =
          (((2 * g₀ + 2 : ℕ) : ℝ) * ℓ * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    _ ≤ (2 / κm + (2 * κp / κm + 2) / ρ₀) * R * r := mul_le_mul_of_nonneg_right hcnt hr
    _ = _ := by ring

omit [NeZero l] in
/-- `F(ν + w) = F(ν) − β diag(w)` for the pencil `F(ν) = H − E − β diag(ν)`. -/
theorem rootCorrect_pencil_shift (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ)
    (ν w : Site l → ℂ) :
    fieldPencil H E β (fun x => ν x + w x) = fieldPencil H E β ν - (β : ℂ) • diagonal w := by
  unfold fieldPencil
  rw [show diagonal (fun x => ν x + w x) = diagonal ν + diagonal w from
    (diagonal_add ν w).symm, smul_add]
  abel

/-- `G^b = (G⁻¹ + Δ)⁻¹` is the resolvent of the pencil of `H + Δ` at the field `ν`. -/
theorem rootCorrect_gB_eq {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hdet : IsUnit (fieldPencil H E d.β d.ν).det) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (Δ : Matrix (Site l) (Site l) ℂ) : gB d Δ = (fieldPencil (H + Δ) E d.β d.ν)⁻¹ := by
  rw [gB, hG, nonsing_inv_nonsing_inv _ hdet, transferSquares_pencil_add]

/-- `C = RGR` (5.9) for the data `(𝔪, β, X, ν)`. -/
theorem rootCorrect_C_eq (d : RespData l) (hβ : 0 < d.β)
    (X : Matrix (Site l) (Site l) ℂ) :
    (⟨d.m, d.β, X, d.ν⟩ : RespData l).C = Rmat d * X * Rmat d := by
  ext a b
  rw [rootCorrect_RXR]
  simp only [RespData.C, of_apply, RespData.y]
  rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  have : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  push_cast
  linear_combination (-(((Real.sqrt (d.ν a).im : ℝ) : ℂ) * X a b *
    ((Real.sqrt (d.ν b).im : ℝ) : ℂ))) * this

omit [NeZero l] in
/-- `t/(1 + g)^{(k + 10 : ℝ)} = t p_{k+10}`. -/
theorem rootCorrect_rpow_P (cg : CellGrid l) (k : ℕ) (t : ℝ) (I J : Fin cg.k₁ × Fin cg.k₂) :
    t / (1 + (cellDist cg I J : ℝ)) ^ ((k : ℝ) + 10) = t * rootFixed_P cg (k + 10) I J := by
  rw [rootFixed_P, show ((k : ℝ) + 10) = ((k + 10 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  ring

omit [NeZero l] in
/-- `p_{k+10} ≤ (1 + g)^{−(k + 10)/2}`. -/
theorem rootCorrect_P_half (cg : CellGrid l) (k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (I J : Fin cg.k₁ × Fin cg.k₂) :
    t * rootFixed_P cg (k + 10) I J ≤ t / (1 + (cellDist cg I J : ℝ)) ^ (((k : ℝ) + 10) / 2) := by
  have hg : (1 : ℝ) ≤ 1 + (cellDist cg I J : ℝ) := by
    have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
    linarith
  rw [← rootCorrect_rpow_P, div_eq_mul_one_div, div_eq_mul_one_div t]
  refine mul_le_mul_of_nonneg_left ?_ ht
  refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) ?_
  exact Real.rpow_le_rpow_of_exponent_le hg (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)

/-- `ε Ω^k Ω^n ≤ a` from `ε Ω^N ≤ a`, `k + n ≤ N`, `Ω ≥ 1`. -/
theorem rootCorrect_absorb {Ω ε a : ℝ} (hΩ : 1 ≤ Ω) (hε : 0 ≤ ε) {N k n : ℕ} (hkn : k + n ≤ N)
    (h : ε * Ω ^ N ≤ a) : ε * Ω ^ k * Ω ^ n ≤ a := by
  rw [mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΩ hkn) hε).trans h

end Restored

section Conclusion

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The conclusion of the root correction, §10.2.3, (10.9) and (10.18)–(10.21):
the unique positive root of the
restored matrix, the fixed point, the segment bound, the bounds on `y^#` and the three lines of
(10.9) with `ρ = κ/𝔪`. -/
def rootCorrect_Concl (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
    (cg : CellGrid l) (k : ℕ) (q C κ τ T ρ₀ : ℝ) : Prop :=
  (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
  ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
    let ds := restored H Δall E d ν'
    let dst : Site l → ℂ := fun x => (Real.sqrt d.h : ℂ) * (ν' x - d.ν x)
    corrMap d (gB d Δall) dst = dst ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
      (analyticQ (gField d (gB d Δall) (fun x => (t : ℂ) * dst x)) d.β) ((1 + q) / 2)) ∧
    (∀ x, (gB d Δall x x).im / 2 ≤ ds.y x ∧ ds.y x ≤ 2 * (gB d Δall x x).im) ∧
    LocLe cg dst (C * (κ / d.m)) ∧
    GridNormLe cg (((k : ℝ) + 10) / 2) (analyticQ ds.G ds.β - analyticQ d.G d.β)
      (C * (κ / d.m)) ∧
    GridNormLe cg (((k : ℝ) + 10) / 2) (kMat ds - kMat d) (C * (κ / d.m)) ∧
    OpNormLe (analyticQ ds.G ds.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
    (∀ I, ∑ a ∈ Probe.cellSet cg I, (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 ≤
      (C * (κ / d.m)) ^ 2) ∧
    (∀ x, ‖ds.ν x‖ + 1 / ds.y x ≤ Real.exp (7 * τ * T)) ∧
    ∀ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf d ≤ R →
      Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ds.ν a - d.ν a‖ ^ 2) ≤ C * (κ / d.m) * R

/-- The unrestored case `κ = 0`, `Δall = 0` of §10.2.3: the root is `ν` itself and every
correction vanishes. -/
theorem rootCorrect_kappa0 {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (cg : CellGrid l) (k : ℕ) {q α τ T : ℝ} (C ρ₀ : ℝ) (hH : RealSym H)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hβ : 0 < d.β) (hq : 0 ≤ q) (hq1 : q < 1) (hQ : OpNormLe (analyticQ d.G d.β) q)
    (hcap : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T)) (hατ : α ≤ 7 * τ) (hT : 0 ≤ T) :
    rootCorrect_Concl H 0 E d cg k q C 0 τ T ρ₀ := by
  have hdet : IsUnit d.G.det := by
    rw [hG]
    exact isUnit_nonsing_inv_det _ hroot.1
  have hgB : gB d 0 = d.G := by
    rw [gB, add_zero, nonsing_inv_nonsing_inv _ hdet]
  have hGν : ∀ x, d.G x x = d.ν x := fun x => by
    rw [hG]
    exact (hroot.2.1 x).symm
  have hz : (diagonal (0 : Site l → ℂ)) = 0 := by
    ext a b
    simp [diagonal_apply]
  have hG0 : ∀ w : Site l → ℂ, w = 0 → gField d d.G w = d.G := fun w hw => by
    rw [hw, gField, hz, smul_zero, sub_zero, nonsing_inv_nonsing_inv _ hdet]
  unfold rootCorrect_Concl
  refine ⟨⟨d.ν, by rw [add_zero]; exact hroot, fun ν' h' => ?_⟩, fun ν' h' => ?_⟩
  · rw [add_zero] at h'
    exact positiveRoot_unique hH.1 hH.2 hβ ⟨hq, hq1⟩ hroot (by rw [← hG]; exact hQ) h'
  rw [add_zero] at h'
  have hν' : ν' = d.ν :=
    positiveRoot_unique hH.1 hH.2 hβ ⟨hq, hq1⟩ hroot (by rw [← hG]; exact hQ) h'
  subst hν'
  have hdst : (fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (d.ν x - d.ν x)) = 0 := by
    funext x
    simp
  have hres : (restored H 0 E d d.ν).G = d.G := by
    simp only [restored, add_zero]
    exact hG.symm
  have hQ0 : analyticQ (restored H 0 E d d.ν).G (restored H 0 E d d.ν).β -
      analyticQ d.G d.β = 0 := by
    rw [hres]
    exact sub_self _
  have hK0 : kMat (restored H 0 E d d.ν) - kMat d = 0 := by
    have : kMat (restored H 0 E d d.ν) = kMat d := by
      unfold kMat
      rw [hres]
      rfl
    rw [this, sub_self]
  simp only [zero_div, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgB, hdst]
    funext x
    simp only [corrMap, hG0 0 rfl, hGν, sub_self, mul_zero, Pi.zero_apply]
  · intro t _
    rw [hgB]
    have : (fun x => (t : ℂ) * (((Real.sqrt d.h : ℝ) : ℂ) * (d.ν x - d.ν x))) = 0 := by
      funext x
      simp
    rw [this, hG0 0 rfl]
    exact rootFixed_op_mono hq (by linarith) hQ
  · intro x
    rw [hgB, hGν]
    have hy : 0 < (d.ν x).im := hroot.2.2 x
    change (d.ν x).im / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 2 * (d.ν x).im
    constructor <;> linarith
  · rw [hdst]
    intro I
    simp
  · intro I J
    rw [hQ0, Matrix.mul_zero, Matrix.zero_mul, zero_div]
    exact rootFixed_op_zero _
  · intro I J
    rw [hK0, Matrix.mul_zero, Matrix.zero_mul, zero_div]
    exact rootFixed_op_zero _
  · rw [hQ0]
    exact rootFixed_op_zero _
  · intro I
    have : ∀ a, (restored H 0 E d d.ν).mass a = d.mass a := fun a => rfl
    simp [this]
  · intro x
    exact (hcap x).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hατ hT))
  · intro x₀ y₀ R _
    have : ∀ a, (restored H 0 E d d.ν).ν a = d.ν a := fun a => rfl
    simp [this]

/-- The restored case of §10.2.3: from the fixed point `d_*` of `rootCorrect_core` at
`G^b = (H + Δ_all − E − β diag ν)⁻¹`, the field `ν^# = ν + d_*/√h` is the unique positive root of
the restored matrix and the conclusion holds with `ρ = κ/𝔪`. -/
theorem rootCorrect_main {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (cg : CellGrid l) (k : ℕ) {q τ T κ : ℝ} (C ρ₀ : ℝ) (hHΔ : RealSym (H + Δall))
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (hq : 0 ≤ q) (hq1 : q < 1)
    (hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹) (hGb : IsUnit (gB d Δall).det)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm) (hκp : 0 ≤ κp) (hG : cg.Comparable κm κp (ellOf d))
    (hρ₀ : 0 < ρ₀) (R β₁ : ℝ) (hR : 0 ≤ R) (hβ₁ : 0 ≤ β₁) (hRC : R ≤ C * (κ / d.m))
    (hβC : 16 * β₁ ≤ C * (κ / d.m))
    (hsqC : (2 / κm + (2 * κp / κm + 2) / ρ₀) * R ≤ C * (κ / d.m))
    (hτT : 7 ≤ Real.exp (2 * τ * T)) (hτT0 : 0 ≤ τ * T)
    (hyl : ∀ x, Real.exp (-(2 * τ * T)) / 2 ≤ (gB d Δall x x).im)
    (hyu : ∀ x, ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T))
    (ds : Site l → ℂ) (hfix : corrMap d (gB d Δall) ds = ds) (hloc : LocLe cg ds R)
    (hPds : IsUnit (rootFixed_Pd d (gB d Δall) ds).det)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
      (analyticQ (gField d (gB d Δall) (fun x => (t : ℂ) * ds x)) d.β) ((1 + q) / 2))
    (hdiag : ∀ x, ‖gField d (gB d Δall) ds x x - gB d Δall x x‖ ≤ (gB d Δall x x).im / 2)
    (hQblk : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (analyticQ (gField d (gB d Δall) ds) d.β - analyticQ d.G d.β) *
        projOn (Probe.cellSet cg J)) (β₁ * rootFixed_P cg (k + 10) I J))
    (hKblk : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, gField d (gB d Δall) ds, d.ν⟩ - kMat d) *
        projOn (Probe.cellSet cg J)) (β₁ * rootFixed_P cg (k + 10) I J)) :
    rootCorrect_Concl H Δall E d cg k q C κ τ T ρ₀ := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hshC : ((Real.sqrt d.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh.ne'
  set Gb := gB d Δall with hGbdef
  set νs : Site l → ℂ := fun x => d.ν x + ds x / ((Real.sqrt d.h : ℝ) : ℂ) with hνs
  have hpdet : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det := by
    rw [← isUnit_nonsing_inv_det_iff, ← hGbP]
    exact hGb
  have hpen : fieldPencil (H + Δall) E d.β νs = rootFixed_Pd d Gb ds := by
    rw [hνs, rootCorrect_pencil_shift, rootFixed_Pd, hGbP, nonsing_inv_nonsing_inv _ hpdet]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      have hk := rootCorrect_sqrt_hs d hm hβ
      have hk' : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, hk]
      rw [← hk']
      field_simp
    · simp [diagonal_apply_ne _ hab]
  have hGds : (fieldPencil (H + Δall) E d.β νs)⁻¹ = gField d Gb ds := by
    rw [hpen]
    rfl
  have hdiagν : ∀ x, gField d Gb ds x x = νs x := fun x => by
    have h1 := congrFun hfix x
    simp only [corrMap] at h1
    simp only [hνs]
    rw [← h1]
    field_simp
    ring
  have hyb : ∀ x, 0 < (Gb x x).im := fun x =>
    lt_of_lt_of_le (by positivity) (hyl x)
  have hyν : ∀ x, (Gb x x).im / 2 ≤ (νs x).im ∧ (νs x).im ≤ 3 * (Gb x x).im / 2 := fun x => by
    have h1 := hdiag x
    rw [hdiagν] at h1
    have h2 := Complex.abs_im_le_norm (νs x - Gb x x)
    rw [Complex.sub_im] at h2
    have h3 := abs_le.1 (h2.trans h1)
    constructor <;> linarith [h3.1, h3.2]
  have hroot : IsPositiveRoot (H + Δall) E d.β νs :=
    ⟨by rw [hpen]; exact hPds, fun x => by rw [hGds]; exact (hdiagν x).symm,
      fun x => lt_of_lt_of_le (by linarith [hyb x]) (hyν x).1⟩
  have hgap : AnalyticGap (analyticQ (fieldPencil (H + Δall) E d.β νs)⁻¹ d.β) ((1 + q) / 2) := by
    have h1 := hseg 1 ⟨zero_le_one, le_rfl⟩
    have e1 : (fun x => ((1 : ℝ) : ℂ) * ds x) = ds := by
      funext x
      simp
    rw [e1] at h1
    rw [hGds]
    exact h1
  have huniq : ∀ ν', IsPositiveRoot (H + Δall) E d.β ν' → ν' = νs := fun ν' h' =>
    positiveRoot_unique hHΔ.1 hHΔ.2 hβ ⟨by linarith, by linarith⟩ hroot hgap h'
  unfold rootCorrect_Concl
  refine ⟨⟨νs, hroot, fun ν' h' => huniq ν' h'⟩, fun ν' h' => ?_⟩
  obtain rfl := huniq ν' h'
  have hdst : (fun x => ((Real.sqrt d.h : ℝ) : ℂ) * (νs x - d.ν x)) = ds := by
    funext x
    simp only [hνs]
    field_simp
    ring
  have hresG : (restored H Δall E d νs).G = gField d Gb ds := hGds
  have hQe : analyticQ (restored H Δall E d νs).G (restored H Δall E d νs).β =
      analyticQ (gField d Gb ds) d.β := by rw [hresG]; rfl
  have hKe : kMat (restored H Δall E d νs) = kMat ⟨d.m, d.β, gField d Gb ds, d.ν⟩ := by
    unfold kMat
    rw [hresG]
    rfl
  have hρC : 0 ≤ C * (κ / d.m) := le_trans (by positivity) hβC
  have hβ₁C : β₁ ≤ C * (κ / d.m) := by linarith
  have hdst' : ∀ x, ((Real.sqrt d.h : ℝ) : ℂ) * (νs x - d.ν x) = ds x := fun x =>
    congrFun hdst x
  dsimp only
  simp only [hdst']
  refine ⟨hfix, hseg, fun x => ?_, rootCorrect_loc_mono hR hRC hloc, fun I J => ?_,
    fun I J => ?_, ?_, fun I => ?_, fun x => ?_, fun x₀ y₀ R' hR' => ?_⟩
  · change (Gb x x).im / 2 ≤ (νs x).im ∧ (νs x).im ≤ 2 * (Gb x x).im
    have := hyν x
    have := hyb x
    constructor <;> linarith
  · rw [hQe]
    refine rootFixed_op_mono (mul_nonneg hβ₁ (rootFixed_P_pos cg _ I J).le) ?_ (hQblk I J)
    exact (mul_le_mul_of_nonneg_right hβ₁C (rootFixed_P_pos cg _ I J).le).trans
      (rootCorrect_P_half cg k _ hρC I J)
  · rw [hKe]
    refine rootFixed_op_mono (mul_nonneg hβ₁ (rootFixed_P_pos cg _ I J).le) ?_ (hKblk I J)
    exact (mul_le_mul_of_nonneg_right hβ₁C (rootFixed_P_pos cg _ I J).le).trans
      (rootCorrect_P_half cg k _ hρC I J)
  · rw [hQe]
    exact rootFixed_op_mono (by positivity) hβC
      (rootCorrect_op_of_blocks cg (k + 10) (by omega) _ β₁ hβ₁ hQblk)
  · refine le_trans ?_ ((hloc I).trans (pow_le_pow_left₀ hR hRC 2))
    refine Finset.sum_le_sum fun a _ => ?_
    have hya : 0 < (νs a).im := hroot.2.2 a
    have hy0 : 0 < d.y a := hy a
    have e1 : Real.sqrt ((restored H Δall E d νs).mass a) = Real.sqrt d.h * (νs a).im := by
      change Real.sqrt (d.h * (νs a).im ^ 2) = _
      rw [Real.sqrt_mul hh.le, Real.sqrt_sq hya.le]
    have e2 : Real.sqrt (d.mass a) = Real.sqrt d.h * (d.ν a).im := by
      rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq hy0.le]
      rfl
    have e3 : Real.sqrt d.h * (νs a).im - Real.sqrt d.h * (d.ν a).im = (ds a).im := by
      rw [← hdst' a, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.sub_im]
      ring
    rw [e1, e2, e3]
    have := Complex.abs_im_le_norm (ds a)
    have h0 := abs_nonneg (ds a).im
    calc (ds a).im ^ 2 = |(ds a).im| ^ 2 := (sq_abs _).symm
      _ ≤ ‖ds a‖ ^ 2 := pow_le_pow_left₀ h0 this 2
  · change ‖νs x‖ + 1 / (νs x).im ≤ Real.exp (7 * τ * T)
    set E2 := Real.exp (2 * τ * T) with hE2
    set E5 := Real.exp (5 * τ * T) with hE5
    have hE2p : 0 < E2 := Real.exp_pos _
    have hE25 : E2 ≤ E5 := Real.exp_le_exp.2 (by linarith)
    have hE7 : Real.exp (7 * τ * T) = E2 * E5 := by
      rw [hE2, hE5, ← Real.exp_add]
      ring_nf
    have hyb0 := hyb x
    have h1 : ‖νs x‖ ≤ 3 * E5 := by
      have e1 := hdiag x
      rw [hdiagν] at e1
      have e2 := norm_le_norm_add_norm_sub' (νs x) (Gb x x)
      have e3 := Complex.im_le_norm (Gb x x)
      have e4 := hyu x
      linarith
    have h2 : 1 / (νs x).im ≤ 4 * E2 := by
      have e1 := (hyν x).1
      have e2 := hyl x
      have e3 : Real.exp (-(2 * τ * T)) = 1 / E2 := by rw [Real.exp_neg, hE2, one_div]
      rw [e3] at e2
      rw [div_le_iff₀ (by linarith)]
      have e4 : 1 / E2 * E2 = 1 := by field_simp
      nlinarith
    rw [hE7]
    nlinarith
  · have e1 : ∀ a, (restored H Δall E d νs).ν a - d.ν a = ds a / ((Real.sqrt d.h : ℝ) : ℂ) :=
      fun a => by
        change νs a - d.ν a = _
        simp only [hνs]
        ring
    simp only [e1]
    refine (rootCorrect_sqW d cg hm hβ hox hoy hκ hκp hG ρ₀ hρ₀ ds R hR hloc x₀ y₀ R' hR').trans ?_
    exact mul_le_mul_of_nonneg_right hsqC (Nat.cast_nonneg _)

/-- The absorption of the restoration error `ε = e^{−e^{2T}}` of §10.2.1 into the bounds of
(10.17) at the scale `Ω = e^{e^T}`: with `|Λ| ≤ Ω²`, `ρ ≥ 1/Ω`, `c ≥ Ω^{−5}`,
`y_l ≥ 1/(2Ω)` and `εΩ^{e+15} ≤ 1/(3K₀^e)`, the five smallness conditions of the passages hold. -/
theorem rootCorrect_budget (Ω ε K₀ ρ yl N β h : ℝ) (e : ℕ) (he : 4 ≤ e) (hΩ : 1 ≤ Ω)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hK₀ : 1 ≤ K₀) (htiny : ε * Ω ^ (e + 15) ≤ 1 / (3 * K₀ ^ e))
    (hN0 : 0 ≤ N) (hN : N ≤ Ω ^ 2) (hρ : 1 / Ω ≤ ρ) (hyl : 1 / (2 * Ω) ≤ yl) (hyl1 : yl ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    N ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 ≤ 1 / (K₀ * Ω) ^ e ∧
    N * (Real.sqrt h * ε) ^ 2 ≤ ρ ^ 2 ∧
    N * (β * (ε * (2 * Ω ^ 3 + ε))) ≤ ρ * (1 / (K₀ * Ω) ^ e) ∧
    N * (Real.sqrt Ω * ε) / (1 / Ω ^ 5) ≤ Real.sqrt yl * (1 / (K₀ * Ω) ^ 4) ∧
    ε ≤ yl := by
  have hΩ0 : 0 < Ω := by linarith
  have hK0 : 0 < K₀ := by linarith
  have hKe : 1 ≤ K₀ ^ e := one_le_pow₀ hK₀
  have hK4e : K₀ ^ 4 ≤ K₀ ^ e := pow_le_pow_right₀ hK₀ he
  have hpow : ∀ n, 1 ≤ Ω ^ n := fun n => one_le_pow₀ hΩ
  have hab : ∀ k n : ℕ, k + n ≤ e + 15 → ε * Ω ^ k * Ω ^ n ≤ 1 / (3 * K₀ ^ e) :=
    fun k n hkn => rootCorrect_absorb hΩ hε0 hkn htiny
  have h3 : 1 / (3 * K₀ ^ e) * (3 * K₀ ^ e) = 1 := by field_simp
  have hsq : Real.sqrt Ω ≤ Ω := by
    rw [Real.sqrt_le_left hΩ0.le]
    nlinarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `N²Ωε Ω^{10} ≤ εΩ^{15} ≤ 1/(K₀Ω)^e`
    have h1 := hab 15 e (by omega)
    have e1 : N ^ 2 * (Ω * ε) / (1 / Ω ^ 5) ^ 2 = N ^ 2 * (Ω * ε) * (Ω ^ 5) ^ 2 := by
      field_simp
    rw [e1, mul_pow, le_div_iff₀ (by positivity)]
    calc N ^ 2 * (Ω * ε) * (Ω ^ 5) ^ 2 * (K₀ ^ e * Ω ^ e)
        ≤ (Ω ^ 2) ^ 2 * (Ω * ε) * (Ω ^ 5) ^ 2 * (K₀ ^ e * Ω ^ e) := by gcongr
      _ = K₀ ^ e * (ε * Ω ^ 15 * Ω ^ e) := by ring
      _ ≤ K₀ ^ e * (1 / (3 * K₀ ^ e)) := by gcongr
      _ ≤ 1 := by
          have : K₀ ^ e * (1 / (3 * K₀ ^ e)) = 1 / 3 := by field_simp
          rw [this]
          norm_num
  · have h1 := hab 4 0 (by omega)
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hsh : Real.sqrt h ^ 2 ≤ 1 := by rw [Real.sq_sqrt hh0]; exact hh1
    have hρ2 : 1 / Ω ^ 2 ≤ ρ ^ 2 := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hρ 2
    refine le_trans ?_ hρ2
    rw [le_div_iff₀ (by positivity)]
    calc N * (Real.sqrt h * ε) ^ 2 * Ω ^ 2 = N * Real.sqrt h ^ 2 * ε ^ 2 * Ω ^ 2 := by ring
      _ ≤ Ω ^ 2 * 1 * ε * Ω ^ 2 := by gcongr
      _ = ε * Ω ^ 4 * Ω ^ 0 := by ring
      _ ≤ 1 / (3 * K₀ ^ e) := h1
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
  · have h1 := hab 6 e (by omega)
    have hρP : 1 / Ω * (1 / (K₀ * Ω) ^ e) ≤ ρ * (1 / (K₀ * Ω) ^ e) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
    refine le_trans ?_ hρP
    rw [mul_pow, one_div_mul_one_div, le_div_iff₀ (by positivity)]
    have hε3 : ε ≤ Ω ^ 3 := le_trans hε1 (hpow 3)
    calc N * (β * (ε * (2 * Ω ^ 3 + ε))) * (Ω * (K₀ ^ e * Ω ^ e))
        ≤ Ω ^ 2 * (1 * (ε * (2 * Ω ^ 3 + Ω ^ 3))) * (Ω * (K₀ ^ e * Ω ^ e)) := by gcongr
      _ = 3 * K₀ ^ e * (ε * Ω ^ 6 * Ω ^ e) := by ring
      _ ≤ 3 * K₀ ^ e * (1 / (3 * K₀ ^ e)) := by gcongr
      _ = 1 := by rw [mul_comm]; exact h3
  · have h1 := hab 13 0 (by omega)
    have hyl0 : 0 ≤ yl := le_trans (by positivity) hyl
    have hsy : yl ≤ Real.sqrt yl := by
      rw [Real.le_sqrt hyl0 hyl0]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hyl.trans hsy) (by positivity))
    have e1 : N * (Real.sqrt Ω * ε) / (1 / Ω ^ 5) = N * (Real.sqrt Ω * ε) * Ω ^ 5 := by
      field_simp
    rw [e1, mul_pow, one_div_mul_one_div, le_div_iff₀ (by positivity)]
    calc N * (Real.sqrt Ω * ε) * Ω ^ 5 * (2 * Ω * (K₀ ^ 4 * Ω ^ 4))
        ≤ Ω ^ 2 * (Ω * ε) * Ω ^ 5 * (2 * Ω * (K₀ ^ e * Ω ^ 4)) := by gcongr
      _ = 2 * K₀ ^ e * (ε * Ω ^ 13 * Ω ^ 0) := by ring
      _ ≤ 2 * K₀ ^ e * (1 / (3 * K₀ ^ e)) := by gcongr
      _ ≤ 1 := by
          have : 2 * K₀ ^ e * (1 / (3 * K₀ ^ e)) = 2 / 3 := by field_simp
          rw [this]
          norm_num
  · have h1 := hab 1 0 (by omega)
    refine le_trans ?_ hyl
    rw [le_div_iff₀ (by positivity)]
    calc ε * (2 * Ω) = 2 * (ε * Ω ^ 1 * Ω ^ 0) := by ring
      _ ≤ 2 * (1 / (3 * K₀ ^ e)) := by gcongr
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith

end Conclusion

section Instance

open Anderson2D.Host

variable {l : ℕ} [NeZero l]

/-- The scales of a return time `T ≥ Clog log(e𝔪)`, §10.2.1: with `X = e^T`, `Ω = e^X`,
`1 ≤ 𝔪 ≤ X`, `L ≤ Ω`, `β ≤ 1`, `y ≥ 1/X`, `βy ≤ Ω`, `c ≥ Ω^{−5}`, `ℓ ≥ 1` and
`e^{−2τT}/2 ≥ 1/(2Ω)`. -/
theorem rootCorrect_scales (d : RespData l) {T cvol α τ Clog : ℝ} (hm1 : 1 ≤ d.m)
    (hClog1 : 1 ≤ Clog) (hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T)
    (hvol : pVol l ≤ cvol * d.m) (hcvol1 : cvol ≤ 1) (hβT : d.β = Real.exp (-T) / d.m)
    (hy : ∀ a, 0 < d.y a) (hcap : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T))
    (hα1 : α ≤ 1 / 2) (hτ0 : 0 ≤ τ) (hτ2 : 2 * τ ≤ 1) :
    0 ≤ T ∧ T + 1 ≤ Real.exp T ∧ 1 ≤ Real.exp T ∧ Real.exp T ≤ Real.exp (Real.exp T) ∧
    d.m ≤ Real.exp T ∧ (l : ℝ) ≤ Real.exp (Real.exp T) ∧
    (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T) ^ 2 ∧ 0 < d.β ∧ d.β ≤ 1 ∧
    (∀ a, 1 / Real.exp T ≤ d.y a) ∧ (∀ a, d.β * d.y a ≤ Real.exp (Real.exp T)) ∧
    d.h ≤ 1 ∧ (∀ a, 1 / Real.exp (Real.exp T) ^ 5 ≤ d.mass a) ∧ 1 ≤ ellOf d ∧
    1 / (2 * Real.exp (Real.exp T)) ≤ Real.exp (-(2 * τ * T)) / 2 ∧
    Real.exp (-(2 * τ * T)) / 2 ≤ 1 ∧
    Real.exp (-Real.exp (2 * T)) = Real.exp (-Real.exp T ^ 2) ∧
    1 / (d.β * (1 / Real.exp T)) ≤ Real.exp (Real.exp T) ^ 3 := by
  set X := Real.exp T with hX
  set Ω := Real.exp X with hΩ
  have hm : 0 < d.m := by linarith
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hlogT : Real.log (Real.exp 1 * d.m) ≤ T :=
    le_trans (le_mul_of_one_le_left (by linarith) hClog1) hT
  have hT0 : 0 ≤ T := by linarith
  have hX1 : 1 ≤ X := Real.one_le_exp hT0
  have hTX : T + 1 ≤ X := Real.add_one_le_exp T
  have hXΩ : X ≤ Ω := by have := Real.add_one_le_exp X; linarith
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hmX : d.m ≤ X := by
    have h1 : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    calc d.m = Real.exp (Real.log d.m) := (Real.exp_log hm).symm
      _ ≤ X := Real.exp_le_exp.2 (by linarith)
  have hlΩ : (l : ℝ) ≤ Ω := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    have h1 : Real.log ((l : ℝ) ^ 2) ≤ X := by
      have h2 : cvol * d.m ≤ d.m := by
        have := mul_le_mul_of_nonneg_right hcvol1 hm.le
        linarith
      have h3 := hvol.trans h2
      unfold pVol at h3
      linarith
    calc (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      _ = Real.exp (Real.log ((l : ℝ) ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Ω := Real.exp_le_exp.2 h1
  have hcard : (Fintype.card (Site l) : ℝ) ≤ Ω ^ 2 := by
    have : Fintype.card (Site l) = l * l := by simp [Fintype.card_prod, ZMod.card]
    rw [this]
    push_cast
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  have heT : Real.exp (-T) = 1 / X := by rw [Real.exp_neg, hX, one_div]
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hβ1 : d.β ≤ 1 := by
    rw [hβT, heT, div_div, div_le_one (by positivity)]
    nlinarith
  have hαT : α * T ≤ T := by nlinarith
  have hyU : ∀ a, d.y a ≤ X := fun a => by
    have h1 := hcap a
    have h2 : 0 < 1 / d.y a := by have := hy a; positivity
    have h3 := Complex.im_le_norm (d.ν a)
    have h4 : Real.exp (α * T) ≤ X := Real.exp_le_exp.2 hαT
    change (d.ν a).im ≤ X
    linarith
  have hyL : ∀ a, 1 / X ≤ d.y a := fun a => by
    have h1 := hcap a
    have h2 : 1 / d.y a ≤ X := by
      have := norm_nonneg (d.ν a)
      linarith [Real.exp_le_exp.2 hαT]
    have hya := hy a
    rw [div_le_iff₀ hya] at h2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hRy : ∀ a, d.β * d.y a ≤ Ω := fun a => by
    have := hyU a
    have := hy a
    nlinarith
  have hh : 0 < d.h := div_pos hβ hm
  have hh1 : d.h ≤ 1 := by
    rw [RespData.h, div_le_one hm]
    linarith
  have hhX : 1 / X ^ 3 ≤ d.h := by
    rw [RespData.h, hβT, heT, div_div, div_le_div_iff₀ (by positivity) (by positivity),
      show 1 / X * X ^ 3 = X ^ 2 by field_simp]
    nlinarith
  have hcl : ∀ a, 1 / Ω ^ 5 ≤ d.mass a := fun a => by
    have h1 := hyL a
    have h2 : 1 / X ^ 2 ≤ d.y a ^ 2 := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 1 / Ω ^ 5 ≤ 1 / X ^ 5 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by linarith) hXΩ 5)
    calc 1 / Ω ^ 5 ≤ 1 / X ^ 5 := h3
      _ = 1 / X ^ 3 * (1 / X ^ 2) := by field_simp
      _ ≤ d.h * d.y a ^ 2 := mul_le_mul hhX h2 (by positivity) hh.le
  have hℓ1 : 1 ≤ ellOf d := by
    unfold ellOf
    rw [le_div_iff₀ (Real.sqrt_pos.2 hh), one_mul]
    calc Real.sqrt d.h ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh1
      _ = 1 := Real.sqrt_one
  have hylL : 1 / (2 * Ω) ≤ Real.exp (-(2 * τ * T)) / 2 := by
    have h1 : Real.exp (-T) ≤ Real.exp (-(2 * τ * T)) := Real.exp_le_exp.2 (by nlinarith)
    rw [heT] at h1
    have h2 : 1 / Ω ≤ 1 / X := one_div_le_one_div_of_le (by linarith) hXΩ
    have : 1 / (2 * Ω) = 1 / Ω / 2 := by field_simp
    rw [this]
    linarith
  have hyl1 : Real.exp (-(2 * τ * T)) / 2 ≤ 1 := by
    have : Real.exp (-(2 * τ * T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have hεX : Real.exp (-Real.exp (2 * T)) = Real.exp (-X ^ 2) := by
    rw [hX, sq, ← Real.exp_add]
    ring_nf
  have hΓ : 1 / (d.β * (1 / X)) ≤ Ω ^ 3 := by
    have h2 : 1 / (d.β * (1 / X)) = X * d.m * X := by
      rw [hβT, heT]
      field_simp
    rw [h2]
    calc X * d.m * X ≤ X * X * X := by gcongr
      _ = X ^ 3 := by ring
      _ ≤ Ω ^ 3 := pow_le_pow_left₀ (by linarith) hXΩ 3
  exact ⟨hT0, hTX, hX1, hXΩ, hmX, hlΩ, hcard, hβ, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX,
    hΓ⟩

end Instance

section Main

open Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and every passage of §10.2.3 in one declaration
/-- §10.2.3, the root correction: (10.18)–(10.21) and
(10.9). The restored matrix has a unique positive root `ν^#`;
`d_* = √h(ν^# − ν)` is a fixed point of `𝓕` with `Q_{A(td_*)}` of norm `≤ (1+q)/2` on the
segment, `y^b/2 ≤ y^# ≤ 2y^b`, and the three lines of (10.9) hold with `ρ = κ/𝔪`, on a grid whose
arcs are labelled in cyclic order. -/
theorem root_correct (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn An b τ α Cpol cvol : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < An → 0 < b →
      b ≤ 1 / 200 → 0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α →
      α ≤ τ / 100 → 0 < Cpol → 0 < cvol → cvol ≤ 1 →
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
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        let dst : Site l → ℂ := fun x => (Real.sqrt d.h : ℂ) * (ν' x - d.ν x)
        corrMap d (gB d Δall) dst = dst ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
          (analyticQ (gField d (gB d Δall) (fun x => (t : ℂ) * dst x)) d.β) ((1 + q) / 2)) ∧
        (∀ x, (gB d Δall x x).im / 2 ≤ ds.y x ∧ ds.y x ≤ 2 * (gB d Δall x x).im) ∧
        LocLe cg dst (C * (κ / d.m)) ∧
        GridNormLe cg (((k : ℝ) + 10) / 2) (analyticQ ds.G ds.β - analyticQ d.G d.β)
          (C * (κ / d.m)) ∧
        GridNormLe cg (((k : ℝ) + 10) / 2) (kMat ds - kMat d) (C * (κ / d.m)) ∧
        OpNormLe (analyticQ ds.G ds.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        (∀ I, ∑ a ∈ Probe.cellSet cg I, (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 ≤
          (C * (κ / d.m)) ^ 2) ∧
        (∀ x, ‖ds.ν x‖ + 1 / ds.y x ≤ Real.exp (7 * τ * T)) ∧
        ∀ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf d ≤ R →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ds.ν a - d.ν a‖ ^ 2) ≤ C * (κ / d.m) * R :=
by
  obtain ⟨Cj, Cgeo, hCjg, hTP⟩ := transfer_patch κm κp clo chi hκ hc
  intro k S hk hSm hS1 ρ₀ q Hn An b τ α Cpol cvol hρ₀ hq hq1 hHn hAn hb hb1 hτ hτb hα hατ hCpol
    hcvol hcvol1
  obtain ⟨C₁, s₁, Clog₁, m₁, hC₁, hs₁, hP⟩ := hTP k S hk hSm hS1 q Hn An b τ α Cpol cvol hq hq1
    hHn hAn hb hb1 hτ hτb hα hατ hCpol hcvol hcvol1
  have hκm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  have hchi : 0 < chi := lt_of_lt_of_le hc.1 hc.2
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  have he8 : 8 ≤ k + 10 := by omega
  set c₀ : ℝ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set BK : ℝ := (2 / c₀) ^ (8 * k) * Real.sqrt (chi * Hn) with hBK
  have hBK0 : 0 < BK := by positivity
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set A₁ : ℝ := C₁ + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set D₄ : ℝ := Cj 4 * (1 + S 4) ^ (2 * 4 + 6) with hD₄
  have hD₄0 : 0 ≤ D₄ := by
    have := (hCjg 4).1
    have := hS1 4
    positivity
  set Dc : ℝ := Real.sqrt 2 * D₄ / c₀ ^ 4 + 1 with hDc
  have hDc0 : 0 < Dc := by positivity
  set Zc : ℝ := 2 ^ (k + 10) * 32 with hZc
  have hZc0 : 0 < Zc := by positivity
  set B' : ℝ := BK + A₁ with hB'
  set εd : ℝ := min 1 ((1 - q) / (448 * BK)) with hεd
  have hεd0 : 0 < εd := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεd1 : εd ≤ 1 := min_le_left _ _
  have hεq : 112 * εd * BK ≤ (1 - q) / 4 := by
    have h1 : εd ≤ (1 - q) / (448 * BK) := min_le_right _ _
    have h2 : 112 * εd * BK ≤ 112 * ((1 - q) / (448 * BK)) * BK := by gcongr
    refine h2.trans (le_of_eq ?_)
    field_simp
    norm_num
  set Kst : ℝ := 2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1 with hKst
  have hKst0 : 0 < Kst := by
    have : 0 < 1 - q := by linarith
    positivity
  have hball : 4 / εd ^ 3 * A₁ ≤ (1 - q) / 2 * Kst := by
    rw [hKst]
    have : 0 < 1 - q := by linarith
    have e1 : (1 - q) / 2 * (2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1) =
        4 / εd ^ 3 * A₁ + (1 - q) / 2 := by field_simp
    rw [e1]
    linarith
  set Csq : ℝ := 2 / κm + (2 * κp / κm + 2) / ρ₀ with hCsq
  have hCsq0 : 0 ≤ Csq := by positivity
  set Cb1 : ℝ := A₁ + 6 * L * Zc * B' * Kst with hCb1
  have hCb10 : 0 < Cb1 := by positivity
  set C : ℝ := (16 * Cb1 + Kst) * (1 + Csq) with hC
  have hC0 : 0 < C := by positivity
  set s : ℝ := min s₁ (min 1 (min (1 / (2 * L * Zc * Kst))
    (min (1 / (64 * Dc ^ 2 * Kst)) ((1 - q) / (64 * Cb1))))) with hs
  have hs0 : 0 < s := by
    have : 0 < 1 - q := by linarith
    refine lt_min hs₁ (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set a : ℝ := 1 / (3 * K₀ ^ (k + 10)) with ha
  have ha0 : 0 < a := by positivity
  set Clog : ℝ := max (max Clog₁ 1) (max (Cpol / α) (max (71 / (100 * τ))
    (max (4 / τ) (((k + 10 + 15 : ℕ) : ℝ) + |Real.log a| + 1)))) with hClog
  have hClog1 : 1 ≤ Clog := le_trans (le_max_right _ _) (le_max_left _ _)
  have hClogC₁ : Clog₁ ≤ Clog := le_trans (le_max_left _ _) (le_max_left _ _)
  have hClogP : Cpol / α ≤ Clog := le_trans (le_max_left _ _) (le_max_right _ _)
  have hClog71 : 71 / (100 * τ) ≤ Clog :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hClogτ : 4 / τ ≤ Clog := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hClogX : ((k + 10 + 15 : ℕ) : ℝ) + |Real.log a| + 1 ≤ Clog := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, s, Clog, max m₁ 1, hC0, hs0, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  rcases hκ01 with hκ1 | ⟨rfl, rfl⟩
  swap
  · exact rootCorrect_kappa0 cg k C ρ₀ hH hroot hG hβ hq hq1 hQ hcap' (by linarith) hT0
  -- the restored case `κ ≥ 1`
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρs : ρ ≤ s := hκs
  have hρs₁ : ρ ≤ s₁ := hρs.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := hρs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ 1 / (2 * L * Zc * Kst) :=
    hρs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ3 : ρ ≤ 1 / (64 * Dc ^ 2 * Kst) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ4 : ρ ≤ (1 - q) / (64 * Cb1) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlogpos : 0 ≤ Real.log (Real.exp 1 * d.m) := by linarith
  have hT₁ : Clog₁ * Real.log (Real.exp 1 * d.m) ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right hClogC₁ hlogpos) hT
  have hPx := hP l H Δall E d cg Δc Sc T κ (le_trans (le_max_left _ _) hm₀) hT₁ hTvol hvol
    hTH hox hoy (Or.inl hκ1) hρs₁
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ := rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (hpatch _).1.2.1)
  have hGds : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hGν : ∀ z, d.G z z = d.ν z := fun z => by rw [hG]; exact (hroot.2.1 z).symm
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * T)) :=
    fun x u hu v => transferCells_restored hτ hτ1 hα hατ hCpol hcvol1 hClogP hClog71 hm1 hT hvol
      hTH (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v
  -- the scales `X = e^T`, `Ω = e^X`, `ε = e^{−X²}`
  obtain ⟨-, hTX, hX1, hXΩ, -, hlΩ, hcard, -, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX, hΓ0⟩ :=
    rootCorrect_scales d hm1 hClog1 hT hvol hcvol1 hβT hy hcap' (by linarith) hτ.le
      (by linarith)
  set X : ℝ := Real.exp T with hX
  set Ω : ℝ := Real.exp X with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * T)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * T)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.exp_pos (2 * T); linarith)
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hβ0 : 0 ≤ d.β := hβ.le
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hh : 0 < d.h := div_pos hβ hm
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hmX : d.m ≤ X := by
    have h1 := Real.add_one_le_exp (Real.log d.m)
    rw [Real.exp_log hm] at h1
    have h2 : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have h3 : Real.log (Real.exp 1 * d.m) ≤ T :=
      le_trans (le_mul_of_one_le_left hlogpos hClog1) hT
    calc d.m = Real.exp (Real.log d.m) := (Real.exp_log hm).symm
      _ ≤ X := Real.exp_le_exp.2 (by linarith)
  have hρL : 1 / Ω ≤ ρ := by
    calc 1 / Ω ≤ 1 / d.m := one_div_le_one_div_of_le hm (hmX.trans hXΩ)
      _ ≤ κ / d.m := div_le_div_of_nonneg_right hκ1 hm.le
  -- the patch data
  have hvi : ∀ x, yl ≤ (gB d Δall x x).im := fun x => (hPx x).2.2.2.2.2.1
  have hvi' : ∀ x, ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T) :=
    fun x => (hPx x).2.2.2.2.2.2.2
  have htiny : ε * Ω ^ (k + 10 + 15) ≤ 1 / (3 * K₀ ^ (k + 10)) := by
    rw [hεX]
    exact rootCorrect_tiny X a (k + 10 + 15) ha0 (by linarith)
  obtain ⟨hb1', hb2, hb3, hb4, hb5⟩ := rootCorrect_budget Ω ε K₀ ρ yl
    (Fintype.card (Site l) : ℝ) d.β d.h (k + 10) (by omega) hΩ1 hε0 hε1 hK₀1 htiny hcard0 hcard
    hρL hylL hyl1 hβ0 hβ1 hh.le hh1
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) :=
    fun n u v => by
      have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
      have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
        have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
        rw [hK₀]
        linarith
      have h3 := rootFixed_P_ge cg n _ _ _ h2
      rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  have hΓ : ∀ u v, ‖gB d Δall u v‖ ≤ Ω ^ 3 := fun u v => by
    have h1 := (pencil_inv_le (E := E) hHΔ hβ (by positivity : (0 : ℝ) < 1 / X) hyL).2
    rw [← hGbP] at h1
    exact (rootCorrect_entry h1 (by positivity) u v).trans hΓ0
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  -- the passages
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hb1'
  have hploc : ∀ x, LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gp x z z - d.ν z))
      (C₁ * ρ) := fun x => by
    have h := (hPx x).2.2.1
    simp only [hGν] at h
    exact h
  have hloc0 := rootCorrect_glob_loc d cg (gB d Δall) Gp (C₁ * ρ) ρ ε (by positivity)
    hρ0.le hploc hrest hb2
  have hpQ : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => a ^ 2) (Gp x) - analyticQ d.G d.β) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P] at h
      exact h
  have hpK : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) (Gp x) - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P, rootCorrect_Fm_K ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩] at h
      exact h
  have hQb := rootCorrect_glob_F cg d.β hβ (fun a => a ^ 2) rootCorrect_phiQ
    (analyticQ d.G d.β) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpQ hrest hΓ (hP0 (k + 10)) hb3
  have hKb := rootCorrect_glob_F cg d.β hβ (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) rootCorrect_phiK
    (kMat d) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpK hrest hΓ (hP0 (k + 10)) hb3
  have hpcol : ∀ x, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ 4 : ℝ) *
      ((Rmat d * Gp x) *ᵥ Pi.single x 1) a) ≤ D₄ * Real.sqrt (Gp x x x).im :=
    fun x => (hPx x).1 4 (by omega)
  have hcol := rootCorrect_glob_col d cg hm hβ hc hox hoy hκm hκp hcomp (gB d Δall) Gp hGs hGps
    D₄ Ω ε (1 / Ω ^ 5) yl (1 / (K₀ * Ω) ^ 4) hD₄0 hε0 hcm0 hcm1 hcl hRy hpcol hrest hb5
    (fun x => hvi x) (hP0 4) (by positivity) hb4
  have hQref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * analyticQ d.G d.β *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (analyticQ d.G d.β) (fun x z => by
        simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hβ.le]
        exact le_rfl) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hKref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hyb : ∀ x, 0 < (gB d Δall x x).im := fun x =>
    lt_of_lt_of_le (by positivity) (hvi x)
  -- the smallness of `ρ`
  have hs1 : L * (Kst * ρ) * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ L * Zc * Kst)
    have h2 : L * Zc * Kst * (1 / (2 * L * Zc * Kst)) = 1 / 2 := by field_simp
    rw [h2] at h1
    calc L * (Kst * ρ) * (2 ^ (k + 10) * 32) = L * Zc * Kst * ρ := by rw [hZc]; ring
      _ ≤ 1 / 2 := h1
  have hs2 : 32 * Dc ^ 2 * (Kst * ρ) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ3 (by positivity : (0 : ℝ) ≤ 32 * Dc ^ 2 * Kst)
    have h2 : 32 * Dc ^ 2 * Kst * (1 / (64 * Dc ^ 2 * Kst)) = 1 / 2 := by field_simp; norm_num
    rw [h2] at h1
    calc 32 * Dc ^ 2 * (Kst * ρ) = 32 * Dc ^ 2 * Kst * ρ := by ring
      _ ≤ 1 / 2 := h1
  have hβ₁e : A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ) = Cb1 * ρ := by
    rw [hCb1, hB', hZc]
    ring
  have hs3 : 16 * (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) ≤
      (1 - q) / 4 := by
    rw [hβ₁e]
    have h1 := mul_le_mul_of_nonneg_left hρ4 (by positivity : (0 : ℝ) ≤ 16 * Cb1)
    have h2 : 16 * Cb1 * ((1 - q) / (64 * Cb1)) = (1 - q) / 4 := by field_simp; norm_num
    rw [h2] at h1
    linarith
  have hloc0' : LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δall z z - d.ν z))
      (A₁ * ρ) := rootCorrect_loc_mono (by positivity) (le_of_eq (by rw [hA₁]; ring)) hloc0
  have hQb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (analyticQ (gB d Δall) d.β - analyticQ d.G d.β) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J =>
    rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hQb I J)
  have hKb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, gB d Δall, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J => by
    rw [rootCorrect_Fm_K ⟨d.m, d.β, gB d Δall, d.ν⟩]
    exact rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hKb I J)
  obtain ⟨ds, hfix, hloc, hPds, hseg, hdiag, hQblk, hKblk⟩ := rootCorrect_core d cg hm hβ hy
    (gB d Δall) hGb hGs (k + 10) he8 q BK A₁ L Dc ρ εd Kst hq hq1 hBK0.le hA₁0.le hL0.le hρ0.le hρ1
    hεd0 hεd1 hεq hKst0.le hball hs1 hs2 hs3 hQ hQref hKref hCb hloc0' hQb' hKb' hcol hyb
  -- the conclusion
  have hτT : 4 ≤ τ * T := by
    have h1 : 4 / τ ≤ T := hClogτ.trans hTC
    rw [div_le_iff₀ hτ] at h1
    linarith
  have hC16 : 16 * Cb1 + Kst ≤ C := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hCsq0)
  have hCK : Kst ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) hC16
  have hCb : 16 * Cb1 ≤ C := le_trans (le_add_of_nonneg_right hKst0.le) hC16
  have hCs : Csq * Kst ≤ C := by
    calc Csq * Kst ≤ Csq * (16 * Cb1 + Kst) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hCsq0
      _ ≤ 1 * (16 * Cb1 + Kst) + Csq * (16 * Cb1 + Kst) := le_add_of_nonneg_left (by positivity)
      _ = C := by rw [hC]; ring
  refine rootCorrect_main cg k C ρ₀ hHΔ hm hβ hy hq hq1 hGbP hGb hox hoy hκm hκp hcomp hρ₀
    (Kst * ρ) (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ (mul_nonneg hτ.le hT0) hvi hvi' ds hfix hloc hPds hseg hdiag
    hQblk hKblk
  · exact mul_le_mul_of_nonneg_right hCK hρ0.le
  · rw [hβ₁e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCb hρ0.le
  · calc (2 / κm + (2 * κp / κm + 2) / ρ₀) * (Kst * ρ) = Csq * Kst * ρ := by rw [hCsq]; ring
      _ ≤ C * ρ := mul_le_mul_of_nonneg_right hCs hρ0.le
  · have h1 := Real.add_one_le_exp (2 * τ * T)
    have h2 : 2 * τ * T = 2 * (τ * T) := by ring
    rw [h2] at h1 ⊢
    linarith

end Main

end Anderson2D.Return

namespace Anderson2D.Return

open Anderson2D.Host

set_option maxHeartbeats 1000000 in
-- the proof assembles the constants and every passage of §10.2.3 in one declaration
/-- §10.2.3, the root correction (10.18)–(10.21) and (10.9), with `C_log` fixed before the
operator bound `A_n`: the restored matrix has a unique positive root `ν^#`, `d_* = √h(ν^# − ν)`
is a fixed point of `𝓕`, and the three lines of (10.9) hold with `ρ = κ/𝔪`, on a grid whose arcs
are labelled in cyclic order. -/
theorem root_correct' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ ρ₀ q Hn b τ α Cpol cvol : ℝ, 0 < ρ₀ → 0 ≤ q → q < 1 → 0 < Hn → 0 < b →
      b ≤ 1 / 200 → 0 < τ → τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α →
      α ≤ τ / 100 → 0 < Cpol → 0 < cvol → cvol ≤ 1 →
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
      (∃! ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν') ∧
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        let ds := restored H Δall E d ν'
        let dst : Site l → ℂ := fun x => (Real.sqrt d.h : ℂ) * (ν' x - d.ν x)
        corrMap d (gB d Δall) dst = dst ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, OpNormLe
          (analyticQ (gField d (gB d Δall) (fun x => (t : ℂ) * dst x)) d.β) ((1 + q) / 2)) ∧
        (∀ x, (gB d Δall x x).im / 2 ≤ ds.y x ∧ ds.y x ≤ 2 * (gB d Δall x x).im) ∧
        LocLe cg dst (C * (κ / d.m)) ∧
        GridNormLe cg (((k : ℝ) + 10) / 2) (analyticQ ds.G ds.β - analyticQ d.G d.β)
          (C * (κ / d.m)) ∧
        GridNormLe cg (((k : ℝ) + 10) / 2) (kMat ds - kMat d) (C * (κ / d.m)) ∧
        OpNormLe (analyticQ ds.G ds.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        (∀ I, ∑ a ∈ Probe.cellSet cg I, (Real.sqrt (ds.mass a) - Real.sqrt (d.mass a)) ^ 2 ≤
          (C * (κ / d.m)) ^ 2) ∧
        (∀ x, ‖ds.ν x‖ + 1 / ds.y x ≤ Real.exp (7 * τ * T)) ∧
        ∀ (x₀ y₀ : ZMod l) (R : ℕ), ρ₀ * ellOf d ≤ R →
          Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖ds.ν a - d.ν a‖ ^ 2) ≤ C * (κ / d.m) * R := by
  obtain ⟨Cj, Cgeo, hCjg, hTP⟩ := transfer_patch' κm κp clo chi hκ hc
  intro k S hk hSm hS1 ρ₀ q Hn b τ α Cpol cvol hρ₀ hq hq1 hHn hb hb1 hτ hτb hα hατ hCpol hcvol
    hcvol1
  obtain ⟨Clog₁, hTPA⟩ := hTP k S hk hSm hS1 q Hn b τ α Cpol cvol hq hq1 hHn hb hb1 hτ hτb hα hατ
    hCpol hcvol hcvol1
  have hκm := hκ.1
  have hκp : 0 ≤ κp := by linarith [hκ.2]
  set K₀ : ℝ := 1 + (1 + κp) / κm with hK₀
  have hK₀1 : 1 ≤ K₀ := by
    have : 0 ≤ (1 + κp) / κm := by positivity
    linarith
  set a : ℝ := 1 / (3 * K₀ ^ (k + 10)) with ha
  have ha0 : 0 < a := by positivity
  set Clog : ℝ := max (max Clog₁ 1) (max (Cpol / α) (max (71 / (100 * τ))
    (max (4 / τ) (((k + 10 + 15 : ℕ) : ℝ) + |Real.log a| + 1)))) with hClog
  have hClog1 : 1 ≤ Clog := le_trans (le_max_right _ _) (le_max_left _ _)
  have hClogC₁ : Clog₁ ≤ Clog := le_trans (le_max_left _ _) (le_max_left _ _)
  have hClogP : Cpol / α ≤ Clog := le_trans (le_max_left _ _) (le_max_right _ _)
  have hClog71 : 71 / (100 * τ) ≤ Clog :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hClogτ : 4 / τ ≤ Clog := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hClogX : ((k + 10 + 15 : ℕ) : ℝ) + |Real.log a| + 1 ≤ Clog := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨Clog, fun An hAn => ?_⟩
  obtain ⟨C₁, s₁, m₁, hC₁, hs₁, hP⟩ := hTPA An hAn
  have hchi : 0 < chi := lt_of_lt_of_le hc.1 hc.2
  have hτ1 : τ ≤ 1 / 1000 := by
    have h1 := (le_min_iff.1 hτb).2
    have h2 : 1 / (1000 * ((k : ℝ) + 15)) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith)
    linarith
  have he8 : 8 ≤ k + 10 := by omega
  set c₀ : ℝ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set BK : ℝ := (2 / c₀) ^ (8 * k) * Real.sqrt (chi * Hn) with hBK
  have hBK0 : 0 < BK := by positivity
  set L₀ : ℝ := Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6))
    with hL₀
  have hL₀0 : 0 ≤ L₀ := by
    have := (hCjg (k + 10)).1
    have := (hCjg (k + 10)).2
    have := hS1 (k + 10)
    positivity
  set L : ℝ := L₀ + 1 with hL
  have hL0 : 0 < L := by positivity
  set A₁ : ℝ := C₁ + 1 with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set D₄ : ℝ := Cj 4 * (1 + S 4) ^ (2 * 4 + 6) with hD₄
  have hD₄0 : 0 ≤ D₄ := by
    have := (hCjg 4).1
    have := hS1 4
    positivity
  set Dc : ℝ := Real.sqrt 2 * D₄ / c₀ ^ 4 + 1 with hDc
  have hDc0 : 0 < Dc := by positivity
  set Zc : ℝ := 2 ^ (k + 10) * 32 with hZc
  have hZc0 : 0 < Zc := by positivity
  set B' : ℝ := BK + A₁ with hB'
  set εd : ℝ := min 1 ((1 - q) / (448 * BK)) with hεd
  have hεd0 : 0 < εd := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hεd1 : εd ≤ 1 := min_le_left _ _
  have hεq : 112 * εd * BK ≤ (1 - q) / 4 := by
    have h1 : εd ≤ (1 - q) / (448 * BK) := min_le_right _ _
    have h2 : 112 * εd * BK ≤ 112 * ((1 - q) / (448 * BK)) * BK := by gcongr
    refine h2.trans (le_of_eq ?_)
    field_simp
    norm_num
  set Kst : ℝ := 2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1 with hKst
  have hKst0 : 0 < Kst := by
    have : 0 < 1 - q := by linarith
    positivity
  have hball : 4 / εd ^ 3 * A₁ ≤ (1 - q) / 2 * Kst := by
    rw [hKst]
    have : 0 < 1 - q := by linarith
    have e1 : (1 - q) / 2 * (2 * (4 / εd ^ 3 * A₁) / (1 - q) + 1) =
        4 / εd ^ 3 * A₁ + (1 - q) / 2 := by field_simp
    rw [e1]
    linarith
  set Csq : ℝ := 2 / κm + (2 * κp / κm + 2) / ρ₀ with hCsq
  have hCsq0 : 0 ≤ Csq := by positivity
  set Cb1 : ℝ := A₁ + 6 * L * Zc * B' * Kst with hCb1
  have hCb10 : 0 < Cb1 := by positivity
  set C : ℝ := (16 * Cb1 + Kst) * (1 + Csq) with hC
  have hC0 : 0 < C := by positivity
  set s : ℝ := min s₁ (min 1 (min (1 / (2 * L * Zc * Kst))
    (min (1 / (64 * Dc ^ 2 * Kst)) ((1 - q) / (64 * Cb1))))) with hs
  have hs0 : 0 < s := by
    have : 0 < 1 - q := by linarith
    refine lt_min hs₁ (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  refine ⟨C, s, max m₁ 1, hC0, hs0, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm₀ hT hTvol hvol hTH hox hoy hκ01 hκs
  obtain ⟨hH, hroot, hG, hm, hβT, hcomp, hmass, hpre, hΔr, -, -, hpatch, -, -⟩ := id hTH
  obtain ⟨hQ, hcap, hJ, -⟩ := hpre
  have hm1 : 1 ≤ d.m := le_trans (le_max_right _ _) hm₀
  have hlog : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have := Real.log_nonneg hm1
    linarith
  have hTC : Clog ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hlog) hT
  have hT0 : 0 ≤ T := by linarith
  have hβ : 0 < d.β := by rw [hβT]; positivity
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hcap' : ∀ x, ‖d.ν x‖ + 1 / d.y x ≤ Real.exp (α * T) := fun x => by
    have := hcap x x x
    have := norm_nonneg (d.G x x)
    linarith
  rcases hκ01 with hκ1 | ⟨rfl, rfl⟩
  swap
  · exact rootCorrect_kappa0 cg k C ρ₀ hH hroot hG hβ hq hq1 hQ hcap' (by linarith) hT0
  -- the restored case `κ ≥ 1`
  set ρ : ℝ := κ / d.m with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρs : ρ ≤ s := hκs
  have hρs₁ : ρ ≤ s₁ := hρs.trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := hρs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ 1 / (2 * L * Zc * Kst) :=
    hρs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ3 : ρ ≤ 1 / (64 * Dc ^ 2 * Kst) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ4 : ρ ≤ (1 - q) / (64 * Cb1) := hρs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlogpos : 0 ≤ Real.log (Real.exp 1 * d.m) := by linarith
  have hT₁ : Clog₁ * Real.log (Real.exp 1 * d.m) ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right hClogC₁ hlogpos) hT
  have hPx := hP l H Δall E d cg Δc Sc T κ (le_trans (le_max_left _ _) hm₀) hT₁ hTvol hvol
    hTH hox hoy (Or.inl hκ1) hρs₁
  -- the resolvents
  have hHΔ : RealSym (H + Δall) := transferSquares_rs_add hH hΔr
  have hpdet : IsUnit (fieldPencil H E d.β d.ν).det := hroot.1
  have hGbP : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ := rootCorrect_gB_eq hpdet hG Δall
  have hpdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hHΔ.1 hβ hy)
  have hGb : IsUnit (gB d Δall).det := by rw [hGbP]; exact isUnit_nonsing_inv_det _ hpdet'
  have hGs : (gB d Δall)ᵀ = gB d Δall := by rw [hGbP]; exact transferSquares_G_symm hHΔ
  have hGps : ∀ x, (gB d (Δc (cg.cell x)))ᵀ = gB d (Δc (cg.cell x)) := fun x => by
    rw [rootCorrect_gB_eq hpdet hG]
    exact transferSquares_G_symm (transferSquares_rs_add hH (hpatch _).1.2.1)
  have hGds : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hH
  have hGν : ∀ z, d.G z z = d.ν z := fun z => by rw [hG]; exact (hroot.2.1 z).symm
  have hrest : ∀ x u, cg.cell u = cg.cell x → ∀ v,
      ‖gB d Δall u v - gB d (Δc (cg.cell x)) u v‖ ≤ Real.exp (-Real.exp (2 * T)) :=
    fun x u hu v => transferCells_restored hτ hτ1 hα hατ hCpol hcvol1 hClogP hClog71 hm1 hT hvol
      hTH (cg.cell x) u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) v
  -- the scales `X = e^T`, `Ω = e^X`, `ε = e^{−X²}`
  obtain ⟨-, hTX, hX1, hXΩ, -, hlΩ, hcard, -, hβ1, hyL, hRy, hh1, hcl, hℓ1, hylL, hyl1, hεX, hΓ0⟩ :=
    rootCorrect_scales d hm1 hClog1 hT hvol hcvol1 hβT hy hcap' (by linarith) hτ.le
      (by linarith)
  set X : ℝ := Real.exp T with hX
  set Ω : ℝ := Real.exp X with hΩ
  set ε : ℝ := Real.exp (-Real.exp (2 * T)) with hε
  set yl : ℝ := Real.exp (-(2 * τ * T)) / 2 with hyl
  have hΩ1 : 1 ≤ Ω := hX1.trans hXΩ
  have hΩ0 : 0 < Ω := by linarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.exp_pos (2 * T); linarith)
  have hcard0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have hβ0 : 0 ≤ d.β := hβ.le
  have hRy0 : ∀ a, 0 ≤ d.β * d.y a := fun a => (mul_pos hβ (hy a)).le
  have hh : 0 < d.h := div_pos hβ hm
  have hcm0 : 0 < 1 / Ω ^ 5 := by positivity
  have hcm1 : 1 / Ω ^ 5 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hΩ1
  have hc : ∀ a, 0 < d.mass a := fun a => lt_of_lt_of_le hcm0 (hcl a)
  have hmX : d.m ≤ X := by
    have h1 := Real.add_one_le_exp (Real.log d.m)
    rw [Real.exp_log hm] at h1
    have h2 : Real.log (Real.exp 1 * d.m) = 1 + Real.log d.m := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
    have h3 : Real.log (Real.exp 1 * d.m) ≤ T :=
      le_trans (le_mul_of_one_le_left hlogpos hClog1) hT
    calc d.m = Real.exp (Real.log d.m) := (Real.exp_log hm).symm
      _ ≤ X := Real.exp_le_exp.2 (by linarith)
  have hρL : 1 / Ω ≤ ρ := by
    calc 1 / Ω ≤ 1 / d.m := one_div_le_one_div_of_le hm (hmX.trans hXΩ)
      _ ≤ κ / d.m := div_le_div_of_nonneg_right hκ1 hm.le
  -- the patch data
  have hvi : ∀ x, yl ≤ (gB d Δall x x).im := fun x => (hPx x).2.2.2.2.2.1
  have hvi' : ∀ x, ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T) :=
    fun x => (hPx x).2.2.2.2.2.2.2
  have htiny : ε * Ω ^ (k + 10 + 15) ≤ 1 / (3 * K₀ ^ (k + 10)) := by
    rw [hεX]
    exact rootCorrect_tiny X a (k + 10 + 15) ha0 (by linarith)
  obtain ⟨hb1', hb2, hb3, hb4, hb5⟩ := rootCorrect_budget Ω ε K₀ ρ yl
    (Fintype.card (Site l) : ℝ) d.β d.h (k + 10) (by omega) hΩ1 hε0 hε1 hK₀1 htiny hcard0 hcard
    hρL hylL hyl1 hβ0 hβ1 hh.le hh1
  have hP0 : ∀ (n : ℕ) (u v : Site l),
      1 / (K₀ * Ω) ^ n ≤ rootFixed_P cg n (cg.cell u) (cg.cell v) :=
    fun n u v => by
      have h1 := rootCorrect_cellDist_le cg hox hoy hκm hκp hℓ1 hcomp u v
      have h2 : (cellDist cg (cg.cell u) (cg.cell v) : ℝ) ≤ K₀ * Ω - 1 := by
        have : K₀ * (l : ℝ) ≤ K₀ * Ω := mul_le_mul_of_nonneg_left hlΩ (by linarith)
        rw [hK₀]
        linarith
      have h3 := rootFixed_P_ge cg n _ _ _ h2
      rwa [show 1 + (K₀ * Ω - 1) = K₀ * Ω by ring] at h3
  have hΓ : ∀ u v, ‖gB d Δall u v‖ ≤ Ω ^ 3 := fun u v => by
    have h1 := (pencil_inv_le (E := E) hHΔ hβ (by positivity : (0 : ℝ) < 1 / X) hyL).2
    rw [← hGbP] at h1
    exact (rootCorrect_entry h1 (by positivity) u v).trans hΓ0
  set Gp : Site l → Matrix (Site l) (Site l) ℂ := fun x => gB d (Δc (cg.cell x)) with hGp
  -- the passages
  have hpC : ∀ x K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell x)) *ᵥ
        ((Rmat d * Gp x * Rmat d) *ᵥ w)) ≤
        L₀ * rootFixed_P cg (k + 10) (cg.cell x) K * wNorm (4 / 3) d.mass w := fun x K w hw => by
    have h := (hPx x).2.1 (cg.cell x) K w hw
    rw [rootCorrect_C_eq d hβ] at h
    refine h.trans (le_of_eq ?_)
    rw [hL₀]
    unfold rootFixed_P
    ring
  have hCb := rootCorrect_glob_C d cg hc (gB d Δall) Gp (k + 10) L₀ Ω ε (1 / Ω ^ 5)
    (1 / (K₀ * Ω) ^ (k + 10)) hL₀0 hΩ0.le hε0 hcm0 hcm1 hcl hRy hRy0 hpC hrest (hP0 (k + 10)) hb1'
  have hploc : ∀ x, LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (Gp x z z - d.ν z))
      (C₁ * ρ) := fun x => by
    have h := (hPx x).2.2.1
    simp only [hGν] at h
    exact h
  have hloc0 := rootCorrect_glob_loc d cg (gB d Δall) Gp (C₁ * ρ) ρ ε (by positivity)
    hρ0.le hploc hrest hb2
  have hpQ : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => a ^ 2) (Gp x) - analyticQ d.G d.β) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P] at h
      exact h
  have hpK : ∀ x J, OpNormLe (projOn (Probe.cellSet cg (cg.cell x)) *
      (rootCorrect_Fm d.β (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) (Gp x) - kMat d) *
      projOn (Probe.cellSet cg J)) (C₁ * ρ * rootFixed_P cg (k + 10) (cg.cell x) J) :=
    fun x J => by
      have h := (hPx x).2.2.2.2.1 (cg.cell x) J
      rw [rootCorrect_rpow_P, rootCorrect_Fm_K ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩] at h
      exact h
  have hQb := rootCorrect_glob_F cg d.β hβ (fun a => a ^ 2) rootCorrect_phiQ
    (analyticQ d.G d.β) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpQ hrest hΓ (hP0 (k + 10)) hb3
  have hKb := rootCorrect_glob_F cg d.β hβ (fun a => ((‖a‖ ^ 2 : ℝ) : ℂ)) rootCorrect_phiK
    (kMat d) (gB d Δall) Gp (k + 10) (C₁ * ρ) ρ ε (Ω ^ 3) (1 / (K₀ * Ω) ^ (k + 10))
    (by positivity) hρ0.le hε0 (by positivity) hpK hrest hΓ (hP0 (k + 10)) hb3
  have hpcol : ∀ x, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ 4 : ℝ) *
      ((Rmat d * Gp x) *ᵥ Pi.single x 1) a) ≤ D₄ * Real.sqrt (Gp x x x).im :=
    fun x => (hPx x).1 4 (by omega)
  have hcol := rootCorrect_glob_col d cg hm hβ hc hox hoy hκm hκp hcomp (gB d Δall) Gp hGs hGps
    D₄ Ω ε (1 / Ω ^ 5) yl (1 / (K₀ * Ω) ^ 4) hD₄0 hε0 hcm0 hcm1 hcl hRy hpcol hrest hb5
    (fun x => hvi x) (hP0 4) (by positivity) hb4
  have hQref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * analyticQ d.G d.β *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (analyticQ d.G d.β) (fun x z => by
        simp only [analyticQ, of_apply, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hβ.le]
        exact le_rfl) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hKref : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) * kMat d *
      projOn (Probe.cellSet cg J)) (BK * rootFixed_P cg (k + 10) I J) := fun I J => by
    have hJ8 : d.J 0 + d.J (8 * k) ≤ Hn := by
      rw [show 8 * k = 2 * (4 * k) by ring]
      exact hJ
    have h := rootCorrect_ref_block d cg hm hβ hy hGds hox hoy hκm hκp hcomp (8 * k) Hn chi hJ8
      (fun I => (hmass I).2) (kMat d) (fun x z => by
        simp only [kMat, of_apply, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]) I J
    exact rootFixed_op_mono (mul_nonneg hBK0.le (rootFixed_P_pos cg _ I J).le)
      (mul_le_mul_of_nonneg_left (rootFixed_P_anti cg (by omega) I J) hBK0.le) h
  have hyb : ∀ x, 0 < (gB d Δall x x).im := fun x =>
    lt_of_lt_of_le (by positivity) (hvi x)
  -- the smallness of `ρ`
  have hs1 : L * (Kst * ρ) * (2 ^ (k + 10) * 32) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ L * Zc * Kst)
    have h2 : L * Zc * Kst * (1 / (2 * L * Zc * Kst)) = 1 / 2 := by field_simp
    rw [h2] at h1
    calc L * (Kst * ρ) * (2 ^ (k + 10) * 32) = L * Zc * Kst * ρ := by rw [hZc]; ring
      _ ≤ 1 / 2 := h1
  have hs2 : 32 * Dc ^ 2 * (Kst * ρ) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρ3 (by positivity : (0 : ℝ) ≤ 32 * Dc ^ 2 * Kst)
    have h2 : 32 * Dc ^ 2 * Kst * (1 / (64 * Dc ^ 2 * Kst)) = 1 / 2 := by field_simp; norm_num
    rw [h2] at h1
    calc 32 * Dc ^ 2 * (Kst * ρ) = 32 * Dc ^ 2 * Kst * ρ := by ring
      _ ≤ 1 / 2 := h1
  have hβ₁e : A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ) = Cb1 * ρ := by
    rw [hCb1, hB', hZc]
    ring
  have hs3 : 16 * (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) ≤
      (1 - q) / 4 := by
    rw [hβ₁e]
    have h1 := mul_le_mul_of_nonneg_left hρ4 (by positivity : (0 : ℝ) ≤ 16 * Cb1)
    have h2 : 16 * Cb1 * ((1 - q) / (64 * Cb1)) = (1 - q) / 4 := by field_simp; norm_num
    rw [h2] at h1
    linarith
  have hloc0' : LocLe cg (fun z => ((Real.sqrt d.h : ℝ) : ℂ) * (gB d Δall z z - d.ν z))
      (A₁ * ρ) := rootCorrect_loc_mono (by positivity) (le_of_eq (by rw [hA₁]; ring)) hloc0
  have hQb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (analyticQ (gB d Δall) d.β - analyticQ d.G d.β) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J =>
    rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hQb I J)
  have hKb' : ∀ I J, OpNormLe (projOn (Probe.cellSet cg I) *
      (kMat ⟨d.m, d.β, gB d Δall, d.ν⟩ - kMat d) * projOn (Probe.cellSet cg J))
      (A₁ * ρ * rootFixed_P cg (k + 10) I J) := fun I J => by
    rw [rootCorrect_Fm_K ⟨d.m, d.β, gB d Δall, d.ν⟩]
    exact rootFixed_op_mono (mul_nonneg (by positivity) (rootFixed_P_pos cg _ I J).le)
      (le_of_eq (by rw [hA₁]; ring)) (hKb I J)
  obtain ⟨ds, hfix, hloc, hPds, hseg, hdiag, hQblk, hKblk⟩ := rootCorrect_core d cg hm hβ hy
    (gB d Δall) hGb hGs (k + 10) he8 q BK A₁ L Dc ρ εd Kst hq hq1 hBK0.le hA₁0.le hL0.le hρ0.le hρ1
    hεd0 hεd1 hεq hKst0.le hball hs1 hs2 hs3 hQ hQref hKref hCb hloc0' hQb' hKb' hcol hyb
  -- the conclusion
  have hτT : 4 ≤ τ * T := by
    have h1 : 4 / τ ≤ T := hClogτ.trans hTC
    rw [div_le_iff₀ hτ] at h1
    linarith
  have hC16 : 16 * Cb1 + Kst ≤ C := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hCsq0)
  have hCK : Kst ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) hC16
  have hCb : 16 * Cb1 ≤ C := le_trans (le_add_of_nonneg_right hKst0.le) hC16
  have hCs : Csq * Kst ≤ C := by
    calc Csq * Kst ≤ Csq * (16 * Cb1 + Kst) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hCsq0
      _ ≤ 1 * (16 * Cb1 + Kst) + Csq * (16 * Cb1 + Kst) := le_add_of_nonneg_left (by positivity)
      _ = C := by rw [hC]; ring
  refine rootCorrect_main cg k C ρ₀ hHΔ hm hβ hy hq hq1 hGbP hGb hox hoy hκm hκp hcomp hρ₀
    (Kst * ρ) (A₁ * ρ + 6 * L * (2 ^ (k + 10) * 32) * (BK + A₁) * (Kst * ρ)) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ (mul_nonneg hτ.le hT0) hvi hvi' ds hfix hloc hPds hseg hdiag
    hQblk hKblk
  · exact mul_le_mul_of_nonneg_right hCK hρ0.le
  · rw [hβ₁e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCb hρ0.le
  · calc (2 / κm + (2 * κp / κm + 2) / ρ₀) * (Kst * ρ) = Csq * Kst * ρ := by rw [hCsq]; ring
      _ ≤ C * ρ := mul_le_mul_of_nonneg_right hCs hρ0.le
  · have h1 := Real.add_one_le_exp (2 * τ * T)
    have h2 : 2 * τ * T = 2 * (τ * T) := by ring
    rw [h2] at h1 ⊢
    linarith

end Anderson2D.Return
