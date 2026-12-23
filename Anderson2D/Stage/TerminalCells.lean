module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Unif.DynGenF
public import Anderson2D.Return.TransferSquares

/-!
# The sum of the pair bounds over output cells

The step from the pair test (14.18) [wa:pair] to the weighted mixed bounds of the third line of
(14.3) [wa:spatial] and the second line of (14.4) [wa:terminal] at one state (§14.9, end): fourth
powers are summed over output cells of side `ℓ`, averaged over the position of the cells.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Elementary facts of the mixed norm -/

/-- The mixed bound is nonnegative. -/
theorem terminalCells_mix_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  have h1 := h (Pi.single (0 : Site l) 1)
  have h2 := Unif.dynGenF_wNorm4_nonneg c hc (M *ᵥ Pi.single (0 : Site l) 1)
  have h3 : 0 < wNorm (4 / 3) c (Pi.single (0 : Site l) 1) := by
    unfold wNorm
    refine Real.rpow_pos_of_pos (Finset.sum_pos' (fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
      ⟨0, Finset.mem_univ _, ?_⟩) _
    simpa using Real.rpow_pos_of_pos (hc 0) _
  by_contra hn
  nlinarith

/-- A mixed bound can be raised. -/
theorem terminalCells_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : MixLe c M s) (hst : s ≤ t) : MixLe c M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (Unif.dynGenF_wNorm43_nonneg c hc x))

/-- Mixed bounds add. -/
theorem terminalCells_mix_add {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hM : MixLe c M s) (hN : MixLe c N t) :
    MixLe c (M + N) (s + t) := by
  intro x
  rw [add_mulVec, add_mul]
  exact (Probe.detect_wNorm_add 4 (by norm_num) c hc _ _).trans (add_le_add (hM x) (hN x))

/-- The zero matrix has every nonnegative mixed bound. -/
theorem terminalCells_mix_zero {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {t : ℝ} (ht : 0 ≤ t) :
    MixLe c (0 : Matrix (Site l) (Site l) ℂ) t := by
  intro x
  have h : wNorm 4 c ((0 : Matrix (Site l) (Site l) ℂ) *ᵥ x) = 0 := by
    simp [wNorm, Real.zero_rpow]
  rw [h]
  exact mul_nonneg ht (Unif.dynGenF_wNorm43_nonneg c hc x)

/-- Domination of the output vector: if `|(Mx)_a| ≤ K|(Nx)_a|` for all `x, a`, a mixed bound of `N`
gives one of `M`. -/
theorem terminalCells_mix_dom {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M N : Matrix (Site l) (Site l) ℂ} {K t : ℝ} (hK : 0 ≤ K)
    (h : ∀ x a, ‖(M *ᵥ x) a‖ ≤ K * ‖(N *ᵥ x) a‖) (hN : MixLe c N t) : MixLe c M (K * t) := by
  intro x
  have h1 := Probe.detect_wNorm_comb c hc (M *ᵥ x) (N *ᵥ x) (N *ᵥ x) K 0 hK le_rfl
    fun a => by simpa using h x a
  rw [zero_mul, add_zero] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (hN x) hK)

/-- A contraction of the input: a diagonal on the right with entries at most `K`. -/
theorem terminalCells_mix_right {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {N : Matrix (Site l) (Site l) ℂ} {K t : ℝ} (hK : 0 ≤ K) (D : Site l → ℂ)
    (hD : ∀ a, ‖D a‖ ≤ K) (hN : MixLe c N t) : MixLe c (N * diagonal D) (K * t) := by
  intro x
  have ht := terminalCells_mix_nonneg hc hN
  rw [← mulVec_mulVec]
  refine (hN _).trans ?_
  have h1 : wNorm (4 / 3) c (diagonal D *ᵥ x) ≤ wNorm (4 / 3) c (fun a => (K : ℂ) * x a) := by
    refine Probe.detect_wNorm_mono (4 / 3) (by norm_num) c hc _ _ fun a => ?_
    rw [mulVec_diagonal, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right (hD a) (norm_nonneg _)
  rw [Probe.detect_wNorm_smul (4 / 3) (by norm_num) c hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hK] at h1
  calc t * wNorm (4 / 3) c (diagonal D *ᵥ x) ≤ t * (K * wNorm (4 / 3) c x) :=
        mul_le_mul_of_nonneg_left h1 ht
    _ = K * t * wNorm (4 / 3) c x := by ring

/-- The value of a weighted restricted matrix on a vector. -/
theorem terminalCells_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ)
    (I : Finset (Site l)) (x : Site l → ℂ) (a : Site l) :
    ((diagonal (fun z => ((w z : ℝ) : ℂ)) * M * restr I) *ᵥ x) a =
      (w a : ℂ) * ((M * restr I) *ᵥ x) a := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, mulVec_diagonal]

/-! ### Distances to sets -/

/-- `ρ_{ab} ≥ 0`. -/
theorem terminalCells_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The triangle inequality for `ρ`. -/
theorem terminalCells_rho_tri (d : RespData l) (a b c : Site l) :
    d.rho a c ≤ d.rho a b + d.rho b c := by
  unfold RespData.rho
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact_mod_cast Return.transferSquares_torusDist_triangle a b c

/-- `ρ` is symmetric. -/
theorem terminalCells_rho_comm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  unfold RespData.rho
  rw [Return.transferSquares_torusDist_comm]

/-- `ρ_{xI} ≥ 0`. -/
theorem terminalCells_rhoSet_nonneg (d : RespData l) (x : Site l) (I : Finset (Site l)) :
    0 ≤ rhoSet d x I :=
  Real.sInf_nonneg fun _ ⟨z, _, hz⟩ => hz ▸ terminalCells_rho_nonneg d x z

/-- `ρ_{xI} ≤ ρ_{xz}` for `z ∈ I`. -/
theorem terminalCells_rhoSet_le (d : RespData l) (x : Site l) {I : Finset (Site l)} {z : Site l}
    (hz : z ∈ I) : rhoSet d x I ≤ d.rho x z :=
  csInf_le ⟨0, fun _ ⟨z, _, hz⟩ => hz ▸ terminalCells_rho_nonneg d x z⟩ ⟨z, hz, rfl⟩

/-- The distance to a nonempty set is attained. -/
theorem terminalCells_rhoSet_att (d : RespData l) (x : Site l) {I : Finset (Site l)}
    (hI : I.Nonempty) : ∃ z ∈ I, rhoSet d x I = d.rho x z := by
  have h : ((fun z => d.rho x z) '' (I : Set (Site l))).Nonempty :=
    Set.Nonempty.image _ (Finset.coe_nonempty.2 hI)
  obtain ⟨z, hz, h2⟩ := h.csInf_mem ((Finset.finite_toSet I).image _)
  exact ⟨z, hz, h2.symm⟩

/-- The distance of two sets is nonnegative. -/
theorem terminalCells_rhoPair_nonneg (d : RespData l) (I J : Finset (Site l)) :
    0 ≤ rhoPair d I J :=
  Real.sInf_nonneg fun _ ⟨z, _, hz⟩ => hz ▸ terminalCells_rhoSet_nonneg d z I

/-- The distance of two nonempty sets is attained. -/
theorem terminalCells_rhoPair_att (d : RespData l) (I : Finset (Site l)) {J : Finset (Site l)}
    (hJ : J.Nonempty) : ∃ z ∈ J, rhoPair d I J = rhoSet d z I := by
  have h : ((fun z => rhoSet d z I) '' (J : Set (Site l))).Nonempty :=
    Set.Nonempty.image _ (Finset.coe_nonempty.2 hJ)
  obtain ⟨z, hz, h2⟩ := h.csInf_mem ((Finset.finite_toSet J).image _)
  exact ⟨z, hz, h2.symm⟩

/-- `d(x, y) ≤ l` on the torus. -/
theorem terminalCells_dist_le (x y : Site l) : (torusDist x y : ℝ) ≤ l := by
  have h : torusDist x y ≤ l := by
    unfold torusDist cyclicDist
    exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
      ((min_le_left _ _).trans (ZMod.val_lt _).le)
  exact_mod_cast h

omit [NeZero l] in
/-- Two points of an arc of length `a` have cyclic distance at most `a`. -/
private theorem tc_cyclic (x : ZMod l) {a i j : ℕ} (hi : i < a) (hj : j < a) :
    cyclicDist (x + (i : ZMod l)) (x + (j : ZMod l)) ≤ a := by
  unfold cyclicDist
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  rcases le_total i j with h | h
  · refine (min_le_right _ _).trans ?_
    rw [← Nat.cast_sub h, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine (min_le_left _ _).trans ?_
    rw [← Nat.cast_sub h, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

omit [NeZero l] in
/-- The membership in a rectangle. -/
theorem terminalCells_mem_rect {x₀ x : Site l} {a b : ℕ} :
    x ∈ rect x₀ a b ↔ ∃ i < a, ∃ j < b, x = x₀ + ((i : ZMod l), (j : ZMod l)) := by
  simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- Two points of a rectangle of sides at most `Rℓ` have scaled distance at most `R`. -/
theorem terminalCells_rect_diam (d : RespData l) (hh : 0 < d.h) {R : ℝ} {x₀ x z : Site l}
    {a b : ℕ} (ha : (a : ℝ) ≤ R / Real.sqrt d.h) (hb : (b : ℝ) ≤ R / Real.sqrt d.h)
    (hx : x ∈ rect x₀ a b) (hz : z ∈ rect x₀ a b) : d.rho x z ≤ R := by
  obtain ⟨i, hi, j, hj, rfl⟩ := terminalCells_mem_rect.1 hx
  obtain ⟨i', hi', j', hj', rfl⟩ := terminalCells_mem_rect.1 hz
  have h1 : torusDist (x₀ + ((i : ZMod l), (j : ZMod l))) (x₀ + ((i' : ZMod l), (j' : ZMod l))) ≤
      max a b := max_le_max (tc_cyclic x₀.1 hi hi') (tc_cyclic x₀.2 hj hj')
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have h2 : ((max a b : ℕ) : ℝ) ≤ R / Real.sqrt d.h := by
    rw [Nat.cast_max]
    exact max_le ha hb
  unfold RespData.rho
  rw [← le_div_iff₀ hs]
  exact le_trans (by exact_mod_cast h1) h2

omit [NeZero l] in
/-- A nonempty rectangle contains its corner. -/
theorem terminalCells_corner {x₀ : Site l} {a b : ℕ} (h : (rect x₀ a b).Nonempty) :
    x₀ ∈ rect x₀ a b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨i, hi, j, hj, -⟩ := terminalCells_mem_rect.1 hx
  exact terminalCells_mem_rect.2 ⟨0, by omega, 0, by omega, by ext <;> simp⟩

/-! ### The sum over the sites -/

/-- `∑_{n ≤ N} (1 + sn)^{−2} ≤ 1 + 1/s`, with nonzero denominators. -/
private theorem tc_line {s : ℝ} (hs : 0 < s) (N : ℕ) :
    (∀ n : ℕ, 1 + s * n ≠ 0) ∧
      ∑ n ∈ Finset.range (N + 1), ((1 + s * n) ^ 2)⁻¹ ≤ 1 + 1 / s := by
  refine ⟨fun n => by positivity, ?_⟩
  have key : ∑ n ∈ Finset.range (N + 1), ((1 + s * n) ^ 2)⁻¹ ≤
      1 + 1 / s - 1 / (s * (1 + s * N)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 < 1 + s * N := by positivity
      have h2 : 0 < 1 + s * ((N + 1 : ℕ) : ℝ) := by positivity
      have h3 : ((1 + s * ((N + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
          1 / (s * (1 + s * N)) - 1 / (s * (1 + s * ((N + 1 : ℕ) : ℝ))) := by
        have e : 1 / (s * (1 + s * N)) - 1 / (s * (1 + s * ((N + 1 : ℕ) : ℝ))) =
            ((1 + s * N) * (1 + s * ((N + 1 : ℕ) : ℝ)))⁻¹ := by
          push_cast at h2 ⊢
          field_simp
          ring
        rw [e]
        refine inv_anti₀ (by positivity) ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ h2.le
        push_cast
        nlinarith
      linarith
  have : 0 ≤ 1 / (s * (1 + s * N)) := by positivity
  linarith

/-- The sum over a cyclic factor: `∑_u (1 + s d(u, x))^{−2} ≤ 4/s` for `s ≤ 1`,
with nonzero denominators. -/
private theorem tc_circle {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : ZMod l) :
    (∀ u : ZMod l, 1 + s * (cyclicDist u x : ℝ) ≠ 0) ∧
      ∑ u : ZMod l, ((1 + s * (cyclicDist u x : ℝ)) ^ 2)⁻¹ ≤ 4 / s := by
  refine ⟨fun u => by positivity, ?_⟩
  have h1 : ∀ y : ZMod l → ZMod l, Function.Injective y →
      ∑ u : ZMod l, ((1 + s * ((y u).val : ℝ)) ^ 2)⁻¹ ≤ 1 + 1 / s := by
    intro y hy
    refine le_trans ?_ (tc_line hs l).2
    rw [← Finset.sum_image (s := Finset.univ) (g := fun u : ZMod l => (y u).val)
      (f := fun n : ℕ => ((1 + s * (n : ℝ)) ^ 2)⁻¹)
      (fun a _ b _ h => hy (ZMod.val_injective l h))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 ((ZMod.val_lt (y u)).trans (Nat.lt_succ_self _))
  have h2 : ∀ u : ZMod l, ((1 + s * (cyclicDist u x : ℝ)) ^ 2)⁻¹ ≤
      ((1 + s * ((u - x).val : ℝ)) ^ 2)⁻¹ + ((1 + s * ((x - u).val : ℝ)) ^ 2)⁻¹ := by
    intro u
    unfold cyclicDist
    rcases min_choice (u - x).val (x - u).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  refine (Finset.sum_le_sum fun u _ => h2 u).trans ?_
  rw [Finset.sum_add_distrib]
  have h3 := h1 (fun u => u - x) (sub_left_injective)
  have h4 := h1 (fun u => x - u) (sub_right_injective)
  have h5 : 1 ≤ 1 / s := by rwa [le_div_iff₀ hs, one_mul]
  calc _ ≤ (1 + 1 / s) + (1 + 1 / s) := add_le_add h3 h4
    _ ≤ 4 * (1 / s) := by linarith
    _ = 4 / s := by ring

/-- The sum over the sites: `∑_z (1 + ρ_{zx})^{−4} ≤ 16/h` for `h ≤ 1`, with nonzero
denominators. -/
theorem terminalCells_sites (d : RespData l) (hh : 0 < d.h) (hh1 : d.h ≤ 1) (x : Site l) :
    (∀ z, 1 + d.rho z x ≠ 0) ∧ ∑ z, ((1 + d.rho z x) ^ 4)⁻¹ ≤ 16 / d.h := by
  refine ⟨fun z => (by linarith [terminalCells_rho_nonneg d z x] : 0 < 1 + d.rho z x).ne', ?_⟩
  set s := Real.sqrt d.h with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hh
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1
  have hss : s * s = d.h := Real.mul_self_sqrt hh.le
  have hpt : ∀ z : Site l, ((1 + d.rho z x) ^ 4)⁻¹ ≤
      ((1 + s * (cyclicDist z.1 x.1 : ℝ)) ^ 2)⁻¹ * ((1 + s * (cyclicDist z.2 x.2 : ℝ)) ^ 2)⁻¹ := by
    intro z
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have e : d.rho z x = s * (torusDist z x : ℝ) := by
      unfold RespData.rho
      rw [mul_comm]
    have h1 : (cyclicDist z.1 x.1 : ℝ) ≤ torusDist z x := by exact_mod_cast le_max_left _ _
    have h2 : (cyclicDist z.2 x.2 : ℝ) ≤ torusDist z x := by exact_mod_cast le_max_right _ _
    rw [e]
    calc (1 + s * (cyclicDist z.1 x.1 : ℝ)) ^ 2 * (1 + s * (cyclicDist z.2 x.2 : ℝ)) ^ 2 ≤
        (1 + s * (torusDist z x : ℝ)) ^ 2 * (1 + s * (torusDist z x : ℝ)) ^ 2 := by gcongr
      _ = (1 + s * (torusDist z x : ℝ)) ^ 4 := by ring
  refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h1 := (tc_circle hs hs1 x.1).2
  have h2 := (tc_circle hs hs1 x.2).2
  calc _ ≤ (4 / s) * (4 / s) := mul_le_mul h1 h2
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 16 / d.h := by rw [← hss]; field_simp; norm_num

/-- The average over the position of the cells: for `L ≤ l` and `g ≥ 0`,
`L² ∑_x g_x = ∑_z ∑_{x ∈ J_z} g_x` over the squares `J_z = z + [0, L)²`. -/
theorem terminalCells_average (g : Site l → ℝ) {L : ℕ} (hL : L ≤ l) :
    (L : ℝ) ^ 2 * ∑ x, g x = ∑ z, ∑ x ∈ rect z L L, g x := by
  have h1 : ∀ z : Site l, ∑ x ∈ rect z L L, g x =
      ∑ p ∈ Finset.range L ×ˢ Finset.range L, g (z + ((p.1 : ZMod l), (p.2 : ZMod l))) := by
    intro z
    unfold rect
    refine Finset.sum_image fun p hp q hq h => ?_
    have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
    simp only [Finset.mem_range] at hp' hq'
    have h2 := add_left_cancel h
    have e1 := congrArg ZMod.val (congrArg Prod.fst h2)
    have e2 := congrArg ZMod.val (congrArg Prod.snd h2)
    simp only [ZMod.val_natCast] at e1 e2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1 e2
    exact Prod.ext e1 e2
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p : ℕ × ℕ, ∑ z : Site l, g (z + ((p.1 : ZMod l), (p.2 : ZMod l))) = ∑ x, g x :=
    fun p => Equiv.sum_comp (Equiv.addRight ((p.1 : ZMod l), (p.2 : ZMod l))) g
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### The sum over the cells -/

/-- The value of `1_J M 1_I`. -/
private theorem tc_restr_apply (M : Matrix (Site l) (Site l) ℂ) (I J : Finset (Site l))
    (f : Site l → ℂ) (x : Site l) :
    ((restr J * M * restr I) *ᵥ f) x = if x ∈ J then ((M * restr I) *ᵥ f) x else 0 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, restr, mulVec_diagonal]
  split_ifs <;> simp

/-- (14.18) [wa:pair] to the weighted mixed norm, the last paragraph of §14.9. Let the pair line
hold with weight `w₁` and cap `A₀`, and let a nonnegative increasing weight `W` satisfy, at every
distance `r`, `W(r + 1)(3 + r)` times one of the two bounds of the cell at distance `r` at most
`S`. Then `‖[W(ρ_{·I})]C1_I‖_mix ≤ 3S` for the rectangles `I` of sides at most `ℓ`. -/
theorem terminalCells_sum (d : RespData l) (hc : ∀ x, 0 < d.mass x) (hh : 0 < d.h)
    (hh1 : d.h ≤ 1) (hl : 1 / Real.sqrt d.h ≤ l) {A0 S : ℝ} (W w₁ : ℝ → ℝ)
    (hW0 : ∀ r, 0 ≤ r → 0 ≤ W r) (hWm : ∀ r s, 0 ≤ r → r ≤ s → W r ≤ W s)
    (hP : PairLine d w₁ A0) (hS0 : 0 ≤ S)
    (hS : ∀ r : ℝ, 0 ≤ r → r ≤ l → W (r + 1) * (3 + r) * A0 ^ 2 ≤ S ∨
      (0 < w₁ r ∧ W (r + 1) * (3 + r) * A0 ^ (2.2 : ℝ) ≤ S * w₁ r))
    (x₀ : Site l) (a b : ℕ) (ha : (a : ℝ) ≤ 1 / Real.sqrt d.h) (hb : (b : ℝ) ≤ 1 / Real.sqrt d.h) :
    MixLe d.mass (diagonal (fun x => ((W (rhoSet d x (rect x₀ a b)) : ℝ) : ℂ)) * d.C *
      restr (rect x₀ a b)) (3 * S) := by
  set I := rect x₀ a b with hI
  set s := Real.sqrt d.h with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hh
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1
  have hss : s * s = d.h := Real.mul_self_sqrt hh.le
  rcases I.eq_empty_or_nonempty with hIe | hIne
  · have : restr I = 0 := by simp [restr, hIe]
    rw [this, Matrix.mul_zero]
    exact terminalCells_mix_zero hc (by positivity)
  have hx₀ : x₀ ∈ I := terminalCells_corner hIne
  intro f
  set F := wNorm (4 / 3) d.mass f with hF
  have hF0 : 0 ≤ F := Unif.dynGenF_wNorm43_nonneg d.mass hc f
  set y := (d.C * restr I) *ᵥ f with hy
  -- the cell
  set L : ℕ := ⌊1 / s⌋₊ with hLdef
  have h1s : 1 ≤ 1 / s := by rwa [le_div_iff₀ hs, one_mul]
  have hL1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast h1s)
  have hLs : (L : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hLl : L ≤ l := by exact_mod_cast hLs.trans hl
  have hL2 : 1 / s ≤ 2 * L := by
    have h1 := Nat.lt_floor_add_one (1 / s)
    have h2 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  set g : Site l → ℝ := fun x => (d.mass x)⁻¹ * (W (rhoSet d x I) * ‖y x‖) ^ 4 with hg
  -- one cell
  have hcell : ∀ z : Site l, ∑ x ∈ rect z L L, g x ≤ (S * F) ^ 4 * ((1 + d.rho z x₀) ^ 4)⁻¹ := by
    intro z
    set J := rect z L L with hJ
    have hzJ : z ∈ J := terminalCells_mem_rect.2 ⟨0, by omega, 0, by omega, by ext <;> simp⟩
    set r := rhoPair d I J with hr
    have hr0 : 0 ≤ r := terminalCells_rhoPair_nonneg d I J
    obtain ⟨z₁, hz₁, hrz⟩ := terminalCells_rhoPair_att d I ⟨z, hzJ⟩
    have hrl : r ≤ l := by
      rw [hr, hrz]
      refine (terminalCells_rhoSet_le d z₁ hx₀).trans ?_
      unfold RespData.rho
      calc (torusDist z₁ x₀ : ℝ) * s ≤ l * 1 :=
            mul_le_mul (terminalCells_dist_le _ _) hs1 hs.le (Nat.cast_nonneg _)
        _ = l := mul_one _
    have hJd : ∀ x ∈ J, rhoSet d x I ≤ r + 1 := by
      intro x hx
      obtain ⟨u, hu, hu2⟩ := terminalCells_rhoSet_att d z₁ hIne
      have h1 := terminalCells_rhoSet_le d x hu
      have h2 := terminalCells_rho_tri d x z₁ u
      have h3 : d.rho x z₁ ≤ 1 := terminalCells_rect_diam d hh hLs hLs hx hz₁
      rw [hr, hrz, hu2]
      linarith
    have hzx : 1 + d.rho z x₀ ≤ 3 + r := by
      obtain ⟨u, hu, hu2⟩ := terminalCells_rhoSet_att d z hIne
      have h1 := hJd z hzJ
      have h2 := terminalCells_rho_tri d z u x₀
      have h3 : d.rho u x₀ ≤ 1 := terminalCells_rect_diam d hh ha hb hu hx₀
      linarith
    have hWr : 0 ≤ W (r + 1) := hW0 _ (by linarith)
    have hrz0 := terminalCells_rho_nonneg d z x₀
    -- the mixed norm of the cell
    set u : Site l → ℂ := (restr J * d.C * restr I) *ᵥ f with hu
    have hu0 : 0 ≤ wNorm 4 d.mass u := Unif.dynGenF_wNorm4_nonneg d.mass hc u
    have hucell : W (r + 1) * (3 + r) * wNorm 4 d.mass u ≤ S * F := by
      rcases hS r hr0 hrl with h | ⟨hw, h⟩
      · have h1 : wNorm 4 d.mass u ≤ A0 ^ 2 * F := by
          have h2 : wNorm 4 d.mass u ≤ wNorm 4 d.mass y :=
            Probe.detect_wNorm_mono 4 (by norm_num) d.mass hc _ _ fun x => by
              rw [hu, tc_restr_apply]
              split_ifs <;> simp [hy]
          have h3 : MixLe d.mass (d.C * restr I) (1 * A0 ^ 2) :=
            terminalCells_mix_right hc zero_le_one _ (fun a => by split_ifs <;> simp) hP.1
          rw [one_mul] at h3
          exact h2.trans (h3 f)
        calc W (r + 1) * (3 + r) * wNorm 4 d.mass u ≤ W (r + 1) * (3 + r) * (A0 ^ 2 * F) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = W (r + 1) * (3 + r) * A0 ^ 2 * F := by ring
          _ ≤ S * F := mul_le_mul_of_nonneg_right h hF0
      · have h1 := hP.2 x₀ z a b L L ha hb hLs hLs f
        rw [smul_mulVec] at h1
        have h2 : wNorm 4 d.mass (((w₁ r : ℝ) : ℂ) • u) = w₁ r * wNorm 4 d.mass u := by
          have := Probe.detect_wNorm_smul 4 (by norm_num) d.mass hc ((w₁ r : ℝ) : ℂ) u
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw] at this
          exact this
        have h3 : w₁ r * wNorm 4 d.mass u ≤ A0 ^ (2.2 : ℝ) * F := h2 ▸ h1
        have h4 : w₁ r * (W (r + 1) * (3 + r) * wNorm 4 d.mass u) ≤ w₁ r * (S * F) := by
          calc w₁ r * (W (r + 1) * (3 + r) * wNorm 4 d.mass u) =
              W (r + 1) * (3 + r) * (w₁ r * wNorm 4 d.mass u) := by ring
            _ ≤ W (r + 1) * (3 + r) * (A0 ^ (2.2 : ℝ) * F) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = W (r + 1) * (3 + r) * A0 ^ (2.2 : ℝ) * F := by ring
            _ ≤ S * w₁ r * F := mul_le_mul_of_nonneg_right h hF0
            _ = w₁ r * (S * F) := by ring
        exact le_of_mul_le_mul_left h4 hw
    have hsumJ : ∑ x ∈ J, g x ≤ (W (r + 1) * wNorm 4 d.mass u) ^ 4 := by
      rw [mul_pow, Unif.dynGenF_wNorm4_pow d.mass hc u, Finset.mul_sum]
      refine (Finset.sum_le_sum (g := fun x => W (r + 1) ^ 4 * ((d.mass x)⁻¹ * ‖u x‖ ^ 4))
        fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          fun x _ _ => ?_)
      · have e : u x = y x := by rw [hu, tc_restr_apply]; simp [hx, hy]
        rw [e]
        have h1 := hWm _ _ (terminalCells_rhoSet_nonneg d x I) (hJd x hx)
        have h2 := hW0 _ (terminalCells_rhoSet_nonneg d x I)
        have h3 := inv_nonneg.2 (hc x).le
        calc g x = (d.mass x)⁻¹ * (W (rhoSet d x I) * ‖y x‖) ^ 4 := rfl
          _ ≤ (d.mass x)⁻¹ * (W (r + 1) * ‖y x‖) ^ 4 := by gcongr
          _ = _ := by ring
      · have h3 := inv_nonneg.2 (hc x).le
        positivity
    refine hsumJ.trans ?_
    have hp : 0 < 1 + d.rho z x₀ := by linarith
    rw [← div_eq_mul_inv, ← div_pow]
    refine pow_le_pow_left₀ (mul_nonneg hWr hu0) ?_ 4
    rw [le_div_iff₀ hp]
    calc W (r + 1) * wNorm 4 d.mass u * (1 + d.rho z x₀) ≤
        W (r + 1) * wNorm 4 d.mass u * (3 + r) :=
          mul_le_mul_of_nonneg_left hzx (mul_nonneg hWr hu0)
      _ = W (r + 1) * (3 + r) * wNorm 4 d.mass u := by ring
      _ ≤ S * F := hucell
  -- the sum
  have hgsum : ∑ x, g x ≤ (3 * S * F) ^ 4 := by
    have h1 := terminalCells_average g hLl
    have h2 : (L : ℝ) ^ 2 * ∑ x, g x ≤ (S * F) ^ 4 * (16 / d.h) := by
      rw [h1]
      refine (Finset.sum_le_sum fun z _ => hcell z).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (terminalCells_sites d hh hh1 x₀).2 (by positivity)
    have hg0 : 0 ≤ ∑ x, g x := Finset.sum_nonneg fun x _ =>
      mul_nonneg (inv_nonneg.2 (hc x).le) (by positivity)
    have h3 : 1 / d.h ≤ 4 * (L : ℝ) ^ 2 := by
      calc 1 / d.h = (1 / s) ^ 2 := by rw [← hss]; field_simp
        _ ≤ (2 * L) ^ 2 := by gcongr
        _ = 4 * (L : ℝ) ^ 2 := by ring
    have h4 : 1 / d.h * ∑ x, g x ≤ 1 / d.h * (64 * (S * F) ^ 4) := by
      calc 1 / d.h * ∑ x, g x ≤ 4 * (L : ℝ) ^ 2 * ∑ x, g x :=
            mul_le_mul_of_nonneg_right h3 hg0
        _ = 4 * ((L : ℝ) ^ 2 * ∑ x, g x) := by ring
        _ ≤ 4 * ((S * F) ^ 4 * (16 / d.h)) := by linarith
        _ = 1 / d.h * (64 * (S * F) ^ 4) := by ring
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    have h6 : 0 ≤ (S * F) ^ 4 := by positivity
    calc _ ≤ 64 * (S * F) ^ 4 := h5
      _ ≤ 81 * (S * F) ^ 4 := by linarith
      _ = (3 * S * F) ^ 4 := by ring
  set v := (diagonal (fun x => ((W (rhoSet d x I) : ℝ) : ℂ)) * d.C * restr I) *ᵥ f with hv
  have hv4 : wNorm 4 d.mass v ^ 4 = ∑ x, g x := by
    rw [Unif.dynGenF_wNorm4_pow d.mass hc v]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hv, terminalCells_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hW0 _ (terminalCells_rhoSet_nonneg d x I))]
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [hv4]
  exact hgsum

/-! ### The two weights of (14.3) and (14.4) -/

/-- The sum over the cells for the polynomial weight: the second line of (14.4) [wa:terminal] at
one state from the pair line with `w₁(r) = (δ₁r)^k`, `k ≥ v' + 1`, and a cap `A₀ ≤ A₁`. -/
theorem terminalCells_poly (d : RespData l) (hc : ∀ x, 0 < d.mass x) (hh : 0 < d.h)
    (hh1 : d.h ≤ 1) (hl : 1 / Real.sqrt d.h ≤ l) {A0 A1 δ₁ : ℝ} {v k : ℕ} (hA0 : 0 ≤ A0)
    (hA1 : A0 ≤ A1) (hδ : 0 < δ₁) (hk : v + 1 ≤ k) (hP : PairLine d (pairWeightP δ₁ k) A0)
    (x₀ : Site l) (a b : ℕ) (ha : (a : ℝ) ≤ 1 / Real.sqrt d.h) (hb : (b : ℝ) ≤ 1 / Real.sqrt d.h) :
    MixLe d.mass (diagonal (fun x => (((1 + rhoSet d x (rect x₀ a b)) ^ v : ℝ) : ℂ)) * d.C *
      restr (rect x₀ a b)) (12 * 3 ^ v * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / δ₁ ^ k)) := by
  have hA10 : 0 ≤ A1 := hA0.trans hA1
  have h2 : A0 ^ 2 ≤ A1 ^ 2 := pow_le_pow_left₀ hA0 hA1 2
  have h22 : A0 ^ (2.2 : ℝ) ≤ A1 ^ (2.2 : ℝ) := Real.rpow_le_rpow hA0 hA1 (by norm_num)
  have h220 : 0 ≤ A1 ^ (2.2 : ℝ) := Real.rpow_nonneg hA10 _
  have h := terminalCells_sum d hc hh hh1 hl (fun r => (1 + r) ^ v) (pairWeightP δ₁ k)
    (S := 4 * 3 ^ v * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / δ₁ ^ k))
    (fun r hr => by positivity) (fun r s hr hrs => by gcongr) hP (by positivity)
    (fun r hr _ => by
      rcases le_or_gt r 1 with h1 | h1
      · left
        calc (1 + (r + 1)) ^ v * (3 + r) * A0 ^ 2 ≤ 3 ^ v * 4 * A1 ^ 2 := by
              gcongr <;> linarith
          _ ≤ 4 * 3 ^ v * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / δ₁ ^ k) := by
              have : 0 ≤ 4 * 3 ^ v * (A1 ^ (2.2 : ℝ) / δ₁ ^ k) := by positivity
              linarith
      · right
        have hr0 : 0 < r := by linarith
        refine ⟨by unfold pairWeightP; positivity, ?_⟩
        have hrk : r ^ (v + 1) ≤ r ^ k := pow_le_pow_right₀ h1.le hk
        calc (1 + (r + 1)) ^ v * (3 + r) * A0 ^ (2.2 : ℝ) ≤
            (3 * r) ^ v * (4 * r) * A1 ^ (2.2 : ℝ) := by gcongr <;> linarith
          _ = 4 * 3 ^ v * A1 ^ (2.2 : ℝ) * r ^ (v + 1) := by ring
          _ ≤ 4 * 3 ^ v * A1 ^ (2.2 : ℝ) * r ^ k := by gcongr
          _ = 4 * 3 ^ v * (A1 ^ (2.2 : ℝ) / δ₁ ^ k) * pairWeightP δ₁ k r := by
              unfold pairWeightP
              rw [mul_pow]
              field_simp
          _ ≤ 4 * 3 ^ v * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / δ₁ ^ k) * pairWeightP δ₁ k r := by
              have h3 : 0 ≤ pairWeightP δ₁ k r := by unfold pairWeightP; positivity
              refine mul_le_mul_of_nonneg_right ?_ h3
              have : 0 ≤ 4 * 3 ^ v * A1 ^ 2 := by positivity
              linarith)
    x₀ a b ha hb
  exact terminalCells_mix_mono hc h (le_of_eq (by ring))

/-- The sum over the cells for the exponential weight: the third line of (14.3) [wa:spatial] at
`R = 1` at one state from the pair line with `w₁(r) = (δ₁ζr)^k e^{(δ₁ζr)^b}`, a cap `A₀ ≤ A₁` and
a rate `a ≤ δ₁^b`, when the ramp loses at most `δ₁^b` in the exponent over the torus. -/
theorem terminalCells_exp (d : RespData l) (hc : ∀ x, 0 < d.mass x) (hh : 0 < d.h)
    (hh1 : d.h ≤ 1) (hl : 1 / Real.sqrt d.h ≤ l) {A0 A1 δ₁ ζ aS bS : ℝ} {k : ℕ} (hA0 : 0 ≤ A0)
    (hA1 : A0 ≤ A1) (hδ : 0 < δ₁) (hk : 1 ≤ k) (hζ : 1 / 2 ≤ ζ) (haS : 0 ≤ aS) (hbS : 0 < bS)
    (hb1 : bS ≤ 1) (haδ : aS ≤ δ₁ ^ bS)
    (hloss : ∀ r : ℝ, 0 ≤ r → r ≤ l → (δ₁ * r) ^ bS ≤ (δ₁ * ζ * r) ^ bS + δ₁ ^ bS)
    (hP : PairLine d (pairWeightE δ₁ ζ bS k) A0)
    (x₀ : Site l) (a b : ℕ) (ha : (a : ℝ) ≤ 1 / Real.sqrt d.h) (hb : (b : ℝ) ≤ 1 / Real.sqrt d.h) :
    MixLe d.mass (diagonal (fun x => ((Real.exp (aS * rhoSet d x (rect x₀ a b) ^ bS) : ℝ) : ℂ)) *
      d.C * restr (rect x₀ a b))
      (12 * Real.exp (2 * aS + δ₁ ^ bS) * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / (δ₁ / 2) ^ k)) := by
  have hA10 : 0 ≤ A1 := hA0.trans hA1
  have hζ0 : 0 < ζ := by linarith
  have h2 : A0 ^ 2 ≤ A1 ^ 2 := pow_le_pow_left₀ hA0 hA1 2
  have h22 : A0 ^ (2.2 : ℝ) ≤ A1 ^ (2.2 : ℝ) := Real.rpow_le_rpow hA0 hA1 (by norm_num)
  have h220 : 0 ≤ A1 ^ (2.2 : ℝ) := Real.rpow_nonneg hA10 _
  have hδb : 0 ≤ δ₁ ^ bS := Real.rpow_nonneg hδ.le _
  set T := Real.exp (2 * aS + δ₁ ^ bS) with hT
  have hT0 : 0 < T := Real.exp_pos _
  have h := terminalCells_sum d hc hh hh1 hl (fun r => Real.exp (aS * r ^ bS))
    (pairWeightE δ₁ ζ bS k) (S := 4 * T * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / (δ₁ / 2) ^ k))
    (fun r _ => (Real.exp_pos _).le)
    (fun r s hr hrs => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hrs hbS.le) haS)) hP (by positivity)
    (fun r hr hrl => by
      have hsub : (r + 1) ^ bS ≤ r ^ bS + 1 := by
        have := Real.rpow_add_le_add_rpow hr zero_le_one hbS.le hb1
        rwa [Real.one_rpow] at this
      rcases le_or_gt r 1 with h1 | h1
      · left
        have hr1 : r ^ bS ≤ 1 := Real.rpow_le_one hr h1 hbS.le
        have hexp : Real.exp (aS * (r + 1) ^ bS) ≤ T := Real.exp_le_exp.2 (by nlinarith)
        calc Real.exp (aS * (r + 1) ^ bS) * (3 + r) * A0 ^ 2 ≤ T * 4 * A1 ^ 2 := by
              gcongr
              linarith
          _ ≤ 4 * T * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / (δ₁ / 2) ^ k) := by
              have : 0 ≤ 4 * T * (A1 ^ (2.2 : ℝ) / (δ₁ / 2) ^ k) := by positivity
              linarith
      · right
        have hr0 : 0 < r := by linarith
        refine ⟨by unfold pairWeightE; positivity, ?_⟩
        have hrk : r ≤ r ^ k := le_self_pow₀ h1.le (by omega)
        set e := Real.exp ((δ₁ * ζ * r) ^ bS) with he
        have he0 : 0 < e := Real.exp_pos _
        have hrb : 0 ≤ r ^ bS := Real.rpow_nonneg hr _
        have hexp : Real.exp (aS * (r + 1) ^ bS) ≤ T * e := by
          rw [hT, he, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h3 := hloss r hr hrl
          rw [Real.mul_rpow hδ.le hr] at h3
          have h4 : aS * r ^ bS ≤ δ₁ ^ bS * r ^ bS := mul_le_mul_of_nonneg_right haδ hrb
          have h5 : aS * (r + 1) ^ bS ≤ aS * (r ^ bS + 1) := mul_le_mul_of_nonneg_left hsub haS
          linarith
        have hδk : (δ₁ / 2) ^ k * r ^ k ≤ (δ₁ * ζ * r) ^ k := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ k
          refine mul_le_mul_of_nonneg_right ?_ hr
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hζ hδ.le
        calc Real.exp (aS * (r + 1) ^ bS) * (3 + r) * A0 ^ (2.2 : ℝ) ≤
            (T * e) * (4 * r) * A1 ^ (2.2 : ℝ) := by gcongr; linarith
          _ ≤ (T * e) * (4 * r ^ k) * A1 ^ (2.2 : ℝ) := by gcongr
          _ = 4 * T * (A1 ^ (2.2 : ℝ) / (δ₁ / 2) ^ k) * ((δ₁ / 2) ^ k * r ^ k * e) := by
              field_simp
          _ ≤ 4 * T * (A1 ^ 2 + A1 ^ (2.2 : ℝ) / (δ₁ / 2) ^ k) * ((δ₁ * ζ * r) ^ k * e) := by
              gcongr
              have := sq_nonneg A1
              linarith)
    x₀ a b ha hb
  exact terminalCells_mix_mono hc h (le_of_eq (by ring))

end Anderson2D.Stage
