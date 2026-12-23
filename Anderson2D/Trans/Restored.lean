module

public import Anderson2D.Inner.HostRun
public import Anderson2D.Trans.Host
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.RoundTransfer
public import Anderson2D.Trans.Run

/-!
# The state after the last round

After the last round the restored matrix is the native matrix, with the data (34.1)
[trn:prepared].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Elementary bounds at a state -/

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The `ℓ²` triangle inequality on a finite set. -/
private theorem restored_l2_add (s : Finset (Site l)) (u v w : Site l → ℂ) {a b : ℝ}
    (h1 : Real.sqrt (∑ x ∈ s, ‖u x - v x‖ ^ 2) ≤ a)
    (h2 : Real.sqrt (∑ x ∈ s, ‖v x - w x‖ ^ 2) ≤ b) :
    Real.sqrt (∑ x ∈ s, ‖u x - w x‖ ^ 2) ≤ a + b := by
  refine le_trans ?_ (add_le_add h1 h2)
  have h := Real.Lp_add_le (p := 2) s (fun x => ‖u x - v x‖) (fun x => ‖v x - w x‖) (by norm_num)
  simp only [abs_norm, Real.rpow_two] at h
  simp only [← Real.sqrt_eq_rpow] at h
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) h
  rw [abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h3 := norm_add_le (u x - v x) (v x - w x)
  rwa [sub_add_sub_cancel] at h3

/-- The cell form is nonnegative. -/
private theorem restored_form_nonneg (G : Spatial.CellGrid l) {c : Site l → ℝ}
    (hc : ∀ a, 0 ≤ c a) (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- `J_j ≤ J_0 + J_n` for `j ≤ n` at positive masses. -/
private theorem restored_J_le (d : RespData l) (hc : ∀ a, 0 < d.mass a) {j n : ℕ}
    (hjn : j ≤ n) : d.J j ≤ d.J 0 + d.J n := by
  refine ciSup_le fun a => ?_
  refine le_trans ?_ (add_le_add (rootCorrect_J_le d 0 a) (rootCorrect_J_le d n a))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := detect_rho_nonneg d a b
  have hp : d.rho a b ^ (2 * j) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * n) := by
    rw [Nat.mul_zero, pow_zero]
    rcases le_total (d.rho a b) 1 with h | h
    · linarith [pow_le_one₀ hρ h (n := 2 * j), pow_nonneg hρ (2 * n)]
    · linarith [pow_le_pow_right₀ h (by omega : 2 * j ≤ 2 * n)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (hc b).le) (sq_nonneg (d.D a b))
  linarith

/-- (9.3) holds at a lower order and with a larger constant. -/
private theorem restored_cell_mono (d : RespData l) (hc : ∀ a, 0 < d.mass a) {k n : ℕ}
    (hkn : k ≤ n) {A A' : ℝ} (hA : A ≤ A') {G : Spatial.CellGrid l} (h : CellWeighted d n A G) :
    CellWeighted d k A' G := by
  intro S hS I x
  refine le_trans (transferSquares_w4_mono _ hc _ _ fun a => ?_) ((h S hS I x).trans
    (mul_le_mul_of_nonneg_right hA (detect_wNorm_nonneg _ _ hc _)))
  have hr : 0 ≤ rhoSet d (cellSet G I) a := detect_rhoSet_nonneg d _ a
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hkn) (norm_nonneg _)

/-! ### The cell masses -/

/-- A square of side `R` has at most `R²` sites. -/
private theorem restored_card_sqrW (x₀ y₀ : ZMod l) (R : ℕ) :
    ((sqrW x₀ y₀ R).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  have h : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      simp only [sqrW, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ha
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (sub_left_inj.1 (ZMod.val_injective l hab.1))
        (sub_left_inj.1 (ZMod.val_injective l hab.2))
  rw [Finset.card_product, Finset.card_range] at h
  have h' : ((sqrW x₀ y₀ R).card : ℝ) ≤ ((R * R : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]
  push_cast at h'
  exact h'

/-- The cell masses from above, from (9.2) on a square around the cell. -/
private theorem restored_mass_le (d : RespData l) (G : Spatial.CellGrid l) {m : ℂ}
    {ρ₀ e Cm κm κp : ℝ} (hh : 0 < d.h) (hκp : 0 ≤ κp) (hρ : ρ₀ ≤ κp) (hℓ1 : 1 ≤ ellOf d)
    (hG : G.Comparable κm κp (ellOf d)) (hE : EmpErr d m ρ₀ e) (he : 0 ≤ e) (hCm : ‖m‖ ≤ Cm)
    (I : Fin G.k₁ × Fin G.k₂) :
    ∑ a ∈ cellSet G I, d.mass a ≤ (Cm + e) ^ 2 * (κp + 1) ^ 2 := by
  have hℓ0 : 0 < ellOf d := by linarith
  have hhℓ : d.h * ellOf d ^ 2 = 1 := by
    unfold ellOf
    rw [div_pow, Real.sq_sqrt hh.le]
    field_simp
  obtain ⟨ax, lx, -, -, hxc, -, hlxhi⟩ := hG.1 I.1
  obtain ⟨ay, ly, -, -, hyc, -, hlyhi⟩ := hG.2 I.2
  set R : ℕ := ⌈κp * ellOf d⌉₊ with hR
  have hRge : κp * ellOf d ≤ R := Nat.le_ceil _
  have hRlt : (R : ℝ) < κp * ellOf d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsub : cellSet G I ⊆ sqrW ax ay R := by
    intro a ha
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and, Spatial.CellGrid.cell,
      Prod.ext_iff] at ha
    have h1 := (hxc a.1).1 ha.1
    have h2 := (hyc a.2).1 ha.2
    have hx : lx ≤ R := by exact_mod_cast hlxhi.trans hRge
    have hy : ly ≤ R := by exact_mod_cast hlyhi.trans hRge
    simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, by omega⟩
  have hemp := hE ax ay R ((mul_le_mul_of_nonneg_right hρ hℓ0.le).trans hRge)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hCm0 : 0 ≤ Cm := (norm_nonneg _).trans hCm
  have h1 : Real.sqrt (∑ x ∈ sqrW ax ay R,
      ‖(fun _ : Site l => m) x - (fun _ : Site l => (0 : ℂ)) x‖ ^ 2) ≤ Cm * R := by
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul]
    rw [Real.sqrt_le_left (by positivity)]
    calc ((sqrW ax ay R).card : ℝ) * ‖m‖ ^ 2 ≤ (R : ℝ) ^ 2 * Cm ^ 2 :=
          mul_le_mul (restored_card_sqrW _ _ _) (pow_le_pow_left₀ (norm_nonneg _) hCm 2)
            (by positivity) (by positivity)
      _ = (Cm * R) ^ 2 := by ring
  have h2 := restored_l2_add (sqrW ax ay R) d.ν (fun _ => m) (fun _ => 0) hemp h1
  simp only [sub_zero] at h2
  have h3 : ∑ a ∈ sqrW ax ay R, d.y a ^ 2 ≤ (e * R + Cm * R) ^ 2 := by
    have hy : ∑ a ∈ sqrW ax ay R, d.y a ^ 2 ≤ ∑ a ∈ sqrW ax ay R, ‖d.ν a‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    exact hy.trans ((Real.sqrt_le_left (by positivity)).1 h2)
  have h4 : (R : ℝ) ≤ (κp + 1) * ellOf d := by nlinarith
  calc ∑ a ∈ cellSet G I, d.mass a ≤ ∑ a ∈ sqrW ax ay R, d.mass a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => by
          unfold RespData.mass; positivity
    _ = d.h * ∑ a ∈ sqrW ax ay R, d.y a ^ 2 := by unfold RespData.mass; rw [Finset.mul_sum]
    _ ≤ d.h * ((Cm + e) * ((κp + 1) * ellOf d)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hh.le
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [show e * (R : ℝ) + Cm * R = (Cm + e) * R by ring]
        exact mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = (Cm + e) ^ 2 * (κp + 1) ^ 2 := by linear_combination ((Cm + e) ^ 2 * (κp + 1) ^ 2) * hhℓ

/-- A cell of a comparable grid with `κ₊ℓ < L` has a neighbour. -/
private theorem restored_adj (G : Spatial.CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hlt : κp * ℓ < l) (I : Fin G.k₁ × Fin G.k₂) : ∃ J, G.Adj I J := by
  obtain ⟨ax, lx, hx0, -, hxc, -, hlxhi⟩ := hG.1 I.1
  obtain ⟨ay, ly, hy0, -, hyc, -, -⟩ := hG.2 I.2
  have hlxl : lx < l := by exact_mod_cast hlxhi.trans_lt hlt
  have hl2 : 1 < l := by omega
  have : Fact (1 < l) := ⟨hl2⟩
  obtain ⟨a, ha⟩ : ∃ a : Site l, a = (ax + ((lx - 1 : ℕ) : ZMod l), ay) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Site l, b = (ax + ((lx : ℕ) : ZMod l), ay) := ⟨_, rfl⟩
  have hcy : G.cy ay = I.2 := (hyc ay).2 (by simpa using hy0)
  have haI : G.cell a = I := by
    subst ha
    refine Prod.ext ((hxc _).2 ?_) hcy
    change (ax + ((lx - 1 : ℕ) : ZMod l) - ax).val < lx
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hbI : G.cell b ≠ I := fun h => by
    subst hb
    have h1 := (hxc _).1 (congrArg Prod.fst h)
    change (ax + ((lx : ℕ) : ZMod l) - ax).val < lx at h1
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hlxl] at h1
    exact lt_irrefl _ h1
  have hab : b.1 = a.1 + 1 := by
    subst ha hb
    change ax + ((lx : ℕ) : ZMod l) = ax + ((lx - 1 : ℕ) : ZMod l) + 1
    rw [add_assoc, ← Nat.cast_one (R := ZMod l), ← Nat.cast_add, Nat.sub_add_cancel hx0]
  have h2 : a.2 = b.2 := by subst ha hb; rfl
  have hd : torusDist a b = 1 := by
    have h3 : b.1 - a.1 = 1 := by rw [hab]; ring
    have h4 : a.1 - b.1 = -1 := by rw [hab]; ring
    unfold torusDist cyclicDist
    rw [h3, h4, h2, sub_self, ZMod.val_zero, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
    omega
  exact ⟨G.cell b, fun h => hbI h.symm, a, b, haI, rfl, hd⟩

/-- The cell masses from below: the form bound (9.1) at the indicator of a cell. -/
private theorem restored_mass_ge (d : RespData l) (G : Spatial.CellGrid l) {b : ℝ} (hb : 0 ≤ b)
    (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) (hform : ∀ f, b * G.form d.mass f ≤ lapForm d f)
    {I J : Fin G.k₁ × Fin G.k₂} (hadj : G.Adj I J) : 2 * b ≤ ∑ a ∈ cellSet G I, d.mass a := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun a => if G.cell a = I then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨hne, x, y, hx, hy, hxy⟩ := hadj
  have hcI : 0 < G.cellMass d.mass I := by
    unfold Spatial.CellGrid.cellMass
    refine Finset.sum_pos' (fun a _ => ?_) ⟨x, Finset.mem_univ _, ?_⟩
    · split_ifs; exacts [(hc a).le, le_rfl]
    · rw [ite_eq_left hx]; exact hc x
  have hmI : G.cellMean d.mass f I = 1 := by
    unfold Spatial.CellGrid.cellMean
    rw [show (∑ a, if G.cell a = I then d.mass a * f a else 0) = G.cellMass d.mass I from
      Finset.sum_congr rfl fun a _ => by by_cases h : G.cell a = I <;> simp [hf, h],
      div_self hcI.ne']
  have hm0 : ∀ I', I' ≠ I → G.cellMean d.mass f I' = 0 := fun I' h => by
    unfold Spatial.CellGrid.cellMean
    rw [Finset.sum_eq_zero fun a _ => ?_, zero_div]
    by_cases h1 : G.cell a = I'
    · simp [hf, h1, h]
    · simp [h1]
  have hsq : ∀ a, f a - G.cellMean d.mass f (G.cell a) = 0 := fun a => by
    by_cases h : G.cell a = I
    · rw [h, hmI]; simp [hf, h]
    · rw [hm0 _ h]; simp [hf, h]
  have h2 : (2 : ℝ) ≤ G.form d.mass f := by
    have hJI : G.Adj J I := ⟨hne.symm, y, x, hy, hx, by
      rw [transferSquares_torusDist_comm]; exact hxy⟩
    have hIJ : G.Adj I J := ⟨hne, x, y, hx, hy, hxy⟩
    have hJ0 : G.cellMean d.mass f J = 0 := hm0 _ hne.symm
    unfold Spatial.CellGrid.form
    rw [Finset.sum_eq_zero fun a _ => by rw [hsq a]; ring, zero_add]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {I, J})
      fun I₁ _ _ => Finset.sum_nonneg fun I₂ _ => by split_ifs <;> positivity)
    rw [Finset.sum_pair hne]
    refine le_trans (show (2 : ℝ) = 1 + 1 by norm_num).le (add_le_add ?_ ?_)
    · refine le_trans ?_ (Finset.single_le_sum (fun I₂ _ => by split_ifs <;> positivity)
        (Finset.mem_univ J))
      rw [ite_eq_left hIJ, hmI, hJ0]; norm_num
    · refine le_trans ?_ (Finset.single_le_sum (fun I₂ _ => by split_ifs <;> positivity)
        (Finset.mem_univ I))
      rw [ite_eq_left hJI, hmI, hJ0]; norm_num
  have h3 : lapForm d f ≤ ∑ a ∈ cellSet G I, d.mass a := by
    have e : lapForm d f = (∑ a, d.mass a * f a ^ 2) - ∑ a, ∑ b, f a * d.T0 a b * f b := by
      unfold lapForm RespData.Lap
      rw [Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      · simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun a _ => by ring
      · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hf0 : ∀ a, 0 ≤ f a := fun a => by
      rw [hf]
      change (0 : ℝ) ≤ if G.cell a = I then 1 else 0
      split_ifs <;> norm_num
    have h4 : 0 ≤ ∑ a, ∑ b, f a * d.T0 a b * f b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hf0 a) (div_nonneg (sq_nonneg _) hm.le)) (hf0 b)
    have h5 : ∑ a, d.mass a * f a ^ 2 = ∑ a ∈ cellSet G I, d.mass a := by
      rw [cellSet, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by by_cases h : G.cell a = I <;> simp [hf, h]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h2 hb
  linarith [hform f]

/-! ### The cell bounds on a second grid -/

/-- `‖x‖_{b_*,c} ≤ c(Q)^{d/4}‖x‖_{4/3,c}` for `x` supported on `Q`. -/
private theorem restored_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (Q : Finset (Site l))
    (x : Site l → ℂ) (hx : ∀ a ∉ Q, x a = 0) :
    wNorm Probe.bStar c x ≤ (∑ a ∈ Q, c a) ^ (Probe.dExp / 4) * wNorm (4 / 3) c x := by
  have hb : Probe.bStar = 80 / 61 := by norm_num [Probe.bStar, Probe.dExp]
  have hd : Probe.dExp / 4 = 1 / 80 := by norm_num [Probe.dExp]
  rw [hb, hd]
  set g : Site l → ℝ := fun a => c a ^ (-(1 / 2 : ℝ)) * ‖x a‖ with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have hterm : ∀ (p : ℝ), 0 < p → ∀ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = c a * g a ^ p := by
    intro p hp a
    rw [hg, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le, ← mul_assoc,
      show (1 - p / 2) = 1 + (-(1 / 2 : ℝ) * p) by ring, Real.rpow_add (hc a), Real.rpow_one]
  have hsum : ∀ (p : ℝ), 0 < p → ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p = ∑ a ∈ Q, c a * g a ^ p := by
    intro p hp
    rw [Finset.sum_congr rfl fun a _ => hterm p hp a]
    refine (Finset.sum_subset (Finset.subset_univ Q) fun a _ ha => ?_).symm
    simp only [hg, hx a ha, norm_zero, mul_zero, Real.zero_rpow hp.ne']
  have hP : (1 : ℝ) ≤ 61 / 60 := by norm_num
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg Q hP c (fun a => g a ^ (80 / 61 : ℝ))
    (fun a => (hc a).le) (fun a => Real.rpow_nonneg (hg0 a) _)
  have hpow : ∀ a, (g a ^ (80 / 61 : ℝ)) ^ (61 / 60 : ℝ) = g a ^ (4 / 3 : ℝ) := fun a => by
    rw [← Real.rpow_mul (hg0 a)]
    norm_num
  simp only [hpow] at hH
  have hK0 : 0 ≤ ∑ a ∈ Q, c a := Finset.sum_nonneg fun a _ => (hc a).le
  have hT0 : 0 ≤ ∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hg0 a) _)
  have hS0 : 0 ≤ ∑ a ∈ Q, c a * g a ^ (80 / 61 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (Real.rpow_nonneg (hg0 a) _)
  unfold wNorm
  rw [hsum _ (by norm_num), hsum _ (by norm_num)]
  calc (∑ a ∈ Q, c a * g a ^ (80 / 61 : ℝ)) ^ (1 / (80 / 61 : ℝ))
      ≤ ((∑ a ∈ Q, c a) ^ (1 - (61 / 60 : ℝ)⁻¹) *
          (∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ)) ^ (61 / 60 : ℝ)⁻¹) ^ (1 / (80 / 61 : ℝ)) :=
        Real.rpow_le_rpow hS0 hH (by norm_num)
    _ = (∑ a ∈ Q, c a) ^ (1 / 80 : ℝ) * (∑ a ∈ Q, c a * g a ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hT0 _),
          ← Real.rpow_mul hK0, ← Real.rpow_mul hT0]
        norm_num

/-- (7.1) and (7.2) of the reference schedule give the weight `(1 + ρ_{·U})^k` on a cell. -/
private theorem restored_block {d : RespData l} {G : Spatial.CellGrid l} {k : ℕ} {t H M₁ : ℝ}
    (hc : ∀ a, 0 < d.mass a) (hH : 1 ≤ H) (hM : MatrixBounds (refSched k (1 / H) H) d t G)
    {S : Matrix (Site l) (Site l) ℂ} (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (U : Fin G.k₁ × Fin G.k₂) (hmass : ∑ a ∈ cellSet G U, d.mass a ≤ M₁) (hM1 : 1 ≤ M₁)
    (x : Site l → ℂ) :
    wNorm 4 d.mass (fun y => (((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
        (S *ᵥ restrictTo (cellSet G U) x) y) ≤
      2 ^ k * (H ^ 2 + H ^ k * (H ^ (2 + Probe.dExp) * (M₁ + 1))) *
        wNorm (4 / 3) d.mass (restrictTo (cellSet G U) x) := by
  have hH0 : 0 < H := by linarith
  have hM0 : 0 < M₁ := by linarith
  set v := restrictTo (cellSet G U) x with hv
  have hv0 : ∀ a ∉ cellSet G U, v a = 0 := fun a ha => by simp [hv, restrictTo, ha]
  have hW : 0 ≤ wNorm (4 / 3) d.mass v := detect_wNorm_nonneg _ _ hc _
  have h1 : wNorm 4 d.mass (S *ᵥ v) ≤ H ^ 2 * wNorm (4 / 3) d.mass v := (hM.2 S hS).1 v
  have h2 : wNorm 4 d.mass (fun y => (((1 / H * rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
      (S *ᵥ v) y) ≤ H ^ (2 + Probe.dExp) * ((M₁ + 1) * wNorm (4 / 3) d.mass v) := by
    have h := (hM.2 S hS).2 U x k (Finset.mem_singleton_self k)
    refine h.trans (mul_le_mul ?_ ?_ ?_ (Real.rpow_nonneg hH0.le _))
    · change 1 * H ^ (2 + Probe.dExp) ≤ _
      rw [one_mul]
    · change wNorm Probe.bStar d.mass v + H ^ (-Probe.dExp) * wNorm (4 / 3) d.mass v ≤ _
      have hb : wNorm Probe.bStar d.mass v ≤ M₁ * wNorm (4 / 3) d.mass v := by
        refine (restored_holder hc (cellSet G U) v hv0).trans (mul_le_mul_of_nonneg_right ?_ hW)
        have h0 : 0 ≤ ∑ a ∈ cellSet G U, d.mass a := Finset.sum_nonneg fun a _ => (hc a).le
        refine (Real.rpow_le_rpow h0 hmass (by norm_num [Probe.dExp])).trans ?_
        exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num [Probe.dExp] :
          Probe.dExp / 4 ≤ 1)).trans_eq (Real.rpow_one M₁)
      have hA : H ^ (-Probe.dExp) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hH (by norm_num [Probe.dExp])
      have := mul_le_mul_of_nonneg_right hA hW
      linarith
    · exact add_nonneg (detect_wNorm_nonneg _ _ hc _)
        (mul_nonneg (Real.rpow_nonneg hH0.le _) hW)
  refine (detect_wNorm_comb d.mass hc _ (S *ᵥ v)
    (fun y => (((1 / H * rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) * (S *ᵥ v) y) (2 ^ k)
    (2 ^ k * H ^ k) (by positivity) (by positivity) fun y => ?_).trans ?_
  · have hρ := detect_rhoSet_nonneg d (cellSet G U) y
    set ρ := rhoSet d (cellSet G U) y with hρdef
    have hp : (1 + ρ) ^ k ≤ 2 ^ k * (1 + ρ ^ k) := by
      have h3 : (1 + ρ) ^ k ≤ (2 * max 1 ρ) ^ k :=
        pow_le_pow_left₀ (by linarith) (by
          rcases le_total ρ 1 with h | h
          · rw [max_eq_left h]; linarith
          · rw [max_eq_right h]; linarith) k
      have h4 : (max 1 ρ) ^ k ≤ 1 + ρ ^ k := by
        rcases le_total ρ 1 with h | h
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hρ k]
        · rw [max_eq_right h]; linarith
      rw [mul_pow] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have e : ρ ^ k = H ^ k * (1 / H * ρ) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (1 + ρ) ^ k * ‖(S *ᵥ v) y‖ ≤ 2 ^ k * (1 + ρ ^ k) * ‖(S *ᵥ v) y‖ :=
          mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = _ := by rw [e]; ring
  · have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ k))
      (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ k * H ^ k))
    refine h3.trans (le_of_eq ?_)
    ring

/-- The bounds (7.1), (7.2) on the cells of one grid give (9.3) on the cells of every comparable
grid, with one constant, fixed by the order, the amplitude and the sizes of the cells. -/
private theorem restored_regrid (k : ℕ) (H κm κp M₁ : ℝ) (hκm : 0 < κm) (hκp : 0 ≤ κp)
    (hH : 1 ≤ H) (hM1 : 1 ≤ M₁) :
    ∃ A : ℝ, 0 < A ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G G' : Spatial.CellGrid l) (t : ℝ),
      0 < d.h → (∀ a, 0 < d.mass a) → G.Comparable κm κp (ellOf d) →
      G'.Comparable κm κp (ellOf d) → MatrixBounds (refSched k (1 / H) H) d t G →
      (∀ U, ∑ a ∈ cellSet G U, d.mass a ≤ M₁) → CellWeighted d k A G' := by
  have hH0 : 0 < H := by linarith
  have hM0 : 0 < M₁ := by linarith
  refine ⟨((⌊κp / κm⌋₊ : ℝ) + 2) ^ 2 * ((1 + κp) ^ k *
    (2 ^ k * (H ^ 2 + H ^ k * (H ^ (2 + Probe.dExp) * (M₁ + 1))))), by
      have : 0 < H ^ (2 + Probe.dExp) := Real.rpow_pos_of_pos hH0 _
      positivity, ?_⟩
  intro l _ d G G' t hh hc hG hG' hM hmass S hS I x
  classical
  set B := cellSet G' I with hB
  obtain ⟨v, hv⟩ : ∃ v, v = restrictTo B x := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin G.k₁ × Fin G.k₂),
      F = Finset.univ.filter fun J => ∃ a, G'.cell a = I ∧ G.cell a = J := ⟨_, rfl⟩
  have hℓ0 : 0 < ellOf d := by unfold ellOf; positivity
  have hcard : (F.card : ℝ) ≤ ((⌊κp / κm⌋₊ : ℝ) + 2) ^ 2 := by
    rw [hF]
    exact_mod_cast Spatial.compact_meet_card G G' hκm hℓ0 hG hG' I
  have hsum : ∑ U ∈ F, restrictTo (cellSet G U) v = v := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ B
    · have hyF : G.cell y ∈ F := by
        rw [hF]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, (Finset.mem_filter.1 hy).2, rfl⟩
      rw [Finset.sum_eq_single_of_mem _ hyF]
      · simp [restrictTo, cellSet]
      · intro U _ hU
        simp [restrictTo, cellSet, Ne.symm hU]
    · have h0 : v y = 0 := by simp [hv, restrictTo, hy]
      rw [h0]
      exact Finset.sum_eq_zero fun U _ => by simp [restrictTo, h0]
  have hSv : (fun y => (((1 + rhoSet d B y) ^ k : ℝ) : ℂ) * (S *ᵥ v) y) = fun y =>
      ∑ U ∈ F, (((1 + rhoSet d B y) ^ k : ℝ) : ℂ) * (S *ᵥ restrictTo (cellSet G U) v) y := by
    funext y
    have e : S *ᵥ v = ∑ U ∈ F, S *ᵥ restrictTo (cellSet G U) v := by
      rw [← Matrix.mulVec_sum, hsum]
    rw [e, Finset.sum_apply, Finset.mul_sum]
  change wNorm 4 d.mass (fun y => (((1 + rhoSet d B y) ^ k : ℝ) : ℂ) *
    (S *ᵥ restrictTo B x) y) ≤ _ * wNorm (4 / 3) d.mass (restrictTo B x)
  rw [← hv, hSv]
  refine (detect_wNorm_sum F 4 (by norm_num) d.mass hc _).trans ?_
  have hterm : ∀ U ∈ F, wNorm 4 d.mass (fun y => (((1 + rhoSet d B y) ^ k : ℝ) : ℂ) *
      (S *ᵥ restrictTo (cellSet G U) v) y) ≤ (1 + κp) ^ k *
        (2 ^ k * (H ^ 2 + H ^ k * (H ^ (2 + Probe.dExp) * (M₁ + 1)))) *
          wNorm (4 / 3) d.mass v := by
    intro U hU
    rw [hF] at hU
    obtain ⟨-, b₀, hb₀I, hb₀U⟩ := Finset.mem_filter.1 hU
    have hbB : b₀ ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀I⟩
    have hbU : b₀ ∈ cellSet G U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀U⟩
    have hdiam : ∀ a ∈ cellSet G U, ∀ b ∈ cellSet G U, d.rho a b ≤ κp := fun a ha b hb =>
      detect_cell_diam d G κm κp hG hh a b
        ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    have hw : ∀ y, ‖(((1 + rhoSet d B y) ^ k : ℝ) : ℂ) * (S *ᵥ restrictTo (cellSet G U) v) y‖ ≤
        ‖(((1 + κp) ^ k : ℝ) : ℂ) * ((((1 + rhoSet d (cellSet G U) y) ^ k : ℝ) : ℂ) *
          (S *ᵥ restrictTo (cellSet G U) v) y)‖ := fun y => by
      have h1 := detect_rhoSet_cell d B (cellSet G U) κp b₀ hbB hbU hdiam y
      have h2 := detect_rhoSet_nonneg d B y
      have h3 := detect_rhoSet_nonneg d (cellSet G U) y
      have h4 : (1 + rhoSet d B y) ^ k ≤
          (1 + κp) ^ k * (1 + rhoSet d (cellSet G U) y) ^ k := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by linarith) ?_ k
        nlinarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    refine (detect_wNorm_mono 4 (by norm_num) d.mass hc _ _ hw).trans ?_
    rw [detect_wNorm_smul 4 (by norm_num) d.mass hc, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (restored_block hc hH hM hS U (hmass U) hM1 v).trans ?_
    have : 0 < H ^ (2 + Probe.dExp) := Real.rpow_pos_of_pos hH0 _
    exact mul_le_mul_of_nonneg_left (detect_wNorm_restrict (4 / 3) (by norm_num) d.mass hc _ _)
      (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hW : 0 ≤ wNorm (4 / 3) d.mass v := detect_wNorm_nonneg _ _ hc _
  have : 0 < H ^ (2 + Probe.dExp) := Real.rpow_pos_of_pos hH0 _
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  ring

/-! ### The data after the last transfer -/

/-- The data (34.1) after a jump with a small charge, from the comparisons with slack one half
before it. -/
private theorem restored_sharp (clo qg e b B C : ℝ) (hclo : 0 < clo) (hqg : 0 < qg)
    (he : 0 < e) (hb : 0 < b) (hB : 0 < B) (hC : 0 < C) : ∃ s : ℝ, 0 < s ∧
    ∀ (l : ℕ) [NeZero l] (cg : Spatial.CellGrid l) (d ds : RespData l)
      (κm κp ρ₀ Cent Cm : ℝ) (m : ℂ) (k : ℕ) (ρ τ T : ℝ) (Dc : ℕ → ℝ) (Ak ε₁ H₃ : ℝ) (J' : Finset ℕ)
      (K' : ℕ → ℝ), ds.m = d.m → ds.β = d.β → 0 < d.m → 0 < d.β → (∀ a, 0 < ds.y a) → 0 ≤ ρ →
      ρ ≤ s →
      EntranceLow d T (1 / 2 * qg) Cent (Real.exp Cent) Cm 1 m ρ₀ (1 / 2 * e) (b / (1 / 2))
        (1 / 2 * B) κm κp cg J' K' →
      (∀ I, clo ≤ cg.cellMass d.mass I) → TransferConcl cg d ds k C ρ ρ₀ τ T Dc Ak ε₁ →
      7 * τ ≤ 1 → 1 ≤ Cent → 0 ≤ T → ds.J 0 ≤ Cent → ds.J 60 ≤ Cent →
      4 * (Dc k + 1) ^ 4 ≤ H₃ → Ak ≤ H₃ →
      EntranceLow ds T qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp cg {0, 60} (fun _ => Cent) ∧
        EntranceHigh ds k H₃ cg := by
  obtain ⟨CJ, hCJ, hJF⟩ := Spatial.spatial_jumpForm clo hclo
  set s₀ : ℝ := min 1 (min (qg / 2) (min (e / 2) (min (b / (2 * b * CJ + 1))
    (B / 2 / (B / 2 * CJ + 1))))) with hs₀
  have hs0 : 0 < s₀ := by
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min ?_ ?_))) <;>
      positivity
  refine ⟨s₀ / C, by positivity, ?_⟩
  intro l _ cg d ds κm κp ρ₀ Cent Cm m k ρ τ T Dc Ak ε₁ H₃ J' K' hm hβ hm0 hβ0 hy hρ hρs hlow
    hmass hT hτ hCent hT0 hJ0 hJ60 hDk hAk
  obtain ⟨a1, a2, ⟨a3, a4, a5⟩, a6, a7, -⟩ := hlow
  obtain ⟨-, -, -, c4, c5, c6, c7, c8, c9, c10, -, -⟩ := hT
  set x := C * ρ with hx
  have hx0 : 0 ≤ x := by positivity
  have hxs : x ≤ s₀ := by
    rw [hx]
    calc C * ρ ≤ C * (s₀ / C) := mul_le_mul_of_nonneg_left hρs hC.le
      _ = s₀ := by field_simp
  have hx1 : x ≤ 1 := hxs.trans (min_le_left _ _)
  have hx2 : x ≤ qg / 2 := hxs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : x ≤ e / 2 := hxs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hx4 : x ≤ b / (2 * b * CJ + 1) := hxs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hx5 : x ≤ B / 2 / (B / 2 * CJ + 1) := hxs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  rw [le_div_iff₀ (by positivity)] at hx4 hx5
  have hh : ds.h = d.h := by unfold RespData.h; rw [hm, hβ]
  have hh0 : 0 < d.h := div_pos hβ0 hm0
  have hell : ellOf ds = ellOf d := by unfold ellOf; rw [hh]
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh0 (pow_pos (a2 a).1 2)
  have hc' : ∀ a, 0 < ds.mass a := fun a => mul_pos (hh ▸ hh0) (pow_pos (hy a) 2)
  refine ⟨⟨?_, fun a => ⟨hy a, ?_⟩, ⟨a3, a4, fun x₀ y₀ R hR => ?_⟩, hell ▸ a6, fun f => ?_,
    fun j hj => ?_⟩, ?_, ?_⟩
  · have h := rootFixed_op_add (by positivity) hx0 a1 c4
    rw [add_sub_cancel] at h
    exact continuationTheoremSteps_opNorm_mono h (by positivity) (by linarith)
  · refine (c6 a).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 7 * τ * T ≤ 1 * T := mul_le_mul_of_nonneg_right hτ hT0
    nlinarith
  · rw [hell] at hR
    refine (restored_l2_add _ _ _ _ (c7 x₀ y₀ R hR) (a5 x₀ y₀ R hR)).trans ?_
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  · have hF := restored_form_nonneg cg (fun a => (hc' a).le) f
    have h1 := hJF l cg κm κp (ellOf d) d.mass ds.mass x a6 hc hc' hmass hx0 hx1 (fun I => ?_) f
    swap
    · rw [← Finset.sum_filter]
      exact (Real.sqrt_le_left hx0).2 (c5 I)
    have h2 := c8 f
    obtain ⟨h3, h4⟩ := a7 (cg.jumpMap d.mass ds.mass f)
    change |lapForm ds f - lapForm d (cg.jumpMap d.mass ds.mass f)| ≤ _ at h2
    rw [abs_le] at h1 h2
    set F := cg.form ds.mass f
    set F0 := cg.form d.mass (cg.jumpMap d.mass ds.mass f)
    set L := lapForm d (cg.jumpMap d.mass ds.mass f)
    have h5 : b / (1 / 2) * F0 = 2 * b * F0 := by ring
    rw [h5] at h3
    have k1 := mul_le_mul_of_nonneg_right hx4 hF
    have k2 := mul_le_mul_of_nonneg_right hx5 hF
    have k3 : 2 * b * (F - CJ * x * F) ≤ 2 * b * F0 :=
      mul_le_mul_of_nonneg_left (by linarith [h1.1]) (by positivity)
    have k4 : 1 / 2 * B * F0 ≤ 1 / 2 * B * (F + CJ * x * F) :=
      mul_le_mul_of_nonneg_left (by linarith [h1.2]) (by positivity)
    constructor
    · linarith [h2.1]
    · linarith [h2.2]
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hJ0
    · rw [Finset.mem_singleton.1 hj]; exact hJ60
  · exact (c9 k le_rfl).trans hDk
  · intro S hS I v
    have hne : (cellSet cg I).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := hmass I
      have h2 : cg.cellMass d.mass I = ∑ a ∈ cellSet cg I, d.mass a := by
        unfold Spatial.CellGrid.cellMass Probe.cellSet
        rw [Finset.sum_filter]
      rw [h2, h0, Finset.sum_empty] at h1
      linarith
    have h3 : WeightedOpLe ds (cellSet cg I) (fun a => (1 + rhoSet ds (cellSet cg I) a) ^ k) S
        Ak := by
      rcases hS with rfl | hS
      · exact (c10 _ hne).1
      · rw [Set.mem_singleton_iff.1 hS]; exact (c10 _ hne).2
    refine (h3 (restrictTo (cellSet cg I) v) fun a ha => ite_eq_right ha).trans ?_
    exact mul_le_mul_of_nonneg_right hAk (detect_wNorm_nonneg _ _ hc' _)

/-- With no incoming component: the comparisons, the two low moments and the high bounds of order
`4k` give the data (34.1) at the same state. -/
private theorem restored_same {d : RespData l} {cg : Spatial.CellGrid l}
    {κm κp ρ₀ Cent Cm qg e b B T H₃ : ℝ} {m : ℂ} {k : ℕ} {low : Finset ℕ} {K : ℕ → ℝ}
    (hd : 0 < d.h) (hqg : 0 ≤ qg) (he : 0 < e) (hb : 0 < b) (hB : 0 < B)
    (hlow : EntranceLow d T (1 / 2 * qg) Cent (Real.exp Cent) Cm 1 m ρ₀ (1 / 2 * e) (b / (1 / 2))
      (1 / 2 * B) κm κp cg low K) (hJ0 : d.J 0 ≤ Cent) (hJ60 : d.J 60 ≤ Cent)
    (hJ : d.J 0 + d.J (2 * (4 * k)) ≤ H₃) (hw : CellWeighted d (4 * k) H₃ cg) :
    EntranceLow d T qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp cg {0, 60} (fun _ => Cent) ∧
      EntranceHigh d k H₃ cg := by
  obtain ⟨a1, a2, ⟨a3, a4, a5⟩, a6, a7, -⟩ := hlow
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hd (pow_pos (a2 a).1 2)
  refine ⟨⟨continuationTheoremSteps_opNorm_mono a1 (by positivity) (by linarith), a2,
    ⟨a3, a4, fun x₀ y₀ R hR => (a5 x₀ y₀ R hR).trans ?_⟩, a6, fun f => ?_, fun j hj => ?_⟩,
      ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have hF := restored_form_nonneg cg (fun a => (hc a).le) f
    obtain ⟨h1, h2⟩ := a7 f
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ hF) h1,
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hF)⟩
    linarith [show b / (1 / 2) = 2 * b by ring]
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hJ0
    · rw [Finset.mem_singleton.1 hj]; exact hJ60
  · exact (restored_J_le d hc (by omega)).trans hJ
  · exact restored_cell_mono d hc (by omega) le_rfl hw

end State

/-! ### The residuals of a set of supertiles -/

section Residuals

variable {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ} {tile : Site L → TileIndex N₁ N₂}
  {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}

/-- The change of one supertile vanishes off its residual cells. -/
private theorem restored_tile_zero (h : ResidOK D₂ M K tile C r) {A : TileIndex N₁ N₂}
    {x z : Site L} (hx : x ∉ r.cells A ∨ z ∉ r.cells A) : (r.lr A + rdiag (r.dg A)) x z = 0 := by
  obtain ⟨-, -, -, hl, hd, -⟩ := h A
  rw [Matrix.add_apply, hl x z hx, zero_add, rdiag, diagonal_apply]
  split_ifs with hxz
  · subst hxz
    rw [hd x (by tauto), Complex.ofReal_zero]
  · rfl

/-- One supertile meets each row. -/
private theorem restored_apply (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x z : Site L) :
    r.Δ S x z = if tile x ∈ S then (r.lr (tile x) + rdiag (r.dg (tile x))) x z else 0 := by
  unfold Resid.Δ
  rw [Matrix.sum_apply]
  have h0 : ∀ A ∈ S, A ≠ tile x → (r.lr A + rdiag (r.dg A)) x z = 0 := fun A _ hA =>
    restored_tile_zero h (Or.inl fun hx => hA ((h A).2.2.1 x hx).symm)
  split_ifs with hS
  · exact Finset.sum_eq_single_of_mem _ hS h0
  · exact Finset.sum_eq_zero fun A hA => h0 A hA fun e => hS (e ▸ hA)

/-- The change vanishes off the residual cells. -/
private theorem restored_supp (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    {x z : Site L} (hx : x ∉ r.supp S ∨ z ∉ r.supp S) : r.Δ S x z = 0 := by
  classical
  rw [restored_apply h]
  split_ifs with hS
  · refine restored_tile_zero h (hx.imp ?_ ?_) <;>
      exact fun h1 h2 => h1 (Finset.mem_biUnion.2 ⟨_, hS, h2⟩)
  · rfl

/-- The change is real symmetric. -/
private theorem restored_sym (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂)) :
    RealSym (r.Δ S) := by
  refine ⟨?_, fun x z => ?_⟩
  · refine isSelfAdjoint_sum S fun A _ => ?_
    exact IsSelfAdjoint.add (h A).2.1.1
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (r.dg A x)))
  · rw [restored_apply h]
    split_ifs
    · rw [Matrix.add_apply, Complex.add_im, (h _).2.1.2, zero_add, rdiag, diagonal_apply]
      split_ifs <;> simp
    · rfl

/-- The range and the row sums of the change. -/
private theorem restored_hop (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M)
    (S : Finset (TileIndex N₁ N₂)) {Kp : ℝ} (hK : M ^ D₂ ≤ Kp) : HopRange (r.Δ S) Kp := by
  have hP : 0 ≤ M ^ D₂ := Real.rpow_nonneg hM _
  have hoff : ∀ x z, x ≠ z → ‖r.Δ S x z‖ ≤ ‖r.lr (tile x) x z‖ := fun x z hxz => by
    rw [restored_apply h]
    split_ifs
    · rw [Matrix.add_apply, rdiag, diagonal_apply_ne _ hxz, add_zero]
    · rw [norm_zero]; exact norm_nonneg _
  have hh := fun A => (h A).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    have h1 := hoff x z hne
    rw [(hh (tile x)).1 x z (hK.trans_lt hxz), norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  · refine le_trans (Finset.sum_le_sum fun z hz => ?_) (((hh (tile x)).2 x).trans hK)
    exact hoff x z (Finset.ne_of_mem_erase hz).symm

/-- The number of residual cells and the norm of the change. -/
private theorem restored_size (h : ResidOK D₂ M K tile C r) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (S : Finset (TileIndex N₁ N₂)) :
    ((r.supp S).card : ℝ) + ‖r.Δ S‖ ≤ M ^ D₂ * S.card +
      (2 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * ∑ A ∈ S, r.B A := by
  classical
  have hc : 0 ≤ K ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (Real.rpow_nonneg hM _) _)
  have h1 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, M ^ D₂ * (1 + r.B A) := by
    have h0 : ((r.supp S).card : ℝ) ≤ ∑ A ∈ S, ((r.cells A).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h0.trans (Finset.sum_le_sum fun A _ => ?_)
    exact (h A).2.2.2.2.2.2.2.2.1
  have h2 : ‖r.Δ S‖ ≤ ∑ A ∈ S, (M ^ D₂ * r.B A +
      K ^ (0.02 : ℝ) * dPow M (1 / 320000) * r.B A) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => (norm_add_le _ _).trans ?_)
    obtain ⟨hB, -, -, -, -, hm, hu, -, -, -, hn, -⟩ := h A
    refine add_le_add hn ?_
    unfold rdiag
    rw [l2_opNorm_diagonal]
    by_cases hAC : A ∈ C
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun x => |r.dg A x|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ x)).trans (hm hAC).2
    · rw [(hu hAC).1]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hB)).2 fun x => ?_
      simpa using mul_nonneg hc hB
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

/-- The change of `S` agrees with that of a larger set on a row without other residual cells. -/
private theorem restored_local (h : ResidOK D₂ M K tile C r) {S O : Finset (TileIndex N₁ N₂)}
    (hSO : S ⊆ O) {x : Site L} (hx : x ∈ r.cells (tile x) → tile x ∈ O → tile x ∈ S)
    (z : Site L) : r.Δ O x z = r.Δ S x z := by
  rw [restored_apply h, restored_apply h]
  by_cases h1 : x ∈ r.cells (tile x)
  · by_cases h2 : tile x ∈ O
    · rw [ite_eq_left h2, ite_eq_left (hx h1 h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (hSO h3)]
  · rw [restored_tile_zero h (Or.inl h1)]
    simp

/-- The range of the change lies in the coordinates of the support. -/
private theorem restored_src (h : ResidOK D₂ M K tile C r) (S : Finset (TileIndex N₁ N₂))
    (x : Site L) : srcSpace (r.Δ S) x ⊆ srcSpace (projOn (r.supp S)) x := by
  rintro ξ ⟨u, t, rfl⟩
  refine ⟨r.Δ S *ᵥ u, t, ?_⟩
  congr 1
  funext y
  unfold projOn
  rw [mulVec_diagonal]
  split_ifs with hy
  · rw [one_mul]
  · rw [zero_mul]
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun z _ => by rw [restored_supp h S (Or.inl hy), zero_mul]

end Residuals

/-- A family of at most `m` sets, numbered by `Fin m` with gaps. -/
private theorem restored_enum {β : Type*} {m : ℕ} (F : Finset β) (hF : F.card ≤ m) :
    ∃ g : Fin m → Option β, (∀ c Q, g c = some Q → Q ∈ F) ∧ (∀ Q ∈ F, ∃ c, g c = some Q) ∧
      ∀ c c' Q, g c = some Q → g c' = some Q → c = c' := by
  classical
  refine ⟨fun c => if h : (c : ℕ) < F.card then some (F.equivFin.symm ⟨c, h⟩ : β) else none,
    fun c Q hc => ?_, fun Q hQ => ?_, fun c c' Q h1 h2 => ?_⟩
  · simp only at hc
    split_ifs at hc with h
    rw [← Option.some.inj hc]
    exact Subtype.property _
  · refine ⟨⟨F.equivFin ⟨Q, hQ⟩, (Fin.is_lt _).trans_le hF⟩, ?_⟩
    simp
  · simp only at h1 h2
    split_ifs at h1 h2 with h3 h4
    have := F.equivFin.symm.injective (Subtype.ext ((Option.some.inj h1).trans
      (Option.some.inj h2).symm))
    exact Fin.ext (by simpa using this)

/-- The residual cells of `S` as `m` disjoint pieces, each a part of `S` or empty. -/
private theorem restored_pieces {L : ℕ} [NeZero L] {N₁ N₂ : ℕ} {D₂ M K : ℝ}
    {tile : Site L → TileIndex N₁ N₂} {C : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}
    (h : ResidOK D₂ M K tile C r) (G : SimpleGraph (TileIndex N₁ N₂))
    (S : Finset (TileIndex N₁ N₂)) {m : ℕ} (hm : (comps G S).card ≤ m) :
    ∃ Sp : Fin m → Finset (Site L), r.supp S = Finset.univ.biUnion Sp ∧
      (∀ c c', c ≠ c' → Disjoint (Sp c) (Sp c')) ∧
      ∀ c, Sp c = ∅ ∨ ∃ Q ∈ comps G S, Sp c = r.supp Q := by
  classical
  obtain ⟨g, g1, g2, g3⟩ := restored_enum (comps G S) hm
  have hcell : ∀ (P : Finset (TileIndex N₁ N₂)) x, x ∈ r.supp P → tile x ∈ P := by
    intro P x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
    rw [(h A).2.2.1 x hxA]
    exact hA
  refine ⟨fun c => (g c).elim ∅ r.supp, ?_, fun c c' hcc => ?_, fun c => ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc⟩ := g2 _ (graphs_mem_comps.2 ⟨A, hA, rfl⟩)
      refine ⟨c, ?_⟩
      rw [hc]
      exact Finset.mem_biUnion.2 ⟨A, graphs_self_mem _ hA, hxA⟩
    · rintro ⟨c, hx⟩
      rcases hc : g c with _ | Q
      · rw [hc] at hx
        exact absurd hx (Finset.notMem_empty x)
      · rw [hc] at hx
        obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
        exact Finset.mem_biUnion.2 ⟨A, graphs_subset (g1 c Q hc) hA, hxA⟩
  · refine Finset.disjoint_left.2 fun x hx hx' => hcc ?_
    simp only at hx hx'
    rcases hc : g c with _ | Q
    · rw [hc] at hx
      exact absurd hx (Finset.notMem_empty x)
    rcases hc' : g c' with _ | Q'
    · rw [hc'] at hx'
      exact absurd hx' (Finset.notMem_empty x)
    rw [hc] at hx
    rw [hc'] at hx'
    have e : Q = Q' := (graphs_eq_compOf (g1 c Q hc) (hcell _ _ hx)).symm.trans
      (graphs_eq_compOf (g1 c' Q' hc') (hcell _ _ hx'))
    exact g3 c c' Q hc (e ▸ hc')
  · simp only
    rcases hc : g c with _ | Q
    · exact Or.inl rfl
    · exact Or.inr ⟨Q, g1 c Q hc, rfl⟩

/-! ### Matrices and states -/

/-- `OpNormLe` at the operator norm. -/
private theorem restored_op_norm {l : ℕ} [NeZero l] (A : Matrix (Site l) (Site l) ℂ) :
    OpNormLe A ‖A‖ := by
  refine rootFixed_op_of_nrm fun v => ?_
  rw [transferSquares_nrm_eq, transferSquares_nrm_eq]
  exact l2_opNorm_mulVec A (WithLp.toLp 2 v)

/-- A gapped positive root of a real symmetric matrix gives the state at the potential `0`. -/
private theorem restored_state {l : ℕ} [NeZero l] {N : Matrix (Site l) (Site l) ℂ}
    (hN : RealSym N) {γ T q : ℝ} (hγ : 0 < γ) {ν : Site l → ℂ}
    (hν : IsGappedRoot N 0 (remVar γ T) q ν) :
    ((0 : Site l → ℝ), T) ∈ rootDomain' N 0 γ ∧ stateData' N 0 γ (0, T) =
      ⟨1 / γ, remVar γ T, (fieldPencil N 0 (remVar γ T) ν)⁻¹, ν⟩ := by
  have h0 : respHam' N (0 : Site l → ℝ) = N := by
    unfold respHam'
    simp
  have hν' : IsGappedRoot (respHam' N ((0 : Site l → ℝ), T).1) 0 (remVar γ ((0 : Site l → ℝ), T).2)
      q ν := by
    change IsGappedRoot (respHam' N (0 : Site l → ℝ)) 0 (remVar γ T) q ν
    rw [h0]
    exact hν
  obtain ⟨h1, h2⟩ := rootField_eq' hN hν' hγ
  refine ⟨h1, ?_⟩
  unfold stateData' stateG'
  rw [h2]
  change (⟨1 / γ, remVar γ T, (fieldPencil (respHam' N (0 : Site l → ℝ)) 0 (remVar γ T) ν)⁻¹, ν⟩ :
    RespData l) = _
  rw [h0]

/-- The data (34.1) at time `T` of a real symmetric matrix from those of its gapped positive
root. -/
private theorem restored_data {l : ℕ} [NeZero l] {N : Matrix (Site l) (Site l) ℂ}
    (hN : RealSym N) {ds : RespData l} {K T qg Cent Cm ρ₀ e b B κm κp Ck : ℝ} {m : ℂ}
    {G : Spatial.CellGrid l} {k : ℕ} (hK : 0 < K) (hm : ds.m = K) (hβ : ds.β = remVar (1 / K) T)
    (hG : ds.G = (fieldPencil N 0 ds.β ds.ν)⁻¹) (hν : IsPositiveRoot N 0 ds.β ds.ν)
    (hqg : 0 ≤ qg) (hqg1 : qg < 1)
    (h : EntranceLow ds T qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp G {0, 60} (fun _ => Cent) ∧
      EntranceHigh ds k Ck G) :
    SharpData N (1 / K) T qg Cent Cm ρ₀ e b B κm κp m G k Ck := by
  have hgap : IsGappedRoot N 0 (remVar (1 / K) T) qg ds.ν := by
    refine ⟨hβ ▸ hν, hqg, hqg1, ?_⟩
    have h1 := h.1.1
    rw [hG, hβ] at h1
    exact h1
  obtain ⟨h1, h2⟩ := restored_state hN (one_div_pos.2 hK) hgap
  have h3 : stateData' N 0 (1 / K) (0, T) = ds := by
    rw [h2, one_div_one_div]
    rcases ds with ⟨m', β', G', ν'⟩
    simp only at hm hβ hG
    subst hm hβ
    rw [hG]
  refine ⟨h1, ?_⟩
  rw [h3]
  exact h

/-- A real symmetric matrix shifted by a real diagonal is real symmetric. -/
private theorem restored_sym_ham {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add, diagonal_apply]
  split_ifs <;> simp

/-- A real diagonal does not change the range and the row sums. -/
private theorem restored_hop_ham {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {K₁ K₂ : ℝ} (hK : 0 ≤ K₁) (hK2 : K₁ ≤ K₂) (hH : HopRange H0 K₁) (Z : Site l → ℝ) :
    HopRange (respHam' H0 Z) K₂ := by
  refine ⟨fun x z hxz => ?_, fun x => ?_⟩
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    rw [respHam', Matrix.add_apply, hH.1 x z (hK2.trans_lt hxz), diagonal_apply_ne _ hne, add_zero]
  · refine le_trans (le_of_eq ?_) ((hH.2 x).trans hK2)
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ (Finset.ne_of_mem_erase hz).symm, add_zero]

/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem restored_sym_add {l : ℕ} [NeZero l] {A B : Matrix (Site l) (Site l) ℂ}
    (hA : RealSym A) (hB : RealSym B) : RealSym (A + B) :=
  ⟨hA.1.add hB.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]⟩

/-! ### The rows of the last round -/

/-- The separation `e^{10T}` of the last components exceeds the locality range and a cell. -/
private theorem restored_exp {κp Cc M K T : ℝ} (hM : 0 < M) (hκ : 0 ≤ κp) (hT : 1 ≤ T)
    (h : Real.exp (T / 2) * M ^ 2 ≤ Real.exp (3 * T)) (hK : K ≤ Cc * M) (hc : κp * Cc ≤ M) :
    2 * Real.exp (4 * T) + κp * Spatial.ellAt K T ≤ Real.exp (10 * T) := by
  have h1 : κp * Spatial.ellAt K T ≤ Real.exp (3 * T) := by
    refine le_trans ?_ h
    calc κp * (K * Real.exp (T / 2)) = Real.exp (T / 2) * (κp * K) := by ring
      _ ≤ Real.exp (T / 2) * (κp * (Cc * M)) := by gcongr
      _ = Real.exp (T / 2) * (κp * Cc * M) := by ring
      _ ≤ Real.exp (T / 2) * (M * M) := by gcongr
      _ = _ := by ring
  have h2 : Real.exp (3 * T) ≤ Real.exp (4 * T) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (10 * T) = Real.exp (4 * T) * Real.exp (6 * T) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : 3 ≤ Real.exp (6 * T) := by linarith [Real.add_one_le_exp (6 * T)]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (4 * T)).le
  rw [h3]
  linarith

/-- The polynomial size of the change of a last component. -/
private theorem restored_poly {Cc D₂ H₃ M K p : ℝ} (hCc : 1 ≤ Cc) (hD : 10 ≤ D₂) (hH : 1 ≤ H₃)
    (hM1 : 1 ≤ M) (hK1' : 1 ≤ K) (hKM : K ≤ Cc * M) (hpM : p ≤ Cc * M) (hp1 : 1 ≤ p)
    (hM6 : (3 + Cc) * H₃ * Cc ≤ M) :
    (3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (H₃ * p) ≤ M ^ D₂ * M ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hMD : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hD1 : 1 ≤ Transmission.transD M := by
    unfold Transmission.transD; exact Real.one_le_rpow hM1 (by norm_num)
  have hDM : Transmission.transD M ≤ M := by
    unfold Transmission.transD
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one M)
  have h1 : K ^ (0.02 : ℝ) ≤ Cc * M :=
    ((Real.rpow_le_rpow_of_exponent_le hK1' (by norm_num)).trans_eq (Real.rpow_one K)).trans hKM
  have h2 : dPow M (1 / 320000) ≤ M :=
    ((Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans_eq (Real.rpow_one _)).trans hDM
  have h3 : M ^ 2 ≤ M ^ D₂ := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h4 : K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ Cc * M ^ D₂ := by
    calc K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ Cc * M * M :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = Cc * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : 3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000) ≤ (3 + Cc) * M ^ D₂ := by linarith
  calc _ ≤ (3 + Cc) * M ^ D₂ * (H₃ * (Cc * M)) :=
        mul_le_mul h5 (mul_le_mul_of_nonneg_left hpM (by linarith)) (by nlinarith) (by positivity)
    _ = M ^ D₂ * ((3 + Cc) * H₃ * Cc * M) := by ring
    _ ≤ M ^ D₂ * (M * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM6 hM0.le) hMD.le
    _ = _ := by ring

/-- The range of the sizes with a larger constant. -/
private theorem restored_range {C C' M K p : ℝ} (h : TrnRange C M K p) (hC : C ≤ C') (hK : 0 ≤ K)
    (hM : 0 ≤ M) : TrnRange C' M K p :=
  ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_right hC hK),
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hC hM), h.2.2.2.1,
    h.2.2.2.2.trans (mul_le_mul_of_nonneg_right hC hM)⟩

/-- The scalar facts at `t_500`: the node times `203 t_499 ≤ t_500`, the polynomial cap
`K^{2D_2+4}`, the entries (34.13) [trn:logs], the separation of the components, the size of the
cells and the number of parts (34.11) [trn:prev]. -/
private theorem restored_rows {Cc D₂ H₃ c₃ C₁ Rs κp : ℝ} (hCc : 1 ≤ Cc) (hD : 10 ≤ D₂)
    (hH : 1 ≤ H₃) (hc₃ : 0 < c₃) (hC₁ : 1 < C₁) (hRs : 1 < Rs) (hκ : 0 < κp) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange Cc M K p →
      1 ≤ M ∧ 1 ≤ K ∧ 1 ≤ roundTime C₁ Rs M 500 ∧ 0 < roundA M 500 ∧
      203 * roundTime C₁ Rs M 499 ≤ roundTime C₁ Rs M 500 ∧ roundTime C₁ Rs M 500 ≤ lastTime M ∧
      M ^ D₂ ≤ K ^ (2 * D₂ + 4) ∧ K ^ (2 * D₂) ≤ K ^ (2 * D₂ + 4) ∧
      (3 * M ^ D₂ + K ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (H₃ * p) ≤ K ^ (2 * D₂ + 4) ∧
      logT H₃ c₃ C₁ Rs M K 500 + 1 ≤ c₃ * roundA M 500 / 100 * roundTime C₁ Rs M 500 ∧
      2 * Real.exp (4 * roundTime C₁ Rs M 500) +
          κp * Spatial.ellAt K (roundTime C₁ Rs M 500) ≤ Real.exp (10 * roundTime C₁ Rs M 500) ∧
      κp * Spatial.ellAt K (roundTime C₁ Rs M 500) ≤ Real.exp (3 * roundTime C₁ Rs M 500) ∧
      1 ≤ Spatial.ellAt K (roundTime C₁ Rs M 500) ∧ H₃ * mPrev M 500 ≤ M ∧
      1 ≤ Real.log M := by
  have hB : 1 ≤ max Cc H₃ := hCc.trans (le_max_left _ _)
  have hlog : ∀ᶠ M : ℝ in atTop, Cc ^ 2 * Real.log M ^ 2 ≤ M := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show (0 : ℝ) < (Cc ^ 2)⁻¹ by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M h h1
    rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg (by linarith),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  filter_upwards [trn_rows (C₁ := C₁) (Rs := Rs) (c₃ := c₃) (d₁ := 1) (B := max Cc H₃)
      (δ := 1 / 203) hC₁ hRs hc₃ one_pos hB (by norm_num), eventually_ge_atTop (1 : ℝ), hlog,
    eventually_ge_atTop (κp * Cc), eventually_ge_atTop ((3 + Cc) * H₃ * Cc)]
    with M hM hM1 hM2 hM4 hM6 K p hr
  have hr0 := hr
  obtain ⟨hΛ, hK1, hK2, hp1, hp2⟩ := hr
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hX : 0 < M / Real.log M := div_pos hM0 hΛ0
  have hK0 : 0 < K := pos_of_mul_pos_right (hX.trans_le hK1) (by linarith)
  have hr' : TrnRange (max Cc H₃) M K p :=
    restored_range hr0 (le_max_left _ _) hK0.le hM0.le
  have hrow := hM K p hr' 500 (by norm_num) le_rfl
  have hrow' := hM K p hr' 499 (by norm_num) (by norm_num)
  simp only at hrow hrow'
  obtain ⟨r1, r2, r3, -, -, r6, r7, r8, r9, -, -, -, -, -, -, -, -, r18⟩ := hrow
  obtain ⟨q1, q2, -⟩ := hrow'
  have r7' : roundTime C₁ Rs M 499 ≤ 1 / 203 * roundTime C₁ Rs M 500 := r7
  set T := roundTime C₁ Rs M 500 with hT
  set a := roundA M 500 with ha
  have hD1 : 1 ≤ Transmission.transD M := by
    unfold Transmission.transD; exact Real.one_le_rpow hM1 (by norm_num)
  have hDM : Transmission.transD M ≤ M := by
    unfold Transmission.transD
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one M)
  have hΛT : Real.log M ≤ T := by
    have h1 : a * T ≤ T := mul_le_of_le_one_left r1.le (r3.trans (by norm_num))
    have h2 : 0 ≤ a * T := by positivity
    linarith
  have hT1 : 1 ≤ T := hΛ.trans hΛT
  have hexpΛ : Real.exp (Real.log M) = M := Real.exp_log hM0
  have hMK : M ≤ K ^ 2 := by
    have h1 : M ≤ Cc * K * Real.log M := (div_le_iff₀ hΛ0).1 hK1
    have h2 : M ^ 2 ≤ (Cc * K * Real.log M) ^ 2 := pow_le_pow_left₀ hM0.le h1 2
    have h3 : (Cc * K * Real.log M) ^ 2 = Cc ^ 2 * Real.log M ^ 2 * K ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg K)
    nlinarith
  have hK1' : 1 ≤ K := by nlinarith
  have hMD : 0 < M ^ D₂ := Real.rpow_pos_of_pos hM0 _
  have hpow : M ^ D₂ * M ^ 2 ≤ K ^ (2 * D₂ + 4) := by
    rw [Real.rpow_add hK0, Real.rpow_mul hK0.le]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow hM0.le (by rw [Real.rpow_two]; exact hMK) (by linarith)
    · have h1 : K ^ (4 : ℝ) = (K ^ 2) ^ 2 := by
        rw [← pow_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1]
      exact pow_le_pow_left₀ hM0.le hMK 2
  have hell : Spatial.ellAt K T = K * Real.exp (T / 2) := rfl
  have he4 : Real.exp (T / 2) * M ^ 2 ≤ Real.exp (3 * T) := by
    have h1 : M ^ 2 ≤ Real.exp (2 * T) := by
      calc M ^ 2 = Real.exp (2 * Real.log M) := by
            rw [two_mul, Real.exp_add, hexpΛ]; ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (T / 2) * M ^ 2 ≤ Real.exp (T / 2) * Real.exp (2 * T) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (T / 2 + 2 * T) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hκK : κp * K ≤ M * M := by
    calc κp * K ≤ κp * (Cc * M) := mul_le_mul_of_nonneg_left hK2 hκ.le
      _ = κp * Cc * M := by ring
      _ ≤ M * M := mul_le_mul_of_nonneg_right hM4 hM0.le
  refine ⟨hM1, hK1', hT1, r2, by linarith, r8, ?_,
    Real.rpow_le_rpow_of_exponent_le hK1' (by linarith),
    (restored_poly hCc hD hH hM1 hK1' hK2 hp2 hp1 hM6).trans hpow, ?_,
    restored_exp hM0 hκ.le hT1 he4 hK2 hM4, ?_, ?_, ?_, hΛ⟩
  · exact (le_mul_of_one_le_right hMD.le (one_le_pow₀ hM1)).trans hpow
  · have hstL : 0 ≤ stL c₃ C₁ Rs M 500 := by
      unfold stL
      rw [ite_eq_right (by norm_num)]
      change 0 ≤ c₃ * roundA M 499 * roundTime C₁ Rs M 499
      exact mul_nonneg (mul_nonneg hc₃.le q2.le) q1.le
    set X := 1 + Real.log M + stL c₃ C₁ Rs M 500 + √T + T / √K with hXdef
    have hX1 : 1 ≤ X := by
      have h1 : 0 ≤ √T := Real.sqrt_nonneg _
      have h2 : 0 ≤ T / √K := div_nonneg r1.le (Real.sqrt_nonneg _)
      linarith
    have e1 : logT H₃ c₃ C₁ Rs M K 500 = H₃ * X := rfl
    have e2 : logT (max Cc H₃) c₃ C₁ Rs M K 500 = max Cc H₃ * X := rfl
    rw [e2] at r9
    have h1 : H₃ * X ≤ max Cc H₃ * X := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    have h2 : max Cc H₃ * X ≤ max Cc H₃ * X * Real.log M :=
      le_mul_of_one_le_right (by nlinarith) hΛ
    have h3 : 1 ≤ H₃ * X := one_le_mul_of_one_le_of_one_le hH hX1
    have h4 : roundRtest c₃ C₁ Rs M 500 = c₃ * a * T / 1000 := rfl
    have h5 : 0 < c₃ * a * T := mul_pos (mul_pos hc₃ r2) r1
    have h6 : c₃ * a / 100 * T = c₃ * a * T / 100 := by ring
    rw [e1, h6]
    rw [h4] at r9
    linarith
  · rw [hell]
    refine le_trans ?_ he4
    calc κp * (K * Real.exp (T / 2)) = Real.exp (T / 2) * (κp * K) := by ring
      _ ≤ Real.exp (T / 2) * (M * M) := mul_le_mul_of_nonneg_left hκK (Real.exp_pos _).le
      _ = _ := by ring
  · rw [hell]
    exact one_le_mul_of_one_le_of_one_le hK1' (Real.one_le_exp (by linarith))
  · have hD0 : 0 < Transmission.transD M := by linarith
    have haM : 1 ≤ a * M := by
      have h1 : 1 ≤ Transmission.transD M ^ (1 : ℝ) * a := by
        rw [ha]
        unfold roundA dPow
        rw [← Real.rpow_add hD0]
        exact Real.one_le_rpow hD1 (by norm_num)
      rw [Real.rpow_one] at h1
      calc (1 : ℝ) ≤ Transmission.transD M * a := h1
        _ ≤ M * a := mul_le_mul_of_nonneg_right hDM r2.le
        _ = a * M := mul_comm _ _
    have hmP : 0 ≤ mPrev M 500 := by
      unfold mPrev
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact Real.rpow_nonneg hD0.le _
    have h2 : max Cc H₃ * mPrev M 500 * a ≤ 1 := r18.trans (by norm_num)
    have h3 : H₃ * mPrev M 500 ≤ max Cc H₃ * mPrev M 500 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hmP
    have h4 : 0 ≤ max Cc H₃ * mPrev M 500 := mul_nonneg (by linarith) hmP
    have h5 := mul_le_mul_of_nonneg_left haM h4
    have h6 := mul_le_mul_of_nonneg_right h2 hM0.le
    nlinarith

/-- `1 ≤ ρK` for large `M`, at every size in the range of §34. -/
private theorem restored_side {ρ Cc : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ Cc) :
    ∀ᶠ M in atTop, ∀ K p : ℝ, TrnRange Cc M K p → 1 ≤ ρ * K := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < ρ / Cc by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M h hM K p hr
  have hM0 : 0 < M := by linarith
  have hΛ : 0 < Real.log M := by linarith [hr.1]
  rw [Real.norm_of_nonneg hΛ.le, id, Real.norm_of_nonneg hM0.le] at h
  have h1 : M ≤ Cc * K * Real.log M := (div_le_iff₀ hΛ).1 hr.2.1
  have hK : 0 < K := by
    by_contra hn
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ Cc by linarith) (neg_nonneg.2 (not_lt.1 hn))) hΛ.le]
  have h2 : Real.log M ≤ ρ * K * Real.log M := by
    calc Real.log M ≤ ρ / Cc * M := h
      _ ≤ ρ / Cc * (Cc * K * Real.log M) := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right (by linarith) hΛ

/-! ### The premises of the last transfer on the evolution -/

section Host

variable {h : TrnHost} {lo : TrnLow} {pr : CenPar} {e M : ℝ} {ω : h.Ω}

/-- The last node of leg `i` is the return `i + 1`. -/
private theorem restored_time (hok : h.OK lo pr e M) (i : ℕ) (hi : i + 1 ≤ lvJ pr M + 500) :
    (h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i) = lvT pr M (i + 1) := by
  obtain ⟨h1, h2, h3, -⟩ := hok.coh
  obtain ⟨-, -, -, hg, -⟩ := h3 i
  have hlt := h1 (Nat.lt_succ_self i)
  rw [← hok.nodes.1 (i + 1) (by omega) hi]
  unfold Run.t tN
  rw [hg, h2]
  congr 1
  simp only [Nat.succ_eq_add_one] at hlt
  omega

/-- The scales of the incoming state at the return `i + 1`. -/
private theorem restored_scale (hok : h.OK lo pr e M) (hK : 0 < h.K M) (ω : h.Ω) (i : ℕ)
    (hi : i + 1 ≤ lvJ pr M + 500) :
    (h.R.datAt ω i (h.R.ret (i + 1))).m = h.K M ∧
      (h.R.datAt ω i (h.R.ret (i + 1))).β = remVar (1 / h.K M) (lvT pr M (i + 1)) ∧
      ellOf (h.R.datAt ω i (h.R.ret (i + 1))) = Spatial.ellAt (h.K M) (lvT pr M (i + 1)) := by
  obtain ⟨-, -, h3, -⟩ := hok.coh
  obtain ⟨-, hγ, -⟩ := h3 i
  have ht := restored_time hok i hi
  have hm : (h.R.datAt ω i (h.R.ret (i + 1))).m = h.K M := by
    change 1 / (h.R.leg i).γ = _
    rw [hγ, hok.scale.2, one_div_one_div]
  have hβ : (h.R.datAt ω i (h.R.ret (i + 1))).β = remVar (1 / h.K M) (lvT pr M (i + 1)) := by
    change remVar (h.R.leg i).γ ((h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i)) = _
    rw [ht, hγ, hok.scale.2]
  refine ⟨hm, hβ, ?_⟩
  unfold ellOf RespData.h Spatial.ellAt
  rw [hm, hβ]
  set T := lvT pr M (i + 1)
  have h4 : remVar (1 / h.K M) T / h.K M = (Real.exp (-(T / 2)) / h.K M) ^ 2 := by
    have : Real.exp (-T) = Real.exp (-(T / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    unfold remVar
    rw [this]
    field_simp
  rw [h4, Real.sqrt_sq (by positivity), Real.exp_neg]
  field_simp

/-- The incoming state at the return `i + 1` with the comparisons is the state of the reference
matrix of the leg `i`. -/
private theorem restored_root (hok : h.OK lo pr e M) (hK : 0 < h.K M) (i : ℕ) {θ s : ℝ}
    {G : Spatial.CellGrid h.L}
    (hcmp : h.CmpAt lo.toLowPar θ e s G (h.R.datAt ω i (h.R.ret (i + 1)))) :
    RealSym (h.Href ω i (h.R.ret (i + 1))) ∧
      IsPositiveRoot (h.Href ω i (h.R.ret (i + 1))) 0 (h.R.datAt ω i (h.R.ret (i + 1))).β
        (h.R.datAt ω i (h.R.ret (i + 1))).ν ∧
      (h.R.datAt ω i (h.R.ret (i + 1))).G =
        (fieldPencil (h.Href ω i (h.R.ret (i + 1))) 0 (h.R.datAt ω i (h.R.ret (i + 1))).β
          (h.R.datAt ω i (h.R.ret (i + 1))).ν)⁻¹ := by
  obtain ⟨Ng, hN⟩ := hok.hyps
  obtain ⟨-, -, -, hbase, -⟩ := hN i
  have hE : (h.R.leg i).E = 0 := (hok.coh.2.2.1 i).1.trans hok.scale.1
  have hγ : 0 < (h.R.leg i).γ := by
    rw [(hok.coh.2.2.1 i).2.1, hok.scale.2]
    positivity
  have hsym : RealSym ((h.R.leg i).H0 ω) := (hbase ω).1
  refine ⟨restored_sym_ham hsym _, ?_⟩
  have hdom := uniform_entranceLow_root ((h.R.leg i).H0 ω) (h.R.leg i).E (h.R.leg i).γ
    (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2,
      (h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcmp
  obtain ⟨ν, q, hν⟩ := hdom
  have hrf := (rootField_eq' hsym hν hγ).2
  have hd : (h.R.datAt ω i (h.R.ret (i + 1))).ν = ν := hrf
  have h1 := hν.1
  rw [hE] at h1
  constructor
  · rw [hd]
    exact h1
  · have hG : (h.R.datAt ω i (h.R.ret (i + 1))).G =
        (fieldPencil (h.Href ω i (h.R.ret (i + 1))) (h.R.leg i).E
          (h.R.datAt ω i (h.R.ret (i + 1))).β (h.R.datAt ω i (h.R.ret (i + 1))).ν)⁻¹ := rfl
    rwa [hE] at hG

/-- The bounds of (34.13) [trn:logs] and of the terminal part at the last node of the leg which
ends at `t_s`. -/
private theorem restored_nodes {s : ℕ} (i : ℕ) (hi : i = lvJ pr M + s - 1)
    (hEnt : h.Ent lo pr M s ω)
    (h203 : 203 * tN h.R i ≤ (h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i)) :
    (h.Gl i (h.R.ret (i + 1) - h.R.ret i)).Comparable lo.κm lo.κp
        (ellOf (h.R.datAt ω i (h.R.ret (i + 1)))) ∧
      (h.R.datAt ω i (h.R.ret (i + 1))).J 0 ≤ lo.Kt ∧
      (h.R.datAt ω i (h.R.ret (i + 1))).J 60 ≤ lo.Kt ∧
      (h.R.datAt ω i (h.R.ret (i + 1))).J (2 * (4 * pr.k)) ≤ pr.H₂ ∧
      MatrixBounds (h.sc i) (h.R.datAt ω i (h.R.ret (i + 1)))
        ((h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i)) (h.Gl i (h.R.ret (i + 1) - h.R.ret i)) ∧
      LogCapLe (h.R.datAt ω i (h.R.ret (i + 1)))
        (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) s) := by
  subst hi
  obtain ⟨hlog, -, hnod, -⟩ := hEnt
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := hnod _ le_rfl h203
  exact ⟨c1, c2, c3, c5, c6, hlog _ le_rfl⟩

/-- The comparisons at a gap `qg` force `qg > 0`: the diagonal entries of `Q` are `βν_x² ≠ 0`. -/
private theorem restored_gap_pos (hok : h.OK lo pr e M) (hqg : lo.qg = 0) (hK : 0 < h.K M) (i : ℕ)
    {θ s : ℝ} {G : Spatial.CellGrid h.L}
    (hcmp : h.CmpAt lo.toLowPar θ e s G (h.R.datAt ω i (h.R.ret (i + 1))))
    (hβ : 0 < (h.R.datAt ω i (h.R.ret (i + 1))).β) : False := by
  obtain ⟨-, hroot, hG⟩ := restored_root hok hK i hcmp
  have h0 : θ * lo.qg = 0 := by rw [hqg, mul_zero]
  have h1 := rootCorrect_entry hcmp.1 h0.ge (0 : Site h.L) 0
  change _ ≤ θ * lo.qg at h1
  rw [h0] at h1
  have h2 : (h.R.datAt ω i (h.R.ret (i + 1))).G 0 0 = (h.R.datAt ω i (h.R.ret (i + 1))).ν 0 := by
    rw [hroot.2.1 0, hG]
  have h3 := norm_le_zero_iff.1 h1
  simp only [analyticQ, of_apply] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hβ.ne' (by exact_mod_cast h4)
  · have h5 := hroot.2.2 0
    rw [← h2, pow_eq_zero_iff two_ne_zero |>.1 h4] at h5
    simp at h5

/-- Each cell has an incoming component at the level `j` which holds every outstanding supertile
with a residual site within `e^{4T}` of the cell. -/
private theorem restored_choice (hok : h.OK lo pr e M) (j : ℕ) (hj : 2 ≤ j) {κm κp ℓ : ℝ}
    {cg : Spatial.CellGrid h.L} (hcg : cg.Comparable κm κp ℓ)
    (hgeo : 2 * Real.exp (4 * lvT pr M j) + κp * ℓ ≤ Real.exp (10 * lvT pr M j))
    {S₀ : Finset (TileIndex h.N₁ h.N₂)} (hS₀ : S₀ ∈ h.inAt pr M ω j)
    (I : Fin cg.k₁ × Fin cg.k₂) :
    ∃ S ∈ h.inAt pr M ω j, ∀ x : Site h.L, h.tile x ∈ h.outAt pr M ω (j - 1) →
      (∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * lvT pr M j)) → h.tile x ∈ S := by
  classical
  have hin : h.inAt pr M ω j = comps ((h.gdT pr M ω).act j) (h.outAt pr M ω (j - 1)) := rfl
  by_cases hex : ∃ x : Site h.L, h.tile x ∈ h.outAt pr M ω (j - 1) ∧
      ∃ u ∈ cellSet cg I, (torusDist x u : ℝ) ≤ Real.exp (4 * lvT pr M j)
  swap
  · exact ⟨S₀, hS₀, fun x h1 h2 => absurd ⟨x, h1, h2⟩ hex⟩
  obtain ⟨x, hx, u, hu, hxu⟩ := hex
  refine ⟨compOf ((h.gdT pr M ω).act j) (h.outAt pr M ω (j - 1)) (h.tile x), ?_, ?_⟩
  · rw [hin]
    exact graphs_mem_comps.2 ⟨_, hx, rfl⟩
  · rintro z hz ⟨v, hv, hzv⟩
    by_cases hxz : h.tile x = h.tile z
    · rw [← hxz]
      exact graphs_self_mem _ hx
    have hdist : (torusDist x z : ℝ) ≤ Real.exp (10 * lvT pr M j) := by
      have t1 : (torusDist x z : ℝ) ≤ torusDist x u + torusDist u z := by
        exact_mod_cast transferSquares_torusDist_triangle x u z
      have t2 : (torusDist u z : ℝ) ≤ torusDist u v + torusDist v z := by
        exact_mod_cast transferSquares_torusDist_triangle u v z
      have t3 := uniform_cell_diam cg hcg I u hu v hv
      rw [transferSquares_torusDist_comm] at hzv
      linarith
    have hadj : ((h.gdT pr M ω).act j).Adj (h.tile x) (h.tile z) :=
      Or.inl ((hok.edges.2.2 j hj _ _).2 ⟨hxz, x, z, rfl, rfl, hdist⟩)
    rw [← graphs_compOf_adj hx hz hadj]
    exact graphs_self_mem _ hz

/-- Without an incoming component nothing is outstanding after the level before. -/
private theorem restored_out_empty (J J₀ : ℕ) (hJ : J - 1 = J₀)
    (hne : h.inAt pr M ω J = ∅) : h.outAt pr M ω J₀ = ∅ := by
  subst hJ
  refine Finset.eq_empty_of_forall_notMem fun A hA => ?_
  have h1 : compOf ((h.gdT pr M ω).act J) (h.outAt pr M ω (J - 1)) A ∈ h.inAt pr M ω J :=
    graphs_mem_comps.2 ⟨A, hA, rfl⟩
  rw [hne] at h1
  exact Finset.notMem_empty _ h1

/-- The premises of the transfer of §30.3 at the round `500`, when a component is incoming, for
any comparable grid. The levels `J = H + 500` and `J₀ = H + 499` are variables. -/
private theorem restored_hyp (hok : h.OK lo pr e M) (hw : ω ∈ h.warm) {clo chi Hn An : ℝ}
    (J J₀ : ℕ) (hJ : J = lvJ pr M + 500) (hJ₀ : J₀ = lvJ pr M + 499)
    (hH₃ : 0 ≤ pr.H₃) (hK : 1 ≤ h.K M) (hM : 1 ≤ M)
    (hp1 : M ^ lo.D₂ ≤ h.K M ^ (2 * lo.D₂ + 4))
    (hp2 : h.K M ^ (2 * lo.D₂) ≤ h.K M ^ (2 * lo.D₂ + 4))
    (hp3 : (3 * M ^ lo.D₂ + h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000)) * (pr.H₃ * pVol h.L) ≤
      h.K M ^ (2 * lo.D₂ + 4))
    (hgeo : 2 * Real.exp (4 * pathJ pr.C₁ pr.Rs M) +
      lo.κp * Spatial.ellAt (h.K M) (pathJ pr.C₁ pr.Rs M) ≤
        Real.exp (10 * pathJ pr.C₁ pr.Rs M))
    (hn : 1 ≤ ⌊roundA M 500 * h.K M⌋₊)
    (hpass : h.PassAt pr M J ω)
    (hparts : ∀ S, h.Tst pr M ω J S → h.RespS lo pr M 500 ω S)
    (hcand : ∀ S, h.Tst pr M ω J S → h.TrnCand pr M ω 500 S)
    (hne : (h.inAt pr M ω J).Nonempty)
    {cg : Spatial.CellGrid h.L} {d : RespData h.L} (hd : d = h.dR ω (lvJ pr M + 500))
    {N : Matrix (Site h.L) (Site h.L) ℂ}
    (hN : N = h.Href ω (lvJ pr M + 499) (h.R.ret (lvJ pr M + 500)))
    (hsym : RealSym N) (hroot : IsPositiveRoot N 0 d.β d.ν)
    (hG : d.G = (fieldPencil N 0 d.β d.ν)⁻¹)
    (hdm : d.m = h.K M) (hdβ : d.β = remVar (1 / h.K M) (pathJ pr.C₁ pr.Rs M))
    (hell : ellOf d = Spatial.ellAt (h.K M) (pathJ pr.C₁ pr.Rs M))
    (hcg : cg.Comparable lo.κm lo.κp (ellOf d))
    (hmass : ∀ I, clo ≤ cg.cellMass d.mass I ∧
      cg.cellMass d.mass I ≤ chi)
    (hpre : PreReturn d cg (1 / 8)
      (Real.exp (pr.c₃ * roundA M 500 / 100 * pathJ pr.C₁ pr.Rs M)) Hn An (4 * pr.k)) :
    ∃ Δc Sc, TransferHypResp N 0 d cg
      ((h.rs ω).Δ (h.outAt pr M ω J₀)) Δc Sc lo.κm lo.κp clo chi pr.k
      (srcOf lo.Sl pr.Hs) (1 / 8) Hn An (pr.c₂ * roundA M 500) (pr.c₃ * roundA M 500)
      (pr.c₃ * roundA M 500 / 100) (pathJ pr.C₁ pr.Rs M) (d.m ^ (2 * lo.D₂ + 4))
      ⌊pr.H₃ * mPrev M 500⌋₊ ⌊roundA M 500 * d.m⌋₊ := by
  classical
  have hK0 : 0 < h.K M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hres := (hok.resid ω hw).1
  obtain ⟨S₀, hS₀⟩ := hne
  have htst : ∀ S ∈ h.inAt pr M ω J, h.Tst pr M ω J S := by
    intro S hS
    refine And.intro hS fun hlt => ?_
    omega
  have hJJ : J - 1 = J₀ := by omega
  have hJJ' : lvJ pr M + 500 - 1 = J₀ := by omega
  have hT : lvT pr M J = pathJ pr.C₁ pr.Rs M := by
    subst hJ
    unfold lvT
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rfl
  have hθ : lvθ pr M J = pr.c₃ * roundA M 500 := by
    subst hJ
    unfold lvθ
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have htN : tN h.R J = pathJ pr.C₁ pr.Rs M := by
    rw [hok.nodes.1 J (by omega) (by omega)]
    exact hT
  have hgeo' : 2 * Real.exp (4 * lvT pr M J) + lo.κp * ellOf d ≤
      Real.exp (10 * lvT pr M J) := by rw [hT, hell]; exact hgeo
  choose Sf hSf hSloc using fun I =>
    restored_choice (ω := ω) hok J (by omega) hcg hgeo' hS₀ I
  have hsub : ∀ I, Sf I ⊆ h.outAt pr M ω J₀ := fun I => by
    subst hJJ
    exact graphs_subset (hSf I)
  have hβ' : d.β = Real.exp (-pathJ pr.C₁ pr.Rs M) / d.m := by
    rw [hdm, hdβ]
    unfold remVar
    ring
  have hvol : 1 ≤ pVol h.L := hok.range.1.2.2.2.1
  refine ⟨fun I => (h.rs ω).Δ (Sf I), fun I => (h.rs ω).supp (Sf I), hsym, hroot, hG,
    by rw [hdm]; exact hK0, hβ', hcg, hmass, hpre, restored_sym hres _, ?_, ?_,
    fun I => ⟨⟨fun x z hx => ?_, restored_sym hres _, ‖(h.rs ω).Δ (Sf I)‖, norm_nonneg _,
      restored_op_norm _, ?_⟩, ?_, ?_⟩, fun I x z hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [hdm, hN]
    exact restored_hop_ham (by positivity) hp2 (hok.hop (lvJ pr M + 499) ω) _
  · rw [hdm]
    exact restored_hop hres hM0 _ hp1
  · exact restored_supp hres _ hx
  · -- the size of the patch
    rw [hdm]
    refine (restored_size hres hM0 hK0.le (Sf I)).trans (le_trans ?_ hp3)
    obtain ⟨-, -, -, w1, w2, -, -, -, -⟩ := hcand _ (htst _ (hSf I))
    have hp0 : 0 ≤ pr.H₃ * pVol h.L := mul_nonneg hH₃ (by linarith)
    have hD1 : 1 ≤ Transmission.transD M := by
      unfold Transmission.transD; exact Real.one_le_rpow hM (by norm_num)
    have w3 : ((Sf I).card : ℝ) ≤ pr.H₃ * pVol h.L := by
      refine w2.trans (mul_le_mul_of_nonneg_left ?_ hH₃)
      exact mul_le_of_le_one_right (by linarith)
        (Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num))
    have hP : 0 ≤ M ^ lo.D₂ := Real.rpow_nonneg hM0 _
    have hc : 0 ≤ h.K M ^ (0.02 : ℝ) * dPow M (1 / 320000) :=
      mul_nonneg (Real.rpow_nonneg hK0.le _) (Real.rpow_nonneg (Real.rpow_nonneg hM0 _) _)
    have k1 := mul_le_mul_of_nonneg_left w3 hP
    have k2 := mul_le_mul_of_nonneg_left w1 (add_nonneg (mul_nonneg zero_le_two hP) hc)
    linarith
  · rw [hdm]
    exact restored_hop hres hM0 _ hp1
  · -- the pieces
    obtain ⟨-, -, -, -, -, -, -, -, w9⟩ := hcand _ (htst _ (hSf I))
    rw [hJJ'] at w9
    obtain ⟨Sp, p1, p2, p3⟩ := restored_pieces hres ((h.gdT pr M ω).act J₀) (Sf I)
      (m := ⌊pr.H₃ * mPrev M 500⌋₊) (Nat.le_floor w9)
    refine ⟨Sp, p1, p2, fun c => ?_⟩
    rcases p3 c with h1 | ⟨Q, hQ, h1⟩
    · rw [h1, hdm]
      exact singLe_of_card _ _ (by rw [Finset.card_empty]; omega) (Real.exp_pos _).le
    · rw [h1, hdm, hd]
      exact (hparts _ (htst _ (hSf I))).2 Q (by rw [hJJ']; exact hQ)
  · refine restored_local hres (hsub I) (fun _ h2 => hSloc I x (by rw [hJJ]; exact h2)
      (by rw [hT]; exact hx)) z
  · -- the sources
    intro i ξ hξ
    have hs := (hparts _ (htst _ (hSf (cg.cell x)))).1 x i
    rw [hd]
    obtain ⟨h1, h2⟩ := hs ξ (restored_src hres _ x hξ)
    exact ⟨h1, fun j hj hj' ζ hζ => h2 j hj hj' ζ (restored_src hres _ x hζ)⟩
  · have h1 := hpass _ (htst _ (hSf (cg.cell x))) x
    rw [hθ, htN] at h1
    rw [hd]
    subst hJ
    exact h1

end Host

/-! ### The data of the native matrix at `t_500` -/

set_option maxHeartbeats 800000 in
-- The assembly elaborates many facts about one state with long instantiated types.
/-- The data after the last round in the order of the constants, for low data `lo` with the guard
`g H₂`. The ceiling `C_ent` is compared with constants `C_j` that depend only on the constants of
the grids, of the empirical error and of the root. -/
private theorem restored_all (hE : TransferRootStmt) {κm κp ρ₀ Cm : ℝ} (hκ0 : 0 < κm)
    (hκ4 : κm ≤ 1 / 4) (hκp : 4 ≤ κp) (hρ0 : 0 < ρ₀) (hρ16 : ρ₀ ≤ 1 / 16) :
    ∃ Cj : ℕ → ℝ, ∀ (lo : TrnLow) (g : ℝ → GuardPar), lo.κm = κm → lo.κp = κp → lo.ρ₀ = ρ₀ →
      lo.Cm = Cm → (∀ H, (g H).q = 1 / 8) → 0 ≤ lo.qg → lo.qg < 1 → 0 < lo.b → 0 < lo.B →
      10 ≤ lo.D₂ → 1 ≤ lo.Cq → 1 ≤ lo.Kt → 1 ≤ lo.Sl → 2 * lo.Kt ≤ lo.Cent →
      4 * (Cj 0 * (1 + lo.Sl) ^ (2 * 0 + 6) + 1) ^ 4 ≤ lo.Cent →
      4 * (Cj 30 * (1 + lo.Sl) ^ (2 * 30 + 6) + 1) ^ 4 ≤ lo.Cent →
      InOrder fun pr e M => ∀ h : TrnHost,
        h.OK { lo with toLowPar := { lo.toLowPar with gp := g pr.H₂ } } pr e M →
        ∀ ω ∈ h.Good { lo with toLowPar := { lo.toLowPar with gp := g pr.H₂ } } pr e M,
        ctNative h.Y h.u (h.v ω (h.R.ret (lvJ pr M + 500))) =
          h.Href ω (lvJ pr M + 499) (h.R.ret (lvJ pr M + 500)) +
            (h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499)) →
        SharpData (ctNative h.Y h.u (h.v ω (h.R.ret (lvJ pr M + 500)))) (h.Y / h.mass M)
          (pathJ pr.C₁ pr.Rs M) lo.qg lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms
          (h.cg (lvJ pr M + 500)) pr.k pr.H₃ := by
  have hT := trn_roundTransfer hE
  obtain ⟨clo₀, hclo₀⟩ : ∃ c : ℝ, c = (1 - 1 / 4) ^ 2 * ρ₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨chi₀, hchi₀⟩ : ∃ c : ℝ, c = max clo₀ ((Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2) := ⟨_, rfl⟩
  have hc₀ : 0 < clo₀ ∧ clo₀ ≤ chi₀ :=
    ⟨by rw [hclo₀]; positivity, by rw [hchi₀]; exact le_max_left _ _⟩
  obtain ⟨Cj, -, hTl⟩ := hT κm κp clo₀ chi₀ ⟨hκ0, by linarith⟩ hc₀
  refine ⟨Cj, fun lo g e1 e2 e3 e4 hgq hqg0 hqg1 hb0 hB0 hD₂ hCq hkt hsl hckt hc0 hc30 => ?_⟩
  subst e1 e2 e3 e4
  obtain ⟨clo, hclo⟩ : ∃ c : ℝ, c = 4 * lo.b := ⟨_, rfl⟩
  obtain ⟨chi, hchi⟩ : ∃ c : ℝ, c = max clo ((lo.Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2) := ⟨_, rfl⟩
  have hc : 0 < clo ∧ clo ≤ chi :=
    ⟨by rw [hclo]; positivity, by rw [hchi]; exact le_max_left _ _⟩
  obtain ⟨Dj, -, hT⟩ := hT lo.κm lo.κp clo chi ⟨hκ0, by linarith⟩ hc
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  refine Eventually.of_forall fun H₁ => Eventually.of_forall fun τ =>
    Eventually.of_forall fun α => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  filter_upwards [eventually_ge_atTop lo.Sl] with Hs hHs
  obtain ⟨A, hA, hregrid⟩ := restored_regrid (4 * k) H₂ lo.κm lo.κp (max chi 1) hκ0 (by linarith)
    hH₂ (le_max_right _ _)
  obtain ⟨Ak, C, hAk, hC, hT⟩ := hT k (srcOf lo.Sl Hs) (by omega) (srcOf_mono hHs)
    (srcOf_one hsl hHs) lo.ρ₀ (1 / 8) (lo.Kt + H₂) (2 * lo.D₂ + 4) 1 1 A hρ0 (by norm_num)
    (by norm_num) (by linarith) (by linarith) one_pos le_rfl one_pos hA
  obtain ⟨Al, Cl, -, -, hTl⟩ := hTl k (srcOf lo.Sl Hs) (by omega) (srcOf_mono hHs)
    (srcOf_one hsl hHs) lo.ρ₀ (1 / 8) (lo.Kt + H₂) (2 * lo.D₂ + 4) 1 1 A hρ0 (by norm_num)
    (by norm_num) (by linarith) (by linarith) one_pos le_rfl one_pos hA
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Rs hRs
  filter_upwards [self_mem_nhdsWithin] with c₂ (hc₂ : 0 < c₂)
  filter_upwards [Ioc_mem_nhdsGT (div_pos hc₂ (by norm_num : (0 : ℝ) < 200))] with c₃ hc₃
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop Ak,
    eventually_ge_atTop (4 * (Dj k * (1 + srcOf lo.Sl Hs k) ^ (2 * k + 6) + 1) ^ 4)]
    with H₃ hH₃ hAk₃ hD₃ e he
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with cv hcv
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  have hrows := restored_rows (Cc := lo.Cq + 1) (D₂ := lo.D₂) (H₃ := H₃) (c₃ := c₃) (C₁ := C₁)
    (Rs := Rs) (κp := lo.κp) (by linarith) hD₂ hH₃ hc₃.1 hC₁ hRs (by linarith)
  rcases hqg0.eq_or_lt with hqg | hqg
  · filter_upwards [hrows] with M hM h hok ω hω _
    exfalso
    obtain ⟨-, hK1, -⟩ := hM _ _ hok.range.1
    have hK0 : 0 < h.K M := by linarith
    obtain ⟨-, hprev⟩ := hω
    obtain ⟨⟨-, -, hcmp⟩, -⟩ := hprev 500 (by norm_num) (by norm_num)
    obtain ⟨d, hdd⟩ : ∃ d, d = h.R.datAt ω (lvJ ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv,
        AF, N0⟩ M + 499) (h.R.ret (lvJ ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv,
        AF, N0⟩ M + 499 + 1)) := ⟨_, rfl⟩
    have hd' : h.dR ω (lvJ ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ M + 500) =
        d := by rw [hdd]; rfl
    rw [hd', hdd] at hcmp
    refine restored_gap_pos hok hqg.symm hK0 _ hcmp ?_
    rw [(restored_scale hok hK0 ω _ (by omega)).2.1]
    unfold remVar
    positivity
  obtain ⟨s, hs, hsharp⟩ := restored_sharp clo lo.qg e lo.b lo.B C hc.1 hqg he hb0 hB0 hC
  have hCc : 1 ≤ max (lo.Cq + 1) H₃ := hH₃.trans (le_max_right _ _)
  filter_upwards [hrows, hT c₂ c₃ (max (lo.Cq + 1) H₃) C₁ Rs hc₂ hc₃.1 hc₃.2 hCc hC₁ hRs,
    hTl c₂ c₃ (max (lo.Cq + 1) H₃) C₁ Rs hc₂ hc₃.1 hc₃.2 hCc hC₁ hRs,
    restored_side hρ0 (show 1 ≤ lo.Cq + 1 by linarith),
    trn_transfer_rows k 1 s 1 c₂ c₃ (max (lo.Cq + 1) H₃) C₁ Rs hC₁ hRs le_rfl hs hc₂ hc₃.1 hc₃.2
      hCc] with M hM hTM hTlM hside hrM h hok ω hω hN
  set pr : CenPar := ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ with hpr
  set lw : TrnLow := { lo with toLowPar := { lo.toLowPar with gp := g pr.H₂ } } with hlw
  have hrange : TrnRange (lo.Cq + 1) M (h.K M) (pVol h.L) := hok.range.1
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, -⟩ := hM _ _ hrange
  have hK0 : 0 < h.K M := by linarith
  have hω' := hω
  obtain ⟨⟨hw, -, -, -, hpg⟩, hprev⟩ := hω'
  obtain ⟨⟨-, hU, hcmp⟩, ⟨hEnt, hparts⟩, hpass⟩ := hprev 500 (by norm_num) (by norm_num)
  have hcand := hpg 500 (Finset.mem_Icc.2 ⟨by norm_num, le_rfl⟩)
    fun s' h1 h2 => (hprev s' h1 (by omega)).2.2
  obtain ⟨d, hd⟩ : ∃ d, d = h.dR ω (lvJ pr M + 500) := ⟨_, rfl⟩
  have hdd : d = h.R.datAt ω (lvJ pr M + 499) (h.R.ret (lvJ pr M + 499 + 1)) := hd.trans rfl
  have hlvT : lvT pr M (lvJ pr M + 499 + 1) = pathJ pr.C₁ pr.Rs M := by
    unfold lvT
    rw [ite_eq_right (by omega), show lvJ pr M + 499 + 1 - lvJ pr M = 500 by omega]
    rfl
  have hlv499 : lvT pr M (lvJ pr M + 499) = roundTime pr.C₁ pr.Rs M 499 := by
    unfold lvT
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  obtain ⟨hdm, hdβ, hell⟩ := restored_scale hok hK0 ω (lvJ pr M + 499) (by omega)
  rw [hlvT, ← hdd] at hdβ hell
  rw [← hdd] at hdm
  have hcmp' : h.CmpAt lw.toLowPar (1 / 2) e (pathJ pr.C₁ pr.Rs M)
      (h.cg (lvJ pr M + 500)) d := by rw [hd]; exact hcmp
  have hU' : UnifGood d (h.cg (lvJ pr M + 500)) 0 (fun _ => 0) pr.α (pathJ pr.C₁ pr.Rs M)
      lw.gp.q pr.H₃ pr.H₃ (4 * pr.k) (pr.k + 10) (fun _ => pr.H₃) h.ms lo.ρ₀
      (1 / 4) := by rw [hd]; exact hU
  have hcmp2 := hcmp'
  obtain ⟨-, a2, ⟨a3, him, -⟩, a6, a7, -⟩ := hcmp2
  obtain ⟨-, ⟨hQ, -, hJJ, hcw⟩, hemp, -⟩ := hU'
  have h203 : 203 * tN h.R (lvJ pr M + 499) ≤ (h.R.leg (lvJ pr M + 499)).t
      (h.R.ret (lvJ pr M + 499 + 1) - h.R.ret (lvJ pr M + 499)) := by
    rw [restored_time hok (lvJ pr M + 499) (by omega), hlvT,
      hok.nodes.1 (lvJ pr M + 499) (by omega) (by omega), hlv499]
    exact m5
  obtain ⟨hGl, hJ0, hJ60, hJ8, hMB, hlog⟩ :=
    restored_nodes (s := 500) (lvJ pr M + 499) (by omega) hEnt h203
  rw [← hdd] at hGl hJ0 hJ60 hJ8 hMB hlog
  have hJ0' : d.J 0 ≤ lo.Kt := hJ0
  have hJ60' : d.J 60 ≤ lo.Kt := hJ60
  have hh : 0 < d.h := by
    unfold RespData.h
    rw [hdβ, hdm]
    unfold remVar
    positivity
  have hc' : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (a2 a).1 2)
  have hm0 : 0 < d.m := by rw [hdm]; exact hK0
  have hℓ1 : 1 ≤ ellOf d := by rw [hell]; exact m13
  have hupper : ∀ (G : Spatial.CellGrid h.L), G.Comparable lo.κm lo.κp (ellOf d) → ∀ I,
      ∑ a ∈ cellSet G I, d.mass a ≤ (lo.Cm + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2 := fun G hG I =>
    restored_mass_le d G hh (by linarith) (show lo.ρ₀ ≤ lo.κp by linarith) hℓ1 hG hemp
      (by norm_num) a3 I
  have hL : lo.κp * ellOf d < h.L := by
    have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    have h1 : pVol h.L = 1 + 2 * Real.log h.L := by
      unfold pVol
      rw [Real.log_pow]
      push_cast
      ring
    have h2 := hok.vol.2
    rw [h1] at h2
    have h3 : 3 * roundTime pr.C₁ pr.Rs M 500 < Real.log h.L := by
      have : roundTime pr.C₁ pr.Rs M 500 ≤ lastTime M := m6
      have : 1 ≤ roundTime pr.C₁ pr.Rs M 500 := m3
      linarith
    rw [hell]
    exact lt_of_le_of_lt m12 ((Real.lt_log_iff_exp_lt hL0).1 h3)
  have hlower : ∀ I, clo ≤ ∑ a ∈ cellSet (h.cg (lvJ pr M + 500)) I, d.mass a := fun I => by
    obtain ⟨J, hadj⟩ := restored_adj (h.cg (lvJ pr M + 500)) a6 hL I
    have h1 := restored_mass_ge d (h.cg (lvJ pr M + 500)) (b := lo.b / (1 / 2)) (by positivity)
      hm0 hc' (fun f => (a7 f).1) hadj
    rw [hclo]
    linarith [show lo.b / (1 / 2) = 2 * lo.b by ring]
  have hmass : ∀ I, clo ≤ (h.cg (lvJ pr M + 500)).cellMass d.mass I ∧
      (h.cg (lvJ pr M + 500)).cellMass d.mass I ≤ chi := fun I => by
    have e1 : (h.cg (lvJ pr M + 500)).cellMass d.mass I =
        ∑ a ∈ cellSet (h.cg (lvJ pr M + 500)) I, d.mass a := by
      unfold Spatial.CellGrid.cellMass cellSet
      rw [Finset.sum_filter]
    rw [e1]
    exact ⟨hlower I, (hupper _ a6 I).trans (by rw [hchi]; exact le_max_right _ _)⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = h.Href ω (lvJ pr M + 499) (h.R.ret (lvJ pr M + 500)) := ⟨_, rfl⟩
  have hroot3 := restored_root (ω := ω) hok hK0 (lvJ pr M + 499) (θ := 1 / 2)
    (s := pathJ pr.C₁ pr.Rs M) (G := h.cg (lvJ pr M + 500)) (by rw [← hdd]; exact hcmp')
  rw [← hdd] at hroot3
  have hroot4 : RealSym N ∧ IsPositiveRoot N 0 d.β d.ν ∧
      d.G = (fieldPencil N 0 d.β d.ν)⁻¹ := by rw [hNdef]; exact hroot3
  obtain ⟨hsym, hroot, hG⟩ := hroot4
  have hres := (hok.resid ω hw).1
  have hsymN := restored_sym_add hsym (restored_sym hres (h.outAt pr M ω (lvJ pr M + 499)))
  have hYK : h.Y / h.mass M = 1 / h.K M := by unfold CenHost.K; rw [one_div_div]
  rw [hYK, hN, ← hNdef]
  have hq1 : lw.qg < 1 := by change lo.qg < 1; linarith
  have hc1 : 1 ≤ lw.Cent := by change 1 ≤ lo.Cent; linarith
  have hkc : lo.Kt ≤ lo.Cent := by linarith
  rcases (h.inAt pr M ω (lvJ pr M + 500)).eq_empty_or_nonempty with hne | hne
  · have h0 : h.outAt pr M ω (lvJ pr M + 499) = ∅ :=
      restored_out_empty (lvJ pr M + 500) (lvJ pr M + 499) (by omega) hne
    have hΔ : (h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499)) = 0 := by
      rw [h0]; exact Finset.sum_empty
    rw [hΔ, add_zero]
    exact restored_data hsym hK0 hdm hdβ hG hroot hqg.le hq1
      (restored_same hh hqg.le he hb0 hB0 hcmp' (hJ0'.trans hkc)
        (hJ60'.trans hkc)
        hJJ hcw)
  · have hmP : 0 ≤ mPrev M 500 := by
      unfold mPrev
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      exact Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _
    have hmle : ((⌊pr.H₃ * mPrev M 500⌋₊ : ℕ) : ℝ) ≤ pr.H₃ * mPrev M 500 :=
      Nat.floor_le (mul_nonneg (show 0 ≤ H₃ by linarith) hmP)
    have a4 : ((⌊pr.H₃ * mPrev M 500⌋₊ : ℕ) : ℝ) ≤ max (lo.Cq + 1) H₃ * mPrev M 500 :=
      hmle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hmP)
    have a5 : ((⌊pr.H₃ * mPrev M 500⌋₊ : ℕ) : ℝ) ≤ M ^ 2 := by
      exact hmle.trans (m14.trans (le_self_pow₀ m1 two_ne_zero))
    have hrange' : TrnRange (max (lo.Cq + 1) H₃) M (h.K M) (pVol h.L) :=
      restored_range hrange (le_max_left _ _) hK0.le (by linarith)
    obtain ⟨-, -, -, h4, h5, -, -, -, h9⟩ :=
      hrM _ _ 500 ⌊pr.H₃ * mPrev M 500⌋₊ hrange' (by norm_num) le_rfl a4 a5
    have hZ : ∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤
        Real.exp (pr.c₃ * roundA M 500 / 100 * pathJ pr.C₁ pr.Rs M) := fun x x' z => by
      have h1 := hlog x x' z
      have h2 := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
      have h3 := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
      refine (add_le_add h2 h3).trans (le_trans ?_ (Real.exp_le_exp.2 m10))
      rw [Real.exp_add]
      have := Real.exp_one_gt_d9
      nlinarith [Real.exp_pos (logT pr.H₃ pr.c₃ pr.C₁ pr.Rs M (h.K M) 500)]
    have hMB' : MatrixBounds (refSched (4 * k) (1 / H₂) H₂) d
        ((h.R.leg (lvJ pr M + 499)).t
          (h.R.ret (lvJ pr M + 499 + 1) - h.R.ret (lvJ pr M + 499)))
        (h.Gl (lvJ pr M + 499)
          (h.R.ret (lvJ pr M + 499 + 1) - h.R.ret (lvJ pr M + 499))) := by
      rw [hok.sched.1] at hMB
      exact hMB
    have hpre : ∀ G : Spatial.CellGrid h.L, G.Comparable lo.κm lo.κp (ellOf d) →
        PreReturn d G (1 / 8) (Real.exp (pr.c₃ * roundA M 500 / 100 * pathJ pr.C₁ pr.Rs M))
          (lo.Kt + H₂) A (4 * pr.k) := by
      intro G hG
      refine ⟨?_, hZ, ?_, ?_⟩
      · have : lw.gp.q = 1 / 8 := hgq _
        rw [← this]; exact hQ
      · have : d.J (2 * (4 * pr.k)) ≤ H₂ := hJ8
        linarith
      · exact hregrid h.L d _ _ _ hh hc' hGl hG hMB' fun U =>
          (hupper _ hGl U).trans (le_trans (by rw [hchi]; exact le_max_right _ _)
            (le_max_left _ _))
    obtain ⟨Δc, Sc, hyp⟩ := restored_hyp (lo := lw) (pr := pr) (e := e) (M := M)
      (ω := ω) hok hw (clo := clo) (chi := chi) (Hn := lo.Kt + H₂) (An := A)
      (lvJ pr M + 500) (lvJ pr M + 499) rfl rfl
      (show 0 ≤ H₃ by linarith) m2 m1 m7 m8 m9 m11 h5 hpass
      (fun S hS => (hparts S hS).2.1) hcand hne hd hNdef hsym hroot hG hdm hdβ hell a6 hmass
      (hpre _ a6)
    have b1 : TrnRange (max (lo.Cq + 1) H₃) M d.m (pVol h.L) := by rw [hdm]; exact hrange'
    have b2 : pVol h.L ≤ 1 * d.m := by
      rw [hdm]
      exact hok.vol.1.trans (mul_le_mul_of_nonneg_right hcv.2 hK0.le)
    have b3 : roundTime pr.C₁ pr.Rs M 500 ≤ pVol h.L / 100 := by
      have h1 : roundTime pr.C₁ pr.Rs M 500 ≤ lastTime M := m6
      have h2 := hok.vol.2
      linarith
    have hcells := (hok.cells (lvJ pr M + 500)).2
    obtain ⟨⟨ν', hν', -⟩, hconcl⟩ := hTM 500 (by norm_num) le_rfl h.L _ _ 0 d
      (h.cg (lvJ pr M + 500)) Δc Sc _ b1 b2 b3 a4 a5 hyp hcells.1 hcells.2
    have hT' := hconcl ν' hν'
    -- the low moments, from the transfer on a grid whose cells hold a square of side `ρ₀ℓ`
    obtain ⟨G, hGdef⟩ : ∃ G, G = gridOf h.L (ellOf d) := ⟨_, rfl⟩
    have hG1 : G.Comparable (1 / 4) lo.κp (ellOf d) := by
      rw [hGdef]; exact (gridOf_ok h.L hℓ1 le_rfl hκp).1
    obtain ⟨hG2, hGx, hGy⟩ := gridOf_ok h.L hℓ1 hκ4 hκp
    rw [← hGdef] at hG2 hGx hGy
    have hρℓ : 1 ≤ lo.ρ₀ * ellOf d := by
      refine (hside _ _ hrange).trans (mul_le_mul_of_nonneg_left ?_ hρ0.le)
      rw [hell]
      exact le_mul_of_one_le_right hK0.le (Real.one_le_exp (div_nonneg
        (zero_le_one.trans (show 1 ≤ roundTime pr.C₁ pr.Rs M 500 from m3)) zero_le_two))
    have hmassG : ∀ I, clo₀ ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ chi₀ := fun I => by
      have h1 := uniform_cellMass_bounds d h.ms lo.ρ₀ (1 / 4) 1 lo.Cm (1 / 4) lo.κp G hh hρ0
        (by linarith) (by linarith) (by linarith) hρℓ (by nlinarith) hG1 hemp (by norm_num) him
        (by norm_num) a3 I
      exact ⟨hclo₀.trans_le h1.1, h1.2.trans (by rw [hchi₀]; exact le_max_right _ _)⟩
    obtain ⟨Δl, Sl, hypl⟩ := restored_hyp (lo := lw) (pr := pr) (e := e) (M := M)
      (ω := ω) hok hw (clo := clo₀) (chi := chi₀) (Hn := lo.Kt + H₂) (An := A)
      (lvJ pr M + 500) (lvJ pr M + 499) rfl rfl
      (show 0 ≤ H₃ by linarith) m2 m1 m7 m8 m9 m11 h5 hpass
      (fun S hS => (hparts S hS).2.1) hcand hne hd hNdef hsym hroot hG hdm hdβ hell hG2 hmassG
      (hpre G hG2)
    have hTl' := (hTlM 500 (by norm_num) le_rfl h.L _ _ 0 d G Δl Sl _ b1 b2 b3 a4 a5 hypl
      hGx hGy).2 ν' hν'
    have hJr : ∀ j ≤ pr.k, (restored N ((h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499))) 0 d ν').J
        (2 * j) ≤ 4 * (Cj j * (1 + srcOf lo.Sl Hs j) ^ (2 * j + 6) + 1) ^ 4 := by
      obtain ⟨-, -, -, -, -, -, -, -, h9', -⟩ := hTl'
      exact h9'
    have j0 : (restored N ((h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499))) 0 d ν').J 0 ≤ lo.Cent := by
      have h1 := hJr 0 (Nat.zero_le _)
      have h2 : srcOf lo.Sl Hs 0 = lo.Sl := by simp [srcOf]
      rw [mul_zero, h2] at h1
      exact h1.trans hc0
    have j60 : (restored N ((h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499))) 0 d ν').J 60 ≤
        lo.Cent := by
      have h1 := hJr 30 (show 30 ≤ k by omega)
      have h2 : srcOf lo.Sl Hs 30 = lo.Sl := by simp [srcOf]
      rw [show 2 * 30 = 60 by norm_num, h2] at h1
      rw [show 2 * 30 + 6 = 66 by norm_num] at hc30
      rw [show 60 + 6 = 66 by norm_num] at h1
      exact h1.trans hc30
    have hdβ0 : 0 < d.β := by rw [hdβ]; unfold remVar; positivity
    have h7τ : 7 * (pr.c₃ * roundA M 500) ≤ 1 := by
      have h1 := h4.trans (min_le_right _ _)
      have h2 : (1 : ℝ) / (1000 * ((k : ℝ) + 15)) ≤ 1 / 7 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      have h3 : pr.c₃ * roundA M 500 ≤ 1 / 7 := le_trans h1 h2
      linarith
    have hT0 : 0 ≤ pathJ pr.C₁ pr.Rs M := by
      have : 1 ≤ roundTime pr.C₁ pr.Rs M 500 := m3
      exact zero_le_one.trans this
    refine restored_data (ds := restored N ((h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499))) 0 d ν')
      hsymN hK0 hdm hdβ rfl hν' hqg.le hq1 ?_
    exact hsharp h.L (h.cg (lvJ pr M + 500)) d _ _ _ _ _ _ _ pr.k _ _ _ _ Ak 1 pr.H₃ _ _ rfl rfl
      hm0 hdβ0 hν'.2.2 (div_nonneg (by positivity) hm0.le) (by rw [hdm]; exact h9) hcmp'
      (fun I => (hmass I).1) hT' h7τ hc1 hT0 j0 j60 hD₃ hAk₃

/-- After the last round the restored matrix is the native matrix at `t_N`, and it has the data
(34.1) [trn:prepared]. -/
theorem trn_restored' (lo : TrnLow) (hlo : lo.OK)
    (hE : TransferRootStmt) : ForTrn' lo fun lo pr e M h =>
    ∀ ω ∈ h.Good lo pr e M,
      SharpData (ctNative h.Y h.u (h.v ω (h.R.ret (lvJ pr M + 500)))) (h.Y / h.mass M)
        (pathJ pr.C₁ pr.Rs M) lo.qg lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms
        (h.cg (lvJ pr M + 500)) pr.k pr.H₃ := by
  have hnat := trn_native_id' lo hlo
  have hlo' := hlo
  obtain ⟨⟨hq, -, -, hκ0, hκ4, hκp, hρ0, hρ16, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩,
    -⟩ := hlo'
  obtain ⟨Cj, hall⟩ := restored_all (Cm := lo.Cm) hE hκ0 hκ4 hκp hρ0 hρ16
  suffices main : ForTrn' lo fun lo pr e M h => ∀ ω ∈ h.Good lo pr e M,
      ctNative h.Y h.u (h.v ω (h.R.ret (lvJ pr M + 500))) =
        h.Href ω (lvJ pr M + 499) (h.R.ret (lvJ pr M + 500)) +
          (h.rs ω).Δ (h.outAt pr M ω (lvJ pr M + 499)) →
      SharpData (ctNative h.Y h.u (h.v ω (h.R.ret (lvJ pr M + 500)))) (h.Y / h.mass M)
        (pathJ pr.C₁ pr.Rs M) lo.qg lo.Cent lo.Cm lo.ρ₀ e lo.b lo.B lo.κm lo.κp h.ms
        (h.cg (lvJ pr M + 500)) pr.k pr.H₃ by
    refine (hnat.and main).mono fun lo pr e M h H ω hω => H.2 ω hω ?_
    have hω' := hω
    obtain ⟨⟨hw, hu, -⟩, hprev⟩ := hω'
    exact H.1.2 ω ⟨hw, hu.1⟩ (lvJ pr M + 500) (by omega) le_rfl
      (hprev 500 (by norm_num) (by norm_num)).1.1
  refine run_of_out hlo ?_
  unfold InLow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kt hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with sl hsl
  filter_upwards [eventually_ge_atTop (2 * kt),
    eventually_ge_atTop (4 * (Cj 0 * (1 + sl) ^ (2 * 0 + 6) + 1) ^ 4),
    eventually_ge_atTop (4 * (Cj 30 * (1 + sl) ^ (2 * 30 + 6) + 1) ^ 4)] with c hckt hc0 hc30
  refine Eventually.of_forall fun cx => ?_
  have hc : 0 < c := by linarith
  exact hall (lo.out kt sl c cx 1) (fun H => ⟨lo.gp.q, c, H, kt, c⟩) rfl rfl rfl rfl (fun _ => hq)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num) (one_div_pos.2 hc) hc hD₂
    hCq hkt hsl hckt hc0 hc30

end Anderson2D.Trans
