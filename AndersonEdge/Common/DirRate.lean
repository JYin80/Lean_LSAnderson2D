module

public import AndersonEdge.Common.State
public import AndersonEdge.Native.Scale
public import Anderson2D.WarmEnd.Defs
public import Anderson2D.Return.PathDet
public import Anderson2D.WarmEnd.Step

/-!
# The rates of one direction on the physical path

§25.4 [sub:common-path-4]: for a real source `a`, `D_a = aᵗ(Im G)a = ‖RGa‖²` is `Rq` and
`B_a² = ‖RGa‖⁴_{4,c}` is `Fq`; their drifts and brackets, and one step of the grid.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Return
open Anderson2D.RLists Anderson2D.Stage

noncomputable section

namespace AndersonEdge

section Rates

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds -/

/-- An operator bound below one for `Q` gives `1 − Q` invertible with `‖(1 − Q)⁻¹‖ ≤ (1 − q)⁻¹`. -/
private theorem dirRate_neumann {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (h : OpNormLe Q q) : IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ (1 / (1 - q)) := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have key : ∀ v : Site l → ℂ,
      ∑ a, ‖v a‖ ^ 2 ≤ (1 / (1 - q)) ^ 2 * ∑ a, ‖((1 - Q) *ᵥ v) a‖ ^ 2 := by
    intro v
    set x : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 v with hx
    set y : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 ((1 - Q) *ᵥ v) with hy
    set z : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (Q *ᵥ v) with hz
    have hxe : ‖x‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    have hye : ‖y‖ ^ 2 = ∑ a, ‖((1 - Q) *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq y
    have hze : ‖z‖ ^ 2 = ∑ a, ‖(Q *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq z
    have hsum : x = y + z := by
      rw [hx, hy, hz, ← WithLp.toLp_add, sub_mulVec, one_mulVec, sub_add_cancel]
    have h1 : ‖z‖ ≤ q * ‖x‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hq.1 (norm_nonneg _))
      rw [mul_pow, hxe, hze]
      exact h v
    have h2 : ‖x‖ ≤ 1 / (1 - q) * ‖y‖ := by
      have h3 := norm_add_le y z
      rw [← hsum] at h3
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1q]
      nlinarith
    rw [← hxe, ← hye, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := key v
    simp only [hv, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero] at h1
    refine hv0 (funext fun a => ?_)
    have h2 : ‖v a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1
        (le_antisymm h1 (Finset.sum_nonneg fun b _ => sq_nonneg _)) a (Finset.mem_univ a)
    simpa using h2
  refine ⟨hdet, fun b => ?_⟩
  have h1 := key ((1 - Q)⁻¹ *ᵥ b)
  rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1

/-- The operator bound of a sum. -/
private theorem dirRate_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  intro v
  set x : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 v with hx
  set y : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (M *ᵥ v) with hy
  set z : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (N *ᵥ v) with hz
  have hxe : ‖x‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := EuclideanSpace.norm_sq_eq x
  have hye : ‖y‖ ^ 2 = ∑ a, ‖(M *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq y
  have hze : ‖z‖ ^ 2 = ∑ a, ‖(N *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq z
  have hsum : WithLp.toLp 2 ((M + N) *ᵥ v) = y + z := by
    rw [hy, hz, ← WithLp.toLp_add, add_mulVec]
  have h1 : ‖y‖ ≤ s * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hs (norm_nonneg _))
    rw [mul_pow, hxe, hye]
    exact hM v
  have h2 : ‖z‖ ≤ t * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ht (norm_nonneg _))
    rw [mul_pow, hxe, hze]
    exact hN v
  have h3 : ‖WithLp.toLp 2 ((M + N) *ᵥ v)‖ ≤ (s + t) * ‖x‖ := by
    rw [hsum, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow, hxe, EuclideanSpace.norm_sq_eq] at h4
  exact h4

/-- The operator bound of a diagonal matrix. -/
private theorem dirRate_diagonal {v : Site l → ℂ} {s : ℝ} (hv : ∀ a, ‖v a‖ ≤ s) :
    OpNormLe (diagonal v) s := by
  intro z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

/-- A contraction `T` in the weighted square norm and `v = g + Tv` give
`(1 − q)²‖v‖²_{2,c} ≤ ‖g‖²_{2,c}`. -/
private theorem dirRate_weighted {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {T : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hT : ∀ f : Site l → ℂ, ∑ a, c a * ‖(T *ᵥ f) a‖ ^ 2 ≤ q ^ 2 * ∑ a, c a * ‖f a‖ ^ 2)
    {v g : Site l → ℂ} (h : v = g + T *ᵥ v) :
    (1 - q) ^ 2 * ∑ a, c a * ‖v a‖ ^ 2 ≤ ∑ a, c a * ‖g a‖ ^ 2 := by
  have hn : ∀ f : Site l → ℂ,
      ‖WithLp.toLp 2 (fun a => ((Real.sqrt (c a) : ℝ) : ℂ) * f a)‖ ^ 2 =
        ∑ a, c a * ‖f a‖ ^ 2 := fun f => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ‖((Real.sqrt (c a) : ℝ) : ℂ) * f a‖ ^ 2 = c a * ‖f a‖ ^ 2
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hc a)]
  set x : EuclideanSpace ℂ (Site l) :=
    WithLp.toLp 2 (fun a => ((Real.sqrt (c a) : ℝ) : ℂ) * v a) with hx
  set y : EuclideanSpace ℂ (Site l) :=
    WithLp.toLp 2 (fun a => ((Real.sqrt (c a) : ℝ) : ℂ) * g a) with hy
  set z : EuclideanSpace ℂ (Site l) :=
    WithLp.toLp 2 (fun a => ((Real.sqrt (c a) : ℝ) : ℂ) * (T *ᵥ v) a) with hz
  have hsum : x = y + z := by
    rw [hx, hy, hz, ← WithLp.toLp_add]
    congr 1
    funext a
    rw [Pi.add_apply, ← mul_add]
    exact congrArg _ (congrFun h a)
  have h1 : ‖z‖ ≤ q * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hq.1 (norm_nonneg _))
    rw [mul_pow, hz, hn, hx, hn]
    exact hT v
  have h2 : (1 - q) * ‖x‖ ≤ ‖y‖ := by
    have h3 := norm_add_le y z
    rw [← hsum] at h3
    linarith
  have h4 := pow_le_pow_left₀ (mul_nonneg (by linarith [hq.2]) (norm_nonneg _)) h2 2
  rw [mul_pow, hx, hn, hy, hn] at h4
  exact h4

/-! ### Partitions, balls and moments -/

omit [NeZero l] in
/-- A comparable partition of one direction stays comparable for a wider window of constants. -/
private theorem dirRate_arc {k : ℕ} {cz : ZMod l → Fin k} {κm κp κm' κp' ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm' ≤ κm) (h2 : κp ≤ κp') (h : ArcComparable cz κm κp ℓ) :
    ArcComparable cz κm' κp' ℓ := by
  intro i
  obtain ⟨a, len, h0, hl, ha, hm, hp⟩ := h i
  exact ⟨a, len, h0, hl, ha, hm.imp_left (le_trans (mul_le_mul_of_nonneg_right h1 hℓ)),
    hp.trans (mul_le_mul_of_nonneg_right h2 hℓ)⟩

/-- For `ℓ ≥ 1/4` there is a comparable partition. -/
private theorem dirRate_grid {ℓ : ℝ} (hℓ : 1 / 4 ≤ ℓ) :
    ∃ G : CellGrid l, G.Comparable (1 / 4) 4 ℓ := by
  by_cases h : 1 ≤ ℓ
  · obtain ⟨G, hG, -⟩ := highImprove_grid l ℓ h
    have hℓ0 : 0 ≤ ℓ := by linarith
    exact ⟨G, dirRate_arc hℓ0 (by norm_num) (by norm_num) hG.1,
      dirRate_arc hℓ0 (by norm_num) (by norm_num) hG.2⟩
  · have key : ArcComparable (fun z : ZMod l => (⟨z.val, ZMod.val_lt z⟩ : Fin l)) (1 / 4) 4 ℓ := by
      intro i
      refine ⟨(i.val : ZMod l), 1, one_pos, Nat.one_le_iff_ne_zero.2 (NeZero.ne l), fun t => ?_,
        Or.inl ?_, ?_⟩
      · have h1 : (t - (i.val : ZMod l)).val < 1 ↔ t = (i.val : ZMod l) := by
          rw [Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero]
        rw [h1]
        constructor
        · intro ht
          have h2 : t.val = i.val := congrArg Fin.val ht
          rw [← h2, ZMod.natCast_zmod_val]
        · intro ht
          refine Fin.ext ?_
          change t.val = i.val
          rw [ht, ZMod.val_natCast_of_lt i.isLt]
      · push_cast
        linarith
      · push_cast
        linarith
    exact ⟨⟨l, l, fun z => ⟨z.val, ZMod.val_lt z⟩, fun z => ⟨z.val, ZMod.val_lt z⟩⟩, key, key⟩

/-- The partition with one cell is comparable when `ℓ` exceeds the side of the torus. -/
private theorem dirRate_single {ℓ : ℝ} (hℓ : (l : ℝ) < ℓ) :
    (CellGrid.single l).Comparable (1 / 4) 4 ℓ := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have key : ArcComparable (fun _ : ZMod l => (0 : Fin 1)) (1 / 4) 4 ℓ := fun i =>
    ⟨0, l, Nat.pos_of_ne_zero (NeZero.ne l), le_rfl,
      fun t => ⟨fun _ => ZMod.val_lt _, fun _ => Subsingleton.elim _ _⟩, Or.inr rfl, by linarith⟩
  exact ⟨key, key⟩

/-- A ball of radius `r` of the torus has at most `(2r + 1)²` sites. -/
private theorem dirRate_ball (a : Site l) (r : ℕ) :
    (Finset.univ.filter fun b => Anderson2D.torusDist a b ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ x y : ZMod l, cyclicDist x y ≤ r →
      y ∈ (Finset.range (2 * r + 1)).image fun j : ℕ => x - (r : ZMod l) + (j : ZMod l) := by
    intro x y h
    rw [Finset.mem_image]
    rcases min_le_iff.1 h with h | h
    · refine ⟨r - (x - y).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
    · refine ⟨r + (y - x).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
  have h2 : (Finset.univ.filter fun b => Anderson2D.torusDist a b ≤ r) ⊆
      ((Finset.range (2 * r + 1)).image fun j : ℕ => a.1 - (r : ZMod l) + (j : ZMod l)) ×ˢ
      ((Finset.range (2 * r + 1)).image fun j : ℕ => a.2 - (r : ZMod l) + (j : ZMod l)) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans hb.2),
      h1 _ _ ((le_max_right _ _).trans hb.2)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  have h3 : ∀ f : ℕ → ZMod l, ((Finset.range (2 * r + 1)).image f).card ≤ 2 * r + 1 := fun f =>
    Finset.card_image_le.trans (Finset.card_range _).le
  exact Nat.mul_le_mul (h3 _) (h3 _)

/-- The mass cap of a state with `ℓ ≥ 1/4` from the cell masses of a comparable partition. -/
private theorem dirRate_cap {d : RespData l} {mhi : ℝ} (hmhi : 0 ≤ mhi) (hc : ∀ a, 0 < d.mass a)
    (hh : 0 < d.h) (hℓ : 1 / 4 ≤ ellOf d) (G : CellGrid l) (hG : G.Comparable (1 / 4) 4 (ellOf d))
    (hmass : ∀ I, G.cellMass d.mass I ≤ mhi) : MassCap d (100 * mhi) := by
  by_cases h : 1 ≤ ellOf d
  · have h1 := massCap_of_cells (1 / 4) 4 mhi (by norm_num) hmhi l d G hc hh h hG hmass
    have e : (2 / (1 / 4 : ℝ) + 2) ^ 2 * mhi = 100 * mhi := by norm_num
    rwa [e] at h1
  · intro a R hR
    have hsite : ∀ b, d.mass b ≤ mhi := fun b => by
      refine le_trans ?_ (hmass (G.cell b))
      unfold CellGrid.cellMass
      have h2 := Finset.single_le_sum (f := fun x => if G.cell x = G.cell b then d.mass x else 0)
        (fun x _ => by split_ifs; exacts [(hc x).le, le_rfl]) (Finset.mem_univ b)
      simpa using h2
    have hsh : 1 ≤ Real.sqrt d.h := by
      have h2 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
      have h3 : 1 / Real.sqrt d.h < 1 := lt_of_not_ge h
      rw [div_lt_one h2] at h3
      exact h3.le
    have hball : ∀ b, d.rho a b ≤ R → Anderson2D.torusDist a b ≤ ⌊R⌋₊ := fun b hb => by
      refine Nat.le_floor (le_trans ?_ hb)
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hsh
    have hR0 : (0 : ℝ) ≤ R := by linarith
    have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0
    have hcard : ((Finset.univ.filter fun b => Anderson2D.torusDist a b ≤ ⌊R⌋₊).card : ℝ) ≤
        (2 * (⌊R⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast dirRate_ball a ⌊R⌋₊
    calc ∑ b, (if d.rho a b ≤ R then d.mass b else 0)
        ≤ ∑ b, (if Anderson2D.torusDist a b ≤ ⌊R⌋₊ then mhi else 0) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hb : d.rho a b ≤ R
          · rw [ite_eq_left hb, ite_eq_left (hball b hb)]
            exact hsite b
          · rw [ite_eq_right hb]
            split_ifs
            exacts [hmhi, le_rfl]
      _ = ((Finset.univ.filter fun b => Anderson2D.torusDist a b ≤ ⌊R⌋₊).card : ℝ) * mhi := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * R) ^ 2 * mhi := by
          refine mul_le_mul_of_nonneg_right (hcard.trans ?_) hmhi
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ 100 * mhi * R ^ 2 := by
          have h2 : 0 ≤ mhi * R ^ 2 := mul_nonneg hmhi (sq_nonneg _)
          nlinarith

/-- `∑_b c_b (1 + ρ_ab)⁻⁴ ≤ 2K_V` under the mass cap. -/
private theorem dirRate_shell {d : RespData l} (hc : ∀ a, 0 < d.mass a) {KV : ℝ}
    (hcap : MassCap d KV) (hKV : 0 ≤ KV) (a : Site l) :
    ∑ b, d.mass b / (1 + d.rho a b) ^ 4 ≤ 2 * KV := by
  have hρ : ∀ b, 0 ≤ d.rho a b := fun b => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  set n : Site l → ℕ := fun b => ⌊d.rho a b⌋₊ with hn
  set N : ℕ := Finset.univ.sup n + 1 with hN
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Site l)), n b ∈ Finset.range N := fun b hb =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hb))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ j ∈ Finset.range N,
      ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b / (1 + d.rho a b) ^ 4 ≤
        KV * (((1 + j : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro j _
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b / (1 + d.rho a b) ^ 4 ≤
        ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b / ((j : ℝ) + 1) ^ 4 := by
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.mem_filter] at hb
      refine div_le_div_of_nonneg_left (hc b).le (pow_pos hj 4) (pow_le_pow_left₀ hj.le ?_ 4)
      have h2 : (j : ℝ) ≤ d.rho a b := by
        rw [← hb.2]
        exact Nat.floor_le (hρ b)
      linarith
    have h3 : ∑ b ∈ Finset.univ.filter (fun b => n b = j), d.mass b ≤
        KV * ((j : ℝ) + 1) ^ 2 := by
      refine le_trans ?_ (hcap a ((j : ℝ) + 1) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases hb : n b = j
      · have h4 : d.rho a b ≤ (j : ℝ) + 1 := by
          rw [← hb]
          exact (Nat.lt_floor_add_one _).le
        rw [ite_eq_left hb, ite_eq_left h4]
      · rw [ite_eq_right hb]
        split_ifs
        exacts [(hc b).le, le_rfl]
    refine h1.trans ?_
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right h3 (pow_nonneg hj.le 4)).trans (le_of_eq ?_)
    have h5 : (j : ℝ) + 1 ≠ 0 := hj.ne'
    push_cast
    rw [add_comm (1 : ℝ)]
    field_simp
  refine (Finset.sum_le_sum hshell).trans ?_
  rw [← Finset.mul_sum, mul_comm 2 KV]
  refine mul_le_mul_of_nonneg_left ?_ hKV
  have h1 := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have h2 : Finset.Ioo 0 (N + 1) = Finset.Ico 1 (N + 1) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  rw [h2, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h1
  simpa using h1

/-- `I_8 ≤ (2²⁰(J_0 + J_{2k}) · 2K_V)^{1/2}` for `k ≥ 5`. -/
private theorem dirRate_I {d : RespData l} {k : ℕ} {A B KV : ℝ} (hk : 5 ≤ k)
    (hc : ∀ a, 0 < d.mass a) (hm : 0 < d.m) (hJ0 : d.J 0 ≤ A) (hJk : d.J (2 * k) ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcap : MassCap d KV) (hKV : 0 ≤ KV) :
    d.I 8 ≤ Real.sqrt (2 ^ 20 * (A + B) * (2 * KV)) := by
  refine ciSup_le fun a => ?_
  have hρ : ∀ b, 0 ≤ d.rho a b := fun b => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hD : ∀ b, 0 ≤ d.D a b := fun b => div_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
  have h0 : ∑ b, d.mass b * d.D a b ^ 2 ≤ A := by
    refine le_trans ?_ hJ0
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
    refine (le_of_eq ?_).trans h
    exact Finset.sum_congr rfl fun b _ => by rw [mul_zero, pow_zero, mul_one]
  have h1 : ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) * d.D a b ^ 2 ≤ B := by
    refine le_trans ?_ hJk
    exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * (2 * k)) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  have h2 : ∑ b, (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2 ≤
      2 ^ 20 * (A + B) := by
    have h3 : ∀ b, (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2 ≤
        2 ^ 20 * (d.mass b * d.D a b ^ 2 +
          d.mass b * d.rho a b ^ (2 * (2 * k)) * d.D a b ^ 2) := fun b => by
      have h4 : (1 + d.rho a b) ^ 20 ≤ 2 ^ 20 * (1 + d.rho a b ^ (2 * (2 * k))) := by
        have h5 := pow_nonneg (hρ b) (2 * (2 * k))
        rcases le_total (d.rho a b) 1 with h | h
        · refine (pow_le_pow_left₀ (by linarith [hρ b]) (by linarith : 1 + d.rho a b ≤ 2)
            20).trans ?_
          exact le_mul_of_one_le_right (by positivity) (by linarith)
        · refine (pow_le_pow_left₀ (by linarith [hρ b])
            (by linarith : 1 + d.rho a b ≤ 2 * d.rho a b) 20).trans ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (pow_le_pow_right₀ h (by omega : 20 ≤ 2 * (2 * k))).trans (by linarith)
      have h6 : (Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b) ^ 2 =
          (1 + d.rho a b) ^ 20 * (d.mass b * d.D a b ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hc b).le]
        ring
      rw [h6]
      refine (mul_le_mul_of_nonneg_right h4
        (mul_nonneg (hc b).le (sq_nonneg _))).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun b _ => h3 b).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by positivity)
  have h7 : ∑ b, (Real.sqrt (d.mass b) * ((1 + d.rho a b) ^ 2)⁻¹) ^ 2 ≤ 2 * KV := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (dirRate_shell hc hcap hKV a)
    rw [mul_pow, Real.sq_sqrt (hc b).le, inv_pow, ← pow_mul, div_eq_mul_inv]
  have h8 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun b => Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b)
    (fun b => Real.sqrt (d.mass b) * ((1 + d.rho a b) ^ 2)⁻¹)
  have h9 : ∀ b, Real.sqrt (d.mass b) * (1 + d.rho a b) ^ 10 * d.D a b *
      (Real.sqrt (d.mass b) * ((1 + d.rho a b) ^ 2)⁻¹) =
      d.mass b * (1 + d.rho a b) ^ 8 * d.D a b := fun b => by
    have h10 : 1 + d.rho a b ≠ 0 := by linarith [hρ b]
    have h11 := Real.mul_self_sqrt (hc b).le
    calc _ = (Real.sqrt (d.mass b) * Real.sqrt (d.mass b)) *
          ((1 + d.rho a b) ^ 10 * ((1 + d.rho a b) ^ 2)⁻¹) * d.D a b := by ring
      _ = _ := by
          rw [h11, show (1 + d.rho a b) ^ 10 = (1 + d.rho a b) ^ 8 * (1 + d.rho a b) ^ 2 by ring,
            mul_inv_cancel_right₀ (pow_ne_zero 2 h10)]
  simp only [h9] at h8
  refine Real.le_sqrt_of_sq_le (h8.trans ?_)
  exact mul_le_mul h2 h7 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-! ### The state and its drift matrix -/

/-- A state with a source root is the positive root at energy zero of a real symmetric operator. -/
private theorem dirRate_operator {d : RespData l} (hd : SrcRoot d) :
    ∃ H : Matrix (Site l) (Site l) ℂ, H.IsHermitian ∧ (∀ x z, (H x z).im = 0) ∧
      IsPositiveRoot H 0 d.β d.ν ∧ d.G = (fieldPencil H 0 d.β d.ν)⁻¹ := by
  obtain ⟨hm, hβ, hy, hν, hL, hC⟩ := hd
  have hdet : IsUnit d.C.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h] at hC
    obtain ⟨a⟩ : Nonempty (Site l) := inferInstance
    have h1 := congrArg Complex.im (congrFun (congrFun hC a) a)
    simp at h1
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Site l) (Site l) ℂ, H = Matrix.of fun a b =>
      ((d.β * ((if a = b then (d.ν a).re else 0) +
        Real.sqrt (d.y a) * realL d a b * Real.sqrt (d.y b)) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsy : ∀ a, (Real.sqrt (d.y a) : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
  have hpen : ∀ a b, fieldPencil H 0 d.β d.ν a b =
      (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (d.C⁻¹) a b * (Real.sqrt (d.y b) : ℂ) := fun a b => by
    have h1 : (d.C⁻¹) a b = (realL d a b : ℂ) - Complex.I * (if a = b then 1 else 0) := by
      rw [hC, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    have h2 : fieldPencil H 0 d.β d.ν a b = H a b - (d.β : ℂ) * (if a = b then d.ν a else 0) := by
      simp [fieldPencil, diagonal_apply]
    rw [h1, h2, hH, of_apply]
    by_cases h : a = b
    · subst h
      have h3 : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = ((d.y a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
      have h4 : d.ν a = ((d.ν a).re : ℂ) + (d.y a : ℂ) * Complex.I := (Complex.re_add_im _).symm
      simp only [ite_true]
      push_cast
      linear_combination (-(d.β : ℂ)) * h4 + (d.β : ℂ) * Complex.I * h3
    · simp only [h, ite_false]
      push_cast
      ring
  have hPG : fieldPencil H 0 d.β d.ν * d.G = 1 := by
    ext a c
    have h1 : ∀ b, fieldPencil H 0 d.β d.ν a b * d.G b c =
        (Real.sqrt (d.y a) : ℂ) / (Real.sqrt (d.y c) : ℂ) * ((d.C⁻¹) a b * d.C b c) := fun b => by
      have h2 : d.C b c = (d.β : ℂ) * (Real.sqrt (d.y b) : ℂ) * d.G b c *
          (Real.sqrt (d.y c) : ℂ) := rfl
      have h3 := hsy c
      rw [hpen, h2]
      field_simp
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum,
      ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    by_cases h : a = c
    · subst h
      simp [hsy a]
    · simp [h]
  have hinv := Matrix.inv_eq_right_inv hPG
  have hHim : ∀ x z, (H x z).im = 0 := fun x z => by
    rw [hH, of_apply, Complex.ofReal_im]
  refine ⟨H, ?_, hHim, ⟨Matrix.isUnit_det_of_right_inverse hPG, fun x => ?_, hy⟩, hinv.symm⟩
  · refine Matrix.IsHermitian.ext fun a b => ?_
    rw [hH, of_apply, of_apply, Complex.star_def, Complex.conj_ofReal]
    have h1 : realL d b a = realL d a b := hL.apply a b
    rw [h1]
    by_cases h : a = b
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      congr 1
      ring
  · rw [hinv]
    exact hν x

/-- The drift matrix of a good state has `‖𝒱‖ ≤ C_V/√𝔪`, also for `ℓ` larger than the torus. -/
private theorem dirRate_drift (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1)
    (hk : 5 ≤ p.k) : ∃ CV : ℝ, 0 ≤ CV ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (m₀ : ℂ) (e b : ℝ), SrcRoot d → 1 / 4 ≤ ellOf d →
      StateGood p m₀ e b d → OpNormLe d.Vc (CV / Real.sqrt d.m) := by
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J = max (p.O.K 0) 1 := ⟨_, rfl⟩
  obtain ⟨mhi, hmhidef⟩ : ∃ mhi : ℝ, mhi = max p.O.mhi 0 := ⟨_, rfl⟩
  obtain ⟨Ch, hChdef⟩ : ∃ Ch : ℝ, Ch = max p.Ch 1 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := hJdef ▸ le_max_right _ _
  have hJ0 : 0 ≤ J := by linarith
  have hmhi0 : 0 ≤ mhi := hmhidef ▸ le_max_right _ _
  have hCh1 : 1 ≤ Ch := hChdef ▸ le_max_right _ _
  have hCh0 : 0 ≤ Ch := by linarith
  have h1q : 0 < 1 - p.q := by linarith [hq.2]
  have h2q : 0 ≤ 2 + p.q := by linarith [hq.1]
  obtain ⟨Cs, hCs, hsup⟩ := resp_supNorm p.q (100 * mhi)
    (Real.sqrt (2 ^ 20 * (J + Ch) * (2 * (100 * mhi)))) hq
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, CB = (2 + p.q) / (1 - p.q) ^ 2 * Real.sqrt J *
      (2 + Real.sqrt (J * mhi) / (1 - p.q)) := ⟨_, rfl⟩
  have hCB0 : 0 ≤ CB := by
    rw [hCB]
    exact mul_nonneg (mul_nonneg (div_nonneg h2q (sq_nonneg _)) (Real.sqrt_nonneg _))
      (add_nonneg zero_le_two (div_nonneg (Real.sqrt_nonneg _) h1q.le))
  have hCsJ : 0 ≤ Cs * J := mul_nonneg hCs.le hJ0
  refine ⟨Cs * J + CB, add_nonneg hCsJ hCB0, ?_⟩
  intro l _ d m₀ e b hd hℓ hS
  have hm : 0 < d.m := hd.1
  have hβ : 0 < d.β := hd.2.1
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hh : 0 < d.h := div_pos hβ hm
  obtain ⟨H, hH, hHr, hroot, hG⟩ := dirRate_operator hd
  have hgap : AnalyticGap (analyticQ d.G d.β) p.q := hS.gap
  obtain ⟨hsym, -, -, -, -, hDsum, hmassm, -, hdetQ, hcontr⟩ :=
    resp_markov hH hHr d hm hβ hroot hG hq hgap
  have hc : ∀ a, 0 < d.mass a := fun a => (hmassm a).1
  have hJ : d.J 0 ≤ J := (hS.moments 0 hp).trans (hJdef ▸ le_max_left _ _)
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hmono : ∀ {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}, 0 ≤ s → s ≤ t → OpNormLe M s →
      OpNormLe M t := fun hs hst hM v =>
    (hM v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hl : ellOf d ≤ (l : ℝ)
  · obtain ⟨Gr, hGr⟩ := dirRate_grid (l := l) hℓ
    have hcells : ∀ I, Gr.cellMass d.mass I ≤ mhi := fun I =>
      ((hS.cells Gr hGr I).2).trans (hmhidef ▸ le_max_left _ _)
    have hcap := dirRate_cap hmhi0 hc hh hℓ Gr hGr hcells
    have hhigh : d.J (2 * p.k) ≤ Ch := (hS.high Gr hGr).1.trans (hChdef ▸ le_max_left _ _)
    have hI := dirRate_I hk hc hm hJ hhigh hJ0 hCh0 hcap (by positivity)
    have hC : ∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤
        Real.sqrt Ch ^ 2 * wNorm (4 / 3) d.mass x := fun x => by
      rw [Real.sq_sqrt hCh0]
      refine (hS.global d.C (Set.mem_insert _ _) x).trans ?_
      exact mul_le_mul_of_nonneg_right (hChdef ▸ le_max_left _ _)
        (Anderson2D.Unif.dynGenF_wNorm43_nonneg _ hc _)
    have hℓl : 1 / d.h ≤ (l : ℝ) ^ 2 := by
      have h1 : 1 / d.h = ellOf d ^ 2 := by
        rw [ellOf, div_pow, one_pow, Real.sq_sqrt hh.le]
      rw [h1]
      exact pow_le_pow_left₀ (le_trans (by norm_num) hℓ) hl 2
    have hguard : RespGuard d p.q J (Real.sqrt Ch) (100 * mhi)
        (Real.sqrt (2 ^ 20 * (J + Ch) * (2 * (100 * mhi)))) 8 :=
      ⟨hgap, hJ, hC, hI, hcap, hℓl⟩
    obtain ⟨-, t₁, t₂, ht₂, hsum, hv, hVc⟩ :=
      hsup l H 0 J (Real.sqrt Ch) d hH hHr hβ hm hJ1 hroot hG hguard
    have ht₁ : 0 ≤ t₁ := by
      obtain ⟨a⟩ : Nonempty (Site l) := inferInstance
      exact (norm_nonneg _).trans (hv a)
    refine hmono ht₂ ?_ hVc
    refine (by linarith : t₂ ≤ Cs * J / Real.sqrt d.m).trans ?_
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hCB0) hsm.le
  · have hGr := dirRate_single (l := l) (lt_of_not_ge hl)
    have htot : ∑ a, d.mass a ≤ mhi := by
      have h1 := (hS.cells (CellGrid.single l) hGr (⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩)).2
      refine le_trans (le_of_eq ?_) (h1.trans (hmhidef ▸ le_max_left _ _))
      unfold CellGrid.cellMass
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_eq_left]
      exact Prod.ext (Fin.ext (by simp [CellGrid.cell, CellGrid.single]))
        (Fin.ext (by simp [CellGrid.cell, CellGrid.single]))
    have hBop := (resp_drift hH hHr d hm hβ hroot hG hq hgap hJ).2.2
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 + p.q) / (1 - p.q) ^ 2 * Real.sqrt (J / d.m) := ⟨_, rfl⟩
    rw [← ht] at hBop
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact mul_nonneg (div_nonneg h2q (sq_nonneg _)) (Real.sqrt_nonneg _)
    have hCsym : ∀ x y, d.C x y = d.C y x := fun x y => congrFun (congrFun hsym y) x
    have hsq : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * (d.mass b * d.D a b) := fun a b => by
      have h1 := (hc a).ne'
      have h2 := (hc b).ne'
      have h3 := hm.ne'
      rw [Anderson2D.Flow.RespData.D]
      field_simp
    have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
      rw [Finset.sum_congr rfl fun b _ => hsq a b, ← Finset.mul_sum, hDsum, mul_one]
    have hg : ∀ a, ‖d.gd a‖ ≤ t := fun a => by
      have hmc : 0 < d.m * d.mass a := mul_pos hm (hc a)
      have h1 : (d.C * d.B * d.C) a a = ∑ x, d.C a x * (d.B *ᵥ fun y => d.C y a) x := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ => by
          congr 1
      have h2 : ‖∑ x, d.C a x * (d.B *ᵥ fun y => d.C y a) x‖ ≤ t * (d.m * d.mass a) := by
        refine le_of_sq_le_sq ?_ (mul_nonneg ht0 hmc.le)
        have h3 : ‖∑ x, d.C a x * (d.B *ᵥ fun y => d.C y a) x‖ ≤
            ∑ x, ‖d.C a x‖ * ‖(d.B *ᵥ fun y => d.C y a) x‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
        refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans
          ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
        have h4 := hBop (fun y => d.C y a)
        have h5 : ∑ y, ‖d.C y a‖ ^ 2 = d.m * d.mass a := by
          rw [← hrow a]
          exact Finset.sum_congr rfl fun y _ => by rw [hCsym]
        rw [h5] at h4
        rw [hrow a]
        refine (mul_le_mul_of_nonneg_left h4 hmc.le).trans_eq ?_
        ring
      rw [Anderson2D.Flow.RespData.gd, h1, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hmc.le, div_le_iff₀ hmc]
      exact h2
    have hveq : d.v = d.gd + d.Qd *ᵥ d.v := by
      have h1 : (1 - d.Qd) *ᵥ d.v = d.gd := by
        rw [Anderson2D.Flow.RespData.v, Anderson2D.Flow.RespData.S, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hdetQ, one_mulVec]
      rw [sub_mulVec, one_mulVec] at h1
      rw [← h1]
      abel
    have hQent : ∀ a b, ‖d.Qd a b‖ = d.mass b * d.D a b := fun a b => by
      have h1 : ‖d.Qd a b‖ = d.β * ‖d.G a b‖ ^ 2 * (d.y b / d.y a) := by
        change ‖(d.β : ℂ) * d.G a b ^ 2 * ((d.y b / d.y a : ℝ) : ℂ)‖ = _
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (div_nonneg (hy b).le (hy a).le)]
      have h2 : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
        change ‖(d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ)‖ ^ 2 = _
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
        ring
      have h3 : d.mass b * d.D a b = ‖d.C a b‖ ^ 2 / (d.m * d.mass a) := by
        rw [hsq a b]
        exact (mul_div_cancel_left₀ _ (mul_pos hm (hc a)).ne').symm
      have h4 : d.m * d.mass a = d.β * d.y a ^ 2 := by
        have h5 := hm.ne'
        rw [Anderson2D.Flow.RespData.mass, Anderson2D.Flow.RespData.h]
        field_simp
      rw [h1, h3, h2, h4]
      have h6 := (hy a).ne'
      have h7 := hβ.ne'
      field_simp
    have hvw : ∑ a, d.mass a * ‖d.v a‖ ^ 2 ≤ t ^ 2 * mhi / (1 - p.q) ^ 2 := by
      have h1 := dirRate_weighted (fun a => (hc a).le) hq hcontr hveq
      have h2 : ∑ a, d.mass a * ‖d.gd a‖ ^ 2 ≤ t ^ 2 * mhi := by
        refine le_trans (Finset.sum_le_sum (g := fun a => t ^ 2 * d.mass a) fun a _ => ?_) ?_
        · rw [mul_comm (t ^ 2)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg a) 2) (hc a).le
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left htot (sq_nonneg _)
      rw [le_div_iff₀ (pow_pos h1q 2), mul_comm]
      exact h1.trans h2
    have hQv : ∀ a, ‖(d.Qd *ᵥ d.v) a‖ ≤ t * (Real.sqrt (J * mhi) / (1 - p.q)) := fun a => by
      have hD : ∀ b, 0 ≤ d.D a b := fun b => div_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hm.le (hc a).le) (hc b).le)
      have h1 : ‖(d.Qd *ᵥ d.v) a‖ ≤
          ∑ b, (Real.sqrt (d.mass b) * d.D a b) * (Real.sqrt (d.mass b) * ‖d.v b‖) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
        rw [norm_mul, hQent]
        have h2 := Real.mul_self_sqrt (hc b).le
        linear_combination (-(d.D a b * ‖d.v b‖)) * h2
      have h3 : ∑ b, (Real.sqrt (d.mass b) * d.D a b) ^ 2 ≤ J := by
        refine le_trans ?_ hJ
        have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
          (Set.finite_range _).bddAbove a
        refine (le_of_eq ?_).trans h
        exact Finset.sum_congr rfl fun b _ => by
          rw [mul_pow, Real.sq_sqrt (hc b).le, mul_zero, pow_zero, mul_one]
      have h4 : ∑ b, (Real.sqrt (d.mass b) * ‖d.v b‖) ^ 2 = ∑ b, d.mass b * ‖d.v b‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ => by rw [mul_pow, Real.sq_sqrt (hc b).le]
      have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun b => Real.sqrt (d.mass b) * d.D a b) (fun b => Real.sqrt (d.mass b) * ‖d.v b‖)
      rw [h4] at h5
      have h6 : (∑ b, (Real.sqrt (d.mass b) * d.D a b) * (Real.sqrt (d.mass b) * ‖d.v b‖)) ^ 2 ≤
          (t * (Real.sqrt (J * mhi) / (1 - p.q))) ^ 2 := by
        refine h5.trans ((mul_le_mul h3 hvw (Finset.sum_nonneg fun b _ =>
          mul_nonneg (hc b).le (sq_nonneg _)) hJ0).trans_eq ?_)
        rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hJ0 hmhi0)]
        ring
      exact h1.trans (le_of_sq_le_sq h6
        (mul_nonneg ht0 (div_nonneg (Real.sqrt_nonneg _) h1q.le)))
    have hv : ∀ a, ‖d.v a‖ ≤ t * (1 + Real.sqrt (J * mhi) / (1 - p.q)) := fun a => by
      have h1 : d.v a = d.gd a + (d.Qd *ᵥ d.v) a := congrFun hveq a
      rw [h1, mul_add, mul_one]
      exact (norm_add_le _ _).trans (add_le_add (hg a) (hQv a))
    have hs0 : 0 ≤ t * (1 + Real.sqrt (J * mhi) / (1 - p.q)) :=
      mul_nonneg ht0 (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) h1q.le))
    have hVc : OpNormLe d.Vc (t * (1 + Real.sqrt (J * mhi) / (1 - p.q)) + t) :=
      dirRate_add hs0 ht0 (dirRate_diagonal hv) hBop
    refine hmono (add_nonneg hs0 ht0) ?_ hVc
    have e : t * (1 + Real.sqrt (J * mhi) / (1 - p.q)) + t = CB / Real.sqrt d.m := by
      rw [ht, hCB, Real.sqrt_div hJ0]
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hCsJ) hsm.le

/-! ### Sums of the rates -/

/-- The covariance of the noise on complex tests with the gap `q < 1`:
`∑_j |∑_x ξ_j(x) a_x|² ≤ (1 − q)⁻² ∑_x |a_x|²/(𝔪 c_x)`. -/
private theorem dirRate_noise {d : RespData l} (hd : SrcRoot d) (hsym : d.Cᵀ = d.C) {q : ℝ}
    (hq : 0 ≤ q ∧ q < 1) (hQ : OpNormLe (analyticQ d.G d.β) q) (a : Site l → ℂ) :
    ∑ j, ‖∑ x, d.ξ j x * a x‖ ^ 2 ≤
      (1 / (1 - q)) ^ 2 * ∑ x, ‖a x‖ ^ 2 / (d.m * d.mass x) := by
  obtain ⟨hm, hβ, hy, -, -, -⟩ := hd
  obtain ⟨hu, hT⟩ := dirRate_neumann hq hQ
  set T := (1 - analyticQ d.G d.β)⁻¹ with hTdef
  have hy0 : ∀ x, (d.y x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
  have hsβ : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    have h := congrFun (congrFun hsym z) x
    simp only [transpose_apply, Anderson2D.Flow.RespData.C, of_apply] at h
    have h0 : (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y z) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne')
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'))
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy z)).ne')
    refine mul_left_cancel₀ h0 ?_
    linear_combination h
  have hTs : Tᵀ = T := by
    have hQs : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
      ext x z
      simp only [transpose_apply, analyticQ, of_apply, hGs z x]
    rw [hTdef, transpose_nonsing_inv, transpose_sub, transpose_one, hQs]
  set Y : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hY
  set Yi : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hYi
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hy0 a)
  have hYY' : Yi * Y = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hy0 a)
  have hQd : 1 - d.Qd = Yi * (1 - analyticQ d.G d.β) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hYY']
    congr 1
    ext a b
    rw [hY, hYi, mul_diagonal, diagonal_mul]
    simp only [Anderson2D.Flow.RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hr : (1 - d.Qd) * (Yi * T * Y) = 1 := by
    calc (1 - d.Qd) * (Yi * T * Y) =
        Yi * ((1 - analyticQ d.G d.β) * (Y * Yi) * T) * Y := by
          rw [hQd]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYY, Matrix.mul_one, hTdef, mul_nonsing_inv _ hu, Matrix.mul_one, hYY']
  have hS : d.S = Yi * T * Y := Matrix.inv_eq_right_inv hr
  have hsw : ∀ x, Real.sqrt (d.m * d.mass x) = Real.sqrt d.β * d.y x := fun x => by
    have h1 : d.m * d.mass x = d.β * d.y x ^ 2 := by
      have h2 := hm.ne'
      rw [Anderson2D.Flow.RespData.mass, Anderson2D.Flow.RespData.h]
      field_simp
    rw [h1, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy x).le]
  set b : Site l → ℂ := fun x => a x / ((Real.sqrt d.β : ℂ) * (d.y x : ℂ)) with hb
  have hξ : ∀ j x, d.ξ j x = d.S x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) :=
    fun j x => by
    rw [Anderson2D.Flow.RespData.ξ, mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [Anderson2D.Flow.RespData.Zdir]
    · intro c _ hc
      simp [Anderson2D.Flow.RespData.Zdir, hc]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hrow : ∀ j, ∑ x, d.ξ j x * a x = (T *ᵥ b) j := fun j => by
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hTx : T j x = T x j := congrFun (congrFun hTs x) j
    rw [hξ, hS, hY, hYi, mul_diagonal, diagonal_mul, hsw, hTx, hb]
    push_cast
    have := hy0 j
    have := hy0 x
    field_simp
  simp only [hrow]
  refine (hT b).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : d.m * d.mass x = Real.sqrt (d.m * d.mass x) ^ 2 :=
    (Real.sq_sqrt (mul_nonneg hm.le (mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)))).symm
  rw [h1, hsw, hb, norm_div, div_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hy x).le]

/-- Cauchy–Schwarz for the bilinear pairing of counting vectors. -/
private theorem dirRate_pair (u w : Site l → ℂ) :
    ‖∑ x, u x * w x‖ ^ 2 ≤ (∑ x, ‖u x‖ ^ 2) * ∑ x, ‖w x‖ ^ 2 := by
  have h1 : ‖∑ x, u x * w x‖ ≤ ∑ x, ‖u x‖ * ‖w x‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The derivative of `F_v` along `b` is `4 Re ⟨u, b⟩` with the dual vector `u = |z|²z/c`. -/
private theorem dirRate_dF (d : RespData l) (z b : Site l → ℂ) :
    dirDF d z b = 4 * (∑ x, star (((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * z x) * b x).re := by
  rw [dirDF, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : star (((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * z x) * b x =
      ((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * (star (z x) * b x) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h, Complex.re_ofReal_mul]
  ring

end Rates

/-- The three rates of §25.4 [sub:common-path-4] before (25.4) [eq:G98] for `D_a` and
`F_a = B_a²`: `|𝔇D_a| ≤ Cu^{−1/2}D_a`, `𝔮D_a ≤ CF_a/u`, `𝔇F_a ≤ −(2/3)F_a + CF_a^{1/2}D_a` and
`𝔮F_a ≤ CF_a²/u`. The two rows of `F_a` are the rows `𝔇B_a ≤ −B_a/3 + CD_a` and
`𝔮B_a ≤ CB_a²/u` of the text. The gap is `q < 1`, and `ℓ ≥ 1/4` gives a comparable partition. -/
theorem dirRate_good (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k) :
    ∃ C u₀ : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (m₀ : ℂ) (e b : ℝ) (v : Site l → ℝ), SrcRoot d →
      u₀ ≤ d.m → 1 / 4 ≤ ellOf d → StateGood p m₀ e b d →
      let ξ := realVec v
      |rateA d ξ| ≤ C / Real.sqrt d.m * Rq d ξ ∧ brA d ξ ≤ C / d.m * Fq d ξ ∧
        rateF d ξ ≤ -(2 / 3 * Fq d ξ) + C * Real.sqrt (Fq d ξ) * Rq d ξ ∧
        brF d ξ ≤ C / d.m * Fq d ξ ^ 2 := by
  obtain ⟨CV, hCV0, hdrift⟩ := dirRate_drift p hp hq hk
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J = max (p.O.K 0) 1 := ⟨_, rfl⟩
  obtain ⟨Ch, hChdef⟩ : ∃ Ch : ℝ, Ch = max p.Ch 1 := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := hJdef ▸ le_max_right _ _
  have hJ0 : 0 ≤ J := by linarith
  have hCh1 : 1 ≤ Ch := hChdef ▸ le_max_right _ _
  have hCh0 : 0 ≤ Ch := by linarith
  have h1q : 0 < 1 - p.q := by linarith [hq.2]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (1 / (1 - p.q)) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKdef ▸ sq_nonneg _
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = CV + K + (1 / 3 + 6 * K * J) + 16 * K * Ch ^ 2 + 1 := ⟨_, rfl⟩
  have h6KJ : 0 ≤ 6 * K * J := mul_nonneg (mul_nonneg (by norm_num) hK0) hJ0
  have h16 : 0 ≤ 16 * K * Ch ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)
  have hC0 : 0 < C := by linarith
  have hCCV : CV ≤ C := by linarith
  have hCK : K ≤ C := by linarith
  have hC3 : 1 / 3 + 6 * K * J ≤ C := by linarith
  have hC16 : 16 * K * Ch ^ 2 ≤ C := by linarith
  refine ⟨C, max 1 (36 * Ch * CV ^ 2), hC0, ?_⟩
  intro l _ d m₀ e b v hd hu hℓ hS ξ
  have hm : 0 < d.m := hd.1
  have hβ : 0 < d.β := hd.2.1
  obtain ⟨H, hH, hHr, hroot, hG⟩ := dirRate_operator hd
  have hgap : AnalyticGap (analyticQ d.G d.β) p.q := hS.gap
  obtain ⟨hsym, hskew0, hcomm, -, -, -, hmassm, -, -, -⟩ :=
    resp_markov hH hHr d hm hβ hroot hG hq hgap
  have hmass : ∀ x, 0 < d.mass x := fun x => (hmassm x).1
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by rw [← hcomm]; exact hskew0
  have hCs : ∀ x y, d.C x y = d.C y x := fun x y => congrFun (congrFun hsym y) x
  have hMix : ∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤ Ch * wNorm (4 / 3) d.mass x := fun x =>
    (hS.global d.C (Set.mem_insert _ _) x).trans (mul_le_mul_of_nonneg_right
      (hChdef ▸ le_max_left _ _) (Anderson2D.Unif.dynGenF_wNorm43_nonneg _ hmass _))
  have hJ : d.J 0 ≤ J := (hS.moments 0 hp).trans (hJdef ▸ le_max_left _ _)
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  set z := dirZ d ξ with hz
  set A := Rq d ξ with hA
  set F := Fq d ξ with hF
  have hAz : A = ∑ x, ‖z x‖ ^ 2 := rfl
  have hFz : F = ∑ x, ‖z x‖ ^ 4 / d.mass x := rfl
  have hA0 : 0 ≤ A := hAz ▸ Finset.sum_nonneg fun x _ => sq_nonneg _
  have hF0 : 0 ≤ F := hFz ▸ Finset.sum_nonneg fun x _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) _) (hmass x).le
  set t := CV / Real.sqrt d.m with ht
  have ht0 : 0 ≤ t := div_nonneg hCV0 (Real.sqrt_nonneg _)
  have hVz : ∑ x, ‖(d.Vc *ᵥ z) x‖ ^ 2 ≤ t ^ 2 * A := hdrift l d m₀ e b hd hℓ hS z
  -- the dual vector
  set u : Site l → ℂ := fun x => ((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * z x with hu'
  set W := wNorm (4 / 3) d.mass (star u) with hW
  have hun : ∀ x, ‖(star u) x‖ = ‖z x‖ ^ 3 / d.mass x := fun x => by
    rw [Pi.star_apply, norm_star, hu']
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hmass x).le)]
    ring
  have hW0 : 0 ≤ W := Anderson2D.Unif.dynGenF_wNorm43_nonneg _ hmass _
  have hW4 : W ^ 4 = F ^ 3 := by
    rw [hW, Anderson2D.Unif.dynGenF_wNorm43_pow _ hmass, hFz]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc := hmass x
    have h3 : (‖z x‖ ^ 3) ^ (4 / 3 : ℝ) = ‖z x‖ ^ 4 := by
      rw [← Real.rpow_natCast ‖z x‖ 3, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have h4 : d.mass x ^ (4 / 3 : ℝ) = d.mass x ^ (1 / 3 : ℝ) * d.mass x := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add_one hc.ne']
    have h5 : d.mass x ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [hun, Real.div_rpow (pow_nonneg (norm_nonneg _) _) hc.le, h3, h4]
    field_simp
  have hW2 : W ^ 2 = F * Real.sqrt F := by
    refine (pow_left_inj₀ (sq_nonneg _) (mul_nonneg hF0 (Real.sqrt_nonneg _))
      (two_ne_zero : (2 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, show 2 * 2 = 4 from rfl, hW4, mul_pow, Real.sq_sqrt hF0]
    ring
  set w : Site l → ℂ := d.C *ᵥ star u with hw
  have hw2 : ∑ x, ‖w x‖ ^ 2 ≤ Ch * W ^ 2 :=
    Anderson2D.Unif.dynGenF_opSq hskew d.mass hmass hMix (star u)
  have hw4 : ∑ x, ‖w x‖ ^ 4 / d.mass x ≤ Ch ^ 4 * F ^ 3 := by
    have h1 : ∑ x, ‖w x‖ ^ 4 / d.mass x = wNorm 4 d.mass w ^ 4 := by
      rw [Anderson2D.Unif.dynGenF_wNorm4_pow _ hmass]
      exact Finset.sum_congr rfl fun x _ => by rw [div_eq_inv_mul]
    rw [h1, ← hW4, ← mul_pow]
    exact pow_le_pow_left₀ (Anderson2D.Unif.dynGenF_wNorm4_nonneg _ hmass _) (hMix (star u)) 4
  have hpair : ∀ b : Site l → ℂ, ∑ x, star (u x) * (d.C *ᵥ b) x = ∑ x, w x * b x := fun b => by
    change star u ⬝ᵥ (d.C *ᵥ b) = w ⬝ᵥ b
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
  have hDF : ∀ b : Site l → ℂ, dirDF d z b = 4 * (∑ x, star (u x) * b x).re :=
    fun b => dirRate_dF d z b
  have hnoise : ∀ a : Site l → ℂ, ∑ j, ‖∑ x, d.ξ j x * a x‖ ^ 2 ≤
      K * ∑ x, ‖a x‖ ^ 2 / (d.m * d.mass x) := fun a => by
    rw [hKdef]
    exact dirRate_noise hd hsym hq hgap a
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the drift of `D_a`
    have h1 : |rateA d ξ| ≤ t * A := by
      have h2 : |rateA d ξ| ≤ ‖∑ x, z x * (d.Vc *ᵥ z) x‖ := Complex.abs_im_le_norm _
      refine h2.trans (le_of_sq_le_sq ?_ (mul_nonneg ht0 hA0))
      refine (dirRate_pair z (d.Vc *ᵥ z)).trans ?_
      rw [← hAz]
      exact (mul_le_mul_of_nonneg_left hVz hA0).trans_eq (by ring)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    exact div_le_div_of_nonneg_right hCCV hsm.le
  · -- the bracket of `D_a`
    have h1 : brA d ξ ≤ ∑ j, ‖∑ x, d.ξ j x * (z x * z x)‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have e : dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ) = ∑ x, d.ξ j x * (z x * z x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mulVec_diagonal, ← hz]
        ring
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have h2 : ∑ x, ‖z x * z x‖ ^ 2 / (d.m * d.mass x) = F / d.m := by
      rw [hFz, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, div_div, mul_comm (d.mass x)]
      ring
    have h3 := h1.trans (hnoise fun x => z x * z x)
    rw [h2] at h3
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hCK (div_nonneg hF0 hm.le)
  · -- the drift of `F_a`
    have hat : 4 * Real.sqrt Ch * t ≤ 2 / 3 := by
      have h1 : (36 * Ch * CV ^ 2) ≤ d.m := (le_max_right _ _).trans hu
      have h2 : (4 * Real.sqrt Ch * t) ^ 2 = 16 * Ch * CV ^ 2 / d.m := by
        rw [ht, mul_pow, mul_pow, Real.sq_sqrt hCh0, div_pow, Real.sq_sqrt hm.le]
        ring
      have h3 : (4 * Real.sqrt Ch * t) ^ 2 ≤ (2 / 3) ^ 2 := by
        rw [h2, div_le_iff₀ hm]
        linarith
      exact le_of_sq_le_sq h3 (by norm_num)
    have hins : dirDF d z ((d.C * d.Vc) *ᵥ z) ≤ 1 / 3 * (F + Real.sqrt F * A) := by
      have h1 : dirDF d z ((d.C * d.Vc) *ᵥ z) = 4 * (∑ x, w x * (d.Vc *ᵥ z) x).re := by
        rw [hDF, ← mulVec_mulVec, hpair]
      have h2 : ‖∑ x, w x * (d.Vc *ᵥ z) x‖ ≤ Real.sqrt Ch * t * (W * Real.sqrt A) := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht0)
          (mul_nonneg hW0 (Real.sqrt_nonneg _)))
        refine (dirRate_pair w (d.Vc *ᵥ z)).trans ?_
        refine (mul_le_mul hw2 hVz (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg hCh0 (sq_nonneg _))).trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hCh0]
        ring
      have h3 : W * Real.sqrt A ≤ (F + Real.sqrt F * A) / 2 := by
        have h4 : (W * Real.sqrt A) ^ 2 = F * (Real.sqrt F * A) := by
          rw [mul_pow, hW2, Real.sq_sqrt hA0]
          ring
        have h5 : 0 ≤ Real.sqrt F * A := mul_nonneg (Real.sqrt_nonneg _) hA0
        refine le_of_sq_le_sq ?_ (div_nonneg (add_nonneg hF0 h5) zero_le_two)
        rw [h4]
        nlinarith [sq_nonneg (F - Real.sqrt F * A)]
      have h6 : 0 ≤ W * Real.sqrt A := mul_nonneg hW0 (Real.sqrt_nonneg _)
      have h7 : 4 * (Real.sqrt Ch * t * (W * Real.sqrt A)) ≤
          2 / 3 * ((F + Real.sqrt F * A) / 2) := by
        have h8 := mul_le_mul hat h3 h6 (by norm_num : (0 : ℝ) ≤ 2 / 3)
        linarith
      rw [h1]
      have h9 := (Complex.re_le_norm _).trans h2
      linarith
    have hsec : ∑ x, (2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
        ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2) / d.mass x ≤
        6 * K * J * (Real.sqrt F * A) := by
      have hN : ∀ x, ∑ j, ‖dirN d ξ j x‖ ^ 2 ≤
          K * (d.mass x * ∑ y, d.D x y * ‖z y‖ ^ 2) := fun x => by
        have e : ∀ j, ‖dirN d ξ j x‖ = ‖∑ y, d.ξ j y * (d.C x y * z y)‖ := fun j => by
          have h1 : dirN d ξ j x = -∑ y, d.ξ j y * (d.C x y * z y) := by
            rw [dirN, Pi.neg_apply, mulVec, dotProduct]
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_diagonal, ← hz]
            ring
          rw [h1, norm_neg]
        simp only [e]
        refine (hnoise fun y => d.C x y * z y).trans_eq ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hcx := (hmass x).ne'
        have hcy := (hmass y).ne'
        have hm0 := hm.ne'
        rw [Anderson2D.Flow.RespData.D, norm_mul]
        field_simp
      have hterm : ∀ x, (2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
          ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2) / d.mass x ≤
          6 * K * ∑ y, ‖z y‖ ^ 2 * (‖z x‖ ^ 2 * d.D x y) := fun x => by
        have h1 : ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2 ≤
            4 * ‖z x‖ ^ 2 * ∑ j, ‖dirN d ξ j x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : |(star (z x) * dirN d ξ j x).re| ≤ ‖z x‖ * ‖dirN d ξ j x‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          rw [mul_pow, ← sq_abs (star (z x) * dirN d ξ j x).re]
          calc (2 : ℝ) ^ 2 * |(star (z x) * dirN d ξ j x).re| ^ 2 ≤
                2 ^ 2 * (‖z x‖ * ‖dirN d ξ j x‖) ^ 2 := by gcongr
            _ = 4 * ‖z x‖ ^ 2 * ‖dirN d ξ j x‖ ^ 2 := by ring
        have h3 : 2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
            ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2 ≤
            6 * ‖z x‖ ^ 2 * (K * (d.mass x * ∑ y, d.D x y * ‖z y‖ ^ 2)) := by
          have h4 := mul_le_mul_of_nonneg_left (hN x)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg ‖z x‖))
          linarith
        rw [div_le_iff₀ (hmass x)]
        refine h3.trans_eq ?_
        have h5 : ∑ y, ‖z y‖ ^ 2 * (‖z x‖ ^ 2 * d.D x y) =
            ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [h5]
        ring
      have hD : ∀ x y, d.D x y = d.D y x := fun x y => by
        rw [Anderson2D.Flow.RespData.D, Anderson2D.Flow.RespData.D, hCs x y]
        ring
      have hJy : ∀ y, ∑ x, d.mass x * d.D x y ^ 2 ≤ J := fun y => by
        refine le_trans ?_ hJ
        have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
          (Set.finite_range _).bddAbove y
        refine (le_of_eq ?_).trans h
        exact Finset.sum_congr rfl fun x _ => by rw [mul_zero, pow_zero, mul_one, hD x y]
      have hcol : ∀ y, ∑ x, ‖z x‖ ^ 2 * d.D x y ≤ J * Real.sqrt F := fun y => by
        refine le_of_sq_le_sq ?_ (mul_nonneg hJ0 (Real.sqrt_nonneg _))
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun x => ‖z x‖ ^ 2 / Real.sqrt (d.mass x))
          (fun x => Real.sqrt (d.mass x) * d.D x y)
        have e1 : ∀ x, ‖z x‖ ^ 2 / Real.sqrt (d.mass x) * (Real.sqrt (d.mass x) * d.D x y) =
            ‖z x‖ ^ 2 * d.D x y := fun x => by
          have : Real.sqrt (d.mass x) ≠ 0 := (Real.sqrt_pos.2 (hmass x)).ne'
          field_simp
        have e2 : ∀ x, (‖z x‖ ^ 2 / Real.sqrt (d.mass x)) ^ 2 = ‖z x‖ ^ 4 / d.mass x :=
          fun x => by
          rw [div_pow, Real.sq_sqrt (hmass x).le]
          ring
        have e3 : ∀ x, (Real.sqrt (d.mass x) * d.D x y) ^ 2 = d.mass x * d.D x y ^ 2 :=
          fun x => by rw [mul_pow, Real.sq_sqrt (hmass x).le]
        simp only [e1, e2, e3, ← hFz] at h1
        refine h1.trans ?_
        rw [mul_pow, Real.sq_sqrt hF0]
        have hJJ : J ≤ J ^ 2 := le_self_pow₀ hJ1 two_ne_zero
        calc F * ∑ x, d.mass x * d.D x y ^ 2 ≤ F * J := mul_le_mul_of_nonneg_left (hJy y) hF0
          _ ≤ F * J ^ 2 := mul_le_mul_of_nonneg_left hJJ hF0
          _ = J ^ 2 * F := mul_comm _ _
      refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ y, ∑ x, ‖z y‖ ^ 2 * (‖z x‖ ^ 2 * d.D x y) ≤ A * (J * Real.sqrt F) := by
        rw [hAz, Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcol y) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) hK0)).trans_eq ?_
      ring
    have e : rateF d ξ = -F + dirDF d z ((d.C * d.Vc) *ᵥ z) +
        ∑ x, (2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
          ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2) / d.mass x := rfl
    have h5 : (1 / 3 + 6 * K * J) * (Real.sqrt F * A) ≤ C * (Real.sqrt F * A) :=
      mul_le_mul_of_nonneg_right hC3 (mul_nonneg (Real.sqrt_nonneg _) hA0)
    rw [e, mul_assoc C]
    linarith
  · -- the bracket of `F_a`
    have h1 : ∀ j, dirDF d z (dirN d ξ j) ^ 2 ≤
        16 * ‖∑ x, d.ξ j x * (w x * z x)‖ ^ 2 := fun j => by
      have e : ∑ x, star (u x) * dirN d ξ j x = -∑ x, d.ξ j x * (w x * z x) := by
        have h2 : dirN d ξ j = -(d.C *ᵥ (diagonal (d.ξ j) *ᵥ z)) := by
          rw [dirN, mulVec_mulVec]
        simp only [h2, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [hpair]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mulVec_diagonal]
        ring
      rw [hDF, e, Complex.neg_re, mul_pow, neg_sq]
      have h3 := pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_re_le_norm (∑ x, d.ξ j x * (w x * z x))) 2
      rw [sq_abs] at h3
      linarith
    have h2 : ∑ x, ‖w x * z x‖ ^ 2 / (d.m * d.mass x) =
        (∑ x, ‖w x‖ ^ 2 * ‖z x‖ ^ 2 / d.mass x) / d.m := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, div_div, mul_comm (d.mass x)]
      ring
    have h3 : ∑ x, ‖w x‖ ^ 2 * ‖z x‖ ^ 2 / d.mass x ≤ Ch ^ 2 * F ^ 2 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => ‖w x‖ ^ 2 / Real.sqrt (d.mass x))
        (fun x => ‖z x‖ ^ 2 / Real.sqrt (d.mass x))
      have e1 : ∀ x, ‖w x‖ ^ 2 / Real.sqrt (d.mass x) * (‖z x‖ ^ 2 / Real.sqrt (d.mass x)) =
          ‖w x‖ ^ 2 * ‖z x‖ ^ 2 / d.mass x := fun x => by
        rw [div_mul_div_comm, Real.mul_self_sqrt (hmass x).le]
      have e2 : ∀ (r : ℝ) x, (r ^ 2 / Real.sqrt (d.mass x)) ^ 2 = r ^ 4 / d.mass x :=
        fun r x => by
        rw [div_pow, Real.sq_sqrt (hmass x).le]
        ring
      simp only [e1, e2, ← hFz] at h4
      refine h4.trans ((mul_le_mul_of_nonneg_right hw4 hF0).trans_eq (by ring))
    have h5 : brF d ξ ≤ 16 * (K * ((Ch ^ 2 * F ^ 2) / d.m)) := by
      have h6 : brF d ξ ≤ ∑ j, 16 * ‖∑ x, d.ξ j x * (w x * z x)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => h1 j
      rw [← Finset.mul_sum] at h6
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (hnoise fun x => w x * z x).trans ?_
      rw [h2]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hm.le) hK0
    refine h5.trans ?_
    have e : 16 * (K * ((Ch ^ 2 * F ^ 2) / d.m)) = 16 * K * Ch ^ 2 / d.m * F ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC16 hm.le) (sq_nonneg _)

section StepHelpers

open ProbabilityTheory Anderson2D.Evol Anderson2D.Free Anderson2D.CommonJump Anderson2D.Warm
open Anderson2D.Lists Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-! ### Values, noise and generator of functions of the state -/

section Jet

open Filter Topology

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {f f' g g' : ℂ}
  {n n' : Site l → ℂ}

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem dirMove_sZ (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem dirMove_sS (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- A `C²` function has its own value, noise and generator. -/
private theorem dirMove_jet_self (γ : ℝ) (hF : ContDiffAt ℝ 2 F p) :
    step_Jet γ F p (F p) (noiseCoef γ F p) (gen γ F p) := ⟨hF, rfl, fun _ => rfl, rfl⟩

/-- The value, noise and generator may be rewritten. -/
private theorem dirMove_jet_eq (h : step_Jet γ F p f n g) (hf : f = f') (hn : ∀ j, n j = n' j)
    (hg : g = g') : step_Jet γ F p f' n' g' :=
  ⟨h.1, h.2.1.trans hf, fun j => (h.2.2.1 j).trans (hn j), h.2.2.2.trans hg⟩

/-- The noise and generator are determined by the function. -/
private theorem dirMove_jet_unique (h : step_Jet γ F p f n g) (h' : step_Jet γ F p f' n' g') :
    (∀ j, n j = n' j) ∧ g = g' :=
  ⟨fun j => (h.2.2.1 j).symm.trans (h'.2.2.1 j), h.2.2.2.symm.trans h'.2.2.2⟩

/-- A constant. -/
private theorem dirMove_jet_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    step_Jet γ (fun _ => c) p c (fun _ => 0) 0 :=
  ⟨contDiffAt_const, rfl, fun j => by simp [noiseCoef],
    by simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]⟩

/-- Only the germ at `p` matters. -/
private theorem dirMove_jet_congr (h : F =ᶠ[𝓝 p] G) (hF : step_Jet γ F p f n g) :
    step_Jet γ G p f n g :=
  ⟨hF.1.congr_of_eventuallyEq h.symm, h.symm.eq_of_nhds.trans hF.2.1,
    fun j => (loc_nz_congr γ h.symm j).trans (hF.2.2.1 j),
    (loc_gen_congr γ h.symm).trans hF.2.2.2⟩

/-- A sum of two functions. -/
private theorem dirMove_jet_add (hF : step_Jet γ F p f n g) (hG : step_Jet γ G p f' n' g') :
    step_Jet γ (fun q => F q + G q) p (f + f') (fun j => n j + n' j) (g + g') := by
  refine ⟨hF.1.add hG.1, by simp only [hF.2.1, hG.2.1], fun j => ?_, ?_⟩
  · change noiseCoef γ (fun q => F q + G q) p j = n j + n' j
    rw [← hF.2.2.1 j, ← hG.2.2.1 j]
    simp only [noiseCoef]
    rw [fderiv_fun_add ((dirMove_sZ hF.1).differentiableAt (by norm_num))
      ((dirMove_sZ hG.1).differentiableAt (by norm_num))]
    simp [mul_add]
  · rw [← hF.2.2.2, ← hG.2.2.2]
    simp only [gen]
    rw [deriv_fun_add (dirMove_sS hF.1) (dirMove_sS hG.1),
      show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
        from rfl, iteratedFDeriv_add_apply (dirMove_sZ hF.1) (dirMove_sZ hG.1)]
    simp only [add_apply, Finset.sum_add_distrib]
    ring

/-- A finite sum. -/
private theorem dirMove_jet_sum {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {f : ι → ℂ} {n : ι → Site l → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, step_Jet γ (F i) p (f i) (n i) (g i)) :
    step_Jet γ (fun q => ∑ i ∈ s, F i q) p (∑ i ∈ s, f i) (fun j => ∑ i ∈ s, n i j)
      (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dirMove_jet_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact dirMove_jet_add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- The product rule. -/
private theorem dirMove_jet_mul (hγ : 0 < γ) (hF : step_Jet γ F p f n g)
    (hG : step_Jet γ G p f' n' g') :
    step_Jet γ (fun q => F q * G q) p (f * f') (fun j => n j * f' + f * n' j)
      (g * f' + f * g' + ∑ j, n j * n' j) := by
  have h := gen_prod_rule hγ hF.1 hG.1
  refine ⟨hF.1.mul hG.1, by simp only [hF.2.1, hG.2.1], fun j => ?_, ?_⟩
  · rw [h.1 j, hF.2.1, hG.2.1, hF.2.2.1, hG.2.2.1]
  · rw [h.2, hF.2.1, hG.2.1, hF.2.2.2, hG.2.2.2]
    simp only [hF.2.2.1, hG.2.2.1]

/-- A constant multiple. -/
private theorem dirMove_jet_cmul (hγ : 0 < γ) (c : ℂ) (hF : step_Jet γ F p f n g) :
    step_Jet γ (fun q => c * F q) p (c * f) (fun j => c * n j) (c * g) :=
  dirMove_jet_eq (dirMove_jet_mul hγ (dirMove_jet_const γ c p) hF) rfl (fun j => by ring) (by simp)

/-- A real-linear function of `F`. -/
private theorem dirMove_jet_clm (L : ℂ →L[ℝ] ℂ) (hF : step_Jet γ F p f n g) :
    step_Jet γ (fun q => L (F q)) p (L f) (fun j => L (n j)) (L g) := by
  refine ⟨L.contDiff.contDiffAt.comp p hF.1, by simp only [hF.2.1], fun j => ?_, ?_⟩
  · change noiseCoef γ (fun q => L (F q)) p j = L (n j)
    rw [← hF.2.2.1 j]
    simp only [noiseCoef]
    have h := L.fderiv_comp_left ((dirMove_sZ hF.1).differentiableAt (by norm_num))
    simp only [Function.comp_def] at h
    rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]
  · rw [← hF.2.2.2]
    simp only [gen]
    have h1' : deriv (fun s => L (F (p.1, s))) p.2 = L (deriv (fun s => F (p.1, s)) p.2) :=
      (L.hasFDerivAt.comp_hasDerivAt p.2 (dirMove_sS hF.1).hasDerivAt).deriv
    have h2 := L.iteratedFDeriv_comp_left (dirMove_sZ hF.1) (i := 2) le_rfl
    simp only [Function.comp_def] at h2
    rw [h1', h2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

/-- A bilinear form `Lᵀ X R` with fixed vectors, from the jets of the entries of `X`. -/
private theorem dirMove_jet_bil (hγ : 0 < γ) {X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {M Gm : Matrix (Site l) (Site l) ℂ} {N : Site l → Matrix (Site l) (Site l) ℂ}
    (hX : ∀ x z, step_Jet γ (fun q => X q x z) p (M x z) (fun j => N j x z) (Gm x z))
    (L R : Site l → ℂ) :
    step_Jet γ (fun q => L ⬝ᵥ (X q *ᵥ R)) p (L ⬝ᵥ (M *ᵥ R)) (fun j => L ⬝ᵥ (N j *ᵥ R))
      (L ⬝ᵥ (Gm *ᵥ R)) := by
  have h := dirMove_jet_sum (γ := γ) (p := p) Finset.univ fun x _ =>
    dirMove_jet_cmul hγ (L x) (dirMove_jet_sum Finset.univ fun z _ =>
      dirMove_jet_mul hγ (hX x z) (dirMove_jet_const γ (R z) p))
  have e : (fun q => L ⬝ᵥ (X q *ᵥ R)) = fun q => ∑ x, L x * ∑ z, X q x z * R z := rfl
  rw [e]
  refine dirMove_jet_eq h ?_ (fun j => ?_) ?_
  · simp [dotProduct, mulVec]
  · simp [dotProduct, mulVec]
  · simp [dotProduct, mulVec]

end Jet
/-! ### The response of the resolvent -/

section Resp

open Filter Topology

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}

/-- `β` along a base branch: no noise and generator `−β`. -/
private theorem dirMove_jet_beta (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    step_Jet γ (fun q => (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ)) p
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) (fun _ => 0)
      (-(((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β : ℝ) : ℂ)) := by
  have ⟨_, hγ, hY, _, hν, hp, _, _⟩ := hst
  exact ⟨(loc_smooth (H0 := H0) hγ hY hν hp).2.2.2, rfl,
    fun j => (loc_resp hst j j j).2.2.1, (loc_resp hst 0 0 0).2.2.2.1⟩

/-- `C = RGR` with `R = diag √(βy)`. -/
private theorem dirMove_C_eq (d : RespData l) (hβ : 0 < d.β) :
    d.C = step_R d * d.G * step_R d := by
  ext x z
  have hs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = ((d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [step_R, mul_diagonal, diagonal_mul, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  simp only [RespData.C, of_apply]
  push_cast
  rw [← hs]
  ring

/-- The noise `−GR[ξ(j)]RG` and the drift `GR𝒱RG` of the resolvent along a base branch. -/
private theorem dirMove_jet_G (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    step_Jet γ (fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G x z)
        p ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G x z)
      (fun j => (-((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G *
          step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) *
        diagonal ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).ξ j) *
        (step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) * (Anderson2D.Stage.baseBranch H0 E γ Y ν
            p).G))) x z)
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G * step_R (Anderson2D.Stage.baseBranch H0 E γ Y
          ν p) *
        (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Vc *
        (step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) * (Anderson2D.Stage.baseBranch H0 E γ Y ν
            p).G)) x z) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _, _⟩ := hst
  have S := loc_smooth (H0 := H0) hγ hY hν hp
  have hyq : ∀ q ∈ U, ∀ x, 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x := fun q hq =>
    (loc_wardU hRS hγ hY hν hq).2.2
  have hβq : ∀ q : (Site l → ℝ) × ℝ, 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β := fun q => by
    change 0 < Y ^ 2 * (γ * Real.exp (-q.2))
    positivity
  have hUp : ∀ᶠ q in 𝓝 p, q ∈ U := hν.1.mem_nhds hp
  have jB := dirMove_jet_beta hst
  have jy : ∀ x, step_Jet γ (fun q => (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x : ℝ) : ℂ)) p
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ)
      (fun j => (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u j x).im : ℝ) : ℂ))
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).v x).im : ℝ) : ℂ) :=
    fun x => ⟨S.2.2.1 x, rfl, fun j => (loc_resp hst j x x).1, (loc_resp hst x x x).2.1⟩
  have jC : step_Jet γ (fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).C x z) p
      ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z)
      (fun j => (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Nxi j x z +
        ((((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u j x).im +
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u j z).im) / 2 : ℝ) *
              (Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z)
      (-(Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z +
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).C * (Anderson2D.Stage.baseBranch H0 E γ Y ν
              p).Vc *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).C) x z +
          ((((Anderson2D.Stage.baseBranch H0 E γ Y ν p).v x).im +
              ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).v z).im) / 2 -
            (∑ i, (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i x).im -
              ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i z).im) ^ 2) / 8 : ℝ) *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z +
          (∑ i, (((((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i x).im +
            ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Nxi i x z)) / 2) :=
    ⟨S.1 x z, rfl, fun j => (loc_resp hst j x z).2.2.2.2.1, (loc_resp hst 0 x z).2.2.2.2.2⟩
  set d := Anderson2D.Stage.baseBranch H0 E γ Y ν p with hd
  have hβ : 0 < d.β := hβq p
  have hy : ∀ x, 0 < d.y x := hyq p hp
  have hβc : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  obtain ⟨bi, hbi⟩ : ∃ b : ℂ, b = ((d.β⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  -- `β⁻¹`
  have jBi : step_Jet γ (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) p bi
      (fun _ => 0) bi := by
    have hs : ContDiffAt ℝ 2
        (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) p := by
      simp only [Complex.ofReal_inv]
      exact jB.1.inv hβc
    have h1 := dirMove_jet_mul hγ jB (dirMove_jet_self γ hs)
    have e : (fun q => (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ) *
        ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) = fun _ => 1 :=
            funext fun q => by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hβq q).ne', Complex.ofReal_one]
    rw [e] at h1
    have h2 := dirMove_jet_unique h1 (dirMove_jet_const γ 1 p)
    refine dirMove_jet_eq (dirMove_jet_self γ hs) hbi.symm (fun j => ?_) ?_
    · have h3 := h2.1 j
      simp only [zero_mul, zero_add] at h3
      exact (mul_eq_zero.1 h3).resolve_left hβc
    · have h3 := h2.2
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at h3
      rw [← hd, ← hbi] at h3
      have h4 : (d.β : ℂ) * (gen γ
          (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) p - bi) = 0 := by
        linear_combination h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hβc)
  -- `y^{-1/2}`
  have jσ : ∀ x, ∀ s : ℂ, s = (((Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) →
      step_Jet γ (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ)
          : ℂ)) p s
        (fun j => -s * ((d.u j x).im : ℂ) / 2)
        (s * (3 / 8 * (∑ j, ((d.u j x).im : ℂ) ^ 2) - ((d.v x).im : ℂ) / 2)) := by
    intro x s hs
    have hyr : ContDiffAt ℝ 2 (fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p (S.2.2.1 x)
    have hsm : ContDiffAt ℝ 2
        (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((hyr.sqrt (hy x).ne').inv (Real.sqrt_pos.2 (hy x)).ne')
    have j0 := dirMove_jet_self γ hsm
    have h1 := dirMove_jet_mul hγ (dirMove_jet_mul hγ j0 j0) (jy x)
    have e : (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ) *
        (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x : ℝ) : ℂ)) =ᶠ[𝓝 p] fun _ => 1 :=
      hUp.mono fun q hq => by
        have h0 := hyq q hq x
        beta_reduce
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h0.le,
          inv_mul_cancel₀ h0.ne', Complex.ofReal_one]
    have h2 := dirMove_jet_unique (dirMove_jet_congr e h1) (dirMove_jet_const γ 1 p)
    have hv : (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x))⁻¹ : ℝ) : ℂ) = s :=
        hs.symm
    have hsc : s ≠ 0 := by
      rw [hs]
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hy x)).ne')
    have hyc : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    rw [hv] at h2
    have hn : ∀ j, noiseCoef γ
        (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p j =
        -s * ((d.u j x).im : ℂ) / 2 := fun j => by
      have h3 := h2.1 j
      push_cast at h3
      have h4 : s * ((d.y x : ℝ) : ℂ) * (2 * noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j +
          s * ((d.u j x).im : ℂ)) = 0 := by
        push_cast
        linear_combination h3
      have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hsc hyc)
      linear_combination h5 / 2
    refine dirMove_jet_eq j0 hv hn ?_
    have h3 := h2.2
    have e1 : ∑ j, noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j *
        noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j =
        s ^ 2 / 4 * ∑ j, ((d.u j x).im : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hn]; ring
    have e2 : ∑ j, (noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j * s +
          s * noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p j)
              *
        ((d.y x * (d.u j x).im : ℝ) : ℂ) =
        -(s ^ 2 * ((d.y x : ℝ) : ℂ)) * ∑ j, ((d.u j x).im : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hn]
        push_cast
        ring
    rw [e1, e2] at h3
    have h4 : 2 * (s * ((d.y x : ℝ) : ℂ)) * (gen γ
        (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p -
        s * (3 / 8 * (∑ j, ((d.u j x).im : ℂ) ^ 2) - ((d.v x).im : ℂ) / 2)) = 0 := by
      rw [Complex.ofReal_mul (d.y x) ((d.v x).im)] at h3
      linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left
      (mul_ne_zero two_ne_zero (mul_ne_zero hsc hyc)))
  obtain ⟨sx, hsx⟩ : ∃ s : ℂ, s = (((Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨sz, hsz⟩ : ∃ s : ℂ, s = (((Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have h := dirMove_jet_mul hγ (dirMove_jet_mul hγ (dirMove_jet_mul hγ jBi (jσ x sx hsx))
    (jσ z sz hsz)) jC
  have e : (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y z))⁻¹ : ℝ) : ℂ) *
      (Anderson2D.Stage.baseBranch H0 E γ Y ν q).C x z) =ᶠ[𝓝 p]
          fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G x z :=
    hUp.mono fun q hq => by
      have hb : (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (hβq q).ne'
      have h1 : ((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hyq q hq x)).ne'
      have h2 : ((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y z) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hyq q hq z)).ne'
      simp only [RespData.C, of_apply, Complex.ofReal_inv]
      field_simp
  -- the matrix form
  have key : ∀ M : Matrix (Site l) (Site l) ℂ, bi * sx * sz * (d.C * M * d.C) x z =
      (d.G * step_R d * M * (step_R d * d.G)) x z := fun M => by
    have h1 : d.C * M * d.C =
        step_R d * (d.G * step_R d * M * (step_R d * d.G)) * step_R d := by
      rw [dirMove_C_eq d hβ]
      simp only [Matrix.mul_assoc]
    have h2 : ∀ A : Matrix (Site l) (Site l) ℂ, (step_R d * A * step_R d) x z =
        ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * A x z *
          ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) := fun A => by
      rw [step_R, mul_diagonal, diagonal_mul]
    have h3 : bi * sx * sz * (((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) *
        ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ)) = 1 := by
      have hb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
      have h4 : ((Real.sqrt (d.y x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
      have h5 : ((Real.sqrt (d.y z) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy z)).ne'
      rw [hbi, hsx, hsz, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
      push_cast
      field_simp
      linear_combination hb
    rw [h1, h2]
    linear_combination ((d.G * step_R d * M * (step_R d * d.G)) x z) * h3
  refine dirMove_jet_eq (dirMove_jet_congr e h) (by rw [hbi, hsx, hsz]; exact e.eq_of_nhds)
    (fun j => ?_) ?_
  · have h1 : ∀ (N C0 ax az : ℂ), ((0 * sx + bi * (-sx * ax / 2)) * sz +
        bi * sx * (-sz * az / 2)) * C0 + bi * sx * sz * (N + (ax + az) / 2 * C0) =
        bi * sx * sz * N := fun N C0 ax az => by ring
    have h2 := h1 (d.Nxi j x z) (d.C x z) ((d.u j x).im : ℂ) ((d.u j z).im : ℂ)
    push_cast
    rw [h2, RespData.Nxi, Matrix.neg_apply, Matrix.neg_apply, mul_neg, key]
  · rw [← key d.Vc]
    have s0 : ∑ j : Site l, (0 : ℂ) * (-sx * ((d.u j x).im : ℂ) / 2) = 0 := by simp
    have s1 : ∑ j, (0 * sx + bi * (-sx * ((d.u j x).im : ℂ) / 2)) *
        (-sz * ((d.u j z).im : ℂ) / 2) =
        bi * sx * sz / 4 * ∑ j, ((d.u j x).im : ℂ) * ((d.u j z).im : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ j, ((0 * sx + bi * (-sx * ((d.u j x).im : ℂ) / 2)) * sz +
          bi * sx * (-sz * ((d.u j z).im : ℂ) / 2)) *
        (d.Nxi j x z + (((d.u j x).im : ℂ) + ((d.u j z).im : ℂ)) / 2 * d.C x z) =
        -(bi * sx * sz / 2) * ((∑ j, ((d.u j x).im : ℂ) * d.Nxi j x z) +
            ∑ j, ((d.u j z).im : ℂ) * d.Nxi j x z) -
          bi * sx * sz * d.C x z / 4 * ((∑ j, ((d.u j x).im : ℂ) ^ 2) +
            2 * (∑ j, ((d.u j x).im : ℂ) * ((d.u j z).im : ℂ)) +
            ∑ j, ((d.u j z).im : ℂ) ^ 2) := by
      rw [Finset.mul_sum (a := (2 : ℂ)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s3 : ∑ i, (((d.u i x).im : ℂ) - ((d.u i z).im : ℂ)) ^ 2 =
        (∑ j, ((d.u j x).im : ℂ) ^ 2) - 2 * (∑ j, ((d.u j x).im : ℂ) * ((d.u j z).im : ℂ)) +
          ∑ j, ((d.u j z).im : ℂ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s4 : ∑ i, (((d.u i x).im : ℂ) + ((d.u i z).im : ℂ)) * d.Nxi i x z =
        (∑ j, ((d.u j x).im : ℂ) * d.Nxi j x z) + ∑ j, ((d.u j z).im : ℂ) * d.Nxi j x z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    push_cast
    rw [s0, s1, s2, s3, s4]
    ring

/-- `G` and `R` are symmetric along a base branch. -/
private theorem dirMove_G_symm (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Gᵀ = (Anderson2D.Stage.baseBranch H0 E γ Y ν p).G ∧
      (step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p))ᵀ =
          step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _, _⟩ := hst
  have hW := loc_wardU hRS hγ hY hν hp
  have hβ : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β := by
    change 0 < Y ^ 2 * (γ * Real.exp (-p.2))
    positivity
  set d := Anderson2D.Stage.baseBranch H0 E γ Y ν p with hd
  have hy : ∀ x, 0 < d.y x := hW.2.2
  refine ⟨?_, by rw [step_R, diagonal_transpose]⟩
  ext x z
  have hr0 : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have h1 := hW.1 x z
  rw [dirMove_C_eq d hβ, step_R, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul] at h1
  rw [transpose_apply]
  apply mul_left_cancel₀ (mul_ne_zero (hr0 x) (hr0 z))
  linear_combination h1

/-- `ξᵀ(GRMRG)ξ = zᵀMz` with `z = RGξ` for symmetric `G`, `R`. -/
private theorem dirMove_sandwich {G R M : Matrix (Site l) (Site l) ℂ} (hG : Gᵀ = G) (hR : Rᵀ = R)
    (v : Site l → ℂ) :
    v ⬝ᵥ ((G * R * M * (R * G)) *ᵥ v) = ((R * G) *ᵥ v) ⬝ᵥ (M *ᵥ ((R * G) *ᵥ v)) := by
  have h : G * R = (R * G)ᵀ := by rw [transpose_mul, hG, hR]
  rw [show G * R * M * (R * G) = G * R * (M * (R * G)) by simp only [Matrix.mul_assoc],
    ← mulVec_mulVec, dotProduct_mulVec, h, vecMul_transpose, ← mulVec_mulVec v M (R * G)]

/-- `A_v = Im(ξᵀGξ)` along a base branch: noise `−Im(zᵀ[ξ(j)]z)` and drift the rate `rateA`. -/
private theorem dirMove_jet_A (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (v : Site l → ℂ) :
    step_Jet γ
      (fun q => (((v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v)).im : ℝ) : ℂ)) p
      (((v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G *ᵥ v)).im : ℝ) : ℂ)
      (fun j => ((-(dirZ (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v ⬝ᵥ
        (diagonal ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).ξ j) *ᵥ
          dirZ (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v)).im : ℝ) : ℂ))
      ((rateA (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v : ℝ) : ℂ) := by
  have hγ := hst.2.1
  have hs := dirMove_G_symm hst
  have h := dirMove_jet_clm (Complex.ofRealCLM.comp Complex.imCLM)
    (dirMove_jet_bil hγ (fun x z => dirMove_jet_G hst x z) v v)
  have hR : Rmat (Anderson2D.Stage.baseBranch H0 E γ Y ν p) =
      step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) := rfl
  refine dirMove_jet_eq h rfl (fun j => ?_) ?_
  · change (((v ⬝ᵥ ((-_) *ᵥ v)).im : ℝ) : ℂ) = _
    rw [neg_mulVec, dotProduct_neg, Complex.neg_im, dirMove_sandwich hs.1 hs.2, dirZ, hR]
  · change (((v ⬝ᵥ (_ *ᵥ v)).im : ℝ) : ℂ) = _
    rw [dirMove_sandwich hs.1 hs.2, rateA, dirZ, hR]

/-- `F_v = ∑_x |w_x|⁴β/(β_p c_x)` with `w = R_pGξ`, `R` frozen at `p`: noise the derivative
`dirDF` along the noise of `z`, drift the rate `rateF`. -/
private theorem dirMove_jet_F (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (v : Site l → ℂ) :
    step_Jet γ
      (fun q => ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / (Anderson2D.Stage.baseBranch
          H0 E γ Y ν p).β *
        (‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) : ℝ) : ℂ) *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x‖ ^ 2) ^ 2 *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).mass x)⁻¹ : ℝ) : ℂ)) p
      ((Fq (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v : ℝ) : ℂ)
      (fun j => ((dirDF (Anderson2D.Stage.baseBranch H0 E γ Y ν p)
          (dirZ (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v)
        (dirN (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v j) : ℝ) : ℂ))
      ((rateF (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v : ℝ) : ℂ) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _, _⟩ := hst
  have jB := dirMove_jet_beta hst
  have jG := fun x z => dirMove_jet_G hst x z
  have hβ : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β := by
    change 0 < Y ^ 2 * (γ * Real.exp (-p.2))
    positivity
  set d := Anderson2D.Stage.baseBranch H0 E γ Y ν p with hd
  have hβc : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hR : Rmat d = step_R d := rfl
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  set z : Site l → ℂ := dirZ d v with hz
  -- the rows `w_x`
  have h1 : ∀ (x : Site l) (M : Matrix (Site l) (Site l) ℂ),
      r x * ((d.G * step_R d * M * (step_R d * d.G)) *ᵥ v) x = ((d.C * M) *ᵥ z) x := fun x M => by
    have h2 : step_R d * (d.G * step_R d * M * (step_R d * d.G)) =
        d.C * M * (step_R d * d.G) := by
      rw [dirMove_C_eq d hβ]
      simp only [Matrix.mul_assoc]
    rw [hz, dirZ, hR, mulVec_mulVec, ← h2, ← mulVec_mulVec v (step_R d), step_R,
      mulVec_diagonal]
  have jw : ∀ x, step_Jet γ (fun q => r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x)
      p (z x)
      (fun j => dirN d v j x) (((d.C * d.Vc) *ᵥ z) x) := fun x => by
    have h2 := dirMove_jet_cmul hγ (r x) (dirMove_jet_bil hγ jG (Pi.single x 1) v)
    simp only [single_one_dotProduct] at h2
    refine dirMove_jet_eq h2 ?_ (fun j => ?_) (h1 x d.Vc)
    · rw [hz, dirZ, hR, ← mulVec_mulVec, step_R, mulVec_diagonal]
    · rw [neg_mulVec, Pi.neg_apply, mul_neg, h1]
      rfl
  -- `|w_x|²`
  have hre : ∀ s t : ℂ, s * starRingEnd ℂ t + t * starRingEnd ℂ s =
      ((2 * (star t * s).re : ℝ) : ℂ) := fun s t => by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
      ring
  set σ : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hσ
  have hσa : ∀ c, σ c = starRingEnd ℂ c := fun c => rfl
  set na : Site l → Site l → ℝ := fun x j => 2 * (star (z x) * dirN d v j x).re with hna
  set ga : Site l → ℝ := fun x => 2 * (star (z x) * ((d.C * d.Vc) *ᵥ z) x).re +
    ∑ j, ‖dirN d v j x‖ ^ 2 with hga
  have ja : ∀ x, step_Jet γ (fun q => r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
        σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x)) p ((‖z x‖ ^ 2 : ℝ) : ℂ)
      (fun j => ((na x j : ℝ) : ℂ)) ((ga x : ℝ) : ℂ) := fun x => by
    refine dirMove_jet_eq (dirMove_jet_mul hγ (jw x) (dirMove_jet_clm σ (jw x))) ?_ (fun j => ?_) ?_
    · rw [hσa, Complex.mul_conj', ← Complex.ofReal_pow]
    · rw [hσa, hσa, hre]
    · have h3 : ∑ j, dirN d v j x * σ (dirN d v j x) =
          ((∑ j, ‖dirN d v j x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hσa, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h3, hσa, hσa, hre, hga, ← Complex.ofReal_add]
  have jaa : ∀ x, step_Jet γ (fun q => r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
        σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x) *
        (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
        σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x))) p (((‖z x‖ ^ 2) ^ 2 : ℝ)
            : ℂ)
      (fun j => ((2 * ‖z x‖ ^ 2 * na x j : ℝ) : ℂ))
      ((2 * ‖z x‖ ^ 2 * ga x + ∑ j, na x j ^ 2 : ℝ) : ℂ) := fun x => by
    refine dirMove_jet_eq (dirMove_jet_mul hγ (ja x) (ja x)) (by push_cast; ring)
      (fun j => by push_cast; ring) ?_
    have h3 : ∑ j, ((na x j : ℝ) : ℂ) * ((na x j : ℝ) : ℂ) = ((∑ j, na x j ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [h3]
    push_cast
    ring
  -- the factor `β`
  have jB1 : step_Jet γ (fun q => (d.β : ℂ)⁻¹ * (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ)
      : ℂ)) p 1
      (fun _ => 0) (-1) :=
    dirMove_jet_eq (dirMove_jet_cmul hγ _ jB) (inv_mul_cancel₀ hβc) (fun _ => mul_zero _)
      (by rw [mul_neg, inv_mul_cancel₀ hβc])
  have jsum := dirMove_jet_sum (γ := γ) (p := p) Finset.univ fun x _ =>
    dirMove_jet_cmul hγ (((d.mass x)⁻¹ : ℝ) : ℂ) (dirMove_jet_mul hγ jB1 (jaa x))
  have efun : (fun q => ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / d.β *
        (‖r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x‖ ^ 2) ^ 2 * (d.mass x)⁻¹ : ℝ)
            : ℂ)) =
      fun q => ∑ x, (((d.mass x)⁻¹ : ℝ) : ℂ) *
        ((d.β : ℂ)⁻¹ * (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ) *
        (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
          σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x) *
          (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
          σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x)))) := funext fun q => by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hσa, Complex.mul_conj', ← Complex.ofReal_pow]
    push_cast
    ring
  change step_Jet γ (fun q => ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / d.β *
    (‖r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x‖ ^ 2) ^ 2 * (d.mass x)⁻¹ : ℝ)
        : ℂ)) p _ _ _
  rw [efun]
  refine dirMove_jet_eq jsum ?_ (fun j => ?_) ?_
  · have e : Fq d v = ∑ x, ‖z x‖ ^ 4 / d.mass x := rfl
    rw [e, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  · rw [dirDF, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hna]
    push_cast
    ring
  · have e : rateF d v = ∑ x, (-(‖z x‖ ^ 2) ^ 2 + 2 * ‖z x‖ ^ 2 * ga x + ∑ j, na x j ^ 2) /
        d.mass x := by
      have e1 : Fq d v = ∑ x, ‖z x‖ ^ 4 / d.mass x := rfl
      rw [rateF, dirDF, e1, ← hz, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hga, hna]
      ring
    rw [e, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 : ∑ j : Site l, (0 : ℂ) * ((2 * ‖z x‖ ^ 2 * na x j : ℝ) : ℂ) = 0 := by simp
    rw [h3]
    push_cast
    ring

end Resp
/-! ### Derivative caps -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem dirMove_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem dirMove_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a sum. -/
private theorem dirMove_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem dirMove_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := dirMove_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The cap of a finite sum with bounded coefficients. -/
private theorem dirMove_cap_lin {ι : Type*} [Fintype ι] {U : Set E'} (hU : IsOpen U) {a : ι → ℝ}
    {V T N : ℝ} (ha : ∀ i, |a i| ≤ V) (hN : (Fintype.card ι : ℝ) ≤ N) {f : ι → E' → ℝ}
    (hV : 0 ≤ V) (hT : 0 ≤ T) (hf : ∀ i, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i, a i * f i q) (N * (8 * V * T)) := by
  have h := dirMove_cap_sum hU Finset.univ (f := fun i q => a i * f i q) (T := 8 * V * T)
    fun i _ => be_cap_mul hU (be_cap_const (by rw [Real.norm_eq_abs]; exact ha i)) (hf i)
  refine be_cap_mono h (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rwa [Finset.card_univ]

end Caps

section DirCaps

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T Y : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The caps of the real and imaginary parts of the resolvent. -/
private theorem dirMove_cap_reim (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).re) T ∧
      branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).im) T :=
  ⟨dirMove_cap_clm h.isOpen (h.cap_G a b) Complex.reCLM fun z => by
      rw [Complex.reCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm z,
    dirMove_cap_clm h.isOpen (h.cap_G a b) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z⟩

/-- The entries of `G(q)v` for a real vector, in terms of the unscaled resolvent. -/
private theorem dirMove_Gv (q : (Site l → ℝ) × ℝ) (v : Site l → ℝ) (x : Site l) :
    ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x =
      ((Y⁻¹ : ℝ) : ℂ) * ∑ z, ((v z : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z := by
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change ((Y⁻¹ : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z * ((v z : ℝ) : ℂ) = _
  ring

/-- `Im(ξᵀGξ)` along a base branch is `C³` with derivatives of order `0` to `3` at most `8T⁴`. -/
private theorem dirMove_cap_A (h : BaseExpand_Prim H0 E γ ν U V T)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) (v : Site l → ℝ)
    (hv : ∀ x z, |v x * v z * Y⁻¹| ≤ V) :
    branchStep_cap U
      (fun q => (realVec v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v)).im) (8 *
          T ^ 4) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have h1 := dirMove_cap_sum h.isOpen (Finset.univ : Finset (Site l)) fun x _ =>
    dirMove_cap_lin h.isOpen (a := fun z => v x * v z * Y⁻¹) (hv x) hN hV0 hT0
      fun z => (dirMove_cap_reim h x z).2
  refine dirMove_cap_congr h.isOpen (be_cap_mono h1 ?_) fun q _ => ?_
  · rw [Finset.card_univ]
    have h2 : (Fintype.card (Site l) : ℝ) * (V * (8 * V * T)) ≤ V * (V * (8 * V * T)) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h3 : V ^ 3 * T ≤ T ^ 3 * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV0 hVT 3) hT0
    nlinarith
  · rw [dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dirMove_Gv, realVec, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
      Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.im_ofReal_mul]
    ring

/-- `F_v` along a base branch is `C³` with derivatives of order `0` to `3` at most `2²⁹T¹⁵`. -/
private theorem dirMove_cap_F (h : BaseExpand_Prim H0 E γ ν U V T) (hγ : 0 < γ) (hY : 0 < Y)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) (v : Site l → ℝ) (hv : ∀ x, |v x| ≤ V)
    (hm : |1 / (γ * Y ^ 3)| ≤ V) (p : (Site l → ℝ) × ℝ)
    (hy : ∀ x, 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) :
    branchStep_cap U
      (fun q => ∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / (Anderson2D.Stage.baseBranch H0
          E γ Y ν p).β *
        (‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) : ℝ) : ℂ) *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x‖ ^ 2) ^ 2 *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).mass x)⁻¹) (2 ^ 29 * T ^ 15) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have hl : ∀ x, branchStep_cap U (fun q => ∑ z, v z * (baseBranch_G H0 E γ ν q x z).re)
      (8 * T ^ 3) ∧ branchStep_cap U (fun q => ∑ z, v z * (baseBranch_G H0 E γ ν q x z).im)
      (8 * T ^ 3) := fun x => by
    have e : V * (8 * V * T) ≤ 8 * T ^ 3 := by
      have : V * V ≤ T * T := mul_le_mul hVT hVT hV0 hT0
      nlinarith
    exact ⟨be_cap_mono (dirMove_cap_lin h.isOpen hv hN hV0 hT0
        fun z => (dirMove_cap_reim h x z).1) e,
      be_cap_mono (dirMove_cap_lin h.isOpen hv hN hV0 hT0
        fun z => (dirMove_cap_reim h x z).2) e⟩
  obtain ⟨S, hS⟩ : ∃ S : Site l → (Site l → ℝ) × ℝ → ℝ, S = fun x q =>
      (∑ z, v z * (baseBranch_G H0 E γ ν q x z).re) *
        (∑ z, v z * (baseBranch_G H0 E γ ν q x z).re) +
      (∑ z, v z * (baseBranch_G H0 E γ ν q x z).im) *
        (∑ z, v z * (baseBranch_G H0 E γ ν q x z).im) := ⟨_, rfl⟩
  have h1 : ∀ x, branchStep_cap U (S x) (2 ^ 10 * T ^ 6) := fun x => by
    have h2 := dirMove_cap_add h.isOpen (be_cap_mul h.isOpen (hl x).1 (hl x).1)
      (be_cap_mul h.isOpen (hl x).2 (hl x).2)
    rw [hS]
    refine be_cap_mono h2 (le_of_eq ?_)
    ring
  have h4 := dirMove_cap_sum h.isOpen (Finset.univ : Finset (Site l)) fun x _ =>
    be_cap_mul h.isOpen (be_cap_const (U := U) (c := 1 / (γ * Y ^ 3)) (T := V)
        (by rw [Real.norm_eq_abs]; exact hm))
      (be_cap_mul h.isOpen h.cap_beta (be_cap_mul h.isOpen (h1 x) (h1 x)))
  refine dirMove_cap_congr h.isOpen (be_cap_mono h4 ?_) fun q _ => ?_
  · rw [Finset.card_univ]
    have h2 : (Fintype.card (Site l) : ℝ) * V ≤ T * T :=
      mul_le_mul (hN.trans hVT) hVT hV0 hT0
    have h3 : (Fintype.card (Site l) : ℝ) * V * T ^ 13 ≤ T * T * T ^ 13 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    calc _ = 2 ^ 29 * ((Fintype.card (Site l) : ℝ) * V * T ^ 13) := by ring
      _ ≤ 2 ^ 29 * (T * T * T ^ 13) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 ^ 29 * T ^ 15 := by ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h5 : ‖((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x‖ ^ 2 =
        (Y⁻¹) ^ 2 * S x q := by
      rw [dirMove_Gv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, hS]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hrv : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    have hβ : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β := mul_pos (pow_pos hY 2) hrv
    have h6 : ‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β *
          (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) : ℝ) : ℂ) *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x‖ ^ 2 =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β * (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y
            x * ((Y⁻¹) ^ 2 * S x q) := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (mul_pos hβ (hy x)).le, h5]
    have h7 : (Anderson2D.Stage.baseBranch H0 E γ Y ν p).mass x =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β /
        (1 / (γ * Y)) * (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x ^ 2 := rfl
    have h8 : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β = Y ^ 2 * remVar γ q.2 := rfl
    rw [h6, h7, h8]
    have h9 := hy x
    field_simp

end DirCaps
/-! ### One truncated Gaussian step of a real function of the state -/

section OneStep

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem dirMove_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem dirMove_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := dirMove_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- The step variance is positive and at most the step length when `β_s ≤ 1`. -/
private theorem dirMove_vle {γ s s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ s ≤ 1) (hs : s < s') :
    0 < remVar γ s - remVar γ s' ∧ remVar γ s - remVar γ s' ≤ s' - s := by
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h3 : 0 < 1 - Real.exp (-(s' - s)) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -(s' - s) < 0)
    linarith
  rw [h2]
  exact ⟨mul_pos hb0 h3, by nlinarith⟩

section Affine

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem dirMove_iFD_affine (L : F →L[ℝ] G) (c : G) {X : G → H} {W : Set G}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

end Affine

/-- Slices of a real function of the state at fixed time: smoothness and derivatives. -/
private theorem dirMove_slice {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (s : ℝ) :
    ContDiffOn ℝ 3 (fun Z => f (Z, s)) {Z | (Z, s) ∈ U} ∧
    ∀ Z, (Z, s) ∈ U → ∀ i : ℕ, i ≤ 3 →
      iteratedFDeriv ℝ i (fun Z => f (Z, s)) Z =
        (iteratedFDeriv ℝ i f (Z, s)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) := by
  refine ⟨hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun Z hZ => hZ,
    fun Z hZ i hi => ?_⟩
  have e : ∀ Z' : Site l → ℝ, ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z' + (0, s) = (Z', s) :=
    fun Z' => by simp
  have h := dirMove_iFD_affine (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) (0, s) hU hf (x := Z)
    (by rw [e]; exact hZ) (i := i) (by exact_mod_cast hi)
  simp only [e] at h
  exact h

/-- The mass of the complement of the freeze set: `P(∃ y, |g_y| > x) ≤ N/x²`. -/
private theorem dirMove_tail {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 < x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤ Fintype.card ι / x ^ 2 := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    simpa using h
  have hval : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at hv
    simpa using hv.symm
  have hm : ∀ z : ι, MeasurePreserving (fun w : ι → ℝ => w z) (stdGauss ι) (gaussianReal 0 1) :=
    fun z => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) z
  have hi : ∀ z : ι, Integrable (fun w : ι → ℝ => w z ^ 2) (stdGauss ι) := fun z =>
    ((hm z).integrable_comp hsq.aestronglyMeasurable).2 hsq
  have hI : ∀ z : ι, ∫ w, w z ^ 2 ∂stdGauss ι = 1 := fun z => by
    have h1 := integral_map (μ := stdGauss ι) (hm z).measurable.aemeasurable
      ((hm z).map_eq ▸ hsq.aestronglyMeasurable)
    rw [(hm z).map_eq, hval] at h1
    exact h1.symm
  have hA : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const
  calc (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ =
        ∫ w, (gaussFreezeSet (ι := ι) x)ᶜ.indicator (fun _ => (1 : ℝ)) w ∂stdGauss ι := by
        rw [integral_indicator hA.compl]
        simp
    _ ≤ ∫ w, (∑ z, w z ^ 2) / x ^ 2 ∂stdGauss ι := by
        refine integral_mono ((integrable_const _).indicator hA.compl)
          ((integrable_finsetSum _ fun z _ => hi z).div_const _) fun w => ?_
        by_cases hw : w ∈ (gaussFreezeSet (ι := ι) x)ᶜ
        · rw [Set.indicator_of_mem hw]
          simp only [gaussFreezeSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hw
          obtain ⟨y, hy⟩ := hw
          change (1 : ℝ) ≤ (∑ z, w z ^ 2) / x ^ 2
          rw [one_le_div (by positivity)]
          have h1 : x ^ 2 ≤ w y ^ 2 := by
            rw [← sq_abs (w y)]
            exact pow_le_pow_left₀ hx.le hy.le 2
          exact h1.trans (Finset.single_le_sum (f := fun z => w z ^ 2) (fun z _ => sq_nonneg _)
            (Finset.mem_univ y))
        · rw [Set.indicator_of_notMem hw]
          positivity
    _ = Fintype.card ι / x ^ 2 := by
        rw [integral_div, integral_finsetSum _ fun z _ => hi z]
        simp [hI]

/-- The one-step Taylor error at truncation `v^{−1/12}`: at most `17281 d²v·t²`, `t = v^{1/12}`. -/
private theorem dirMove_err {d t : ℝ} (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1) :
    taylorErr d (t ^ 12) t⁻¹ ≤ 17281 * d ^ 2 * (t ^ 12 * t ^ 2) := by
  have hx1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have hs : Real.sqrt (t ^ 12) = t ^ 6 := by
    rw [show t ^ 12 = (t ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hv : (t ^ 12) ^ (3 / 2 : ℝ) = t ^ 18 := by
    rw [← Real.rpow_natCast t 12, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 18]
    norm_num
  have hd32 : d ^ (3 / 2 : ℝ) ≤ d ^ 2 := by
    rw [← Real.rpow_natCast d 2]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hd0 : 0 ≤ d ^ (3 / 2 : ℝ) := by positivity
  have hexp : Real.exp (-t⁻¹ ^ 2 / 2) ≤ 3840 * t ^ 10 := by
    have h1 := Real.pow_div_factorial_le_exp (t⁻¹ ^ 2 / 2) (by positivity) 5
    have h2 : (t⁻¹ ^ 2 / 2) ^ 5 / (Nat.factorial 5 : ℝ) = (3840 * t ^ 10)⁻¹ := by
      have : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [this]
      field_simp
      norm_num
    rw [h2] at h1
    rw [show -t⁻¹ ^ 2 / 2 = -(t⁻¹ ^ 2 / 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) h1).trans (by rw [inv_inv])
  have h18 : t ^ 18 ≤ t ^ 14 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h16 : t ^ 16 ≤ t ^ 14 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h12 : t ^ 12 ≤ t ^ 7 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  unfold taylorErr gaussTail
  rw [hs, hv]
  have e1 : d ^ (3 / 2 : ℝ) * t ^ 18 / 2 ≤ d ^ 2 * t ^ 14 / 2 := by
    have := mul_le_mul hd32 h18 (by positivity) (by positivity)
    linarith
  have e2 : t ^ 6 / t⁻¹ + t ^ 12 / 2 ≤ 3 / 2 * t ^ 7 := by
    rw [div_inv_eq_mul, show t ^ 6 * t = t ^ 7 by ring]
    linarith
  have e3 : d * (t⁻¹ + 1 + d) ≤ 3 * d ^ 2 * t⁻¹ := by
    have h0 : (0 : ℝ) ≤ d := by linarith
    have h1 : t⁻¹ + 1 + d ≤ 3 * (d * t⁻¹) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hx1)]
    calc d * (t⁻¹ + 1 + d) ≤ d * (3 * (d * t⁻¹)) := mul_le_mul_of_nonneg_left h1 h0
      _ = 3 * d ^ 2 * t⁻¹ := by ring
  have e4 : (t ^ 6 / t⁻¹ + t ^ 12 / 2) * (d * (t⁻¹ + 1 + d) * Real.exp (-t⁻¹ ^ 2 / 2)) ≤
      (3 / 2 * t ^ 7) * ((3 * d ^ 2 * t⁻¹) * (3840 * t ^ 10)) :=
    mul_le_mul e2 (mul_le_mul e3 hexp (Real.exp_pos _).le (by positivity)) (by positivity)
      (by positivity)
  have e5 : (3 / 2 * t ^ 7) * ((3 * d ^ 2 * t⁻¹) * (3840 * t ^ 10)) = 17280 * d ^ 2 * t ^ 16 := by
    field_simp
    ring
  have e6 : 17280 * d ^ 2 * t ^ 16 ≤ 17280 * d ^ 2 * t ^ 14 :=
    mul_le_mul_of_nonneg_left h16 (by positivity)
  have e7 : 0 ≤ d ^ 2 * t ^ 14 := by positivity
  rw [show t ^ 12 * t ^ 2 = t ^ 14 by ring]
  linarith

/-- The Laplacians of the slices at two times differ by at most `N K δ`. -/
private theorem dirMove_lap {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K δ : ℝ} (hK0 : 0 ≤ K) (hfd : ContDiffOn ℝ 3 f U)
    (hfb : ∀ q ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f q‖ ≤ K) {Z : Site l → ℝ} {s s' : ℝ}
    (hpU : (Z, s) ∈ U) (hqU : (Z, s') ∈ U)
    (hdiff : ‖((Z, s') : (Site l → ℝ) × ℝ) - (Z, s)‖ ≤ δ) :
    |laplacianAt (fun Z => f (Z, s')) Z - laplacianAt (fun Z => f (Z, s)) Z| ≤
      Fintype.card (Site l) * (K * δ) := by
  have hinl : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  have hD2 : ‖iteratedFDeriv ℝ 2 f (Z, s') - iteratedFDeriv ℝ 2 f (Z, s)‖ ≤ K * δ := by
    have hd : ∀ r ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) r := fun r hr =>
      (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt_iteratedFDeriv (by norm_cast)
    refine (hUc.norm_image_sub_le_of_norm_fderiv_le hd (C := K) (fun r hr => ?_) hpU hqU).trans
      (mul_le_mul_of_nonneg_left hdiff hK0)
    rw [norm_fderiv_iteratedFDeriv]
    exact hfb r hr 3 le_rfl
  have h1 : ∀ z : Site l → ℝ, ‖z‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (fun Z => f (Z, s')) Z (fun _ => z) -
        iteratedFDeriv ℝ 2 (fun Z => f (Z, s)) Z (fun _ => z)| ≤ K * δ := fun z hz => by
    rw [(dirMove_slice hU hfd s').2 Z hqU 2 (by norm_num),
      (dirMove_slice hU hfd s).2 Z hpU 2 (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [← _root_.sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)).trans hD2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hinl hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [laplacianAt, laplacianAt, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (K * δ) fun y _ => h1 _ ?_).trans (le_of_eq ?_)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [Pi.single, Function.update]
    split_ifs with h
    · subst h
      simp
    · simp
  · rw [nsmul_eq_mul, Finset.card_univ]

set_option maxHeartbeats 400000 in
-- one long estimate with many real-number inequalities
/-- One grid step of a real function `f` of the state with derivatives of order `0` to `3` at most
`K` on a convex open set, the draw truncated at `v^{−1/12}`: the mean change is the step length
`δ` times the generator, up to `2·10⁴N²Kδ^{7/6}`. -/
private theorem dirMove_mean {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hf : branchStep_cap U f K)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) {γ s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ p.2 ≤ 1)
    (hs : p.2 < s') (hs1 : s' - p.2 ≤ 1)
    (hball : ∀ Z, ‖Z - p.1‖ ≤ Real.sqrt (remVar γ p.2 - remVar γ s') *
      (remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ) → (Z, s') ∈ U)
    {g₀ : ℝ} (hg : gen γ (fun q => ((f q : ℝ) : ℂ)) p = ((g₀ : ℝ) : ℂ)) :
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) w
          ∂stdGauss (Site l) - (s' - p.2) * g₀| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * K * ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) := by
  obtain ⟨hK0, hfd, hfb⟩ := hf
  have hprob : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  set δ := s' - p.2 with hδ
  have hδ0 : 0 < δ := sub_pos.2 hs
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set v := remVar γ p.2 - remVar γ s' with hv
  have hvar : |v - remVar γ p.2 * δ| ≤ remVar γ p.2 * δ ^ 2 / 2 := dirMove_var γ hs.le hγ.le
  obtain ⟨hv0, hvδ⟩ : 0 < v ∧ v ≤ δ := dirMove_vle hγ hβ1 hs
  -- the scale `t = v^{1/12}`
  set t := v ^ (1 / 12 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hv0.le (hvδ.trans hs1) (by norm_num)
  have htv : t ^ 12 = v := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
    norm_num
  have hxt : v ^ (-(1 / 12) : ℝ) = t⁻¹ := by rw [ht, Real.rpow_neg hv0.le]
  have ht2 : t ^ 2 ≤ δ ^ (1 / 6 : ℝ) := by
    have : t ^ 2 = v ^ (1 / 6 : ℝ) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow hv0.le hvδ (by norm_num)
  rw [hxt] at hball ⊢
  set x := t⁻¹ with hx
  have hx1 : 1 ≤ x := (one_le_inv₀ ht0).2 ht1
  have hx0 : 0 < x := by linarith
  set e6 := δ ^ (1 / 6 : ℝ) with he6
  have he60 : 0 < e6 := Real.rpow_pos_of_pos hδ0 _
  set A : Set (Site l → ℝ) := gaussFreezeSet x with hA
  -- membership
  have hqU : (p.1, s') ∈ U := hball p.1 (by rw [sub_self, norm_zero]; positivity)
  have hpU : (p.1, p.2) ∈ U := hp
  have hsegU : ∀ r ∈ segment ℝ (p.1, p.2) (p.1, s'), r ∈ U := hUc.segment_subset hpU hqU
  -- the two slices
  obtain ⟨hF1, hF2⟩ := dirMove_slice hU hfd s'
  have hinl : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  set F : (Site l → ℝ) → ℝ := fun Z => f (Z, s') with hFdef
  have hU'o : IsOpen {Z : Site l → ℝ | (Z, s') ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hballF : Metric.closedBall p.1 (Real.sqrt v * x) ⊆ {Z : Site l → ℝ | (Z, s') ∈ U} :=
    fun Z hZ => hball Z (by rwa [Metric.mem_closedBall, dist_eq_norm] at hZ)
  have hT := gaussStep_taylor hU'o hF1 p.1 hv0.le hx1 hballF (K := K) fun Z hZ j hj => by
    have hj3 := (Finset.mem_Icc.1 hj).2
    rw [hF2 Z (hballF hZ) j hj3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hinl)).trans ?_
    exact hfb _ (hballF hZ) j hj3
  -- the time step at a fixed potential
  have hlapC : ∑ y : Site l, iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
      (fun _ => Pi.single y 1) = ((laplacianAt (fun Z => f (Z, p.2)) p.1 : ℝ) : ℂ) := by
    rw [laplacianAt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 :=
      ((hfd.contDiffAt (hU.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (by norm_num)
    have h2 := Complex.ofRealCLM.iteratedFDeriv_comp_left h1 (i := 2) le_rfl
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h2
    rw [h2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      Complex.ofRealCLM_apply]
    congr!
  have hcapC : ∀ r ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun q => ((f q : ℝ) : ℂ)) r‖ ≤ K :=
    fun r hr j hj => by
    have h2 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := r) (n := 3)
      (hfd.contDiffAt (hU.mem_nhds hr)) (i := j) (by exact_mod_cast hj)
    simp only [Function.comp_def, Complex.ofRealLI_apply] at h2
    rw [h2]
    exact hfb r hr j hj
  have hB := branch_step_taylor (X := fun q => ((f q : ℝ) : ℂ)) (W := U) (p := p) (q := (p.1, s'))
    (γ := γ) (K := K) (v := v) hU hUc (Complex.ofRealCLM.contDiff.comp_contDiffOn hfd) hp hqU
    (fun r hr => ⟨hcapC r hr 2 (by norm_num), hcapC r hr 3 le_rfl⟩) hγ.le hδ0.le hs1 hvar
  have hB' : |f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1| ≤
      3 * N * K * (δ * e6) := by
    have h1 : (((f (p.1, s') - f p - δ * g₀ +
        v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1 : ℝ)) : ℂ) =
        ((f (p.1, s') : ℝ) : ℂ) - ((f p : ℝ) : ℂ) - ((δ : ℝ) : ℂ) *
          gen γ (fun q => ((f q : ℝ) : ℂ)) p -
          fderiv ℝ (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 (p.1 - p.1) -
          (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
            (fun _ => p.1 - p.1) - (v : ℂ) * ∑ y : Site l, iteratedFDeriv ℝ 2
              (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 (fun _ => Pi.single y 1)) := by
      have h2 : iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
            (fun _ => p.1 - p.1) = 0 := by
        rw [sub_self]
        exact ContinuousMultilinearMap.map_zero _
      rw [hg, hlapC, h2, sub_self, map_zero]
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
    refine hB.trans ?_
    have h3 : δ ^ (3 / 2 : ℝ) ≤ δ * e6 := by
      rw [he6]
      nth_rewrite 2 [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hs1 (by norm_num)
    have h4 : 2 + N * remVar γ p.2 ≤ 3 * N := by nlinarith
    have h5 : ‖(p.1, s').1 - p.1‖ ^ 3 + δ ^ (3 / 2 : ℝ) = δ ^ (3 / 2 : ℝ) := by
      simp
    calc _ = (2 + N * remVar γ p.2) * K * (‖(p.1, s').1 - p.1‖ ^ 3 + δ ^ (3 / 2 : ℝ)) := rfl
      _ = (2 + N * remVar γ p.2) * K * δ ^ (3 / 2 : ℝ) := by rw [h5]
      _ ≤ 3 * N * K * (δ * e6) := by gcongr
  have hdiff : ‖((p.1, s') : (Site l → ℝ) × ℝ) - (p.1, p.2)‖ ≤ δ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos hδ0]
    exact max_le hδ0.le le_rfl
  have hlap : |laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1| ≤ N * (K * δ) :=
    dirMove_lap hU hUc hK0 hfd hfb hpU hqU hdiff
  have hD0 : |f (p.1, s') - f p| ≤ K * δ := by
    have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K)
      (fun r hr => (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num))
      (fun r hr => by
        rw [← norm_iteratedFDeriv_one]
        exact hfb r hr 1 (by norm_num)) hpU hqU
    rw [← Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left hdiff hK0)
  -- the truncated integral
  classical
  have hBpi : A = Set.univ.pi fun _ => Set.Icc (-x) x := by
    ext w
    simp only [hA, gaussFreezeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  have hAc : IsCompact A := hBpi ▸ isCompact_univ_pi fun _ => isCompact_Icc
  have hAm : MeasurableSet A := hAc.isClosed.measurableSet
  have hcont : ContinuousOn (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) A := by
    refine (hF1.continuousOn.comp (by fun_prop) fun w hw => hballF ?_).sub continuousOn_const
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg v)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0.le).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y) (Real.sqrt_nonneg v)
  have hint : Integrable (A.indicator fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1)
      (stdGauss (Site l)) :=
    (integrable_indicator_iff hAm).2 (ContinuousOn.integrableOn_compact hAc hcont)
  have hI1 : ∫ w, (if w ∈ A then F (p.1 + Real.sqrt v • w) else F p.1) ∂stdGauss (Site l) =
      ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) + F p.1 := by
    have e : (fun w => if w ∈ A then F (p.1 + Real.sqrt v • w) else F p.1) = fun w =>
        A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w + F p.1 := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw]
    rw [e, integral_add hint (integrable_const _), integral_const]
    simp
  have hI2 : ∫ w, A.indicator (fun w => f (p.1 + Real.sqrt v • w, s') - f p) w
        ∂stdGauss (Site l) =
      ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) + (1 - (stdGauss (Site l)).real Aᶜ) * (F p.1 - f p) := by
    have e : A.indicator (fun w => f (p.1 + Real.sqrt v • w, s') - f p) = fun w =>
        A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w +
          A.indicator (fun _ => F p.1 - f p) w := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw, hFdef]
    rw [e, integral_add hint ((integrable_const _).indicator hAm)]
    congr 1
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub hAm]
    ring
  rw [hI1, add_sub_cancel_right] at hT
  rw [hI2]
  set J := ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) with hJ
  have hP0 : 0 ≤ (stdGauss (Site l)).real Aᶜ := measureReal_nonneg
  have hP : (stdGauss (Site l)).real Aᶜ ≤ N * e6 := by
    refine (dirMove_tail hx0).trans ?_
    rw [hx, inv_pow, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left ht2 (by linarith)
  have hT' : |J - v / 2 * laplacianAt F p.1| ≤ K * (17281 * N ^ 2 * (δ * e6)) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have h1 := dirMove_err hN1 ht0 ht1
    rw [htv] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul hvδ ht2 (by positivity) hδ0.le
  have hL' : |v / 2 * (laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1)| ≤
      N ^ 2 * K * (δ * e6) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < v / 2)]
    have h1 : v / 2 ≤ e6 := by
      have h2 : δ ≤ e6 := by
        rw [he6]
        nth_rewrite 1 [← Real.rpow_one δ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ0 hs1 (by norm_num)
      linarith
    calc _ ≤ e6 * (N * (K * δ)) := mul_le_mul h1 hlap (abs_nonneg _) he60.le
      _ = N * (K * (δ * e6)) := by ring
      _ ≤ N ^ 2 * (K * (δ * e6)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
      _ = _ := by ring
  have hP' : |(stdGauss (Site l)).real Aᶜ * (F p.1 - f p)| ≤ N ^ 2 * K * (δ * e6) := by
    rw [abs_mul, abs_of_nonneg hP0]
    calc _ ≤ (N * e6) * (K * δ) := mul_le_mul hP hD0 (abs_nonneg _) (by positivity)
      _ = N * (K * (δ * e6)) := by ring
      _ ≤ N ^ 2 * (K * (δ * e6)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
      _ = _ := by ring
  have hB'' : |f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1| ≤
      3 * (N ^ 2 * K * (δ * e6)) := by
    refine hB'.trans ?_
    have : N * (K * (δ * e6)) ≤ N ^ 2 * (K * (δ * e6)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
    nlinarith
  have key : J + (1 - (stdGauss (Site l)).real Aᶜ) * (F p.1 - f p) - δ * g₀ =
      (J - v / 2 * laplacianAt F p.1) +
        v / 2 * (laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1) +
        (f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1) -
        (stdGauss (Site l)).real Aᶜ * (F p.1 - f p) := by
    simp only [hFdef]
    ring
  rw [key]
  have hpos : 0 ≤ N ^ 2 * K * (δ * e6) := by positivity
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hT' hL')) hB'')) hP').trans ?_
  nlinarith

end OneStep

/-- The mean of the increment of `f` and of its square over one truncated Gaussian step, from the
value, noise `n` and generator `g` of `f` at `p`. -/
private theorem dirMove_pair {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hK1 : 1 ≤ K) (hf : branchStep_cap U f K)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) {γ s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ p.2 ≤ 1)
    (hs : p.2 < s') (hs1 : s' - p.2 ≤ 1)
    (hball : ∀ Z, ‖Z - p.1‖ ≤ Real.sqrt (remVar γ p.2 - remVar γ s') *
      (remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ) → (Z, s') ∈ U)
    {n : Site l → ℝ} {g : ℝ}
    (hj : step_Jet γ (fun q => ((f q : ℝ) : ℂ)) p ((f p : ℝ) : ℂ) (fun j => ((n j : ℝ) : ℂ))
      (g : ℂ)) :
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) w
          ∂stdGauss (Site l) - (s' - p.2) * g| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
        ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) ∧
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => (f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) ^ 2) w
          ∂stdGauss (Site l) - (s' - p.2) * ∑ j, n j ^ 2| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
        ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) := by
  have hKK : K ≤ 32 * K ^ 2 := by nlinarith
  refine ⟨dirMove_mean hU hUc (be_cap_mono hf hKK) hp hγ hβ1 hs hs1 hball hj.2.2.2, ?_⟩
  have hfp : ‖-(f p)‖ ≤ K := by
    have := hf.2.2 p hp 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    rwa [norm_neg]
  have hc := dirMove_cap_add hU hf (be_cap_const (U := U) hfp)
  have h2 : branchStep_cap U (fun q => (f q + -(f p)) * (f q + -(f p))) (32 * K ^ 2) :=
    be_cap_mono (be_cap_mul hU hc hc) (le_of_eq (by ring))
  have j1 := dirMove_jet_add hj (dirMove_jet_const γ (-((f p : ℝ) : ℂ)) p)
  have j2 := dirMove_jet_mul hγ j1 j1
  have e : (fun q => (((f q + -(f p)) * (f q + -(f p)) : ℝ) : ℂ)) =
      fun q => (((f q : ℝ) : ℂ) + -((f p : ℝ) : ℂ)) * (((f q : ℝ) : ℂ) + -((f p : ℝ) : ℂ)) := by
    funext q
    push_cast
    ring
  have hg : gen γ (fun q => (((f q + -(f p)) * (f q + -(f p)) : ℝ) : ℂ)) p =
      ((∑ j, n j ^ 2 : ℝ) : ℂ) := by
    rw [e, j2.2.2.2, Complex.ofReal_sum]
    simp only [add_neg_cancel, mul_zero, zero_mul, zero_add, add_zero]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have h3 := dirMove_mean hU hUc h2 hp hγ hβ1 hs hs1 hball hg
  refine le_trans (le_of_eq ?_) h3
  congr 4
  funext w
  congr 1
  funext w
  ring
/-! ### The step at a node -/

section Node

/-- `Im(ξᵀu) = ∑_x Im d_x |u_x|²` for `(H − diag d)u = ξ`, `H` Hermitian and `ξ` real. -/
private theorem dirMove_dot_im {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (d u : Site l → ℂ) (v : Site l → ℝ) (h : (H - diagonal d) *ᵥ u = realVec v) :
    (realVec v ⬝ᵥ u).im = ∑ x, (d x).im * ‖u x‖ ^ 2 := by
  have h1 : star u ⬝ᵥ realVec v = star u ⬝ᵥ (H *ᵥ u) - star u ⬝ᵥ (diagonal d *ᵥ u) := by
    rw [← h, sub_mulVec, dotProduct_sub]
  have h2 : (star u ⬝ᵥ (H *ᵥ u)).im = 0 := hH.im_star_dotProduct_mulVec_self u
  have h3 : star u ⬝ᵥ (diagonal d *ᵥ u) = ∑ x, d x * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have h4 : (star u ⬝ᵥ realVec v).im = -(realVec v ⬝ᵥ u).im := by
    rw [dotProduct, dotProduct, Complex.im_sum, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [realVec, Complex.mul_im]
    ring
  have h5 := congrArg Complex.im h1
  rw [h4, Complex.sub_im, h2, h3, Complex.im_sum] at h5
  simp only [Complex.im_mul_ofReal] at h5
  linarith

/-- The Ward identity `‖RGξ‖² = Im(ξᵀGξ)` for real `ξ` at a positive root along a branch. -/
private theorem dirMove_ward_A {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hY : 0 < Y) (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {q : (Site l → ℝ) × ℝ}
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) (ν q)) (v : Site l → ℝ) :
    Rq (Anderson2D.Stage.baseBranch H0 E γ Y ν q) (realVec v) =
      (realVec v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v)).im := by
  have hrv : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  set P := fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) with hPdef
  set u := P⁻¹ *ᵥ realVec v with hu
  have hP : P = respHam' H0 q.1 -
      diagonal (fun x => (E : ℂ) + ((remVar γ q.2 : ℝ) : ℂ) * ν q x) := by
    ext i k
    simp only [hPdef, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hPu : (respHam' H0 q.1 - diagonal (fun x => (E : ℂ) +
      ((remVar γ q.2 : ℝ) : ℂ) * ν q x)) *ᵥ u = realVec v := by
    rw [← hP, hu, mulVec_mulVec, Matrix.mul_nonsing_inv P hr.1, one_mulVec]
  have h1 := dirMove_dot_im (hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (q.1 x)))) _ u v hPu
  have hG : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hGv : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v = ((Y⁻¹ : ℝ) : ℂ) • u := by
    rw [hG, smul_mulVec]
  have h2 : (realVec v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v)).im =
      Y⁻¹ * (realVec v ⬝ᵥ u).im := by
    rw [hGv, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul]
  rw [h2, h1, Finset.mul_sum, Rq, l2sq]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β = Y ^ 2 * remVar γ q.2 := rfl
  have e2 : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x = (ν q x).im / Y := by
    change (ν q x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have e3 : ((E : ℂ) + ((remVar γ q.2 : ℝ) : ℂ) * ν q x).im = remVar γ q.2 * (ν q x).im := by
    simp
  have h0 : 0 ≤ (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β * (Anderson2D.Stage.baseBranch H0 E γ Y
      ν q).y x := by
    rw [e1, e2]
    have := hr.2.2 x
    positivity
  rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hGv, Pi.smul_apply, smul_eq_mul, norm_mul,
    norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h0, e1, e2, e3]
  field_simp

/-- The polynomial size bounds hold with some exponent: finitely many positive numbers. -/
private theorem dirMove_poly {d : RespData l} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) :
    ∃ a, PolySize d 2 a := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have key : ∀ {t a : ℝ}, 0 < t → |Real.logb 2 t| ≤ a → (2 : ℝ) ^ (-a) ≤ t ∧ t ≤ 2 ^ a :=
    fun ht h => ⟨(Real.le_logb_iff_rpow_le h2 ht).1 (abs_le.1 h).1,
      (Real.logb_le_iff_le_rpow h2 ht).1 (abs_le.1 h).2⟩
  have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hs : 0 ≤ ∑ x, |Real.logb 2 (d.mass x)| := Finset.sum_nonneg fun x _ => abs_nonneg _
  refine ⟨|Real.logb 2 (Fintype.card (Site l))| + |Real.logb 2 d.m| +
    ∑ x, |Real.logb 2 (d.mass x)|, (key hN ?_).2, fun x => key (hc x) ?_, key hm ?_⟩
  · linarith [abs_nonneg (Real.logb 2 d.m)]
  · have := Finset.single_le_sum (f := fun x => |Real.logb 2 (d.mass x)|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    linarith [abs_nonneg (Real.logb 2 d.m), abs_nonneg (Real.logb 2 (Fintype.card (Site l)))]
  · linarith [abs_nonneg (Real.logb 2 (Fintype.card (Site l)))]

omit [NeZero l] in
/-- `Q = βG∘G` is unchanged when `G` is divided by `Y` and `β` is multiplied by `Y²`. -/
private theorem dirMove_analyticQ_smul {Y : ℝ} (hY : Y ≠ 0) (M : Matrix (Site l) (Site l) ℂ)
    (b : ℝ) : analyticQ (((Y⁻¹ : ℝ) : ℂ) • M) (Y ^ 2 * b) = analyticQ M b := by
  ext x z
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- One node under a cap `V`: a base matrix `H₀` with a positive root, the inverse bound `C₀`,
the field cap `V`, a real direction `v₀` and a step of length `δ` whose truncated draw stays in the
step ball. The root continues over the freeze set as a positive root, the increments of `A_v`, `F_v`
are at most `2²⁹T¹⁵` times the length of the step, and the means of the increments and of their
squares are `δ` times the rates up to `2·10⁴·2⁶³·V²T³⁰δ^{7/6}`, `T = (C_d + 16)V^{A+2}`. -/
private theorem dirMove_node (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ : ℝ) (Z : Site l → ℝ)
      (s s' : ℝ) (ν₀ : Site l → ℂ) (v₀ : Site l → ℝ),
    RealSym H0 → 0 < γ → 0 < Y → (l : ℝ) ^ 2 ≤ V → (remVar γ s)⁻¹ ≤ V →
    remVar γ s ≤ 1 → IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν₀ →
    InvBound (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀) C₀ → (∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V) →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) → s < s' → s' - s ≤ 1 →
    Real.sqrt (remVar γ s - remVar γ s') * (remVar γ s - remVar γ s') ^ (-(1 / 12) : ℝ) +
      (s' - s) < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ →
    (∀ x, |v₀ x| ≤ V) → (∀ x z, |v₀ x * v₀ z * Y⁻¹| ≤ V) → |1 / (γ * Y ^ 3)| ≤ V →
    let ξ := realVec v₀
    let d := Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀
    let v := remVar γ s - remVar γ s'
    let ν' : (Site l → ℝ) → Option (Site l → ℂ) := fun w =>
      baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν₀
    let X : (Site l → ℝ) → RespData l := fun w =>
      Anderson2D.Stage.baseData H0 E γ Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0)
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f =>
      ∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator f w ∂stdGauss (Site l)
    let err := 20000 * V ^ 2 * (2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30) *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ))
    let inc := 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 *
      (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s))
    (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)),
      (∃ ν₁, ν' w = some ν₁ ∧
        IsPositiveRoot (respHam' H0 (Z + Real.sqrt v • w)) E (remVar γ s') ν₁) ∧
      |Rq (X w) ξ - Rq d ξ| ≤ inc ∧ |Fq (X w) ξ - Fq d ξ| ≤ inc) ∧
    |I (fun w => Rq (X w) ξ - Rq d ξ) - (s' - s) * rateA d ξ| ≤ err ∧
    |I (fun w => (Rq (X w) ξ - Rq d ξ) ^ 2) - (s' - s) * brA d ξ| ≤ err ∧
    |I (fun w => Fq (X w) ξ - Fq d ξ) - (s' - s) * rateF d ξ| ≤ err ∧
    |I (fun w => (Fq (X w) ξ - Fq d ξ) ^ 2) - (s' - s) * brF d ξ| ≤ err := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  refine ⟨Cd, A, hCd, hA, ?_⟩
  intro l _ H0 E γ Y V ρ Z s s' ν₀ v₀ hH hγ hY hlV hβV hβ1 hroot hinv hcap hρ hρle hs hs1
    hball hv hvv hm ξ d v ν' X I err inc
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hlV
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    refine le_trans (le_of_eq ?_) hlV
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  -- the unscaled data have the same analytic matrix
  have hinv' : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)) C₀ := by
    have hh : 0 < d.h := div_pos (mul_pos (pow_pos hY 2) hb0) (by
      change 0 < 1 / (γ * Y)
      positivity)
    have hy : ∀ x, 0 < d.y x := fun x => by
      change 0 < (ν₀ x / (Y : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos (hroot.2.2 x) hY
    have h1 := (invBound_iff_opNormLe d C₀ hh hy).1 hinv
    refine (invBound_iff_opNormLe _ C₀ ?_ hroot.2.2).2 ?_
    · exact div_pos hb0 (one_div_pos.2 hγ)
    · have hG : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).G =
          (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ := rfl
      have hβ' : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).β = remVar γ s := rfl
      have hdG : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ := rfl
      have hdβ : d.β = Y ^ 2 * remVar γ s := rfl
      have e := dirMove_analyticQ_smul hY.ne'
        (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ (remVar γ s)
      rw [hG, hβ', ← e, ← hdG, ← hdβ]
      exact h1
  have hcap' : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)) V := hcap
  -- the branch
  obtain ⟨hbranch, hpU, hν0, hstepU, -, hderU⟩ :=
    hbr l H0 E γ V ρ (Z, s) ν₀ hH hγ hlV hβV hroot hinv' hcap' hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - Z‖ + |q.2 - s| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hr1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ V⁻¹ / 1000 := by
    have h1 : (1 : ℝ) / (1000 * C₀) ≤ 1 / 1000 :=
      one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hC₀)
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ / 1000 := by ring
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hVi0 : 0 < V⁻¹ := inv_pos.2 hV0
  have hρV : ρ ≤ V⁻¹ := by linarith
  have hds : ∀ q ∈ U, |q.2 - s| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - Z‖ + |q.2 - s| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ V⁻¹ / 1000 * 1 :=
      mul_le_mul hr1 (hρV.trans hVi) hρ.le (by positivity)
    linarith [norm_nonneg (q.1 - Z)]
  obtain ⟨hPr, -⟩ := be_prim (p := (Z, s)) (ν := ν) (U := U) hH hγ hlV hβV hroot hcap' hρV
    hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  have hUc : Convex ℝ U := (be_W (Z, s) (1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ)).2.1
  have hd : Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s) = d := by
    change Anderson2D.Stage.baseData H0 E γ Y (Z, s) (ν (Z, s)) = _
    rw [hν0]
  -- the state
  have hdm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hyd : ∀ x, 0 < d.y x := fun x => by
    change 0 < (ν₀ x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    have h1 := hyd x
    have h2 : 0 < d.β := mul_pos (pow_pos hY 2) hb0
    change 0 < d.β / d.m * d.y x ^ 2
    positivity
  obtain ⟨a, ha⟩ := dirMove_poly hdm hmass
  have hst : BranchState' H0 E γ Y a C₀ 2 ν U (Z, s) :=
    ⟨hH, hγ, hY, by norm_num, hbranch, hpU, by rw [hd]; exact hinv, by rw [hd]; exact ha⟩
  have hballU : ∀ Z', ‖Z' - Z‖ ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) → (Z', s') ∈ U :=
    fun Z' hZ' => by
    change ‖Z' - Z‖ + |s' - s| < _
    rw [abs_of_pos (sub_pos.2 hs)]
    exact (add_le_add_left hZ' _).trans_lt hball
  have hfrz : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      (Z + Real.sqrt v • w, s') ∈ U := fun w hw => by
    refine hballU _ ?_
    have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := by
      obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
      exact (abs_nonneg _).trans (hw a0)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y) (Real.sqrt_nonneg v)
  have hN2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hVT : V ≤ (Cd + 16) * V ^ (A + 2) := le_trans (le_self_pow₀ hV1 two_ne_zero) hPr.sq_le
  have hT1 : 1 ≤ (Cd + 16) * V ^ (A + 2) := hV1.trans hVT
  have hδ0 : 0 < s' - s := sub_pos.2 hs
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hT1)
  have hKA : 8 * ((Cd + 16) * V ^ (A + 2)) ^ 4 ≤ K := by
    rw [hK]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hT1 (by norm_num)) (by positivity)
      (by positivity)
  have herr : 20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) ≤ err := by
    have e : (32 : ℝ) * K ^ 2 = 2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30 := by
      rw [hK]
      ring
    have h1 : 0 ≤ (2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30 : ℝ) := by positivity
    have h2 : 0 ≤ (s' - s) * (s' - s) ^ (1 / 6 : ℝ) := by positivity
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1) h2
  -- `A_v` and `F_v` as real functions of the state
  set fA : (Site l → ℝ) × ℝ → ℝ := fun q =>
    (ξ ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ)).im with hfA
  set fF : (Site l → ℝ) × ℝ → ℝ := fun q =>
    ∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z,
        s)).β *
      (‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).β *
          (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).y x) : ℝ) : ℂ) *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ) x‖ ^ 2) ^ 2 *
      ((Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).mass x)⁻¹ with hfF
  have hcA : branchStep_cap U fA K :=
    be_cap_mono (dirMove_cap_A hPr hN v₀ hvv) hKA
  have hcF : branchStep_cap U fF K := by
    rw [hK]
    exact dirMove_cap_F hPr hγ hY hN v₀ hv hm (Z, s) (by rw [hd]; exact hyd)
  have hRq : ∀ q ∈ U, Rq (Anderson2D.Stage.baseBranch H0 E γ Y ν q) ξ = fA q := fun q hq =>
    dirMove_ward_A hH hY hγ (hPr.root q hq) v₀
  have hFq : ∀ q ∈ U, Fq (Anderson2D.Stage.baseBranch H0 E γ Y ν q) ξ = fF q := fun q hq => by
    have hb : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).β := by
      rw [hd]
      exact mul_pos (pow_pos hY 2) hb0
    have hbq : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β :=
      mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
    refine Finset.sum_congr rfl fun x _ => ?_
    have hyq : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x := by
      change 0 < (ν q x / (Y : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos ((hPr.root q hq).2.2 x) hY
    have hyp : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).y x := by rw [hd]; exact hyd x
    have hmq : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).mass x =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β /
        (1 / (γ * Y)) * (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x ^ 2 := rfl
    have hmp : (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).mass x =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).β /
        (1 / (γ * Y)) * (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).y x ^ 2 := rfl
    have h4 : ∀ c : ℝ, 0 ≤ c → ∀ u : ℂ,
        ‖((Real.sqrt c : ℝ) : ℂ) * u‖ ^ 4 = c ^ 2 * ‖u‖ ^ 4 := fun c hc u => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg c), show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc]
    have h5 : ((Rmat (Anderson2D.Stage.baseBranch H0 E γ Y ν q) *
        (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G) *ᵥ ξ) x =
        ((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x) : ℝ) : ℂ) *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ) x := by
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal]
    rw [h5, h4 _ (mul_pos hbq hyq).le, ← pow_mul, show 2 * 2 = 4 from rfl,
      h4 _ (mul_pos hb hyp).le, hmq, hmp]
    field_simp
  have hFd : Fq d ξ = fF (Z, s) := by rw [← hd]; exact hFq _ hpU
  have hRd : Rq d ξ = fA (Z, s) := by rw [← hd]; exact hRq _ hpU
  -- the two steps
  have jA := dirMove_jet_A hst ξ
  have jF := dirMove_jet_F hst ξ
  rw [hd] at jA jF
  have jA' : step_Jet γ (fun q => ((fA q : ℝ) : ℂ)) (Z, s) ((fA (Z, s) : ℝ) : ℂ)
      (fun j => ((-(dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ)).im : ℝ) : ℂ))
      ((rateA d ξ : ℝ) : ℂ) := by
    have e : ((fA (Z, s) : ℝ) : ℂ) = (((ξ ⬝ᵥ (d.G *ᵥ ξ)).im : ℝ) : ℂ) := by
      rw [← hd]
    rw [e]
    exact jA
  have jF' : step_Jet γ (fun q => ((fF q : ℝ) : ℂ)) (Z, s) ((fF (Z, s) : ℝ) : ℂ)
      (fun j => ((dirDF d (dirZ d ξ) (dirN d ξ j) : ℝ) : ℂ)) ((rateF d ξ : ℝ) : ℂ) := by
    rw [← hFd]
    have e : (fun q => ((fF q : ℝ) : ℂ)) = fun q =>
        ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / d.β *
          (‖((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) *
            ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ) x‖ ^ 2) ^ 2 * (d.mass x)⁻¹ : ℝ) : ℂ)
                := by
      funext q
      simp only [hfF, hd]
    rw [e]
    exact jF
  have PA := dirMove_pair hbranch.1 hUc hK1 hcA hpU (s' := s') hγ hβ1 hs hs1 hballU jA'
  have PF := dirMove_pair hbranch.1 hUc hK1 hcF hpU (s' := s') hγ hβ1 hs hs1 hballU jF'
  have hbrA : ∑ j, (-(dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ)).im) ^ 2 = brA d ξ :=
    Finset.sum_congr rfl fun j _ => neg_sq _
  rw [hbrA] at PA
  -- the integrands on the freeze set
  have hI : ∀ (φ ψ : (Site l → ℝ) → ℝ),
      (∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)), φ w = ψ w) →
      I φ = I ψ := fun φ ψ h => by
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
      by_cases hw : w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ))
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, h w hw]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw])
  have hXR : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      Rq (X w) ξ - Rq d ξ = fA (Z + Real.sqrt v • w, s') - fA (Z, s) := fun w hw => by
    have e : X w = Anderson2D.Stage.baseBranch H0 E γ Y ν (Z + Real.sqrt v • w, s') := rfl
    rw [hRd, ← hRq _ (hfrz w hw), e]
  have hXF : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      Fq (X w) ξ - Fq d ξ = fF (Z + Real.sqrt v • w, s') - fF (Z, s) := fun w hw => by
    have e : X w = Anderson2D.Stage.baseBranch H0 E γ Y ν (Z + Real.sqrt v • w, s') := rfl
    rw [hFd, ← hFq _ (hfrz w hw), e]
  have hinc : ∀ f : (Site l → ℝ) × ℝ → ℝ, branchStep_cap U f K →
      ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      |f (Z + Real.sqrt v • w, s') - f (Z, s)| ≤
        K * (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) := fun f hf w hw => by
    have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := by
      obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
      exact (abs_nonneg _).trans (hw a0)
    have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K)
      (fun r hr => (hf.2.1.contDiffAt (hPr.isOpen.mem_nhds hr)).differentiableAt (by norm_num))
      (fun r hr => by
        rw [← norm_iteratedFDeriv_one]
        exact hf.2.2 r hr 1 (by norm_num)) hpU (hfrz w hw)
    rw [← Real.norm_eq_abs]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK1))
    rw [Prod.mk_sub_mk, Prod.norm_mk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg v), Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs)]
    have hw' : ‖w‖ ≤ v ^ (-(1 / 12) : ℝ) := (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
      rw [Real.norm_eq_abs]
      exact hw y
    have h2 := mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg v)
    have h3 : 0 ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) := mul_nonneg (Real.sqrt_nonneg v) hx0
    exact max_le (by linarith) (by linarith)
  have hsome : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      ∃ ν₁, ν' w = some ν₁ ∧
        IsPositiveRoot (respHam' H0 (Z + Real.sqrt v • w)) E (remVar γ s') ν₁ := fun w hw => by
    refine ⟨ν (Z + Real.sqrt v • w, s'), ?_,
      hPr.root (Z + Real.sqrt v • w, s') (hfrz w hw)⟩
    change baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν₀ = some _
    exact (hstepU (Z + Real.sqrt v • w, s') (hfrz w hw)).1
  refine ⟨fun w hw => ⟨hsome w hw, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hXR w hw]
    simp only [inc, ← hK]
    exact hinc fA hcA w hw
  · rw [hXF w hw]
    simp only [inc, ← hK]
    exact hinc fF hcF w hw
  · rw [hI _ _ hXR]
    exact PA.1.trans herr
  · rw [hI _ (fun w => (fA (Z + Real.sqrt v • w, s') - fA (Z, s)) ^ 2)
      fun w hw => by rw [hXR w hw]]
    exact PA.2.trans herr
  · rw [hI _ _ hXF]
    exact PF.1.trans herr
  · rw [hI _ (fun w => (fF (Z + Real.sqrt v • w, s') - fF (Z, s)) ^ 2)
      fun w hw => by rw [hXF w hw]]
    exact PF.2.trans herr

end Node

/-! ### One step of the grid -/

omit [NeZero l] in
/-- A base matrix plus a real potential is real symmetric. -/
private theorem dirMove_sym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian ∧ ∀ x z, (respHam' H0 Z x z).im = 0 := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  simp only [respHam', Matrix.add_apply, diagonal_apply, Complex.add_im, hH.2 x z, zero_add]
  split_ifs <;> simp

/-- The base data at `Y = 1` with the root field are the data of the state. -/
private theorem dirMove_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    Anderson2D.Stage.baseData H0 E γ 1 p (rootField' H0 E γ p) = stateData' H0 E γ p := by
  simp only [Anderson2D.Stage.baseData, stateData', stateG', RespData.mk.injEq]
  refine ⟨by rw [mul_one], by rw [one_pow, one_mul],
    by rw [inv_one, Complex.ofReal_one, one_smul], funext fun x => ?_⟩
  rw [Complex.ofReal_one, div_one]

end StepHelpers

/-- One step of the grid for `D_a` and `F_a`, §25.4 [sub:common-path-4], with the draw cut at
`v^{−1/12}`: the root survives, the changes are small, and the means and second moments of the
increments are the step length times the rates up to `L^{−2}` times the step length. -/
theorem dirMove_good (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ : ℝ) : ∃ Ag ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T e b : ℝ) (m₀ : ℂ) (H0 : Matrix (Site l) (Site l) ℂ)
      (Z v₀ : Site l → ℝ) (s s' : ℝ), NatScale ε l u h E T → BaseMat H0 κ ((l : ℝ) ^ 2) →
      -(2 * Real.log h) ≤ s → s < s' →
      s' ≤ T - 2 * Real.log h → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
      (Z, s) ∈ rootDomain' H0 E (1 / u) → StateGood p m₀ e b (stateData' H0 E (1 / u) (Z, s)) →
      b ≤ T → ∑ x, v₀ x ^ 2 ≤ 1 →
      let ξ := realVec v₀
      let d := stateData' H0 E (1 / u) (Z, s)
      let v := remVar (1 / u) s - remVar (1 / u) s'
      let X : (Site l → ℝ) → RespData l := fun w =>
        stateData' H0 E (1 / u) (Z + Real.sqrt v • w, s')
      let I : ((Site l → ℝ) → ℝ) → ℝ := fun f =>
        ∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator f w ∂stdGauss (Site l)
      let r := (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
      (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)), (Z + Real.sqrt v • w, s') ∈
          rootDomain' H0 E (1 / u) ∧ |Rq (X w) ξ - Rq d ξ| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
          |Fq (X w) ξ - Fq d ξ| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
        |I (fun w => Rq (X w) ξ - Rq d ξ) - (s' - s) * rateA d ξ| ≤ r ∧
        |I (fun w => (Rq (X w) ξ - Rq d ξ) ^ 2) - (s' - s) * brA d ξ| ≤ r ∧
        |I (fun w => Fq (X w) ξ - Fq d ξ) - (s' - s) * rateF d ξ| ≤ r ∧
        |I (fun w => (Fq (X w) ξ - Fq d ξ) ^ 2) - (s' - s) * brF d ξ| ≤ r := by
  have h1q : 0 < 1 - p.q := by linarith [hq.2]
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = 1 / (1 - p.q) := ⟨_, rfl⟩
  have hC₀ : 1 ≤ C₀ := by
    rw [hC₀def, le_div_iff₀ h1q]
    linarith [hq.1]
  obtain ⟨Cd, A, hCd, hA, hnode⟩ := dirMove_node C₀ hC₀
  obtain ⟨c, hc, a₀, hcont⟩ := rootField_continuation' p.q hq.2 κ
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 20000 * 2 ^ 63 * (Cd + 16) ^ 30 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = 2 ^ 30 * (Cd + 16) ^ 15 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD'0 : 0 ≤ D' := by rw [hD']; positivity
  obtain ⟨Ag, hAg⟩ : ∃ Ag : ℝ,
      Ag = max (6 * (4 + (A + 2) * 30) + 200) (12 * (a₀ + 1) / 5) := ⟨_, rfl⟩
  have hAg1 : 6 * (4 + (A + 2) * 30) + 200 ≤ Ag := hAg ▸ le_max_left _ _
  have hAg2 : 12 * (a₀ + 1) / 5 ≤ Ag := hAg ▸ le_max_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4002 + 2000 * C₀ + D + D' + 1 / c := ⟨_, rfl⟩
  have hci : 0 ≤ 1 / c := (one_div_pos.2 hc).le
  have hM0 : 0 < M := by linarith
  have hM3 : 0 < M + 3 := by linarith
  refine ⟨Ag, 1 / (M + 3), one_div_pos.2 hM3, ?_⟩
  intro l _ u h E T e b m₀ H0 Z v₀ s s' hN hB hs0 hs hs' hδ hmem hS hbT hv₀ ξ d v X I r
  -- the scales
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hV] at hB hδ
  have hu1 : 1 ≤ u := hN.base.size
  have hu0 : 0 < u := by linarith
  have hh0 : 0 < h := hN.base.mesh.1
  have hh1 : h ≤ 1 := hN.base.mesh.2
  have huM : M + 3 ≤ u := by
    have h1 := hN.large
    rwa [one_div_one_div] at h1
  have hlog : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hTlog : (M + 3) * Real.log u ≤ T := by
    have h1 := hN.log_small
    rw [one_div_mul_eq_div, le_div_iff₀ hM3] at h1
    linarith
  have hTM : M + 3 ≤ T := (le_mul_of_one_le_right hM3.le hlog).trans hTlog
  have hT0 : 0 ≤ T := by linarith
  have hVh : Real.exp (8 * T) ≤ h ^ 2 * V := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hN.side.1 2
    rw [← Real.exp_natCast_mul, mul_pow, ← hV] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    push_cast
    ring
  have hV0 : 0 ≤ V := hV ▸ sq_nonneg _
  have hVe : Real.exp (8 * T) ≤ V :=
    hVh.trans (mul_le_of_le_one_left hV0 (pow_le_one₀ hh0.le hh1))
  have hVM : M ≤ V := by
    have h1 := Real.add_one_le_exp (8 * T)
    linarith
  have hVC : (4002 : ℝ) ≤ V := by linarith
  have hVC₀ : 2000 * C₀ < V := by linarith
  have hVD : D ≤ V := by linarith
  have hVD' : D' ≤ V := by linarith
  have hVc : 1 / c ≤ V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hVp : 0 < V := by linarith
  have heT : Real.exp T ≤ V := (Real.exp_le_exp.2 (by linarith)).trans hVe
  have huT : u ≤ Real.exp T := by
    refine (Real.log_le_iff_le_exp hu0).1 ?_
    have h1 := hN.log_small
    refine h1.trans (mul_le_of_le_one_left hT0 ?_)
    rw [div_le_one hM3]
    linarith
  have huV : u ≤ V := huT.trans heT
  have hlh : Real.log h ≤ 0 := Real.log_nonpos hh0.le hh1
  have hs00 : 0 ≤ s := by linarith
  have hes : Real.exp s * h ^ 2 ≤ Real.exp T := by
    have h1 : Real.exp (2 * Real.log h) = h ^ 2 := by
      rw [show (2 : ℝ) * Real.log h = ((2 : ℕ) : ℝ) * Real.log h by norm_num, Real.exp_natCast_mul,
        Real.exp_log hh0]
    rw [← h1, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hues : u * Real.exp s ≤ V := by
    have h1 : u * Real.exp s * h ^ 2 ≤ V * h ^ 2 := by
      rw [mul_assoc, mul_comm V]
      refine (mul_le_mul huT hes (by positivity) (Real.exp_pos _).le).trans (le_trans ?_ hVh)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    exact le_of_mul_le_mul_right h1 (pow_pos hh0 2)
  have hslog : s ≤ 1 + Real.log V := by
    have h1 := Real.log_le_log (Real.exp_pos _) hVh
    rw [Real.log_exp, Real.log_mul (pow_pos hh0 2).ne' hVp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  -- the state
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hγ1 : 1 / u ≤ 1 := by
    rw [div_le_one hu0]
    exact hu1
  have hb0 : 0 < remVar (1 / u) s := mul_pos hγ (Real.exp_pos _)
  have hb1 : remVar (1 / u) s ≤ 1 := by
    refine (mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))).trans hγ1
  have hbi : (remVar (1 / u) s)⁻¹ ≤ V := by
    have h1 : (remVar (1 / u) s)⁻¹ = u * Real.exp s := by
      rw [remVar, mul_inv, Real.exp_neg, inv_inv, one_div, inv_inv]
    rw [h1]
    exact hues
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀, ν₀ = rootField' H0 E (1 / u) (Z, s) := ⟨_, rfl⟩
  have hroot : IsPositiveRoot (respHam' H0 Z) E (remVar (1 / u) s) ν₀ := by
    obtain ⟨ν₁, q₁, hg⟩ := hmem
    rw [hν₀, (rootField_eq' (p := (Z, s)) hB.1 hg hγ).2]
    exact hg.1
  have hdb : Anderson2D.Stage.baseData H0 E (1 / u) 1 (Z, s) ν₀ = d := by
    rw [hν₀]
    exact dirMove_state H0 E (1 / u) (Z, s)
  have hdG : d.G = (fieldPencil (respHam' H0 Z) E (remVar (1 / u) s) ν₀)⁻¹ := by
    rw [hν₀]
    exact rfl
  have hdβ : d.β = remVar (1 / u) s := rfl
  have hdy : ∀ x, d.y x = (ν₀ x).im := fun x => by
    rw [hν₀]
    exact rfl
  have hy : ∀ x, 0 < d.y x := fun x => by
    rw [hdy]
    exact hroot.2.2 x
  have hdh : 0 < d.h := by
    have h1 : d.m = 1 / (1 / u) := rfl
    rw [RespData.h, h1, one_div_one_div, hdβ]
    exact div_pos hb0 hu0
  have hgap : OpNormLe (analyticQ d.G d.β) p.q := hS.gap
  have hinv : Anderson2D.Warm.InvBound (Anderson2D.Stage.baseData H0 E (1 / u) 1 (Z, s) ν₀) C₀ := by
    rw [hdb, hC₀def]
    exact (Anderson2D.Evol.invBound_iff_opNormLe d _ hdh hy).2 (dirRate_neumann hq hgap)
  have hcap : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := fun x => by
    have h1 : Real.log (2 + (‖d.G x x‖ + 1 / d.y x)) ≤ b := hS.cap x x
    have h2 : d.G x x = ν₀ x := by
      rw [hdG]
      exact (hroot.2.1 x).symm
    have h3 : 0 ≤ 1 / (ν₀ x).im := (one_div_pos.2 (hroot.2.2 x)).le
    rw [h2, hdy] at h1
    have h4 := (Real.log_le_iff_le_exp (by linarith [norm_nonneg (ν₀ x)])).1 h1
    linarith [Real.exp_le_exp.2 hbT]
  -- the direction
  have hv2 : ∀ x, v₀ x ^ 2 ≤ 1 := fun x =>
    (Finset.single_le_sum (f := fun z => v₀ z ^ 2) (fun z _ => sq_nonneg _)
      (Finset.mem_univ x)).trans hv₀
  have hv1 : ∀ x, |v₀ x| ≤ 1 := fun x =>
    abs_le_of_sq_le_sq (by rw [one_pow]; exact hv2 x) zero_le_one
  have hvV : ∀ x, |v₀ x| ≤ V := fun x => (hv1 x).trans hV1
  have hvv : ∀ x z, |v₀ x * v₀ z * (1 : ℝ)⁻¹| ≤ V := fun x z => by
    refine le_trans ?_ hV1
    rw [inv_one, mul_one, abs_mul]
    exact (mul_le_mul (hv1 x) (hv1 z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hmV : |1 / (1 / u * (1 : ℝ) ^ 3)| ≤ V := by
    rw [one_pow, mul_one, one_div_one_div, abs_of_pos hu0]
    exact huV
  -- powers of `V`
  have hVi : V ^ (-1 : ℝ) ≤ 1 / 4002 := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hVC
  have hVi0 : 0 < V ^ (-1 : ℝ) := Real.rpow_pos_of_pos hVp _
  have hV18 : 0 < V ^ (-18 : ℝ) := Real.rpow_pos_of_pos hVp _
  have hρ0 : 0 < V ^ (-19 : ℝ) := Real.rpow_pos_of_pos hVp _
  have hViC : 2 * V ^ (-1 : ℝ) < 1 / (1000 * C₀) := by
    have hC0 : 0 < C₀ := by linarith
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hVp (by positivity)]
    linarith
  have hρ : V ^ (-19 : ℝ) ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) := by
    have h1 : V ^ (-19 : ℝ) = V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := by
      rw [← Real.rpow_add hVp]
      norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) hV18.le
  have hAg38 : 38 ≤ Ag * (5 / 12) := by linarith
  have hAg0 : 0 ≤ Ag := by linarith
  have hδ0 : 0 < s' - s := sub_pos.2 hs
  have hδ1 : s' - s ≤ 1 :=
    hδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  obtain ⟨hv0, hvδ⟩ := dirMove_vle hγ hb1 hs
  change 0 < v at hv0
  change v ≤ s' - s at hvδ
  have hrad : Real.sqrt v * v ^ (-(1 / 12) : ℝ) = v ^ (5 / 12 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
    norm_num
  have hδ5 : s' - s ≤ (s' - s) ^ (5 / 12 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (s' - s)]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
  have hδA : (s' - s) ^ (5 / 12 : ℝ) ≤ V ^ (-(Ag * (5 / 12))) := by
    calc _ ≤ (V ^ (-Ag)) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hVp.le, neg_mul]
  have hvA : v ^ (5 / 12 : ℝ) ≤ (s' - s) ^ (5 / 12 : ℝ) :=
    Real.rpow_le_rpow hv0.le hvδ (by norm_num)
  have hball : Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s) <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * V ^ (-19 : ℝ) := by
    have h1 : (s' - s) ^ (5 / 12 : ℝ) ≤ V ^ (-1 : ℝ) * (V ^ (-18 : ℝ) * V ^ (-19 : ℝ)) := by
      refine hδA.trans ?_
      rw [← Real.rpow_add hVp, ← Real.rpow_add hVp]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num; linarith)
    have h2 := mul_lt_mul_of_pos_right hViC (mul_pos hV18 hρ0)
    rw [hrad]
    linarith
  obtain ⟨n1, n2, n3, n4, n5⟩ := hnode l H0 E (1 / u) 1 V (V ^ (-19 : ℝ)) Z s s' ν₀ v₀ hB.1 hγ
    one_pos hV.ge hbi hb1 hroot hinv hcap hρ0 hρ hs hδ1 hball hvV hvv hmV
  rw [hdb] at n1 n2 n3 n4 n5
  have n1' : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      (∃ ν₁, baseStep H0 E (1 / u) (V ^ (-19 : ℝ)) (Z + Real.sqrt v • w, s') ν₀ = some ν₁ ∧
        IsPositiveRoot (respHam' H0 (Z + Real.sqrt v • w)) E (remVar (1 / u) s') ν₁) ∧
      |Rq (Anderson2D.Stage.baseData H0 E (1 / u) 1 (Z + Real.sqrt v • w, s')
          ((baseStep H0 E (1 / u) (V ^ (-19 : ℝ)) (Z + Real.sqrt v • w, s') ν₀).getD 0)) ξ -
          Rq d ξ| ≤ 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 *
            (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) ∧
      |Fq (Anderson2D.Stage.baseData H0 E (1 / u) 1 (Z + Real.sqrt v • w, s')
          ((baseStep H0 E (1 / u) (V ^ (-19 : ℝ)) (Z + Real.sqrt v • w, s') ν₀).getD 0)) ξ -
          Fq d ξ| ≤ 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 *
            (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) := n1
  -- the root at the new node
  have hgapped : IsGappedRoot (respHam' H0 Z) E (remVar (1 / u) s) p.q ν₀ := by
    refine ⟨hroot, hq.1, hq.2, ?_⟩
    rw [← hdG]
    exact hgap
  have hnew : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      (Z + Real.sqrt v • w, s') ∈ rootDomain' H0 E (1 / u) ∧
      Anderson2D.Stage.baseData H0 E (1 / u) 1 (Z + Real.sqrt v • w, s')
        ((baseStep H0 E (1 / u) (V ^ (-19 : ℝ)) (Z + Real.sqrt v • w, s') ν₀).getD 0) = X w := by
    intro w hw
    obtain ⟨ν₁, hν₁, hpos⟩ := (n1' w hw).1
    have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := Real.rpow_nonneg hv0.le _
    have hsmall : (s' - s) ^ (5 / 12 : ℝ) ≤ c * V ^ (-a₀) := by
      have h1 : V ^ (-(a₀ + 1)) = V⁻¹ * V ^ (-a₀) := by
        rw [← Real.rpow_neg_one V, ← Real.rpow_add hVp]
        congr 1
        ring
      have h2 : V⁻¹ ≤ c := by
        refine inv_le_of_inv_le₀ hc ?_
        rw [← one_div]
        exact hVc
      refine hδA.trans ((Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans
        (h1.trans_le ?_))
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hVp.le _)
    have hZ : ‖Z + Real.sqrt v • w - Z‖ ≤ c * V ^ (-a₀) := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v)]
      have h1 : ‖w‖ ≤ v ^ (-(1 / 12) : ℝ) := (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
        rw [Real.norm_eq_abs]
        exact hw y
      refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg v)).trans ?_
      rw [hrad]
      exact hvA.trans hsmall
    have hsd : |s' - s| ≤ c * V ^ (-a₀) := by
      rw [abs_of_pos hδ0]
      exact hδ5.trans hsmall
    have hEb : |E| ≤ 4 := by
      have h1 := hN.base.energy
      have h2 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
      exact abs_le.2 ⟨by linarith [h1.1], h1.2⟩
    have huγ : 1 / (1 / u) ≤ V := by
      rw [one_div_one_div]
      exact huV
    obtain ⟨hmem', hgap'⟩ := hcont l H0 E (1 / u) V s Z ν₀ hB hEb hγ hγ1 hV1 huγ hV.ge hs00 hslog
      hgapped hcap (Z + Real.sqrt v • w) s' hZ hsd
    refine ⟨hmem', ?_⟩
    have hr' : IsPositiveRoot (respHam' H0 (Z + Real.sqrt v • w)) E (remVar (1 / u) s')
        (rootField' H0 E (1 / u) (Z + Real.sqrt v • w, s')) := by
      obtain ⟨ν₂, q₂, hg₂⟩ := hmem'
      rw [(rootField_eq' (p := (Z + Real.sqrt v • w, s')) hB.1 hg₂ hγ).2]
      exact hg₂.1
    have hsym := dirMove_sym hB.1 (Z + Real.sqrt v • w)
    have heq : ν₁ = rootField' H0 E (1 / u) (Z + Real.sqrt v • w, s') :=
      positiveRoot_unique hsym.1 hsym.2 (mul_pos hγ (Real.exp_pos _))
        (q := (1 + p.q) / 2) ⟨by linarith [hq.1], by linarith [hq.2]⟩ hr' hgap' hpos
    rw [hν₁, Option.getD_some, heq]
    exact dirMove_state H0 E (1 / u) (Z + Real.sqrt v • w, s')
  -- the errors
  have herr : 20000 * V ^ 2 * (2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30) *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) ≤ (s' - s) * V ^ (-(1 : ℝ)) := by
    have h1 : (s' - s) ^ (1 / 6 : ℝ) ≤ V ^ (-(4 + (A + 2) * 30)) := by
      calc _ ≤ (V ^ (-Ag)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
        _ = V ^ (-Ag * (1 / 6)) := (Real.rpow_mul hVp.le _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : (V ^ (A + 2)) ^ 30 = V ^ ((A + 2) * 30) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hVp.le]
      norm_num
    have h3 : V ^ 2 * V ^ ((A + 2) * 30) * V ^ (-(4 + (A + 2) * 30)) = V ^ (-1 : ℝ) * V⁻¹ := by
      rw [← Real.rpow_natCast V 2, ← Real.rpow_neg_one V, ← Real.rpow_add hVp,
        ← Real.rpow_add hVp, ← Real.rpow_add hVp]
      congr 1
      push_cast
      ring
    have h4 : D * V⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hVp]
      exact hVD
    calc _ = (s' - s) * (D * (V ^ 2 * V ^ ((A + 2) * 30)) * (s' - s) ^ (1 / 6 : ℝ)) := by
          rw [mul_pow, h2, hD]
          ring
      _ ≤ (s' - s) * (D * (V ^ 2 * V ^ ((A + 2) * 30)) * V ^ (-(4 + (A + 2) * 30))) := by
          gcongr
      _ = (s' - s) * ((D * V⁻¹) * V ^ (-1 : ℝ)) := by
          rw [mul_assoc D, h3]
          ring
      _ ≤ (s' - s) * (1 * V ^ (-1 : ℝ)) := by gcongr
      _ = _ := by rw [one_mul]
  have hincV : 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 *
      (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) ≤ V ^ (-(1 : ℝ)) := by
    have h1 : (s' - s) ^ (5 / 12 : ℝ) ≤ V ^ (-(2 + (A + 2) * 15)) :=
      hδA.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
    have h2 : Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s) ≤ 2 * (s' - s) ^ (5 / 12 : ℝ) := by
      rw [hrad, two_mul]
      exact add_le_add hvA hδ5
    have h4 : (V ^ (A + 2)) ^ 15 = V ^ ((A + 2) * 15) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hVp.le]
      norm_num
    have h5 : V ^ ((A + 2) * 15) * V ^ (-(2 + (A + 2) * 15)) = V⁻¹ * V ^ (-1 : ℝ) := by
      rw [← Real.rpow_neg_one V, ← Real.rpow_add hVp, ← Real.rpow_add hVp]
      congr 1
      ring
    have h6 : D' * V⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hVp]
      exact hVD'
    have h8 : 0 ≤ 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 := by positivity
    calc _ ≤ 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 * (2 * V ^ (-(2 + (A + 2) * 15))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)) h8
      _ = D' * (V ^ ((A + 2) * 15) * V ^ (-(2 + (A + 2) * 15))) := by
          rw [mul_pow, h4, hD']
          ring
      _ = (D' * V⁻¹) * V ^ (-1 : ℝ) := by
          rw [h5, mul_assoc]
      _ ≤ 1 * V ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right h6 hVi0.le
      _ = _ := one_mul _
  have hr : r = (s' - s) * V ^ (-(1 : ℝ)) := by rw [hV]
  have hI : ∀ (φ ψ : (Site l → ℝ) → ℝ),
      (∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)), φ w = ψ w) → I φ = I ψ :=
    fun φ ψ hφ => by
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ))
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, hφ w hw]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw])
  rw [← hV, hr]
  refine ⟨fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, m2, m3⟩ := n1' w hw
    obtain ⟨k1, k2⟩ := hnew w hw
    rw [k2] at m2 m3
    exact ⟨k1, m2.trans hincV, m3.trans hincV⟩
  · rw [hI (fun w => Rq (X w) ξ - Rq d ξ) _ fun w hw => by rw [← (hnew w hw).2]]
    exact n2.trans herr
  · rw [hI (fun w => (Rq (X w) ξ - Rq d ξ) ^ 2) _ fun w hw => by rw [← (hnew w hw).2]]
    exact n3.trans herr
  · rw [hI (fun w => Fq (X w) ξ - Fq d ξ) _ fun w hw => by rw [← (hnew w hw).2]]
    exact n4.trans herr
  · rw [hI (fun w => (Fq (X w) ξ - Fq d ξ) ^ 2) _ fun w hw => by rw [← (hnew w hw).2]]
    exact n5.trans herr

end AndersonEdge
