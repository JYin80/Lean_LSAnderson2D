module

public import AndersonEdge.Stage.UnitFrame
public import Anderson2D.Return.JumpGrid

/-!
# The local Poincaré inequality over a frame record (§18.2 [inw:12.2])

The states of the joins of the warm stage have `h = h₀e^{−s}` with `h₀ = Y³γ/u`. At a free root of
the variance `γ`, the local Poincaré inequality follows from the lower bound of (17.4) [eq:W4] for
the free multiplier and from the incoming form inequality `𝓛 ≽ 𝓛̄_s/2`, with the constant
`6400/c_f + 800`. The reference form `𝓛̄_s` is positive semidefinite, decreasing in `s` and has a
spectral gap on a fixed torus.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

open Anderson2D.Fourier

variable {l : ℕ} [NeZero l]

/-! ### Fourier identities on the torus -/

private theorem bjp_phase_comm (k x : Site l) : phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private theorem bjp_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem bjp_phase_neg (k x : Site l) :
    phase l k (-x) = starRingEnd ℂ (phase l k x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj, map_mul]

private theorem bjp_phase_norm (k x : Site l) : ‖phase l k x‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

private theorem bjp_l2 : (0 : ℝ) < (l : ℝ) ^ 2 := by
  have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  positivity

/-- Parseval for the characters: `Σ_k |Σ_x f_x e^{ik·x}|² = l² Σ_x f_x²`. -/
private theorem bjp_parseval (f : Site l → ℝ) :
    ∑ k : Site l, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have h := sum_norm_sq_fourier (L := l) (fun k => (f k : ℂ)) 0
  have e : ∀ b : Site l, ‖((l : ℂ) ^ 2)⁻¹ * ∑ k, phase l k (0 - b) * (f k : ℂ)‖ ^ 2 =
      (((l : ℝ) ^ 2)⁻¹) ^ 2 * ‖∑ x, (f x : ℂ) * phase l (-b) x‖ ^ 2 := by
    intro b
    have hs : ∑ k, phase l k (0 - b) * (f k : ℂ) = ∑ x, (f x : ℂ) * phase l (-b) x :=
      Finset.sum_congr rfl fun x _ => by rw [zero_sub, mul_comm, bjp_phase_comm]
    rw [hs, norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast]
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.neg (Site l))
    (fun b => ‖∑ x, (f x : ℂ) * phase l (-b) x‖ ^ 2)
    (fun k => ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) fun _ => rfl] at h
  have e2 : ∑ k : Site l, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 = ((l : ℝ) ^ 2) ^ 2 *
      ((((l : ℝ) ^ 2)⁻¹) ^ 2 * ∑ k : Site l, ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
    field_simp
  rw [e2, h]
  field_simp

/-- Parseval for a translation difference:
`Σ_x (f(x + v) − f(x))² = l⁻²Σ_k |e^{ik·v} − 1|²|f̂_k|²`. -/
private theorem bjp_diff_parseval (f : Site l → ℝ) (v : Site l) :
    ∑ x, (f (x + v) - f x) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
  have h1 : ∀ k : Site l, ∑ x, ((f (x + v) - f x : ℝ) : ℂ) * phase l k x =
      (phase l k (-v) - 1) * ∑ x, (f x : ℂ) * phase l k x := by
    intro k
    have h2 : ∑ x, (f (x + v) : ℂ) * phase l k x =
        phase l k (-v) * ∑ x, (f x : ℂ) * phase l k x := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun x => ?_
      have : phase l k x = phase l k (x + v) * phase l k (-v) := by
        rw [← bjp_phase_add, add_neg_cancel_right]
      simp only [Equiv.coe_addRight]
      rw [this]
      ring
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h2]
    ring
  have h := bjp_parseval (fun x => f (x + v) - f x)
  have hn : ∀ k : Site l, ‖phase l k (-v) - 1‖ = ‖phase l k v - 1‖ := fun k => by
    rw [bjp_phase_neg, show (starRingEnd ℂ) (phase l k v) - 1 = starRingEnd ℂ (phase l k v - 1) by
      simp, RCLike.norm_conj]
  simp only [h1, norm_mul, hn, mul_pow] at h
  rw [h]
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

/-! ### The window of range `4ℓ` -/

private theorem bjp_cd_eq (j : ZMod l) :
    j = ((cyclicDist j 0 : ℕ) : ZMod l) ∨ j = -((cyclicDist j 0 : ℕ) : ZMod l) := by
  unfold cyclicDist
  rcases le_total (j - 0).val (0 - j).val with h | h
  · left
    rw [min_eq_left h, sub_zero, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, zero_sub, ZMod.natCast_zmod_val, neg_neg]

/-- One coordinate: `#{j : |j| ≤ R} ≤ 2(R + 1)`. -/
private theorem bjp_count_cd (R : ℝ) (hR : 0 ≤ R) :
    ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ R then (1 : ℝ) else 0) ≤ 2 * (R + 1) := by
  classical
  set S := (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)) ∪
    (Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)) with hS
  have hsub : (Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd : cyclicDist j 0 ∈ Finset.range (⌊R⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj))
    rcases bjp_cd_eq j with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hd, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hd, e.symm⟩)
  rw [Finset.sum_boole]
  have hc : ((Finset.univ.filter fun j : ZMod l => (cyclicDist j 0 : ℝ) ≤ R).card : ℝ) ≤
      S.card := by exact_mod_cast Finset.card_le_card hsub
  have hS2 : (S.card : ℝ) ≤ 2 * (⌊R⌋₊ + 1) := by
    have := Finset.card_union_le ((Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => (d : ZMod l)))
      ((Finset.range (⌊R⌋₊ + 1)).image (fun d : ℕ => -(d : ZMod l)))
    have h1 := Finset.card_image_le (s := Finset.range (⌊R⌋₊ + 1)) (f := fun d : ℕ => (d : ZMod l))
    have h2 := Finset.card_image_le (s := Finset.range (⌊R⌋₊ + 1))
      (f := fun d : ℕ => -(d : ZMod l))
    simp only [Finset.card_range] at h1 h2
    have : S.card ≤ 2 * (⌊R⌋₊ + 1) := by rw [hS]; omega
    exact_mod_cast this
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  linarith

omit [NeZero l] in
/-- The torus distance from `0` as the maximum of the two cyclic distances to `0`. -/
private theorem bjp_td_zero (v : Site l) :
    torusDist 0 v = max (cyclicDist v.1 0) (cyclicDist v.2 0) := by
  simp only [torusDist, cyclicDist, Prod.fst_zero, Prod.snd_zero, zero_sub, sub_zero]
  rw [min_comm (-v.1).val, min_comm (-v.2).val]

omit [NeZero l] in
private theorem bjp_td_shift (x v : Site l) : torusDist x (x + v) = torusDist 0 v := by
  have h : ∀ a b : ZMod l, cyclicDist a (a + b) = cyclicDist 0 b := fun a b => by
    unfold cyclicDist
    rw [show a - (a + b) = 0 - b by ring, show a + b - a = b - 0 by ring]
  simp only [torusDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, h]

omit [NeZero l] in
private theorem bjp_td_comm (x z : Site l) : torusDist x z = torusDist z x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- `#{v : |v|_∞ ≤ P} ≤ (2(P + 1))²`. -/
private theorem bjp_count_td (P : ℝ) (hP : 0 ≤ P) :
    ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ P then (1 : ℝ) else 0) ≤ (2 * (P + 1)) ^ 2 := by
  have hle : ∀ v : Site l, (if (torusDist 0 v : ℝ) ≤ P then (1 : ℝ) else 0) ≤
      (if (cyclicDist v.1 0 : ℝ) ≤ P then (1 : ℝ) else 0) *
        (if (cyclicDist v.2 0 : ℝ) ≤ P then (1 : ℝ) else 0) := by
    intro v
    by_cases h : (torusDist 0 v : ℝ) ≤ P
    · rw [bjp_td_zero] at h
      have h1 : (cyclicDist v.1 0 : ℝ) ≤ P := le_trans (by exact_mod_cast le_max_left _ _) h
      have h2 : (cyclicDist v.2 0 : ℝ) ≤ P := le_trans (by exact_mod_cast le_max_right _ _) h
      rw [bjp_td_zero, ite_eq_left (by exact_mod_cast h), ite_eq_left h1, ite_eq_left h2]
      norm_num
    · rw [ite_eq_right h]
      positivity
  calc _ ≤ ∑ v : Site l, (if (cyclicDist v.1 0 : ℝ) ≤ P then (1 : ℝ) else 0) *
        (if (cyclicDist v.2 0 : ℝ) ≤ P then (1 : ℝ) else 0) := Finset.sum_le_sum fun v _ => hle v
    _ = (∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ P then (1 : ℝ) else 0)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ ≤ (2 * (P + 1)) ^ 2 := by
        have := bjp_count_cd (l := l) P hP
        have h0 : 0 ≤ ∑ j : ZMod l, (if (cyclicDist j 0 : ℝ) ≤ P then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun j _ => by positivity
        exact pow_le_pow_left₀ h0 this 2

/-- The window of range `4ℓ`, `ℓ² = 1/h`, has at most `100 ℓ²` sites. -/
private theorem bjp_deg (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (x : Site l) :
    ∑ z : Site l, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0) ≤ 100 / h := by
  have e : ∑ z : Site l, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0) =
      ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0) :=
    (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v => by
      simp only [Equiv.coe_addLeft, bjp_td_shift]).symm
  rw [e]
  refine (bjp_count_td (l := l) _ (by positivity)).trans ?_
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have h1 : 1 ≤ 1 / Real.sqrt h := by
    rw [le_div_iff₀ hsq, one_mul]
    exact Real.sqrt_le_one.mpr hh1
  have h2 : 2 * (4 / Real.sqrt h + 1) ≤ 10 * (1 / Real.sqrt h) := by
    have : 4 / Real.sqrt h = 4 * (1 / Real.sqrt h) := by ring
    rw [this]; linarith
  have h3 : (10 * (1 / Real.sqrt h)) ^ 2 = 100 / h := by
    rw [mul_pow, div_pow, Real.sq_sqrt hh.le]; ring
  rw [← h3]
  exact pow_le_pow_left₀ (by positivity) h2 2

omit [NeZero l] in
private theorem bjp_sq_natAbs (a : ℤ) : (a : ℝ) ^ 2 = ((a.natAbs : ℕ) : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- A residue lifts to an integer whose absolute value is the cyclic distance to `0`. -/
private theorem bjp_rep (a : ZMod l) : ∃ t : ℤ, (t : ZMod l) = a ∧ t.natAbs = cyclicDist a 0 := by
  rcases bjp_cd_eq a with e | e
  · exact ⟨(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩
  · exact ⟨-(cyclicDist a 0 : ℤ), by push_cast; exact e.symm, by simp⟩

/-- The multiplier of a translation: `|e^{ik·v} − 1|² ≤ min(4, 2|ξ_k|²|v|_∞²)`. -/
private theorem bjp_phase_sub_one (k v : Site l) :
    ‖phase l k v - 1‖ ^ 2 ≤ min 4 (2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2) := by
  obtain ⟨a1, ha1, hna1⟩ := bjp_rep k.1
  obtain ⟨a2, ha2, hna2⟩ := bjp_rep k.2
  obtain ⟨b1, hb1, hnb1⟩ := bjp_rep v.1
  obtain ⟨b2, hb2, hnb2⟩ := bjp_rep v.2
  set α : ℝ := 2 * Real.pi * ((a1 * b1 + a2 * b2 : ℤ) : ℝ) / l with hα
  have hph : phase l k v = Complex.exp (Complex.I * α) := by
    simp only [phase]
    rw [← ha1, ← ha2, ← hb1, ← hb2, ← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    simp only [hα]
    push_cast
    ring
  have h1 : ‖phase l k v - 1‖ ≤ |α| := by
    rw [hph]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := α)).trans (le_of_eq (Real.norm_eq_abs α))
  have h2 : ‖phase l k v - 1‖ ≤ 2 := by
    rw [hph]
    calc ‖Complex.exp (Complex.I * α) - 1‖ ≤ ‖Complex.exp (Complex.I * α)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
  have hT1 : (b1 : ℝ) ^ 2 ≤ (torusDist 0 v : ℝ) ^ 2 := by
    have : (b1.natAbs : ℝ) ≤ (torusDist 0 v : ℝ) := by
      rw [hnb1, bjp_td_zero]; exact_mod_cast le_max_left _ _
    rw [bjp_sq_natAbs]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hT2 : (b2 : ℝ) ^ 2 ≤ (torusDist 0 v : ℝ) ^ 2 := by
    have : (b2.natAbs : ℝ) ≤ (torusDist 0 v : ℝ) := by
      rw [hnb2, bjp_td_zero]; exact_mod_cast le_max_right _ _
    rw [bjp_sq_natAbs]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hfn : freqNorm l k ^ 2 = (2 * Real.pi / l) ^ 2 * ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) := by
    unfold freqNorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    congr 2
    · rw [← hna1, bjp_sq_natAbs]
    · rw [← hna2, bjp_sq_natAbs]
  have hα2 : α ^ 2 ≤ 2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2 := by
    have e : α = 2 * Real.pi / l * ((a1 : ℝ) * b1 + a2 * b2) := by
      simp only [hα]; push_cast; ring
    rw [e, hfn, mul_pow]
    have hcs : ((a1 : ℝ) * b1 + a2 * b2) ^ 2 ≤
        ((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((a1 : ℝ) * b2 - a2 * b1)]
    have hp : 0 ≤ (2 * Real.pi / l) ^ 2 := by positivity
    calc (2 * Real.pi / l) ^ 2 * ((a1 * b1 + a2 * b2 : ℝ)) ^ 2
        ≤ (2 * Real.pi / l) ^ 2 *
          (((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) * ((b1 : ℝ) ^ 2 + (b2 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hp
      _ ≤ (2 * Real.pi / l) ^ 2 *
          (((a1 : ℝ) ^ 2 + (a2 : ℝ) ^ 2) * (2 * (torusDist 0 v : ℝ) ^ 2)) := by
          gcongr
          linarith
      _ = _ := by ring
  refine le_min ?_ ?_
  · nlinarith [norm_nonneg (phase l k v - 1)]
  · calc ‖phase l k v - 1‖ ^ 2 ≤ |α| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = α ^ 2 := sq_abs α
      _ ≤ _ := hα2

/-- The multiplier of the translations of range `4ℓ`:
`Σ_{|v|_∞ ≤ 4ℓ}|e^{ik·v} − 1|² ≤ 3200 ℓ² min(1, ℓ²|ξ_k|²)`, `ℓ² = 1/h`. -/
private theorem bjp_mult (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (k : Site l) :
    ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then ‖phase l k v - 1‖ ^ 2 else 0) ≤
      3200 / h * min 1 (freqNorm l k ^ 2 / h) := by
  set θ2 : ℝ := freqNorm l k ^ 2 with hθ2
  have hθ0 : 0 ≤ θ2 := by positivity
  set M : ℝ := min 4 (32 * (θ2 / h)) with hM
  have hP2 : (4 / Real.sqrt h) ^ 2 = 16 / h := by
    rw [div_pow, Real.sq_sqrt hh.le]; norm_num
  have hterm : ∀ v : Site l,
      (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then ‖phase l k v - 1‖ ^ 2 else 0) ≤
        (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0) * M := by
    intro v
    by_cases hv : (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h
    · rw [ite_eq_left hv, ite_eq_left hv, one_mul]
      refine (bjp_phase_sub_one k v).trans ?_
      refine min_le_min le_rfl ?_
      have hT : (torusDist 0 v : ℝ) ^ 2 ≤ (4 / Real.sqrt h) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hv 2
      calc 2 * freqNorm l k ^ 2 * (torusDist 0 v : ℝ) ^ 2
          ≤ 2 * θ2 * (4 / Real.sqrt h) ^ 2 := by rw [← hθ2]; gcongr
        _ = 32 * (θ2 / h) := by rw [hP2]; ring
    · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
  have hM0 : 0 ≤ M := le_min (by norm_num) (by positivity)
  have hcnt : ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0) ≤
      100 / h := by
    have h0 := bjp_deg (l := l) h hh hh1 0
    exact h0
  calc _ ≤ ∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0) * M :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = (∑ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (1 : ℝ) else 0)) * M := by
        rw [Finset.sum_mul]
    _ ≤ (100 / h) * M := by gcongr
    _ ≤ (100 / h) * (32 * min 1 (θ2 / h)) := by
        gcongr
        rcases le_total 1 (θ2 / h) with h1 | h1
        · rw [min_eq_left h1]
          exact (min_le_left _ _).trans (by norm_num)
        · rw [min_eq_right h1]
          exact min_le_right _ _
    _ = 3200 / h * min 1 (θ2 / h) := by ring

/-- The left side of the local Poincaré inequality in Fourier variables:
`h²Σ_{dist(x,z) ≤ 4ℓ}(f_x − f_z)² ≤ 3200 h l⁻²Σ_k min(1, |ξ_k|²/h)|f̂_k|²`. -/
private theorem bjp_lhs (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (f : Site l → ℝ) :
    h ^ 2 * ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) ≤
      3200 * h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
  have e1 : ∀ x : Site l, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2
      else 0) = ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then (f (x + v) - f x) ^ 2
      else 0) := by
    intro x
    refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v => ?_).symm
    simp only [Equiv.coe_addLeft, bjp_td_shift]
    have : (f (x + v) - f x) ^ 2 = (f x - f (x + v)) ^ 2 := by ring
    rw [this]
  have e2 : ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) =
      ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) := by
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · exact bjp_diff_parseval f v
    · simp
  have e3 : ∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, (∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ‖phase l k v - 1‖ ^ 2 else 0)) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
    have e : ∀ v : Site l, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖phase l k v - 1‖ ^ 2 * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2
        else 0) = ((l : ℝ) ^ 2)⁻¹ * ∑ k, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ‖phase l k v - 1‖ ^ 2 else 0) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
      intro v
      split_ifs with hv <;> simp
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [e2, e3]
  have hl2 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  calc h ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, (∑ v, (if (torusDist 0 v : ℝ) ≤ 4 / Real.sqrt h then
        ‖phase l k v - 1‖ ^ 2 else 0)) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2)
      ≤ h ^ 2 * (((l : ℝ) ^ 2)⁻¹ * ∑ k, (3200 / h * min 1 (freqNorm l k ^ 2 / h)) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
        gcongr with k _
        exact bjp_mult h hh hh1 k
    _ = 3200 * h * (((l : ℝ) ^ 2)⁻¹ * ∑ k, min 1 (freqNorm l k ^ 2 / h) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
        have : ∀ k : Site l, 3200 / h * min 1 (freqNorm l k ^ 2 / h) *
            ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 =
            (3200 / h) * (min 1 (freqNorm l k ^ 2 / h) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) :=
          fun k => by ring
        simp only [this, ← Finset.mul_sum]
        field_simp

/-! ### The free state at the root -/

private theorem bjp_F_symm (z : ℂ) (a b : Site l) : freeKernel l z a b = freeKernel l z b a := by
  simp only [freeKernel, of_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
  have h : phase l (-k) (b - a) = phase l k (a - b) := by
    have h1 : ∀ i x y : ZMod l, -i * (y - x) = i * (x - y) := fun i x y => by ring
    simp only [phase, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, h1]
  simp only [Equiv.neg_apply, h, dispersion_neg]

private theorem bjp_F_shift (z : ℂ) (x v : Site l) :
    freeKernel l z x (x + v) = freeKernel l z 0 v := by
  simp only [freeKernel, of_apply]
  rw [show x - (x + v) = 0 - v by abel]

/-- The Ward identity at the free root: `γ Σ_b |F_ab|² = 1`. -/
private theorem bjp_row {E γ : ℝ} {m : ℂ} (hγ : 0 < γ) (hm : FreeRoot l E γ m) (a : Site l) :
    ∑ b, γ * ‖freeKernel l (E + γ * m) a b‖ ^ 2 = 1 := by
  have hY := edgeDefs_root_im hγ hm
  have hW := freeKernel_ward (L := l) ((E : ℂ) + γ * m) a
  rw [freeKernel_diag, ← hm.2] at hW
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  rw [hzim] at hW
  have hs : ∀ x : Site l, freeKernel l ((E : ℂ) + γ * m) a x =
      freeKernel l ((E : ℂ) + γ * m) x a := fun x => bjp_F_symm _ _ _
  simp only [hs, ← Finset.mul_sum]
  refine mul_right_cancel₀ hY.ne' ?_
  rw [one_mul]
  linear_combination hW

/-- At a free root `Y²γ ≤ 1`. -/
private theorem bjp_Ysq {E γ : ℝ} {m : ℂ} (hγ : 0 < γ) (hm : FreeRoot l E γ m) :
    m.im ^ 2 * γ ≤ 1 := by
  have hY := edgeDefs_root_im hγ hm
  have h1 : γ * ‖freeKernel l (E + γ * m) 0 0‖ ^ 2 ≤ 1 := by
    rw [← bjp_row hγ hm (0 : Site l)]
    exact Finset.single_le_sum (f := fun b => γ * ‖freeKernel l (E + γ * m) (0 : Site l) b‖ ^ 2)
      (fun b _ => by positivity) (Finset.mem_univ 0)
  rw [freeKernel_diag, ← hm.2] at h1
  have h2 : m.im ≤ ‖m‖ := Complex.im_le_norm m
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le h2 2) hγ.le
  linarith [mul_comm γ (m.im ^ 2)]

/-- The free state: `h = h₀ = Y³γ/u`, `y ≡ 1` and `𝓛₀ = h₀(1 − γ|F|²)`. -/
private theorem bjp_lap {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) :
    (clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).h = m.im ^ 3 * γ / 𝔪 ∧
      (∀ x, (clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).y x = 1) ∧
      ∀ a b, (clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).Lap a b =
        m.im ^ 3 * γ / 𝔪 *
          ((if a = b then 1 else 0) - γ * ‖freeKernel l (E + γ * m) a b‖ ^ 2) := by
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨d, hd⟩ : ∃ d : RespData l, d = clData E 𝔪 γ m.im (0, 0) (fun _ => m) := ⟨_, rfl⟩
  rw [← hd]
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - ((E : ℂ) + γ * m) • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp
      ring
    · simp [h]
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l ((E : ℂ) + γ * m) := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv
      (hopping_sub_smul_mul_freeKernel _ (by rw [hzim]; positivity))
  have hβ : d.β = m.im ^ 2 * γ := by
    rw [hd]; simp only [clData, remVar, neg_zero, Real.exp_zero, mul_one]
  have hdm : d.m = 𝔪 / m.im := by rw [hd]; simp only [clData]
  have hcm : d.h = m.im ^ 3 * γ / 𝔪 := by
    rw [RespData.h, hβ, hdm]; field_simp
  have hy : ∀ x, d.y x = 1 := fun x => by
    rw [hd]; simp only [clData, RespData.y, Complex.div_ofReal_im]; exact div_self hY.ne'
  have hG : ∀ a b, d.G a b = ((m.im⁻¹ : ℝ) : ℂ) * freeKernel l (E + γ * m) a b := fun a b => by
    rw [hd]; simp only [clData, Matrix.smul_apply, smul_eq_mul]; rw [hinv]
  refine ⟨hcm, hy, fun a b => ?_⟩
  have hmass : ∀ x, d.mass x = m.im ^ 3 * γ / 𝔪 := fun x => by
    rw [RespData.mass, hy, hcm, one_pow, mul_one]
  have hT : d.T0 a b = m.im ^ 3 * γ / 𝔪 * (γ * ‖freeKernel l (E + γ * m) a b‖ ^ 2) := by
    simp only [RespData.T0, RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one,
      mul_one, hG, hβ, hdm]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < m.im ^ 2 * γ),
      abs_of_pos (by positivity : 0 < m.im⁻¹)]
    field_simp
  rw [RespData.Lap, Matrix.sub_apply, of_apply, hT]
  by_cases h : a = b
  · subst h
    rw [diagonal_apply_eq, hmass, ite_eq_left rfl]
    ring
  · rw [diagonal_apply_ne _ h, ite_eq_right h]
    ring

/-- The free form in Fourier variables: `⟨f, 𝓛₀f⟩ = h₀ l⁻² Σ_k a₀(k)|f̂_k|²`. -/
private theorem bjp_form {E 𝔪 γ : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (f : Site l → ℝ) :
    f ⬝ᵥ ((clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).Lap *ᵥ f) =
      m.im ^ 3 * γ / 𝔪 * (((l : ℝ) ^ 2)⁻¹ *
        ∑ k, (1 - (freePhat l γ (E + γ * m) k).re) *
          ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := by
  obtain ⟨-, -, hLap⟩ := bjp_lap h𝔪 hγ hm
  set z : ℂ := E + γ * m with hz
  set c : ℝ := m.im ^ 3 * γ / 𝔪 with hc
  set L : Matrix (Site l) (Site l) ℝ :=
    (clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).Lap with hL
  set P : Site l → Site l → ℝ := fun a b => γ * ‖freeKernel l z a b‖ ^ 2 with hP
  have hrow : ∀ a, ∑ b, P a b = 1 := fun a => bjp_row hγ hm a
  have hsym : ∀ a b, P a b = P b a := fun a b => by simp only [hP, bjp_F_symm z a b]
  have hcol : ∀ b, ∑ a, P a b = 1 := fun b => by
    rw [← hrow b]
    exact Finset.sum_congr rfl fun a _ => hsym a b
  have step1 : f ⬝ᵥ (L *ᵥ f) = c / 2 * ∑ a, ∑ b, P a b * (f a - f b) ^ 2 := by
    have eL : f ⬝ᵥ (L *ᵥ f) = c * ((∑ a, f a ^ 2) - ∑ a, ∑ b, P a b * (f a * f b)) := by
      have ea : ∀ a, f a * (L *ᵥ f) a = c * (f a ^ 2 - ∑ b, P a b * (f a * f b)) := by
        intro a
        have : (L *ᵥ f) a = c * (f a - ∑ b, P a b * f b) := by
          simp only [mulVec, dotProduct, hLap]
          have : ∀ b, c * ((if a = b then (1 : ℝ) else 0) - γ * ‖freeKernel l z a b‖ ^ 2) * f b =
              c * ((if a = b then f b else 0) - P a b * f b) := fun b => by
            simp only [hP]; split_ifs <;> ring
          simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
        rw [this]
        have e3 : ∑ b, P a b * (f a * f b) = f a * ∑ b, P a b * f b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [e3]
        ring
      simp only [dotProduct, ea, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have eR : ∑ a, ∑ b, P a b * (f a - f b) ^ 2 =
        2 * ((∑ a, f a ^ 2) - ∑ a, ∑ b, P a b * (f a * f b)) := by
      have e1 : ∑ a, ∑ b, P a b * f a ^ 2 = ∑ a, f a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, hrow a, one_mul]
      have e2 : ∑ a, ∑ b, P a b * f b ^ 2 = ∑ a, f a ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, hcol b, one_mul]
      have e3 : ∀ a b, P a b * (f a - f b) ^ 2 =
          P a b * f a ^ 2 + P a b * f b ^ 2 - 2 * (P a b * (f a * f b)) := fun a b => by ring
      simp only [e3, Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2, ← Finset.mul_sum]
      ring
    rw [eL, eR]
    ring
  have step2 : ∑ a, ∑ b, P a b * (f a - f b) ^ 2 =
      ∑ v, P 0 v * ∑ a, (f (a + v) - f a) ^ 2 := by
    have e : ∀ a : Site l, ∑ b, P a b * (f a - f b) ^ 2 =
        ∑ v, P 0 v * (f (a + v) - f a) ^ 2 := by
      intro a
      refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun v => ?_).symm
      simp only [Equiv.coe_addLeft, hP, bjp_F_shift]
      ring
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
  have step3 : ∀ k : Site l, ∑ v, P 0 v * ‖phase l k v - 1‖ ^ 2 =
      2 * (1 - (freePhat l γ z k).re) := by
    intro k
    have e : ∀ v : Site l, ‖phase l k v - 1‖ ^ 2 = 2 - 2 * (phase l k v).re := by
      intro v
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, bjp_phase_norm]
      simp only [map_one, mul_one, one_pow]
      ring
    have e2 : (freePhat l γ z k).re = ∑ v, P 0 v * (phase l k v).re := by
      simp only [freePhat, Complex.re_sum, Complex.re_ofReal_mul, hP]
    have e3 : ∀ v : Site l, P 0 v * (2 - 2 * (phase l k v).re) =
        2 * P 0 v - 2 * (P 0 v * (phase l k v).re) := fun v => by ring
    simp only [e, e3, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, e2]
    ring
  rw [step1, step2]
  have step4 : ∑ v, P 0 v * ∑ a, (f (a + v) - f a) ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k, (∑ v, P 0 v * ‖phase l k v - 1‖ ^ 2) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
    have e : ∀ v : Site l, P 0 v * ∑ a, (f (a + v) - f a) ^ 2 =
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, P 0 v * ‖phase l k v - 1‖ ^ 2 *
          ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
      intro v
      rw [bjp_diff_parseval]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [step4]
  have e : ∀ k : Site l, 2 * (1 - (freePhat l γ z k).re) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 =
      2 * ((1 - (freePhat l γ z k).re) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2) := fun k => by ring
  simp only [step3, e, ← Finset.mul_sum]
  ring

/-! ### The symbol bound at the turning point -/

/-- `c_f min(c₀°, |ξ|²) ≤ h₀a₀(ξ)` with `c₀° = Y²γ/u`, from the lower bound of (17.4) [eq:W4]. -/
private theorem bjp_sym_low {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) (k : Site l) :
    cf * min (m.im ^ 2 * γ / 𝔪) (freqNorm l k ^ 2) ≤
      m.im ^ 3 * γ / 𝔪 * (1 - (freePhat l γ (E + γ * m) k).re) := by
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨-, -, h3, -⟩ := hsym.1 k
  have hz : freeZ γ E m = (E : ℂ) + γ * m := by simp only [freeZ]
  have hs : symScale 𝔪 γ m = m.im ^ 3 * γ / 𝔪 := by simp only [symScale]
  rw [hz, hs] at h3
  have h0 : 0 < m.im ^ 3 * γ / 𝔪 := by positivity
  have e1 : m.im ^ 3 * γ / 𝔪 * (1 / m.im) = m.im ^ 2 * γ / 𝔪 := by field_simp
  have e2 : m.im ^ 3 * γ / 𝔪 * (freqNorm l k ^ 2 / (m.im ^ 3 * γ / 𝔪)) = freqNorm l k ^ 2 :=
    mul_div_cancel₀ _ h0.ne'
  have e : cf * min (m.im ^ 2 * γ / 𝔪) (freqNorm l k ^ 2) = m.im ^ 3 * γ / 𝔪 *
      (cf * min (1 / m.im) (freqNorm l k ^ 2 / (m.im ^ 3 * γ / 𝔪))) := by
    rw [mul_left_comm (m.im ^ 3 * γ / 𝔪), mul_min_of_nonneg _ _ h0.le, e1, e2]
  rw [e]
  exact mul_le_mul_of_nonneg_left h3 h0.le

/-- A nonzero frequency of the torus has `|ξ|² ≥ l⁻²`. -/
private theorem bjp_freq_low (k : Site l) (hk : k ≠ 0) :
    1 / (l : ℝ) ^ 2 ≤ freqNorm l k ^ 2 := by
  have h1 : (1 : ℝ) ≤ (cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2 := by
    have h2 : cyclicDist k.1 0 ≠ 0 ∨ cyclicDist k.2 0 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      refine hk (Prod.ext ?_ ?_)
      · obtain ⟨t, ht, htn⟩ := bjp_rep k.1
        rw [h.1, Int.natAbs_eq_zero] at htn
        rw [← ht, htn, Int.cast_zero, Prod.fst_zero]
      · obtain ⟨t, ht, htn⟩ := bjp_rep k.2
        rw [h.2, Int.natAbs_eq_zero] at htn
        rw [← ht, htn, Int.cast_zero, Prod.snd_zero]
    have h3 : ∀ a : ℕ, a ≠ 0 → (1 : ℝ) ≤ (a : ℝ) ^ 2 := fun a ha =>
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha)
    rcases h2 with h2 | h2
    · exact le_add_of_le_of_nonneg (h3 _ h2) (sq_nonneg _)
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (h3 _ h2)
  have h4 : 1 / (l : ℝ) ≤ freqNorm l k := by
    rw [freqNorm]
    have h5 : (1 : ℝ) ≤
        Real.sqrt ((cyclicDist k.1 0 : ℝ) ^ 2 + (cyclicDist k.2 0 : ℝ) ^ 2) :=
      Real.one_le_sqrt.2 h1
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    have h6 : 1 / (l : ℝ) ≤ 2 * Real.pi / l :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hl0.le
    exact h6.trans (le_mul_of_one_le_right (by positivity) h5)
  have h7 := pow_le_pow_left₀ (by positivity) h4 2
  rwa [div_pow, one_pow] at h7

/-- The gap of the free form: `⟨g, 𝓛₀g⟩ ≥ c_f min(c₀°, l⁻²)‖g‖²` for `g` of mean zero. -/
private theorem bjp_free_gap {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf)
    (g : Site l → ℝ) (hg : ∑ x, g x = 0) :
    cf * min (m.im ^ 2 * γ / 𝔪) (1 / (l : ℝ) ^ 2) * ∑ x, g x ^ 2 ≤
      g ⬝ᵥ ((clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).Lap *ᵥ g) := by
  have hY := edgeDefs_root_im hγ hm
  have hl := bjp_l2 (l := l)
  have h0 : 0 < m.im ^ 3 * γ / 𝔪 := by positivity
  set μ : ℝ := cf * min (m.im ^ 2 * γ / 𝔪) (1 / (l : ℝ) ^ 2) with hμ
  have hk : ∀ k : Site l, μ * ‖∑ x, (g x : ℂ) * phase l k x‖ ^ 2 ≤
      m.im ^ 3 * γ / 𝔪 * (1 - (freePhat l γ (E + γ * m) k).re) *
        ‖∑ x, (g x : ℂ) * phase l k x‖ ^ 2 := by
    intro k
    by_cases hk0 : k = 0
    · have h1 : ∑ x, (g x : ℂ) * phase l k x = 0 := by
        have hp : ∀ x : Site l, phase l k x = 1 := fun x => by simp [hk0, phase]
        simp only [hp, mul_one, ← Complex.ofReal_sum, hg, Complex.ofReal_zero]
      rw [h1, norm_zero]
      simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine le_trans ?_ (bjp_sym_low h𝔪 hγ hm hsym k)
      exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (bjp_freq_low k hk0)) hcf.le
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk k
  rw [← Finset.mul_sum, bjp_parseval] at hsum
  rw [bjp_form h𝔪 hγ hm]
  have h1 : ∑ k : Site l, m.im ^ 3 * γ / 𝔪 * (1 - (freePhat l γ (E + γ * m) k).re) *
      ‖∑ x, (g x : ℂ) * phase l k x‖ ^ 2 = m.im ^ 3 * γ / 𝔪 *
      ∑ k : Site l, (1 - (freePhat l γ (E + γ * m) k).re) *
        ‖∑ x, (g x : ℂ) * phase l k x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  rw [h1] at hsum
  have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hl.le)
  refine le_trans (le_of_eq ?_) (h2.trans_eq ?_)
  · rw [mul_left_comm μ, inv_mul_cancel_left₀ hl.ne']
  · ring

/-! ### The reference form -/

private theorem bjp_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  ext a b
  have hN : (Fintype.card (Site l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.mul_apply, constProj, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem bjp_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b
  simp only [constProj, transpose_apply, of_apply]

private theorem bjp_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

private theorem bjp_dot_constProj (f : Site l → ℝ) :
    f ⬝ᵥ (constProj *ᵥ f) = (∑ x, f x) ^ 2 / (l : ℝ) ^ 2 := by
  have h1 : ∀ x, (constProj *ᵥ f) x = (∑ y, f y) / (l : ℝ) ^ 2 := fun x => by
    simp only [mulVec, dotProduct, constProj, of_apply, ← Finset.mul_sum, bjp_card]
    rw [inv_mul_eq_div]
  simp only [dotProduct, h1, ← Finset.sum_mul]
  ring

private theorem bjp_sum_sub_mean (f : Site l → ℝ) :
    ∑ x, (f x - (∑ y, f y) / (l : ℝ) ^ 2) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bjp_card,
    mul_div_cancel₀ _ (bjp_l2 (l := l)).ne', sub_self]

private theorem bjp_constProj_const (c : ℝ) :
    constProj *ᵥ (fun _ : Site l => c) = fun _ => c := by
  funext x
  simp only [mulVec, dotProduct, constProj, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, bjp_card]
  exact mul_inv_cancel_left₀ (bjp_l2 (l := l)).ne' c

private theorem bjp_offConst_nonneg (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ (offConst *ᵥ f) ∧ f ⬝ᵥ (offConst *ᵥ f) ≤ ∑ x, f x ^ 2 := by
  have hl := bjp_l2 (l := l)
  have e : f ⬝ᵥ (offConst *ᵥ f) = (∑ x, f x ^ 2) - (∑ x, f x) ^ 2 / (l : ℝ) ^ 2 := by
    rw [offConst, sub_mulVec, one_mulVec, dotProduct_sub, bjp_dot_constProj]
    simp only [dotProduct, sq]
  have h1 : (∑ x, f x) ^ 2 ≤ (l : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    rwa [Finset.card_univ, bjp_card] at h
  have h2 : (∑ x, f x) ^ 2 / (l : ℝ) ^ 2 ≤ ∑ x, f x ^ 2 := by
    rw [div_le_iff₀ hl, mul_comm]
    exact h1
  have h3 : 0 ≤ (∑ x, f x) ^ 2 / (l : ℝ) ^ 2 := by positivity
  rw [e]
  constructor <;> linarith

/-- The inverse off constants of a symmetric matrix that kills constants. -/
private theorem bjp_inv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    offConstInv X * X = offConst ∧ X * offConstInv X = offConst ∧
      (offConstInv X)ᵀ = offConstInv X ∧ constProj * offConstInv X = 0 := by
  have hPX : constProj * X = 0 := by
    have h := congrArg Matrix.transpose hXP
    rwa [transpose_mul, bjp_PT, hX, transpose_zero] at h
  set V : Matrix (Site l) (Site l) ℝ := X + constProj with hV
  have hVP : V * constProj = constProj := by rw [hV, Matrix.add_mul, hXP, bjp_PP, zero_add]
  have hPV : constProj * V = constProj := by rw [hV, Matrix.mul_add, hPX, bjp_PP, zero_add]
  have h1 : V⁻¹ * V = 1 := nonsing_inv_mul _ hdet
  have h2 : V * V⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hViP : V⁻¹ * constProj = constProj := by
    calc V⁻¹ * constProj = V⁻¹ * (V * constProj) := by rw [hVP]
      _ = constProj := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hPVi : constProj * V⁻¹ = constProj := by
    calc constProj * V⁻¹ = constProj * V * V⁻¹ := by rw [hPV]
      _ = constProj := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hXV : X = V - constProj := by rw [hV, add_sub_cancel_right]
  have hK : offConstInv X = V⁻¹ - constProj := by simp only [offConstInv, ← hV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK, Matrix.sub_mul, hPX, sub_zero]
    conv_lhs => rw [hXV]
    rw [Matrix.mul_sub, h1, hViP, offConst]
  · rw [hK, Matrix.mul_sub, hXP, sub_zero]
    conv_lhs => rw [hXV]
    rw [Matrix.sub_mul, h2, hPVi, offConst]
  · have hVT : Vᵀ = V := by rw [hV, transpose_add, hX, bjp_PT]
    rw [hK, transpose_sub, transpose_nonsing_inv, hVT, bjp_PT]
  · rw [hK, Matrix.mul_sub, hPVi, bjp_PP, sub_self]

/-- A symmetric matrix `X` that kills constants, with `X + Π ≥ λ > 0`: `X + Π` is invertible, the
inverse off constants is positive semidefinite, and `U_s` is symmetric, positive semidefinite,
kills constants and is invertible off constants. -/
private theorem bjp_ref_facts {X : Matrix (Site l) (Site l) ℝ} (hXT : Xᵀ = X)
    (hXP : X * constProj = 0) {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ u : Site l → ℝ, lam * ∑ x, u x ^ 2 ≤ u ⬝ᵥ ((X + constProj) *ᵥ u))
    {c₀ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 ≤ s) :
    IsUnit (X + constProj).det ∧ LoewnerLe 0 (offConstInv X) ∧
      ((refU X c₀ s)ᵀ = refU X c₀ s ∧ LoewnerLe 0 (refU X c₀ s) ∧
        refU X c₀ s * constProj = 0 ∧ IsUnit (refU X c₀ s + constProj).det) := by
  -- positive definiteness of `X + Π`
  have hdef : ∀ u : Site l → ℝ, u ⬝ᵥ ((X + constProj) *ᵥ u) ≤ 0 → u = 0 := by
    intro u hu
    have h1 : lam * ∑ x, u x ^ 2 ≤ 0 := (hlow u).trans hu
    have h2 : ∑ x, u x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hlam
    have h3 : ∑ x, u x ^ 2 = 0 := le_antisymm h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext x
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 x
      (Finset.mem_univ x)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h4
  have hdet : IsUnit (X + constProj).det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    exact hv0 (hdef v (by rw [hv, dotProduct_zero]))
  obtain ⟨-, hXK, hKT, hPK⟩ := bjp_inv hXT hXP hdet
  have hPX : constProj * X = 0 := by
    have h := congrArg Matrix.transpose hXP
    rwa [transpose_mul, bjp_PT, hXT, transpose_zero] at h
  have hKP : offConstInv X * constProj = 0 := by
    have h := congrArg Matrix.transpose hPK
    rwa [transpose_mul, hKT, bjp_PT, transpose_zero] at h
  -- `X` is positive semidefinite
  have hX0 : ∀ u : Site l → ℝ, 0 ≤ u ⬝ᵥ (X *ᵥ u) := by
    intro u
    set c : ℝ := (∑ y, u y) / (l : ℝ) ^ 2 with hc
    set v : Site l → ℝ := fun x => u x - c with hv
    have hXc : X *ᵥ (fun _ : Site l => c) = 0 := by
      rw [← bjp_constProj_const c, mulVec_mulVec, hXP, zero_mulVec]
    have huv : u = v + fun _ => c := by
      funext x
      simp [hv]
    have hXu : X *ᵥ u = X *ᵥ v := by
      conv_lhs => rw [huv]
      rw [mulVec_add, hXc, add_zero]
    have hXuv : u ⬝ᵥ (X *ᵥ u) = v ⬝ᵥ (X *ᵥ v) := by
      rw [hXu]
      conv_lhs => rw [huv]
      rw [add_dotProduct]
      have h3 : (fun _ : Site l => c) ⬝ᵥ (X *ᵥ v) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hXT, hXc, zero_dotProduct]
      rw [h3, add_zero]
    have hPv : constProj *ᵥ v = 0 := by
      funext x
      have hsum : ∑ y, v y = 0 := bjp_sum_sub_mean u
      simp only [mulVec, dotProduct, constProj, of_apply, ← Finset.mul_sum, hsum, mul_zero,
        Pi.zero_apply]
    have h1 := hlow v
    rw [add_mulVec, hPv, add_zero] at h1
    rw [hXuv]
    exact (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h1
  have hPT := bjp_PT (l := l)
  have hdotP : ∀ a b : Site l → ℝ, a ⬝ᵥ (constProj *ᵥ b) = (constProj *ᵥ a) ⬝ᵥ b :=
    fun a b => by rw [dotProduct_mulVec a constProj b, ← mulVec_transpose, hPT]
  -- the inverse off constants
  have hK0 : ∀ g : Site l → ℝ, 0 ≤ g ⬝ᵥ (offConstInv X *ᵥ g) := by
    intro g
    set u := (X + constProj)⁻¹ *ᵥ g with hu
    have hVu : (X + constProj) *ᵥ u = g := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have hPg : constProj *ᵥ g = constProj *ᵥ u := by
      rw [← hVu, mulVec_mulVec, Matrix.mul_add, hPX, bjp_PP, zero_add]
    have h1 : g ⬝ᵥ (offConstInv X *ᵥ g) = g ⬝ᵥ u - g ⬝ᵥ (constProj *ᵥ g) := by
      rw [offConstInv, sub_mulVec, dotProduct_sub, ← hu]
    have h2 : g ⬝ᵥ u = u ⬝ᵥ (X *ᵥ u) + u ⬝ᵥ (constProj *ᵥ u) := by
      rw [dotProduct_comm g u, ← hVu, add_mulVec, dotProduct_add]
    have h3 : g ⬝ᵥ (constProj *ᵥ g) = u ⬝ᵥ (constProj *ᵥ u) := by
      rw [hPg, hdotP g u, hPg, dotProduct_comm]
    rw [h1, h2, h3, add_sub_cancel_right]
    exact hX0 u
  set α : ℝ := c₀⁻¹ * (Real.exp s - 1) with hα
  have hα0 : 0 ≤ α :=
    mul_nonneg (inv_nonneg.2 hc₀.le) (sub_nonneg.2 (Real.one_le_exp hs))
  have hU : refU X c₀ s = offConstInv X + α • offConst := by simp only [refU, ← hα]
  have hOT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
    rw [offConst, transpose_sub, transpose_one, hPT]
  have hOP : (offConst : Matrix (Site l) (Site l) ℝ) * constProj = 0 := by
    rw [offConst, Matrix.sub_mul, Matrix.one_mul, bjp_PP, sub_self]
  have hUT : (refU X c₀ s)ᵀ = refU X c₀ s := by
    rw [hU, transpose_add, transpose_smul, hKT, hOT]
  have hUf : ∀ f : Site l → ℝ, f ⬝ᵥ (refU X c₀ s *ᵥ f) =
      f ⬝ᵥ (offConstInv X *ᵥ f) + α * (f ⬝ᵥ (offConst *ᵥ f)) := fun f => by
    rw [hU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hU0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (refU X c₀ s *ᵥ f) := fun f => by
    rw [hUf]
    exact add_nonneg (hK0 f) (mul_nonneg hα0 (bjp_offConst_nonneg f).1)
  have hUP : refU X c₀ s * constProj = 0 := by
    rw [hU, Matrix.add_mul, hKP, smul_mul_assoc, hOP, smul_zero, add_zero]
  have hUdet : IsUnit (refU X c₀ s + constProj).det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    obtain ⟨f, hf0, hf⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hf0 ?_
    have h0 : f ⬝ᵥ ((refU X c₀ s + constProj) *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
    set u := (X + constProj)⁻¹ *ᵥ f with hu
    have hVu : (X + constProj) *ᵥ u = f := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have h1 : f ⬝ᵥ (offConstInv X *ᵥ f) + f ⬝ᵥ (constProj *ᵥ f) = f ⬝ᵥ u := by
      rw [offConstInv, sub_mulVec, dotProduct_sub, ← hu, sub_add_cancel]
    rw [add_mulVec, dotProduct_add, hUf] at h0
    have h2 : f ⬝ᵥ u ≤ 0 := by
      have h3 := mul_nonneg hα0 (bjp_offConst_nonneg f).1
      linarith
    have h4 : u ⬝ᵥ ((X + constProj) *ᵥ u) ≤ 0 := by rwa [hVu, dotProduct_comm]
    rw [← hVu, hdef u h4, mulVec_zero]
  refine ⟨hdet, fun f => ?_, hUT, fun f => ?_, hUP, hUdet⟩
  · rw [zero_mulVec, dotProduct_zero]
    exact hK0 f
  · rw [zero_mulVec, dotProduct_zero]
    exact hU0 f

/-! ### The free form and the reference form at the free root -/

/-- The free form is symmetric, kills constants, and `𝓛₀ + Π ≥ min(c_f min(c₀°, l⁻²), 1)`. -/
private theorem bjp_free_low {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) :
    let L := (clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).Lap
    Lᵀ = L ∧ L * constProj = 0 ∧
      ∀ u : Site l → ℝ, min (cf * min (m.im ^ 2 * γ / 𝔪) (1 / (l : ℝ) ^ 2)) 1 * ∑ x, u x ^ 2 ≤
        u ⬝ᵥ ((L + constProj) *ᵥ u) := by
  intro L
  have hLap : ∀ a b, L a b = m.im ^ 3 * γ / 𝔪 *
      ((if a = b then 1 else 0) - γ * ‖freeKernel l (E + γ * m) a b‖ ^ 2) :=
    (bjp_lap h𝔪 hγ hm).2.2
  have hLT : Lᵀ = L := by
    ext a b
    rw [transpose_apply, hLap, hLap, bjp_F_symm _ b a]
    simp only [eq_comm]
  have hLP : L * constProj = 0 := by
    ext a b
    have hsum : ∑ z, L a z = 0 := by
      simp only [hLap, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [Finset.mul_sum, bjp_row hγ hm a, sub_self, mul_zero]
    simp only [Matrix.mul_apply, constProj, of_apply, ← Finset.sum_mul, hsum, zero_mul,
      Matrix.zero_apply]
  refine ⟨hLT, hLP, fun u => ?_⟩
  have hl := bjp_l2 (l := l)
  set c : ℝ := (∑ y, u y) / (l : ℝ) ^ 2 with hc
  set v : Site l → ℝ := fun x => u x - c with hv
  have hv0 : ∑ x, v x = 0 := bjp_sum_sub_mean u
  have hsq : ∑ x, u x ^ 2 = (∑ x, v x ^ 2) + (∑ y, u y) ^ 2 / (l : ℝ) ^ 2 := by
    have h1 : ∀ x, u x ^ 2 = v x ^ 2 + 2 * c * v x + c ^ 2 := fun x => by
      simp only [hv]
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hv0, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bjp_card]
    rw [hc]
    field_simp
  have hL : u ⬝ᵥ (L *ᵥ u) = v ⬝ᵥ (L *ᵥ v) := by
    have hLc : L *ᵥ (fun _ : Site l => c) = 0 := by
      rw [← bjp_constProj_const c, mulVec_mulVec, hLP, zero_mulVec]
    have huv : u = v + fun _ => c := by
      funext x
      simp [hv]
    have h2 : L *ᵥ u = L *ᵥ v := by
      conv_lhs => rw [huv]
      rw [mulVec_add, hLc, add_zero]
    rw [h2]
    conv_lhs => rw [huv]
    rw [add_dotProduct]
    have h3 : (fun _ : Site l => c) ⬝ᵥ (L *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hLT, hLc, zero_dotProduct]
    rw [h3, add_zero]
  have hgap : cf * min (m.im ^ 2 * γ / 𝔪) (1 / (l : ℝ) ^ 2) * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (L *ᵥ v) :=
    bjp_free_gap h𝔪 hγ hcf hm hsym v hv0
  rw [add_mulVec, dotProduct_add, bjp_dot_constProj, hL, hsq, mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hgap) ?_
  exact mul_le_of_le_one_left (by positivity) (min_le_right _ _)

/-- The facts of the free form `𝓛₀` and of `U_s` at a free root, for `s ≥ 0`. -/
private theorem bjp_facts {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) {s : ℝ}
    (hs : 0 ≤ s) :
    let d₀ : RespData l := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    (d₀.Lapᵀ = d₀.Lap ∧ d₀.Lap * constProj = 0 ∧ IsUnit (d₀.Lap + constProj).det) ∧
      LoewnerLe 0 (offConstInv d₀.Lap) ∧
      ((refU d₀.Lap d₀.h s)ᵀ = refU d₀.Lap d₀.h s ∧ LoewnerLe 0 (refU d₀.Lap d₀.h s) ∧
        refU d₀.Lap d₀.h s * constProj = 0 ∧ IsUnit (refU d₀.Lap d₀.h s + constProj).det) := by
  intro d₀
  have hY := edgeDefs_root_im hγ hm
  have hl := bjp_l2 (l := l)
  have hc0 : 0 < d₀.h := by
    have h := (bjp_lap (l := l) h𝔪 hγ hm).1
    rw [show d₀.h = m.im ^ 3 * γ / 𝔪 from h]
    positivity
  obtain ⟨hLT, hLP, hlow⟩ := bjp_free_low h𝔪 hγ hcf hm hsym
  have hlam : 0 < min (cf * min (m.im ^ 2 * γ / 𝔪) (1 / (l : ℝ) ^ 2)) 1 :=
    lt_min (mul_pos hcf (lt_min (by positivity) (by positivity))) one_pos
  obtain ⟨h1, h2, h3⟩ := bjp_ref_facts hLT hLP hlam hlow hc0 hs
  exact ⟨⟨hLT, hLP, h1⟩, h2, h3⟩

/-! ### The local Poincaré inequality at the free state -/

/-- The local Poincaré inequality for the free form at a length `h^{−1/2}` with `h ≤ Y²γ/u`. -/
private theorem bjp_free_poinc {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hturn : h ≤ m.im ^ 2 * γ / 𝔪) (f : Site l → ℝ) :
    h ^ 2 * ∑ x, ∑ z, (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt h then (f x - f z) ^ 2 else 0) ≤
      3200 / cf *
        (f ⬝ᵥ ((clData E 𝔪 γ m.im (0, 0) (fun _ => m) : RespData l).Lap *ᵥ f)) := by
  have hY := edgeDefs_root_im hγ hm
  have hk : ∀ k : Site l, cf * h * min 1 (freqNorm l k ^ 2 / h) ≤
      m.im ^ 3 * γ / 𝔪 * (1 - (freePhat l γ (E + γ * m) k).re) := by
    intro k
    have e4 : cf * h * min 1 (freqNorm l k ^ 2 / h) = cf * min h (freqNorm l k ^ 2) := by
      rw [mul_assoc, mul_min_of_nonneg _ _ hh.le, mul_one, mul_div_cancel₀ _ hh.ne']
    rw [e4]
    exact (mul_le_mul_of_nonneg_left (min_le_min hturn le_rfl) hcf.le).trans
      (bjp_sym_low h𝔪 hγ hm hsym k)
  refine (bjp_lhs h hh hh1 f).trans ?_
  rw [bjp_form h𝔪 hγ hm]
  have hl2 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
  have hsum : cf * h * ∑ k, min 1 (freqNorm l k ^ 2 / h) * ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 ≤
      m.im ^ 3 * γ / 𝔪 * ∑ k, (1 - (freePhat l γ (E + γ * m) k).re) *
        ‖∑ x, (f x : ℂ) * phase l k x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk k) (sq_nonneg _)
  have h3200 : (0 : ℝ) ≤ 3200 / cf := div_nonneg (by norm_num) hcf.le
  have h2 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hl2 h3200)
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · field_simp
  · ring

/-- `2⟨h, g⟩ − ⟨h, Vh⟩ ≤ ⟨g, V⁻¹g⟩` for a symmetric invertible `V ⪰ 0`. -/
private theorem bjp_var {V : Matrix (Site l) (Site l) ℝ} (hsym : Vᵀ = V) (hpsd : LoewnerLe 0 V)
    (hdet : IsUnit V.det) (g h : Site l → ℝ) :
    2 * (h ⬝ᵥ g) - h ⬝ᵥ (V *ᵥ h) ≤ g ⬝ᵥ (V⁻¹ *ᵥ g) := by
  set u := V⁻¹ *ᵥ g with hu
  have hVu : V *ᵥ u = g := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := hpsd (h - u)
  rw [zero_mulVec, dotProduct_zero, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hVu] at h1
  have h2 : u ⬝ᵥ (V *ᵥ h) = h ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hVu, dotProduct_comm]
  rw [h2, dotProduct_comm u g] at h1
  linarith

/-- With `V_s = U_s + Π`: `V_s` is symmetric, positive semidefinite and invertible, and
`⟨f, 𝓛̄_s f⟩ = ⟨g, V_s⁻¹g⟩` for `g` the mean-free part of `f`. -/
private theorem bjp_ref_rep {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) {r : ℝ}
    (hr : 0 ≤ r) :
    let d₀ : RespData l := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    (refU d₀.Lap d₀.h r + constProj)ᵀ = refU d₀.Lap d₀.h r + constProj ∧
      LoewnerLe 0 (refU d₀.Lap d₀.h r + constProj) ∧
      IsUnit (refU d₀.Lap d₀.h r + constProj).det ∧
      ∀ f : Site l → ℝ, f ⬝ᵥ (refL d₀.Lap d₀.h r *ᵥ f) =
        (fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) ⬝ᵥ
          ((refU d₀.Lap d₀.h r + constProj)⁻¹ *ᵥ fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) := by
  intro d₀
  obtain ⟨-, -, hUs, hUpsd, hUP, hUdet⟩ :
      (d₀.Lapᵀ = d₀.Lap ∧ d₀.Lap * constProj = 0 ∧ IsUnit (d₀.Lap + constProj).det) ∧
        LoewnerLe 0 (offConstInv d₀.Lap) ∧
        ((refU d₀.Lap d₀.h r)ᵀ = refU d₀.Lap d₀.h r ∧ LoewnerLe 0 (refU d₀.Lap d₀.h r) ∧
          refU d₀.Lap d₀.h r * constProj = 0 ∧
          IsUnit (refU d₀.Lap d₀.h r + constProj).det) := bjp_facts h𝔪 hγ hcf hm hsym hr
  obtain ⟨-, -, hKs, hPK⟩ := bjp_inv hUs hUP hUdet
  set U := refU d₀.Lap d₀.h r with hU
  refine ⟨by rw [transpose_add, hUs, bjp_PT], fun f => ?_, hUdet, fun f => ?_⟩
  · have h1 := hUpsd f
    rw [zero_mulVec, dotProduct_zero] at h1 ⊢
    rw [add_mulVec, dotProduct_add, bjp_dot_constProj]
    exact add_nonneg h1 (by positivity)
  · have hK : refL d₀.Lap d₀.h r = offConstInv U := by simp only [refL, hU]
    have hKP : offConstInv U * constProj = 0 := by
      have h := congrArg Matrix.transpose hPK
      rwa [transpose_mul, hKs, bjp_PT, transpose_zero] at h
    set c : ℝ := (∑ y, f y) / (l : ℝ) ^ 2 with hc
    set g : Site l → ℝ := fun x => f x - c with hg
    have hPc : constProj *ᵥ (fun _ : Site l => c) = fun _ => c := bjp_constProj_const c
    have hfg : f = g + fun _ => c := by
      funext x
      simp [hg]
    have hKc : offConstInv U *ᵥ (fun _ : Site l => c) = 0 := by
      rw [← hPc, mulVec_mulVec, hKP, zero_mulVec]
    have hg0 : constProj *ᵥ g = 0 := by
      funext x
      have hsum : ∑ y, g y = 0 := bjp_sum_sub_mean f
      simp only [mulVec, dotProduct, constProj, of_apply, ← Finset.mul_sum, hsum, mul_zero,
        Pi.zero_apply]
    have h1 : f ⬝ᵥ (offConstInv U *ᵥ f) = g ⬝ᵥ (offConstInv U *ᵥ g) := by
      have h2 : offConstInv U *ᵥ f = offConstInv U *ᵥ g := by
        conv_lhs => rw [hfg]
        rw [mulVec_add, hKc, add_zero]
      rw [h2]
      conv_lhs => rw [hfg]
      rw [add_dotProduct]
      have h3 : (fun _ : Site l => c) ⬝ᵥ (offConstInv U *ᵥ g) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hKs, hKc, zero_dotProduct]
      rw [h3, add_zero]
    have h4 : offConstInv U *ᵥ g = (U + constProj)⁻¹ *ᵥ g := by
      rw [offConstInv, sub_mulVec, hg0, sub_zero]
    rw [hK, h1, h4]

/-- The reference form `𝓛̄_s` is positive semidefinite and decreasing in `s`, for every `s ≥ 0`. -/
private theorem bjp_ref_mono {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    let d₀ : RespData l := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    LoewnerLe 0 (refL d₀.Lap d₀.h s) ∧ LoewnerLe (refL d₀.Lap d₀.h t) (refL d₀.Lap d₀.h s) := by
  intro d₀
  have hY := edgeDefs_root_im hγ hm
  have hc₀ : d₀.h = m.im ^ 3 * γ / 𝔪 := (bjp_lap (l := l) h𝔪 hγ hm).1
  have hh0 : 0 < d₀.h := by rw [hc₀]; positivity
  have hUeq : ∀ r : ℝ, refU d₀.Lap d₀.h r =
      offConstInv d₀.Lap + (d₀.h⁻¹ * (Real.exp r - 1)) • offConst := fun r => by
    simp only [refU]
  obtain ⟨hVs, hVpsd, hVdet, hrep⟩ :
      (refU d₀.Lap d₀.h s + constProj)ᵀ = refU d₀.Lap d₀.h s + constProj ∧
        LoewnerLe 0 (refU d₀.Lap d₀.h s + constProj) ∧
        IsUnit (refU d₀.Lap d₀.h s + constProj).det ∧
        ∀ f : Site l → ℝ, f ⬝ᵥ (refL d₀.Lap d₀.h s *ᵥ f) =
          (fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) ⬝ᵥ
            ((refU d₀.Lap d₀.h s + constProj)⁻¹ *ᵥ fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) :=
    bjp_ref_rep h𝔪 hγ hcf hm hsym hs
  obtain ⟨-, -, hVtdet, hrept⟩ :
      (refU d₀.Lap d₀.h t + constProj)ᵀ = refU d₀.Lap d₀.h t + constProj ∧
        LoewnerLe 0 (refU d₀.Lap d₀.h t + constProj) ∧
        IsUnit (refU d₀.Lap d₀.h t + constProj).det ∧
        ∀ f : Site l → ℝ, f ⬝ᵥ (refL d₀.Lap d₀.h t *ᵥ f) =
          (fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) ⬝ᵥ
            ((refU d₀.Lap d₀.h t + constProj)⁻¹ *ᵥ fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) :=
    bjp_ref_rep h𝔪 hγ hcf hm hsym (hs.trans hst)
  set V := refU d₀.Lap d₀.h s + constProj with hVd
  set Vt := refU d₀.Lap d₀.h t + constProj with hVtd
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [zero_mulVec, dotProduct_zero, hrep]
    have h1 := bjp_var hVs hVpsd hVdet (fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) 0
    simpa using h1
  · rw [hrept, hrep]
    set g : Site l → ℝ := fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2 with hg
    set h := Vt⁻¹ *ᵥ g with hhd
    have hVth : Vt *ᵥ h = g := by
      rw [hhd, mulVec_mulVec, mul_nonsing_inv _ hVtdet, one_mulVec]
    have h1 := bjp_var hVs hVpsd hVdet g h
    have h2 : h ⬝ᵥ (V *ᵥ h) ≤ h ⬝ᵥ (Vt *ᵥ h) := by
      have e : Vt = V + (d₀.h⁻¹ * (Real.exp t - Real.exp s)) • offConst := by
        have ec : d₀.h⁻¹ * (Real.exp t - 1) =
            d₀.h⁻¹ * (Real.exp s - 1) + d₀.h⁻¹ * (Real.exp t - Real.exp s) := by ring
        rw [hVtd, hVd, hUeq t, hUeq s, ec, add_smul]
        abel
      rw [e, add_mulVec V, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h3 : 0 ≤ d₀.h⁻¹ * (Real.exp t - Real.exp s) :=
        mul_nonneg (inv_nonneg.2 hh0.le) (sub_nonneg.2 (Real.exp_le_exp.2 hst))
      exact le_add_of_nonneg_right (mul_nonneg h3 (bjp_offConst_nonneg h).1)
    rw [hVth] at h2
    have h4 : g ⬝ᵥ h = h ⬝ᵥ g := dotProduct_comm _ _
    linarith

/-! ### Large sizes -/

private theorem bjp_large (C r : ℝ) (hC : 0 < C) (hr : 0 < r) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → C * (2 + Real.log 𝔪) ≤ 𝔪 ^ r := by
  have h1 := (isLittleO_log_rpow_atTop hr).bound (c := (2 * C)⁻¹) (by positivity)
  have h2 := (tendsto_rpow_atTop hr).eventually_ge_atTop (4 * C)
  obtain ⟨𝔪₀, h⟩ := Filter.eventually_atTop.mp ((h1.and h2).and (Filter.eventually_ge_atTop 1))
  refine ⟨𝔪₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := h 𝔪 h𝔪
  have hp : 0 ≤ 𝔪 ^ r := Real.rpow_nonneg (by linarith) r
  rw [Real.norm_of_nonneg (Real.log_nonneg a3), Real.norm_of_nonneg hp] at a1
  have h3 : C * Real.log 𝔪 ≤ 𝔪 ^ r / 2 := by
    refine (mul_le_mul_of_nonneg_left a1 hC.le).trans (le_of_eq ?_)
    field_simp
  linarith

end

section

variable {l : ℕ} [NeZero l]

/-- The states of the joins have `h = h₀e^{−s}` with the scale `h₀` of the free data. -/
theorem borelJoinPoinc_baseData_h (H0 : Matrix (Site l) (Site l) ℂ) (E E' 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν ν' : Site l → ℂ) :
    (baseData H0 E 𝔪 γ Y p ν).h = (clData E' 𝔪 γ Y (0, 0) ν').h * Real.exp (-p.2) := by
  have h1 : (baseData H0 E 𝔪 γ Y p ν).h = Y ^ 2 * (γ * Real.exp (-p.2)) / (𝔪 / Y) := by
    simp only [RespData.h, baseData, remVar]
  have h2 : (clData E' 𝔪 γ Y (0, 0) ν' : RespData l).h = Y ^ 2 * γ / (𝔪 / Y) := by
    simp only [RespData.h, clData, remVar, neg_zero, Real.exp_zero, mul_one]
  rw [h1, h2]
  ring

/-- The local Poincaré inequality from the lower bound of (17.4) [eq:W4] and the incoming form
inequality: at a free root of the variance `γ`, for every time `s ≥ 0` with `Y ≤ e^s` and every
state `d` with `h = h₀e^{−s}` and `𝓛 ≽ 𝓛̄_s/2`, it holds with the constant `6400/c_f + 800`. -/
theorem borelJoinPoinc_of_symbol {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf) {s : ℝ}
    (hs : 0 ≤ s) (hes : m.im ≤ Real.exp s) (d : RespData l) :
    let d₀ : RespData l := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    d.h = d₀.h * Real.exp (-s) → LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap d₀.h s) d.Lap →
    LocalPoinc d (6400 / cf + 800) := by
  intro d₀ hh hLoew f
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY := edgeDefs_root_im hγ hm
  have hc₀ : d₀.h = m.im ^ 3 * γ / 𝔪 := (bjp_lap (l := l) h𝔪0 hγ hm).1
  have hc0 : 0 < d₀.h := by rw [hc₀]; positivity
  have hh0 : 0 < d.h := by rw [hh]; positivity
  have hturn : d.h ≤ m.im ^ 2 * γ / 𝔪 := by
    have h1 : m.im * Real.exp (-s) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hes
    calc d.h = (m.im ^ 2 * γ / 𝔪) * (m.im * Real.exp (-s)) := by rw [hh, hc₀]; ring
      _ ≤ (m.im ^ 2 * γ / 𝔪) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  have hh1 : d.h ≤ 1 := by
    refine hturn.trans ?_
    rw [div_le_one h𝔪0]
    exact (bjp_Ysq (l := l) hγ hm).trans h𝔪
  have hfacts := bjp_facts h𝔪0 hγ hcf hm hsym hs
  obtain ⟨⟨hLT, hLP, hLdet⟩, hU0, hST, hS0, hSP, hSdet⟩ :
      (d₀.Lapᵀ = d₀.Lap ∧ d₀.Lap * constProj = 0 ∧ IsUnit (d₀.Lap + constProj).det) ∧
        LoewnerLe 0 (offConstInv d₀.Lap) ∧
        ((refU d₀.Lap d₀.h s)ᵀ = refU d₀.Lap d₀.h s ∧ LoewnerLe 0 (refU d₀.Lap d₀.h s) ∧
          refU d₀.Lap d₀.h s * constProj = 0 ∧
          IsUnit (refU d₀.Lap d₀.h s + constProj).det) := hfacts
  have hUs : refU d₀.Lap d₀.h s = offConstInv d₀.Lap + (d₀.h⁻¹ * (Real.exp s - 1)) • offConst := by
    simp only [refU]
  -- the window form and its representative
  set A : Site l → Site l → ℝ := fun x z =>
    if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then 1 else 0 with hA
  have hAsym : ∀ x z, A x z = A z x := fun x z => by simp only [hA, bjp_td_comm x z]
  have hAsq : ∀ x z, A x z * A x z = A x z := fun x z => by
    simp only [hA]; split_ifs <;> ring
  have hA0 : ∀ x z, 0 ≤ A x z := fun x z => by
    simp only [hA]; split_ifs <;> norm_num
  set Q : (Site l → ℝ) → ℝ := fun u => d.h ^ 2 * ∑ x, ∑ z, A x z * (u x - u z) ^ 2 with hQ
  have hQ0 : ∀ u, 0 ≤ Q u := fun u => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => mul_nonneg (hA0 x z) (sq_nonneg _))
  have hQeq : ∀ u : Site l → ℝ, Q u = d.h ^ 2 * ∑ x, ∑ z,
      (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (u x - u z) ^ 2 else 0) := by
    intro u
    simp only [hQ, hA, ite_mul, one_mul, zero_mul]
  set g : Site l → ℝ := fun x => 2 * d.h ^ 2 * ∑ z, A x z * (f x - f z) with hg
  have hbil : ∀ u : Site l → ℝ,
      g ⬝ᵥ u = d.h ^ 2 * ∑ x, ∑ z, (A x z * (f x - f z)) * (A x z * (u x - u z)) := by
    intro u
    have h1 : g ⬝ᵥ u = 2 * d.h ^ 2 * ∑ x, ∑ z, A x z * (f x - f z) * u x := by
      simp only [dotProduct, hg, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    have h2 : ∑ x, ∑ z, A x z * (f x - f z) * u x = -∑ x, ∑ z, A x z * (f x - f z) * u z := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hAsym z x]; ring
    have h3 : ∑ x, ∑ z, (A x z * (f x - f z)) * (A x z * (u x - u z)) =
        (∑ x, ∑ z, A x z * (f x - f z) * u x) - ∑ x, ∑ z, A x z * (f x - f z) * u z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      linear_combination ((f x - f z) * (u x - u z)) * hAsq x z
    rw [h1, h3]
    linear_combination d.h ^ 2 * h2
  have hsq : ∀ u : Site l → ℝ, ∑ x, ∑ z, (A x z * (u x - u z)) ^ 2 =
      ∑ x, ∑ z, A x z * (u x - u z) ^ 2 := fun u =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
      linear_combination (u x - u z) ^ 2 * hAsq x z
  have hfg : g ⬝ᵥ f = Q f := by
    have h1 : g ⬝ᵥ f = d.h ^ 2 * ∑ x, ∑ z, (A x z * (f x - f z)) ^ 2 :=
      (hbil f).trans (by simp only [sq])
    rw [h1, hsq f]
  have hg1 : ∑ x, g x = 0 := by
    have h := hbil (fun _ => 1)
    simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
    simpa [dotProduct] using h
  have hPg : constProj *ᵥ g = 0 := by
    funext x
    simp only [mulVec, dotProduct, constProj, of_apply, ← Finset.mul_sum, hg1, mul_zero,
      Pi.zero_apply]
  have hOg : offConst *ᵥ g = g := by
    rw [offConst, sub_mulVec, one_mulVec, hPg, sub_zero]
  have hCS : ∀ u : Site l → ℝ, (g ⬝ᵥ u) ^ 2 ≤ Q f * Q u := by
    intro u
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
      (fun p : Site l × Site l => A p.1 p.2 * (f p.1 - f p.2))
      (fun p : Site l × Site l => A p.1 p.2 * (u p.1 - u p.2))
    simp only [Finset.sum_product] at h
    rw [hsq f, hsq u] at h
    rw [hbil, mul_pow]
    calc (d.h ^ 2) ^ 2 * (∑ x, ∑ z, (A x z * (f x - f z)) * (A x z * (u x - u z))) ^ 2
        ≤ (d.h ^ 2) ^ 2 * ((∑ x, ∑ z, A x z * (f x - f z) ^ 2) *
          (∑ x, ∑ z, A x z * (u x - u z) ^ 2)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = Q f * Q u := by simp only [hQ]; ring
  have hgg : g ⬝ᵥ g ≤ 400 * d.h * Q f := by
    have hx : ∀ x, g x * g x ≤ 4 * (d.h ^ 2) ^ 2 * (100 / d.h) *
        ∑ z, A x z * (f x - f z) ^ 2 := by
      intro x
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => A x z)
        (fun z => A x z * (f x - f z))
      have h1 : ∑ z, A x z * (A x z * (f x - f z)) = ∑ z, A x z * (f x - f z) :=
        Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, hAsq]
      have h2 : ∑ z, A x z ^ 2 = ∑ z, A x z :=
        Finset.sum_congr rfl fun z _ => by rw [sq, hAsq]
      have h3 : ∑ z, (A x z * (f x - f z)) ^ 2 = ∑ z, A x z * (f x - f z) ^ 2 :=
        Finset.sum_congr rfl fun z _ => by linear_combination (f x - f z) ^ 2 * hAsq x z
      rw [h1, h2, h3] at h
      have h4 : ∑ z, A x z ≤ 100 / d.h := bjp_deg d.h hh0 hh1 x
      have h5 : 0 ≤ ∑ z, A x z * (f x - f z) ^ 2 :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hA0 x z) (sq_nonneg _)
      calc g x * g x = 4 * (d.h ^ 2) ^ 2 * (∑ z, A x z * (f x - f z)) ^ 2 := by
            simp only [hg]; ring
        _ ≤ 4 * (d.h ^ 2) ^ 2 * ((100 / d.h) * ∑ z, A x z * (f x - f z) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right h4 h5
        _ = _ := by ring
    calc g ⬝ᵥ g ≤ ∑ x, 4 * (d.h ^ 2) ^ 2 * (100 / d.h) * ∑ z, A x z * (f x - f z) ^ 2 :=
          Finset.sum_le_sum fun x _ => hx x
      _ = 400 * d.h * Q f := by
          rw [← Finset.mul_sum]
          simp only [hQ]
          field_simp
          ring
  -- the free state
  set u : Site l → ℝ := offConstInv d₀.Lap *ᵥ g with hu
  have hLu : d₀.Lap *ᵥ u = g := by
    rw [hu, mulVec_mulVec, (bjp_inv hLT hLP hLdet).2.1, hOg]
  set R : ℝ := g ⬝ᵥ u with hR
  have hR0 : 0 ≤ R := by
    have h := hU0 g
    rwa [zero_mulVec, dotProduct_zero] at h
  have hRb : R ≤ 3200 / cf * Q f := by
    have h1 : Q u ≤ 3200 / cf * R := by
      have h : d.h ^ 2 * ∑ x, ∑ z,
          (if (torusDist x z : ℝ) ≤ 4 / Real.sqrt d.h then (u x - u z) ^ 2 else 0) ≤
          3200 / cf * (u ⬝ᵥ (d₀.Lap *ᵥ u)) :=
        bjp_free_poinc h𝔪0 hγ hcf hm hsym hh0 hh1 hturn u
      rwa [hLu, dotProduct_comm u g, ← hQeq] at h
    have h2 : R ^ 2 ≤ Q f * (3200 / cf * R) :=
      (hCS u).trans (mul_le_mul_of_nonneg_left h1 (hQ0 f))
    rcases hR0.lt_or_eq with h | h
    · have h3 : R * R ≤ (3200 / cf * Q f) * R := by linear_combination h2
      exact le_of_mul_le_mul_right h3 h
    · rw [← h]; exact mul_nonneg (div_nonneg (by norm_num) hcf.le) (hQ0 f)
  -- the reference form
  set α : ℝ := d₀.h⁻¹ * (Real.exp s - 1) with hα
  have hα0 : 0 ≤ α :=
    mul_nonneg (inv_nonneg.mpr hc0.le) (by linarith [Real.one_le_exp hs])
  set U : Matrix (Site l) (Site l) ℝ := refU d₀.Lap d₀.h s with hU
  set K : Matrix (Site l) (Site l) ℝ := offConstInv U with hK
  obtain ⟨hKU, -, hKT, hPK⟩ : K * U = offConst ∧ U * K = offConst ∧ Kᵀ = K ∧
      constProj * K = 0 := bjp_inv hST hSP hSdet
  set D : ℝ := 3200 / cf + 400 with hD
  have hD0 : 0 < D := by have := div_pos (by norm_num : (0 : ℝ) < 3200) hcf; positivity
  set t : ℝ := D⁻¹ with ht
  set w : Site l → ℝ := t • g with hw
  have hKUw : K *ᵥ (U *ᵥ w) = w := by
    rw [mulVec_mulVec, hKU, hw, mulVec_smul, hOg]
  have hdotK : ∀ a b : Site l → ℝ, (K *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (K *ᵥ b) := fun a b => by
    rw [dotProduct_mulVec a K b, ← mulVec_transpose, hKT]
  have hKf : f ⬝ᵥ (K *ᵥ f) ≥ 2 * (w ⬝ᵥ f) - (U *ᵥ w) ⬝ᵥ w := by
    set v : Site l → ℝ := f - U *ᵥ w with hv
    have h0 : 0 ≤ (K *ᵥ v) ⬝ᵥ (U *ᵥ (K *ᵥ v)) := by
      have h := hS0 (K *ᵥ v)
      rwa [zero_mulVec, dotProduct_zero] at h
    have h1 : (K *ᵥ v) ⬝ᵥ (U *ᵥ (K *ᵥ v)) = v ⬝ᵥ (K *ᵥ v) := by
      rw [hdotK, mulVec_mulVec, mulVec_mulVec, hKU, offConst, Matrix.sub_mul, Matrix.one_mul,
        hPK, sub_zero]
    have h2 : v ⬝ᵥ (K *ᵥ v) =
        f ⬝ᵥ (K *ᵥ f) - 2 * (w ⬝ᵥ f) + (U *ᵥ w) ⬝ᵥ w := by
      have e1 : f ⬝ᵥ (K *ᵥ (U *ᵥ w)) = w ⬝ᵥ f := by rw [hKUw, dotProduct_comm]
      have e2 : (U *ᵥ w) ⬝ᵥ (K *ᵥ f) = w ⬝ᵥ f := by rw [← hdotK, hKUw]
      have e3 : (U *ᵥ w) ⬝ᵥ (K *ᵥ (U *ᵥ w)) = (U *ᵥ w) ⬝ᵥ w := by rw [hKUw]
      rw [hv, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, e1, e2, e3]
      ring
    rw [h1, h2] at h0
    linarith
  have hUw : (U *ᵥ w) ⬝ᵥ w = t ^ 2 * (R + α * (g ⬝ᵥ g)) := by
    have h1 : U *ᵥ g = u + α • g := by
      rw [hUs, add_mulVec, smul_mulVec, hOg]
    rw [hw, mulVec_smul, smul_dotProduct, dotProduct_smul, h1, add_dotProduct, smul_dotProduct,
      dotProduct_comm u g]
    simp only [smul_eq_mul]
    ring
  have hαg : α * (g ⬝ᵥ g) ≤ 400 * Q f := by
    have h1 : α * d.h ≤ 1 := by
      have e : α * d.h = 1 - Real.exp (-s) := by
        rw [hα, hh, Real.exp_neg]
        have : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
        field_simp
      rw [e]; linarith [Real.exp_pos (-s)]
    calc α * (g ⬝ᵥ g) ≤ α * (400 * d.h * Q f) := mul_le_mul_of_nonneg_left hgg hα0
      _ = (α * d.h) * (400 * Q f) := by ring
      _ ≤ 1 * (400 * Q f) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num) (hQ0 f))
      _ = 400 * Q f := one_mul _
  have hmain : Q f / D ≤ f ⬝ᵥ (K *ᵥ f) := by
    have hwf : w ⬝ᵥ f = t * Q f := by rw [hw, smul_dotProduct, hfg, smul_eq_mul]
    have h1 : (U *ᵥ w) ⬝ᵥ w ≤ t ^ 2 * (D * Q f) := by
      rw [hUw]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : D * Q f = 3200 / cf * Q f + 400 * Q f := by rw [hD]; ring
      linarith
    have h2 : t ^ 2 * (D * Q f) = t * Q f := by rw [ht]; field_simp
    have h3 : Q f / D = t * Q f := by rw [ht, div_eq_inv_mul]
    rw [h3]
    rw [hwf] at hKf
    linarith
  have hL : (1 / 2 : ℝ) * (f ⬝ᵥ (K *ᵥ f)) ≤ f ⬝ᵥ (d.Lap *ᵥ f) := by
    have h := hLoew f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
    have e : refL d₀.Lap d₀.h s = K := by simp only [refL, hK, hU]
    rwa [e] at h
  rw [← hQeq]
  have h1 : Q f ≤ D * (f ⬝ᵥ (K *ᵥ f)) := by
    have := (div_le_iff₀ hD0).mp hmain
    linarith
  have e : 6400 / cf + 800 = 2 * D := by rw [hD]; ring
  rw [e]
  calc Q f ≤ D * (f ⬝ᵥ (K *ᵥ f)) := h1
    _ ≤ D * (2 * (f ⬝ᵥ (d.Lap *ᵥ f))) := mul_le_mul_of_nonneg_left (by linarith) hD0.le
    _ = 2 * D * (f ⬝ᵥ (d.Lap *ᵥ f)) := by ring

/-- The reference form `𝓛̄_s` on a fixed torus, from (17.4) [eq:W4]: it is positive semidefinite,
decreasing in `s`, and at least `M⁻¹` times the squared distance to constants when
`M ≥ l²/c_f + 1 + h₀⁻¹(e^s − 1)`; here `Y²γ/𝔪 ≥ l^{−2}`. -/
theorem borelJoinPoinc_reference {𝔪 γ E cf Cf : ℝ} {m : ℂ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ)
    (hcf : 0 < cf) (hm : FreeRoot l E γ m) (hsym : FrameSymbol l 𝔪 γ E m cf Cf)
    (hη : 1 / (l : ℝ) ^ 2 ≤ m.im ^ 2 * γ / 𝔪) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let d₀ : RespData l := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    LoewnerLe 0 (refL d₀.Lap d₀.h s) ∧ LoewnerLe (refL d₀.Lap d₀.h t) (refL d₀.Lap d₀.h s) ∧
      ∀ M : ℝ, (l : ℝ) ^ 2 / cf + 1 + d₀.h⁻¹ * (Real.exp s - 1) ≤ M → ∀ f : Site l → ℝ,
        M⁻¹ * ∑ x, (f x - (∑ y, f y) / (l : ℝ) ^ 2) ^ 2 ≤ f ⬝ᵥ (refL d₀.Lap d₀.h s *ᵥ f) := by
  intro d₀
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY := edgeDefs_root_im hγ hm
  have hl := bjp_l2 (l := l)
  have hc₀ : d₀.h = m.im ^ 3 * γ / 𝔪 := (bjp_lap (l := l) h𝔪0 hγ hm).1
  have hh0 : 0 < d₀.h := by rw [hc₀]; positivity
  have hUeq : ∀ r : ℝ, refU d₀.Lap d₀.h r =
      offConstInv d₀.Lap + (d₀.h⁻¹ * (Real.exp r - 1)) • offConst := fun r => by
    simp only [refU]
  obtain ⟨hVs, hVpsd, hVdet, hrep⟩ :
      (refU d₀.Lap d₀.h s + constProj)ᵀ = refU d₀.Lap d₀.h s + constProj ∧
        LoewnerLe 0 (refU d₀.Lap d₀.h s + constProj) ∧
        IsUnit (refU d₀.Lap d₀.h s + constProj).det ∧
        ∀ f : Site l → ℝ, f ⬝ᵥ (refL d₀.Lap d₀.h s *ᵥ f) =
          (fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) ⬝ᵥ
            ((refU d₀.Lap d₀.h s + constProj)⁻¹ *ᵥ fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2) :=
    bjp_ref_rep h𝔪0 hγ hcf hm hsym hs
  have hmono : LoewnerLe 0 (refL d₀.Lap d₀.h s) ∧
      LoewnerLe (refL d₀.Lap d₀.h t) (refL d₀.Lap d₀.h s) :=
    bjp_ref_mono h𝔪0 hγ hcf hm hsym hs hst
  set V := refU d₀.Lap d₀.h s + constProj with hVd
  refine ⟨hmono.1, hmono.2, fun M hM f => ?_⟩
  · rw [hrep]
    set g : Site l → ℝ := fun x => f x - (∑ y, f y) / (l : ℝ) ^ 2 with hg
    have hes : 0 ≤ d₀.h⁻¹ * (Real.exp s - 1) :=
      mul_nonneg (inv_nonneg.2 hh0.le) (sub_nonneg.2 (Real.one_le_exp hs))
    have hlc : 0 ≤ (l : ℝ) ^ 2 / cf := div_nonneg hl.le hcf.le
    have hM0 : 0 < M := by linarith
    -- the upper bound `V ≼ M`
    have hup : ∀ h : Site l → ℝ, h ⬝ᵥ (V *ᵥ h) ≤ M * ∑ x, h x ^ 2 := by
      intro h
      have hLdet : IsUnit (d₀.Lap + constProj).det := by
        have h1 := (bjp_facts (l := l) h𝔪0 hγ hcf hm hsym hs).1.2.2
        exact h1
      set W := d₀.Lap + constProj with hW
      have e : V = W⁻¹ + (d₀.h⁻¹ * (Real.exp s - 1)) • offConst := by
        rw [hVd, hUeq s, offConstInv, ← hW]
        abel
      set lam : ℝ := min (cf / (l : ℝ) ^ 2) 1 with hlam
      have hlam0 : 0 < lam := lt_min (div_pos hcf hl) one_pos
      have hWlow : ∀ u : Site l → ℝ, lam * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (W *ᵥ u) := by
        intro u
        have h1 : min (cf * min (m.im ^ 2 * γ / 𝔪) (1 / (l : ℝ) ^ 2)) 1 * ∑ x, u x ^ 2 ≤
            u ⬝ᵥ (W *ᵥ u) := (bjp_free_low h𝔪0 hγ hcf hm hsym).2.2 u
        rwa [min_eq_right hη, mul_one_div] at h1
      have hWinv : h ⬝ᵥ (W⁻¹ *ᵥ h) ≤ lam⁻¹ * ∑ x, h x ^ 2 := by
        set u := W⁻¹ *ᵥ h with hu
        have hWu : W *ᵥ u = h := by
          rw [hu, mulVec_mulVec, mul_nonsing_inv _ hLdet, one_mulVec]
        have h1 := hWlow u
        rw [hWu, dotProduct_comm u h] at h1
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h u
        have h3 : h ⬝ᵥ u = ∑ x, h x * u x := by simp only [dotProduct]
        rw [← h3] at h2
        set A := ∑ x, h x ^ 2 with hA
        set B := ∑ x, u x ^ 2 with hB
        have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
        set q := h ⬝ᵥ u with hq
        have hq0 : 0 ≤ q := (mul_nonneg hlam0.le hB0).trans h1
        have h4 : q ^ 2 * lam ≤ A * q := by
          have h5 := mul_le_mul_of_nonneg_left h1 hA0
          have h6 := mul_le_mul_of_nonneg_right h2 hlam0.le
          nlinarith
        rw [inv_mul_eq_div, le_div_iff₀ hlam0]
        rcases hq0.lt_or_eq with hq1 | hq1
        · have h7 : q * (q * lam) ≤ q * A := by
            nlinarith
          exact le_of_mul_le_mul_left h7 hq1
        · rw [← hq1, zero_mul]
          exact hA0
      have hlaminv : lam⁻¹ ≤ (l : ℝ) ^ 2 / cf + 1 := by
        rcases le_total (cf / (l : ℝ) ^ 2) 1 with h1 | h1
        · rw [hlam, min_eq_left h1, inv_div]
          linarith
        · rw [hlam, min_eq_right h1, inv_one]
          linarith
      rw [e, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hA0 : 0 ≤ ∑ x, h x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := hWinv.trans (mul_le_mul_of_nonneg_right hlaminv hA0)
      have h2 := mul_le_mul_of_nonneg_left (bjp_offConst_nonneg h).2 hes
      have h3 := mul_le_mul_of_nonneg_right hM hA0
      linear_combination h1 + h2 + h3
    set h : Site l → ℝ := fun x => M⁻¹ * g x with hhd
    have h1 := bjp_var hVs hVpsd hVdet g h
    have h2 := hup h
    have h3 : h ⬝ᵥ g = M⁻¹ * ∑ x, g x ^ 2 := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [hhd]; ring
    have h4 : M * ∑ x, h x ^ 2 = M⁻¹ * ∑ x, g x ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hhd]
      field_simp
    linarith

end

/-- The local Poincaré inequality over a frame record: for all large `𝔪`, every state `d` with
`h = h₀e^{−s}`, `s ≥ d log 𝔟` and `𝓛 ≽ 𝓛̄_s/2` satisfies it with the constant `6400/c_f + 800`,
which does not depend on `A_b` or `B₀`. -/
theorem borelJoinPoinc_localPoinc (U : UnitFrame) {c₀ C₀ cf Cf : ℝ} (hcf : 0 < cf)
    (hbase : U.BaseOK) (hroot : U.RootOK c₀ C₀) (hsym : U.SymbolOK cf Cf) :
    ∀ Ab : ℝ, 1 ≤ Ab → ∃ 𝔪₁ : ℝ, ∀ (B₀ L₀ Ag 𝔪 γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ)
      (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₁ ≤ 𝔪 →
      U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k → ∀ (d : RespData l) (s : ℝ),
      let d₀ : RespData l := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
      dExp * Real.log 𝔟 ≤ s → d.h = d₀.h * Real.exp (-s) →
      LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap d₀.h s) d.Lap → LocalPoinc d (6400 / cf + 800) := by
  intro Ab hAb
  obtain ⟨𝔪b, hb⟩ := hbase Ab
  obtain ⟨𝔪r, hr⟩ := hroot Ab
  obtain ⟨𝔪s, hs'⟩ := hsym Ab
  have hAb0 : 0 < Ab := by linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  obtain ⟨𝔪l, hl⟩ := bjp_large (max C₀ 1) (dExp / Ab)
    (lt_of_lt_of_le one_pos (le_max_right _ _)) (div_pos hdE hAb0)
  refine ⟨max 1 (max 𝔪b (max 𝔪r (max 𝔪s 𝔪l))), ?_⟩
  intro B₀ L₀ Ag 𝔪 γ 𝔟 l _ E m n g N k h𝔪 hf d s d₀ hs hh hLoew
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪1, hmb, hmr, hms, hml⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨⟨hγ, -, h𝔟, -, h𝔟Ab, -, -, -, hm⟩, -⟩ := hb B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k hmb hf
  obtain ⟨-, hY, -⟩ := hr B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k hmr hf
  have hfs := hs' B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k hms hf
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hYr : m.im ≤ 𝔪 ^ (dExp / Ab) :=
    hY.trans ((mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by linarith)).trans (hl 𝔪 hml))
  have hlogb : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔟Ab
    rwa [Real.log_rpow h𝔟] at this
  have hb0 : 0 ≤ Real.log 𝔟 := nonneg_of_mul_nonneg_right (hlog0.trans hlogb) hAb0
  have hs0 : 0 ≤ s := le_trans (mul_nonneg hdE.le hb0) hs
  have hes : m.im ≤ Real.exp s := by
    refine hYr.trans ?_
    rw [Real.rpow_def_of_pos h𝔪0]
    refine Real.exp_le_exp.mpr (le_trans ?_ hs)
    rw [mul_div_assoc', div_le_iff₀ hAb0]
    calc Real.log 𝔪 * dExp ≤ (Ab * Real.log 𝔟) * dExp :=
          mul_le_mul_of_nonneg_right hlogb hdE.le
      _ = dExp * Real.log 𝔟 * Ab := by ring
  exact borelJoinPoinc_of_symbol h𝔪1 hγ hcf hm hfs hs0 hes d hh hLoew

end AndersonEdge
