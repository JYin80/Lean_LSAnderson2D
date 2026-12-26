module

public import AndersonEdge.Lower.DiagonalForm
public import AndersonEdge.Lower.Levels
public import AndersonEdge.Returns.Elapsed

/-!
# Point masses, and the inserted diagonal on the schedule (§35.4)

The additional point masses after (35.19) [eq:I20], and (35.19) [eq:I20] with the cells of scaled
side comparable to `δ = e^{−L}` and `K = u^C`, in the form that the return structure of §§25, 42
uses.
-/

@[expose] public section

open Anderson2D (torusDist)
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge.Lower

variable {N : ℕ} [NeZero N]

/-! ### The point estimate and the point masses -/

open Classical in
/-- The moved diagonal `(Pd)_a = ∑_{j : p_j = a} z_j`, (35.4) [eq:I4], for signed masses `z_j` at
the sites `p_j`. -/
def pointDiag {ι : Type*} (J : Finset ι) (p : ι → Site N) (z : ι → ℝ) (x : Site N) : ℝ :=
  ∑ j ∈ J, if p j = x then z j else 0

/-! ### The schedule -/

/-- A power of `u` times `e^{−u^b}` with `b > 0` is eventually small. -/
private lemma diagonalPoint_decay (a B : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in Filter.atTop, B * u ^ a * Real.exp (-u ^ b) ≤ ε := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / b) 1 one_pos).comp
    (tendsto_rpow_atTop hb)).const_mul B
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hε, Filter.eventually_ge_atTop (0 : ℝ)] with u h1 hu
  have e : (u ^ b) ^ (a / b) = u ^ a := by
    rw [← Real.rpow_mul hu, mul_div_cancel₀ _ hb.ne']
  simp only [Function.comp_apply, e, neg_one_mul] at h1
  rwa [mul_assoc]

/-- The absolute form of the moved diagonal is at most the sum of the masses at their sites. -/
private lemma diagonalPoint_sum {ι : Type*} (J : Finset ι) (p : ι → Site N) (z : ι → ℝ)
    (w : Site N → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x, |pointDiag J p z x| * w x ≤ ∑ j ∈ J, |z j| * w (p j) := by
  classical
  have h : ∀ x, |pointDiag J p z x| * w x ≤ ∑ j ∈ J, if p j = x then |z j| * w x else 0 := by
    intro x
    unfold pointDiag
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hw x)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [abs_zero, zero_mul]
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- (35.19) [eq:I20] on the schedule: cells of scaled side at most `2e^{−L}`, `L = u^{2ε}`, the
local second norm `hu^{C₁}` of (35.3) [eq:I3], and `log(1/h) ≤ C₂u`. Every fixed `ε` is allowed, and
only the power `C_ε` depends on it. The masses may be those of any subcollection. -/
theorem schedule_formSmall {C₁ C₂ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Cε u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 → 1 ≤ h * N →
      Real.log (1 / h) ≤ C₂ * u → ∀ (ι : Type) (J : Finset ι) (corner : ι → Site N) (s₁ s₂ : ι → ℕ)
        (n : ℕ), CellFamily J corner s₁ s₂ n → h * n ≤ 2 * Real.exp (-listCost u) →
      ∀ d : Site N → ℝ, LocalSq h (u ^ C₁) d → ∀ (z : ι → ℝ) (p : ι → Site N),
        (∀ j ∈ J, |z j| ≤ ∑ x ∈ latBox (corner j) (s₁ j) (s₂ j), |d x|) →
        (∀ j ∈ J, p j ∈ latBox (corner j) (s₁ j) (s₂ j)) →
          FormSmall ε (u ^ Cε * h ^ 2) (pointDiag J p z) := by
  obtain ⟨Cm, hCm, H⟩ := masses_form
  have hb : (0 : ℝ) < 2 * fineExp := by unfold fineExp; norm_num
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 (((Filter.eventually_ge_atTop (1 : ℝ)).and
    (Filter.eventually_ge_atTop (Cm / ε))).and
    (diagonalPoint_decay (C₁ + 1) (2 * Cm * (1 + C₂)) hb hε))
  refine ⟨2 * C₁ + 1, u₀, fun u hu N _ h hh h1 hN hlog ι J corner s₁ s₂ n hJ hn d hd z p hz hp f
    => ?_⟩
  obtain ⟨⟨hu1, huC⟩, hdec⟩ := hu₀ u hu
  have hu0 : 0 < u := by linarith
  have hK : 1 ≤ u ^ C₁ := Real.one_le_rpow hu1 hC₁
  have hL : 1 ≤ listCost u := Real.one_le_rpow hu1 hb.le
  have hexp : 2 * Real.exp (-listCost u) ≤ 1 := by
    have h2 : 2 ≤ Real.exp (listCost u) := by
      linarith [Real.add_one_le_exp (listCost u)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h2
  have hhn : h * n ≤ 1 := hn.trans hexp
  have hlogn : Real.log n ≤ C₂ * u := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · refine le_trans (Real.log_le_log (by exact_mod_cast h0) ?_) hlog
      rw [le_div_iff₀ hh]
      linarith [mul_comm h (n : ℝ)]
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hsmall : Cm * u ^ C₁ * (h * n) * (1 + Real.log n) ≤ ε := by
    have h2 : 1 + Real.log n ≤ (1 + C₂) * u := by nlinarith
    have h3 : Cm * u ^ C₁ * (h * n) * (1 + Real.log n) ≤
        Cm * u ^ C₁ * (2 * Real.exp (-listCost u)) * ((1 + C₂) * u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) h2 (by linarith) (by positivity)
    refine h3.trans (le_of_eq_of_le ?_ hdec)
    rw [Real.rpow_add hu0, Real.rpow_one]
    unfold listCost
    ring
  have hmass := H N h (u ^ C₁) ε hh h1 hN hK hε hε1 ι J corner s₁ s₂ n hJ hhn hsmall d hd
    (fun j => |z j|) p (fun j hj => ⟨abs_nonneg _, hz j hj⟩) hp f
  have hpow : Cm * (u ^ C₁) ^ 2 / ε ≤ u ^ (2 * C₁ + 1) := by
    have e : u ^ (2 * C₁ + 1) = (u ^ C₁) ^ 2 * u := by
      rw [two_mul, Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one, sq]
    have e' : Cm * (u ^ C₁) ^ 2 / ε = (u ^ C₁) ^ 2 * (Cm / ε) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left huC (sq_nonneg _)
  have hM : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (diagonalPoint_sum J p z (fun x => ‖f x‖ ^ 2) fun x => sq_nonneg _).trans
    (hmass.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg h)) hM)

end AndersonEdge.Lower
