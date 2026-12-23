module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Anderson2D.Stage.RowExpWeight

/-!
# The shell estimate of the exponential row tests

The estimate (14.13) [wa:shells] of §14.5 of Proposition 8 [wa:prop]: the Hilbert cost of the
restriction of a matrix to a distance shell of the torus, the interpolation of the shells of `C`
between the operator norm and the Hilbert–Schmidt norm with the weight `h`, and the bound of the
insertions `C𝒱C` and `C[u]C` of (13.2) [cl:coeff] in the weighted Hilbert–Schmidt norm.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Restriction to a distance shell -/

/-- `‖χ(a)‖ = 1` for the standard character of the cyclic group. -/
private theorem rowExpShell_char_norm (a : ZMod l) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- `‖χ(a) − 1‖ ≥ 4 min(v, l − v)/l`, in the form
`2/‖χ(a) − 1‖ ≤ (l/2)(1/v + 1/(l − v))` for the representative `0 < v < l` of `a`. -/
private theorem rowExpShell_char_sub {a : ZMod l} (ha : a ≠ 0) :
    2 / ‖ZMod.stdAddChar a - 1‖ ≤ (l : ℝ) / 2 * (1 / (a.val : ℝ) + 1 / ((l : ℝ) - a.val)) := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hv : (0 : ℝ) < a.val :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).1 h))
  have hvl : (a.val : ℝ) < l := Nat.cast_lt.2 (ZMod.val_lt a)
  have hpi := Real.pi_pos
  have e1 : ZMod.stdAddChar a = Complex.exp (Complex.I * ((2 * Real.pi * a.val / l : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have hx : 2 * Real.pi * a.val / l / 2 = Real.pi * (a.val / l) := by ring
  have hθ0 : (0 : ℝ) < a.val / l := by positivity
  have hθ1 : (a.val : ℝ) / l < 1 := (div_lt_one hl).2 hvl
  have hs : 0 < Real.sin (Real.pi * (a.val / l)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one, hx, Real.norm_of_nonneg (by positivity)]
  have hlv : 0 < (l : ℝ) - a.val := by linarith
  have hr1 : 0 < 1 / (a.val : ℝ) := by positivity
  have hr2 : 0 < 1 / ((l : ℝ) - a.val) := by positivity
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * θ ≤ Real.sin (Real.pi * θ) := fun θ h0 h1 => by
    have h := Real.mul_le_sin (x := Real.pi * θ) (by positivity) (by nlinarith)
    calc 2 * θ = 2 / Real.pi * (Real.pi * θ) := by field_simp
      _ ≤ _ := h
  rcases le_total ((a.val : ℝ) / l) (1 / 2) with h | h
  · have h1 := key _ hθ0 h
    calc 2 / (2 * Real.sin (Real.pi * (a.val / l))) ≤ 2 / (2 * (2 * (a.val / l))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (l : ℝ) / 2 * (1 / (a.val : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h1 := key (1 - a.val / l) (by linarith) (by linarith)
    have h2 : Real.sin (Real.pi * (1 - a.val / l)) = Real.sin (Real.pi * (a.val / l)) := by
      rw [← Real.sin_pi_sub]
      congr 1
      ring
    rw [h2] at h1
    have h3 : 1 - (a.val : ℝ) / l = (l - a.val) / l := by field_simp
    rw [h3] at h1
    calc 2 / (2 * Real.sin (Real.pi * (a.val / l))) ≤ 2 / (2 * (2 * ((l - a.val) / l))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = (l : ℝ) / 2 * (1 / ((l : ℝ) - a.val)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A sum over the cyclic group of a function of the representative. -/
private theorem rowExpShell_sum_val {E : Type*} [AddCommMonoid E] (g : ℕ → E) :
    ∑ a : ZMod l, g a.val = ∑ n ∈ Finset.range l, g n := by
  refine Finset.sum_nbij (fun a => a.val) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a))
    (fun a _ b _ h => ZMod.val_injective l h) (fun n hn => ?_) fun a _ => rfl
  exact ⟨(n : ZMod l), by simp, ZMod.val_cast_of_lt (Finset.mem_range.1 (by simpa using hn))⟩

omit [NeZero l] in
/-- `Σ_{0<n<l} (1/n + 1/(l − n))/2 ≤ 1 + log l`. -/
private theorem rowExpShell_harm :
    ∑ n ∈ (Finset.range l).erase 0, 1 / 2 * (1 / (n : ℝ) + 1 / ((l : ℝ) - n)) ≤
      1 + Real.log l := by
  have hE : (Finset.range l).erase 0 = Finset.Ico 1 l := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have h1 : ∑ n ∈ Finset.Ico 1 l, 1 / (n : ℝ) ≤ 1 + Real.log l := by
    refine le_trans ?_ (harmonic_le_one_add_log l)
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
    rw [Finset.mem_Ico] at hn
    exact Finset.mem_Icc.2 ⟨hn.1, hn.2.le⟩
  have h2 : ∑ n ∈ Finset.Ico 1 l, 1 / ((l : ℝ) - n) = ∑ n ∈ Finset.Ico 1 l, 1 / (n : ℝ) := by
    refine Finset.sum_nbij' (fun n => l - n) (fun n => l - n) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      rw [Nat.cast_sub hn.2.le]
  rw [hE, ← Finset.mul_sum, Finset.sum_add_distrib, h2]
  linarith

/-- The Fourier coefficients of an interval of the cyclic group (§14.5): the indicator of
`{a : p ≤ a ≤ q}` is `Σ_k φ_kχ(ka)` with `Σ_k |φ_k| ≤ 2 + log l`. -/
private theorem rowExpShell_interval (p q : ℕ) : ∃ φ : ZMod l → ℂ,
    (∀ a : ZMod l, (if p ≤ a.val ∧ a.val ≤ q then (1 : ℂ) else 0) =
      ∑ k, φ k * ZMod.stdAddChar (k * a)) ∧ ∑ k, ‖φ k‖ ≤ 2 + Real.log l := by
  classical
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hlC : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  set S : Finset (ZMod l) := Finset.univ.filter fun a => p ≤ a.val ∧ a.val ≤ q with hS
  set φ : ZMod l → ℂ := fun k => (l : ℂ)⁻¹ * ∑ v ∈ S, ZMod.stdAddChar (-k * v) with hφ
  refine ⟨φ, fun a => ?_, ?_⟩
  · have h1 : ∀ v : ZMod l, ∑ k : ZMod l, ZMod.stdAddChar (-k * v) * ZMod.stdAddChar (k * a) =
        if a = v then (l : ℂ) else 0 := fun v => by
      have h := AddChar.sum_mulShift (R := ZMod l) (a - v) (ZMod.isPrimitive_stdAddChar l)
      rw [ZMod.card] at h
      simp only [sub_eq_zero] at h
      rw [← Nat.cast_zero, ← Nat.cast_ite] at *
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc (if p ≤ a.val ∧ a.val ≤ q then (1 : ℂ) else 0) =
          (l : ℂ)⁻¹ * ∑ v ∈ S, if a = v then (l : ℂ) else 0 := by
          rw [Finset.sum_ite_eq]
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp [hlC]
      _ = ∑ k, φ k * ZMod.stdAddChar (k * a) := by
          simp only [hφ, mul_assoc, ← Finset.mul_sum, ← h1, Finset.sum_mul]
          rw [Finset.sum_comm]
  · set g : ℕ → ℝ := fun n => if n = 0 then (1 : ℝ) else
        1 / 2 * (1 / (n : ℝ) + 1 / ((l : ℝ) - n)) with hg
    have hb : ∀ k : ZMod l, ‖φ k‖ ≤ g (-k).val := fun k => by
      have hn : ‖φ k‖ = (l : ℝ)⁻¹ * ‖∑ v ∈ S, ZMod.stdAddChar (-k * v)‖ := by
        rw [hφ, norm_mul, norm_inv, Complex.norm_natCast]
      rw [hn]
      by_cases hk : -k = 0
      · have h0 : (-k).val = 0 := (ZMod.val_eq_zero _).2 hk
        simp only [hg, h0, ite_true]
        rw [inv_mul_le_iff₀ hl, mul_one]
        refine (norm_sum_le _ _).trans ?_
        simp only [rowExpShell_char_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 := Finset.card_le_univ S
        rw [ZMod.card] at h2
        exact_mod_cast h2
      · have h0 : (-k).val ≠ 0 := fun h => hk ((ZMod.val_eq_zero _).1 h)
        simp only [hg, h0, ite_false]
        set z : ℂ := ZMod.stdAddChar (-k) with hz
        have hz1 : z ≠ 1 := fun h => hk
          (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
        have hzn : ‖z‖ = 1 := rowExpShell_char_norm _
        have e1 : ∑ v ∈ S, ZMod.stdAddChar (-k * v) =
            ∑ n ∈ Finset.Ico p (max p (min (q + 1) l)), z ^ n := by
          have e2 : ∀ v : ZMod l, ZMod.stdAddChar (-k * v) = z ^ v.val := fun v => by
            rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
          rw [hS, Finset.sum_filter]
          simp only [e2]
          rw [rowExpShell_sum_val (l := l) fun n => if p ≤ n ∧ n ≤ q then z ^ n else 0,
            ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
        have e3 : ‖∑ n ∈ Finset.Ico p (max p (min (q + 1) l)), z ^ n‖ ≤ 2 / ‖z - 1‖ := by
          rw [geom_sum_Ico hz1 (le_max_left _ _), norm_div]
          refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
          rw [norm_pow, norm_pow, hzn, one_pow, one_pow]
          norm_num
        rw [e1, inv_mul_le_iff₀ hl]
        refine (e3.trans (rowExpShell_char_sub hk)).trans (le_of_eq ?_)
        ring
    refine (Finset.sum_le_sum fun k _ => hb k).trans ?_
    refine (Equiv.sum_comp (Equiv.neg (ZMod l)) fun k : ZMod l => g k.val).trans_le ?_
    rw [rowExpShell_sum_val g, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (NeZero.pos l))]
    have h3 : ∑ n ∈ (Finset.range l).erase 0, g n =
        ∑ n ∈ (Finset.range l).erase 0, 1 / 2 * (1 / (n : ℝ) + 1 / ((l : ℝ) - n)) :=
      Finset.sum_congr rfl fun n hn => ite_eq_right (Finset.ne_of_mem_erase hn)
    rw [h3, show g 0 = 1 from ite_eq_left rfl]
    linarith [rowExpShell_harm (l := l)]

/-- The Hilbert cost of the restriction to an interval of one coordinate difference: with
`I(a) = 1_{p ≤ a ≤ q}` on the cyclic group, `‖I(π(x) − π(z))M_xz‖ ≤ (2 + log l)‖M‖`. -/
private theorem rowExpShell_strip (π : Site l → ZMod l) (p q : ℕ)
    (M : Matrix (Site l) (Site l) ℂ) :
    ‖(of fun x z => (if p ≤ (π x - π z).val ∧ (π x - π z).val ≤ q then (1 : ℂ) else 0) * M x z :
      Matrix (Site l) (Site l) ℂ)‖ ≤ (2 + Real.log l) * ‖M‖ := by
  obtain ⟨φ, h1, h2⟩ := rowExpShell_interval (l := l) p q
  have hD : ∀ f : Site l → ℂ, (∀ x, ‖f x‖ = 1) →
      ‖(diagonal f : Matrix (Site l) (Site l) ℂ)‖ ≤ 1 := fun f hf => by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => (hf x).le
  have e : (of fun x z => (if p ≤ (π x - π z).val ∧ (π x - π z).val ≤ q then (1 : ℂ) else 0) *
      M x z : Matrix (Site l) (Site l) ℂ) = ∑ k, φ k •
        (diagonal (fun x => ZMod.stdAddChar (k * π x)) * M *
          diagonal (fun z => ZMod.stdAddChar (-(k * π z)))) := by
    ext x z
    rw [of_apply, h1, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, mul_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul]
    ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ k, ‖φ k‖ * ‖M‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        have a1 := (Matrix.l2_opNorm_mul (diagonal fun x => ZMod.stdAddChar (k * π x)) M).trans
          (mul_le_of_le_one_left (norm_nonneg M) (hD _ fun x => rowExpShell_char_norm _))
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (hD _ fun x => rowExpShell_char_norm _)).trans a1
    _ = (∑ k, ‖φ k‖) * ‖M‖ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- `log l ≥ 0`. -/
private theorem rowExpShell_log_nonneg : 0 ≤ Real.log l :=
  Real.log_nonneg (by exact_mod_cast NeZero.one_le)

/-- The Hilbert cost of the restriction to a max-distance ball (§14.5):
`‖1_{dist(x,z) < t}M_xz‖ ≤ (3 + log l)²‖M‖`. -/
theorem rowExpShell_ball (t : ℕ) (M : Matrix (Site l) (Site l) ℂ) :
    ‖(of fun x z => if torusDist x z < t then M x z else 0 : Matrix (Site l) (Site l) ℂ)‖ ≤
      (3 + Real.log l) ^ 2 * ‖M‖ := by
  have hcyc : ∀ a b : ZMod l, cyclicDist a b < t ↔
      ¬(t ≤ (a - b).val ∧ (a - b).val ≤ l - t) := fun a b => by
    have h1 : (b - a).val = if a - b = 0 then 0 else l - (a - b).val := by
      rw [← neg_sub a b, ZMod.neg_val]
    have h2 := ZMod.val_lt (a - b)
    rw [cyclicDist, h1]
    split_ifs with h
    · rw [h, ZMod.val_zero]
      omega
    · have h3 : (a - b).val ≠ 0 := fun h' => h ((ZMod.val_eq_zero _).1 h')
      omega
  have one : ∀ (π : Site l → ZMod l) (N : Matrix (Site l) (Site l) ℂ),
      ‖(of fun x z => if cyclicDist (π x) (π z) < t then N x z else 0 :
        Matrix (Site l) (Site l) ℂ)‖ ≤ (3 + Real.log l) * ‖N‖ := fun π N => by
    have e : (of fun x z => if cyclicDist (π x) (π z) < t then N x z else 0 :
        Matrix (Site l) (Site l) ℂ) = N - of fun x z =>
          (if t ≤ (π x - π z).val ∧ (π x - π z).val ≤ l - t then (1 : ℂ) else 0) * N x z := by
      ext x z
      simp only [of_apply, Matrix.sub_apply, hcyc]
      by_cases h : t ≤ (π x - π z).val ∧ (π x - π z).val ≤ l - t <;> simp [h]
    rw [e]
    have := norm_sub_le N (of fun x z =>
      (if t ≤ (π x - π z).val ∧ (π x - π z).val ≤ l - t then (1 : ℂ) else 0) * N x z)
    linarith [rowExpShell_strip π t (l - t) N]
  have e : (of fun x z => if torusDist x z < t then M x z else 0 : Matrix (Site l) (Site l) ℂ) =
      of fun x z => if cyclicDist x.1 z.1 < t then
        (of fun x z => if cyclicDist x.2 z.2 < t then M x z else 0 :
          Matrix (Site l) (Site l) ℂ) x z else 0 := by
    ext x z
    simp only [of_apply, torusDist, max_lt_iff, ite_and]
  rw [e]
  have h0 : 0 ≤ 3 + Real.log l := by linarith [rowExpShell_log_nonneg (l := l)]
  calc _ ≤ (3 + Real.log l) * ‖(of fun x z => if cyclicDist x.2 z.2 < t then M x z else 0 :
          Matrix (Site l) (Site l) ℂ)‖ := one Prod.fst _
    _ ≤ (3 + Real.log l) * ((3 + Real.log l) * ‖M‖) :=
        mul_le_mul_of_nonneg_left (one Prod.snd M) h0
    _ = _ := by ring

/-- The restriction of `M` to the shell `g(x,z) = k`. -/
def rowExpShell_shell (g : Site l → Site l → ℕ) (k : ℕ) (M : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ := of fun x z => if g x z = k then M x z else 0

/-- The Hilbert cost of the restriction to a distance shell (§14.5): for a monotone `G`, the
restriction to `G(dist(x,z)) = k` costs at most `2(3 + log l)²` in operator norm. -/
theorem rowExpShell_shell_op {G : ℕ → ℕ} (hG : Monotone G) (k : ℕ)
    (M : Matrix (Site l) (Site l) ℂ) :
    ‖rowExpShell_shell (fun x z => G (torusDist x z)) k M‖ ≤ 2 * (3 + Real.log l) ^ 2 * ‖M‖ := by
  classical
  have hd : ∀ x z : Site l, torusDist x z < l := fun x z =>
    max_lt ((min_le_left _ _).trans_lt (ZMod.val_lt _)) ((min_le_left _ _).trans_lt (ZMod.val_lt _))
  have ht : ∀ j : ℕ, ∃ t : ℕ, ∀ n : ℕ, n < l → (G n < j ↔ n < t) := fun j => by
    by_cases h : ∃ n, j ≤ G n
    · refine ⟨Nat.find h, fun n _ => ⟨fun h1 => ?_, fun h1 => not_le.1 (Nat.find_min h h1)⟩⟩
      by_contra h2
      exact absurd ((Nat.find_spec h).trans (hG (not_lt.1 h2))) (not_le.2 h1)
    · push Not at h
      exact ⟨l, fun n hn => ⟨fun _ => hn, fun _ => h n⟩⟩
  obtain ⟨t, h1⟩ := ht k
  obtain ⟨t', h2⟩ := ht (k + 1)
  have e : rowExpShell_shell (fun x z => G (torusDist x z)) k M =
      (of fun x z => if torusDist x z < t' then M x z else 0 : Matrix (Site l) (Site l) ℂ) -
        of fun x z => if torusDist x z < t then M x z else 0 := by
    ext x z
    simp only [rowExpShell_shell, of_apply, Matrix.sub_apply, ← h1 _ (hd x z), ← h2 _ (hd x z)]
    rcases lt_trichotomy (G (torusDist x z)) k with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left (by omega), ite_eq_left h, sub_self]
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
    · rw [ite_eq_right h.ne', ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  rw [e]
  have := norm_sub_le (of fun x z => if torusDist x z < t' then M x z else 0 :
    Matrix (Site l) (Site l) ℂ) (of fun x z => if torusDist x z < t then M x z else 0)
  linarith [rowExpShell_ball t' M, rowExpShell_ball t M]

/-! ### The weighted Hilbert–Schmidt norm -/

section Norm

/-- The weighted Hilbert–Schmidt norm `‖X‖_w = (Σ_xz w(x,z)²|X_xz|²)^{1/2}` of §14.5. -/
def rowExpShell_nrm (w : Site l → Site l → ℝ) (X : Matrix (Site l) (Site l) ℂ) : ℝ :=
  Real.sqrt (∑ x, ∑ z, w x z ^ 2 * ‖X x z‖ ^ 2)

variable {w : Site l → Site l → ℝ}

/-- `‖X‖_w ≥ 0`. -/
theorem rowExpShell_nrm_nonneg (w : Site l → Site l → ℝ) (X : Matrix (Site l) (Site l) ℂ) :
    0 ≤ rowExpShell_nrm w X := Real.sqrt_nonneg _

/-- `‖X‖_w² = Σ_xz w(x,z)²|X_xz|²`. -/
theorem rowExpShell_nrm_sq (w : Site l → Site l → ℝ) (X : Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm w X ^ 2 = ∑ x, ∑ z, w x z ^ 2 * ‖X x z‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

omit [NeZero l] in
/-- Minkowski in `ℓ²`: `(Σ_a|Σ_k f_k(a)|²)^{1/2} ≤ Σ_k(Σ_a|f_k(a)|²)^{1/2}`. -/
private theorem rowExpShell_mink {α κ : Type*} [Fintype α] (s : Finset κ) (f : κ → α → ℂ) :
    Real.sqrt (∑ a, ‖∑ k ∈ s, f k a‖ ^ 2) ≤ ∑ k ∈ s, Real.sqrt (∑ a, ‖f k a‖ ^ 2) := by
  have h := norm_sum_le s fun k => (WithLp.toLp 2 (f k) : EuclideanSpace ℂ α)
  simp only [EuclideanSpace.norm_eq] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  simp

/-- Minkowski for a noise family: the norm `(Σ_j‖X(j)‖_w²)^{1/2}` is subadditive. -/
theorem rowExpShell_nrm_sum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (X : κ → ι → Matrix (Site l) (Site l) ℂ) :
    Real.sqrt (∑ j, rowExpShell_nrm w (∑ k ∈ s, X k j) ^ 2) ≤
      ∑ k ∈ s, Real.sqrt (∑ j, rowExpShell_nrm w (X k j) ^ 2) := by
  have e : ∀ Y : ι → Matrix (Site l) (Site l) ℂ, ∑ j, rowExpShell_nrm w (Y j) ^ 2 =
      ∑ q : ι × Site l × Site l, ‖(w q.2.1 q.2.2 : ℂ) * Y q.1 q.2.1 q.2.2‖ ^ 2 := fun Y => by
    simp only [rowExpShell_nrm_sq, Fintype.sum_prod_type, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp only [e]
  refine le_trans (le_of_eq ?_) (rowExpShell_mink s fun k (q : ι × Site l × Site l) =>
    (w q.2.1 q.2.2 : ℂ) * X k q.1 q.2.1 q.2.2)
  simp only [Matrix.sum_apply, Finset.mul_sum]

/-- Minkowski: `‖Σ_k X_k‖_w ≤ Σ_k‖X_k‖_w`. -/
theorem rowExpShell_nrm_sum_one {κ : Type*} (s : Finset κ) (X : κ → Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm w (∑ k ∈ s, X k) ≤ ∑ k ∈ s, rowExpShell_nrm w (X k) := by
  have h := rowExpShell_nrm_sum (w := w) (ι := Unit) s fun k _ => X k
  simpa only [Finset.univ_unique, Finset.sum_singleton,
    Real.sqrt_sq (rowExpShell_nrm_nonneg _ _)] using h

/-- `‖X + Y‖_w ≤ ‖X‖_w + ‖Y‖_w`. -/
theorem rowExpShell_nrm_add (X Y : Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm w (X + Y) ≤ rowExpShell_nrm w X + rowExpShell_nrm w Y := by
  have h := rowExpShell_nrm_sum_one (w := w) Finset.univ fun i : Bool => cond i X Y
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] using h

/-- `‖−X‖_w = ‖X‖_w`. -/
theorem rowExpShell_nrm_neg (X : Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm w (-X) = rowExpShell_nrm w X := by
  simp only [rowExpShell_nrm, Matrix.neg_apply, norm_neg]

/-- Cauchy–Schwarz for the pairing with the weight `w²`:
`Σ_xz w(x,z)²|X_xz||Y_xz| ≤ ‖X‖_w‖Y‖_w` (the mixed terms of the drift of `Z_h`, §14.5). -/
theorem rowExpShell_pair (w : Site l → Site l → ℝ) (X Y : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, w x z ^ 2 * (‖X x z‖ * ‖Y x z‖) ≤
      rowExpShell_nrm w X * rowExpShell_nrm w Y := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Site l × Site l))
    (fun q => w q.1 q.2 * ‖X q.1 q.2‖) fun q => w q.1 q.2 * ‖Y q.1 q.2‖
  have e : ∀ F : Site l → Site l → ℝ, ∑ q : Site l × Site l, F q.1 q.2 = ∑ x, ∑ z, F x z :=
    fun F => Fintype.sum_prod_type' F
  rw [e fun x z => w x z * ‖X x z‖ * (w x z * ‖Y x z‖), e fun x z => (w x z * ‖X x z‖) ^ 2,
    e fun x z => (w x z * ‖Y x z‖) ^ 2] at h
  simp only [mul_pow] at h
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

/-- Comparison of the weights on the support of `X`: `‖X‖_w ≤ c‖X‖_{HS}` if `w ≤ c` where
`X ≠ 0`. -/
theorem rowExpShell_nrm_le_hs {c : ℝ} (hc : 0 ≤ c) (hw : ∀ x z, 0 ≤ w x z)
    {X : Matrix (Site l) (Site l) ℂ} (h : ∀ x z, X x z ≠ 0 → w x z ≤ c) :
    rowExpShell_nrm w X ≤ c * rowExpShell_nrm (fun _ _ => 1) X := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hc (rowExpShell_nrm_nonneg _ _), ?_⟩
  rw [mul_pow, rowExpShell_nrm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h0 : X x z = 0
  · simp [h0]
  · rw [one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw x z) (h x z h0) 2) (sq_nonneg _)

/-- `‖Xᵀ‖_{HS} = ‖X‖_{HS}`. -/
private theorem rowExpShell_hs_transpose (X : Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm (fun _ _ => 1) Xᵀ = rowExpShell_nrm (fun _ _ => 1) X := by
  simp only [rowExpShell_nrm, transpose_apply]
  rw [Finset.sum_comm]

/-- `‖MX‖_{HS} ≤ ‖M‖‖X‖_{HS}`. -/
theorem rowExpShell_hs_mul_left (M X : Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm (fun _ _ => 1) (M * X) ≤ ‖M‖ * rowExpShell_nrm (fun _ _ => 1) X := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (rowExpShell_nrm_nonneg _ _), ?_⟩
  rw [mul_pow, rowExpShell_nrm_sq, Finset.sum_comm, Finset.sum_comm (γ := Site l)
    (f := fun x z => (1 : ℝ) ^ 2 * ‖X x z‖ ^ 2), Finset.mul_sum]
  simp only [one_pow, one_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  exact lateSmoothSteps_sum_le M fun y => X y z

/-- The transpose has the same Hilbert operator norm. -/
private theorem rowExpShell_norm_transpose (M : Matrix (Site l) (Site l) ℂ) : ‖Mᵀ‖ ≤ ‖M‖ := by
  refine lateSmoothSteps_norm_le (norm_nonneg _) fun x => ?_
  have h := lateSmoothSteps_sum_le Mᴴ (star x)
  rw [Matrix.l2_opNorm_conjTranspose] at h
  have e : ∀ i, ‖(Mᴴ *ᵥ star x) i‖ = ‖(Mᵀ *ᵥ x) i‖ := fun i => by
    rw [← norm_star ((Mᵀ *ᵥ x) i)]
    congr 1
    simp [mulVec, dotProduct, Matrix.conjTranspose_apply]
  simpa only [e, Pi.star_apply, norm_star] using h

/-- `‖XM‖_{HS} ≤ ‖X‖_{HS}‖M‖`. -/
theorem rowExpShell_hs_mul_right (X M : Matrix (Site l) (Site l) ℂ) :
    rowExpShell_nrm (fun _ _ => 1) (X * M) ≤ rowExpShell_nrm (fun _ _ => 1) X * ‖M‖ := by
  rw [← rowExpShell_hs_transpose, transpose_mul, mul_comm]
  refine (rowExpShell_hs_mul_left _ _).trans ?_
  rw [rowExpShell_hs_transpose]
  exact mul_le_mul_of_nonneg_right (rowExpShell_norm_transpose M) (rowExpShell_nrm_nonneg _ _)

/-- `‖X‖ ≤ ‖X‖_{HS}`. -/
theorem rowExpShell_norm_le_hs (X : Matrix (Site l) (Site l) ℂ) :
    ‖X‖ ≤ rowExpShell_nrm (fun _ _ => 1) X := by
  refine lateSmoothSteps_norm_le (rowExpShell_nrm_nonneg _ _) fun v => ?_
  rw [rowExpShell_nrm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [one_pow, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `‖X[v]‖_{HS}² = Σ_xz|X_xz|²|v_z|²`; for a noise family with `Σ_j|v_j(z)|² ≤ s²`,
`(Σ_j‖X[v_j]‖_{HS}²)^{1/2} ≤ s‖X‖_{HS}`. -/
theorem rowExpShell_hs_diag {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 ≤ s) (v : ι → Site l → ℂ)
    (hv : ∀ z, ∑ j, ‖v j z‖ ^ 2 ≤ s ^ 2) (X : Matrix (Site l) (Site l) ℂ) :
    Real.sqrt (∑ j, rowExpShell_nrm (fun _ _ => 1) (X * diagonal (v j)) ^ 2) ≤
      s * rowExpShell_nrm (fun _ _ => 1) X := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hs (rowExpShell_nrm_nonneg _ _), ?_⟩
  simp only [rowExpShell_nrm_sq, one_pow, one_mul, mul_pow, mul_diagonal, norm_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv z) (sq_nonneg _)

end Norm

/-! ### Shells of a matrix under a weight -/

section Shells

/-- The shells of a weight `h ≥ 1` on pairs of sites (§14.5): `g` is the integer part of `log h`,
there are at most `n` shells, the restriction to a shell costs at most `s` in operator norm, and
`h` satisfies the length inequalities with the exponent `σ` on the shorter lengths. -/
structure RowExpShell_Wt (h : Site l → Site l → ℝ) (g : Site l → Site l → ℕ) (n : ℕ) (s σ : ℝ) :
    Prop where
  /-- `e^g ≤ h`. -/
  exp_le : ∀ x z, Real.exp (g x z) ≤ h x z
  /-- `h ≤ e^{g+1}`. -/
  le_exp : ∀ x z, h x z ≤ Real.exp (g x z + 1)
  /-- There are at most `n` shells. -/
  lt : ∀ x z, g x z < n
  /-- `h` is symmetric. -/
  symm : ∀ x z, h x z = h z x
  /-- `g` is symmetric. -/
  g_symm : ∀ x z, g x z = g z x
  /-- The operator cost of a shell. -/
  op : ∀ (k : ℕ) (M : Matrix (Site l) (Site l) ℂ), ‖rowExpShell_shell g k M‖ ≤ s * ‖M‖
  /-- The cost is at least one. -/
  one_le : 1 ≤ s
  /-- `σ ≥ 0`. -/
  σ_nonneg : 0 ≤ σ
  /-- `σ ≤ 1`. -/
  σ_le : σ ≤ 1
  /-- Two lengths, the longer one first. -/
  add2 : ∀ x y z, h x z ≤ h x y * h y z ^ σ ∨ h x z ≤ h y z * h x y ^ σ
  /-- Three lengths, the longest one first. -/
  add3 : ∀ x y y' z, h x z ≤ h x y * (h y y' * h y' z) ^ σ ∨
    h x z ≤ h y y' * (h x y * h y' z) ^ σ ∨ h x z ≤ h y' z * (h x y * h y y') ^ σ

variable {h : Site l → Site l → ℝ} {g : Site l → Site l → ℕ} {n : ℕ} {s σ : ℝ}

/-- `h > 0`. -/
private theorem rowExpShell_pos (hw : RowExpShell_Wt h g n s σ) (x z : Site l) : 0 < h x z :=
  (Real.exp_pos _).trans_le (hw.exp_le x z)

omit [NeZero l] in
/-- A matrix is the sum of its shells. -/
private theorem rowExpShell_decomp (hg : ∀ x z, g x z < n) (M : Matrix (Site l) (Site l) ℂ) :
    M = ∑ k ∈ Finset.range n, rowExpShell_shell g k M := by
  ext x z
  simp only [Matrix.sum_apply, rowExpShell_shell, of_apply]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hg x z))]

/-- The shells against the weighted norm (§14.5): `e^k‖M_k‖_{HS} ≤ ‖M‖_h`. -/
theorem rowExpShell_shell_hs (hw : RowExpShell_Wt h g n s σ) (k : ℕ)
    (M : Matrix (Site l) (Site l) ℂ) :
    Real.exp k * rowExpShell_nrm (fun _ _ => 1) (rowExpShell_shell g k M) ≤
      rowExpShell_nrm h M := by
  refine le_of_sq_le_sq ?_ (rowExpShell_nrm_nonneg _ _)
  rw [mul_pow, rowExpShell_nrm_sq, rowExpShell_nrm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [rowExpShell_shell, of_apply]
  split_ifs with hk
  · rw [one_pow, one_mul]
    have h1 := hw.exp_le x z
    rw [hk] at h1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h1 2) (sq_nonneg _)
  · simp only [norm_zero]
    have : 0 ≤ h x z ^ 2 * ‖M x z‖ ^ 2 := by positivity
    simpa using this

/-- The interpolation of the shells between the operator norm and the weighted norm (§14.5):
`e^{σk}‖M_k‖ ≤ sZ^σ` for `‖M‖ ≤ 1` and `‖M‖_h ≤ Z`. -/
theorem rowExpShell_shell_interp (hw : RowExpShell_Wt h g n s σ) (k : ℕ)
    {M : Matrix (Site l) (Site l) ℂ} (hM : ‖M‖ ≤ 1) {Z : ℝ} (hZ : rowExpShell_nrm h M ≤ Z) :
    Real.exp (σ * k) * ‖rowExpShell_shell g k M‖ ≤ s * Z ^ σ := by
  set t := ‖rowExpShell_shell g k M‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hs0 : 0 < s := by linarith [hw.one_le]
  have h1 : t ≤ s := (hw.op k M).trans (mul_le_of_le_one_right hs0.le hM)
  have h2 : Real.exp k * t ≤ Z :=
    (mul_le_mul_of_nonneg_left (rowExpShell_norm_le_hs _) (Real.exp_pos _).le).trans
      ((rowExpShell_shell_hs hw k M).trans hZ)
  have e1 : Real.exp (σ * k) * t ^ σ = (Real.exp k * t) ^ σ := by
    rw [Real.mul_rpow (Real.exp_pos _).le ht0, ← Real.exp_mul, mul_comm σ]
  have e2 : t = t ^ (1 - σ) * t ^ σ := by
    rw [← Real.rpow_add' ht0 (by simp), sub_add_cancel, Real.rpow_one]
  have h3 : t ^ (1 - σ) ≤ s := by
    refine (Real.rpow_le_rpow ht0 h1 (by linarith [hw.σ_le])).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hw.one_le (by linarith [hw.σ_nonneg])).trans_eq
      (Real.rpow_one s)
  calc Real.exp (σ * k) * t = t ^ (1 - σ) * (Real.exp (σ * k) * t ^ σ) := by
        nth_rewrite 1 [e2]
        ring
    _ ≤ s * Z ^ σ := by
        rw [e1]
        exact mul_le_mul h3 (Real.rpow_le_rpow (by positivity) h2 hw.σ_nonneg)
          (by positivity) hs0.le

/-- The weighted squared row lengths of a shell (§14.5): `Σ_z|M_{k,xz}|² ≤ e^{−2σk}T_x` if
`Σ_z h(x,z)^{2σ}|M_xz|² ≤ T_x`. -/
theorem rowExpShell_shell_row (hw : RowExpShell_Wt h g n s σ) (k : ℕ)
    {M : Matrix (Site l) (Site l) ℂ} {x : Site l} {T : ℝ}
    (hT : ∑ z, h x z ^ (2 * σ) * ‖M x z‖ ^ 2 ≤ T) :
    Real.exp (σ * k) ^ 2 * ∑ z, ‖rowExpShell_shell g k M x z‖ ^ 2 ≤ T := by
  refine le_trans ?_ hT
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hp := rowExpShell_pos hw x z
  simp only [rowExpShell_shell, of_apply]
  split_ifs with hk
  · have h1 := hw.exp_le x z
    rw [hk] at h1
    have h2 := Real.rpow_le_rpow (Real.exp_pos _).le h1
      (by linarith [hw.σ_nonneg] : 0 ≤ 2 * σ)
    have e : Real.exp (σ * k) ^ 2 = Real.exp k ^ (2 * σ) := by
      rw [← Real.exp_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · have : 0 ≤ h x z ^ (2 * σ) * ‖M x z‖ ^ 2 := by positivity
    simpa using this

/-- The weight on a product of two shells: `‖X‖_h ≤ e^{1+σ}e^E‖X‖_{HS}` if every nonzero entry of
`X` has an intermediate site with the lengths in the shells `a`, `b`, and
`a + σb, b + σa ≤ E`. -/
private theorem rowExpShell_two (hw : RowExpShell_Wt h g n s σ) {a b : ℕ} {E : ℝ}
    (h1 : a + σ * b ≤ E) (h2 : b + σ * a ≤ E) {X : Matrix (Site l) (Site l) ℂ}
    (hX : ∀ x z, X x z ≠ 0 → ∃ y, g x y = a ∧ g y z = b) :
    rowExpShell_nrm h X ≤
      Real.exp (1 + σ) * Real.exp E * rowExpShell_nrm (fun _ _ => 1) X := by
  rw [← Real.exp_add]
  refine rowExpShell_nrm_le_hs (Real.exp_pos _).le (fun x z => (rowExpShell_pos hw x z).le)
    fun x z hxz => ?_
  obtain ⟨y, ha, hb⟩ := hX x z hxz
  have l1 := hw.le_exp x y
  have l2 := hw.le_exp y z
  rw [ha] at l1
  rw [hb] at l2
  have p := rowExpShell_pos hw
  have key : ∀ {u v p q : ℝ}, 0 < u → 0 < v → u ≤ Real.exp p → v ≤ Real.exp q →
      u * v ^ σ ≤ Real.exp (p + σ * q) := fun {u v p q} hu hv hup hvq => by
    rw [Real.exp_add, mul_comm σ, Real.exp_mul]
    exact mul_le_mul hup (Real.rpow_le_rpow hv.le hvq hw.σ_nonneg) (by positivity)
      (Real.exp_pos _).le
  rcases hw.add2 x y z with c | c
  · exact (c.trans (key (p _ _) (p _ _) l1 l2)).trans (Real.exp_le_exp.2 (by linarith))
  · exact (c.trans (key (p _ _) (p _ _) l2 l1)).trans (Real.exp_le_exp.2 (by linarith))

/-- The weight on a product of three shells: `‖X‖_h ≤ e^{1+2σ}e^E‖X‖_{HS}` if every nonzero entry
of `X` has two intermediate sites with the lengths in the shells `a`, `b`, `c`, and `E` bounds
each index plus `σ` times the other two. -/
private theorem rowExpShell_three (hw : RowExpShell_Wt h g n s σ) {a b c : ℕ} {E : ℝ}
    (h1 : a + σ * (b + c) ≤ E) (h2 : b + σ * (a + c) ≤ E) (h3 : c + σ * (a + b) ≤ E)
    {X : Matrix (Site l) (Site l) ℂ}
    (hX : ∀ x z, X x z ≠ 0 → ∃ y y', g x y = a ∧ g y y' = b ∧ g y' z = c) :
    rowExpShell_nrm h X ≤
      Real.exp (1 + 2 * σ) * Real.exp E * rowExpShell_nrm (fun _ _ => 1) X := by
  rw [← Real.exp_add]
  refine rowExpShell_nrm_le_hs (Real.exp_pos _).le (fun x z => (rowExpShell_pos hw x z).le)
    fun x z hxz => ?_
  obtain ⟨y, y', ha, hb, hc⟩ := hX x z hxz
  have l1 := hw.le_exp x y
  have l2 := hw.le_exp y y'
  have l3 := hw.le_exp y' z
  rw [ha] at l1
  rw [hb] at l2
  rw [hc] at l3
  have p := rowExpShell_pos hw
  have key : ∀ {u v v' p q q' : ℝ}, 0 < u → 0 < v → 0 < v' → u ≤ Real.exp p → v ≤ Real.exp q →
      v' ≤ Real.exp q' → u * (v * v') ^ σ ≤ Real.exp (p + σ * (q + q')) :=
    fun {u v v' p q q'} hu hv hv' hup hvq hvq' => by
      rw [Real.exp_add, mul_comm σ, Real.exp_mul, Real.exp_add]
      exact mul_le_mul hup (Real.rpow_le_rpow (by positivity)
        (mul_le_mul hvq hvq' hv'.le (Real.exp_pos _).le) hw.σ_nonneg) (by positivity)
        (Real.exp_pos _).le
  rcases hw.add3 x y y' z with d | d | d
  · exact (d.trans (key (p _ _) (p _ _) (p _ _) l1 l2 l3)).trans
      (Real.exp_le_exp.2 (by linarith))
  · exact (d.trans (key (p _ _) (p _ _) (p _ _) l2 l1 l3)).trans
      (Real.exp_le_exp.2 (by linarith))
  · exact (d.trans (key (p _ _) (p _ _) (p _ _) l3 l1 l2)).trans
      (Real.exp_le_exp.2 (by linarith))

omit [NeZero l] in
/-- `M_{k,xz} ≠ 0` only on the shell `k`. -/
private theorem rowExpShell_supp {k : ℕ} {M : Matrix (Site l) (Site l) ℂ} {x z : Site l}
    (h0 : rowExpShell_shell g k M x z ≠ 0) : g x z = k := by
  by_contra hk
  exact h0 (by simp [rowExpShell_shell, hk])

/-- A nonzero entry of `M_a[v]N_b` has an intermediate site in the shells `a`, `b`. -/
private theorem rowExpShell_supp2 {a b : ℕ} {M N : Matrix (Site l) (Site l) ℂ} (v : Site l → ℂ)
    (x z : Site l)
    (h0 : (rowExpShell_shell g a M * diagonal v * rowExpShell_shell g b N) x z ≠ 0) :
    ∃ y, g x y = a ∧ g y z = b := by
  rw [Matrix.mul_apply] at h0
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  rw [mul_diagonal] at hy
  exact ⟨y, rowExpShell_supp (left_ne_zero_of_mul (left_ne_zero_of_mul hy)),
    rowExpShell_supp (right_ne_zero_of_mul hy)⟩

/-- A nonzero entry of `M_aB_bN_c` has two intermediate sites in the shells `a`, `b`, `c`. -/
private theorem rowExpShell_supp3 {a b c : ℕ} {M B N : Matrix (Site l) (Site l) ℂ} (x z : Site l)
    (h0 : (rowExpShell_shell g a M * rowExpShell_shell g b B * rowExpShell_shell g c N) x z ≠ 0) :
    ∃ y y', g x y = a ∧ g y y' = b ∧ g y' z = c := by
  rw [Matrix.mul_apply] at h0
  obtain ⟨y', -, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have h1 := left_ne_zero_of_mul hy'
  rw [Matrix.mul_apply] at h1
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨y, y', rowExpShell_supp (left_ne_zero_of_mul hy),
    rowExpShell_supp (right_ne_zero_of_mul hy), rowExpShell_supp (right_ne_zero_of_mul hy')⟩

end Shells

/-! ### The insertions between two factors `C` -/

section Insert

variable {h : Site l → Site l → ℝ} {g : Site l → Site l → ℕ} {n : ℕ} {s σ η Z : ℝ}
  {d : RespData l}

omit [NeZero l] in
/-- Monotonicity of the `ℓ²` norm of a family. -/
private theorem rowExpShell_fam {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) {t r : ι → ℝ}
    (ht : ∀ j, 0 ≤ t j) (htr : ∀ j, t j ≤ c * r j) :
    Real.sqrt (∑ j, t j ^ 2) ≤ c * Real.sqrt (∑ j, r j ^ 2) := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (ht j) (htr j) 2

omit [NeZero l] in
/-- A shell of a symmetric matrix is symmetric. -/
private theorem rowExpShell_shell_symm (hg : ∀ x z, g x z = g z x) (k : ℕ)
    {M : Matrix (Site l) (Site l) ℂ} (hM : ∀ x z, M z x = M x z) :
    (rowExpShell_shell g k M)ᵀ = rowExpShell_shell g k M := by
  ext x z
  simp only [transpose_apply, rowExpShell_shell, of_apply, hg z x, hM x z]

/-- The insertion of a noise family of diagonal matrices between two shells (§14.5):
`(Σ_j‖C_a[v_j]C_b‖_h²)^{1/2} ≤ e^{1+σ}η(sZ^σ)‖C‖_h` for `Σ_j|v_j|² ≤ η²`. -/
private theorem rowExpShell_diag_shell (hw : RowExpShell_Wt h g n s σ) {ι : Type*} [Fintype ι]
    {M : Matrix (Site l) (Site l) ℂ} (hM : ‖M‖ ≤ 1) (hsym : ∀ x z, M z x = M x z)
    (hZ : rowExpShell_nrm h M ≤ Z) (hη : 0 ≤ η) (v : ι → Site l → ℂ)
    (hv : ∀ z, ∑ j, ‖v j z‖ ^ 2 ≤ η ^ 2) (a b : ℕ) :
    Real.sqrt (∑ j, rowExpShell_nrm h
        (rowExpShell_shell g a M * diagonal (v j) * rowExpShell_shell g b M) ^ 2) ≤
      Real.exp (1 + σ) * (η * (s * Z ^ σ) * rowExpShell_nrm h M) := by
  set A := rowExpShell_shell g a M with hA
  set B := rowExpShell_shell g b M with hB
  set W := rowExpShell_nrm h M with hW
  have hW0 : 0 ≤ W := rowExpShell_nrm_nonneg _ _
  have iA := rowExpShell_shell_interp hw a hM hZ
  have iB := rowExpShell_shell_interp hw b hM hZ
  have wA := rowExpShell_shell_hs hw a M
  have wB := rowExpShell_shell_hs hw b M
  have hΦ : 0 ≤ s * Z ^ σ := le_trans (by positivity) iA
  -- the full exponential on the first shell
  have sA : Real.exp (a + σ * b) * Real.sqrt (∑ j, rowExpShell_nrm (fun _ _ => 1)
      (A * diagonal (v j) * B) ^ 2) ≤ η * (s * Z ^ σ) * W := by
    have h1 := rowExpShell_fam (norm_nonneg B) (fun j => rowExpShell_nrm_nonneg _ _) fun j =>
      (rowExpShell_hs_mul_right (A * diagonal (v j)) B).trans_eq (mul_comm _ _)
    have h2 := rowExpShell_hs_diag hη v hv A
    calc _ ≤ Real.exp (a + σ * b) * (‖B‖ * (η * rowExpShell_nrm (fun _ _ => 1) A)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
            (Real.exp_pos _).le
      _ = η * (Real.exp (σ * b) * ‖B‖) * (Real.exp a * rowExpShell_nrm (fun _ _ => 1) A) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left iB hη) wA
          (mul_nonneg (Real.exp_pos _).le (rowExpShell_nrm_nonneg _ _)) (mul_nonneg hη hΦ)
  -- the full exponential on the second shell
  have sB : Real.exp (b + σ * a) * Real.sqrt (∑ j, rowExpShell_nrm (fun _ _ => 1)
      (A * diagonal (v j) * B) ^ 2) ≤ η * (s * Z ^ σ) * W := by
    have h1 := rowExpShell_fam (norm_nonneg A) (fun j => rowExpShell_nrm_nonneg _ _) fun j => by
      have h3 := rowExpShell_hs_mul_left A (diagonal (v j) * B)
      rw [← Matrix.mul_assoc, ← rowExpShell_hs_transpose (diagonal (v j) * B), transpose_mul,
        diagonal_transpose, hB, rowExpShell_shell_symm hw.g_symm b hsym] at h3
      exact h3
    have h2 := rowExpShell_hs_diag hη v hv B
    calc _ ≤ Real.exp (b + σ * a) * (‖A‖ * (η * rowExpShell_nrm (fun _ _ => 1) B)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
            (Real.exp_pos _).le
      _ = η * (Real.exp (σ * a) * ‖A‖) * (Real.exp b * rowExpShell_nrm (fun _ _ => 1) B) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left iA hη) wB
          (mul_nonneg (Real.exp_pos _).le (rowExpShell_nrm_nonneg _ _)) (mul_nonneg hη hΦ)
  have fin : ∀ E : ℝ, a + σ * b ≤ E → b + σ * a ≤ E →
      Real.exp E * Real.sqrt (∑ j, rowExpShell_nrm (fun _ _ => 1)
        (A * diagonal (v j) * B) ^ 2) ≤ η * (s * Z ^ σ) * W →
      Real.sqrt (∑ j, rowExpShell_nrm h (A * diagonal (v j) * B) ^ 2) ≤
        Real.exp (1 + σ) * (η * (s * Z ^ σ) * W) := fun E h1 h2 h3 => by
    refine (rowExpShell_fam (c := Real.exp (1 + σ) * Real.exp E) (by positivity)
      (fun j => rowExpShell_nrm_nonneg _ _)
      fun j => rowExpShell_two hw h1 h2 (rowExpShell_supp2 (v j))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  rcases le_total ((b : ℝ) + σ * a) (a + σ * b) with c | c
  · exact fin _ le_rfl c sA
  · exact fin _ c le_rfl sB

/-- The insertion of a noise family of diagonal matrices (§14.5):
`(Σ_j‖M[v_j]M‖_h²)^{1/2} ≤ n²e^{1+σ}η(sZ^σ)‖M‖_h` for a symmetric contraction `M` with
`‖M‖_h ≤ Z` and `Σ_j|v_j|² ≤ η²`. -/
theorem rowExpShell_diag (hw : RowExpShell_Wt h g n s σ) {ι : Type*} [Fintype ι]
    {M : Matrix (Site l) (Site l) ℂ} (hM : ‖M‖ ≤ 1) (hsym : ∀ x z, M z x = M x z)
    (hZ : rowExpShell_nrm h M ≤ Z) (hη : 0 ≤ η) (v : ι → Site l → ℂ)
    (hv : ∀ z, ∑ j, ‖v j z‖ ^ 2 ≤ η ^ 2) :
    Real.sqrt (∑ j, rowExpShell_nrm h (M * diagonal (v j) * M) ^ 2) ≤
      n ^ 2 * (Real.exp (1 + σ) * (η * (s * Z ^ σ) * rowExpShell_nrm h M)) := by
  have e : ∀ j, M * diagonal (v j) * M = ∑ q ∈ Finset.range n ×ˢ Finset.range n,
      rowExpShell_shell g q.1 M * diagonal (v j) * rowExpShell_shell g q.2 M := fun j => by
    conv_lhs => rw [rowExpShell_decomp hw.lt M]
    rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [e]
  refine (rowExpShell_nrm_sum _ fun (q : ℕ × ℕ) j =>
    rowExpShell_shell g q.1 M * diagonal (v j) * rowExpShell_shell g q.2 M).trans ?_
  refine (Finset.sum_le_sum fun q _ =>
    rowExpShell_diag_shell hw hM hsym hZ hη v hv q.1 q.2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The Schur test for a matrix with symmetric entry sizes and a positive weight `p`:
`‖A‖ ≤ θ` if `Σ_z|A_xz|p_z ≤ θp_x`. -/
private theorem rowExpShell_schur {A : Matrix (Site l) (Site l) ℂ} {p : Site l → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hp : ∀ x, 0 < p x) (hA : ∀ x z, ‖A z x‖ = ‖A x z‖)
    (h1 : ∀ x, ∑ z, ‖A x z‖ * p z ≤ θ * p x) : ‖A‖ ≤ θ := by
  refine lateSmoothSteps_norm_le hθ fun v => ?_
  have h2 : ∀ x, ‖(A *ᵥ v) x‖ ^ 2 ≤ θ * p x * ∑ z, ‖A x z‖ * (‖v z‖ ^ 2 / p z) := fun x => by
    have a1 : ‖(A *ᵥ v) x‖ ≤ ∑ z, Real.sqrt (‖A x z‖ * p z) *
        Real.sqrt (‖A x z‖ * (‖v z‖ ^ 2 / p z)) := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => ?_)
      have := (hp z).ne'
      rw [← Real.sqrt_mul (mul_nonneg (norm_nonneg _) (hp z).le), norm_mul,
        show ‖A x z‖ * p z * (‖A x z‖ * (‖v z‖ ^ 2 / p z)) = (‖A x z‖ * ‖v z‖) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    have a2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => Real.sqrt (‖A x z‖ * p z))
      fun z => Real.sqrt (‖A x z‖ * (‖v z‖ ^ 2 / p z))
    have b1 : ∀ z, 0 ≤ ‖A x z‖ * p z := fun z => mul_nonneg (norm_nonneg _) (hp z).le
    have b2 : ∀ z, 0 ≤ ‖A x z‖ * (‖v z‖ ^ 2 / p z) := fun z =>
      mul_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) (hp z).le)
    simp only [Real.sq_sqrt (b1 _), Real.sq_sqrt (b2 _)] at a2
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans (a2.trans ?_)
    exact mul_le_mul_of_nonneg_right (h1 x) (Finset.sum_nonneg fun z _ => b2 z)
  calc ∑ x, ‖(A *ᵥ v) x‖ ^ 2 ≤ ∑ x, θ * p x * ∑ z, ‖A x z‖ * (‖v z‖ ^ 2 / p z) :=
        Finset.sum_le_sum fun x _ => h2 x
    _ = ∑ z, θ * (‖v z‖ ^ 2 / p z) * ∑ x, ‖A z x‖ * p x := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
        rw [hA x z]
        ring
    _ ≤ ∑ z, θ * (‖v z‖ ^ 2 / p z) * (θ * p z) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (h1 z)
          (mul_nonneg hθ (div_nonneg (sq_nonneg _) (hp z).le))
    _ = θ ^ 2 * ∑ z, ‖v z‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have := (hp z).ne'
        field_simp

/-- The contracted insertion of a noise family against the directions `Z(j)` (§14.5): for
`Σ_j|u_j(x)|² ≤ η²` and rows `Σ_w|S_jw|² ≤ t²Kc_j`,
`‖(Σ_j[u_j]T[Z(j)])S‖_{HS} ≤ ηt‖T‖_{HS}`. -/
private theorem rowExpShell_mid (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (hη : 0 ≤ η) {t : ℝ}
    (ht : 0 ≤ t) (u : Site l → Site l → ℂ) (hu : ∀ x, ∑ j, ‖u j x‖ ^ 2 ≤ η ^ 2)
    (T S : Matrix (Site l) (Site l) ℂ)
    (hS : ∀ j, ∑ w, ‖S j w‖ ^ 2 ≤ t ^ 2 * (d.m * d.mass j)) :
    rowExpShell_nrm (fun _ _ => 1) ((∑ j, diagonal (u j) * T * diagonal (d.Zdir j)) * S) ≤
      η * t * rowExpShell_nrm (fun _ _ => 1) T := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (mul_nonneg hη ht) (rowExpShell_nrm_nonneg _ _), ?_⟩
  rw [mul_pow, rowExpShell_nrm_sq]
  simp only [one_pow, one_mul]
  have e : ∀ x w, ((∑ j, diagonal (u j) * T * diagonal (d.Zdir j)) * S) x w =
      ∑ j, u j x * (T x j * (((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * S j w)) := fun x w => by
    simp only [Finset.sum_mul, Matrix.sum_apply, Matrix.mul_apply (N := S), mul_diagonal,
      diagonal_mul, RespData.Zdir]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [ite_true]
    ring
  have h1 : ∀ x w, ‖((∑ j, diagonal (u j) * T * diagonal (d.Zdir j)) * S) x w‖ ^ 2 ≤
      η ^ 2 * ∑ j, ‖T x j‖ ^ 2 * (1 / (d.m * d.mass j) * ‖S j w‖ ^ 2) := fun x w => by
    rw [e]
    have a1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun j =>
      u j x * (T x j * (((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * S j w))) 2)
    simp only [norm_mul (u _ _)] at a1
    refine a1.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    have a2 : ∀ j, ‖T x j * (((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * S j w)‖ ^ 2 =
        ‖T x j‖ ^ 2 * (1 / (d.m * d.mass j) * ‖S j w‖ ^ 2) := fun j => by
      rw [norm_mul, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
        div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hc j)).le]
    simp only [a2]
    refine mul_le_mul_of_nonneg_right (hu x) (Finset.sum_nonneg fun j _ => ?_)
    have := mul_pos hm (hc j)
    positivity
  calc _ ≤ ∑ x, ∑ w, η ^ 2 * ∑ j, ‖T x j‖ ^ 2 * (1 / (d.m * d.mass j) * ‖S j w‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => h1 x w
    _ = ∑ x, ∑ j, η ^ 2 * ‖T x j‖ ^ 2 * (1 / (d.m * d.mass j) * ∑ w, ‖S j w‖ ^ 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
    _ ≤ ∑ x, ∑ j, η ^ 2 * ‖T x j‖ ^ 2 * t ^ 2 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hp := mul_pos hm (hc j)
        rw [one_div, inv_mul_le_iff₀ hp]
        linarith [hS j]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- The drift matrix `B` of (13.2) [cl:coeff] is symmetric. -/
private theorem rowExpShell_B_symm (hsym : ∀ x z, d.C z x = d.C x z) (x z : Site l) :
    d.B z x = d.B x z := by
  simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsym x z]
  ring

/-- The operator bound of a shell of the contracted insertion (§14.5): `e^{σb}‖B_b‖ ≤ √3 η`, by
the Schur test with the weighted row lengths of `C` and the row bound of `ℋ`. -/
private theorem rowExpShell_B_op (hw : RowExpShell_Wt h g n s σ) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x) (hη : 0 ≤ η) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, h x z ^ (2 * σ) * ‖d.C x z‖ ^ 2 ≤ 3 * (d.m * d.mass x))
    (hB : ∀ x z, d.B x z = d.C x z * d.Hk x z / (d.m : ℂ))
    (hH : ∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ η ^ 2 * d.m) (b : ℕ) :
    Real.exp (σ * b) * ‖rowExpShell_shell g b d.B‖ ≤ Real.sqrt 3 * η := by
  have he := Real.exp_pos (σ * b)
  rw [mul_comm, ← le_div_iff₀ he]
  refine rowExpShell_schur (p := fun x => Real.sqrt (d.mass x)) (by positivity)
    (fun x => Real.sqrt_pos.2 (hc x)) (fun x z => ?_) fun x => ?_
  · simp only [rowExpShell_shell, of_apply, hw.g_symm z x, rowExpShell_B_symm hsym x z]
  · have h1 := rowExpShell_shell_row hw b (hrow x)
    have e : ∀ z, ‖rowExpShell_shell g b d.B x z‖ * Real.sqrt (d.mass z) =
        d.m⁻¹ * (‖rowExpShell_shell g b d.C x z‖ * (Real.sqrt (d.mass z) * ‖d.Hk x z‖)) :=
      fun z => by
        simp only [rowExpShell_shell, of_apply]
        split_ifs
        · rw [hB, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
          field_simp
        · simp
    simp only [e, ← Finset.mul_sum]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z => ‖rowExpShell_shell g b d.C x z‖) fun z => Real.sqrt (d.mass z) * ‖d.Hk x z‖
    simp only [mul_pow, Real.sq_sqrt (hc _).le] at h2
    have hS : 0 ≤ ∑ z, ‖rowExpShell_shell g b d.C x z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (hc x).le]
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hH x) hS)
    have h4 : ∑ z, ‖rowExpShell_shell g b d.C x z‖ ^ 2 ≤
        3 * (d.m * d.mass x) / Real.exp (σ * b) ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h1
    calc _ ≤ d.m⁻¹ ^ 2 * (3 * (d.m * d.mass x) / Real.exp (σ * b) ^ 2 * (η ^ 2 * d.m)) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
            (by positivity)
      _ = _ := by field_simp

/-- The Hilbert–Schmidt bound of the contracted insertion on a maximal middle shell (§14.5): for
`T = C_b`,
`e^{σa}e^{σc}‖C_aB_bC_c‖_{HS} ≤ (η²Φ² + 2√3ηΦ)‖T‖_{HS}` with `Φ` the bound of the outer shells. -/
private theorem rowExpShell_B_hs (hw : RowExpShell_Wt h g n s σ) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x) (hη : 0 ≤ η) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, h x z ^ (2 * σ) * ‖d.C x z‖ ^ 2 ≤ 3 * (d.m * d.mass x))
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2) {Φ : ℝ}
    (hΦ : ∀ k : ℕ, Real.exp (σ * k) * ‖rowExpShell_shell g k d.C‖ ≤ Φ) (a b c : ℕ) :
    Real.exp (σ * a) * Real.exp (σ * c) * rowExpShell_nrm (fun _ _ => 1)
        (rowExpShell_shell g a d.C * rowExpShell_shell g b d.B * rowExpShell_shell g c d.C) ≤
      (η ^ 2 * Φ ^ 2 + 2 * (Real.sqrt 3 * (η * Φ))) *
        rowExpShell_nrm (fun _ _ => 1) (rowExpShell_shell g b d.C) := by
  set A := rowExpShell_shell g a d.C with hA
  set T := rowExpShell_shell g b d.C with hT
  set D := rowExpShell_shell g c d.C with hD
  set N := rowExpShell_nrm (fun _ _ => 1) T with hN
  have hN0 : 0 ≤ N := rowExpShell_nrm_nonneg _ _
  have hea := Real.exp_pos (σ * a)
  have hec := Real.exp_pos (σ * c)
  have hΦ0 : 0 ≤ Φ := le_trans (by positivity) (hΦ 0)
  set P1 : Matrix (Site l) (Site l) ℂ := ∑ j, diagonal (d.u j) * T * diagonal (d.u j) with hP1
  set P2 : Matrix (Site l) (Site l) ℂ := ∑ j, diagonal (d.u j) * T * diagonal (d.Zdir j) with hP2
  set P3 : Matrix (Site l) (Site l) ℂ := ∑ j, diagonal (d.Zdir j) * T * diagonal (d.u j) with hP3
  have hTs : Tᵀ = T := rowExpShell_shell_symm hw.g_symm b hsym
  have hAs : Aᵀ = A := rowExpShell_shell_symm hw.g_symm a hsym
  have e : rowExpShell_shell g b d.B = P1 - P3 - P2 := by
    rw [hP1, hP2, hP3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    ext x z
    simp only [rowExpShell_shell, of_apply, RespData.B, Matrix.sum_apply, Matrix.sub_apply,
      mul_diagonal, diagonal_mul, hT]
    split_ifs
    · rfl
    · simp
  -- the double contraction of `u`
  have b1 : rowExpShell_nrm (fun _ _ => 1) P1 ≤ η ^ 2 * N := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hN, rowExpShell_nrm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [one_pow, one_mul]
    have e1 : P1 x z = (∑ j, d.u j x * d.u j z) * T x z := by
      rw [hP1, Matrix.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, diagonal_mul]
      ring
    have e2 : ‖∑ j, d.u j x * d.u j z‖ ≤ η ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ j, (‖d.u j x‖ ^ 2 + ‖d.u j z‖ ^ 2) / 2 := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            nlinarith [sq_nonneg (‖d.u j x‖ - ‖d.u j z‖)]
        _ ≤ η ^ 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            linarith [hu x, hu z]
    rw [e1, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e2 2) (sq_nonneg _)
  -- the contraction of `u` with an outer direction
  have hS : ∀ k : ℕ, ∀ j, ∑ z, ‖rowExpShell_shell g k d.C j z‖ ^ 2 ≤
      (Real.sqrt 3 / Real.exp (σ * k)) ^ 2 * (d.m * d.mass j) := fun k j => by
    have h1 := rowExpShell_shell_row hw k (hrow j)
    rw [div_pow, Real.sq_sqrt (by norm_num), div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      mul_comm]
    exact h1
  have b2 : rowExpShell_nrm (fun _ _ => 1) (P2 * D) ≤ η * (Real.sqrt 3 / Real.exp (σ * c)) * N :=
    rowExpShell_mid hm hc hη (by positivity) d.u hu T D (hS c)
  have b3 : rowExpShell_nrm (fun _ _ => 1) (A * P3) ≤ η * (Real.sqrt 3 / Real.exp (σ * a)) * N := by
    have e3 : (A * P3)ᵀ = P2 * A := by
      rw [transpose_mul, hAs, hP3, transpose_sum, hP2]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose, hTs,
        Matrix.mul_assoc]
    rw [← rowExpShell_hs_transpose, e3]
    exact rowExpShell_mid hm hc hη (by positivity) d.u hu T A (hS a)
  have e4 : A * rowExpShell_shell g b d.B * D = A * P1 * D + -(A * P3 * D) + -(A * (P2 * D)) := by
    rw [e, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc A P2 D]
    abel
  have c1 : rowExpShell_nrm (fun _ _ => 1) (A * P1 * D) ≤ ‖A‖ * (η ^ 2 * N) * ‖D‖ :=
    (rowExpShell_hs_mul_right _ _).trans (mul_le_mul_of_nonneg_right
      ((rowExpShell_hs_mul_left _ _).trans (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)))
      (norm_nonneg _))
  have c2 : rowExpShell_nrm (fun _ _ => 1) (A * (P2 * D)) ≤
      ‖A‖ * (η * (Real.sqrt 3 / Real.exp (σ * c)) * N) :=
    (rowExpShell_hs_mul_left _ _).trans (mul_le_mul_of_nonneg_left b2 (norm_nonneg _))
  have c3 : rowExpShell_nrm (fun _ _ => 1) (A * P3 * D) ≤
      η * (Real.sqrt 3 / Real.exp (σ * a)) * N * ‖D‖ :=
    (rowExpShell_hs_mul_right _ _).trans (mul_le_mul_of_nonneg_right b3 (norm_nonneg _))
  have tot : rowExpShell_nrm (fun _ _ => 1) (A * rowExpShell_shell g b d.B * D) ≤
      ‖A‖ * (η ^ 2 * N) * ‖D‖ + η * (Real.sqrt 3 / Real.exp (σ * a)) * N * ‖D‖ +
        ‖A‖ * (η * (Real.sqrt 3 / Real.exp (σ * c)) * N) := by
    rw [e4]
    refine (rowExpShell_nrm_add _ _).trans (add_le_add ((rowExpShell_nrm_add _ _).trans
      (add_le_add c1 ?_)) ?_)
    · rw [rowExpShell_nrm_neg]; exact c3
    · rw [rowExpShell_nrm_neg]; exact c2
  have ha' := hΦ a
  have hc' := hΦ c
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  calc _ ≤ Real.exp (σ * a) * Real.exp (σ * c) * (‖A‖ * (η ^ 2 * N) * ‖D‖ +
          η * (Real.sqrt 3 / Real.exp (σ * a)) * N * ‖D‖ +
          ‖A‖ * (η * (Real.sqrt 3 / Real.exp (σ * c)) * N)) :=
        mul_le_mul_of_nonneg_left tot (by positivity)
    _ = η ^ 2 * N * ((Real.exp (σ * a) * ‖A‖) * (Real.exp (σ * c) * ‖D‖)) +
          Real.sqrt 3 * η * N * (Real.exp (σ * c) * ‖D‖) +
          Real.sqrt 3 * η * N * (Real.exp (σ * a) * ‖A‖) := by field_simp
    _ ≤ η ^ 2 * N * (Φ * Φ) + Real.sqrt 3 * η * N * Φ + Real.sqrt 3 * η * N * Φ := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (mul_le_mul ha' hc' (by positivity) hΦ0) (by positivity)
        · exact mul_le_mul_of_nonneg_left hc' (by positivity)
        · exact mul_le_mul_of_nonneg_left ha' (by positivity)
    _ = _ := by ring

/-- One triple of shells of the contracted insertion (§14.5):
`‖C_aB_bC_c‖_h ≤ e^{1+2σ}(3√3 ηΦ + η²Φ²)‖C‖_h`, with the full exponential on a maximal shell. -/
private theorem rowExpShell_triple_shell (hw : RowExpShell_Wt h g n s σ) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x) (hη : 0 ≤ η) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, h x z ^ (2 * σ) * ‖d.C x z‖ ^ 2 ≤ 3 * (d.m * d.mass x))
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2)
    (hB : ∀ x z, d.B x z = d.C x z * d.Hk x z / (d.m : ℂ))
    (hH : ∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ η ^ 2 * d.m) {Φ : ℝ}
    (hΦ : ∀ k : ℕ, Real.exp (σ * k) * ‖rowExpShell_shell g k d.C‖ ≤ Φ) (a b c : ℕ) :
    rowExpShell_nrm h (rowExpShell_shell g a d.C * rowExpShell_shell g b d.B *
        rowExpShell_shell g c d.C) ≤
      Real.exp (1 + 2 * σ) * ((3 * Real.sqrt 3 * (η * Φ) + η ^ 2 * Φ ^ 2) *
        rowExpShell_nrm h d.C) := by
  set W := rowExpShell_nrm h d.C with hW
  have hW0 : 0 ≤ W := rowExpShell_nrm_nonneg _ _
  have hΦ0 : 0 ≤ Φ := le_trans (by positivity) (hΦ 0)
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have wS := fun k : ℕ => rowExpShell_shell_hs hw k d.C
  have oB := rowExpShell_B_op hw hm hc hη hsym hrow hB hH
  set K := (3 * Real.sqrt 3 * (η * Φ) + η ^ 2 * Φ ^ 2) * W with hK
  have hK1 : Real.sqrt 3 * η * Φ * W ≤ K := by
    have a1 : 0 ≤ 2 * Real.sqrt 3 * (η * Φ) * W := by positivity
    have a2 : 0 ≤ η ^ 2 * Φ ^ 2 * W := by positivity
    rw [hK]
    linarith
  set A := rowExpShell_shell g a d.C with hA
  set Bb := rowExpShell_shell g b d.B with hBb
  set D := rowExpShell_shell g c d.C with hD
  have oA := hΦ a
  have oD := hΦ c
  have fin : ∀ E : ℝ, a + σ * (b + c) ≤ E → b + σ * (a + c) ≤ E → c + σ * (a + b) ≤ E →
      Real.exp E * rowExpShell_nrm (fun _ _ => 1) (A * Bb * D) ≤ K →
      rowExpShell_nrm h (A * Bb * D) ≤ Real.exp (1 + 2 * σ) * K := fun E h1 h2 h3 h4 => by
    refine (rowExpShell_three hw h1 h2 h3 rowExpShell_supp3).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  -- the first exterior shell is maximal
  have sA : Real.exp (a + σ * (b + c)) * rowExpShell_nrm (fun _ _ => 1) (A * Bb * D) ≤ K := by
    have t1 : rowExpShell_nrm (fun _ _ => 1) (A * Bb * D) ≤
        rowExpShell_nrm (fun _ _ => 1) A * ‖Bb‖ * ‖D‖ :=
      (rowExpShell_hs_mul_right _ _).trans (mul_le_mul_of_nonneg_right
        (rowExpShell_hs_mul_right _ _) (norm_nonneg _))
    refine le_trans ?_ hK1
    calc _ ≤ Real.exp (a + σ * (b + c)) * (rowExpShell_nrm (fun _ _ => 1) A * ‖Bb‖ * ‖D‖) :=
          mul_le_mul_of_nonneg_left t1 (Real.exp_pos _).le
      _ = (Real.exp (σ * b) * ‖Bb‖) * (Real.exp (σ * c) * ‖D‖) *
            (Real.exp a * rowExpShell_nrm (fun _ _ => 1) A) := by
          rw [mul_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul (oB b) oD (by positivity) (by positivity)) (wS a)
          (mul_nonneg (Real.exp_pos _).le (rowExpShell_nrm_nonneg _ _)) (by positivity)
  -- the last exterior shell is maximal
  have sD : Real.exp (c + σ * (a + b)) * rowExpShell_nrm (fun _ _ => 1) (A * Bb * D) ≤ K := by
    have t1 : rowExpShell_nrm (fun _ _ => 1) (A * Bb * D) ≤
        ‖A‖ * (‖Bb‖ * rowExpShell_nrm (fun _ _ => 1) D) := by
      rw [Matrix.mul_assoc]
      exact (rowExpShell_hs_mul_left _ _).trans (mul_le_mul_of_nonneg_left
        (rowExpShell_hs_mul_left _ _) (norm_nonneg _))
    refine le_trans ?_ hK1
    calc _ ≤ Real.exp (c + σ * (a + b)) *
            (‖A‖ * (‖Bb‖ * rowExpShell_nrm (fun _ _ => 1) D)) :=
          mul_le_mul_of_nonneg_left t1 (Real.exp_pos _).le
      _ = (Real.exp (σ * b) * ‖Bb‖) * (Real.exp (σ * a) * ‖A‖) *
            (Real.exp c * rowExpShell_nrm (fun _ _ => 1) D) := by
          rw [mul_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul (oB b) oA (by positivity) (by positivity)) (wS c)
          (mul_nonneg (Real.exp_pos _).le (rowExpShell_nrm_nonneg _ _)) (by positivity)
  -- the middle shell is maximal
  have sB : Real.exp (b + σ * (a + c)) * rowExpShell_nrm (fun _ _ => 1) (A * Bb * D) ≤ K := by
    have t1 := rowExpShell_B_hs hw hm hc hη hsym hrow hu hΦ a b c
    calc _ = Real.exp b * (Real.exp (σ * a) * Real.exp (σ * c) *
            rowExpShell_nrm (fun _ _ => 1) (A * Bb * D)) := by
          rw [mul_add, Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp b * ((η ^ 2 * Φ ^ 2 + 2 * (Real.sqrt 3 * (η * Φ))) *
            rowExpShell_nrm (fun _ _ => 1) (rowExpShell_shell g b d.C)) :=
          mul_le_mul_of_nonneg_left t1 (Real.exp_pos _).le
      _ = (η ^ 2 * Φ ^ 2 + 2 * (Real.sqrt 3 * (η * Φ))) *
            (Real.exp b * rowExpShell_nrm (fun _ _ => 1) (rowExpShell_shell g b d.C)) := by ring
      _ ≤ (η ^ 2 * Φ ^ 2 + 2 * (Real.sqrt 3 * (η * Φ))) * W :=
          mul_le_mul_of_nonneg_left (wS b) (by positivity)
      _ ≤ K := by
          have a1 : 0 ≤ Real.sqrt 3 * (η * Φ) * W := by positivity
          rw [hK]
          linarith
  rcases le_total ((b : ℝ) + σ * (a + c)) (a + σ * (b + c)) with c1 | c1 <;>
    rcases le_total ((c : ℝ) + σ * (a + b)) (a + σ * (b + c)) with c2 | c2 <;>
    rcases le_total ((c : ℝ) + σ * (a + b)) (b + σ * (a + c)) with c3 | c3
  · exact fin _ le_rfl c1 c2 sA
  · exact fin _ le_rfl c1 c2 sA
  · exact fin _ c2 (c1.trans c2) le_rfl sD
  · exact fin _ c2 c3 le_rfl sD
  · exact fin _ c1 le_rfl c3 sB
  · exact fin _ (c1.trans c3) c3 le_rfl sD
  · exact fin _ c1 le_rfl c3 sB
  · exact fin _ c2 c3 le_rfl sD

omit [NeZero l] in
/-- The product of three finite sums as a sum over triples. -/
private theorem rowExpShell_prod3 {A : Type*} [NonUnitalSemiring A] (t : Finset ℕ)
    (X Y V : ℕ → A) : (∑ a ∈ t, X a) * (∑ b ∈ t, Y b) * ∑ c ∈ t, V c =
      ∑ q ∈ t ×ˢ t ×ˢ t, X q.1 * Y q.2.1 * V q.2.2 := by
  rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _

/-- The contracted insertion of (13.2) [cl:coeff] in the weighted norm (§14.5):
`‖CBC‖_h ≤ n³e^{1+2σ}(3√3 ηΦ + η²Φ²)‖C‖_h` with `Φ = sZ^σ`. -/
theorem rowExpShell_triple (hw : RowExpShell_Wt h g n s σ) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x) (hη : 0 ≤ η) (hC : ‖d.C‖ ≤ 1) (hsym : ∀ x z, d.C z x = d.C x z)
    (hZ : rowExpShell_nrm h d.C ≤ Z)
    (hrow : ∀ x, ∑ z, h x z ^ (2 * σ) * ‖d.C x z‖ ^ 2 ≤ 3 * (d.m * d.mass x))
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2)
    (hB : ∀ x z, d.B x z = d.C x z * d.Hk x z / (d.m : ℂ))
    (hH : ∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ η ^ 2 * d.m) :
    rowExpShell_nrm h (d.C * d.B * d.C) ≤
      n ^ 3 * (Real.exp (1 + 2 * σ) * ((3 * Real.sqrt 3 * (η * (s * Z ^ σ)) +
        η ^ 2 * (s * Z ^ σ) ^ 2) * rowExpShell_nrm h d.C)) := by
  set Φ := s * Z ^ σ with hΦd
  set W := rowExpShell_nrm h d.C with hW
  have hΦ : ∀ k : ℕ, Real.exp (σ * k) * ‖rowExpShell_shell g k d.C‖ ≤ Φ := fun k =>
    rowExpShell_shell_interp hw k hC hZ
  have e : d.C * d.B * d.C = ∑ q ∈ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n,
      rowExpShell_shell g q.1 d.C * rowExpShell_shell g q.2.1 d.B *
        rowExpShell_shell g q.2.2 d.C := by
    refine Eq.trans ?_ (rowExpShell_prod3 (Finset.range n) (fun k => rowExpShell_shell g k d.C)
      (fun k => rowExpShell_shell g k d.B) fun k => rowExpShell_shell g k d.C)
    rw [← rowExpShell_decomp hw.lt d.C, ← rowExpShell_decomp hw.lt d.B]
  rw [e]
  refine (rowExpShell_nrm_sum_one _ _).trans ((Finset.sum_le_sum fun q _ =>
    rowExpShell_triple_shell hw hm hc hη hsym hrow hu hB hH hΦ q.1 q.2.1 q.2.2).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_product, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end Insert

/-! ### The shell estimate at a state -/

section State

variable {d : RespData l} {δ ζ b τ R L : ℝ}

/-- `C` is symmetric and a contraction of `ℓ²` at a positive solution. -/
private theorem rowExpShell_ward (hd : RootState d) :
    (∀ x z, d.C z x = d.C x z) ∧ ‖d.C‖ ≤ 1 := by
  have h1 := (field_markov d hd).2.2.2.2.2.2 1 le_rfl
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  refine ⟨fun x z => ?_, ?_⟩
  · have hGs : d.G z x = d.G x z := by
      rw [hG]
      exact root_resolvent_symm hH.1 hH.2 hν.1 x z
    simp only [RespData.C, of_apply, hGs]
    ring
  · have hGd : IsUnit d.G.det := by
      rw [hG]
      exact isUnit_nonsing_inv_det _ hν.1
    have hR : d.C = diagonal (fun a => ((d.β * Real.sqrt (d.y a) : ℝ) : ℂ)) * d.G *
        diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
      push_cast
      ring
    have hdet : IsUnit d.C.det := by
      rw [hR, det_mul, det_mul, det_diagonal, det_diagonal]
      refine ((IsUnit.mk0 _ ?_).mul hGd).mul (IsUnit.mk0 _ ?_)
      · exact Finset.prod_ne_zero_iff.2 fun a _ => Complex.ofReal_ne_zero.2
          (mul_pos hβ (Real.sqrt_pos.2 (hy a))).ne'
      · exact Finset.prod_ne_zero_iff.2 fun a _ => Complex.ofReal_ne_zero.2
          (Real.sqrt_pos.2 (hy a)).ne'
    have e : passiveC d.C 1 = d.C := by
      rw [passiveC, sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
      exact nonsing_inv_nonsing_inv _ hdet
    rw [e, one_div_one] at h1
    exact lateSmoothSteps_norm_le zero_le_one h1

/-- The entries of the drift matrix, `B_xz = C_xzℋ_xz/K`, under the inverse bound of §8.1 without
an analytic gap. -/
private theorem rowExpShell_B_entry (hd : RootState d) (hdet : IsUnit (1 - d.Qd).det)
    (x z : Site l) : d.B x z = d.C x z * d.Hk x z / (d.m : ℂ) := by
  have hmass := (field_markov d hd).2.2.2.2.1
  have hsym := (rowExpShell_ward hd).1
  have hm := hd.2.1
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGs : ∀ a b, d.G b a = d.G a b := fun a b => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 a b
  have hmc : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hcc : ∀ a, ((d.mass a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hmass a).ne'
  -- `diag(c)𝒬` and `diag(c)𝒮` are symmetric
  set Γ : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.mass a : ℝ) : ℂ) with hΓ
  have hQs : Γ * d.Qd = d.Qdᵀ * Γ := by
    ext a b
    have h1 : ((d.y a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
    have h2 : ((d.y b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy b).ne'
    simp only [hΓ, mul_diagonal, diagonal_mul, transpose_apply, RespData.Qd, of_apply, hGs a b,
      RespData.mass]
    push_cast
    field_simp
  have hSl : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hSr : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
  have hSs : Γ * d.S = d.Sᵀ * Γ := by
    have h1 : d.Sᵀ * (1 - d.Qdᵀ) = 1 := by
      have := congrArg transpose hSr
      rwa [transpose_mul, transpose_sub, transpose_one] at this
    calc Γ * d.S = d.Sᵀ * (1 - d.Qdᵀ) * (Γ * d.S) := by rw [h1, one_mul]
      _ = d.Sᵀ * (Γ * ((1 - d.Qd) * d.S)) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ Γ, Matrix.sub_mul 1 d.Qdᵀ Γ, ← hQs,
            Matrix.one_mul, ← Matrix.mul_assoc Γ, Matrix.mul_sub Γ 1 d.Qd, Matrix.mul_one]
      _ = _ := by rw [hSr, Matrix.mul_one]
  have hSe : ∀ a b, (d.mass a : ℂ) * d.S a b = (d.mass b : ℂ) * d.S b a := fun a b => by
    have h := congrFun (congrFun hSs a) b
    simp only [hΓ, mul_diagonal, diagonal_mul, transpose_apply] at h
    rw [h, mul_comm]
  have hSQ : d.S * d.Qd = d.S - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hSl
    rw [← hSl]
    abel
  have hu : ∀ j a, d.u j a = d.Zdir j a - d.ξ j a := fun j a => by
    rw [RespData.u, RespData.ξ, hSQ, sub_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply, neg_sub]
  have hr : ∀ j : Site l, ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) ^ 2 =
      1 / ((d.m : ℂ) * (d.mass j : ℂ)) := fun j => by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hmass j)).le]
    push_cast
    rfl
  have hξ : ∀ j a, d.ξ j a = d.S a j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := fun j a => by
    simp only [RespData.ξ, mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : ∑ j, d.ξ j x * d.ξ j z = (d.S * d.S) x z / ((d.m : ℂ) * (d.mass z : ℂ)) := by
    rw [Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : d.S z j = (d.mass j : ℂ) * d.S j z / (d.mass z : ℂ) := by
      rw [eq_div_iff (hcc z), mul_comm, hSe z j]
    have h1 := hcc j
    have h2 := hcc z
    rw [hξ, hξ, mul_mul_mul_comm, ← sq, hr, e]
    field_simp
  have e3 : ∑ j, d.Zdir j x * d.Zdir j z =
      (1 : Matrix (Site l) (Site l) ℂ) x z / ((d.m : ℂ) * (d.mass z : ℂ)) := by
    rw [Finset.sum_eq_single x (fun j _ hj => by simp [RespData.Zdir, Ne.symm hj]) (by simp)]
    by_cases h : x = z
    · subst h
      rw [one_apply_eq, ← hr, sq]
      simp [RespData.Zdir]
    · rw [one_apply_ne h, zero_div]
      simp [RespData.Zdir, Ne.symm h]
  have e1 : d.B x z = d.C x z * ((∑ j, d.ξ j x * d.ξ j z) - ∑ j, d.Zdir j x * d.Zdir j z) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, RespData.B, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hu]
    ring
  have h2 := hcc z
  rw [e1, e2, e3, RespData.Hk, Matrix.sub_apply]
  field_simp

/-- The shells of the weight `h(r_xz)` of §14.5 at a positive solution: with `δζr ≤ L` there are at
most `⌊L^b⌋ + 1` shells, each restriction costs `2(3 + log l)²`, and the exponent of the shorter
lengths is `σ = 3^b − 1`. -/
theorem rowExpShell_wt (hd : RootState d) (hR : 0 < R) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : (3 : ℝ) ^ b - 1 ≤ 1) (ha : 0 ≤ δ * ζ) (hL : ∀ x z, δ * ζ * rDist d R x z ≤ L) :
    RowExpShell_Wt (fun x z => rowH δ ζ b (rDist d R x z))
      (fun x z => ⌊(δ * ζ * rDist d R x z) ^ b⌋₊) (⌊L ^ b⌋₊ + 1) (2 * (3 + Real.log l) ^ 2)
      (3 ^ b - 1) := by
  have hK := rowExpWeight_ker hd hR
  have hσ2 := rowExpWeight_sigma hb0.le
  have h0 : ∀ x z, 0 ≤ δ * ζ * rDist d R x z := fun x z => mul_nonneg ha (hK.r_nonneg x z)
  have h0b : ∀ x z, 0 ≤ (δ * ζ * rDist d R x z) ^ b := fun x z => Real.rpow_nonneg (h0 x z) _
  have hlog := rowExpShell_log_nonneg (l := l)
  refine ⟨fun x z => Real.exp_le_exp.2 (Nat.floor_le (h0b x z)),
    fun x z => Real.exp_le_exp.2 (Nat.lt_floor_add_one _).le, fun x z => ?_, fun x z => ?_,
    fun x z => ?_, fun k M => ?_, by nlinarith, hσ2.1.trans hσ2.2, hσ, fun x y z => ?_,
    fun x y y' z => ?_⟩
  · exact Nat.lt_succ_of_le (Nat.floor_le_floor (Real.rpow_le_rpow (h0 x z) (hL x z) hb0.le))
  · simp only [hK.r_symm x z]
  · simp only [hK.r_symm x z]
  · have hκ : 0 ≤ δ * ζ * (Real.sqrt d.h / R) :=
      mul_nonneg ha (div_nonneg (Real.sqrt_nonneg _) hR.le)
    have hG : Monotone fun n : ℕ => ⌊(δ * ζ * (Real.sqrt d.h / R) * n) ^ b⌋₊ := fun i j hij =>
      Nat.floor_le_floor (Real.rpow_le_rpow (mul_nonneg hκ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hij) hκ) hb0.le)
    have e : (fun x z : Site l => ⌊(δ * ζ * rDist d R x z) ^ b⌋₊) =
        fun x z => (fun n : ℕ => ⌊(δ * ζ * (Real.sqrt d.h / R) * n) ^ b⌋₊) (torusDist x z) := by
      funext x z
      simp only [rDist, RespData.rho]
      congr 2
      ring
    rw [e]
    exact rowExpShell_shell_op hG k M
  · have hr := hK.r_tri x y z
    rcases le_total (rDist d R y z) (rDist d R x y) with c | c
    · exact Or.inl (rowExpWeight_rowH_add hb0 hb1 hσ2.2 ha (hK.r_nonneg x z) (hK.r_nonneg y z) c hr)
    · exact Or.inr (rowExpWeight_rowH_add hb0 hb1 hσ2.2 ha (hK.r_nonneg x z) (hK.r_nonneg x y) c
        (by linarith))
  · have hr1 := hK.r_tri x y z
    have hr2 := hK.r_tri y y' z
    have p1 := hK.r_nonneg x y
    have p2 := hK.r_nonneg y y'
    have p3 := hK.r_nonneg y' z
    have key : ∀ {r₁ r₂ r₃ : ℝ}, 0 ≤ r₂ → 0 ≤ r₃ → r₂ ≤ r₁ → r₃ ≤ r₁ →
        rDist d R x z ≤ r₁ + r₂ + r₃ → rowH δ ζ b (rDist d R x z) ≤
          rowH δ ζ b r₁ * (rowH δ ζ b r₂ * rowH δ ζ b r₃) ^ ((3 : ℝ) ^ b - 1) :=
      fun a1 a2 a3 a4 a5 => rowExpWeight_rowH_add3 hb0 hb1 hσ2.2 ha (hK.r_nonneg x z) a1 a2 a3 a4 a5
    rcases le_total (rDist d R y y') (rDist d R x y) with c1 | c1
    · rcases le_total (rDist d R y' z) (rDist d R x y) with c2 | c2
      · exact Or.inl (key p2 p3 c1 c2 (by linarith))
      · exact Or.inr (Or.inr (key p1 p2 c2 (c1.trans c2) (by linarith)))
    · rcases le_total (rDist d R y' z) (rDist d R y y') with c2 | c2
      · exact Or.inr (Or.inl (key p1 p3 c1 c2 (by linarith)))
      · exact Or.inr (Or.inr (key p1 p2 (c1.trans c2) c2 (by linarith)))

/-- The size of the constants of the shell estimate: `n³e^{1+2σ}` times the insertion coefficients
is at most `K(1 + log M)^5L^{3b}Z^{2σ}√ε`. -/
private theorem rowExpShell_const {c₁ c₂ Λ s σ Zσ e η V Lb : ℝ} {n : ℕ} (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) (hΛ : 1 ≤ Λ) (hs0 : 0 ≤ s) (hs : s ≤ c₁ * Λ ^ 2) (hσ : σ ≤ 1)
    (hZ : 1 ≤ Zσ) (he0 : 0 ≤ e) (he : e ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ c₂ * e) (hV0 : 0 ≤ V)
    (hV : V ≤ c₂ * Λ * e) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ 2 * Lb) {W : ℝ} (hW : 0 ≤ W) :
    n ^ 2 * (Real.exp (1 + σ) * (V * (s * Zσ) * W)) +
        n ^ 3 * (Real.exp (1 + 2 * σ) * ((3 * Real.sqrt 3 * (η * (s * Zσ)) +
          η ^ 2 * (s * Zσ) ^ 2) * W)) ≤
      1728 * c₂ ^ 2 * c₁ ^ 2 * Λ ^ 5 * Lb ^ 3 * Zσ ^ 2 * e * W ∧
    n ^ 2 * (Real.exp (1 + σ) * (η * (s * Zσ) * W)) ≤
      1728 * c₂ ^ 2 * c₁ ^ 2 * Λ ^ 5 * Lb ^ 3 * Zσ ^ 2 * e * W := by
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hLb : 0 ≤ Lb := by linarith
  have hLb3 : 0 ≤ 8 * Lb ^ 3 := by positivity
  have hN2 : (n : ℝ) ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn1' (by norm_num)
  have hN3 : (n : ℝ) ^ 3 ≤ 8 * Lb ^ 3 := by
    calc (n : ℝ) ^ 3 ≤ (2 * Lb) ^ 3 := pow_le_pow_left₀ (by positivity) hn 3
      _ = _ := by ring
  have hE3 : Real.exp 3 ≤ 27 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
      _ = 27 := by norm_num
  have hE1 : Real.exp (1 + σ) ≤ 27 := (Real.exp_le_exp.2 (by linarith)).trans hE3
  have hE2 : Real.exp (1 + 2 * σ) ≤ 27 := (Real.exp_le_exp.2 (by linarith)).trans hE3
  have hq : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hq0 := Real.sqrt_nonneg 3
  set P : ℝ := c₂ ^ 2 * c₁ ^ 2 * Λ ^ 5 * Zσ ^ 2 * e with hP
  have hP0 : 0 ≤ P := by positivity
  -- the three coefficients are at most `P`
  have mono : ∀ {i j k m : ℕ}, i ≤ 2 → j ≤ 2 → k ≤ 5 → m ≤ 2 →
      c₂ ^ i * c₁ ^ j * Λ ^ k * Zσ ^ m * e ≤ P := fun hi hj hk hm => by
    rw [hP]
    have a1 := pow_le_pow_right₀ hc₂ hi
    have a2 := pow_le_pow_right₀ hc₁ hj
    have a3 := pow_le_pow_right₀ hΛ hk
    have a4 := pow_le_pow_right₀ hZ hm
    gcongr
  have p1 : V * (s * Zσ) ≤ P := by
    calc V * (s * Zσ) ≤ c₂ * Λ * e * (c₁ * Λ ^ 2 * Zσ) := by gcongr
      _ = c₂ ^ 1 * c₁ ^ 1 * Λ ^ 3 * Zσ ^ 1 * e := by ring
      _ ≤ P := mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p2 : η * (s * Zσ) ≤ P := by
    calc η * (s * Zσ) ≤ c₂ * e * (c₁ * Λ ^ 2 * Zσ) := by gcongr
      _ = c₂ ^ 1 * c₁ ^ 1 * Λ ^ 2 * Zσ ^ 1 * e := by ring
      _ ≤ P := mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p3 : η ^ 2 * (s * Zσ) ^ 2 ≤ P := by
    have hee : e ^ 2 ≤ e := by nlinarith
    calc η ^ 2 * (s * Zσ) ^ 2 ≤ (c₂ * e) ^ 2 * (c₁ * Λ ^ 2 * Zσ) ^ 2 := by gcongr
      _ = c₂ ^ 2 * c₁ ^ 2 * Λ ^ 4 * Zσ ^ 2 * e ^ 2 := by ring
      _ ≤ c₂ ^ 2 * c₁ ^ 2 * Λ ^ 4 * Zσ ^ 2 * e := by gcongr
      _ ≤ P := mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p4 : 3 * Real.sqrt 3 * (η * (s * Zσ)) + η ^ 2 * (s * Zσ) ^ 2 ≤ 7 * P := by
    have : 3 * Real.sqrt 3 * (η * (s * Zσ)) ≤ 3 * 2 * P := by gcongr
    linarith
  have hPW : 0 ≤ P * W := mul_nonneg hP0 hW
  have two : ∀ {X : ℝ}, 0 ≤ X → X ≤ P →
      (n : ℝ) ^ 2 * (Real.exp (1 + σ) * (X * W)) ≤ 8 * Lb ^ 3 * (27 * (P * W)) := fun hX0 hX => by
    have : (n : ℝ) ^ 2 ≤ 8 * Lb ^ 3 := hN2.trans hN3
    gcongr
  have t2 : (n : ℝ) ^ 3 * (Real.exp (1 + 2 * σ) * ((3 * Real.sqrt 3 * (η * (s * Zσ)) +
      η ^ 2 * (s * Zσ) ^ 2) * W)) ≤ 8 * Lb ^ 3 * (27 * (7 * P * W)) := by
    gcongr
  have hfin : 8 * Lb ^ 3 * (27 * (P * W)) + 8 * Lb ^ 3 * (27 * (7 * P * W)) =
      1728 * c₂ ^ 2 * c₁ ^ 2 * Λ ^ 5 * Lb ^ 3 * Zσ ^ 2 * e * W := by rw [hP]; ring
  have t3 : 0 ≤ 8 * Lb ^ 3 * (27 * (7 * P * W)) := by positivity
  refine ⟨?_, ?_⟩
  · linarith [two (by positivity) p1]
  · linarith [two (by positivity) p2]

/-- The shell estimate (14.13) [wa:shells] at a positive solution with the inverse bound
`‖(I − 𝒬)⁻¹‖ ≤ C₀` and polynomial size in `M`: under the row test of (14.11) [wa:high], with
`δζr ≤ L`, `‖C‖_h ≤ Z` and `ε = J/K ≤ 1`, the insertions of (13.2) [cl:coeff] satisfy
`‖C𝒱C‖_h, (Σ_j‖C[u(j)]C‖_h²)^{1/2} ≤ A(1 + log M)^5L^{3b}Z^{2σ}√ε‖C‖_h`, `σ = 3^b − 1`. -/
theorem rowExpShell_state (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (M δ ζ b τ R L Z : ℝ), RootState d → 1 < M →
      InvBound d C₀ → PolySize d M a → d.J 0 ≤ d.m → 0 < R → 0 < b → b ≤ 1 →
      (3 : ℝ) ^ b - 1 ≤ 1 / 4 → (3 : ℝ) ^ b - 1 ≤ τ → 0 ≤ δ * ζ →
      (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) → 1 ≤ L →
      (∀ x z, δ * ζ * rDist d R x z ≤ L) → 1 ≤ Z →
      let h : Site l → Site l → ℝ := fun x z => rowH δ ζ b (rDist d R x z)
      rowExpShell_nrm h d.C ≤ Z →
      let ω := A * (1 + Real.log M) ^ 5 * (L ^ (3 * b) * Z ^ (2 * ((3 : ℝ) ^ b - 1))) *
        Real.sqrt (d.J 0 / d.m)
      rowExpShell_nrm h (d.C * d.Vc * d.C) ≤ ω * rowExpShell_nrm h d.C ∧
        Real.sqrt (∑ j, rowExpShell_nrm h (d.C * diagonal (d.u j) * d.C) ^ 2) ≤
          ω * rowExpShell_nrm h d.C := by
  obtain ⟨C, hC, hinv⟩ := warm_inverse C₀ a hC₀ ha
  set c₁ : ℝ := 2 * (3 + a) ^ 2 with hc₁
  set c₂ : ℝ := 1 + C with hc₂
  have h1c : 1 ≤ c₁ := by rw [hc₁]; nlinarith
  have h2c : 1 ≤ c₂ := by linarith
  have hA1 : 1 ≤ c₂ ^ 2 * c₁ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2c)
    (one_le_pow₀ h1c)
  refine ⟨1728 * c₂ ^ 2 * c₁ ^ 2, by nlinarith, ?_⟩
  intro l _ d M δ ζ b τ R L Z hd hM hIB hPS hJ hR hb0 hb1 hb hbτ hδ hW hL1 hL hZ1 h hZ ω
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  obtain ⟨hu, -, -, -, hHk, hv, -⟩ := hinv l H E M d hH.1 hH.2 hβ hm hM hν hG hIB hPS
  have hc := (field_markov d hd).2.2.2.2.1
  obtain ⟨hsym, hop⟩ := rowExpShell_ward hd
  have hBe := rowExpShell_B_entry hd hIB.1
  have hσ2 := rowExpWeight_sigma hb0.le
  have hσ0 : 0 ≤ (3 : ℝ) ^ b - 1 := hσ2.1.trans hσ2.2
  set σ := (3 : ℝ) ^ b - 1 with hσ
  have hw := rowExpShell_wt hd hR hb0 hb1 (by linarith) hδ hL
  set n := ⌊L ^ b⌋₊ + 1 with hn
  set s := 2 * (3 + Real.log l) ^ 2 with hs
  have hrow : ∀ x, ∑ z, h x z ^ (2 * σ) * ‖d.C x z‖ ^ 2 ≤ 3 * (d.m * d.mass x) := fun x =>
    rowExpWeight_rowLen hd hR hb0.le (by linarith) (by linarith) (by linarith) hδ hW x
  -- the scalar sizes
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ => by
    have := (hc z).le
    rw [mul_zero, pow_zero, mul_one]
    positivity
  set ε := d.J 0 / d.m with hε
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 hJ
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hlog := rowExpShell_log_nonneg (l := l)
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hll : Real.log l ≤ a * Real.log M := by
    have h1 := hPS.1
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul] at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hl0.ne' hl0.ne', Real.log_rpow (by linarith)] at h2
    linarith
  have hsb : s ≤ c₁ * (1 + Real.log M) ^ 2 := by
    have h1 : 3 + Real.log l ≤ (3 + a) * (1 + Real.log M) := by nlinarith
    calc s ≤ 2 * ((3 + a) * (1 + Real.log M)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 2) (by norm_num)
      _ = _ := by rw [hc₁]; ring
  set η := Real.sqrt (C * ε) with hη
  have hη2 : η ^ 2 = C * ε := Real.sq_sqrt (mul_nonneg hC.le hε0)
  have hηb : η ≤ c₂ * Real.sqrt ε := by
    rw [hη, Real.sqrt_mul hC.le]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
      (Real.sqrt_nonneg _)
  set V := C * (1 + Real.log M) * Real.sqrt ε with hV
  have hVb : V ≤ c₂ * (1 + Real.log M) * Real.sqrt ε := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith))
      (Real.sqrt_nonneg _)
    linarith
  have hLb1 : 1 ≤ L ^ b := Real.one_le_rpow hL1 hb0.le
  have hnb : (n : ℝ) ≤ 2 * L ^ b := by
    have := Nat.floor_le (by linarith : 0 ≤ L ^ b)
    rw [hn]
    push_cast
    linarith
  have hu' : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2 := fun x => by rw [hη2]; exact hu x
  have hHk' : ∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ η ^ 2 * d.m := fun x => by
    rw [hη2, hε, mul_assoc, div_mul_cancel₀ _ hm.ne']
    exact hHk x
  have hW0 := rowExpShell_nrm_nonneg h d.C
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨k1, k2⟩ := rowExpShell_const (n := n) h1c h2c (by linarith : 1 ≤ 1 + Real.log M)
    (by positivity) hsb (by linarith : σ ≤ 1) (Real.one_le_rpow hZ1 hσ0) (Real.sqrt_nonneg ε)
    (Real.sqrt_le_one.2 hε1) (Real.sqrt_nonneg _) hηb hV0 hVb (by omega) hnb hW0
  have hω : 1728 * c₂ ^ 2 * c₁ ^ 2 * (1 + Real.log M) ^ 5 * (L ^ b) ^ 3 * (Z ^ σ) ^ 2 *
      Real.sqrt ε = ω := by
    have e1 : (L ^ b) ^ 3 = L ^ (3 * b) := by
      rw [← Real.rpow_mul_natCast (by linarith)]
      congr 1
      push_cast
      ring
    have e2 : (Z ^ σ) ^ 2 = Z ^ (2 * σ) := by
      rw [← Real.rpow_mul_natCast (by linarith)]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    simp only [ω]
    ring
  rw [hω] at k1 k2
  refine ⟨le_trans ?_ k1, (rowExpShell_diag hw hop hsym hZ (Real.sqrt_nonneg _) d.u hu').trans k2⟩
  have e : d.C * d.Vc * d.C = d.C * diagonal d.v * d.C + d.C * d.B * d.C := by
    rw [RespData.Vc, Matrix.mul_add, Matrix.add_mul]
  rw [e]
  refine (rowExpShell_nrm_add _ _).trans (add_le_add ?_
    (rowExpShell_triple hw hm hc (Real.sqrt_nonneg _) hop hsym hZ hrow hu' hBe hHk'))
  have h1 := rowExpShell_diag hw (ι := Unit) hop hsym hZ hV0 (fun _ => d.v) fun z => by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv z) 2
  rwa [Finset.univ_unique, Finset.sum_singleton,
    Real.sqrt_sq (rowExpShell_nrm_nonneg _ _)] at h1

/-- The shell estimate (14.13) [wa:shells] in the frame of Proposition 8 [wa:prop]: with
`𝔪 ≤ 𝔟^{A_b}`, the side at most `𝔪^{B₀+1}`, `β ≤ min(1, K)`, `R ≥ 1`, `δζ ≤ 1`, the row tests
(14.11) [wa:high], and the exponents
`A_b(3(B₀+1)b + 2C'σ) < d/10000`, `C' = (D_*+4)/2 + B₀ + 1`, `σ = 3^b − 1`, the insertions satisfy
`‖C𝒱C‖_h, (Σ_j‖C[u(j)]C‖_h²)^{1/2} ≤ A(1 + log 𝔪)^5𝔟^{d/10000}√ε‖C‖_h`. -/
theorem rowExpShell_frame (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (𝔪 𝔟 Ab B₀ DS δ ζ b τ R j₀ s : ℝ), RootState d →
      1 < 𝔪 → InvBound d C₀ → PolySize d 𝔪 a → d.J 0 ≤ d.m → d.β ≤ 1 → d.β ≤ d.m → 1 ≤ R →
      0 < b → b ≤ 1 → (3 : ℝ) ^ b - 1 ≤ 1 / 4 → (3 : ℝ) ^ b - 1 ≤ τ → 0 ≤ δ * ζ → δ * ζ ≤ 1 →
      0 < Ab → 0 ≤ B₀ → 0 ≤ DS → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
      Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) < dExp / 10000 →
      RowLine d 𝔪 l DS R δ ζ b τ j₀ s 1 →
      let h : Site l → Site l → ℝ := fun x z => rowH δ ζ b (rDist d R x z)
      let ω := A * (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) * Real.sqrt (d.J 0 / d.m)
      rowExpShell_nrm h (d.C * d.Vc * d.C) ≤ ω * rowExpShell_nrm h d.C ∧
        Real.sqrt (∑ j, rowExpShell_nrm h (d.C * diagonal (d.u j) * d.C) ^ 2) ≤
          ω * rowExpShell_nrm h d.C := by
  obtain ⟨A, hA, hS⟩ := rowExpShell_state C₀ a hC₀ ha
  refine ⟨A, hA, ?_⟩
  intro l _ d 𝔪 𝔟 Ab B₀ DS δ ζ b τ R j₀ s hd h𝔪 hIB hPS hJ hβ1 hβm hR hb0 hb1 hb hbτ hδ hδ1 hAb
    hB₀ hDS h𝔟 h𝔪𝔟 hl hexp hrow h ω
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hβ := hd.1
  have hm := hd.2.1
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.one_le
  have hσ2 := rowExpWeight_sigma hb0.le
  have hσ0 : 0 ≤ (3 : ℝ) ^ b - 1 := hσ2.1.trans hσ2.2
  have hh0 : 0 ≤ d.h := (div_pos hβ hm).le
  have hh1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hm).2 hβm)
  have hr : ∀ x z, δ * ζ * rDist d R x z ≤ 𝔪 ^ (B₀ + 1) := fun x z => by
    have h1 : (torusDist x z : ℝ) ≤ l := by
      exact_mod_cast (max_lt ((min_le_left _ _).trans_lt (ZMod.val_lt _))
        ((min_le_left _ _).trans_lt (ZMod.val_lt _)) : torusDist x z < l).le
    have h2 : d.rho x z ≤ l := by
      rw [RespData.rho]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hh1).trans h1
    have h3 : 0 ≤ d.rho x z := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have h4 : rDist d R x z ≤ l := (div_le_self h3 hR).trans h2
    have h5 : 0 ≤ rDist d R x z := div_nonneg h3 (by linarith)
    exact ((mul_le_of_le_one_left h5 hδ1).trans h4).trans hl
  set C' : ℝ := (DS + 4) / 2 + B₀ + 1 with hC'
  have hZ : rowExpShell_nrm h d.C ≤ 𝔪 ^ C' := by
    refine Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg h𝔪0.le _, ?_⟩
    have h1 := hrow.1
    rw [div_le_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    have e : (𝔪 ^ C') ^ 2 = 𝔪 ^ (DS + 4) * (𝔪 ^ (B₀ + 1)) ^ 2 := by
      rw [← Real.rpow_mul_natCast h𝔪0.le, ← Real.rpow_mul_natCast h𝔪0.le, ← Real.rpow_add h𝔪0]
      congr 1
      rw [hC']
      push_cast
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h𝔪0.le _)
    exact (mul_le_of_le_one_right (sq_nonneg _) hβ1).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
  obtain ⟨k1, k2⟩ := hS l d 𝔪 δ ζ b τ R (𝔪 ^ (B₀ + 1)) (𝔪 ^ C') hd h𝔪 hIB hPS hJ (by linarith) hb0
    hb1 hb hbτ hδ hrow.2.1 (Real.one_le_rpow h𝔪.le (by linarith)) hr
    (Real.one_le_rpow h𝔪.le (by rw [hC']; linarith)) hZ
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h1
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h1) hAb.le
    linarith
  have hloss : (𝔪 ^ (B₀ + 1)) ^ (3 * b) * (𝔪 ^ C') ^ (2 * ((3 : ℝ) ^ b - 1)) ≤
      𝔟 ^ (dExp / 10000) := by
    rw [← Real.rpow_mul h𝔪0.le, ← Real.rpow_mul h𝔪0.le, ← Real.rpow_add h𝔪0]
    have he : 0 ≤ (B₀ + 1) * (3 * b) + C' * (2 * ((3 : ℝ) ^ b - 1)) := by positivity
    calc _ ≤ (𝔟 ^ Ab) ^ ((B₀ + 1) * (3 * b) + C' * (2 * ((3 : ℝ) ^ b - 1))) :=
          Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 he
      _ = 𝔟 ^ (Ab * ((B₀ + 1) * (3 * b) + C' * (2 * ((3 : ℝ) ^ b - 1)))) :=
          (Real.rpow_mul h𝔟.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)
  have hω : A * (1 + Real.log 𝔪) ^ 5 *
      ((𝔪 ^ (B₀ + 1)) ^ (3 * b) * (𝔪 ^ C') ^ (2 * ((3 : ℝ) ^ b - 1))) *
      Real.sqrt (d.J 0 / d.m) ≤ ω := by
    have h1 : 0 ≤ A * (1 + Real.log 𝔪) ^ 5 := by
      have := Real.log_pos h𝔪
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hloss h1) (Real.sqrt_nonneg _)
  have hW0 := rowExpShell_nrm_nonneg h d.C
  exact ⟨k1.trans (mul_le_mul_of_nonneg_right hω hW0),
    k2.trans (mul_le_mul_of_nonneg_right hω hW0)⟩

/-- The factor of the shell estimate is an inverse power (§14.5, the `o(1)` of (14.13)
[wa:shells]): for large `𝔪` and `𝔪 ≤ 𝔟^{A_b}`, `J ≤ K𝔟^{−d/12}` gives
`A(1 + log 𝔪)^5𝔟^{d/10000}√ε ≤ 𝔟^{−d/25}`. -/
theorem rowExpShell_small (A Ab : ℝ) (hAb : 0 < Ab) : ∃ 𝔪₁ : ℝ, 1 < 𝔪₁ ∧
    ∀ 𝔪 𝔟 J K : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 0 < K → J ≤ K * 𝔟 ^ (-(dExp / 12)) →
      A * (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) * Real.sqrt (J / K) ≤
        𝔟 ^ (-(dExp / 25)) := by
  have hd : 0 < dExp := by norm_num [dExp]
  set κ : ℝ := dExp / 24 - dExp / 10000 - dExp / 25 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκA : 0 < κ / Ab := div_pos hκ0 hAb
  have hlim : Filter.Tendsto (fun x : ℝ => |A| * (1 + Real.log x) ^ 5 / x ^ (κ / Ab))
      Filter.atTop (nhds 0) := by
    have h1 : (fun x : ℝ => 1 + Real.log x) =o[Filter.atTop] fun x => x ^ (κ / Ab / 5) :=
      ((Asymptotics.isLittleO_const_left.2 (Or.inr (Filter.tendsto_abs_atTop_atTop.comp
        (tendsto_rpow_atTop (by positivity))))).add (isLittleO_log_rpow_atTop (by positivity)))
    have h2 := ((h1.pow (by norm_num : 0 < 5)).const_mul_left |A|).tendsto_div_nhds_zero
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_mul_natCast hx.le]
    congr 2
    push_cast
    ring
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max M 2, lt_max_of_lt_right one_lt_two, fun 𝔪 𝔟 J K h𝔪 h𝔟 h𝔪𝔟 hK hJ => ?_⟩
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h1 := hM 𝔪 ((le_max_left _ _).trans h𝔪)
  rw [div_lt_one (Real.rpow_pos_of_pos h𝔪0 _)] at h1
  have h2 : 𝔪 ^ (κ / Ab) ≤ 𝔟 ^ κ := by
    calc _ ≤ (𝔟 ^ Ab) ^ (κ / Ab) := Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 hκA.le
      _ = 𝔟 ^ κ := by rw [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb.ne']
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have h3 : A * (1 + Real.log 𝔪) ^ 5 ≤ 𝔟 ^ κ :=
    ((mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans h1.le).trans h2
  have h4 : Real.sqrt (J / K) ≤ 𝔟 ^ (-(dExp / 24)) := by
    refine Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg h𝔟.le _, ?_⟩
    rw [div_le_iff₀ hK, ← Real.rpow_mul_natCast h𝔟.le, mul_comm]
    refine hJ.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  calc _ ≤ 𝔟 ^ κ * 𝔟 ^ (dExp / 10000) * 𝔟 ^ (-(dExp / 24)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h𝔟.le _)) h4
          (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
        rw [← Real.rpow_add h𝔟, ← Real.rpow_add h𝔟]
        congr 1
        rw [hκ]
        ring

end State

end Anderson2D.Stage
