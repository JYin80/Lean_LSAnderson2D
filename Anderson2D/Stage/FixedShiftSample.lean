module

public import Anderson2D.Stage.FixedShiftAlg

/-!
# Detection of mixed norms by sampling

The test vectors of §14.3 of Proposition 8 [wa:prop]: a large mixed norm of a real matrix is seen
by averages of few dyadic atoms with a small bracket.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Greedy

variable {α κ : Type*} [Fintype α] [Fintype κ]

private theorem fs_avg_le {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) {f : α → ℝ}
    {B : ℝ} (h : ∑ a, p a * f a ≤ B) : ∃ a, f a ≤ B := by
  by_contra hne
  push Not at hne
  have h1 : ∑ a, p a * B < ∑ a, p a * f a := by
    refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hne a).le (hp a)) ?_
    by_contra h0
    push Not at h0
    have h2 : ∑ a, p a ≤ 0 := Finset.sum_nonpos fun a ha => by
      have h3 := h0 a ha
      by_contra h4
      push Not at h4
      exact absurd (mul_lt_mul_of_pos_left (hne a) h4) (not_lt.2 h3)
    linarith
  rw [← Finset.sum_mul, hp1, one_mul] at h1
  linarith

/-- Sampling by averages: for probability weights `p` on the vectors `h_a` with mean `h̄`, some
`c₁, …, c_m` has `Σ_k ω_k|z_k + Σ_i h_{c_i}(k)|² ≤ Σ_k ω_k|z_k + m h̄_k|² + mV`, with
`V = Σ_a p_a Σ_k ω_k|h_a(k)|²`. -/
theorem fixed_greedy {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (h : α → κ → ℂ) (m : ℕ) : ∀ z : κ → ℂ, ∃ c : Fin m → α,
    ∑ k, w k * ‖z k + ∑ i, h (c i) k‖ ^ 2 ≤
      (∑ k, w k * ‖z k + (m : ℂ) * ∑ a, (p a : ℂ) * h a k‖ ^ 2) +
        m * ∑ a, p a * ∑ k, w k * ‖h a k‖ ^ 2 := by
  induction m with
  | zero => intro z; exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    intro z
    set H : κ → ℂ := fun k => ∑ a, (p a : ℂ) * h a k with hH
    set V := ∑ a, p a * ∑ k, w k * ‖h a k‖ ^ 2 with hV
    have key : ∑ a, p a * ∑ k, w k * ‖(z k + h a k) + (m : ℂ) * H k‖ ^ 2 ≤
        (∑ k, w k * ‖z k + ((m + 1 : ℕ) : ℂ) * H k‖ ^ 2) + V := by
      have e : ∀ k, ∑ a, p a * ‖(z k + h a k) + (m : ℂ) * H k‖ ^ 2 =
          ‖z k + ((m + 1 : ℕ) : ℂ) * H k‖ ^ 2 - ‖H k‖ ^ 2 + ∑ a, p a * ‖h a k‖ ^ 2 := fun k => by
        set u := z k + (m : ℂ) * H k with hu
        have h1 : ∀ a, p a * ‖(z k + h a k) + (m : ℂ) * H k‖ ^ 2 =
            p a * ‖u‖ ^ 2 + 2 * (star u * ((p a : ℂ) * h a k)).re + p a * ‖h a k‖ ^ 2 :=
          fun a => by
            have : (z k + h a k) + (m : ℂ) * H k = u + h a k := by rw [hu]; ring
            rw [this]
            simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
              Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
            ring
        have h2 : z k + ((m + 1 : ℕ) : ℂ) * H k = u + H k := by rw [hu]; push_cast; ring
        rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hp1, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, h2]
        change _ * _ + 2 * (star u * H k).re + _ = _
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      calc ∑ a, p a * ∑ k, w k * ‖(z k + h a k) + (m : ℂ) * H k‖ ^ 2 =
            ∑ k, w k * ∑ a, p a * ‖(z k + h a k) + (m : ℂ) * H k‖ ^ 2 := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ k, w k * (‖z k + ((m + 1 : ℕ) : ℂ) * H k‖ ^ 2 + ∑ a, p a * ‖h a k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k)
            rw [e]
            have := sq_nonneg ‖H k‖
            linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hV, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    obtain ⟨a, ha⟩ := fs_avg_le hp hp1 key
    obtain ⟨c, hc⟩ := ih fun k => z k + h a k
    refine ⟨Fin.cons a c, ?_⟩
    have e : ∀ k, z k + ∑ i, h ((Fin.cons a c : Fin (m + 1) → α) i) k =
        (z k + h a k) + ∑ i, h (c i) k := fun k => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [e]
    refine hc.trans ?_
    push_cast at ha ⊢
    linarith

end Greedy

section Atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels of the dyadic atoms `0` and `±2^e δ_a` with `e < R`. -/
abbrev fixed_Lab (R : ℕ) (ι : Type*) : Type _ := Option (Bool × Fin R × ι)

/-- The dyadic atom of a label. -/
def fixed_atom {R : ℕ} : fixed_Lab R ι → ι → ℝ
  | none => 0
  | some (s, e, a) => Pi.single a ((if s then 1 else -1) * 2 ^ (e : ℕ))

/-- The average of the atoms of `m` labels. -/
def fixed_avg {R m : ℕ} (c : Fin m → fixed_Lab R ι) : ι → ℝ :=
  fun a => (m : ℝ)⁻¹ * ∑ i, fixed_atom (c i) a

/-- A dyadic power between `|x|^{-1/3}` and twice this. -/
private theorem fs_dyad {δ x : ℝ} {R : ℕ} (hδ : 0 < δ) (hR : 2 * δ ^ (-(1 / 3) : ℝ) ≤ 2 ^ R)
    (hx : δ ≤ x) (hx1 : x ≤ 1) : ∃ e : ℕ, e < R ∧ x ^ (-(1 / 3) : ℝ) ≤ 2 ^ e ∧
      (2 : ℝ) ^ e ≤ 2 * x ^ (-(1 / 3) : ℝ) := by
  have hx0 : 0 < x := hδ.trans_le hx
  set u := x ^ (-(1 / 3) : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by norm_num)
  have huδ : u ≤ δ ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos hδ hx (by norm_num)
  have hex : ∃ e : ℕ, u ≤ 2 ^ e := by
    obtain ⟨e, he⟩ := pow_unbounded_of_one_lt u (by norm_num : (1 : ℝ) < 2)
    exact ⟨e, he.le⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have h2 : (2 : ℝ) ^ Nat.find hex < 2 * u ∨ Nat.find hex = 0 := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · exact Or.inr h0
      · left
        have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
        push Not at this
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk] at this ⊢
        simp only [Nat.succ_sub_one] at this
        rw [pow_succ]; linarith
    rcases h2 with h2 | h2
    · have : (2 : ℝ) ^ Nat.find hex < 2 ^ R := by linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    · rw [h2]
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · rw [h0, pow_zero] at hR; linarith
      · exact h0
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero]; linarith
    · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      push Not at this
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hk] at this ⊢
      simp only [Nat.succ_sub_one] at this
      rw [pow_succ]; linarith

/-- Probability weights on the dyadic atoms with mean `x` and second moments at most
`2|x_a|^{2/3}`. -/
private theorem fs_weights {δ : ℝ} {R : ℕ} (hδ : 0 < δ) (hR : 2 * δ ^ (-(1 / 3) : ℝ) ≤ 2 ^ R)
    {x : ι → ℝ} (hx1 : ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1) (hxδ : ∀ a, x a = 0 ∨ δ ≤ |x a|) :
    ∃ p : fixed_Lab R ι → ℝ, (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧
      (∀ W : ι → ℂ, ∑ c, (p c : ℂ) * ∑ a, W a * (fixed_atom c a : ℂ) =
        ∑ a, W a * (x a : ℂ)) ∧
      ∀ W : ι → ℂ, ∑ c, p c * ‖∑ a, W a * (fixed_atom c a : ℂ)‖ ^ 2 ≤
        ∑ a, 2 * |x a| ^ (2 / 3 : ℝ) * ‖W a‖ ^ 2 := by
  have hle1 : ∀ a, |x a| ≤ 1 := fun a => by
    have h1 := (Finset.single_le_sum (f := fun a => |x a| ^ (4 / 3 : ℝ))
      (fun a _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ a)).trans hx1
    by_contra h
    push Not at h
    exact absurd h1 (not_le.2 (Real.one_lt_rpow h (by norm_num)))
  have hex : ∀ a, ∃ e : ℕ, x a ≠ 0 → e < R ∧ |x a| ^ (-(1 / 3) : ℝ) ≤ 2 ^ e ∧
      (2 : ℝ) ^ e ≤ 2 * |x a| ^ (-(1 / 3) : ℝ) := fun a => by
    by_cases h : x a = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := fs_dyad hδ hR ((hxδ a).resolve_left h) (hle1 a)
      exact ⟨e, fun _ => he⟩
  choose e he using hex
  let P : ι → ℝ := fun a => |x a| / 2 ^ e a
  have hP0 : ∀ a, 0 ≤ P a := fun a => by positivity
  have hP1 : ∀ a, P a ≤ |x a| ^ (4 / 3 : ℝ) := fun a => by
    by_cases h : x a = 0
    · simp only [P, h, abs_zero, zero_div]; exact Real.rpow_nonneg le_rfl _
    · have h0 : 0 < |x a| := abs_pos.2 h
      simp only [P]
      rw [div_le_iff₀ (by positivity)]
      calc |x a| = |x a| ^ (4 / 3 : ℝ) * |x a| ^ (-(1 / 3) : ℝ) := by
            rw [← Real.rpow_add h0]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (he a h).2.1 (Real.rpow_nonneg h0.le _)
  have hPs : ∑ a, P a ≤ 1 := (Finset.sum_le_sum fun a _ => hP1 a).trans hx1
  -- the label carrying the entry `a`
  let q : Bool × Fin R × ι → ℝ := fun c =>
    if x c.2.2 ≠ 0 ∧ (c.2.1 : ℕ) = e c.2.2 ∧ c.1 = decide (0 ≤ x c.2.2) then P c.2.2 else 0
  have hq0 : ∀ c, 0 ≤ q c := fun c => by
    simp only [q]; split_ifs
    · exact hP0 _
    · exact le_rfl
  have hqsum : ∀ (Φ : Bool × Fin R × ι → ℂ), ∑ c, (q c : ℂ) * Φ c =
      ∑ a, if h : x a ≠ 0 then (P a : ℂ) * Φ (decide (0 ≤ x a), ⟨e a, (he a h).1⟩, a) else 0 := by
    intro Φ
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : x a ≠ 0
    · rw [dite_eq_left h, Finset.sum_eq_single (⟨e a, (he a h).1⟩ : Fin R),
        Finset.sum_eq_single (decide (0 ≤ x a))]
      · simp [q, h]
      · intro s _ hs
        simp [q, hs]
      · simp
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => ?_
        have : (r : ℕ) ≠ e a := fun h' => hr (Fin.ext h')
        simp [q, this]
      · simp
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      simp [q, h]
  have hqone : ∑ c, q c = ∑ a, P a := by
    have h1 := hqsum fun _ => 1
    have h2 : (∑ c, (q c : ℂ)) = ∑ a, (P a : ℂ) := by
      simp only [mul_one] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : x a = 0
      · simp [h, P]
      · simp [h]
    exact_mod_cast h2
  have hat : ∀ (W : ι → ℂ) (s : Bool) (r : Fin R) (a : ι),
      ∑ b, W b * (fixed_atom (some (s, r, a) : fixed_Lab R ι) b : ℂ) =
        W a * (((if s then 1 else -1) * 2 ^ (r : ℕ) : ℝ) : ℂ) := fun W s r a => by
    rw [Finset.sum_eq_single a]
    · simp [fixed_atom]
    · intro b _ hb; simp [fixed_atom, hb]
    · simp
  have hsign : ∀ a, |x a| * (if decide (0 ≤ x a) then 1 else -1) = x a := fun a => by
    by_cases h : 0 ≤ x a
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  refine ⟨fun c => c.elim (1 - ∑ a, P a) q, ?_, ?_, ?_, ?_⟩
  · rintro (_ | c)
    · simpa using hPs
    · exact hq0 c
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [hqone]; ring
  · intro W
    rw [Fintype.sum_option]
    simp only [Option.elim]
    have h1 := hqsum fun c => ∑ a, W a * (fixed_atom (some c : fixed_Lab R ι) a : ℂ)
    rw [h1]
    have h0 : ∑ a, W a * (fixed_atom (none : fixed_Lab R ι) a : ℂ) = 0 := by
      simp [fixed_atom]
    rw [h0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : x a = 0
    · simp [h]
    · rw [dite_eq_left h, hat]
      simp only [P]
      have h2 : (((2 : ℝ) ^ e a : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 : ℝ) ^ e a ≠ 0)
      have h3 : ((|x a| : ℝ) : ℂ) * (((if decide (0 ≤ x a) then 1 else -1 : ℝ)) : ℂ) =
          (x a : ℂ) := by
        exact_mod_cast hsign a
      rw [Complex.ofReal_div, Complex.ofReal_mul]
      field_simp
      linear_combination W a * h3
  · intro W
    rw [Fintype.sum_option]
    simp only [Option.elim]
    have h1 := hqsum fun c =>
      ((‖∑ a, W a * (fixed_atom (some c : fixed_Lab R ι) a : ℂ)‖ ^ 2 : ℝ) : ℂ)
    have h0 : ∑ a, W a * (fixed_atom (none : fixed_Lab R ι) a : ℂ) = 0 := by
      simp [fixed_atom]
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    have h2 : ∑ c, q c * ‖∑ a, W a * (fixed_atom (some c : fixed_Lab R ι) a : ℂ)‖ ^ 2 =
        ∑ a, if x a ≠ 0 then P a * (‖W a‖ ^ 2 * (2 ^ e a) ^ 2) else 0 := by
      have h3 : ((∑ c, q c * ‖∑ a, W a * (fixed_atom (some c : fixed_Lab R ι) a : ℂ)‖ ^ 2
          : ℝ) : ℂ) =
            ((∑ a, if x a ≠ 0 then P a * (‖W a‖ ^ 2 * (2 ^ e a) ^ 2) else 0 : ℝ) : ℂ) := by
        push_cast
        push_cast at h1
        rw [h1]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : x a = 0
        · simp [h]
        · rw [dite_eq_left h, ite_eq_left h, hat]
          have : ‖(((if decide (0 ≤ x a) then 1 else -1) * 2 ^ e a : ℝ) : ℂ)‖ = 2 ^ e a := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity :
              (0 : ℝ) < 2 ^ e a)]
            by_cases h0 : 0 ≤ x a <;> simp [h0]
          rw [norm_mul, this]
          push_cast
          ring
      exact_mod_cast h3
    rw [h2]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : x a = 0
    · rw [ite_eq_right (by simpa using h)]; positivity
    · rw [ite_eq_left h]
      have h0 : 0 < |x a| := abs_pos.2 h
      have h3 : P a * (2 ^ e a) ^ 2 ≤ 2 * |x a| ^ (2 / 3 : ℝ) := by
        calc P a * (2 ^ e a) ^ 2 = |x a| * 2 ^ e a := by simp only [P]; field_simp
          _ ≤ |x a| * (2 * |x a| ^ (-(1 / 3) : ℝ)) :=
              mul_le_mul_of_nonneg_left (he a h).2.2 h0.le
          _ = 2 * (|x a| ^ (1 : ℝ) * |x a| ^ (-(1 / 3) : ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add h0]; norm_num
      calc P a * (‖W a‖ ^ 2 * (2 ^ e a) ^ 2) = P a * (2 ^ e a) ^ 2 * ‖W a‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- Sampling of a vector with `Σ|x|^{4/3} ≤ 1` and entries `0` or at least `δ` by averages of
dyadic atoms: finitely many weighted quadratic errors are bounded together by their means. -/
theorem fixed_sample {κ : Type*} [Fintype κ] {δ : ℝ} {R m : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hR : 2 * δ ^ (-(1 / 3) : ℝ) ≤ 2 ^ R) {x : ι → ℝ} (hx1 : ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1)
    (hxδ : ∀ a, x a = 0 ∨ δ ≤ |x a|) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (W : κ → ι → ℂ)
    (t : κ → ℂ) : ∃ c : Fin m → fixed_Lab R ι,
    ∑ k, w k * ‖(∑ a, W k a * (fixed_avg c a : ℂ)) - t k‖ ^ 2 ≤
      ∑ k, w k * (‖(∑ a, W k a * (x a : ℂ)) - t k‖ ^ 2 +
        (m : ℝ)⁻¹ * ∑ a, 2 * |x a| ^ (2 / 3 : ℝ) * ‖W k a‖ ^ 2) := by
  obtain ⟨p, hp0, hp1, hmean, hvar⟩ := fs_weights hδ hR hx1 hxδ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨c, hc⟩ := fixed_greedy hp0 hp1 hw
    (fun c k => ∑ a, W k a * (fixed_atom c a : ℂ)) m (fun k => -((m : ℂ) * t k))
  refine ⟨c, ?_⟩
  have e1 : ∀ k, ‖(∑ a, W k a * (fixed_avg c a : ℂ)) - t k‖ ^ 2 =
      (m : ℝ)⁻¹ ^ 2 * ‖-((m : ℂ) * t k) + ∑ i, ∑ a, W k a * (fixed_atom (c i) a : ℂ)‖ ^ 2 :=
    fun k => by
      have : (∑ a, W k a * (fixed_avg c a : ℂ)) - t k = ((m : ℝ)⁻¹ : ℂ) *
          (-((m : ℂ) * t k) + ∑ i, ∑ a, W k a * (fixed_atom (c i) a : ℂ)) := by
        rw [Finset.sum_comm]
        simp only [fixed_avg, ← Finset.mul_sum]
        push_cast
        simp only [mul_left_comm _ ((m : ℂ)⁻¹) _, ← Finset.mul_sum]
        field_simp
        ring
      rw [this, norm_mul, mul_pow]
      simp
  have e2 : ∀ k, ‖-((m : ℂ) * t k) + (m : ℂ) *
      ∑ c, (p c : ℂ) * ∑ a, W k a * (fixed_atom c a : ℂ)‖ ^ 2 =
        (m : ℝ) ^ 2 * ‖(∑ a, W k a * (x a : ℂ)) - t k‖ ^ 2 := fun k => by
    rw [hmean, show -((m : ℂ) * t k) + (m : ℂ) * ∑ a, W k a * (x a : ℂ) =
      (m : ℂ) * ((∑ a, W k a * (x a : ℂ)) - t k) by ring, norm_mul, mul_pow]
    simp
  have e3 : ∑ c, p c * ∑ k, w k * ‖∑ a, W k a * (fixed_atom c a : ℂ)‖ ^ 2 ≤
      ∑ k, w k * ∑ a, 2 * |x a| ^ (2 / 3 : ℝ) * ‖W k a‖ ^ 2 := by
    calc _ = ∑ k, w k * ∑ c, p c * ‖∑ a, W k a * (fixed_atom c a : ℂ)‖ ^ 2 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hvar (W k)) (hw k)
  simp only [e2] at hc
  simp only [e1]
  calc ∑ k, w k * ((m : ℝ)⁻¹ ^ 2 *
        ‖-((m : ℂ) * t k) + ∑ i, ∑ a, W k a * (fixed_atom (c i) a : ℂ)‖ ^ 2) =
        (m : ℝ)⁻¹ ^ 2 * ∑ k, w k *
          ‖-((m : ℂ) * t k) + ∑ i, ∑ a, W k a * (fixed_atom (c i) a : ℂ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (m : ℝ)⁻¹ ^ 2 * ((∑ k, w k * ((m : ℝ) ^ 2 * ‖(∑ a, W k a * (x a : ℂ)) - t k‖ ^ 2)) +
          m * ∑ k, w k * ∑ a, 2 * |x a| ^ (2 / 3 : ℝ) * ‖W k a‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hc.trans ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left e3 hm'.le
        linarith
    _ = _ := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp

end Atoms

section Detect

variable {ι : Type*} [Fintype ι]

/-- The number of atoms in the averages of the tests. -/
def fixed_m (Θ β T : ℝ) : ℕ := ⌈1 / (Θ ^ 150 * (β * T ^ 2))⌉₊

/-- The truncation level `(Tβ/Θ^{20})^{3/2}` of the test vectors. -/
def fixed_δ (Θ β T : ℝ) : ℝ := (T * β / Θ ^ 20) ^ (3 / 2 : ℝ)

/-- The second moments `2|x_a|^{2/3}` of the dyadic atoms. -/
def fixed_g (x : ι → ℝ) (a : ι) : ℝ := 2 * |x a| ^ (2 / 3 : ℝ)

private theorem fs_g_sq {x : ι → ℝ} (hx : ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1) :
    ∑ a, fixed_g x a ^ 2 ≤ 2 ^ 2 := by
  have : ∀ a, fixed_g x a ^ 2 = 4 * |x a| ^ (4 / 3 : ℝ) := fun a => by
    rw [fixed_g, mul_pow, ← Real.rpow_natCast (|x a| ^ (2 / 3 : ℝ)), 
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  simp only [this, ← Finset.mul_sum]
  linarith

omit [Fintype ι] in
private theorem fs_g_nonneg (x : ι → ℝ) (a : ι) : 0 ≤ fixed_g x a :=
  mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg _) _)

/-- The truncation of a unit vector at the level `δ` with `δ^{2/3} = ε`. -/
private theorem fs_trunc {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ}
    (hx : ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1) :
    ∃ x' : ι → ℝ, ∑ a, |x' a| ^ (4 / 3 : ℝ) ≤ 1 ∧
      (∀ a, x' a = 0 ∨ ε ^ (3 / 2 : ℝ) ≤ |x' a|) ∧ ∑ a, (x a - x' a) ^ 2 ≤ ε ∧
      ∑ a, fixed_g x' a ≤ 2 / ε := by
  classical
  have hδ : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hδ2 : (ε ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = ε := by
    rw [← Real.rpow_mul hε.le]; norm_num
  have h0 : ∀ a, 0 ≤ |x a| ^ (4 / 3 : ℝ) := fun a => Real.rpow_nonneg (abs_nonneg _) _
  have hle : ∀ a, |if ε ^ (3 / 2 : ℝ) ≤ |x a| then x a else 0| ^ (4 / 3 : ℝ) ≤
      |x a| ^ (4 / 3 : ℝ) := fun a => by
    split_ifs
    · exact le_rfl
    · rw [abs_zero, Real.zero_rpow (by norm_num)]; exact h0 a
  refine ⟨fun a => if ε ^ (3 / 2 : ℝ) ≤ |x a| then x a else 0,
    (Finset.sum_le_sum fun a _ => hle a).trans hx, fun a => ?_, ?_, ?_⟩
  · by_cases h : ε ^ (3 / 2 : ℝ) ≤ |x a|
    · right; simp [h]
    · left; simp [h]
  · calc ∑ a, (x a - if ε ^ (3 / 2 : ℝ) ≤ |x a| then x a else 0) ^ 2 ≤
          ∑ a, ε * |x a| ^ (4 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases h : ε ^ (3 / 2 : ℝ) ≤ |x a|
          · simp only [h, ite_true, sub_self]
            rw [zero_pow two_ne_zero]; exact mul_nonneg hε.le (h0 a)
          · simp only [h, ite_false, sub_zero]
            have h1 : |x a| ^ (2 / 3 : ℝ) ≤ ε := by
              rw [← hδ2]
              exact Real.rpow_le_rpow (abs_nonneg _) (not_le.1 h).le (by norm_num)
            calc x a ^ 2 = |x a| ^ (2 / 3 : ℝ) * |x a| ^ (4 / 3 : ℝ) := by
                  rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), ← sq_abs]
                  norm_num [Real.rpow_two]
              _ ≤ _ := mul_le_mul_of_nonneg_right h1 (h0 a)
      _ ≤ ε := by rw [← Finset.mul_sum]; nlinarith
  · calc ∑ a, fixed_g (fun a => if ε ^ (3 / 2 : ℝ) ≤ |x a| then x a else 0) a ≤
          ∑ a, 2 / ε * |x a| ^ (4 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases h : ε ^ (3 / 2 : ℝ) ≤ |x a|
          · simp only [fixed_g, h, ite_true]
            have h1 : ε ≤ |x a| ^ (2 / 3 : ℝ) := by
              conv_lhs => rw [← hδ2]
              exact Real.rpow_le_rpow hδ.le h (by norm_num)
            have h2 : |x a| ^ (4 / 3 : ℝ) = |x a| ^ (2 / 3 : ℝ) * |x a| ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add' (abs_nonneg _) (by norm_num)]; norm_num
            rw [h2, div_mul_eq_mul_div, le_div_iff₀ hε]
            have h3 : 0 ≤ |x a| ^ (2 / 3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
            nlinarith
          · simp only [fixed_g, h, ite_false, abs_zero]
            rw [Real.zero_rpow (by norm_num), mul_zero]
            exact mul_nonneg (by positivity) (h0 a)
      _ ≤ 2 / ε := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (by positivity) hx

variable [DecidableEq ι]

omit [DecidableEq ι] in
private theorem fs_ofReal_mulVec (M : Matrix ι ι ℝ) (x : ι → ℝ) (a : ι) :
    ∑ b, (M a b : ℂ) * (x b : ℂ) = (((M *ᵥ x) a : ℝ) : ℂ) := by
  simp [mulVec, dotProduct]

set_option maxHeartbeats 1000000 in
-- two sampling steps with three weighted families of quadratic errors in one statement
/-- Detection of a large mixed norm by averages of few dyadic atoms with a small bracket: `M` is
the tested real matrix, `G_s` the resolvents along the stage with step weights `Δ_s`. -/
theorem fixed_detect {S : Type*} [Fintype S] {Θ β T : ℝ} (hΘ : 4 ≤ Θ) (hβ : 0 < β)
    (hT : 0 < T) (hs : Θ ^ 1000 * (β * T ^ 2) ≤ 1) {R : ℕ}
    (hR : 2 * fixed_δ Θ β T ^ (-(1 / 3) : ℝ) ≤ 2 ^ R) {M : Matrix ι ι ℝ} (hM : Mᵀ = M)
    (m1 : ∀ x : ι → ℝ, ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1 → ∑ a, (M *ᵥ x) a ^ 4 ≤ (Θ * T) ^ 4)
    (m2 : ∀ x : ι → ℝ, ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1 → ∑ a, (M *ᵥ x) a ^ 2 ≤ Θ * T / β)
    (m3 : ∀ a, ∑ b, M a b ^ 2 ≤ Θ / β) {Δ : S → ℝ} (hΔ0 : ∀ s, 0 ≤ Δ s) (hΔ : ∑ s, Δ s ≤ Θ)
    {G : S → Matrix ι ι ℂ}
    (g1 : ∀ s, ∀ x : ι → ℝ, ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1 →
      ∑ z, ‖∑ a, G s z a * (x a : ℂ)‖ ^ 4 ≤ (Θ * T) ^ 4)
    (g2 : ∀ s, ∀ g : ι → ℝ, (∀ a, 0 ≤ g a) → ∑ a, g a ^ 2 ≤ 4 → ∑ a, g a ≤ Θ ^ 30 / (T * β) →
      ∑ z, (∑ a, ‖G s z a‖ ^ 2 * g a) ^ 2 ≤ (1 / (Θ ^ 200 * β)) ^ 2)
    {x y : ι → ℝ} (hx : ∑ a, |x a| ^ (4 / 3 : ℝ) ≤ 1) (hy : ∑ a, |y a| ^ (4 / 3 : ℝ) ≤ 1)
    (hxy : T / 64 ≤ |x ⬝ᵥ (M *ᵥ y)|) :
    ∃ c c' : Fin (fixed_m Θ β T) → fixed_Lab R ι,
      T / 128 ≤ |fixed_avg c ⬝ᵥ (M *ᵥ fixed_avg c')| ∧
      ∑ s, Δ s * (β * ∑ z, ‖∑ a, G s z a * (fixed_avg c a : ℂ)‖ ^ 2 *
        ‖∑ a, G s z a * (fixed_avg c' a : ℂ)‖ ^ 2) ≤ Θ ^ 10 * (β * T ^ 4) := by
  have hΘ0 : 0 < Θ := by linarith
  have hΘ1 : 1 ≤ Θ := by linarith
  set B := β * T ^ 2 with hB
  have hB0 : 0 < B := by positivity
  set ε := T * β / Θ ^ 20 with hε
  have hε0 : 0 < ε := by positivity
  have hδ : 0 < fixed_δ Θ β T := Real.rpow_pos_of_pos hε0 _
  set m := fixed_m Θ β T with hm
  have hm0 : 0 < m := Nat.ceil_pos.2 (by positivity)
  set u := (m : ℝ)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ Θ ^ 150 * B := by
    rw [hu, inv_le_comm₀ (by exact_mod_cast hm0) (by positivity), ← one_div]
    exact Nat.le_ceil _
  have hpow : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j h => pow_le_pow_right₀ hΘ1 h
  have hu2 : Θ ^ 800 * u ≤ 1 := by
    calc Θ ^ 800 * u ≤ Θ ^ 800 * (Θ ^ 150 * B) := by gcongr
      _ = Θ ^ 950 * B := by ring
      _ ≤ Θ ^ 1000 * B := mul_le_mul_of_nonneg_right (hpow _ _ (by norm_num)) hB0.le
      _ ≤ 1 := hs
  obtain ⟨x', hx1, hxδ, hxr, hxg⟩ := fs_trunc hε0 hx
  obtain ⟨y', hy1, hyδ, hyr, hyg⟩ := fs_trunc hε0 hy
  -- the symmetric form
  have hsym : ∀ p q : ι → ℝ, p ⬝ᵥ (M *ᵥ q) = q ⬝ᵥ (M *ᵥ p) := fun p q => by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  -- the truncation error
  have htr : ∀ r q : ι → ℝ, ∑ a, r a ^ 2 ≤ ε → ∑ a, |q a| ^ (4 / 3 : ℝ) ≤ 1 →
      |r ⬝ᵥ (M *ᵥ q)| ≤ T / 512 := fun r q hr hq => by
    have h1 := fixed_cs2 Finset.univ (fun a => |r a|) (fun a => |(M *ᵥ q) a|)
      (Real.sqrt_nonneg ε) (Real.sqrt_nonneg (Θ * T / β))
      (by simpa only [sq_abs, Real.sq_sqrt hε0.le] using hr)
      (by simpa only [sq_abs, Real.sq_sqrt (by positivity : 0 ≤ Θ * T / β)] using m2 q hq)
    have h2 : |r ⬝ᵥ (M *ᵥ q)| ≤ Real.sqrt ε * Real.sqrt (Θ * T / β) := by
      refine le_trans ?_ h1
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun a _ => abs_mul _ _
    refine h2.trans ?_
    rw [← Real.sqrt_mul hε0.le]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hε]
    have h3 : (512 : ℝ) ^ 2 ≤ Θ ^ 19 := by
      calc (512 : ℝ) ^ 2 ≤ 4 ^ 19 := by norm_num
        _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
    calc T * β / Θ ^ 20 * (Θ * T / β) = T ^ 2 / Θ ^ 19 := by field_simp
      _ ≤ T ^ 2 / 512 ^ 2 := by gcongr
      _ = _ := by ring
  have hbase : T / 64 - T / 256 ≤ |x' ⬝ᵥ (M *ᵥ y')| := by
    have e : x ⬝ᵥ (M *ᵥ y) = x' ⬝ᵥ (M *ᵥ y') + (fun a => x a - x' a) ⬝ᵥ (M *ᵥ y) +
        (fun a => y a - y' a) ⬝ᵥ (M *ᵥ x') := by
      have h1 : (fun a => x a - x' a) = x - x' := rfl
      have h2 : (fun a => y a - y' a) = y - y' := rfl
      rw [h1, h2, sub_dotProduct, hsym (y - y') x', mulVec_sub, dotProduct_sub]; ring
    have h1 := htr _ y hxr hy
    have h2 := htr _ x' hyr hx1
    rw [e] at hxy
    have h3 := abs_add_le (x' ⬝ᵥ (M *ᵥ y') + (fun a => x a - x' a) ⬝ᵥ (M *ᵥ y))
      ((fun a => y a - y' a) ⬝ᵥ (M *ᵥ x'))
    have h4 := abs_add_le (x' ⬝ᵥ (M *ᵥ y')) ((fun a => x a - x' a) ⬝ᵥ (M *ᵥ y))
    linarith
  set gx := fixed_g x' with hgx
  set gy := fixed_g y' with hgy
  have hgx0 : ∀ a, 0 ≤ gx a := fs_g_nonneg x'
  have hgy0 : ∀ a, 0 ≤ gy a := fs_g_nonneg y'
  have hgx2 : ∑ a, gx a ^ 2 ≤ 2 ^ 2 := fs_g_sq hx1
  have hgy2 : ∑ a, gy a ^ 2 ≤ 2 ^ 2 := fs_g_sq hy1
  have hg1 : 2 / ε ≤ Θ ^ 30 / (T * β) := by
    rw [hε, div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc 2 * Θ ^ 20 ≤ Θ ^ 10 * Θ ^ 20 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_trans (by linarith) (le_self_pow₀ hΘ1 (by norm_num))
      _ = Θ ^ 30 := by ring
  -- weights against fourth powers
  have hw4 : ∀ (g v : ι → ℝ), (∑ a, g a ^ 2 ≤ 2 ^ 2) → (∑ a, v a ^ 4 ≤ (Θ * T) ^ 4) →
      ∑ a, g a * v a ^ 2 ≤ 2 * (Θ * T) ^ 2 := fun g v hg hv =>
    fixed_cs2 Finset.univ g (fun a => v a ^ 2) (by norm_num) (by positivity) hg
      (by simpa only [← pow_mul] using hv)
  -- the averaged squares of `G`
  let q : (ι → ℝ) → (ι → ℝ) → S → ι → ℝ := fun x' g s z =>
    ‖∑ a, G s z a * (x' a : ℂ)‖ ^ 2 + u * ∑ a, g a * ‖G s z a‖ ^ 2
  have hq0 : ∀ x' g, (∀ a, 0 ≤ g a) → ∀ s z, 0 ≤ q x' g s z := fun x' g hg s z =>
    add_nonneg (sq_nonneg _) (mul_nonneg hu0.le (Finset.sum_nonneg fun a _ =>
      mul_nonneg (hg a) (sq_nonneg _)))
  have hq2 : ∀ (x' g : ι → ℝ), ∑ a, |x' a| ^ (4 / 3 : ℝ) ≤ 1 → (∀ a, 0 ≤ g a) →
      ∑ a, g a ^ 2 ≤ 2 ^ 2 → ∑ a, g a ≤ 2 / ε → ∀ s,
      ∑ z, q x' g s z ^ 2 ≤ (2 * (Θ * T) ^ 2) ^ 2 := fun x' g hx' hg hg2 hgs s => by
    have h1 := g1 s x' hx'
    have h2 := g2 s g hg (hg2.trans (by norm_num)) (hgs.trans hg1)
    have h3 : (u * (1 / (Θ ^ 200 * β))) ^ 2 ≤ ((Θ * T) ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      calc u ≤ Θ ^ 150 * B := hu1
        _ ≤ Θ ^ 202 * B := mul_le_mul_of_nonneg_right (hpow _ _ (by norm_num)) hB0.le
        _ = (Θ * T) ^ 2 * (Θ ^ 200 * β) := by rw [hB]; ring
    calc ∑ z, q x' g s z ^ 2 ≤ ∑ z, (2 * ‖∑ a, G s z a * (x' a : ℂ)‖ ^ 4 +
          2 * (u ^ 2 * (∑ a, ‖G s z a‖ ^ 2 * g a) ^ 2)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          simp only [q, mul_comm (g _)]
          set α := ‖∑ a, G s z a * (x' a : ℂ)‖ ^ 2
          set γ := ∑ a, ‖G s z a‖ ^ 2 * g a
          have : ‖∑ a, G s z a * (x' a : ℂ)‖ ^ 4 = α ^ 2 := by simp only [α]; ring
          rw [this]
          nlinarith [sq_nonneg (α - u * γ)]
      _ = 2 * (∑ z, ‖∑ a, G s z a * (x' a : ℂ)‖ ^ 4) +
          2 * (u ^ 2 * ∑ z, (∑ a, ‖G s z a‖ ^ 2 * g a) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (Θ * T) ^ 4 + 2 * (u ^ 2 * (1 / (Θ ^ 200 * β)) ^ 2) := by gcongr
      _ ≤ 2 * (Θ * T) ^ 4 + 2 * ((Θ * T) ^ 2) ^ 2 := by rw [← mul_pow]; gcongr
      _ = _ := by ring
  have hqq : ∑ s, Δ s * ∑ z, q y' gy s z * q x' gx s z ≤ 4 * Θ ^ 5 * T ^ 4 := by
    calc ∑ s, Δ s * ∑ z, q y' gy s z * q x' gx s z ≤
          ∑ s, Δ s * ((2 * (Θ * T) ^ 2) * (2 * (Θ * T) ^ 2)) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hΔ0 s)
          exact fixed_cs2 _ _ _ (by positivity) (by positivity)
            (hq2 y' gy hy1 hgy0 hgy2 hyg s) (hq2 x' gx hx1 hgx0 hgx2 hxg s)
      _ = (∑ s, Δ s) * (4 * Θ ^ 4 * T ^ 4) := by rw [← Finset.sum_mul]; ring
      _ ≤ Θ * (4 * Θ ^ 4 * T ^ 4) := mul_le_mul_of_nonneg_right hΔ (by positivity)
      _ = _ := by ring
  -- first sampling
  have hM2 : ∑ a, gy a * ∑ b, gx b * M a b ^ 2 ≤ 4 * (Θ / β) := by
    have hrow' : ∀ b, ∑ a, M a b ^ 2 ≤ Θ / β := fun b => by
      have : ∀ a, M a b = M b a := fun a => congrFun (congrFun hM b) a
      simpa only [this] using m3 b
    calc ∑ a, gy a * ∑ b, gx b * M a b ^ 2 ≤
          ∑ a, ∑ b, (gy a ^ 2 / 2 * M a b ^ 2 + gx b ^ 2 / 2 * M a b ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          nlinarith [mul_nonneg (sq_nonneg (gy a - gx b)) (sq_nonneg (M a b))]
      _ = (∑ a, gy a ^ 2 / 2 * (∑ b, M a b ^ 2)) + ∑ b, gx b ^ 2 / 2 * ∑ a, M a b ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
      _ ≤ (∑ a, gy a ^ 2 / 2 * (Θ / β)) + ∑ b, gx b ^ 2 / 2 * (Θ / β) := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (m3 a) (by positivity)
          · exact Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (hrow' b) (by positivity)
      _ = ((∑ a, gy a ^ 2) + ∑ b, gx b ^ 2) / 2 * (Θ / β) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let w₁ : Unit ⊕ (ι ⊕ (S × ι)) → ℝ := Sum.elim (fun _ => Θ ^ 20 / T ^ 2)
    (Sum.elim (fun a => gy a * (1 / (Θ ^ 160 * T ^ 2)))
      fun p => Δ p.1 * q y' gy p.1 p.2 * (1 / (4 * Θ ^ 5 * T ^ 4)))
  let W₁ : Unit ⊕ (ι ⊕ (S × ι)) → ι → ℂ := Sum.elim (fun _ a => (((M *ᵥ y') a : ℝ) : ℂ))
    (Sum.elim (fun a b => (M a b : ℂ)) fun p a => G p.1 p.2 a)
  let t₁ : Unit ⊕ (ι ⊕ (S × ι)) → ℂ := Sum.elim (fun _ => ((x' ⬝ᵥ (M *ᵥ y') : ℝ) : ℂ))
    (Sum.elim (fun _ => 0) fun _ => 0)
  have hw₁ : ∀ k, 0 ≤ w₁ k := by
    rintro (_ | a | p)
    · simp only [w₁, Sum.elim_inl]; positivity
    · exact mul_nonneg (hgy0 a) (by positivity)
    · exact mul_nonneg (mul_nonneg (hΔ0 _) (hq0 y' gy hgy0 _ _)) (by positivity)
  obtain ⟨c, hc⟩ := fixed_sample (m := m) hm0 hδ hR hx1 hxδ hw₁ W₁ t₁
  set X := fixed_avg c with hX
  have hdotC : ∀ (r v : ι → ℝ), ∑ a, ((v a : ℝ) : ℂ) * (r a : ℂ) = ((r ⬝ᵥ v : ℝ) : ℂ) :=
    fun r v => by
      simp only [dotProduct]; push_cast
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hrhs1 : ∑ k, w₁ k * (‖(∑ a, W₁ k a * (x' a : ℂ)) - t₁ k‖ ^ 2 +
      u * ∑ a, 2 * |x' a| ^ (2 / 3 : ℝ) * ‖W₁ k a‖ ^ 2) ≤ 3 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have p1 : ∑ k : Unit, w₁ (Sum.inl k) * (‖(∑ a, W₁ (Sum.inl k) a * (x' a : ℂ)) -
        t₁ (Sum.inl k)‖ ^ 2 + u * ∑ a, 2 * |x' a| ^ (2 / 3 : ℝ) * ‖W₁ (Sum.inl k) a‖ ^ 2) ≤ 1 := by
      simp only [w₁, W₁, t₁, Sum.elim_inl, hdotC, sub_self, norm_zero, Finset.univ_unique,
        Finset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h1 := hw4 gx (M *ᵥ y') hgx2 (m1 y' hy1)
      calc Θ ^ 20 / T ^ 2 * (0 ^ 2 + u * ∑ a, gx a * (M *ᵥ y') a ^ 2) ≤
            Θ ^ 20 / T ^ 2 * (0 ^ 2 + u * (2 * (Θ * T) ^ 2)) := by gcongr
        _ = 2 * Θ ^ 22 * u := by field_simp; ring
        _ ≤ Θ ^ 800 * u := by
            refine mul_le_mul_of_nonneg_right ?_ hu0.le
            calc 2 * Θ ^ 22 ≤ Θ * Θ ^ 22 := by gcongr; linarith
              _ = Θ ^ 23 := by ring
              _ ≤ Θ ^ 800 := hpow _ _ (by norm_num)
        _ ≤ 1 := hu2
    have p2 : ∑ k : ι, w₁ (Sum.inr (Sum.inl k)) * (‖(∑ a, W₁ (Sum.inr (Sum.inl k)) a * (x' a : ℂ)) -
        t₁ (Sum.inr (Sum.inl k))‖ ^ 2 +
          u * ∑ a, 2 * |x' a| ^ (2 / 3 : ℝ) * ‖W₁ (Sum.inr (Sum.inl k)) a‖ ^ 2) ≤ 1 := by
      simp only [w₁, W₁, t₁, Sum.elim_inl, Sum.elim_inr, sub_zero, fs_ofReal_mulVec,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h1 := hw4 gy (M *ᵥ x') hgy2 (m1 x' hx1)
      calc ∑ a, gy a * (1 / (Θ ^ 160 * T ^ 2)) * ((M *ᵥ x') a ^ 2 + u * ∑ b, gx b * M a b ^ 2) =
            1 / (Θ ^ 160 * T ^ 2) * ((∑ a, gy a * (M *ᵥ x') a ^ 2) +
              u * ∑ a, gy a * ∑ b, gx b * M a b ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 1 / (Θ ^ 160 * T ^ 2) * (2 * (Θ * T) ^ 2 + Θ ^ 150 * B * (4 * (Θ / β))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul hu1 hM2 ?_ ?_))
              (by positivity)
            · exact Finset.sum_nonneg fun a _ => mul_nonneg (hgy0 a) (Finset.sum_nonneg fun b _ =>
                mul_nonneg (hgx0 b) (sq_nonneg _))
            · positivity
        _ = (2 * Θ ^ 2 + 4 * Θ ^ 151) / Θ ^ 160 := by rw [hB]; field_simp
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h5 := hpow 2 151 (by norm_num)
            have h6 : (4 : ℝ) ^ 9 ≤ Θ ^ 9 := pow_le_pow_left₀ (by norm_num) hΘ 9
            have h7 : Θ ^ 160 = Θ ^ 9 * Θ ^ 151 := by ring
            rw [h7]
            have h8 : 0 < Θ ^ 151 := by positivity
            nlinarith
    have p3 : ∑ k : S × ι, w₁ (Sum.inr (Sum.inr k)) *
        (‖(∑ a, W₁ (Sum.inr (Sum.inr k)) a * (x' a : ℂ)) - t₁ (Sum.inr (Sum.inr k))‖ ^ 2 +
          u * ∑ a, 2 * |x' a| ^ (2 / 3 : ℝ) * ‖W₁ (Sum.inr (Sum.inr k)) a‖ ^ 2) ≤ 1 := by
      simp only [w₁, W₁, t₁, Sum.elim_inr, sub_zero]
      rw [Fintype.sum_prod_type]
      calc _ = 1 / (4 * Θ ^ 5 * T ^ 4) * ∑ s, Δ s * ∑ z, q y' gy s z * q x' gx s z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            change Δ s * q y' gy s z * (1 / (4 * Θ ^ 5 * T ^ 4)) *
              q x' gx s z = _
            ring
        _ ≤ 1 / (4 * Θ ^ 5 * T ^ 4) * (4 * Θ ^ 5 * T ^ 4) :=
            mul_le_mul_of_nonneg_left hqq (by positivity)
        _ = 1 := by field_simp
    linarith
  have hc' := hc.trans hrhs1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc'
  have n1 : 0 ≤ ∑ k : Unit, w₁ (Sum.inl k) * ‖(∑ a, W₁ (Sum.inl k) a * (X a : ℂ)) -
      t₁ (Sum.inl k)‖ ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hw₁ _) (sq_nonneg _)
  have n2 : 0 ≤ ∑ k : ι, w₁ (Sum.inr (Sum.inl k)) * ‖(∑ a, W₁ (Sum.inr (Sum.inl k)) a * (X a : ℂ)) -
      t₁ (Sum.inr (Sum.inl k))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw₁ _) (sq_nonneg _)
  have n3 : 0 ≤ ∑ k : S × ι, w₁ (Sum.inr (Sum.inr k)) *
      ‖(∑ a, W₁ (Sum.inr (Sum.inr k)) a * (X a : ℂ)) - t₁ (Sum.inr (Sum.inr k))‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw₁ _) (sq_nonneg _)
  have c1 : Θ ^ 20 / T ^ 2 * (X ⬝ᵥ (M *ᵥ y') - x' ⬝ᵥ (M *ᵥ y')) ^ 2 ≤ 3 := by
    have h1 : ∑ k : Unit, w₁ (Sum.inl k) * ‖(∑ a, W₁ (Sum.inl k) a * (X a : ℂ)) -
        t₁ (Sum.inl k)‖ ^ 2 = Θ ^ 20 / T ^ 2 * (X ⬝ᵥ (M *ᵥ y') - x' ⬝ᵥ (M *ᵥ y')) ^ 2 := by
      simp only [w₁, W₁, t₁, Sum.elim_inl, hdotC, Finset.univ_unique, Finset.sum_singleton]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  have c2 : ∑ a, gy a * (M *ᵥ X) a ^ 2 ≤ 3 * (Θ ^ 160 * T ^ 2) := by
    have h1 : ∑ k : ι, w₁ (Sum.inr (Sum.inl k)) * ‖(∑ a, W₁ (Sum.inr (Sum.inl k)) a * (X a : ℂ)) -
        t₁ (Sum.inr (Sum.inl k))‖ ^ 2 =
          (∑ a, gy a * (M *ᵥ X) a ^ 2) / (Θ ^ 160 * T ^ 2) := by
      simp only [w₁, W₁, t₁, Sum.elim_inl, Sum.elim_inr, sub_zero, fs_ofReal_mulVec,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : (∑ a, gy a * (M *ᵥ X) a ^ 2) / (Θ ^ 160 * T ^ 2) ≤ 3 := by linarith
    rwa [div_le_iff₀ (by positivity)] at h2
  have c3 : ∑ s, Δ s * ∑ z, q y' gy s z * ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 ≤
      3 * (4 * Θ ^ 5 * T ^ 4) := by
    have h1 : ∑ k : S × ι, w₁ (Sum.inr (Sum.inr k)) *
        ‖(∑ a, W₁ (Sum.inr (Sum.inr k)) a * (X a : ℂ)) - t₁ (Sum.inr (Sum.inr k))‖ ^ 2 =
        (∑ s, Δ s * ∑ z, q y' gy s z * ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2) / (4 * Θ ^ 5 * T ^ 4) := by
      simp only [w₁, W₁, t₁, Sum.elim_inr, sub_zero, Finset.sum_div, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => by ring
    have h2 : (∑ s, Δ s * ∑ z, q y' gy s z * ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2) /
        (4 * Θ ^ 5 * T ^ 4) ≤ 3 := by linarith
    rwa [div_le_iff₀ (by positivity)] at h2
  -- second sampling
  let w₂ : Unit ⊕ (S × ι) → ℝ := Sum.elim (fun _ => Θ ^ 20 / T ^ 2)
    fun p => Δ p.1 * ‖∑ a, G p.1 p.2 a * (X a : ℂ)‖ ^ 2 * (1 / (12 * Θ ^ 5 * T ^ 4))
  let W₂ : Unit ⊕ (S × ι) → ι → ℂ := Sum.elim (fun _ a => (((M *ᵥ X) a : ℝ) : ℂ))
    fun p a => G p.1 p.2 a
  let t₂ : Unit ⊕ (S × ι) → ℂ := Sum.elim (fun _ => ((y' ⬝ᵥ (M *ᵥ X) : ℝ) : ℂ)) fun _ => 0
  have hw₂ : ∀ k, 0 ≤ w₂ k := by
    rintro (_ | p)
    · simp only [w₂, Sum.elim_inl]; positivity
    · exact mul_nonneg (mul_nonneg (hΔ0 _) (sq_nonneg _)) (by positivity)
  obtain ⟨c', hc2⟩ := fixed_sample (m := m) hm0 hδ hR hy1 hyδ hw₂ W₂ t₂
  set Y := fixed_avg c' with hY
  have hrhs2 : ∑ k, w₂ k * (‖(∑ a, W₂ k a * (y' a : ℂ)) - t₂ k‖ ^ 2 +
      u * ∑ a, 2 * |y' a| ^ (2 / 3 : ℝ) * ‖W₂ k a‖ ^ 2) ≤ 2 := by
    rw [Fintype.sum_sum_type]
    have p1 : ∑ k : Unit, w₂ (Sum.inl k) * (‖(∑ a, W₂ (Sum.inl k) a * (y' a : ℂ)) -
        t₂ (Sum.inl k)‖ ^ 2 + u * ∑ a, 2 * |y' a| ^ (2 / 3 : ℝ) * ‖W₂ (Sum.inl k) a‖ ^ 2) ≤ 1 := by
      simp only [w₂, W₂, t₂, Sum.elim_inl, hdotC, sub_self, norm_zero, Finset.univ_unique,
        Finset.sum_singleton, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc Θ ^ 20 / T ^ 2 * (0 ^ 2 + u * ∑ a, gy a * (M *ᵥ X) a ^ 2) ≤
            Θ ^ 20 / T ^ 2 * (0 ^ 2 + u * (3 * (Θ ^ 160 * T ^ 2))) := by gcongr
        _ = 3 * Θ ^ 180 * u := by field_simp; ring
        _ ≤ Θ ^ 800 * u := by
            refine mul_le_mul_of_nonneg_right ?_ hu0.le
            calc 3 * Θ ^ 180 ≤ Θ * Θ ^ 180 := by gcongr; linarith
              _ = Θ ^ 181 := by ring
              _ ≤ Θ ^ 800 := hpow _ _ (by norm_num)
        _ ≤ 1 := hu2
    have p3 : ∑ k : S × ι, w₂ (Sum.inr k) * (‖(∑ a, W₂ (Sum.inr k) a * (y' a : ℂ)) -
        t₂ (Sum.inr k)‖ ^ 2 + u * ∑ a, 2 * |y' a| ^ (2 / 3 : ℝ) * ‖W₂ (Sum.inr k) a‖ ^ 2) ≤ 1 := by
      simp only [w₂, W₂, t₂, Sum.elim_inr, sub_zero]
      rw [Fintype.sum_prod_type]
      calc _ = 1 / (12 * Θ ^ 5 * T ^ 4) *
            ∑ s, Δ s * ∑ z, q y' gy s z * ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            change Δ s * ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 * (1 / (12 * Θ ^ 5 * T ^ 4)) *
              q y' gy s z = _
            ring
        _ ≤ 1 / (12 * Θ ^ 5 * T ^ 4) * (3 * (4 * Θ ^ 5 * T ^ 4)) :=
            mul_le_mul_of_nonneg_left c3 (by positivity)
        _ = 1 := by field_simp; norm_num
    linarith
  have hc2' := hc2.trans hrhs2
  rw [Fintype.sum_sum_type] at hc2'
  have k1 : 0 ≤ ∑ k : Unit, w₂ (Sum.inl k) * ‖(∑ a, W₂ (Sum.inl k) a * (Y a : ℂ)) -
      t₂ (Sum.inl k)‖ ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hw₂ _) (sq_nonneg _)
  have k2 : 0 ≤ ∑ k : S × ι, w₂ (Sum.inr k) *
      ‖(∑ a, W₂ (Sum.inr k) a * (Y a : ℂ)) - t₂ (Sum.inr k)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw₂ _) (sq_nonneg _)
  have d1 : Θ ^ 20 / T ^ 2 * (Y ⬝ᵥ (M *ᵥ X) - y' ⬝ᵥ (M *ᵥ X)) ^ 2 ≤ 3 := by
    have h1 : ∑ k : Unit, w₂ (Sum.inl k) * ‖(∑ a, W₂ (Sum.inl k) a * (Y a : ℂ)) -
        t₂ (Sum.inl k)‖ ^ 2 = Θ ^ 20 / T ^ 2 * (Y ⬝ᵥ (M *ᵥ X) - y' ⬝ᵥ (M *ᵥ X)) ^ 2 := by
      simp only [w₂, W₂, t₂, Sum.elim_inl, hdotC, Finset.univ_unique, Finset.sum_singleton]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  have d3 : ∑ s, Δ s * ∑ z, ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 * ‖∑ a, G s z a * (Y a : ℂ)‖ ^ 2 ≤
      2 * (12 * Θ ^ 5 * T ^ 4) := by
    have h1 : ∑ k : S × ι, w₂ (Sum.inr k) *
        ‖(∑ a, W₂ (Sum.inr k) a * (Y a : ℂ)) - t₂ (Sum.inr k)‖ ^ 2 =
        (∑ s, Δ s * ∑ z, ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 * ‖∑ a, G s z a * (Y a : ℂ)‖ ^ 2) /
          (12 * Θ ^ 5 * T ^ 4) := by
      simp only [w₂, W₂, t₂, Sum.elim_inr, sub_zero, Finset.sum_div, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun z _ => by ring
    have h2 : (∑ s, Δ s * ∑ z, ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 *
        ‖∑ a, G s z a * (Y a : ℂ)‖ ^ 2) / (12 * Θ ^ 5 * T ^ 4) ≤ 2 := by linarith
    rwa [div_le_iff₀ (by positivity)] at h2
  -- the sampling errors
  have hsmall : ∀ r : ℝ, Θ ^ 20 / T ^ 2 * r ^ 2 ≤ 3 → |r| ≤ T / 512 := fun r hr => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hr
    have h1 : (4 : ℝ) ^ 20 ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) hΘ 20
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
    rw [div_pow, le_div_iff₀ (by norm_num)]
    nlinarith
  refine ⟨c, c', ?_, ?_⟩
  · have e1 := hsmall _ c1
    have e2 := hsmall _ d1
    rw [hsym Y X, hsym y' X] at e2
    have h1 := abs_sub_abs_le_abs_sub (x' ⬝ᵥ (M *ᵥ y')) (X ⬝ᵥ (M *ᵥ y'))
    have h2 := abs_sub_abs_le_abs_sub (X ⬝ᵥ (M *ᵥ y')) (X ⬝ᵥ (M *ᵥ Y))
    rw [abs_sub_comm] at h1 h2
    linarith
  · have h5 : (24 : ℝ) ≤ Θ ^ 5 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 5)
    calc ∑ s, Δ s * (β * ∑ z, ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 * ‖∑ a, G s z a * (Y a : ℂ)‖ ^ 2) =
          β * ∑ s, Δ s * ∑ z, ‖∑ a, G s z a * (X a : ℂ)‖ ^ 2 *
            ‖∑ a, G s z a * (Y a : ℂ)‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ β * (2 * (12 * Θ ^ 5 * T ^ 4)) := mul_le_mul_of_nonneg_left d3 hβ.le
      _ = 24 * (Θ ^ 5 * (β * T ^ 4)) := by ring
      _ ≤ Θ ^ 5 * (Θ ^ 5 * (β * T ^ 4)) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring

end Detect

end Anderson2D.Stage
