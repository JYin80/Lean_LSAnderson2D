module

public import Anderson2D.Return.PatchColumn
public import Anderson2D.Return.TransferSquares

/-!
# The cell bounds of a patch, §10.2.2–§10.2.3

The column bound (10.15), the cell bound (10.16) and the squares (10.17) for the patch of the
cell of `x` under the transfer hypotheses, with the bounds on `G^b` for the entire restored sum.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

variable {l : ℕ} [NeZero l]

section Derivations

/-- The entries of `∂^j A`: `(w_a − w_b)^j A_ab`. -/
private theorem tc_der_apply (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring


private theorem tc_der_zero (w : Site l → ℝ) (A : Matrix (Site l) (Site l) ℂ) :
    derIter w 0 A = A := rfl


private theorem tc_der_add (w : Site l → ℝ) (j : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w j (A + B) = derIter w j A + derIter w j B := by
  ext a b
  simp only [tc_der_apply, Matrix.add_apply]
  ring


private theorem tc_der_one (w : Site l → ℝ) (j : ℕ) (hj : 1 ≤ j) :
    derIter w j (1 : Matrix (Site l) (Site l) ℂ) = 0 := by
  ext a b
  rw [tc_der_apply, Matrix.zero_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp [zero_pow (by omega : j ≠ 0)]
  · simp


/-- The Leibniz rule `∂^q(AB) = ∑_p C(q,p) ∂^pA ∂^{q−p}B`. -/
private theorem tc_der_mul (w : Site l → ℝ) (q : ℕ) (A B : Matrix (Site l) (Site l) ℂ) :
    derIter w q (A * B) = ∑ p ∈ Finset.range (q + 1),
      ((q.choose p : ℕ) : ℂ) • (derIter w p A * derIter w (q - p) B) := by
  ext a c
  simp only [tc_der_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ((w a - w c : ℝ) : ℂ) = ((w a - w b : ℝ) : ℂ) + ((w b - w c : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring


end Derivations

section Chord

/-- `|sin(π n/l)|` for an integer `n` depends only on `n mod l`. -/
private theorem tc_abs_sin_shift (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp


/-- `|sin(π(a − b)/l)| = sin(π d/l)` with `d` the cyclic distance of `a, b`, and Jordan's
inequality `2d/l ≤ sin(π d/l) ≤ π d/l`. -/
private theorem tc_sin_cyc (a b : ZMod l) :
    |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
        Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * (cyclicDist a b : ℝ) / l ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤ Real.pi * (cyclicDist a b : ℝ) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hl' : (l : ℝ) ≠ 0 := hl.ne'
  set v := (a - b).val with hv
  set v' := (b - a).val with hv'
  -- the integer representative
  have hint : ((v : ℕ) : ℤ) = ((a.val : ℤ) - b.val) % l := by
    have e : (a - b : ZMod l) = (((a.val : ℤ) - b.val : ℤ) : ZMod l) := by
      push_cast
      simp
    rw [hv, e, ZMod.val_intCast]
  set k : ℤ := ((a.val : ℤ) - b.val) / l
  have hk : ((a.val : ℝ) - b.val) = v + l * k := by
    have h := Int.emod_add_mul_ediv ((a.val : ℤ) - b.val) l
    rw [← hint] at h
    have h' : (((a.val : ℤ) - b.val : ℤ) : ℝ) = (((v : ℤ) + l * k : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  have h1 : |Real.sin (Real.pi * ((a.val : ℝ) - b.val) / l)| =
      |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hk, show Real.pi * ((v : ℝ) + l * k) / l = Real.pi * v / l + k * Real.pi by
      field_simp, tc_abs_sin_shift]
  -- the two representatives
  have hvl : v < l := ZMod.val_lt _
  have hsum : v' = if a - b = 0 then 0 else l - v := by
    rw [hv', show b - a = -(a - b) by ring, ZMod.neg_val]
  have h2 : |Real.sin (Real.pi * (v' : ℝ) / l)| = |Real.sin (Real.pi * (v : ℝ) / l)| := by
    rw [hsum]
    split_ifs with h0
    · have : v = 0 := by rw [hv, h0, ZMod.val_zero]
      simp [this]
    · rw [Nat.cast_sub hvl.le, show Real.pi * ((l : ℝ) - v) / l = Real.pi - Real.pi * v / l by
        field_simp, Real.sin_pi_sub]
  have h2l : 2 * min v v' ≤ l := by
    rw [hsum]
    split_ifs <;> omega
  have hcyc : cyclicDist a b = min v v' := rfl
  have hc2 : 2 * (cyclicDist a b : ℝ) ≤ l := by
    rw [hcyc]
    exact_mod_cast h2l
  have hc0 : (0 : ℝ) ≤ cyclicDist a b := Nat.cast_nonneg _
  have harg0 : 0 ≤ Real.pi * (cyclicDist a b : ℝ) / l := by positivity
  have harg1 : Real.pi * (cyclicDist a b : ℝ) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, Real.sin_le harg0⟩
  · rw [h1, ← abs_of_nonneg hsin0, hcyc]
    rcases le_total v v' with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, h2]
  · have := Real.mul_le_sin harg0 harg1
    have e : 2 / Real.pi * (Real.pi * (cyclicDist a b : ℝ) / l) = 2 * (cyclicDist a b : ℝ) / l := by
      field_simp
    linarith


/-- For one circle coordinate `θ_t = 2π t/l`: each of `|cos θ_a − cos θ_b|`, `|sin θ_a − sin θ_b|`
is at most `2 sin(π d/l)`, and their sum is at least `2 sin(π d/l)`. -/
private theorem tc_circle (a b : ZMod l) :
    |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ∧
      2 * Real.sin (Real.pi * (cyclicDist a b : ℝ) / l) ≤
        |Real.cos (2 * Real.pi * (a.val : ℝ) / l) - Real.cos (2 * Real.pi * (b.val : ℝ) / l)| +
        |Real.sin (2 * Real.pi * (a.val : ℝ) / l) - Real.sin (2 * Real.pi * (b.val : ℝ) / l)| := by
  obtain ⟨hs, -, -⟩ := tc_sin_cyc a b
  set ψ := Real.pi * ((a.val : ℝ) - b.val) / l
  set μ := (2 * Real.pi * (a.val : ℝ) / l + 2 * Real.pi * (b.val : ℝ) / l) / 2
  have hψ : (2 * Real.pi * (a.val : ℝ) / l - 2 * Real.pi * (b.val : ℝ) / l) / 2 = ψ := by
    simp only [ψ]
    ring
  rw [Real.cos_sub_cos, Real.sin_sub_sin, hψ]
  rw [← hs]
  have hsμ := Real.abs_sin_le_one μ
  have hcμ := Real.abs_cos_le_one μ
  have hψ0 := abs_nonneg (Real.sin ψ)
  have e1 : |-2 * Real.sin μ * Real.sin ψ| = 2 * |Real.sin μ| * |Real.sin ψ| := by
    rw [abs_mul, abs_mul]
    norm_num
  have e2 : |2 * Real.sin ψ * Real.cos μ| = 2 * |Real.sin ψ| * |Real.cos μ| := by
    rw [abs_mul, abs_mul]
    norm_num
  rw [e1, e2]
  have hpy : 1 ≤ |Real.sin μ| + |Real.cos μ| := by
    have h := Real.sin_sq_add_cos_sq μ
    have h1 : Real.sin μ ^ 2 ≤ |Real.sin μ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin μ)]
    have h2 : Real.cos μ ^ 2 ≤ |Real.cos μ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos μ)]
    linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩


/-- The chord coordinates are `ℓ⁻¹`-Lipschitz in the max distance:
`|w_i(a) − w_i(b)| ≤ dist(a, b)/ℓ`. -/
private theorem tc_chord_lip (ℓ : ℝ) (hℓ : 0 < ℓ) (i : Fin 4) (a b : Site l) :
    |chord ℓ i a - chord ℓ i b| ≤ (torusDist a b : ℝ) / ℓ := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨c1, s1, -⟩ := tc_circle a.1 b.1
  obtain ⟨c2, s2, -⟩ := tc_circle a.2 b.2
  obtain ⟨-, -, u1⟩ := tc_sin_cyc a.1 b.1
  obtain ⟨-, -, u2⟩ := tc_sin_cyc a.2 b.2
  have hd1 : (cyclicDist a.1 b.1 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_left _ _
  have hd2 : (cyclicDist a.2 b.2 : ℝ) ≤ torusDist a b := by
    exact_mod_cast le_max_right _ _
  have key : ∀ (X : ℝ) (c : ℕ), X ≤ 2 * Real.sin (Real.pi * (c : ℝ) / l) →
      Real.sin (Real.pi * (c : ℝ) / l) ≤ Real.pi * (c : ℝ) / l →
      (c : ℝ) ≤ torusDist a b → (l : ℝ) / (2 * Real.pi * ℓ) * X ≤ (torusDist a b : ℝ) / ℓ := by
    intro X c hX hs hc
    calc (l : ℝ) / (2 * Real.pi * ℓ) * X ≤ (l : ℝ) / (2 * Real.pi * ℓ) *
          (2 * (Real.pi * (c : ℝ) / l)) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = (c : ℝ) / ℓ := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hc hℓ.le
  unfold chord
  rw [← mul_sub, abs_mul, abs_of_pos hκ]
  fin_cases i
  · exact key _ _ c1 u1 hd1
  · exact key _ _ s1 u1 hd1
  · exact key _ _ c2 u2 hd2
  · exact key _ _ s2 u2 hd2


/-- The chord comparison: `dist(a, x)/ℓ ≤ (π/2) ∑_i |w_i(a) − w_i(x)|`. -/
private theorem tc_chord_lower (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : Site l) :
    (torusDist a b : ℝ) / ℓ ≤ Real.pi / 2 * ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hκ : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  obtain ⟨-, -, l1⟩ := tc_circle a.1 b.1
  obtain ⟨-, -, l2⟩ := tc_circle a.2 b.2
  obtain ⟨-, j1, -⟩ := tc_sin_cyc a.1 b.1
  obtain ⟨-, j2, -⟩ := tc_sin_cyc a.2 b.2
  have hmax : (torusDist a b : ℝ) ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
    have : torusDist a b ≤ cyclicDist a.1 b.1 + cyclicDist a.2 b.2 := by
      unfold torusDist
      omega
    exact_mod_cast this
  have hsum : ∑ i : Fin 4, |chord ℓ i a - chord ℓ i b| =
      (l : ℝ) / (2 * Real.pi * ℓ) *
        ((|Real.cos (2 * Real.pi * (a.1.val : ℝ) / l) -
              Real.cos (2 * Real.pi * (b.1.val : ℝ) / l)| +
            |Real.sin (2 * Real.pi * (a.1.val : ℝ) / l) -
              Real.sin (2 * Real.pi * (b.1.val : ℝ) / l)|) +
          (|Real.cos (2 * Real.pi * (a.2.val : ℝ) / l) -
              Real.cos (2 * Real.pi * (b.2.val : ℝ) / l)| +
            |Real.sin (2 * Real.pi * (a.2.val : ℝ) / l) -
              Real.sin (2 * Real.pi * (b.2.val : ℝ) / l)|)) := by
    simp only [Fin.sum_univ_four, chord, ← mul_sub, abs_mul, abs_of_pos hκ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hsum]
  have hc1 : 0 ≤ (cyclicDist a.1 b.1 : ℝ) := Nat.cast_nonneg _
  have hc2 : 0 ≤ (cyclicDist a.2 b.2 : ℝ) := Nat.cast_nonneg _
  have e : Real.pi / 2 * ((l : ℝ) / (2 * Real.pi * ℓ) *
      (2 * (2 * (cyclicDist a.1 b.1 : ℝ) / l) + 2 * (2 * (cyclicDist a.2 b.2 : ℝ) / l))) =
      ((cyclicDist a.1 b.1 : ℝ) + cyclicDist a.2 b.2) / ℓ := by
    field_simp
  calc (torusDist a b : ℝ) / ℓ ≤ ((cyclicDist a.1 b.1 : ℝ) + cyclicDist a.2 b.2) / ℓ :=
        div_le_div_of_nonneg_right hmax hℓ.le
    _ = _ := e.symm
    _ ≤ _ := by
        gcongr <;> linarith


end Chord

section Patch

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ)


private theorem tc_dot_conj (u v : Site l → ℂ) : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _


/-- `S_b(I + GΔ) = Δ`. -/
private theorem tc_sb_right (hinv : IsUnit (1 + d.G * Δ).det) :
    sB d Δ * (1 + d.G * Δ) = Δ := by
  rw [sB, mul_assoc, nonsing_inv_mul _ hinv, mul_one]


/-- `(I + ΔG)S_b = Δ`. -/
private theorem tc_sb_left (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 + Δ * d.G) * sB d Δ = Δ := by
  have e : (1 + Δ * d.G) * Δ = Δ * (1 + d.G * Δ) := by noncomm_ring
  rw [sB, ← mul_assoc, e, mul_assoc, mul_nonsing_inv _ hinv, mul_one]


/-- `(I + ΔG)(I − S_bG) = I`. -/
private theorem tc_bm_left (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 + Δ * d.G) * (1 - sB d Δ * d.G) = 1 := by
  have h := tc_sb_left d Δ hinv
  have e : (1 + Δ * d.G) * (1 - sB d Δ * d.G) =
      1 + (Δ - (1 + Δ * d.G) * sB d Δ) * d.G := by noncomm_ring
  rw [e, h, sub_self, zero_mul, add_zero]


/-- `(I − S_bG)(I + ΔG) = I`. -/
private theorem tc_bm_right (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 - sB d Δ * d.G) * (1 + Δ * d.G) = 1 := by
  have h := tc_sb_right d Δ hinv
  have e : (1 - sB d Δ * d.G) * (1 + Δ * d.G) =
      1 + (Δ - sB d Δ * (1 + d.G * Δ)) * d.G := by noncomm_ring
  rw [e, h, sub_self, zero_mul, add_zero]


/-- `(I − S_bG)Δ = S_b`. -/
private theorem tc_bm_delta (hinv : IsUnit (1 + d.G * Δ).det) :
    (1 - sB d Δ * d.G) * Δ = sB d Δ := by
  have h := tc_sb_right d Δ hinv
  have e : (1 - sB d Δ * d.G) * Δ = Δ - (sB d Δ * (1 + d.G * Δ) - sB d Δ) := by noncomm_ring
  rw [e, h]
  abel


/-- `G^b = G(I − S_bG)`. -/
private theorem tc_gB_eq (hinv : IsUnit (1 + d.G * Δ).det) (hGi : d.G⁻¹ * d.G = 1) :
    gB d Δ = d.G * (1 - sB d Δ * d.G) := by
  rw [gB]
  apply inv_eq_right_inv
  have e : (d.G⁻¹ + Δ) * (d.G * (1 - sB d Δ * d.G)) =
      (d.G⁻¹ * d.G + Δ * d.G) * (1 - sB d Δ * d.G) := by noncomm_ring
  rw [e, hGi, tc_bm_left d Δ hinv]


/-- `S_b` vanishes in the rows outside `S`. -/
private theorem tc_sb_supp (S : Finset (Site l))
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (v : Site l → ℂ) (a : Site l) (ha : a ∉ S) :
    (sB d Δ *ᵥ v) a = 0 := by
  rw [sB, ← mulVec_mulVec]
  simp [mulVec, dotProduct, hsupp a _ (Or.inl ha)]


/-- `S_b P_S = S_b`. -/
private theorem tc_sb_proj (S : Finset (Site l)) (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) : sB d Δ * projOn S = sB d Δ := by
  have hΔP : Δ * projOn S = Δ := by
    ext a b
    simp only [projOn, mul_diagonal]
    by_cases hb : b ∈ S
    · simp [hb]
    · simp [hb, hsupp a b (Or.inr hb)]
  have h := tc_sb_right d Δ hinv
  have e : sB d Δ = Δ - sB d Δ * d.G * Δ := by
    have e' : sB d Δ * (1 + d.G * Δ) = sB d Δ + sB d Δ * d.G * Δ := by noncomm_ring
    rw [e'] at h
    exact eq_sub_of_add_eq h
  calc sB d Δ * projOn S = (Δ - sB d Δ * d.G * Δ) * projOn S := by rw [← e]
    _ = Δ * projOn S - sB d Δ * d.G * (Δ * projOn S) := by noncomm_ring
    _ = sB d Δ := by rw [hΔP, ← e]


/-- `S_b*v ∈ ran Δ`. -/
private theorem tc_sbH_range (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (v : Site l → ℂ) : ∃ z, (sB d Δ)ᴴ *ᵥ v = Δ *ᵥ z := by
  have h := tc_sb_right d Δ hinv
  have e : sB d Δ = Δ - sB d Δ * d.G * Δ := by
    have e' : sB d Δ * (1 + d.G * Δ) = sB d Δ + sB d Δ * d.G * Δ := by noncomm_ring
    rw [e'] at h
    exact eq_sub_of_add_eq h
  have eH : (sB d Δ)ᴴ = Δ * (1 - d.Gᴴ * (sB d Δ)ᴴ) := by
    conv_lhs => rw [e]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hΔH]
    noncomm_ring
  refine ⟨(1 - d.Gᴴ * (sB d Δ)ᴴ) *ᵥ v, ?_⟩
  conv_lhs => rw [eH]
  rw [← mulVec_mulVec]


/-- For `v = S_bu`: `Im(v*Gv) = −Im(u*v)`. -/
private theorem tc_sb_im (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (u : Site l → ℂ) :
    (star (sB d Δ *ᵥ u) ⬝ᵥ (d.G *ᵥ (sB d Δ *ᵥ u))).im = -(star u ⬝ᵥ (sB d Δ *ᵥ u)).im := by
  set z := (1 + d.G * Δ)⁻¹ *ᵥ u
  have hv : sB d Δ *ᵥ u = Δ *ᵥ z := by rw [sB, ← mulVec_mulVec]
  have hu : u = z + d.G *ᵥ (Δ *ᵥ z) := by
    have h1 : (1 + d.G * Δ) *ᵥ z = u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hinv, one_mulVec]
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec] at h1
    exact h1.symm
  have hz : (star z ⬝ᵥ (Δ *ᵥ z)).im = 0 := by
    have hH : Δ.IsHermitian := hΔH
    exact Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z)
  rw [hv]
  conv_rhs => rw [hu]
  rw [star_add, add_dotProduct, Complex.add_im, hz, zero_add,
    tc_dot_conj (d.G *ᵥ (Δ *ᵥ z)) (Δ *ᵥ z), Complex.star_def, Complex.conj_im, neg_neg]


/-- The relative step of §10.2.2: if `|ζ*u| ≤ N‖ζ‖_𝓑` for all `ζ ∈ ran Δ`, then
`‖S_bu‖_𝓑 ≤ 2N`, provided `reg(∑_S y + reg)‖S_b‖² ≤ 2`. -/
private theorem tc_rel (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ) {reg tS Ys N : ℝ}
    (hreg : 0 ≤ reg) (htS : 0 ≤ tS) (hYs : 0 ≤ Ys) (hN : 0 ≤ N) (hSb : OpNormLe (sB d Δ) tS)
    (hform : ∀ z : Site l → ℂ,
      (star (Δ *ᵥ z) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ z))).im ≤ Ys * l2sq (Δ *ᵥ z))
    (hε : reg * (Ys + reg) * tS ^ 2 ≤ 2) (u : Site l → ℂ)
    (hu : ∀ z : Site l → ℂ, ‖star (Δ *ᵥ z) ⬝ᵥ u‖ ≤ N * bNorm d reg (Δ *ᵥ z)) :
    bNorm d reg (sB d Δ *ᵥ u) ≤ 2 * N := by
  obtain ⟨v, hvdef⟩ : ∃ v, v = sB d Δ *ᵥ u := ⟨_, rfl⟩
  rw [← hvdef]
  have hran : ∀ z : Site l → ℂ, bNorm d reg (Δ *ᵥ z) ≤
      Real.sqrt (Ys + reg) * Real.sqrt (l2sq (Δ *ᵥ z)) := fun z => by
    rw [bNorm, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [bNormSq]
    have := hform z
    nlinarith
  -- the Euclidean norm of `v`
  obtain ⟨z', hz'⟩ := tc_sbH_range d Δ hinv hΔH v
  have hvv : l2sq v ≤ N * Real.sqrt (Ys + reg) * tS * Real.sqrt (l2sq v) := by
    have e : ((l2sq v : ℝ) : ℂ) = star ((sB d Δ)ᴴ *ᵥ v) ⬝ᵥ u := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, ← hvdef,
          transferSquares_dot_self]
    have h1 : l2sq v ≤ N * bNorm d reg ((sB d Δ)ᴴ *ᵥ v) := by
      have := hu z'
      rw [← hz', ← e, Complex.norm_real, Real.norm_of_nonneg (transferSquares_l2_nonneg _)] at this
      exact this
    have h2 := hran z'
    rw [← hz'] at h2
    have h3 := transferSquares_op_adj hSb htS v
    calc l2sq v ≤ N * bNorm d reg ((sB d Δ)ᴴ *ᵥ v) := h1
      _ ≤ N * (Real.sqrt (Ys + reg) * (tS * Real.sqrt (l2sq v))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
            (Real.sqrt_nonneg _))) hN
      _ = _ := by ring
  have hsv : Real.sqrt (l2sq v) ≤ N * Real.sqrt (Ys + reg) * tS := by
    have hs : Real.sqrt (l2sq v) * Real.sqrt (l2sq v) = l2sq v :=
      Real.mul_self_sqrt (transferSquares_l2_nonneg _)
    rcases (Real.sqrt_nonneg (l2sq v)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · have : Real.sqrt (l2sq v) * Real.sqrt (l2sq v) ≤
          N * Real.sqrt (Ys + reg) * tS * Real.sqrt (l2sq v) := by rw [hs]; exact hvv
      exact le_of_mul_le_mul_right this h0
  have hregv : reg * l2sq v ≤ 2 * N ^ 2 := by
    have h1 : l2sq v ≤ (N * Real.sqrt (Ys + reg) * tS) ^ 2 := by
      rw [← Real.sq_sqrt (transferSquares_l2_nonneg v)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsv 2
    have h2 : (N * Real.sqrt (Ys + reg) * tS) ^ 2 = N ^ 2 * ((Ys + reg) * tS ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [h2] at h1
    calc reg * l2sq v ≤ reg * (N ^ 2 * ((Ys + reg) * tS ^ 2)) := mul_le_mul_of_nonneg_left h1 hreg
      _ = N ^ 2 * (reg * (Ys + reg) * tS ^ 2) := by ring
      _ ≤ N ^ 2 * 2 := mul_le_mul_of_nonneg_left hε (sq_nonneg N)
      _ = 2 * N ^ 2 := by ring
  -- the quadratic inequality
  have hvran : v = Δ *ᵥ ((1 + d.G * Δ)⁻¹ *ᵥ u) := by rw [hvdef, sB, ← mulVec_mulVec]
  have hpair : ‖star v ⬝ᵥ u‖ ≤ N * bNorm d reg v := by
    have := hu ((1 + d.G * Δ)⁻¹ *ᵥ u)
    rwa [← hvran] at this
  have hq : bNormSq d reg v ≤ N * bNorm d reg v + 2 * N ^ 2 := by
    rw [bNormSq, hvdef, tc_sb_im d Δ hinv hΔH u, ← hvdef]
    have h1 : -(star u ⬝ᵥ v).im ≤ ‖star v ⬝ᵥ u‖ := by
      rw [tc_dot_conj u v, Complex.star_def, Complex.conj_im, neg_neg]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    linarith
  rcases le_or_gt (bNormSq d reg v) 0 with h0 | h0
  · rw [bNorm, Real.sqrt_eq_zero'.2 h0]
    linarith
  · have hX : bNorm d reg v ^ 2 = bNormSq d reg v := Real.sq_sqrt h0.le
    have hX0 : 0 ≤ bNorm d reg v := Real.sqrt_nonneg _
    nlinarith


end Patch

section Recursion

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ)


/-- The derivatives of `B = (I + ΔG)⁻¹ = I − S_bG` (§10.2.2): for `q ≥ 1`,
`∂^qB = −∑_{s=1}^q C(q,s) B ∂^s(ΔG) ∂^{q−s}B`, written with `B Δ = S_b` and the Leibniz
expansion of `∂^s(ΔG)`. -/
private theorem tc_bm_rec (hinv : IsUnit (1 + d.G * Δ).det) (q : ℕ) (hq : 1 ≤ q) :
    derIter w q (1 - sB d Δ * d.G) =
      -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (sB d Δ * derIter w (p + 1) d.G * derIter w (q - (p + 1)) (1 - sB d Δ * d.G) +
          ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
            ((1 - sB d Δ * d.G) * derIter w (r + 1) Δ * derIter w (p - r) d.G *
              derIter w (q - (p + 1)) (1 - sB d Δ * d.G))) := by
  set Bm := 1 - sB d Δ * d.G with hBm
  have h0 : derIter w q ((1 + Δ * d.G) * Bm) = 0 := by
    rw [hBm, tc_bm_left d Δ hinv, tc_der_one w q hq]
  rw [tc_der_mul, Finset.sum_range_succ'] at h0
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, tc_der_zero, Nat.sub_zero] at h0
  have hd : ∀ p, derIter w (p + 1) (1 + Δ * d.G) = derIter w (p + 1) (Δ * d.G) := fun p => by
    rw [tc_der_add, tc_der_one w (p + 1) (by omega), zero_add]
  simp only [hd] at h0
  have h1 : (1 + Δ * d.G) * derIter w q Bm = -∑ p ∈ Finset.range q,
      ((q.choose (p + 1) : ℕ) : ℂ) • (derIter w (p + 1) (Δ * d.G) * derIter w (q - (p + 1)) Bm) :=
    eq_neg_of_add_eq_zero_right h0
  have h2 : derIter w q Bm = Bm * ((1 + Δ * d.G) * derIter w q Bm) := by
    rw [← mul_assoc, hBm, tc_bm_right d Δ hinv, one_mul]
  rw [h2, h1, Matrix.mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul]
  congr 1
  rw [tc_der_mul, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, tc_der_zero, Nat.sub_zero,
    Nat.add_sub_add_right]
  rw [Matrix.add_mul, Finset.sum_mul, Matrix.mul_add, Finset.mul_sum, add_comm]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, hBm, tc_bm_delta d Δ hinv]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    simp only [mul_assoc]


/-- The recursion of `tc_bm_rec` applied to a vector `u₀`. -/
private theorem tc_gamma_rec (hinv : IsUnit (1 + d.G * Δ).det) (q : ℕ) (hq : 1 ≤ q)
    (u₀ : Site l → ℂ) :
    derIter w q (1 - sB d Δ * d.G) *ᵥ u₀ =
      -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ
            (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ u₀)) +
          ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) •
            ((1 - sB d Δ * d.G) *ᵥ (derIter w (r + 1) Δ *ᵥ (derIter w (p - r) d.G *ᵥ
              (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ u₀))))) := by
  rw [tc_bm_rec d Δ w hinv q hq]
  simp only [neg_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, add_mulVec, ← mulVec_mulVec]


/-- `∑_{p<q} C(q,p+1) ≤ 2^q`. -/
private theorem tc_choose_sum (q : ℕ) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) ≤ 2 ^ q := by
  have h := Nat.sum_range_choose q
  rw [Finset.sum_range_succ'] at h
  have h' : (((∑ p ∈ Finset.range q, q.choose (p + 1)) + q.choose 0 : ℕ) : ℝ) =
      ((2 ^ q : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  simp only [Nat.choose_zero_right, Nat.cast_one] at h'
  linarith


/-- `∑_{p<q} C(q,p+1)(1 + ∑_{r≤p} C(p+1,r+1)) ≤ 4^q`. -/
private theorem tc_coef (q : ℕ) :
    ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) *
      (1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) ≤ 4 ^ q := by
  have hin : ∀ p, (1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) =
      2 ^ (p + 1) := fun p => by
    have h := Nat.sum_range_choose (p + 1)
    rw [Finset.sum_range_succ'] at h
    have h' : (((∑ r ∈ Finset.range (p + 1), (p + 1).choose (r + 1)) + (p + 1).choose 0 : ℕ) :
        ℝ) =
        ((2 ^ (p + 1) : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    simp only [Nat.choose_zero_right, Nat.cast_one] at h'
    linarith
  have hout := tc_choose_sum q
  simp_rw [hin]
  calc ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ (p + 1)
      ≤ ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * 2 ^ q :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hp)) (Nat.cast_nonneg _)
    _ = (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ)) * 2 ^ q := by rw [Finset.sum_mul]
    _ ≤ 2 ^ q * 2 ^ q := mul_le_mul_of_nonneg_right hout (by positivity)
    _ = 4 ^ q := by rw [← mul_pow]; norm_num


/-- The norm of the recursion: if every term has norm at most `B`, the sum has norm at most
`4^q B`. -/
private theorem tc_rec_bound (q : ℕ) (X : ℕ → Site l → ℂ) (Y : ℕ → ℕ → Site l → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hX : ∀ p < q, Real.sqrt (l2sq (X p)) ≤ B)
    (hY : ∀ p < q, ∀ r < p + 1, Real.sqrt (l2sq (Y p r)) ≤ B) :
    Real.sqrt (l2sq (-∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
      (X p + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) • Y p r))) ≤
      4 ^ q * B := by
  rw [transferSquares_nrm_neg]
  refine (transferSquares_nrm_sum _ _).trans ?_
  have hterm : ∀ p ∈ Finset.range q, Real.sqrt (l2sq (((q.choose (p + 1) : ℕ) : ℂ) •
      (X p + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℂ) • Y p r))) ≤
      ((q.choose (p + 1) : ℕ) : ℝ) *
        (1 + ∑ r ∈ Finset.range (p + 1), (((p + 1).choose (r + 1) : ℕ) : ℝ)) * B := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    rw [transferSquares_nrm_smul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (transferSquares_nrm_add _ _).trans ?_
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add (hX p hp') ((transferSquares_nrm_sum _ _).trans
        (Finset.sum_le_sum fun r hr => ?_))
    rw [transferSquares_nrm_smul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hY p hp' r (Finset.mem_range.1 hr)) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (tc_coef q) hB


/-- The numerical step of the relative recursion: with `M_n = 2^{n²}(2S_J)^n R`,
`2∑_{p<q} C(q,p+1) S_{p+1} M_{q−p−1} ≤ M_q`. -/
private theorem tc_Mstep (q : ℕ) (hq : 1 ≤ q) (Sf : ℕ → ℝ) (SJ R : ℝ) (hSJ : 1 ≤ SJ)
    (hR : 0 ≤ R) (hS : ∀ p < q, 0 ≤ Sf (p + 1) ∧ Sf (p + 1) ≤ SJ) :
    2 * ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
        (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R) ≤
      2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
  have h2S : 1 ≤ 2 * SJ := by linarith
  have hterm : ∀ p ∈ Finset.range q, 2 * (((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
      (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R)) ≤
      ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    obtain ⟨hS0, hSle⟩ := hS p hp'
    have e1 : (2 : ℝ) ^ ((q - (p + 1)) ^ 2) ≤ 2 ^ ((q - 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
    have e2 : 2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1)) ≤ (2 * SJ) ^ q := by
      calc 2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1)) ≤ (2 * SJ) * (2 * SJ) ^ (q - (p + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * SJ) ^ (q - (p + 1) + 1) := by ring
        _ ≤ (2 * SJ) ^ q := pow_le_pow_right₀ h2S (by omega)
    have hC : (0 : ℝ) ≤ ((q.choose (p + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 2 * (((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
          (2 ^ ((q - (p + 1)) ^ 2) * (2 * SJ) ^ (q - (p + 1)) * R))
        = ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - (p + 1)) ^ 2) *
            (2 * Sf (p + 1) * (2 * SJ) ^ (q - (p + 1))) * R) := by ring
      _ ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) := by
          gcongr
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hexp : q + (q - 1) ^ 2 ≤ q ^ 2 := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  calc (∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ)) * (2 ^ ((q - 1) ^ 2) *
        (2 * SJ) ^ q * R) ≤ 2 ^ q * (2 ^ ((q - 1) ^ 2) * (2 * SJ) ^ q * R) :=
        mul_le_mul_of_nonneg_right (tc_choose_sum q) (by positivity)
    _ = 2 ^ (q + (q - 1) ^ 2) * (2 * SJ) ^ q * R := by ring
    _ ≤ 2 ^ (q ^ 2) * (2 * SJ) ^ q * R := by
        gcongr
        · norm_num


end Recursion

section Crude

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (S : Finset (Site l))


omit [NeZero l] in
private theorem tc_card (x : Site l) (L : ℝ) (hcard : (S.card : ℝ) + 1 ≤ L) :
    Real.sqrt ((S.card : ℝ) * (insert x S).card) ≤ L ∧
      Real.sqrt ((S.card : ℝ) * S.card) ≤ L := by
  have h1 : ((insert x S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le x S
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hL : 0 ≤ L := by linarith
  have hsq : Real.sqrt (L * L) = L := Real.sqrt_mul_self hL
  constructor
  · rw [← hsq]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) hL)
  · rw [← hsq]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h0 hL)


/-- `‖P_S M v‖₂ ≤ √(|S||U|) c ‖v‖₂` for `v` supported in `U` and entries of `M` at most `c`. -/
private theorem tc_PG (U : Finset (Site l)) (M : Matrix (Site l) (Site l) ℂ) (c : ℝ)
    (hc0 : 0 ≤ c) (hM : ∀ a b, ‖M a b‖ ≤ c) (v : Site l → ℂ) (hv : ∀ b, b ∉ U → v b = 0) :
    Real.sqrt (l2sq (projOn S *ᵥ (M *ᵥ v))) ≤
      Real.sqrt ((S.card : ℝ) * U.card) * c * Real.sqrt (l2sq v) := by
  refine transferSquares_nrm_le _ v M S U c hc0 (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ b _ => hM a b)
  · simp [projOn, mulVec_diagonal, ha]
  · simp only [projOn, mulVec_diagonal, ha, ite_true, one_mul]
    exact (Finset.sum_subset (Finset.subset_univ U) fun b _ hb => by rw [hv b hb, mul_zero]).symm


/-- `‖S_b M v‖₂ ≤ L⁸ Y^p ‖v‖₂` for `v` supported in `U`, `‖S_b‖ ≤ L⁶`, entries of `M` at most
`L Y^p`, `√(|S||U|) ≤ L`. -/
private theorem tc_SbG (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (U : Finset (Site l))
    (hU : Real.sqrt ((S.card : ℝ) * U.card) ≤ L) (p : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ a b, ‖M a b‖ ≤ L * Y ^ p) (v : Site l → ℂ) (hv : ∀ b, b ∉ U → v b = 0) :
    Real.sqrt (l2sq (sB d Δ *ᵥ (M *ᵥ v))) ≤ L ^ 8 * Y ^ p * Real.sqrt (l2sq v) := by
  have e : sB d Δ *ᵥ (M *ᵥ v) = sB d Δ *ᵥ (projOn S *ᵥ (M *ᵥ v)) := by
    conv_rhs => rw [mulVec_mulVec, tc_sb_proj d Δ S hinv hsupp]
  rw [e]
  have h1 := transferSquares_op_nrm hSb (by positivity) (projOn S *ᵥ (M *ᵥ v))
  have h2 := tc_PG S U M (L * Y ^ p) (by positivity) hM v hv
  have hs := Real.sqrt_nonneg (l2sq v)
  calc _ ≤ L ^ 6 * Real.sqrt (l2sq (projOn S *ᵥ (M *ᵥ v))) := h1
    _ ≤ L ^ 6 * (L * (L * Y ^ p) * Real.sqrt (l2sq v)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (by positivity)) hs
    _ = L ^ 8 * Y ^ p * Real.sqrt (l2sq v) := by ring


/-- The entries of `∂^rΔ` vanish off `S × S`. -/
private theorem tc_D_zero (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ) (a b : Site l)
    (h : a ∉ S ∨ b ∉ S) : derIter w r Δ a b = 0 := by
  rw [tc_der_apply, hsupp a b h, mul_zero]


private theorem tc_D_supp (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ)
    (y : Site l → ℂ) (a : Site l) (ha : a ∉ S) : (derIter w r Δ *ᵥ y) a = 0 := by
  simp [mulVec, dotProduct, tc_D_zero Δ w S hsupp r a _ (Or.inl ha)]


/-- `‖∂^rΔ y‖₂ ≤ √(|S||S|) c ‖P_Sy‖₂` for entries of `∂^rΔ` at most `c`. -/
private theorem tc_Dv (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ) (c : ℝ)
    (hc0 : 0 ≤ c) (hD : ∀ a b, ‖derIter w r Δ a b‖ ≤ c) (y : Site l → ℂ) :
    Real.sqrt (l2sq (derIter w r Δ *ᵥ y)) ≤
      Real.sqrt ((S.card : ℝ) * S.card) * c * Real.sqrt (l2sq (projOn S *ᵥ y)) := by
  refine transferSquares_nrm_le _ _ (derIter w r Δ) S S c hc0
      (fun a ha => tc_D_supp Δ w S hsupp r y a ha)
    (fun a ha => ?_) (fun a _ b _ => hD a b)
  simp only [mulVec, dotProduct, projOn, diagonal]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by
    rw [tc_D_zero Δ w S hsupp r a b (Or.inr hb), zero_mul]]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp [Matrix.of_apply, hb]


/-- `‖B ∂^rΔ M v‖₂ ≤ L¹² c Y^s ‖v‖₂` with `B = I − S_bG`, `v` supported in `insert x S`. -/
private theorem tc_BmDG (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y : ℝ} (x : Site l) (hL : 2 ≤ L)
    (hY : 0 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L) (hSb : OpNormLe (sB d Δ) (L ^ 6))
    (hG0 : ∀ a b, ‖d.G a b‖ ≤ L) (r : ℕ) (c : ℝ) (hc0 : 0 ≤ c)
    (hD : ∀ a b, ‖derIter w r Δ a b‖ ≤ c) (s : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (hM : ∀ a b, ‖M a b‖ ≤ L * Y ^ s) (v : Site l → ℂ) (hv : ∀ b, b ∉ insert x S → v b = 0) :
    Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ (derIter w r Δ *ᵥ (M *ᵥ v)))) ≤
      L ^ 12 * c * Y ^ s * Real.sqrt (l2sq v) := by
  obtain ⟨hU1, hU2⟩ := tc_card S x L hcard
  set u := derIter w r Δ *ᵥ (M *ᵥ v) with hu
  have hus : ∀ b, b ∉ S → u b = 0 := fun b hb => tc_D_supp Δ w S hsupp r _ b hb
  have hsv := Real.sqrt_nonneg (l2sq v)
  have h1 : Real.sqrt (l2sq u) ≤ L * c * (L * (L * Y ^ s) * Real.sqrt (l2sq v)) := by
    refine (tc_Dv Δ w S hsupp r c hc0 hD _).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right hU2 hc0) ?_ (Real.sqrt_nonneg _)
      (by positivity)
    refine (tc_PG S (insert x S) M (L * Y ^ s) (by positivity) hM v hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU1 (by positivity)) hsv
  have h2 : Real.sqrt (l2sq (sB d Δ *ᵥ (d.G *ᵥ u))) ≤ L ^ 8 * Real.sqrt (l2sq u) := by
    have := tc_SbG d Δ S hinv hsupp (by linarith) hY hSb S hU2 0 d.G
      (fun a b => by rw [pow_zero, mul_one]; exact hG0 a b) u hus
    rwa [pow_zero, mul_one] at this
  have e : (1 - sB d Δ * d.G) *ᵥ u = u + -(sB d Δ *ᵥ (d.G *ᵥ u)) := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_add_neg]
  rw [e]
  have hL8 : 1 + L ^ 8 ≤ L ^ 9 := by
    have : L ^ 9 = L ^ 8 * L := by ring
    have h8 : 1 ≤ L ^ 8 := one_le_pow₀ (by linarith)
    nlinarith
  calc _ ≤ Real.sqrt (l2sq u) + Real.sqrt (l2sq (-(sB d Δ *ᵥ (d.G *ᵥ u))))
      := transferSquares_nrm_add _ _
    _ ≤ (1 + L ^ 8) * Real.sqrt (l2sq u) := by rw [transferSquares_nrm_neg]; linarith
    _ ≤ L ^ 9 * (L * c * (L * (L * Y ^ s) * Real.sqrt (l2sq v))) :=
        mul_le_mul hL8 h1 (Real.sqrt_nonneg _) (by positivity)
    _ = L ^ 12 * c * Y ^ s * Real.sqrt (l2sq v) := by ring


/-- `B ∂^rΔ y` vanishes outside `S`. -/
private theorem tc_BmD_supp (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) (r : ℕ)
    (y : Site l → ℂ) (a : Site l) (ha : a ∉ S) :
    ((1 - sB d Δ * d.G) *ᵥ (derIter w r Δ *ᵥ y)) a = 0 := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, tc_D_supp Δ w S hsupp r y a ha,
    tc_sb_supp d Δ S hsupp _ a ha, sub_zero]


/-- The crude bound `‖∂^qB u₀‖₂ ≤ L^{15(q+1)} Y^q A`, `q ≤ m₀`, for `u₀` supported in `S ∪ {x}`
with `‖Bu₀‖₂ ≤ L⁶A`, from the recursion of
`tc_bm_rec`, with the compressed bounds `|(G_p)_{ab}| ≤ L Y^p` and `|(∂^rΔ)_{ab}| ≤ L`;
`∂^qB u₀` is supported in `S ∪ {x}`. -/
private theorem tc_crude (hinv : IsUnit (1 + d.G * Δ).det)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y : ℝ} (x : Site l) (m0 : ℕ)
    (hL : 2 * 4 ^ m0 ≤ L) (hY : 1 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (hΔe : ∀ r a b, ‖derIter w r Δ a b‖ ≤ L)
    (hGe : ∀ p ≤ m0, ∀ a b, ‖derIter w p d.G a b‖ ≤ L * Y ^ p)
    (u₀ : Site l → ℂ) (hu₀ : ∀ a, a ∉ insert x S → u₀ a = 0) {A : ℝ} (hA : 0 ≤ A)
    (hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ u₀)) ≤ L ^ 6 * A) :
    ∀ q ≤ m0, Real.sqrt (l2sq (derIter w q (1 - sB d Δ * d.G) *ᵥ u₀)) ≤
        L ^ (15 * (q + 1)) * Y ^ q * A ∧
      ∀ a, a ∉ insert x S → (derIter w q (1 - sB d Δ * d.G) *ᵥ u₀) a = 0 := by
  have h4 : (1 : ℝ) ≤ 4 ^ m0 := one_le_pow₀ (by norm_num)
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hU1, -⟩ := tc_card S x L hcard
  have hG0 : ∀ a b, ‖d.G a b‖ ≤ L := fun a b => by
    have := hGe 0 (Nat.zero_le _) a b
    rwa [pow_zero, mul_one] at this
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · refine ⟨?_, fun a ha => ?_⟩
    · rw [tc_der_zero, pow_zero, mul_one]
      exact hη.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hA)
    · have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
      rw [tc_der_zero, sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply,
        tc_sb_supp d Δ S hsupp _ a haS, hu₀ a ha, sub_zero]
  have IH : ∀ p < q, Real.sqrt (l2sq (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ
      u₀)) ≤ L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * A ∧
      ∀ a, a ∉ insert x S →
        (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ u₀) a = 0 := fun p hp => by
    have := ih (q - (p + 1)) (by omega) (by omega)
    rwa [show q - (p + 1) + 1 = q - p by omega] at this
  rw [tc_gamma_rec d Δ w hinv q hq1 u₀]
  refine ⟨?_, fun a ha => ?_⟩
  · have hB : 0 ≤ L ^ (13 + 15 * q) * Y ^ q * A := by positivity
    refine (tc_rec_bound q _ _ (L ^ (13 + 15 * q) * Y ^ q * A) hB (fun p hp => ?_)
      (fun p hp r hr => ?_)).trans ?_
    · obtain ⟨hb, hs⟩ := IH p hp
      refine (tc_SbG d Δ S hinv hsupp hL1 hY0 hSb (insert x S) hU1 (p + 1) _
        (hGe (p + 1) (by omega)) _ hs).trans ?_
      calc L ^ 8 * Y ^ (p + 1) * Real.sqrt (l2sq (derIter w (q - (p + 1))
            (1 - sB d Δ * d.G) *ᵥ u₀))
          ≤ L ^ 8 * Y ^ (p + 1) * (L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * A) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = L ^ (8 + 15 * (q - p)) * Y ^ (p + 1 + (q - (p + 1))) * A := by ring
        _ ≤ L ^ (13 + 15 * q) * Y ^ q * A := by
            rw [show p + 1 + (q - (p + 1)) = q by omega]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hL1 (by omega)) (by positivity)) hA
    · obtain ⟨hb, hs⟩ := IH p hp
      refine (tc_BmDG d Δ w S hinv hsupp x hL2 hY0 hcard hSb hG0 (r + 1) L (by linarith)
        (hΔe (r + 1)) (p - r) _ (hGe (p - r) (by omega)) _ hs).trans ?_
      calc L ^ 12 * L * Y ^ (p - r) * Real.sqrt (l2sq (derIter w (q - (p + 1))
            (1 - sB d Δ * d.G) *ᵥ u₀))
          ≤ L ^ 12 * L * Y ^ (p - r) * (L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * A) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = L ^ (13 + 15 * (q - p)) * Y ^ (p - r + (q - (p + 1))) * A := by ring
        _ ≤ L ^ (13 + 15 * q) * Y ^ q * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hL1 (by omega))
              (pow_le_pow_right₀ hY (by omega)) (by positivity) (by positivity)) hA
    · have h4q : (4 : ℝ) ^ q ≤ L := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hq
        linarith
      calc (4 : ℝ) ^ q * (L ^ (13 + 15 * q) * Y ^ q * A) ≤
            L * (L ^ (13 + 15 * q) * Y ^ q * A) := mul_le_mul_of_nonneg_right h4q hB
        _ = L ^ (14 + 15 * q) * Y ^ q * A := by ring
        _ ≤ L ^ (15 * (q + 1)) * Y ^ q * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hL1 (by omega)) (by positivity)) hA
  · have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      tc_sb_supp d Δ S hsupp _ a haS, tc_BmD_supp d Δ w S hsupp _ _ a haS, smul_zero,
      add_zero, Finset.sum_const_zero, neg_zero]


private theorem tc_bNorm_neg (reg : ℝ) (v : Site l → ℂ) : bNorm d reg (-v) = bNorm d reg v := by
  simp only [bNorm, bNormSq, l2sq, star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    Pi.neg_apply, norm_neg]


/-- The splitting `∂^qB u₀ = β_q + δ_q` of §10.2.2 for `q ≤ J ≤ m₀`, `u₀` supported in
`S ∪ {x}` with `Bu₀ ∈ 𝒱_x`, `‖Bu₀‖₂ ≤ L⁶A`, `‖Bu₀‖_𝓑 ≤ R`: `β_q ∈ 𝒱_x` is the product part (no
differentiated change), with `‖β_q‖_𝓑 ≤ 2^{q²}(2S_J)^q R`; `δ_q` collects the terms with a
factor `∂^rΔ`, `r ≥ 1`, is supported in `S`, and `‖δ_q‖₂ ≤ L^{15(q+1)} Y^q κ A / Y`. -/
private theorem tc_decomp (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y κ reg Ys R : ℝ} (x : Site l) (m0 J : ℕ)
    (hJ : J ≤ m0) (Sf : ℕ → ℝ) (hSmono : Monotone Sf) (hS1 : ∀ j, 1 ≤ Sf j)
    (hL : 2 * 4 ^ m0 ≤ L) (hY : 1 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (hΔe : ∀ r a b, ‖derIter w r Δ a b‖ ≤ L)
    (hκ : 0 ≤ κ) (hΔd : ∀ r, 1 ≤ r → ∀ a b, ‖derIter w r Δ a b‖ ≤ L * κ)
    (hGe : ∀ p ≤ m0, ∀ a b, ‖derIter w p d.G a b‖ ≤ L * Y ^ p)
    (u₀ : Site l → ℂ) (hu₀ : ∀ a, a ∉ insert x S → u₀ a = 0) {A : ℝ} (hA0 : 0 ≤ A)
    (hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ u₀)) ≤ L ^ 6 * A)
    (hβ0 : (1 - sB d Δ * d.G) *ᵥ u₀ ∈ srcSpace Δ x) (hreg : 0 ≤ reg) (hYs : 0 ≤ Ys)
    (hform : ∀ z : Site l → ℂ,
      (star (Δ *ᵥ z) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ z))).im ≤ Ys * l2sq (Δ *ᵥ z))
    (hε : reg * (Ys + reg) * (L ^ 6) ^ 2 ≤ 2) (hR : 0 ≤ R)
    (hηB : bNorm d reg ((1 - sB d Δ * d.G) *ᵥ u₀) ≤ R)
    (hpair : ∀ p, 1 ≤ p → p ≤ m0 → ∀ ξ ∈ srcSpace Δ x, ∀ ζ ∈ srcSpace Δ x,
      ‖star ζ ⬝ᵥ (derIter w p d.G *ᵥ ξ)‖ ≤ Sf p * bNorm d reg ξ * bNorm d reg ζ) :
    ∀ q ≤ J, ∃ β δ : Site l → ℂ,
      derIter w q (1 - sB d Δ * d.G) *ᵥ u₀ = β + δ ∧ β ∈ srcSpace Δ x ∧
      bNorm d reg β ≤ 2 ^ (q ^ 2) * (2 * Sf J) ^ q * R ∧ (∀ a, a ∉ S → δ a = 0) ∧
      Real.sqrt (l2sq δ) ≤ L ^ (15 * (q + 1)) * Y ^ q * κ / Y * A := by
  have h4 : (1 : ℝ) ≤ 4 ^ m0 := one_le_pow₀ (by norm_num)
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨hU1, hU2⟩ := tc_card S x L hcard
  have hG0 : ∀ a b, ‖d.G a b‖ ≤ L := fun a b => by
    have := hGe 0 (Nat.zero_le _) a b
    rwa [pow_zero, mul_one] at this
  have hA := tc_crude d Δ w S hinv hsupp x m0 hL hY hcard hSb hΔe hGe u₀ hu₀ hA0 hη
  have hran : ∀ z : Site l → ℂ, Δ *ᵥ z ∈ srcSpace Δ x := fun z => ⟨z, 0, by simp⟩
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · refine ⟨(1 - sB d Δ * d.G) *ᵥ u₀, 0, by rw [tc_der_zero, add_zero], hβ0, ?_,
      fun a _ => rfl, ?_⟩
    · simpa using hηB
    · simp only [l2sq, Pi.zero_apply, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        Real.sqrt_zero]
      positivity
  have IH : ∀ p, p < q → ∃ β δ : Site l → ℂ,
      derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ u₀ = β + δ ∧
      β ∈ srcSpace Δ x ∧
      bNorm d reg β ≤ 2 ^ ((q - (p + 1)) ^ 2) * (2 * Sf J) ^ (q - (p + 1)) * R ∧
      (∀ a, a ∉ S → δ a = 0) ∧
      Real.sqrt (l2sq δ) ≤ L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * κ / Y * A := fun p hp => by
    have := ih (q - (p + 1)) (by omega) (by omega)
    rwa [show q - (p + 1) + 1 = q - p by omega] at this
  choose! βf δf hP using IH
  set u : Site l → ℂ := ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
    (derIter w (p + 1) d.G *ᵥ βf p) with hu
  set E : ℕ → Site l → ℂ := fun p => ∑ r ∈ Finset.range (p + 1),
    (((p + 1).choose (r + 1) : ℕ) : ℂ) • ((1 - sB d Δ * d.G) *ᵥ (derIter w (r + 1) Δ *ᵥ
      (derIter w (p - r) d.G *ᵥ
        (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ u₀)))) with hE
  refine ⟨-(sB d Δ *ᵥ u), -∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
    (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) + E p), ?_, ?_, ?_, ?_, ?_⟩
  · rw [tc_gamma_rec d Δ w hinv q hq1 u₀]
    have key : ∀ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℂ) •
        (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ
          (derIter w (q - (p + 1)) (1 - sB d Δ * d.G) *ᵥ u₀)) + E p) =
        ((q.choose (p + 1) : ℕ) : ℂ) • (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ βf p)) +
        ((q.choose (p + 1) : ℕ) : ℂ) • (sB d Δ *ᵥ (derIter w (p + 1) d.G *ᵥ δf p) + E p) := by
      intro p hp
      rw [(hP p (Finset.mem_range.1 hp)).1, mulVec_add, mulVec_add, add_assoc, smul_add]
    simp only [hE] at key ⊢
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, neg_add, hu, mulVec_sum]
    simp only [mulVec_smul]
  · exact ⟨-((1 + d.G * Δ)⁻¹ *ᵥ u), 0, by rw [sB, ← mulVec_mulVec, mulVec_neg]; simp⟩
  · rw [tc_bNorm_neg]
    set N := ∑ p ∈ Finset.range q, ((q.choose (p + 1) : ℕ) : ℝ) * Sf (p + 1) *
      (2 ^ ((q - (p + 1)) ^ 2) * (2 * Sf J) ^ (q - (p + 1)) * R) with hN
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (by linarith [hS1 (p + 1)])) (by have := hS1 J; positivity)
    have hrel := tc_rel d Δ hinv hΔH hreg (by positivity) hYs hN0 hSb hform hε u
      (fun z => ?_)
    · refine hrel.trans ?_
      exact tc_Mstep q hq1 Sf (Sf J) R (hS1 J) hR fun p hp =>
        ⟨by linarith [hS1 (p + 1)], hSmono (by omega)⟩
    · rw [hu, dotProduct_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [hN, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Finset.mem_range.1 hp
      obtain ⟨-, hβs, hβb, -, -⟩ := hP p hp'
      rw [dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_natCast]
      have hpr := hpair (p + 1) (by omega) (by omega) (βf p) hβs (Δ *ᵥ z) (hran z)
      have hb0 : 0 ≤ bNorm d reg (Δ *ᵥ z) := Real.sqrt_nonneg _
      have hS0 : 0 ≤ Sf (p + 1) := by linarith [hS1 (p + 1)]
      calc ((q.choose (p + 1) : ℕ) : ℝ) * ‖star (Δ *ᵥ z) ⬝ᵥ (derIter w (p + 1) d.G *ᵥ βf p)‖
          ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (Sf (p + 1) * bNorm d reg (βf p) *
              bNorm d reg (Δ *ᵥ z)) := mul_le_mul_of_nonneg_left hpr (Nat.cast_nonneg _)
        _ ≤ ((q.choose (p + 1) : ℕ) : ℝ) * (Sf (p + 1) *
              (2 ^ ((q - (p + 1)) ^ 2) * (2 * Sf J) ^ (q - (p + 1)) * R) *
              bNorm d reg (Δ *ᵥ z)) := by gcongr
        _ = _ := by ring
  · intro a ha
    simp only [hE, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      tc_sb_supp d Δ S hsupp _ a ha, tc_BmD_supp d Δ w S hsupp _ _ a ha, smul_zero,
      add_zero, Finset.sum_const_zero, neg_zero]
  · have hB : 0 ≤ L ^ (13 + 15 * q) * Y ^ q * κ / Y * A := by positivity
    refine (tc_rec_bound q _ _ (L ^ (13 + 15 * q) * Y ^ q * κ / Y * A) hB (fun p hp => ?_)
      (fun p hp r hr => ?_)).trans ?_
    · obtain ⟨-, -, -, hδs, hδb⟩ := hP p hp
      refine (tc_SbG d Δ S hinv hsupp hL1 hY0.le hSb S hU2 (p + 1) _
        (hGe (p + 1) (by omega)) _ hδs).trans ?_
      calc L ^ 8 * Y ^ (p + 1) * Real.sqrt (l2sq (δf p))
          ≤ L ^ 8 * Y ^ (p + 1) * (L ^ (15 * (q - p)) * Y ^ (q - (p + 1)) * κ / Y * A) :=
            mul_le_mul_of_nonneg_left hδb (by positivity)
        _ = L ^ (8 + 15 * (q - p)) * Y ^ (p + 1 + (q - (p + 1))) * κ / Y * A := by ring
        _ ≤ L ^ (13 + 15 * q) * Y ^ q * κ / Y * A := by
            rw [show p + 1 + (q - (p + 1)) = q by omega]
            gcongr
            all_goals omega
    · obtain ⟨hb, hs⟩ := hA (q - (p + 1)) (by omega)
      refine (tc_BmDG d Δ w S hinv hsupp x hL2 hY0.le hcard hSb hG0 (r + 1) (L * κ)
        (by positivity) (hΔd (r + 1) (by omega)) (p - r) _ (hGe (p - r) (by omega)) _ hs).trans ?_
      have hYq : Y ^ (p - r) * Y ^ (q - (p + 1)) ≤ Y ^ q / Y := by
        rw [← pow_add, le_div_iff₀ hY0, ← pow_succ]
        exact pow_le_pow_right₀ hY (by omega)
      calc L ^ 12 * (L * κ) * Y ^ (p - r) * Real.sqrt (l2sq (derIter w (q - (p + 1))
            (1 - sB d Δ * d.G) *ᵥ u₀))
          ≤ L ^ 12 * (L * κ) * Y ^ (p - r) *
              (L ^ (15 * (q - (p + 1) + 1)) * Y ^ (q - (p + 1)) * A) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = L ^ (13 + 15 * (q - (p + 1) + 1)) * (Y ^ (p - r) * Y ^ (q - (p + 1))) * κ * A := by
            ring
        _ ≤ L ^ (13 + 15 * q) * (Y ^ q / Y) * κ * A := by
            gcongr
            omega
        _ = L ^ (13 + 15 * q) * Y ^ q * κ / Y * A := by ring
    · have h4q : (4 : ℝ) ^ q ≤ L := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) (hq.trans hJ)
        linarith
      calc (4 : ℝ) ^ q * (L ^ (13 + 15 * q) * Y ^ q * κ / Y * A) ≤
            L * (L ^ (13 + 15 * q) * Y ^ q * κ / Y * A) := mul_le_mul_of_nonneg_right h4q hB
        _ = L ^ (14 + 15 * q) * Y ^ q * κ / Y * A := by ring
        _ ≤ L ^ (15 * (q + 1)) * Y ^ q * κ / Y * A := by
            gcongr
            omega


end Crude

section Entries

variable (d : RespData l)


/-- An entry is at most the operator norm. -/
private theorem tc_entry_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ c, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) c‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : ∀ c, (M *ᵥ Pi.single b 1) c = M c b := fun c => by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [e1, mul_one] at h1
  simp_rw [e2] at h1
  have h2 : ‖M a b‖ ^ 2 ≤ t ^ 2 :=
    (Finset.single_le_sum (f := fun c => ‖M c b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).1 h2


private theorem tc_col (M : Matrix (Site l) (Site l) ℂ) (x a : Site l) :
    (M *ᵥ Pi.single x 1) a = M a x := by
  simp [mulVec, dotProduct, Pi.single_apply]


private theorem tc_bsq_single (reg : ℝ) (b : Site l) :
    bNormSq d reg (Pi.single b 1) = (d.G b b).im + reg := by
  have e1 : l2sq (Pi.single b (1 : ℂ)) = 1 := by
    rw [l2sq, Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : star (Pi.single b (1 : ℂ)) ⬝ᵥ (d.G *ᵥ Pi.single b 1) = d.G b b := by
    rw [dotProduct, Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp [tc_col]
  rw [bNormSq, e1, e2, mul_one]


/-- The entries from the column bound: `‖R M e_b‖_{4,c} ≤ A` gives
`|M_ab|⁴ ≤ (𝔪β)⁻¹ A⁴`. -/
private theorem tc_entry_w4 (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (M : Matrix (Site l) (Site l) ℂ) (b : Site l) (A : ℝ)
    (h : wNorm 4 d.mass ((Rmat d * M) *ᵥ Pi.single b 1) ≤ A) (a : Site l) :
    d.m * d.β * ‖M a b‖ ^ 4 ≤ A ^ 4 := by
  have hc : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass RespData.h
    have := hy a
    positivity
  have h1 := transferSquares_w4_entry d.mass hc ((Rmat d * M) *ᵥ Pi.single b 1) a
  have h2 : wNorm 4 d.mass ((Rmat d * M) *ᵥ Pi.single b 1) ^ 4 ≤ A ^ 4 :=
    pow_le_pow_left₀ (transferSquares_w4_nonneg _ hc _) h 4
  have e : (d.mass a)⁻¹ * ‖((Rmat d * M) *ᵥ Pi.single b 1) a‖ ^ 4 = d.m * d.β * ‖M a b‖ ^ 4 := by
    rw [tc_col]
    simp only [Rmat, diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hya := hy a
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show Real.sqrt (d.β * d.y a) ^ 4 = (Real.sqrt (d.β * d.y a) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)]
    unfold RespData.mass RespData.h
    field_simp
  rw [← e]
  exact h1.trans h2


/-- Interpolation: `u^n g ≤ e^a`, `g ≤ e^c` give `u^p g ≤ e^c (e^{(a−c)/n})^p` for `p ≤ n`. -/
private theorem tc_interp (u g a c : ℝ) (n p : ℕ) (hn : 1 ≤ n) (hp : p ≤ n) (hu : 0 ≤ u)
    (hg : 0 ≤ g) (hA : u ^ n * g ≤ Real.exp a) (hC : g ≤ Real.exp c) :
    u ^ p * g ≤ Real.exp c * Real.exp ((a - c) / n) ^ p := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have key : (u ^ p * g) ^ n ≤ (Real.exp c * Real.exp ((a - c) / n) ^ p) ^ n := by
    have e1 : (u ^ p * g) ^ n = (u ^ n * g) ^ p * g ^ (n - p) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p n, mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hp]
    have e2 : (Real.exp c * Real.exp ((a - c) / n) ^ p) ^ n =
        Real.exp a ^ p * Real.exp c ^ (n - p) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hp]
      field_simp
      ring
    rw [e1, e2]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hA p) (pow_le_pow_left₀ hg hC _)
      (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 key


private theorem tc_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))


/-- `G = P⁻¹` with `P` invertible and `G^b ≠ 0` give the invertibility of `I + GΔ` and
`G⁻¹G = I`. -/
private theorem tc_inv (P Δ : Matrix (Site l) (Site l) ℂ) (hP : IsUnit P.det)
    (hb : (P⁻¹⁻¹ + Δ)⁻¹ ≠ 0) : IsUnit (1 + P⁻¹ * Δ).det ∧ P⁻¹⁻¹ * P⁻¹ = 1 := by
  rw [Matrix.nonsing_inv_nonsing_inv P hP] at hb ⊢
  refine ⟨?_, Matrix.mul_nonsing_inv P hP⟩
  have hu : IsUnit (P + Δ).det := by
    by_contra h
    exact hb (Matrix.nonsing_inv_apply_not_isUnit _ h)
  have e : 1 + P⁻¹ * Δ = P⁻¹ * (P + Δ) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul P hP]
  rw [e, Matrix.det_mul]
  exact (Matrix.isUnit_nonsing_inv_det P hP).mul hu


end Entries

section Column

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (S : Finset (Site l))


/-- The outside map from `S`: `‖R M v‖_{4,c} ≤ L³‖v‖₂` for `v` supported in `S`, from the
singleton bounds `‖R M e_z‖_{4,c} ≤ L²`. -/
private theorem tc_outside {L : ℝ} (hL : 1 ≤ L) (hcard : (S.card : ℝ) ≤ L)
    (hc : ∀ a, 0 < d.mass a) (M : Matrix (Site l) (Site l) ℂ)
    (hsing : ∀ z, wNorm 4 d.mass ((Rmat d * M) *ᵥ Pi.single z 1) ≤ L * L)
    (v : Site l → ℂ) (hv : ∀ a, a ∉ S → v a = 0) :
    wNorm 4 d.mass ((Rmat d * M) *ᵥ v) ≤ L ^ 3 * Real.sqrt (l2sq v) := by
  have hvs : v = ∑ z ∈ S, v z • Pi.single z (1 : ℂ) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with ha
    · rfl
    · exact hv a ha
  have h1 : wNorm 4 d.mass ((Rmat d * M) *ᵥ v) ≤ ∑ z ∈ S, ‖v z‖ * (L * L) := by
    conv_lhs => rw [hvs]
    rw [mulVec_sum]
    refine (transferSquares_w4_sum _ hc _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [mulVec_smul, transferSquares_w4_smul _ hc]
    exact mul_le_mul_of_nonneg_left (hsing z) (norm_nonneg _)
  have h2 : ∑ z ∈ S, ‖v z‖ ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (l2sq v) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) fun z => ‖v z‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  have h3 : Real.sqrt (S.card : ℝ) ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [← Finset.sum_mul] at h1
  calc wNorm 4 d.mass ((Rmat d * M) *ᵥ v) ≤ (∑ z ∈ S, ‖v z‖) * (L * L) := h1
    _ ≤ (L * Real.sqrt (l2sq v)) * (L * L) := by
        refine mul_le_mul_of_nonneg_right (h2.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    _ = L ^ 3 * Real.sqrt (l2sq v) := by ring


end Column

section Operator

variable (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (S : Finset (Site l))

/-- `R∂^q(M)R = ∂^q(RMR)`. -/
private theorem tc_der_R (q : ℕ) (M : Matrix (Site l) (Site l) ℂ) :
    derIter w q (Rmat d * M * Rmat d) = Rmat d * derIter w q M * Rmat d := by
  ext a b
  simp only [tc_der_apply, Rmat, diagonal_mul, mul_diagonal]
  ring

/-- The dual seed: `|ζ*(∂^cG)(Ry)| ≤ ‖R∂^cG conj ζ‖_{4,c}‖y‖_{4/3,c}` for a symmetric `G`. -/
private theorem tc_dual (hc : ∀ a, 0 < d.mass a) (hGs : d.Gᵀ = d.G) (c : ℕ)
    (ζ y : Site l → ℂ) :
    ‖star ζ ⬝ᵥ (derIter w c d.G *ᵥ (Rmat d *ᵥ y))‖ ≤
      wNorm 4 d.mass ((Rmat d * derIter w c d.G) *ᵥ star ζ) * wNorm (4 / 3) d.mass y := by
  have hsym : ∀ a b, d.G a b = d.G b a := fun a b => by
    have := congrFun (congrFun hGs b) a
    rwa [transpose_apply] at this
  have hRy : Rmat d *ᵥ y = fun b => ((Real.sqrt (d.β * d.y b) : ℝ) : ℂ) * y b := by
    funext b
    simp [Rmat, mulVec_diagonal]
  have e : star ζ ⬝ᵥ (derIter w c d.G *ᵥ (Rmat d *ᵥ y)) =
      ∑ b, ((Rmat d * derIter w c d.G) *ᵥ star ζ) b * ((-1 : ℂ) ^ c * y b) := by
    rw [hRy]
    simp only [dotProduct, mulVec, Rmat, diagonal_mul, tc_der_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hp : ((w a - w b : ℝ) : ℂ) ^ c = ((w b - w a : ℝ) : ℂ) ^ c * (-1 : ℂ) ^ c := by
      rw [← mul_pow]
      congr 1
      push_cast
      ring
    rw [hp, hsym a b]
    ring
  rw [e]
  refine (transferSquares_holder d.mass hc _ _).trans (le_of_eq ?_)
  congr 1
  refine transferSquares_wp_congr _ d.mass _ _ fun b => ?_
  simp

/-- `∂^n(GS_bG)` in the factored form `∑_a C(n,a) ∂^aG ∂^{n−a}(S_bG)`, applied to `Ry`. -/
private theorem tc_exp1 (n : ℕ) (y : Site l → ℂ) :
    (Rmat d * derIter w n (d.G * sB d Δ * d.G) * Rmat d) *ᵥ y =
      ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℂ) •
        ((Rmat d * derIter w a d.G) *ᵥ (derIter w (n - a) (sB d Δ * d.G) *ᵥ (Rmat d *ᵥ y))) := by
  rw [Matrix.mul_assoc d.G, tc_der_mul, ← mulVec_mulVec, Matrix.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec]

/-- `∂^b(S_bG) = ∑_c C(b,c) ∂^cS_b ∂^{b−c}G`, applied to a vector. -/
private theorem tc_exp2 (b : ℕ) (z : Site l → ℂ) :
    derIter w b (sB d Δ * d.G) *ᵥ z = ∑ c ∈ Finset.range (b + 1), ((b.choose c : ℕ) : ℂ) •
      (derIter w c (sB d Δ) *ᵥ (derIter w (b - c) d.G *ᵥ z)) := by
  rw [tc_der_mul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mulVec, ← mulVec_mulVec]

/-- `∂^cS_b = ∑_p C(c,p) ∂^pB ∂^{c−p}Δ` (`S_b = BΔ`), applied to a vector. -/
private theorem tc_exp3 (hinv : IsUnit (1 + d.G * Δ).det) (c : ℕ) (v : Site l → ℂ) :
    derIter w c (sB d Δ) *ᵥ v = ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℂ) •
      (derIter w p (1 - sB d Δ * d.G) *ᵥ (derIter w (c - p) Δ *ᵥ v)) := by
  conv_lhs => rw [← tc_bm_delta d Δ hinv]
  rw [tc_der_mul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mulVec, ← mulVec_mulVec]

/-- `∑_a C(n,a) ∑_c C(n−a,c) ∑_p C(c,p) ≤ 8^n`. -/
private theorem tc_coef3 (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) *
      ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℝ) *
        ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℝ) ≤ 8 ^ n := by
  have hs : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℝ) = 2 ^ k := fun k => by
    exact_mod_cast Nat.sum_range_choose k
  calc _ ≤ ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) *
        ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℝ) * 2 ^ n := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
        rw [hs]
        have := Finset.mem_range.1 ha
        have := Finset.mem_range.1 hc
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) * (2 ^ n * 2 ^ n) := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Finset.sum_mul, hs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
    _ = 8 ^ n := by
        rw [← Finset.sum_mul, hs, ← mul_pow, ← mul_pow]
        norm_num

/-- The operator bound behind (10.16): for `n ≤ m₀`,
`‖R∂^n(GS_bG)Ry‖_{4,c} ≤ 8^n(2^{m₀²+1}(2S_{m₀})^{m₀}S_{m₀}² + 1)‖y‖_{4/3,c}`, by the dual seed
`G_cRy`, the splitting `tc_decomp` of the product part and the outside map from `S`. -/
private theorem tc_opE (hinv : IsUnit (1 + d.G * Δ).det) (hΔH : Δᴴ = Δ)
    (hΔr : ∀ a b, (Δ a b).im = 0) (hGs : d.Gᵀ = d.G)
    (hsupp : ∀ a b, (a ∉ S ∨ b ∉ S) → Δ a b = 0) {L Y κ reg Ys : ℝ} (x : Site l) (m0 : ℕ)
    (Sf : ℕ → ℝ) (hSmono : Monotone Sf) (hS1 : ∀ j, 1 ≤ Sf j) (hSL : Sf m0 ≤ L)
    (hL : 2 * 4 ^ m0 ≤ L) (hY : 1 ≤ Y) (hcard : (S.card : ℝ) + 1 ≤ L)
    (hSb : OpNormLe (sB d Δ) (L ^ 6)) (hΔe : ∀ r a b, ‖derIter w r Δ a b‖ ≤ L)
    (hκ : 0 ≤ κ) (hΔd : ∀ r, 1 ≤ r → ∀ a b, ‖derIter w r Δ a b‖ ≤ L * κ)
    (hGe : ∀ p ≤ m0, ∀ a b, ‖derIter w p d.G a b‖ ≤ L * Y ^ p)
    (hreg : 0 ≤ reg) (hYs : 0 ≤ Ys)
    (hform : ∀ z : Site l → ℂ,
      (star (Δ *ᵥ z) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ z))).im ≤ Ys * l2sq (Δ *ᵥ z))
    (hε : reg * (Ys + reg) * (L ^ 6) ^ 2 ≤ 2)
    (hpair : ∀ p, 1 ≤ p → p ≤ m0 → ∀ ξ ∈ srcSpace Δ x, ∀ ζ ∈ srcSpace Δ x,
      ‖star ζ ⬝ᵥ (derIter w p d.G *ᵥ ξ)‖ ≤ Sf p * bNorm d reg ξ * bNorm d reg ζ)
    (hc : ∀ a, 0 < d.mass a)
    (hsrc : ∀ p ≤ m0, ∀ ξ ∈ srcSpace Δ x,
      wNorm 4 d.mass ((Rmat d * derIter w p d.G) *ᵥ ξ) ≤ Sf p * bNorm d reg ξ)
    (hsing : ∀ z, ∀ p ≤ m0,
      wNorm 4 d.mass ((Rmat d * derIter w p d.G) *ᵥ Pi.single z 1) ≤
        Sf p * bNorm d reg (Pi.single z 1))
    (hsingB : ∀ z, bNorm d reg (Pi.single z 1) ≤ L)
    (herr : L ^ (15 * m0 + 26) * Y ^ m0 * κ ≤ 1) :
    ∀ n ≤ m0, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter w n (d.G * sB d Δ * d.G) * Rmat d) *ᵥ y) ≤
        8 ^ n * (2 ^ (m0 ^ 2 + 1) * (2 * Sf m0) ^ m0 * Sf m0 ^ 2 + 1) *
          wNorm (4 / 3) d.mass y := by
  intro n hn y
  set ny := wNorm (4 / 3) d.mass y with hnydef
  have hny : 0 ≤ ny := transferSquares_wp_nonneg _ d.mass hc y
  set SJ := Sf m0 with hSJ
  set Mb := 2 ^ (m0 ^ 2 + 1) * (2 * SJ) ^ m0 * SJ ^ 2 with hMb
  have h4 : (1 : ℝ) ≤ 4 ^ m0 := one_le_pow₀ (by norm_num)
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hY0 : 0 < Y := by linarith
  have hSJ1 : 1 ≤ SJ := hS1 m0
  have hSle : ∀ j ≤ m0, Sf j ≤ SJ := fun j hj => hSmono hj
  obtain ⟨hU1, hU2⟩ := tc_card S x L hcard
  have hG0 : ∀ a b, ‖d.G a b‖ ≤ L * Y ^ 0 := hGe 0 (Nat.zero_le _)
  have hcardI : ((insert x S).card : ℝ) ≤ L := by
    have : ((insert x S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le x S
    linarith
  have hcardS : (S.card : ℝ) ≤ L := by linarith
  have hsqS : Real.sqrt (S.card : ℝ) ≤ L := by
    rw [show L = Real.sqrt (L * L) from (Real.sqrt_mul_self hL0).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hran : ∀ z : Site l → ℂ, Δ *ᵥ z ∈ srcSpace Δ x := fun z => ⟨z, 0, by simp⟩
  have hsingL : ∀ a ≤ m0, ∀ z, wNorm 4 d.mass ((Rmat d * derIter w a d.G) *ᵥ Pi.single z 1) ≤
      L * L := fun a ha z =>
    (hsing z a ha).trans (mul_le_mul ((hSle a ha).trans hSL) (hsingB z)
      (Real.sqrt_nonneg _) hL0)
  -- the per-term bound
  have hterm : ∀ a c p b, a ≤ m0 → p ≤ c → c ≤ m0 → b ≤ m0 →
      wNorm 4 d.mass ((Rmat d * derIter w a d.G) *ᵥ (derIter w p (1 - sB d Δ * d.G) *ᵥ
        (derIter w (c - p) Δ *ᵥ (derIter w b d.G *ᵥ (Rmat d *ᵥ y))))) ≤ (Mb + 1) * ny := by
    intro a c p b ha hpc hc' hb
    set χ := derIter w b d.G *ᵥ (Rmat d *ᵥ y) with hχ
    have hSb0 : Sf b ≤ SJ := hSle b hb
    -- the seed
    have hχe : ∀ s : Site l, ‖χ s‖ ≤ L ^ 2 * ny := fun s => by
      have h := tc_dual d w hc hGs b (Pi.single s (1 : ℂ)) y
      have e1 : star (Pi.single s (1 : ℂ) : Site l → ℂ) ⬝ᵥ χ = χ s := by
        rw [dotProduct, Finset.sum_eq_single s (fun c _ hc => by simp [hc]) (by simp)]
        simp
      have e2 : star (Pi.single s (1 : ℂ) : Site l → ℂ) = Pi.single s (1 : ℂ) := by
        funext t
        by_cases h : t = s
        · subst h; simp
        · simp [h]
      rw [e1, e2] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hny)
      rw [sq]
      exact hsingL b hb s
    have hχS : Real.sqrt (l2sq (projOn S *ᵥ χ)) ≤ L ^ 3 * ny := by
      have e : l2sq (projOn S *ᵥ χ) = ∑ s ∈ S, ‖χ s‖ ^ 2 := by
        rw [l2sq, ← Finset.sum_subset (Finset.subset_univ S) fun s _ hs => by
          simp [transferSquares_proj_apply, hs]]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp [transferSquares_proj_apply, hs]
      have h1 : l2sq (projOn S *ᵥ χ) ≤ S.card * (L ^ 2 * ny) ^ 2 := by
        rw [e]
        calc ∑ s ∈ S, ‖χ s‖ ^ 2 ≤ ∑ s ∈ S, (L ^ 2 * ny) ^ 2 :=
              Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hχe s) 2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc Real.sqrt (l2sq (projOn S *ᵥ χ)) ≤ Real.sqrt (S.card * (L ^ 2 * ny) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = Real.sqrt (S.card) * (L ^ 2 * ny) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ L * (L ^ 2 * ny) := mul_le_mul_of_nonneg_right hsqS (by positivity)
        _ = L ^ 3 * ny := by ring
    have hχd : ∀ z : Site l → ℂ, ‖star (Δ *ᵥ z) ⬝ᵥ χ‖ ≤ (Sf b * ny) * bNorm d reg (Δ *ᵥ z) :=
      fun z => by
        have h := tc_dual d w hc hGs b (Δ *ᵥ z) y
        have h2 := hsrc b hb _ (hran (star z))
        rw [← transferSquares_star_mulVec hΔr, transferSquares_bNorm_star hGs] at h2
        calc ‖star (Δ *ᵥ z) ⬝ᵥ χ‖ ≤ _ := h
          _ ≤ Sf b * bNorm d reg (Δ *ᵥ z) * ny := mul_le_mul_of_nonneg_right h2 hny
          _ = _ := by ring
    have hMb0 : 0 ≤ Mb := by
      rw [hMb]
      have : 0 ≤ SJ := by linarith
      positivity
    have hpow : ∀ j ≤ m0, L ^ (15 * j + 26) * Y ^ j * κ * ny ≤ ny := fun j hj =>
      calc L ^ (15 * j + 26) * Y ^ j * κ * ny ≤ L ^ (15 * m0 + 26) * Y ^ m0 * κ * ny :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_right₀ hL1 (by omega)) (pow_le_pow_right₀ hY hj)
                (by positivity) (by positivity)) hκ) hny
        _ ≤ 1 * ny := mul_le_mul_of_nonneg_right herr hny
        _ = ny := one_mul _
    rcases eq_or_lt_of_le hpc with hpc' | hpc'
    · subst hpc'
      rw [Nat.sub_self, tc_der_zero]
      set u₀ := Δ *ᵥ χ with hu₀def
      have hu₀ : ∀ t, t ∉ insert x S → u₀ t = 0 := fun t ht => by
        have := tc_D_supp Δ w S hsupp 0 χ t (fun h => ht (Finset.mem_insert_of_mem h))
        rwa [tc_der_zero] at this
      have hBu : (1 - sB d Δ * d.G) *ᵥ u₀ = sB d Δ *ᵥ χ := by
        rw [hu₀def, mulVec_mulVec, tc_bm_delta d Δ hinv]
      have hSχ : Real.sqrt (l2sq (sB d Δ *ᵥ χ)) ≤ L ^ 6 * (L ^ 3 * ny) := by
        have e : sB d Δ *ᵥ χ = sB d Δ *ᵥ (projOn S *ᵥ χ) := by
          conv_rhs => rw [mulVec_mulVec, tc_sb_proj d Δ S hinv hsupp]
        rw [e]
        exact (transferSquares_op_nrm hSb (by positivity) _).trans
          (mul_le_mul_of_nonneg_left hχS (by positivity))
      have hN0 : 0 ≤ Sf b * ny := mul_nonneg (by linarith [hS1 b]) hny
      have hηB : bNorm d reg (sB d Δ *ᵥ χ) ≤ 2 * (Sf b * ny) :=
        tc_rel d Δ hinv hΔH hreg (by positivity) hYs hN0 hSb hform hε χ hχd
      obtain ⟨β, δ, hsplit, hβs, hβb, hδs, hδb⟩ := tc_decomp d Δ w S hinv hΔH hsupp x m0 m0
        le_rfl Sf hSmono hS1 hL hY hcard hSb hΔe hκ hΔd hGe u₀ hu₀ (A := L ^ 3 * ny)
        (by positivity) (by rw [hBu]; exact hSχ)
        (by rw [hBu]; exact ⟨(1 + d.G * Δ)⁻¹ *ᵥ χ, 0, by simp [sB, mulVec_mulVec]⟩)
        hreg hYs hform hε (by positivity : (0 : ℝ) ≤ 2 * (Sf b * ny)) (by rw [hBu]; exact hηB)
        hpair p hc'
      rw [hsplit, mulVec_add]
      refine (transferSquares_w4_add d.mass hc _ _).trans ?_
      have h1 : wNorm 4 d.mass ((Rmat d * derIter w a d.G) *ᵥ β) ≤ Mb * ny := by
        refine (hsrc a ha β hβs).trans ?_
        have hSJ0 : 0 ≤ SJ := by linarith
        calc Sf a * bNorm d reg β ≤ SJ * (2 ^ (p ^ 2) * (2 * SJ) ^ p * (2 * (SJ * ny))) := by
              refine mul_le_mul (hSle a ha) (hβb.trans ?_) (Real.sqrt_nonneg _) hSJ0
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hSb0 hny) (by norm_num)) (by positivity)
          _ ≤ SJ * (2 ^ (m0 ^ 2) * (2 * SJ) ^ m0 * (2 * (SJ * ny))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
                (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hc' 2))
                (pow_le_pow_right₀ (by linarith) hc') (by positivity) (by positivity))
                (by positivity)) hSJ0
          _ = Mb * ny := by rw [hMb]; ring
      have h2 : wNorm 4 d.mass ((Rmat d * derIter w a d.G) *ᵥ δ) ≤ ny := by
        refine (tc_outside d S hL1 hcardS hc _ (hsingL a ha) δ hδs).trans ?_
        calc L ^ 3 * Real.sqrt (l2sq δ)
            ≤ L ^ 3 * (L ^ (15 * (p + 1)) * Y ^ p * κ / Y * (L ^ 3 * ny)) :=
              mul_le_mul_of_nonneg_left hδb (by positivity)
          _ ≤ L ^ 3 * (L ^ (15 * (p + 1)) * Y ^ p * κ * (L ^ 3 * ny)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (div_le_self (by positivity) hY) (by positivity)) (by positivity)
          _ = L ^ (15 * p + 21) * Y ^ p * κ * ny := by ring
          _ ≤ L ^ (15 * p + 26) * Y ^ p * κ * ny :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ hL1 (by omega)) (by positivity)) hκ) hny
          _ ≤ ny := hpow p hc'
      linarith
    · have hcp : 1 ≤ c - p := by omega
      set u₀ := derIter w (c - p) Δ *ᵥ χ with hu₀def
      have hu₀S : ∀ t, t ∉ S → u₀ t = 0 := fun t ht => tc_D_supp Δ w S hsupp (c - p) χ t ht
      have hu₀ : ∀ t, t ∉ insert x S → u₀ t = 0 := fun t ht =>
        hu₀S t (fun h => ht (Finset.mem_insert_of_mem h))
      have hu₀n : Real.sqrt (l2sq u₀) ≤ L ^ 5 * κ * ny := by
        refine (tc_Dv Δ w S hsupp (c - p) (L * κ) (by positivity) (hΔd _ hcp) χ).trans ?_
        calc Real.sqrt ((S.card : ℝ) * S.card) * (L * κ) * Real.sqrt (l2sq (projOn S *ᵥ χ))
            ≤ L * (L * κ) * (L ^ 3 * ny) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hU2 (by positivity)) hχS
                (Real.sqrt_nonneg _) (by positivity)
          _ = L ^ 5 * κ * ny := by ring
      have hη : Real.sqrt (l2sq ((1 - sB d Δ * d.G) *ᵥ u₀)) ≤ L ^ 6 * (L ^ 8 * κ * ny) := by
        rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
        have hsub : Real.sqrt (l2sq (u₀ - sB d Δ *ᵥ (d.G *ᵥ u₀))) ≤
            Real.sqrt (l2sq u₀) + Real.sqrt (l2sq (sB d Δ *ᵥ (d.G *ᵥ u₀))) := by
          rw [sub_eq_add_neg]
          refine (transferSquares_nrm_add _ _).trans ?_
          rw [transferSquares_nrm_neg]
        have hSG := tc_SbG d Δ S hinv hsupp hL1 hY0.le hSb S hU2 0 d.G hG0 u₀ hu₀S
        rw [pow_zero, mul_one] at hSG
        have hL9 : 1 + L ^ 8 ≤ L ^ 9 := by
          have h8 : 1 ≤ L ^ 8 := one_le_pow₀ hL1
          have : 2 * L ^ 8 ≤ L ^ 8 * L := by nlinarith
          rw [pow_succ]
          linarith
        calc _ ≤ _ := hsub
          _ ≤ Real.sqrt (l2sq u₀) + L ^ 8 * Real.sqrt (l2sq u₀) := by linarith
          _ = (1 + L ^ 8) * Real.sqrt (l2sq u₀) := by ring
          _ ≤ L ^ 9 * (L ^ 5 * κ * ny) :=
              mul_le_mul hL9 hu₀n (Real.sqrt_nonneg _) (by positivity)
          _ = L ^ 6 * (L ^ 8 * κ * ny) := by ring
      obtain ⟨hcr, hcs⟩ := tc_crude d Δ w S hinv hsupp x m0 hL hY hcard hSb hΔe hGe u₀ hu₀
        (A := L ^ 8 * κ * ny) (by positivity) hη p (hpc.trans hc')
      refine (tc_outside d (insert x S) hL1 hcardI hc _ (hsingL a ha) _ hcs).trans ?_
      calc L ^ 3 * Real.sqrt (l2sq (derIter w p (1 - sB d Δ * d.G) *ᵥ u₀))
          ≤ L ^ 3 * (L ^ (15 * (p + 1)) * Y ^ p * (L ^ 8 * κ * ny)) :=
            mul_le_mul_of_nonneg_left hcr (by positivity)
        _ = L ^ (15 * p + 26) * Y ^ p * κ * ny := by ring
        _ ≤ ny := hpow p (by omega)
        _ ≤ (Mb + 1) * ny := by nlinarith
  -- the sum
  rw [tc_exp1]
  refine (transferSquares_w4_sum d.mass hc _ _).trans ?_
  have hK : 0 ≤ (Mb + 1) * ny := by
    have : 0 ≤ Mb := by
      rw [hMb]
      have : 0 ≤ SJ := by linarith
      positivity
    positivity
  calc ∑ a ∈ Finset.range (n + 1), wNorm 4 d.mass (((n.choose a : ℕ) : ℂ) •
        ((Rmat d * derIter w a d.G) *ᵥ (derIter w (n - a) (sB d Δ * d.G) *ᵥ (Rmat d *ᵥ y))))
      ≤ ∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) *
          ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℝ) *
            ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℝ) * ((Mb + 1) * ny) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.1 ha
        rw [transferSquares_w4_smul d.mass hc, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [tc_exp2, mulVec_sum]
        refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun c hcm => ?_)
        have hc'' := Finset.mem_range.1 hcm
        rw [mulVec_smul, transferSquares_w4_smul d.mass hc, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [tc_exp3 d Δ w hinv, mulVec_sum]
        refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hp' := Finset.mem_range.1 hp
        rw [mulVec_smul, transferSquares_w4_smul d.mass hc, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hterm a c p (n - a - c) (by omega) (by omega)
          (by omega) (by omega)) (Nat.cast_nonneg _)
    _ = (∑ a ∈ Finset.range (n + 1), ((n.choose a : ℕ) : ℝ) *
          ∑ c ∈ Finset.range (n - a + 1), (((n - a).choose c : ℕ) : ℝ) *
            ∑ p ∈ Finset.range (c + 1), ((c.choose p : ℕ) : ℝ)) * ((Mb + 1) * ny) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ 8 ^ n * ((Mb + 1) * ny) := mul_le_mul_of_nonneg_right (tc_coef3 n) hK
    _ = _ := by rw [hMb]; ring

end Operator

section Cells

open Anderson2D.Host

/-- The three-term expansion of `(w_{a₀} − w_{b₀})^m(Ev)_a` through `w_{a₀} − w_a`,
`w_a − w_b` and `w_b − w_{b₀}`. -/
private theorem tc_expand (w : Site l → ℝ) (E : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ)
    (a₀ b₀ a : Site l) (m : ℕ) :
    (E *ᵥ v) a * ((w a₀ - w b₀ : ℝ) : ℂ) ^ m =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℂ) * ((w a₀ - w a : ℝ) : ℂ) ^ p *
          (derIter w q E *ᵥ fun b => ((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b) a := by
  have key : ∀ b, E a b * v b * ((w a₀ - w b₀ : ℝ) : ℂ) ^ m =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℂ) * ((w a₀ - w a : ℝ) : ℂ) ^ p *
          (((w a - w b : ℝ) : ℂ) ^ q * E a b * (((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b)) := by
    intro b
    have hD : ((w a₀ - w b₀ : ℝ) : ℂ) = ((w a₀ - w a : ℝ) : ℂ) +
        (((w a - w b : ℝ) : ℂ) + ((w b - w b₀ : ℝ) : ℂ)) := by push_cast; ring
    rw [hD, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_pow]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rw [Nat.sub_sub]
    ring
  rw [show (E *ᵥ v) a = ∑ b, E a b * v b from rfl, Finset.sum_mul]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mulVec, dotProduct, tc_der_apply, Finset.mul_sum]

/-- The decay of a block of an operator `RE'R` with weighted derivative bounds: if
`‖R∂_i^qE'Ry‖_{4,c} ≤ K‖y‖_{4/3,c}` for every chord coordinate and `q ≤ m`, then on a cyclically
ordered comparable grid `‖1_I RE'R v‖_{4,c} ≤ c_m K (1 + g)^{−m}‖v‖_{4/3,c}` for `v` on `J`,
`g = dist_grid(I, J)`, `c_m = (32π max(1,κ₊)/κ₋)^m + (1 + 2(κ₊ + 1)/κ₋)^m`. -/
private theorem tc_cell_geo (d : RespData l) (cg : CellGrid l)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm ∧ κm ≤ κp) (hh : 0 < d.h)
    (hG : cg.Comparable κm κp (ellOf d)) (hc : ∀ a, 0 < d.mass a)
    (E' : Matrix (Site l) (Site l) ℂ) (m : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hop : ∀ i : Fin 4, ∀ q ≤ m, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) q E' * Rmat d) *ᵥ y) ≤
        K * wNorm (4 / 3) d.mass y)
    (I J : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ) (hv : ∀ a ∉ Probe.cellSet cg J, v a = 0) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) ≤
      ((32 * Real.pi * max 1 κp / κm) ^ m + (1 + 2 * (κp + 1) / κm) ^ m) * K /
        (1 + (cellDist cg I J : ℝ)) ^ m * wNorm (4 / 3) d.mass v := by
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, ellOf]; positivity
  set g : ℝ := (cellDist cg I J : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  have hκm : 0 < κm := hκ.1
  set M := max 1 κp with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set E := Rmat d * E' * Rmat d with hE
  set nv := wNorm (4 / 3) d.mass v with hnv
  have hnv0 : 0 ≤ nv := transferSquares_wp_nonneg _ d.mass hc v
  set c1 := (32 * Real.pi * M / κm) ^ m with hc1
  set c2 := (1 + 2 * (κp + 1) / κm) ^ m with hc2
  have hM0 : 0 ≤ M := by linarith
  have hc10 : 0 ≤ c1 := pow_nonneg (div_nonneg (by positivity) hκ.1.le) _
  have hc20 : 0 ≤ c2 := by
    have := div_nonneg (by linarith : (0 : ℝ) ≤ 2 * (κp + 1)) hκ.1.le
    exact pow_nonneg (by linarith) _
  have hpos : 0 < (1 + g) ^ m := by positivity
  have hPI : ∀ X : Site l → ℂ, wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ X) ≤
      wNorm 4 d.mass X := fun X => transferSquares_w4_mono d.mass hc _ _ fun a => by
    rw [transferSquares_proj_apply]
    split_ifs <;> simp
  have h0 : wNorm 4 d.mass (E *ᵥ v) ≤ K * nv := by
    have := hop 0 0 (Nat.zero_le m) v
    rwa [tc_der_zero] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  by_cases hnear : g * κm ≤ 2 * (κp + 1)
  · -- near cells: order zero
    have hg' : (1 + g) ^ m ≤ c2 := by
      rw [hc2]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : g ≤ 2 * (κp + 1) / κm := by rw [le_div_iff₀ hκ.1]; linarith
      linarith
    calc wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (E *ᵥ v)) * (1 + g) ^ m
        ≤ K * nv * c2 := mul_le_mul ((hPI _).trans h0) hg' hpos.le (by positivity)
      _ ≤ (c1 + c2) * K * nv := by nlinarith [mul_nonneg hK hnv0]
  push Not at hnear
  -- far cells
  by_cases hIe : (Probe.cellSet cg I).Nonempty
  swap
  · have hz : projOn (Probe.cellSet cg I) *ᵥ (E *ᵥ v) = 0 := by
      funext a
      rw [transferSquares_proj_apply]
      have : a ∉ Probe.cellSet cg I := fun h => hIe ⟨a, h⟩
      simp [this]
    rw [hz, transferSquares_w4_zero, zero_mul]
    positivity
  by_cases hJe : (Probe.cellSet cg J).Nonempty
  swap
  · have hz : v = 0 := by
      funext a
      exact hv a fun h => hJe ⟨a, h⟩
    rw [hz, mulVec_zero, mulVec_zero, transferSquares_w4_zero, zero_mul]
    positivity
  obtain ⟨a₀, ha₀⟩ := hIe
  obtain ⟨b₀, hb₀⟩ := hJe
  have hca₀ : cg.cell a₀ = I := (Finset.mem_filter.1 ha₀).2
  have hcb₀ : cg.cell b₀ = J := (Finset.mem_filter.1 hb₀).2
  -- the distance of the anchors
  have hfar := transferSquares_cell_far cg hox hoy hκ.1 hℓ hG a₀ b₀
  rw [hca₀, hcb₀] at hfar
  have hρ : g * κm / 2 ≤ (torusDist a₀ b₀ : ℝ) / ℓ := by
    rw [le_div_iff₀ hℓ]
    nlinarith
  -- a chord coordinate carrying the distance
  have hlow := tc_chord_lower ℓ hℓ a₀ b₀
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, (torusDist a₀ b₀ : ℝ) / ℓ / (2 * Real.pi) ≤
      |chord ℓ i a₀ - chord ℓ i b₀| := by
    by_contra hne
    push Not at hne
    have hs : ∑ i : Fin 4, |chord ℓ i a₀ - chord ℓ i b₀| <
        ∑ _i : Fin 4, (torusDist a₀ b₀ : ℝ) / ℓ / (2 * Real.pi) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hne i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hpi := Real.pi_pos
    have : Real.pi / 2 * ∑ i : Fin 4, |chord ℓ i a₀ - chord ℓ i b₀| <
        (torusDist a₀ b₀ : ℝ) / ℓ := by
      calc _ < Real.pi / 2 * (4 * ((torusDist a₀ b₀ : ℝ) / ℓ / (2 * Real.pi))) :=
            mul_lt_mul_of_pos_left hs (by positivity)
        _ = _ := by field_simp; ring
    linarith
  set w := chord ℓ i with hw
  set D : ℝ := w a₀ - w b₀ with hD
  have hg1 : 1 ≤ g := by
    have : (0 : ℝ) < g := by
      by_contra h0
      push Not at h0
      have : g = 0 := le_antisymm h0 hg0
      rw [this] at hnear
      linarith
    have hn : 1 ≤ cellDist cg I J := by
      rw [hg] at this
      have : 0 < cellDist cg I J := by exact_mod_cast this
      omega
    rw [hg]
    exact_mod_cast hn
  have hDlow : κm * (1 + g) / (8 * Real.pi) ≤ |D| := by
    refine le_trans ?_ hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : κm * (1 + g) ≤ 2 * (g * κm) := by nlinarith
    nlinarith [Real.pi_pos]
  have hDpos : 0 < |D| := lt_of_lt_of_le (div_pos (mul_pos hκ.1 (by linarith))
    (by positivity)) hDlow
  -- the bounds on the anchors
  have hα : ∀ a ∈ Probe.cellSet cg I, |w a₀ - w a| ≤ M := fun a ha => by
    have hca : cg.cell a = I := (Finset.mem_filter.1 ha).2
    refine (tc_chord_lip ℓ hℓ i a₀ a).trans ?_
    rw [div_le_iff₀ hℓ]
    exact (transferSquares_diam cg hG a₀ a (by rw [hca₀, hca])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ.le)
  have hγ : ∀ b ∈ Probe.cellSet cg J, |w b - w b₀| ≤ M := fun b hb => by
    have hcb : cg.cell b = J := (Finset.mem_filter.1 hb).2
    refine (tc_chord_lip ℓ hℓ i b b₀).trans ?_
    rw [div_le_iff₀ hℓ]
    exact (transferSquares_diam cg hG b b₀ (by rw [hcb₀, hcb])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ.le)
  -- the expansion
  set X : ℕ → ℕ → Site l → ℂ := fun p q => derIter w q E *ᵥ
    fun b => ((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b with hX
  have hXb : ∀ p q, q ≤ m → wNorm 4 d.mass (X p q) ≤ K * (M ^ (m - p - q) * nv) := fun p q hq => by
    have h := hop i q hq (fun b => ((w b - w b₀ : ℝ) : ℂ) ^ (m - p - q) * v b)
    rw [← tc_der_R] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    calc _ ≤ wNorm (4 / 3) d.mass (((M ^ (m - p - q) : ℝ) : ℂ) • v) := by
          refine transferSquares_wp_mono _ (by norm_num) d.mass hc _ _ fun b => ?_
          by_cases hb : b ∈ Probe.cellSet cg J
          · rw [norm_mul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hγ b hb) _)
              (norm_nonneg _)
          · rw [hv b hb]
            simp only [mul_zero, norm_zero]
            exact norm_nonneg _
      _ = M ^ (m - p - q) * nv := by
          rw [transferSquares_wp_smul _ (by norm_num) d.mass hc, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
  have hvec : projOn (Probe.cellSet cg I) *ᵥ (E *ᵥ v) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        (((m.choose p * (m - p).choose q : ℕ) : ℂ) / ((D : ℝ) : ℂ) ^ m) •
          (fun a => (if a ∈ Probe.cellSet cg I then ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) *
            X p q a) := by
    funext a
    have hD0 : ((D : ℝ) : ℂ) ^ m ≠ 0 := by
      have : (D : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at hDpos; exact lt_irrefl _ hDpos
      exact pow_ne_zero _ (by exact_mod_cast this)
    rw [transferSquares_proj_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a ∈ Probe.cellSet cg I
    · simp only [ha, ↓reduceIte]
      have hx := tc_expand w E v a₀ b₀ a m
      rw [← hD] at hx
      have he : (E *ᵥ v) a = (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
          ((m.choose p * (m - p).choose q : ℕ) : ℂ) * ((w a₀ - w a : ℝ) : ℂ) ^ p *
            X p q a) / ((D : ℝ) : ℂ) ^ m := by
        rw [eq_div_iff hD0, hx]
      rw [he, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    · simp [ha]
  rw [hvec]
  have hYb : ∀ p q, p ≤ m → q ≤ m - p → wNorm 4 d.mass (fun a => (if a ∈ Probe.cellSet cg I then
      ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) * X p q a) ≤ K * M ^ m * nv := fun p q hpm hq => by
    have h1 : wNorm 4 d.mass (fun a => (if a ∈ Probe.cellSet cg I then
        ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) * X p q a) ≤
          wNorm 4 d.mass (((M ^ p : ℝ) : ℂ) • X p q) :=
      transferSquares_w4_mono d.mass hc _ _ fun a => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        split_ifs with ha
        · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hα a ha) _
        · rw [norm_zero]
          positivity
    rw [transferSquares_w4_smul d.mass hc, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h1
    refine h1.trans ?_
    calc M ^ p * wNorm 4 d.mass (X p q) ≤ M ^ p * (K * (M ^ (m - p - q) * nv)) :=
          mul_le_mul_of_nonneg_left (hXb p q (by omega)) (by positivity)
      _ = K * (M ^ (p + (m - p - q)) * nv) := by ring
      _ ≤ K * (M ^ m * nv) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hM1 (by omega)) hnv0) hK
      _ = K * M ^ m * nv := by ring
  set Z := K * M ^ m * nv with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hsum : wNorm 4 d.mass (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
      (((m.choose p * (m - p).choose q : ℕ) : ℂ) / ((D : ℝ) : ℂ) ^ m) •
        (fun a => (if a ∈ Probe.cellSet cg I then ((w a₀ - w a : ℝ) : ℂ) ^ p else 0) *
          X p q a)) ≤
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℝ) / |D| ^ m * Z := by
    refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (transferSquares_w4_sum d.mass hc _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [transferSquares_w4_smul d.mass hc, norm_div, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hYb p q (by have := Finset.mem_range.1 hp; omega)
      (by have := Finset.mem_range.1 hq; omega)) (by positivity)
  have hs : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℝ) = 2 ^ k := fun k => by
    exact_mod_cast Nat.sum_range_choose k
  have hcoef : ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
      ((m.choose p * (m - p).choose q : ℕ) : ℝ) ≤ 4 ^ m := by
    calc _ = ∑ p ∈ Finset.range (m + 1), ((m.choose p : ℕ) : ℝ) * 2 ^ (m - p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← hs, Finset.mul_sum]
          push_cast
          rfl
      _ ≤ ∑ p ∈ Finset.range (m + 1), ((m.choose p : ℕ) : ℝ) * 2 ^ m :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)
      _ = 4 ^ m := by
          rw [← Finset.sum_mul, hs, ← mul_pow]
          norm_num
  have hD8 : (κm * (1 + g) / (8 * Real.pi)) ^ m ≤ |D| ^ m :=
    pow_le_pow_left₀ (by positivity) hDlow m
  calc _ ≤ (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
        ((m.choose p * (m - p).choose q : ℕ) : ℝ) / |D| ^ m * Z) * (1 + g) ^ m :=
        mul_le_mul_of_nonneg_right hsum hpos.le
    _ = (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m - p + 1),
          ((m.choose p * (m - p).choose q : ℕ) : ℝ)) * (Z * (1 + g) ^ m / |D| ^ m) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ 4 ^ m * (Z * (1 + g) ^ m / (κm * (1 + g) / (8 * Real.pi)) ^ m) :=
        mul_le_mul hcoef (div_le_div_of_nonneg_left (mul_nonneg hZ0 hpos.le) (by positivity) hD8)
          (div_nonneg (mul_nonneg hZ0 hpos.le) (by positivity)) (by positivity)
    _ = c1 * K * nv := by
        rw [hc1, hZ, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp
        rw [show (32 : ℝ) ^ m = 4 ^ m * 8 ^ m by rw [← mul_pow]; norm_num]
        ring
    _ ≤ (c1 + c2) * K * nv := by nlinarith [mul_nonneg hK hnv0]

/-- The reference term of (10.16): from the cell bound (9.3) at order `n ≥ m`,
`‖1_I Cv‖_{4,c} ≤ c₀^{−n}A_n(1 + g)^{−m}‖v‖_{4/3,c}` for `v` on `J`,
`c₀ = κ₋/(2(κ₋ + κ₊ + 1))`. -/
private theorem tc_cell_ref (d : RespData l) (cg : CellGrid l)
    (hox : ∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
      (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁)
    (hoy : ∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
      (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂)
    {κm κp : ℝ} (hκ : 0 < κm ∧ κm ≤ κp) (hh : 0 < d.h)
    (hG : cg.Comparable κm κp (ellOf d)) (hc : ∀ a, 0 < d.mass a) (n m : ℕ) (hnm : m ≤ n)
    (An : ℝ) (hW : CellWeighted d n An cg) (I J : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ)
    (hv : ∀ a ∉ Probe.cellSet cg J, v a = 0) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) ≤
      (2 * (κm + κp + 1) / κm) ^ n * An / (1 + (cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass v := by
  set ℓ := ellOf d with hℓdef
  have hℓ : 0 < ℓ := by rw [hℓdef, ellOf]; positivity
  have hκm : 0 < κm := hκ.1
  have hκp : 0 ≤ κp := (lt_of_lt_of_le hκ.1 hκ.2).le
  set c₀ := κm / (2 * (κm + κp + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set g : ℝ := (cellDist cg I J : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  by_cases hJe : (Probe.cellSet cg J).Nonempty
  swap
  · have hz : v = 0 := funext fun a => hv a fun h => hJe ⟨a, h⟩
    rw [hz, mulVec_zero, mulVec_zero, transferSquares_w4_zero]
    have : wNorm (4 / 3) d.mass (0 : Site l → ℂ) = 0 := by
      have := transferSquares_wp_smul (4 / 3) (by norm_num) d.mass hc 0 (0 : Site l → ℂ)
      rwa [zero_smul, norm_zero, zero_mul] at this
    rw [this, mul_zero]
  have hrv : Probe.restrictTo (Probe.cellSet cg J) v = v := by
    funext a
    simp only [Probe.restrictTo]
    split_ifs with h
    · rfl
    · exact (hv a h).symm
  have hW1 := hW d.C (Set.mem_insert _ _) J v
  rw [hrv] at hW1
  have hsh : Real.sqrt d.h = 1 / ℓ := by rw [hℓdef, ellOf, one_div_one_div]
  -- the weight on `I`
  have hwt : ∀ a ∈ Probe.cellSet cg I, c₀ * (1 + g) ≤
      1 + Probe.rhoSet d (Probe.cellSet cg J) a := fun a ha => by
    have hca : cg.cell a = I := (Finset.mem_filter.1 ha).2
    · rw [Probe.rhoSet, dite_eq_left_of_eq_true (eq_true hJe)]
      have : c₀ * (1 + g) - 1 ≤ (Probe.cellSet cg J).inf' hJe (d.rho a) := by
        refine Finset.le_inf' _ _ fun b hb => ?_
        have hcb : cg.cell b = J := (Finset.mem_filter.1 hb).2
        have hfar := transferSquares_cell_far cg hox hoy hκm hℓ hG a b
        rw [hca, hcb] at hfar
        have hρ : d.rho a b = (torusDist a b : ℝ) / ℓ := by
          rw [RespData.rho, hsh]
          ring
        have h1 := transferSquares_rho_lower hκm hκp g ((torusDist a b : ℝ) / ℓ) (by positivity) (by
          rw [div_add' _ _ _ hℓ.ne', le_div_iff₀ hℓ]
          linarith)
        rw [hρ]
        linarith
      linarith
  set t : ℝ := (1 / c₀) ^ n / (1 + g) ^ m with ht
  have ht0 : 0 ≤ t := by positivity
  have hpt : wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) ≤
      wNorm 4 d.mass ((t : ℂ) • fun y => ((1 + Probe.rhoSet d (Probe.cellSet cg J) y) ^ n : ℝ) *
        (d.C *ᵥ v) y) := transferSquares_w4_mono d.mass hc _ _ fun a => by
    rw [transferSquares_proj_apply]
    split_ifs with ha
    · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0, Complex.norm_real, ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      have hw := hwt a ha
      have hw0 : 0 ≤ c₀ * (1 + g) := by positivity
      have h1 : (c₀ * (1 + g)) ^ n ≤ (1 + Probe.rhoSet d (Probe.cellSet cg J) a) ^ n :=
        pow_le_pow_left₀ hw0 hw n
      have h2 : c₀ ^ n * (1 + g) ^ m ≤ (c₀ * (1 + g)) ^ n := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hnm) (by positivity)
      rw [Real.norm_of_nonneg (pow_nonneg (le_trans hw0 hw) _), ht, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity),
        one_mul, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [norm_zero]
      exact norm_nonneg _
  rw [transferSquares_w4_smul d.mass hc, Complex.norm_real, Real.norm_of_nonneg ht0] at hpt
  refine hpt.trans ?_
  have e : (2 * (κm + κp + 1) / κm) ^ n = (1 / c₀) ^ n := by
    rw [hc₀, one_div_div]
  rw [e]
  calc t * wNorm 4 d.mass _ ≤ t * (An * wNorm (4 / 3) d.mass v) :=
        mul_le_mul_of_nonneg_left hW1 ht0
    _ = _ := by rw [ht]; ring

end Cells

section Entire

/-- The comparison of §10.2.3 in elementary form: for `G^A = (G⁻¹ + Δ_A)⁻¹`
and `G^B = (G⁻¹ + Δ_B)⁻¹`, `Δ_A` and `Δ_B` agreeing on the rows within `e^{4T}` of `U`,
Combes–Thomas at rate `σ₀ = e^{−5T/4}` and the resolvent identity give
`|G^A_uv − G^B_uv| ≤ exp(−e^{2T})` for `u ∈ U`. -/
private theorem tc_far {H ΔA ΔB : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    {T K y₀ a : ℝ} (hH : RealSym H) (hA : RealSym ΔA) (hB : RealSym ΔB)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hβ : 0 < d.β) (hy₀ : 0 < y₀)
    (hν : ∀ x, y₀ ≤ (d.ν x).im) (hHr : HopRange H K) (hAr : HopRange ΔA K)
    (hBr : HopRange ΔB K) (hAd : ∀ x, ‖ΔA x x‖ ≤ K) (hBd : ∀ x, ‖ΔB x x‖ ≤ K)
    (hσK : Real.exp (-(5 * T / 4)) * K ≤ 1) (hct : 8 * Real.exp (-(5 * T / 4)) * K ^ 2 ≤ d.β * y₀)
    (hcard : (Fintype.card (Site l) : ℝ) * (8 * K / (d.β * y₀) ^ 2) ≤ Real.exp a)
    (ha : a ≤ Real.exp (11 * T / 4) - 2 * Real.exp (2 * T)) (U : Finset (Site l))
    (hagree : ∀ x z, (∃ u ∈ U, (torusDist x u : ℝ) ≤ Real.exp (4 * T)) → ΔA x z = ΔB x z)
    (u : Site l) (hu : u ∈ U) (v : Site l) :
    ‖gB d ΔA u v - gB d ΔB u v‖ ≤ Real.exp (-Real.exp (2 * T)) := by
  set c := d.β * y₀ with hcdef
  have hc : 0 < c := mul_pos hβ hy₀
  set σ := Real.exp (-(5 * T / 4)) with hσ
  have hK : 0 ≤ K := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hHr.2 u)
  obtain ⟨hP, -⟩ := pencil_inv_le (E := E) hH hβ hy₀ hν
  obtain ⟨hPA, hiA⟩ := pencil_inv_le (E := E) (transferSquares_rs_add hH hA) hβ hy₀ hν
  obtain ⟨hPB, hiB⟩ := pencil_inv_le (E := E) (transferSquares_rs_add hH hB) hβ hy₀ hν
  set PA := fieldPencil (H + ΔA) E d.β d.ν
  set PB := fieldPencil (H + ΔB) E d.β d.ν
  have hgB : ∀ Δ, gB d Δ = (fieldPencil (H + Δ) E d.β d.ν)⁻¹ := fun Δ => by
    rw [gB, hG, Matrix.nonsing_inv_nonsing_inv _ hP, transferSquares_pencil_add]
  have hdiff : gB d ΔA - gB d ΔB = PA⁻¹ * ((ΔB - ΔA) * PB⁻¹) := by
    rw [hgB, hgB, transferSquares_resolvent _ _ hPA hPB, Matrix.mul_assoc]
    congr 2
    simp only [PA, PB, ← transferSquares_pencil_add]
    abel
  -- Combes–Thomas on the row `u`
  have hQ := transferSquares_ct_pencil E d.β d.ν hH hA (Real.exp_pos _).le hσK hHr hAr u
  have hφ : ∀ x, 0 < Real.exp (σ * torusDist u x) := fun x => Real.exp_pos _
  have hCT := transferSquares_ct PA hPA hc hiA _ hφ (tc_op_mono (by positivity)
    (by linarith) hQ)
  have huu : torusDist u u = 0 := by
    simp [torusDist, cyclicDist]
  -- the entries
  have hrow : ∀ s, ‖((ΔB - ΔA) * PB⁻¹) s v‖ ≤ 4 * K / c := fun s => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t, ‖(ΔB - ΔA) s t * PB⁻¹ t v‖ ≤ ∑ t, (‖ΔB s t‖ + ‖ΔA s t‖) * (1 / c) :=
          Finset.sum_le_sum fun t _ => by
            rw [norm_mul, Matrix.sub_apply]
            exact mul_le_mul (norm_sub_le _ _) (tc_entry_op (by positivity) hiB t v)
              (norm_nonneg _) (by positivity)
      _ = ((∑ t, ‖ΔB s t‖) + ∑ t, ‖ΔA s t‖) * (1 / c) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (2 * K + 2 * K) * (1 / c) := mul_le_mul_of_nonneg_right
          (add_le_add (transferSquares_row ΔB hBr hBd s) (transferSquares_row ΔA hAr hAd s))
              (by positivity)
      _ = 4 * K / c := by ring
  have hterm : ∀ s, ‖PA⁻¹ u s * ((ΔB - ΔA) * PB⁻¹) s v‖ ≤
      2 / c * Real.exp (-(σ * Real.exp (4 * T))) * (4 * K / c) := fun s => by
    rw [norm_mul]
    by_cases hs : (torusDist s u : ℝ) ≤ Real.exp (4 * T)
    · have h0 : ((ΔB - ΔA) * PB⁻¹) s v = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Matrix.sub_apply, hagree s t ⟨u, hu, hs⟩, sub_self, zero_mul]
      rw [h0, norm_zero, mul_zero]
      positivity
    push Not at hs
    have h1 := hCT u s
    rw [huu, Nat.cast_zero, mul_zero, Real.exp_zero, div_one] at h1
    have h2 : ‖PA⁻¹ u s‖ ≤ 2 / c * Real.exp (-(σ * Real.exp (4 * T))) := by
      have hd : σ * Real.exp (4 * T) ≤ σ * torusDist u s := by
        rw [transferSquares_torusDist_comm u s]
        exact mul_le_mul_of_nonneg_left hs.le (Real.exp_pos _).le
      have h3 : ‖PA⁻¹ u s‖ * Real.exp (σ * Real.exp (4 * T)) ≤ 2 / c :=
        le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hd) (norm_nonneg _)) h1
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact h3
    exact mul_le_mul h2 (hrow s) (norm_nonneg _) (by positivity)
  rw [← Matrix.sub_apply, hdiff, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s, ‖PA⁻¹ u s * ((ΔB - ΔA) * PB⁻¹) s v‖ ≤
        ∑ _s : Site l, 2 / c * Real.exp (-(σ * Real.exp (4 * T))) * (4 * K / c) :=
        Finset.sum_le_sum fun s _ => hterm s
    _ = Real.exp (-(σ * Real.exp (4 * T))) *
        ((Fintype.card (Site l) : ℝ) * (8 * K / c ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
        ring
    _ ≤ Real.exp (-(σ * Real.exp (4 * T))) * Real.exp a :=
        mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le
    _ ≤ Real.exp (-Real.exp (2 * T)) := wholeSum_row T a ha

/-- §10.2.3, the comparison between a patch and the entire sum behind
`½e^{−2τT} ≤ y^b_x ≤ |G^b_xx| ≤ 2e^{5τT}`: under `TransferHyp` with `K_pol = 𝔪^{C_pol}`,
`𝔪 ≥ 1`, `pVol ≤ c_vol𝔪` and `T ≥ C_log log(e𝔪)` with `C_log ≥ max(C_pol/α, 71/(100τ))`,
the inverse `G^b` for the entire restored sum `Δall` and the inverse for the patch `Δc I` of the
cell `I` agree on the rows of `I`: `|G^b_uv − G^{Δc I}_uv| ≤ exp(−e^{2T})` for `u ∈ I` and
every `v`. -/
theorem transferCells_restored {τ α Cpol cvol Clog : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (hα : 0 < α) (hατ : α ≤ τ / 100) (hCpol : 0 < Cpol) (hcvol : cvol ≤ 1)
    (hC1 : Cpol / α ≤ Clog) (hC2 : 71 / (100 * τ) ≤ Clog) {H Δall : Matrix (Site l) (Site l) ℂ}
    {E : ℝ} {d : RespData l} {cg : CellGrid l}
    {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
    {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
    {q Hn An b T κ : ℝ} (hm1 : 1 ≤ d.m) (hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T)
    (hvol : pVol l ≤ cvol * d.m)
    (hTH : TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ)
    (I : Fin cg.k₁ × Fin cg.k₂) (u : Site l) (hu : u ∈ Probe.cellSet cg I) (v : Site l) :
    ‖gB d Δall u v - gB d (Δc I) u v‖ ≤ Real.exp (-Real.exp (2 * T)) := by
  obtain ⟨hHs, hroot, hG, -, hβ, -, -, ⟨-, hcap, -, -⟩, hAs, hHr, hAr, hpatch, hagree, -⟩ := hTH
  set m := d.m with hmdef
  set K := m ^ Cpol with hKdef
  have hmpos : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hle : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hmpos.ne', Real.log_exp]
  rw [hle] at hT
  have hCpos : 0 < Clog := lt_of_lt_of_le (by positivity) hC2
  have hTC : Clog ≤ T := by nlinarith
  have hT710 : 710 ≤ T := by
    refine le_trans ?_ (hC2.trans hTC)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hT0 : 0 < T := by linarith
  -- `K ≤ e^{αT}` and `𝔪 ≤ e^{2τT}`
  have hK1 : 1 ≤ K := Real.one_le_rpow hm1 hCpol.le
  have hKα : K ≤ Real.exp (α * T) := by
    rw [hKdef, Real.rpow_def_of_pos hmpos]
    refine Real.exp_le_exp.2 ?_
    have hCα : Cpol ≤ α * Clog := by
      rw [div_le_iff₀ hα] at hC1
      linarith
    nlinarith [mul_pos hα hCpos]
  have hmτ : m ≤ Real.exp (2 * τ * T) := by
    rw [← Real.exp_log hmpos]
    refine Real.exp_le_exp.2 ?_
    have h1 : 71 / (100 * τ) * Real.log m ≤ T := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    nlinarith
  -- the rows of the patches
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  set y₀ := Real.exp (-(α * T)) with hy₀
  have hν : ∀ x, y₀ ≤ (d.ν x).im := fun x => by
    have h := hcap x x x
    have h1 : 1 / d.y x ≤ Real.exp (α * T) := by
      linarith [norm_nonneg (d.ν x), norm_nonneg (d.G x x)]
    rw [hy₀, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (hy x)] at h1
    change 1 ≤ d.y x * Real.exp (α * T)
    linarith
  have hdiag : ∀ J x, ‖Δc J x x‖ ≤ K := fun J x => by
    obtain ⟨⟨-, -, t, ht0, htop, hSt⟩, -, -⟩ := hpatch J
    exact (tc_entry_op ht0 htop x x).trans
      (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Sc J).card)])
  have hAd : ∀ x, ‖Δall x x‖ ≤ K := fun x => by
    rw [hagree (cg.cell x) x x ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, by
      rw [show (torusDist x x : ℝ) = 0 by simp [torusDist, cyclicDist]]; positivity⟩]
    exact hdiag _ x
  have hβpos : 0 < d.β := by rw [hβ]; positivity
  have hc : d.β * y₀ = Real.exp (-(T + α * T)) / m := by
    rw [hβ, hy₀, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  have hτT : τ * T ≤ T / 1000 := by nlinarith
  have hαT : α * T ≤ T / 100000 := by nlinarith
  have hαT0 : 0 ≤ α * T := by positivity
  have hτT0 : 0 ≤ τ * T := by positivity
  -- `1/c ≤ e^{T + αT + 2τT}`
  have hcinv : Real.exp (-(T + α * T + 2 * τ * T)) ≤ d.β * y₀ := by
    rw [hc, le_div_iff₀ hmpos]
    calc Real.exp (-(T + α * T + 2 * τ * T)) * m ≤
          Real.exp (-(T + α * T + 2 * τ * T)) * Real.exp (2 * τ * T) :=
          mul_le_mul_of_nonneg_left hmτ (Real.exp_pos _).le
      _ = Real.exp (-(T + α * T)) := by rw [← Real.exp_add]; ring_nf
  have hσK : Real.exp (-(5 * T / 4)) * K ≤ 1 := by
    calc Real.exp (-(5 * T / 4)) * K ≤ Real.exp (-(5 * T / 4)) * Real.exp (α * T) :=
          mul_le_mul_of_nonneg_left hKα (Real.exp_pos _).le
      _ ≤ 1 := by rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hK2 : K ^ 2 ≤ Real.exp (2 * α * T) := by
    calc K ^ 2 ≤ Real.exp (α * T) ^ 2 := pow_le_pow_left₀ (by linarith) hKα 2
      _ = Real.exp (2 * α * T) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h := Real.exp_one_gt_d9
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    have h2 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h2 ⊢
    linarith
  have hct : 8 * Real.exp (-(5 * T / 4)) * K ^ 2 ≤ d.β * y₀ := by
    refine le_trans ?_ hcinv
    calc 8 * Real.exp (-(5 * T / 4)) * K ^ 2 ≤
          Real.exp 3 * Real.exp (-(5 * T / 4)) * Real.exp (2 * α * T) := by
          gcongr
      _ ≤ Real.exp (-(T + α * T + 2 * τ * T)) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith
  -- the count of sites
  have hcard : (Fintype.card (Site l) : ℝ) * (8 * K / (d.β * y₀) ^ 2) ≤
      Real.exp (Real.exp T + 3 * T) := by
    have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
      have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
      positivity
    have h1 : (Fintype.card (Site l) : ℝ) ≤ Real.exp (Real.exp T) := by
      rw [show (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 by
        simp [Site, Fintype.card_prod, ZMod.card, sq], ← Real.exp_log hl]
      refine Real.exp_le_exp.2 ?_
      have h2 : Real.log ((l : ℝ) ^ 2) ≤ m := by
        have : cvol * m ≤ m := by nlinarith
        rw [pVol] at hvol
        linarith
      exact h2.trans (hmτ.trans (Real.exp_le_exp.2 (by linarith)))
    have h2 : 8 * K / (d.β * y₀) ^ 2 ≤ Real.exp (3 * T) := by
      have hc0 : 0 < d.β * y₀ := by positivity
      rw [div_le_iff₀ (by positivity)]
      calc 8 * K ≤ Real.exp 3 * Real.exp (α * T) := by gcongr
        _ ≤ Real.exp (3 * T) * Real.exp (-(T + α * T + 2 * τ * T)) ^ 2 := by
            rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
            push_cast
            linarith
        _ ≤ Real.exp (3 * T) * (d.β * y₀) ^ 2 := by
            gcongr
    calc (Fintype.card (Site l) : ℝ) * (8 * K / (d.β * y₀) ^ 2) ≤
          Real.exp (Real.exp T) * Real.exp (3 * T) := by gcongr
      _ = Real.exp (Real.exp T + 3 * T) := by rw [Real.exp_add]
  have ha : Real.exp T + 3 * T ≤ Real.exp (11 * T / 4) - 2 * Real.exp (2 * T) := by
    have e1 : Real.exp (2 * T) = Real.exp T * Real.exp T := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (11 * T / 4) = Real.exp (2 * T) * Real.exp (3 * T / 4) := by
      rw [← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp T
    have h2 := Real.add_one_le_exp (3 * T / 4)
    have h3 : 1 ≤ Real.exp T := Real.one_le_exp hT0.le
    rw [e2, e1]
    nlinarith [mul_le_mul h1 h1 (by linarith) (by linarith)]
  exact tc_far d hHs hAs (hpatch I).1.2.1 hG hβpos (Real.exp_pos _) hν hHr hAr (hpatch I).2.1 hAd
    (hdiag I) hσK hct hcard ha _ (fun x z h => hagree I x z h) u hu v

end Entire

section Rows

/-- The parameter rows of (10.15) at a return time `T ≥ C_log log(e𝔪)` (§10.2.1, §10.2.2), with
`L = e^{τT}`, `K = 𝔪^{C_pol}`, `m₀ = k + 10`: the scattering cap, the room `2e^{αT} ≤ L`,
`2·4^{m₀} + S_{m₀} ≤ L`, the entry row, the Ward row `e^{−bT}L^{12} ≤ e^{−2τT}` and the
error row `L^{15m₀+19}e^{T/4+αT}e^{αT−T/2} ≤ e^{−τT}`. -/
private theorem tc_num (k : ℕ) (S : ℕ → ℝ) (hS1 : ∀ j, 1 ≤ S j) (b τ α Cpol m T Clog : ℝ)
    (hb2 : b ≤ 1 / 200) (hτ : 0 < τ)
    (hτ' : τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15)))) (hα : 0 < α) (hατ : α ≤ τ / 100)
    (hCpol : 0 < Cpol) (hm1 : 1 ≤ m)
    (hC1 : Cpol / α ≤ Clog) (hC2 : 71 / (100 * τ) ≤ Clog)
    (hC3 : |Real.log (4 * S (k + 10) ^ 4)| / (6 * α) ≤ Clog)
    (hC4 : (Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ ≤ Clog)
    (hT : Clog * Real.log (Real.exp 1 * m) ≤ T) :
    0 < T ∧ 1 ≤ m ^ Cpol ∧ m ^ Cpol ≤ Real.exp (α * T) ∧
      m ^ Cpol + (m ^ Cpol) ^ 2 * Real.exp (5 * τ * T) ≤ Real.exp (τ * T) ^ 6 ∧
      2 * Real.exp (α * T) ≤ Real.exp (τ * T) ∧
      2 * 4 ^ (k + 10) + S (k + 10) ≤ Real.exp (τ * T) ∧
      Real.log (4 * S (k + 10) ^ 4) ≤ 6 * α * T ∧ 0 ≤ α * T ∧ α * T ≤ T / 2 ∧
      Real.exp (-(b * T)) ≤ 1 ∧
      Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 ≤ Real.exp (-(2 * τ * T)) ∧
      Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 *
        (2 * Real.exp (α * T) * Real.exp (α * T)) ≤ 2 ∧
      Real.exp (τ * T) ^ (15 * (k + 10) + 19) * Real.exp (T / 4 + α * T) *
        (Real.exp (α * T) / Real.exp (T / 2)) ≤ Real.sqrt (Real.exp (-(2 * τ * T))) := by
  set n0 := k + 10 with hn0
  set A0 := Real.log (2 * 4 ^ n0 + S n0 + 2) + 1 with hA0
  have hCpos : 0 < Clog := lt_of_lt_of_le (by positivity) hC2
  have hmpos : 0 < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hle : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hmpos.ne', Real.log_exp]
  have hT' := hT
  rw [hle] at hT'
  have hTC : Clog ≤ T := by nlinarith
  have hT0 : 0 < T := lt_of_lt_of_le hCpos hTC
  have hτT : A0 ≤ τ * T := by
    have := hC4.trans hTC
    rw [div_le_iff₀ hτ] at this
    linarith
  have hαT : Real.log (4 * S n0 ^ 4) ≤ 6 * α * T := by
    have := hC3.trans hTC
    rw [div_le_iff₀ (by positivity)] at this
    linarith [le_abs_self (Real.log (4 * S n0 ^ 4))]
  have hτ1 : τ ≤ 1 / (1000 * ((k : ℝ) + 15)) := hτ'.trans (min_le_right _ _)
  have hτb : τ ≤ b / 200 := hτ'.trans (min_le_left _ _)
  have hαle : α * T ≤ τ * T / 100 := by nlinarith
  have hτTT : τ * T ≤ T := mul_le_of_le_one_left hT0.le (by linarith)
  have hbT : 200 * (τ * T) ≤ b * T := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0.le
  have hτT0 : 0 ≤ τ * T := by positivity
  have hαT0 : 0 ≤ α * T := by positivity
  have hK1 : 1 ≤ m ^ Cpol := Real.one_le_rpow hm1 hCpol.le
  have hKα : m ^ Cpol ≤ Real.exp (α * T) := by
    rw [Real.rpow_def_of_pos hmpos]
    refine Real.exp_le_exp.2 ?_
    have hCα : Cpol ≤ α * Clog := by
      rw [div_le_iff₀ hα] at hC1
      linarith
    have h1 : Cpol * Real.log m ≤ α * Clog * Real.log m :=
      mul_le_mul_of_nonneg_right hCα hlogm
    have h3 : α * (Clog * (1 + Real.log m)) ≤ α * T := mul_le_mul_of_nonneg_left hT' hα.le
    nlinarith [mul_pos hα hCpos]
  have hcapK := scatter_capRow Cpol τ α Clog m T hτ hα hατ hCpol.le hm1 hC1 hC2 hT
  have hL6 : Real.exp (6 * τ * T) = Real.exp (τ * T) ^ 6 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hL6] at hcapK
  have hLbig : 2 * 4 ^ n0 + S n0 + 2 ≤ Real.exp (τ * T) := by
    have hpos : 0 < 2 * 4 ^ n0 + S n0 + 2 := by
      have h1 := hS1 n0
      have h2 : (0 : ℝ) < 4 ^ n0 := by positivity
      linarith
    calc 2 * 4 ^ n0 + S n0 + 2 = Real.exp (Real.log (2 * 4 ^ n0 + S n0 + 2)) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp (τ * T) := Real.exp_le_exp.2 (by linarith)
  have hA1 : 1 ≤ A0 := by
    have h1 := hS1 n0
    have h2 : (1 : ℝ) ≤ 4 ^ n0 := one_le_pow₀ (by norm_num)
    have : 0 ≤ Real.log (2 * 4 ^ n0 + S n0 + 2) := Real.log_nonneg (by linarith)
    linarith
  have h2α : 2 * Real.exp (α * T) ≤ Real.exp (τ * T) := by
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h2 : (2 : ℝ) ≤ Real.exp (τ * T - α * T) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (τ * T - α * T) := Real.exp_le_exp.2 (by norm_num at hl2 ⊢; linarith)
    calc 2 * Real.exp (α * T) ≤ Real.exp (τ * T - α * T) * Real.exp (α * T) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (τ * T) := by rw [← Real.exp_add]; congr 1; ring
  have hL12 : Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 ≤ Real.exp (-(2 * τ * T)) := by
    rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have hε : Real.exp (-(b * T)) * (Real.exp (τ * T) ^ 6) ^ 2 *
      (2 * Real.exp (α * T) * Real.exp (α * T)) ≤ 2 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]
    have e : Real.exp (-(b * T)) * Real.exp (((6 * 2 : ℕ) : ℝ) * (τ * T)) *
        (2 * Real.exp (α * T) * Real.exp (α * T)) =
        2 * Real.exp (-(b * T) + ((6 * 2 : ℕ) : ℝ) * (τ * T) + α * T + α * T) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    rw [e]
    have : Real.exp (-(b * T) + ((6 * 2 : ℕ) : ℝ) * (τ * T) + α * T + α * T) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      push_cast
      linarith
    linarith
  have herr : Real.exp (τ * T) ^ (15 * n0 + 19) * Real.exp (T / 4 + α * T) *
      (Real.exp (α * T) / Real.exp (T / 2)) ≤ Real.sqrt (Real.exp (-(2 * τ * T))) := by
    have e2 : Real.exp (-(2 * τ * T)) = Real.exp (-(τ * T)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [e2, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_sub,
      ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hk' : ((15 * n0 + 19 : ℕ) : ℝ) * (τ * T) + τ * T ≤ T / 8 := by
      have hc : ((15 * n0 + 19 : ℕ) : ℝ) = 15 * ((k : ℝ) + 10) + 19 := by
        rw [hn0]
        push_cast
        ring
      rw [hc]
      have h1 : τ * (1000 * ((k : ℝ) + 15)) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hτ1
        exact hτ1
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : (15 * ((k : ℝ) + 10) + 19 + 1) * (τ * T) ≤ (125 * ((k : ℝ) + 15)) * (τ * T) :=
        mul_le_mul_of_nonneg_right (by linarith) hτT0
      have h3 : (125 * ((k : ℝ) + 15)) * (τ * T) = τ * (1000 * ((k : ℝ) + 15)) * T / 8 := by ring
      have h4 : τ * (1000 * ((k : ℝ) + 15)) * T ≤ 1 * T := mul_le_mul_of_nonneg_right h1 hT0.le
      linarith
    linarith
  exact ⟨hT0, hK1, hKα, hcapK, h2α, by linarith, hαT, hαT0, by linarith,
    Real.exp_le_one_iff.2 (by linarith), hL12, hε, herr⟩


/-- The compressed entries of `G_p = ∂_i^pG` (§10.2.2): `|(G_p)_{ab}| ≤ L Y^p` for `p ≤ m₀`,
`Y = e^{(T/4+αT)/m₀}`, from the source bound on `e_b` at order `m₀` and `|G_{ab}| ≤ e^{αT}`. -/
private theorem tc_Gent (d : RespData l) (Δz : Site l → Matrix (Site l) (Site l) ℂ) (n0 : ℕ)
    (hn1 : 1 ≤ n0) (S : ℕ → ℝ) (hS1 : ∀ j, 1 ≤ S j) (T α reg L : ℝ) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hmβ : d.m * d.β = Real.exp (-T)) (hy : ∀ a, 0 < d.y a)
    (hyα : ∀ a, d.y a ≤ Real.exp (α * T)) (hGα : ∀ a b, ‖d.G a b‖ ≤ Real.exp (α * T))
    (hνG : ∀ a, (d.G a a).im = d.y a) (hreg0 : 0 ≤ reg) (hregα : reg ≤ Real.exp (α * T))
    (hαT : Real.log (4 * S n0 ^ 4) ≤ 6 * α * T) (hαL : Real.exp (α * T) ≤ L)
    (hsrc : ∀ z, SourceBoundOn d (srcSpace (Δz z) z) reg n0 S) (i : Fin 4) :
    ∀ p ≤ n0, ∀ a b, ‖derIter (chord (ellOf d) i) p d.G a b‖ ≤
      L * Real.exp ((T / 4 + α * T) / n0) ^ p := by
  have hbsing : ∀ z, bNorm d reg (Pi.single z 1) = Real.sqrt (d.y z + reg) := fun z => by
    rw [bNorm, tc_bsq_single, hνG]
  have hS0 : 0 < S n0 := lt_of_lt_of_le one_pos (hS1 n0)
  have hGtop : ∀ a b, ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ≤ Real.exp (T / 4 + 2 * α * T) := by
    intro a b
    have hs := le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsrc b) i (Pi.single b 1) ⟨0, 1, by simp⟩).1 n0 le_rfl d.G (Set.mem_insert _ _))
    have h1 := tc_entry_w4 d hm hβ hy (derIter (chord (ellOf d) i) n0 d.G) b _ hs a
    rw [hbsing, hmβ, mul_pow, show Real.sqrt (d.y b + reg) ^ 4 =
      (Real.sqrt (d.y b + reg) ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith [hy b])] at h1
    have h4 : ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ^ 4 ≤
        Real.exp T * S n0 ^ 4 * (d.y b + reg) ^ 2 := by
      have e : ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ^ 4 =
          Real.exp T * (Real.exp (-T) * ‖derIter (chord (ellOf d) i) n0 d.G a b‖ ^ 4) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    exact column_entryRow _ (S n0) α T (d.y b) reg (norm_nonneg _) hS0 (hy b).le (hyα b) hreg0
      hregα h4 hαT
  intro p hp a b
  have htop := hGtop a b
  rw [tc_der_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at htop ⊢
  have h := tc_interp _ _ _ _ n0 p hn1 hp (abs_nonneg _) (norm_nonneg _) htop (hGα a b)
  have e : (T / 4 + 2 * α * T - α * T) / (n0 : ℝ) = (T / 4 + α * T) / n0 := by ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right hαL (by positivity))


/-- The entries of `∂_i^rΔ` (§10.2.2, the chord is `ℓ⁻¹`-Lipschitz): at most `L`, and at most
`Lκ'` for `r ≥ 1`, `κ' = K/ℓ ≤ 1`, on a patch of range `K` with `‖Δ‖ ≤ t ≤ K ≤ L`. -/
private theorem tc_Dent (Δ : Matrix (Site l) (Site l) ℂ) (K t ℓ L : ℝ) (hℓ : 0 < ℓ)
    (ht0 : 0 ≤ t) (htop : OpNormLe Δ t) (htK : t ≤ K) (hhop : HopRange Δ K)
    (hκ'1 : K / ℓ ≤ 1) (hKL : K ≤ L) (i : Fin 4) :
    (∀ r a b, ‖derIter (chord ℓ i) r Δ a b‖ ≤ L) ∧
      ∀ r, 1 ≤ r → ∀ a b, ‖derIter (chord ℓ i) r Δ a b‖ ≤ L * (K / ℓ) := by
  have hK0 : 0 ≤ K := ht0.trans htK
  have hκ'0 : 0 ≤ K / ℓ := by positivity
  have hΔd' : ∀ (r : ℕ) (a b : Site l), ‖derIter (chord ℓ i) r Δ a b‖ ≤ (K / ℓ) ^ r * K := by
    intro r a b
    rw [tc_der_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hz : Δ a b = 0
    · rw [hz, norm_zero, mul_zero]
      positivity
    · have hd : (torusDist a b : ℝ) ≤ K := by
        by_contra h
        exact hz (hhop.1 a b (not_le.1 h))
      have hu : |chord ℓ i a - chord ℓ i b| ≤ K / ℓ :=
        (tc_chord_lip ℓ hℓ i a b).trans (div_le_div_of_nonneg_right hd hℓ.le)
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu r)
        ((tc_entry_op ht0 htop a b).trans htK) (norm_nonneg _) (by positivity)
  refine ⟨fun r a b => (hΔd' r a b).trans ?_, fun r hr a b => (hΔd' r a b).trans ?_⟩
  · calc (K / ℓ) ^ r * K ≤ 1 * K := mul_le_mul_of_nonneg_right (pow_le_one₀ hκ'0 hκ'1) hK0
      _ ≤ L := by rw [one_mul]; exact hKL
  · calc (K / ℓ) ^ r * K ≤ (K / ℓ) * L :=
          mul_le_mul (pow_le_of_le_one hκ'0 hκ'1 (by omega)) hKL hK0 hκ'0
      _ = L * (K / ℓ) := mul_comm _ _


end Rows

section Core

/-- The operator bound of the factorization of (10.16) at one site, from the unpacked
hypotheses of §10.2.1 and the parameter rows: for every chord coordinate and `n ≤ m₀`,
`‖R∂^n(GS_bG)R‖_{4/3,c→4,c} ≤ 8^{m₀}(2^{m₀²+1}(2S_{m₀})^{m₀}S_{m₀}² + 1)`. -/
private theorem tc_core {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (Δz : Site l → Matrix (Site l) (Site l) ℂ) (Sx : Finset (Site l)) (x : Site l)
    (n0 : ℕ) (hn1 : 1 ≤ n0) (S : ℕ → ℝ) (hSmono : Monotone S)
    (hS1 : ∀ j, 1 ≤ S j) (T α K L reg tHi tLo : ℝ)
    (hm1 : 1 ≤ d.m) (hβ : d.β = Real.exp (-T) / d.m)
    (hHs : RealSym H) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hcap : ∀ x x' z, ‖d.ν x‖ + 1 / d.y x + ‖d.G x' z‖ ≤ Real.exp (α * T))
    (hpatch : IsPatch (Δz x) Sx K) (hhop : HopRange (Δz x) K)
    (hsrc : ∀ z, SourceBoundOn d (srcSpace (Δz z) z) reg n0 S)
    (htest : InverseTests d (Δz x) Sx x tHi tLo)
    (hK1 : 1 ≤ K) (hKα : K ≤ Real.exp (α * T)) (htHi : 0 ≤ tHi) (htLo : 0 < tLo)
    (hcapK : K + K ^ 2 * tHi ≤ L ^ 6) (h2α : 2 * Real.exp (α * T) ≤ L)
    (hLbig : 2 * 4 ^ n0 + S n0 ≤ L) (hαT : Real.log (4 * S n0 ^ 4) ≤ 6 * α * T)
    (hαT0 : 0 ≤ α * T) (hαhalf : α * T ≤ T / 2) (hreg0 : 0 ≤ reg) (hreg1 : reg ≤ 1)
    (hε : reg * (L ^ 6) ^ 2 * (2 * Real.exp (α * T) * Real.exp (α * T)) ≤ 2)
    (herr : L ^ (15 * n0 + 26) * Real.exp (T / 4 + α * T) *
        (Real.exp (α * T) / Real.exp (T / 2)) ≤ 1) (i : Fin 4) (n : ℕ) (hn : n ≤ n0)
    (y : Site l → ℂ) :
    wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) n (d.G * sB d (Δz x) * d.G) *
        Rmat d) *ᵥ y) ≤
      8 ^ n0 * (2 ^ (n0 ^ 2 + 1) * (2 * S n0) ^ n0 * S n0 ^ 2 + 1) * wNorm (4 / 3) d.mass y := by
  obtain ⟨hsupp, hΔrs, t, ht0, htop, hSt⟩ := hpatch
  obtain ⟨htest1, hlo⟩ := htest
  set Δ := Δz x with hΔdef
  have hmpos : 0 < d.m := by linarith
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hyα : ∀ a, d.y a ≤ Real.exp (α * T) := fun a => by
    have h := hcap a a a
    have h1 : d.y a ≤ ‖d.ν a‖ := Complex.im_le_norm _
    have h2 : 0 ≤ 1 / d.y a := (one_div_pos.2 (hy a)).le
    linarith [norm_nonneg (d.G a a)]
  have hGα : ∀ a b, ‖d.G a b‖ ≤ Real.exp (α * T) := fun a b => by
    have h := hcap a a b
    have h2 : 0 ≤ 1 / d.y a := (one_div_pos.2 (hy a)).le
    linarith [norm_nonneg (d.ν a)]
  have hνG : ∀ a, (d.G a a).im = d.y a := fun a => by
    rw [RespData.y, hroot.2.1 a, hG]
  have hβpos : 0 < d.β := by rw [hβ]; positivity
  have hmβ : d.m * d.β = Real.exp (-T) := by rw [hβ]; field_simp
  have hcm : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass RespData.h
    have := hy a
    positivity
  have hαpos : 1 ≤ Real.exp (α * T) := Real.one_le_exp hαT0
  have hL1 : 1 ≤ L := by linarith
  have hKL : K ≤ L := by linarith
  set ℓ := ellOf d with hℓdef
  have hℓeq : ℓ = d.m * Real.exp (T / 2) := by
    rw [hℓdef, ellOf_eq_ellAt d T hmpos hβ, ellAt]
  have hℓpos : 0 < ℓ := by rw [hℓeq]; positivity
  have hκ'0 : 0 ≤ K / ℓ := by positivity
  have hκ'e : K / ℓ ≤ Real.exp (α * T) / Real.exp (T / 2) := by
    rw [hℓeq]
    calc K / (d.m * Real.exp (T / 2)) ≤ K / (1 * Real.exp (T / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hm1 (by positivity))
      _ ≤ Real.exp (α * T) / Real.exp (T / 2) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_right hKα (by positivity)
  have hκ'1 : K / ℓ ≤ 1 := by
    refine hκ'e.trans ?_
    rw [div_le_one (Real.exp_pos _)]
    exact Real.exp_le_exp.2 hαhalf
  have hgB0 : gB d Δ ≠ 0 := fun h => by
    have := lt_of_lt_of_le htLo hlo
    rw [h] at this
    simp at this
  obtain ⟨hinv, -⟩ : IsUnit (1 + d.G * Δ).det ∧ d.G⁻¹ * d.G = 1 := by
    rw [hG]
    refine tc_inv _ Δ hroot.1 ?_
    rw [← hG]
    exact hgB0
  have htK : t ≤ K := by linarith [(Nat.cast_nonneg Sx.card : (0 : ℝ) ≤ Sx.card)]
  have hcardK : (Sx.card : ℝ) ≤ K := by linarith
  have hΔK : OpNormLe Δ K := tc_op_mono ht0 htK htop
  obtain ⟨hSb0, -, hform⟩ := scatter_bounds d x hHs hβpos hroot hG
    ⟨hsupp, hΔrs, t, ht0, htop, hSt⟩ hΔK (by linarith) htHi hinv htest1
  have hSb : OpNormLe (sB d Δ) (L ^ 6) := tc_op_mono (by positivity) hcapK hSb0
  have hcard : (Sx.card : ℝ) + 1 ≤ L := by linarith
  have hL2 : 2 * 4 ^ n0 ≤ L := by linarith [hS1 n0]
  have hSL : S n0 ≤ L := by
    have : (0 : ℝ) ≤ 4 ^ n0 := by positivity
    linarith
  set Ys := ∑ z ∈ Sx, d.y z with hYsdef
  have hYs : 0 ≤ Ys := Finset.sum_nonneg fun z _ => (hy z).le
  have hε' : reg * (Ys + reg) * (L ^ 6) ^ 2 ≤ 2 := by
    have hYs1 : Ys ≤ Real.exp (α * T) * Real.exp (α * T) := by
      calc Ys ≤ ∑ z ∈ Sx, Real.exp (α * T) := Finset.sum_le_sum fun z _ => hyα z
        _ = Sx.card * Real.exp (α * T) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (α * T) * Real.exp (α * T) :=
            mul_le_mul_of_nonneg_right (hcardK.trans hKα) (by positivity)
    have h1 : Ys + reg ≤ 2 * Real.exp (α * T) * Real.exp (α * T) := by
      have : 1 ≤ Real.exp (α * T) * Real.exp (α * T) := one_le_mul_of_one_le_of_one_le hαpos hαpos
      linarith
    calc reg * (Ys + reg) * (L ^ 6) ^ 2 = reg * (L ^ 6) ^ 2 * (Ys + reg) := by ring
      _ ≤ reg * (L ^ 6) ^ 2 * (2 * Real.exp (α * T) * Real.exp (α * T)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 := hε
  have hbsing : ∀ z, bNorm d reg (Pi.single z 1) = Real.sqrt (d.y z + reg) := fun z => by
    rw [bNorm, tc_bsq_single, hνG]
  have hsingB : ∀ z, bNorm d reg (Pi.single z 1) ≤ L := fun z => by
    rw [hbsing]
    have h1 : d.y z + reg ≤ L ^ 2 := by
      have : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hL1
      linarith [hyα z]
    calc Real.sqrt (d.y z + reg) ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt h1
      _ = L := Real.sqrt_sq (by linarith)
  have hsing : ∀ (z : Site l), ∀ p ≤ n0,
      wNorm 4 d.mass ((Rmat d * derIter (chord ℓ i) p d.G) *ᵥ Pi.single z 1) ≤
        S p * bNorm d reg (Pi.single z 1) := fun z p hp =>
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsrc z) i _ ⟨0, 1, by simp⟩).1 p hp d.G (Set.mem_insert _ _))
  have hsrcx : ∀ p ≤ n0, ∀ ξ ∈ srcSpace Δ x,
      wNorm 4 d.mass ((Rmat d * derIter (chord ℓ i) p d.G) *ᵥ ξ) ≤ S p * bNorm d reg ξ :=
    fun p hp ξ hξ => le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsrc x) i ξ hξ).1 p hp d.G (Set.mem_insert _ _))
  have hpair : ∀ (p : ℕ), 1 ≤ p → p ≤ n0 → ∀ ξ ∈ srcSpace Δ x, ∀ ζ ∈ srcSpace Δ x,
      ‖star ζ ⬝ᵥ (derIter (chord ℓ i) p d.G *ᵥ ξ)‖ ≤ S p * bNorm d reg ξ * bNorm d reg ζ :=
    fun p hp1 hp ξ hξ ζ hζ => ((hsrc x) i ξ hξ).2 p hp1 hp ζ hζ
  set Y := Real.exp ((T / 4 + α * T) / n0) with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_exp (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hGe := tc_Gent d Δz n0 hn1 S hS1 T α reg L hmpos hβpos hmβ hy hyα hGα hνG hreg0
    (hreg1.trans hαpos) hαT (by linarith) hsrc i
  have hYn : Y ^ n0 = Real.exp (T / 4 + α * T) := by
    rw [hYdef, ← Real.exp_natCast_mul]
    congr 1
    have : (n0 : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n0 := by exact_mod_cast hn1
      positivity
    field_simp
  have herr' : L ^ (15 * n0 + 26) * Y ^ n0 * (K / ℓ) ≤ 1 := by
    rw [hYn]
    exact le_trans (mul_le_mul_of_nonneg_left hκ'e (by positivity)) herr
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hHs
  have hDe := tc_Dent Δ K t ℓ L hℓpos ht0 htop htK hhop hκ'1 hKL i
  have h := tc_opE d Δ (chord ℓ i) Sx hinv hΔrs.1 hΔrs.2 hGs hsupp x n0 S hSmono hS1 hSL hL2
    hY1 hcard hSb hDe.1 hκ'0 hDe.2 hGe hreg0 hYs hform hε' hpair hcm hsrcx hsing hsingB herr' n
    hn y
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hn) (by have := hS1 n0; positivity))
    (transferSquares_wp_nonneg _ d.mass hcm y))

/-- The error row of the factorization of (10.16): `L^{15m₀+26}e^{T/4+αT}e^{αT}/e^{T/2} ≤ 1`
with `L = e^{τT}`, `m₀ = k + 10`, `τ ≤ 1/(1000(k+15))`, `α ≤ τ/100`. -/
private theorem tc_err (k : ℕ) {τ α T : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / (1000 * ((k : ℝ) + 15)))
    (hατ : α ≤ τ / 100) (hT0 : 0 < T) :
    Real.exp (τ * T) ^ (15 * (k + 10) + 26) * Real.exp (T / 4 + α * T) *
      (Real.exp (α * T) / Real.exp (T / 2)) ≤ 1 := by
  rw [← Real.exp_natCast_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_one_iff]
  have h1 : τ * (1000 * ((k : ℝ) + 15)) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hτ1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (15 * ((k : ℝ) + 10) + 26) * (τ * T) ≤ τ * (1000 * ((k : ℝ) + 15)) * T / 50 := by
    have : 0 ≤ τ * T := by positivity
    nlinarith
  have h3 : τ * (1000 * ((k : ℝ) + 15)) * T ≤ T := by nlinarith
  have h4 : α * T ≤ τ * T / 100 := by nlinarith
  have h5 : τ * T ≤ T / 1000 := by
    have : τ * 1000 ≤ 1 := by nlinarith
    nlinarith
  push_cast
  nlinarith

/-- `C = RGR` of (5.9) for the data `⟨𝔪, β, M, ν⟩`. -/
private theorem tc_C (d : RespData l) (hβ : 0 ≤ d.β) (M : Matrix (Site l) (Site l) ℂ) :
    RespData.C ⟨d.m, d.β, M, d.ν⟩ = Rmat d * M * Rmat d := by
  ext a b
  have hb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  simp only [RespData.C, RespData.y, Rmat, of_apply, diagonal_mul, mul_diagonal,
    Real.sqrt_mul hβ, Complex.ofReal_mul]
  linear_combination (-(((Real.sqrt (d.ν a).im : ℝ) : ℂ) * M a b *
    ((Real.sqrt (d.ν b).im : ℝ) : ℂ))) * hb

/-- `2^{m²+1}(2S)^mS² + 1 ≤ (2^{m²+m+1} + 1)(1 + S)^{2m+6}` for `S ≥ 1`. -/
private theorem tc_const (m : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    2 ^ (m ^ 2 + 1) * (2 * S) ^ m * S ^ 2 + 1 ≤
      (2 ^ (m ^ 2 + m + 1) + 1) * (1 + S) ^ (2 * m + 6) := by
  have h1 : S ^ (m + 2) ≤ (1 + S) ^ (2 * m + 6) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h2 : (1 : ℝ) ≤ (1 + S) ^ (2 * m + 6) := one_le_pow₀ (by linarith)
  have e : 2 ^ (m ^ 2 + 1) * (2 * S) ^ m * S ^ 2 = 2 ^ (m ^ 2 + m + 1) * S ^ (m + 2) := by
    rw [mul_pow, pow_add, pow_add, pow_add]
    ring
  rw [e, add_mul, one_mul]
  have : (0 : ℝ) < 2 ^ (m ^ 2 + m + 1) := by positivity
  nlinarith

end Core

/-- (10.15), (10.16) and (10.17) for the patch
of the cell of `x` (`C^b = RG^bR` with the reference `R`), under `TransferHyp` on a grid whose
arcs are labelled in cyclic order (a product of consecutive arcs): column bound
`D_j√(y^b_x)`, cell bound `L_m p_IJ`, `L_m = C_geom,m(1 + A_n + D_m)`, the squares `C_*ρ`, and
the bounds of §10.2.3 on `G^b` for the entire restored sum. -/
theorem transfer_patch (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj Cgeo : ℕ → ℝ, (∀ j, 0 < Cj j ∧ 0 < Cgeo j) ∧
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
      ∀ x : Site l,
        let db : RespData l := ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩
        (∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im) ∧
        (∀ I J, ∀ v : Site l → ℂ, (∀ a ∉ Probe.cellSet cg J, v a = 0) →
          wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (db.C *ᵥ v)) ≤
            Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6)) /
              (1 + (Host.cellDist cg I J : ℝ)) ^ (k + 10) * wNorm (4 / 3) d.mass v) ∧
        LocLe cg (fun z => (Real.sqrt d.h : ℂ) * (gB d (Δc (cg.cell x)) z z - d.G z z))
          (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (analyticQ db.G d.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (kMat db - kMat d) (C * (κ / d.m)) ∧
        Real.exp (-(2 * τ * T)) / 2 ≤ (gB d Δall x x).im ∧
        (gB d Δall x x).im ≤ ‖gB d Δall x x‖ ∧ ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T) := by
  obtain ⟨Cj, hCj, hcol⟩ := patch_column κm κp clo chi hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  refine ⟨Cj, fun j => (2 * (κm + κp + 1) / κm) ^ (4 * j) +
    ((32 * Real.pi * max 1 κp / κm) ^ j + (1 + 2 * (κp + 1) / κm) ^ j) * 8 ^ j *
      (2 ^ (j ^ 2 + j + 1) + 1) / Cj j, fun j => ⟨hCj j, by have := hCj j; positivity⟩, ?_⟩
  intro k S hk hSmono hS1 q Hn An b τ α Cpol cvol hq0 hq1 hHn hAn hb hb2 hτ hτ' hα hατ hCpol
    hcv0 hcv1
  obtain ⟨s, Clog₁, m₁, hs, hcol'⟩ := hcol k S hk hSmono hS1 q Hn An b τ α Cpol cvol hq0 hq1
    hHn hAn hb hb2 hτ hτ' hα hατ hCpol hcv0 hcv1
  set m := k + 10 with hmdef
  clear_value m
  set D := Cj m * (1 + S m) ^ (2 * m + 6) with hDdef
  set base := 2 * (κm + κp + 1) / κm with hbase
  set cm := (32 * Real.pi * max 1 κp / κm) ^ m + (1 + 2 * (κp + 1) / κm) ^ m with hcmdef
  set Cg := base ^ (4 * m) + cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m with hCg
  have hS0 : 1 ≤ S 0 := hS1 0
  have hD0 : 0 < D := by have := hCj m; have := hS1 m; positivity
  have hCg0 : 0 < Cg := by have := hCj m; positivity
  set Clog := max Clog₁ (max (max (Cpol / α) (71 / (100 * τ)))
    (max (|Real.log (4 * S (k + 10) ^ 4)| / (6 * α))
      ((Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ))) with hClog
  refine ⟨S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)), s, Clog, max m₁ 1, by positivity, hs, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm hT hTp hvol hTH hox hoy hκ01 hsκ x db
  have hm1 : 1 ≤ d.m := (le_max_right _ _).trans hm
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have hC : ∀ C', C' ≤ Clog → C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h hlog) hT
  have hcolx := hcol' l H Δall E d cg Δc Sc T κ ((le_max_left _ _).trans hm)
    (hC _ (le_max_left _ _)) hTp hvol hTH hκ01 hsκ x
  have hτ1 : τ ≤ 1 / (1000 * ((k : ℝ) + 15)) := hτ'.trans (min_le_right _ _)
  have hτ1' : τ ≤ 1 / 1000 := hτ1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith)
  have hC1 : Cpol / α ≤ Clog :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC2 : 71 / (100 * τ) ≤ Clog :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hrest := fun u hu v => transferCells_restored hτ hτ1' hα hατ hCpol hcv1 hC1 hC2 hm1 hT hvol
    hTH (cg.cell x) u hu v
  obtain ⟨hT0, hK1, hKα, hcapK, h2α, hLbig, hαT, hαT0, hαhalf, hreg1, -, hε, -⟩ :=
    tc_num k S hS1 b τ α Cpol d.m T Clog hb2 hτ hτ' hα hατ hCpol hm1 hC1 hC2
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hT
  have herr := tc_err k hτ hτ1 hατ hT0
  rw [← hmdef] at hLbig hαT herr
  obtain ⟨hHs, hroot, hG, -, hβ, hcomp, -, ⟨-, hcap, -, hW⟩, -, -, -, hpatch, -, hsite⟩ := hTH
  set Δ := Δc (cg.cell x) with hΔdef
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hmpos : 0 < d.m := by linarith
  have hβpos : 0 < d.β := by rw [hβ]; positivity
  have hh : 0 < d.h := by rw [RespData.h]; positivity
  have hcm : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass
    have := hy a
    positivity
  -- the factorization `G^b = G − GS_bG`
  have hgB0 : gB d Δ ≠ 0 := fun h => by
    have := lt_of_lt_of_le (Real.exp_pos _) (hsite x).2.2
    rw [h] at this
    simp at this
  obtain ⟨hinv, hGi⟩ : IsUnit (1 + d.G * Δ).det ∧ d.G⁻¹ * d.G = 1 := by
    rw [hG]
    refine tc_inv _ Δ hroot.1 ?_
    rw [← hG]
    exact hgB0
  have hgB : gB d Δ = d.G - d.G * sB d Δ * d.G := by
    rw [tc_gB_eq d Δ hinv hGi, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  set E' := d.G * sB d Δ * d.G with hE'
  have hdC : d.C = Rmat d * d.G * Rmat d := tc_C d hβpos.le d.G
  have hdbC : RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ = d.C - Rmat d * E' * Rmat d := by
    rw [tc_C d hβpos.le, hgB, hdC, Matrix.mul_sub, Matrix.sub_mul]
  -- the two blocks of (10.16)
  set Kc := 8 ^ m * (2 ^ (m ^ 2 + 1) * (2 * S m) ^ m * S m ^ 2 + 1) with hKc
  have hKc0 : 0 ≤ Kc := by have := hS1 m; positivity
  have hop : ∀ i : Fin 4, ∀ q ≤ m, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) q E' * Rmat d) *ᵥ y) ≤
        Kc * wNorm (4 / 3) d.mass y := fun i q hq y =>
    tc_core (H := H) (E := E) d (fun z => Δc (cg.cell z)) (Sc (cg.cell x)) x m (by omega) S
      hSmono hS1 T α (d.m ^ Cpol) (Real.exp (τ * T)) (Real.exp (-(b * T)))
      (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))) hm1 hβ hHs hroot hG
      hcap
      (hpatch _).1 (hpatch _).2.1 (fun z => by rw [hmdef]; exact (hsite z).1) (hsite x).2 hK1 hKα
      (Real.exp_pos _).le (Real.exp_pos _) hcapK h2α hLbig hαT hαT0 hαhalf (Real.exp_pos _).le
      hreg1 hε herr i q hq y
  have hblock : ∀ I J (v : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, v a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) +
        wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) ≤
        Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass v := fun I J v hv => by
    have h1 := tc_cell_ref d cg hox hoy hκ hh hcomp hcm (4 * k) m (by omega) An hW I J v hv
    have h2 := tc_cell_geo d cg hox hoy hκ hh hcomp hcm E' m Kc hKc0 hop I J v hv
    set g : ℝ := (Host.cellDist cg I J : ℝ)
    have hg : 0 < (1 + g) ^ m := by positivity
    have hnv := transferSquares_wp_nonneg (4 / 3) d.mass hcm v
    have hb1 : 1 ≤ base := by
      rw [hbase, le_div_iff₀ hκm]
      linarith
    have hA : base ^ (4 * k) * An ≤ base ^ (4 * m) * An :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) hAn.le
    have hB : cm * Kc ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D := by
      have hc0 : 0 ≤ cm := by positivity
      have hQ : Kc ≤ 8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6)) :=
        mul_le_mul_of_nonneg_left (tc_const m (hS1 m)) (by positivity)
      have e : cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D =
          cm * (8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6))) := by
        have key : ∀ a b c e P : ℝ, e ≠ 0 → a * b * c / e * (e * P) = a * (b * (c * P)) :=
          fun a b c e P he => by rw [div_mul_eq_mul_div, div_eq_iff he]; ring
        rw [hDdef]
        exact key _ _ _ _ _ (hCj m).ne'
      rw [e]
      exact mul_le_mul_of_nonneg_left hQ hc0
    have hsum : base ^ (4 * k) * An + cm * Kc ≤ Cg * (1 + An + D) := by
      have hb0 : 0 ≤ base ^ (4 * m) := by positivity
      have hX : 0 ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m := by
        have := hCj m; positivity
      have e : Cg * (1 + An + D) = base ^ (4 * m) * (1 + An + D) +
          cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * (1 + An + D) := by rw [hCg, add_mul]
      have h3 := mul_le_mul_of_nonneg_left (by linarith : An ≤ 1 + An + D) hb0
      have h4 := mul_le_mul_of_nonneg_left (by linarith : D ≤ 1 + An + D) hX
      rw [e]
      exact (add_le_add hA hB).trans (add_le_add h3 h4)
    calc _ ≤ base ^ (4 * k) * An / (1 + g) ^ m * wNorm (4 / 3) d.mass v +
          cm * Kc / (1 + g) ^ m * wNorm (4 / 3) d.mass v := add_le_add h1 h2
      _ = (base ^ (4 * k) * An + cm * Kc) / (1 + g) ^ m * wNorm (4 / 3) d.mass v := by
          rw [← add_mul, ← add_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hg.le) hnv
  -- the charge and the sources of (10.17)
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hHs
  have hΔr : ∀ a b, (Δ a b).im = 0 := (hpatch _).1.2.1.2
  have hch := (hpatch (cg.cell x)).2.2
  have hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤
      S 0 * bNorm d (Real.exp (-(b * T))) (Δ *ᵥ u) := fun u =>
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsite x).1 0 _ ⟨u, 0, by rw [Pi.single_zero, add_zero]⟩).1 0 (Nat.zero_le _) d.G
          (Set.mem_insert _ _))
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · exact h.1.ge
  have hρ : 0 ≤ κ / d.m := by positivity
  set C := S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)) with hCdef
  have hBC : ∀ I J (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
        ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass w := fun I J w hw => by
    have e : projOn (Probe.cellSet cg I) *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w) =
        (2 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w)) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w)) := by
      rw [hdbC]
      simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
      funext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, transferSquares_w4_smul _ hcm, norm_neg, norm_one,
      one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := hblock I J w hw
    have h0 := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w))
    have h0' := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w))
    have hq : 0 ≤ Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w := by
      have := transferSquares_wp_nonneg (4 / 3) d.mass hcm w
      positivity
    have e2 : 2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w = 2 * (Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w) := by
      have key : ∀ a b c n : ℝ, 2 * a * b / c * n = 2 * (a * b / c * n) := fun a b c n => by ring
      exact key _ _ _ _
    rw [e2]
    linarith
  have hgrid : ∀ (M : Matrix (Site l) (Site l) ℂ), (∀ I J, OpNormLe
      (projOn (Probe.cellSet cg I) * M * projOn (Probe.cellSet cg J))
      (S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) * (κ / d.m))) →
      GridNormLe cg ((k : ℝ) + 10) M (C * (κ / d.m)) := fun M hM I J => by
    have hpow : (1 + (Host.cellDist cg I J : ℝ)) ^ ((k : ℝ) + 10) =
        (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [hmdef]
      push_cast
      ring
    rw [hpow]
    have hg : 0 < (1 + (Host.cellDist cg I J : ℝ)) ^ m := by positivity
    refine tc_op_mono (by positivity) ?_ (hM I J)
    have e : S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) *
        (κ / d.m) = S 0 ^ 2 * (2 * Cg * (1 + An + D)) * (κ / d.m) /
          (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      have key : ∀ a b c e : ℝ, a * (b / e) * c = a * b * c / e := fun a b c e => by ring
      exact key _ _ _ _
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hρ) hg.le
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the entire restored sum
  have hent := hrest x (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) x
  have htop : ‖gB d Δ x x‖ ≤ Real.exp (5 * τ * T) := by
    have h := tc_entry_op (Real.exp_pos _).le (hsite x).2.1 x x
    have hx : x ∈ insert x (Sc (cg.cell x)) := Finset.mem_insert_self _ _
    simpa [projOn, diagonal_mul, mul_diagonal, hx] using h
  have hlo := (hsite x).2.2
  have hε1 : Real.exp (-Real.exp (2 * T)) ≤ Real.exp (-(2 * τ * T)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-Real.exp (2 * T)) * 2 ≤ Real.exp (-Real.exp (2 * T)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * τ * T)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have h3 := Real.add_one_le_exp (2 * T)
          have h4 : τ * T ≤ T := mul_le_of_le_one_left hT0.le (by linarith)
          linarith
  have hε2 : Real.exp (-(2 * τ * T)) / 2 ≤ Real.exp (5 * τ * T) := by
    have : Real.exp (-(2 * τ * T)) ≤ Real.exp (5 * τ * T) := Real.exp_le_exp.2 (by
      have := mul_pos hτ hT0; linarith)
    linarith [Real.exp_pos (-(2 * τ * T))]
  have him : |(gB d Δall x x).im - (gB d Δ x x).im| ≤ Real.exp (-Real.exp (2 * T)) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hent
  refine ⟨hcolx, fun I J v hv => ?_, ?_, hgrid _ fun I J => ?_, hgrid _ fun I J => ?_, ?_,
    Complex.im_le_norm _, ?_⟩
  · have e : projOn (Probe.cellSet cg I) *ᵥ (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v) =
        projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) := by
      rw [hdbC, sub_mulVec, mulVec_sub, neg_one_smul, sub_eq_add_neg]
    change wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
      (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v)) ≤ _
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, norm_neg, norm_one, one_mul]
    exact hblock I J v hv
  · intro I
    refine (transferSquares_loc cg hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB I).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hρ) 2)
    rw [hCdef]
    have : 0 ≤ 2 * Cg * (1 + An + D) := by positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact transferSquares_Q hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB _ _ _
      (by positivity) (hBC I J)
  · exact transferSquares_K hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB _ _ _
      (by positivity) (hBC I J)
  · rw [abs_le] at him
    linarith
  · have h3 : ‖gB d Δall x x‖ ≤ ‖gB d Δ x x‖ + Real.exp (-Real.exp (2 * T)) := by
      have := norm_le_norm_add_norm_sub' (gB d Δall x x) (gB d Δ x x)
      linarith [norm_sub_rev (gB d Δall x x) (gB d Δ x x)]
    linarith

end Anderson2D.Return

namespace Anderson2D.Return

/-- (10.15), (10.16) and (10.17) for the patch of the cell of `x` (§10.2.2), with `C_log` fixed
before the operator bound `A_n`: column bound `D_j√(y^b_x)`, cell bound `L_m p_IJ` with
`L_m = C_geom,m(1 + A_n + D_m)`, the squares `C_*ρ`, and the bounds of §10.2.3 on `G^b`, on a grid
whose arcs are labelled in cyclic order. -/
theorem transfer_patch' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj Cgeo : ℕ → ℝ, (∀ j, 0 < Cj j ∧ 0 < Cgeo j) ∧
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
      ∀ x : Site l,
        let db : RespData l := ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩
        (∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im) ∧
        (∀ I J, ∀ v : Site l → ℂ, (∀ a ∉ Probe.cellSet cg J, v a = 0) →
          wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (db.C *ᵥ v)) ≤
            Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6)) /
              (1 + (Host.cellDist cg I J : ℝ)) ^ (k + 10) * wNorm (4 / 3) d.mass v) ∧
        LocLe cg (fun z => (Real.sqrt d.h : ℂ) * (gB d (Δc (cg.cell x)) z z - d.G z z))
          (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (analyticQ db.G d.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (kMat db - kMat d) (C * (κ / d.m)) ∧
        Real.exp (-(2 * τ * T)) / 2 ≤ (gB d Δall x x).im ∧
        (gB d Δall x x).im ≤ ‖gB d Δall x x‖ ∧ ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T) := by
  obtain ⟨Cj, hCj, hcol⟩ := patch_column' κm κp clo chi hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  refine ⟨Cj, fun j => (2 * (κm + κp + 1) / κm) ^ (4 * j) +
    ((32 * Real.pi * max 1 κp / κm) ^ j + (1 + 2 * (κp + 1) / κm) ^ j) * 8 ^ j *
      (2 ^ (j ^ 2 + j + 1) + 1) / Cj j, fun j => ⟨hCj j, by have := hCj j; positivity⟩, ?_⟩
  intro k S hk hSmono hS1 q Hn b τ α Cpol cvol hq0 hq1 hHn hb hb2 hτ hτ' hα hατ hCpol hcv0 hcv1
  obtain ⟨Clog₁, hcolA⟩ := hcol k S hk hSmono hS1 q Hn b τ α Cpol cvol hq0 hq1 hHn hb hb2 hτ hτ'
    hα hατ hCpol hcv0 hcv1
  set Clog := max Clog₁ (max (max (Cpol / α) (71 / (100 * τ)))
    (max (|Real.log (4 * S (k + 10) ^ 4)| / (6 * α))
      ((Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ))) with hClog
  refine ⟨Clog, fun An hAn => ?_⟩
  obtain ⟨s, m₁, hs, hcol'⟩ := hcolA An hAn
  set m := k + 10 with hmdef
  clear_value m
  set D := Cj m * (1 + S m) ^ (2 * m + 6) with hDdef
  set base := 2 * (κm + κp + 1) / κm with hbase
  set cm := (32 * Real.pi * max 1 κp / κm) ^ m + (1 + 2 * (κp + 1) / κm) ^ m with hcmdef
  set Cg := base ^ (4 * m) + cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m with hCg
  have hS0 : 1 ≤ S 0 := hS1 0
  have hD0 : 0 < D := by have := hCj m; have := hS1 m; positivity
  have hCg0 : 0 < Cg := by have := hCj m; positivity
  refine ⟨S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)), s, max m₁ 1, by positivity, hs, ?_⟩
  intro l _ H Δall E d cg Δc Sc T κ hm hT hTp hvol hTH hox hoy hκ01 hsκ x db
  have hm1 : 1 ≤ d.m := (le_max_right _ _).trans hm
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have hC : ∀ C', C' ≤ Clog → C' * Real.log (Real.exp 1 * d.m) ≤ T := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h hlog) hT
  have hcolx := hcol' l H Δall E d cg Δc Sc T κ ((le_max_left _ _).trans hm)
    (hC _ (le_max_left _ _)) hTp hvol hTH hκ01 hsκ x
  have hτ1 : τ ≤ 1 / (1000 * ((k : ℝ) + 15)) := hτ'.trans (min_le_right _ _)
  have hτ1' : τ ≤ 1 / 1000 := hτ1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith)
  have hC1 : Cpol / α ≤ Clog :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC2 : 71 / (100 * τ) ≤ Clog :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hrest := fun u hu v => transferCells_restored hτ hτ1' hα hατ hCpol hcv1 hC1 hC2 hm1 hT hvol
    hTH (cg.cell x) u hu v
  obtain ⟨hT0, hK1, hKα, hcapK, h2α, hLbig, hαT, hαT0, hαhalf, hreg1, -, hε, -⟩ :=
    tc_num k S hS1 b τ α Cpol d.m T Clog hb2 hτ hτ' hα hατ hCpol hm1 hC1 hC2
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hT
  have herr := tc_err k hτ hτ1 hατ hT0
  rw [← hmdef] at hLbig hαT herr
  obtain ⟨hHs, hroot, hG, -, hβ, hcomp, -, ⟨-, hcap, -, hW⟩, -, -, -, hpatch, -, hsite⟩ := hTH
  set Δ := Δc (cg.cell x) with hΔdef
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hmpos : 0 < d.m := by linarith
  have hβpos : 0 < d.β := by rw [hβ]; positivity
  have hh : 0 < d.h := by rw [RespData.h]; positivity
  have hcm : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass
    have := hy a
    positivity
  -- the factorization `G^b = G − GS_bG`
  have hgB0 : gB d Δ ≠ 0 := fun h => by
    have := lt_of_lt_of_le (Real.exp_pos _) (hsite x).2.2
    rw [h] at this
    simp at this
  obtain ⟨hinv, hGi⟩ : IsUnit (1 + d.G * Δ).det ∧ d.G⁻¹ * d.G = 1 := by
    rw [hG]
    refine tc_inv _ Δ hroot.1 ?_
    rw [← hG]
    exact hgB0
  have hgB : gB d Δ = d.G - d.G * sB d Δ * d.G := by
    rw [tc_gB_eq d Δ hinv hGi, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  set E' := d.G * sB d Δ * d.G with hE'
  have hdC : d.C = Rmat d * d.G * Rmat d := tc_C d hβpos.le d.G
  have hdbC : RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ = d.C - Rmat d * E' * Rmat d := by
    rw [tc_C d hβpos.le, hgB, hdC, Matrix.mul_sub, Matrix.sub_mul]
  -- the two blocks of (10.16)
  set Kc := 8 ^ m * (2 ^ (m ^ 2 + 1) * (2 * S m) ^ m * S m ^ 2 + 1) with hKc
  have hKc0 : 0 ≤ Kc := by have := hS1 m; positivity
  have hop : ∀ i : Fin 4, ∀ q ≤ m, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) q E' * Rmat d) *ᵥ y) ≤
        Kc * wNorm (4 / 3) d.mass y := fun i q hq y =>
    tc_core (H := H) (E := E) d (fun z => Δc (cg.cell z)) (Sc (cg.cell x)) x m (by omega) S
      hSmono hS1 T α (d.m ^ Cpol) (Real.exp (τ * T)) (Real.exp (-(b * T)))
      (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))) hm1 hβ hHs hroot hG
      hcap
      (hpatch _).1 (hpatch _).2.1 (fun z => by rw [hmdef]; exact (hsite z).1) (hsite x).2 hK1 hKα
      (Real.exp_pos _).le (Real.exp_pos _) hcapK h2α hLbig hαT hαT0 hαhalf (Real.exp_pos _).le
      hreg1 hε herr i q hq y
  have hblock : ∀ I J (v : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, v a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) +
        wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) ≤
        Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass v := fun I J v hv => by
    have h1 := tc_cell_ref d cg hox hoy hκ hh hcomp hcm (4 * k) m (by omega) An hW I J v hv
    have h2 := tc_cell_geo d cg hox hoy hκ hh hcomp hcm E' m Kc hKc0 hop I J v hv
    set g : ℝ := (Host.cellDist cg I J : ℝ)
    have hg : 0 < (1 + g) ^ m := by positivity
    have hnv := transferSquares_wp_nonneg (4 / 3) d.mass hcm v
    have hb1 : 1 ≤ base := by
      rw [hbase, le_div_iff₀ hκm]
      linarith
    have hA : base ^ (4 * k) * An ≤ base ^ (4 * m) * An :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) hAn.le
    have hB : cm * Kc ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D := by
      have hc0 : 0 ≤ cm := by positivity
      have hQ : Kc ≤ 8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6)) :=
        mul_le_mul_of_nonneg_left (tc_const m (hS1 m)) (by positivity)
      have e : cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D =
          cm * (8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6))) := by
        have key : ∀ a b c e P : ℝ, e ≠ 0 → a * b * c / e * (e * P) = a * (b * (c * P)) :=
          fun a b c e P he => by rw [div_mul_eq_mul_div, div_eq_iff he]; ring
        rw [hDdef]
        exact key _ _ _ _ _ (hCj m).ne'
      rw [e]
      exact mul_le_mul_of_nonneg_left hQ hc0
    have hsum : base ^ (4 * k) * An + cm * Kc ≤ Cg * (1 + An + D) := by
      have hb0 : 0 ≤ base ^ (4 * m) := by positivity
      have hX : 0 ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m := by
        have := hCj m; positivity
      have e : Cg * (1 + An + D) = base ^ (4 * m) * (1 + An + D) +
          cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * (1 + An + D) := by rw [hCg, add_mul]
      have h3 := mul_le_mul_of_nonneg_left (by linarith : An ≤ 1 + An + D) hb0
      have h4 := mul_le_mul_of_nonneg_left (by linarith : D ≤ 1 + An + D) hX
      rw [e]
      exact (add_le_add hA hB).trans (add_le_add h3 h4)
    calc _ ≤ base ^ (4 * k) * An / (1 + g) ^ m * wNorm (4 / 3) d.mass v +
          cm * Kc / (1 + g) ^ m * wNorm (4 / 3) d.mass v := add_le_add h1 h2
      _ = (base ^ (4 * k) * An + cm * Kc) / (1 + g) ^ m * wNorm (4 / 3) d.mass v := by
          rw [← add_mul, ← add_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hg.le) hnv
  -- the charge and the sources of (10.17)
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hHs
  have hΔr : ∀ a b, (Δ a b).im = 0 := (hpatch _).1.2.1.2
  have hch := (hpatch (cg.cell x)).2.2
  have hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤
      S 0 * bNorm d (Real.exp (-(b * T))) (Δ *ᵥ u) := fun u =>
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsite x).1 0 _ ⟨u, 0, by rw [Pi.single_zero, add_zero]⟩).1 0 (Nat.zero_le _) d.G
          (Set.mem_insert _ _))
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · exact h.1.ge
  have hρ : 0 ≤ κ / d.m := by positivity
  set C := S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)) with hCdef
  have hBC : ∀ I J (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
        ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass w := fun I J w hw => by
    have e : projOn (Probe.cellSet cg I) *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w) =
        (2 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w)) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w)) := by
      rw [hdbC]
      simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
      funext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, transferSquares_w4_smul _ hcm, norm_neg, norm_one,
      one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := hblock I J w hw
    have h0 := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w))
    have h0' := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w))
    have hq : 0 ≤ Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w := by
      have := transferSquares_wp_nonneg (4 / 3) d.mass hcm w
      positivity
    have e2 : 2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w = 2 * (Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w) := by
      have key : ∀ a b c n : ℝ, 2 * a * b / c * n = 2 * (a * b / c * n) := fun a b c n => by ring
      exact key _ _ _ _
    rw [e2]
    linarith
  have hgrid : ∀ (M : Matrix (Site l) (Site l) ℂ), (∀ I J, OpNormLe
      (projOn (Probe.cellSet cg I) * M * projOn (Probe.cellSet cg J))
      (S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) * (κ / d.m))) →
      GridNormLe cg ((k : ℝ) + 10) M (C * (κ / d.m)) := fun M hM I J => by
    have hpow : (1 + (Host.cellDist cg I J : ℝ)) ^ ((k : ℝ) + 10) =
        (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [hmdef]
      push_cast
      ring
    rw [hpow]
    have hg : 0 < (1 + (Host.cellDist cg I J : ℝ)) ^ m := by positivity
    refine tc_op_mono (by positivity) ?_ (hM I J)
    have e : S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) *
        (κ / d.m) = S 0 ^ 2 * (2 * Cg * (1 + An + D)) * (κ / d.m) /
          (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      have key : ∀ a b c e : ℝ, a * (b / e) * c = a * b * c / e := fun a b c e => by ring
      exact key _ _ _ _
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hρ) hg.le
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the entire restored sum
  have hent := hrest x (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) x
  have htop : ‖gB d Δ x x‖ ≤ Real.exp (5 * τ * T) := by
    have h := tc_entry_op (Real.exp_pos _).le (hsite x).2.1 x x
    have hx : x ∈ insert x (Sc (cg.cell x)) := Finset.mem_insert_self _ _
    simpa [projOn, diagonal_mul, mul_diagonal, hx] using h
  have hlo := (hsite x).2.2
  have hε1 : Real.exp (-Real.exp (2 * T)) ≤ Real.exp (-(2 * τ * T)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-Real.exp (2 * T)) * 2 ≤ Real.exp (-Real.exp (2 * T)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * τ * T)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have h3 := Real.add_one_le_exp (2 * T)
          have h4 : τ * T ≤ T := mul_le_of_le_one_left hT0.le (by linarith)
          linarith
  have hε2 : Real.exp (-(2 * τ * T)) / 2 ≤ Real.exp (5 * τ * T) := by
    have : Real.exp (-(2 * τ * T)) ≤ Real.exp (5 * τ * T) := Real.exp_le_exp.2 (by
      have := mul_pos hτ hT0; linarith)
    linarith [Real.exp_pos (-(2 * τ * T))]
  have him : |(gB d Δall x x).im - (gB d Δ x x).im| ≤ Real.exp (-Real.exp (2 * T)) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hent
  refine ⟨hcolx, fun I J v hv => ?_, ?_, hgrid _ fun I J => ?_, hgrid _ fun I J => ?_, ?_,
    Complex.im_le_norm _, ?_⟩
  · have e : projOn (Probe.cellSet cg I) *ᵥ (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v) =
        projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) := by
      rw [hdbC, sub_mulVec, mulVec_sub, neg_one_smul, sub_eq_add_neg]
    change wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
      (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v)) ≤ _
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, norm_neg, norm_one, one_mul]
    exact hblock I J v hv
  · intro I
    refine (transferSquares_loc cg hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB I).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hρ) 2)
    rw [hCdef]
    have : 0 ≤ 2 * Cg * (1 + An + D) := by positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact transferSquares_Q hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB _ _ _
      (by positivity) (hBC I J)
  · exact transferSquares_K hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB _ _ _
      (by positivity) (hBC I J)
  · rw [abs_le] at him
    linarith
  · have h3 : ‖gB d Δall x x‖ ≤ ‖gB d Δ x x‖ + Real.exp (-Real.exp (2 * T)) := by
      have := norm_le_norm_add_norm_sub' (gB d Δall x x) (gB d Δ x x)
      linarith [norm_sub_rev (gB d Δall x x) (gB d Δ x x)]
    linarith

end Anderson2D.Return

namespace Anderson2D.Return

/-- (10.15), (10.16) and (10.17) for the patch of the cell of `x` (§10.2.2), with the constants
fixed before the exponents `b, τ, α` of the tests and the absorption of polynomials
`C₀ log(e𝔪) ≤ αT`, `C₀` fixed before the operator bound `A_n`: column bound `D_j√(y^b_x)`, cell
bound `L_m p_IJ` with `L_m = C_geom,m(1 + A_n + D_m)`, the squares `C_*ρ`, and the bounds of
§10.2.3 on `G^b`, on a grid whose arcs are labelled in cyclic order. -/
theorem transfer_patch'' (κm κp clo chi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp)
    (hc : 0 < clo ∧ clo ≤ chi) :
    ∃ Cj Cgeo : ℕ → ℝ, (∀ j, 0 < Cj j ∧ 0 < Cgeo j) ∧
    ∀ (k : ℕ) (S : ℕ → ℝ), 120 ≤ k → Monotone S → (∀ j, 1 ≤ S j) →
    ∀ q Hn Cpol cvol : ℝ, 0 ≤ q → q < 1 → 0 < Hn → 0 < Cpol → 0 < cvol → cvol ≤ 1 →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ C s m₀ : ℝ, 0 < C ∧ 0 < s ∧
    ∀ b τ α : ℝ, 0 < b → b ≤ 1 / 200 → 0 < τ →
      τ ≤ min (b / 200) (1 / (1000 * ((k : ℝ) + 15))) → 0 < α → α ≤ τ / 100 →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : Spatial.CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (T κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * T →
      T ≤ pVol l / 100 → pVol l ≤ cvol * d.m →
      TransferHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α T (d.m ^ Cpol) κ →
      (∀ t : ZMod l, (cg.cx (t + 1)).val = (cg.cx t).val ∨
        (cg.cx (t + 1)).val = ((cg.cx t).val + 1) % cg.k₁) →
      (∀ t : ZMod l, (cg.cy (t + 1)).val = (cg.cy t).val ∨
        (cg.cy (t + 1)).val = ((cg.cy t).val + 1) % cg.k₂) →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ x : Site l,
        let db : RespData l := ⟨d.m, d.β, gB d (Δc (cg.cell x)), d.ν⟩
        (∀ j ≤ k + 10, wNorm 4 d.mass (fun a => ((1 + d.rho a x) ^ j : ℝ) *
            ((Rmat d * gB d (Δc (cg.cell x))) *ᵥ Pi.single x 1) a) ≤
          Cj j * (1 + S j) ^ (2 * j + 6) * Real.sqrt (gB d (Δc (cg.cell x)) x x).im) ∧
        (∀ I J, ∀ v : Site l → ℂ, (∀ a ∉ Probe.cellSet cg J, v a = 0) →
          wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (db.C *ᵥ v)) ≤
            Cgeo (k + 10) * (1 + An + Cj (k + 10) * (1 + S (k + 10)) ^ (2 * (k + 10) + 6)) /
              (1 + (Host.cellDist cg I J : ℝ)) ^ (k + 10) * wNorm (4 / 3) d.mass v) ∧
        LocLe cg (fun z => (Real.sqrt d.h : ℂ) * (gB d (Δc (cg.cell x)) z z - d.G z z))
          (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (analyticQ db.G d.β - analyticQ d.G d.β) (C * (κ / d.m)) ∧
        GridNormLe cg ((k : ℝ) + 10) (kMat db - kMat d) (C * (κ / d.m)) ∧
        Real.exp (-(2 * τ * T)) / 2 ≤ (gB d Δall x x).im ∧
        (gB d Δall x x).im ≤ ‖gB d Δall x x‖ ∧ ‖gB d Δall x x‖ ≤ 2 * Real.exp (5 * τ * T) := by
  obtain ⟨Cj, hCj, hcol⟩ :=
    patch_column'' κm κp clo chi hκ hc
  have hκm : 0 < κm := hκ.1
  have hκp : 0 < κp := lt_of_lt_of_le hκ.1 hκ.2
  refine ⟨Cj, fun j => (2 * (κm + κp + 1) / κm) ^ (4 * j) +
    ((32 * Real.pi * max 1 κp / κm) ^ j + (1 + 2 * (κp + 1) / κm) ^ j) * 8 ^ j *
      (2 ^ (j ^ 2 + j + 1) + 1) / Cj j, fun j => ⟨hCj j, by have := hCj j; positivity⟩, ?_⟩
  intro k S hk hSmono hS1 q Hn Cpol cvol hq0 hq1 hHn hCpol hcv0 hcv1
  obtain ⟨C₁₀, hC₁₀, hcolA⟩ := hcol k S hk hSmono hS1 q Hn Cpol cvol hq0 hq1 hHn hCpol hcv0 hcv1
  obtain ⟨C₀, hC₀1, hC₀c, hC₀⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ C₁₀ ≤ C₀ ∧
      ∀ α τ : ℝ, 0 < α → α ≤ τ / 100 →
        max (max (Cpol / α) (71 / (100 * τ)))
          (max (|Real.log (4 * S (k + 10) ^ 4)| / (6 * α))
            ((Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ)) ≤ C₀ / α := by
    have h4 : (0 : ℝ) ≤ 4 ^ (k + 10) := by positivity
    have hZ := Real.log_nonneg (x := 2 * 4 ^ (k + 10) + S (k + 10) + 2)
      (by linarith [hS1 (k + 10)])
    have hY := abs_nonneg (Real.log (4 * S (k + 10) ^ 4))
    refine ⟨C₁₀ + Cpol + |Real.log (4 * S (k + 10) ^ 4)| +
      (Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1), by linarith, by linarith,
      fun α τ hα hατ => ?_⟩
    exact patch_absorb_max hα hατ (by linarith) (by linarith) hY (by linarith) (by linarith)
      (by linarith)
  refine ⟨C₀, hC₀1, fun An hAn => ?_⟩
  obtain ⟨s, m₁, hs, hcol'⟩ := hcolA An hAn
  set m := k + 10 with hmdef
  clear_value m
  set D := Cj m * (1 + S m) ^ (2 * m + 6) with hDdef
  set base := 2 * (κm + κp + 1) / κm with hbase
  set cm := (32 * Real.pi * max 1 κp / κm) ^ m + (1 + 2 * (κp + 1) / κm) ^ m with hcmdef
  set Cg := base ^ (4 * m) + cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m with hCg
  have hS0 : 1 ≤ S 0 := hS1 0
  have hD0 : 0 < D := by have := hCj m; have := hS1 m; positivity
  have hCg0 : 0 < Cg := by have := hCj m; positivity
  refine ⟨S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)), s, max m₁ 1, by positivity, hs, ?_⟩
  intro b τ α hb hb2 hτ hτ' hα hατ l _ H Δall E d cg Δc Sc T κ hm hT₀ hTp hvol hTH hox hoy
    hκ01 hsκ x db
  have hm1 : 1 ≤ d.m := (le_max_right _ _).trans hm
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  set Clog : ℝ := max (max (Cpol / α) (71 / (100 * τ)))
    (max (|Real.log (4 * S (k + 10) ^ 4)| / (6 * α))
      ((Real.log (2 * 4 ^ (k + 10) + S (k + 10) + 2) + 1) / τ)) with hClog
  have hT : Clog * Real.log (Real.exp 1 * d.m) ≤ T :=
    patch_absorb hα hm1 (by have h := hC₀ α τ hα hατ; rwa [hmdef] at h) hT₀
  have hcolx := hcol' b τ α hb hb2 hτ hτ' hα hατ l H Δall E d cg Δc Sc T κ
    ((le_max_left _ _).trans hm) ((mul_le_mul_of_nonneg_right hC₀c hlog).trans hT₀) hTp hvol hTH
    hκ01 hsκ x
  have hτ1 : τ ≤ 1 / (1000 * ((k : ℝ) + 15)) := hτ'.trans (min_le_right _ _)
  have hτ1' : τ ≤ 1 / 1000 := hτ1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith)
  have hC1 : Cpol / α ≤ Clog := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : 71 / (100 * τ) ≤ Clog := (le_max_right _ _).trans (le_max_left _ _)
  have hrest := fun u hu v => transferCells_restored hτ hτ1' hα hατ hCpol hcv1 hC1 hC2 hm1 hT hvol
    hTH (cg.cell x) u hu v
  obtain ⟨hT0, hK1, hKα, hcapK, h2α, hLbig, hαT, hαT0, hαhalf, hreg1, -, hε, -⟩ :=
    tc_num k S hS1 b τ α Cpol d.m T Clog hb2 hτ hτ' hα hατ hCpol hm1 hC1 hC2
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hT
  have herr := tc_err k hτ hτ1 hατ hT0
  rw [← hmdef] at hLbig hαT herr
  obtain ⟨hHs, hroot, hG, -, hβ, hcomp, -, ⟨-, hcap, -, hW⟩, -, -, -, hpatch, -, hsite⟩ := hTH
  set Δ := Δc (cg.cell x) with hΔdef
  have hy : ∀ a, 0 < d.y a := hroot.2.2
  have hmpos : 0 < d.m := by linarith
  have hβpos : 0 < d.β := by rw [hβ]; positivity
  have hh : 0 < d.h := by rw [RespData.h]; positivity
  have hcm : ∀ a, 0 < d.mass a := fun a => by
    unfold RespData.mass
    have := hy a
    positivity
  -- the factorization `G^b = G − GS_bG`
  have hgB0 : gB d Δ ≠ 0 := fun h => by
    have := lt_of_lt_of_le (Real.exp_pos _) (hsite x).2.2
    rw [h] at this
    simp at this
  obtain ⟨hinv, hGi⟩ : IsUnit (1 + d.G * Δ).det ∧ d.G⁻¹ * d.G = 1 := by
    rw [hG]
    refine tc_inv _ Δ hroot.1 ?_
    rw [← hG]
    exact hgB0
  have hgB : gB d Δ = d.G - d.G * sB d Δ * d.G := by
    rw [tc_gB_eq d Δ hinv hGi, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  set E' := d.G * sB d Δ * d.G with hE'
  have hdC : d.C = Rmat d * d.G * Rmat d := tc_C d hβpos.le d.G
  have hdbC : RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ = d.C - Rmat d * E' * Rmat d := by
    rw [tc_C d hβpos.le, hgB, hdC, Matrix.mul_sub, Matrix.sub_mul]
  -- the two blocks of (10.16)
  set Kc := 8 ^ m * (2 ^ (m ^ 2 + 1) * (2 * S m) ^ m * S m ^ 2 + 1) with hKc
  have hKc0 : 0 ≤ Kc := by have := hS1 m; positivity
  have hop : ∀ i : Fin 4, ∀ q ≤ m, ∀ y : Site l → ℂ,
      wNorm 4 d.mass ((Rmat d * derIter (chord (ellOf d) i) q E' * Rmat d) *ᵥ y) ≤
        Kc * wNorm (4 / 3) d.mass y := fun i q hq y =>
    tc_core (H := H) (E := E) d (fun z => Δc (cg.cell z)) (Sc (cg.cell x)) x m (by omega) S
      hSmono hS1 T α (d.m ^ Cpol) (Real.exp (τ * T)) (Real.exp (-(b * T)))
      (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))) hm1 hβ hHs hroot hG
      hcap
      (hpatch _).1 (hpatch _).2.1 (fun z => by rw [hmdef]; exact (hsite z).1) (hsite x).2 hK1 hKα
      (Real.exp_pos _).le (Real.exp_pos _) hcapK h2α hLbig hαT hαT0 hαhalf (Real.exp_pos _).le
      hreg1 hε herr i q hq y
  have hblock : ∀ I J (v : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, v a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v)) +
        wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) ≤
        Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass v := fun I J v hv => by
    have h1 := tc_cell_ref d cg hox hoy hκ hh hcomp hcm (4 * k) m (by omega) An hW I J v hv
    have h2 := tc_cell_geo d cg hox hoy hκ hh hcomp hcm E' m Kc hKc0 hop I J v hv
    set g : ℝ := (Host.cellDist cg I J : ℝ)
    have hg : 0 < (1 + g) ^ m := by positivity
    have hnv := transferSquares_wp_nonneg (4 / 3) d.mass hcm v
    have hb1 : 1 ≤ base := by
      rw [hbase, le_div_iff₀ hκm]
      linarith
    have hA : base ^ (4 * k) * An ≤ base ^ (4 * m) * An :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) hAn.le
    have hB : cm * Kc ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D := by
      have hc0 : 0 ≤ cm := by positivity
      have hQ : Kc ≤ 8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6)) :=
        mul_le_mul_of_nonneg_left (tc_const m (hS1 m)) (by positivity)
      have e : cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * D =
          cm * (8 ^ m * ((2 ^ (m ^ 2 + m + 1) + 1) * (1 + S m) ^ (2 * m + 6))) := by
        have key : ∀ a b c e P : ℝ, e ≠ 0 → a * b * c / e * (e * P) = a * (b * (c * P)) :=
          fun a b c e P he => by rw [div_mul_eq_mul_div, div_eq_iff he]; ring
        rw [hDdef]
        exact key _ _ _ _ _ (hCj m).ne'
      rw [e]
      exact mul_le_mul_of_nonneg_left hQ hc0
    have hsum : base ^ (4 * k) * An + cm * Kc ≤ Cg * (1 + An + D) := by
      have hb0 : 0 ≤ base ^ (4 * m) := by positivity
      have hX : 0 ≤ cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m := by
        have := hCj m; positivity
      have e : Cg * (1 + An + D) = base ^ (4 * m) * (1 + An + D) +
          cm * 8 ^ m * (2 ^ (m ^ 2 + m + 1) + 1) / Cj m * (1 + An + D) := by rw [hCg, add_mul]
      have h3 := mul_le_mul_of_nonneg_left (by linarith : An ≤ 1 + An + D) hb0
      have h4 := mul_le_mul_of_nonneg_left (by linarith : D ≤ 1 + An + D) hX
      rw [e]
      exact (add_le_add hA hB).trans (add_le_add h3 h4)
    calc _ ≤ base ^ (4 * k) * An / (1 + g) ^ m * wNorm (4 / 3) d.mass v +
          cm * Kc / (1 + g) ^ m * wNorm (4 / 3) d.mass v := add_le_add h1 h2
      _ = (base ^ (4 * k) * An + cm * Kc) / (1 + g) ^ m * wNorm (4 / 3) d.mass v := by
          rw [← add_mul, ← add_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hg.le) hnv
  -- the charge and the sources of (10.17)
  have hGs : d.Gᵀ = d.G := by rw [hG]; exact transferSquares_G_symm hHs
  have hΔr : ∀ a b, (Δ a b).im = 0 := (hpatch _).1.2.1.2
  have hch := (hpatch (cg.cell x)).2.2
  have hsrc : ∀ u, wNorm 4 d.mass ((Rmat d * d.G) *ᵥ (Δ *ᵥ u)) ≤
      S 0 * bNorm d (Real.exp (-(b * T))) (Δ *ᵥ u) := fun u =>
    le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (((hsite x).1 0 _ ⟨u, 0, by rw [Pi.single_zero, add_zero]⟩).1 0 (Nat.zero_le _) d.G
          (Set.mem_insert _ _))
  have hκ0 : 0 ≤ κ := by
    rcases hκ01 with h | h
    · linarith
    · exact h.1.ge
  have hρ : 0 ≤ κ / d.m := by positivity
  set C := S 0 ^ 2 * (1 + 2 * Cg * (1 + An + D)) with hCdef
  have hBC : ∀ I J (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg J, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
        ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w)) ≤
        2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
          wNorm (4 / 3) d.mass w := fun I J w hw => by
    have e : projOn (Probe.cellSet cg I) *ᵥ ((RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ + d.C) *ᵥ w) =
        (2 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w)) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w)) := by
      rw [hdbC]
      simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub]
      funext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, transferSquares_w4_smul _ hcm, norm_neg, norm_one,
      one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := hblock I J w hw
    have h0 := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ w))
    have h0' := transferSquares_w4_nonneg d.mass hcm
      (projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ w))
    have hq : 0 ≤ Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w := by
      have := transferSquares_wp_nonneg (4 / 3) d.mass hcm w
      positivity
    have e2 : 2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w = 2 * (Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m *
        wNorm (4 / 3) d.mass w) := by
      have key : ∀ a b c n : ℝ, 2 * a * b / c * n = 2 * (a * b / c * n) := fun a b c n => by ring
      exact key _ _ _ _
    rw [e2]
    linarith
  have hgrid : ∀ (M : Matrix (Site l) (Site l) ℂ), (∀ I J, OpNormLe
      (projOn (Probe.cellSet cg I) * M * projOn (Probe.cellSet cg J))
      (S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) * (κ / d.m))) →
      GridNormLe cg ((k : ℝ) + 10) M (C * (κ / d.m)) := fun M hM I J => by
    have hpow : (1 + (Host.cellDist cg I J : ℝ)) ^ ((k : ℝ) + 10) =
        (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [hmdef]
      push_cast
      ring
    rw [hpow]
    have hg : 0 < (1 + (Host.cellDist cg I J : ℝ)) ^ m := by positivity
    refine tc_op_mono (by positivity) ?_ (hM I J)
    have e : S 0 ^ 2 * (2 * Cg * (1 + An + D) / (1 + (Host.cellDist cg I J : ℝ)) ^ m) *
        (κ / d.m) = S 0 ^ 2 * (2 * Cg * (1 + An + D)) * (κ / d.m) /
          (1 + (Host.cellDist cg I J : ℝ)) ^ m := by
      have key : ∀ a b c e : ℝ, a * (b / e) * c = a * b * c / e := fun a b c e => by ring
      exact key _ _ _ _
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hρ) hg.le
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- the entire restored sum
  have hent := hrest x (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) x
  have htop : ‖gB d Δ x x‖ ≤ Real.exp (5 * τ * T) := by
    have h := tc_entry_op (Real.exp_pos _).le (hsite x).2.1 x x
    have hx : x ∈ insert x (Sc (cg.cell x)) := Finset.mem_insert_self _ _
    simpa [projOn, diagonal_mul, mul_diagonal, hx] using h
  have hlo := (hsite x).2.2
  have hε1 : Real.exp (-Real.exp (2 * T)) ≤ Real.exp (-(2 * τ * T)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-Real.exp (2 * T)) * 2 ≤ Real.exp (-Real.exp (2 * T)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * τ * T)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have h3 := Real.add_one_le_exp (2 * T)
          have h4 : τ * T ≤ T := mul_le_of_le_one_left hT0.le (by linarith)
          linarith
  have hε2 : Real.exp (-(2 * τ * T)) / 2 ≤ Real.exp (5 * τ * T) := by
    have : Real.exp (-(2 * τ * T)) ≤ Real.exp (5 * τ * T) := Real.exp_le_exp.2 (by
      have := mul_pos hτ hT0; linarith)
    linarith [Real.exp_pos (-(2 * τ * T))]
  have him : |(gB d Δall x x).im - (gB d Δ x x).im| ≤ Real.exp (-Real.exp (2 * T)) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hent
  refine ⟨hcolx, fun I J v hv => ?_, ?_, hgrid _ fun I J => ?_, hgrid _ fun I J => ?_, ?_,
    Complex.im_le_norm _, ?_⟩
  · have e : projOn (Probe.cellSet cg I) *ᵥ (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v) =
        projOn (Probe.cellSet cg I) *ᵥ (d.C *ᵥ v) +
          (-1 : ℂ) • (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * E' * Rmat d) *ᵥ v)) := by
      rw [hdbC, sub_mulVec, mulVec_sub, neg_one_smul, sub_eq_add_neg]
    change wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ
      (RespData.C ⟨d.m, d.β, gB d Δ, d.ν⟩ *ᵥ v)) ≤ _
    rw [e]
    refine (transferSquares_w4_add _ hcm _ _).trans ?_
    rw [transferSquares_w4_smul _ hcm, norm_neg, norm_one, one_mul]
    exact hblock I J v hv
  · intro I
    refine (transferSquares_loc cg hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB I).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hρ) 2)
    rw [hCdef]
    have : 0 ≤ 2 * Cg * (1 + An + D) := by positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact transferSquares_Q hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB _ _ _
      (by positivity) (hBC I J)
  · exact transferSquares_K hmpos hβpos hy hGs hΔr (by positivity) hsrc hch hgB _ _ _
      (by positivity) (hBC I J)
  · rw [abs_le] at him
    linarith
  · have h3 : ‖gB d Δall x x‖ ≤ ‖gB d Δ x x‖ + Real.exp (-Real.exp (2 * T)) := by
      have := norm_le_norm_add_norm_sub' (gB d Δall x x) (gB d Δ x x)
      linarith [norm_sub_rev (gB d Δall x x) (gB d Δ x x)]
    linarith

end Anderson2D.Return
