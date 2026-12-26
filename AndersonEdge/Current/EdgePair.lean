module

public import AndersonEdge.Current.EdgeReduce

/-!
# The second variations of `E₂` (§52.4)

The drift of `½E₂` for a function that is `1`-Lipschitz for the torus distance is at most
`C V (1 + J)` where the tests hold.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial Anderson2D.Native

noncomputable section

namespace AndersonEdge.Current

variable {L : ℕ} [NeZero L]

/-! ### Cauchy–Schwarz and powers -/

/-- Cauchy–Schwarz for real families on a finite type. -/
private lemma vp_cs {κ : Type*} [Fintype κ] (a b : κ → ℝ) :
    ∑ p, a p * b p ≤ Real.sqrt (∑ p, a p ^ 2) * Real.sqrt (∑ p, b p ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `(1 + r)^N ≤ 2^N(1 + r^N)` for `0 ≤ r`. -/
private lemma vp_one_add_pow (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  rcases le_or_gt r 1 with h | h
  · calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + r ^ N) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr N])
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * r ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + r ^ N) := by gcongr; linarith

/-! ### The regularized state -/

section Resp

variable (d : RespData L)

/-- `|𝒬_wk| = c_k D_wk`. -/
private lemma vp_Qd_norm (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (w k : Site L) :
    ‖d.Qd w k‖ = d.mass k * d.D w k := by
  have hβ : d.β = d.m * d.h := by simp only [RespData.h]; field_simp
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hC : ‖d.C w k‖ ^ 2 = d.β ^ 2 * d.y w * d.y k * ‖d.G w k‖ ^ 2 := by
    simp only [RespData.C, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hy w).le, Real.sq_sqrt (hy k).le]
    ring
  have hyw := (hy w).ne'
  have hyk := (hy k).ne'
  simp only [RespData.Qd, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hβ0, abs_of_pos (div_pos (hy k) (hy w))]
  simp only [RespData.D, RespData.mass]
  rw [hC, hβ]
  have := hm.ne'
  have := hh.ne'
  field_simp

/-- `D_ab = D_ba` for a symmetric `G`. -/
private lemma vp_D_symm (hGs : ∀ i k, d.G k i = d.G i k) (a b : Site L) :
    d.D a b = d.D b a := by
  simp only [RespData.D, RespData.C, Matrix.of_apply, hGs a b]
  ring_nf

/-- The active block of `𝒯` is `C`. -/
private lemma vp_TC (Y δ : ℝ) (a : Site L → ℝ) (hβ : 0 ≤ d.β) (x z : Site L) :
    ctTwo Y δ a d (Sum.inl x) (Sum.inl z) = d.C x z := by
  simp only [ctTwo, twoW, twoSite, RespData.C, Matrix.of_apply, Sum.elim_inl, id]
  rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
  have h : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  push_cast
  linear_combination ((Real.sqrt (d.y x) : ℂ) * d.G x z * (Real.sqrt (d.y z) : ℂ)) * h

/-- The columns of `μ_kx = −u_k(x)/√(𝔪c_k)`: `∑_x c_x|μ_kx|² ≤ q'²J₀/𝔪²`, by duality from the
bound `q'` of `𝒮ᵀ` in the `√(βy²)`-weights. -/
private lemma vp_col (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a)
    (hDs : ∀ a b, d.D a b = d.D b a) {q' J₀ : ℝ} (hq' : 0 ≤ q')
    (hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J₀)
    (h4 : ∀ b : Site L → ℂ, ∑ j, ‖∑ x, b x * d.ξ j x‖ ^ 2 ≤
      q' ^ 2 * ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2)) (k : Site L) :
    ∑ x, d.mass x * ‖((-(1 / Real.sqrt (d.m * d.mass k)) : ℝ) : ℂ) * d.u k x‖ ^ 2 ≤
      q' ^ 2 * J₀ / d.m ^ 2 := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hβ : ∀ a, d.β * d.y a ^ 2 = d.m * d.mass a := fun a => by
    simp only [RespData.mass, RespData.h]; field_simp
  have hs : ∀ a, 0 < Real.sqrt (d.m * d.mass a) := fun a => Real.sqrt_pos.2 (mul_pos hm (hc a))
  have hs2 : ∀ a, Real.sqrt (d.m * d.mass a) ^ 2 = d.m * d.mass a := fun a =>
    Real.sq_sqrt (mul_pos hm (hc a)).le
  set V : Site L → ℂ := fun x => ∑ w, d.S x w * d.Qd w k with hV
  have hZ : ∀ j (v : Site L → ℂ), ∑ z, v z * d.Zdir j z =
      v j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
    intro j v
    simp [RespData.Zdir]
  have hu : ∀ x, d.u k x = -(V x * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ)) := fun x => by
    simp only [RespData.u, Pi.neg_apply, Matrix.mulVec, dotProduct, hZ, hV, Matrix.mul_apply]
  have hξ : ∀ j x, d.ξ j x = d.S x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) :=
    fun j x => by simp only [RespData.ξ, Matrix.mulVec, dotProduct, hZ]
  set X := ∑ x, d.m * d.mass x * ‖V x‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => by have := hc x; positivity
  set b : Site L → ℂ := fun x => ((d.m * d.mass x : ℝ) : ℂ) * starRingEnd ℂ (V x) with hb
  have hbV : ((X : ℝ) : ℂ) = ∑ x, b x * V x := by
    rw [hX]; push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hb]; simp only
    rw [mul_assoc (((d.m * d.mass x : ℝ)) : ℂ), Complex.conj_mul']
    push_cast
    ring
  have hswap : ∑ x, b x * V x = ∑ w, (∑ x, b x * d.ξ w x) *
      (((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k := by
    simp only [hV, hξ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    have h1 : ((1 / Real.sqrt (d.m * d.mass w) : ℝ) : ℂ) *
        ((Real.sqrt (d.m * d.mass w) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel (hs w).ne', Complex.ofReal_one]
    linear_combination (-(b x * d.S x w * d.Qd w k)) * h1
  have hα : ∑ w, ‖∑ x, b x * d.ξ w x‖ ^ 2 ≤ q' ^ 2 * X := by
    refine (h4 b).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hβ x, hb]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    rw [abs_of_pos hm, abs_of_pos (hc x)]
    have := (mul_pos hm (hc x)).ne'
    field_simp
  have hγ : ∑ w, ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖ ^ 2 ≤
      d.m * d.mass k ^ 2 * J₀ := by
    calc ∑ w, ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖ ^ 2 =
        d.m * d.mass k ^ 2 * ∑ w, d.mass w * d.D k w ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs w), mul_pow, hs2,
            vp_Qd_norm d hm hh hy, hDs w k]
          ring
      _ ≤ d.m * d.mass k ^ 2 * J₀ :=
          mul_le_mul_of_nonneg_left (hJ0 k) (by have := hc k; positivity)
  have hXle : X ≤ q' * Real.sqrt X * Real.sqrt (d.m * d.mass k ^ 2 * J₀) := by
    have e : X = ‖((X : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    refine (le_of_eq e).trans ?_
    rw [hbV, hswap]
    refine (norm_sum_le _ _).trans ?_
    have hcs := vp_cs (fun w => ‖∑ x, b x * d.ξ w x‖)
      (fun w => ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖)
    calc ∑ w, ‖(∑ x, b x * d.ξ w x) * (((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖
        = ∑ w, ‖∑ x, b x * d.ξ w x‖ * ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖ :=
          Finset.sum_congr rfl fun w _ => by rw [mul_assoc, norm_mul]
      _ ≤ _ := hcs
      _ ≤ Real.sqrt (q' ^ 2 * X) * Real.sqrt (d.m * d.mass k ^ 2 * J₀) :=
          mul_le_mul (Real.sqrt_le_sqrt hα) (Real.sqrt_le_sqrt hγ) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = q' * Real.sqrt X * Real.sqrt (d.m * d.mass k ^ 2 * J₀) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq']
  have hX2 : X ≤ q' ^ 2 * (d.m * d.mass k ^ 2 * J₀) := by
    rcases (Real.sqrt_nonneg X).eq_or_lt with h0 | hpos
    · rw [eq_comm, Real.sqrt_eq_zero hX0] at h0
      rw [h0]
      have := hc k
      have hJ00 : 0 ≤ J₀ := (Finset.sum_nonneg fun b _ =>
        mul_nonneg (hc b).le (sq_nonneg _)).trans (hJ0 k)
      positivity
    · have h1 : Real.sqrt X ≤ q' * Real.sqrt (d.m * d.mass k ^ 2 * J₀) := by
        have := Real.mul_self_sqrt hX0
        nlinarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt] at h2
      · exact h2
      · have := hc k
        have hJ00 : 0 ≤ J₀ := (Finset.sum_nonneg fun b _ =>
          mul_nonneg (hc b).le (sq_nonneg _)).trans (hJ0 k)
        positivity
  have hterm : ∀ x, d.mass x * ‖((-(1 / Real.sqrt (d.m * d.mass k)) : ℝ) : ℂ) * d.u k x‖ ^ 2 =
      d.m * d.mass x * ‖V x‖ ^ 2 / (d.m * (d.m * d.mass k) ^ 2) := fun x => by
    simp only [hu x, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.2 (hs k))]
    rw [mul_pow, mul_pow, div_pow, one_pow, hs2 k]
    have := hm.ne'
    have := (hc k).ne'
    field_simp
  simp only [hterm, ← Finset.sum_div]
  rw [← hX, div_le_div_iff₀ (by have := hc k; positivity) (by positivity)]
  have := hc k
  calc X * d.m ^ 2 ≤ q' ^ 2 * (d.m * d.mass k ^ 2 * J₀) * d.m ^ 2 :=
        mul_le_mul_of_nonneg_right hX2 (by positivity)
    _ = q' ^ 2 * J₀ * (d.m * (d.m * d.mass k) ^ 2) := by ring

/-- The packing of the cells around a site, with the decay power `4`. -/
private lemma vp_pack (G : CellGrid L) {κm κp : ℝ} (hG : G.Comparable κm κp (1 / Real.sqrt d.h))
    (b : Site L) :
    ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤
      ∑ I, (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d {b} x)) ^ (-(4 : ℝ)) := by
  refine Finset.sum_le_sum fun U _ => ?_
  obtain ⟨a1, len1, hl1, -, hiff1, -⟩ := hG.1 U.1
  obtain ⟨a2, len2, hl2, -, hiff2, -⟩ := hG.2 U.2
  have hx0 : G.cell (a1, a2) = U := by
    simp only [CellGrid.cell]
    rw [(hiff1 a1).2 (by simp [hl1]), (hiff2 a2).2 (by simp [hl2])]
  have hne : (cellSet G U).Nonempty := ⟨(a1, a2), Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
  obtain ⟨x0, hx0m, hx0e⟩ := Finset.exists_mem_eq_inf' hne (d.rho b)
  have hrs : rhoSet d (cellSet G U) b = d.rho b x0 := by
    unfold rhoSet
    simp only [hne, ↓reduceDIte]
    exact hx0e
  have hx0c : G.cell x0 = U := (Finset.mem_filter.1 hx0m).2
  have hrs1 : rhoSet d {b} x0 = d.rho b x0 := by
    unfold rhoSet
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton]
    exact detect_rho_comm d x0 b
  set M := ⨅ x : {x // G.cell x = U}, (1 + 1 * rhoSet d {b} x) with hM
  have hM1 : 1 ≤ M := by
    have : Nonempty {x // G.cell x = U} := ⟨⟨x0, hx0c⟩⟩
    exact le_ciInf fun x => by have := detect_rhoSet_nonneg d {b} x; linarith
  have hMle : M ≤ 1 + rhoSet d (cellSet G U) b := by
    refine (ciInf_le (Finite.bddBelow_range _) ⟨x0, hx0c⟩).trans (le_of_eq ?_)
    simp only [one_mul, hrs1, hrs]
  have e : M ^ (-(4 : ℝ)) = 1 / M ^ 4 := by
    rw [Real.rpow_neg (by linarith), one_div]
    norm_cast
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hMle 4)

/-- `∑_b c_b(1 + ρ_ab)^{4n}D_ab² ≤ 2^{4n}(J₀ + J_{2n})`. -/
private lemma vp_Jn (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (n : ℕ) {Cn : ℝ}
    (hJ : d.J 0 + d.J (2 * n) ≤ Cn) (a : Site L) :
    ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ 2 ^ (4 * n) * Cn := by
  have hc : ∀ b, 0 ≤ d.mass b := fun b => (mul_pos hh (pow_pos (hy b) 2)).le
  have h0 : ∑ b, d.mass b * d.D a b ^ 2 ≤ d.J 0 := by
    unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) a)
    simp
  have h2 : ∑ b, d.mass b * d.rho a b ^ (4 * n) * d.D a b ^ 2 ≤ d.J (2 * n) := by
    unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) a)
    simp only [show 2 * (2 * n) = 4 * n by ring]
  calc ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤
      ∑ b, 2 ^ (4 * n) * (d.mass b * d.D a b ^ 2 +
        d.mass b * d.rho a b ^ (4 * n) * d.D a b ^ 2) := Finset.sum_le_sum fun b _ => by
        have h1 := vp_one_add_pow (d.rho a b) (detect_rho_nonneg d a b) (4 * n)
        have h3 := mul_nonneg (hc b) (sq_nonneg (d.D a b))
        calc d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 =
            (1 + d.rho a b) ^ (4 * n) * (d.mass b * d.D a b ^ 2) := by ring
          _ ≤ 2 ^ (4 * n) * (1 + d.rho a b ^ (4 * n)) * (d.mass b * d.D a b ^ 2) :=
              mul_le_mul_of_nonneg_right h1 h3
          _ = _ := by ring
    _ = 2 ^ (4 * n) * ((∑ b, d.mass b * d.D a b ^ 2) +
        ∑ b, d.mass b * d.rho a b ^ (4 * n) * d.D a b ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ (4 * n) * Cn := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Resp

/-! ### The variation bound -/

/-- The second variations of (40.14) of the bulk paper: where the tests hold,
`∑_k (½D²_{−ξ_k} − ½D²_{−Z_k}) ≤ C V (1 + J)` for every `f` that is `1`-Lipschitz for the torus
distance. -/
theorem edge_pair (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      EdgeTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ∑ j, (variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
            (-(ctSt Y E δ γ v₀ a s Z).ξ j) f -
          variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
            (-(ctSt Y E δ γ v₀ a s Z).Zdir j) f) ≤
          Cst * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) := by
  obtain ⟨C1, hC1, hD⟩ := edge_drift q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨C2, hC2, hJ⟩ := edge_joint q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨Cp, hCp, hpack⟩ := probe_cellPacking κm κp 1 4 hκ (by norm_num)
  have hκp : 0 ≤ κp := hκ.1.le.trans hκ.2
  have hCn := hC.2
  have hq1 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith [hq.2])
  set Jn : ℝ := 2 ^ (4 * n) * Cn with hJn
  set A : ℝ := Cn * ((1 + Cp) / 2 * Real.sqrt ((1 + Cp) / 2)) with hA
  set R : ℝ := C1 + ((1 - q)⁻¹) ^ 2 * Jn with hR
  have hJn0 : 0 < Jn := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hK0 : 0 ≤ variationPair_K Jn Jn A Cp κp := by unfold variationPair_K; positivity
  refine ⟨(Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) * C2, by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  obtain ⟨-, -, -, hv4, hv5, -⟩ := hD L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT
    hG hL
  have hJ' := hJ L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT hG hL
  obtain ⟨hTs, hIm, -, hcon, hcol⟩ := ct_full Y E δ γ s (v₀ + Y⁻¹ • Z) a hY hδ hγ ha
  obtain ⟨-, -, -, hT4, hCW⟩ := hT
  set d := ctSt Y E δ γ v₀ a s Z with hd
  set T := ctTwo Y δ a d with hTdef
  obtain ⟨-, -, hy, hGs, -, hdet⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  have hy' : ∀ x, 0 < d.y x := hy
  have hdet' : IsUnit (1 - d.Qd).det := hdet
  have hm : d.m = 1 / γ := by rw [hd]; simp only [ctSt, ctRegState]
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh0 : 0 < d.h := by simp only [RespData.h]; positivity
  have hmh : d.m * d.h = d.β := by simp only [RespData.h]; field_simp
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos hh0 (pow_pos (hy' x) 2)
  have hsym : ∀ i j, T i j = T j i := fun i j => by
    have h := congrFun (congrFun hTs j) i
    rw [Matrix.transpose_apply] at h
    exact h
  have hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ) := by
    intro i j
    have := congrFun (congrFun hIm i) j
    simp only [of_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def] at this
    exact this.symm
  have hcon' : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := hcon
  have hcol' : ∀ x, ∑ i, ‖T i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 := hcol
  have hv4' : ∀ b : Site L → ℂ, ∑ j, ‖∑ x, b x * d.ξ j x‖ ^ 2 ≤
      (1 - q)⁻¹ ^ 2 * ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2) := hv4
  have hv5' : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ C1 / d.m := hv5
  have hDs := vp_D_symm d hGs
  have hTC : ∀ x z, T (Sum.inl x) (Sum.inl z) = d.C x z := vp_TC d Y δ a hβ0.le
  have hG' : G.Comparable κm κp (1 / Real.sqrt d.h) := hG
  have hcell : ∀ a b, G.cell a = G.cell b → d.rho a b ≤ κp := fun a' b' h =>
    detect_cell_diam d G κm κp hG' hh0 a' b' h
  have hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Cp := fun b => by
    refine (vp_pack d G hG' b).trans ((hpack L d G {b} 1 hh0 (Finset.singleton_nonempty b)
      one_pos le_rfl hG' fun a' ha' b' hb' => ?_).trans (by simp))
    rw [Finset.mem_singleton] at ha' hb'
    simp [ha', hb', RespData.rho, torusDist_self]
  have hJnb : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ Jn :=
    vp_Jn d hh0 hy' n hT4
  have hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ Jn := fun a' =>
    le_trans (Finset.sum_le_sum fun b _ => by
      have := mul_nonneg (hc b).le (sq_nonneg (d.D a' b))
      have h1 : 1 ≤ (1 + d.rho a' b) ^ (4 * n) :=
        one_le_pow₀ (by linarith [detect_rho_nonneg d a' b])
      nlinarith) (hJnb a')
  have hL4 := variationPair_L4 (d := d) (G := G) T hsym hopt hTC hh0 hy' n (by omega) hCn.le
    hCW hΛ
  have hℓ0 : 0 ≤ 1 / Real.sqrt d.h := by positivity
  have hfl : ∀ a b, |f a - f b| ≤ 1 / Real.sqrt d.h * d.rho a b := fun a' b' => by
    have e : 1 / Real.sqrt d.h * d.rho a' b' = torusDist a' b' := by
      simp only [RespData.rho]
      have := (Real.sqrt_pos.2 hh0).ne'
      field_simp
    rw [e]
    exact hf a' b'
  have hS : d.S = 1 + d.S * d.Qd := by
    have h1 : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet'
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    rw [← h1]
    abel
  have hZ : ∀ j, -d.Zdir j = variationPair_dir j (-(1 / Real.sqrt (d.m * d.mass j))) :=
    fun j => by
      funext x
      simp only [Pi.neg_apply, RespData.Zdir, variationPair_dir]
      split_ifs <;> simp
  have hξ : ∀ j, -d.ξ j =
      variationPair_dir j (-(1 / Real.sqrt (d.m * d.mass j))) + d.u j := fun j => by
    have e : d.ξ j = d.Zdir j - d.u j := by
      simp only [RespData.ξ, RespData.u]
      conv_lhs => rw [hS]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, sub_neg_eq_add]
    rw [e, neg_sub, sub_eq_neg_add, hZ j]
  simp only [hξ, hZ]
  have hR1 : C1 / d.m ^ 2 ≤ R / d.m ^ 2 := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hrow : ∀ x, ∑ j, d.mass j *
      ‖((-(1 / Real.sqrt (d.m * d.mass j)) : ℝ) : ℂ) * d.u j x‖ ^ 2 ≤ R / d.m ^ 2 := by
    intro x
    have e : ∀ j, d.mass j * ‖((-(1 / Real.sqrt (d.m * d.mass j)) : ℝ) : ℂ) * d.u j x‖ ^ 2 =
        ‖d.u j x‖ ^ 2 / d.m := fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, div_pow,
        one_pow, Real.sq_sqrt (mul_pos hm0 (hc j)).le]
      have := hm0.ne'
      have := (hc j).ne'
      field_simp
    simp only [e, ← Finset.sum_div]
    calc (∑ j, ‖d.u j x‖ ^ 2) / d.m ≤ C1 / d.m / d.m := by gcongr; exact hv5' x
      _ = C1 / d.m ^ 2 := by ring
      _ ≤ R / d.m ^ 2 := hR1
  have hcolb : ∀ j, ∑ x, d.mass x *
      ‖((-(1 / Real.sqrt (d.m * d.mass j)) : ℝ) : ℂ) * d.u j x‖ ^ 2 ≤ R / d.m ^ 2 := fun j =>
    (vp_col d hm0 hh0 hy' hDs hq1 hJ0 hv4' j).trans (by
      gcongr
      exact le_add_of_nonneg_left hC1.le)
  have hWe : ∀ x, variationPair_Wt d T k x = d.β * d.y x ^ 2 * ctHsq k d T x := fun x => by
    simp only [variationPair_Wt, ctHsq, add_mul, one_mul, Finset.sum_add_distrib, hcol' x]
    have := (hy' x).ne'
    field_simp
  have hWt : ∀ x, d.m * d.mass x ≤ variationPair_Wt d T k x := fun x => by
    rw [show d.m * d.mass x = d.β * d.y x ^ 2 by simp only [RespData.mass]; rw [← hmh]; ring,
      ← hcol' x]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [pow_nonneg (detect_rho_nonneg d (twoSite i) x) k])
  have hsum := variationPair_sum (G := G) (A := A) hsym hopt hcon' hTC hm0 hh0 hy' hDs hℓ0 hfl
    (k := k) (by omega) (n := n) (by omega) hJ0 hJnb hA0 hL4 hΛ hκp hcell _ d.u hrow hcolb hv5'
    hWt
  refine hsum.trans ?_
  have hWsum : ∑ x, variationPair_Wt d T k x ≤
      C2 * d.β * (L : ℝ) ^ 2 * (1 + ctJ k d T) := by
    simp only [hWe]
    refine le_trans ?_ hJ'
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (pow_nonneg (add_nonneg zero_le_one (detect_rho_nonneg _ b x)) _) (sq_nonneg _))
  have hℓ2 : (1 / Real.sqrt d.h) ^ 2 / d.m = 1 / d.β := by
    rw [div_pow, one_pow, Real.sq_sqrt hh0.le, ← hmh]
    field_simp
  rw [hℓ2]
  calc 1 / d.β * (Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) *
        ∑ x, variationPair_Wt d T k x =
      (Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) *
        ((∑ x, variationPair_Wt d T k x) / d.β) := by ring
    _ ≤ (Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) *
        (C2 * (L : ℝ) ^ 2 * (1 + ctJ k d T)) := by
        gcongr
        rw [div_le_iff₀ hβ0]
        exact hWsum.trans (le_of_eq (by ring))
    _ = _ := by ring

/-- (40.14) of the bulk paper: where the tests hold, the drift of `½E₂` is at most `C V (1 + J)`
for every `f` that is `1`-Lipschitz for the torus distance. -/
theorem edge_variation (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      EdgeTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
          Cst * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) := by
  obtain ⟨C1, hC1, H1⟩ := edge_reduce q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨C2, hC2, H2⟩ := edge_pair q k n C₀ Cn κm κp hq hk hn hC hκ
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  have h1 := H1 L Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  have h2 := H2 L Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  linarith

end AndersonEdge.Current
