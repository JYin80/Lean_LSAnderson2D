module

public import AndersonEdge.Returns.ElapsedRoot

/-!
# The remote estimate at a return (§§25.6, 42.3)
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The restored changes are at distance at least `e^{10t}` in units of `e^{X/2}` from the
surviving tiles `Un`, §25.4. -/
def Separated (Δall : Matrix (Site l) (Site l) ℂ) (Un : Finset (Site l)) (t X : ℝ) : Prop :=
  ∀ x z u, (Δall x z ≠ 0 ∨ Δall z x ≠ 0) → u ∈ Un →
    Real.exp (10 * t) * Real.exp (X / 2) ≤ (torusDist x u : ℝ)

/-- The sites within `ve^{8t}` units of `e^{X/2}` from `Un`. -/
def nearTiles (Un : Finset (Site l)) (v t X : ℝ) : Finset (Site l) := by
  classical
  exact Finset.univ.filter fun x => ∃ u ∈ Un,
    (torusDist x u : ℝ) ≤ v * Real.exp (8 * t) * Real.exp (X / 2)

/-! ### Scales -/

/-- The consequences of `C₀ log(eu) ≤ αt` and of the ranges `TestExp`. -/
private lemma remote_premise {k : ℕ} {b τ α C₀ u t p : ℝ} (hk : 120 ≤ k) (hT : TestExp k b τ α)
    (hC : 1 ≤ C₀) (hp : 0 < p) (hpC : p ≤ C₀) (hu : 1 ≤ u)
    (h : C₀ * Real.log (Real.exp 1 * u) ≤ α * t) :
    1000 * C₀ ≤ t ∧ α * t ≤ t / 1000 ∧ 7 * τ * t ≤ t / 1000 ∧ α * t ≤ 7 * τ * t ∧
      1 ≤ u ^ p ∧ u ^ p ≤ Real.exp t := by
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [Real.log_mul (Real.exp_pos 1).ne' hu0.ne', Real.log_exp] at h
  have hτ0 := hT.test.1
  have hα0 := hT.cap.1
  have hτ : τ ≤ 1 / 135000 := by
    refine (hT.test.2.trans (min_le_right _ _)).trans
      (one_div_le_one_div_of_le (by norm_num) ?_)
    have : (120 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hα : α ≤ 1 / 13500000 := by linarith [hT.cap.2]
  have hCα : C₀ ≤ α * t :=
    le_trans (le_mul_of_one_le_right (by linarith) (by linarith)) h
  have ht : 0 < t := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos hα0.le (not_lt.1 h0)
    linarith
  have h1 := mul_le_mul_of_nonneg_right hα ht.le
  have h2 := mul_le_mul_of_nonneg_right hτ ht.le
  have h3 : α * t ≤ 7 * τ * t := by
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    linarith [hT.cap.2]
  refine ⟨by linarith, by linarith, by linarith, h3, Real.one_le_rpow hu hp.le, ?_⟩
  rw [Real.rpow_def_of_pos hu0]
  refine Real.exp_le_exp.2 ?_
  have h4 := mul_le_mul_of_nonneg_left hpC hlu
  nlinarith

/-- For `t ≥ 1000` the powers `e^{t/2}` and `e^t` are far apart. -/
private lemma remote_scales {t : ℝ} (ht : 1000 ≤ t) :
    125 * t ≤ Real.exp (t / 2) ∧ 125000 * Real.exp (t / 2) ≤ Real.exp t := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 2 by linarith)
  have h2 : 125 * t ≤ Real.exp (t / 2) := by nlinarith
  refine ⟨h2, ?_⟩
  have e : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ### Distances -/

/-- The sites of `nearTiles`. -/
private lemma remote_mem {Un : Finset (Site l)} {v t X : ℝ} {x : Site l} :
    x ∈ nearTiles Un v t X ↔
      ∃ u ∈ Un, (torusDist x u : ℝ) ≤ v * Real.exp (8 * t) * Real.exp (X / 2) := by
  classical
  simp [nearTiles]

/-- The triangle inequality with real values. -/
private lemma remote_triangle (x y z : Site l) :
    (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
  exact_mod_cast transferSquares_torusDist_triangle x y z

omit [NeZero l] in
/-- The distance from a site to itself. -/
private lemma remote_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- A coupling of the restored change is far from the sites near the tiles. -/
private lemma remote_sep {Δ : Matrix (Site l) (Site l) ℂ} {Un : Finset (Site l)} {t X v : ℝ}
    (hsep : Separated Δ Un t X) (ht : 1000 ≤ t) (hv : v ≤ 1 / 2) {x : Site l}
    (hx : x ∈ nearTiles Un v t X) {w w' : Site l} (h : Δ w w' ≠ 0) :
    Real.exp (10 * t) / 2 * Real.exp (X / 2) ≤ (torusDist w' x : ℝ) := by
  obtain ⟨u, hu, hxu⟩ := remote_mem.1 hx
  have h1 := hsep w' w u (Or.inr h) hu
  have h2 := remote_triangle w' x u
  have h3 : v * Real.exp (8 * t) ≤ Real.exp (10 * t) / 2 := by
    have h4 : Real.exp (8 * t) ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    have h5 := mul_le_mul_of_nonneg_right hv (Real.exp_pos (8 * t)).le
    linarith
  have h6 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (X / 2)).le
  linarith

omit [NeZero l] in
/-- The decay of a resolvent beyond the distance `r` in units of `e^{X/2}`. -/
private lemma remote_decay {c t X r g : ℝ} {x z : Site l}
    (hg : g ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-c) * Real.exp (-(X / 2)) * torusDist x z)))
    (h : r * Real.exp (X / 2) ≤ (torusDist x z : ℝ)) :
    g ≤ Real.exp (2 * t) * Real.exp (-(Real.exp (-c) * r)) := by
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (Real.exp_pos _).le)
  have e : Real.exp (-(X / 2)) * Real.exp (X / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-c) * r = Real.exp (-c) * Real.exp (-(X / 2)) * (r * Real.exp (X / 2)) := by
        linear_combination (-(r * Real.exp (-c))) * e
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The decay does not exceed the prefactor. -/
private lemma remote_prefactor {t a g : ℝ} {n : ℕ} (ha : 0 ≤ a)
    (hg : g ≤ Real.exp (2 * t) * Real.exp (-(a * n))) : g ≤ Real.exp (2 * t) :=
  hg.trans (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha (Nat.cast_nonneg n)))))

/-- An entry from a site off the `1/4` neighbourhood to a site of the `1/8` neighbourhood. -/
private lemma remote_off {Un : Finset (Site l)} {t X : ℝ} (ht : 1000 ≤ t)
    {G : Matrix (Site l) (Site l) ℂ}
    (hG : ∀ x z, ‖G x z‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)))
    {a b : Site l} (ha : a ∉ nearTiles Un (1 / 4) t X) (hb : b ∈ nearTiles Un (1 / 8) t X) :
    ‖G a b‖ ≤ Real.exp (2 * t) * Real.exp (-(Real.exp t / 6)) := by
  obtain ⟨u, hu, hbu⟩ := remote_mem.1 hb
  have hau : 1 / 4 * Real.exp (8 * t) * Real.exp (X / 2) < (torusDist a u : ℝ) := by
    by_contra h
    exact ha (remote_mem.2 ⟨u, hu, not_lt.1 h⟩)
  have h1 := remote_triangle a b u
  have h2 : Real.exp (8 * t) / 8 * Real.exp (X / 2) ≤ (torusDist a b : ℝ) := by linarith
  refine (remote_decay (hG a b) h2).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le)
  have e : Real.exp (-(5 * t / 4)) * (Real.exp (8 * t) / 8) =
      Real.exp t * Real.exp (23 * t / 4) / 8 := by
    rw [← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h3 : 2 ≤ Real.exp (23 * t / 4) := by linarith [Real.add_one_le_exp (23 * t / 4)]
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos t).le
  rw [e]
  linarith [Real.exp_pos t]

/-! ### Matrices -/

/-- The number of sites. -/
private lemma remote_card : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
  rw [Finset.card_univ, show Fintype.card (Site l) = Fintype.card (ZMod l × ZMod l) from rfl,
    Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- The number of sites is at least one. -/
private lemma remote_one_le : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))

/-- The volume bound of `ReturnHyp`. -/
private lemma remote_volume {t : ℝ} (h : Real.log ((l : ℝ) ^ 2) ≤ Real.exp (t / 2)) :
    (l : ℝ) ^ 2 ≤ Real.exp (Real.exp (t / 2)) :=
  (Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos remote_one_le)).1 h

/-- The sum of a constant over the sites. -/
private lemma remote_sum_le {f : Site l → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    ∑ x, f x ≤ (l : ℝ) ^ 2 * c := by
  refine (Finset.sum_le_card_nsmul _ _ c fun x _ => h x).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, remote_card]

/-- A matrix with entries at most `ε` has norm at most `l²ε`. -/
private lemma remote_schur (M : Matrix (Site l) (Site l) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x z, ‖M x z‖ ≤ ε) : OpNormLe M ((l : ℝ) ^ 2 * ε) :=
  transferSquares_schur M _ (by positivity) (fun x => remote_sum_le fun z => h x z)
    fun z => remote_sum_le fun x => h x z

/-- An entry of a product of three matrices with the bound `r` on each term. -/
private lemma remote_triple (P D Q : Matrix (Site l) (Site l) ℂ) (x z : Site l) {r : ℝ}
    (h : ∀ w w', ‖P x w * D w w' * Q w' z‖ ≤ r) : ‖(P * D * Q) x z‖ ≤ ((l : ℝ) ^ 2) ^ 2 * r := by
  have e : (P * D * Q) x z = ∑ w', ∑ w, P x w * D w w' * Q w' z := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [e, sq ((l : ℝ) ^ 2), mul_assoc]
  refine (norm_sum_le _ _).trans (remote_sum_le fun w' => ?_)
  exact (norm_sum_le _ _).trans (remote_sum_le fun w => h w w')

/-- The couplings through the restored change, from a far column, §25.6: at most
`exp(−e^{2t})`. -/
private lemma remote_sandwich {A B Δ : Matrix (Site l) (Site l) ℂ} {t K : ℝ} {y a : Site l}
    (hK0 : 0 ≤ K) (hKt : K ≤ Real.exp t) (ht : 1000 ≤ t)
    (hvol : Real.log ((l : ℝ) ^ 2) ≤ Real.exp (t / 2))
    (hA : ∀ w, ‖A y w‖ ≤ Real.exp (2 * t)) (hΔ : ∀ w w', ‖Δ w w'‖ ≤ 3 * K)
    (hB : ∀ w w', Δ w w' ≠ 0 →
      ‖B w' a‖ ≤ Real.exp (2 * t) * Real.exp (-(Real.exp (35 * t / 4) / 2))) :
    ‖(A * Δ * B) y a‖ ≤ Real.exp (-Real.exp (2 * t)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (35 * t / 4) / 2 := ⟨_, rfl⟩
  rw [← hR] at hB
  have h1 : ‖(A * Δ * B) y a‖ ≤
      ((l : ℝ) ^ 2) ^ 2 * (Real.exp (2 * t) * (3 * K) * (Real.exp (2 * t) * Real.exp (-R))) := by
    refine remote_triple _ _ _ y a fun w w' => ?_
    by_cases hw : Δ w w' = 0
    · rw [hw, mul_zero, zero_mul, norm_zero]
      positivity
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hA w) (hΔ w w') (norm_nonneg _) (Real.exp_pos _).le)
        (hB w w' hw) (norm_nonneg _) (by positivity)
  have h2 : ((l : ℝ) ^ 2) ^ 2 ≤ Real.exp (2 * Real.exp (t / 2)) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (remote_volume hvol) 2
  have h3 : 3 * K ≤ Real.exp (2 + t) := by
    rw [Real.exp_add]
    have := Real.add_one_le_exp (2 : ℝ)
    exact mul_le_mul (by linarith) hKt hK0 (Real.exp_pos _).le
  have h4 : 2 * Real.exp (t / 2) + 5 * t + 2 - R ≤ -Real.exp (2 * t) := by
    have e : Real.exp (35 * t / 4) = Real.exp (2 * t) * Real.exp (27 * t / 4) := by
      rw [← Real.exp_add]
      ring_nf
    have h5 : 1000 ≤ Real.exp (27 * t / 4) := by linarith [Real.add_one_le_exp (27 * t / 4)]
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (2 * t)).le
    have h7 : Real.exp (t / 2) ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
    rw [hR, e]
    linarith [Real.add_one_le_exp (2 * t)]
  refine h1.trans ?_
  calc _ ≤ Real.exp (2 * Real.exp (t / 2)) *
        (Real.exp (2 * t) * Real.exp (2 + t) * (Real.exp (2 * t) * Real.exp (-R))) := by
        gcongr
    _ = Real.exp (2 * Real.exp (t / 2) + 5 * t + 2 - R) := by
        simp only [← Real.exp_add]
        ring_nf
    _ ≤ _ := Real.exp_le_exp.2 h4

/-- The norm of a diagonal matrix times a vector. -/
private lemma remote_diag {f z : Site l → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, ‖f a‖ ≤ c) :
    Real.sqrt (l2sq (diagonal f *ᵥ z)) ≤ c * Real.sqrt (l2sq z) := by
  have h1 : l2sq (diagonal f *ᵥ z) ≤ c ^ 2 * l2sq z := by
    rw [l2sq, l2sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h a) 2) (sq_nonneg _)
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

/-- The norm of a vector with entries at most `B`. -/
private lemma remote_flat {z : Site l → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ a, ‖z a‖ ≤ B) :
    Real.sqrt (l2sq z) ≤ (l : ℝ) ^ 2 * B := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc l2sq z ≤ (l : ℝ) ^ 2 * B ^ 2 :=
        remote_sum_le fun a => pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ ≤ ((l : ℝ) ^ 2) ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ remote_one_le two_ne_zero) (sq_nonneg _)
    _ = _ := by ring

/-- An entry of a vector is at most its norm. -/
private lemma remote_coord (v : Site l → ℂ) (a : Site l) : ‖v a‖ ≤ Real.sqrt (l2sq v) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a)

/-- A matrix times a vector, with a bound on the entries of the matrix in the support. -/
private lemma remote_mulVec (G : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) (a : Site l) {g : ℝ}
    (hg : 0 ≤ g) (h : ∀ b, v b ≠ 0 → ‖G a b‖ ≤ g) :
    ‖(G *ᵥ v) a‖ ≤ (l : ℝ) ^ 2 * (g * Real.sqrt (l2sq v)) := by
  refine (norm_sum_le _ _).trans (remote_sum_le fun b => ?_)
  by_cases hb : v b = 0
  · rw [hb, mul_zero, norm_zero]
    positivity
  · rw [norm_mul]
    exact mul_le_mul (h b hb) (remote_coord v b) (norm_nonneg _) hg

/-! ### Changes -/

/-- A change is real symmetric. -/
private lemma remote_real {Δ : Matrix (Site l) (Site l) ℂ} {K X : ℝ} (h : FormChange Δ K X) :
    RealSym Δ := by
  obtain ⟨Z, B, rfl, -, hB⟩ := h
  refine transferSquares_rs_add ⟨?_, fun x z => ?_⟩ hB.real
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x
    simp
  · rw [diagonal_apply]
    split_ifs <;> simp

/-- The zero matrix is a change. -/
private lemma remote_zero {K X : ℝ} (hK : 0 ≤ K) :
    FormChange (0 : Matrix (Site l) (Site l) ℂ) K X := by
  refine ⟨fun _ => 0, 0, by simp, edgeDefs_potForm_of_le fun _ => ?_,
    ⟨⟨isHermitian_zero, fun _ _ => by simp⟩, rootFixed_op_zero _, fun _ _ _ => by simp⟩⟩
  rw [abs_zero]
  exact mul_nonneg hK (Real.exp_pos _).le

/-- The entries of a change are at most `3K`. -/
private lemma remote_entry {Δ : Matrix (Site l) (Site l) ℂ} {K X : ℝ} (hK : 1 ≤ K) (hX : 0 ≤ X)
    (h : FormChange Δ K X) (x z : Site l) : ‖Δ x z‖ ≤ 3 * K := by
  obtain ⟨Z, B, rfl, hZ, hB⟩ := h
  have hX1 : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hKX : K * Real.exp (-X) ≤ K := by nlinarith
  have h1 : ‖B x z‖ ≤ K := (rootCorrect_entry hB.norm_le (by positivity) x z).trans hKX
  have h2 : |Z x| ≤ 1 + K := by
    have h3 := hZ (Pi.single x 1)
    have e1 : ∑ y, Z y * ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = Z x := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have e2 : ∑ y, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have e3 : (star (Pi.single x (1 : ℂ) : Site l → ℂ) ⬝ᵥ
        (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ Pi.single x 1)).re ≤ 4 := by
      rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct]
      have : 0 ≤ (hopping l x x).re := by
        simp only [hopping, of_apply]
        split_ifs <;> norm_num
      simpa using this
    rw [e1, e2] at h3
    linarith
  rw [Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖(diagonal (fun x => ((Z x : ℝ) : ℂ)) : Matrix (Site l) (Site l) ℂ) x z‖ ≤ 1 + K := by
    rw [diagonal_apply]
    split_ifs
    · rw [Complex.norm_real]
      exact h2
    · rw [norm_zero]
      linarith
  linarith

/-! ### Averages over the segment -/

/-- The square of an average over `[0, 1]` is at most the average of the square. -/
private lemma remote_jensen {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ‖∫ v in (0 : ℝ)..1, f v‖ ^ 2 ≤ ∫ v in (0 : ℝ)..1, ‖f v‖ ^ 2 := by
  have hn : ContinuousOn (fun v => ‖f v‖) (Set.Icc 0 1) := hf.norm
  have i1 : IntervalIntegrable (fun v => ‖f v‖) MeasureTheory.volume 0 1 :=
    hn.intervalIntegrable_of_Icc zero_le_one
  have i2 : IntervalIntegrable (fun v => ‖f v‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hn.pow 2).intervalIntegrable_of_Icc zero_le_one
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ v in (0 : ℝ)..1, ‖f v‖ := ⟨_, rfl⟩
  have h1 : ‖∫ v in (0 : ℝ)..1, f v‖ ≤ m :=
    hm ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have h2 : 0 ≤ ∫ v in (0 : ℝ)..1, (‖f v‖ - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun v _ => sq_nonneg _
  have h3 : ∫ v in (0 : ℝ)..1, (‖f v‖ - m) ^ 2 =
      (∫ v in (0 : ℝ)..1, ‖f v‖ ^ 2) - m ^ 2 := by
    have e : (fun v => (‖f v‖ - m) ^ 2) = fun v => ‖f v‖ ^ 2 - 2 * m * ‖f v‖ + m ^ 2 := by
      funext v
      ring
    rw [e, intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hm]
    simp
    ring
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by linarith)

/-- The operator norm of an average over `[0, 1]` of a continuous family of matrices. -/
private lemma remote_avg (A : ℝ → Matrix (Site l) (Site l) ℂ) {c : ℝ}
    (hA : ∀ x y, ContinuousOn (fun v => A v x y) (Set.Icc 0 1))
    (h : ∀ v ∈ Set.Icc (0 : ℝ) 1, OpNormLe (A v) c) :
    OpNormLe (Matrix.of fun x y => ∫ v in (0 : ℝ)..1, A v x y) c := by
  intro w
  have hcol : ∀ x, ContinuousOn (fun v => (A v *ᵥ w) x) (Set.Icc 0 1) := fun x => by
    simp only [mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun y _ => (hA x y).mul continuousOn_const
  have e : ∀ x, ((Matrix.of fun x y => ∫ v in (0 : ℝ)..1, A v x y) *ᵥ w) x =
      ∫ v in (0 : ℝ)..1, (A v *ᵥ w) x := fun x => by
    simp only [mulVec, dotProduct, of_apply]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun y _ => (intervalIntegral.integral_mul_const _ _).symm
    · exact fun y _ => ((hA x y).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have i : ∀ x, IntervalIntegrable (fun v => ‖(A v *ᵥ w) x‖ ^ 2) MeasureTheory.volume 0 1 :=
    fun x => ((hcol x).norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have i' : IntervalIntegrable (fun v => ∑ x, ‖(A v *ᵥ w) x‖ ^ 2) MeasureTheory.volume 0 1 :=
    (continuousOn_finsetSum _ fun x _ => (hcol x).norm.pow 2).intervalIntegrable_of_Icc
      zero_le_one
  calc ∑ x, ‖((Matrix.of fun x y => ∫ v in (0 : ℝ)..1, A v x y) *ᵥ w) x‖ ^ 2
      ≤ ∑ x, ∫ v in (0 : ℝ)..1, ‖(A v *ᵥ w) x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => by
          rw [e x]
          exact remote_jensen (hcol x)
    _ = ∫ v in (0 : ℝ)..1, ∑ x, ‖(A v *ᵥ w) x‖ ^ 2 :=
        (intervalIntegral.integral_finsetSum fun x _ => i x).symm
    _ ≤ ∫ _ in (0 : ℝ)..1, c ^ 2 * ∑ x, ‖w x‖ ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one i' intervalIntegrable_const
          fun v hv => h v hv w
    _ = _ := by simp

/-- The resolvent along the segment of fields: it is continuous, and the difference of its
diagonal at the two ends is the average of `β G²` applied to the difference of the fields, the
equation for `d_*` of §25.6. -/
private lemma remote_mean {M : Matrix (Site l) (Site l) ℂ} (hM : RealSym M) {E β : ℝ}
    {ν ν' : Site l → ℂ} {G : ℝ → Matrix (Site l) (Site l) ℂ}
    (hG : ∀ v, G v = (fieldPencil M E β (fun x => ν x + (v : ℂ) * (ν' x - ν x)))⁻¹)
    (hdet : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (fieldPencil M E β (fun x => ν x + (v : ℂ) * (ν' x - ν x))).det ≠ 0) :
    (∀ x y, ContinuousOn (fun v => G v x y) (Set.Icc 0 1)) ∧
      ∀ x, G 1 x x - G 0 x x =
        ∑ y, (∫ v in (0 : ℝ)..1, (β : ℂ) * (G v x y) ^ 2) * (ν' y - ν y) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Matrix (Site l) (Site l) ℂ,
      ∀ v, P v = fieldPencil M E β (fun x => ν x + (v : ℂ) * (ν' x - ν x)) :=
    ⟨_, fun _ => rfl⟩
  have hGP : ∀ v, G v = (P v)⁻¹ := fun v => by rw [hG, hP]
  have hdP : ∀ v ∈ Set.Icc (0 : ℝ) 1, (P v).det ≠ 0 := fun v hv => hP v ▸ hdet v hv
  have hPc : Continuous P := by
    have e : P = fun v : ℝ => fieldPencil M E β (fun x => ν x + (v : ℂ) * (ν' x - ν x)) :=
      funext hP
    rw [e]
    unfold fieldPencil
    refine continuous_const.sub (Continuous.fun_const_smul ?_ _)
    exact Continuous.matrix_diagonal (continuous_pi fun x =>
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hGc : ∀ v ∈ Set.Icc (0 : ℝ) 1, ContinuousAt G v := fun v hv => by
    have e : G = fun v => (P v)⁻¹ := funext hGP
    rw [e]
    exact (continuousAt_matrix_inv (P v)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdP v hv))).comp hPc.continuousAt
  have hent : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ContinuousAt (fun v => G v x y) v :=
    fun v hv x y => (continuous_id.matrix_elem x y).continuousAt.comp (hGc v hv)
  have hcont : ∀ x y, ContinuousOn (fun v => G v x y) (Set.Icc 0 1) := fun x y v hv =>
    (hent v hv x y).continuousWithinAt
  refine ⟨hcont, fun x => ?_⟩
  have hsym : ∀ v a c, G v a c = G v c a := fun v a c => by
    rw [hG]
    exact congrFun (congrFun (transferSquares_G_symm (E := E) (β := β)
      (ν := fun x => ν x + (v : ℂ) * (ν' x - ν x)) hM) c) a
  have hd : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun w => G w x x)
      (∑ y, (β : ℂ) * (G v x y) ^ 2 * (ν' y - ν y)) v := by
    intro v hv
    have hvI := Set.Ioo_subset_Icc_self hv
    have hg : ContinuousAt
        (fun w => ∑ y, (β : ℂ) * (G w x y * (ν' y - ν y) * G v y x)) v :=
      tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul
        (((hent v hvI x y).mul continuousAt_const).mul continuousAt_const)
    have e : (fun w => ∑ y, (β : ℂ) * (G w x y * (ν' y - ν y) * G v y x))
        =ᶠ[nhdsWithin v {v}ᶜ] slope (fun w => G w x x) v := by
      have h1 : ∀ᶠ w in nhdsWithin v {v}ᶜ, w ∈ Set.Icc (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (Icc_mem_nhds hv.1 hv.2)
      filter_upwards [h1, self_mem_nhdsWithin] with w hw hne
      have hne' : ((w : ℂ) - v) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast hne
      have hPP : P v - P w = ((w : ℂ) - v) • ((β : ℂ) • diagonal fun y => ν' y - ν y) := by
        ext a c
        rw [hP, hP]
        simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        split_ifs <;> ring
      have hres : G w - G v = G w * (P v - P w) * G v := by
        rw [hGP, hGP]
        exact transferSquares_resolvent _ _ (isUnit_iff_ne_zero.2 (hdP w hw))
          (isUnit_iff_ne_zero.2 (hdP v hvI))
      have hxx : G w x x - G v x x =
          ((w : ℂ) - v) * ∑ y, (β : ℂ) * (G w x y * (ν' y - ν y) * G v y x) := by
        have e1 : (G w * (P v - P w) * G v) x x =
            ∑ y, G w x y * (((w : ℂ) - v) * ((β : ℂ) * (ν' y - ν y))) * G v y x := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun y _ => ?_
          have e2 : (P v - P w) = diagonal fun y => ((w : ℂ) - v) * ((β : ℂ) * (ν' y - ν y)) := by
            rw [hPP, ← diagonal_smul, ← diagonal_smul]
            refine congrArg diagonal (funext fun z => ?_)
            simp only [Pi.smul_apply, smul_eq_mul]
          rw [e2, mul_diagonal]
        rw [← Matrix.sub_apply, hres, e1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [slope_def_module, hxx, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
        ← mul_assoc, inv_mul_cancel₀ hne', one_mul]
    have ev : ∑ y, (β : ℂ) * (G v x y * (ν' y - ν y) * G v y x) =
        ∑ y, (β : ℂ) * (G v x y) ^ 2 * (ν' y - ν y) :=
      Finset.sum_congr rfl fun y _ => by
        rw [hsym v y x]
        ring
    rw [hasDerivAt_iff_tendsto_slope, ← ev]
    exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' e
  have hc' : ∀ y, ContinuousOn (fun v => (β : ℂ) * (G v x y) ^ 2) (Set.Icc 0 1) := fun y =>
    continuousOn_const.mul ((hcont x y).pow 2)
  have hi : ∀ y, IntervalIntegrable (fun v => (β : ℂ) * (G v x y) ^ 2 * (ν' y - ν y))
      MeasureTheory.volume 0 1 := fun y =>
    ((hc' y).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hcont x x) hd
    ((continuousOn_finsetSum _ fun y _ =>
      (hc' y).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  rw [← hftc, intervalIntegral.integral_finsetSum fun y _ => hi y]
  exact Finset.sum_congr rfl fun y _ => intervalIntegral.integral_mul_const _ _

/-! ### The state before the return -/

section State

variable {H Δall : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l} {cg : CellGrid l}
  {Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ}
  {Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)} {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ}
  {q Hn An b τ α t X K κ : ℝ}

/-- The cap before the return. -/
private lemma remote_cap
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ) :
    (∀ x, ‖d.ν x‖ ≤ Real.exp (α * t)) ∧ (∀ x, Real.exp (-(α * t)) ≤ (d.ν x).im) ∧
      (∀ x z, ‖d.G x z‖ ≤ Real.exp (α * t)) ∧ ∀ x, d.G x x = d.ν x := by
  have hy : ∀ x, 0 < (d.ν x).im := h.root.2.2
  have hc : ∀ x x' z, ‖d.ν x‖ + 1 / (d.ν x).im + ‖d.G x' z‖ ≤ Real.exp (α * t) := h.pre.2.1
  refine ⟨fun x => ?_, fun x => ?_, fun x z => ?_, fun x => ?_⟩
  · have h3 : 0 < 1 / (d.ν x).im := one_div_pos.2 (hy x)
    linarith [hc x x x, norm_nonneg (d.G x x)]
  · have h2 : 1 / (d.ν x).im ≤ Real.exp (α * t) := by
      linarith [hc x x x, norm_nonneg (d.G x x), norm_nonneg (d.ν x)]
    rw [Real.exp_neg]
    refine (inv_le_comm₀ (hy x) (Real.exp_pos _)).1 ?_
    rwa [← one_div]
  · have h3 : 0 < 1 / (d.ν x).im := one_div_pos.2 (hy x)
    linarith [hc x x z, norm_nonneg (d.ν x)]
  · rw [h.resolvent, ← h.root.2.1 x]

/-- The native operator is real symmetric, and the width lies in `(0, 1]`. -/
private lemma remote_state
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ)
    (hm : 1 ≤ d.m) (ht : 0 ≤ t) : RealSym H ∧ 0 < d.β ∧ d.β ≤ 1 := by
  have hu := h.size_pos
  have hβ : 0 < d.β := by
    rw [h.width]
    exact div_pos (Real.exp_pos _) hu
  refine ⟨?_, hβ, ?_⟩
  · have := transferSquares_rs_add (Probe.realSym_hopping (l := l)) (remote_real h.native)
    rwa [add_sub_cancel] at this
  · rw [h.width, div_le_one hu]
    exact (Real.exp_le_one_iff.2 (by linarith [h.shift.1])).trans hm

/-- The rows of `β|G|²` against `y` sum to `y`, so `‖𝒦‖ ≤ 1`, (5.11). -/
private lemma remote_kMat
    (h : ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X K κ)
    (hH : RealSym H) (hβ : 0 < d.β) (hq : 0 ≤ q ∧ q < 1) : OpNormLe (kMat d) 1 := by
  have hu := h.size_pos
  have hy : ∀ x, 0 < d.y x := h.root.2.2
  have hD := (resp_markov (H := H) hH.1 hH.2 d hu hβ h.root h.resolvent hq h.pre.1).2.2.2.2.2.1
  have hrow : ∀ a, ∑ b, d.β * ‖d.G a b‖ ^ 2 * d.y b = d.y a := fun a => by
    have h1 := hD a
    have e : ∀ b, d.mass b * d.D a b = (d.β * ‖d.G a b‖ ^ 2 * d.y b) * (d.y a)⁻¹ := fun b => by
      have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * ‖d.G a b‖ ^ 2 * d.y b := by
        simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
      have hya := (hy a).ne'
      have hyb := (hy b).ne'
      have hβ' := hβ.ne'
      have hu' := hu.ne'
      rw [RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.sum_mul,
      mul_inv_eq_one₀ (hy a).ne'] at h1
    exact h1
  have hsym : ∀ a b, d.G a b = d.G b a := fun a b => by
    rw [h.resolvent]
    exact congrFun (congrFun (transferSquares_G_symm (E := E) (β := d.β) (ν := d.ν) hH) b) a
  have key := rootFixed_wschur Finset.univ Finset.univ (kMat d)
    (fun a b => d.β * ‖d.G a b‖ ^ 2) d.y 1 hy zero_le_one (fun a b => by
      rw [kMat, of_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    (fun a _ => by rw [hrow a, one_mul]) (fun b _ => by
      rw [one_mul, ← hrow b]
      exact le_of_eq (Finset.sum_congr rfl fun a _ => by rw [hsym a b]))
  have e1 : projOn (Finset.univ : Finset (Site l)) = 1 := by
    rw [projOn, ← diagonal_one]
    simp
  rwa [e1, Matrix.one_mul, Matrix.mul_one] at key

end State

/-- `G(v d_*)` is the resolvent of the restored operator at the field `ν + v(ν' − ν)`, §25.6. -/
private lemma remote_gField {M : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hdet : (fieldPencil M E d.β d.ν).det ≠ 0)
    (ν' : Site l → ℂ) (v : ℝ) :
    gField d (fieldPencil M E d.β d.ν)⁻¹
        (fun x => (v : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))) =
      (fieldPencil M E d.β (fun x => d.ν x + (v : ℂ) * (ν' x - d.ν x)))⁻¹ := by
  have hs : Real.sqrt (d.m * d.β) * Real.sqrt d.h = d.β := by
    rw [← Real.sqrt_mul (by positivity), RespData.h,
      show d.m * d.β * (d.β / d.m) = d.β ^ 2 by field_simp, Real.sqrt_sq hβ.le]
  have hsC : ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) * (Real.sqrt d.h : ℂ) = (d.β : ℂ) := by
    exact_mod_cast hs
  rw [gField, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
  refine congrArg (·⁻¹) ?_
  ext x y
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs
  · linear_combination (-((v : ℂ) * (ν' x - d.ν x))) * hsC
  · ring

/-- The positive root after the restoration lies under the cap of §42.3. -/
private lemma remote_root {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        (∀ x, Real.exp (-(7 * τ * t)) ≤ (ν' x).im) ∧ ∀ x, ‖ν' x‖ ≤ Real.exp (7 * τ * t) := by
  obtain ⟨Cj, -, hroot⟩ := elapsed_root hF.grid hF.mass
  obtain ⟨C₀, hC₀, h⟩ := hroot hF 1 1 one_pos one_pos
  refine ⟨C₀, hC₀, fun An hAn => ?_⟩
  obtain ⟨Ak, C, s, m₀, -, -, hs, h⟩ := h An hAn
  refine ⟨s, m₀, hs, fun b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp hR hκ hκs ν' hν' => ?_⟩
  have hc : ∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * t) := by
    have := (((h b τ α hT l H Δall E d cg Δc Sc t X κ hm hp hR hκ hκs).2
      ν' hν')).2.2.2.2.2.1
    simpa only [restored, RespData.y] using this
  have hy : ∀ x, 0 < (ν' x).im := hν'.2.2
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 : 1 / (ν' x).im ≤ Real.exp (7 * τ * t) := by linarith [hc x, norm_nonneg (ν' x)]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (hy x) (Real.exp_pos _)).1 (by rwa [← one_div])
  · have : 0 < 1 / (ν' x).im := one_div_pos.2 (hy x)
    linarith [hc x]

/-- The right side of the root equation near the surviving tiles, §25.6 and §42.3: within
`e^{8t}/2` units of them `|G^b_xx − G_xx| ≤ exp(−e^{2t})`. -/
theorem remote_forcing {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      1 ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      ∀ Un : Finset (Site l), Separated Δall Un t X → ∀ x ∈ nearTiles Un (1 / 2) t X,
        ‖gB d Δall x x - d.G x x‖ ≤ Real.exp (-Real.exp (2 * t)) := by
  obtain ⟨C₁, hC₁, hfd⟩ := frozen_decay hF
  have hpol := hF.pol
  refine ⟨C₁ + Cpol, by linarith, ?_⟩
  intro An b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hp h Un hsep x hx
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  obtain ⟨ht, -, -, -, hK1, hKt⟩ := remote_premise hF.order hT (C₀ := C₁ + Cpol) (by linarith)
    hF.pol (by linarith) hm hp
  have ht1 : 1000 ≤ t := by linarith
  have hdec := hfd An b τ α hT l H Δall E d cg Δc Sc t X κ hm
    ((mul_le_mul_of_nonneg_right (by linarith) hlog).trans hp) h
  obtain ⟨hH, hβ0, -⟩ := remote_state h hm (by linarith)
  have hΔ := remote_real h.change_all
  have hdet : IsUnit (fieldPencil H E d.β d.ν).det := h.root.1
  have hdet' : IsUnit (fieldPencil (H + Δall) E d.β d.ν).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero (transferSquares_rs_add hH hΔ).1 hβ0 h.root.2.2)
  have hgB : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ :=
    rootCorrect_gB_eq hdet h.resolvent Δall
  have h0 : gB d 0 = d.G := by
    rw [rootCorrect_gB_eq hdet h.resolvent 0, add_zero, ← h.resolvent]
  have e : gB d Δall - d.G = -(gB d Δall * Δall * d.G) := by
    have e1 : fieldPencil H E d.β d.ν - fieldPencil (H + Δall) E d.β d.ν = -Δall := by
      simp only [fieldPencil]
      abel
    rw [hgB, h.resolvent, transferSquares_resolvent _ _ hdet' hdet, e1, Matrix.mul_neg,
      Matrix.neg_mul]
  rw [← Matrix.sub_apply, e, Matrix.neg_apply, norm_neg]
  refine remote_sandwich (by linarith) hKt ht1 h.volume
    (fun w => remote_prefactor (by positivity) (hdec Δall h.change_all x w))
    (remote_entry hK1 h.shift.1 h.change_all) fun w w' hw => ?_
  have h1 : ‖d.G w' x‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist w' x)) := by
    rw [← h0]
    exact hdec 0 (remote_zero (by linarith)) w' x
  refine (remote_decay h1 (remote_sep hsep ht1 le_rfl hx hw)).trans (le_of_eq ?_)
  have e2 : Real.exp (-(5 * t / 4)) * (Real.exp (10 * t) / 2) = Real.exp (35 * t / 4) / 2 := by
    rw [← mul_div_assoc, ← Real.exp_add]
    ring_nf
  rw [e2]

/-- The remote field bound of §25.6: within `e^{8t}/4` units of a surviving tile
`|ν^# − ν| ≤ e^{−e^t/6}`. -/
theorem remote_field {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ Un : Finset (Site l), Separated Δall Un t X →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        ∀ x ∈ nearTiles Un (1 / 4) t X, ‖ν' x - d.ν x‖ ≤ Real.exp (-(Real.exp t / 6)) := by
  obtain ⟨C₁, hC₁, hfor⟩ := remote_forcing hF
  obtain ⟨C₂, hC₂, hseg⟩ := elapsed_segment hF
  obtain ⟨C₃, hC₃, hsd⟩ := segment_decay hF
  obtain ⟨C₄, hC₄, hfd⟩ := frozen_decay hF
  obtain ⟨C₅, hC₅, hrt⟩ := remote_root hF
  have hq := hF.gap
  have hpol := hF.pol
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have h64 : 0 < 64 / (1 - q) := by positivity
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + C₄ + C₅ + Cpol + 64 / (1 - q) := ⟨_, rfl⟩
  refine ⟨C₀, by linarith, fun An hAn => ?_⟩
  obtain ⟨s₅, m₅, hs₅, hrt⟩ := hrt An hAn
  obtain ⟨C, s₂, m₂, hC, hs₂, hseg⟩ := hseg An hAn
  refine ⟨min s₅ (min s₂ (1 / (16 * C))), max m₅ (max m₂ 1),
    lt_min hs₅ (lt_min hs₂ (by positivity)), ?_⟩
  intro b τ α hT l _ H Δall E d cg Δc Sc t X κ hm₀ hp h hκ hκs Un hsep ν' hν' x₀ hx₀
  have hm : 1 ≤ d.m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
  have hm0 : 0 < d.m := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  have hpc : ∀ C', C' ≤ C₀ → C' * Real.log (Real.exp 1 * d.m) ≤ α * t := fun C' h' =>
    (mul_le_mul_of_nonneg_right h' hlog).trans hp
  obtain ⟨ht, hαt, hτt, hατ, -, -⟩ := remote_premise hF.order hT (C₀ := C₀) (by linarith)
    hF.pol (by linarith) hm hp
  have ht1 : 1000 ≤ t := by linarith
  have htq : 64000 ≤ (1 - q) * t := by
    have h1 : 64 / (1 - q) ≤ t / 1000 := by linarith
    rw [div_le_iff₀ h1q] at h1
    linarith
  obtain ⟨hsc1, hsc2⟩ := remote_scales ht1
  have hfor := hfor An b τ α hT l H Δall E d cg Δc Sc t X κ hm (hpc _ (by linarith)) h Un hsep
  have hsd := hsd An b τ α hT l H Δall E d cg Δc Sc t X κ hm (hpc _ (by linarith)) h
  have hfd := hfd An b τ α hT l H Δall E d cg Δc Sc t X κ hm (hpc _ (by linarith)) h
  obtain ⟨hcν, hcy, hcG, -⟩ := remote_cap h
  obtain ⟨hy', hn'⟩ := hrt b τ α hT l H Δall E d cg Δc Sc t X κ
    (le_trans (le_max_left _ _) hm₀) (hpc _ (by linarith)) h hκ
    (le_trans hκs (min_le_left _ _)) ν' hν'
  have hsg := (hseg b τ α hT l H Δall E d cg Δc Sc t X κ
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀) (hpc _ (by linarith)) h hκ
    (le_trans hκs (le_trans (min_le_right _ _) (min_le_left _ _))) ν' hν').2.2
  obtain ⟨hH, hβ0, hβ1⟩ := remote_state h hm (by linarith)
  have hM : RealSym (H + Δall) := transferSquares_rs_add hH (remote_real h.change_all)
  have hdet : IsUnit (fieldPencil H E d.β d.ν).det := h.root.1
  have hdetM : (fieldPencil (H + Δall) E d.β d.ν).det ≠ 0 :=
    root_det_ne_zero hM.1 hβ0 h.root.2.2
  have hgB : gB d Δall = (fieldPencil (H + Δall) E d.β d.ν)⁻¹ :=
    rootCorrect_gB_eq hdet h.resolvent Δall
  -- the fields on the segment
  obtain ⟨νv, hνv⟩ : ∃ νv : ℝ → Site l → ℂ, ∀ v, νv v = fun x => d.ν x + (v : ℂ) * (ν' x - d.ν x) :=
    ⟨_, fun _ => rfl⟩
  have hIm : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.exp (-(7 * τ * t)) ≤ (νv v x).im := by
    intro v hv x
    have e : (νv v x).im = (1 - v) * (d.ν x).im + v * (ν' x).im := by
      simp only [hνv, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, zero_mul, add_zero]
      ring
    have h1 : Real.exp (-(7 * τ * t)) ≤ (d.ν x).im :=
      (Real.exp_le_exp.2 (by linarith)).trans (hcy x)
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hv.2)
    have h3 := mul_le_mul_of_nonneg_left (hy' x) hv.1
    rw [e]
    linarith
  have hN : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖νv v x‖ ≤ Real.exp (7 * τ * t) := by
    intro v hv x
    have e : νv v x = ((1 - v : ℝ) : ℂ) * d.ν x + (v : ℂ) * ν' x := by
      simp only [hνv, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have h1 : ‖d.ν x‖ ≤ Real.exp (7 * τ * t) := (hcν x).trans (Real.exp_le_exp.2 hατ)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 hv.2), Real.norm_of_nonneg hv.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hv.2)
    have h3 := mul_le_mul_of_nonneg_left (hn' x) hv.1
    linarith
  have hdv : ∀ v ∈ Set.Icc (0 : ℝ) 1, (fieldPencil (H + Δall) E d.β (νv v)).det ≠ 0 :=
    fun v hv => root_det_ne_zero hM.1 hβ0 fun x => (Real.exp_pos _).trans_le (hIm v hv x)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Matrix (Site l) (Site l) ℂ,
      ∀ v, G v = (fieldPencil (H + Δall) E d.β (νv v))⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨hGc, hmean⟩ := remote_mean (ν := d.ν) (ν' := ν') (G := G) hM (E := E) (β := d.β)
    (fun v => by rw [hG, hνv]) (fun v hv => by rw [← hνv]; exact hdv v hv)
  have hGdec : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖G v x y‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) * torusDist x y)) :=
    fun v hv x y => by
      rw [hG]
      exact hsd (νv v) (hIm v hv) (hN v hv) x y
  -- the norms on the segment
  have hρ0 : 0 ≤ κ / d.m := by
    refine div_nonneg ?_ hm0.le
    rcases hκ with h1 | h1
    · linarith
    · exact h1.1.symm.le
  have hρ : C * (κ / d.m) * 16 ≤ 1 := by
    have h1 : κ / d.m ≤ 1 / (16 * C) :=
      le_trans hκs (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsv : ∀ v ∈ Set.Icc (0 : ℝ) 1, OpNormLe (analyticQ (G v) d.β) ((1 + q) / 2) ∧
      OpNormLe (kMat ⟨d.m, d.β, G v, d.ν⟩) 2 := by
    intro v hv
    have h1 := hsg v hv
    dsimp only at h1
    have e : gField d (gB d Δall) (fun x => (v : ℂ) * ((Real.sqrt d.h : ℂ) * (ν' x - d.ν x))) =
        G v := by
      rw [hgB, remote_gField d hm0 hβ0 hdetM ν' v, hG, hνv]
    rw [e] at h1
    refine ⟨h1.1, ?_⟩
    have hCρ : 0 ≤ C * (κ / d.m) := mul_nonneg hC.le hρ0
    have h2 : OpNormLe (kMat ⟨d.m, d.β, G v, d.ν⟩ - kMat d) (C * (κ / d.m) * 16) := by
      refine rootFixed_block_schur cg _ (fun J K => C * (κ / d.m) * rootFixed_P cg 4 J K) _
        (fun J K => mul_nonneg hCρ (by unfold rootFixed_P; positivity)) (fun J K => ?_)
        (fun J => ?_) (fun K => ?_)
      · refine rootFixed_op_mono (by positivity) ?_ (h1.2 J K)
        have h3 : ((1 : ℝ) + (Host.cellDist cg J K : ℝ)) ^ 4 ≤
            (1 + (Host.cellDist cg J K : ℝ)) ^ (((k : ℝ) + 10) / 2) := by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le
            (le_add_of_nonneg_right (Nat.cast_nonneg _)) ?_
          have : (120 : ℝ) ≤ k := by exact_mod_cast hF.order
          push_cast
          linarith
        rw [rootFixed_P, mul_one_div]
        exact div_le_div_of_nonneg_left hCρ (by positivity) h3
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (rootFixed_P_sum cg le_rfl J) hCρ
      · rw [← Finset.mul_sum, Finset.sum_congr rfl fun J _ => rootFixed_P_comm cg 4 J K]
        exact mul_le_mul_of_nonneg_left (rootFixed_P_sum cg le_rfl K) hCρ
    have h3 := rootFixed_op_add zero_le_one (mul_nonneg hCρ (by norm_num))
      (remote_kMat h hH hβ0 hq) h2
    rw [add_sub_cancel] at h3
    exact rootFixed_op_mono (by positivity) (by linarith) h3
  -- the averaged equation
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Site l) (Site l) ℂ,
      Q = Matrix.of fun x y => ∫ v in (0 : ℝ)..1, (d.β : ℂ) * (G v x y) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ Kb : Matrix (Site l) (Site l) ℝ,
      Kb = Matrix.of fun x y => ∫ v in (0 : ℝ)..1, d.β * ‖G v x y‖ ^ 2 := ⟨_, rfl⟩
  have hQK : ∀ x y, ‖Q x y‖ ≤ Kb x y := fun x y => by
    rw [hQ, hKb, of_apply, of_apply]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
  have hKop : OpNormLe (Kb.map Complex.ofReal) 2 := by
    have e : Kb.map Complex.ofReal = Matrix.of fun x y =>
        ∫ v in (0 : ℝ)..1, kMat ⟨d.m, d.β, G v, d.ν⟩ x y := by
      ext x y
      rw [hKb, map_apply, of_apply, of_apply, ← intervalIntegral.integral_ofReal]
      simp only [kMat, of_apply]
    rw [e]
    refine remote_avg (fun v => kMat ⟨d.m, d.β, G v, d.ν⟩) (fun x y => ?_) fun v hv => (hsv v hv).2
    simp only [kMat, of_apply]
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul ((hGc x y).norm.pow 2))
  have hQop : OpNormLe Q ((1 + q) / 2) := by
    have e : Q = Matrix.of fun x y => ∫ v in (0 : ℝ)..1, analyticQ (G v) d.β x y := by
      rw [hQ]
      simp only [analyticQ, of_apply]
    rw [e]
    refine remote_avg (fun v => analyticQ (G v) d.β) (fun x y => ?_) fun v hv => (hsv v hv).1
    simp only [analyticQ, of_apply]
    exact continuousOn_const.mul ((hGc x y).pow 2)
  -- the far part of the averaged matrix
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (-(7 * t)) * Real.exp (-(X / 2)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Real.exp (3 * t) * Real.exp (X / 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hXX : Real.exp (-(X / 2)) * Real.exp (X / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have htexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hfar : ∀ x y, R < (torusDist x y : ℝ) →
      Real.exp (s * torusDist x y) * ‖Q x y‖ ≤ Real.exp (4 * t - Real.exp (15 * t / 8)) := by
    intro x y hxy
    obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (-(9 * t / 8)) * Real.exp (-(X / 2)) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hsa : s ≤ a := by
      rw [hs, ha]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    have haR : Real.exp (15 * t / 8) ≤ a * torusDist x y := by
      have e : a * R = Real.exp (15 * t / 8) := by
        have e1 : Real.exp (-(9 * t / 8)) * Real.exp (3 * t) = Real.exp (15 * t / 8) := by
          rw [← Real.exp_add]
          ring_nf
        rw [ha, hR, ← e1]
        linear_combination (Real.exp (-(9 * t / 8)) * Real.exp (3 * t)) * hXX
      exact e ▸ mul_le_mul_of_nonneg_left hxy.le ha0
    have hQb : ‖Q x y‖ ≤ (Real.exp (2 * t) * Real.exp (-(a * torusDist x y))) ^ 2 := by
      refine (hQK x y).trans ?_
      rw [hKb, of_apply]
      have hb : ∀ v ∈ Set.Icc (0 : ℝ) 1, d.β * ‖G v x y‖ ^ 2 ≤
          (Real.exp (2 * t) * Real.exp (-(a * torusDist x y))) ^ 2 := fun v hv => by
        have h1 : ‖G v x y‖ ^ 2 ≤
            (Real.exp (2 * t) * Real.exp (-(a * torusDist x y))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by rw [ha]; exact hGdec v hv x y) 2
        exact (mul_le_of_le_one_left (sq_nonneg _) hβ1).trans h1
      refine (intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul ((hGc x y).norm.pow 2)).intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const hb).trans (le_of_eq ?_)
      simp
    refine (mul_le_mul_of_nonneg_left hQb (Real.exp_pos _).le).trans ?_
    have e : Real.exp (s * torusDist x y) *
        (Real.exp (2 * t) * Real.exp (-(a * torusDist x y))) ^ 2 =
        Real.exp (s * torusDist x y + 4 * t - 2 * (a * torusDist x y)) := by
      rw [sq]
      simp only [← Real.exp_add]
      ring_nf
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hsa (Nat.cast_nonneg (α := ℝ) (torusDist x y))
    linarith
  have hfarsum : (l : ℝ) ^ 2 * Real.exp (4 * t - Real.exp (15 * t / 8)) ≤ (1 - q) / 16 := by
    have h1 : Real.exp t ≤ Real.exp (15 * t / 8) := Real.exp_le_exp.2 (by linarith)
    have h2 : (l : ℝ) ^ 2 * Real.exp (4 * t - Real.exp (15 * t / 8)) ≤ Real.exp (-t) := by
      refine (mul_le_mul_of_nonneg_right (remote_volume h.volume) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [Real.exp_pos (t / 2)]
    refine h2.trans ?_
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have h3 := mul_le_mul_of_nonneg_left (show t ≤ Real.exp t by linarith) h1q.le
    linarith
  have hrows : ∀ x, ∑ y, (if R < (torusDist x y : ℝ) then
      Real.exp (s * torusDist x y) * ‖Q x y‖ else 0) ≤ (1 - q) / 16 := fun x => by
    refine (remote_sum_le fun y => ?_).trans hfarsum
    split_ifs with hxy
    · exact hfar x y hxy
    · exact (Real.exp_pos _).le
  have hcols : ∀ y, ∑ x, (if R < (torusDist x y : ℝ) then
      Real.exp (s * torusDist x y) * ‖Q x y‖ else 0) ≤ (1 - q) / 16 := fun y => by
    refine (remote_sum_le fun x => ?_).trans hfarsum
    split_ifs with hxy
    · exact hfar x y hxy
    · exact (Real.exp_pos _).le
  have hsR : Real.exp (s * R) - 1 ≤ (1 - q) / 16 := by
    have e : s * R = Real.exp (-(4 * t)) := by
      have e1 : Real.exp (-(7 * t)) * Real.exp (3 * t) = Real.exp (-(4 * t)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hs, hR, ← e1]
      linear_combination (Real.exp (-(7 * t)) * Real.exp (3 * t)) * hXX
    have h1 : Real.exp (-(4 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.abs_exp_sub_one_le (x := Real.exp (-(4 * t)))
      (by rwa [abs_of_pos (Real.exp_pos _)])
    rw [abs_of_pos (Real.exp_pos _)] at h2
    have h3 : Real.exp (-(4 * t)) ≤ (1 - q) / 32 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have h4 : t ≤ Real.exp (4 * t) := by linarith [Real.add_one_le_exp (4 * t)]
      have h5 := mul_le_mul_of_nonneg_left h4 h1q.le
      linarith
    rw [e]
    linarith [le_abs_self (Real.exp (Real.exp (-(4 * t))) - 1)]
  -- the conjugation
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, ∀ x, φ x = -(s * torusDist x₀ x) := ⟨_, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, ∀ x, f x = gB d Δall x x - d.G x x := ⟨_, fun _ => rfl⟩
  have hφL : ∀ x y, |φ x - φ y| ≤ s * torusDist x y := fun x y => by
    have h1 := remote_triangle x₀ x y
    have h2 := remote_triangle x₀ y x
    rw [transferSquares_torusDist_comm y x] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hs0
    have h4 := mul_le_mul_of_nonneg_left h2 hs0
    rw [hφ, hφ, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hG1 : ∀ x, G 1 x x = ν' x := fun x => by
    have e : νv 1 = ν' := by
      rw [hνv]
      funext y
      push_cast
      ring
    rw [hG, e, ← hν'.2.1 x]
  have hG0 : G 0 = gB d Δall := by
    have e : νv 0 = d.ν := by
      rw [hνv]
      funext y
      push_cast
      ring
    rw [hG, e, hgB]
  have hdG : ∀ x, d.G x x = d.ν x := (remote_cap h).2.2.2
  have heq : ∀ x, ((Real.exp (φ x) : ℝ) : ℂ) * (ν' x - d.ν x) -
      ∑ y, ((Real.exp (φ x - φ y) : ℝ) : ℂ) * Q x y *
        (((Real.exp (φ y) : ℝ) : ℂ) * (ν' y - d.ν y)) =
      ((Real.exp (φ x) : ℝ) : ℂ) * f x := by
    intro x
    have e1 : ∑ y, ((Real.exp (φ x - φ y) : ℝ) : ℂ) * Q x y *
        (((Real.exp (φ y) : ℝ) : ℂ) * (ν' y - d.ν y)) =
        ((Real.exp (φ x) : ℝ) : ℂ) * ∑ y, Q x y * (ν' y - d.ν y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e2 : ((Real.exp (φ x - φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) =
          ((Real.exp (φ x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
      rw [← e2]
      ring
    have e3 : ∑ y, Q x y * (ν' y - d.ν y) = ν' x - gB d Δall x x := by
      rw [← hG1 x, ← hG0, hmean x, hQ]
      simp only [of_apply]
    rw [e1, e3, hf, hdG x]
    ring
  have hconj := formConj_average hq.1 hq.2 hs0 hsR Q Kb hQK hKop hQop hrows hcols φ hφL
    (fun x => ((Real.exp (φ x) : ℝ) : ℂ) * (ν' x - d.ν x))
    (fun x => ((Real.exp (φ x) : ℝ) : ℂ) * f x) heq
  -- the right side
  obtain ⟨M, hM'⟩ : ∃ M, M = 2 * Real.exp (2 * t) * Real.exp (-(Real.exp t / 4)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM']; positivity
  have hgM : ∀ y, ‖((Real.exp (φ y) : ℝ) : ℂ) * f y‖ ≤ M := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hφ0 : φ y ≤ 0 := by
      rw [hφ]
      exact neg_nonpos.2 (mul_nonneg hs0 (Nat.cast_nonneg _))
    by_cases hy : y ∈ nearTiles Un (1 / 2) t X
    · have h1 : ‖f y‖ ≤ Real.exp (-Real.exp (2 * t)) := by
        rw [hf]
        exact hfor y hy
      have h2 : Real.exp (-Real.exp (2 * t)) ≤ Real.exp (-(Real.exp t / 4)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have : Real.exp t ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
        linarith [Real.exp_pos t]
      have h3 : Real.exp (-(Real.exp t / 4)) ≤ M := by
        rw [hM']
        refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
        linarith [Real.one_le_exp (show 0 ≤ 2 * t by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hφ0)).trans
        (h1.trans (h2.trans h3))
    · obtain ⟨u, hu, hxu⟩ := remote_mem.1 hx₀
      have hyu : 1 / 2 * Real.exp (8 * t) * Real.exp (X / 2) < (torusDist y u : ℝ) := by
        by_contra hc
        exact hy (remote_mem.2 ⟨u, hu, not_lt.1 hc⟩)
      have h1 := remote_triangle y x₀ u
      rw [transferSquares_torusDist_comm y x₀] at h1
      have h2 : Real.exp (8 * t) / 4 * Real.exp (X / 2) ≤ (torusDist x₀ y : ℝ) := by linarith
      have h3 : Real.exp (φ y) ≤ Real.exp (-(Real.exp t / 4)) := by
        refine Real.exp_le_exp.2 ?_
        rw [hφ]
        refine neg_le_neg ?_
        have e : s * (Real.exp (8 * t) / 4 * Real.exp (X / 2)) = Real.exp t / 4 := by
          have e1 : Real.exp (-(7 * t)) * Real.exp (8 * t) = Real.exp t := by
            rw [← Real.exp_add]
            ring_nf
          rw [hs, ← e1]
          linear_combination (Real.exp (-(7 * t)) * Real.exp (8 * t) / 4) * hXX
        exact e ▸ mul_le_mul_of_nonneg_left h2 hs0
      have h4 : ‖f y‖ ≤ 2 * Real.exp (2 * t) := by
        have h5 : ‖gB d Δall y y‖ ≤ Real.exp (2 * t) :=
          remote_prefactor (by positivity) (hfd Δall h.change_all y y)
        have h6 : ‖d.G y y‖ ≤ Real.exp (2 * t) :=
          (hcG y y).trans (Real.exp_le_exp.2 (by linarith))
        rw [hf]
        exact (norm_sub_le _ _).trans (by linarith)
      refine (mul_le_mul h3 h4 (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [hM']
      ring
  have hδ : ‖ν' x₀ - d.ν x₀‖ ≤ 4 / (1 - q) * ((l : ℝ) * M) := by
    have h1 : ‖ν' x₀ - d.ν x₀‖ ^ 2 ≤
        ∑ x, ‖((Real.exp (φ x) : ℝ) : ℂ) * (ν' x - d.ν x)‖ ^ 2 := by
      have e : ((Real.exp (φ x₀) : ℝ) : ℂ) = 1 := by
        rw [hφ, remote_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero,
          Complex.ofReal_one]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun x => ‖((Real.exp (φ x) : ℝ) : ℂ) * (ν' x - d.ν x)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x₀))
      rw [e, one_mul]
    have h2 : ∑ x, ‖((Real.exp (φ x) : ℝ) : ℂ) * f x‖ ^ 2 ≤ ((l : ℝ) * M) ^ 2 := by
      rw [mul_pow]
      exact remote_sum_le fun x => pow_le_pow_left₀ (norm_nonneg _) (hgM x) 2
    have h3 : ‖ν' x₀ - d.ν x₀‖ ^ 2 ≤ (4 / (1 - q) * ((l : ℝ) * M)) ^ 2 := by
      rw [mul_pow (4 / (1 - q))]
      exact h1.trans (hconj.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (div_nonneg (by norm_num) h1q.le) (mul_nonneg (Nat.cast_nonneg _) hM0))).1 h3
  refine hδ.trans ?_
  have hl : (l : ℝ) ≤ Real.exp (Real.exp (t / 2)) := by
    refine le_trans ?_ (remote_volume h.volume)
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact le_self_pow₀ this two_ne_zero
  have h8 : 4 / (1 - q) * 2 ≤ Real.exp t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1q]
    have h3 := mul_le_mul_of_nonneg_right (show t ≤ Real.exp t by linarith) h1q.le
    linarith
  calc 4 / (1 - q) * ((l : ℝ) * M)
      = (4 / (1 - q) * 2) * (l : ℝ) * Real.exp (2 * t) * Real.exp (-(Real.exp t / 4)) := by
        rw [hM']
        ring
    _ ≤ Real.exp t * Real.exp (Real.exp (t / 2)) * Real.exp (2 * t) *
          Real.exp (-(Real.exp t / 4)) := by gcongr
    _ = Real.exp (t + Real.exp (t / 2) + 2 * t + -(Real.exp t / 4)) := by
        simp only [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The remote column bound of §25.6: `‖(G^# − G)1_U‖ ≤ e^{−e^t/10}` for the inputs `U` within
`e^{8t}/8` units of the surviving tiles. -/
theorem remote_column {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ Un : Finset (Site l), Separated Δall Un t X →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        OpNormLe (((restored H Δall E d ν').G - d.G) * projOn (nearTiles Un (1 / 8) t X))
          (Real.exp (-(Real.exp t / 10))) := by
  obtain ⟨C₁, hC₁, hfield⟩ := remote_field hF
  obtain ⟨C₃, hC₃, hsd⟩ := segment_decay hF
  obtain ⟨C₄, hC₄, hfd⟩ := frozen_decay hF
  obtain ⟨C₅, hC₅, hrt⟩ := remote_root hF
  have hpol := hF.pol
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₃ + C₄ + C₅ + Cpol := ⟨_, rfl⟩
  refine ⟨C₀, by linarith, fun An hAn => ?_⟩
  obtain ⟨s₁, m₁, hs₁, hfield⟩ := hfield An hAn
  obtain ⟨s₅, m₅, hs₅, hrt⟩ := hrt An hAn
  refine ⟨min s₁ s₅, max m₁ (max m₅ 1), lt_min hs₁ hs₅, ?_⟩
  intro b τ α hT l _ H Δall E d cg Δc Sc t X κ hm₀ hp h hκ hκs Un hsep ν' hν'
  have hm : 1 ≤ d.m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm₀
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  have hpc : ∀ C', C' ≤ C₀ → C' * Real.log (Real.exp 1 * d.m) ≤ α * t := fun C' h' =>
    (mul_le_mul_of_nonneg_right h' hlog).trans hp
  obtain ⟨ht, hαt, hτt, hατ, hK1, hKt⟩ := remote_premise hF.order hT (C₀ := C₀) (by linarith)
    hF.pol (by linarith) hm hp
  have ht1 : 1000 ≤ t := by linarith
  obtain ⟨hsc1, hsc2⟩ := remote_scales ht1
  have hfield := hfield b τ α hT l H Δall E d cg Δc Sc t X κ (le_trans (le_max_left _ _) hm₀)
    (hpc _ (by linarith)) h hκ (hκs.trans (min_le_left _ _)) Un hsep ν' hν'
  obtain ⟨hy', hn'⟩ := hrt b τ α hT l H Δall E d cg Δc Sc t X κ
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀) (hpc _ (by linarith)) h hκ
    (hκs.trans (min_le_right _ _)) ν' hν'
  have hdec1 := hsd An b τ α hT l H Δall E d cg Δc Sc t X κ hm (hpc _ (by linarith)) h ν' hy' hn'
  have hfd := hfd An b τ α hT l H Δall E d cg Δc Sc t X κ hm (hpc _ (by linarith)) h
  obtain ⟨hcν, -, -, -⟩ := remote_cap h
  obtain ⟨hH, hβ0, hβ1⟩ := remote_state h hm (by linarith)
  have hdet : IsUnit (fieldPencil H E d.β d.ν).det := h.root.1
  have h0 : gB d 0 = d.G := by
    rw [rootCorrect_gB_eq hdet h.resolvent 0, add_zero, ← h.resolvent]
  have hGdec : ∀ x z, ‖d.G x z‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)) := fun x z => by
    rw [← h0]
    exact hfd 0 (remote_zero (by linarith)) x z
  have hG' : (restored H Δall E d ν').G = (fieldPencil (H + Δall) E d.β ν')⁻¹ := by
    simp only [restored]
  have e : (restored H Δall E d ν').G - d.G = -((restored H Δall E d ν').G * Δall * d.G) +
      (d.β : ℂ) • ((restored H Δall E d ν').G * diagonal (fun x => ν' x - d.ν x) * d.G) := by
    have e1 : fieldPencil H E d.β d.ν - fieldPencil (H + Δall) E d.β ν' =
        -Δall + (d.β : ℂ) • diagonal (fun x => ν' x - d.ν x) := by
      ext a c
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hG', h.resolvent, transferSquares_resolvent _ _ hν'.1 hdet, e1, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (5 * t - Real.exp t / 6) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hent : ∀ y, ∀ a ∈ nearTiles Un (1 / 8) t X,
      ‖((restored H Δall E d ν').G - d.G) y a‖ ≤ 3 * (l : ℝ) ^ 2 * W := by
    intro y a ha
    have hfirst : ‖((restored H Δall E d ν').G * Δall * d.G) y a‖ ≤
        Real.exp (-Real.exp (2 * t)) := by
      refine remote_sandwich (by linarith) hKt ht1 h.volume
        (fun w => by
          rw [hG']
          exact remote_prefactor (by positivity) (hdec1 y w))
        (remote_entry hK1 h.shift.1 h.change_all) fun w w' hw => ?_
      refine (remote_decay (hGdec w' a) (remote_sep hsep ht1 (by norm_num) ha hw)).trans
        (le_of_eq ?_)
      have e2 : Real.exp (-(5 * t / 4)) * (Real.exp (10 * t) / 2) =
          Real.exp (35 * t / 4) / 2 := by
        rw [← mul_div_assoc, ← Real.exp_add]
        ring_nf
      rw [e2]
    have hterm : ∀ w, ‖(restored H Δall E d ν').G y w * (ν' w - d.ν w) * d.G w a‖ ≤
        2 * W := by
      intro w
      have hGy : ‖(restored H Δall E d ν').G y w‖ ≤ Real.exp (2 * t) := by
        rw [hG']
        exact remote_prefactor (by positivity) (hdec1 y w)
      have hprod : ‖ν' w - d.ν w‖ * ‖d.G w a‖ ≤
          2 * Real.exp (3 * t) * Real.exp (-(Real.exp t / 6)) := by
        by_cases hw : w ∈ nearTiles Un (1 / 4) t X
        · have h1 : ‖d.G w a‖ ≤ Real.exp (2 * t) :=
            remote_prefactor (by positivity) (hGdec w a)
          have h2 : Real.exp (2 * t) ≤ 2 * Real.exp (3 * t) := by
            have := Real.exp_le_exp.2 (show 2 * t ≤ 3 * t by linarith)
            linarith [Real.exp_pos (3 * t)]
          refine (mul_le_mul (hfield w hw) (h1.trans h2) (norm_nonneg _)
            (Real.exp_pos _).le).trans (le_of_eq ?_)
          ring
        · have h1 : ‖ν' w - d.ν w‖ ≤ 2 * Real.exp t := by
            have h2 : ‖ν' w‖ ≤ Real.exp t := (hn' w).trans (Real.exp_le_exp.2 (by linarith))
            have h3 : ‖d.ν w‖ ≤ Real.exp t := (hcν w).trans (Real.exp_le_exp.2 (by linarith))
            exact (norm_sub_le _ _).trans (by linarith)
          refine (mul_le_mul h1 (remote_off ht1 hGdec hw ha) (norm_nonneg _)
            (by positivity)).trans (le_of_eq ?_)
          have e2 : Real.exp (3 * t) = Real.exp t * Real.exp (2 * t) := by
            rw [← Real.exp_add]
            ring_nf
          rw [e2]
          ring
      rw [norm_mul, norm_mul, mul_assoc]
      refine (mul_le_mul hGy hprod (by positivity) (Real.exp_pos _).le).trans (le_of_eq ?_)
      have e2 : W = Real.exp (2 * t) * Real.exp (3 * t) * Real.exp (-(Real.exp t / 6)) := by
        rw [hW]
        simp only [← Real.exp_add]
        ring_nf
      rw [e2]
      ring
    have hsecond : ‖((restored H Δall E d ν').G * diagonal (fun x => ν' x - d.ν x) * d.G) y a‖ ≤
        (l : ℝ) ^ 2 * (2 * W) := by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (remote_sum_le fun w => ?_)
      rw [mul_diagonal]
      exact hterm w
    have hexp : Real.exp (-Real.exp (2 * t)) ≤ (l : ℝ) ^ 2 * W := by
      have h1 : Real.exp (-Real.exp (2 * t)) ≤ W := by
        rw [hW]
        refine Real.exp_le_exp.2 ?_
        have : Real.exp t ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
        linarith [Real.exp_pos t]
      exact h1.trans (le_mul_of_one_le_left hW0 remote_one_le)
    rw [e, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
    have h1 := (mul_le_of_le_one_left (norm_nonneg
      (((restored H Δall E d ν').G * diagonal (fun x => ν' x - d.ν x) * d.G) y a)) hβ1).trans
      hsecond
    linarith
  have hE0 : 0 ≤ 3 * (l : ℝ) ^ 2 * W := by positivity
  have hsch := remote_schur
    (((restored H Δall E d ν').G - d.G) * projOn (nearTiles Un (1 / 8) t X)) hE0 fun y a => by
      rw [projOn, mul_diagonal]
      split_ifs with ha
      · rw [mul_one]
        exact hent y a ha
      · rw [mul_zero, norm_zero]
        exact hE0
  refine rootFixed_op_mono (by positivity) ?_ hsch
  have h2 : ((l : ℝ) ^ 2) ^ 2 ≤ Real.exp (2 * Real.exp (t / 2)) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (remote_volume h.volume) 2
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc (l : ℝ) ^ 2 * (3 * (l : ℝ) ^ 2 * W) = 3 * ((l : ℝ) ^ 2) ^ 2 * W := by ring
    _ ≤ Real.exp 2 * Real.exp (2 * Real.exp (t / 2)) * W := by gcongr
    _ = Real.exp (2 + 2 * Real.exp (t / 2) + (5 * t - Real.exp t / 6)) := by
        rw [hW]
        simp only [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Two norms of vectors whose difference is small have close squares. -/
private lemma remote_sq {Y Z : Site l → ℂ} {D B N : ℝ}
    (h1 : Real.sqrt (l2sq (Y - Z)) ≤ D * N) (h2 : Real.sqrt (l2sq Z) ≤ B * N) :
    |l2sq Y - l2sq Z| ≤ D * (2 * B + D) * N ^ 2 := by
  have hn : ∀ W : Site l → ℂ, 0 ≤ l2sq W := fun W => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D * N := (Real.sqrt_nonneg _).trans h1
  have e1 : Real.sqrt (l2sq (Z - Y)) = Real.sqrt (l2sq (Y - Z)) := by
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  have h3 := transferSquares_nrm_add Z (Y - Z)
  have h4 := transferSquares_nrm_add Y (Z - Y)
  rw [add_sub_cancel] at h3 h4
  rw [e1] at h4
  have h5 : |Real.sqrt (l2sq Y) - Real.sqrt (l2sq Z)| ≤ D * N :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : Real.sqrt (l2sq Y) + Real.sqrt (l2sq Z) ≤ (2 * B + D) * N := by linarith
  have e : l2sq Y - l2sq Z = (Real.sqrt (l2sq Y) - Real.sqrt (l2sq Z)) *
      (Real.sqrt (l2sq Y) + Real.sqrt (l2sq Z)) := by
    have hY := Real.sq_sqrt (hn Y)
    have hZ := Real.sq_sqrt (hn Z)
    linear_combination hZ - hY
  have h7 : 0 ≤ Real.sqrt (l2sq Y) + Real.sqrt (l2sq Z) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [e, abs_mul, abs_of_nonneg h7]
  refine (mul_le_mul h5 h6 h7 hD).trans (le_of_eq ?_)
  ring

/-- `√(βy) c^{−1/4}` does not depend on `y`: it is `(uβ)^{1/4}`, with `c = βy²/u`, (5.9). -/
private lemma remote_ratio (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) {a : Site l}
    (hy : 0 < d.y a) (z : ℂ) :
    (Real.sqrt (d.β * d.y a) : ℂ) * z / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      (((d.m * d.β) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * z := by
  have hmass : 0 < d.mass a := mul_pos (div_pos hβ hm) (pow_pos hy 2)
  have hby : 0 ≤ d.β * d.y a := (mul_pos hβ hy).le
  have e : Real.sqrt (d.β * d.y a) = (d.m * d.β) ^ (1 / 4 : ℝ) * d.mass a ^ (1 / 4 : ℝ) := by
    have e1 : d.m * d.β * d.mass a = (d.β * d.y a) ^ 2 := by
      rw [RespData.mass, RespData.h]
      field_simp
    rw [← Real.mul_rpow (mul_pos hm hβ).le hmass.le, e1, ← Real.rpow_natCast_mul hby,
      Real.sqrt_eq_rpow]
    norm_num
  have hne : ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hmass _).ne'
  rw [e, div_eq_iff hne, Complex.ofReal_mul]
  ring

/-- The remote bound in the norms used in §38: for an input `v` within `e^{8t}/8` units of the
surviving tiles, the second norm of `RGv` and the fourth norm of `c^{−1/4}RGv` change by at most
`e^{−e^t/20}‖v‖₂`. -/
theorem remote_outputs {κm κp clo chi : ℝ} {k : ℕ} {S : ℕ → ℝ} {q Hn Cpol : ℝ}
    (hF : FixedConst κm κp clo chi k S q Hn Cpol) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ An : ℝ, 0 < An → ∃ s m₀ : ℝ, 0 < s ∧
    ∀ b τ α : ℝ, TestExp k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc κm κp clo chi k S q Hn An b τ α t X (d.m ^ Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∀ Un : Finset (Site l), Separated Δall Un t X →
      ∀ ν' : Site l → ℂ, IsPositiveRoot (H + Δall) E d.β ν' →
        ∀ v : Site l → ℂ, (∀ a ∉ nearTiles Un (1 / 8) t X, v a = 0) →
        |l2sq ((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v) -
            l2sq ((Rmat d * d.G) *ᵥ v)| ≤ Real.exp (-(Real.exp t / 20)) * l2sq v ∧
        (∑ a, ‖((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v) a /
              (((restored H Δall E d ν').mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
            ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4) ≤
          Real.exp (-(Real.exp t / 20)) ^ 4 * l2sq v ^ 2 := by
  obtain ⟨C₁, hC₁, hfield⟩ := remote_field hF
  obtain ⟨C₂, hC₂, hcol⟩ := remote_column hF
  obtain ⟨C₄, hC₄, hfd⟩ := frozen_decay hF
  obtain ⟨C₅, hC₅, hrt⟩ := remote_root hF
  have hpol := hF.pol
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₄ + C₅ + Cpol := ⟨_, rfl⟩
  refine ⟨C₀, by linarith, fun An hAn => ?_⟩
  obtain ⟨s₁, m₁, hs₁, hfield⟩ := hfield An hAn
  obtain ⟨s₂, m₂, hs₂, hcol⟩ := hcol An hAn
  obtain ⟨s₅, m₅, hs₅, hrt⟩ := hrt An hAn
  refine ⟨min s₁ (min s₂ s₅), max m₁ (max m₂ (max m₅ 1)), lt_min hs₁ (lt_min hs₂ hs₅), ?_⟩
  intro b τ α hT l _ H Δall E d cg Δc Sc t X κ hm₀ hp h hκ hκs Un hsep ν' hν' v hv
  have hm₁ : m₁ ≤ d.m := le_trans (le_max_left _ _) hm₀
  have hm₂ : m₂ ≤ d.m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
  have hm₅ : m₅ ≤ d.m := le_trans
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm₀
  have hm : 1 ≤ d.m := le_trans
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm₀
  have hm0 : 0 < d.m := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hm)
  have hpc : ∀ C', C' ≤ C₀ → C' * Real.log (Real.exp 1 * d.m) ≤ α * t := fun C' h' =>
    (mul_le_mul_of_nonneg_right h' hlog).trans hp
  obtain ⟨ht, hαt, hτt, hατ, -, -⟩ := remote_premise hF.order hT (C₀ := C₀) (by linarith)
    hF.pol (by linarith) hm hp
  have ht1 : 1000 ≤ t := by linarith
  obtain ⟨hsc1, hsc2⟩ := remote_scales ht1
  have hfield := hfield b τ α hT l H Δall E d cg Δc Sc t X κ hm₁ (hpc _ (by linarith)) h hκ
    (hκs.trans (min_le_left _ _)) Un hsep ν' hν'
  have hcol := hcol b τ α hT l H Δall E d cg Δc Sc t X κ hm₂ (hpc _ (by linarith)) h hκ
    (hκs.trans ((min_le_right _ _).trans (min_le_left _ _))) Un hsep ν' hν'
  obtain ⟨hy', hn'⟩ := hrt b τ α hT l H Δall E d cg Δc Sc t X κ hm₅ (hpc _ (by linarith)) h hκ
    (hκs.trans ((min_le_right _ _).trans (min_le_right _ _))) ν' hν'
  have hfd := hfd An b τ α hT l H Δall E d cg Δc Sc t X κ hm (hpc _ (by linarith)) h
  obtain ⟨hcν, hcy, -, -⟩ := remote_cap h
  obtain ⟨hH, hβ0, hβ1⟩ := remote_state h hm (by linarith)
  have hdet : IsUnit (fieldPencil H E d.β d.ν).det := h.root.1
  have h0 : gB d 0 = d.G := by
    rw [rootCorrect_gB_eq hdet h.resolvent 0, add_zero, ← h.resolvent]
  have hGdec : ∀ x z, ‖d.G x z‖ ≤ Real.exp (2 * t) *
      Real.exp (-(Real.exp (-(5 * t / 4)) * Real.exp (-(X / 2)) * torusDist x z)) := fun x z => by
    rw [← h0]
    exact hfd 0 (remote_zero (Real.rpow_nonneg hm0.le _)) x z
  have hm' : (restored H Δall E d ν').m = d.m := by simp only [restored]
  have hβ' : (restored H Δall E d ν').β = d.β := by simp only [restored]
  have hyy : ∀ a, (restored H Δall E d ν').y a = (ν' a).im := fun a => by
    simp only [restored, RespData.y]
  have hR' : Rmat (restored H Δall E d ν') =
      diagonal fun a => (Real.sqrt (d.β * (ν' a).im) : ℂ) := by
    refine congrArg diagonal (funext fun a => ?_)
    rw [hβ', hyy]
  have hR : Rmat d = diagonal fun a => (Real.sqrt (d.β * (d.ν a).im) : ℂ) := by
    refine congrArg diagonal (funext fun a => ?_)
    rw [RespData.y]
  obtain ⟨N, hN⟩ : ∃ N, N = Real.sqrt (l2sq v) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hl2 : ∀ z : Site l → ℂ, 0 ≤ l2sq z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN2 : N ^ 2 = l2sq v := by rw [hN, Real.sq_sqrt (hl2 v)]
  have hvU : projOn (nearTiles Un (1 / 8) t X) *ᵥ v = v := by
    funext a
    rw [transferSquares_proj_apply]
    split_ifs with ha
    · rfl
    · exact (hv a ha).symm
  have hdiff : Real.sqrt (l2sq (((restored H Δall E d ν').G - d.G) *ᵥ v)) ≤
      Real.exp (-(Real.exp t / 10)) * N := by
    have h1 := transferSquares_op_nrm hcol (Real.exp_pos _).le v
    rwa [← mulVec_mulVec, hvU, ← hN] at h1
  constructor
  swap
  · have hy0 : ∀ a, 0 < d.y a := h.root.2.2
    have hy1 : ∀ a, 0 < (restored H Δall E d ν').y a := fun a => by
      rw [hyy]
      exact hν'.2.2 a
    have hmb : (d.m * d.β) ^ (1 / 4 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one (mul_pos hm0 hβ0).le ?_ (by norm_num)
      have e1 : d.m * d.β = Real.exp (-(t + X)) := by
        rw [h.width]
        field_simp
      rw [e1]
      exact Real.exp_le_one_iff.2 (by linarith [h.shift.1])
    have hterm : ∀ a, ‖((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v) a /
          (((restored H Δall E d ν').mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
        ((Rmat d * d.G) *ᵥ v) a / ((d.mass a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ≤
        ‖(((restored H Δall E d ν').G - d.G) *ᵥ v) a‖ := by
      intro a
      have h1 := remote_ratio (restored H Δall E d ν') (by rw [hm']; exact hm0)
        (by rw [hβ']; exact hβ0) (hy1 a) (((restored H Δall E d ν').G *ᵥ v) a)
      have h2 := remote_ratio d hm0 hβ0 (hy0 a) ((d.G *ᵥ v) a)
      rw [hm', hβ'] at h1
      have e1 : ((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v) a =
          (Real.sqrt (d.β * (restored H Δall E d ν').y a) : ℂ) *
            ((restored H Δall E d ν').G *ᵥ v) a := by
        rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hβ']
      have e2 : ((Rmat d * d.G) *ᵥ v) a =
          (Real.sqrt (d.β * d.y a) : ℂ) * (d.G *ᵥ v) a := by
        rw [← mulVec_mulVec, Rmat, mulVec_diagonal]
      rw [e1, e2, h1, h2, ← mul_sub, sub_mulVec, Pi.sub_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hm0 hβ0).le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) hmb
    have h1 : l2sq (((restored H Δall E d ν').G - d.G) *ᵥ v) ≤
        (Real.exp (-(Real.exp t / 10)) * N) ^ 2 := by
      rw [← Real.sq_sqrt (hl2 (((restored H Δall E d ν').G - d.G) *ᵥ v))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    have h2 : ∑ a, ‖(((restored H Δall E d ν').G - d.G) *ᵥ v) a‖ ^ 4 ≤
        (l2sq (((restored H Δall E d ν').G - d.G) *ᵥ v)) ^ 2 := by
      have e1 : ∀ a, ‖(((restored H Δall E d ν').G - d.G) *ᵥ v) a‖ ^ 4 =
          (‖(((restored H Δall E d ν').G - d.G) *ᵥ v) a‖ ^ 2) ^ 2 := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => e1 a]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _
    have h3 : Real.exp (-(Real.exp t / 10)) ≤ Real.exp (-(Real.exp t / 20)) :=
      Real.exp_le_exp.2 (by linarith [Real.exp_pos t])
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hterm a) 4).trans ?_
    refine h2.trans ((pow_le_pow_left₀ (hl2 _) h1 2).trans ?_)
    have e1 : ((Real.exp (-(Real.exp t / 10)) * N) ^ 2) ^ 2 =
        Real.exp (-(Real.exp t / 10)) ^ 4 * (N ^ 2) ^ 2 := by ring
    rw [e1, hN2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h3 4) (sq_nonneg _)
  · have hsqe : ∀ y : ℝ, y ≤ Real.exp t → Real.sqrt (d.β * y) ≤ Real.exp t := fun y hy => by
      have h1 : d.β * y ≤ Real.exp t :=
        (mul_le_mul_of_nonneg_left hy hβ0.le).trans
          (mul_le_of_le_one_left (Real.exp_pos _).le hβ1)
      refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, h1.trans ?_⟩
      exact le_self_pow₀ (Real.one_le_exp (by linarith)) two_ne_zero
    have hyle : ∀ a, (d.ν a).im ≤ Real.exp t := fun a =>
      (Complex.im_le_norm _).trans ((hcν a).trans (Real.exp_le_exp.2 (by linarith)))
    have hyle' : ∀ a, (ν' a).im ≤ Real.exp t := fun a =>
      (Complex.im_le_norm _).trans ((hn' a).trans (Real.exp_le_exp.2 (by linarith)))
    have hGv : ∀ a, ‖(d.G *ᵥ v) a‖ ≤ (l : ℝ) ^ 2 * (Real.exp (2 * t) * N) := fun a =>
      hN ▸ remote_mulVec d.G v a (Real.exp_pos _).le fun c _ =>
        remote_prefactor (by positivity) (hGdec a c)
    have hcomp : ∀ a, ‖((Real.sqrt (d.β * (ν' a).im) : ℂ) -
          (Real.sqrt (d.β * (d.ν a).im) : ℂ)) * (d.G *ᵥ v) a‖ ≤
        2 * (l : ℝ) ^ 2 * Real.exp (3 * t - Real.exp t / 6) * N := by
      intro a
      have e3 : Real.exp (3 * t - Real.exp t / 6) =
          Real.exp t * Real.exp (2 * t) * Real.exp (-(Real.exp t / 6)) := by
        simp only [← Real.exp_add]
        ring_nf
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases ha : a ∈ nearTiles Un (1 / 4) t X
      · have hya : 0 < (d.ν a).im := h.root.2.2 a
        have hya' : 0 < (ν' a).im := hν'.2.2 a
        have h1 : |Real.sqrt (d.β * (ν' a).im) - Real.sqrt (d.β * (d.ν a).im)| ≤
            Real.exp t * Real.exp (-(Real.exp t / 6)) := by
          obtain ⟨p, hp0⟩ : ∃ p, p = Real.sqrt (d.β * (ν' a).im) := ⟨_, rfl⟩
          obtain ⟨r, hr0⟩ : ∃ r, r = Real.sqrt (d.β * (d.ν a).im) := ⟨_, rfl⟩
          rw [← hp0, ← hr0]
          have hr : 0 < r := hr0 ▸ Real.sqrt_pos.2 (mul_pos hβ0 hya)
          have hp' : 0 ≤ p := hp0 ▸ Real.sqrt_nonneg _
          have hpr : (p - r) * (p + r) = d.β * ((ν' a).im - (d.ν a).im) := by
            have h2 : p ^ 2 = d.β * (ν' a).im := by
              rw [hp0, Real.sq_sqrt (mul_pos hβ0 hya').le]
            have h3 : r ^ 2 = d.β * (d.ν a).im := by
              rw [hr0, Real.sq_sqrt (mul_pos hβ0 hya).le]
            linear_combination h2 - h3
          have h4 : |p - r| * r ≤ d.β * |(ν' a).im - (d.ν a).im| := by
            refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp') (abs_nonneg _)).trans
              (le_of_eq ?_)
            rw [← abs_of_pos (show 0 < p + r by linarith), ← abs_mul, hpr, abs_mul,
              abs_of_pos hβ0]
          have h5 : |(ν' a).im - (d.ν a).im| ≤ Real.exp (-(Real.exp t / 6)) := by
            rw [← Complex.sub_im]
            exact (Complex.abs_im_le_norm _).trans (hfield a ha)
          -- `√(βy) ≥ β e^{-t}`, from `y ≥ e^{-αt}` and `β ≤ 1`
          have h6 : d.β * Real.exp (-t) ≤ r := by
            rw [hr0]
            refine Real.le_sqrt_of_sq_le ?_
            have h7 : d.β * Real.exp (-t) ^ 2 ≤ (d.ν a).im := by
              have h8 : Real.exp (-t) ^ 2 ≤ Real.exp (-(α * t)) := by
                rw [← Real.exp_natCast_mul]
                refine Real.exp_le_exp.2 ?_
                push_cast
                linarith
              exact (mul_le_of_le_one_left (sq_nonneg _) hβ1).trans (h8.trans (hcy a))
            have e4 : (d.β * Real.exp (-t)) ^ 2 = d.β * (d.β * Real.exp (-t) ^ 2) := by ring
            rw [e4]
            exact mul_le_mul_of_nonneg_left h7 hβ0.le
          have h9 : |p - r| * (d.β * Real.exp (-t)) ≤
              d.β * Real.exp (-(Real.exp t / 6)) :=
            (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)).trans
              (h4.trans (mul_le_mul_of_nonneg_left h5 hβ0.le))
          have h10 : |p - r| * Real.exp (-t) ≤ Real.exp (-(Real.exp t / 6)) := by
            refine le_of_mul_le_mul_left ?_ hβ0
            linarith
          have h11 : Real.exp t * Real.exp (-t) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h12 := mul_le_mul_of_nonneg_left h10 (Real.exp_pos t).le
          have e5 : Real.exp t * (|p - r| * Real.exp (-t)) = |p - r| := by
            linear_combination |p - r| * h11
          rwa [e5] at h12
        refine (mul_le_mul h1 (hGv a) (norm_nonneg _) (by positivity)).trans ?_
        rw [e3]
        have : 0 ≤ (l : ℝ) ^ 2 * (Real.exp t * Real.exp (2 * t) *
            Real.exp (-(Real.exp t / 6))) * N := by positivity
        linarith
      · have h1 : |Real.sqrt (d.β * (ν' a).im) - Real.sqrt (d.β * (d.ν a).im)| ≤
            2 * Real.exp t := by
          have h2 := hsqe _ (hyle a)
          have h3 := hsqe _ (hyle' a)
          have h4 := Real.sqrt_nonneg (d.β * (ν' a).im)
          have h5 := Real.sqrt_nonneg (d.β * (d.ν a).im)
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have h2 : ‖(d.G *ᵥ v) a‖ ≤
            (l : ℝ) ^ 2 * (Real.exp (2 * t) * Real.exp (-(Real.exp t / 6)) * N) := by
          rw [hN]
          refine remote_mulVec d.G v a (by positivity) fun c hc => ?_
          exact remote_off ht1 hGdec ha (by
            by_contra hcU
            exact hc (hv c hcU))
        refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [e3]
        ring
    have hsplit : (Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v -
          (Rmat d * d.G) *ᵥ v =
        Rmat (restored H Δall E d ν') *ᵥ (((restored H Δall E d ν').G - d.G) *ᵥ v) +
          diagonal (fun a => (Real.sqrt (d.β * (ν' a).im) : ℂ) -
            (Real.sqrt (d.β * (d.ν a).im) : ℂ)) *ᵥ (d.G *ᵥ v) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub, hR', hR]
      funext a
      simp only [Pi.sub_apply, Pi.add_apply, mulVec_diagonal]
      ring
    obtain ⟨V, hV⟩ : ∃ V, V = Real.exp (2 * Real.exp (t / 2) + 3 * t) := ⟨_, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(Real.exp t / 10)) := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have hε1 : ε ≤ 1 := by
      rw [hε]
      exact Real.exp_le_one_iff.2 (by linarith [Real.exp_pos t])
    have hV0 : 0 ≤ V := by rw [hV]; positivity
    have h4 : ((l : ℝ) ^ 2) ^ 2 ≤ Real.exp (2 * Real.exp (t / 2)) := by
      rw [two_mul, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (by positivity) (remote_volume h.volume) 2
    have h4V : ((l : ℝ) ^ 2) ^ 2 * Real.exp (3 * t) ≤ V := by
      rw [hV, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    have htV : Real.exp t ≤ V := by
      rw [hV]
      exact Real.exp_le_exp.2 (by linarith [Real.exp_pos (t / 2)])
    have hD : Real.sqrt (l2sq ((Rmat (restored H Δall E d ν') * (restored H Δall E d ν').G) *ᵥ v -
        (Rmat d * d.G) *ᵥ v)) ≤ 3 * V * ε * N := by
      rw [hsplit]
      refine (transferSquares_nrm_add _ _).trans ?_
      have h1 : Real.sqrt (l2sq (Rmat (restored H Δall E d ν') *ᵥ
          (((restored H Δall E d ν').G - d.G) *ᵥ v))) ≤ V * ε * N := by
        rw [hR']
        refine (remote_diag (Real.exp_pos t).le fun a => ?_).trans ?_
        · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact hsqe _ (hyle' a)
        · rw [mul_assoc]
          exact mul_le_mul htV (hε ▸ hdiff) (Real.sqrt_nonneg _) hV0
      have h2 : Real.sqrt (l2sq (diagonal (fun a => (Real.sqrt (d.β * (ν' a).im) : ℂ) -
          (Real.sqrt (d.β * (d.ν a).im) : ℂ)) *ᵥ (d.G *ᵥ v))) ≤ 2 * V * ε * N := by
        refine (remote_flat (B := 2 * (l : ℝ) ^ 2 * Real.exp (3 * t - Real.exp t / 6) * N)
          (by positivity) fun a => ?_).trans ?_
        · rw [mulVec_diagonal]
          exact hcomp a
        · have h3 : Real.exp (3 * t - Real.exp t / 6) ≤ Real.exp (3 * t) * ε := by
            rw [hε, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [Real.exp_pos t])
          calc (l : ℝ) ^ 2 * (2 * (l : ℝ) ^ 2 * Real.exp (3 * t - Real.exp t / 6) * N)
              = 2 * ((l : ℝ) ^ 2) ^ 2 * Real.exp (3 * t - Real.exp t / 6) * N := by ring
            _ ≤ 2 * ((l : ℝ) ^ 2) ^ 2 * (Real.exp (3 * t) * ε) * N := by gcongr
            _ = 2 * (((l : ℝ) ^ 2) ^ 2 * Real.exp (3 * t)) * ε * N := by ring
            _ ≤ 2 * V * ε * N := by gcongr
      linarith
    have hB : Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ v)) ≤ V * N := by
      rw [← mulVec_mulVec, hR]
      refine (remote_diag (Real.exp_pos t).le fun a => ?_).trans ?_
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hsqe _ (hyle a)
      · have h1 : Real.sqrt (l2sq (d.G *ᵥ v)) ≤
            (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (Real.exp (2 * t) * N)) :=
          remote_flat (by positivity) hGv
        refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le).trans ?_
        have e1 : Real.exp (3 * t) = Real.exp t * Real.exp (2 * t) := by
          rw [← Real.exp_add]
          ring_nf
        calc Real.exp t * ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (Real.exp (2 * t) * N)))
            = ((l : ℝ) ^ 2) ^ 2 * Real.exp (3 * t) * N := by
              rw [e1]
              ring
          _ ≤ V * N := mul_le_mul_of_nonneg_right h4V hN0
    refine (remote_sq hD hB).trans ?_
    rw [hN2]
    refine mul_le_mul_of_nonneg_right ?_ (hl2 v)
    have h1 : 3 * V * ε * (2 * V + 3 * V * ε) ≤ 15 * V ^ 2 * ε := by
      have h2 : 0 ≤ V ^ 2 * ε := mul_nonneg (sq_nonneg _) hε0
      have h3 := mul_le_mul_of_nonneg_left hε1 h2
      nlinarith
    refine h1.trans ?_
    have h15 : (15 : ℝ) ≤ Real.exp 3 := by
      have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h2]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
    calc 15 * V ^ 2 * ε ≤ Real.exp 3 * V ^ 2 * ε := by gcongr
      _ = Real.exp (3 + (2 * Real.exp (t / 2) + 3 * t) + (2 * Real.exp (t / 2) + 3 * t) +
            -(Real.exp t / 10)) := by
          rw [hV, hε, sq]
          simp only [← Real.exp_add]
          ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end AndersonEdge
