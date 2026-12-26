module

public import AndersonEdge.Sources.Metric
public import Anderson2D.Flow.SourceNets

/-!
# Measurable nets in the frozen metric

§16.3 [sub:sources-3]: a net of the unit sphere of a positive definite form on `n` complex
coefficients, measurable in the Gram matrix, with at most `(1 + 2/ϱ)^{2n}` points, and the extension
of bounds from the points to the whole space.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Gram–Schmidt in the metric of a positive definite matrix -/

/-- The form `x*My` is Borel in `(M, x, y)`. -/
private theorem net_form_meas {α : Type*} [MeasurableSpace α] {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℂ} {x y : α → Fin n → ℂ} (hM : Measurable M)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => star (x a) ⬝ᵥ (M a *ᵥ y a) := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (continuous_star.measurable.comp ((measurable_pi_apply i).comp hx)).mul ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  exact hM.eval_matrix.mul ((measurable_pi_apply j).comp hy)

/-- A frame of `ℂⁿ` that is orthonormal for every positive definite `M` and Borel in `M`:
Gram–Schmidt of the unit vectors in the form `x*My`, §16.3 [sub:sources-3]. -/
private theorem net_frame (n : ℕ) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ i k, Measurable fun M => S M i k) ∧
      ∀ M : Matrix (Fin n) (Fin n) ℂ, M.PosDef → (S M)ᴴ * M * S M = 1 := by
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) → (Fin n → ℂ) → ℂ,
      b = fun M x y => star x ⬝ᵥ (M *ᵥ y) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → Fin n → ℂ,
      e = fun (k : ℕ) (i : Fin n) => if i.val = k then (1 : ℂ) else 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin n) (Fin n) ℂ → ℕ → Fin n → ℂ,
      u = fun M => sourceNets_gs (b M) e := ⟨_, rfl⟩
  have hrec : ∀ M k, u M k =
      sourceNets_unit (b M) (e k - ∑ i : Fin k, b M (u M i) (e k) • u M i) := by
    intro M k
    rw [hu]
    exact sourceNets_gs_eq _ _ _
  refine ⟨fun M => Matrix.of fun i k => u M k i, fun i k => ?_, fun M hM => ?_⟩
  · have hmeas : ∀ k, Measurable fun M => u M k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rw [funext fun M => hrec M k]
        obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ,
            g = fun M => e k - ∑ i : Fin k, b M (u M i) (e k) • u M i := ⟨_, rfl⟩
        have hgm : Measurable g := by
          rw [hg]
          refine measurable_const.sub (Finset.measurable_sum _ fun i _ => ?_)
          have h1 : Measurable fun M => b M (u M i) (e k) := by
            rw [hb]
            exact net_form_meas measurable_id (ih i i.isLt) measurable_const
          exact h1.smul (ih i i.isLt)
        have hgg : Measurable fun M => b M (g M) (g M) := by
          rw [hb]
          exact net_form_meas measurable_id hgm hgm
        have e1 : (fun M => sourceNets_unit (b M)
            (e k - ∑ i : Fin k, b M (u M i) (e k) • u M i)) =
            fun M => (((Real.sqrt (b M (g M) (g M)).re)⁻¹ : ℝ) : ℂ) • g M := by
          funext M
          simp only [sourceNets_unit, hg]
        rw [e1]
        exact (Complex.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
          (Complex.measurable_re.comp hgg)).inv)).smul hgm
    exact (measurable_pi_apply i).comp (hmeas k)
  · have hstar : ∀ x y, b M y x = star (b M x y) := fun x y => by
      simp only [hb]
      rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hM.isHermitian.eq]
    have hsm : ∀ (c : ℂ) x y, b M x (c • y) = c * b M x y := fun c x y => by
      simp only [hb]
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hsupp : ∀ k (i : Fin n), k < (i : ℕ) → u M k i = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hi
        have h0 : (e k - ∑ j : Fin k, b M (u M j) (e k) • u M j) i = 0 := by
          rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero fun j _ => by
            rw [Pi.smul_apply, ih j j.isLt i (j.isLt.trans hi), smul_zero]]
          simp [he, hi.ne']
        rw [hrec]
        unfold sourceNets_unit
        rw [Pi.smul_apply, h0, smul_zero]
    have horth : ∀ k < n, b M (u M k) (u M k) = 1 ∧ ∀ i < k, b M (u M i) (u M k) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        obtain ⟨g, hg⟩ : ∃ g, g = e k - ∑ j : Fin k, b M (u M j) (e k) • u M j := ⟨_, rfl⟩
        have hg1 : g ⟨k, hk⟩ = 1 := by
          rw [hg, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero fun j _ => by
            rw [Pi.smul_apply, hsupp j ⟨k, hk⟩ j.isLt, smul_zero]]
          simp [he]
        have hg0 : g ≠ 0 := fun h => by simp [h] at hg1
        have hpos : 0 < b M g g := by
          simp only [hb]
          exact hM.dotProduct_mulVec_pos hg0
        obtain ⟨r, hr⟩ : ∃ r, r = (b M g g).re := ⟨_, rfl⟩
        have hr0 : 0 < r := hr ▸ (Complex.lt_def.1 hpos).1
        have hbg : b M g g = (r : ℂ) :=
          Complex.ext (by rw [hr, Complex.ofReal_re])
            (by rw [Complex.ofReal_im]; exact (Complex.lt_def.1 hpos).2.symm)
        obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt r)⁻¹ := ⟨_, rfl⟩
        have huk : u M k = (c : ℂ) • g := by
          rw [hrec, ← hg, hc, hr]
          simp only [sourceNets_unit]
        have hcc : c * c * r = 1 := by
          rw [hc, ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
        refine ⟨?_, fun i hi => ?_⟩
        · rw [huk, hsm, hstar g, hsm, hbg, star_mul', Complex.star_def, Complex.conj_ofReal,
            Complex.conj_ofReal, ← mul_assoc]
          exact_mod_cast hcc
        · have hin : i < n := hi.trans hk
          have hsum : b M (u M i) g = 0 := by
            have h1 : ∀ j : Fin k, b M (u M i) (b M (u M j) (e k) • u M j) =
                if j = ⟨i, hi⟩ then b M (u M i) (e k) else 0 := fun j => by
              rw [hsm]
              split_ifs with h
              · rw [h, (ih i hi hin).1, mul_one]
              · have h2 : b M (u M i) (u M j) = 0 := by
                  rcases lt_or_gt_of_ne (fun h' : (j : ℕ) = i => h (Fin.ext h')) with hj | hj
                  · rw [hstar (u M j), (ih i hi hin).2 j hj, star_zero]
                  · exact (ih j j.isLt (j.isLt.trans hk)).2 i hj
                rw [h2, mul_zero]
            have h3 : b M (u M i) (∑ j : Fin k, b M (u M j) (e k) • u M j) =
                ∑ j : Fin k, b M (u M i) (b M (u M j) (e k) • u M j) := by
              simp only [hb]
              rw [mulVec_sum, dotProduct_sum]
            have h4 : b M (u M i) g = b M (u M i) (e k) -
                b M (u M i) (∑ j : Fin k, b M (u M j) (e k) • u M j) := by
              rw [hg]
              simp only [hb]
              rw [mulVec_sub, dotProduct_sub]
            rw [h4, h3, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_eq' Finset.univ,
              ite_eq_left (Finset.mem_univ _), sub_self]
          rw [huk, hsm, hsum, mul_zero]
    ext i k
    have h : ((Matrix.of fun i k : Fin n => u M k i)ᴴ * M * Matrix.of fun i k : Fin n => u M k i)
        i k = b M (u M i) (u M k) := by
      rw [hb, Matrix.mul_assoc]
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, dotProduct, mulVec,
        Pi.star_apply]
    rw [h, Matrix.one_apply]
    split_ifs with hik
    · rw [hik]
      exact (horth k k.isLt).1
    · rcases lt_or_gt_of_ne (fun h' : (i : ℕ) = k => hik (Fin.ext h')) with h' | h'
      · exact (horth k k.isLt).2 i h'
      · rw [hstar (u M k), (horth i i.isLt).2 k h', star_zero]

/-! ### The nets -/

/-- §16.3 [sub:sources-3]: at most `((1 + 2/ϱ)²)^n` maps, Borel in the Gram matrix `M`, that form a
net of radius `ϱ` of the unit sphere of `f*Mf` for every positive definite `M`. -/
theorem coeffNet_exists {ϱ : ℝ} (hϱ : 0 < ϱ ∧ ϱ < 1) (n : ℕ) :
    ∃ (N : ℕ) (pt : Fin N → Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ),
      (N : ℝ) ≤ ((1 + 2 / ϱ) ^ 2) ^ n ∧ (∀ i, Measurable (pt i)) ∧
      ∀ M : Matrix (Fin n) (Fin n) ℂ, M.PosDef →
        IsCoeffNet (fun f => (star f ⬝ᵥ (M *ᵥ f)).re) ϱ fun i => pt i M := by
  obtain ⟨T, hT1, hT2, hT3⟩ := srcNets_sphereNet ϱ hϱ.1 hϱ.2 n
  obtain ⟨S, hSm, hS⟩ := net_frame n
  refine ⟨T.card, fun i M => S M *ᵥ WithLp.ofLp (T.equivFin.symm i).val, hT2, fun i => ?_,
    fun M hM => ?_⟩
  · refine Measurable.of_eval fun a => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ => (hSm a k).mul_const _
  have h1 := hS M hM
  have h2 : S M * ((S M)ᴴ * M) = 1 := mul_eq_one_comm.1 h1
  have hsq : ∀ x : EuclideanSpace ℂ (Fin n),
      (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re = ‖x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hform : ∀ x : EuclideanSpace ℂ (Fin n),
      (star (S M *ᵥ WithLp.ofLp x) ⬝ᵥ (M *ᵥ (S M *ᵥ WithLp.ofLp x))).re = ‖x‖ ^ 2 := fun x => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1, one_mulVec, hsq]
  refine ⟨fun i => ?_, fun f hf => ?_⟩
  · dsimp only
    rw [hform, hT1 _ (T.equivFin.symm i).property, one_pow]
  dsimp only at hf ⊢
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℂ (Fin n), x = WithLp.toLp 2 (((S M)ᴴ * M) *ᵥ f) :=
    ⟨_, rfl⟩
  have hSx : S M *ᵥ WithLp.ofLp x = f := by
    rw [hx, WithLp.ofLp_toLp, mulVec_mulVec, h2, one_mulVec]
  have hx1 : ‖x‖ = 1 := by
    have h := hform x
    rw [hSx, hf] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow, ← h])
  obtain ⟨v, hv, h3⟩ := hT3 x hx1
  refine ⟨T.equivFin ⟨v, hv⟩, ?_⟩
  have e : f - S M *ᵥ WithLp.ofLp v = S M *ᵥ WithLp.ofLp (x - v) := by
    rw [WithLp.ofLp_sub, mulVec_sub, hSx]
  simp only [Equiv.symm_apply_apply]
  rw [e, hform]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- The net of a coefficient map `D` at a state: the maps of `coeffNet_exists` at the Gram matrix of
`B_s`, §16.3 [sub:sources-3]. -/
theorem mapNet_exists {ϱ : ℝ} (hϱ : 0 < ϱ ∧ ϱ < 1) (n : ℕ) :
    ∃ (N : ℕ) (pt : Fin N → Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ),
      (N : ℝ) ≤ ((1 + 2 / ϱ) ^ 2) ^ n ∧ (∀ i, Measurable (pt i)) ∧
      ∀ (l : ℕ) [NeZero l] (d : RespData l) (κ : ℝ) (D : Matrix (Site l) (Fin n) ℂ), 0 < κ →
        (∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im) →
        IsCoeffNet (mapForm d κ D) ϱ fun i => pt i (mapGram d κ D) := by
  obtain ⟨N, pt, hN, hm, h⟩ := coeffNet_exists hϱ n
  refine ⟨N, pt, hN, hm, fun l _ d κ D hκ hR => ?_⟩
  obtain ⟨hp, he⟩ := mapGram_posDef d hκ hR D
  rw [show mapForm d κ D = fun f => (star f ⬝ᵥ (mapGram d κ D *ᵥ f)).re from funext he]
  exact h _ hp

/-! ### The metric `√B_s` -/

/-- `B_s` is homogeneous of degree two. -/
private theorem net_smul (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (c : ℂ) (f : Fin n → ℂ) : mapForm d κ D (c • f) = ‖c‖ ^ 2 * mapForm d κ D f := by
  have h : (star (c • (D *ᵥ f)) ⬝ᵥ (d.G *ᵥ (c • (D *ᵥ f)))).im =
      ‖c‖ ^ 2 * (star (D *ᵥ f) ⬝ᵥ (d.G *ᵥ (D *ᵥ f))).im := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  unfold mapForm
  rw [mulVec_smul, h]
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  ring

/-- The square root of a nonnegative `B_s` satisfies the triangle inequality, also for dependent
source columns. -/
private theorem net_triangle (d : RespData l) (κ : ℝ) {n : ℕ} (D : Matrix (Site l) (Fin n) ℂ)
    (h0 : ∀ f, 0 ≤ mapForm d κ D f) (f g : Fin n → ℂ) :
    Real.sqrt (mapForm d κ D (f + g)) ≤
      Real.sqrt (mapForm d κ D f) + Real.sqrt (mapForm d κ D g) := by
  have hline : ∀ t : ℝ, mapForm d κ D (f + (t : ℂ) • g) = mapForm d κ D f +
      t * (mapForm d κ D (f + g) - mapForm d κ D f - mapForm d κ D g) +
      t ^ 2 * mapForm d κ D g := by
    intro t
    have hn : ∀ a b : ℂ, ‖a + (t : ℂ) * b‖ ^ 2 =
        ‖a‖ ^ 2 + t * (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) + t ^ 2 * ‖b‖ ^ 2 := by
      intro a b
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    unfold mapForm
    simp only [mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.add_im, Complex.im_ofReal_mul, Pi.add_apply, Pi.smul_apply, hn,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  obtain ⟨c, hc⟩ : ∃ c, c = mapForm d κ D (f + g) - mapForm d κ D f - mapForm d κ D g :=
    ⟨_, rfl⟩
  have hd : discrim (mapForm d κ D g) c (mapForm d κ D f) ≤ 0 := discrim_le_zero fun t => by
    have h := h0 (f + (t : ℂ) • g)
    rw [hline, ← hc] at h
    linarith
  have hcs : c ≤ 2 * (Real.sqrt (mapForm d κ D f) * Real.sqrt (mapForm d κ D g)) := by
    refine (le_abs_self c).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, Real.sq_sqrt (h0 f), Real.sq_sqrt (h0 g)]
    unfold discrim at hd
    linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (h0 f), Real.sq_sqrt (h0 g)]
  linarith

/-- The distance of the normalizations of `x` and `p` in a seminorm `σ` is at most
`2σ(x − p)/σ(x)`. -/
private theorem net_dist {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : V → ℝ)
    (hsm : ∀ (c : ℂ) v, σ (c • v) = ‖c‖ * σ v) (hadd : ∀ x y, σ (x + y) ≤ σ x + σ y) {x p : V}
    (hx : 0 < σ x) (hp : 0 < σ p) :
    σ ((((σ x)⁻¹ : ℝ) : ℂ) • x - (((σ p)⁻¹ : ℝ) : ℂ) • p) ≤ 2 * σ (x - p) / σ x := by
  have hneg : σ (p - x) = σ (x - p) := by
    rw [← neg_sub, ← neg_one_smul ℂ, hsm, norm_neg, norm_one, one_mul]
  have h2 : σ p ≤ σ x + σ (x - p) := by
    have h := hadd x (p - x)
    rwa [add_sub_cancel, hneg] at h
  have h3 : σ x ≤ σ p + σ (x - p) := by
    have h := hadd p (x - p)
    rwa [add_sub_cancel] at h
  have h1 : (((σ x)⁻¹ : ℝ) : ℂ) • x - (((σ p)⁻¹ : ℝ) : ℂ) • p =
      (((σ x)⁻¹ : ℝ) : ℂ) • (x - p) + ((((σ x)⁻¹ - (σ p)⁻¹ : ℝ)) : ℂ) • p := by
    push_cast
    module
  have h4 : |(σ x)⁻¹ - (σ p)⁻¹| * σ p ≤ σ (x - p) / σ x := by
    have e : (σ x)⁻¹ - (σ p)⁻¹ = (σ p - σ x) / (σ x * σ p) := by
      field_simp
    have e' : |σ p - σ x| / (σ x * σ p) * σ p = |σ p - σ x| / σ x := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hx hp), e']
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hx.le
  rw [h1]
  refine (hadd _ _).trans ?_
  rw [hsm, hsm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hx)]
  refine (add_le_add le_rfl h4).trans (le_of_eq ?_)
  ring

/-! ### Polarization -/

/-- Two numbers in `[0, K]` with `a ≤ b + Kδ` have `a² ≤ b² + 2K²δ` and `a⁴ ≤ b⁴ + 4K⁴δ`. -/
private theorem net_pow {a b K δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haK : a ≤ K) (hbK : b ≤ K)
    (hab : a ≤ b + K * δ) (hδ : 0 ≤ δ) :
    a ^ 2 ≤ b ^ 2 + 2 * K ^ 2 * δ ∧ a ^ 4 ≤ b ^ 4 + 4 * K ^ 4 * δ := by
  have hK : 0 ≤ K := ha.trans haK
  have h0 : 0 ≤ K ^ 2 * δ := mul_nonneg (sq_nonneg _) hδ
  have h2 : a ^ 2 ≤ b ^ 2 + 2 * K ^ 2 * δ := by
    rcases le_total a b with h | h
    · linarith [pow_le_pow_left₀ ha h 2]
    · have h3 := mul_le_mul (show a - b ≤ K * δ by linarith) (show a + b ≤ 2 * K by linarith)
        (by positivity) (mul_nonneg hK hδ)
      nlinarith [h3]
  refine ⟨h2, ?_⟩
  rcases le_total a b with h | h
  · have : 0 ≤ 4 * K ^ 4 * δ := by positivity
    linarith [pow_le_pow_left₀ ha h 4]
  · have h3 : a ^ 2 + b ^ 2 ≤ 2 * K ^ 2 := by
      linarith [pow_le_pow_left₀ ha haK 2, pow_le_pow_left₀ hb hbK 2]
    have h4 := mul_le_mul (show a ^ 2 - b ^ 2 ≤ 2 * K ^ 2 * δ by linarith) h3
      (by positivity) (by positivity)
    nlinarith [h4]

/-- A linear map of size at most `K` in a seminorm `σ`: at two unit vectors within distance `δ` the
second and fourth powers of its size differ by at most `2K²δ` and `4K⁴δ`. -/
private theorem net_map {V X : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : V →ₗ[ℂ] X) (σ : V → ℝ) {K δ : ℝ} (hK : ∀ v, ‖T v‖ ≤ K * σ v)
    (hK0 : 0 ≤ K) {u q : V} (hu : σ u = 1) (hq : σ q = 1) (huq : σ (u - q) ≤ δ) (hδ : 0 ≤ δ) :
    ‖T u‖ ^ 2 ≤ ‖T q‖ ^ 2 + 2 * K ^ 2 * δ ∧ ‖T u‖ ^ 4 ≤ ‖T q‖ ^ 4 + 4 * K ^ 4 * δ := by
  refine net_pow (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ hδ
  · exact (hK u).trans_eq (by rw [hu, mul_one])
  · exact (hK q).trans_eq (by rw [hq, mul_one])
  · have h := norm_le_norm_add_norm_sub' (T u) (T q)
    rw [← map_sub] at h
    exact h.trans (add_le_add le_rfl ((hK _).trans (mul_le_mul_of_nonneg_left huq hK0)))

/-- `‖z‖⁴_{4,c}` is the sum of the fourth powers of `c^{−1/4}z`. -/
private theorem net_fourth {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : Site l → ℂ) :
    wNorm 4 c z ^ 4 =
      ∑ a, ‖(((Real.sqrt (Real.sqrt (c a)))⁻¹ : ℝ) : ℂ) * z a‖ ^ 4 := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖z a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have e : wNorm 4 c z ^ 4 = ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖z a‖ ^ (4 : ℝ) := by
    unfold wNorm
    rw [one_div]
    exact_mod_cast Real.rpow_inv_natCast_pow h0 (by norm_num : (4 : ℕ) ≠ 0)
  rw [e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : c a ^ (1 - (4 : ℝ) / 2) = (c a)⁻¹ := by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : Real.sqrt (Real.sqrt (c a)) ^ 4 = c a := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hc a).le]
  have h3 : ‖z a‖ ^ (4 : ℝ) = ‖z a‖ ^ 4 := by exact_mod_cast Real.rpow_natCast ‖z a‖ 4
  rw [h1, h3, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, inv_pow, h2]

/-- The fourth power of the norm of `PiLp 4` is the sum of the fourth powers. -/
private theorem net_norm_four (x : Site l → ℂ) :
    ‖WithLp.toLp 4 x‖ ^ 4 = ∑ a, ‖x a‖ ^ 4 := by
  have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by simp
  rw [PiLp.norm_eq_sum (by rw [h4]; norm_num), h4]
  simp only [Real.rpow_natCast, one_div]
  exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

/-- The extension from the points to the whole space, §16.3 [sub:sources-3]: with the caps `Ĥ` on
all of the space, a comparison of the metrics by the factor two and a net of radius `ϱ` of the
frozen metric, bounds `h` at the points and pairs of points give the tests with `h + 8ϱĤ` for
`N_j`, `h + 16ϱĤ` for `F_j` and `h + 8√2ϱĤ` for the parts of `A_j`. -/
theorem mapTests_extend (dr ds : RespData l) {κr κs ϱ : ℝ} (hκ : 0 < κr) (hϱ : 0 ≤ ϱ)
    (hR : ∀ ξ : Site l → ℂ, 0 ≤ (star ξ ⬝ᵥ (dr.G *ᵥ ξ)).im) (hmass : ∀ a, 0 < ds.mass a)
    (φ : Site l → ℝ) (m : ℕ) {n N : ℕ} (D : Matrix (Site l) (Fin n) ℂ) (pt : Fin N → Fin n → ℂ)
    (hnet : IsCoeffNet (mapForm dr κr D) ϱ pt)
    (hcmp : ∀ f, mapForm dr κr D f / 2 ≤ mapForm ds κs D f ∧
      mapForm ds κs D f ≤ 2 * mapForm dr κr D f)
    (CN CF CA hN hF hA : ℕ → ℝ) (hcap : MapTests ds κs φ m CN CF CA D)
    (hpt : ∀ (rev : Bool) (i : Fin N), ∀ j ≤ m,
      (1 ≤ j → outN ds φ j rev (D *ᵥ pt i) ≤ hN j * mapForm ds κs D (pt i)) ∧
      outF ds φ j rev (D *ᵥ pt i) ≤ hF j * mapForm ds κs D (pt i) ^ 2 ∧
      (1 ≤ j → ∀ (i' : Fin N) (im : Bool),
        |partC im (srcPair ds φ j rev (D *ᵥ pt i') (D *ᵥ pt i))| ≤
          hA j * Real.sqrt (mapForm ds κs D (pt i')) * Real.sqrt (mapForm ds κs D (pt i)))) :
    MapTests ds κs φ m (fun j => hN j + 8 * ϱ * CN j) (fun j => hF j + 16 * ϱ * CF j)
      (fun j => hA j + 8 * Real.sqrt 2 * ϱ * CA j) D := by
  have : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩
  -- the two metrics are positive definite
  have hBr : ∀ g, g ≠ 0 → 0 < mapForm dr κr D g := fun g hg => by
    obtain ⟨hp, he⟩ := mapGram_posDef dr hκ hR D
    rw [he]
    exact (Complex.lt_def.1 (hp.dotProduct_mulVec_pos hg)).1
  have hB0 : ∀ g, 0 ≤ mapForm ds κs D g := fun g => by
    rcases eq_or_ne g 0 with rfl | hg
    · exact le_of_eq (by simp [mapForm])
    · linarith [hBr g hg, (hcmp g).1]
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin n → ℂ) → ℝ, σ = fun g => Real.sqrt (mapForm ds κs D g) :=
    ⟨_, rfl⟩
  have hσB : ∀ g, Real.sqrt (mapForm ds κs D g) = σ g := fun g => by simp only [hσ]
  have hσ0 : ∀ g, 0 ≤ σ g := fun g => by
    rw [← hσB]
    exact Real.sqrt_nonneg _
  have hσsq : ∀ g, mapForm ds κs D g = σ g ^ 2 := fun g => by
    rw [← hσB, Real.sq_sqrt (hB0 g)]
  have hσpos : ∀ g, g ≠ 0 → 0 < σ g := fun g hg => by
    rw [← hσB]
    exact Real.sqrt_pos.2 (by linarith [hBr g hg, (hcmp g).1])
  have hσsm : ∀ (c : ℂ) (g), σ (c • g) = ‖c‖ * σ g := fun c g => by
    rw [← hσB, ← hσB, net_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hσadd : ∀ x y, σ (x + y) ≤ σ x + σ y := fun x y => by
    simp only [← hσB]
    exact net_triangle ds κs D hB0 x y
  have hunit : ∀ g, g ≠ 0 → σ ((((σ g)⁻¹ : ℝ) : ℂ) • g) = 1 := fun g hg => by
    rw [hσsm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hσpos g hg)),
      inv_mul_cancel₀ (hσpos g hg).ne']
  -- the point of the net for a direction
  have hnear : ∀ g, g ≠ 0 → ∃ i, pt i ≠ 0 ∧
      σ ((((σ g)⁻¹ : ℝ) : ℂ) • g - (((σ (pt i))⁻¹ : ℝ) : ℂ) • pt i) ≤ 4 * ϱ := by
    intro g hg
    have hr := Real.sqrt_pos.2 (hBr g hg)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt (mapForm dr κr D g))⁻¹ := ⟨_, rfl⟩
    have hc0 : 0 < c := hc ▸ inv_pos.2 hr
    obtain ⟨x, hx⟩ : ∃ x : Fin n → ℂ, x = (c : ℂ) • g := ⟨_, rfl⟩
    have hx1 : mapForm dr κr D x = 1 := by
      rw [hx, net_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, hc, inv_pow,
        Real.sq_sqrt (hBr g hg).le, inv_mul_cancel₀ (hBr g hg).ne']
    obtain ⟨i, hi⟩ := hnet.2 x hx1
    have hp1 := hnet.1 i
    have hp0 : pt i ≠ 0 := fun h => by
      rw [h] at hp1
      simp [mapForm] at hp1
    have hx0 : x ≠ 0 := fun h => by
      rw [h] at hx1
      simp [mapForm] at hx1
    have hσx : 0 < σ x := hσpos x hx0
    have hd : σ (x - pt i) ≤ 2 * ϱ * σ x := by
      rw [← hσB (x - pt i), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 := (hcmp (x - pt i)).2
      have h2 := (hcmp x).1
      rw [hx1] at h2
      rw [mul_pow, ← hσsq x]
      nlinarith [sq_nonneg ϱ]
    have hsame : (((σ x)⁻¹ : ℝ) : ℂ) • x = (((σ g)⁻¹ : ℝ) : ℂ) • g := by
      have h1 : σ x = c * σ g := by
        rw [hx, hσsm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      have h2 : (σ x)⁻¹ * c = (σ g)⁻¹ := by
        rw [h1, mul_inv, mul_right_comm, inv_mul_cancel₀ hc0.ne', one_mul]
      rw [← h2, hx, smul_smul]
      push_cast
      rfl
    refine ⟨i, hp0, ?_⟩
    rw [← hsame]
    refine (net_dist σ hσsm hσadd hσx (hσpos _ hp0)).trans ?_
    rw [div_le_iff₀ hσx]
    linarith
  intro rev f j hj
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Site l) (Fin n) ℂ, Z = Rmat ds * srcDer ds φ j rev * D :=
    ⟨_, rfl⟩
  have hZv : ∀ v, srcOut ds φ j rev (D *ᵥ v) = Z *ᵥ v := fun v => by
    rw [hZ]
    unfold srcOut
    rw [mulVec_mulVec]
  obtain ⟨TN, hTN⟩ : ∃ TN : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site l),
      ∀ v, outN ds φ j rev (D *ᵥ v) = ‖TN v‖ ^ 2 := by
    refine ⟨(WithLp.linearEquiv 2 ℂ (Site l → ℂ)).symm.toLinearMap ∘ₗ Z.mulVecLin, fun v => ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    unfold outN l2sq
    rw [hZv]
    simp
  obtain ⟨TF, hTF⟩ : ∃ TF : (Fin n → ℂ) →ₗ[ℂ] PiLp 4 (fun _ : Site l => ℂ),
      ∀ v, outF ds φ j rev (D *ᵥ v) = ‖TF v‖ ^ 4 := by
    refine ⟨(WithLp.linearEquiv 4 ℂ (Site l → ℂ)).symm.toLinearMap ∘ₗ (diagonal
      (fun a => (((Real.sqrt (Real.sqrt (ds.mass a)))⁻¹ : ℝ) : ℂ)) * Z).mulVecLin, fun v => ?_⟩
    have e : ((WithLp.linearEquiv 4 ℂ (Site l → ℂ)).symm.toLinearMap ∘ₗ (diagonal
        (fun a => (((Real.sqrt (Real.sqrt (ds.mass a)))⁻¹ : ℝ) : ℂ)) * Z).mulVecLin) v =
        WithLp.toLp 4 (fun a =>
          (((Real.sqrt (Real.sqrt (ds.mass a)))⁻¹ : ℝ) : ℂ) * (Z *ᵥ v) a) := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply,
        mulVecLin_apply, ← mulVec_mulVec]
      exact congrArg _ (funext fun a => mulVec_diagonal _ _ a)
    rw [e, net_norm_four]
    unfold outF
    rw [hZv, net_fourth hmass]
  have hdiv : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (T : (Fin n → ℂ) →ₗ[ℂ] X) (g), g ≠ 0 →
      ‖T ((((σ g)⁻¹ : ℝ) : ℂ) • g)‖ = ‖T g‖ / σ g := fun T g hg => by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hσpos g hg)), inv_mul_eq_div]
  rcases eq_or_ne f 0 with rfl | hf
  · have hf0 : mapForm ds κs D 0 = 0 := by simp [mapForm]
    refine ⟨fun _ => ?_, ?_, fun _ g im => ?_⟩
    · rw [hTN, map_zero, norm_zero, hf0]
      simp
    · rw [hTF, map_zero, norm_zero, hf0]
      simp
    · rw [hf0]
      simp [srcPair, partC]
  have hσf := hσpos f hf
  have hBf : 0 < mapForm ds κs D f := by
    rw [hσsq]
    positivity
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℂ, u = (((σ f)⁻¹ : ℝ) : ℂ) • f := ⟨_, rfl⟩
  have hu1 : σ u = 1 := hu ▸ hunit f hf
  obtain ⟨i, hi0, hi⟩ := hnear f hf
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℂ, q = (((σ (pt i))⁻¹ : ℝ) : ℂ) • pt i := ⟨_, rfl⟩
  have hq1 : σ q = 1 := hq ▸ hunit _ hi0
  rw [← hu, ← hq] at hi
  have hσp := hσpos _ hi0
  refine ⟨fun hj1 => ?_, ?_, fun hj1 g im => ?_⟩
  · have hC : 0 ≤ CN j := by
      have h := (hcap rev f j hj).1 hj1
      rw [hTN] at h
      exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) hBf
    have hK : ∀ v, ‖TN v‖ ≤ Real.sqrt (CN j) * σ v := fun v => by
      have h := (hcap rev v j hj).1 hj1
      rw [hTN, hσsq] at h
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (hσ0 v)) two_ne_zero).1 ?_
      rwa [mul_pow, Real.sq_sqrt hC]
    have hpoint : ‖TN q‖ ^ 2 ≤ hN j := by
      have h := (hpt rev i j hj).1 hj1
      rw [hTN, hσsq] at h
      rw [hq, hdiv TN _ hi0, div_pow, div_le_iff₀ (pow_pos hσp 2)]
      exact h
    have h := (net_map TN σ hK (Real.sqrt_nonneg _) hu1 hq1 hi (by positivity)).1
    rw [Real.sq_sqrt hC] at h
    have h' : ‖TN u‖ ^ 2 ≤ hN j + 8 * ϱ * CN j := by linarith
    rw [hu, hdiv TN _ hf, div_pow, div_le_iff₀ (pow_pos hσf 2)] at h'
    rw [hTN, hσsq]
    exact h'
  · have hC : 0 ≤ CF j := by
      have h := (hcap rev f j hj).2.1
      rw [hTF] at h
      exact nonneg_of_mul_nonneg_left ((pow_nonneg (norm_nonneg _) 4).trans h) (pow_pos hBf 2)
    obtain ⟨K, hK0, hK4⟩ : ∃ K : ℝ, 0 ≤ K ∧ K ^ 4 = CF j := by
      refine ⟨Real.sqrt (Real.sqrt (CF j)), Real.sqrt_nonneg _, ?_⟩
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hC]
    have hK : ∀ v, ‖TF v‖ ≤ K * σ v := fun v => by
      have h := (hcap rev v j hj).2.1
      rw [hTF, hσsq, ← pow_mul] at h
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (hσ0 v))
        (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      rwa [mul_pow, hK4]
    have hpoint : ‖TF q‖ ^ 4 ≤ hF j := by
      have h := (hpt rev i j hj).2.1
      rw [hTF, hσsq, ← pow_mul] at h
      rw [hq, hdiv TF _ hi0, div_pow, div_le_iff₀ (pow_pos hσp 4)]
      exact h
    have h := (net_map TF σ hK hK0 hu1 hq1 hi (by positivity)).2
    rw [hK4] at h
    have h' : ‖TF u‖ ^ 4 ≤ hF j + 16 * ϱ * CF j := by linarith
    rw [hu, hdiv TF _ hf, div_pow, div_le_iff₀ (pow_pos hσf 4)] at h'
    rw [hTF, hσsq, ← pow_mul]
    exact h'
  · rw [hσB, hσB]
    obtain ⟨A, hA'⟩ : ∃ A : (Fin n → ℂ) → (Fin n → ℂ) → ℂ,
        A = fun x y => srcPair ds φ j rev (D *ᵥ x) (D *ᵥ y) := ⟨_, rfl⟩
    have hAv : ∀ x y, srcPair ds φ j rev (D *ᵥ x) (D *ᵥ y) = A x y := fun x y => by
      simp only [hA']
    have hAsm : ∀ (a b : ℝ) x y, A ((a : ℂ) • x) ((b : ℂ) • y) = ((a * b : ℝ) : ℂ) * A x y :=
      fun a b x y => by
        simp only [hA', srcPair, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
    have hAsub : ∀ x y x' y', A x y - A x' y' = A (x - x') y + A x' (y - y') :=
      fun x y x' y' => by
        simp only [hA', srcPair, mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub]
        ring
    have hsm : ∀ (r : ℝ) (z : ℂ), partC im ((r : ℂ) * z) = r * partC im z := fun r z => by
      unfold partC
      split_ifs
      · exact Complex.im_ofReal_mul _ _
      · exact Complex.re_ofReal_mul _ _
    have hle : ∀ z w : ℂ, |partC im z| ≤ |partC im w| + ‖z - w‖ := fun z w => by
      have h1 : partC im z = partC im w + partC im (z - w) := by
        unfold partC
        split_ifs <;> simp
      have h2 : |partC im (z - w)| ≤ ‖z - w‖ := by
        unfold partC
        split_ifs
        · exact Complex.abs_im_le_norm _
        · exact Complex.abs_re_le_norm _
      rw [h1]
      exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
    have hC : 0 ≤ CA j := by
      have h := (hcap rev f j hj).2.2 hj1 f im
      rw [hσB, mul_assoc] at h
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (mul_pos hσf hσf)
    have hAle : ∀ x y, ‖A x y‖ ≤ Real.sqrt 2 * CA j * σ x * σ y := fun x y => by
      have h1 := (hcap rev y j hj).2.2 hj1 x false
      have h2 := (hcap rev y j hj).2.2 hj1 x true
      simp only [partC, Bool.false_eq_true, ite_false, ite_true, hAv, hσB] at h1 h2
      have hM : 0 ≤ CA j * σ x * σ y := mul_nonneg (mul_nonneg hC (hσ0 x)) (hσ0 y)
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) hC) (hσ0 x)) (hσ0 y)) two_ne_zero).1 ?_
      have e : (Real.sqrt 2 * CA j * σ x * σ y) ^ 2 = 2 * (CA j * σ x * σ y) ^ 2 := by
        rw [show Real.sqrt 2 * CA j * σ x * σ y = Real.sqrt 2 * (CA j * σ x * σ y) by ring,
          mul_pow, Real.sq_sqrt zero_le_two]
      rw [e, Complex.sq_norm, Complex.normSq_apply]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3 h4
      nlinarith
    rw [hAv]
    rcases eq_or_ne g 0 with rfl | hg
    · have h1 : A 0 f = 0 := by simp [hA', srcPair]
      have h2 : σ 0 = 0 := by simp [← hσB, mapForm]
      rw [h1, h2]
      simp [partC]
    have hσg := hσpos g hg
    obtain ⟨v, hv⟩ : ∃ v : Fin n → ℂ, v = (((σ g)⁻¹ : ℝ) : ℂ) • g := ⟨_, rfl⟩
    have hv1 : σ v = 1 := hv ▸ hunit g hg
    obtain ⟨i', hi0', hi'⟩ := hnear g hg
    obtain ⟨p, hp⟩ : ∃ p : Fin n → ℂ, p = (((σ (pt i'))⁻¹ : ℝ) : ℂ) • pt i' := ⟨_, rfl⟩
    have hp1 : σ p = 1 := hp ▸ hunit _ hi0'
    rw [← hv, ← hp] at hi'
    have hσp' := hσpos _ hi0'
    have hpoint : |partC im (A p q)| ≤ hA j := by
      have h := (hpt rev i j hj).2.2 hj1 i' im
      rw [hAv, hσB, hσB, mul_assoc] at h
      rw [hp, hq, hAsm, hsm, abs_mul,
        abs_of_pos (mul_pos (inv_pos.2 hσp') (inv_pos.2 hσp)), ← mul_inv,
        inv_mul_le_iff₀ (mul_pos hσp' hσp), mul_comm _ (hA j)]
      exact h
    have hdiff : ‖A v u - A p q‖ ≤ 8 * Real.sqrt 2 * ϱ * CA j := by
      rw [hAsub]
      refine (norm_add_le _ _).trans ?_
      have h1 := hAle (v - p) u
      have h2 := hAle p (u - q)
      rw [hu1, mul_one] at h1
      rw [hp1, mul_one] at h2
      have hs : 0 ≤ Real.sqrt 2 * CA j := mul_nonneg (Real.sqrt_nonneg _) hC
      have h3 := h1.trans (mul_le_mul_of_nonneg_left hi' hs)
      have h4 := h2.trans (mul_le_mul_of_nonneg_left hi hs)
      linarith
    have hmain : |partC im (A v u)| ≤ hA j + 8 * Real.sqrt 2 * ϱ * CA j :=
      (hle _ (A p q)).trans (add_le_add hpoint hdiff)
    rw [hv, hu, hAsm, hsm, abs_mul,
      abs_of_pos (mul_pos (inv_pos.2 hσg) (inv_pos.2 hσf)), ← mul_inv,
      inv_mul_le_iff₀ (mul_pos hσg hσf)] at hmain
    exact hmain.trans_eq (by ring)

end AndersonEdge
