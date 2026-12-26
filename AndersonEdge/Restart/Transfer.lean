module

public import Anderson2D.Flow.ContinuationTheorem
public import Anderson2D.Return.RootFixed
public import AndersonEdge.Restart.Root

/-!
# The state after the marks: gap, caps, empirical error and moments

§22.3 [sub:restart-5]: two states of the same size and variance whose fields and kernels are close,
the marked state as such a pair, and the transfer of the gap, of the caps, of the empirical error
and of the moments `J_j`, each with an explicit loss.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- Two states of §22.3 [sub:restart-5] with the same size and variance. The first has the decay
(22.7) [eq:G40] with parameter `b`; the fields differ by at most `ε`, and the kernels by at most
`ε exp(−e^{−b}r)`. -/
structure MarkedPair (h b ε : ℝ) (d d' : RespData l) : Prop where
  /-- The same size. -/
  size_eq : d'.m = d.m
  /-- The same variance. -/
  var_eq : d'.β = d.β
  /-- The mesh. -/
  mesh : 0 < h ∧ h ≤ 1 ∧ 2 ≤ h * l
  /-- `b ≥ 0`, and the loss `ε` is nonnegative. -/
  range : 0 ≤ b ∧ 0 ≤ ε
  /-- The size is at least one. -/
  one_le : 1 ≤ d.m
  /-- `0 < β ≤ h²` and `uβ ≤ 2h²`. -/
  var : 0 < d.β ∧ d.β ≤ h ^ 2 ∧ d.m * d.β ≤ 2 * h ^ 2
  /-- `hℓ ≤ e^b`, with `ℓ = (u/β)^{1/2}`. -/
  length : h * ellOf d ≤ Real.exp b
  /-- `y ≥ e^{−b}`. -/
  low : ∀ x, Real.exp (-b) ≤ d.y x
  /-- `|ν| ≤ e^b`. -/
  field : ∀ x, ‖d.ν x‖ ≤ Real.exp b
  /-- The decay of the first kernel. -/
  decay : ExpKernel h b d.G
  /-- The fields are close. -/
  field_near : ∀ x, ‖d'.ν x - d.ν x‖ ≤ ε
  /-- The kernels are close. -/
  kernel_near : ∀ x y, ‖d'.G x y - d.G x y‖ ≤
    ε * Real.exp (-(Real.exp (-b) * (h * torusDist x y)))

/-! ### Elementary bounds -/

omit [NeZero l] in
/-- The two definitions of the torus distance agree. -/
private lemma transfer_dist (x y : Site l) : Anderson2D.torusDist x y = torusDist x y := rfl

/-- Minkowski's inequality for finite sums of squares. -/
private lemma transfer_mink {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖u a + v a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖u a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2) := by
  have h1 : 0 ≤ ∑ a ∈ s, ‖u a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ a ∈ s, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ a ∈ s, ‖u a + v a‖ ^ 2 ≤ ∑ a ∈ s, (‖u a‖ + ‖v a‖) ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ = (∑ a ∈ s, ‖u a‖ ^ 2) + 2 * (∑ a ∈ s, ‖u a‖ * ‖v a‖) + ∑ a ∈ s, ‖v a‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (Real.sqrt (∑ a ∈ s, ‖u a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖v a‖ ^ 2)) ^ 2 := by
        have h3 := Real.sum_mul_le_sqrt_mul_sqrt s (fun a => ‖u a‖) fun a => ‖v a‖
        rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
        linarith

/-- The triangle inequality for the operator bounds in the second norm. -/
private lemma transfer_op_add {M N : Matrix (Site l) (Site l) ℂ} {q t : ℝ} (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hM : OpNormLe M q) (hN : OpNormLe N t) : OpNormLe (M + N) (q + t) := by
  intro x
  have hx : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ q * Real.sqrt (∑ a, ‖x a‖ ^ 2) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hx]; exact hM x⟩
  have h2 : Real.sqrt (∑ a, ‖(N *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hx]; exact hN x⟩
  have h3 := transfer_mink Finset.univ (M *ᵥ x) (N *ᵥ x)
  have h4 : Real.sqrt (∑ a, ‖((M + N) *ᵥ x) a‖ ^ 2) ≤ (q + t) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
    rw [add_mulVec]
    simp only [Pi.add_apply]
    linarith
  have h5 := (Real.sqrt_le_iff.1 h4).2
  rwa [mul_pow, Real.sq_sqrt hx] at h5

/-- The Schur test with constant weights. -/
private lemma transfer_schur {M : Matrix (Site l) (Site l) ℂ} {K : Site l → Site l → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hK : ∀ x z, ‖M x z‖ ≤ K x z) (hrow : ∀ x, ∑ z, K x z ≤ t)
    (hcol : ∀ z, ∑ x, K x z ≤ t) : OpNormLe M t := by
  have h1 := Return.rootFixed_wschur Finset.univ Finset.univ M K (fun _ => 1) t
    (fun _ => one_pos) ht hK (fun x _ => by simpa using hrow x) fun z _ => by simpa using hcol z
  have e : Return.projOn (Finset.univ : Finset (Site l)) = 1 := by simp [Return.projOn]
  rwa [e, one_mul, mul_one] at h1

/-- The scaled sums of half the exponential of (22.7) [eq:G40] over rows and columns are at most
`Ce^{2b}`. -/
private lemma transfer_expsum : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b : ℝ), 0 < h → h ≤ 1 →
    2 ≤ h * l → 0 ≤ b → ∀ x : Site l,
      (∑ y, h ^ 2 * Real.exp (-(Real.exp (-b) * (h * torusDist x y) / 2))) ≤
          C * Real.exp b ^ 2 ∧
        (∑ y, h ^ 2 * Real.exp (-(Real.exp (-b) * (h * torusDist y x) / 2))) ≤
          C * Real.exp b ^ 2 := by
  obtain ⟨C, hC, H⟩ := unitMass_sum
  refine ⟨C, hC, fun l _ h b hh hh1 hl hb x => ?_⟩
  have hX : 0 < Real.exp b := Real.exp_pos b
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Site l) (Site l) ℂ, ∀ x y,
      ‖G x y‖ = Real.exp b * Real.exp (-(Real.exp (-b) * (h * torusDist x y))) :=
    ⟨fun x y => ((Real.exp b * Real.exp (-(Real.exp (-b) * (h * torusDist x y))) : ℝ) : ℂ),
      fun x y => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
  have hn : ‖((h ^ 2 : ℝ) : ℂ)‖ = h ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hU : UnitMass h (fun _ : Site l => ((h ^ 2 : ℝ) : ℂ)) 1 := by
    intro x m _ _ hm
    have h1 : ((Packet.latBox x m m).card : ℝ) ≤ m * m := by
      have h2 : (Packet.latBox x m m).card ≤ m * m := by
        unfold Packet.latBox
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_range]
      exact_mod_cast h2
    rw [Finset.sum_const, nsmul_eq_mul, hn]
    calc ((Packet.latBox x m m).card : ℝ) * h ^ 2 ≤ m * m * h ^ 2 := by gcongr
      _ = (h * m) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) hm
  have h1 := H l h b 1 G _ hh hh1 hl hb (fun x y => (hG x y).le) hU x
  have e3 : C * Real.exp (3 * b) * 1 = Real.exp b * (C * Real.exp b ^ 2) := by
    have : Real.exp (3 * b) = Real.exp b ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]; ring
  have key : ∀ t : ℝ, Real.exp b * Real.exp (-t) * h ^ 2 * Real.exp (t / 2) =
      Real.exp b * (h ^ 2 * Real.exp (-(t / 2))) := fun t => by
    have : Real.exp (-(t / 2)) = Real.exp (-t) * Real.exp (t / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [e3] at h1
  constructor
  · refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h1.1) hX
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hG, hn, key]
  · refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h1.2) hX
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hG, hn, mul_comm (h ^ 2) (_ * _), key]

/-- A constant times a power of `e^b` is absorbed by the exponent. -/
private lemma transfer_absorb {b C : ℝ} (hb : 0 ≤ b) (n : ℕ) (hn : (n : ℝ) ≤ C) :
    Real.exp b ^ n ≤ Real.exp (C * b) := by
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn hb)

/-- The premise on the loss gives `2εe^{2b} ≤ 1`. -/
private lemma transfer_small {b ε C : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (hC : 2 ≤ C)
    (h : C * ε * Real.exp (C * b) ≤ 1) : 2 * ε * Real.exp b ^ 2 ≤ 1 := by
  refine le_trans ?_ h
  have := transfer_absorb hb 2 (by exact_mod_cast hC)
  gcongr

/-! ### Consequences of the closeness of two states -/

namespace MarkedPair

variable {h b ε : ℝ} {d d' : RespData l}

/-- The ratios `β/u` of the two states agree. -/
private lemma transfer_h (hp : MarkedPair h b ε d d') : d'.h = d.h := by
  unfold RespData.h
  rw [hp.size_eq, hp.var_eq]

/-- The lengths `ℓ` of the two states agree. -/
private lemma transfer_ell (hp : MarkedPair h b ε d d') : ellOf d' = ellOf d := by
  unfold ellOf
  rw [hp.transfer_h]

/-- The scaled distances of the two states agree. -/
private lemma transfer_rho (hp : MarkedPair h b ε d d') (x y : Site l) :
    d'.rho x y = d.rho x y := by
  unfold RespData.rho
  rw [hp.transfer_h]

/-- The imaginary parts of the fields are close. -/
private lemma transfer_y (hp : MarkedPair h b ε d d') (x : Site l) : d.y x - ε ≤ d'.y x := by
  have h1 : |(d'.ν x - d.ν x).im| ≤ ε := (Complex.abs_im_le_norm _).trans (hp.field_near x)
  rw [Complex.sub_im] at h1
  have h2 := (abs_le.1 h1).1
  unfold RespData.y
  linarith

/-- An entry of the second kernel exceeds that of the first by at most `ε` times the exponential. -/
private lemma transfer_entry (hp : MarkedPair h b ε d d') (x y : Site l) :
    ‖d'.G x y‖ ≤ ‖d.G x y‖ + ε * Real.exp (-(Real.exp (-b) * (h * torusDist x y))) := by
  have h1 := hp.kernel_near x y
  have h2 := norm_add_le (d.G x y) (d'.G x y - d.G x y)
  rw [add_sub_cancel] at h2
  linarith

/-- The inverse imaginary parts: `0 < 1/y ≤ e^b`, `y' > 0` and `1/y' ≤ 1/y + 2εe^{2b}`. -/
private lemma transfer_inv (hp : MarkedPair h b ε d d') (hs : 2 * ε * Real.exp b ^ 2 ≤ 1)
    (x : Site l) : 0 < d.y x ∧ 0 < d'.y x ∧ 1 / d.y x ≤ Real.exp b ∧
      1 / d'.y x ≤ 1 / d.y x + 2 * ε * Real.exp b ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hp.range.1
  have hX0 : 0 < X := by linarith
  have hε := hp.range.2
  have h1 := hp.low x
  have h2 := hp.transfer_y x
  rw [Real.exp_neg, ← hX] at h1
  rw [← hX] at hs ⊢
  have hy : 0 < d.y x := (inv_pos.2 hX0).trans_le h1
  have h3 : 1 / d.y x ≤ X := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hX0 h1
  have h4 : 1 ≤ X * d.y x := by rwa [div_le_iff₀ hy] at h3
  have h5 : ε ≤ d.y x / 2 := by
    have h6 : 2 * ε * X ≤ 1 := by
      refine le_trans ?_ hs
      have : X ≤ X ^ 2 := le_self_pow₀ hX1 two_ne_zero
      gcongr
    have h7 : 2 * ε * X ≤ d.y x * X := by linarith
    linarith [le_of_mul_le_mul_right h7 hX0]
  have hy' : 0 < d'.y x := by linarith
  refine ⟨hy, hy', h3, ?_⟩
  have h8 : 1 / d'.y x ≤ 2 * (1 / d.y x) := by
    rw [mul_one_div, div_le_div_iff₀ hy' hy]
    linarith
  have h9 : 1 / d'.y x - 1 / d.y x = (d.y x - d'.y x) * (1 / d'.y x * (1 / d.y x)) := by
    field_simp
  have h10 : 0 < 1 / d.y x := by positivity
  have h11 : 0 < 1 / d'.y x := by positivity
  have h12 : (d.y x - d'.y x) * (1 / d'.y x * (1 / d.y x)) ≤ ε * (2 * X * X) := by
    have h13 : 1 / d'.y x * (1 / d.y x) ≤ 2 * X * X :=
      mul_le_mul (h8.trans (by linarith)) h3 h10.le (by positivity)
    exact mul_le_mul (by linarith) h13 (by positivity) hε
  linarith

end MarkedPair

/-! ### The gap -/

/-- The transfer of the gap: `‖Q⁺‖ ≤ q + Cεe^{Cb}`, §22.3 [sub:restart-5]. -/
theorem marked_gap : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b ε q : ℝ) (d d' : RespData l),
    MarkedPair h b ε d d' → ε ≤ 1 → 0 ≤ q → OpNormLe (analyticQ d.G d.β) q →
      OpNormLe (analyticQ d'.G d'.β) (q + C * ε * Real.exp (C * b)) := by
  obtain ⟨C, hC, H⟩ := transfer_expsum
  refine ⟨3 * C, by linarith, fun l _ h b ε q d d' hp hε1 hq hQ => ?_⟩
  obtain ⟨hh, hh1, hl⟩ := hp.mesh
  obtain ⟨hb, hε⟩ := hp.range
  obtain ⟨hβ, hβh, -⟩ := hp.var
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hsum := H l h b hh hh1 hl hb
  have hloss : 3 * ε * X * (C * X ^ 2) ≤ 3 * C * ε * Real.exp (3 * C * b) := by
    have h1 := transfer_absorb (C := 3 * C) hb 3 (by push_cast; linarith)
    rw [← hX] at h1
    calc 3 * ε * X * (C * X ^ 2) = 3 * C * ε * X ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hent : ∀ x z, ‖(analyticQ d'.G d'.β - analyticQ d.G d.β) x z‖ ≤
      3 * ε * X * (h ^ 2 * Real.exp (-(Real.exp (-b) * (h * torusDist x z) / 2))) := by
    intro x z
    have h1 := hp.kernel_near x z
    have h2 := hp.decay x z
    obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist x z) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    rw [← ht] at h1 h2 ⊢
    rw [← hX] at h2
    have e : (analyticQ d'.G d'.β - analyticQ d.G d.β) x z =
        (d.β : ℂ) * ((d'.G x z - d.G x z) * (d'.G x z - d.G x z + 2 * d.G x z)) := by
      rw [Matrix.sub_apply, analyticQ, analyticQ, Matrix.of_apply, Matrix.of_apply, hp.var_eq]
      ring
    have hE0 := Real.exp_pos (-t)
    have hE1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : ‖d'.G x z - d.G x z + 2 * d.G x z‖ ≤ 3 * X := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
      have a1 : ε * Real.exp (-t) ≤ 1 := (mul_le_of_le_one_right hε hE1).trans hε1
      have a2 : X * Real.exp (-t) ≤ X := mul_le_of_le_one_right (by linarith) hE1
      linarith
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    calc d.β * (‖d'.G x z - d.G x z‖ * ‖d'.G x z - d.G x z + 2 * d.G x z‖)
        ≤ h ^ 2 * (ε * Real.exp (-(t / 2)) * (3 * X)) := by
          have h4 : Real.exp (-t) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.2 (by linarith)
          have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 hε)
          gcongr
      _ = _ := by ring
  have ht : 0 ≤ 3 * C * ε * Real.exp (3 * C * b) := by positivity
  have hD := transfer_schur ht hent
    (fun x => by
      rw [← Finset.mul_sum]
      refine le_trans ?_ hloss
      have := (hsum x).1
      rw [← hX] at this
      gcongr)
    fun z => by
      rw [← Finset.mul_sum]
      refine le_trans ?_ hloss
      have := (hsum z).2
      rw [← hX] at this
      gcongr
  have h1 := transfer_op_add hq ht hQ hD
  rwa [add_sub_cancel] at h1

/-! ### The marked state -/

omit [NeZero l] in
/-- A real symmetric matrix shifted by a real diagonal is real symmetric. -/
private lemma transfer_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (U : Site l → ℝ) : RealSym (H0 + diagonal fun x => (U x : ℂ)) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (U x))), fun x z => ?_⟩
  rw [Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
  by_cases h : x = z
  · rw [h, diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ h, Complex.zero_im]

omit [NeZero l] in
/-- The two real diagonals commute in the base matrix. -/
private lemma transfer_ham (H0 : Matrix (Site l) (Site l) ℂ) (U Z : Site l → ℝ) :
    respHam' (H0 + diagonal fun x => (U x : ℂ)) Z =
      respHam' H0 Z + diagonal fun x => (U x : ℂ) := by
  unfold respHam'
  exact add_right_comm _ _ _

/-- At a gapped root the data of the state are given by the root. -/
private lemma transfer_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ q : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (hH : RealSym H0)
    (hν : IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν) (hγ : 0 < γ) :
    stateData' H0 E γ p =
      ⟨1 / γ, remVar γ p.2, (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹, ν⟩ := by
  unfold stateData' stateG'
  rw [(rootField_eq' hH hν hγ).2]

/-- The loss `Cεe^{Cc₁b}` at `ε = e^{−m+c₁b}` is at most `e^{−2b}` if `(c₁ + Cc₁ + C + 2)b ≤ m`. -/
private lemma transfer_loss {C c b m : ℝ} (hC : 1 ≤ C) (hb : 1 ≤ b)
    (hm : (c + C * c + C + 2) * b ≤ m) :
    C * Real.exp (-m + c * b) * Real.exp (C * (c * b)) ≤ Real.exp (-(2 * b)) := by
  have h1 : C ≤ Real.exp (C * b) := by
    have h2 := Real.add_one_le_exp (C * b)
    have h3 : C * 1 ≤ C * b := by gcongr
    linarith
  calc C * Real.exp (-m + c * b) * Real.exp (C * (c * b))
      ≤ Real.exp (C * b) * Real.exp (-m + c * b) * Real.exp (C * (c * b)) := by gcongr
    _ = Real.exp (C * b + (-m + c * b) + C * (c * b)) := by
        rw [Real.exp_add (_ + _), Real.exp_add (C * b)]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The marked state, §22.3 [sub:restart-5]: at a state in the domain for the base matrix `H₀`, with
the decay (22.7) [eq:G40], the gap `q` and `y ≥ e^{−b}`, a real diagonal `U` of mass `e^{−m}`,
`C₀b ≤ m`, leaves the state in the domain for `H₀ + diag(U)`, and the two states are close with
`ε = e^{−m+C₀b}` and the parameter `C₀b`. -/
theorem marked_state : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (h E γ b m q : ℝ)
    (H0 : Matrix (Site l) (Site l) ℂ) (U : Site l → ℝ) (p : (Site l → ℝ) × ℝ) (d : RespData l),
    0 < h → h ≤ 1 → 2 ≤ h * l → 0 < γ → γ ≤ 1 → 1 ≤ b → Real.log l ≤ Real.exp b → RealSym H0 →
    p ∈ rootDomain' H0 E γ → d = stateData' H0 E γ p → d.β ≤ h ^ 2 → d.m * d.β ≤ 2 * h ^ 2 →
    h * ellOf d ≤ Real.exp b → 0 ≤ q → Real.exp (-b) ≤ 1 - q → AnalyticGap (analyticQ d.G d.β) q →
    (∀ x, Real.exp (-b) ≤ d.y x) → ExpKernel h b d.G →
    UnitMass h (fun x => (U x : ℂ)) (Real.exp (-m)) → C₀ * b ≤ m →
    p ∈ rootDomain' (H0 + diagonal fun x => (U x : ℂ)) E γ ∧
      MarkedPair h (C₀ * b) (Real.exp (-m + C₀ * b)) d
        (stateData' (H0 + diagonal fun x => (U x : ℂ)) E γ p) := by
  obtain ⟨Cr, hCr, HR⟩ := restart_markedRoot
  obtain ⟨Cg, hCg, HG⟩ := marked_gap
  obtain ⟨c, hc⟩ : ∃ c, c = max Cr 2 := ⟨_, rfl⟩
  have hcr : Cr ≤ c := hc ▸ le_max_left _ _
  have hc2 : 2 ≤ c := hc ▸ le_max_right _ _
  have hCg0 : 0 ≤ Cg := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hcg : 0 ≤ Cg * c := mul_nonneg hCg0 hc0
  refine ⟨c + Cg * c + Cg + 2, by linarith, ?_⟩
  intro l _ h E γ b m q H0 U p d hh hh1 hl hγ hγ1 hb hlog hH hdom hd hβh hmβ hlen hq hgap1 hgap
    hlow hdec hU hm
  obtain ⟨ν, q₀, hν⟩ := hdom
  rw [transfer_state hH hν hγ] at hd
  obtain ⟨β, hβd⟩ : ∃ β, β = remVar γ p.2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; exact mul_pos hγ (Real.exp_pos _)
  obtain ⟨H, hHd⟩ : ∃ H, H = respHam' H0 p.1 := ⟨_, rfl⟩
  have hHs : RealSym H := by rw [hHd]; exact transfer_realSym hH p.1
  rw [← hβd, ← hHd] at hd hν
  subst hd
  have hq1 : q < 1 := by linarith [Real.exp_pos (-b)]
  have hb0 : 0 < b := by linarith
  have hmr : Cr * b ≤ m := by
    refine le_trans ?_ hm
    gcongr
    linarith
  obtain ⟨ν', hroot, hf, hk, -⟩ := HR l h E β b m q H ν (fun x => (U x : ℂ)) hh hh1 hl hβ hβh hb
    hlog hHs ⟨hν.1, hq, hq1, hgap⟩ hgap1 hlow hdec hU hmr
  -- the pair at every parameter above the two constants
  have hpair : ∀ a : ℝ, c ≤ a → MarkedPair h (a * b) (Real.exp (-m + a * b))
      ⟨1 / γ, β, (fieldPencil H E β ν)⁻¹, ν⟩
      ⟨1 / γ, β, (fieldPencil (H + diagonal fun x => (U x : ℂ)) E β ν')⁻¹, ν'⟩ := by
    intro a ha
    have hba : b ≤ a * b := le_mul_of_one_le_left hb0.le (by linarith)
    have hee : Real.exp (-m + Cr * b) ≤ Real.exp (-m + a * b) := by
      refine Real.exp_le_exp.2 (add_le_add_right ?_ _)
      gcongr
      linarith
    have h2a : Real.exp (-(a * b)) ≤ Real.exp (-(2 * b)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      gcongr
      linarith
    exact
      { size_eq := rfl
        var_eq := rfl
        mesh := ⟨hh, hh1, hl⟩
        range := ⟨hb0.le.trans hba, (Real.exp_pos _).le⟩
        one_le := (one_le_div hγ).2 hγ1
        var := ⟨hβ, hβh, hmβ⟩
        length := hlen.trans (Real.exp_le_exp.2 hba)
        low := fun x => (Real.exp_le_exp.2 (neg_le_neg hba)).trans (hlow x)
        field := fun x => by
          refine le_trans ?_ (Real.exp_le_exp.2 hba)
          have h1 := hdec x x
          refine (le_of_eq_of_le (congrArg _ (hν.1.2.1 x)) h1).trans
            (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_))
          have : 0 ≤ Real.exp (-b) * (h * torusDist x x) := by positivity
          linarith
        decay := hdec.mono hh.le hba
        field_near := fun x => (hf x).trans hee
        kernel_near := fun x y => (hk x y).trans (by
          refine mul_le_mul hee (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
            (Real.exp_pos _).le
          gcongr
          ) }
  -- the gap of the new state
  have hcm : c * b ≤ m := by
    refine le_trans ?_ hm
    gcongr
    linarith
  have hg := HG l h (c * b) (Real.exp (-m + c * b)) q _ _ (hpair c le_rfl)
    (Real.exp_le_one_iff.2 (by linarith)) hq hgap
  have hlt : q + Cg * Real.exp (-m + c * b) * Real.exp (Cg * (c * b)) < 1 := by
    have h1 := transfer_loss hCg hb hm
    have h2 : Real.exp (-(2 * b)) < Real.exp (-b) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hnew : IsGappedRoot (respHam' (H0 + diagonal fun x => (U x : ℂ)) p.1) E (remVar γ p.2)
      (q + Cg * Real.exp (-m + c * b) * Real.exp (Cg * (c * b))) ν' := by
    rw [transfer_ham, ← hβd, ← hHd]
    exact ⟨hroot, by positivity, hlt, hg⟩
  have hHU := transfer_realSym hH U
  refine ⟨(rootField_eq' hHU hnew hγ).1, ?_⟩
  rw [transfer_state hHU hnew hγ, transfer_ham, ← hβd, ← hHd]
  exact hpair _ (by linarith)

/-! ### The caps and the empirical error -/

/-- The transfer of the caps on the entries and on `1/y`, §22.3 [sub:restart-5]. -/
theorem marked_cap : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b ε bi : ℝ) (d d' : RespData l),
    MarkedPair h b ε d d' → C * ε * Real.exp (C * b) ≤ 1 →
    (∀ x z, Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ bi) →
      ∀ x z, Real.log (2 + (‖d'.G x z‖ + 1 / d'.y x)) ≤ bi + C * ε * Real.exp (C * b) := by
  refine ⟨2, one_le_two, fun l _ h b ε bi d d' hp hs hcap x z => ?_⟩
  obtain ⟨hb, hε⟩ := hp.range
  have hs2 := transfer_small hb hε le_rfl hs
  obtain ⟨hy, hy', -, h1⟩ := hp.transfer_inv hs2 x
  have h2 : ‖d'.G x z‖ ≤ ‖d.G x z‖ + ε := by
    refine (hp.transfer_entry x z).trans (add_le_add_right (mul_le_of_le_one_right hε
      (Real.exp_le_one_iff.2 ?_)) _)
    have h0 := hp.mesh.1
    have : 0 ≤ Real.exp (-b) * (h * torusDist x z) := by positivity
    linarith
  have hX : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [hX]
  have hX1 : 1 ≤ Real.exp b ^ 2 := one_le_pow₀ (Real.one_le_exp hb)
  have h3 : ε ≤ ε * Real.exp b ^ 2 := le_mul_of_one_le_right hε hX1
  obtain ⟨A, hA⟩ : ∃ A, A = 2 + (‖d.G x z‖ + 1 / d.y x) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by
    have h4 : 0 < 1 / d.y x := by positivity
    linarith [norm_nonneg (d.G x z)]
  have hA0 : 0 < A := by linarith
  have h5 := hcap x z
  rw [← hA] at h5
  have h6 : 2 + (‖d'.G x z‖ + 1 / d'.y x) ≤ A * (1 + 2 * ε * Real.exp b ^ 2) := by
    have h7 : 2 * (2 * ε * Real.exp b ^ 2) ≤ A * (2 * ε * Real.exp b ^ 2) := by gcongr
    linarith
  have hp1 : 0 < 1 + 2 * ε * Real.exp b ^ 2 := by positivity
  calc Real.log (2 + (‖d'.G x z‖ + 1 / d'.y x)) ≤ Real.log (A * (1 + 2 * ε * Real.exp b ^ 2)) :=
        Real.log_le_log (by positivity) h6
    _ = Real.log A + Real.log (1 + 2 * ε * Real.exp b ^ 2) := Real.log_mul hA0.ne' hp1.ne'
    _ ≤ bi + 2 * ε * Real.exp b ^ 2 := by linarith [Real.log_le_sub_one_of_pos hp1]

/-- A square of side `R` on the torus has at most `R²` sites. -/
private lemma transfer_sqr_card (x₀ y₀ : ZMod l) (R : ℕ) : ((sqrW x₀ y₀ R).card : ℝ) ≤ R ^ 2 := by
  have h1 : (sqrW x₀ y₀ R).card ≤ (Finset.range R ×ˢ Finset.range R).card := by
    refine Finset.card_le_card_of_injOn (fun a => ((a.1 - x₀).val, (a.2 - y₀).val)) ?_ ?_
    · intro a ha
      have h2 := (Finset.mem_filter.1 ha).2
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 h2.1, Finset.mem_range.2 h2.2⟩
    · intro a _ a' _ h2
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      exact Prod.ext (sub_left_injective (ZMod.val_injective l h3))
        (sub_left_injective (ZMod.val_injective l h4))
  rw [Finset.card_product, Finset.card_range] at h1
  rw [sq]
  exact_mod_cast h1

/-- The transfer of the empirical error, §22.3 [sub:restart-5]. -/
theorem marked_emp : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b ε ρ₀ e : ℝ) (m₀ : ℂ)
    (d d' : RespData l), MarkedPair h b ε d d' → 0 < ρ₀ → EmpErr d m₀ ρ₀ e →
      EmpErr d' m₀ ρ₀ (e + C * ε) := by
  refine ⟨1, le_rfl, fun l _ h b ε ρ₀ e m₀ d d' hp _ he x₀ y₀ R hR => ?_⟩
  rw [hp.transfer_ell] at hR
  have h1 := transfer_mink (sqrW x₀ y₀ R) (fun a => d.ν a - m₀) fun a => d'.ν a - d.ν a
  have h2 : ∀ a, d.ν a - m₀ + (d'.ν a - d.ν a) = d'.ν a - m₀ := fun a => by ring
  simp only [h2] at h1
  have h3 : Real.sqrt (∑ a ∈ sqrW x₀ y₀ R, ‖d'.ν a - d.ν a‖ ^ 2) ≤ ε * R := by
    have hε := hp.range.2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ a ∈ sqrW x₀ y₀ R, ‖d'.ν a - d.ν a‖ ^ 2 ≤ ∑ _a ∈ sqrW x₀ y₀ R, ε ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hp.field_near a) 2
      _ = (sqrW x₀ y₀ R).card * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) ^ 2 * ε ^ 2 := by gcongr; exact transfer_sqr_card x₀ y₀ R
      _ = (ε * R) ^ 2 := by ring
  have h4 := he x₀ y₀ R hR
  linarith

/-! ### The moments -/

/-- The term of `J_j` at a state with `y > 0`: `c_bρ^{2j}D_ab² = uβρ^{2j}|G_ab|⁴/y_a²`. -/
private lemma transfer_term (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (j : ℕ) (a c : Site l) : d.mass c * d.rho a c ^ (2 * j) * d.D a c ^ 2 =
      d.m * d.β * d.rho a c ^ (2 * j) * (‖d.G a c‖ ^ 4 * (1 / d.y a) ^ 2) := by
  have ha := hy a
  have hc := hy c
  have h1 : ‖d.C a c‖ ^ 2 = d.β ^ 2 * d.y a * d.y c * ‖d.G a c‖ ^ 2 := by
    unfold RespData.C
    rw [of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le,
      Real.sq_sqrt hc.le]
    ring
  have h2 : d.D a c = d.m * ‖d.G a c‖ ^ 2 / (d.y a * d.y c) := by
    unfold RespData.D RespData.mass RespData.h
    rw [h1]
    field_simp
  rw [h2]
  unfold RespData.mass RespData.h
  field_simp

/-- The change of `|G|⁴/y²`: with `g ≤ Xt`, `g' ≤ g + εt`, `w ≤ X`, `w' ≤ w + 2εX²`, it is at most
`66εX⁷t⁴`. -/
private lemma transfer_quartic {X ε t g g' w w' : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε)
    (hs : 2 * ε * X ^ 2 ≤ 1) (ht : 0 ≤ t) (hg : 0 ≤ g) (hg' : 0 ≤ g') (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (h1 : g ≤ X * t) (h2 : g' ≤ g + ε * t) (h3 : w ≤ X) (h4 : w' ≤ w + 2 * ε * X ^ 2) :
    g' ^ 4 * w' ^ 2 ≤ g ^ 4 * w ^ 2 + 66 * ε * X ^ 7 * t ^ 4 := by
  have hX0 : 0 < X := by linarith
  have hεX : ε ≤ X := by
    have h5 : ε ≤ ε * X ^ 2 := le_mul_of_one_le_right hε (one_le_pow₀ hX)
    linarith
  have h5 : (g + ε * t) ^ 4 ≤ g ^ 4 + 15 * ε * X ^ 3 * t ^ 4 := by
    have a1 : (g + ε * t) ^ 4 = g ^ 4 + ε * t * (4 * g ^ 3 + 6 * g ^ 2 * (ε * t) +
        4 * g * (ε * t) ^ 2 + (ε * t) ^ 3) := by ring
    have a2 : 4 * g ^ 3 + 6 * g ^ 2 * (ε * t) + 4 * g * (ε * t) ^ 2 + (ε * t) ^ 3 ≤
        4 * (X * t) ^ 3 + 6 * (X * t) ^ 2 * (X * t) + 4 * (X * t) * (X * t) ^ 2 + (X * t) ^ 3 := by
      gcongr
    calc (g + ε * t) ^ 4 ≤ g ^ 4 + ε * t * (4 * (X * t) ^ 3 + 6 * (X * t) ^ 2 * (X * t) +
          4 * (X * t) * (X * t) ^ 2 + (X * t) ^ 3) := by rw [a1]; gcongr
      _ = _ := by ring
  have h6 : (w + 2 * ε * X ^ 2) ^ 2 ≤ w ^ 2 + 6 * ε * X ^ 3 := by
    have a1 : (w + 2 * ε * X ^ 2) ^ 2 = w ^ 2 + 2 * ε * X ^ 2 * (2 * w + 2 * ε * X ^ 2) := by ring
    have a2 : 2 * w + 2 * ε * X ^ 2 ≤ 3 * X := by linarith
    calc (w + 2 * ε * X ^ 2) ^ 2 ≤ w ^ 2 + 2 * ε * X ^ 2 * (3 * X) := by rw [a1]; gcongr
      _ = _ := by ring
  have h7 : (w + 2 * ε * X ^ 2) ^ 2 ≤ 4 * X ^ 2 := by
    calc (w + 2 * ε * X ^ 2) ^ 2 ≤ (2 * X) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  calc g' ^ 4 * w' ^ 2 ≤ (g + ε * t) ^ 4 * (w + 2 * ε * X ^ 2) ^ 2 := by gcongr
    _ ≤ (g ^ 4 + 15 * ε * X ^ 3 * t ^ 4) * (w + 2 * ε * X ^ 2) ^ 2 := by gcongr
    _ = g ^ 4 * (w + 2 * ε * X ^ 2) ^ 2 +
        15 * ε * X ^ 3 * t ^ 4 * (w + 2 * ε * X ^ 2) ^ 2 := by ring
    _ ≤ g ^ 4 * (w ^ 2 + 6 * ε * X ^ 3) + 15 * ε * X ^ 3 * t ^ 4 * (4 * X ^ 2) := by gcongr
    _ = g ^ 4 * w ^ 2 + g ^ 4 * (6 * ε * X ^ 3) + 60 * ε * t ^ 4 * X ^ 5 := by ring
    _ ≤ g ^ 4 * w ^ 2 + (X * t) ^ 4 * (6 * ε * X ^ 3) + 60 * ε * t ^ 4 * X ^ 7 := by
        gcongr
        norm_num
    _ = _ := by ring

/-- The weight `ρ^{2j}` costs `X^{2j}` and a factor `e^t` of the exponential in `t = r/X`. -/
private lemma transfer_weight {X r t ϱ : ℝ} (j : ℕ) (hX : 0 ≤ X) (hϱ : 0 ≤ ϱ) (h1 : ϱ ≤ r)
    (h2 : r = X * t) (ht : 0 ≤ t) :
    ϱ ^ (2 * j) ≤ (2 * j).factorial * X ^ (2 * j) * Real.exp t := by
  have h3 := Real.pow_div_factorial_le_exp t ht (2 * j)
  rw [div_le_iff₀ (by positivity)] at h3
  calc ϱ ^ (2 * j) ≤ r ^ (2 * j) := by gcongr
    _ = X ^ (2 * j) * t ^ (2 * j) := by rw [h2, mul_pow]
    _ ≤ X ^ (2 * j) * (Real.exp t * (2 * j).factorial) := by gcongr
    _ = _ := by ring

/-- The transfer of the moment `J_j`, §22.3 [sub:restart-5]; the constant depends on the order. -/
theorem marked_moment (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b ε : ℝ)
    (d d' : RespData l), MarkedPair h b ε d d' → C * ε * Real.exp (C * b) ≤ 1 →
      d'.J j ≤ d.J j + C * ε * Real.exp (C * b) := by
  obtain ⟨C, hC, H⟩ := transfer_expsum
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ((2 * j).factorial : ℝ) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 132 * F * C + ((2 * j + 9 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hFC : 0 ≤ 132 * F * C := by positivity
  have hjK : ((2 * j + 9 : ℕ) : ℝ) ≤ K := by linarith
  have hK9 : 9 ≤ K := by
    refine le_trans ?_ hjK
    exact_mod_cast Nat.le_add_left 9 (2 * j)
  refine ⟨K, by linarith, fun l _ h b ε d d' hp hs => ?_⟩
  obtain ⟨hh, hh1, hl⟩ := hp.mesh
  obtain ⟨hb, hε⟩ := hp.range
  obtain ⟨hβ, hβh, hmβ⟩ := hp.var
  have hs2 := transfer_small hb hε (by linarith) hs
  have hinv := hp.transfer_inv hs2
  have hm0 : 0 < d.m := by linarith [hp.one_le]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hX0 : 0 < X := by linarith
  have hXi : Real.exp (-b) = X⁻¹ := by rw [Real.exp_neg, hX]
  rw [← hX] at hs2 hinv
  -- the change of one term
  have hterm : ∀ a c, d'.mass c * d'.rho a c ^ (2 * j) * d'.D a c ^ 2 ≤
      d.mass c * d.rho a c ^ (2 * j) * d.D a c ^ 2 + 132 * F * ε * X ^ (2 * j + 7) *
        (h ^ 2 * Real.exp (-(Real.exp (-b) * (h * torusDist a c) / 2))) := by
    intro a c
    rw [transfer_term d hm0 hβ (fun x => (hinv x).1) j a c,
      transfer_term d' (by rw [hp.size_eq]; exact hm0) (by rw [hp.var_eq]; exact hβ)
        (fun x => (hinv x).2.1) j a c, hp.size_eq, hp.var_eq, hp.transfer_rho]
    obtain ⟨hy, hy', hw, hw'⟩ := hinv a
    have h1 := hp.decay a c
    have h2 := hp.transfer_entry a c
    obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist a c) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    rw [← ht] at h1 h2 ⊢
    rw [← hX] at h1
    have h3 := transfer_quartic hX1 hε hs2 (Real.exp_pos (-t)).le (norm_nonneg _) (norm_nonneg _)
      (one_div_nonneg.2 hy.le) (one_div_nonneg.2 hy'.le) h1 h2 hw hw'
    have hϱ0 : 0 ≤ d.rho a c := by unfold RespData.rho; positivity
    have hϱ : d.rho a c ≤ h * torusDist a c := by
      unfold RespData.rho
      rw [transfer_dist, mul_comm]
      gcongr
      refine Real.sqrt_le_iff.2 ⟨hh.le, ?_⟩
      unfold RespData.h
      exact (div_le_self hβ.le hp.one_le).trans hβh
    have h4 := transfer_weight j hX0.le hϱ0 hϱ (t := t) (by rw [ht, hXi]; field_simp) ht0
    rw [← hF] at h4
    have h5 : Real.exp t * Real.exp (-t) ^ 4 ≤ Real.exp (-(t / 2)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have hW : 0 ≤ d.m * d.β * d.rho a c ^ (2 * j) := by positivity
    calc d.m * d.β * d.rho a c ^ (2 * j) * (‖d'.G a c‖ ^ 4 * (1 / d'.y a) ^ 2)
        ≤ d.m * d.β * d.rho a c ^ (2 * j) *
          (‖d.G a c‖ ^ 4 * (1 / d.y a) ^ 2 + 66 * ε * X ^ 7 * Real.exp (-t) ^ 4) := by gcongr
      _ = d.m * d.β * d.rho a c ^ (2 * j) * (‖d.G a c‖ ^ 4 * (1 / d.y a) ^ 2) +
          d.m * d.β * d.rho a c ^ (2 * j) * (66 * ε * X ^ 7 * Real.exp (-t) ^ 4) := by ring
      _ ≤ d.m * d.β * d.rho a c ^ (2 * j) * (‖d.G a c‖ ^ 4 * (1 / d.y a) ^ 2) +
          2 * h ^ 2 * (F * X ^ (2 * j) * Real.exp t) *
            (66 * ε * X ^ 7 * Real.exp (-t) ^ 4) := by gcongr
      _ = d.m * d.β * d.rho a c ^ (2 * j) * (‖d.G a c‖ ^ 4 * (1 / d.y a) ^ 2) +
          132 * F * ε * X ^ (2 * j + 7) *
            (h ^ 2 * (Real.exp t * Real.exp (-t) ^ 4)) := by ring
      _ ≤ _ := by gcongr
  -- the sum over a row
  have hloss : 132 * F * ε * X ^ (2 * j + 7) * (C * X ^ 2) ≤ K * ε * Real.exp (K * b) := by
    have h1 := transfer_absorb hb (2 * j + 9) hjK
    rw [← hX] at h1
    calc 132 * F * ε * X ^ (2 * j + 7) * (C * X ^ 2) = 132 * F * C * ε * X ^ (2 * j + 9) := by ring
      _ ≤ K * ε * Real.exp (K * b) := by
          gcongr
          rw [hK]
          exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  unfold RespData.J
  refine ciSup_le fun a => ?_
  have h1 := (H l h b hh hh1 hl hb a).1
  rw [← hX] at h1
  calc ∑ c, d'.mass c * d'.rho a c ^ (2 * j) * d'.D a c ^ 2
      ≤ ∑ c, (d.mass c * d.rho a c ^ (2 * j) * d.D a c ^ 2 + 132 * F * ε * X ^ (2 * j + 7) *
        (h ^ 2 * Real.exp (-(Real.exp (-b) * (h * torusDist a c) / 2)))) :=
        Finset.sum_le_sum fun c _ => hterm a c
    _ = (∑ c, d.mass c * d.rho a c ^ (2 * j) * d.D a c ^ 2) + 132 * F * ε * X ^ (2 * j + 7) *
        ∑ c, h ^ 2 * Real.exp (-(Real.exp (-b) * (h * torusDist a c) / 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (⨆ a, ∑ c, d.mass c * d.rho a c ^ (2 * j) * d.D a c ^ 2) +
        132 * F * ε * X ^ (2 * j + 7) * (C * X ^ 2) := by
        refine add_le_add ?_ (by gcongr)
        exact le_ciSup (f := fun a => ∑ c, d.mass c * d.rho a c ^ (2 * j) * d.D a c ^ 2)
          (Set.finite_range _).bddAbove a
    _ ≤ _ := by gcongr

end AndersonEdge
