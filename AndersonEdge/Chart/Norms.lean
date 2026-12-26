module

public import AndersonEdge.MainDefs
public import Anderson2D.Grid.GaussConc
public import Anderson2D.Fourier.Torus

/-!
# Weighted norms on the pair lattice of §26

The parameters of Lemma 24 [lem:trace], the weighted norms and their duals for functions of the
scaled difference `b = δ n` and for functions of a pair, the point bound (26.5) [eq:P5] with its
form for a point source, and the field event (26.4) [eq:P4] with the multiplication bounds.

A function of a pair `(x, y)`, periodic under simultaneous translations, is a function of
`x : Site N` and of the difference `n = x - y` in `ℤ²`.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-- The parameters of Lemma 24 [lem:trace], with `K = u^(12 B)` and `N = ⌊√M K⁻²⌋ ≥ K^100000`. -/
structure TracePar (B u₀ u M d : ℝ) (N : ℕ) : Prop where
  /-- The precision parameter is large. -/
  large : u₀ ≤ u
  /-- The disorder is at most one. -/
  one_le : 1 ≤ M
  /-- `log M ≤ 13 u`. -/
  log_le : Real.log M ≤ 13 * u
  /-- `|d| M ≤ 2 u`. -/
  shift_le : |d| * M ≤ 2 * u
  /-- `N = ⌊√M K⁻²⌋`. -/
  side : N = ⌊Real.sqrt M * u ^ (-(24 * B))⌋₊
  /-- `N ≥ K^100000`. -/
  fine : u ^ (1200000 * B) ≤ N

/-- `L = u^B`, §26 [sec:lattice]. -/
def parL (u B : ℝ) : ℝ := u ^ B

/-- `K = u^(12 B)`, §26 [sec:lattice]. -/
def parK (u B : ℝ) : ℝ := u ^ (12 * B)

/-- `ε = λ N`, §26 [sec:lattice]. -/
def parEps (M : ℝ) (N : ℕ) : ℝ := N / Real.sqrt M

/-- The mesh `δ = K h / 2` of the scaled difference, §26 [sec:lattice]. -/
def parMesh (u B : ℝ) (N : ℕ) : ℝ := parK u B / (2 * N)

/-- `U = 10^5 (A + 100) u`, §26 [sec:lattice]. -/
def parCut (A u : ℝ) : ℝ := 10 ^ 5 * (A + 100) * u

/-- The Euclidean length of an integer vector. -/
def lenZ (n : Plane) : ℝ := Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)

/-- The weight `ω(b) = exp (-√(1 + |b|²))` at `b = δ n`, §26.2 [sub:lattice-2]. -/
def wgt (δ : ℝ) (n : Plane) : ℝ := Real.exp (-Real.sqrt (1 + (δ * lenZ n) ^ 2))

/-- The two forward unit steps. -/
def fwd : Fin 2 → Plane := ![(1, 0), (0, 1)]

/-- The squared second norm of `ω^s f` on the grid of mesh `δ`, §26.2 [sub:lattice-2]. -/
def l2Sq (δ : ℝ) (s : ℤ) (f : Plane → ℂ) : ℝ := δ ^ 2 * ∑' n, (wgt δ n ^ s * ‖f n‖) ^ 2

/-- The squared first norm of `ω^s f` with squared mass `1 + α²`, §26.3 [sub:lattice-3]. -/
def h1Sq (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) : ℝ :=
  (1 + α ^ 2) * l2Sq δ s f +
    ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ s : ℝ) * f (n + fwd j) - (wgt δ n ^ s : ℝ) * f n‖ ^ 2

/-- The dual norm of `ω^s g` is at most `t`: tests are finitely supported and carry the reciprocal
weight, §26.2 [sub:lattice-2]. -/
def DualLe (δ : ℝ) (s : ℤ) (α : ℝ) (g : Plane → ℂ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ f : Plane → ℂ, f.support.Finite →
    ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * f n‖ ≤ t * Real.sqrt (h1Sq δ (-s) α f)

section Pair

variable {N : ℕ} [NeZero N]

/-- The class on the torus of an integer vector. -/
def toSite (n : Plane) : Site N := ((n.1 : ZMod N), (n.2 : ZMod N))

/-- The squared second norm of `ω^s w` for a function of a pair; the pair measure is `h² δ²` per
site, §26.2 [sub:lattice-2]. -/
def pairL2Sq (δ : ℝ) (s : ℤ) (w : Site N → Plane → ℂ) : ℝ :=
  (δ / N) ^ 2 * ∑ x, ∑' n, (wgt δ n ^ s * ‖w x n‖) ^ 2

/-- The squared first norm of `ω^s w`: the second norm and those of the scaled forward differences
in `x` and in `y`, §26.2 [sub:lattice-2]. -/
def pairH1Sq (δ : ℝ) (s : ℤ) (w : Site N → Plane → ℂ) : ℝ :=
  let g : Site N → Plane → ℂ := fun x n => (wgt δ n ^ s : ℝ) * w x n
  pairL2Sq δ s w + (1 / (2 * (N : ℝ))) ^ 2 * ∑ x, ∑' n, ∑ j,
    (‖g (x + toSite (fwd j)) (n + fwd j) - g x n‖ ^ 2 + ‖g x (n - fwd j) - g x n‖ ^ 2)

/-- The dual norm of `ω^s g` for a function of a pair is at most `t`, §26.2 [sub:lattice-2]. -/
def PairDualLe (δ : ℝ) (s : ℤ) (g : Site N → Plane → ℂ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ f : Site N → Plane → ℂ, (∀ x, (f x).support.Finite) →
    ‖((δ / N : ℝ) : ℂ) ^ 2 * ∑ x, ∑' n, star (g x n) * f x n‖ ≤ t * Real.sqrt (pairH1Sq δ (-s) f)

/-- The source at `x ∈ ℤ²` with profile `r(-b)`, without the factor `K⁻² h⁻²`,
§26.2 [sub:lattice-2]. -/
def srcX (r : Plane → ℂ) (x : Site N) (n : Plane) : ℂ := if x = 0 then r (-n) else 0

/-- The source at `y ∈ ℤ²` with profile `r(b)`, without the factor `K⁻² h⁻²`,
§26.2 [sub:lattice-2]. -/
def srcY (r : Plane → ℂ) (x : Site N) (n : Plane) : ℂ := if x = toSite n then r n else 0

/-- The event (26.4) [eq:P4] for the field `ξ = N X`: a pointwise bound and `ξ = a + ∇* Z` with
bounded `a` and `Z`. -/
def GoodField (c : ℝ) (X : Site N → ℝ) : Prop :=
  (∀ x, |X x| ≤ c) ∧ ∃ (a : ℝ) (Z₁ Z₂ : Site N → ℝ), |a| ≤ c ∧ (∀ x, |Z₁ x| ≤ c ∧ |Z₂ x| ≤ c) ∧
    ∀ x, N * X x = a + N * (Z₁ (x + (1, 0)) - Z₁ x + (Z₂ (x + (0, 1)) - Z₂ x))

end Pair

/-! ### Sums and weights -/

private lemma norms_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

private lemma norms_wgt_neg (δ : ℝ) (n : Plane) : wgt δ (-n) = wgt δ n := by simp [wgt, lenZ]

private lemma norms_norm_wgt (δ : ℝ) (s : ℤ) (n : Plane) (z : ℂ) :
    ‖((wgt δ n ^ s : ℝ) : ℂ) * z‖ = wgt δ n ^ s * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (norms_wgt_pos δ n).le _)]

private lemma norms_sq_summable {α : Type*} {F : α → ℂ} (hF : F.support.Finite) :
    Summable fun a => ‖F a‖ ^ 2 :=
  summable_of_hasFiniteSupport (hF.subset fun a ha h => ha (by simp [h]))

private lemma norms_comp_finite {α β : Type*} {F : α → ℂ} (hF : F.support.Finite) {e : β → α}
    (he : Function.Injective e) : (fun b => F (e b)).support.Finite :=
  hF.preimage he.injOn

private lemma norms_diff_summable {α : Type*} {G : α → ℂ} (h : Summable fun a => ‖G a‖ ^ 2)
    (e : α ≃ α) : Summable fun a => ‖G (e a) - G a‖ ^ 2 := by
  have he : Summable fun a => ‖G (e a)‖ ^ 2 := h.comp_injective e.injective
  refine Summable.of_nonneg_of_le (fun a => sq_nonneg _) (fun a => ?_)
    ((he.mul_left 2).add (h.mul_left 2))
  have h1 := norm_sub_le (G (e a)) (G a)
  nlinarith [sq_nonneg (‖G (e a)‖ - ‖G a‖), norm_nonneg (G (e a) - G a)]

/-- Cauchy–Schwarz for two square summable functions. -/
private lemma norms_cs {S : Type*} (A B : S → ℂ) (hA : Summable fun s => ‖A s‖ ^ 2)
    (hB : Summable fun s => ‖B s‖ ^ 2) :
    Summable (fun s => ‖A s‖ * ‖B s‖) ∧
      ∑' s, ‖A s‖ * ‖B s‖ ≤
        Real.sqrt (∑' s, ‖A s‖ ^ 2) * Real.sqrt (∑' s, ‖B s‖ ^ 2) := by
  have hs : Summable (fun s => ‖A s‖ * ‖B s‖) := by
    refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_) (hA.add hB)
    nlinarith [sq_nonneg (‖A s‖ - ‖B s‖), norm_nonneg (A s), norm_nonneg (B s)]
  refine ⟨hs, Real.tsum_le_of_sum_le (fun s => by positivity) fun u => ?_⟩
  refine (Real.sum_mul_le_sqrt_mul_sqrt u _ _).trans ?_
  gcongr
  · exact hA.sum_le_tsum u (fun s _ => by positivity)
  · exact hB.sum_le_tsum u (fun s _ => by positivity)

private lemma norms_sum_tsum {α β E : Type*} [Fintype α] [NormedAddCommGroup E] [CompleteSpace E]
    {h : α × β → E} (hs : Summable h) : ∑ a, ∑' b, h (a, b) = ∑' p, h p := by
  rw [hs.tsum_prod' fun a => hs.prod_factor a, tsum_fintype]

private lemma norms_sqrt_le {k A H : ℝ} (hk : 0 < k) (h : k ^ 2 * A ≤ H) :
    Real.sqrt A ≤ Real.sqrt H / k := by
  rw [le_div_iff₀ hk]
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le, mul_comm] at this

/-- The first norm without mass parameter, in terms of the weighted function. -/
private lemma norms_h1 (δ : ℝ) (s : ℤ) (f F : Plane → ℂ)
    (hF : ∀ n, F n = ((wgt δ n ^ s : ℝ) : ℂ) * f n) (hf : f.support.Finite) :
    h1Sq δ s 0 f =
      δ ^ 2 * (∑' n, ‖F n‖ ^ 2) + ∑ j, ∑' n, ‖F (n + fwd j) - F n‖ ^ 2 := by
  have hFfin : F.support.Finite := hf.subset fun n hn h => hn (by rw [hF, h, mul_zero])
  have hn : ∀ n, wgt δ n ^ s * ‖f n‖ = ‖F n‖ := fun n => by rw [hF, norms_norm_wgt]
  simp only [h1Sq, l2Sq, hn, ← hF]
  rw [Summable.tsum_finsetSum]
  · ring
  · exact fun j _ => norms_diff_summable (norms_sq_summable hFfin) (Equiv.addRight (fwd j))

/-! ### The point bound -/

private lemma norms_char_ge {L : ℕ} [NeZero L] (a : ZMod L) :
    16 * (a.valMinAbs.natAbs : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ ‖ZMod.stdAddChar a - 1‖ ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h1 : (ZMod.stdAddChar a : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * a.valMinAbs / L : ℝ) : ℂ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs a]
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have h2 : 2 * (a.valMinAbs.natAbs : ℝ) ≤ L := by
    have := ZMod.natAbs_valMinAbs_le a
    have : 2 * a.valMinAbs.natAbs ≤ L := by omega
    exact_mod_cast this
  have h3 : 2 / Real.pi * (Real.pi * a.valMinAbs.natAbs / L) ≤
      Real.sin (Real.pi * a.valMinAbs.natAbs / L) := by
    apply Real.mul_le_sin (by positivity)
    rw [div_le_iff₀ hL]
    nlinarith [Real.pi_pos]
  have h4 : 2 / Real.pi * (Real.pi * a.valMinAbs.natAbs / L) =
      2 * a.valMinAbs.natAbs / L := by
    field_simp
  have h5 : Real.sin (Real.pi * a.valMinAbs.natAbs / L) ^ 2 =
      Real.sin (Real.pi * a.valMinAbs / L) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_choice (a.valMinAbs : ℝ) with h | h <;> rw [h]
    rw [mul_neg, neg_div, Real.sin_neg, neg_sq]
  have h6 : (2 * (a.valMinAbs.natAbs : ℝ) / L) ^ 2 ≤
      Real.sin (Real.pi * a.valMinAbs.natAbs / L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (h4 ▸ h3) 2
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs,
    show 2 * Real.pi * a.valMinAbs / L / 2 = Real.pi * a.valMinAbs / L by ring,
    mul_pow, ← h5]
  calc 16 * (a.valMinAbs.natAbs : ℝ) ^ 2 / (L : ℝ) ^ 2
      = 2 ^ 2 * (2 * (a.valMinAbs.natAbs : ℝ) / L) ^ 2 := by ring
    _ ≤ _ := by gcongr

private lemma norms_symbol_ge {L : ℕ} [NeZero L] (k : Site L) :
    16 * ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤
      ∑ j, ‖Anderson2D.Fourier.phase L k (toSite (fwd j)) - 1‖ ^ 2 := by
  have h0 : Anderson2D.Fourier.phase L k (toSite (fwd 0)) = ZMod.stdAddChar k.1 := by
    simp [Anderson2D.Fourier.phase, toSite, fwd]
  have h1 : Anderson2D.Fourier.phase L k (toSite (fwd 1)) = ZMod.stdAddChar k.2 := by
    simp [Anderson2D.Fourier.phase, toSite, fwd]
  rw [Fin.sum_univ_two, h0, h1]
  have g1 := norms_char_ge k.1
  have g2 := norms_char_ge k.2
  rcases max_choice k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs with h | h <;> rw [h]
  · exact g1.trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact g2.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The sum over a square of a function of the max norm, shell by shell. -/
private lemma norms_box (φ : ℕ → ℝ) (R : ℕ) :
    ∑ m ∈ Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R, φ (max m.1.natAbs m.2.natAbs) =
      φ 0 + ∑ r ∈ Finset.range R, 8 * ((r : ℝ) + 1) * φ (r + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hsub : Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R ⊆
        Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) ×ˢ
          Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) :=
      Finset.product_subset_product (Finset.Icc_subset_Icc (by omega) (by omega))
        (Finset.Icc_subset_Icc (by omega) (by omega))
    have hval : ∀ m ∈ (Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) ×ˢ
          Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ)) \
        (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R),
        φ (max m.1.natAbs m.2.natAbs) = φ (R + 1) := by
      intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc] at hm
      congr 1
      omega
    have hcard : ((Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) ×ˢ
          Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ)) \
        (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R)).card = 8 * (R + 1) := by
      rw [Finset.card_sdiff_of_subset hsub]
      simp only [Finset.card_product, Int.card_Icc]
      rw [show (((R + 1 : ℕ) : ℤ) + 1 - -((R + 1 : ℕ) : ℤ)).toNat = 2 * R + 3 by omega,
        show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [← Finset.sum_sdiff hsub, ih, Finset.sum_congr rfl hval, Finset.sum_const, hcard,
      Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring

private lemma norms_shell {L : ℕ} [NeZero L] (φ : ℕ → ℝ) (hφ : ∀ r, 0 ≤ φ r) :
    ∑ k : Site L, φ (max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs) ≤
      φ 0 + ∑ r ∈ Finset.range L, 8 * ((r : ℝ) + 1) * φ (r + 1) := by
  set ι : Site L → ℤ × ℤ := fun k => (k.1.valMinAbs, k.2.valMinAbs) with hι
  have hinj : Function.Injective ι := by
    intro k k' h
    simp only [hι, Prod.mk.injEq] at h
    exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have himg : ∑ k : Site L, φ (max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs) =
      ∑ m ∈ Finset.univ.image ι, φ (max m.1.natAbs m.2.natAbs) := by
    rw [Finset.sum_image hinj.injOn]
  rw [← norms_box φ L, himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => hφ _
  intro m hm
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hm
  have h1 := ZMod.natAbs_valMinAbs_le k.1
  have h2 := ZMod.natAbs_valMinAbs_le k.2
  simp only [hι, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma norms_harm {M R : ℕ} (hM : 1 ≤ M) (h : M ≤ R) :
    ∑ r ∈ Finset.Ico M R, ((r : ℝ) + 1)⁻¹ ≤ Real.log R - Real.log M ∧
      ∀ r : ℕ, (r : ℝ) + 1 ≠ 0 := by
  refine ⟨?_, fun r => by positivity⟩
  induction R, h using Nat.le_induction with
  | base => simp
  | succ R h ih =>
    rw [Finset.sum_Ico_succ_top h]
    have hR : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le hM h)
    have : ((R : ℝ) + 1)⁻¹ ≤ Real.log (R + 1) - Real.log R := by
      rw [← Real.log_div (by positivity) hR.ne']
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      ring
    push_cast
    linarith

/-- The sum of the reciprocal lattice symbol, up to the frequency `1 / δ` and beyond. -/
private lemma norms_sum_point {L : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ δ * L) :
    ((δ * L) ^ 2 + 16 * ((0 : ℕ) : ℝ) ^ 2)⁻¹ +
        ∑ r ∈ Finset.range L, 8 * ((r : ℝ) + 1) *
          ((δ * L) ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      16 * (1 + Real.log (1 / δ)) ∧ ∀ r : ℕ, (δ * L) ^ 2 + 16 * (r : ℝ) ^ 2 ≠ 0 := by
  have ha1 : 0 < δ * L := lt_of_lt_of_le one_pos hL
  refine ⟨?_, fun r => (add_pos_of_pos_of_nonneg (pow_pos ha1 2) (by positivity)).ne'⟩
  set a : ℝ := δ * L with ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos hL
  have hL0 : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exfalso
      rw [ha, h] at ha0
      simp at ha0
    · exact_mod_cast h
  set M := ⌊a⌋₊ with hMdef
  have hM : 1 ≤ M := Nat.le_floor (by exact_mod_cast hL)
  have hMa : (M : ℝ) ≤ a := Nat.floor_le ha0.le
  have haM : a < M + 1 := Nat.lt_floor_add_one a
  have hML : M ≤ L := by
    have : a ≤ L := by
      rw [ha]
      exact mul_le_of_le_one_left hL0.le hδ1
    exact_mod_cast hMa.trans this
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h0 : (a ^ 2 + 16 * ((0 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
    simp only [Nat.cast_zero]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hlow : ∑ r ∈ Finset.range M, 8 * ((r : ℝ) + 1) *
      (a ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 8 := by
    have : ∀ r ∈ Finset.range M, 8 * ((r : ℝ) + 1) *
        (a ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 8 / a := by
      intro r hr
      have hr1 : (r : ℝ) + 1 ≤ a := by
        refine le_trans ?_ hMa
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hr)
      have hpos : 0 < a ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos ha0]
      nlinarith [mul_le_mul_of_nonneg_right hr1 ha0.le, sq_nonneg (((r + 1 : ℕ) : ℝ))]
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ ha0]
    linarith
  have hhigh : ∑ r ∈ Finset.Ico M L, 8 * ((r : ℝ) + 1) *
      (a ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (Real.log L - Real.log M) / 2 := by
    have : ∀ r ∈ Finset.Ico M L, 8 * ((r : ℝ) + 1) *
        (a ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((r : ℝ) + 1)⁻¹ / 2 := by
      intro r _
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hpos : 0 < a ^ 2 + 16 * ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [← div_eq_mul_inv, inv_eq_one_div, div_div, div_le_div_iff₀ hpos (by positivity)]
      push_cast
      nlinarith [sq_nonneg a]
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_div]
    have := (norms_harm hM hML).1
    linarith
  have hratio : Real.log L - Real.log M ≤ Real.log 2 + Real.log (1 / δ) := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [← Real.log_div hL0.ne' hM0.ne', ← Real.log_mul two_ne_zero (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_one_div, div_le_div_iff₀ hM0 hδ]
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have : a ≤ 2 * M := by linarith
    rw [ha] at this
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  rw [← Finset.sum_range_add_sum_Ico _ hML]
  linarith

/-- The point bound on a periodic square of side at least `1 / δ`. -/
private lemma norms_torus {L : ℕ} [NeZero L] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : 1 ≤ δ * L) (g : Site L → ℂ) :
    ‖g 0‖ ^ 2 ≤ 16 * (1 + Real.log (1 / δ)) *
      (δ ^ 2 * (∑ x, ‖g x‖ ^ 2) + ∑ j, ∑ x, ‖g (x + toSite (fwd j)) - g x‖ ^ 2) := by
  set e : Site L → Site L → ℂ := fun k x => Anderson2D.Fourier.phase L k x with he
  have hsymm : ∀ k x, e k x = e x k := fun k x => by
    simp only [he, Anderson2D.Fourier.phase, mul_comm]
  have hadd : ∀ k x y, e k (x + y) = e k x * e k y := fun k x y => by
    simp only [he, Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have hzero : ∀ k, e k 0 = 1 := fun k => by simp [he, Anderson2D.Fourier.phase]
  have hsum : ∀ x, ∑ k, e k x = if x = 0 then (L : ℂ) ^ 2 else 0 := fun x => by
    rw [Finset.sum_congr rfl fun k _ => hsymm k x]
    exact Anderson2D.Fourier.phase_sum x
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hLc : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hinv : ∀ (h : Site L → ℂ) a,
      ((L : ℂ) ^ 2)⁻¹ * ∑ k, e k a * ∑ x, e k (-x) * h x = h a := by
    intro h a
    have : ∑ k, e k a * ∑ x, e k (-x) * h x = (L : ℂ) ^ 2 * h a := by
      calc ∑ k, e k a * ∑ x, e k (-x) * h x
          = ∑ x, (∑ k, e k (a - x)) * h x := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
            rw [sub_eq_add_neg, hadd, mul_assoc]
        _ = (L : ℂ) ^ 2 * h a := by
            simp [hsum, sub_eq_zero, ite_mul]
    rw [this, inv_mul_cancel_left₀ hLc]
  have hpars : ∀ h : Site L → ℂ,
      ∑ x, ‖h x‖ ^ 2 = ((L : ℝ) ^ 2)⁻¹ * ∑ k, ‖∑ x, e k (-x) * h x‖ ^ 2 := by
    intro h
    have hp := Anderson2D.Fourier.sum_norm_sq_fourier (fun k => ∑ x, e k (-x) * h x) (0 : Site L)
    have hb : ∀ b : Site L, ((L : ℂ) ^ 2)⁻¹ *
        ∑ k, Anderson2D.Fourier.phase L k (0 - b) * (∑ x, e k (-x) * h x) = h (-b) := by
      intro b
      rw [zero_sub]
      exact hinv h (-b)
    rw [Finset.sum_congr rfl fun b _ => by rw [hb b]] at hp
    rw [← hp]
    exact (Equiv.sum_comp (Equiv.neg (Site L)) fun x => ‖h x‖ ^ 2).symm
  set gh : Site L → ℂ := fun k => ∑ x, e k (-x) * g x with hgh
  have hshift : ∀ k s, ∑ x, e k (-x) * g (x + s) = e k s * gh k := by
    intro k s
    rw [hgh, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, ← hadd]
    congr 2
    abel
  have hdiff : ∀ s, ∑ x, ‖g (x + s) - g x‖ ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k, ‖e k s - 1‖ ^ 2 * ‖gh k‖ ^ 2 := by
    intro s
    rw [hpars fun x => g (x + s) - g x]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ x, e k (-x) * (g (x + s) - g x) = (e k s - 1) * gh k := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hshift, sub_mul, one_mul]
    rw [this, norm_mul, mul_pow]
  set lam : Site L → ℝ := fun k => δ ^ 2 + ∑ j, ‖e k (toSite (fwd j)) - 1‖ ^ 2 with hlam
  have hlam0 : ∀ k, 0 < lam k := fun k =>
    add_pos_of_pos_of_nonneg (pow_pos hδ 2) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have henergy : δ ^ 2 * (∑ x, ‖g x‖ ^ 2) + ∑ j, ∑ x, ‖g (x + toSite (fwd j)) - g x‖ ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ k, lam k * ‖gh k‖ ^ 2 := by
    have hR : ∑ k, lam k * ‖gh k‖ ^ 2 = δ ^ 2 * (∑ k, ‖gh k‖ ^ 2) +
        ∑ j, ∑ k, ‖e k (toSite (fwd j)) - 1‖ ^ 2 * ‖gh k‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlam, add_mul, Finset.sum_mul]
    rw [hR, hpars g, Finset.sum_congr rfl fun j _ => hdiff (toSite (fwd j)), ← Finset.mul_sum]
    ring
  set E := δ ^ 2 * (∑ x, ‖g x‖ ^ 2) + ∑ j, ∑ x, ‖g (x + toSite (fwd j)) - g x‖ ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hg0 : ‖g 0‖ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ k, ‖gh k‖ := by
    rw [← hinv g 0, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ => ?_) (by positivity)
    rw [hzero, one_mul]
  have hcs : (∑ k, ‖gh k‖) ^ 2 ≤ (∑ k, (lam k)⁻¹) * ∑ k, lam k * ‖gh k‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => (Real.sqrt (lam k))⁻¹)
      (fun k => Real.sqrt (lam k) * ‖gh k‖)
    have h1 : ∀ k, (Real.sqrt (lam k))⁻¹ * (Real.sqrt (lam k) * ‖gh k‖) = ‖gh k‖ := fun k =>
      inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hlam0 k)).ne' _
    simp only [h1, inv_pow, mul_pow, Real.sq_sqrt (hlam0 _).le] at h
    exact h
  have hrec : ∑ k, (lam k)⁻¹ ≤ (L : ℝ) ^ 2 * (16 * (1 + Real.log (1 / δ))) := by
    have h1 : ∀ k : Site L, (lam k)⁻¹ ≤ (L : ℝ) ^ 2 *
        ((δ * L) ^ 2 + 16 * ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro k
      set ρ : ℝ := ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) with hρ
      have hge : ((δ * L) ^ 2 + 16 * ρ ^ 2) / (L : ℝ) ^ 2 ≤ lam k := by
        have h := norms_symbol_ge k
        have : ((δ * L) ^ 2 + 16 * ρ ^ 2) / (L : ℝ) ^ 2 =
            δ ^ 2 + 16 * ρ ^ 2 / (L : ℝ) ^ 2 := by
          field_simp
        rw [this, hlam]
        exact add_le_add le_rfl h
      have hpos : 0 < (δ * L) ^ 2 + 16 * ρ ^ 2 := by
        have : 0 < δ * L := lt_of_lt_of_le one_pos hL
        positivity
      rw [← div_eq_mul_inv]
      have := inv_anti₀ (div_pos hpos (pow_pos hL0 2)) hge
      rwa [inv_div] at this
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norms_shell (L := L) (fun r => ((δ * L) ^ 2 + 16 * (r : ℝ) ^ 2)⁻¹)
      (fun r => by positivity)).trans ?_
    exact (norms_sum_point hδ hδ1 hL).1
  have hsq : ‖g 0‖ ^ 2 ≤ (((L : ℝ) ^ 2)⁻¹) ^ 2 * (∑ k, ‖gh k‖) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hg0 2
  have hEE : ∑ k, lam k * ‖gh k‖ ^ 2 = (L : ℝ) ^ 2 * E := by
    rw [henergy, mul_inv_cancel_left₀ (pow_ne_zero 2 hL0.ne')]
  refine hsq.trans ?_
  calc (((L : ℝ) ^ 2)⁻¹) ^ 2 * (∑ k, ‖gh k‖) ^ 2
      ≤ (((L : ℝ) ^ 2)⁻¹) ^ 2 *
          (((L : ℝ) ^ 2 * (16 * (1 + Real.log (1 / δ)))) * ((L : ℝ) ^ 2 * E)) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
        rw [hEE]
        exact mul_le_mul_of_nonneg_right hrec (by positivity)
    _ = 16 * (1 + Real.log (1 / δ)) * E := by
        field_simp

private lemma norms_val_int {L : ℕ} [NeZero L] {m : ℤ} (h : 2 * m.natAbs < L) :
    (m : ZMod L).valMinAbs = m := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

private lemma norms_val_succ {L : ℕ} [NeZero L] (a : ZMod L) :
    (a + 1).valMinAbs = a.valMinAbs + 1 ∨
      ((L : ℤ) < 2 * a.valMinAbs + 2 ∧ (a + 1).valMinAbs = a.valMinAbs + 1 - L) := by
  have h := (ZMod.valMinAbs_spec a a.valMinAbs).1 rfl
  obtain ⟨-, h1, h2⟩ := h
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  by_cases hc : 2 * a.valMinAbs + 2 ≤ L
  · left
    rw [ZMod.valMinAbs_spec]
    exact ⟨by simp, by omega, by omega⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [ZMod.valMinAbs_spec]
    exact ⟨by simp, by omega, by omega⟩

/-- The squared point bound for a finitely supported function on `ℤ²`. -/
private lemma norms_point_sq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Plane → ℂ}
    (hf : f.support.Finite) (n : Plane) :
    ‖f n‖ ^ 2 ≤ 16 * (1 + Real.log (1 / δ)) *
      (δ ^ 2 * (∑' m, ‖f m‖ ^ 2) + ∑ j, ∑' m, ‖f (m + fwd j) - f m‖ ^ 2) := by
  set h : Plane → ℂ := fun m => f (n + m) with hh
  have hfin : h.support.Finite := norms_comp_finite hf (add_right_injective n)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ m, h m ≠ 0 → m.1.natAbs ≤ R ∧ m.2.natAbs ≤ R := by
    refine ⟨hfin.toFinset.sup fun m => max m.1.natAbs m.2.natAbs, fun m hm => ?_⟩
    have := Finset.le_sup (f := fun m : Plane => max m.1.natAbs m.2.natAbs)
      (hfin.mem_toFinset.2 hm)
    exact max_le_iff.1 this
  have hout : ∀ m : Plane, R < m.1.natAbs ∨ R < m.2.natAbs → h m = 0 := by
    intro m hm
    by_contra hne
    have := hR m hne
    omega
  set L := 2 * R + 5 + ⌈δ⁻¹⌉₊ with hLdef
  have : NeZero L := ⟨by omega⟩
  have hL : 1 ≤ δ * L := by
    have h1 : δ⁻¹ ≤ (L : ℝ) := by
      refine (Nat.le_ceil δ⁻¹).trans ?_
      exact_mod_cast Nat.le_add_left _ _
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  set lift : Site L → Plane := fun x => (x.1.valMinAbs, x.2.valMinAbs) with hlift
  have hinj : Function.Injective lift := by
    intro x y hxy
    simp only [hlift, Prod.mk.injEq] at hxy
    exact Prod.ext (ZMod.injective_valMinAbs hxy.1) (ZMod.injective_valMinAbs hxy.2)
  have htsum : ∀ Φ : Plane → ℝ,
      (∀ m, Φ m ≠ 0 → m.1.natAbs ≤ R + 1 ∧ m.2.natAbs ≤ R + 1) →
      ∑ x, Φ (lift x) = ∑' m, Φ m := by
    intro Φ hΦ
    rw [← tsum_fintype (L := .unconditional _)]
    refine hinj.tsum_eq fun m hm => ?_
    have := hΦ m hm
    refine ⟨((m.1 : ZMod L), (m.2 : ZMod L)), ?_⟩
    have h1 : 2 * m.1.natAbs < L := by omega
    have h2 : 2 * m.2.natAbs < L := by omega
    simp only [hlift, norms_val_int h1, norms_val_int h2]
  have hstep : ∀ (x : Site L) (j : Fin 2),
      h (lift (x + toSite (fwd j))) - h (lift x) = h (lift x + fwd j) - h (lift x) := by
    intro x j
    have b1 := ZMod.natAbs_valMinAbs_le x.1
    have b2 := ZMod.natAbs_valMinAbs_le x.2
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · have hx : x + toSite (fwd 0) = (x.1 + 1, x.2) := by
        simp [toSite, fwd, Prod.ext_iff]
      have hl : lift x + fwd 0 = (x.1.valMinAbs + 1, x.2.valMinAbs) := by
        simp [hlift, fwd]
      rw [hx, hl]
      rcases norms_val_succ x.1 with h1 | ⟨h1, h2⟩
      · simp only [hlift, h1]
      · have z1 : h (lift (x.1 + 1, x.2)) = 0 := by
          refine hout _ (Or.inl ?_)
          simp only [hlift, h2]
          omega
        have z2 : h (x.1.valMinAbs + 1, x.2.valMinAbs) = 0 := by
          refine hout _ (Or.inl ?_)
          dsimp only
          omega
        rw [z1, z2]
    · have hx : x + toSite (fwd 1) = (x.1, x.2 + 1) := by
        simp [toSite, fwd, Prod.ext_iff]
      have hl : lift x + fwd 1 = (x.1.valMinAbs, x.2.valMinAbs + 1) := by
        simp [hlift, fwd]
      rw [hx, hl]
      rcases norms_val_succ x.2 with h1 | ⟨h1, h2⟩
      · simp only [hlift, h1]
      · have z1 : h (lift (x.1, x.2 + 1)) = 0 := by
          refine hout _ (Or.inr ?_)
          simp only [hlift, h2]
          omega
        have z2 : h (x.1.valMinAbs, x.2.valMinAbs + 1) = 0 := by
          refine hout _ (Or.inr ?_)
          dsimp only
          omega
        rw [z1, z2]
  have h0 : lift 0 = 0 := by simp [hlift, Prod.ext_iff]
  have hmain := norms_torus hδ hδ1 hL fun x => h (lift x)
  have hfn : h (lift 0) = f n := by rw [h0, hh]; simp
  rw [hfn] at hmain
  have hsum1 : ∑ x, ‖h (lift x)‖ ^ 2 = ∑' m, ‖f m‖ ^ 2 := by
    rw [htsum fun m => ‖h m‖ ^ 2]
    · exact (Equiv.addLeft n).tsum_eq fun m => ‖f m‖ ^ 2
    · intro m hm
      have := hR m fun hz => hm (by simp [hz])
      omega
  have hsum2 : ∀ j, ∑ x, ‖h (lift (x + toSite (fwd j))) - h (lift x)‖ ^ 2 =
      ∑' m, ‖f (m + fwd j) - f m‖ ^ 2 := by
    intro j
    simp only [hstep]
    rw [htsum fun m => ‖h (m + fwd j) - h m‖ ^ 2]
    · rw [← (Equiv.addLeft n).tsum_eq fun m => ‖f (m + fwd j) - f m‖ ^ 2]
      simp only [hh, Equiv.coe_addLeft, add_assoc]
    · intro m hm
      by_contra hc
      have z1 : h m = 0 := hout _ (by omega)
      have z2 : h (m + fwd j) = 0 := by
        refine hout _ ?_
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · simp only [fwd, Matrix.cons_val_zero, Prod.fst_add, Prod.snd_add]
          omega
        · simp only [fwd, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_add,
            Prod.snd_add]
          omega
      exact hm (by simp [z1, z2])
  rw [hsum1, Finset.sum_congr rfl fun j _ => hsum2 j] at hmain
  exact hmain

/-- The point bound (26.5) [eq:P5]. -/
theorem point_le : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : Plane → ℂ, f.support.Finite →
    ∀ n, ‖f n‖ ≤ C * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (h1Sq δ 0 0 f) := by
  refine ⟨4, by norm_num, fun δ hδ hδ1 f hf n => ?_⟩
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h := norms_point_sq hδ hδ1 hf n
  rw [← norms_h1 δ 0 f f (fun m => by simp) hf] at h
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), h4] at this

/-! ### The point sources -/

/-- The values on the sublattice `N ℤ²`, by cutoffs on disjoint squares. -/
private lemma norms_sample {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : 2 ≤ N * δ) {g : Plane → ℂ} (hg : g.support.Finite) :
    ∑' m : Plane, ‖g ((N : ℤ) * m.1, (N : ℤ) * m.2)‖ ^ 2 ≤ 16 * (1 + Real.log (1 / δ)) *
      (9 * δ ^ 2 * (∑' X, ‖g X‖ ^ 2) + 2 * ∑ j, ∑' X, ‖g (X + fwd j) - g X‖ ^ 2) := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set d : Plane → Plane → ℕ := fun m X =>
    max (X.1 - (N : ℤ) * m.1).natAbs (X.2 - (N : ℤ) * m.2).natAbs with hd
  set χ : Plane → Plane → ℝ := fun m X => max 0 (1 - δ * d m X) with hχ
  have hχ0 : ∀ m X, 0 ≤ χ m X := fun m X => le_max_left _ _
  have hχ1 : ∀ m X, χ m X ≤ 1 := fun m X =>
    max_le zero_le_one (by
      have : 0 ≤ δ * d m X := by positivity
      linarith)
  have hsupp : ∀ m X, χ m X ≠ 0 → 2 * d m X < N := by
    intro m X h
    have h1 : δ * d m X < 1 := by
      by_contra hc
      exact h (max_eq_left (by linarith [not_lt.1 hc]))
    have h2 : δ * (2 * d m X) < δ * N := by nlinarith
    have h3 := lt_of_mul_lt_mul_left h2 hδ.le
    exact_mod_cast h3
  have huniq : ∀ m m' X, χ m X ≠ 0 → χ m' X ≠ 0 → m = m' := by
    intro m m' X h h'
    have b := hsupp m X h
    have b' := hsupp m' X h'
    simp only [hd] at b b'
    have key : ∀ a b₁ b₂ : ℤ, 2 * (a - N * b₁).natAbs < N → 2 * (a - N * b₂).natAbs < N →
        b₁ = b₂ := by
      intro a b₁ b₂ k₁ k₂
      have hz : (N : ℤ) * (b₁ - b₂) = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ)) (dvd_mul_right _ _) ?_
        have hsub : (N : ℤ) * (b₁ - b₂) = (a - N * b₂) - (a - N * b₁) := by ring
        rw [hsub, abs_lt]
        omega
      have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hN0)
    refine Prod.ext (key X.1 m.1 m'.1 ?_ ?_) (key X.2 m.2 m'.2 ?_ ?_) <;> omega
  have hlip : ∀ m X j, |χ m (X + fwd j) - χ m X| ≤ δ := by
    intro m X j
    have h1 : d m (X + fwd j) ≤ d m X + 1 ∧ d m X ≤ d m (X + fwd j) + 1 := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp only [hd, fwd, Matrix.cons_val_zero, Prod.fst_add, Prod.snd_add]
        omega
      · simp only [hd, fwd, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_add,
          Prod.snd_add]
        omega
    have h2 : |(d m X : ℝ) - d m (X + fwd j)| ≤ 1 := by
      have a1 : (d m (X + fwd j) : ℝ) ≤ d m X + 1 := by exact_mod_cast h1.1
      have a2 : (d m X : ℝ) ≤ d m (X + fwd j) + 1 := by exact_mod_cast h1.2
      rw [abs_le]
      constructor <;> linarith
    simp only [hχ, max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show (1 - δ * d m (X + fwd j)) - (1 - δ * d m X) =
      δ * ((d m X : ℝ) - d m (X + fwd j)) by ring, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le h2
  have hcard : ∀ X (u : Finset Plane), (u.filter fun m => χ m X ≠ 0).card ≤ 1 := by
    intro X u
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    exact huniq a b X (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have hsum1 : ∀ X (u : Finset Plane), ∑ m ∈ u, χ m X ^ 2 ≤ 1 := by
    intro X u
    have h1 : ∀ m ∈ u, χ m X ^ 2 ≤ if χ m X ≠ 0 then 1 else 0 := by
      intro m _
      split_ifs with h
      · exact pow_le_one₀ (hχ0 m X) (hχ1 m X)
      · simp [not_not.1 h]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_boole]
    exact_mod_cast hcard X u
  have hsum2 : ∀ X j (u : Finset Plane), ∑ m ∈ u, (χ m (X + fwd j) - χ m X) ^ 2 ≤ 2 * δ ^ 2 := by
    intro X j u
    have h1 : ∀ m ∈ u, (χ m (X + fwd j) - χ m X) ^ 2 ≤
        δ ^ 2 * ((if χ m (X + fwd j) ≠ 0 then 1 else 0) + (if χ m X ≠ 0 then 1 else 0)) := by
      intro m _
      have h2 : (χ m (X + fwd j) - χ m X) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip m X j) 2
      by_cases a : χ m (X + fwd j) = 0
      · by_cases b : χ m X = 0
        · simp [a, b]
        · simpa [a, b] using h2
      · refine h2.trans (le_mul_of_one_le_right (sq_nonneg _) ?_)
        simp only [ne_eq, a, not_false_eq_true, ite_true]
        split_ifs <;> norm_num
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    have a1 : ((u.filter fun m => χ m (X + fwd j) ≠ 0).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard (X + fwd j) u
    have a2 : ((u.filter fun m => χ m X ≠ 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard X u
    nlinarith [sq_nonneg δ]
  refine Real.tsum_le_of_sum_le (fun m => sq_nonneg _) fun u => ?_
  set gm : Plane → Plane → ℂ := fun m X => (χ m X : ℂ) * g X with hgm
  have hgmfin : ∀ m, (gm m).support.Finite := fun m =>
    hg.subset fun X hX h => hX (by simp [hgm, h])
  have hgmsq : ∀ m X, ‖gm m X‖ ^ 2 = χ m X ^ 2 * ‖g X‖ ^ 2 := by
    intro m X
    simp only [hgm]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 m X), mul_pow]
  have hpt : ∀ m : Plane, ‖g ((N : ℤ) * m.1, (N : ℤ) * m.2)‖ ^ 2 ≤
      16 * (1 + Real.log (1 / δ)) * (δ ^ 2 * (∑' X, ‖gm m X‖ ^ 2) +
        ∑ j, ∑' X, ‖gm m (X + fwd j) - gm m X‖ ^ 2) := by
    intro m
    have h := norms_point_sq hδ hδ1 (hgmfin m) ((N : ℤ) * m.1, (N : ℤ) * m.2)
    have : gm m ((N : ℤ) * m.1, (N : ℤ) * m.2) = g ((N : ℤ) * m.1, (N : ℤ) * m.2) := by
      simp [hgm, hχ, hd]
    rwa [this] at h
  have s0 : Summable fun X => ‖g X‖ ^ 2 := norms_sq_summable hg
  have s1 : ∀ m, Summable fun X => ‖gm m X‖ ^ 2 := fun m => norms_sq_summable (hgmfin m)
  have s2 : ∀ j : Fin 2, Summable fun X => ‖g (X + fwd j) - g X‖ ^ 2 := fun j =>
    norms_diff_summable s0 (Equiv.addRight (fwd j))
  have s3 : ∀ m (j : Fin 2), Summable fun X => ‖gm m (X + fwd j) - gm m X‖ ^ 2 := fun m j =>
    norms_diff_summable (s1 m) (Equiv.addRight (fwd j))
  have A : ∑ m ∈ u, ∑' X, ‖gm m X‖ ^ 2 ≤ ∑' X, ‖g X‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun m _ => s1 m]
    refine Summable.tsum_le_tsum (fun X => ?_) (summable_sum fun m _ => s1 m) s0
    simp only [hgmsq]
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hsum1 X u)
  have B : ∀ j : Fin 2, ∑ m ∈ u, ∑' X, ‖gm m (X + fwd j) - gm m X‖ ^ 2 ≤
      2 * (∑' X, ‖g (X + fwd j) - g X‖ ^ 2) + 4 * δ ^ 2 * ∑' X, ‖g X‖ ^ 2 := by
    intro j
    rw [← Summable.tsum_finsetSum fun m _ => s3 m j, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((s2 j).mul_left 2) (s0.mul_left _)]
    refine Summable.tsum_le_tsum (fun X => ?_) (summable_sum fun m _ => s3 m j)
      (((s2 j).mul_left 2).add (s0.mul_left _))
    have h1 : ∀ m ∈ u, ‖gm m (X + fwd j) - gm m X‖ ^ 2 ≤
        χ m (X + fwd j) ^ 2 * (2 * ‖g (X + fwd j) - g X‖ ^ 2) +
          (χ m (X + fwd j) - χ m X) ^ 2 * (2 * ‖g X‖ ^ 2) := by
      intro m _
      have e : gm m (X + fwd j) - gm m X = (χ m (X + fwd j) : ℂ) * (g (X + fwd j) - g X) +
          ((χ m (X + fwd j) - χ m X : ℝ) : ℂ) * g X := by
        simp only [hgm]
        push_cast
        ring
      have t := norm_add_le ((χ m (X + fwd j) : ℂ) * (g (X + fwd j) - g X))
        (((χ m (X + fwd j) - χ m X : ℝ) : ℂ) * g X)
      rw [← e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hχ0 _ _), Real.norm_eq_abs] at t
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      rw [← sq_abs (χ m (X + fwd j) - χ m X)]
      nlinarith [sq_nonneg (χ m (X + fwd j) * ‖g (X + fwd j) - g X‖ -
        |χ m (X + fwd j) - χ m X| * ‖g X‖)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have a1 := mul_le_mul_of_nonneg_right (hsum1 (X + fwd j) u)
      (by positivity : 0 ≤ 2 * ‖g (X + fwd j) - g X‖ ^ 2)
    have a2 := mul_le_mul_of_nonneg_right (hsum2 X j u)
      (by positivity : 0 ≤ 2 * ‖g X‖ ^ 2)
    linarith
  refine (Finset.sum_le_sum fun m _ => hpt m).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have C := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => B j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at C
  have A' := mul_le_mul_of_nonneg_left A (sq_nonneg δ)
  push_cast at C
  linarith

/-- Summing `norms_sample` over a family of copies of `ℤ²` that fill the pair lattice. -/
private lemma norms_trace {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : 2 ≤ N * δ) {F : Site N × Plane → ℂ} (hF : F.support.Finite)
    (E : Site N × Plane ≃ Site N × Plane) (D : Fin 2 → Site N × Plane ≃ Site N × Plane)
    (hD : ∀ j y X, E (y, X + fwd j) = D j (E (y, X))) :
    ∑' q : Site N × Plane, ‖F (E (q.1, ((N : ℤ) * q.2.1, (N : ℤ) * q.2.2)))‖ ^ 2 ≤
      16 * (1 + Real.log (1 / δ)) *
        (9 * δ ^ 2 * (∑' p, ‖F p‖ ^ 2) + 2 * ∑ j, ∑' p, ‖F (D j p) - F p‖ ^ 2) := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hinj : Function.Injective fun q : Site N × Plane =>
      E (q.1, ((N : ℤ) * q.2.1, (N : ℤ) * q.2.2)) := by
    intro q q' h
    have := E.injective h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext (mul_left_cancel₀ hN0 this.2.1)
      (mul_left_cancel₀ hN0 this.2.2))
  have s0 : Summable fun p => ‖F p‖ ^ 2 := norms_sq_summable hF
  have sE : Summable fun q => ‖F (E q)‖ ^ 2 := s0.comp_injective E.injective
  have sD : ∀ j, Summable fun q => ‖F (D j (E q)) - F (E q)‖ ^ 2 := fun j =>
    (norms_diff_summable s0 (D j)).comp_injective E.injective
  rw [← norms_sum_tsum (norms_sq_summable (norms_comp_finite hF hinj))]
  have h1 : ∀ y : Site N, ∑' m : Plane, ‖F (E (y, ((N : ℤ) * m.1, (N : ℤ) * m.2)))‖ ^ 2 ≤
      16 * (1 + Real.log (1 / δ)) * (9 * δ ^ 2 * (∑' X, ‖F (E (y, X))‖ ^ 2) +
        2 * ∑ j, ∑' X, ‖F (D j (E (y, X))) - F (E (y, X))‖ ^ 2) := by
    intro y
    have h := norms_sample hδ hδ1 hN (g := fun X => F (E (y, X)))
      (norms_comp_finite hF (e := fun X => E (y, X)) fun a b h =>
        (Prod.mk.inj (E.injective h)).2)
    simpa only [hD] using h
  have e1 : ∑ y : Site N, ∑' X, ‖F (E (y, X))‖ ^ 2 = ∑' p, ‖F p‖ ^ 2 := by
    rw [norms_sum_tsum sE]
    exact E.tsum_eq fun p => ‖F p‖ ^ 2
  have e2 : ∀ j, ∑ y : Site N, ∑' X, ‖F (D j (E (y, X))) - F (E (y, X))‖ ^ 2 =
      ∑' p, ‖F (D j p) - F p‖ ^ 2 := by
    intro j
    rw [norms_sum_tsum (sD j)]
    exact E.tsum_eq fun p => ‖F (D j p) - F p‖ ^ 2
  refine (Finset.sum_le_sum fun y _ => h1 y).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm, e1, Finset.sum_congr rfl fun j _ => e2 j]

private lemma norms_toSite_add {N : ℕ} (a b : Plane) :
    (toSite (a + b) : Site N) = toSite a + toSite b := by
  simp [toSite]

private lemma norms_toSite_sub {N : ℕ} (a b : Plane) :
    (toSite (a - b) : Site N) = toSite a - toSite b := by
  simp [toSite]

private lemma norms_toSite_rep {N : ℕ} [NeZero N] (y : Site N) :
    (toSite ((y.1.val : ℤ), (y.2.val : ℤ)) : Site N) = y := by
  simp [toSite]

private lemma norms_toSite_mul {N : ℕ} (m : Plane) :
    (toSite ((N : ℤ) * m.1, (N : ℤ) * m.2) : Site N) = 0 := by
  simp [toSite, Prod.ext_iff]

/-- The first norm of a function of a pair, as sums over the pair lattice. -/
private lemma norms_pairH1 {N : ℕ} [NeZero N] (δ : ℝ) (s : ℤ) (w : Site N → Plane → ℂ)
    (G : Site N × Plane → ℂ) (hG : ∀ x n, G (x, n) = ((wgt δ n ^ s : ℝ) : ℂ) * w x n)
    (hs : Summable fun p => ‖G p‖ ^ 2) :
    pairH1Sq δ s w = (δ / N) ^ 2 * (∑' p, ‖G p‖ ^ 2) + (1 / (2 * (N : ℝ))) ^ 2 *
      ∑ j, ((∑' p, ‖G (p + (toSite (fwd j), fwd j)) - G p‖ ^ 2) +
        ∑' p, ‖G (p + (0, -fwd j)) - G p‖ ^ 2) := by
  have hn : ∀ x n, wgt δ n ^ s * ‖w x n‖ = ‖G (x, n)‖ := fun x n => by rw [hG, norms_norm_wgt]
  have s1 : ∀ j : Fin 2, Summable fun p => ‖G (p + (toSite (fwd j), fwd j)) - G p‖ ^ 2 :=
    fun j => norms_diff_summable hs (Equiv.addRight (toSite (fwd j), fwd j))
  have s2 : ∀ j : Fin 2, Summable fun p => ‖G (p + (0, -fwd j)) - G p‖ ^ 2 :=
    fun j => norms_diff_summable hs (Equiv.addRight (0, -fwd j))
  simp only [pairH1Sq, pairL2Sq, hn, ← hG]
  rw [norms_sum_tsum hs]
  congr 2
  have e : ∀ (x : Site N) (n : Plane), ∑ j, (‖G (x + toSite (fwd j), n + fwd j) - G (x, n)‖ ^ 2 +
        ‖G (x, n - fwd j) - G (x, n)‖ ^ 2) =
      ∑ j, (‖G ((x, n) + (toSite (fwd j), fwd j)) - G (x, n)‖ ^ 2 +
        ‖G ((x, n) + (0, -fwd j)) - G (x, n)‖ ^ 2) := by
    intro x n
    simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg]
  simp only [e]
  have s3 : ∀ j : Fin 2, Summable fun p => ‖G (p + (toSite (fwd j), fwd j)) - G p‖ ^ 2 +
      ‖G (p + (0, -fwd j)) - G p‖ ^ 2 := fun j => (s1 j).add (s2 j)
  rw [norms_sum_tsum (h := fun p => ∑ j, (‖G (p + (toSite (fwd j), fwd j)) - G p‖ ^ 2 +
        ‖G (p + (0, -fwd j)) - G p‖ ^ 2)) (summable_sum fun j _ => s3 j),
    Summable.tsum_finsetSum fun j _ => s3 j]
  exact Finset.sum_congr rfl fun j _ => (s1 j).tsum_add (s2 j)

private lemma norms_source_pair {δ : ℝ} (r : Plane → ℂ)
    (hr : Summable fun n => (wgt δ n * ‖r n‖) ^ 2) (h : Plane → ℂ) (hh : h.support.Finite) :
    ‖∑' n, star (r n) * h n‖ ≤ Real.sqrt (∑' n, (wgt δ n * ‖r n‖) ^ 2) *
      Real.sqrt (∑' n, ‖((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * h n‖ ^ 2) := by
  set A : Plane → ℂ := fun n => ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * r n with hA
  set B : Plane → ℂ := fun n => ((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * h n with hB
  have hAn : ∀ n, ‖A n‖ = wgt δ n * ‖r n‖ := fun n => by
    simp only [hA]
    rw [norms_norm_wgt, zpow_one]
  have hBfin : B.support.Finite := hh.subset fun n hn h0 => hn (by simp [hB, h0])
  have sA : Summable fun n => ‖A n‖ ^ 2 := by simpa only [hAn] using hr
  have hcs := norms_cs A B sA (norms_sq_summable hBfin)
  have hterm : ∀ n, ‖star (r n) * h n‖ = ‖A n‖ * ‖B n‖ := by
    intro n
    have hw := (norms_wgt_pos δ n).ne'
    simp only [hA, hB]
    rw [norm_mul, norm_star, norms_norm_wgt, norms_norm_wgt, zpow_one, zpow_neg_one]
    field_simp
  have h1 : Summable fun n => ‖star (r n) * h n‖ := by simpa only [hterm] using hcs.1
  refine (norm_tsum_le_tsum_norm h1).trans ?_
  rw [tsum_congr hterm]
  simpa only [hAn] using hcs.2

/-- The dual norm of the two point sources of §26.2 [sub:lattice-2], for a profile without
restriction on its support. -/
theorem source_dual_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
    2 ≤ N * δ → ∀ r : Plane → ℂ, Summable (fun n => (wgt δ n * ‖r n‖) ^ 2) →
    PairDualLe δ 1 (srcX (N := N) r)
      (C * (δ / N) * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (l2Sq δ 1 r)) ∧
    PairDualLe δ 1 (srcY (N := N) r)
      (C * (δ / N) * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (l2Sq δ 1 r)) := by
  refine ⟨12, by norm_num, ?_⟩
  intro N _ δ hδ hδ1 hN r hr
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hl : Real.sqrt (∑' n, (wgt δ n * ‖r n‖) ^ 2) = Real.sqrt (l2Sq δ 1 r) / δ := by
    simp only [l2Sq, zpow_one]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le, mul_div_cancel_left₀ _ hδ.ne']
  -- the sublattice representation of the differences `n`
  have hdvd : ∀ a : ℤ, (N : ℤ) ∣ a + (((-a : ℤ) : ZMod N).val : ℤ) := by
    intro a
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast
    rw [ZMod.natCast_zmod_val, add_neg_cancel]
  let E3 : Site N × Plane ≃ Plane :=
    { toFun := fun q => ((N : ℤ) * q.2.1 - (q.1.1.val : ℤ), (N : ℤ) * q.2.2 - (q.1.2.val : ℤ))
      invFun := fun n => ((((-n.1 : ℤ) : ZMod N), ((-n.2 : ℤ) : ZMod N)),
        ((n.1 + (((-n.1 : ℤ) : ZMod N).val : ℤ)) / N,
          (n.2 + (((-n.2 : ℤ) : ZMod N).val : ℤ)) / N))
      left_inv := by
        rintro ⟨⟨y1, y2⟩, ⟨m1, m2⟩⟩
        have h : ∀ (y : ZMod N) (m : ℤ), ((-((N : ℤ) * m - (y.val : ℤ)) : ℤ) : ZMod N) = y := by
          intro y m
          push_cast
          rw [ZMod.natCast_self, zero_mul, zero_sub, neg_neg, ZMod.natCast_zmod_val]
        simp only [h, sub_add_cancel, Int.mul_ediv_cancel_left _ hNz]
      right_inv := by
        rintro ⟨n1, n2⟩
        have h : ∀ a : ℤ, (N : ℤ) * ((a + (((-a : ℤ) : ZMod N).val : ℤ)) / N) -
            (((-a : ℤ) : ZMod N).val : ℤ) = a := by
          intro a
          rw [Int.mul_ediv_cancel' (hdvd a), add_sub_cancel_right]
        exact Prod.ext (h n1) (h n2) }
  let E1 : Site N × Plane ≃ Site N × Plane :=
    { toFun := fun q => (toSite q.2, q.2 - ((q.1.1.val : ℤ), (q.1.2.val : ℤ)))
      invFun := fun p => (p.1 - toSite p.2,
        p.2 + (((p.1 - toSite p.2).1.val : ℤ), ((p.1 - toSite p.2).2.val : ℤ)))
      left_inv := by
        rintro ⟨y, X⟩
        have h : (toSite X : Site N) - toSite (X - ((y.1.val : ℤ), (y.2.val : ℤ))) = y := by
          rw [norms_toSite_sub, norms_toSite_rep, sub_sub_cancel]
        simp only [h, sub_add_cancel]
      right_inv := by
        rintro ⟨x, n⟩
        refine Prod.ext ?_ (add_sub_cancel_right _ _)
        change toSite (n + _) = x
        rw [norms_toSite_add, norms_toSite_rep, add_sub_cancel] }
  let E2 : Site N × Plane ≃ Site N × Plane :=
    { toFun := fun q => (q.1, ((q.1.1.val : ℤ), (q.1.2.val : ℤ)) - q.2)
      invFun := fun p => (p.1, ((p.1.1.val : ℤ), (p.1.2.val : ℤ)) - p.2)
      left_inv := fun q => by simp only [sub_sub_cancel, Prod.mk.eta]
      right_inv := fun p => by simp only [sub_sub_cancel, Prod.mk.eta] }
  have key : ∀ f : Site N → Plane → ℂ, (∀ x, (f x).support.Finite) →
      ∀ F : Site N × Plane → ℂ, (∀ x n, F (x, n) = ((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * f x n) →
      ∑' n, ‖F (0, n)‖ ^ 2 ≤
          144 * (1 + Real.log (1 / δ)) * (N : ℝ) ^ 2 * pairH1Sq δ (-1) f ∧
        ∑' n, ‖F (toSite n, n)‖ ^ 2 ≤
          144 * (1 + Real.log (1 / δ)) * (N : ℝ) ^ 2 * pairH1Sq δ (-1) f := by
    intro f hf F hF
    have hFfin : F.support.Finite := by
      refine (Set.finite_iUnion fun x => (hf x).image (Prod.mk x)).subset ?_
      rintro ⟨x, n⟩ h
      refine Set.mem_iUnion.2 ⟨x, n, fun h0 => h ?_, rfl⟩
      rw [hF, h0, mul_zero]
    have hH := norms_pairH1 δ (-1) f F hF (norms_sq_summable hFfin)
    set A := ∑' p, ‖F p‖ ^ 2 with hA
    set Bx : Fin 2 → ℝ := fun j => ∑' p, ‖F (p + (toSite (fwd j), fwd j)) - F p‖ ^ 2 with hBx
    set By : Fin 2 → ℝ := fun j => ∑' p, ‖F (p + (0, -fwd j)) - F p‖ ^ 2 with hBy
    have hA0 : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
    have hBx0 : ∀ j, 0 ≤ Bx j := fun j => tsum_nonneg fun _ => sq_nonneg _
    have hBy0 : ∀ j, 0 ≤ By j := fun j => tsum_nonneg fun _ => sq_nonneg _
    have hNH : (N : ℝ) ^ 2 * pairH1Sq δ (-1) f =
        δ ^ 2 * A + (1 / 4) * ((∑ j, Bx j) + ∑ j, By j) := by
      rw [hH, ← Finset.sum_add_distrib]
      field_simp
      ring
    have hfin : ∀ (B : Fin 2 → ℝ), (∀ j, 0 ≤ B j) → ∑ j, B j ≤ (∑ j, Bx j) + ∑ j, By j →
        16 * (1 + Real.log (1 / δ)) * (9 * δ ^ 2 * A + 2 * ∑ j, B j) ≤
          144 * (1 + Real.log (1 / δ)) * (N : ℝ) ^ 2 * pairH1Sq δ (-1) f := by
      intro B hB hBle
      have h1 : 9 * δ ^ 2 * A + 2 * ∑ j, B j ≤ 9 * ((N : ℝ) ^ 2 * pairH1Sq δ (-1) f) := by
        rw [hNH]
        have : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
        linarith
      calc _ ≤ 16 * (1 + Real.log (1 / δ)) * (9 * ((N : ℝ) ^ 2 * pairH1Sq δ (-1) f)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hsx : 0 ≤ ∑ j, Bx j := Finset.sum_nonneg fun j _ => hBx0 j
    have hsy : 0 ≤ ∑ j, By j := Finset.sum_nonneg fun j _ => hBy0 j
    constructor
    · have h := norms_trace hδ hδ1 hN hFfin E1
        (fun j => Equiv.addRight (toSite (fwd j), fwd j)) (by
          intro j y X
          change (toSite (X + fwd j), X + fwd j - _) =
            (toSite X + toSite (fwd j), X - _ + fwd j)
          rw [norms_toSite_add, add_sub_right_comm])
      have e : ∑' q : Site N × Plane,
          ‖F (E1 (q.1, ((N : ℤ) * q.2.1, (N : ℤ) * q.2.2)))‖ ^ 2 = ∑' n, ‖F (0, n)‖ ^ 2 := by
        rw [← E3.tsum_eq fun n => ‖F (0, n)‖ ^ 2]
        refine tsum_congr fun q => ?_
        change ‖F (toSite ((N : ℤ) * q.2.1, (N : ℤ) * q.2.2), _)‖ ^ 2 = _
        rw [norms_toSite_mul]
        rfl
      rw [e] at h
      exact h.trans (hfin Bx hBx0 (by linarith))
    · have h := norms_trace hδ hδ1 hN hFfin E2 (fun j => Equiv.addRight (0, -fwd j)) (by
          intro j y X
          change (y, _ - (X + fwd j)) = (y + 0, _ - X + -fwd j)
          rw [add_zero, ← sub_eq_add_neg, sub_add_eq_sub_sub])
      have e : ∑' q : Site N × Plane,
          ‖F (E2 (q.1, ((N : ℤ) * q.2.1, (N : ℤ) * q.2.2)))‖ ^ 2 =
            ∑' n, ‖F (toSite n, n)‖ ^ 2 := by
        rw [← (E3.trans (Equiv.neg Plane)).tsum_eq fun n => ‖F (toSite n, n)‖ ^ 2]
        refine tsum_congr fun q => ?_
        have hx : (toSite ((E3.trans (Equiv.neg Plane)) q) : Site N) = q.1 := by
          change toSite (-(((N : ℤ) * q.2.1, (N : ℤ) * q.2.2) -
            ((q.1.1.val : ℤ), (q.1.2.val : ℤ)))) = q.1
          rw [neg_sub, norms_toSite_sub, norms_toSite_rep, norms_toSite_mul, sub_zero]
        have hn : (E3.trans (Equiv.neg Plane)) q =
            ((q.1.1.val : ℤ), (q.1.2.val : ℤ)) - ((N : ℤ) * q.2.1, (N : ℤ) * q.2.2) := by
          change -(((N : ℤ) * q.2.1, (N : ℤ) * q.2.2) -
            ((q.1.1.val : ℤ), (q.1.2.val : ℤ))) = _
          rw [neg_sub]
        rw [hx, hn]
        rfl
      rw [e] at h
      exact h.trans (hfin By hBy0 (by linarith))
  have ht0 : 0 ≤ 12 * (δ / N) * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (l2Sq δ 1 r) := by
    positivity
  have close : ∀ (f : Site N → Plane → ℂ) (z : ℂ) (r' h : Plane → ℂ),
      (Summable fun n => (wgt δ n * ‖r' n‖) ^ 2) → h.support.Finite →
      (∑' n, (wgt δ n * ‖r' n‖) ^ 2) = ∑' n, (wgt δ n * ‖r n‖) ^ 2 →
      z = ∑' n, star (r' n) * h n →
      (∑' n, ‖((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * h n‖ ^ 2) ≤
        144 * (1 + Real.log (1 / δ)) * (N : ℝ) ^ 2 * pairH1Sq δ (-1) f →
      ‖((δ / N : ℝ) : ℂ) ^ 2 * z‖ ≤
        12 * (δ / N) * Real.sqrt (1 + Real.log (1 / δ)) * Real.sqrt (l2Sq δ 1 r) *
          Real.sqrt (pairH1Sq δ (-1) f) := by
    intro f z r' h hr' hh heq hz hb
    have h1 := norms_source_pair r' hr' h hh
    rw [heq, hl, ← hz] at h1
    have h12 : Real.sqrt 144 = 12 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h2 := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hN0.le, h12] at h2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine ⟨⟨ht0, fun f hf => ?_⟩, ⟨ht0, fun f hf => ?_⟩⟩
  · set F : Site N × Plane → ℂ := fun p => ((wgt δ p.2 ^ (-1 : ℤ) : ℝ) : ℂ) * f p.1 p.2 with hF
    have hk := (key f hf F fun _ _ => rfl).1
    have hr' : Summable fun n => (wgt δ n * ‖r (-n)‖) ^ 2 := by
      have := (Equiv.neg Plane).summable_iff.2 hr
      simpa only [Function.comp_def, Equiv.neg_apply, norms_wgt_neg] using this
    have heq : (∑' n, (wgt δ n * ‖r (-n)‖) ^ 2) = ∑' n, (wgt δ n * ‖r n‖) ^ 2 := by
      have := (Equiv.neg Plane).tsum_eq fun n => (wgt δ n * ‖r n‖) ^ 2
      simpa only [Equiv.neg_apply, norms_wgt_neg] using this
    refine close f _ (fun n => r (-n)) (f 0) hr' (hf 0) heq ?_ hk
    rw [Finset.sum_eq_single (0 : Site N)]
    · simp only [srcX, ite_true]
    · intro x _ hx
      simp only [srcX, ite_eq_right hx, star_zero, zero_mul, tsum_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · set F : Site N × Plane → ℂ := fun p => ((wgt δ p.2 ^ (-1 : ℤ) : ℝ) : ℂ) * f p.1 p.2 with hF
    have hk := (key f hf F fun _ _ => rfl).2
    have hh : (fun n => f (toSite n) n).support.Finite := by
      refine (Set.finite_iUnion fun x => hf x).subset fun n hn => ?_
      exact Set.mem_iUnion.2 ⟨toSite n, hn⟩
    refine close f _ r (fun n => f (toSite n) n) hr hh rfl ?_ hk
    have hs : ∀ x : Site N, Summable fun n => star (srcY r x n) * f x n := fun x =>
      summable_of_hasFiniteSupport ((hf x).subset fun n hn h => hn (by simp [h]))
    rw [← Summable.tsum_finsetSum fun x _ => hs x]
    refine tsum_congr fun n => ?_
    rw [Finset.sum_eq_single (toSite n : Site N)]
    · simp only [srcY, ite_true]
    · intro x _ hx
      simp only [srcY, ite_eq_right hx, star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The field event -/

/-- Kernels of `∇ (-Δ)†` on the torus: their divergence and their square sums. -/
private lemma norms_potential (N : ℕ) [NeZero N] : ∃ c : Fin 2 → Site N → ℝ,
    (∀ w, ∑ j, (c j (w + toSite (fwd j)) - c j w) =
      (if w = 0 then 1 else 0) - ((N : ℝ) ^ 2)⁻¹) ∧
    ∀ j, ∑ w, c j w ^ 2 ≤ (1 + Real.log N) / 2 := by
  set e : Site N → Site N → ℂ := fun k x => Anderson2D.Fourier.phase N k x with he
  set lam : Site N → ℝ := fun k => ∑ j, ‖e k (toSite (fwd j)) - 1‖ ^ 2 with hlam
  set g : Fin 2 → Site N → ℂ := fun j k =>
    ((starRingEnd ℂ) (e k (toSite (fwd j))) - 1) * (((lam k)⁻¹ : ℝ) : ℂ) with hg
  set H : Fin 2 → Site N → ℂ := fun j w => ((N : ℂ) ^ 2)⁻¹ * ∑ k, e k w * g j k with hH
  have hsymm : ∀ k x, e k x = e x k := fun k x => by
    simp only [he, Anderson2D.Fourier.phase, mul_comm]
  have hadd : ∀ k x y, e k (x + y) = e k x * e k y := fun k x y => by
    simp only [he, Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNc : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hlamge : ∀ k : Site N,
      16 * ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤
        lam k := fun k => norms_symbol_ge k
  have hlam0 : ∀ k, lam k = 0 ↔ k = 0 := by
    intro k
    constructor
    · intro h
      have h1 := hlamge k
      rw [h, div_le_iff₀ (pow_pos hN0 2), zero_mul] at h1
      have h2 : ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) = 0 := by
        have := sq_nonneg ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ)
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) this)
      have h3 : max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs = 0 := by exact_mod_cast h2
      have a : k.1.valMinAbs = 0 := by omega
      have b : k.2.valMinAbs = 0 := by omega
      exact Prod.ext ((ZMod.valMinAbs_eq_zero _).1 a) ((ZMod.valMinAbs_eq_zero _).1 b)
    · rintro rfl
      simp [hlam, he, Anderson2D.Fourier.phase]
  have hdiv : ∀ w, ∑ j, (H j (w + toSite (fwd j)) - H j w) =
      (if w = 0 then 1 else 0) - ((N : ℂ) ^ 2)⁻¹ := by
    intro w
    have h1 : ∀ j, H j (w + toSite (fwd j)) - H j w = ((N : ℂ) ^ 2)⁻¹ *
        ∑ k, e k w * (((‖e k (toSite (fwd j)) - 1‖ ^ 2 : ℝ) : ℂ) * (((lam k)⁻¹ : ℝ) : ℂ)) := by
      intro j
      simp only [hH]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : (e k (toSite (fwd j)) - 1) * ((starRingEnd ℂ) (e k (toSite (fwd j))) - 1) =
          ((‖e k (toSite (fwd j)) - 1‖ ^ 2 : ℝ) : ℂ) := by
        have := Complex.mul_conj' (e k (toSite (fwd j)) - 1)
        rw [map_sub, map_one] at this
        rw [this]
        push_cast
        ring
      rw [← h2, hadd]
      simp only [hg]
      ring
    have h3 : ∀ k, ∑ j, e k w * (((‖e k (toSite (fwd j)) - 1‖ ^ 2 : ℝ) : ℂ) *
        (((lam k)⁻¹ : ℝ) : ℂ)) = e k w - if k = 0 then 1 else 0 := by
      intro k
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
      change e k w * ((lam k : ℂ) * (((lam k)⁻¹ : ℝ) : ℂ)) = _
      split_ifs with hk
      · rw [(hlam0 k).2 hk, hk]
        simp [he, Anderson2D.Fourier.phase]
      · have : (lam k : ℂ) ≠ 0 := by
          exact_mod_cast fun h => hk ((hlam0 k).1 h)
        rw [Complex.ofReal_inv, mul_inv_cancel₀ this, mul_one, sub_zero]
    have h4 : ∑ k, e k w = if w = 0 then (N : ℂ) ^ 2 else 0 := by
      rw [Finset.sum_congr rfl fun k _ => hsymm k w]
      exact Anderson2D.Fourier.phase_sum w
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_sub_distrib, h4,
      Finset.sum_ite_eq' Finset.univ (0 : Site N) (fun _ => (1 : ℂ))]
    simp only [Finset.mem_univ, ite_true]
    split_ifs
    · rw [mul_sub, inv_mul_cancel₀ hNc, mul_one]
    · rw [mul_sub, mul_zero, mul_one]
  refine ⟨fun j w => (H j w).re, fun w => ?_, fun j => ?_⟩
  · have h := congrArg Complex.re (hdiv w)
    simp only [Complex.re_sum, Complex.sub_re] at h
    have h2 : (((N : ℂ) ^ 2)⁻¹).re = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show ((N : ℂ) ^ 2)⁻¹ = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [h2] at h
    rw [h]
    split_ifs <;> simp
  · have hpar : ∑ w, ‖H j w‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ k, ‖g j k‖ ^ 2 := by
      have hp := Anderson2D.Fourier.sum_norm_sq_fourier (g j) (0 : Site N)
      rw [← hp, ← Equiv.sum_comp (Equiv.neg (Site N)) fun w => ‖H j w‖ ^ 2]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [zero_sub]
      rfl
    have hgle : ∀ k, ‖g j k‖ ^ 2 ≤ (lam k)⁻¹ := by
      intro k
      have hnn : 0 ≤ lam k := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : ‖g j k‖ = ‖e k (toSite (fwd j)) - 1‖ * (lam k)⁻¹ := by
        simp only [hg]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hnn)]
        congr 1
        rw [← Complex.norm_conj (e k (toSite (fwd j)) - 1), map_sub, map_one]
      have h2 : ‖e k (toSite (fwd j)) - 1‖ ^ 2 ≤ lam k :=
        Finset.single_le_sum (f := fun j => ‖e k (toSite (fwd j)) - 1‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [h1, mul_pow]
      rcases eq_or_lt_of_le hnn with h0 | h0
      · simp [← h0]
      · refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans (le_of_eq ?_)
        field_simp
    have hrec : ∀ k : Site N, ((N : ℝ) ^ 2)⁻¹ * (lam k)⁻¹ ≤
        (16 * ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro k
      by_cases hk : k = 0
      · rw [(hlam0 k).2 hk, inv_zero, mul_zero]
        positivity
      · have hpos : 0 < lam k := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          fun h => hk ((hlam0 k).1 h.symm)
        set ρ : ℝ := ((max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs : ℕ) : ℝ) with hρ
        have hρ0 : 0 < ρ := by
          have : max k.1.valMinAbs.natAbs k.2.valMinAbs.natAbs ≠ 0 := by
            intro h
            have a : k.1.valMinAbs = 0 := by omega
            have b : k.2.valMinAbs = 0 := by omega
            exact hk (Prod.ext ((ZMod.valMinAbs_eq_zero _).1 a)
              ((ZMod.valMinAbs_eq_zero _).1 b))
          rw [hρ]
          exact_mod_cast Nat.pos_of_ne_zero this
        have h1 := hlamge k
        rw [← hρ, div_le_iff₀ (pow_pos hN0 2)] at h1
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        linarith
    have hsumbound : ((N : ℝ) ^ 2)⁻¹ * ∑ k, ‖g j k‖ ^ 2 ≤ (1 + Real.log N) / 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ =>
        (mul_le_mul_of_nonneg_left (hgle k) (by positivity)).trans (hrec k)).trans ?_
      refine (norms_shell (L := N) (fun r => (16 * (r : ℝ) ^ 2)⁻¹) (fun r => by positivity)).trans
        ?_
      have h0 : (16 * ((0 : ℕ) : ℝ) ^ 2)⁻¹ = 0 := by simp
      have h1 : ∀ r : ℕ, 8 * ((r : ℝ) + 1) * (16 * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
          ((r : ℝ) + 1)⁻¹ / 2 := by
        intro r
        push_cast
        have : (0 : ℝ) < r + 1 := by positivity
        field_simp
        ring
      rw [h0, zero_add, Finset.sum_congr rfl fun r _ => h1 r, ← Finset.sum_div]
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      have h2 := (norms_harm le_rfl hN1).1
      rw [Nat.cast_one, Real.log_one, sub_zero] at h2
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp only [Nat.cast_zero, zero_add, inv_one]
      linarith
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (hpar.le.trans hsumbound)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The Gaussian tail of a linear form of independent standard variables. -/
private lemma norms_tail {ι : Type*} [Fintype ι] (b : ι → ℝ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v)
    (hb : ∑ z, b z ^ 2 ≤ v) :
    stdGauss ι {X | t ≤ ∑ z, b z * X z} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := by
  have hP : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  set s := t / v with hs
  have hs0 : 0 ≤ s := div_nonneg ht hv.le
  have hexp : ∀ X : ι → ℝ, Real.exp (s * ∑ z, b z * X z) =
      ∏ z, Real.exp (s * b z * X z) := by
    intro X
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun z _ => by rw [mul_assoc]
  have hint : Integrable (fun X => Real.exp (s * ∑ z, b z * X z)) (stdGauss ι) := by
    simp only [hexp]
    unfold stdGauss
    exact Integrable.fintype_prod (f := fun z x => Real.exp (s * b z * x))
      fun z => ProbabilityTheory.integrable_exp_mul_gaussianReal _
  have h1 : ∀ c : ℝ, ∫ x, Real.exp (c * x) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (c ^ 2 / 2) := by
    intro c
    have h := ProbabilityTheory.mgf_gaussianReal
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 1)) c
    simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    exact h
  have hmgf : ProbabilityTheory.mgf (fun X : ι → ℝ => ∑ z, b z * X z) (stdGauss ι) s =
      Real.exp (s ^ 2 * (∑ z, b z ^ 2) / 2) := by
    simp only [ProbabilityTheory.mgf, hexp]
    unfold stdGauss
    rw [integral_fintype_prod_eq_prod (fun z x => Real.exp (s * b z * x))]
    simp only [h1]
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => by ring)
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := stdGauss ι)
    (X := fun X => ∑ z, b z * X z) t hs0 hint
  rw [hmgf, ← Real.exp_add] at h
  have hle : -s * t + s ^ 2 * (∑ z, b z ^ 2) / 2 ≤ -(t ^ 2 / (2 * v)) := by
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg s)
    have h3 : -s * t + s ^ 2 * v / 2 = -(t ^ 2 / (2 * v)) := by
      rw [hs]
      field_simp
      ring
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h.trans (Real.exp_le_exp.2 hle))

/-- The event (26.4) [eq:P4] fails with probability at most `exp (-3 u²)`. -/
theorem goodField_prob : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (u : ℝ), 1 ≤ u →
    Real.log N ≤ 13 * u →
    stdGauss (Site N) {X | ¬ GoodField (C * u ^ 2) X} ≤
      ENNReal.ofReal (Real.exp (-(3 * u ^ 2))) := by
  refine ⟨30, by norm_num, ?_⟩
  intro N _ u hu hlogN
  obtain ⟨c, hdiv, hsq⟩ := norms_potential N
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  let b : Site N ⊕ (Unit ⊕ (Fin 2 × Site N)) → Site N → ℝ :=
    Sum.elim (fun x z => if z = x then 1 else 0)
      (Sum.elim (fun _ _ => (N : ℝ)⁻¹) fun p z => c p.1 (p.2 - z))
  have hvar : ∀ i, ∑ z, b i z ^ 2 ≤ 7 * u := by
    rintro (x | _ | ⟨j, x⟩)
    · have : ∑ z, b (Sum.inl x) z ^ 2 = 1 := by
        simp [b, ite_pow]
      rw [this]
      linarith
    · have : ∑ z, b (Sum.inr (Sum.inl ())) z ^ 2 = 1 := by
        simp only [b, Sum.elim_inr, Sum.elim_inl, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
        field_simp
      rw [this]
      linarith
    · have h1 : ∑ z, b (Sum.inr (Sum.inr (j, x))) z ^ 2 = ∑ w, c j w ^ 2 :=
        Equiv.sum_comp (Equiv.subLeft x) fun w => c j w ^ 2
      rw [h1]
      refine (hsq j).trans ?_
      linarith
  have hsub : {X : Site N → ℝ | ¬ GoodField (30 * u ^ 2) X} ⊆
      ⋃ i, ({X | 30 * u ^ 2 ≤ ∑ z, b i z * X z} ∪ {X | 30 * u ^ 2 ≤ ∑ z, -b i z * X z}) := by
    intro X hX
    by_contra hc
    have hb : ∀ i, |∑ z, b i z * X z| ≤ 30 * u ^ 2 := by
      intro i
      simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or, Set.mem_ofPred_eq,
        not_le] at hc
      obtain ⟨h1, h2⟩ := hc i
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      exact abs_le.2 ⟨by linarith, h1.le⟩
    apply hX
    have hbx : ∀ x, ∑ z, b (Sum.inl x) z * X z = X x := fun x => by
      simp [b, ite_mul]
    have hba : ∑ z, b (Sum.inr (Sum.inl ())) z * X z = (N : ℝ)⁻¹ * ∑ z, X z := by
      rw [Finset.mul_sum]
      rfl
    refine ⟨fun x => hbx x ▸ hb _, (N : ℝ)⁻¹ * ∑ z, X z,
      fun x => ∑ z, c 0 (x - z) * X z, fun x => ∑ z, c 1 (x - z) * X z,
      hba ▸ hb _, fun x => ⟨hb (Sum.inr (Sum.inr (0, x))), hb (Sum.inr (Sum.inr (1, x)))⟩,
      fun x => ?_⟩
    have hstep : ∀ j : Fin 2, (∑ z, c j (x + toSite (fwd j) - z) * X z) -
        ∑ z, c j (x - z) * X z =
          ∑ z, (c j (x - z + toSite (fwd j)) - c j (x - z)) * X z := by
      intro j
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sub_add_eq_add_sub, sub_mul]
    have h0 : (toSite (fwd 0) : Site N) = (1, 0) := by simp [toSite, fwd]
    have h1 : (toSite (fwd 1) : Site N) = (0, 1) := by simp [toSite, fwd]
    have htot : ((∑ z, c 0 (x + (1, 0) - z) * X z) - ∑ z, c 0 (x - z) * X z) +
        ((∑ z, c 1 (x + (0, 1) - z) * X z) - ∑ z, c 1 (x - z) * X z) =
          X x - ((N : ℝ) ^ 2)⁻¹ * ∑ z, X z := by
      rw [← h0, ← h1, ← Fin.sum_univ_two (fun j => (∑ z, c j (x + toSite (fwd j) - z) * X z) -
        ∑ z, c j (x - z) * X z), Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_comm]
      simp only [← Finset.sum_mul, hdiv]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, sub_eq_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [htot]
    field_simp
    ring
  have htail : ∀ (w : Site N → ℝ), ∑ z, w z ^ 2 ≤ 7 * u →
      stdGauss (Site N) {X | 30 * u ^ 2 ≤ ∑ z, w z * X z} ≤
        ENNReal.ofReal (Real.exp (-(450 / 7 * u ^ 3))) := by
    intro w hw
    have h := norms_tail w (t := 30 * u ^ 2) (v := 7 * u) (by positivity) (by positivity) hw
    have : (30 * u ^ 2) ^ 2 / (2 * (7 * u)) = 450 / 7 * u ^ 3 := by
      field_simp
      ring
    rwa [this] at h
  have hone : ∀ i, stdGauss (Site N) ({X | 30 * u ^ 2 ≤ ∑ z, b i z * X z} ∪
      {X | 30 * u ^ 2 ≤ ∑ z, -b i z * X z}) ≤
        ENNReal.ofReal (2 * Real.exp (-(450 / 7 * u ^ 3))) := by
    intro i
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact add_le_add (htail _ (hvar i)) (htail _ (by simpa only [neg_sq] using hvar i))
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (Fintype.card (Site N ⊕ (Unit ⊕ (Fin 2 × Site N))) : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit,
      Fintype.card_fin]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    push_cast
    nlinarith
  have hNexp : (N : ℝ) ^ 2 ≤ Real.exp (26 * u) := by
    have h1 : (N : ℝ) ≤ Real.exp (13 * u) := (Real.log_le_iff_le_exp hN0).1 hlogN
    have h2 := pow_le_pow_left₀ hN0.le h1 2
    rw [← Real.exp_natCast_mul] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have h8 : (8 : ℝ) ≤ Real.exp (7 * u) := by
    have := Real.add_one_le_exp (7 * u)
    linarith
  have hfinal : 7 * u + 26 * u + -(450 / 7 * u ^ 3) ≤ -(3 * u ^ 2) := by
    have h1 : u ≤ u ^ 3 := le_self_pow₀ hu (by norm_num)
    have h2 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu (by norm_num)
    have h3 : 0 ≤ u ^ 3 := pow_nonneg hu0.le 3
    linarith
  calc _ ≤ 4 * (N : ℝ) ^ 2 * (2 * Real.exp (-(450 / 7 * u ^ 3))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 8 * (N : ℝ) ^ 2 * Real.exp (-(450 / 7 * u ^ 3)) := by ring
    _ ≤ Real.exp (7 * u) * Real.exp (26 * u) * Real.exp (-(450 / 7 * u ^ 3)) := by gcongr
    _ = Real.exp (7 * u + 26 * u + -(450 / 7 * u ^ 3)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 hfinal

/-! ### Multiplication by the field -/

/-- Summation by parts for a multiplier `V = a + Σ_j (Z_j ∘ τ_j - Z_j)` with bounded `Z_j`. -/
private lemma norms_parts {S : Type*} (τ : Fin 2 → S ≃ S) (G F : S → ℂ) (Z : Fin 2 → S → ℝ)
    (V : S → ℝ) (a c : ℝ) (hc : 0 ≤ c) (hG : Summable fun s => ‖G s‖ ^ 2)
    (hF : F.support.Finite) (hZ : ∀ j s, |Z j s| ≤ c)
    (hV : ∀ s, V s = a + ∑ j, (Z j (τ j s) - Z j s)) :
    ‖∑' s, (V s : ℂ) * (star (G s) * F s)‖ ≤
      |a| * (Real.sqrt (∑' s, ‖G s‖ ^ 2) * Real.sqrt (∑' s, ‖F s‖ ^ 2)) +
        c * ∑ j, (Real.sqrt (∑' s, ‖G s‖ ^ 2) * Real.sqrt (∑' s, ‖F (τ j s) - F s‖ ^ 2) +
          Real.sqrt (∑' s, ‖G (τ j s) - G s‖ ^ 2) * Real.sqrt (∑' s, ‖F s‖ ^ 2)) := by
  set P : S → ℂ := fun s => star (G s) * F s with hP
  have hPfin : P.support.Finite := hF.subset fun s hs h => hs (by simp [hP, h])
  have hQ : ∀ (W : S → ℂ) (e : S ≃ S), Summable fun s => W s * P (e s) := fun W e =>
    summable_of_hasFiniteSupport ((norms_comp_finite hPfin e.injective).subset
      fun s hs h => hs (by simp [h]))
  have hQ0 : ∀ W : S → ℂ, Summable fun s => W s * P s := fun W => hQ W (Equiv.refl S)
  have sF : Summable fun s => ‖F s‖ ^ 2 := norms_sq_summable hF
  have hsplit : ∑' s, (V s : ℂ) * P s = (a : ℂ) * (∑' s, P s) +
      ∑ j, ∑' s, (Z j (τ j s) : ℂ) * (P s - P (τ j s)) := by
    have h1 : ∀ s, (V s : ℂ) * P s = (a : ℂ) * P s +
        ∑ j, ((Z j (τ j s) : ℂ) * P s - (Z j s : ℂ) * P s) := by
      intro s
      rw [hV s]
      push_cast
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
    have h2 : ∀ j : Fin 2, Summable fun s => (Z j (τ j s) : ℂ) * P s - (Z j s : ℂ) * P s :=
      fun j => (hQ0 _).sub (hQ0 _)
    rw [tsum_congr h1, Summable.tsum_add (hQ0 fun _ => (a : ℂ)) (summable_sum fun j _ => h2 j),
      tsum_mul_left, Summable.tsum_finsetSum fun j _ => h2 j]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Summable.tsum_sub (hQ0 _) (hQ0 _),
      ← (τ j).tsum_eq fun s => (Z j s : ℂ) * P s,
      ← Summable.tsum_sub (hQ0 _) (hQ _ (τ j))]
    exact tsum_congr fun s => (mul_sub _ _ _).symm
  have hmain : ‖∑' s, P s‖ ≤
      Real.sqrt (∑' s, ‖G s‖ ^ 2) * Real.sqrt (∑' s, ‖F s‖ ^ 2) := by
    have h := norms_cs G F hG sF
    have h1 : ∀ s, ‖P s‖ = ‖G s‖ * ‖F s‖ := fun s => by simp [hP]
    refine (norm_tsum_le_tsum_norm (by simpa only [h1] using h.1)).trans ?_
    rw [tsum_congr h1]
    exact h.2
  have hdiff : ∀ j, ‖∑' s, (Z j (τ j s) : ℂ) * (P s - P (τ j s))‖ ≤
      c * (Real.sqrt (∑' s, ‖G s‖ ^ 2) * Real.sqrt (∑' s, ‖F (τ j s) - F s‖ ^ 2) +
        Real.sqrt (∑' s, ‖G (τ j s) - G s‖ ^ 2) * Real.sqrt (∑' s, ‖F s‖ ^ 2)) := by
    intro j
    have sGτ : Summable fun s => ‖G (τ j s)‖ ^ 2 := hG.comp_injective (τ j).injective
    have h1 := norms_cs (fun s => G (τ j s)) (fun s => F (τ j s) - F s) sGτ
      (norms_diff_summable sF (τ j))
    have h2 := norms_cs (fun s => G (τ j s) - G s) F (norms_diff_summable hG (τ j)) sF
    have e : ∑' s, ‖G (τ j s)‖ ^ 2 = ∑' s, ‖G s‖ ^ 2 := (τ j).tsum_eq fun s => ‖G s‖ ^ 2
    rw [e] at h1
    have hterm : ∀ s, ‖(Z j (τ j s) : ℂ) * (P s - P (τ j s))‖ ≤
        c * (‖G (τ j s)‖ * ‖F (τ j s) - F s‖ + ‖G (τ j s) - G s‖ * ‖F s‖) := by
      intro s
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
      refine mul_le_mul (hZ j _) ?_ (norm_nonneg _) hc
      have : P (τ j s) - P s = star (G (τ j s)) * (F (τ j s) - F s) +
          star (G (τ j s) - G s) * F s := by
        simp only [hP, star_sub]
        ring
      rw [this]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_star, norm_star]
    have hs := ((h1.1.add h2.1).mul_left c)
    have hn : Summable fun s => ‖(Z j (τ j s) : ℂ) * (P s - P (τ j s))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
    refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hterm hs).trans ?_)
    rw [tsum_mul_left, h1.1.tsum_add h2.1]
    exact mul_le_mul_of_nonneg_left (add_le_add h1.2 h2.2) hc
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hmain (abs_nonneg _)
  · rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hdiff j)

/-- The first norm controls the second norm and each scaled difference of a function of a pair. -/
private lemma norms_pair_bounds {N : ℕ} [NeZero N] (δ : ℝ) (s : ℤ) (w : Site N → Plane → ℂ)
    (G : Site N × Plane → ℂ) (hG : ∀ x n, G (x, n) = ((wgt δ n ^ s : ℝ) : ℂ) * w x n)
    (hs : Summable fun p => ‖G p‖ ^ 2) :
    (δ / N) ^ 2 * ∑' p, ‖G p‖ ^ 2 ≤ pairH1Sq δ s w ∧
      (∀ j, (1 / (2 * (N : ℝ))) ^ 2 * ∑' p, ‖G (p + (toSite (fwd j), fwd j)) - G p‖ ^ 2 ≤
        pairH1Sq δ s w) ∧
      ∀ j, (1 / (2 * (N : ℝ))) ^ 2 * ∑' p, ‖G (p + (0, -fwd j)) - G p‖ ^ 2 ≤
        pairH1Sq δ s w := by
  rw [norms_pairH1 δ s w G hG hs]
  set A := ∑' p, ‖G p‖ ^ 2 with hA
  set Bx : Fin 2 → ℝ := fun j => ∑' p, ‖G (p + (toSite (fwd j), fwd j)) - G p‖ ^ 2 with hBx
  set By : Fin 2 → ℝ := fun j => ∑' p, ‖G (p + (0, -fwd j)) - G p‖ ^ 2 with hBy
  have hA0 : 0 ≤ (δ / N) ^ 2 * A := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have hBx0 : ∀ j, 0 ≤ Bx j := fun j => tsum_nonneg fun _ => sq_nonneg _
  have hBy0 : ∀ j, 0 ≤ By j := fun j => tsum_nonneg fun _ => sq_nonneg _
  have hsum : 0 ≤ ∑ j, (Bx j + By j) := Finset.sum_nonneg fun j _ => add_nonneg (hBx0 j) (hBy0 j)
  have hle : ∀ j, Bx j + By j ≤ ∑ j, (Bx j + By j) := fun j =>
    Finset.single_le_sum (f := fun j => Bx j + By j)
      (fun j _ => add_nonneg (hBx0 j) (hBy0 j)) (Finset.mem_univ j)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hsum), fun j => ?_, fun j => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (le_add_of_nonneg_left hA0)
    exact (le_add_of_nonneg_right (hBy0 j)).trans (hle j)
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (le_add_of_nonneg_left hA0)
    exact (le_add_of_nonneg_left (hBx0 j)).trans (hle j)

/-- Multiplication of a function of a pair by the field taken at a point `Y` which the shifts `t`
move by one unit step. -/
private lemma norms_pair_mult {N : ℕ} [NeZero N] {δ c : ℝ} {X : Site N → ℝ} (hδ : 0 < δ)
    (hN : 1 ≤ N * δ) (hX : GoodField c X) (w : Site N → Plane → ℂ)
    (hw : ∀ x, Summable fun n => (wgt δ n * ‖w x n‖) ^ 2)
    (Y : Site N × Plane → Site N) (t : Fin 2 → Site N × Plane)
    (hY : ∀ j p, Y (p + t j) = Y p + toSite (fwd j))
    (hbound : ∀ (s : ℤ) (v : Site N → Plane → ℂ) (G : Site N × Plane → ℂ),
      (∀ x n, G (x, n) = ((wgt δ n ^ s : ℝ) : ℂ) * v x n) → (Summable fun p => ‖G p‖ ^ 2) →
      ∀ j, (1 / (2 * (N : ℝ))) ^ 2 * ∑' p, ‖G (p + t j) - G p‖ ^ 2 ≤ pairH1Sq δ s v) :
    PairDualLe δ 1 (fun x n => ((N * X (Y (x, n)) : ℝ) : ℂ) * w x n)
      (9 * c * (N * δ) * Real.sqrt (pairH1Sq δ 1 w)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : 0 ≤ c := (abs_nonneg _).trans (hX.1 0)
  obtain ⟨-, a, Z₁, Z₂, ha, hZ, hdec⟩ := hX
  refine ⟨by positivity, fun f hf => ?_⟩
  set G : Site N × Plane → ℂ := fun p => ((wgt δ p.2 ^ (1 : ℤ) : ℝ) : ℂ) * w p.1 p.2 with hG
  set F : Site N × Plane → ℂ := fun p => ((wgt δ p.2 ^ (-1 : ℤ) : ℝ) : ℂ) * f p.1 p.2 with hF
  have hFfin : F.support.Finite := by
    refine (Set.finite_iUnion fun x => (hf x).image (Prod.mk x)).subset ?_
    rintro ⟨x, n⟩ h
    refine Set.mem_iUnion.2 ⟨x, n, fun h0 => h ?_, rfl⟩
    simp only [hF, h0, mul_zero]
  have sG : Summable fun p => ‖G p‖ ^ 2 := by
    rw [summable_prod_of_nonneg fun p => sq_nonneg _]
    refine ⟨fun x => (hw x).congr fun n => ?_, Summable.of_finite⟩
    simp only [hG]
    rw [norms_norm_wgt, zpow_one]
  have sF : Summable fun p => ‖F p‖ ^ 2 := norms_sq_summable hFfin
  have bG := norms_pair_bounds δ 1 w G (fun _ _ => rfl) sG
  have bF := norms_pair_bounds δ (-1) f F (fun _ _ => rfl) sF
  set sw := Real.sqrt (pairH1Sq δ 1 w) with hsw
  set sf := Real.sqrt (pairH1Sq δ (-1) f) with hsf
  have hsw0 : 0 ≤ sw := Real.sqrt_nonneg _
  have hsf0 : 0 ≤ sf := Real.sqrt_nonneg _
  have hk : 0 < δ / N := div_pos hδ hN0
  have hk' : 0 < 1 / (2 * (N : ℝ)) := by positivity
  have gA : Real.sqrt (∑' p, ‖G p‖ ^ 2) ≤ sw / (δ / N) := norms_sqrt_le hk bG.1
  have fA : Real.sqrt (∑' p, ‖F p‖ ^ 2) ≤ sf / (δ / N) := norms_sqrt_le hk bF.1
  have gD : ∀ j, Real.sqrt (∑' p, ‖G (p + t j) - G p‖ ^ 2) ≤ sw / (1 / (2 * (N : ℝ))) :=
    fun j => norms_sqrt_le hk' (hbound 1 w G (fun _ _ => rfl) sG j)
  have fD : ∀ j, Real.sqrt (∑' p, ‖F (p + t j) - F p‖ ^ 2) ≤ sf / (1 / (2 * (N : ℝ))) :=
    fun j => norms_sqrt_le hk' (hbound (-1) f F (fun _ _ => rfl) sF j)
  set Z : Fin 2 → Site N × Plane → ℝ := fun j p => (![Z₁, Z₂] j) (Y p) with hZdef
  have hZc : ∀ j p, |Z j p| ≤ c := by
    intro j p
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (hZ (Y p)).1
    · exact (hZ (Y p)).2
  have h0 : (toSite (fwd 0) : Site N) = (1, 0) := by simp [toSite, fwd]
  have h1 : (toSite (fwd 1) : Site N) = (0, 1) := by simp [toSite, fwd]
  have hV : ∀ p, X (Y p) = a / N + ∑ j, (Z j (Equiv.addRight (t j) p) - Z j p) := by
    intro p
    have h := hdec (Y p)
    simp only [Fin.sum_univ_two, hZdef, Equiv.coe_addRight, hY, h0, h1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_add' _ _ _ hN0.ne', eq_div_iff hN0.ne']
    linear_combination h
  have hparts := norms_parts (fun j => Equiv.addRight (t j)) G F Z (fun p => X (Y p)) (a / N) c
    hc sG hFfin hZc hV
  simp only [Equiv.coe_addRight] at hparts
  have hpair : ∑ x, ∑' n, star (((N * X (Y (x, n)) : ℝ) : ℂ) * w x n) * f x n =
      (N : ℂ) * ∑' p, (X (Y p) : ℂ) * (star (G p) * F p) := by
    have hfin : (fun p : Site N × Plane =>
        star (((N * X (Y p) : ℝ) : ℂ) * w p.1 p.2) * f p.1 p.2).support.Finite := by
      refine hFfin.subset fun p hp h => hp ?_
      have : f p.1 p.2 = 0 := by
        have hw0 : ((wgt δ p.2 ^ (-1 : ℤ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (zpow_ne_zero _ (norms_wgt_pos _ _).ne')
        exact (mul_eq_zero.1 h).resolve_left hw0
      simp [this]
    rw [norms_sum_tsum (h := fun p : Site N × Plane =>
        star (((N * X (Y p) : ℝ) : ℂ) * w p.1 p.2) * f p.1 p.2)
      (summable_of_hasFiniteSupport hfin), ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hw0 : (wgt δ p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norms_wgt_pos _ _).ne'
    simp only [hG, hF, zpow_one, zpow_neg_one, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_natCast, star_mul', Complex.star_def, Complex.conj_ofReal, map_natCast]
    field_simp
  have haN : |a / N| ≤ c / N := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right ha hN0.le
  have hbig : ‖∑' p, (X (Y p) : ℂ) * (star (G p) * F p)‖ ≤
      c / N * (sw / (δ / N) * (sf / (δ / N))) +
        c * ∑ _j : Fin 2, (sw / (δ / N) * (sf / (1 / (2 * (N : ℝ)))) +
          sw / (1 / (2 * (N : ℝ))) * (sf / (δ / N))) := by
    refine hparts.trans (add_le_add ?_ ?_)
    · exact mul_le_mul haN (mul_le_mul gA fA (Real.sqrt_nonneg _) (div_nonneg hsw0 hk.le))
        (by positivity) (div_nonneg hc hN0.le)
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_) hc
      · exact mul_le_mul gA (fD j) (Real.sqrt_nonneg _) (div_nonneg hsw0 hk.le)
      · exact mul_le_mul (gD j) fA (Real.sqrt_nonneg _) (div_nonneg hsw0 hk'.le)
  rw [hpair, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg hk.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbig hN0.le)
    (sq_nonneg _)).trans ?_
  have e : (δ / N) ^ 2 * (N * (c / N * (sw / (δ / N) * (sf / (δ / N))) +
        c * ∑ _j : Fin 2, (sw / (δ / N) * (sf / (1 / (2 * (N : ℝ)))) +
          sw / (1 / (2 * (N : ℝ))) * (sf / (δ / N))))) = c * sw * sf * (1 + 8 * (N * δ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (show 1 + 8 * (N * δ) ≤ 9 * (N * δ) by linarith)
    (mul_nonneg (mul_nonneg hc hsw0) hsf0)
  refine this.trans (le_of_eq ?_)
  ring

/-- Multiplication by `ξ(x)` or by `ξ(y)` costs `K = 2 N δ` from the first norm to its dual,
§26.2 [sub:lattice-2]. -/
theorem field_pair_dual : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ c : ℝ) (X : Site N → ℝ),
    0 < δ → δ ≤ 1 → 1 ≤ N * δ → GoodField c X →
    ∀ w : Site N → Plane → ℂ, (∀ x, Summable fun n => (wgt δ n * ‖w x n‖) ^ 2) →
    PairDualLe δ 1 (fun x n => ((N * X x : ℝ) : ℂ) * w x n)
      (C * c * (N * δ) * Real.sqrt (pairH1Sq δ 1 w)) ∧
    PairDualLe δ 1 (fun x n => ((N * X (x - toSite n) : ℝ) : ℂ) * w x n)
      (C * c * (N * δ) * Real.sqrt (pairH1Sq δ 1 w)) := by
  refine ⟨9, by norm_num, ?_⟩
  intro N _ δ c X hδ _ hN hX w hw
  constructor
  · refine norms_pair_mult hδ hN hX w hw (fun p => p.1) (fun j => (toSite (fwd j), fwd j))
      (fun _ _ => rfl) fun s v G hG hs j => ?_
    exact (norms_pair_bounds δ s v G hG hs).2.1 j
  · refine norms_pair_mult hδ hN hX w hw (fun p => p.1 - toSite p.2) (fun j => (0, -fwd j))
      (fun j p => ?_) fun s v G hG hs j => ?_
    · change p.1 + 0 - toSite (p.2 + -fwd j) = p.1 - toSite p.2 + toSite (fwd j)
      rw [add_zero, ← sub_eq_add_neg, norms_toSite_sub]
      abel
    · exact (norms_pair_bounds δ s v G hG hs).2.2 j

/-- Multiplication by `ξ(2b/K)` in the norms of the profile, §26.2 [sub:lattice-2]. -/
theorem field_profile_dual : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ c : ℝ) (X : Site N → ℝ),
    0 < δ → δ ≤ 1 → 1 ≤ N * δ → GoodField c X → ∀ a : Plane → ℂ, a.support.Finite →
    DualLe δ 1 0 (fun n => ((N * X (toSite n) : ℝ) : ℂ) * a n)
      (C * c * (N * δ) * Real.sqrt (h1Sq δ 1 0 a)) := by
  refine ⟨5, by norm_num, ?_⟩
  intro N _ δ c X hδ _ hN hX w hw
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : 0 ≤ c := (abs_nonneg _).trans (hX.1 0)
  obtain ⟨-, a, Z₁, Z₂, ha, hZ, hdec⟩ := hX
  refine ⟨by positivity, fun f hf => ?_⟩
  set G : Plane → ℂ := fun n => ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * w n with hG
  set F : Plane → ℂ := fun n => ((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * f n with hF
  have hGfin : G.support.Finite := hw.subset fun n hn h => hn (by simp [hG, h])
  have hFfin : F.support.Finite := hf.subset fun n hn h => hn (by simp [hF, h])
  have bG := norms_h1 δ 1 w G (fun _ => rfl) hw
  have bF := norms_h1 δ (-1) f F (fun _ => rfl) hf
  set sw := Real.sqrt (h1Sq δ 1 0 w) with hsw
  set sf := Real.sqrt (h1Sq δ (-1) 0 f) with hsf
  have hsw0 : 0 ≤ sw := Real.sqrt_nonneg _
  have hsf0 : 0 ≤ sf := Real.sqrt_nonneg _
  have bounds : ∀ (s : ℤ) (v V : Plane → ℂ), h1Sq δ s 0 v =
        δ ^ 2 * (∑' n, ‖V n‖ ^ 2) + ∑ j, ∑' n, ‖V (n + fwd j) - V n‖ ^ 2 →
      Real.sqrt (∑' n, ‖V n‖ ^ 2) ≤ Real.sqrt (h1Sq δ s 0 v) / δ ∧
        ∀ j, Real.sqrt (∑' n, ‖V (n + fwd j) - V n‖ ^ 2) ≤ Real.sqrt (h1Sq δ s 0 v) := by
    intro s v V h
    have h0 : 0 ≤ δ ^ 2 * ∑' n, ‖V n‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
    have h1 : ∀ j : Fin 2, 0 ≤ ∑' n, ‖V (n + fwd j) - V n‖ ^ 2 :=
      fun j => tsum_nonneg fun _ => sq_nonneg _
    refine ⟨norms_sqrt_le hδ ?_, fun j => Real.sqrt_le_sqrt ?_⟩
    · rw [h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => h1 j)
    · rw [h]
      refine le_trans ?_ (le_add_of_nonneg_left h0)
      exact Finset.single_le_sum (f := fun j => ∑' n, ‖V (n + fwd j) - V n‖ ^ 2)
        (fun j _ => h1 j) (Finset.mem_univ j)
  obtain ⟨gA, gD⟩ := bounds 1 w G bG
  obtain ⟨fA, fD⟩ := bounds (-1) f F bF
  set Z : Fin 2 → Plane → ℝ := fun j n => (![Z₁, Z₂] j) (toSite n) with hZdef
  have hZc : ∀ j n, |Z j n| ≤ c := by
    intro j n
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (hZ (toSite n)).1
    · exact (hZ (toSite n)).2
  have h0 : (toSite (fwd 0) : Site N) = (1, 0) := by simp [toSite, fwd]
  have h1 : (toSite (fwd 1) : Site N) = (0, 1) := by simp [toSite, fwd]
  have hV : ∀ n, X (toSite n) = a / N + ∑ j, (Z j (Equiv.addRight (fwd j) n) - Z j n) := by
    intro n
    have h := hdec (toSite n)
    simp only [Fin.sum_univ_two, hZdef, Equiv.coe_addRight, norms_toSite_add, h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [div_add' _ _ _ hN0.ne', eq_div_iff hN0.ne']
    linear_combination h
  have hparts := norms_parts (fun j => Equiv.addRight (fwd j)) G F Z (fun n => X (toSite n))
    (a / N) c hc (norms_sq_summable hGfin) hFfin hZc hV
  simp only [Equiv.coe_addRight] at hparts
  have hpair : ∑' n, star (((N * X (toSite n) : ℝ) : ℂ) * w n) * f n =
      (N : ℂ) * ∑' n, (X (toSite n) : ℂ) * (star (G n) * F n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hw0 : (wgt δ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norms_wgt_pos _ _).ne'
    simp only [hG, hF, zpow_one, zpow_neg_one, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_natCast, star_mul', Complex.star_def, Complex.conj_ofReal, map_natCast]
    field_simp
  have haN : |a / N| ≤ c / N := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right ha hN0.le
  have hbig : ‖∑' n, (X (toSite n) : ℂ) * (star (G n) * F n)‖ ≤
      c / N * (sw / δ * (sf / δ)) + c * ∑ _j : Fin 2, (sw / δ * sf + sw * (sf / δ)) := by
    refine hparts.trans (add_le_add ?_ ?_)
    · exact mul_le_mul haN (mul_le_mul gA fA (Real.sqrt_nonneg _) (div_nonneg hsw0 hδ.le))
        (by positivity) (div_nonneg hc hN0.le)
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => add_le_add ?_ ?_) hc
      · exact mul_le_mul gA (fD j) (Real.sqrt_nonneg _) (div_nonneg hsw0 hδ.le)
      · exact mul_le_mul (gD j) fA (Real.sqrt_nonneg _) hsw0
  rw [hpair, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg hδ.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbig hN0.le)
    (sq_nonneg _)).trans ?_
  have e : δ ^ 2 * (N * (c / N * (sw / δ * (sf / δ)) +
        c * ∑ _j : Fin 2, (sw / δ * sf + sw * (sf / δ)))) = c * sw * sf * (1 + 4 * (N * δ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (show 1 + 4 * (N * δ) ≤ 5 * (N * δ) by linarith)
    (mul_nonneg (mul_nonneg hc hsw0) hsf0)
  refine this.trans (le_of_eq ?_)
  ring

end AndersonEdge.Chart
