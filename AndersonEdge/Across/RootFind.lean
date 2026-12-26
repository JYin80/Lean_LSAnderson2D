module

public import AndersonEdge.Across.Cutoff
public import AndersonEdge.Across.Root
public import AndersonEdge.Across.Host

/-!
# A root of the interior matrix for every exterior

§68.3 [ss:lower:3]: the square of scaled side `n_* = e^{.75 c u_*}` about the origin, and
(68.5) [disp:lower:4] from the vector of (68.3) [disp:lower:2] by the cutoff lemma
(68.4) [disp:lower:3].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Norms and the inverse on a set of sites -/

section Algebra

variable {n : Type*}

/-- The norm on a set is nonnegative. -/
private theorem rootFind_nonneg (u : n → ℂ) (X : Finset n) : 0 ≤ vecOn u X :=
  Real.sqrt_nonneg _

/-- The square of the norm on a set. -/
private theorem rootFind_sq (u : n → ℂ) (X : Finset n) : vecOn u X ^ 2 = ∑ x ∈ X, ‖u x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The norm on a set is at most that of a vector which is larger there, on a larger set. -/
private theorem rootFind_mono {u w : n → ℂ} {X Y : Finset n} (hXY : X ⊆ Y)
    (h : ∀ x ∈ X, ‖u x‖ ≤ ‖w x‖) : vecOn u X ≤ vecOn w Y := by
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hXY fun _ _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

/-- Cauchy-Schwarz for the pairing with a cutoff `χ` at most one, the first term of the identity
after (68.5) [disp:lower:4]. -/
private theorem rootFind_cs [Fintype n] {χ : n → ℝ} (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (g h : n → ℂ) :
    ‖∑ x, star (g x) * ((χ x : ℂ) * h x)‖ ≤ vecOn g Finset.univ * vecOn h Finset.univ := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun x _ => ?_)
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖g x‖) fun x => ‖h x‖))
  rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ x).1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2) (norm_nonneg _)

/-- If a matrix is bounded below by `ε` on the unit vectors of `D`, its compression to `D` has an
inverse of norm at most `1 / ε`, §68.3 [ss:lower:3]. -/
private theorem rootFind_solve [Fintype n] {S : Matrix n n ℂ} {D : Finset n} {ε : ℝ}
    (hε : 0 < ε) (h : ∀ w : n → ℂ, (∀ x ∉ D, w x = 0) → ∑ x, ‖w x‖ ^ 2 = 1 →
      ε ^ 2 < ∑ x ∈ D, ‖(S *ᵥ w) x‖ ^ 2) (b : n → ℂ) :
    ∃ g : n → ℂ, (∀ x ∉ D, g x = 0) ∧ (∀ x ∈ D, (S *ᵥ g) x = b x) ∧
      ε * vecOn g Finset.univ ≤ vecOn b D := by
  classical
  have low : ∀ w : n → ℂ, (∀ x ∉ D, w x = 0) →
      ε * vecOn w Finset.univ ≤ vecOn (S *ᵥ w) D := by
    intro w hw
    rcases (rootFind_nonneg w Finset.univ).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact rootFind_nonneg _ _
    set N := vecOn w Finset.univ with hN
    have hn : ‖((N : ℂ))⁻¹‖ ^ 2 = (N ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, inv_pow]
    have h1 := h (((N : ℂ))⁻¹ • w) (fun x hx => by rw [Pi.smul_apply, hw x hx, smul_zero]) (by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hn]
      rw [← Finset.mul_sum, ← rootFind_sq, ← hN]
      exact inv_mul_cancel₀ (by positivity))
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, hn] at h1
    rw [← Finset.mul_sum, ← rootFind_sq, inv_mul_eq_div, lt_div_iff₀ (by positivity),
      ← mul_pow] at h1
    exact (lt_of_pow_lt_pow_left₀ 2 (rootFind_nonneg _ _) h1).le
  set e : (D → ℂ) → n → ℂ := fun u x => if hx : x ∈ D then u ⟨x, hx⟩ else 0 with he
  have he0 : ∀ u, ∀ x ∉ D, e u x = 0 := fun u x hx => by simp only [he, dite_eq_right hx]
  have he1 : ∀ u (x : D), e u x = u x := fun u x => by simp only [he, dite_eq_left x.property]
  set M : Matrix D D ℂ := S.submatrix (fun x : D => (x : n)) fun x : D => (x : n) with hM
  have hact : ∀ u (x : D), (M *ᵥ u) x = (S *ᵥ e u) x := by
    intro u x
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ D) fun y _ hy => by rw [he0 u y hy, mul_zero],
      ← Finset.sum_coe_sort D]
    exact Finset.sum_congr rfl fun y _ => by rw [he1]
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := low (e u) (he0 u)
    have h2 : vecOn (S *ᵥ e u) D = 0 := by
      rw [vecOn, Finset.sum_eq_zero fun x hx => ?_, Real.sqrt_zero]
      have h3 : (M *ᵥ u) ⟨x, hx⟩ = 0 := congrFun hu ⟨x, hx⟩
      rw [← hact u ⟨x, hx⟩, h3, norm_zero, zero_pow two_ne_zero]
    have h4 : vecOn (e u) Finset.univ = 0 := by
      have h5 := rootFind_nonneg (e u) Finset.univ
      rw [h2] at h1
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 hε) h5
    have h6 := rootFind_sq (e u) Finset.univ
    rw [h4, zero_pow two_ne_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ => sq_nonneg _] at h6
    funext x
    have h7 := h6 x (Finset.mem_univ _)
    rw [he1] at h7
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj fun x : D => b x
  have hb : ∀ x ∈ D, (S *ᵥ e u) x = b x := fun x hx =>
    (hact u ⟨x, hx⟩).symm.trans (congrFun hu ⟨x, hx⟩)
  exact ⟨e u, he0 u, hb, (low (e u) (he0 u)).trans
    (rootFind_mono subset_rfl fun x hx => by rw [hb x hx])⟩

/-- The identity after (68.5) [disp:lower:4]: `‖χf‖² = ⟨g, χ K f⟩ + ⟨g, [S, χ] f⟩` for `S g = χ f`
on `D`, where `χ` is supported in `D` and in the rows that `S` and `K` share. -/
private theorem rootFind_identity [Fintype n] {S K : Matrix n n ℂ} (hS : S.IsHermitian)
    {D : Finset n} {χ : n → ℝ} (hD : ∀ x ∉ D, χ x = 0) (hK : ∀ x, χ x ≠ 0 → ∀ y, S x y = K x y)
    {f g : n → ℂ} (hg : ∀ x ∈ D, (S *ᵥ g) x = (χ x : ℂ) * f x) :
    ((vecOn (fun x => (χ x : ℂ) * f x) Finset.univ ^ 2 : ℝ) : ℂ) =
      (∑ x, star (g x) * ((χ x : ℂ) * (K *ᵥ f) x)) +
        (∑ x, star (g x) * (cutComm S χ *ᵥ f) x) := by
  set u : n → ℂ := fun x => (χ x : ℂ) * f x with hu
  have h1 : ((vecOn u Finset.univ ^ 2 : ℝ) : ℂ) = ∑ x, star ((S *ᵥ g) x) * u x := by
    rw [rootFind_sq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ D
    · rw [hg x hx, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · have h0 : u x = 0 := by simp only [hu, hD x hx, Complex.ofReal_zero, zero_mul]
      rw [h0, mul_zero, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
  have h2 : ∑ x, star ((S *ᵥ g) x) * u x = ∑ x, star (g x) * (S *ᵥ u) x := by
    have h3 : star (S *ᵥ g) ⬝ᵥ u = star g ⬝ᵥ S *ᵥ u := by
      rw [Matrix.star_mulVec, hS.eq, Matrix.dotProduct_mulVec]
    exact h3
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  congr 1
  have h4 : (χ x : ℂ) * (K *ᵥ f) x = (χ x : ℂ) * (S *ᵥ f) x := by
    by_cases hx : χ x = 0
    · rw [hx, Complex.ofReal_zero, zero_mul, zero_mul]
    · simp only [Matrix.mulVec, dotProduct, hK x hx]
  rw [h4]
  simp only [Matrix.mulVec, dotProduct, cutComm, Matrix.of_apply, hu, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

end Algebra

/-! ### The cutoff on the square -/

section Cut

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The max distance of the torus is symmetric. -/
private theorem rootFind_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the max distance of the torus. -/
private theorem rootFind_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A step of the hopping has length at most one in the max distance. -/
private theorem rootFind_hop {x y : Site l} (h : hopping l x y ≠ 0) : torusDist y x ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hp : ∀ a : ZMod l, cyclicDist (a + 1) a ≤ 1 := fun a =>
    (min_le_left _ _).trans (by rwa [add_sub_cancel_left])
  have hm : ∀ a : ZMod l, cyclicDist (a - 1) a ≤ 1 := fun a =>
    (min_le_right _ _).trans (by rwa [sub_sub_cancel])
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hy : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  rcases hy with rfl | rfl | rfl | rfl <;> refine max_le ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
      hp, hm, h0]

omit [NeZero l] in
/-- The cutoff of §68.3 [ss:lower:3] is one up to the distance `R` and zero from `R + w` on. -/
private theorem rootFind_cut (R : ℕ) {w : ℕ} (hw : 0 < w) (x : Site l) :
    (torusDist x 0 ≤ R → radCut 0 R w x = 1) ∧ (R + w ≤ torusDist x 0 → radCut 0 R w x = 0) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  constructor
  · intro h
    have h' : (torusDist x 0 : ℝ) ≤ R := by exact_mod_cast h
    rw [radCut, min_eq_left ((one_le_div hw').2 (by linarith)), max_eq_right zero_le_one]
  · intro h
    have h' : (R : ℝ) + w ≤ torusDist x 0 := by exact_mod_cast h
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw'.le))

/-- An edge along which the cutoff of §68.3 [ss:lower:3] changes has its ends at distance between
`R` and `R + w`. -/
private theorem rootFind_edge {R w : ℕ} (hw : 0 < w) {x y : Site l} (h : hopping l x y ≠ 0)
    (hxy : radCut 0 R w x ≠ radCut 0 R w y) : R ≤ torusDist x 0 ∧ torusDist x 0 ≤ R + w := by
  have h1 := rootFind_hop h
  have h2 := rootFind_tri x y 0
  have h3 := rootFind_tri y x 0
  rw [rootFind_symm x y] at h2
  constructor <;> by_contra hc <;> refine hxy ?_
  · rw [(rootFind_cut R hw x).1 (by omega), (rootFind_cut R hw y).1 (by omega)]
  · rw [(rootFind_cut R hw x).2 (by omega), (rootFind_cut R hw y).2 (by omega)]

end Cut

/-- **(68.5) [disp:lower:4], the deterministic step**: a vector of (68.3) [disp:lower:2] with small
residual `ε₁` and small mass `ε₂` beyond a third of the square, together with the lower form bound
on unit patches, gives a near root for every boundary correction. The cutoff has slope of order
`1/(lam ρ)`. -/
theorem nearRoot_of_null : ∃ C : ℝ, 0 < C ∧ ∀ lam v ε₁ ε₂ ε W : ℝ, 0 < lam → 20 * lam ≤ 1 →
    1 ≤ W → 0 ≤ ε₁ → 0 ≤ ε₂ → 0 < ε → ∀ (l : ℕ) [NeZero l] (ρ : ℕ), 60 ≤ lam * ρ →
    2 * ρ + 2 ≤ l → ∀ V : Site l → ℝ, NearNull lam v ε₁ ε₂ (lam * ρ / 3) V 0 →
    WeightGood lam v W V →
    ε₂ ^ 2 + ε₁ / ε + C * W / (lam * ρ) * (ε₁ + ε₂) * (1 + 1 / ε) < 1 →
      NearRoot 1 lam v ε ρ V := by
  obtain ⟨C, hC, hcut⟩ := cutoff_comm_corrected
  refine ⟨4 * C, by positivity, ?_⟩
  intro lam v ε₁ ε₂ ε W hlam hlam' hW hε₁ hε₂ hε l _ ρ hρ hl V hnull hgood hsmall B hB hBρ
  obtain ⟨f, hf1, hKf, hft⟩ := hnull
  by_contra hno
  have hno' : ∀ w : Site l → ℂ, (∀ x ∉ tball 0 ρ, w x = 0) → ∑ x, ‖w x‖ ^ 2 = 1 →
      ε ^ 2 < ∑ x ∈ tball 0 ρ, ‖((scaledK 1 lam v V + B) *ᵥ w) x‖ ^ 2 := fun w h1 h2 =>
    lt_of_not_ge fun h3 => hno ⟨w, h1, h2, h3⟩
  set K : Matrix (Site l) (Site l) ℂ := scaledK 1 lam v V with hK
  set S : Matrix (Site l) (Site l) ℂ := K + B with hS
  have hSH : S.IsHermitian := (torusK_isHermitian _ _ _ _ _).add hB
  -- the sizes of the patches and of the cutoff
  set m : ℕ := ⌈1 / lam⌉₊ with hm
  have hm1 : (m : ℝ) < 1 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 / lam * 60 ≤ ρ := by
    rw [one_div, inv_mul_le_iff₀ hlam]
    exact hρ
  have hinv' : 20 ≤ 1 / lam := (le_div_iff₀ hlam).2 hlam'
  have hmρ : 60 * m ≤ ρ + 60 := by
    have : (60 : ℝ) * m ≤ ρ + 60 := by linarith
    exact_mod_cast this
  have hρ1 : 1200 ≤ ρ := by
    have : (1200 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  have hm20 : m ≤ ⌊20 / lam⌋₊ := by
    refine Nat.le_floor ?_
    have e : 20 / lam = 20 * (1 / lam) := by ring
    rw [e]
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = (ρ + 2) / 3 + m := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ρ / 3 := ⟨_, rfl⟩
  have hw0 : 0 < w := by omega
  set χ : Site l → ℝ := radCut 0 R w with hχ
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ0 : ∀ x : Site l, ρ ≤ torusDist x 0 → χ x = 0 := fun x hx =>
    (rootFind_cut R hw0 x).2 (by omega)
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hslope : ∀ x y : Site l, hopping l x y ≠ 0 →
      |χ x - χ y| ≤ 4 / (lam * ρ) * lam := by
    intro x y hxy
    refine (((radCut_isCut (L := w) (w := w) (Λ := 1) hw0 (by rw [one_mul]) (0 : Site l)
      R).1).2 x y hxy).trans ?_
    have e : 4 / (lam * ρ) * lam = 4 / ρ := by
      field_simp
    have h4 : (ρ : ℝ) ≤ 4 * w := by exact_mod_cast (show ρ ≤ 4 * w by omega)
    rw [e, div_le_div_iff₀ (by exact_mod_cast hw0) hρ0]
    linarith
  -- the sites that carry the patches
  set P : Finset (Site l) := (tball 0 (ρ - 1)).filter
    fun x => lam * ρ / 3 ≤ lam * torusDist x 0 with hP
  have hP1 : ∀ x ∈ P, torusDist x 0 ≤ ρ - 1 := fun x hx =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
  have hPD : P ⊆ tball 0 ρ := fun x hx =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hP1 x hx).trans (Nat.sub_le _ _)⟩
  have hrow : ∀ x, torusDist x 0 ≠ ρ → ∀ y, S x y = K x y := by
    intro x hx y
    have : B x y = 0 := by
      by_contra h
      exact hx (hBρ x y h).1
    rw [hS, Matrix.add_apply, this, add_zero]
  have hrowP : ∀ x ∈ P, ∀ y, S x y = K x y := fun x hx =>
    hrow x (by have := hP1 x hx; omega)
  -- the vector `g`
  set u : Site l → ℂ := fun x => (χ x : ℂ) * f x with hu
  obtain ⟨g, -, hg, hgn⟩ := rootFind_solve hε hno' u
  have hD0 : ∀ x ∉ tball (0 : Site l) ρ, χ x = 0 := fun x hx =>
    hχ0 x (not_le.1 fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).le
  have hid := rootFind_identity hSH hD0
    (fun x hx => hrow x fun h => hx (hχ0 x h.ge)) hg
  have hcomm := hcut 1 lam 1 (4 / (lam * ρ)) W (shiftedEdge lam - lam ^ 2 * v) (Or.inl rfl) hlam
    hlam' le_rfl (by positivity) hW l (by omega) V χ P S hslope
    (fun x y hxy hne => by
      obtain ⟨h1, h2⟩ := rootFind_edge hw0 hxy hne
      refine ⟨fun z hz => ?_, (hgood x).mono le_rfl fun z hz => ?_⟩
      · have h3 : torusDist z x ≤ m := (Finset.mem_filter.1 hz).2
        have h4 := rootFind_tri z x 0
        have h5 := rootFind_tri x z 0
        rw [rootFind_symm x z] at h5
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, ?_⟩
        have h6 : (ρ : ℝ) ≤ 3 * torusDist z 0 := by
          exact_mod_cast (show ρ ≤ 3 * torusDist z 0 by omega)
        rw [div_le_iff₀ (by norm_num), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hlam.le
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2.trans hm20⟩)
    hrowP
    (fun x y hxy => by
      have h1 : B x y ≠ 0 := by
        intro h
        exact hxy (by rw [hS, Matrix.add_apply, h, add_zero])
      rw [hχ0 x (hBρ x y h1).1.ge, hχ0 y (hBρ x y h1).2.ge]) f g
  -- the norms in the bound
  set N := vecOn u Finset.univ with hN
  have hN0 : 0 ≤ N := rootFind_nonneg _ _
  have hu1 : ∀ x, ‖u x‖ ≤ ‖f x‖ := fun x => by
    simp only [hu]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
  have hN1 : N ≤ 1 := by
    refine (rootFind_mono subset_rfl fun x _ => hu1 x).trans_eq ?_
    rw [vecOn, hf1, Real.sqrt_one]
  have hgN : vecOn g Finset.univ ≤ N / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact hgn.trans (rootFind_mono (Finset.subset_univ _) fun _ _ => le_rfl)
  have b1 : vecOn (K *ᵥ f) Finset.univ ≤ ε₁ := Real.sqrt_le_iff.2 ⟨hε₁, hKf⟩
  have b2 : vecOn g P ≤ N / ε :=
    (rootFind_mono (Finset.subset_univ _) fun _ _ => le_rfl).trans hgN
  have b3 : vecOn (S *ᵥ g) P ≤ N :=
    rootFind_mono (Finset.subset_univ _) fun x hx => by rw [hg x (hPD hx)]
  have b4 : vecOn f P ≤ ε₂ := by
    refine Real.sqrt_le_iff.2 ⟨hε₂, le_trans ?_ hft⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
  have b5 : vecOn (S *ᵥ f) P ≤ ε₁ := by
    refine (rootFind_mono (Finset.subset_univ _) fun x hx => ?_).trans b1
    have : (S *ᵥ f) x = (K *ᵥ f) x :=
      Finset.sum_congr rfl fun y _ => congrArg (· * f y) (hrowP x hx y)
    rw [this]
  -- the upper bound of `‖χ f‖²`
  have up : N ^ 2 ≤ N * (ε₁ / ε + 4 * C * W / (lam * ρ) * (ε₁ + ε₂) * (1 + 1 / ε)) := by
    have h1 : N ^ 2 = ‖((N ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [h1, hid]
    refine (norm_add_le _ _).trans ((add_le_add (rootFind_cs hχ01 _ _) hcomm).trans ?_)
    have h2 : vecOn g Finset.univ * vecOn (K *ᵥ f) Finset.univ ≤ N / ε * ε₁ :=
      mul_le_mul hgN b1 (rootFind_nonneg _ _) (by positivity)
    have h3 : (vecOn g P + vecOn (S *ᵥ g) P) * (vecOn f P + vecOn (S *ᵥ f) P) ≤
        (N / ε + N) * (ε₂ + ε₁) :=
      mul_le_mul (add_le_add b2 b3) (add_le_add b4 b5)
        (add_nonneg (rootFind_nonneg _ _) (rootFind_nonneg _ _)) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ C * (4 / (lam * ρ) / 1) * W by positivity)
    refine (add_le_add h2 ((mul_assoc _ _ _).trans_le h4)).trans_eq ?_
    ring
  -- the lower bound of `‖χ f‖²`
  have down : 1 ≤ ε₂ ^ 2 + N ^ 2 := by
    rw [← hf1, hN, rootFind_sq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Site l => lam * ρ / 3 ≤ lam * torusDist x 0)]
    refine add_le_add hft ((Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _))
    have h1 : lam * (3 * torusDist x 0) < lam * ρ := by
      have := not_le.1 (Finset.mem_filter.1 hx).2
      linarith
    have h2 : 3 * torusDist x 0 < ρ := by exact_mod_cast lt_of_mul_lt_mul_left h1 hlam.le
    have h3 : χ x = 1 := (rootFind_cut R hw0 x).1 (by omega)
    simp only [hu, h3, Complex.ofReal_one, one_mul, le_refl]
  have hX : 0 ≤ ε₁ / ε + 4 * C * W / (lam * ρ) * (ε₁ + ε₂) * (1 + 1 / ε) := by positivity
  have := mul_le_of_le_one_left hX hN1
  linarith

/-- The radius in sites of the common scalar square of the strip, §68.3 [ss:lower:3]: half of the
side `n_* / λ` with `n_* = e^{.75 c u_*}`. -/
def rootRad (lam c us : ℝ) : ℕ := ⌊Real.exp (0.75 * (c * us)) / (2 * lam)⌋₊

/-- The exponents of (68.5) [disp:lower:4], with the constant `C` of the deterministic step: `-.96`
against `-.85` in the first term, `-.75 + .01 - .96 + .85` in the commutator, and the sizes of the
square of the strip. -/
theorem root_scales {C c : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) : ∃ us₀ : ℝ, ∀ us lam v : ℝ,
    us₀ ≤ us → 0 < lam → lam ≤ 1 / 20 → |v - us| ≤ 1 →
      let T := c * v
      let r := lam * rootRad lam c us
      60 ≤ r ∧ 2 * r + 2 * lam ≤ Real.exp (4 * T) ∧ Real.exp (0.75 * T) / 8 ≤ r / 3 ∧
        1 ≤ Real.exp (0.01 * T) ∧
        Real.exp (-(4 * T)) ^ 2 + Real.exp (-(0.96 * T)) / Real.exp (-(0.85 * T)) +
          C * Real.exp (0.01 * T) / r * (Real.exp (-(0.96 * T)) + Real.exp (-(4 * T))) *
            (1 + 1 / Real.exp (-(0.85 * T))) < 1 := by
  refine ⟨max 14 (Real.log (43 * (|C| + 1)) / 0.85) / c + 1, fun us lam v hus hlam hlam' hv => ?_⟩
  intro T r
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hM : max 14 (Real.log (43 * (|C| + 1)) / 0.85) ≤ c * (us - 1) := by
    rw [← div_le_iff₀' hc]
    linarith
  have hT1 : c * (us - 1) ≤ T := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hT2 : T ≤ c * us + c := by
    have : T ≤ c * (us + 1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hT14 : 14 ≤ T := (le_max_left _ _).trans (hM.trans hT1)
  have hus14 : 14 ≤ c * us := by
    have := (le_max_left _ _).trans hM
    linarith
  have hTC : 43 * (|C| + 1) ≤ Real.exp (0.85 * T) := by
    have h1 := (le_max_right _ _).trans (hM.trans hT1)
    rw [div_le_iff₀ (by norm_num)] at h1
    exact (Real.log_le_iff_le_exp (by positivity)).1 (by linarith)
  -- the side `n_*` and the radius
  set A := Real.exp (0.75 * (c * us)) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hA1 : 1024 ≤ A := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ A := Real.exp_le_exp.2 (by linarith)
  have hr1 : r ≤ A / 2 := by
    have h1 : (rootRad lam c us : ℝ) ≤ A / (2 * lam) := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 hlam.le).trans_eq ?_
    field_simp
  have hr2 : A / 2 - lam ≤ r := by
    have h1 : A / (2 * lam) < rootRad lam c us + 1 := Nat.lt_floor_add_one _
    have h2 := mul_le_mul_of_nonneg_left h1.le hlam.le
    have e : lam * (A / (2 * lam)) = A / 2 := by field_simp
    rw [e, mul_add, mul_one] at h2
    linarith
  have hTA : Real.exp (0.75 * T) * 0.925 ≤ A := by
    have h1 : (0.925 : ℝ) ≤ Real.exp (-0.075) := by
      linarith [Real.add_one_le_exp (-0.075 : ℝ)]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hr3 : 3 / 8 * Real.exp (0.75 * T) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  refine ⟨by linarith, ?_, by linarith, Real.one_le_exp (by linarith), ?_⟩
  · have h1 : A ≤ Real.exp (4 * T - 1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (4 * T) = Real.exp (4 * T - 1) * Real.exp 1 := by
      rw [← Real.exp_add, sub_add_cancel]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (4 * T - 1)).le
    linarith
  -- the three terms
  have t1 : Real.exp (-(4 * T)) ^ 2 ≤ 1 / 10 := by
    have h1 : Real.exp (-(4 * T)) * Real.exp (4 * T) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 := Real.add_one_le_exp (4 * T)
    have h3 := Real.exp_pos (-(4 * T))
    have h4 : Real.exp (-(4 * T)) ≤ 1 / 10 := by nlinarith
    nlinarith
  have t2 : Real.exp (-(0.96 * T)) / Real.exp (-(0.85 * T)) ≤ 2 / 5 := by
    rw [← Real.exp_sub]
    have h1 : Real.exp (-(0.96 * T) - -(0.85 * T)) * Real.exp (0.11 * T) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have h2 := Real.add_one_le_exp (0.11 * T)
    have h3 := Real.exp_pos (-(0.96 * T) - -(0.85 * T))
    nlinarith
  have t3 : C * Real.exp (0.01 * T) / r * (Real.exp (-(0.96 * T)) + Real.exp (-(4 * T))) *
      (1 + 1 / Real.exp (-(0.85 * T))) ≤ 1 / 4 := by
    have e1 : 1 / Real.exp (-(0.85 * T)) = Real.exp (0.85 * T) := by
      rw [one_div, ← Real.exp_neg, neg_neg]
    have h1 : 1 ≤ Real.exp (0.85 * T) := Real.one_le_exp (by linarith)
    have h2 : Real.exp (-(4 * T)) ≤ Real.exp (-(0.96 * T)) := Real.exp_le_exp.2 (by linarith)
    have h3 : C * Real.exp (0.01 * T) / r ≤
        |C| * Real.exp (0.01 * T) / (3 / 8 * Real.exp (0.75 * T)) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) hr0.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr3
    have e2 : Real.exp (0.01 * T) * Real.exp (-(0.96 * T)) * Real.exp (0.85 * T) *
        Real.exp (0.85 * T) = Real.exp (0.75 * T) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e1]
    calc _ ≤ |C| * Real.exp (0.01 * T) / (3 / 8 * Real.exp (0.75 * T)) *
          (2 * Real.exp (-(0.96 * T))) * (2 * Real.exp (0.85 * T)) := by
          refine mul_le_mul (mul_le_mul h3 (by linarith) (by positivity) (by positivity))
            (by linarith) (by positivity) (by positivity)
      _ = 32 / 3 * |C| / Real.exp (0.85 * T) := by
          rw [← e2]
          field_simp
          ring
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          linarith [abs_nonneg C]
  linarith

/-- **(68.5) [disp:lower:4] on every torus.** At every `v` of the strip, with probability at least
`e^{-.05T}`, `T = c v`, the square of the strip has a root within `e^{-.85T}` for every
correction. -/
theorem near_root_prob {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 10) : ∃ us₀ : ℝ, ∀ us lam v : ℝ,
    us₀ ≤ us → 0 < lam → lam ≤ 1 / 20 → |v - us| ≤ 1 → ∀ (l' : ℕ) [NeZero l'], HostRow c lam v l' →
    ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], 2 * rootRad lam c us + 2 ≤ l →
      ENNReal.ofReal (Real.exp (-(0.05 * (c * v)))) ≤ noiseLaw l {V |
        NearRoot sg lam v (Real.exp (-(0.85 * (c * v)))) (rootRad lam c us) V} := by
  obtain ⟨C, hC, H⟩ := nearRoot_of_null
  obtain ⟨us₀, h1⟩ := root_scales (C := C) hc hc'
  refine ⟨us₀, fun us lam v hus hlam hlam' hv l' _ hrow sg hsg l _ hl => ?_⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := h1 us lam v hus hlam hlam' hv
  have hl' : 2 * rootRad lam c us + 2 ≤ l' := by
    have h2 : lam * (2 * rootRad lam c us + 2) ≤ lam * l' := by
      linarith [s2.trans hrow.side_ge]
    exact_mod_cast le_of_mul_le_mul_left h2 hlam
  rw [← nearRoot_prob hsg lam v _ hl hl']
  refine hrow.null.trans (measure_mono fun V hV => ?_)
  exact H lam v _ _ _ _ hlam (by linarith) s4 (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _) l' (rootRad lam c us) s1 hl' V
    (hV.1.mono (Real.exp_pos _).le (Real.exp_pos _).le le_rfl le_rfl s3) hV.2 s5

end AndersonEdge
