module

public import AndersonEdge.Readings.Reconstruct

/-!
# Sparse absorbers on a Dirichlet square

The form with additional coefficients `-i` at a sparse set of readings: coercivity, decay, and the
removal of the potential, of the small coefficients and of the height, §49.4 [sub:readings-4].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Readings

open Packet

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The bilinear form `fᵀ (L_h + V - i ε) g + Σ_l z_l (e_lᵀ f)(e_lᵀ g) - i Σ_{l ∈ K} (e_lᵀ f)
(e_lᵀ g)`. -/
def Patch.sparseForm (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (f g : Site N → ℂ) : ℂ :=
  (p.h : ℂ) ^ 2 * (∑ x, f x * (lapC p.h g x + ((V x : ℂ) - (ε : ℂ) * Complex.I) * g x)) +
    ∑ l, (z l - if l ∈ K then Complex.I else 0) * (pairC p.h (p.e l) f * pairC p.h (p.e l) g)

/-- A sparse set of cells for a set `Q` of complete cells: rectangles of scale `b`, each with the
cell of one member of `K`, cover `Q` with bounded overlap. -/
structure Patch.IsSparse (p : Patch N κ) (C b : ℝ) (Q : Finset (Site N)) (K : Finset κ) :
    Prop where
  /-- The rectangles. -/
  tile : ∃ t : κ → Finset (Site N), (∀ l ∈ K, IsBox p.h b C (t l) ∧ p.cell l ⊆ t l) ∧
    (∀ x ∈ Q, ∃ l ∈ K, x ∈ t l) ∧ ∀ x, ∑ l ∈ K, (if x ∈ t l then (1 : ℝ) else 0) ≤ C
  /-- The set consists of complete cells. -/
  cells : ∀ l, p.cell l ⊆ Q ∨ Disjoint (p.cell l) Q

/-- The square of the norm of §49.4 [sub:readings-4]. -/
def Patch.sparseSq (p : Patch N κ) (K : Finset κ) (f : Site N → ℂ) : ℝ :=
  bondOn Set.univ f + ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2

/-- A Dirichlet domain `Q` of scale `R` with a sparse set `K` of spacing `b`. -/
structure Patch.SparseGeo (p : Patch N κ) (C η b R : ℝ) (Q : Finset (Site N)) (K : Finset κ) :
    Prop where
  /-- The patch. -/
  patch : IsPatch C η p
  /-- The scales. -/
  scales : p.ρ ≤ b ∧ b ≤ R ∧ R ≤ 1
  /-- The domain lies in a square of scale `R`. -/
  square : ∃ Q', IsBox p.h R C Q' ∧ Q ⊆ Q'
  /-- The square covers at most half of the torus. -/
  half : 2 * C * R ≤ p.h * N
  /-- The sparse set. -/
  isSparse : p.IsSparse C b Q K

/-- The smallness of the potential and of the coefficients `z` on the domain: `S` bounds the sum of
the moduli of the coefficients, and `c₁` is the smallness. -/
structure Patch.SparseSmall (p : Patch N κ) (Cg c₁ m₀ R S : ℝ) (Q : Finset (Site N))
    (z : κ → ℂ) : Prop where
  /-- The form bounds on the domain. -/
  guard : 1 ≤ m₀ ∧ GuardOK Cg m₀ p.h (Q : Set (Site N)) p.V
  /-- The potential is small on the domain. -/
  small_form : m₀ * R ≤ c₁
  /-- The coefficients are passive. -/
  passive : ∀ l, (z l).im ≤ 0
  /-- The small coefficients. -/
  coeff : ∑ l, ‖z l‖ ≤ S ∧ S * (1 + Real.log (R / p.ρ)) ≤ c₁

/-! ### The scaled distance -/

private lemma absorb_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma absorb_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, absorb_cyc, absorb_cyc]

private lemma absorb_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  simp [sdist, absorb_dist]

omit [NeZero N] in
private lemma absorb_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

omit [NeZero N] in
private lemma absorb_dist_nonneg {h : ℝ} (hh : 0 < h) (x y : Site N) : 0 ≤ sdist h x y :=
  mul_nonneg hh.le (Nat.cast_nonneg _)

private lemma absorb_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [absorb_dist]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

private lemma absorb_unit : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))

private lemma absorb_step {h : ℝ} (hh : 0 < h) {e : Site N} (he : e = (1, 0) ∨ e = (0, 1))
    (x : Site N) : sdist h x (x + e) ≤ h ∧ sdist h x (x - e) ≤ h := by
  have h1 := absorb_unit (N := N)
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have a : torusDist x (x + e) ≤ 1 ∧ torusDist x (x - e) ≤ 1 := by
    rcases he with rfl | rfl <;> constructor <;> simpa [absorb_dist] using by assumption
  have b : ∀ n : ℕ, n ≤ 1 → h * (n : ℝ) ≤ h := fun n hn => by
    have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    nlinarith
  exact ⟨b _ a.1, b _ a.2⟩

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma absorb_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 := key a.1 _ _ _ i1 j1
  have h2 := key a.2 _ _ _ i2 j2
  rw [sdist, torusDist]
  rcases le_total (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)))
    (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N))) with hm | hm
  · rw [max_eq_right hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hh.le).trans u2
  · rw [max_eq_left hm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) hh.le).trans u1

/-- The distance to a set which is not empty. -/
private lemma absorb_distTo (h : ℝ) {Z : Set (Site N)} (hZ : Z.Nonempty) :
    ∃ d : Site N → ℝ, ∀ x, (∀ y ∈ Z, d x ≤ sdist h x y) ∧ ∃ y ∈ Z, d x = sdist h x y := by
  have H : ∀ x, ∃ y ∈ Z, ∀ z ∈ Z, sdist h x y ≤ sdist h x z := fun x =>
    Set.exists_min_image Z (sdist h x) (Set.toFinite Z) hZ
  choose y hy hm using H
  exact ⟨fun x => sdist h x (y x), fun x => ⟨hm x, y x, hy x, rfl⟩⟩

private lemma absorb_distTo_lip {h : ℝ} (hh : 0 < h) {Z : Set (Site N)} {d : Site N → ℝ}
    (hd : ∀ x, (∀ y ∈ Z, d x ≤ sdist h x y) ∧ ∃ y ∈ Z, d x = sdist h x y) (x y : Site N) :
    d x ≤ d y + sdist h x y := by
  obtain ⟨z, hz, e⟩ := (hd y).2
  have := (hd x).1 z hz
  have := absorb_tri hh x y z
  linarith

/-! ### The bond norm of complex functions -/

private lemma absorb_shift {M : Type*} [AddCommMonoid M] (F : Site N → M) (v : Site N) :
    ∑ x, F (x + v) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight v) F

private lemma absorb_bond (f : Site N → ℂ) : bondOn Set.univ f =
    ∑ x, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2) := by
  simp [bondOn]

private lemma absorb_bond_nonneg (f : Site N → ℂ) : 0 ≤ bondOn Set.univ f := by
  rw [absorb_bond]
  exact Finset.sum_nonneg fun _ _ => by positivity

private lemma absorb_mass (h : ℝ) (f : Site N → ℂ) :
    massOn h Set.univ f = h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  simp [massOn]

private lemma absorb_bond_mul (c : ℂ) (f : Site N → ℂ) :
    bondOn Set.univ (fun x => c * f x) = ‖c‖ ^ 2 * bondOn Set.univ f := by
  rw [absorb_bond, absorb_bond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul]
  ring

private lemma absorb_bond_star (f : Site N → ℂ) :
    bondOn Set.univ (fun x => star (f x)) = bondOn Set.univ f := by
  rw [absorb_bond, absorb_bond]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← star_sub, ← star_sub, norm_star, norm_star]

private lemma absorb_bond_parts (f : Site N → ℂ) : bondOn Set.univ f =
    latGrad (fun x => (f x).re) + latGrad fun x => (f x).im := by
  rw [absorb_bond, latGrad, latGrad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-! ### Functions on a rectangle with zero boundary values -/

/-- The Poincaré inequality for functions zero off a rectangle that covers at most half of the torus
in the first direction. -/
private lemma absorb_poincare {h R C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h R C Q)
    (hN : 2 * C * R ≤ h * N) {f : Site N → ℂ} (hf : ∀ x ∉ Q, f x = 0) :
    massOn h Set.univ f ≤ (C * R) ^ 2 * bondOn Set.univ f := by
  obtain ⟨a, m, m₂, rfl, h1, -, -, -, -, u1, -, -⟩ := hQ
  have m2 : 2 * m ≤ N := by
    have : h * ((2 * m : ℕ) : ℝ) ≤ h * N := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_left this hh
  set d : Site N → ℝ := fun x => ‖f (x + (1, 0)) - f x‖ ^ 2 with hd
  have out : ∀ x ∈ latBox a m m₂, f (x + ((m : ZMod N), 0)) = 0 := by
    intro x hx
    refine hf _ fun hx' => ?_
    simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hx'
    obtain ⟨i, ⟨i1, -⟩, rfl⟩ := hx
    obtain ⟨j, ⟨j1, -⟩, e⟩ := hx'
    have e1 := congrArg Prod.fst e
    simp only [Prod.fst_add, add_assoc] at e1
    have e2 : ((j.1 : ℕ) : ZMod N) = ((i.1 + m : ℕ) : ZMod N) := by
      push_cast
      exact add_left_cancel e1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at e2
    omega
  have step : ∀ x, ‖f x‖ ^ 2 ≤ m * ∑ k ∈ Finset.range m, d (x + ((k : ZMod N), 0)) := by
    intro x
    by_cases hx : x ∈ latBox a m m₂
    · have tel := Finset.sum_range_sub (fun k : ℕ => f (x + ((k : ZMod N), 0))) m
      have z0 : x + (((0 : ℕ) : ZMod N), 0) = x := by ext <;> simp
      rw [out x hx, z0, zero_sub] at tel
      have e : ∀ k : ℕ, x + (((k + 1 : ℕ) : ZMod N), 0) = x + ((k : ZMod N), 0) + (1, 0) := by
        intro k
        ext <;> simp [add_assoc]
      have n1 : ‖f x‖ ≤ ∑ k ∈ Finset.range m,
          ‖f (x + ((k : ZMod N), 0) + (1, 0)) - f (x + ((k : ZMod N), 0))‖ := by
        rw [← norm_neg, ← tel]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        rw [e]
      have n2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ)) fun k =>
        ‖f (x + ((k : ZMod N), 0) + (1, 0)) - f (x + ((k : ZMod N), 0))‖
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at n2
      exact (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans n2
    · rw [hf x hx, norm_zero, sq, mul_zero]
      have : 0 ≤ ∑ k ∈ Finset.range m, d (x + ((k : ZMod N), 0)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
  have tot : ∑ x, ‖f x‖ ^ 2 ≤ (m : ℝ) ^ 2 * bondOn Set.univ f := by
    calc _ ≤ ∑ x, m * ∑ k ∈ Finset.range m, d (x + ((k : ZMod N), 0)) :=
          Finset.sum_le_sum fun x _ => step x
      _ = m * ∑ k ∈ Finset.range m, ∑ x, d x := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun k _ => absorb_shift d _)
      _ = (m : ℝ) ^ 2 * ∑ x, d x := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [absorb_bond]
          exact Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (sq_nonneg _)
  have h0 : 0 ≤ h * (m : ℝ) := by positivity
  rw [absorb_mass]
  calc _ ≤ h ^ 2 * ((m : ℝ) ^ 2 * bondOn Set.univ f) := by gcongr
    _ = (h * m) ^ 2 * bondOn Set.univ f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 u1 2) (absorb_bond_nonneg f)

/-! ### The potential -/

private lemma absorb_grad_add (f g : Site N → ℝ) :
    latGrad (fun x => f x + g x) + latGrad (fun x => f x - g x) =
      2 * latGrad f + 2 * latGrad g := by
  simp only [latGrad, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma absorb_polar {h β : ℝ} {V : Site N → ℝ} {S : Set (Site N)}
    (H : ∀ f, SuppIn S f → |latPair h f fun x => V x * f x| ≤ β * latGrad f) {f g : Site N → ℝ}
    (hf : SuppIn S f) (hg : SuppIn S g) :
    |latPair h f fun x => V x * g x| ≤ β / 2 * (latGrad f + latGrad g) := by
  have a := H (fun x => f x + g x) fun x hx => by simp only [hf x hx, hg x hx, add_zero]
  have b := H (fun x => f x - g x) fun x hx => by simp only [hf x hx, hg x hx, sub_zero]
  have e : (latPair h (fun x => f x + g x) fun x => V x * (f x + g x)) -
      (latPair h (fun x => f x - g x) fun x => V x * (f x - g x)) =
      4 * latPair h f fun x => V x * g x := by
    simp only [latPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have c := absorb_grad_add f g
  have d : β * latGrad (fun x => f x + g x) + β * latGrad (fun x => f x - g x) =
      β * (2 * latGrad f + 2 * latGrad g) := by rw [← mul_add, c]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

private lemma absorb_pot {h β : ℝ} {V : Site N → ℝ} {S : Set (Site N)}
    (H : ∀ f, SuppIn S f → |latPair h f fun x => V x * f x| ≤ β * latGrad f) {f g : Site N → ℂ}
    (hf : ∀ x ∉ S, f x = 0) (hg : ∀ x ∉ S, g x = 0) :
    ‖(h : ℂ) ^ 2 * ∑ x, f x * ((V x : ℂ) * g x)‖ ≤
      β * (bondOn Set.univ f + bondOn Set.univ g) := by
  have f1 : SuppIn S fun x => (f x).re := fun x hx => by
    simp only [hf x hx, Complex.zero_re]
  have f2 : SuppIn S fun x => (f x).im := fun x hx => by
    simp only [hf x hx, Complex.zero_im]
  have g1 : SuppIn S fun x => (g x).re := fun x hx => by
    simp only [hg x hx, Complex.zero_re]
  have g2 : SuppIn S fun x => (g x).im := fun x hx => by
    simp only [hg x hx, Complex.zero_im]
  have a1 := abs_le.1 (absorb_polar H f1 g1)
  have a2 := abs_le.1 (absorb_polar H f2 g2)
  have a3 := abs_le.1 (absorb_polar H f1 g2)
  have a4 := abs_le.1 (absorb_polar H f2 g1)
  have e1 : ((h : ℂ) ^ 2 * ∑ x, f x * ((V x : ℂ) * g x)).re =
      (latPair h (fun x => (f x).re) fun x => V x * (g x).re) -
        latPair h (fun x => (f x).im) fun x => V x * (g x).im := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum, latPair, latPair, ← mul_sub,
      ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [Complex.mul_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have e2 : ((h : ℂ) ^ 2 * ∑ x, f x * ((V x : ℂ) * g x)).im =
      (latPair h (fun x => (f x).re) fun x => V x * (g x).im) +
        latPair h (fun x => (f x).im) fun x => V x * (g x).re := by
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.im_sum, latPair, latPair, ← mul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [Complex.mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have n := Complex.norm_le_abs_re_add_abs_im ((h : ℂ) ^ 2 * ∑ x, f x * ((V x : ℂ) * g x))
  have b1 : |((h : ℂ) ^ 2 * ∑ x, f x * ((V x : ℂ) * g x)).re| ≤
      β / 2 * (bondOn Set.univ f + bondOn Set.univ g) := by
    rw [e1, absorb_bond_parts f, absorb_bond_parts g, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have b2 : |((h : ℂ) ^ 2 * ∑ x, f x * ((V x : ℂ) * g x)).im| ≤
      β / 2 * (bondOn Set.univ f + bondOn Set.univ g) := by
    rw [e2, absorb_bond_parts f, absorb_bond_parts g, abs_le]
    constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
  linarith

/-! ### The form as a sum over bonds -/

/-- The sum over bonds of the products of the differences. -/
private lemma absorb_kin {h : ℝ} (hh : h ≠ 0) (f g : Site N → ℂ) :
    (h : ℂ) ^ 2 * ∑ x, f x * lapC h g x = ∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
      (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x)) := by
  have key : ∀ v : Site N, ∑ x, (f (x + v) - f x) * (g (x + v) - g x) =
      ∑ x, f x * (2 * g x - g (x + v) - g (x - v)) := by
    intro v
    have h1 := absorb_shift (fun x => f x * g x) v
    have h2 := absorb_shift (fun x => f x * g (x - v)) v
    simp only [add_sub_cancel_right] at h2
    have e1 : ∀ x, (f (x + v) - f x) * (g (x + v) - g x) =
        f (x + v) * g (x + v) - f (x + v) * g x + (f x * g x - f x * g (x + v)) :=
      fun x => by ring
    have e2 : ∀ x, f x * (2 * g x - g (x + v) - g (x - v)) =
        f x * g x - f x * g (x - v) + (f x * g x - f x * g (x + v)) := fun x => by ring
    simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  rw [Finset.sum_add_distrib, key, key, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lapC]
  field_simp
  ring

private lemma absorb_form (p : Patch N κ) (hh : p.h ≠ 0) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ)
    (K : Finset κ) (f g : Site N → ℂ) : p.sparseForm V z ε K f g =
      ((∑ x, ((f (x + (1, 0)) - f x) * (g (x + (1, 0)) - g x) +
        (f (x + (0, 1)) - f x) * (g (x + (0, 1)) - g x))) -
        Complex.I * ∑ l ∈ K, pairC p.h (p.e l) f * pairC p.h (p.e l) g) -
      (ε : ℂ) * Complex.I * ((p.h : ℂ) ^ 2 * ∑ x, f x * g x) +
      ((p.h : ℂ) ^ 2 * (∑ x, f x * ((V x : ℂ) * g x)) +
        ∑ l, z l * (pairC p.h (p.e l) f * pairC p.h (p.e l) g)) := by
  have e1 : ∑ l, (z l - if l ∈ K then Complex.I else 0) *
      (pairC p.h (p.e l) f * pairC p.h (p.e l) g) =
      (∑ l, z l * (pairC p.h (p.e l) f * pairC p.h (p.e l) g)) -
        Complex.I * ∑ l ∈ K, pairC p.h (p.e l) f * pairC p.h (p.e l) g := by
    simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.mul_sum]
  have e2 : ∑ x, f x * (lapC p.h g x + ((V x : ℂ) - (ε : ℂ) * Complex.I) * g x) =
      (∑ x, f x * lapC p.h g x) + (∑ x, f x * ((V x : ℂ) * g x)) -
        (ε : ℂ) * Complex.I * ∑ x, f x * g x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Patch.sparseForm, e1, e2, mul_sub, mul_add, absorb_kin hh]
  ring

private lemma absorb_pair_star (h : ℝ) (e : Site N → ℝ) (f : Site N → ℂ) :
    pairC h e (fun x => star (f x)) = star (pairC h e f) := by
  simp [pairC]

private lemma absorb_star_mul (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- The form at a function and its conjugate. -/
private lemma absorb_diag (p : Patch N κ) (hh : p.h ≠ 0) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ)
    (K : Finset κ) (f : Site N → ℂ) : p.sparseForm V z ε K (fun x => star (f x)) f =
      ((bondOn Set.univ f : ℝ) : ℂ) - Complex.I * (((∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2) +
        ε * massOn p.h Set.univ f : ℝ) : ℂ) +
      ((p.h : ℂ) ^ 2 * (∑ x, star (f x) * ((V x : ℂ) * f x)) +
        ∑ l, z l * (pairC p.h (p.e l) (fun x => star (f x)) * pairC p.h (p.e l) f)) := by
  rw [absorb_form p hh]
  simp only [absorb_pair_star, ← star_sub, absorb_star_mul, absorb_bond, absorb_mass]
  push_cast
  ring

/-! ### The rotation by `e^{iπ/4}` -/

private lemma absorb_rotate (c : ℂ) :
    (Complex.exp (Real.pi / 4 * Complex.I) * c).re = Real.sqrt 2 / 2 * (c.re - c.im) := by
  have e : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma absorb_rotate_le (c : ℂ) :
    |(Complex.exp (Real.pi / 4 * Complex.I) * c).re| ≤ ‖c‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  have e : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Coercivity when the potential and the small coefficients cost at most an eighth of the bond
norm. -/
private lemma absorb_coercive (p : Patch N κ) (hh : p.h ≠ 0) (V : Site N → ℝ) (z : κ → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (K : Finset κ) (f : Site N → ℂ)
    (H : ‖(p.h : ℂ) ^ 2 * (∑ x, star (f x) * ((V x : ℂ) * f x)) +
        ∑ l, z l * (pairC p.h (p.e l) (fun x => star (f x)) * pairC p.h (p.e l) f)‖ ≤
          bondOn Set.univ f / 8) :
    p.sparseSq K f ≤ 4 * (Complex.exp (Real.pi / 4 * Complex.I) *
      p.sparseForm V z ε K (fun x => star (f x)) f).re := by
  rw [absorb_rotate, absorb_diag p hh]
  set E := (p.h : ℂ) ^ 2 * (∑ x, star (f x) * ((V x : ℂ) * f x)) +
    ∑ l, z l * (pairC p.h (p.e l) (fun x => star (f x)) * pairC p.h (p.e l) f)
  have a := abs_le.1 ((Complex.abs_re_le_norm E).trans H)
  have b := abs_le.1 ((Complex.abs_im_le_norm E).trans H)
  have m0 : 0 ≤ ε * massOn p.h Set.univ f := by
    rw [absorb_mass]
    have : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have d0 := absorb_bond_nonneg f
  have k0 : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.I_mul_re,
    Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [Patch.sparseSq]
  have q : (bondOn Set.univ f + ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2) / 2 ≤
      bondOn Set.univ f - -0 + E.re -
        (0 - ((∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2) + ε * massOn p.h Set.univ f) + E.im) := by
    linarith [a.1, b.2]
  have q0 : 0 ≤ bondOn Set.univ f + ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2 := by positivity
  nlinarith [mul_le_mul s1 q (by positivity) (Real.sqrt_nonneg 2)]

/-! ### The estimates on a Dirichlet domain -/

private lemma absorb_bump_mono {h ρ C : ℝ} {Q Q' : Finset (Site N)} (hQ : Q ⊆ Q')
    {e : Site N → ℝ} (he : IsBump h ρ C Q e) : IsBump h ρ C Q' e := by
  obtain ⟨T, hT, hb, hz⟩ := he.supp
  exact ⟨⟨T, hT.trans hQ, hb, hz⟩, he.mass⟩

private lemma absorb_log {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : 1 ≤ 1 + Real.log (b / a) :=
  le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).2 h))

/-- The sampling inequality in the rectangles of a sparse set. -/
private lemma absorb_sampling : ∀ C : ℝ, 1 ≤ C → ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (N : ℕ) [NeZero N]
    (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (b : ℝ) (Q : Finset (Site N))
    (K : Finset κ), IsPatch C (1 / 2) p → p.ρ ≤ b → p.IsSparse C b Q K →
    ∀ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) →
      massOn p.h Set.univ f ≤ K₁ * b ^ 2 * (1 + Real.log (b / p.ρ)) * p.sparseSq K f := by
  intro C hC
  obtain ⟨K₁, hK₁, H⟩ := cell_sampling C hC
  refine ⟨K₁ * C, by positivity, ?_⟩
  intro N _ κ _ _ p b Q K hp hb hS f hf
  classical
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨t, h1, h2, h3⟩ := hS.tile
  have l1 := absorb_log hρ hb
  set ℓ := 1 + Real.log (b / p.ρ)
  have one : ∀ l ∈ K, massOn p.h (t l : Set (Site N)) f ≤ K₁ * b ^ 2 *
      (ℓ * bondOn (t l : Set (Site N)) f + ‖pairC p.h (p.e l) f‖ ^ 2) := by
    intro l hl
    have r := hp.read l
    exact H N p.h p.ρ b (t l) (p.e l) hh hp.mesh_le hb (h1 l hl).1
      { toIsBump := absorb_bump_mono (h1 l hl).2 r.toIsBump, total := r.total,
        margin := fun x hx y hy => r.margin x hx y fun h' => hy ((h1 l hl).2 h') } f
  have mass : massOn p.h Set.univ f ≤ ∑ l ∈ K, massOn p.h (t l : Set (Site N)) f := by
    rw [absorb_mass]
    simp only [massOn]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    have nn : ∀ l ∈ K, 0 ≤ if x ∈ (t l : Set (Site N)) then ‖f x‖ ^ 2 else 0 := fun l _ => by
      split_ifs <;> positivity
    by_cases hx : x ∈ Q
    · obtain ⟨l, hl, hxl⟩ := h2 x hx
      have a := Finset.single_le_sum nn hl
      rw [ite_eq_left (Finset.mem_coe.2 hxl)] at a
      refine a.trans_eq (Finset.sum_congr rfl fun l _ => ?_)
      by_cases h' : x ∈ (t l : Set (Site N))
      · rw [ite_eq_left h', ite_eq_left h']
      · rw [ite_eq_right h', ite_eq_right h']
    · rw [hf x hx, norm_zero, sq, mul_zero]
      refine Finset.sum_nonneg fun l _ => ?_
      split_ifs <;> exact le_rfl
  have bond : ∑ l ∈ K, bondOn (t l : Set (Site N)) f ≤ C * bondOn Set.univ f := by
    rw [absorb_bond]
    simp only [bondOn]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    set B := ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2 with hB
    have B0 : 0 ≤ B := by positivity
    calc _ ≤ ∑ l ∈ K, (if x ∈ t l then (1 : ℝ) else 0) * B := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hx : x ∈ t l
          · rw [ite_eq_left hx, one_mul, hB]
            refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity
          · rw [ite_eq_right hx, zero_mul, ite_eq_right fun h' => hx (Finset.mem_coe.1 h'.1),
              ite_eq_right fun h' => hx (Finset.mem_coe.1 h'.1), add_zero]
      _ = (∑ l ∈ K, if x ∈ t l then (1 : ℝ) else 0) * B := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h3 x) B0
  have k0 : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ l ∈ K, K₁ * b ^ 2 *
        (ℓ * bondOn (t l : Set (Site N)) f + ‖pairC p.h (p.e l) f‖ ^ 2) :=
        mass.trans (Finset.sum_le_sum one)
    _ = K₁ * b ^ 2 * (ℓ * (∑ l ∈ K, bondOn (t l : Set (Site N)) f) +
          ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ K₁ * b ^ 2 * (ℓ * (C * bondOn Set.univ f) +
          ℓ * (C * ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2)) := by
        have : 1 * (1 * ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2) ≤
            ℓ * (C * ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2) := by gcongr
        rw [one_mul, one_mul] at this
        gcongr
    _ = _ := by rw [Patch.sparseSq]; ring

/-- All estimates on the domain: a bump against the bond norm, the potential and the small
coefficients, the second norm, and coercivity. -/
private lemma absorb_domain : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ L : ℝ, 0 < c₁ ∧ 1 ≤ L ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ b R S : ℝ)
    (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ), p.SparseGeo C (1 / 2) b R Q K →
    p.SparseSmall Cg c₁ m₀ R S Q z →
    (∀ (g : Site N → ℝ) (f : Site N → ℂ), IsBump p.h p.ρ C Q g → (∀ x ∉ Q, f x = 0) →
      ‖pairC p.h g f‖ ^ 2 ≤ L * (1 + Real.log (R / p.ρ)) * bondOn Set.univ f) ∧
    (∀ f g : Site N → ℂ, (∀ x ∉ Q, f x = 0) → (∀ x ∉ Q, g x = 0) →
      ‖(p.h : ℂ) ^ 2 * (∑ x, f x * ((p.V x : ℂ) * g x)) +
        ∑ l, z l * (pairC p.h (p.e l) f * pairC p.h (p.e l) g)‖ ≤
          L * (m₀ * R + S * (1 + Real.log (R / p.ρ))) *
            (bondOn Set.univ f + bondOn Set.univ g)) ∧
    (∀ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) → massOn p.h Set.univ f ≤ bondOn Set.univ f ∧
      massOn p.h Set.univ f ≤ L * b ^ 2 * (1 + Real.log (b / p.ρ)) * p.sparseSq K f) ∧
    ∀ ε : ℝ, 0 ≤ ε → ∀ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) →
      p.sparseSq K f ≤ 4 * (Complex.exp (Real.pi / 4 * Complex.I) *
        p.sparseForm p.V z ε K (fun x => star (f x)) f).re := by
  intro C Cg hC hCg
  obtain ⟨K₁, hK₁, H₁⟩ := absorb_sampling C hC
  obtain ⟨K₂, hK₂, H₂⟩ := reading_dual C hC
  have hC0 : 0 < C := by linarith
  have hCg0 : 0 < Cg := by linarith
  set L := 2 * C * Cg + K₂ + K₁ + C with hL
  have CC : 0 < 2 * C * Cg := by positivity
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  refine ⟨1 / (32 * L), L, by positivity, L1, ?_⟩
  intro N _ κ _ _ p m₀ b R S Q K z hG hS
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hR : 0 < R := by linarith
  have hb : 0 < b := by linarith
  obtain ⟨Q', hQ', hsub⟩ := hG.square
  obtain ⟨hm, hg⟩ := hS.guard
  have hm0 : 0 < m₀ := by linarith
  obtain ⟨s1, s2⟩ := hS.coeff
  have S0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans s1
  have l1 := absorb_log hρ (r1.trans r2)
  set ℓ := 1 + Real.log (R / p.ρ)
  have mR : m₀ * R ≤ 1 / (32 * L) := hS.small_form
  have LR : L * (m₀ * R + S * ℓ) ≤ 1 / 16 := by
    have : L * (m₀ * R + S * ℓ) ≤ L * (1 / (32 * L) + 1 / (32 * L)) := by gcongr
    refine this.trans_eq ?_
    field_simp
    norm_num
  have CR : C * R ≤ 1 := by
    have a : C * R ≤ L * (m₀ * R) := by
      have : 1 * R ≤ m₀ * R := by gcongr
      have : 0 ≤ m₀ * R := by positivity
      calc C * R ≤ C * (m₀ * R) := by gcongr; linarith
        _ ≤ L * (m₀ * R) := by gcongr; linarith
    have : 0 ≤ L * (S * ℓ) := by positivity
    linarith [mul_add L (m₀ * R) (S * ℓ)]
  -- a bump
  have dual : ∀ (g : Site N → ℝ) (f : Site N → ℂ), IsBump p.h p.ρ C Q g → (∀ x ∉ Q, f x = 0) →
      ‖pairC p.h g f‖ ^ 2 ≤ K₂ * ℓ * bondOn Set.univ f := fun g f he hf =>
    H₂ N p.h p.ρ R Q' g hh hp.mesh_le (r1.trans r2) hQ' hG.half (absorb_bump_mono hsub he) f
      fun x hx => hf x fun h' => hx (hsub h')
  -- a reading
  have read : ∀ (l : κ) (f : Site N → ℂ), (∀ x ∉ Q, f x = 0) →
      ‖pairC p.h (p.e l) f‖ ^ 2 ≤ K₂ * ℓ * bondOn Set.univ f := by
    intro l f hf
    rcases hG.isSparse.cells l with h' | h'
    · exact dual _ _ (absorb_bump_mono h' (hp.read l).toIsBump) hf
    · have e : pairC p.h (p.e l) f = 0 := by
        rw [pairC, Finset.sum_eq_zero, mul_zero]
        intro x _
        by_cases hx : x ∈ p.cell l
        · rw [hf x (Finset.disjoint_left.1 h' hx), mul_zero]
        · obtain ⟨T, hT, -, hz⟩ := (hp.read l).supp
          rw [hz x fun h'' => hx (hT h''), Complex.ofReal_zero, zero_mul]
      rw [e, norm_zero, sq, mul_zero]
      have := absorb_bond_nonneg f
      positivity
  -- the second norm
  have poin : ∀ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) →
      massOn p.h Set.univ f ≤ (C * R) ^ 2 * bondOn Set.univ f := fun f hf =>
    absorb_poincare hh hQ' hG.half fun x hx => hf x fun h' => hx (hsub h')
  -- the potential
  have pot : ∀ f, SuppIn (Q : Set (Site N)) f → |latPair p.h f fun x => p.V x * f x| ≤
      2 * C * Cg * (m₀ * R) * latGrad f := by
    intro f hf
    obtain ⟨a, ha⟩ : Q'.Nonempty := by
      obtain ⟨a, m₁, m₂, rfl, o1, o2, -⟩ := hQ'
      exact Finset.Nonempty.image ⟨(0, 0), by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨o1, o2⟩⟩ _
    have hRC : p.h ≤ C * R := by
      have : 1 * R ≤ C * R := by gcongr
      linarith [hp.mesh_le]
    have i := hg.small (C * R) hRC CR a f fun x hx => by
      by_cases hxQ : x ∈ Q
      · exact absurd ⟨Finset.mem_coe.2 hxQ, absorb_diam hh hQ' (hsub hxQ) ha⟩ hx
      · exact hf x fun h' => hxQ (Finset.mem_coe.1 h')
    have j := poin (fun x => (f x : ℂ)) fun x hx => by
      rw [hf x fun h' => hx (Finset.mem_coe.1 h'), Complex.ofReal_zero]
    have e1 : massOn p.h Set.univ (fun x => (f x : ℂ)) = latMass p.h f := by
      simp [massOn, latMass]
    have e2 : bondOn Set.univ (fun x => (f x : ℂ)) = latGrad f := by
      simp only [absorb_bond, latGrad, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    rw [e1, e2, mul_comm, ← div_le_iff₀ (by positivity)] at j
    refine i.trans ?_
    calc _ ≤ Cg * m₀ * (C * R) * (latGrad f + latGrad f) := by gcongr
      _ = _ := by ring
  have err : ∀ f g : Site N → ℂ, (∀ x ∉ Q, f x = 0) → (∀ x ∉ Q, g x = 0) →
      ‖(p.h : ℂ) ^ 2 * (∑ x, f x * ((p.V x : ℂ) * g x)) +
        ∑ l, z l * (pairC p.h (p.e l) f * pairC p.h (p.e l) g)‖ ≤
          L * (m₀ * R + S * ℓ) * (bondOn Set.univ f + bondOn Set.univ g) := by
    intro f g hf hg'
    have a := absorb_pot pot (f := f) (g := g) (fun x hx => hf x fun h' => hx (Finset.mem_coe.2 h'))
      fun x hx => hg' x fun h' => hx (Finset.mem_coe.2 h')
    have d1 := absorb_bond_nonneg f
    have d2 := absorb_bond_nonneg g
    set T := bondOn Set.univ f + bondOn Set.univ g
    have T0 : 0 ≤ T := by positivity
    have c : ‖∑ l, z l * (pairC p.h (p.e l) f * pairC p.h (p.e l) g)‖ ≤ S * (K₂ * ℓ * T) := by
      calc _ ≤ ∑ l, ‖z l‖ * (K₂ * ℓ * T) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [norm_mul, norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have := read l f hf
            have := read l g hg'
            have : K₂ * ℓ * T = K₂ * ℓ * bondOn Set.univ f + K₂ * ℓ * bondOn Set.univ g :=
              mul_add _ _ _
            have := two_mul_le_add_sq ‖pairC p.h (p.e l) f‖ ‖pairC p.h (p.e l) g‖
            have : 0 ≤ ‖pairC p.h (p.e l) f‖ * ‖pairC p.h (p.e l) g‖ := by positivity
            linarith
        _ = (∑ l, ‖z l‖) * (K₂ * ℓ * T) := by rw [Finset.sum_mul]
        _ ≤ _ := by gcongr
    have k1 : 2 * C * Cg * (m₀ * R) * T ≤ L * (m₀ * R) * T := by gcongr; linarith
    have k2 : S * (K₂ * ℓ * T) ≤ S * (L * ℓ * T) := by gcongr; linarith
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ L * (m₀ * R) * T + S * (L * ℓ * T) := add_le_add (a.trans k1) (c.trans k2)
      _ = _ := by ring
  refine ⟨fun g f he hf => (dual g f he hf).trans ?_, err, fun f hf => ⟨?_, ?_⟩,
    fun ε hε f hf => absorb_coercive p hh.ne' p.V z hε K f ?_⟩
  · have := absorb_bond_nonneg f
    gcongr
    linarith
  · refine (poin f hf).trans (mul_le_of_le_one_left (absorb_bond_nonneg f) ?_)
    exact pow_le_one₀ (by positivity) CR
  · refine (H₁ N κ p b Q K hp r1 hG.isSparse f hf).trans ?_
    have l2 := absorb_log hρ r1
    have : 0 ≤ p.sparseSq K f := by
      rw [Patch.sparseSq]
      have := absorb_bond_nonneg f
      positivity
    gcongr
    linarith
  · have a := err (fun x => star (f x)) f (fun x hx => by simp only [hf x hx, star_zero]) hf
    rw [absorb_bond_star] at a
    have := mul_le_mul_of_nonneg_right LR
      (add_nonneg (absorb_bond_nonneg f) (absorb_bond_nonneg f))
    linarith

/-! ### Coercivity -/

/-- Coercivity of the form after the rotation by `e^{iπ/4}`, and the bound of the second norm. -/
theorem sparse_coercive : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ K₀ : ℝ, 0 < c₁ ∧ 0 < K₀ ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ b R S ε : ℝ)
    (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ), p.SparseGeo C (1 / 2) b R Q K →
    p.SparseSmall Cg c₁ m₀ R S Q z →
    0 ≤ ε → ∀ f : Site N → ℂ, (∀ x ∉ Q, f x = 0) →
      p.sparseSq K f ≤ K₀ * (Complex.exp (Real.pi / 4 * Complex.I) *
        p.sparseForm p.V z ε K (fun x => star (f x)) f).re ∧
      massOn p.h Set.univ f ≤ K₀ * b ^ 2 * (1 + Real.log (b / p.ρ)) * p.sparseSq K f := by
  intro C Cg hC hCg
  obtain ⟨c₁, L, hc₁, hL, H⟩ := absorb_domain C Cg hC hCg
  refine ⟨c₁, 4 + L, hc₁, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ b R S ε Q K z hG hS hε f hf
  obtain ⟨-, -, h3, h4⟩ := H N κ p m₀ b R S Q K z hG hS
  have hρ : 0 < p.ρ := hG.patch.mesh_pos.trans_le hG.patch.mesh_le
  have l1 := absorb_log hρ hG.scales.1
  have x0 : 0 ≤ p.sparseSq K f := by
    rw [Patch.sparseSq]
    have := absorb_bond_nonneg f
    positivity
  have a := h4 ε hε f hf
  refine ⟨a.trans ?_, (h3 f hf).2.trans ?_⟩
  · have : 0 ≤ (Complex.exp (Real.pi / 4 * Complex.I) *
        p.sparseForm p.V z ε K (fun x => star (f x)) f).re := by linarith
    gcongr
    linarith
  · gcongr
    linarith

/-! ### The weight -/

omit [Fintype κ] [DecidableEq κ] in
/-- The support of a reading is not empty and lies in its cell. -/
private lemma absorb_supp {C : ℝ} {p : Patch N κ} (hp : IsPatch C (1 / 2) p) (l : κ) :
    {x | p.e l x ≠ 0}.Nonempty ∧ ∀ x, p.e l x ≠ 0 → x ∈ p.cell l := by
  constructor
  · by_contra h0
    have h1 : ∀ x, p.e l x = 0 := fun x => by
      by_contra hx
      exact h0 ⟨x, hx⟩
    have h2 := (hp.read l).total
    simp only [latPair, h1, zero_mul, Finset.sum_const_zero, mul_zero] at h2
    norm_num at h2
  · intro x hx
    obtain ⟨Q', hs, -, hz⟩ := (hp.read l).supp
    by_contra h0
    exact hx (hz x fun h' => h0 (hs h'))

omit [Fintype κ] [DecidableEq κ] in
/-- A weight of slope `(1 + C²)/ρ`, zero on `Z`, constant on the support of each reading, and equal
to the distance from `Z` in units of `ρ` up to `C`. -/
private lemma absorb_weight {C : ℝ} (hC : 1 ≤ C) [Finite κ] {p : Patch N κ}
    (hp : IsPatch C (1 / 2) p) {Z : Set (Site N)} (hZ : Z.Nonempty) :
    ∃ φ : Site N → ℝ, (∀ x ∈ Z, φ x = 0) ∧
      (∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → φ x = m) ∧
      (∀ x y, φ x ≤ φ y + (1 + C ^ 2) / p.ρ * sdist p.h x y) ∧
      ∀ s x, x ∈ p.awayFrom Z s → s / p.ρ - C ≤ φ x := by
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have hC0 : 0 < C := by linarith
  obtain ⟨D, hD⟩ := absorb_distTo p.h hZ
  have hδ := fun l => absorb_distTo p.h (absorb_supp hp l).1
  choose δ hδ using hδ
  have hm : ∀ l, ∃ y, p.e l y ≠ 0 ∧ ∀ x, p.e l x ≠ 0 → D y ≤ D x := fun l =>
    Set.exists_min_image {x | p.e l x ≠ 0} D (Set.toFinite _) (absorb_supp hp l).1
  choose y hy hym using hm
  have D0 : ∀ x, 0 ≤ D x := fun x => by
    obtain ⟨z, -, e⟩ := (hD x).2
    rw [e]
    exact absorb_dist_nonneg hh _ _
  have δ0 : ∀ l x, 0 ≤ δ l x := fun l x => by
    obtain ⟨z, -, e⟩ := (hδ l x).2
    rw [e]
    exact absorb_dist_nonneg hh _ _
  have diam : ∀ l x z, p.e l x ≠ 0 → p.e l z ≠ 0 → sdist p.h x z ≤ C * p.ρ := fun l x z hx hz =>
    absorb_diam hh (hp.box l) ((absorb_supp hp l).2 x hx) ((absorb_supp hp l).2 z hz)
  -- the distance from `Z` against the values at the readings
  have cmp : ∀ l x, D x ≤ D (y l) + δ l x + C * p.ρ := fun l x => by
    obtain ⟨z, hz, e⟩ := (hδ l x).2
    have a := absorb_distTo_lip hh hD x (y l)
    have b := absorb_tri hh x z (y l)
    have c := diam l z (y l) hz (hy l)
    linarith
  have H : ∀ x, ∃ v : ℝ, v ≤ D x ∧ (∀ l, v ≤ D (y l) + (1 + C ^ 2) * δ l x) ∧
      (v = D x ∨ ∃ l, v = D (y l) + (1 + C ^ 2) * δ l x) := fun x => by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option κ =>
      o.elim (D x) fun l => D (y l) + (1 + C ^ 2) * δ l x
    refine ⟨_, ho none, fun l => ho (some l), ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some l => exact Or.inr ⟨l, rfl⟩
  choose φ h1 h2 h3 using H
  have φ0 : ∀ x, 0 ≤ φ x := fun x => by
    rcases h3 x with e | ⟨l, e⟩ <;> rw [e]
    · exact D0 x
    · have := D0 (y l)
      have := δ0 l x
      positivity
  refine ⟨fun x => φ x / p.ρ, fun x hx => ?_, fun l => ⟨D (y l) / p.ρ, fun x hx => ?_⟩,
    fun x z => ?_, fun s x hx => ?_⟩
  · have a := (hD x).1 x hx
    rw [absorb_self] at a
    have : φ x = 0 := le_antisymm ((h1 x).trans a) (φ0 x)
    simp only [this, zero_div]
  · have a := (hδ l x).1 x hx
    rw [absorb_self] at a
    have b : δ l x = 0 := le_antisymm a (δ0 l x)
    have c := h2 x l
    rw [b, mul_zero, add_zero] at c
    refine congrArg (· / p.ρ) (le_antisymm c ?_)
    rcases h3 x with e | ⟨m, e⟩ <;> rw [e]
    · exact hym l x hx
    · by_cases hlm : m = l
      · rw [hlm, b, mul_zero, add_zero]
      · obtain ⟨z, hz, e'⟩ := (hδ m x).2
        have hxm : x ∉ p.cell m := fun h' =>
          Finset.disjoint_left.1 (hp.disj m l hlm) h' ((absorb_supp hp l).2 x hx)
        have d := (hp.read m).margin z hz x hxm
        rw [absorb_comm, ← e', div_le_iff₀ hC0] at d
        have := cmp m x
        have := hym l x hx
        nlinarith
  · have key : φ x ≤ φ z + (1 + C ^ 2) * sdist p.h x z := by
      have d0 := absorb_dist_nonneg hh x z
      have : 0 ≤ C ^ 2 * sdist p.h x z := by positivity
      rcases h3 z with e | ⟨l, e⟩ <;> rw [e]
      · have := h1 x
        have := absorb_distTo_lip hh hD x z
        linarith
      · have a := h2 x l
        have b := absorb_distTo_lip hh (hδ l) x z
        have : (1 + C ^ 2) * δ l x ≤ (1 + C ^ 2) * (δ l z + sdist p.h x z) := by gcongr
        linarith
    have := div_le_div_of_nonneg_right key hρ.le
    refine this.trans_eq ?_
    ring
  · obtain ⟨z, hz, e⟩ := (hD x).2
    have a := hx z hz
    rw [← e] at a
    have b : s - C * p.ρ ≤ φ x := by
      rcases h3 x with e' | ⟨l, e'⟩ <;> rw [e']
      · have : 0 < C * p.ρ := by positivity
        linarith
      · have := cmp l x
        have := mul_nonneg (sq_nonneg C) (δ0 l x)
        linarith
    rw [le_div_iff₀ hρ, sub_mul, div_mul_cancel₀ _ hρ.ne']
    exact b

/-! ### Conjugation by the weight -/

/-- The increment of an exponential along a bond. -/
private lemma absorb_exp {a b δ : ℝ} (h1 : a ≤ b + δ) (h2 : b ≤ a + δ) (hδ : δ ≤ 1) :
    |Real.exp a - Real.exp b| ≤ 2 * δ * Real.exp b := by
  have h3 : |a - b| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := Real.abs_exp_sub_one_le (h3.trans hδ)
  have e : Real.exp a - Real.exp b = (Real.exp (a - b) - 1) * Real.exp b := by
    rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
  rw [e, abs_mul, abs_of_pos (Real.exp_pos b)]
  exact mul_le_mul_of_nonneg_right (h4.trans (by linarith)) (Real.exp_pos b).le

/-- One bond of the conjugated form. -/
private lemma absorb_bond_conj {w w' δ : ℝ} {f f' : ℂ} (hw : 0 < w) (hw' : 0 < w')
    (h1 : |w' - w| ≤ 2 * δ * w) (h2 : |w' - w| ≤ 2 * δ * w') :
    ‖((w' : ℂ) * star ((w' : ℂ) * f') - (w : ℂ) * star ((w : ℂ) * f)) * (f' - f) -
      (star ((w' : ℂ) * f') - star ((w : ℂ) * f)) * ((w' : ℂ) * f' - (w : ℂ) * f)‖ ≤
        ‖(w' : ℂ) * f' - (w : ℂ) * f‖ ^ 2 / 16 + 68 * δ ^ 2 * ‖(w : ℂ) * f‖ ^ 2 := by
  have c' : (w' : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
  have sw : star (w : ℂ) = w := Complex.conj_ofReal w
  have sw' : star (w' : ℂ) = w' := Complex.conj_ofReal w'
  set G := (w : ℂ) * f with hG
  set G' := (w' : ℂ) * f' with hG'
  set d : ℝ := w' - w with hd
  have hδ : 0 ≤ δ := by
    by_contra h0
    have := (abs_nonneg _).trans h1
    nlinarith
  have e : ((w' : ℂ) * star G' - (w : ℂ) * star G) * (f' - f) -
      (star G' - star G) * (G' - G) =
      -(star (G' - G) * ((d : ℂ) * f)) +
        ((d / w' : ℝ) : ℂ) * (star G * ((G' - G) - (d : ℂ) * f)) := by
    rw [hG, hG', hd]
    simp only [star_sub, star_mul', sw, sw']
    push_cast
    field_simp
    ring
  have nf : ‖(d : ℂ) * f‖ ≤ 2 * δ * ‖G‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hG, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hw, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have nd : ‖((d / w' : ℝ) : ℂ)‖ ≤ 2 * δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hw', div_le_iff₀ hw']
    exact h2
  have n1 := norm_nonneg G
  have n2 := norm_nonneg (G' - G)
  rw [e]
  calc _ ≤ ‖G' - G‖ * (2 * δ * ‖G‖) + 2 * δ * (‖G‖ * (‖G' - G‖ + 2 * δ * ‖G‖)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg, norm_mul, norm_star]
          gcongr
        · rw [norm_mul, norm_mul, norm_star]
          have := (norm_sub_le (G' - G) ((d : ℂ) * f)).trans (add_le_add_right nf _)
          gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖G' - G‖ / 4 - 8 * δ * ‖G‖)]

private lemma absorb_pair_flat {h m : ℝ} {e w : Site N → ℝ} (hw : ∀ x, e x ≠ 0 → w x = m)
    (f : Site N → ℂ) : pairC h e (fun x => (w x : ℂ) * f x) = (m : ℂ) * pairC h e f := by
  simp only [pairC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : e x = 0
  · rw [hx, Complex.ofReal_zero]; ring
  · rw [hw x hx]; ring

/-- The form at `e^φ Ḡ` and `f` against the form at `Ḡ` and `G`, for `G = e^φ f` and a weight `φ`
constant on the support of each reading. -/
private lemma absorb_conj (p : Patch N κ) (hh : p.h ≠ 0) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ)
    (K : Finset κ) {φ : Site N → ℝ} {δ : ℝ} (hδ : δ ≤ 1)
    (hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      φ (x + e) ≤ φ x + δ ∧ φ x ≤ φ (x + e) + δ)
    (flat : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → Real.exp (φ x) = m) {f G : Site N → ℂ}
    (hG : ∀ x, G x = (Real.exp (φ x) : ℂ) * f x) :
    ‖p.sparseForm V z ε K (fun x => (Real.exp (φ x) : ℂ) * star (G x)) f -
      p.sparseForm V z ε K (fun x => star (G x)) G‖ ≤
        bondOn Set.univ G / 16 + 136 * δ ^ 2 * ∑ x, ‖G x‖ ^ 2 := by
  have pr : ∀ l, pairC p.h (p.e l) (fun x => (Real.exp (φ x) : ℂ) * star (G x)) *
      pairC p.h (p.e l) f =
      pairC p.h (p.e l) (fun x => star (G x)) * pairC p.h (p.e l) G := by
    intro l
    obtain ⟨m, hm⟩ := flat l
    rw [absorb_pair_flat hm, funext hG, absorb_pair_flat hm]
    ring
  have e1 : ∑ x, (Real.exp (φ x) : ℂ) * star (G x) * f x = ∑ x, star (G x) * G x :=
    Finset.sum_congr rfl fun x _ => by rw [hG x]; ring
  have e2 : ∑ x, (Real.exp (φ x) : ℂ) * star (G x) * ((V x : ℂ) * f x) =
      ∑ x, star (G x) * ((V x : ℂ) * G x) :=
    Finset.sum_congr rfl fun x _ => by rw [hG x]; ring
  have key : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      ‖((Real.exp (φ (x + e)) : ℂ) * star (G (x + e)) - (Real.exp (φ x) : ℂ) * star (G x)) *
        (f (x + e) - f x) - (star (G (x + e)) - star (G x)) * (G (x + e) - G x)‖ ≤
        ‖G (x + e) - G x‖ ^ 2 / 16 + 68 * δ ^ 2 * ‖G x‖ ^ 2 := by
    intro e he x
    rw [hG (x + e), hG x]
    refine absorb_bond_conj (Real.exp_pos _) (Real.exp_pos _)
      (absorb_exp (hφ e he x).1 (hφ e he x).2 hδ) ?_
    rw [abs_sub_comm]
    exact absorb_exp (hφ e he x).2 (hφ e he x).1 hδ
  rw [absorb_form p hh, absorb_form p hh, e1, e2]
  simp only [pr]
  rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ x, (‖G (x + (1, 0)) - G x‖ ^ 2 / 16 + 68 * δ ^ 2 * ‖G x‖ ^ 2 +
        (‖G (x + (0, 1)) - G x‖ ^ 2 / 16 + 68 * δ ^ 2 * ‖G x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [add_sub_add_comm]
        exact (norm_add_le _ _).trans
          (add_le_add (key _ (Or.inl rfl) x) (key _ (Or.inr rfl) x))
    _ = _ := by
        rw [absorb_bond, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring

/-! ### Decay -/

/-- Decay of a solution of the Dirichlet problem at a reading `g` at distance `s` from the support
`Y` of the forcing, at the rate `b √(1 + log (b/ρ))`. -/
theorem sparse_decay : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ c K₀ : ℝ, 0 < c₁ ∧ 0 < c ∧ 0 < K₀ ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ b R S ε : ℝ)
    (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ), p.SparseGeo C (1 / 2) b R Q K →
    p.SparseSmall Cg c₁ m₀ R S Q z →
    0 ≤ ε → ∀ (f F : Site N → ℂ) (Y : Set (Site N)) (t s : ℝ) (g : Site N → ℝ),
    (∀ x ∉ Q, f x = 0) → (∀ x ∉ Y, F x = 0) → 0 ≤ t → 0 ≤ s →
    (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) →
      p.sparseForm p.V z ε K f' f = (p.h : ℂ) ^ 2 * ∑ x, f' x * F x ∧
        ‖(p.h : ℂ) ^ 2 * ∑ x, f' x * F x‖ ≤ t * Real.sqrt (bondOn Set.univ f')) →
    IsBump p.h p.ρ C Q g → (∀ x, g x ≠ 0 → ∀ y ∈ Y, s ≤ sdist p.h x y) →
      ‖pairC p.h g f‖ ≤ K₀ * Real.sqrt (1 + Real.log (R / p.ρ)) *
        Real.exp (-(c * s / (b * Real.sqrt (1 + Real.log (b / p.ρ))))) * t := by
  intro C Cg hC hCg
  obtain ⟨c₁, L, hc₁, hL, H⟩ := absorb_domain C Cg hC hCg
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < L := by linarith
  set A := 1 + C ^ 2 with hA
  have A0 : 0 < A := by positivity
  set c := 1 / (64 * A * L) with hc
  have c0 : 0 < c := by positivity
  have cA : c * A = 1 / (64 * L) := by rw [hc]; field_simp
  have cA1 : c * A ≤ 1 := by
    rw [cA, div_le_one (by positivity)]
    linarith
  have cA2 : 136 * (c * A) ^ 2 * L ≤ 1 / 16 := by
    have : 136 * (c * A) ^ 2 * L = 136 / (4096 * L) := by rw [cA]; field_simp; norm_num
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨c₁, c, 8 * Real.sqrt L * Real.exp (c * C), hc₁, c0, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ b R S ε Q K z hG hS hε f F Y t s g hf hF ht hs heq hg hsep
  obtain ⟨h1, -, h3, h4⟩ := H N κ p m₀ b R S Q K z hG hS
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hb : 0 < b := by linarith
  have l1 := absorb_log hρ r1
  have l2 := absorb_log hρ (r1.trans r2)
  set ℓ := 1 + Real.log (b / p.ρ)
  set ℓR := 1 + Real.log (R / p.ρ)
  have q1 : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.2 l1
  set q := Real.sqrt ℓ
  have qq : q ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have q0 : 0 < q := by linarith
  have zero : ∀ (w : Site N → ℂ) (u : Site N → ℂ), (∀ x ∉ Q, u x = 0) →
      ∀ x ∉ Q, w x * star (u x) = 0 := fun w u hu x hx => by rw [hu x hx, star_zero, mul_zero]
  rcases Y.eq_empty_or_nonempty with hY | hY
  · have F0 : ∀ x, F x = 0 := fun x => hF x (by rw [hY]; exact Set.notMem_empty x)
    have hs' : ∀ x ∉ Q, star (f x) = 0 := fun x hx => by rw [hf x hx, star_zero]
    have a := h4 ε hε f hf
    rw [(heq _ hs').1] at a
    simp only [F0, mul_zero, Finset.sum_const_zero, Complex.zero_re] at a
    have k0 : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have d0 : bondOn Set.univ f = 0 := by
      rw [Patch.sparseSq] at a
      exact le_antisymm (by linarith) (absorb_bond_nonneg f)
    have e := h1 g f hg hf
    rw [d0, mul_zero] at e
    rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm e (sq_nonneg _))]
    positivity
  obtain ⟨φ₀, φY, φe, φl, φs⟩ := absorb_weight hC hp hY
  set c' := c * p.ρ / (b * q) with hc'
  have c'0 : 0 < c' := by positivity
  set δ := c * A * p.h / (b * q) with hδ
  have hbq : p.h ≤ b * q := by nlinarith [hp.mesh_le]
  have δ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    calc c * A * p.h ≤ 1 * p.h := by gcongr
      _ ≤ _ := by linarith
  have hφ : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → ∀ x,
      c' * φ₀ (x + e) ≤ c' * φ₀ x + δ ∧ c' * φ₀ x ≤ c' * φ₀ (x + e) + δ := by
    intro e he x
    have st := (absorb_step hh he x).1
    have a := φl (x + e) x
    have a' := φl x (x + e)
    rw [absorb_comm] at a
    have d : A / p.ρ * sdist p.h x (x + e) ≤ A / p.ρ * p.h := by gcongr
    have e1 : δ = c' * (A / p.ρ * p.h) := by rw [hδ, hc']; field_simp
    rw [e1]
    constructor <;> rw [← mul_add] <;> exact mul_le_mul_of_nonneg_left (by linarith) c'0.le
  have flat : ∀ l, ∃ m : ℝ, ∀ x, p.e l x ≠ 0 → Real.exp (c' * φ₀ x) = m := fun l => by
    obtain ⟨m, hm⟩ := φe l
    exact ⟨Real.exp (c' * m), fun x hx => by rw [hm x hx]⟩
  set G : Site N → ℂ := fun x => (Real.exp (c' * φ₀ x) : ℂ) * f x with hGd
  have G0 : ∀ x ∉ Q, G x = 0 := fun x hx => by simp only [hGd, hf x hx, mul_zero]
  have conj := absorb_conj p hh.ne' p.V z ε K (φ := fun x => c' * φ₀ x) δ1 hφ flat (f := f)
    (G := G) fun x => rfl
  -- the forcing: the weight is one on its support
  have force : ‖p.sparseForm p.V z ε K
      (fun x => (Real.exp (c' * φ₀ x) : ℂ) * star (G x)) f‖ ≤
        t * Real.sqrt (bondOn Set.univ G) := by
    have hs' : ∀ x ∉ Q, star (G x) = 0 := fun x hx => by rw [G0 x hx, star_zero]
    have e : ∑ x, (Real.exp (c' * φ₀ x) : ℂ) * star (G x) * F x = ∑ x, star (G x) * F x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ Y
      · rw [φY x hx, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
      · rw [hF x hx, mul_zero, mul_zero]
    rw [(heq _ (zero _ G G0)).1, e]
    have := (heq _ hs').2
    rwa [absorb_bond_star] at this
  have d0 := absorb_bond_nonneg G
  have k0 : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) G‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have dX : bondOn Set.univ G ≤ p.sparseSq K G := le_add_of_nonneg_right k0
  have mass : 136 * δ ^ 2 * ∑ x, ‖G x‖ ^ 2 ≤ p.sparseSq K G / 16 := by
    have a := (h3 G G0).2
    rw [absorb_mass] at a
    have X0 := d0.trans dX
    calc 136 * δ ^ 2 * ∑ x, ‖G x‖ ^ 2 =
          136 * (c * A) ^ 2 / (b ^ 2 * ℓ) * (p.h ^ 2 * ∑ x, ‖G x‖ ^ 2) := by
          rw [hδ, ← qq]; field_simp
      _ ≤ 136 * (c * A) ^ 2 / (b ^ 2 * ℓ) * (L * b ^ 2 * ℓ * p.sparseSq K G) := by gcongr
      _ = 136 * (c * A) ^ 2 * L * p.sparseSq K G := by field_simp
      _ ≤ 1 / 16 * p.sparseSq K G := by gcongr
      _ = _ := by ring
  have D8 : Real.sqrt (bondOn Set.univ G) ≤ 8 * t := by
    have a := h4 ε hε G G0
    have b1 := absorb_rotate_le (p.sparseForm p.V z ε K
      (fun x => (Real.exp (c' * φ₀ x) : ℂ) * star (G x)) f -
        p.sparseForm p.V z ε K (fun x => star (G x)) G)
    have b2 := absorb_rotate_le (p.sparseForm p.V z ε K
      (fun x => (Real.exp (c' * φ₀ x) : ℂ) * star (G x)) f)
    rw [mul_sub, Complex.sub_re] at b1
    have b3 := (abs_le.1 (b1.trans conj)).1
    have b4 := (abs_le.1 (b2.trans force)).2
    have r0 := Real.sqrt_nonneg (bondOn Set.univ G)
    have rr := Real.sq_sqrt d0
    set r := Real.sqrt (bondOn Set.univ G)
    have k : r * r ≤ r * (8 * t) := by nlinarith
    rcases r0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_left k h0
  -- the reading `g`
  set m := c' * (s / p.ρ - C) with hm
  set g₁ : Site N → ℝ := fun x => g x * Real.exp (m - c' * φ₀ x) with hg₁
  have bump : IsBump p.h p.ρ C Q g₁ := by
    obtain ⟨T, hT, hbx, hz⟩ := hg.supp
    refine ⟨⟨T, hT, hbx, fun x hx => by simp only [hg₁, hz x hx, zero_mul]⟩, ?_⟩
    refine le_trans ?_ hg.mass
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _)
    by_cases hx : g x = 0
    · simp only [hg₁, hx, zero_mul, le_refl]
    · have a := φs s x fun y hy => hsep x hx y hy
      have a' : m ≤ c' * φ₀ x := mul_le_mul_of_nonneg_left a c'0.le
      have a2 : Real.exp (m - c' * φ₀ x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have a3 := pow_le_one₀ (n := 2) (Real.exp_pos _).le a2
      simp only [hg₁, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) a3
  have pg : pairC p.h g f = (Real.exp (-m) : ℂ) * pairC p.h g₁ G := by
    simp only [pairC, Finset.mul_sum, hg₁, hGd]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (1 : ℂ) = (Real.exp (-m) : ℂ) * ((Real.exp (m - c' * φ₀ x) : ℂ) *
        (Real.exp (c' * φ₀ x) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      simp
    rw [Complex.ofReal_mul]
    calc _ = (p.h : ℂ) ^ 2 * ((g x : ℂ) * f x) * 1 := by ring
      _ = _ := by rw [e]; ring
  have rd : ‖pairC p.h g₁ G‖ ≤ Real.sqrt L * Real.sqrt ℓR * (8 * t) := by
    have a := Real.abs_le_sqrt (h1 g₁ G bump G0)
    rw [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_mul hL0.le] at a
    exact a.trans (by gcongr)
  have ex : Real.exp (-m) ≤ Real.exp (c * C) * Real.exp (-(c * s / (b * q))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : -m = c * C * (p.ρ / (b * q)) + -(c * s / (b * q)) := by
      rw [hm, hc']; field_simp; ring
    have : p.ρ / (b * q) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    rw [e]
    have : c * C * (p.ρ / (b * q)) ≤ c * C * 1 := by gcongr
    linarith
  rw [pg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (c * C) * Real.exp (-(c * s / (b * q))) *
        (Real.sqrt L * Real.sqrt ℓR * (8 * t)) := by gcongr
    _ = _ := by ring

/-! ### The removal of the small terms -/

private lemma absorb_mass_pair (h : ℝ) (f g : Site N → ℂ) :
    ‖(h : ℂ) ^ 2 * ∑ x, f x * g x‖ ≤ massOn h Set.univ f + massOn h Set.univ g := by
  rw [absorb_mass, absorb_mass, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
    (sq_nonneg _)
  rw [norm_mul]
  nlinarith [two_mul_le_add_sq ‖f x‖ ‖g x‖, norm_nonneg (f x), norm_nonneg (g x),
    mul_nonneg (norm_nonneg (f x)) (norm_nonneg (g x))]

private lemma absorb_form_smul (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (c : ℂ) (f g : Site N → ℂ) :
    p.sparseForm V z ε K (fun x => c * f x) g = c * p.sparseForm V z ε K f g := by
  have e : ∀ l, pairC p.h (p.e l) (fun x => c * f x) = c * pairC p.h (p.e l) f := fun l => by
    simp only [pairC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [Patch.sparseForm, e, mul_add, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun x _ => ?_) (Finset.sum_congr rfl fun l _ => ?_) <;>
    ring

private lemma absorb_form_sub (p : Patch N κ) (V : Site N → ℝ) (z : κ → ℂ) (ε : ℝ) (K : Finset κ)
    (u f g : Site N → ℂ) : p.sparseForm V z ε K u (fun x => f x - g x) =
      p.sparseForm V z ε K u f - p.sparseForm V z ε K u g := by
  have e : ∀ l, pairC p.h (p.e l) (fun x => f x - g x) =
      pairC p.h (p.e l) f - pairC p.h (p.e l) g := fun l => by
    simp only [pairC, mul_sub, Finset.sum_sub_distrib]
  rw [Patch.sparseForm, Patch.sparseForm, Patch.sparseForm, add_sub_add_comm, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
    (Finset.sum_congr rfl fun l _ => ?_)
  · simp only [lapC]
    ring
  · rw [e]
    ring

/-- The change of an entry when the potential, the small coefficients and the height are removed;
the free kinetic form and the sparse absorbers remain. -/
theorem sparse_remove : ∀ C Cg : ℝ, 1 ≤ C → 1 ≤ Cg → ∃ c₁ K₀ : ℝ, 0 < c₁ ∧ 0 < K₀ ∧
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (m₀ b R S ε : ℝ)
    (Q : Finset (Site N)) (K : Finset κ) (z : κ → ℂ), p.SparseGeo C (1 / 2) b R Q K →
    p.SparseSmall Cg c₁ m₀ R S Q z →
    0 ≤ ε → ε ≤ 1 → ∀ (f f₀ : Site N → ℂ) (g g' : Site N → ℝ), IsBump p.h p.ρ C Q g →
    IsBump p.h p.ρ C Q g' → (∀ x ∉ Q, f x = 0 ∧ f₀ x = 0) →
    (∀ f' : Site N → ℂ, (∀ x ∉ Q, f' x = 0) → p.sparseForm p.V z ε K f' f = pairC p.h g' f' ∧
      p.sparseForm (fun _ => 0) (fun _ => 0) 0 K f' f₀ = pairC p.h g' f') →
      ‖pairC p.h g f - pairC p.h g f₀‖ ≤ K₀ * (m₀ * R + S * (1 + Real.log (R / p.ρ)) + ε) *
        (1 + Real.log (R / p.ρ)) := by
  intro C Cg hC hCg
  obtain ⟨c₁, L, hc₁, hL, H⟩ := absorb_domain C Cg hC hCg
  have hL0 : 0 < L := by linarith
  refine ⟨c₁, 32 * L ^ 2, hc₁, by positivity, ?_⟩
  intro N _ κ _ _ p m₀ b R S ε Q K z hG hS hε _ f f₀ g g' hg hg' hz heq
  obtain ⟨h1, h2, h3, h4⟩ := H N κ p m₀ b R S Q K z hG hS
  have hp := hG.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hR : 0 < R := by linarith
  have hm := hS.guard.1
  have S0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hS.coeff.1
  have l2 := absorb_log hρ (r1.trans r2)
  set ℓ := 1 + Real.log (R / p.ρ)
  have hf : ∀ x ∉ Q, f x = 0 := fun x hx => (hz x hx).1
  set w : Site N → ℂ := fun x => f x - f₀ x with hw
  have hw0 : ∀ x ∉ Q, w x = 0 := fun x hx => by
    simp only [hw, (hz x hx).1, (hz x hx).2, sub_zero]
  set k := L * (m₀ * R + S * ℓ + ε) with hk
  have k0 : 0 < k := by
    have : 0 < m₀ * R := by positivity
    positivity
  have Df := absorb_bond_nonneg f
  have Dw := absorb_bond_nonneg w
  -- the two forms at the same functions
  have diff : ∀ u : Site N → ℂ, (∀ x ∉ Q, u x = 0) →
      ‖p.sparseForm p.V z ε K u f - p.sparseForm (fun _ => 0) (fun _ => 0) 0 K u f‖ ≤
        k * (bondOn Set.univ u + bondOn Set.univ f) := by
    intro u hu
    have a := h2 u f hu hf
    have b' : ‖(ε : ℂ) * Complex.I * ((p.h : ℂ) ^ 2 * ∑ x, u x * f x)‖ ≤
        ε * (bondOn Set.univ u + bondOn Set.univ f) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hε]
      refine mul_le_mul_of_nonneg_left ?_ hε
      exact (absorb_mass_pair p.h u f).trans (add_le_add (h3 u hu).1 (h3 f hf).1)
    have e : p.sparseForm p.V z ε K u f - p.sparseForm (fun _ => 0) (fun _ => 0) 0 K u f =
        ((p.h : ℂ) ^ 2 * (∑ x, u x * ((p.V x : ℂ) * f x)) +
          ∑ l, z l * (pairC p.h (p.e l) u * pairC p.h (p.e l) f)) -
            (ε : ℂ) * Complex.I * ((p.h : ℂ) ^ 2 * ∑ x, u x * f x) := by
      rw [absorb_form p hh.ne', absorb_form p hh.ne']
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        sub_zero]
      ring
    have Du := absorb_bond_nonneg u
    set T := bondOn Set.univ u + bondOn Set.univ f
    have T0 : 0 ≤ T := by positivity
    have c : ε * T ≤ L * ε * T := by
      have : 1 * (ε * T) ≤ L * (ε * T) := by gcongr
      linarith
    rw [e]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ L * (m₀ * R + S * ℓ) * T + L * ε * T := add_le_add a (b'.trans c)
      _ = _ := by rw [hk]; ring
  -- the difference against the first solution
  have cmp : bondOn Set.univ w ≤ 64 * k ^ 2 * bondOn Set.univ f := by
    set τ := 1 / (8 * k) with hτ
    have τ0 : 0 < τ := by positivity
    have hu : ∀ x ∉ Q, (τ : ℂ) * star (w x) = 0 := fun x hx => by
      rw [hw0 x hx, star_zero, mul_zero]
    have a := absorb_coercive p hh.ne' (fun _ => 0) (fun _ => 0) le_rfl K w (by
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        norm_zero]
      positivity)
    have e : (τ : ℂ) * p.sparseForm (fun _ => 0) (fun _ => 0) 0 K (fun x => star (w x)) w =
        -(p.sparseForm p.V z ε K (fun x => (τ : ℂ) * star (w x)) f -
          p.sparseForm (fun _ => 0) (fun _ => 0) 0 K (fun x => (τ : ℂ) * star (w x)) f) := by
      rw [← absorb_form_smul, hw, absorb_form_sub, (heq _ hu).1, (heq _ hu).2]
      ring
    have d := diff _ hu
    rw [absorb_bond_mul, absorb_bond_star, Complex.norm_real, Real.norm_eq_abs, sq_abs] at d
    have b1 := absorb_rotate_le
      ((τ : ℂ) * p.sparseForm (fun _ => 0) (fun _ => 0) 0 K (fun x => star (w x)) w)
    rw [e, norm_neg, ← e, mul_left_comm, Complex.re_ofReal_mul] at b1
    have b2 := (abs_le.1 (b1.trans d)).2
    have kk : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) w‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Patch.sparseSq] at a
    have b3 : τ * bondOn Set.univ w ≤
        4 * (k * (τ ^ 2 * bondOn Set.univ w + bondOn Set.univ f)) := by
      have := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right kk : bondOn Set.univ w ≤ _).trans a) τ0.le
      linarith
    have b4 : 4 * (k * (τ ^ 2 * bondOn Set.univ w)) = τ * bondOn Set.univ w / 2 := by
      rw [hτ]; field_simp; ring
    have b5 : τ * bondOn Set.univ w ≤ 8 * k * bondOn Set.univ f := by linarith
    rw [hτ, one_div, inv_mul_le_iff₀ (by positivity)] at b5
    linarith
  -- the first solution
  have sol : bondOn Set.univ f ≤ 16 * (L * ℓ) := by
    have a := h4 ε hε f hf
    rw [(heq _ fun x hx => by rw [hf x hx, star_zero]).1, absorb_pair_star] at a
    have b1 := (abs_le.1 (absorb_rotate_le (star (pairC p.h g' f)))).2
    rw [norm_star] at b1
    have b2 := h1 g' f hg' hf
    have kk : 0 ≤ ∑ l ∈ K, ‖pairC p.h (p.e l) f‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Patch.sparseSq] at a
    have b3 : bondOn Set.univ f ≤ 4 * ‖pairC p.h g' f‖ := by linarith
    rcases Df.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ h0
      have := pow_le_pow_left₀ Df b3 2
      nlinarith
  have e : pairC p.h g f - pairC p.h g f₀ = pairC p.h g w := by
    simp only [pairC, hw, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc ‖pairC p.h g w‖ ^ 2 ≤ L * ℓ * bondOn Set.univ w := h1 g w hg hw0
    _ ≤ L * ℓ * (64 * k ^ 2 * (16 * (L * ℓ))) := by gcongr; exact cmp.trans (by gcongr)
    _ = _ := by rw [hk]; ring

end AndersonEdge.Readings
