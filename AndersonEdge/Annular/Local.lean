module

public import AndersonEdge.Annular.Conjugate
public import AndersonEdge.Annular.Mean
public import AndersonEdge.Packet.Space

/-!
# Local norms, the gauge, and the statements of the annular lemma

The local norms and the pencil `𝒫` of §21.1 [sub:propagate-1], the two bounds of Lemma 20
[lem:annular] as properties of one gauge, the Hölder bound of the gauge, and the second equation in
(21.11) [eq:W33].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-- The point mass `δ_z^h = h⁻² 1_{z}` of §21.1 [sub:propagate-1]. -/
def pointMass (h : ℝ) (z x : Site N) : ℂ := if x = z then ((h : ℂ) ^ 2)⁻¹ else 0

/-- The pencil `𝒫 = L - m₀ - Z` of §21.1 [sub:propagate-1], with the factor `ζ` of the shift in
the first direction; `ζ = 1` is the periodic pencil, and `m₀ = d/h²` in the paper. -/
def annPen (h : ℝ) (ζ : ℂ) (m₀ : ℝ) (Z : Site N → ℝ) (g : Site N → ℂ) (x : Site N) : ℂ :=
  annLap h ζ g x - ((m₀ + Z x : ℝ) : ℂ) * g x

/-- The factor `ζ^{x₁ - o₁}` with the centred first coordinate; at `ζ = e^{-τh + iπh/R}` it is the
exponential weight of slope `τ` about `o` in §21.6 [sub:propagate-6]. -/
def shiftPow (ζ : ℂ) (o x : Site N) : ℂ := ζ ^ (Packet.cen (x - o)).1

/-- `‖f‖²` in second norm on the ball of radius `r` about `a`, with mass `h²` per site. -/
def ballSq (h : ℝ) (a : Site N) (r : ℝ) (f : Site N → ℂ) : ℝ :=
  h ^ 2 * ∑ x with h * torusDist a x ≤ r, ‖f x‖ ^ 2

/-- `‖f‖²` in second norm on the annulus `r₁ ≤ |x - a| ≤ r₂`. -/
def ringSq (h : ℝ) (a : Site N) (r₁ r₂ : ℝ) (f : Site N → ℂ) : ℝ :=
  h ^ 2 * ∑ x with r₁ ≤ h * torusDist a x ∧ h * torusDist a x ≤ r₂, ‖f x‖ ^ 2

/-- `‖∇_h f‖²` in second norm on the ball of radius `r` about `a`; the mass and the mesh cancel. -/
def ballGrad (h : ℝ) (a : Site N) (r : ℝ) (f : Site N → ℂ) : ℝ :=
  ∑ x with h * torusDist a x ≤ r, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2)

/-- The fourth power of the fourth norm of the first differences is at most `K` on unit squares
(Lemma 20 [lem:annular]). -/
def GradLoc (K h : ℝ) (Y : Site N → ℝ) : Prop :=
  ∀ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1,
    (((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4) ≤ K

/-- The squared second norm of the potential is at most `K` on unit squares, as in (21.10)
[eq:W32]. -/
def PotLoc (K h : ℝ) (q : Site N → ℝ) : Prop :=
  ∀ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1, q x ^ 2 ≤ K

/-- The bond expansion of §21.3 [sub:propagate-3] with the potential `q` of (21.10) [eq:W32], for
every shift; at `ζ = 1` it is the first equation in (21.11) [eq:W33]. -/
def BondExp (h m₀ : ℝ) (Y Z q : Site N → ℝ) : Prop :=
  ∀ (ζ : ℂ) (g : Site N → ℂ) (x : Site N), conjOp h ζ m₀ Y Z g x =
    annDiv h ζ (fun x => Real.exp (Y x + Y (x + (1, 0))))
      (fun x => Real.exp (Y x + Y (x + (0, 1)))) g x - ((Real.exp (2 * Y x) * q x : ℝ) : ℂ) * g x

/-- The drift `Σ_e b_e ∂_e w` over the four directions, `b_e = (e^{Y(x+he) - Y(x)} - 1)/h`,
in (21.11) [eq:W33]. -/
def drift (h : ℝ) (Y : Site N → ℝ) (w : Site N → ℂ) (x : Site N) : ℂ :=
  nbrSum (fun a b => (((Real.exp (Y b - Y a) - 1) / h : ℝ) : ℂ) * ((w b - w a) / (h : ℂ))) x

/-- `w = e^{-Y} v` (§21.4 [sub:propagate-4]). -/
def unGauge (Y : Site N → ℝ) (v : Site N → ℂ) (x : Site N) : ℂ := (Real.exp (-Y x) : ℂ) * v x

/-- The right side of (21.1) [eq:W25], `s⁻¹ ‖v‖_{2,B(x,2s)} + s ‖f‖_{2,B(x,2s)}`. -/
def dataNorm (h s : ℝ) (x : Site N) (v f : Site N → ℂ) : ℝ :=
  s⁻¹ * Real.sqrt (ballSq h x (2 * s) v) + s * Real.sqrt (ballSq h x (2 * s) f)

/-- (21.1) [eq:W25] with constant `C`, in the original coordinates: the supremum, the Hölder
seminorm of exponent `1/2` at scale `s`, and the gradients of `e^{-Y} v` and of `v`. -/
structure InteriorOK (C h s : ℝ) (x : Site N) (Y : Site N → ℝ) (v f : Site N → ℂ) : Prop where
  /-- The supremum. -/
  sup : ∀ y, h * torusDist x y ≤ s → ‖v y‖ ≤ C * dataNorm h s x v f
  /-- The Hölder seminorm at scale `s`. -/
  holder : ∀ y y', h * torusDist x y ≤ s → h * torusDist x y' ≤ s →
    ‖v y - v y'‖ ≤ C * dataNorm h s x v f * Real.sqrt (h * torusDist y y' / s)
  /-- The gradient of `e^{-Y} v`. -/
  grad : ballGrad h x s (unGauge Y v) ≤ (C * dataNorm h s x v f) ^ 2
  /-- The gradient of `v`. -/
  grad' : ballGrad h x s v ≤ (C * dataNorm h s x v f) ^ 2

/-- The right side of (21.2) [eq:W26], `‖v‖_{2,{r-3 ≤ |x-a| ≤ r+3}} + ‖f‖_{2,B(a,r+4)}`. -/
def ringNorm (h : ℝ) (a : Site N) (r : ℝ) (v f : Site N → ℂ) : ℝ :=
  Real.sqrt (ringSq h a (r - 3) (r + 3) v) + Real.sqrt (ballSq h a (r + 4) f)

/-- The two statements of Lemma 20 [lem:annular] and the bounds of its gauge, for one field `Z` and
one gauge `Y`, simultaneously in all data. The factors of (21.2) [eq:W26] are explicit. -/
structure AnnGood (C h u m₀ : ℝ) (Y Z : Site N → ℝ) : Prop where
  /-- The gauge is bounded by one. -/
  sup : ∀ x, |Y x| ≤ 1
  /-- The Hölder bound of the gauge. -/
  holder : ∀ x y, |Y x - Y y| ≤ C * Real.sqrt (h * torusDist x y)
  /-- The fourth norm of the first differences of the gauge. -/
  grad : GradLoc C h Y
  /-- (21.1) [eq:W25]. -/
  interior : ∀ (x : Site N) (s : ℝ) (v f : Site N → ℂ), 100 * h ≤ s → s ≤ 1 →
    (∀ y, h * torusDist x y ≤ 2 * s → annPen h 1 m₀ Z v y = f y) → InteriorOK C h s x Y v f
  /-- (21.2) [eq:W26], the amplitude of a source inside. -/
  source : ∀ (a z : Site N) (r : ℝ) (b : ℂ) (v f : Site N → ℂ), 10 ≤ r → 8 * r ≤ h * N →
    h * torusDist a z ≤ r - 4 →
    (∀ x, h * torusDist a x ≤ r + 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    ‖b‖ ≤ C * Real.sqrt (h * N) * Real.exp (2 * r) * ringNorm h a r v f
  /-- (21.2) [eq:W26], the value at the centre. -/
  value : ∀ (a z : Site N) (r : ℝ) (b : ℂ) (v f : Site N → ℂ), 10 ≤ r → 8 * r ≤ h * N →
    4 ≤ |h * torusDist a z - r| ∨ b = 0 →
    (∀ x, h * torusDist a x ≤ r + 4 → annPen h 1 m₀ Z v x = b * pointMass h z x + f x) →
    ‖v a‖ ≤ C * u * Real.sqrt (h * N) * Real.exp (3 * r) * ringNorm h a r v f

/-- The mesh is small for `d ≤ d₀` and large `u`: the hypothesis on `d₀` in Lemma 20
[lem:annular]. -/
theorem mesh_small {h₀ : ℝ} (hh : 0 < h₀) : ∃ d₀ u₀ : ℝ, 0 < d₀ ∧ ∀ M d : ℝ, 1 ≤ M → 0 ≤ d →
    d ≤ d₀ → u₀ ≤ edgeU M (4 - d) → Real.sqrt (edgeU M (4 - d) / M) ≤ h₀ := by
  refine ⟨min (h₀ ^ 2 / 2) 1, 2 / h₀ ^ 4, lt_min (by positivity) one_pos,
    fun M d hM hd hd' hu => ?_⟩
  have hM0 : 0 < M := by linarith
  have hd1 : d ≤ 1 := hd'.trans (min_le_right _ _)
  have hd2 : d ≤ h₀ ^ 2 / 2 := hd'.trans (min_le_left _ _)
  have he : edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) := by
    rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
  have hpi := Real.two_le_pi
  have hlog : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
  have hl1 : Real.log M / (4 * Real.pi) ≤ M := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hMd : M * d ≤ M := by nlinarith
  have hbig : (1 / h₀ ^ 2) ^ 2 ≤ M := by
    have h1 : (1 / h₀ ^ 2) ^ 2 = 2 / h₀ ^ 4 / 2 := by
      field_simp
    linarith
  have hs : 1 / h₀ ^ 2 ≤ Real.sqrt M := (Real.le_sqrt (by positivity) hM0.le).mpr hbig
  have hs2 : 1 ≤ h₀ ^ 2 * Real.sqrt M := by
    have := mul_le_mul_of_nonneg_left hs (sq_nonneg h₀)
    rwa [mul_one_div_cancel (pow_ne_zero 2 hh.ne')] at this
  have hlog2 : Real.log M ≤ 2 * Real.sqrt M := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hM0)
    rw [Real.log_sqrt hM0.le] at this
    linarith
  have hsM : Real.sqrt M ≤ h₀ ^ 2 * M := by
    have h1 := mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg M)
    rwa [one_mul, mul_assoc, Real.mul_self_sqrt hM0.le] at h1
  have hl2 : Real.log M / (4 * Real.pi) ≤ h₀ ^ 2 / 2 * M := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : h₀ ^ 2 / 2 * M * 8 ≤ h₀ ^ 2 / 2 * M * (4 * Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [Real.sqrt_nonneg M]
  refine Real.sqrt_le_iff.mpr ⟨hh.le, ?_⟩
  rw [he, div_le_iff₀ hM0]
  nlinarith [mul_le_mul_of_nonneg_left hd2 hM0.le]

/-- The local bounds of (21.6) [eq:W30] contain the bound of the first differences. -/
theorem gradLoc_of_corrLoc {K h u : ℝ} {Y : Site N → ℝ} (hY : CorrLoc K h u Y) : GradLoc K h Y := by
  intro a
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg h))
    (hY a)
  nlinarith [sq_nonneg (u * Y x), sq_nonneg (corrQ h Y x)]

/-! ### Arcs and square boxes on the torus -/

/-- Two residues at cyclic distance at most `n` lie on one arc of `n + 1` consecutive residues. -/
private lemma local_arc {s t : ZMod N} {n : ℕ} (h : cyclicDist s t ≤ n) :
    ∃ c : ZMod N, ∃ i ≤ n, ∃ j ≤ n, s = c + (i : ZMod N) ∧ t = c + (j : ZMod N) := by
  unfold cyclicDist at h
  rcases min_le_iff.mp h with h1 | h1
  · refine ⟨t, (s - t).val, h1, 0, Nat.zero_le _, ?_, by simp⟩
    rw [ZMod.natCast_zmod_val]
    ring
  · refine ⟨s, 0, Nat.zero_le _, (t - s).val, h1, by simp, ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring

omit [NeZero N] in
/-- Two points of an arc of `n + 1` consecutive residues are at cyclic distance at most `n`. -/
private lemma local_arc_dist (c : ZMod N) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ n := by
  unfold cyclicDist
  rcases le_total i j with h | h
  · refine (min_le_right _ _).trans ?_
    rw [show c + (j : ZMod N) - (c + (i : ZMod N)) = ((j - i : ℕ) : ZMod N) by
      rw [Nat.cast_sub h]; ring, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · refine (min_le_left _ _).trans ?_
    rw [show c + (i : ZMod N) - (c + (j : ZMod N)) = ((i - j : ℕ) : ZMod N) by
      rw [Nat.cast_sub h]; ring, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- A cyclic distance is at most half of the side. -/
private lemma local_cyc_half (s t : ZMod N) : 2 * cyclicDist s t ≤ N := by
  unfold cyclicDist
  rw [show t - s = -(s - t) by ring, ZMod.neg_val]
  have := ZMod.val_lt (s - t)
  split_ifs with h0
  · simp [h0]
  · omega

omit [NeZero N] in
/-- The sites of a rectangle. -/
private lemma local_mem_box {a p : Site N} {m₁ m₂ : ℕ} :
    p ∈ Packet.latBox a m₁ m₂ ↔
      ∃ i < m₁, ∃ j < m₂, p = (a.1 + (i : ZMod N), a.2 + (j : ZMod N)) := by
  simp only [Packet.latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

omit [NeZero N] in
/-- A square box of side at most `N` has `m²` sites. -/
private lemma local_card_box (a : Site N) {m : ℕ} (hm : m ≤ N) :
    (Packet.latBox a m m).card = m * m := by
  unfold Packet.latBox
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨i, j⟩ h1 ⟨k, l⟩ h2 he
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at h1 h2
  simp only [Prod.mk.injEq] at he
  have e : ∀ {k l : ℕ}, k < m → l < m → (k : ZMod N) = (l : ZMod N) → k = l := by
    intro k l hk hl h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hk.trans_le hm), ZMod.val_cast_of_lt (hl.trans_le hm)] at this
  exact Prod.ext (e h1.1 h2.1 (add_left_cancel he.1)) (e h1.2 h2.2 (add_left_cancel he.2))

omit [NeZero N] in
/-- A box with shifted corner that stays inside a box. -/
private lemma local_sub_box (a : Site N) {m m' i₀ j₀ : ℕ} (hi : i₀ + m' ≤ m) (hj : j₀ + m' ≤ m) :
    Packet.latBox (a.1 + (i₀ : ZMod N), a.2 + (j₀ : ZMod N)) m' m' ⊆ Packet.latBox a m m := by
  intro p hp
  obtain ⟨i, hi', j, hj', rfl⟩ := local_mem_box.mp hp
  refine local_mem_box.mpr ⟨i₀ + i, by omega, j₀ + j, by omega, ?_⟩
  simp only [Nat.cast_add, add_assoc]

/-! ### The Morrey inequality on the grid (§21.3 [sub:propagate-3]) -/

/-- The means over a square box and over a sub-box of at least half the side differ by at most
the Dirichlet energy of the box, by the Poincaré inequality of §45.3. -/
private lemma local_mean_step : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a b : Site N) (m m' : ℕ)
    (Y : Site N → ℝ), 1 ≤ m' → m ≤ N → m ≤ 2 * m' → m' ≤ m →
    Packet.latBox b m' m' ⊆ Packet.latBox a m m →
    ((∑ x ∈ Packet.latBox a m m, Y x) / ((m : ℝ) * m) -
        (∑ x ∈ Packet.latBox b m' m', Y x) / ((m' : ℝ) * m')) ^ 2 ≤
      C * Packet.gradOn (Packet.latBox a m m) Y := by
  obtain ⟨C, hC, H⟩ := Packet.box_poincare (1 / 9) (by norm_num)
  refine ⟨C, hC, fun N _ a b m m' Y h1 hN hm2 hm' hsub => ?_⟩
  set B := Packet.latBox a m m with hB
  set B' := Packet.latBox b m' m' with hB'
  set μ := (∑ x ∈ B', Y x) / ((m' : ℝ) * m') with hμ
  have hm'0 : (0 : ℝ) < m' := by exact_mod_cast h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1.trans hm'
  have hcard : (B.card : ℝ) = (m : ℝ) * m := by
    rw [hB, local_card_box a hN, Nat.cast_mul]
  have hcard' : (B'.card : ℝ) = (m' : ℝ) * m' := by
    rw [hB', local_card_box b (hm'.trans hN), Nat.cast_mul]
  have hind : ∀ F : Site N → ℝ, ∑ x ∈ B, (if x ∈ B' then (1 : ℝ) else 0) * F x =
      ∑ x ∈ B', F x := by
    intro F
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  have hmean : (1 / 9 : ℝ) * ((m : ℝ) * m) ≤ ∑ x ∈ B, (if x ∈ B' then (1 : ℝ) else 0) := by
    have h2 := hind fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h2
    rw [h2, hcard']
    have h3 : (m : ℝ) ≤ 2 * m' := by exact_mod_cast hm2
    nlinarith
  have hzero : ∑ x ∈ B, (if x ∈ B' then (1 : ℝ) else 0) * (Y x - μ) = 0 := by
    rw [hind fun x => Y x - μ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard', hμ]
    field_simp
    ring
  have hP := H N a m m (h1.trans hm') (h1.trans hm') hN hN (by omega) (by omega)
    (fun x => if x ∈ B' then (1 : ℝ) else 0) (fun x => Y x - μ)
    (fun x => by split_ifs <;> norm_num) hmean hzero
  have hgrad : Packet.gradOn B (fun x => Y x - μ) = Packet.gradOn B Y := by
    simp only [Packet.gradOn, sub_sub_sub_cancel_right]
  rw [← hB, hgrad] at hP
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun x => Y x - μ)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [hcard] at hCS
  have hsum : ∑ x ∈ B, (Y x - μ) = (m : ℝ) * m * ((∑ x ∈ B, Y x) / ((m : ℝ) * m) - μ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  rw [hsum] at hCS
  have hmm : (0 : ℝ) < (m : ℝ) * m := mul_pos hm0 hm0
  refine le_of_mul_le_mul_left ?_ (mul_pos hmm hmm)
  calc (m : ℝ) * m * ((m : ℝ) * m) * ((∑ x ∈ B, Y x) / ((m : ℝ) * m) - μ) ^ 2
      = ((m : ℝ) * m * ((∑ x ∈ B, Y x) / ((m : ℝ) * m) - μ)) ^ 2 := by ring
    _ ≤ (m : ℝ) * m * ∑ x ∈ B, (Y x - μ) ^ 2 := hCS
    _ ≤ (m : ℝ) * m * (C * ((m : ℝ) * m) * Packet.gradOn B Y) :=
        mul_le_mul_of_nonneg_left hP hmm.le
    _ = (m : ℝ) * m * ((m : ℝ) * m) * (C * Packet.gradOn B Y) := by ring

/-- On a square box inside a unit ball the energy is at most `√2 K^{1/2} h m`, by the
Cauchy--Schwarz inequality. -/
private lemma local_gradOn_le {h K : ℝ} {Y : Site N → ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hY : GradLoc K h Y) (c a : Site N) {m : ℕ} (hm : m ≤ N)
    (hball : ∀ p ∈ Packet.latBox a m m, h * torusDist c p ≤ 1) :
    Packet.gradOn (Packet.latBox a m m) Y ≤ Real.sqrt 2 * Real.sqrt K * (h * m) := by
  set B := Packet.latBox a m m with hB
  set F := fun x => (Y (x + (1, 0)) - Y x) ^ 2 + (Y (x + (0, 1)) - Y x) ^ 2 with hF
  set G := fun x => (Y (x + (1, 0)) - Y x) ^ 4 + (Y (x + (0, 1)) - Y x) ^ 4 with hG
  have h1 : Packet.gradOn B Y ≤ ∑ x ∈ B, F x := by
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;>
      split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  have hG0 : ∀ x, 0 ≤ G x := fun x => by simp only [hG]; positivity
  have h2 : ∑ x ∈ B, G x ≤ h ^ 2 * K := by
    have h3 : h ^ 2 * ∑ x with h * torusDist c x ≤ 1,
        (((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4) ≤ K := hY c
    have h4 : h ^ 2 * ∑ x with h * torusDist c x ≤ 1,
        (((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4) =
        (∑ x with h * torusDist c x ≤ 1, G x) / h ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hG]
      field_simp
    rw [h4, div_le_iff₀ (by positivity), mul_comm] at h3
    refine le_trans ?_ h3
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun x _ _ => hG0 x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hball p hp⟩
  have h5 : ∑ x ∈ B, F x ^ 2 ≤ 2 * (h ^ 2 * K) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 zero_le_two)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [hF, hG]
    nlinarith [sq_nonneg ((Y (x + (1, 0)) - Y x) ^ 2 - (Y (x + (0, 1)) - Y x) ^ 2)]
  have h6 := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) F
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h6
  have hcard : (B.card : ℝ) = (m : ℝ) * m := by rw [hB, local_card_box a hm, Nat.cast_mul]
  rw [hcard] at h6
  have h7 : (∑ x ∈ B, F x) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt K * (h * m)) ^ 2 := by
    refine (h6.trans (mul_le_mul_of_nonneg_left h5 (by positivity))).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hK]
    ring
  have h8 : 0 ≤ ∑ x ∈ B, F x := Finset.sum_nonneg fun x _ => by simp only [hF]; positivity
  exact h1.trans ((sq_le_sq₀ h8 (by positivity)).mp h7)

omit [NeZero N] in
/-- The mean over a square box against the value at one of its sites: halving the side down to one
site gives a geometric series. -/
private lemma local_chain {Y : Site N → ℝ} {D : ℝ} (hD : 0 ≤ D) (a : Site N) (M : ℕ)
    (hstep : ∀ (b b' : Site N) (m m' : ℕ), 1 ≤ m' → m ≤ M → m ≤ 2 * m' → m' ≤ m →
      Packet.latBox b m m ⊆ Packet.latBox a M M →
      Packet.latBox b' m' m' ⊆ Packet.latBox b m m →
      |(∑ x ∈ Packet.latBox b m m, Y x) / ((m : ℝ) * m) -
        (∑ x ∈ Packet.latBox b' m' m', Y x) / ((m' : ℝ) * m')| ≤ D * Real.sqrt m) :
    ∀ (m : ℕ) (b : Site N), 1 ≤ m → m ≤ M → Packet.latBox b m m ⊆ Packet.latBox a M M →
      ∀ p ∈ Packet.latBox b m m,
      |(∑ x ∈ Packet.latBox b m m, Y x) / ((m : ℝ) * m) - Y p| ≤ 5 * D * Real.sqrt (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro b hm hmM hsub p hp
    obtain ⟨i, hi, j, hj, rfl⟩ := local_mem_box.mp hp
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have h1 : m = 1 := by omega
      subst h1
      have i0 : i = 0 := by omega
      have j0 : j = 0 := by omega
      have hb : Packet.latBox b 1 1 = {b} := by
        simp [Packet.latBox]
      simp [hb, i0, j0]
    · set m' := (m + 1) / 2 with hm'
      set i₀ := if i < m' then 0 else m - m' with hi₀
      set j₀ := if j < m' then 0 else m - m' with hj₀
      set b' : Site N := (b.1 + (i₀ : ZMod N), b.2 + (j₀ : ZMod N)) with hb'
      have hm'1 : 1 ≤ m' := by omega
      have hm'2 : m ≤ 2 * m' := by omega
      have hm'm : m' < m := by omega
      have hi₀m : i₀ + m' ≤ m := by rw [hi₀]; split_ifs <;> omega
      have hj₀m : j₀ + m' ≤ m := by rw [hj₀]; split_ifs <;> omega
      have hsub' : Packet.latBox b' m' m' ⊆ Packet.latBox b m m := local_sub_box b hi₀m hj₀m
      have hii : i₀ ≤ i ∧ i - i₀ < m' := by rw [hi₀]; split_ifs <;> omega
      have hjj : j₀ ≤ j ∧ j - j₀ < m' := by rw [hj₀]; split_ifs <;> omega
      have hp' : (b.1 + (i : ZMod N), b.2 + (j : ZMod N)) ∈ Packet.latBox b' m' m' := by
        refine local_mem_box.mpr ⟨i - i₀, hii.2, j - j₀, hjj.2, ?_⟩
        simp only [hb', Nat.cast_sub hii.1, Nat.cast_sub hjj.1, add_add_sub_cancel]
      have h3 := hstep b b' m m' hm'1 hmM hm'2 hm'm.le hsub hsub'
      have h4 := ih m' hm'm b' hm'1 (hm'm.le.trans hmM) (hsub'.trans hsub) _ hp'
      refine (abs_sub_le _ ((∑ x ∈ Packet.latBox b' m' m', Y x) / ((m' : ℝ) * m')) _).trans
        ((add_le_add h3 h4).trans ?_)
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast h2
      have hm'R : 2 * (m' : ℝ) ≤ m + 1 := by
        have : 2 * m' ≤ m + 1 := by omega
        exact_mod_cast this
      have h5 : Real.sqrt m ≤ Real.sqrt 2 * Real.sqrt (m - 1) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by linarith)
      have h6 : Real.sqrt 2 * Real.sqrt (m' - 1) ≤ Real.sqrt (m - 1) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by linarith)
      set s := Real.sqrt 2 with hs
      have hs2 : s * s = 2 := Real.mul_self_sqrt zero_le_two
      have hs1 : 7 / 5 ≤ s := (Real.le_sqrt (by norm_num) zero_le_two).mpr (by norm_num)
      set t := Real.sqrt (m - 1) with ht
      have ht0 : 0 ≤ t := Real.sqrt_nonneg _
      refine le_of_mul_le_mul_left ?_ (show 0 < s by linarith)
      have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (show 0 ≤ s by linarith) hD)
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hD)
      nlinarith [mul_nonneg (mul_nonneg hD ht0) (sub_nonneg.mpr hs1)]

/-- The `C^{1/2}` bound of the gauge in Lemma 20 [lem:annular] from the fourth norm of its first
differences, with the constant of the Morrey inequality on the grid (§21.3 [sub:propagate-3]). -/
theorem gauge_holder : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h K : ℝ) (Y : Site N → ℝ), 0 < h →
    h ≤ 1 → 1 ≤ h * N → 0 ≤ K → GradLoc K h Y → ∀ x y : Site N, h * torusDist x y ≤ 1 →
      |Y x - Y y| ≤ C * K ^ (1 / 4 : ℝ) * Real.sqrt (h * torusDist x y) := by
  obtain ⟨C, hC, Hstep⟩ := local_mean_step
  refine ⟨10 * Real.sqrt (C * Real.sqrt 2), by positivity,
    fun N _ h K Y hh _ _ hK hY x y hxy => ?_⟩
  set n := torusDist x y with hn
  have h1x : cyclicDist x.1 y.1 ≤ n := le_max_left _ _
  have h2x : cyclicDist x.2 y.2 ≤ n := le_max_right _ _
  obtain ⟨a1, i1, hi1, k1, hk1, ex1, ey1⟩ := local_arc h1x
  obtain ⟨a2, i2, hi2, k2, hk2, ex2, ey2⟩ := local_arc h2x
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have i1z : i1 = 0 := by omega
    have i2z : i2 = 0 := by omega
    have k1z : k1 = 0 := by omega
    have k2z : k2 = 0 := by omega
    have e : x = y := by
      refine Prod.ext ?_ ?_
      · rw [ex1, ey1, i1z, k1z]
      · rw [ex2, ey2, i2z, k2z]
    rw [e, sub_self, abs_zero]
    positivity
  have hnN : n + 1 ≤ N := by
    have h3 := local_cyc_half x.1 y.1
    have h4 := local_cyc_half x.2 y.2
    have h5 : 2 * n ≤ N := by
      rcases max_cases (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) with ⟨e, _⟩ | ⟨e, _⟩
      all_goals
        have : n = max (cyclicDist x.1 y.1) (cyclicDist x.2 y.2) := hn
        omega
    omega
  set a : Site N := (a1, a2) with ha
  have hx : x ∈ Packet.latBox a (n + 1) (n + 1) :=
    local_mem_box.mpr ⟨i1, by omega, i2, by omega, Prod.ext ex1 ex2⟩
  have hy : y ∈ Packet.latBox a (n + 1) (n + 1) :=
    local_mem_box.mpr ⟨k1, by omega, k2, by omega, Prod.ext ey1 ey2⟩
  have hball : ∀ p ∈ Packet.latBox a (n + 1) (n + 1), h * torusDist x p ≤ 1 := by
    intro p hp
    obtain ⟨i, hi, j, hj, rfl⟩ := local_mem_box.mp hp
    have h3 : torusDist x (a.1 + (i : ZMod N), a.2 + (j : ZMod N)) ≤ n := by
      refine max_le ?_ ?_
      · rw [ex1]
        exact local_arc_dist a1 hi1 (by omega)
      · rw [ex2]
        exact local_arc_dist a2 hi2 (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hh.le) hxy
  set D := Real.sqrt (C * (Real.sqrt 2 * Real.sqrt K * h)) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hchain := local_chain (Y := Y) hD0 a (n + 1) (fun b b' m m' h1 hm hm2 hm' hsub hsub' => by
    have hmN : m ≤ N := hm.trans hnN
    have h3 := Hstep N b b' m m' Y h1 hmN hm2 hm' hsub'
    have h4 := local_gradOn_le hh hK hY x b hmN fun p hp => hball p (hsub hp)
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 hC.le)
    refine (Real.abs_le_sqrt h5).trans (le_of_eq ?_)
    rw [hD, show C * (Real.sqrt 2 * Real.sqrt K * (h * m)) =
      C * (Real.sqrt 2 * Real.sqrt K * h) * m by ring]
    exact Real.sqrt_mul (by positivity) _) (n + 1) a (by omega) le_rfl subset_rfl
  have h3 := hchain x hx
  have h4 := hchain y hy
  rw [abs_sub_comm] at h3
  have h5 := (abs_sub_le (Y x) _ (Y y)).trans (add_le_add h3 h4)
  have h6 : (((n + 1 : ℕ) : ℝ) - 1) = n := by push_cast; ring
  rw [h6] at h5
  refine h5.trans (le_of_eq ?_)
  have h7 : K ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt K) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hK]
    norm_num
  have h8 : D = Real.sqrt (C * Real.sqrt 2) * Real.sqrt (Real.sqrt K) * Real.sqrt h := by
    rw [hD, show C * (Real.sqrt 2 * Real.sqrt K * h) = C * Real.sqrt 2 * Real.sqrt K * h by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [h7, h8, Real.sqrt_mul hh.le]
  ring

/-- The divergence form divided by `e^{2Y}` is the Laplacian with a drift: the passage from the
first to the second equation in (21.11) [eq:W33]. -/
theorem drift_form {h : ℝ} (hh : h ≠ 0) (Y : Site N → ℝ) (w : Site N → ℂ) (x : Site N) :
    annDiv h 1 (fun x => Real.exp (Y x + Y (x + (1, 0))))
        (fun x => Real.exp (Y x + Y (x + (0, 1)))) w x =
      (Real.exp (2 * Y x) : ℂ) * (annLap h 1 w x - drift h Y w x) := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hY : (Real.exp (Y x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [annDiv, annLap, drift, nbrSum, sub_add_cancel, Real.exp_add, Real.exp_sub, two_mul,
    inv_one, one_mul]
  push_cast
  field_simp
  ring

/-- The second equation in (21.11) [eq:W33] for `w = e^{-Y} v`, at every site. -/
theorem drift_equation {h m₀ : ℝ} (hh : h ≠ 0) {Y Z q : Site N → ℝ} (hq : BondExp h m₀ Y Z q)
    (v : Site N → ℂ) (x : Site N) :
    annLap h 1 (unGauge Y v) x - drift h Y (unGauge Y v) x - ((q x : ℝ) : ℂ) * unGauge Y v x =
      (Real.exp (-Y x) : ℂ) * annPen h 1 m₀ Z v x := by
  have h1 := hq 1 (unGauge Y v) x
  rw [drift_form hh] at h1
  have e : ∀ y, (Real.exp (Y y) : ℂ) * unGauge Y v y = v y := fun y => by
    rw [unGauge, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have h2 : conjOp h 1 m₀ Y Z (unGauge Y v) x = (Real.exp (Y x) : ℂ) * annPen h 1 m₀ Z v x := by
    simp only [conjOp, e, annPen]
  rw [h2] at h1
  have hne : (Real.exp (2 * Y x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  apply mul_left_cancel₀ hne
  have h3 : (Real.exp (2 * Y x) : ℂ) * (Real.exp (-Y x) : ℂ) = (Real.exp (Y x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [← mul_assoc, h3, h1]
  push_cast
  ring

end AndersonEdge.Annular
