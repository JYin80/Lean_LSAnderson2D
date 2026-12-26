module

public import AndersonEdge.Action.Lattice
public import AndersonEdge.Gs.Compact
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Compactness on the unit mesh

Lemma 14 [pt:compact] on the lattice at the unit mesh, existence of minimizers, their equation, and
the continuity of the infimum.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace AndersonEdge

/-! ### The unit mesh -/

/-- A vector is in `ℓ²` exactly when its squared norms are summable. -/
private lemma latcomp_memℓp {f : Plane → ℂ} : Memℓp f 2 ↔ Summable fun x => ‖f x‖ ^ 2 := by
  simpa using memℓp_gen_iff (f := f) (p := 2) (by norm_num)

/-- The kinetic energy at mesh one. -/
private lemma latcomp_kinetic (f : Plane → ℂ) : kinetic 1 f = latticeDirichlet f := by
  rw [kinetic, latticeDirichlet, one_pow, inv_one, one_mul]

/-- The quartic sum at mesh one. -/
private lemma latcomp_quart (f : Plane → ℂ) : meshQuart 1 f = ∑' x, ‖f x‖ ^ 4 := by
  rw [meshQuart, one_pow, inv_one, one_mul]

/-- The infimum at mesh one. -/
private lemma latcomp_rate (δ : ℝ) : meshRate 1 δ = latticeRate δ := by
  simpa using (meshRate_scale one_pos δ).1

/-- The quotient at mesh one. -/
private lemma latcomp_action (δ : ℝ) (f : Plane → ℂ) : meshAction 1 δ f = latticeAction δ f := by
  simpa using (meshRate_scale one_pos δ).2 f

/-- The infimum is positive. -/
private lemma latcomp_rate_pos {δ : ℝ} (hδ : 0 < δ) : 0 < latticeRate δ := by
  have h := (meshRate_bounds (h := 1) zero_le_one hδ).1
  rw [latcomp_rate] at h
  linarith

/-- The defining inequality of the infimum for a vector of any mass. -/
private lemma latcomp_defining {δ : ℝ} (hδ : 0 < δ) {f : Plane → ℂ}
    (hf : Summable fun x => ‖f x‖ ^ 2) :
    2 * latticeRate δ * ∑' x, ‖f x‖ ^ 4 ≤ (δ * mass f + latticeDirichlet f) ^ 2 := by
  have h := (meshRate_le one_pos hδ (latcomp_memℓp.2 hf)).2
  rwa [latcomp_rate, latcomp_quart, latcomp_kinetic] at h

/-- The mass is nonnegative. -/
private lemma latcomp_mass_nonneg (f : Plane → ℂ) : 0 ≤ mass f := tsum_nonneg fun _ => sq_nonneg _

/-- The form is nonnegative. -/
private lemma latcomp_dir_nonneg (f : Plane → ℂ) : 0 ≤ latticeDirichlet f :=
  tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The quartic sum is nonnegative. -/
private lemma latcomp_quart_nonneg (f : Plane → ℂ) : 0 ≤ ∑' x, ‖f x‖ ^ 4 :=
  tsum_nonneg fun _ => by positivity

/-- The square of a sum of two numbers. -/
private lemma latcomp_sq_add (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le

/-- The differences along a shift are square summable, with sum at most four times the mass. -/
private lemma latcomp_diff {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) (e : Plane) :
    (Summable fun x => ‖f (x + e) - f x‖ ^ 2) ∧
      ∑' x, ‖f (x + e) - f x‖ ^ 2 ≤ 4 * mass f := by
  have hs : Summable fun x => ‖f (x + e)‖ ^ 2 := hf.comp_injective (add_left_injective e)
  have hle : ∀ x, ‖f (x + e) - f x‖ ^ 2 ≤ 2 * (‖f (x + e)‖ ^ 2 + ‖f x‖ ^ 2) := fun x => by
    simpa [sub_eq_add_neg] using latcomp_sq_add (f (x + e)) (-f x)
  have hS := (hs.add hf).mul_left 2
  have h := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hS
  refine ⟨h, (h.tsum_le_tsum hle hS).trans_eq ?_⟩
  have he : ∑' x, ‖f (x + e)‖ ^ 2 = ∑' x, ‖f x‖ ^ 2 :=
    (Equiv.addRight e).tsum_eq fun x => ‖f x‖ ^ 2
  rw [tsum_mul_left, hs.tsum_add hf, he, mass]
  ring

/-- The form is the sum of the contributions of the two directions. -/
private lemma latcomp_dir_eq {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) :
    latticeDirichlet f =
      (∑' x, ‖f (x + (1, 0)) - f x‖ ^ 2) + ∑' x, ‖f (x + (0, 1)) - f x‖ ^ 2 :=
  (latcomp_diff hf _).1.tsum_add (latcomp_diff hf _).1

/-- Every value is bounded by the mass. -/
private lemma latcomp_le_mass {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) (x : Plane) :
    ‖f x‖ ^ 2 ≤ mass f :=
  hf.le_tsum x fun _ _ => sq_nonneg _

/-- If `|f|² ≤ c` everywhere, the fourth powers are summable with sum at most `c` times the
mass. -/
private lemma latcomp_quart_le {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) {c : ℝ}
    (hc : ∀ x, ‖f x‖ ^ 2 ≤ c) :
    (Summable fun x => ‖f x‖ ^ 4) ∧ ∑' x, ‖f x‖ ^ 4 ≤ c * mass f := by
  have hle : ∀ x, ‖f x‖ ^ 4 ≤ c * ‖f x‖ ^ 2 := fun x => by
    rw [show ‖f x‖ ^ 4 = ‖f x‖ ^ 2 * ‖f x‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
  have h := Summable.of_nonneg_of_le (fun _ => by positivity) hle (hf.mul_left c)
  exact ⟨h, (h.tsum_le_tsum hle (hf.mul_left c)).trans_eq tsum_mul_left⟩

/-- The quartic sum is positive when a value is nonzero. -/
private lemma latcomp_quart_pos {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) {x : Plane}
    (hx : f x ≠ 0) : 0 < ∑' y, ‖f y‖ ^ 4 :=
  (latcomp_quart_le hf (latcomp_le_mass hf)).1.tsum_pos (fun _ => by positivity) x
    (pow_pos (norm_pos_iff.2 hx) 4)

/-- A unit vector has a nonzero value. -/
private lemma latcomp_exists_ne {f : Plane → ℂ} (hf : IsUnitVec f) : ∃ x, f x ≠ 0 := by
  by_contra h0
  push Not at h0
  have h1 := hf.2
  simp [h0] at h1

/-- A translate of a unit vector is a unit vector with the same quotient. -/
private lemma latcomp_translate {f : Plane → ℂ} (hf : IsUnitVec f) (z : Plane) :
    IsUnitVec (fun x => f (x + z)) ∧
      ∀ δ, latticeAction δ (fun x => f (x + z)) = latticeAction δ f := by
  have t : ∀ G : Plane → ℝ, ∑' x, G (x + z) = ∑' x, G x := fun G => (Equiv.addRight z).tsum_eq G
  have hs := latcomp_memℓp.1 hf.1
  refine ⟨⟨latcomp_memℓp.2 (hs.comp_injective (add_left_injective z)),
    (t fun x => ‖f x‖ ^ 2).trans hf.2⟩, fun δ => ?_⟩
  have h1 : latticeDirichlet (fun x => f (x + z)) = latticeDirichlet f := by
    rw [latticeDirichlet, latticeDirichlet,
      ← t fun x => ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2]
    simp only [add_right_comm _ z]
  rw [latticeAction, latticeAction, h1, t fun x => ‖f x‖ ^ 4]

/-! ### Splitting along a pointwise limit -/

/-- If `u` is square summable, `v_n` is bounded in `ℓ²` and tends to zero at each site, then
`Σ u v_n` tends to zero. -/
private lemma latcomp_cross {u : Plane → ℝ} {v : ℕ → Plane → ℝ} {C : ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : Summable fun x => u x ^ 2) (hv0 : ∀ n x, 0 ≤ v n x)
    (hv : ∀ n, Summable fun x => v n x ^ 2) (hC : ∀ n, ∑' x, v n x ^ 2 ≤ C)
    (hl : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 0)) :
    (∀ n, Summable fun x => u x * v n x) ∧
      Tendsto (fun n => ∑' x, u x * v n x) atTop (𝓝 0) := by
  have hs : ∀ n, Summable fun x => u x * v n x := fun n =>
    .of_nonneg_of_le (fun x => mul_nonneg (hu0 x) (hv0 n x))
      (fun x => by nlinarith [sq_nonneg (u x - v n x), sq_nonneg (u x), sq_nonneg (v n x)])
      (hu.add (hv n))
  refine ⟨hs, ?_⟩
  have hC0 : 0 ≤ C := (tsum_nonneg fun _ => sq_nonneg _).trans (hC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hηC⟩ : ∃ η : ℝ, 0 < η ∧ η * C ≤ ε / 2 := by
    refine ⟨ε / (2 * (C + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hb : Summable fun x => (4 * η)⁻¹ * u x ^ 2 := hu.mul_left _
  have hwle : ∀ n x, max (u x * v n x - η * v n x ^ 2) 0 ≤ (4 * η)⁻¹ * u x ^ 2 := fun n x => by
    refine max_le ?_ (by positivity)
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u x - 2 * η * v n x)]
  have hw : ∀ n, Summable fun x => max (u x * v n x - η * v n x ^ 2) 0 := fun n =>
    .of_nonneg_of_le (fun _ => le_max_right _ _) (hwle n) hb
  have hT : Tendsto (fun n => ∑' x, max (u x * v n x - η * v n x ^ 2) 0) atTop
      (𝓝 (∑' _ : Plane, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hb (fun x => ?_)
      (Eventually.of_forall fun n x => ?_)
    · have h := (((hl x).const_mul (u x)).sub (((hl x).pow 2).const_mul η)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact hwle n x
  rw [tsum_zero] at hT
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hT (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_of_nonneg (tsum_nonneg fun x => mul_nonneg (hu0 x) (hv0 n x))]
  have h2 : ∑' x, u x * v n x ≤
      η * (∑' x, v n x ^ 2) + ∑' x, max (u x * v n x - η * v n x ^ 2) 0 := by
    rw [← tsum_mul_left, ← ((hv n).mul_left η).tsum_add (hw n)]
    refine (hs n).tsum_le_tsum (fun x => ?_) (((hv n).mul_left η).add (hw n))
    have := le_max_left (u x * v n x - η * v n x ^ 2) 0
    linarith
  have h3 := mul_le_mul_of_nonneg_left (hC n) hη.le
  have h4 := (le_abs_self _).trans_lt h1
  linarith

/-- Sums split along a pointwise limit when the error at each site is at most a multiple of
`|a| |r_n|`. -/
private lemma latcomp_split {a : Plane → ℂ} {r : ℕ → Plane → ℂ} {C K : ℝ}
    (ha : Summable fun x => ‖a x‖ ^ 2) (hr : ∀ n, Summable fun x => ‖r n x‖ ^ 2)
    (hC : ∀ n, ∑' x, ‖r n x‖ ^ 2 ≤ C) (hl : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0))
    {s v : ℕ → Plane → ℝ} {t : Plane → ℝ} (hs : ∀ n, Summable (s n)) (ht : Summable t)
    (hv : ∀ n, Summable (v n))
    (hK : ∀ n x, |s n x - t x - v n x| ≤ K * (‖a x‖ * ‖r n x‖)) :
    Tendsto (fun n => (∑' x, s n x) - (∑' x, t x) - ∑' x, v n x) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := latcomp_cross (u := fun x => ‖a x‖) (v := fun n x => ‖r n x‖)
    (fun _ => norm_nonneg _) ha (fun _ _ => norm_nonneg _) hr hC
    (fun x => by simpa using (hl x).norm)
  refine squeeze_zero_norm (a := fun n => K * ∑' x, ‖a x‖ * ‖r n x‖) (fun n => ?_)
    (by simpa using h2.const_mul K)
  rw [← (hs n).tsum_sub ht, ← ((hs n).sub ht).tsum_sub (hv n), ← tsum_mul_left]
  exact tsum_of_norm_bounded ((h1 n).mul_left K).hasSum (hK n)

/-- The error in the splitting of a square. -/
private lemma latcomp_sq_split (a b : ℂ) : |‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * (‖a‖ * ‖b‖) := by
  have h1 := norm_add_le a b
  have h2 := abs_norm_sub_norm_le a (-b)
  rw [norm_neg, sub_neg_eq_add] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h4
  rw [abs_le]
  constructor <;> nlinarith

/-- A sum of squares splits along a pointwise limit. -/
private lemma latcomp_split_sq {a : Plane → ℂ} {r : ℕ → Plane → ℂ} {C : ℝ}
    (ha : Summable fun x => ‖a x‖ ^ 2) (hr : ∀ n, Summable fun x => ‖r n x‖ ^ 2)
    (hC : ∀ n, ∑' x, ‖r n x‖ ^ 2 ≤ C) (hl : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0)) :
    Tendsto (fun n => (∑' x, ‖a x + r n x‖ ^ 2) - (∑' x, ‖a x‖ ^ 2) - ∑' x, ‖r n x‖ ^ 2)
      atTop (𝓝 0) :=
  latcomp_split ha hr hC hl
    (fun n => .of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => latcomp_sq_add _ _)
      ((ha.add (hr n)).mul_left 2)) ha hr fun _ _ => latcomp_sq_split _ _

/-- The sum of fourth powers splits along a pointwise limit. -/
private lemma latcomp_split_quart {a : Plane → ℂ} {r : ℕ → Plane → ℂ} {C : ℝ}
    (ha : Summable fun x => ‖a x‖ ^ 2) (hr : ∀ n, Summable fun x => ‖r n x‖ ^ 2)
    (hC : ∀ n, mass (r n) ≤ C) (hl : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0)) :
    Tendsto (fun n => (∑' x, ‖a x + r n x‖ ^ 4) - (∑' x, ‖a x‖ ^ 4) - ∑' x, ‖r n x‖ ^ 4)
      atTop (𝓝 0) := by
  have h4 : ∀ {f : Plane → ℂ}, (Summable fun x => ‖f x‖ ^ 2) → Summable fun x => ‖f x‖ ^ 4 :=
    fun hf => (latcomp_quart_le hf (latcomp_le_mass hf)).1
  refine latcomp_split (K := 7 * (mass a + C)) ha hr hC hl
    (fun n => h4 (.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => latcomp_sq_add _ _)
      ((ha.add (hr n)).mul_left 2))) (h4 ha) (fun n => h4 (hr n)) fun n x => ?_
  refine (quartic_split _ _).trans ?_
  have h1 := latcomp_le_mass ha x
  have h2 := (latcomp_le_mass (hr n) x).trans (hC n)
  have h3 : 0 ≤ ‖a x‖ * ‖r n x‖ := by positivity
  calc 7 * (‖a x‖ ^ 3 * ‖r n x‖ + ‖a x‖ * ‖r n x‖ ^ 3)
      = 7 * ((‖a x‖ ^ 2 + ‖r n x‖ ^ 2) * (‖a x‖ * ‖r n x‖)) := by ring
    _ ≤ 7 * ((mass a + C) * (‖a x‖ * ‖r n x‖)) := by gcongr
    _ = _ := by ring

/-! ### Compactness -/

/-- The step of Lemma 14 [pt:compact] that excludes a splitting of the mass, for the numbers: with
`b₁ > 0` the energy of the limit and `e_n` the energy of the difference, the defining inequality
for both parts gives `e_n → 0`. -/
private lemma latcomp_no_split {I b₁ q₁ C : ℝ} {e q b Q : ℕ → ℝ} (hb₁ : 0 < b₁)
    (he0 : ∀ n, 0 ≤ e n) (heC : ∀ n, e n ≤ C) (h1 : 2 * I * q₁ ≤ b₁ ^ 2)
    (h2 : ∀ n, 2 * I * q n ≤ e n ^ 2) (hb : Tendsto (fun n => b n - (b₁ + e n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => Q n - q₁ - q n) atTop (𝓝 0))
    (hbQ : Tendsto (fun n => b n ^ 2 - 2 * I * Q n) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (he0 0).trans (heC 0)
  have hb' : Tendsto (fun n => (b n - (b₁ + e n)) * (b₁ + e n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => |b n - (b₁ + e n)| * (b₁ + C)) (fun n => ?_)
      (by simpa using hb.abs.mul_const (b₁ + C))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith [he0 n])]
    exact mul_le_mul_of_nonneg_left (by linarith [heC n]) (abs_nonneg _)
  have hE := ((hbQ.add (hQ.const_mul (2 * I))).sub (hb'.const_mul 2)).const_mul (2 * b₁)⁻¹
  simp only [mul_zero, add_zero, sub_zero] at hE
  refine squeeze_zero he0 (fun n => ?_) hE
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [h2 n, sq_nonneg (b n - (b₁ + e n))]

/-- Lemma 14 [pt:compact] on the unit mesh for a minimizing sequence that converges at each site
to a function that does not vanish at the origin. -/
private lemma latcomp_limit {δ : ℕ → ℝ} {δ' : ℝ} (hδ' : 0 < δ') (hδ : Tendsto δ atTop (𝓝 δ'))
    {f : ℕ → Plane → ℂ} (hf : ∀ n, IsUnitVec (f n))
    (hA : Tendsto (fun n => latticeAction (δ n) (f n)) atTop (𝓝 (latticeRate δ')))
    {g : Plane → ℂ} (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (hg0 : g 0 ≠ 0) :
    IsUnitVec g ∧ latticeAction δ' g = latticeRate δ' ∧
      Tendsto (fun n => mass fun x => f n x - g x) atTop (𝓝 0) := by
  have hfs : ∀ n, Summable fun x => ‖f n x‖ ^ 2 := fun n => latcomp_memℓp.1 (hf n).1
  have hfm : ∀ n, mass (f n) = 1 := fun n => (hf n).2
  have hfin : ∀ s : Finset Plane, ∑ x ∈ s, ‖g x‖ ^ 2 ≤ 1 := fun s =>
    le_of_tendsto' (tendsto_finsetSum s fun x _ => (hg x).norm.pow 2) fun n =>
      ((hfs n).sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq (hfm n)
  have hgs : Summable fun x => ‖g x‖ ^ 2 :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  have hgm : mass g ≤ 1 := Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin
  set r : ℕ → Plane → ℂ := fun n x => f n x - g x with hr
  have hadd : ∀ n x, g x + r n x = f n x := fun n x => add_sub_cancel _ _
  have hrle : ∀ n x, ‖r n x‖ ^ 2 ≤ 2 * (‖f n x‖ ^ 2 + ‖g x‖ ^ 2) := fun n x => by
    simpa [hr, sub_eq_add_neg] using latcomp_sq_add (f n x) (-g x)
  have hrs : ∀ n, Summable fun x => ‖r n x‖ ^ 2 := fun n =>
    .of_nonneg_of_le (fun _ => sq_nonneg _) (hrle n) (((hfs n).add hgs).mul_left 2)
  have hrm : ∀ n, mass (r n) ≤ 4 := fun n => by
    have h := (hrs n).tsum_le_tsum (hrle n) (((hfs n).add hgs).mul_left 2)
    rw [tsum_mul_left, (hfs n).tsum_add hgs] at h
    have h1 := hfm n
    unfold mass at h1 hgm ⊢
    linarith
  have hrl : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0) := fun x => by
    simpa using (hg x).sub_const (g x)
  have hdl : ∀ e x, Tendsto (fun n => r n (x + e) - r n x) atTop (𝓝 0) := fun e x => by
    simpa using (hrl (x + e)).sub (hrl x)
  have sM : Tendsto (fun n => 1 - mass g - mass (r n)) atTop (𝓝 0) := by
    have h := latcomp_split_sq hgs hrs hrm hrl
    simp only [hadd] at h
    refine h.congr fun n => ?_
    rw [← hfm n, mass, mass, mass]
  have sE : ∀ e : Plane, Tendsto (fun n => (∑' x, ‖f n (x + e) - f n x‖ ^ 2) -
      (∑' x, ‖g (x + e) - g x‖ ^ 2) - ∑' x, ‖r n (x + e) - r n x‖ ^ 2) atTop (𝓝 0) := fun e => by
    have h := latcomp_split_sq (latcomp_diff hgs e).1 (fun n => (latcomp_diff (hrs n) e).1)
      (fun n => (latcomp_diff (hrs n) e).2.trans
        (mul_le_mul_of_nonneg_left (hrm n) (by norm_num))) (hdl e)
    refine h.congr fun n => ?_
    have h1 : ∀ x, g (x + e) - g x + (r n (x + e) - r n x) = f n (x + e) - f n x := fun x => by
      rw [← hadd n x, ← hadd n (x + e)]
      ring
    simp only [h1]
  have sD : Tendsto (fun n => latticeDirichlet (f n) - latticeDirichlet g -
      latticeDirichlet (r n)) atTop (𝓝 0) := by
    have h := (sE (1, 0)).add (sE (0, 1))
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [latcomp_dir_eq (hfs n), latcomp_dir_eq hgs, latcomp_dir_eq (hrs n)]
    ring
  have sQ : Tendsto (fun n => (∑' x, ‖f n x‖ ^ 4) - (∑' x, ‖g x‖ ^ 4) - ∑' x, ‖r n x‖ ^ 4)
      atTop (𝓝 0) := by
    have h := latcomp_split_quart hgs hrs hrm hrl
    simpa only [hadd] using h
  have hI := latcomp_rate_pos hδ'
  have hf4 : ∀ n, 0 < ∑' x, ‖f n x‖ ^ 4 ∧ ∑' x, ‖f n x‖ ^ 4 ≤ 1 := fun n => by
    obtain ⟨x, hx⟩ := latcomp_exists_ne (hf n)
    have h := (latcomp_quart_le (hfs n) (latcomp_le_mass (hfs n))).2
    rw [hfm n, one_mul] at h
    exact ⟨latcomp_quart_pos (hfs n) hx, h⟩
  have hAQ : ∀ n, (δ n + latticeDirichlet (f n)) ^ 2 =
      2 * latticeAction (δ n) (f n) * ∑' x, ‖f n x‖ ^ 4 := fun n => by
    have h0 := (hf4 n).1.ne'
    rw [latticeAction]
    field_simp
  have hb₁ : 0 < δ' * mass g + latticeDirichlet g := by
    have h1 : 0 < ‖g 0‖ ^ 2 := pow_pos (norm_pos_iff.2 hg0) 2
    have h2 := mul_pos hδ' (h1.trans_le (latcomp_le_mass hgs 0))
    linarith [latcomp_dir_nonneg g]
  have hrD : ∀ n, latticeDirichlet (r n) ≤ 32 := fun n => by
    rw [latcomp_dir_eq (hrs n)]
    linarith [(latcomp_diff (hrs n) (1, 0)).2, (latcomp_diff (hrs n) (0, 1)).2, hrm n]
  have he0 : ∀ n, 0 ≤ δ' * mass (r n) + latticeDirichlet (r n) := fun n =>
    add_nonneg (mul_nonneg hδ'.le (latcomp_mass_nonneg _)) (latcomp_dir_nonneg _)
  have he : Tendsto (fun n => δ' * mass (r n) + latticeDirichlet (r n)) atTop (𝓝 0) := by
    refine latcomp_no_split (I := latticeRate δ') (C := δ' * 4 + 32)
      (b := fun n => δ n + latticeDirichlet (f n)) (Q := fun n => ∑' x, ‖f n x‖ ^ 4)
      (q := fun n => ∑' x, ‖r n x‖ ^ 4) hb₁ he0
      (fun n => add_le_add (mul_le_mul_of_nonneg_left (hrm n) hδ'.le) (hrD n))
      (latcomp_defining hδ' hgs) (fun n => latcomp_defining hδ' (hrs n)) ?_ sQ ?_
    · have h := ((hδ.sub_const δ').add (sM.const_mul δ')).add sD
      simp only [sub_self, mul_zero, add_zero] at h
      refine h.congr fun n => ?_
      ring
    · have h0 : Tendsto (fun n => 2 * |latticeAction (δ n) (f n) - latticeRate δ'|) atTop
          (𝓝 0) := by
        simpa using ((hA.sub_const (latticeRate δ')).abs).const_mul 2
      refine squeeze_zero_norm (fun n => ?_) h0
      rw [hAQ n, Real.norm_eq_abs, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_two,
        abs_of_pos (hf4 n).1]
      exact mul_le_of_le_one_right (by positivity) (hf4 n).2
  have hm0 : Tendsto (fun n => mass (r n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => latcomp_mass_nonneg _) (fun n => ?_)
      (by simpa using he.const_mul δ'⁻¹)
    rw [← div_eq_inv_mul, le_div_iff₀ hδ']
    linarith [latcomp_dir_nonneg (r n)]
  have hd0 : Tendsto (fun n => latticeDirichlet (r n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => latcomp_dir_nonneg _)
      (fun n => le_add_of_nonneg_left (mul_nonneg hδ'.le (latcomp_mass_nonneg _))) he
  have hq0 : Tendsto (fun n => ∑' x, ‖r n x‖ ^ 4) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => latcomp_quart_nonneg _)
      (fun n => (latcomp_quart_le (hrs n)
        fun x => (latcomp_le_mass (hrs n) x).trans (hrm n)).2) ?_
    simpa using hm0.const_mul 4
  have hg1 : mass g = 1 := by
    have h := sM.add hm0
    simp only [sub_add_cancel, add_zero] at h
    linarith [tendsto_nhds_unique h tendsto_const_nhds]
  have lD : Tendsto (fun n => latticeDirichlet (f n)) atTop (𝓝 (latticeDirichlet g)) := by
    have h := (sD.add hd0).add_const (latticeDirichlet g)
    simpa using h
  have lQ : Tendsto (fun n => ∑' x, ‖f n x‖ ^ 4) atTop (𝓝 (∑' x, ‖g x‖ ^ 4)) := by
    have h := (sQ.add hq0).add_const (∑' x, ‖g x‖ ^ 4)
    simpa using h
  refine ⟨⟨latcomp_memℓp.2 hgs, hg1⟩, ?_, hm0⟩
  exact tendsto_nhds_unique (((hδ.add lD).pow 2).div (lQ.const_mul 2)
    (mul_ne_zero two_ne_zero (latcomp_quart_pos hgs hg0).ne')) hA

/-- A unit vector whose quotient at the level `δ` is at most `B` has a site with
`|f|² ≥ δ² / (4 B)`; proof of Lemma 14 [pt:compact]. -/
private lemma latcomp_site {δ B : ℝ} (hδ : 0 < δ) {f : Plane → ℂ} (hf : IsUnitVec f)
    (hB : latticeAction δ f ≤ B) : ∃ z, δ ^ 2 / (2 * B) / 2 ≤ ‖f z‖ ^ 2 := by
  have hs := latcomp_memℓp.1 hf.1
  have hI := latcomp_rate_pos hδ
  have hI' := (meshRate_le one_pos hδ hf.1).1 hf
  rw [latcomp_rate, latcomp_action] at hI'
  have hB0 : 0 < B := hI.trans_le (hI'.trans hB)
  have h1 := (meshAction_coercive one_pos hδ hf ((latcomp_action δ f).trans_le hB)).2
  rw [latcomp_quart] at h1
  by_contra! h
  have h2 := (latcomp_quart_le hs fun x => (h x).le).2
  have h3 : mass f = 1 := hf.2
  rw [h3, mul_one] at h2
  have h4 : 0 < δ ^ 2 / (2 * B) := by positivity
  linarith

/-- Lemma 14 [pt:compact] at a positive mesh, reduced to the unit mesh: a minimizing sequence at
levels `δ_n → δ > 0` converges in `ℓ²` along a subsequence, up to translations, to a normalized
minimizer. -/
theorem lattice_compact {δ : ℕ → ℝ} {δ' : ℝ} (hδ' : 0 < δ') (hδ : Tendsto δ atTop (𝓝 δ'))
    {f : ℕ → Plane → ℂ} (hf : ∀ n, IsUnitVec (f n))
    (hA : Tendsto (fun n => latticeAction (δ n) (f n)) atTop (𝓝 (latticeRate δ'))) :
    ∃ (k : ℕ → ℕ) (z : ℕ → Plane) (g : Plane → ℂ), StrictMono k ∧ IsUnitVec g ∧
      latticeAction δ' g = latticeRate δ' ∧
      Tendsto (fun n => mass fun x => f (k n) (x + z n) - g x) atTop (𝓝 0) := by
  have hI := latcomp_rate_pos hδ'
  set B := latticeRate δ' + 1 with hB
  have hB0 : 0 < B := by positivity
  set c := (δ' / 2) ^ 2 / (2 * B) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hsite : ∀ᶠ n in atTop, ∃ z, c ≤ ‖f n z‖ ^ 2 := by
    filter_upwards [hδ.eventually_const_le (half_lt_self hδ'),
      hA.eventually_le_const (lt_add_one _)] with n h1 h2
    obtain ⟨z, hz⟩ := latcomp_site ((half_pos hδ').trans_le h1) (hf n) h2
    refine ⟨z, le_trans ?_ hz⟩
    rw [hc]
    gcongr
  obtain ⟨z, hz⟩ := hsite.choice
  have hu : ∀ n, IsUnitVec fun x => f n (x + z n) := fun n => (latcomp_translate (hf n) (z n)).1
  have hK : IsCompact (Set.univ.pi fun _ : Plane => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  obtain ⟨g, -, k, hk, hg⟩ := hK.tendsto_subseq (x := fun n x => f n (x + z n)) fun n x _ => by
    have h1 := latcomp_le_mass (latcomp_memℓp.1 (hu n).1) x
    have h2 : (mass fun x => f n (x + z n)) = 1 := (hu n).2
    rw [h2] at h1
    rw [mem_closedBall_zero_iff]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  have hg' : ∀ x, Tendsto (fun n => f (k n) (x + z (k n))) atTop (𝓝 (g x)) :=
    fun x => (tendsto_pi_nhds.1 hg) x
  have hg0 : g 0 ≠ 0 := by
    have h1 : c ≤ ‖g 0‖ ^ 2 := by
      refine ge_of_tendsto ((hg' 0).norm.pow 2)
        ((hk.tendsto_atTop.eventually hz).mono fun n h => ?_)
      rwa [zero_add]
    intro h
    rw [h, norm_zero] at h1
    linarith
  obtain ⟨h1, h2, h3⟩ := latcomp_limit hδ' (hδ.comp hk.tendsto_atTop) (fun n => hu (k n))
    ((hA.comp hk.tendsto_atTop).congr fun n =>
      ((latcomp_translate (hf (k n)) (z (k n))).2 (δ (k n))).symm) hg' hg0
  exact ⟨k, fun n => z (k n), g, hk, h1, h2, h3⟩

/-- `(δ_0 + δ_(1,0))/√2` is a unit vector. -/
private lemma latcomp_pair_unit : IsUnitVec (fun x : Plane =>
    if x = (0, 0) ∨ x = (1, 0) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) := by
  have e : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have h : HasSum (fun x : Plane => ‖(if x = (0, 0) ∨ x = (1, 0) then
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2) 1 := by
    have h0 : HasSum (fun x : Plane => ‖(if x = (0, 0) ∨ x = (1, 0) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2) _ :=
      hasSum_sum_of_ne_finset_zero (s := {((0, 0) : Plane), (1, 0)}) fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp [hx]
    rw [Finset.sum_pair (by simp), ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), e,
      add_halves] at h0
    exact h0
  exact ⟨latcomp_memℓp.2 h.summable, h.tsum_eq⟩

/-- There are unit vectors whose quotient tends to the infimum. -/
private lemma latcomp_min_seq (δ : ℝ) : ∃ f : ℕ → Plane → ℂ, (∀ n, IsUnitVec (f n)) ∧
    Tendsto (fun n => latticeAction δ (f n)) atTop (𝓝 (latticeRate δ)) := by
  obtain ⟨u, -, hu, hm⟩ := exists_seq_tendsto_sInf (S := latticeAction δ '' {f | IsUnitVec f})
    ⟨_, _, latcomp_pair_unit, rfl⟩ ⟨0, by
      rintro _ ⟨f, -, rfl⟩
      exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (latcomp_quart_nonneg f))⟩
  choose f hf he using hm
  exact ⟨f, hf, by simpa only [he, latticeRate] using hu⟩

/-- Existence of a minimizer on the lattice, Lemma 14 [pt:compact]. -/
theorem lattice_exists {δ : ℝ} (hδ : 0 < δ) :
    ∃ f, IsUnitVec f ∧ latticeAction δ f = latticeRate δ := by
  obtain ⟨f, hf, h⟩ := latcomp_min_seq δ
  obtain ⟨-, -, g, -, hg, hm, -⟩ := lattice_compact hδ tendsto_const_nhds hf h
  exact ⟨g, hg, hm⟩

/-! ### The Euler equation -/

/-- The squared norm along a line in the direction of a unit number. -/
private lemma latcomp_line (z : ℂ) {c : ℂ} (hc : ‖c‖ = 1) (t : ℝ) :
    ‖z + t * c‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * (z * star c).re + t ^ 2 := by
  have h : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  linear_combination t ^ 2 * h

/-- A sum over the lattice after a change of one value of the function. -/
private lemma latcomp_update {f : Plane → ℂ} (x : Plane) (w : ℂ) (G : ℂ → ℝ)
    (hG : Summable fun y => G (f y)) :
    ∑' y, G (Function.update f x w y) = (∑' y, G (f y)) + (G w - G (f x)) := by
  have h := (hG.hasSum.update x (G w)).tsum_eq
  rw [add_comm, ← h]
  refine tsum_congr fun y => ?_
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

/-- The squared differences along a nonzero shift after a change of one value of the function. -/
private lemma latcomp_update_diff {f : Plane → ℂ} (hf : Summable fun x => ‖f x‖ ^ 2) (x : Plane)
    (w : ℂ) {e : Plane} (he : e ≠ 0) :
    ∑' y, ‖Function.update f x w (y + e) - Function.update f x w y‖ ^ 2 =
      (∑' y, ‖f (y + e) - f y‖ ^ 2) + (‖w - f (x + e)‖ ^ 2 - ‖f x - f (x + e)‖ ^ 2) +
        (‖w - f (x - e)‖ ^ 2 - ‖f x - f (x - e)‖ ^ 2) := by
  have hne : x - e ≠ x := fun h => he (by simpa using h)
  have hne' : x + e ≠ x := fun h => he (by simpa using h)
  have h := (((latcomp_diff hf e).1.hasSum.update x (‖w - f (x + e)‖ ^ 2)).update (x - e)
    (‖w - f (x - e)‖ ^ 2)).tsum_eq
  rw [Function.update_of_ne hne, sub_add_cancel, norm_sub_rev (f (x + e))] at h
  refine Eq.trans (tsum_congr fun y => ?_) (h.trans (by ring))
  by_cases h1 : y = x - e
  · subst h1
    rw [sub_add_cancel, Function.update_self, Function.update_of_ne hne, Function.update_self]
  · have h3 : y + e ≠ x := fun h => h1 (eq_sub_of_add_eq h)
    rw [Function.update_of_ne h3, Function.update_of_ne h1]
    by_cases h2 : y = x
    · subst h2
      rw [Function.update_self, Function.update_self, norm_sub_rev]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]

/-- The first variation of the homogeneous inequality at a minimizer, after Lemma 14 [pt:compact],
in the direction of a unit number `c` at the site `x`. -/
private lemma latcomp_variation {δ : ℝ} (hδ : 0 < δ) {f : Plane → ℂ} (hf : IsUnitVec f)
    (hm : 2 * latticeRate δ * ∑' y, ‖f y‖ ^ 4 = (δ + latticeDirichlet f) ^ 2) (x : Plane) {c : ℂ}
    (hc : ‖c‖ = 1) :
    (δ + latticeDirichlet f) * (((4 + δ : ℝ) * f x -
        (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)))) * star c).re =
      2 * latticeRate δ * ‖f x‖ ^ 2 * (f x * star c).re := by
  have hs := latcomp_memℓp.1 hf.1
  have hm1 : ∑' y, ‖f y‖ ^ 2 = 1 := hf.2
  set b := δ + latticeDirichlet f with hb
  set p := (f x * star c).re with hp
  set l := (((4 + δ : ℝ) * f x -
    (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)))) * star c).re with hl
  set I := latticeRate δ
  set Q := ∑' y, ‖f y‖ ^ 4
  have h4 := (latcomp_quart_le hs (latcomp_le_mass hs)).1
  have key : ∀ t : ℝ, 2 * I * (Q + ((‖f x‖ ^ 2 + 2 * t * p + t ^ 2) ^ 2 - (‖f x‖ ^ 2) ^ 2)) ≤
      (b + 2 * t * l + (4 + δ) * t ^ 2) ^ 2 := by
    intro t
    set u := Function.update f x (f x + t * c) with hu
    have eM : mass u = 1 + (2 * t * p + t ^ 2) := by
      rw [mass, hu, latcomp_update x _ (fun z => ‖z‖ ^ 2) hs, hm1, latcomp_line _ hc]
      ring
    have eQ : ∑' y, ‖u y‖ ^ 4 =
        Q + ((‖f x‖ ^ 2 + 2 * t * p + t ^ 2) ^ 2 - (‖f x‖ ^ 2) ^ 2) := by
      rw [hu, latcomp_update x _ (fun z => ‖z‖ ^ 4) h4, ← latcomp_line _ hc]
      ring
    have hus : Summable fun y => ‖u y‖ ^ 2 := by
      refine (hs.hasSum.update x (‖f x + t * c‖ ^ 2)).summable.congr fun y => ?_
      by_cases hy : y = x
      · subst hy
        simp [hu]
      · simp [hu, hy]
    have eB : ∀ v, ‖f x + t * c - v‖ ^ 2 - ‖f x - v‖ ^ 2 =
        2 * t * ((f x - v) * star c).re + t ^ 2 := fun v => by
      rw [add_sub_right_comm, latcomp_line _ hc]
      ring
    have eD : latticeDirichlet u = latticeDirichlet f + 2 * t * (l - δ * p) + 4 * t ^ 2 := by
      rw [latcomp_dir_eq hus, latcomp_dir_eq hs, hu,
        latcomp_update_diff hs x _ (e := (1, 0)) (by simp [Prod.ext_iff]),
        latcomp_update_diff hs x _ (e := (0, 1)) (by simp [Prod.ext_iff]), eB, eB, eB, eB, hl, hp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h := latcomp_defining hδ hus
    rw [eQ, eM, eD] at h
    refine h.trans_eq ?_
    rw [hb]
    ring
  have hmin : IsLocalMin (fun t : ℝ => (b + 2 * t * l + (4 + δ) * t ^ 2) ^ 2 -
      2 * I * (Q + ((‖f x‖ ^ 2 + 2 * t * p + t ^ 2) ^ 2 - (‖f x‖ ^ 2) ^ 2))) 0 := by
    refine Eventually.of_forall fun t => ?_
    have h := key t
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_self]
    linarith
  have i0 := hasDerivAt_id (0 : ℝ)
  have d1 : HasDerivAt (fun t : ℝ => b + 2 * t * l + (4 + δ) * t ^ 2) (2 * l) 0 := by
    have h := (((i0.const_mul 2).mul_const l).const_add b).fun_add
      ((i0.fun_pow 2).const_mul (4 + δ))
    simpa using h
  have d2 : HasDerivAt (fun t : ℝ => ‖f x‖ ^ 2 + 2 * t * p + t ^ 2) (2 * p) 0 := by
    have h := (((i0.const_mul 2).mul_const p).const_add (‖f x‖ ^ 2)).fun_add (i0.fun_pow 2)
    simpa using h
  have d := (d1.fun_pow 2).fun_sub
    ((((d2.fun_pow 2).sub_const ((‖f x‖ ^ 2) ^ 2)).const_add Q).const_mul (2 * I))
  have h0 := hmin.hasDerivAt_eq_zero d
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h0
  linarith

/-- The Euler equation after Lemma 14 [pt:compact] on the lattice, with the potential
`U = b |f|² / Σ |f|⁴`, `b = δ + ⟨f, (4 - A) f⟩`, and `Σ U² / 2 = I₁(δ)`. -/
theorem lattice_euler {δ : ℝ} (hδ : 0 < δ) {f : Plane → ℂ} (hf : IsUnitVec f)
    (hm : latticeAction δ f = latticeRate δ) :
    let U : Plane → ℝ := fun x => (δ + latticeDirichlet f) * ‖f x‖ ^ 2 / ∑' y, ‖f y‖ ^ 4
    (∀ x, ((4 + δ - U x : ℝ) : ℂ) * f x -
        (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))) = 0) ∧
      (∑' x, U x ^ 2) / 2 = latticeRate δ := by
  intro U
  have hs := latcomp_memℓp.1 hf.1
  obtain ⟨x₀, hx₀⟩ := latcomp_exists_ne hf
  have hQ := latcomp_quart_pos hs hx₀
  have hb : 0 < δ + latticeDirichlet f := add_pos_of_pos_of_nonneg hδ (latcomp_dir_nonneg f)
  have hm' : 2 * latticeRate δ * ∑' y, ‖f y‖ ^ 4 = (δ + latticeDirichlet f) ^ 2 := by
    rw [← hm, latticeAction]
    field_simp
  constructor
  · intro x
    have hU : (δ + latticeDirichlet f) * U x = 2 * latticeRate δ * ‖f x‖ ^ 2 := by
      have h : (δ + latticeDirichlet f) * U x =
          (δ + latticeDirichlet f) ^ 2 * ‖f x‖ ^ 2 / ∑' y, ‖f y‖ ^ 4 := by
        simp only [U]
        ring
      rw [h, ← hm']
      field_simp
    have key : ∀ c : ℂ, ‖c‖ = 1 → ((((4 + δ - U x : ℝ) : ℂ) * f x -
        (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)))) * star c).re = 0 := by
      intro c hc
      have h := latcomp_variation hδ hf hm' x hc
      rw [← hU, mul_assoc] at h
      have h1 := mul_left_cancel₀ hb.ne' h
      rw [← sub_eq_zero] at h1
      rw [← h1]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    refine Complex.ext ?_ ?_
    · simpa using key 1 (by simp)
    · simpa using key Complex.I (by simp)
  · have h : ∀ x, U x ^ 2 = ((δ + latticeDirichlet f) / ∑' y, ‖f y‖ ^ 4) ^ 2 * ‖f x‖ ^ 4 :=
      fun x => by
        simp only [U]
        ring
    rw [tsum_congr h, tsum_mul_left, ← hm, latticeAction]
    field_simp

/-! ### Continuity of the infimum -/

/-- Continuity of the infimum in the level on the lattice, Lemma 14 [pt:compact]. -/
theorem latticeRate_continuousOn : ContinuousOn latticeRate (Set.Ioi 0) := by
  intro τ hτ
  have hτ : 0 < τ := hτ
  refine ContinuousAt.continuousWithinAt ?_
  have mono : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      latticeRate a ≤ latticeRate b ∧ latticeRate b ≤ (b / a) ^ 2 * latticeRate a := by
    intro a b ha hab
    have h := meshRate_mono (h := 1) zero_le_one ha hab
    rwa [latcomp_rate, latcomp_rate] at h
  have hI := latcomp_rate_pos hτ
  have l0 : Tendsto (fun a : ℝ => (a / τ) ^ 2) (𝓝 τ) (𝓝 1) := by
    have h : Tendsto (fun a : ℝ => (a / τ) ^ 2) (𝓝 τ) (𝓝 ((τ / τ) ^ 2)) :=
      (tendsto_id.div_const τ).pow 2
    simpa [div_self hτ.ne'] using h
  have l1 : Tendsto (fun a : ℝ => min 1 ((a / τ) ^ 2) * latticeRate τ) (𝓝 τ)
      (𝓝 (latticeRate τ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).min l0).mul_const (latticeRate τ)
  have l2 : Tendsto (fun a : ℝ => max 1 ((a / τ) ^ 2) * latticeRate τ) (𝓝 τ)
      (𝓝 (latticeRate τ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).max l0).mul_const (latticeRate τ)
  have hpos := lt_mem_nhds hτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [hpos] with a ha
    rcases le_total τ a with h | h
    · exact (mul_le_of_le_one_left hI.le (min_le_left _ _)).trans (mono hτ h).1
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hI.le).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (mono ha h).2 (sq_nonneg (a / τ))
      rwa [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hτ.ne', div_self ha.ne', one_pow,
        one_mul] at h1
  · filter_upwards [hpos] with a ha
    rcases le_total τ a with h | h
    · exact (mono hτ h).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI.le)
    · exact (mono ha h).1.trans (le_mul_of_one_le_left hI.le (le_max_left _ _))

end AndersonEdge
