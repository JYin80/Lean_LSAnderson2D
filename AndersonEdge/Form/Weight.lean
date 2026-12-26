module

public import AndersonEdge.MainDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The local quadratic form and its least weight

The objects of (3.1) [gauge:units], the event of (3.2) [gauge:close], the weights admissible in
(3.3) [gauge:moment-form] and the least one. Both depend on the potential on `D` only.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- `L = ⌈1/h⌉`, §3 [ext:2]. -/
def formLen (h : ℝ) : ℕ := ⌈1 / h⌉₊

/-- The square of `m × m` sites with lower left corner `a`. -/
def square (a : Plane) (m : ℕ) : Finset Plane :=
  Finset.Ico a.1 (a.1 + m) ×ˢ Finset.Ico a.2 (a.2 + m)

/-- `d_h(v)`, (3.1) [gauge:units]; every edge is counted once. -/
def kinetic (h : ℝ) (v : Plane → ℂ) : ℝ :=
  (h ^ 2)⁻¹ * ∑' x, (‖v (x + (1, 0)) - v x‖ ^ 2 + ‖v (x + (0, 1)) - v x‖ ^ 2)

/-- The squared norm in counting measure, §3 [ext:2]. -/
def mass (v : Plane → ℂ) : ℝ := ∑' x, ‖v x‖ ^ 2

/-- `⟨v, K_h v⟩` with `K_h = h⁻²(4 + λ² c_λ - H)`, (3.1) [gauge:units]. -/
def localForm (lam h : ℝ) (ω : Plane → ℝ) (v : Plane → ℂ) : ℝ :=
  (h ^ 2)⁻¹ * (∑' x, star (v x) *
    ((shiftedEdge lam : ℂ) * v x - planeApply (invDisorder lam) ω v x)).re

/-- Multiplication by `e^Y`. -/
def gaugeMul (Y : Plane → ℝ) (v : Plane → ℂ) : Plane → ℂ := fun x => (Real.exp (Y x) : ℂ) * v x

/-- The event of (3.2) [gauge:close] on `D`, with one multiplier for all tests. -/
def FormClose (lam h ε : ℝ) (D : Finset Plane) (ω : Plane → ℝ) : Prop :=
  ∃ Y : Plane → ℝ, (∀ x ∈ D, |Y x| ≤ ε) ∧ ∀ v : Plane → ℂ, (∀ x ∉ D, v x = 0) →
    |localForm lam h ω (gaugeMul Y v) - kinetic h v| ≤ ε * (kinetic h v + mass v)

/-- `W` is admissible in (3.3) [gauge:moment-form] and in the upper bound after it. The same
multiplier has the Hölder bound of exponent `3/4` at scale `1/h` with constant `W`. -/
def FormWeight (lam h : ℝ) (D : Finset Plane) (ω : Plane → ℝ) (W : ℝ) : Prop :=
  1 ≤ W ∧ ∃ Y : Plane → ℝ, (∀ x ∈ D, Real.exp (2 * |Y x|) ≤ W) ∧
    (∀ x ∈ D, ∀ y ∈ D, |Real.exp (Y x) - Real.exp (Y y)| ≤
      W * (h * planeDist x y) ^ (3 / 4 : ℝ)) ∧
    ∀ v : Plane → ℂ, (∀ x ∉ D, v x = 0) →
      W⁻¹ * kinetic h v - W * mass v ≤ localForm lam h ω (gaugeMul Y v) ∧
      |localForm lam h ω (gaugeMul Y v)| ≤ W * (kinetic h v + mass v)

/-- The least admissible weight, end of the proof of Proposition 10 [gauge:form]. -/
def formWeight (lam h : ℝ) (D : Finset Plane) (ω : Plane → ℝ) : ℝ :=
  sInf {W | FormWeight lam h D ω W}

/-! ### Sums over a Dirichlet set -/

private lemma weight_mass_eq {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0) :
    mass v = ∑ x ∈ D, ‖v x‖ ^ 2 :=
  tsum_eq_sum fun x hx => by simp [hv x hx]

private lemma weight_mass_nonneg (v : Plane → ℂ) : 0 ≤ mass v :=
  tsum_nonneg fun _ => by positivity

private lemma weight_kinetic_nonneg (h : ℝ) (v : Plane → ℂ) : 0 ≤ kinetic h v :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

private lemma weight_diff_sum {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    (e : Plane) :
    ∑' x, ‖v (x + e) - v x‖ ^ 2 = 2 * mass v - 2 * (∑' x, star (v x) * v (x + e)).re := by
  have s1 : Summable fun x => ‖v x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have s2 : Summable fun x => ‖v (x + e)‖ ^ 2 := s1.comp_injective (add_left_injective e)
  have s3 : Summable fun x => star (v x) * v (x + e) :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have s4 : Summable fun x => (star (v x) * v (x + e)).re := (Complex.hasSum_re s3.hasSum).summable
  have h2 : ∑' x, ‖v (x + e)‖ ^ 2 = mass v := (Equiv.addRight e).tsum_eq fun x => ‖v x‖ ^ 2
  have hpt : ∀ x, ‖v (x + e) - v x‖ ^ 2 =
      ‖v (x + e)‖ ^ 2 + ‖v x‖ ^ 2 - 2 * (star (v x) * v (x + e)).re := by
    intro x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
      mul_comm (star (v x))]
    rfl
  rw [tsum_congr hpt, (s2.add s1).tsum_sub (s4.mul_left 2), s2.tsum_add s1, tsum_mul_left,
    ← Complex.re_tsum s3, h2, mass]
  ring

private lemma weight_back_sum (v : Plane → ℂ) (e : Plane) :
    (∑' x, star (v x) * v (x - e)).re = (∑' x, star (v x) * v (x + e)).re := by
  have h : ∑' x, star (v x) * v (x - e) = star (∑' x, star (v x) * v (x + e)) := by
    rw [tsum_star, ← (Equiv.addRight e).tsum_eq fun x => star (v x) * v (x - e)]
    exact tsum_congr fun x => by simp [mul_comm]
  rw [h]
  exact Complex.conj_re _

/-- The potential in `K_h - h⁻²(4 - A)`, (3.1) [gauge:units]. -/
def weight_pot (lam h : ℝ) (ω : Plane → ℝ) (x : Plane) : ℝ :=
  (h ^ 2)⁻¹ * (lam ^ 2 * edgeShift lam - |lam| * ω x)

private lemma weight_localForm_eq (lam h : ℝ) (ω : Plane → ℝ) {D : Finset Plane} {v : Plane → ℂ}
    (hv : ∀ x ∉ D, v x = 0) :
    localForm lam h ω v = kinetic h v + ∑ x ∈ D, weight_pot lam h ω x * ‖v x‖ ^ 2 := by
  have hsq : Real.sqrt (invDisorder lam) = |lam|⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq_eq_abs]
  have sre : ∀ e : Plane, Summable fun x => (star (v x) * v (x + e)).re := fun e =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have sre' : ∀ e : Plane, Summable fun x => (star (v x) * v (x - e)).re := fun e =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have cre : ∀ e : Plane, Summable fun x => star (v x) * v (x + e) := fun e =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have cre' : ∀ e : Plane, Summable fun x => star (v x) * v (x - e) := fun e =>
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have s1 : Summable fun x => 4 * ‖v x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have sp : Summable fun x => (lam ^ 2 * edgeShift lam - |lam| * ω x) * ‖v x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have hpot : ∑' x, (lam ^ 2 * edgeShift lam - |lam| * ω x) * ‖v x‖ ^ 2
      = ∑ x ∈ D, (lam ^ 2 * edgeShift lam - |lam| * ω x) * ‖v x‖ ^ 2 :=
    tsum_eq_sum fun x hx => by simp [hv x hx]
  have hpt : ∀ x,
      (star (v x) * ((shiftedEdge lam : ℂ) * v x - planeApply (invDisorder lam) ω v x)).re
        = 4 * ‖v x‖ ^ 2
          - ((star (v x) * v (x + (1, 0))).re + (star (v x) * v (x - (1, 0))).re
            + (star (v x) * v (x + (0, 1))).re + (star (v x) * v (x - (0, 1))).re)
          + (lam ^ 2 * edgeShift lam - |lam| * ω x) * ‖v x‖ ^ 2 := by
    intro x
    simp only [planeApply, shiftedEdge, hsq, div_inv_eq_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hsum : Summable fun x =>
      star (v x) * ((shiftedEdge lam : ℂ) * v x - planeApply (invDisorder lam) ω v x) :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hv x hx]
  have s14 := (((sre (1, 0)).add (sre' (1, 0))).add (sre (0, 1))).add (sre' (0, 1))
  have k1 : Summable fun x => ‖v (x + (1, 0)) - v x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D ∪ D.image fun y => y - (1, 0)) fun x hx => by
      rw [Finset.notMem_union] at hx
      have h1 : x + (1, 0) ∉ D := fun hm =>
        hx.2 (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩)
      simp [hv x hx.1, hv _ h1]
  have k2 : Summable fun x => ‖v (x + (0, 1)) - v x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D ∪ D.image fun y => y - (0, 1)) fun x hx => by
      rw [Finset.notMem_union] at hx
      have h1 : x + (0, 1) ∉ D := fun hm =>
        hx.2 (Finset.mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩)
      simp [hv x hx.1, hv _ h1]
  have hpotD : ∑ x ∈ D, weight_pot lam h ω x * ‖v x‖ ^ 2
      = (h ^ 2)⁻¹ * ∑ x ∈ D, (lam ^ 2 * edgeShift lam - |lam| * ω x) * ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [localForm, kinetic, Complex.re_tsum hsum, tsum_congr hpt, (s1.sub s14).tsum_add sp,
    s1.tsum_sub s14, (((sre (1, 0)).add (sre' (1, 0))).add (sre (0, 1))).tsum_add (sre' (0, 1)),
    ((sre (1, 0)).add (sre' (1, 0))).tsum_add (sre (0, 1)), (sre (1, 0)).tsum_add (sre' (1, 0)),
    ← Complex.re_tsum (cre (1, 0)), ← Complex.re_tsum (cre' (1, 0)),
    ← Complex.re_tsum (cre (0, 1)), ← Complex.re_tsum (cre' (0, 1)), weight_back_sum,
    weight_back_sum, tsum_mul_left, ← mass, hpot, hpotD, k1.tsum_add k2, weight_diff_sum hv,
    weight_diff_sum hv]
  ring

/-! ### The gauge on the Dirichlet set -/

private lemma weight_gauge_supp {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    (Y : Plane → ℝ) : ∀ x ∉ D, gaugeMul Y v x = 0 :=
  fun x hx => by simp [gaugeMul, hv x hx]

private lemma weight_gauge_restrict {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0)
    (Y : Plane → ℝ) : gaugeMul (fun x => if x ∈ D then Y x else 0) v = gaugeMul Y v := by
  funext x
  by_cases hx : x ∈ D
  · simp [gaugeMul, hx]
  · simp [gaugeMul, hv x hx]

/-- The multipliers `Y` that vanish off `D` with `|Y| ≤ B` on `D`, the compact ball in the proof of
Proposition 10 [gauge:form]. -/
def weight_box (D : Finset Plane) (B : ℝ) : Set (Plane → ℝ) :=
  Set.univ.pi fun x => if x ∈ D then Set.Icc (-B) B else {0}

private lemma weight_box_compact (D : Finset Plane) (B : ℝ) : IsCompact (weight_box D B) :=
  isCompact_univ_pi fun x => by
    split_ifs
    exacts [isCompact_Icc, isCompact_singleton]

private lemma weight_box_mem {D : Finset Plane} {B : ℝ} {Y : Plane → ℝ}
    (hY : ∀ x ∈ D, |Y x| ≤ B) : (fun x => if x ∈ D then Y x else 0) ∈ weight_box D B := by
  intro x _
  by_cases hx : x ∈ D
  · simpa [hx] using abs_le.1 (hY x hx)
  · simp [hx]

private lemma weight_box_abs {D : Finset Plane} {B : ℝ} {Y : Plane → ℝ} (hY : Y ∈ weight_box D B) :
    ∀ x ∈ D, |Y x| ≤ B := by
  intro x hx
  have h := hY x (Set.mem_univ x)
  simp only [hx, ite_true] at h
  exact abs_le.2 h

private lemma weight_proj_isClosed {X : Type*} [TopologicalSpace X] {K : Set (Plane → ℝ)}
    (hK : IsCompact K) {S : Set ((Plane → ℝ) × X)} (hS : IsClosed S) :
    IsClosed {x | ∃ Y ∈ K, (Y, x) ∈ S} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf : Continuous fun p : K × X => ((p.1 : Plane → ℝ), p.2) := by fun_prop
  have h := isClosedMap_snd_of_compactSpace (X := K) (Y := X) _ (hS.preimage hf)
  convert h using 1
  ext x
  constructor
  · rintro ⟨Y, hY, hm⟩
    exact ⟨(⟨Y, hY⟩, x), hm, rfl⟩
  · rintro ⟨⟨Y, y⟩, hm, rfl⟩
    exact ⟨Y, Y.property, hm⟩

private lemma weight_continuous (lam h : ℝ) {D : Finset Plane} {v : Plane → ℂ}
    (hv : ∀ x ∉ D, v x = 0) {α : Type*} [TopologicalSpace α] {Y ω : α → Plane → ℝ}
    (hY : Continuous Y) (hω : Continuous ω) :
    Continuous fun a => localForm lam h (ω a) (gaugeMul (Y a) v) := by
  have e : ∀ a, localForm lam h (ω a) (gaugeMul (Y a) v) = (h ^ 2)⁻¹ *
      (∑ x ∈ D, star (gaugeMul (Y a) v x) * ((shiftedEdge lam : ℂ) * gaugeMul (Y a) v x
        - planeApply (invDisorder lam) (ω a) (gaugeMul (Y a) v) x)).re := by
    intro a
    rw [localForm, tsum_eq_sum (s := D)]
    intro x hx
    simp [weight_gauge_supp hv (Y a) x hx]
  simp only [e]
  unfold planeApply gaugeMul
  fun_prop

/-! ### Admissible weights -/

private lemma weight_mono {lam h : ℝ} (hh : 0 < h) {D : Finset Plane} {ω : Plane → ℝ} {W W' : ℝ}
    (hW : FormWeight lam h D ω W) (hle : W ≤ W') : FormWeight lam h D ω W' := by
  obtain ⟨h1, Y, hg, hH, hf⟩ := hW
  have h0 : 0 < W := by linarith
  refine ⟨h1.trans hle, Y, fun x hx => (hg x hx).trans hle,
    fun x hx y hy => (hH x hx y hy).trans ?_, fun v hv => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
  · refine le_trans (sub_le_sub ?_ ?_) (hf v hv).1
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ h0 hle) (weight_kinetic_nonneg h v)
    · exact mul_le_mul_of_nonneg_right hle (weight_mass_nonneg v)
  · exact (hf v hv).2.trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg (weight_kinetic_nonneg h v) (weight_mass_nonneg v)))

/-- Below any level `R` the admissible pairs of a weight and a sample form a closed set. -/
private lemma weight_isClosed_le (lam h : ℝ) (D : Finset Plane) (R : ℝ) :
    IsClosed {q : ℝ × (Plane → ℝ) | q.1 ≤ R ∧ FormWeight lam h D q.2 q.1} := by
  have hset : {q : ℝ × (Plane → ℝ) | q.1 ≤ R ∧ FormWeight lam h D q.2 q.1}
      = {q | q.1 ≤ R} ∩ {q | 1 ≤ q.1} ∩ {q | ∃ Y ∈ weight_box D R, (Y, q) ∈
        {p : (Plane → ℝ) × (ℝ × (Plane → ℝ)) |
          (∀ x ∈ D, Real.exp (2 * |p.1 x|) ≤ p.2.1) ∧
          (∀ x ∈ D, ∀ y ∈ D, |Real.exp (p.1 x) - Real.exp (p.1 y)| ≤
            p.2.1 * (h * planeDist x y) ^ (3 / 4 : ℝ)) ∧
          ∀ v : Plane → ℂ, (∀ x ∉ D, v x = 0) →
            kinetic h v ≤ p.2.1 * (localForm lam h p.2.2 (gaugeMul p.1 v) + p.2.1 * mass v) ∧
            |localForm lam h p.2.2 (gaugeMul p.1 v)| ≤ p.2.1 * (kinetic h v + mass v)}} := by
    have hlow : ∀ {W k m Q : ℝ}, 0 < W → (W⁻¹ * k - W * m ≤ Q ↔ k ≤ W * (Q + W * m)) :=
      fun hW => by rw [sub_le_iff_le_add, inv_mul_le_iff₀ hW]
    ext ⟨W, ω⟩
    constructor
    · rintro ⟨hR, h1, Y, hg, hH, hf⟩
      have h0 : (0 : ℝ) < W := lt_of_lt_of_le one_pos h1
      have hY : ∀ x ∈ D, |Y x| ≤ R := fun x hx => by
        have := Real.add_one_le_exp (2 * |Y x|)
        linarith [hg x hx, abs_nonneg (Y x)]
      refine ⟨⟨hR, h1⟩, _, weight_box_mem hY, fun x hx => ?_, fun x hx y hy => ?_,
        fun v hv => ?_⟩
      · simpa [hx] using hg x hx
      · simpa [hx, hy] using hH x hx y hy
      · dsimp only
        rw [weight_gauge_restrict hv]
        exact ⟨(hlow h0).1 (hf v hv).1, (hf v hv).2⟩
    · rintro ⟨⟨hR, h1⟩, Y, -, hg, hH, hf⟩
      have h0 : (0 : ℝ) < W := lt_of_lt_of_le one_pos h1
      exact ⟨hR, h1, Y, hg, hH, fun v hv => ⟨(hlow h0).2 (hf v hv).1, (hf v hv).2⟩⟩
  rw [hset]
  refine ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_const continuous_fst)).inter
    (weight_proj_isClosed (weight_box_compact D R) ?_)
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun v => isClosed_iInter fun hv => ?_))
  have hQ : Continuous fun p : (Plane → ℝ) × (ℝ × (Plane → ℝ)) =>
      localForm lam h p.2.2 (gaugeMul p.1 v) :=
    weight_continuous lam h hv continuous_fst (by fun_prop)
  have hW : Continuous fun p : (Plane → ℝ) × (ℝ × (Plane → ℝ)) => p.2.1 := by fun_prop
  exact (isClosed_le continuous_const (hW.mul (hQ.add (hW.mul continuous_const)))).inter
    (isClosed_le hQ.abs (hW.mul continuous_const))

/-- The gauge `Y = 0` gives an admissible weight for every sample. -/
private lemma weight_exists (lam : ℝ) {h : ℝ} (h0 : 0 ≤ h) (D : Finset Plane) (ω : Plane → ℝ) :
    ∃ W, FormWeight lam h D ω W := by
  set M := ∑ x ∈ D, |weight_pot lam h ω x| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + M, by linarith, 0, fun x _ => by simpa using hM0, fun x _ y _ => ?_,
    fun v hv => ?_⟩
  · simp only [Pi.zero_apply, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (mul_nonneg h0 (by positivity)) _)
  · have hg : gaugeMul 0 v = v := by
      funext x
      simp [gaugeMul]
    have hb := weight_mass_nonneg v
    have hd := weight_kinetic_nonneg h v
    have hP : |∑ x ∈ D, weight_pot lam h ω x * ‖v x‖ ^ 2| ≤ M * mass v := by
      rw [hM, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v x‖), weight_mass_eq hv]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun y => ‖v y‖ ^ 2) (fun _ _ => sq_nonneg _) hx)
        (abs_nonneg _)
    rw [abs_le] at hP
    rw [hg, weight_localForm_eq lam h ω hv]
    have hinv : (1 + M)⁻¹ * kinetic h v ≤ kinetic h v :=
      mul_le_of_le_one_left hd (inv_le_one_of_one_le₀ (by linarith))
    refine ⟨by nlinarith [mul_nonneg hM0 hb], abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [mul_nonneg hM0 hd]
    · nlinarith [mul_nonneg hM0 hd]

/-- The event of (3.2) [gauge:close] and the least weight depend on the potential on `D` only. -/
theorem form_congr {lam h ε : ℝ} {D : Finset Plane} {ω ω' : Plane → ℝ}
    (hω : ∀ x ∈ D, ω x = ω' x) :
    (FormClose lam h ε D ω ↔ FormClose lam h ε D ω') ∧
      formWeight lam h D ω = formWeight lam h D ω' := by
  have hQ : ∀ (Y : Plane → ℝ) (v : Plane → ℂ), (∀ x ∉ D, v x = 0) →
      localForm lam h ω (gaugeMul Y v) = localForm lam h ω' (gaugeMul Y v) := by
    intro Y v hv
    have hu := weight_gauge_supp hv Y
    rw [weight_localForm_eq lam h ω hu, weight_localForm_eq lam h ω' hu]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun x hx => by simp [weight_pot, hω x hx])
  refine ⟨exists_congr fun Y => and_congr_right fun _ => forall₂_congr fun v hv => by
    rw [hQ Y v hv], congrArg sInf (Set.ext fun W => ?_)⟩
  exact and_congr_right fun _ => exists_congr fun Y => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun v hv => by rw [hQ Y v hv]

/-- The event of (3.2) [gauge:close] is closed, by compactness of `‖Y‖ ≤ ε`; end of the proof of
Proposition 10 [gauge:form]. -/
theorem formClose_isClosed {lam h ε : ℝ} (D : Finset Plane) :
    IsClosed {ω | FormClose lam h ε D ω} := by
  have hset : {ω | FormClose lam h ε D ω} = {ω | ∃ Y ∈ weight_box D ε, (Y, ω) ∈
      {p : (Plane → ℝ) × (Plane → ℝ) | ∀ v : Plane → ℂ, (∀ x ∉ D, v x = 0) →
        |localForm lam h p.2 (gaugeMul p.1 v) - kinetic h v| ≤ ε * (kinetic h v + mass v)}} := by
    ext ω
    constructor
    · rintro ⟨Y, hY, hf⟩
      refine ⟨_, weight_box_mem hY, fun v hv => ?_⟩
      dsimp only
      rw [weight_gauge_restrict hv]
      exact hf v hv
    · rintro ⟨Y, hY, hf⟩
      exact ⟨Y, weight_box_abs hY, hf⟩
  rw [hset]
  refine weight_proj_isClosed (weight_box_compact D ε) ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun hv =>
    isClosed_le ((weight_continuous lam h hv continuous_fst continuous_snd).sub
      continuous_const).abs continuous_const

/-- The least weight is admissible, and every larger number is. -/
theorem formWeight_spec {lam h : ℝ} (hh : 0 < h) (D : Finset Plane) (ω : Plane → ℝ) {W : ℝ} :
    FormWeight lam h D ω W ↔ formWeight lam h D ω ≤ W := by
  have hne := weight_exists lam hh.le D ω
  obtain ⟨W₀, hW₀⟩ := hne
  have hclosed : IsClosed {W | W ≤ W₀ ∧ FormWeight lam h D ω W} :=
    (weight_isClosed_le lam h D W₀).preimage (f := fun W : ℝ => (W, ω)) (by fun_prop)
  have hbdd : BddBelow {W | W ≤ W₀ ∧ FormWeight lam h D ω W} := ⟨1, fun W hW => hW.2.1⟩
  have hmem := hclosed.csInf_mem ⟨W₀, le_rfl, hW₀⟩ hbdd
  have hleast : IsLeast {W | FormWeight lam h D ω W}
      (sInf {W | W ≤ W₀ ∧ FormWeight lam h D ω W}) := by
    refine ⟨hmem.2, fun V hV => ?_⟩
    rcases le_total V W₀ with hle | hle
    · exact csInf_le hbdd ⟨hle, hV⟩
    · exact hmem.1.trans hle
  have heq : formWeight lam h D ω = sInf {W | W ≤ W₀ ∧ FormWeight lam h D ω W} :=
    hleast.csInf_eq
  rw [heq]
  exact ⟨fun hW => hleast.2 hW, fun hle => weight_mono hh hleast.1 hle⟩

/-- The sublevel sets of the least weight are closed, so it is measurable; end of the proof of
Proposition 10 [gauge:form]. -/
theorem formWeight_isClosed {lam h : ℝ} (hh : 0 < h) (D : Finset Plane) (W : ℝ) :
    IsClosed {ω | formWeight lam h D ω ≤ W} ∧ Measurable (formWeight lam h D) := by
  have hset : ∀ W : ℝ, {ω | formWeight lam h D ω ≤ W}
      = (fun ω : Plane → ℝ => (W, ω)) ⁻¹'
        {q : ℝ × (Plane → ℝ) | q.1 ≤ W ∧ FormWeight lam h D q.2 q.1} := by
    intro W
    ext ω
    simp [← formWeight_spec hh D ω]
  have hc : ∀ W : ℝ, IsClosed {ω | formWeight lam h D ω ≤ W} := fun W => by
    rw [hset W]
    exact (weight_isClosed_le lam h D W).preimage (by fun_prop)
  exact ⟨hc W, measurable_of_Iic fun W => (hc W).measurableSet⟩

/-- A shift of the potential on `D` by a constant multiplies the least weight by at most
`1 + |λc| / h²`, §4.2 [ext:3.2]. -/
theorem formWeight_shift_le {lam h : ℝ} (hh : 0 < h) (D : Finset Plane) {ω ω' : Plane → ℝ} {c : ℝ}
    (hω : ∀ x ∈ D, ω' x = ω x + c) :
    formWeight lam h D ω' ≤ (1 + |lam * c| / h ^ 2) * formWeight lam h D ω := by
  obtain ⟨h1, Y, hg, hH, hf⟩ := (formWeight_spec hh D ω).2 le_rfl
  set W := formWeight lam h D ω
  set a := |lam * c| / h ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have h0 : 0 < W := by linarith
  have hWW : W ≤ (1 + a) * W := le_mul_of_one_le_left h0.le (by linarith)
  refine (formWeight_spec hh D ω').1 ⟨h1.trans hWW, Y, fun x hx => (hg x hx).trans hWW,
    fun x hx y hy => (hH x hx y hy).trans
      (mul_le_mul_of_nonneg_right hWW (Real.rpow_nonneg (by positivity) _)), fun v hv => ?_⟩
  have hu := weight_gauge_supp hv Y
  have hd := weight_kinetic_nonneg h v
  have hb := weight_mass_nonneg v
  have hmass : mass (gaugeMul Y v) ≤ W * mass v := by
    rw [weight_mass_eq hu, weight_mass_eq hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) (hg x hx)) (sq_nonneg _)
    push_cast
    linarith [le_abs_self (Y x)]
  have hdiff : localForm lam h ω' (gaugeMul Y v)
      = localForm lam h ω (gaugeMul Y v) - (h ^ 2)⁻¹ * (|lam| * c) * mass (gaugeMul Y v) := by
    rw [weight_localForm_eq lam h ω' hu, weight_localForm_eq lam h ω hu, weight_mass_eq hu,
      Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun x hx => ?_)
    rw [weight_pot, weight_pot, hω x hx]
    ring
  have herr : |(h ^ 2)⁻¹ * (|lam| * c) * mass (gaugeMul Y v)| ≤ a * (W * mass v) := by
    have hcoef : |(h ^ 2)⁻¹ * (|lam| * c)| = a := by
      rw [ha, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg (by positivity : 0 ≤ (h ^ 2)⁻¹),
        div_eq_inv_mul]
    rw [abs_mul, hcoef, abs_of_nonneg (weight_mass_nonneg _)]
    exact mul_le_mul_of_nonneg_left hmass ha0
  have hinv : ((1 + a) * W)⁻¹ * kinetic h v ≤ W⁻¹ * kinetic h v :=
    mul_le_mul_of_nonneg_right (inv_anti₀ h0 hWW) hd
  have hlow := (hf v hv).1
  have hup := abs_le.1 (hf v hv).2
  rw [abs_le] at herr
  rw [hdiff]
  refine ⟨by nlinarith, abs_le.2 ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg (mul_nonneg ha0 h0.le) hd]
  · nlinarith [mul_nonneg (mul_nonneg ha0 h0.le) hd]

end AndersonEdge
