module

public import AndersonEdge.Annular.Compare
public import AndersonEdge.Annular.Field
public import AndersonEdge.Annular.Linear
public import AndersonEdge.Packet.Forms

/-!
# The background on a periodic square

The conjugated operator is close to `L - 1` on a periodic square, §45.2 [sub:packet-2], with an
explicit failure probability: for a general square and threshold, and on the core of a tile.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

/-- The bounds of (21.6) [eq:W30] with constant `C`, and the form of `e^Y (L - m₀ - Z) e^Y`
within `e` of `L - 1` in `H¹ → H⁻¹`, on the periodic square (§45.2 [sub:packet-2]). -/
structure PerGood {N : ℕ} [NeZero N] (C e h u γ m₀ : ℝ) (X : Site N → ℝ) : Prop where
  /-- The supremum of the corrector. -/
  sup : ∀ x, |corr h u γ X x| ≤ C * Real.sqrt (1 + Real.log u) / u
  /-- The local norms. -/
  loc : CorrLoc C h u (corr h u γ X)
  /-- The form bound. -/
  form : ∀ f g : Site N → ℂ, ‖(h : ℂ) ^ 2 * ∑ x, star (f x) *
      (conjOp h 1 m₀ (corr h u γ X) (noiseZ h u γ X) g x - (annLap h 1 g x - g x))‖ ≤
    e * (Real.sqrt (wForm (h * N) (perW (h * N)) f) *
      Real.sqrt (wForm (h * N) (perW (h * N)) g))

/-! ### The norms -/

/-- The periodic weight is at least one. -/
private lemma packet_one_le_perW {N : ℕ} [NeZero N] (R : ℝ) (k : Site N) : 1 ≤ perW R k := by
  have h : 0 ≤ gridSymbol k / R ^ 2 := by unfold gridSymbol; positivity
  unfold perW
  linarith

/-- The `H¹` norms of the real and of the imaginary part add up to the norm of the periodic
weight. -/
private lemma packet_wForm_split {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (f : Site N → ℂ) :
    wForm (h * N) (perW (h * N)) f =
      Packet.latH1 h (fun x => (f x).re) + Packet.latH1 h (fun x => (f x).im) := by
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [wForm_periodic hh]
  simp only [gridEnergy, Packet.latH1, Packet.latMass, Packet.latGrad, e, Complex.sub_re,
    Complex.sub_im, Finset.sum_add_distrib]
  ring

/-- On real functions the norm of the periodic weight is the `H¹` norm. -/
private lemma packet_wForm_real {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (f : Site N → ℝ) :
    wForm (h * N) (perW (h * N)) (fun x => (f x : ℂ)) = Packet.latH1 h f := by
  rw [packet_wForm_split hh]
  simp [Packet.latH1, Packet.latMass, Packet.latGrad]

/-- The embedding of `H¹` into the fourth norm for complex functions (§45.2 [sub:packet-2]). -/
private lemma packet_fourth : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ f : Site N → ℂ,
      h ^ 2 * ∑ x, ‖f x‖ ^ 4 ≤ K * wForm (h * N) (perW (h * N)) f ^ 2 := by
  obtain ⟨C, hC, H⟩ := Packet.lat_ladyzhenskaya
  refine ⟨2 * C, by positivity, fun N _ h hh hh1 hR f => ?_⟩
  have key : ∀ a : Site N → ℝ, 0 ≤ Packet.latH1 h a ∧
      h ^ 2 * ∑ x, a x ^ 4 ≤ C * Packet.latH1 h a ^ 2 := by
    intro a
    have h1 : 0 ≤ Packet.latMass h a := by unfold Packet.latMass; positivity
    have h2 : 0 ≤ Packet.latGrad a := by unfold Packet.latGrad; positivity
    have h3 : Packet.latMass h a ≤ Packet.latH1 h a := by unfold Packet.latH1; linarith
    refine ⟨h1.trans h3, (H N h hh hh1 hR a).trans ?_⟩
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC.le) (h1.trans h3)
  obtain ⟨r0, r1⟩ := key fun x => (f x).re
  obtain ⟨i0, i1⟩ := key fun x => (f x).im
  have h4 : ∀ x, ‖f x‖ ^ 4 ≤ 2 * ((f x).re ^ 4 + (f x).im ^ 4) := fun x => by
    have e : ‖f x‖ ^ 4 = ((f x).re ^ 2 + (f x).im ^ 2) ^ 2 := by
      rw [show ‖f x‖ ^ 4 = (‖f x‖ ^ 2) ^ 2 by ring, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring
    rw [e]
    nlinarith [sq_nonneg ((f x).re ^ 2 - (f x).im ^ 2)]
  have h5 : h ^ 2 * ∑ x, ‖f x‖ ^ 4 ≤
      2 * (h ^ 2 * (∑ x, (f x).re ^ 4) + h ^ 2 * ∑ x, (f x).im ^ 4) := by
    rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum Finset.univ _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h4 x) (sq_nonneg h)
  rw [packet_wForm_split hh]
  nlinarith [mul_nonneg hC.le (mul_nonneg r0 i0)]

/-- The pairing of `L²` is bounded by the norms of the periodic weight. -/
private lemma packet_pair_le {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (f g : Site N → ℂ) :
    ‖(h : ℂ) ^ 2 * ∑ x, star (f x) * g x‖ ≤
      Real.sqrt (wForm (h * N) (perW (h * N)) f) * Real.sqrt (wForm (h * N) (perW (h * N)) g) := by
  refine (wForm_duality hh (fun k => one_pos.trans_le (packet_one_le_perW _ k)) f g).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)
  have h1 := packet_one_le_perW (h * N) k
  exact mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ h1).trans h1) (sq_nonneg _)

/-! ### The general square -/

/-- The form bound of `PerGood` for one realization, from the bounds of the corrector and of the
quadratic and the linear term (§45.2 [sub:packet-2]). -/
private lemma packet_form : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ m₀ η C₁ C₂ : ℝ)
    (X : Site N → ℝ), AnnRange N h u γ → 0 ≤ C₁ → 0 ≤ C₂ →
    (∀ x, |corr h u γ X x| ≤ C₁ * Real.sqrt (1 + Real.log u) / u) →
    C₁ * Real.sqrt (1 + Real.log u) / u ≤ 1 → CorrLoc C₂ h u (corr h u γ X) →
    FormLe h (perW (h * N)) (corrW h u γ X) η →
    FormLe h (perW (h * N)) (fun x => u * corr h u γ X x) η →
    ∀ f g : Site N → ℂ, ‖(h : ℂ) ^ 2 * ∑ x, star (f x) *
        (conjOp h 1 m₀ (corr h u γ X) (noiseZ h u γ X) g x - (annLap h 1 g x - g x))‖ ≤
      (2 * η + C * C₁ * (1 + Real.sqrt C₂) *
          ((1 + |m₀|) * (h * N) * Real.sqrt (1 + Real.log u) / u) +
        |m₀ + corrMean N h u γ - 1|) *
      (Real.sqrt (wForm (h * N) (perW (h * N)) f) *
        Real.sqrt (wForm (h * N) (perW (h * N)) g)) := by
  obtain ⟨C₆, hC₆, H⟩ := conj_form_le
  obtain ⟨K, hK, HK⟩ := packet_fourth
  refine ⟨C₆ * (1 + Real.sqrt K), by positivity,
    fun N _ h u γ m₀ η C₁ C₂ X hR hC₁ hC₂ hsup ht hloc hW hV f g => ?_⟩
  have hu0 : 0 < u := one_pos.trans_le hR.one_le_u
  set q := corrMean N h u γ with hq
  set t := C₁ * Real.sqrt (1 + Real.log u) / u with htdef
  have ht0 : 0 ≤ t := by positivity
  have h1 := H N h u m₀ q t η η C₂ 1 K 1 (perW (h * N)) (corr h u γ X) (noiseZ h u γ X)
    hR.h_pos hR.h_le hR.side one_ne_zero (by simpa using hR.h_pos.le) (by simpa using hR.h_pos.le)
    (fun k => one_pos.trans_le (packet_one_le_perW _ k)) (corr_eq hR.h_pos hu0 X) hsup ht hloc
    hW hV (fun f => (one_mul _).ge)
    (HK N h hR.h_pos (hR.h_le.trans (by norm_num)) hR.side) f g
  have h2 := packet_pair_le hR.h_pos f g
  set F := Real.sqrt (wForm (h * N) (perW (h * N)) f) *
    Real.sqrt (wForm (h * N) (perW (h * N)) g) with hF
  have hF0 : 0 ≤ F := by positivity
  have e : (h : ℂ) ^ 2 * ∑ x, star (f x) *
        (conjOp h 1 m₀ (corr h u γ X) (noiseZ h u γ X) g x - (annLap h 1 g x - g x)) =
      (h : ℂ) ^ 2 * (∑ x, star (f x) * (conjOp h 1 m₀ (corr h u γ X) (noiseZ h u γ X) g x -
          (annLap h 1 g x - ((m₀ + q : ℝ) : ℂ) * g x))) -
        ((m₀ + q - 1 : ℝ) : ℂ) * ((h : ℂ) ^ 2 * ∑ x, star (f x) * g x) := by
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum Finset.univ _ ((m₀ + q - 1 : ℝ) : ℂ),
      ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    push_cast
    ring
  have h3 : ‖((m₀ + q - 1 : ℝ) : ℂ) * ((h : ℂ) ^ 2 * ∑ x, star (f x) * g x)‖ ≤
      |m₀ + q - 1| * F := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h4 : C₆ * t * ((1 + |m₀|) * 1 + Real.sqrt (C₂ * K) * (h * N)) ≤
      C₆ * (1 + Real.sqrt K) * C₁ * (1 + Real.sqrt C₂) *
        ((1 + |m₀|) * (h * N) * Real.sqrt (1 + Real.log u) / u) := by
    have e1 : C₆ * (1 + Real.sqrt K) * C₁ * (1 + Real.sqrt C₂) *
        ((1 + |m₀|) * (h * N) * Real.sqrt (1 + Real.log u) / u) =
        C₆ * t * ((1 + Real.sqrt K) * (1 + Real.sqrt C₂) * ((1 + |m₀|) * (h * N))) := by
      rw [htdef]
      ring
    rw [e1, Real.sqrt_mul hC₂]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have s1 := Real.sqrt_nonneg K
    have s2 := Real.sqrt_nonneg C₂
    have hm := abs_nonneg m₀
    have hR0 : 0 ≤ h * N := zero_le_one.trans hR.side
    have p1 : 1 + |m₀| ≤ (1 + |m₀|) * (h * N) :=
      le_mul_of_one_le_right (by positivity) hR.side
    have p2 : h * N ≤ (1 + |m₀|) * (h * N) := le_mul_of_one_le_left hR0 (by linarith)
    have p3 := mul_le_mul_of_nonneg_left p2 (mul_nonneg s2 s1)
    have p4 : 0 ≤ (Real.sqrt K + Real.sqrt C₂) * ((1 + |m₀|) * (h * N)) := by positivity
    linarith
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (h1.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right h4 (η + η)) hF0)) h3).trans (le_of_eq ?_))
  ring

/-- A power of a bounded size is bounded from below. -/
private lemma packet_rpow_ge {u K : ℝ} (hu : 1 ≤ u) (huK : u ≤ K) (a : ℝ) :
    1 ≤ K ^ |a| * u ^ (-a) := by
  have hu0 : 0 < u := by linarith
  have h1 : u ^ (-|a|) ≤ u ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg (le_abs_self a))
  have h2 : u ^ |a| ≤ K ^ |a| := Real.rpow_le_rpow hu0.le huK (abs_nonneg a)
  have h3 : u ^ |a| * u ^ (-|a|) = 1 := by
    rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
  rw [← h3]
  exact mul_le_mul h2 h1 (by positivity) (Real.rpow_nonneg (by linarith) _)

/-- (45.4) [eq:P44] on a general periodic square of side `R ≤ C_* u`, at every threshold `η` and
with the moment of order `2q` of the linear term, for a mesh with `log(1/h) ≤ B u`. `m₀` is
`(4 - E)/h²` and may be negative. -/
theorem periodic_background (Cs B a : ℝ) {q : ℕ} (hq : 2 ≤ q) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (N : ℕ) [NeZero N] (h u γ m₀ η : ℝ), AnnRange N h u γ → Real.log (1 / h) ≤ B * u →
    h * N ≤ Cs * u → 0 < η →
    noiseLaw N {X | ¬ PerGood C (C * (η + (1 + |m₀|) * (h * N) * Real.sqrt (1 + Real.log u) / u +
        |m₀ + corrMean N h u γ - 1|)) h u γ m₀ X} ≤
      ENNReal.ofReal (C * ((h * N) ^ 2 / (u * η) ^ 2 +
        (h * N) ^ 2 * ((1 + Real.log u) / (u * η ^ 2)) ^ q + u ^ (-a) +
        (h * N) ^ 2 * Real.exp (-(c * u)))) := by
  obtain ⟨A, hA, HA⟩ := countWeight_periodic
  obtain ⟨C₁, hC₁, H₁⟩ := corr_sup_tail Cs a
  obtain ⟨C₂, c, hC₂, hc, H₂⟩ := corr_local_tail B
  obtain ⟨C₃, hC₃, H₃⟩ := corrW_form_tail hA
  obtain ⟨C₄, hC₄, H₄⟩ := corrV_form_tail hA
  obtain ⟨C₅, hC₅, H₅⟩ := sum_pow_le hA q
  obtain ⟨C₆, hC₆, H₆⟩ := packet_form
  have hq0 : (0 : ℝ) < 2 * q - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set D₁ := C₆ * C₁ * (1 + Real.sqrt C₂) with hD₁
  set D₂ := (2 * q - 1 : ℝ) ^ q * C₄ ^ q * C₅ with hD₂
  set D₃ := (C₁ ^ 2) ^ |a| with hD₃
  have d1 : 0 < D₁ := by positivity
  have d2 : 0 < D₂ := by positivity
  have d3 : 0 < D₃ := Real.rpow_pos_of_pos (by positivity) _
  set C := C₁ + C₂ + 2 + D₁ + C₃ + D₂ + D₃ with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, c, hC0, hc, fun N _ h u γ m₀ η hR hB hCs hη => ?_⟩
  have hprob : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  have hu := hR.one_le_u
  have hu0 : 0 < u := one_pos.trans_le hu
  have hlog := Real.log_nonneg hu
  have hR0 : 0 < h * N := one_pos.trans_le hR.side
  have hua : 0 < u ^ (-a) := Real.rpow_pos_of_pos hu0 _
  set s := Real.sqrt (1 + Real.log u) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set T₁ := (h * N) ^ 2 / (u * η) ^ 2 with hT₁
  set T₂ := (h * N) ^ 2 * ((1 + Real.log u) / (u * η ^ 2)) ^ q with hT₂
  set T₄ := (h * N) ^ 2 * Real.exp (-(c * u)) with hT₄
  have t1 : 0 ≤ T₁ := by positivity
  have t2 : 0 ≤ T₂ := by positivity
  have t4 : 0 ≤ T₄ := by positivity
  rcases lt_or_ge 1 (C₁ * s / u) with ht | ht
  · -- the size is bounded
    have h1 : u ≤ C₁ ^ 2 := by
      rw [lt_div_iff₀ hu0, one_mul] at ht
      have h2 : s ^ 2 ≤ u := by
        rw [hs, Real.sq_sqrt (by linarith)]
        linarith [Real.log_le_sub_one_of_pos hu0]
      have h3 : u ^ 2 ≤ C₁ ^ 2 * s ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hu0.le ht.le 2
      have h4 : u * u ≤ C₁ ^ 2 * u := by
        rw [← sq]
        exact h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      exact le_of_mul_le_mul_right h4 hu0
    refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    refine (packet_rpow_ge hu h1 a).trans ?_
    exact mul_le_mul (by linarith) (by linarith) hua.le hC0.le
  · set S₁ := {X : Site N → ℝ | ¬ ∀ x, |corr h u γ X x| ≤ C₁ * s / u}
    set S₂ := {X : Site N → ℝ | ¬ CorrLoc C₂ h u (corr h u γ X)}
    set S₃ := {X : Site N → ℝ | ¬ FormLe h (perW (h * N)) (corrW h u γ X) η}
    set S₄ := {X : Site N → ℝ | ¬ FormLe h (perW (h * N)) (fun x => u * corr h u γ X x) η}
    have hsub : {X | ¬ PerGood C (C * (η + (1 + |m₀|) * (h * N) * s / u +
        |m₀ + corrMean N h u γ - 1|)) h u γ m₀ X} ⊆ (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
      intro X hX
      by_contra hcon
      simp only [S₁, S₂, S₃, S₄, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hcon
      refine hX ⟨fun x => (g1 x).trans ?_, fun a => (g2 a).trans (by linarith), fun f g => ?_⟩
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hs0) hu0.le
      · refine (H₆ N h u γ m₀ η C₁ C₂ X hR hC₁.le hC₂.le g1 ht g2 g3 g4 f g).trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [mul_add C, mul_add C]
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hη.le)
          (mul_le_mul_of_nonneg_right (hD₁.ge.trans (by linarith)) (by positivity)))
          (le_mul_of_one_le_left (abs_nonneg _) (by linarith))
    have b1 := H₁ N h u γ hR hCs
    have b2 := H₂ N h u γ hR hB
    have b3 := H₃ N h u γ _ hR (HA N _ hR.side) η hη
    have b4 := H₄ N h u γ _ hR (HA N _ hR.side) q (by omega) η hη
    have b5 := (H₅ N _ _ hR.side (HA N _ hR.side)).2 hq (packet_one_le_perW _)
    have b4' : (2 * q - 1 : ℝ) ^ q * (C₄ * (1 + Real.log u) / (u * η ^ 2)) ^ q *
        ∑ k : Site N, (perW (h * N) k ^ q)⁻¹ ≤ D₂ * T₂ := by
      refine (mul_le_mul_of_nonneg_left b5 (by positivity)).trans (le_of_eq ?_)
      rw [hD₂, hT₂, mul_div_assoc, mul_pow]
      ring
    have c1 : C₁ * u ^ (-a) ≤ C * u ^ (-a) := mul_le_mul_of_nonneg_right (by linarith) hua.le
    have c2 : C₂ * (h * N) ^ 2 * Real.exp (-(c * u)) ≤ C * T₄ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) t4
    have c3 : C₃ * (h * N) ^ 2 / (u * η) ^ 2 ≤ C * T₁ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) t1
    have c4 := b4'.trans (mul_le_mul_of_nonneg_right (show D₂ ≤ C by linarith) t2)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add (b1.trans (ENNReal.ofReal_le_ofReal c1))
        (b2.trans (ENNReal.ofReal_le_ofReal c2))))
      ((measure_union_le _ _).trans (add_le_add (b3.trans (ENNReal.ofReal_le_ofReal c3))
        (b4.trans (ENNReal.ofReal_le_ofReal c4))))).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-! ### The core of a tile -/

/-- The size and the mesh of the core for `d ≤ 1/5`. -/
private lemma packet_mesh {M d : ℝ} (hM : 1 ≤ M) (hd' : d ≤ 1 / 5) :
    edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) ∧ Packet.packH M d ≤ 1 / 2 := by
  have hu : edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) := by
    rw [edgeU, abs_of_nonneg (by linarith)]
    ring
  refine ⟨hu, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
  have hM0 : 0 < M := by linarith
  have h2 : Real.log M ≤ M / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (x := M / 2) (by positivity)
    rw [Real.log_div hM0.ne' two_ne_zero] at h1
    linarith [Real.log_two_lt_d9]
  have h3 : Real.log M / (4 * Real.pi) ≤ M / 2 / (4 * 3) :=
    div_le_div₀ (by linarith) h2 (by norm_num) (by linarith [Real.pi_gt_three])
  rw [hu, div_le_iff₀ hM0]
  nlinarith

/-- The core of a tile is a square of §21.3 [sub:propagate-3] with `γ = 1`, and its side is of order
`√u` (§45.2 [sub:packet-2]). -/
theorem core_range {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d) (hd' : d ≤ 1 / 5)
    (hu : 1 ≤ edgeU M (4 - d)) :
    AnnRange (Packet.coreSide M) (Packet.packH M d) (edgeU M (4 - d)) 1 ∧
      16 * Real.sqrt (edgeU M (4 - d)) ≤ Packet.packH M d * Packet.coreSide M ∧
      Packet.packH M d * Packet.coreSide M ≤ 18 * Real.sqrt (edgeU M (4 - d)) := by
  have hM0 : 0 < M := by linarith
  have hle := (packet_mesh hM hd').2
  have hpos : 0 < Packet.packH M d := Real.sqrt_pos.mpr (div_pos (by linarith) hM0)
  have hprod : Packet.packH M d * Real.sqrt M = Real.sqrt (edgeU M (4 - d)) := by
    rw [Packet.packH, ← Real.sqrt_mul (div_nonneg (by linarith) hM0.le),
      div_mul_cancel₀ _ hM0.ne']
  have hsu : 1 ≤ Real.sqrt (edgeU M (4 - d)) := Real.one_le_sqrt.mpr hu
  have hN : (Packet.coreSide M : ℝ) = 2 * (⌈8 * Real.sqrt M⌉₊ : ℝ) + 1 := by
    unfold Packet.coreSide
    push_cast
    ring
  have hN1 : 16 * Real.sqrt M ≤ (Packet.coreSide M : ℝ) := by
    linarith [Nat.le_ceil (8 * Real.sqrt M)]
  have hN2 : (Packet.coreSide M : ℝ) ≤ 16 * Real.sqrt M + 3 := by
    linarith [(Nat.ceil_lt_add_one (a := 8 * Real.sqrt M) (by positivity)).le]
  have hlow : 16 * Real.sqrt (edgeU M (4 - d)) ≤ Packet.packH M d * Packet.coreSide M := by
    rw [← hprod]
    nlinarith
  refine ⟨⟨hu, hpos, hle, by linarith, by norm_num, by norm_num⟩, hlow, ?_⟩
  have := mul_le_mul_of_nonneg_left hN2 hpos.le
  nlinarith

end AndersonEdge.Annular

namespace AndersonEdge

/-- The range of the parameters on the core of a tile, §§45.1 [sub:packet-1], 66.1, for a distance
of either sign: the scaled side of the core is between `16 √u` and `18 √u`. -/
theorem Annular.core_range' {M d : ℝ} (hM : 1 ≤ M) (hd : d ≤ 1 / 5)
    (hu : 1 ≤ edgeU M (4 - d)) :
    AnnRange (Packet.coreSide M) (Packet.packH M d) (edgeU M (4 - d)) 1 ∧
      16 * Real.sqrt (edgeU M (4 - d)) ≤ Packet.packH M d * Packet.coreSide M ∧
      Packet.packH M d * Packet.coreSide M ≤ 18 * Real.sqrt (edgeU M (4 - d)) := by
  have hu0 : 0 < edgeU M (4 - d) := one_pos.trans_le hu
  have hM0 : 0 < M := one_pos.trans_le hM
  have hh : 0 < Packet.packH M d := Real.sqrt_pos.mpr (div_pos hu0 hM0)
  have hle : Packet.packH M d ≤ 1 / 2 := (packet_mesh hM hd).2
  have hs : 1 ≤ Real.sqrt (edgeU M (4 - d)) := Real.one_le_sqrt.mpr hu
  have he : Real.sqrt (edgeU M (4 - d)) = Packet.packH M d * Real.sqrt M := by
    rw [Packet.packH, ← Real.sqrt_mul (div_pos hu0 hM0).le, div_mul_cancel₀ _ hM0.ne']
  have hN : (Packet.coreSide M : ℝ) = 2 * (⌈8 * Real.sqrt M⌉₊ : ℝ) + 1 := by
    rw [Packet.coreSide]
    push_cast
    ring
  have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (8 * Real.sqrt M)) hh.le
  have h2 := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (a := 8 * Real.sqrt M) (by positivity)).le hh.le
  have h3 : 16 * Real.sqrt (edgeU M (4 - d)) ≤ Packet.packH M d * Packet.coreSide M := by
    rw [hN, he]
    linarith
  have h4 : Packet.packH M d * Packet.coreSide M ≤ 18 * Real.sqrt (edgeU M (4 - d)) := by
    rw [hN]
    linarith
  exact ⟨⟨hu, hh, hle, by linarith, by norm_num, by norm_num⟩, h3, h4⟩

end AndersonEdge

namespace AndersonEdge.Annular

/-- For a distance `d` of either sign, the mesh of the core is at least `e^{-Λu/2}` if
`log M ≤ Λ u`. -/
private lemma packet_log_range {M d Λ : ℝ} (hM : 1 ≤ M) (hu : 1 ≤ edgeU M (4 - d))
    (hΛ : Real.log M ≤ Λ * edgeU M (4 - d)) :
    Real.log (1 / Packet.packH M d) ≤ Λ / 2 * edgeU M (4 - d) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hu0 : 0 < edgeU M (4 - d) := one_pos.trans_le hu
  rw [one_div, Real.log_inv, Packet.packH, Real.log_sqrt (div_pos hu0 hM0).le,
    Real.log_div hu0.ne' hM0.ne']
  linarith [Real.log_nonneg hu]

/-- The distance to the energy four in units of the mesh, for a distance `d` of either sign with
`log M ≤ Λ u`: `|d|/h² ≤ 1 + Λ/(4π)`. -/
private lemma packet_mass {M d Λ : ℝ} (hM : 1 ≤ M) (hd' : d ≤ 1 / 5) (hu : 1 ≤ edgeU M (4 - d))
    (hΛ : Real.log M ≤ Λ * edgeU M (4 - d)) :
    |d / Packet.packH M d ^ 2| ≤ 1 + Λ / (4 * Real.pi) := by
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < edgeU M (4 - d) := by linarith
  have h1 : d / Packet.packH M d ^ 2 = 1 - Real.log M / (4 * Real.pi) / edgeU M (4 - d) := by
    have h2 : M * d = edgeU M (4 - d) - Real.log M / (4 * Real.pi) := by
      rw [(packet_mesh hM hd').1]
      ring
    rw [Packet.packH, Real.sq_sqrt (div_nonneg hu0.le hM0.le), div_div_eq_mul_div, mul_comm d M,
      h2, sub_div, div_self hu0.ne']
  have h3 : 0 ≤ Real.log M / (4 * Real.pi) / edgeU M (4 - d) :=
    div_nonneg (div_nonneg (Real.log_nonneg hM) (by positivity)) hu0.le
  have h4 : Real.log M / (4 * Real.pi) / edgeU M (4 - d) ≤ Λ / (4 * Real.pi) := by
    rw [div_le_iff₀ hu0, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hΛ (by positivity)
  rw [h1, abs_le]
  constructor <;> linarith

/-- The corrector of §45.2 [sub:packet-2] is the corrector of §21.3 [sub:propagate-3] at `γ = 1`. -/
private lemma packet_corr {N : ℕ} [NeZero N] (M d : ℝ) (X : Site N → ℝ) :
    Packet.packY M d X = corr (Packet.packH M d) (edgeU M (4 - d)) 1 X := by
  unfold Packet.packY corr
  simp only [Real.sqrt_one, one_div]

/-- The two forms of the quadratic term agree. -/
private lemma packet_corrQ {N : ℕ} [NeZero N] (h : ℝ) (Y : Site N → ℝ) (x : Site N) :
    Packet.packQ h Y x = corrQ h Y x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold Packet.packQ corrQ gridQuad
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp

/-- The complex form of `PerGood` on real functions is the real form of the conjugated operator of
§45.2 [sub:packet-2]. -/
private lemma packet_real {N : ℕ} [NeZero N] (M d : ℝ) (X f g : Site N → ℝ) :
    ((Packet.packH M d : ℝ) : ℂ) ^ 2 * ∑ x, star ((f x : ℝ) : ℂ) *
        (conjOp (Packet.packH M d) 1 (d / Packet.packH M d ^ 2)
          (corr (Packet.packH M d) (edgeU M (4 - d)) 1 X)
          (noiseZ (Packet.packH M d) (edgeU M (4 - d)) 1 X) (fun y => ((g y : ℝ) : ℂ)) x -
          (annLap (Packet.packH M d) 1 (fun y => ((g y : ℝ) : ℂ)) x - ((g x : ℝ) : ℂ))) =
      ((Packet.latPair (Packet.packH M d) f (fun x => Real.exp (Packet.packY M d X x) *
          Packet.packOp M d X (fun y => Real.exp (Packet.packY M d X y) * g y) x) -
        Packet.latPair (Packet.packH M d) f
          (fun x => Packet.latLap (Packet.packH M d) g x - g x) : ℝ) : ℂ) := by
  rw [packet_corr, Packet.latPair, Packet.latPair, ← mul_sub, ← Finset.sum_sub_distrib,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  simp only [conjOp, annLap, noiseZ, Packet.packOp, Packet.latLap, inv_one, Real.sqrt_one, one_mul,
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- `PerGood` at the parameters of the core gives (45.4) [eq:P44] with a larger constant. -/
private lemma packet_ok {M d C C' e : ℝ} {N : ℕ} [NeZero N] {X : Site N → ℝ}
    (hh : 0 < Packet.packH M d) (hu : Real.exp 1 ≤ edgeU M (4 - d)) (hC : 0 ≤ C)
    (hC' : 2 * C ≤ C') (he : e ≤ C' * edgeU M (4 - d) ^ (-0.47 : ℝ))
    (H : PerGood C e (Packet.packH M d) (edgeU M (4 - d)) 1 (d / Packet.packH M d ^ 2) X) :
    Packet.BackgroundOK C' M d X := by
  have hu0 : 0 < edgeU M (4 - d) := (Real.exp_pos 1).trans_le hu
  have hlog : 1 ≤ Real.log (edgeU M (4 - d)) := (Real.le_log_iff_exp_le hu0).mpr hu
  refine ⟨fun x => ?_, fun a => ?_, fun f g => ?_⟩
  · rw [packet_corr]
    refine (H.sup x).trans (div_le_div_of_nonneg_right ?_ hu0.le)
    have h1 : Real.sqrt (1 + Real.log (edgeU M (4 - d))) ≤
        2 * Real.sqrt (Real.log (edgeU M (4 - d))) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    calc _ ≤ C * (2 * Real.sqrt (Real.log (edgeU M (4 - d)))) := mul_le_mul_of_nonneg_left h1 hC
      _ = 2 * C * Real.sqrt (Real.log (edgeU M (4 - d))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (Real.sqrt_nonneg _)
  · simp only [packet_corr, packet_corrQ]
    exact (H.loc a).trans (by linarith)
  · have h1 := H.form (fun x => ((f x : ℝ) : ℂ)) (fun x => ((g x : ℝ) : ℂ))
    rw [packet_real, Complex.norm_real, Real.norm_eq_abs, packet_wForm_real hh,
      packet_wForm_real hh] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right he (by positivity))

/-- The two failure exponents of §45.2 [sub:packet-2] at `η = u^{-0.47}` and `q = 24`. -/
private lemma packet_exponents {R u : ℝ} (hu : 1 ≤ u) (hR0 : 0 ≤ R) (hR : R ≤ 18 * Real.sqrt u) :
    R ^ 2 ≤ 324 * u ∧ R ^ 2 / (u * u ^ (-0.47 : ℝ)) ^ 2 ≤ 324 * u ^ (-0.06 : ℝ) ∧
      R ^ 2 * ((1 + Real.log u) / (u * (u ^ (-0.47 : ℝ)) ^ 2)) ^ 24 ≤
        324 * (u ^ (-0.44 : ℝ) * (1 + Real.log u) ^ 24) := by
  have hu0 : 0 < u := by linarith
  have hR2 : R ^ 2 ≤ 324 * u := by
    have := pow_le_pow_left₀ hR0 hR 2
    rw [mul_pow, Real.sq_sqrt hu0.le] at this
    linarith
  have e1 : (u * u ^ (-0.47 : ℝ)) ^ 2 = u * u ^ (0.06 : ℝ) := by
    nth_rewrite 1 3 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have e2 : (u * (u ^ (-0.47 : ℝ)) ^ 2) ^ 24 = u * u ^ (0.44 : ℝ) := by
    nth_rewrite 1 3 [← Real.rpow_one u]
    rw [← Real.rpow_natCast (u ^ (-0.47 : ℝ)), ← Real.rpow_mul hu0.le, ← Real.rpow_add hu0,
      ← Real.rpow_add hu0, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have hlog := Real.log_nonneg hu
  refine ⟨hR2, ?_, ?_⟩
  · rw [e1, Real.rpow_neg hu0.le, div_le_iff₀ (by positivity)]
    have := (Real.rpow_pos_of_pos hu0 (0.06 : ℝ)).ne'
    refine hR2.trans (le_of_eq ?_)
    field_simp
  · rw [div_pow, e2, Real.rpow_neg hu0.le]
    have h1 := (Real.rpow_pos_of_pos hu0 (0.44 : ℝ)).ne'
    refine (mul_le_mul_of_nonneg_right hR2 (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- The replacement errors of §45.2 [sub:packet-2] are at most a constant times `u^{-0.47}`. -/
private lemma packet_errors {R u : ℝ} (hu : 1 ≤ u) (hR : R ≤ 18 * Real.sqrt u) :
    R * Real.sqrt (1 + Real.log u) / u ≤ 90 * u ^ (-0.47 : ℝ) ∧
      (1 + Real.log u) / u ≤ 18 * u ^ (-0.47 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 + Real.log u ≤ 18 * u ^ (0.06 : ℝ) := by
    have h2 := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 0.06 by norm_num)
    have h3 := Real.one_le_rpow hu (show (0 : ℝ) ≤ 0.06 by norm_num)
    have h4 : u ^ (0.06 : ℝ) / 0.06 ≤ 17 * u ^ (0.06 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    linarith
  constructor
  · have h2 : Real.sqrt (1 + Real.log u) ≤ 5 * u ^ (0.03 : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have e : (u ^ (0.03 : ℝ)) ^ 2 = u ^ (0.06 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        norm_num
      rw [mul_pow, e]
      linarith [Real.rpow_pos_of_pos hu0 (0.06 : ℝ)]
    have e : Real.sqrt u * u ^ (0.03 : ℝ) = u ^ (-0.47 : ℝ) * u := by
      rw [← Real.rpow_add_one hu0.ne', Real.sqrt_eq_rpow, ← Real.rpow_add hu0]
      norm_num
    rw [div_le_iff₀ hu0]
    refine (mul_le_mul hR h2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    linear_combination 90 * e
  · have h2 : u ^ (0.06 : ℝ) ≤ u ^ (-0.47 : ℝ) * u := by
      rw [← Real.rpow_add_one hu0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    rw [div_le_iff₀ hu0]
    linarith

/-- The error of the form in §45.2 [sub:packet-2] is at most a constant times `u^{-0.47}`, with the
mass `m` and the error `e` of the mean as parameters. -/
private lemma packet_form_error {Cm K R u m e : ℝ} (hCm : 0 ≤ Cm) (hK : 0 ≤ K) (hu : 1 ≤ u)
    (hR0 : 0 ≤ R) (hR : R ≤ 18 * Real.sqrt u) (hm : |m| ≤ 1 + K)
    (he : e ≤ Cm * (1 + Real.log u) / u) :
    u ^ (-0.47 : ℝ) + (1 + |m|) * R * Real.sqrt (1 + Real.log u) / u + e ≤
      (324 + 90 * K + 18 * Cm) * u ^ (-0.47 : ℝ) := by
  have hu0 : 0 < u := one_pos.trans_le hu
  obtain ⟨r1, r2⟩ := packet_errors hu hR
  have e1 : (1 + |m|) * R * Real.sqrt (1 + Real.log u) / u ≤
      (2 + K) * (90 * u ^ (-0.47 : ℝ)) := by
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul (by linarith) r1 (by positivity) (by positivity)
  have e2 := mul_le_mul_of_nonneg_left r2 hCm
  rw [mul_div_assoc] at he
  linarith [Real.rpow_pos_of_pos hu0 (-0.47 : ℝ)]

/-- The failure probability of §45.2 [sub:packet-2] in terms of `u` alone. -/
private lemma packet_rate_le {D R u c : ℝ} (hD : 324 ≤ D) (hu : 1 ≤ u) (hR0 : 0 ≤ R)
    (hR : R ≤ 18 * Real.sqrt u) :
    R ^ 2 / (u * u ^ (-0.47 : ℝ)) ^ 2 +
        R ^ 2 * ((1 + Real.log u) / (u * (u ^ (-0.47 : ℝ)) ^ 2)) ^ 24 + u ^ (-1 : ℝ) +
        R ^ 2 * Real.exp (-(c * u)) ≤
      D * (u ^ (-0.06 : ℝ) + u ^ (-0.44 : ℝ) * (1 + Real.log u) ^ 24 + u ^ (-1 : ℝ) +
        u * Real.exp (-(c * u))) := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hlog := Real.log_nonneg hu
  obtain ⟨r1, r2, r3⟩ := packet_exponents hu hR0 hR
  have p1 := Real.rpow_pos_of_pos hu0 (-1 : ℝ)
  have p2 := mul_le_mul_of_nonneg_right r1 (Real.exp_pos (-(c * u))).le
  have p3 : 0 ≤ u ^ (-0.06 : ℝ) + u ^ (-0.44 : ℝ) * (1 + Real.log u) ^ 24 + u ^ (-1 : ℝ) +
      u * Real.exp (-(c * u)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD p3)
  linarith

end AndersonEdge.Annular

namespace AndersonEdge

/-- (45.4) [eq:P44] on the core of a tile for `|d| ≤ d₀` and `log M ≤ Λ u`, with the failure
probabilities of §45.2 [sub:packet-2]: `u^{-0.06}` for the centred quadratic term and
`u^{-0.44} (1 + log u)^{24}` for the linear term. -/
theorem Annular.background_rate' (Λ : ℝ) (hΛ : 0 < Λ) : ∃ d₀ C c u₀ : ℝ, 0 < d₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ M d : ℝ, 1 ≤ M → |d| ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    Real.log M ≤ Λ * edgeU M (4 - d) →
    noiseLaw (Packet.coreSide M) {X | ¬ Packet.BackgroundOK C M d X} ≤
      ENNReal.ofReal (C * (edgeU M (4 - d) ^ (-0.06 : ℝ) +
        edgeU M (4 - d) ^ (-0.44 : ℝ) * (1 + Real.log (edgeU M (4 - d))) ^ 24 +
        edgeU M (4 - d) ^ (-1 : ℝ) +
        edgeU M (4 - d) * Real.exp (-(c * edgeU M (4 - d))))) := by
  obtain ⟨C, c, hC, hc, H⟩ := periodic_background 18 (Λ / 2) 1 (q := 24) (by norm_num)
  obtain ⟨Cm, hCm, Hm⟩ := Annular.mean_main'
  have hK : 0 < Λ / (4 * Real.pi) := by positivity
  have hD : 324 ≤ 324 + 90 * (Λ / (4 * Real.pi)) + 18 * Cm := by linarith
  refine ⟨1 / 5, C * (324 + 90 * (Λ / (4 * Real.pi)) + 18 * Cm), c, Real.exp 1, by norm_num,
    by positivity, hc, fun M d hM hda hue hΛM => ?_⟩
  have hd : d ≤ 1 / 5 := (le_abs_self d).trans hda
  have hu : 1 ≤ edgeU M (4 - d) := (Real.one_le_exp zero_le_one).trans hue
  have hu0 : 0 < edgeU M (4 - d) := one_pos.trans_le hu
  obtain ⟨hR, -, hR2⟩ := Annular.core_range' hM hd hu
  have hR0 : 0 ≤ Packet.packH M d * Packet.coreSide M := zero_le_one.trans hR.side
  have hsq : Real.sqrt (edgeU M (4 - d)) ≤ edgeU M (4 - d) :=
    Real.sqrt_le_iff.mpr ⟨hu0.le, by nlinarith⟩
  have h1 := H _ _ _ 1 (d / Packet.packH M d ^ 2) _ hR (packet_log_range hM hu hΛM) (by linarith)
    (Real.rpow_pos_of_pos hu0 (-0.47 : ℝ))
  refine le_trans (measure_mono ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro X hX hgood
    refine hX (packet_ok hR.h_pos hue hC.le (by nlinarith) ?_ hgood)
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (packet_form_error hCm.le hK.le hu hR0 hR2
      (packet_mass hM hd hu hΛM) (Hm _ M d _ _ hM (by linarith) rfl rfl hR)) hC.le
  · rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (packet_rate_le hD hu hR0 hR2) hC.le

end AndersonEdge
