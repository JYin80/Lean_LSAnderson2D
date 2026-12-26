module

public import AndersonEdge.Cond.Base
public import AndersonEdge.Gap.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The inputs of the conditional sample mean at the two periods

The period `r ~ s^β` of the independent squares and the inputs of §70 [conditional] on the torus of
scaled side `s` and on the squares, with one constant `C₀` chosen after `β` and the powers in use.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The number of sites on the side of the squares: the largest even integer at most `s^β / h`,
`s = l h`, §70.2 [ss:conditional:2]. -/
def boxPeriod (β h : ℝ) (l : ℕ) : ℕ := 2 * ⌊(l * h) ^ β / (2 * h)⌋₊

/-- The inputs of §70 [conditional] on one torus with `l` sites on the side, at the center `u`, with
the powers of the large scaled side `s`. -/
structure SideInputs (β D d sg h u s : ℝ) (l : ℕ) [NeZero l] : Prop where
  /-- The range of the gap estimate and of the count moments of §69.2 [ss:limit:2], with the
  probability parameter `s`. -/
  range : GapRange h (l * h) s l
  /-- The center is well below the scaled side, as in (70.3) [disp:conditional:3]. -/
  level : |u| + 3 ≤ l * h / 4
  /-- "The correlator at distances `≥ b_* / 100` beats every power of `s⁻¹`", `b_* = s^{β/2}`,
  §70.2 [ss:conditional:2]; no bound is asked at smaller distances. -/
  far : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
    (Space.torus l (NeZero.pos l)).PairLe sg h J fun k =>
      if s ^ (β / 2) / 100 ≤ h * k then ENNReal.ofReal (s ^ (-D)) else ∞
  /-- The local upper density, for every Borel subset, so also for the endpoint collars of
  §70.2 [ss:conditional:2]. -/
  upper : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
    (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) (fun _ => 1) ≤
      ENNReal.ofReal (h ^ 2 * s ^ d) * volume J

/-- **The inputs of §70 [conditional] at the periods `s = l h` and `r ~ s^β`**, at the center `u`,
with failure power `D` of the correlator and loss `d` of the densities. -/
structure SampleInputs (β D d sg h u : ℝ) (l : ℕ) [NeZero l] : Prop where
  /-- The mesh is at most `1/20`, as the matching of §69.4 [ss:limit:4] asks. -/
  mesh : h ≤ 1 / 20
  /-- The inputs on the large torus. -/
  big : SideInputs β D d sg h u (l * h) l
  /-- The squares are not empty. -/
  box_pos : 0 < boxPeriod β h l
  /-- The inputs on the squares. -/
  box : ∀ [NeZero (boxPeriod β h l)], SideInputs β D d sg h u (l * h) (boxPeriod β h l)
  /-- The lower density on the large torus. -/
  lower : ∀ J ⊆ Set.Icc (u - 2) (u + 2), MeasurableSet J →
    ENNReal.ofReal (h ^ 2 * (l * h) ^ (-d)) * volume J ≤
      (Space.torus l (NeZero.pos l)).total (invDisorder h) (branchSet sg h J) fun _ => 1
  /-- The side of the squares is at least `s^β / 2`. -/
  box_ge : (l * h) ^ β / 2 ≤ boxPeriod β h l * h
  /-- The side of the squares is at most `s^β`. -/
  box_le : boxPeriod β h l * h ≤ (l * h) ^ β
  /-- The buffer `b_*` is at least five units. -/
  buffer : 5 ≤ (l * h) ^ (β / 2)
  /-- Six buffers and one site fit into a square. -/
  room : 6 * (l * h) ^ (β / 2) + h ≤ boxPeriod β h l * h

/-- The inputs at the two periods in a range `R` of the mesh and the center: `C₀` comes after `β`
and the powers, and before the mesh, the center, the edge and the period, §70 [conditional]. -/
def SampleStmt (R : ℝ → ℝ → Prop) : Prop :=
  ∀ β D d : ℝ, 0 < β → β ≤ 1 → 0 < d → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ h u : ℝ, R h u → ∀ sg,
    IsEdgeSign sg → ∀ (l : ℕ) [NeZero l], Real.exp (C₀ * (1 + |u|)) ≤ l * h →
      SampleInputs β D d sg h u l

/-! ### The period of the squares and the window -/

/-- The period of the squares, §70.2 [ss:conditional:2]: positive, with side between `s^β / 2` and
`s^β`. -/
theorem boxPeriod_spec {β h : ℝ} (hh : 0 < h) {l : ℕ} (hs : 4 * h ≤ (l * h) ^ β) :
    0 < boxPeriod β h l ∧ (l * h) ^ β / 2 ≤ boxPeriod β h l * h ∧
      boxPeriod β h l * h ≤ (l * h) ^ β := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (l * h) ^ β := ⟨_, rfl⟩
  rw [← hq] at hs ⊢
  have h0 : 0 < 2 * h := by linarith
  have hx : 2 ≤ q / (2 * h) := by rw [le_div_iff₀ h0]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊q / (2 * h)⌋₊ := ⟨_, rfl⟩
  have h1 : (m : ℝ) ≤ q / (2 * h) := hm ▸ Nat.floor_le (by linarith)
  have h2 : q / (2 * h) < m + 1 := hm ▸ Nat.lt_floor_add_one _
  have hb : boxPeriod β h l = 2 * m := by rw [hm, hq, boxPeriod]
  have h3 : (1 : ℝ) < m := by linarith
  have h4 : (m : ℝ) * (2 * h) ≤ q := (le_div_iff₀ h0).1 h1
  have h5 : q < (m + 1) * (2 * h) := (div_lt_iff₀ h0).1 h2
  have h6 : 0 < m := by exact_mod_cast zero_lt_one.trans h3
  have h7 : 1 * h ≤ m * h := mul_le_mul_of_nonneg_right h3.le hh.le
  rw [hb]
  push_cast
  exact ⟨by omega, by linarith, by linarith⟩

/-- An interval of positive finite length has a center `u`, which belongs to it, and a length `w`,
§70 [conditional]. -/
theorem window_center {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 < volume I)
    (h1 : volume I ≠ ∞) : ∃ u w : ℝ, 0 < w ∧ volume I = ENNReal.ofReal w ∧
      Set.Ioo (u - w / 2) (u + w / 2) ⊆ I ∧ I ⊆ Set.Icc (u - w / 2) (u + w / 2) := by
  obtain ⟨x, hx⟩ : I.Nonempty := nonempty_of_measure_ne_zero h0.ne'
  have ha : BddAbove I := by
    by_contra h
    rw [not_bddAbove_iff] at h
    refine h1 (top_unique ?_)
    rw [← Real.volume_Ici (a := x)]
    refine measure_mono fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := h y
    exact hI.out hx hz ⟨hy, hyz.le⟩
  have hb : BddBelow I := by
    by_contra h
    rw [not_bddBelow_iff] at h
    refine h1 (top_unique ?_)
    rw [← Real.volume_Iic (a := x)]
    refine measure_mono fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := h y
    exact hI.out hz hx ⟨hyz.le, hy⟩
  have hc : IsConnected I := ⟨⟨x, hx⟩, hI.isPreconnected⟩
  have s1 : Set.Ioo (sInf I) (sSup I) ⊆ I := hc.Ioo_csInf_csSup_subset hb ha
  have s2 : I ⊆ Set.Icc (sInf I) (sSup I) := fun y hy => ⟨csInf_le hb hy, le_csSup ha hy⟩
  have hv : volume I = ENNReal.ofReal (sSup I - sInf I) := by
    refine le_antisymm ((measure_mono s2).trans_eq Real.volume_Icc) ?_
    rw [← Real.volume_Ioo]
    exact measure_mono s1
  refine ⟨(sInf I + sSup I) / 2, sSup I - sInf I, ?_, hv, fun y hy => s1 ?_,
    fun y hy => ?_⟩
  · rwa [hv, ENNReal.ofReal_pos] at h0
  · obtain ⟨h3, h4⟩ := hy
    constructor <;> linarith
  · obtain ⟨h3, h4⟩ := s2 hy
    constructor <;> linarith

/-! ### The correlator at large distances -/

/-- "Choose `C₀` so even `s^{β/2}` exceeds this length by a positive power of `s`",
§70 [conditional]: the correlator at scaled distances at least `s^{β/2} / 100` is at most `s^{-D}`,
for every power `D`. -/
theorem far_power {β D C c : ℝ} (hβ : 0 < β) (hC : 1 ≤ C) (hc : 0 < c) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ s u t : ℝ, Real.exp (C₀ * (1 + |u|)) ≤ s → s ^ (β / 2) / 100 ≤ t →
      C * (1 + |u|) ^ C * Real.exp (-(c * t * Real.exp (-(C * (1 + |u|))))) ≤ s ^ (-D) := by
  have hb : 0 < β / 4 := by positivity
  have hlim := (isLittleO_log_rpow_atTop hb).bound (show 0 < c / 100 / (|D| + 1) by positivity)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (hlim.and (Filter.eventually_ge_atTop (1 : ℝ)))
  have a1 := abs_nonneg s₀
  have a2 : 0 < 4 * C / β := by positivity
  refine ⟨|s₀| + 2 * C + 4 * C / β, by linarith, fun s u t hs ht => ?_⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = |s₀| + 2 * C + 4 * C / β := ⟨_, rfl⟩
  rw [← hC₀] at hs
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + |u| := ⟨_, rfl⟩
  rw [← hx] at hs ⊢
  have hx1 : 1 ≤ x := by linarith [abs_nonneg u]
  have hspos : 0 < s := (Real.exp_pos _).trans_le hs
  have hss : s₀ ≤ s := by
    have h3 := Real.add_one_le_exp (C₀ * x)
    have h2 : |s₀| ≤ C₀ * x := by nlinarith
    linarith [le_abs_self s₀]
  obtain ⟨h1, h2⟩ := hs₀ s hss
  rw [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (by positivity)] at h1
  -- the prefactor
  have p1 : C * x ^ C ≤ s := by
    have q1 : x ^ C ≤ Real.exp (C * x) := by
      have q0 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc x ^ C ≤ Real.exp x ^ C := Real.rpow_le_rpow (by positivity) q0 (by positivity)
        _ = Real.exp (C * x) := by rw [← Real.exp_mul, mul_comm]
    have q2 : C ≤ Real.exp (C * x) := by nlinarith [Real.add_one_le_exp (C * x)]
    calc C * x ^ C ≤ Real.exp (C * x) * Real.exp (C * x) := by gcongr
      _ = Real.exp (2 * C * x) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C₀ * x) := by gcongr; linarith
      _ ≤ s := hs
  -- the length
  have p2 : s ^ (-(β / 4)) ≤ Real.exp (-(C * x)) := by
    rw [Real.rpow_neg hspos.le, Real.exp_neg]
    gcongr
    calc Real.exp (C * x) ≤ Real.exp (C₀ * x * (β / 4)) := by
          refine Real.exp_le_exp.2 ?_
          have e : 4 * C / β * (β / 4) = C := by field_simp
          have h3 : C ≤ C₀ * (β / 4) := by
            calc C = 4 * C / β * (β / 4) := e.symm
              _ ≤ C₀ * (β / 4) := by gcongr; linarith
          nlinarith
      _ = Real.exp (C₀ * x) ^ (β / 4) := Real.exp_mul _ _
      _ ≤ s ^ (β / 4) := Real.rpow_le_rpow (Real.exp_pos _).le hs hb.le
  have p3 : c / 100 * s ^ (β / 4) ≤ c * t * Real.exp (-(C * x)) := by
    have e : s ^ (β / 4) = s ^ (β / 2) * s ^ (-(β / 4)) := by
      rw [← Real.rpow_add hspos]
      ring_nf
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    calc c / 100 * s ^ (β / 4) = c * (s ^ (β / 2) / 100) * s ^ (-(β / 4)) := by rw [e]; ring
      _ ≤ c * t * Real.exp (-(C * x)) := by gcongr
  have p4 : (|D| + 1) * Real.log s ≤ c / 100 * s ^ (β / 4) := by
    calc (|D| + 1) * Real.log s ≤ (|D| + 1) * (c / 100 / (|D| + 1) * s ^ (β / 4)) := by gcongr
      _ = c / 100 * s ^ (β / 4) := by field_simp
  calc C * x ^ C * Real.exp (-(c * t * Real.exp (-(C * x))))
      ≤ s * Real.exp (-((|D| + 1) * Real.log s)) :=
        mul_le_mul p1 (Real.exp_le_exp.2 (neg_le_neg (p4.trans p3))) (Real.exp_pos _).le hspos.le
    _ = Real.exp (-(|D| * Real.log s)) := by
        nth_rewrite 1 [← Real.exp_log hspos]
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (Real.log s * -D) := by
        gcongr
        have := mul_le_mul_of_nonneg_right (le_abs_self D) (Real.log_nonneg h2)
        linarith
    _ = s ^ (-D) := by rw [Real.rpow_def_of_pos hspos]

/-! ### The two periods -/

/-- A scaled side `s ≥ e^{C₀ x}` has `e^{y x} ≤ s^a` for `y ≤ a C₀`. -/
private theorem condRows_exp_le_rpow {C₀ x s a y : ℝ} (hs : Real.exp (C₀ * x) ≤ s) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hy : y ≤ a * C₀) : Real.exp (y * x) ≤ s ^ a := by
  calc Real.exp (y * x) ≤ Real.exp (C₀ * x * a) := by
        refine Real.exp_le_exp.2 ?_
        calc y * x ≤ a * C₀ * x := by gcongr
          _ = C₀ * x * a := by ring
    _ = Real.exp (C₀ * x) ^ a := Real.exp_mul _ _
    _ ≤ s ^ a := Real.rpow_le_rpow (Real.exp_pos _).le hs ha

/-- **The inputs of §70 [conditional] at the two periods from the inputs at one torus**, in every
range of the mesh and the center. -/
theorem sampleStmt_of_base {R : ℝ → ℝ → Prop} (hR : ∀ h u, R h u → 0 < h ∧ h ≤ 1 / 20)
    (H : BaseStmt R) : SampleStmt R := by
  obtain ⟨C, c, hC, hc, H⟩ := H
  intro β D d hβ hβ1 hd
  obtain ⟨C₁, hC₁, hfar⟩ := far_power (β := β) (D := D) hβ hC hc
  -- the constant of the side of the squares
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C + 200 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = C₁ + (A + 200) / β + C / d := ⟨_, rfl⟩
  have k1 : 0 < (A + 200) / β := by
    have : 0 < A + 200 := by linarith
    positivity
  have k2 : 0 < C / d := by
    have : 0 < C := by linarith
    positivity
  refine ⟨C₀, by linarith, fun h u hhu sg hsg l _ hs => ?_⟩
  obtain ⟨hh, hh20⟩ := hR h u hhu
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = l * h := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + |u| := ⟨_, rfl⟩
  rw [← hsdef, ← hx] at hs
  have hu0 := abs_nonneg u
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hspos : 0 < s := (Real.exp_pos _).trans_le hs
  have hC0 : 1 ≤ C₀ := by linarith
  have hs1 : 1 ≤ s := (Real.one_le_exp (by positivity)).trans hs
  -- powers of `s`
  have hβC : A + 200 ≤ β * C₀ := by
    have e : β * ((A + 200) / β) = A + 200 := by field_simp
    calc A + 200 = β * ((A + 200) / β) := e.symm
      _ ≤ β * C₀ := by gcongr; linarith
  have hdC : C ≤ d * C₀ := by
    have e : d * (C / d) = C := by field_simp
    calc C = d * (C / d) := e.symm
      _ ≤ d * C₀ := by gcongr; linarith
  have b1 : Real.exp ((A + 200) * x) ≤ s ^ β := condRows_exp_le_rpow hs hx0 hβ.le hβC
  have b2 : Real.exp (100 * x) ≤ s ^ (β / 2) :=
    condRows_exp_le_rpow hs hx0 (by positivity) (by nlinarith)
  have b3 : (100 : ℝ) ≤ s ^ (β / 2) := by
    refine le_trans ?_ b2
    nlinarith [Real.add_one_le_exp (100 * x)]
  have b4 : s ^ β = s ^ (β / 2) * s ^ (β / 2) := by
    rw [← Real.rpow_add hspos]
    ring_nf
  have b5 : 4 * h ≤ s ^ β := by
    have : 100 * 100 ≤ s ^ (β / 2) * s ^ (β / 2) := by gcongr
    linarith
  obtain ⟨c1, c2, c3⟩ := boxPeriod_spec (β := β) hh (l := l) (hsdef ▸ b5)
  rw [← hsdef] at c2 c3
  have hsβ : s ^ β ≤ s := by
    calc s ^ β ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 hβ1
      _ = s := Real.rpow_one s
  -- one torus of scaled side `a` with `e^{A x} ≤ a ≤ s`
  have hside : ∀ (m : ℕ) [NeZero m], Real.exp (A * x) ≤ m * h → m * h ≤ s →
      SideInputs β D d sg h u s m := by
    intro m _ h1 h2
    have B : BaseBounds C c sg h u m := H h u hhu sg hsg m <| by
      rw [← hx]
      exact (Real.exp_le_exp.2 (by gcongr; linarith)).trans h1
    have h3 : A * x + 1 ≤ m * h := (Real.add_one_le_exp _).trans h1
    have h4 : 200 * x ≤ m * h := by nlinarith
    refine ⟨⟨hh, by linarith, by linarith, h2, by linarith, by linarith⟩, by linarith,
      fun J hJ hJm => pairLe_mono _ (fun k => ?_) (B.corr J hJ hJm), fun J hJ hJm => ?_⟩
    · split_ifs with h5
      · refine ENNReal.ofReal_le_ofReal (hfar s u (h * k) ?_ h5)
        rw [← hx]
        exact (Real.exp_le_exp.2 (by gcongr; linarith)).trans hs
      · exact le_top
    · refine (B.upper J hJ hJm).trans ?_
      rw [← hx]
      gcongr
      refine le_trans ?_ (condRows_exp_le_rpow hs hx0 hd.le hdC)
      linarith [Real.add_one_le_exp (C * x)]
  have hbig : Real.exp (A * x) ≤ s ^ β := (Real.exp_le_exp.2 (by gcongr; linarith)).trans b1
  have B : BaseBounds C c sg h u l := H h u hhu sg hsg l <| by
    rw [← hx, ← hsdef]
    exact (Real.exp_le_exp.2 (by gcongr; linarith)).trans (hbig.trans hsβ)
  refine ⟨hh20, ?_, c1, ?_, fun J hJ hJm => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsdef]
    exact hside l (hsdef ▸ hbig.trans hsβ) hsdef.ge
  · intro _
    rw [← hsdef]
    refine hside _ (le_trans ?_ c2) (c3.trans hsβ)
    rw [le_div_iff₀ two_pos]
    refine le_trans ?_ b1
    have h2e : (2 : ℝ) ≤ Real.exp (200 * x) := by nlinarith [Real.add_one_le_exp (200 * x)]
    calc Real.exp (A * x) * 2 ≤ Real.exp (A * x) * Real.exp (200 * x) := by gcongr
      _ = Real.exp ((A + 200) * x) := by rw [← Real.exp_add]; ring_nf
  · refine le_trans ?_ (B.lower J hJ hJm)
    rw [← hsdef, ← hx]
    gcongr
    rw [Real.rpow_neg hspos.le, Real.exp_neg]
    gcongr
    exact condRows_exp_le_rpow hs hx0 hd.le hdC
  · rwa [← hsdef]
  · rwa [← hsdef]
  · rw [← hsdef]
    linarith
  · rw [← hsdef]
    refine le_trans ?_ c2
    rw [b4]
    nlinarith

end AndersonEdge
