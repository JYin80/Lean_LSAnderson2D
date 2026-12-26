module

public import AndersonEdge.Common.CellGauss
public import AndersonEdge.Common.HostCharts
public import AndersonEdge.Common.Span

/-!
# The singular values on the cell constants

§25.5 [sub:common-path-5]: for a candidate `w` that is at least `e^{−2ηt}` on most of a list, the
map `a ↦ R⁰G⁰(w a)` on real cell constants is at least `e^{−6ηt}` on a space of dimension `n₁`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Return Anderson2D.RLists

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The orthogonal projection `Π` onto the cell constants, §25.5 [sub:common-path-5]. -/
def cellMean (cell : Site l → Option ι) (w : Site l → ℂ) (x : Site l) : ℂ :=
  (∑ y, if cell y = cell x then w y else 0) / (Nat.card {y // cell y = cell x} : ℂ)

/-! ### The projection onto the cell constants -/

omit [Fintype ι] in
/-- The projection of §25.5 [sub:common-path-5] as the average over the cell of `x`. -/
private theorem singValue_mean (cell : Site l → Option ι) (w : Site l → ℂ) (x : Site l) :
    cellMean cell w x = (∑ y ∈ Finset.univ.filter (fun y => cell y = cell x), w y) /
      ((Finset.univ.filter (fun y => cell y = cell x)).card : ℂ) := by
  unfold cellMean
  rw [Finset.sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Fintype ι] in
/-- The projection of §25.5 [sub:common-path-5] is additive. -/
private theorem singValue_mean_add (cell : Site l → Option ι) (f g : Site l → ℂ) (x : Site l) :
    cellMean cell (fun y => f y + g y) x = cellMean cell f x + cellMean cell g x := by
  simp only [singValue_mean, Finset.sum_add_distrib, add_div]

omit [Fintype ι] in
/-- The projection of §25.5 [sub:common-path-5] keeps the value of a function that is near to a
constant on the cell of `x`. -/
private theorem singValue_mean_near (cell : Site l → Option ι) (g : Site l → ℂ) (x : Site l)
    {b : ℝ} (h : ∀ y, cell y = cell x → ‖g x - g y‖ ≤ b) : ‖g x - cellMean cell g x‖ ≤ b := by
  set F := Finset.univ.filter (fun y => cell y = cell x) with hF
  have hpos : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.2 ⟨x, by simp [hF]⟩
  have hne : (F.card : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h1 : g x - cellMean cell g x = (∑ y ∈ F, (g x - g y)) / (F.card : ℂ) := by
    rw [singValue_mean, ← hF, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hne]
  rw [h1, norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul F _ b fun y hy =>
    h y (by simpa [hF] using hy)).trans_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- The projection of §25.5 [sub:common-path-5] is a contraction on a union of cells. -/
private theorem singValue_contraction (cell : Site l → Option ι) {U : Finset (Site l)}
    (hU : ∀ x ∈ U, ∀ y, cell x = cell y → y ∈ U) (g : Site l → ℂ) :
    ∑ x ∈ U, ‖cellMean cell g x‖ ^ 2 ≤ ∑ x ∈ U, ‖g x‖ ^ 2 := by
  set F : Site l → Finset (Site l) := fun x => Finset.univ.filter (fun y => cell y = cell x)
    with hF
  have hFmem : ∀ x y, y ∈ F x ↔ cell y = cell x := fun x y => by simp [hF]
  have hpos : ∀ x, (0 : ℝ) < (F x).card := fun x => by
    exact_mod_cast Finset.card_pos.2 ⟨x, (hFmem x x).2 rfl⟩
  have h1 : ∀ x, ‖cellMean cell g x‖ ^ 2 ≤ ∑ y ∈ F x, ‖g y‖ ^ 2 / (F x).card := by
    intro x
    have h2 : ‖∑ y ∈ F x, g y‖ ^ 2 ≤ (F x).card * ∑ y ∈ F x, ‖g y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    have h3 := hpos x
    rw [singValue_mean, norm_div, Complex.norm_natCast, div_pow, ← Finset.sum_div,
      div_le_div_iff₀ (by positivity) h3]
    exact (mul_le_mul_of_nonneg_right h2 h3.le).trans_eq (by ring)
  have h2 : ∀ x ∈ U, ∑ y ∈ F x, ‖g y‖ ^ 2 / (F x).card =
      ∑ y ∈ U, if cell y = cell x then ‖g y‖ ^ 2 / (F x).card else 0 := by
    intro x hx
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    rw [hFmem, Finset.mem_filter]
    exact ⟨fun h => ⟨hU x hx y h.symm, h⟩, fun h => h.2⟩
  refine (Finset.sum_le_sum fun x hx => (h1 x).trans_eq (h2 x hx)).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h3 : ∀ x ∈ U, (if cell y = cell x then ‖g y‖ ^ 2 / ((F x).card : ℝ) else 0) =
      if cell x = cell y then ‖g y‖ ^ 2 / ((F y).card : ℝ) else 0 := by
    intro x _
    by_cases h : cell x = cell y
    · have h4 : F x = F y := by simp only [hF, h]
      rw [ite_eq_left h.symm, ite_eq_left h, h4]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have h4 : U.filter (fun x => cell x = cell y) = F y := by
    ext x
    rw [Finset.mem_filter, hFmem]
    exact ⟨fun h => h.2, fun h => ⟨hU y hy x h.symm, h⟩⟩
  rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, h4, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (hpos y).ne']

/-! ### The basis of the cell constants -/

/-- The coordinates in the basis of the cell constants are an isometry,
§25.5 [sub:common-path-5]. -/
theorem cellField_norm {cell : Site l → Option ι} (hc : ∀ i, ∃ x, cell x = some i) (a : ι → ℝ) :
    ∑ x, cellField cell a x ^ 2 = ∑ i, a i ^ 2 := by
  have h1 : ∀ x, cellField cell a x ^ 2 =
      ∑ i, if cell x = some i then a i ^ 2 / (Nat.card {y // cell y = some i} : ℝ) else 0 := by
    intro x
    unfold cellField
    rcases h : cell x with _ | j
    · simp
    · simp [div_pow, Real.sq_sqrt]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (Finset.univ.filter fun x => cell x = some i).card =
      Nat.card {y // cell y = some i} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 : (Nat.card {y // cell y = some i} : ℝ) ≠ 0 := by
    obtain ⟨x, hx⟩ := hc i
    have : Nonempty {y // cell y = some i} := ⟨⟨x, hx⟩⟩
    exact_mod_cast (Nat.card_pos (α := {y // cell y = some i})).ne'
  rw [← Finset.sum_filter, Finset.sum_const, h2, nsmul_eq_mul, mul_div_cancel₀ _ h3]

omit [NeZero l] [Fintype ι] [DecidableEq ι] in
/-- The synthesis of cell constants is additive, §25.5 [sub:common-path-5]. -/
private theorem singValue_field_add (cell : Site l → Option ι) (a b : ι → ℝ) (x : Site l) :
    cellField cell (fun i => a i + b i) x = cellField cell a x + cellField cell b x := by
  unfold cellField
  rcases cell x with _ | j
  · simp
  · exact add_div _ _ _

omit [NeZero l] [Fintype ι] [DecidableEq ι] in
/-- The synthesis of cell constants commutes with scalars, §25.5 [sub:common-path-5]. -/
private theorem singValue_field_smul (cell : Site l → Option ι) (c : ℝ) (a : ι → ℝ)
    (x : Site l) : cellField cell (fun i => c * a i) x = c * cellField cell a x := by
  unfold cellField
  rcases cell x with _ | j
  · simp
  · exact mul_div_assoc _ _ _

/-! ### The two conditions on a candidate -/

/-- The two conditions on a candidate `w`, §25.5 [sub:common-path-5] after (25.8) [eq:G102]: with
`|W| ≥ e^{−ηt}` and oscillation at most `e^{−θt/100}` on the list and `‖W − w‖ ≤ e^{−θt/3}`, the
part of `w` off the cell constants is at most `e^{−θt/200}` on the list, and `|Πw| < e^{−2ηt}` on a
part of area at most `e^{−θt/3}` of each set. -/
theorem candidate_rows {θ η t h : ℝ} (hη : 0 < η ∧ 1000 * η ≤ θ) (ht : 10000 ≤ θ * t)
    (hηt : Real.log 4 ≤ η * t) (hh : 0 < h) {cell : Site l → Option ι} {k : ℕ}
    {L : Fin k → Finset (Site l)}
    (hL : ∀ i, ∀ x ∈ L i, cell x ≠ none ∧ ∀ y, cell x = cell y → y ∈ L i)
    (hdis : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (hA : ∀ i, h ^ 2 * ((L i).card : ℝ) ≤ 1)
    (hk : (k : ℝ) ≤ Real.exp (θ * t / 1000)) {W w : Site l → ℂ}
    (hW : ∀ i, ∀ x ∈ L i, Real.exp (-(η * t)) ≤ ‖W x‖ ∧
      ∀ y, cell x = cell y → ‖W x - W y‖ ≤ Real.exp (-(θ * t / 100)))
    (hw : h ^ 2 * ∑ x ∈ Finset.univ.biUnion L, ‖W x - w x‖ ^ 2 ≤ Real.exp (-(2 * θ * t / 3))) :
    h ^ 2 * ∑ x ∈ Finset.univ.biUnion L, ‖w x - cellMean cell w x‖ ^ 2 ≤
        Real.exp (-(θ * t / 100)) ∧
      ∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧ ‖cellMean cell w x‖ < Real.exp (-(2 * η * t))} : ℝ) ≤
        Real.exp (-(θ * t / 3)) := by
  classical
  have hθ : 0 < θ := by linarith [hη.1, hη.2]
  have htp : 0 < t := by
    by_contra hc
    have : θ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (not_lt.1 hc)
    linarith
  have h9 : 1000 * (η * t) ≤ θ * t := by
    have := mul_le_mul_of_nonneg_right hη.2 htp.le
    linarith
  have h4 : (4 : ℝ) ≤ Real.exp (η * t) := (Real.log_le_iff_le_exp (by norm_num)).1 hηt
  have hηt0 : 0 ≤ η * t := mul_nonneg hη.1.le htp.le
  obtain ⟨U, hU⟩ : ∃ U, U = Finset.univ.biUnion L := ⟨_, rfl⟩
  rw [← hU] at hw ⊢
  have hUmem : ∀ x, x ∈ U ↔ ∃ i, x ∈ L i := fun x => by simp [hU]
  have hUc : ∀ x ∈ U, ∀ y, cell x = cell y → y ∈ U := by
    intro x hx y hxy
    obtain ⟨i, hi⟩ := (hUmem x).1 hx
    exact (hUmem y).2 ⟨i, (hL i x hi).2 y hxy⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = fun x => w x - W x := ⟨_, rfl⟩
  have hg2 : h ^ 2 * ∑ x ∈ U, ‖g x‖ ^ 2 ≤ Real.exp (-(2 * θ * t / 3)) := by
    refine le_trans (le_of_eq ?_) hw
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [hg, norm_sub_rev])
  have hmean : ∀ x, cellMean cell w x = cellMean cell g x + cellMean cell W x := by
    intro x
    rw [← singValue_mean_add]
    have e : (fun y => g y + W y) = w := funext fun y => by rw [hg]; ring
    rw [e]
  have hosc : ∀ x ∈ U, ‖W x - cellMean cell W x‖ ≤ Real.exp (-(θ * t / 100)) := by
    intro x hx
    obtain ⟨i, hi⟩ := (hUmem x).1 hx
    exact singValue_mean_near cell W x fun y hy => (hW i x hi).2 y hy.symm
  have hcontr := singValue_contraction cell hUc g
  refine ⟨?_, fun i => ?_⟩
  · have hcard : h ^ 2 * (U.card : ℝ) ≤ k := by
      have h1 : (U.card : ℝ) ≤ ∑ i, ((L i).card : ℝ) := by
        rw [hU]
        exact_mod_cast Finset.card_biUnion_le
      refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg h)).trans ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i _ => hA i).trans_eq (by simp)
    have h1 : ∀ x ∈ U, ‖w x - cellMean cell w x‖ ^ 2 ≤
        4 * ‖g x‖ ^ 2 + 4 * ‖cellMean cell g x‖ ^ 2 + 2 * Real.exp (-(θ * t / 100)) ^ 2 := by
      intro x hx
      have e : w x - cellMean cell w x =
          (g x - cellMean cell g x) + (W x - cellMean cell W x) := by
        rw [hmean x, hg]
        ring
      have h2 : ‖g x - cellMean cell g x‖ ^ 2 ≤
          2 * (‖g x‖ ^ 2 + ‖cellMean cell g x‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
      have h3 : ‖w x - cellMean cell w x‖ ^ 2 ≤
          2 * (‖g x - cellMean cell g x‖ ^ 2 + ‖W x - cellMean cell W x‖ ^ 2) := by
        rw [e]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (hosc x hx) 2
      linarith
    have h2 : ∑ x ∈ U, ‖w x - cellMean cell w x‖ ^ 2 ≤
        8 * (∑ x ∈ U, ‖g x‖ ^ 2) + 2 * Real.exp (-(θ * t / 100)) ^ 2 * U.card := by
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      nlinarith
    have h3 : Real.exp (-(θ * t / 100)) ^ 2 * (k : ℝ) ≤ Real.exp (-(19 * θ * t / 1000)) := by
      refine (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans_eq ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h5 : 8 * Real.exp (-(2 * θ * t / 3)) ≤ Real.exp (-(θ * t / 100)) / 2 := by
      have e : Real.exp (-(θ * t / 100)) =
          Real.exp (-(2 * θ * t / 3)) * Real.exp (197 * (θ * t) / 300) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h6 : (16 : ℝ) ≤ Real.exp (197 * (θ * t) / 300) := by
        linarith [Real.add_one_le_exp (197 * (θ * t) / 300)]
      rw [e]
      nlinarith [Real.exp_pos (-(2 * θ * t / 3))]
    have h6 : 2 * Real.exp (-(19 * θ * t / 1000)) ≤ Real.exp (-(θ * t / 100)) / 2 := by
      have e : Real.exp (-(θ * t / 100)) =
          Real.exp (-(19 * θ * t / 1000)) * Real.exp (9 * (θ * t) / 1000) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h7 : (4 : ℝ) ≤ Real.exp (9 * (θ * t) / 1000) := by
        linarith [Real.add_one_le_exp (9 * (θ * t) / 1000)]
      rw [e]
      nlinarith [Real.exp_pos (-(19 * θ * t / 1000))]
    have h7 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    have h8 := mul_le_mul_of_nonneg_left hcard (sq_nonneg (Real.exp (-(θ * t / 100))))
    nlinarith
  · have hcardE : Nat.card {x // x ∈ L i ∧ ‖cellMean cell w x‖ < Real.exp (-(2 * η * t))} =
        ((L i).filter fun x => ‖cellMean cell w x‖ < Real.exp (-(2 * η * t))).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ fun x => Finset.mem_filter
    rw [hcardE]
    obtain ⟨E, hE⟩ : ∃ E, E = (L i).filter
        (fun x => ‖cellMean cell w x‖ < Real.exp (-(2 * η * t))) := ⟨_, rfl⟩
    rw [← hE]
    have hEU : E ⊆ U := fun x hx =>
      (hUmem x).2 ⟨i, (Finset.mem_filter.1 (hE ▸ hx)).1⟩
    have hsq : Real.exp (-(2 * η * t)) = Real.exp (-(η * t)) * Real.exp (-(η * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hquarter : Real.exp (-(η * t)) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    have hsmall : Real.exp (-(2 * η * t)) ≤ Real.exp (-(η * t)) / 4 := by
      rw [hsq]
      have := mul_le_mul_of_nonneg_left hquarter (Real.exp_pos (-(η * t))).le
      linarith
    have hosc' : Real.exp (-(θ * t / 100)) ≤ Real.exp (-(η * t)) / 4 :=
      (Real.exp_le_exp.2 (by linarith)).trans hsmall
    have h1 : ∀ x ∈ E, (Real.exp (-(η * t)) / 2) ^ 2 ≤ ‖cellMean cell g x‖ ^ 2 := by
      intro x hx
      obtain ⟨hxi, hxw⟩ := Finset.mem_filter.1 (hE ▸ hx)
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h2 := hosc x (hEU hx)
      have h3 := (hW i x hxi).1
      have e : W x = (W x - cellMean cell W x) + (cellMean cell w x - cellMean cell g x) := by
        rw [hmean x]
        ring
      have h5 : ‖W x‖ ≤ ‖W x - cellMean cell W x‖ +
          (‖cellMean cell w x‖ + ‖cellMean cell g x‖) := by
        conv_lhs => rw [e]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      linarith
    have h2 : (E.card : ℝ) * (Real.exp (-(η * t)) / 2) ^ 2 ≤ ∑ x ∈ U, ‖g x‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact ((Finset.sum_le_sum h1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hEU fun _ _ _ => sq_nonneg _)).trans hcontr
    have h3 : h ^ 2 * (E.card : ℝ) * (Real.exp (-(η * t)) / 2) ^ 2 ≤
        Real.exp (-(2 * θ * t / 3)) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg h)).trans hg2
    have h5 : Real.exp (-(2 * θ * t / 3)) ≤
        Real.exp (-(θ * t / 3)) * (Real.exp (-(η * t)) / 2) ^ 2 := by
      have e : (Real.exp (-(η * t)) / 2) ^ 2 = Real.exp (-(2 * η * t)) / 4 := by
        rw [hsq]
        ring
      have h6 : 4 * Real.exp (-(θ * t / 3)) ≤ Real.exp (-(2 * η * t)) := by
        have h7 : 4 * Real.exp (-(θ * t / 3)) ≤
            Real.exp (η * t) * Real.exp (-(θ * t / 3)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        rw [← Real.exp_add] at h7
        exact h7.trans (Real.exp_le_exp.2 (by linarith))
      have h8 : Real.exp (-(2 * θ * t / 3)) =
          Real.exp (-(θ * t / 3)) * Real.exp (-(θ * t / 3)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e, h8]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    exact le_of_mul_le_mul_right (h3.trans h5) (by positivity)

/-! ### The Ward identity -/

/-- The Ward identity `(RG)ᴴ(RG) = Im G` at a positive solution, used in §25.5
[sub:common-path-5] for complex inputs. -/
private theorem singValue_gram {d : RespData l} (hd : Stage.SrcRoot d) :
    (Rmat d * d.G)ᴴ * (Rmat d * d.G) = (d.G.map Complex.im).map Complex.ofReal := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = (Stage.realL d).map Complex.ofReal - Complex.I • 1 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [nonsing_inv_apply_not_isUnit d.C hn] at hC
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun N : Matrix (Site l) (Site l) ℂ => (N x x).im) hC
    simp [hM] at this
  have h1 : d.C * M = 1 := by rw [← hC]; exact mul_nonsing_inv _ hu
  have h2 : M * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hu
  have hMT : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hCT : d.Cᵀ = d.C := by
    have e : M⁻¹ = d.C := inv_eq_left_inv h1
    rw [← e, transpose_nonsing_inv, hMT]
  have hMH : Mᴴ - M = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    rw [hM]
    simp only [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.map_apply,
      smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      hL.apply a b]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, map_one]
      ring
    · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab), map_zero]
      ring
  have h3 : d.Cᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h2, conjTranspose_one]
  have h4 : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    have e1 : d.Cᴴ * Mᴴ * d.C = d.C := by rw [h3, Matrix.one_mul]
    have e2 : d.Cᴴ * M * d.C = d.Cᴴ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    calc d.C - d.Cᴴ = d.Cᴴ * (Mᴴ - M) * d.C := by
          rw [Matrix.mul_sub, Matrix.sub_mul, e1, e2]
      _ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
          rw [hMH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  ext a b
  have key : (d.Cᴴ * d.C) a b = ((d.C a b).im : ℂ) := by
    have e := congrFun (congrFun h4 a) b
    have hsym : d.C b a = d.C a b := congrFun (congrFun hCT a) b
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hsym, Complex.star_def,
      Complex.sub_conj, smul_eq_mul] at e
    have h2I : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    refine mul_left_cancel₀ h2I (e.symm.trans ?_)
    push_cast
    ring
  have h5 : (d.Cᴴ * d.C) a b = ((d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) : ℝ) : ℂ) *
      ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) a b := by
    simp only [Matrix.mul_apply (M := d.Cᴴ), Matrix.mul_apply (M := (Rmat d * d.G)ᴴ),
      conjTranspose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hs : ((Real.sqrt (d.y c) : ℝ) : ℂ) * (Real.sqrt (d.y c) : ℂ) = (d.y c : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy c).le]
    have hs' : ((Real.sqrt (d.β * d.y c) : ℝ) : ℂ) * (Real.sqrt (d.β * d.y c) : ℂ) =
        (d.β : ℂ) * (d.y c : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ.le (hy c).le),
        Complex.ofReal_mul]
    simp only [Rmat, diagonal_mul, RespData.C, of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination ((d.β : ℂ) ^ 2 * (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y b) : ℂ) *
        (starRingEnd ℂ) (d.G c a) * d.G c b) * hs -
      ((d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y b) : ℂ) *
        (starRingEnd ℂ) (d.G c a) * d.G c b) * hs'
  have h6 : (d.C a b).im =
      d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) * (d.G a b).im := by
    simp only [RespData.C, of_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hne : ((d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := by
    have ha := Real.sqrt_pos.2 (hy a)
    have hb := Real.sqrt_pos.2 (hy b)
    exact Complex.ofReal_ne_zero.2 (mul_pos (mul_pos hβ ha) hb).ne'
  refine mul_left_cancel₀ hne (h5.symm.trans (key.trans ?_))
  rw [h6, Complex.ofReal_mul]
  simp only [Matrix.map_apply]

/-- `‖Bu‖²` for complex `u` when `BᴴB` is a real matrix, §25.5 [sub:common-path-5]. -/
private theorem singValue_quad {B : Matrix (Site l) (Site l) ℂ} {M : Matrix (Site l) (Site l) ℝ}
    (h : Bᴴ * B = M.map Complex.ofReal) (u : Site l → ℂ) :
    l2sq (B *ᵥ u) = ∑ x, ∑ z, M x z * ((u x).re * (u z).re + (u x).im * (u z).im) := by
  have h1 : (l2sq (B *ᵥ u) : ℂ) = star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    simp only [l2sq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h2 : star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = star u ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h]
  have h3 := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re] at h3
  rw [h3]
  simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `‖Bu‖² ≤ K‖u‖₁²` when the entries of the real matrix `BᴴB` are at most `K`, the Ward and entry
cap bound of §25.5 [sub:common-path-5]. -/
private theorem singValue_cap {B : Matrix (Site l) (Site l) ℂ} {M : Matrix (Site l) (Site l) ℝ}
    (h : Bᴴ * B = M.map Complex.ofReal) {K : ℝ} (hK : ∀ x z, |M x z| ≤ K) (u : Site l → ℂ) :
    l2sq (B *ᵥ u) ≤ K * (∑ x, ‖u x‖) ^ 2 := by
  rw [singValue_quad h, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : |(u x).re * (u z).re + (u x).im * (u z).im| ≤ ‖u x‖ * ‖u z‖ := by
    have := Complex.abs_re_le_norm ((starRingEnd ℂ) (u x) * u z)
    rw [norm_mul, Complex.norm_conj] at this
    simpa [Complex.mul_re] using this
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hK x z) h1 (abs_nonneg _) ((abs_nonneg _).trans (hK x z))

/-! ### Real inputs -/

omit [DecidableEq ι] in
/-- The passage to real inputs of §25.5 [sub:common-path-5]: a lower bound for the real and
imaginary parts of the elements of a complex space of dimension `r` gives a real space of dimension
at least `r` with a lower bound. -/
private theorem singValue_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℕ} (T : EuclideanSpace ℝ ι →ₗ[ℝ] F) (m : ℝ)
    (J : (Fin r → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hJ : ∀ v, v ≠ 0 → ∀ z₁ z₂ : EuclideanSpace ℝ ι, (∀ i, z₁ i = (J v i).re) →
      (∀ i, z₂ i = (J v i).im) →
      2 * m * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ ‖T z₁‖ ^ 2 + ‖T z₂‖ ^ 2 ∧
        0 < ‖T z₁‖ ^ 2 + ‖T z₂‖ ^ 2) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ ι), r ≤ Module.finrank ℝ V ∧
      ∀ a ∈ V, m * ‖a‖ ^ 2 ≤ ‖T a‖ ^ 2 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι,
      S = LinearMap.adjoint T ∘ₗ T := ⟨_, rfl⟩
  have hSs : S.IsSymmetric := hS ▸ LinearMap.isSymmetric_adjoint_comp_self T
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ (EuclideanSpace ℝ ι) = n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = hSs.eigenvectorBasis hn := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hSs.eigenvalues hn := ⟨_, rfl⟩
  have hSe : ∀ i, S (e i) = μ i • e i := fun i => by
    rw [he, hμ]
    exact hSs.apply_eigenvectorBasis hn i
  have hQ : ∀ a, ‖T a‖ ^ 2 = ∑ i, μ i * (inner ℝ (e i) a) ^ 2 := by
    intro a
    have h1 : ‖T a‖ ^ 2 = inner ℝ (S a) a := by
      rw [hS, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have h2 : S a = ∑ i, (inner ℝ (e i) a * μ i) • e i := by
      conv_lhs => rw [← e.sum_repr' a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hSe, smul_smul]
    rw [h1, h2, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    ring
  have hN : ∀ a, ‖a‖ ^ 2 = ∑ i, (inner ℝ (e i) a) ^ 2 := fun a => (e.sum_sq_inner_right a).symm
  obtain ⟨V, hV⟩ : ∃ V, V = Submodule.span ℝ (Set.range fun i : {i // m ≤ μ i} => e i) :=
    ⟨_, rfl⟩
  have hVdim : Module.finrank ℝ V = Fintype.card {i // m ≤ μ i} := by
    rw [hV]
    exact finrank_span_eq_card (e.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  have hV0 : ∀ a ∈ V, ∀ j, ¬ m ≤ μ j → inner ℝ (e j) a = 0 := by
    intro a ha j hj
    rw [hV] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact e.orthonormal.2 fun h => hj (h ▸ i.property)
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  refine ⟨V, ?_, fun a ha => ?_⟩
  · rw [hVdim]
    by_contra hc
    rw [not_le] at hc
    obtain ⟨K, hK⟩ : ∃ K : (Fin r → ℂ) →ₗ[ℂ] ({i // m ≤ μ i} → ℂ),
        K = (Matrix.mulVecLin (Matrix.of fun (j : {i // m ≤ μ i}) (x : ι) =>
          ((e j x : ℝ) : ℂ))).comp J := ⟨_, rfl⟩
    have hker : LinearMap.ker K ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
    have h1 : ∀ j : {i // m ≤ μ i}, ∑ x, ((e j x : ℝ) : ℂ) * J v x = 0 := fun j => by
      have := congrFun (LinearMap.mem_ker.1 hv) j
      rw [hK] at this
      simpa [mulVec, dotProduct] using this
    obtain ⟨z₁, hz₁⟩ : ∃ z : EuclideanSpace ℝ ι, ∀ i, z i = (J v i).re :=
      ⟨WithLp.toLp 2 fun i => (J v i).re, fun _ => rfl⟩
    obtain ⟨z₂, hz₂⟩ : ∃ z : EuclideanSpace ℝ ι, ∀ i, z i = (J v i).im :=
      ⟨WithLp.toLp 2 fun i => (J v i).im, fun _ => rfl⟩
    have h2 : ∀ j, m ≤ μ j → inner ℝ (e j) z₁ = 0 ∧ inner ℝ (e j) z₂ = 0 := by
      intro j hj
      have h3 := h1 ⟨j, hj⟩
      constructor
      · have := congrArg Complex.re h3
        simpa [PiLp.inner_apply, Complex.re_sum, hz₁, mul_comm] using this
      · have := congrArg Complex.im h3
        simpa [PiLp.inner_apply, Complex.im_sum, hz₂, mul_comm] using this
    have h4 : ∀ z : EuclideanSpace ℝ ι, (∀ j, m ≤ μ j → inner ℝ (e j) z = 0) →
        ‖T z‖ ^ 2 ≤ m * ‖z‖ ^ 2 := by
      intro z hz
      rw [hQ, hN, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : m ≤ μ j
      · simp [hz j hj]
      · exact mul_le_mul_of_nonneg_right (le_of_not_ge hj) (sq_nonneg _)
    obtain ⟨h5, h6⟩ := hJ v hv0 z₁ z₂ hz₁ hz₂
    have h7 := h4 z₁ fun j hj => (h2 j hj).1
    have h8 := h4 z₂ fun j hj => (h2 j hj).2
    linarith
  · rw [hQ, hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : m ≤ μ j
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · simp [hV0 a ha j hj]

/-! ### The singular values -/

/-- The singular values, §25.5 [sub:common-path-5] after (25.8) [eq:G102]: from the retained span of
the list and the two conditions on `w`, a real space of dimension at least `c₂k/log(2 + k)` of
coordinates `a` on which `‖R⁰G⁰(w · a)‖ ≥ e^{−6ηt}h⁻¹|a|`. The map with real input has the loss
`1/√2`. -/
theorem singular_space {θ η α t h C c₂ : ℝ} (hη : 0 < η ∧ 2000 * η ≤ θ) (hα : 0 < α ∧ 100 * α ≤ η)
    (hηt : 1000 + 8 * Real.log (2 + C + t) ≤ η * t) (hh : 0 < h) (hC : 1 ≤ C) (ht : 1 ≤ t)
    {d : RespData l} (hd : Stage.SrcRoot d)
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) {cell : Site l → Option ι}
    (hc : ∀ i, ∃ x, cell x = some i) {k : ℕ} (hk : 1 ≤ k ∧ (k : ℝ) ≤ t)
    {L : Fin k → Finset (Site l)}
    (hL : ∀ i, ∀ x ∈ L i, cell x ≠ none ∧ ∀ y, cell x = cell y → y ∈ L i)
    (hdis : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hA : ∀ i, 1 / (C * t ^ 2) ≤ h ^ 2 * ((L i).card : ℝ) ∧ h ^ 2 * ((L i).card : ℝ) ≤ 1) {H : ℝ}
    (hs : SpanOK d (listMat L) c₂ (Real.exp (-(2 * η * t))) H) {w : Site l → ℂ}
    (h1 : h ^ 2 * ∑ x ∈ Finset.univ.biUnion L, ‖w x - cellMean cell w x‖ ^ 2 ≤
        Real.exp (-(θ * t / 100)))
    (h2 : ∀ i, h ^ 2 * (Nat.card {x // x ∈ L i ∧ ‖cellMean cell w x‖ < Real.exp (-(2 * η * t))} : ℝ)
        ≤ Real.exp (-(θ * t / 3))) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ ι), c₂ * (k / Real.log (2 + k)) ≤ Module.finrank ℝ V ∧
      ∀ a ∈ V, Real.exp (-(6 * η * t)) / h * ‖a‖ ≤ Real.sqrt (l2sq ((Rmat d * d.G) *ᵥ fun x =>
        w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ))) := by
  classical
  -- the sizes
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log (2 + C + t) := ⟨_, rfl⟩
  rw [← hΛ] at hηt
  have heΛ : Real.exp Λ = 2 + C + t := by rw [hΛ, Real.exp_log (by linarith)]
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Real.log_nonneg (by linarith)
  have hηt0 : 1000 ≤ η * t := by linarith
  have hθt : 2000 * (η * t) ≤ θ * t := by
    have := mul_le_mul_of_nonneg_right hη.2 (by linarith : (0 : ℝ) ≤ t)
    linarith
  have hαt : 100 * (α * t) ≤ η * t := by
    have := mul_le_mul_of_nonneg_right hα.2 (by linarith : (0 : ℝ) ≤ t)
    linarith
  have hCΛ : C ≤ Real.exp Λ := by linarith
  have htΛ : t ≤ Real.exp Λ := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have hC0 : (0 : ℝ) < C := by linarith
  -- the Ward identity
  obtain ⟨r, D, hr, hD, hsp⟩ := hs
  obtain ⟨B, hB⟩ : ∃ B, B = Rmat d * d.G := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℝ, M = d.G.map Complex.im := ⟨_, rfl⟩
  have hBM : Bᴴ * B = M.map Complex.ofReal := by
    rw [hB, hM]
    exact singValue_gram hd
  rw [← hB]
  have hMK : ∀ x z, |M x z| ≤ Real.exp (α * t) := fun x z => by
    have h3 := hcap x z
    have h4 : 0 < 1 / d.y x := one_div_pos.2 (hd.2.2.1 x)
    rw [hM, Matrix.map_apply]
    exact (Complex.abs_im_le_norm _).trans (by linarith)
  have hN2 : ∀ u : Site l → ℂ,
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ ^ 2 = l2sq u := fun u => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [l2sq]
  have hBu : ∀ u : Site l → ℂ, ‖(WithLp.toLp 2 (B *ᵥ u) : EuclideanSpace ℂ (Site l))‖ ≤
      Real.exp (α * t / 2) * ∑ x, ‖u x‖ := by
    intro u
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hN2, mul_pow, ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * (α * t / 2) = α * t by push_cast; ring]
    exact singValue_cap hBM hMK u
  -- the cell constants supported on the lists
  obtain ⟨P, hP⟩ : ∃ P, P = cellMean cell w := ⟨_, rfl⟩
  rw [← hP] at h1 h2
  have hPc : ∀ x y, cell x = cell y → P x = P y := fun x y hxy => by
    rw [hP]
    unfold cellMean
    rw [hxy]
  obtain ⟨E, hE⟩ : ∃ E : Fin k → Finset (Site l),
      E = fun j => (L j).filter fun x => Real.exp (-(2 * η * t)) ≤ ‖P x‖ := ⟨_, rfl⟩
  have hEmem : ∀ j x, x ∈ E j ↔ x ∈ L j ∧ Real.exp (-(2 * η * t)) ≤ ‖P x‖ := fun j x => by
    rw [hE]
    exact Finset.mem_filter
  have hEc : ∀ j x y, cell x = cell y → x ∈ E j → y ∈ E j := by
    intro j x y hxy hx
    rw [hEmem] at hx ⊢
    exact ⟨(hL j x hx.1).2 y hxy, hPc x y hxy ▸ hx.2⟩
  have hLpos : ∀ j, (0 : ℝ) < (L j).card := by
    intro j
    by_contra hcon
    have h3 : ((L j).card : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    have h4 := (hA j).1
    rw [h3, mul_zero] at h4
    have : 0 < 1 / (C * t ^ 2) := by positivity
    linarith
  have hLinv : ∀ j, ((L j).card : ℝ)⁻¹ ≤ C * t ^ 2 * h ^ 2 := by
    intro j
    have h3 := (hA j).1
    rw [div_le_iff₀ (by positivity)] at h3
    rw [inv_le_iff_one_le_mul₀ (hLpos j)]
    linarith
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Site l) (Fin k) ℂ,
      F = of fun x j => if x ∈ E j then (((L j).card : ℂ) * P x)⁻¹ else 0 := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → Site l, ∀ i, cell (x₀ i) = some i :=
    ⟨fun i => (hc i).choose, fun i => (hc i).choose_spec⟩
  obtain ⟨N, hN⟩ : ∃ N : ι → ℝ, N = fun i => Real.sqrt (Nat.card {y // cell y = some i}) :=
    ⟨_, rfl⟩
  have hN0 : ∀ i, 0 < N i := fun i => by
    have : Nonempty {y // cell y = some i} := ⟨⟨x₀ i, hx₀ i⟩⟩
    rw [hN]
    exact Real.sqrt_pos.2 (by exact_mod_cast Nat.card_pos)
  obtain ⟨J, hJdef⟩ : ∃ J : (Fin r → ℂ) →ₗ[ℂ] (ι → ℂ), J = Matrix.mulVecLin
      (of fun i a => (F * D.map Complex.ofReal) (x₀ i) a * (N i : ℂ)) := ⟨_, rfl⟩
  -- the real map
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℂ (Site l),
      ∀ a, T a = WithLp.toLp 2 (B *ᵥ fun x =>
        w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ)) := by
    refine ⟨{ toFun := fun a => WithLp.toLp 2 (B *ᵥ fun x =>
                w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ))
              map_add' := fun a b => ?_
              map_smul' := fun c a => ?_ }, fun _ => rfl⟩
    · have e : (fun x => w x * ((cellField cell (fun i => (a + b) i) x : ℝ) : ℂ)) =
          (fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ)) +
            fun x => w x * ((cellField cell (fun i => b i) x : ℝ) : ℂ) := by
        funext x
        simp only [PiLp.add_apply, Pi.add_apply, singValue_field_add, Complex.ofReal_add,
          mul_add]
      rw [e, mulVec_add, WithLp.toLp_add]
    · have e : (fun x => w x * ((cellField cell (fun i => (c • a) i) x : ℝ) : ℂ)) =
          c • fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ) := by
        funext x
        simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, singValue_field_smul,
          Complex.ofReal_mul, Complex.real_smul]
        ring
      rw [e, mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]
  -- the lower bound on the complex space
  have main : ∀ v : Fin r → ℂ, v ≠ 0 → ∀ z₁ z₂ : EuclideanSpace ℝ ι,
      (∀ i, z₁ i = (J v i).re) → (∀ i, z₂ i = (J v i).im) →
      2 * (Real.exp (-(8 * η * t)) / (4 * h ^ 2)) * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤
          ‖T z₁‖ ^ 2 + ‖T z₂‖ ^ 2 ∧ 0 < ‖T z₁‖ ^ 2 + ‖T z₂‖ ^ 2 := by
    intro v hv z₁ z₂ hz₁ hz₂
    obtain ⟨c, hcdef⟩ : ∃ c : Fin k → ℂ, c = D.map Complex.ofReal *ᵥ v := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : Site l → ℂ, f = F *ᵥ c := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = Real.sqrt (∑ a, ‖v a‖ ^ 2) := ⟨_, rfl⟩
    have hn2 : n ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
      rw [hn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hn0 : 0 < n := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
      rw [hn]
      refine Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨a, Finset.mem_univ _, ?_⟩)
      exact pow_pos (norm_pos_iff.2 ha) 2
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre : ∀ {m p : Type} [Fintype p] (A : Matrix m p ℝ) (u : p → ℂ) (x : m),
        ((A.map Complex.ofReal *ᵥ u) x).re = (A *ᵥ fun a => (u a).re) x ∧
          ((A.map Complex.ofReal *ᵥ u) x).im = (A *ᵥ fun a => (u a).im) x := by
      intro m p _ A u x
      constructor <;> simp [mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
    have hDD : ∀ u : Fin r → ℝ, ∑ j, ((D *ᵥ u) j) ^ 2 = ∑ a, u a ^ 2 := by
      intro u
      have : (D *ᵥ u) ⬝ᵥ (D *ᵥ u) = u ⬝ᵥ u := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hD, one_mulVec]
      simpa only [dotProduct, ← sq] using this
    have hcn : ∑ j, ‖c j‖ ^ 2 = n ^ 2 := by
      have h3 : ∀ j, ‖c j‖ ^ 2 = ((D *ᵥ fun a => (v a).re) j) ^ 2 +
          ((D *ᵥ fun a => (v a).im) j) ^ 2 := fun j => by
        rw [hsq, hcdef, (hre D v j).1, (hre D v j).2]
      rw [hn2]
      simp only [h3, hsq (v _), Finset.sum_add_distrib, hDD]
    -- the retained span
    obtain ⟨S, hSdef⟩ : ∃ S : Site l → ℂ, S = (listMat L).map Complex.ofReal *ᵥ c := ⟨_, rfl⟩
    have hspan : Real.exp (-(η * t)) * n ≤
        ‖(WithLp.toLp 2 (B *ᵥ S) : EuclideanSpace ℂ (Site l))‖ := by
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
      have e1 : (fun x => (S x).re) = fun x => ((listMat L * D) *ᵥ fun a => (v a).re) x := by
        funext x
        rw [hSdef, (hre (listMat L) c x).1, ← mulVec_mulVec]
        exact congrArg (fun u => (listMat L *ᵥ u) x)
          (funext fun j => hcdef ▸ (hre D v j).1)
      have e2 : (fun x => (S x).im) = fun x => ((listMat L * D) *ᵥ fun a => (v a).im) x := by
        funext x
        rw [hSdef, (hre (listMat L) c x).2, ← mulVec_mulVec]
        exact congrArg (fun u => (listMat L *ᵥ u) x)
          (funext fun j => hcdef ▸ (hre D v j).2)
      have e3 : ∀ u : Fin r → ℝ, Rq d (colVec (listMat L * D) u) =
          ∑ x, ∑ z, M x z * (((listMat L * D) *ᵥ u) x * ((listMat L * D) *ᵥ u) z) := by
        intro u
        unfold Rq
        rw [← hB, singValue_quad hBM]
        simp only [colVec, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      have e4 : l2sq (B *ᵥ S) = Rq d (colVec (listMat L * D) fun a => (v a).re) +
          Rq d (colVec (listMat L * D) fun a => (v a).im) := by
        rw [e3, e3, singValue_quad hBM, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [congrFun e1 x, congrFun e1 z, congrFun e2 x, congrFun e2 z]
        ring
      rw [hN2, e4, mul_pow, ← Real.exp_natCast_mul,
        show ((2 : ℕ) : ℝ) * -(η * t) = -(2 * η * t) by push_cast; ring, hn2]
      simp only [hsq (v _), Finset.sum_add_distrib, mul_add]
      exact add_le_add (hsp _).1 (hsp _).1
    -- the three parts of `w f`
    obtain ⟨g₁, hg₁⟩ : ∃ g : Site l → ℂ,
        g = fun x => ∑ j, if x ∈ L j \ E j then c j * ((L j).card : ℂ)⁻¹ else 0 := ⟨_, rfl⟩
    obtain ⟨g₂, hg₂⟩ : ∃ g : Site l → ℂ, g = fun x => (w x - P x) * f x := ⟨_, rfl⟩
    have hfsum : ∀ x, f x = ∑ j, F x j * c j := fun x => by
      rw [hf]
      simp only [mulVec, dotProduct]
    have hsplit : (fun x => w x * f x) = S - g₁ + g₂ := by
      funext x
      have h3 : P x * f x = S x - g₁ x := by
        have h4 : S x = ∑ j, ((listMat L x j : ℝ) : ℂ) * c j := by
          rw [hSdef]
          simp only [mulVec, dotProduct, Matrix.map_apply]
        rw [hfsum, h4, hg₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hF, of_apply, listMat]
        by_cases hxE : x ∈ E j
        · have hxL := ((hEmem j x).1 hxE).1
          have hP0 : P x ≠ 0 :=
            norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) ((hEmem j x).1 hxE).2)
          have hL0 : ((L j).card : ℂ) ≠ 0 := by exact_mod_cast (hLpos j).ne'
          rw [ite_eq_left hxE, ite_eq_left hxL,
            ite_eq_right (fun hm => (Finset.mem_sdiff.1 hm).2 hxE),
            Complex.ofReal_inv, Complex.ofReal_natCast]
          field_simp
          ring
        · by_cases hxL : x ∈ L j
          · rw [ite_eq_right hxE, ite_eq_left hxL,
              ite_eq_left (Finset.mem_sdiff.2 ⟨hxL, hxE⟩), Complex.ofReal_inv,
              Complex.ofReal_natCast]
            ring
          · rw [ite_eq_right hxE, ite_eq_right hxL,
              ite_eq_right (fun hm => hxL (Finset.mem_sdiff.1 hm).1), Complex.ofReal_zero]
            ring
      rw [Pi.add_apply, Pi.sub_apply, ← h3, hg₂]
      ring
    -- the missing mass
    have hcsum : ∑ j, ‖c j‖ ≤ Real.sqrt k * n := by
      refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hcn]
      exact sq_sum_le_card_mul_sum_sq.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have hmiss : ∀ j, ((L j \ E j).card : ℝ) * ((L j).card : ℝ)⁻¹ ≤
        C * t ^ 2 * Real.exp (-(θ * t / 3)) := by
      intro j
      have h3 : (L j \ E j).card =
          Nat.card {x // x ∈ L j ∧ ‖P x‖ < Real.exp (-(2 * η * t))} := by
        rw [Nat.card_eq_fintype_card]
        refine (Fintype.card_of_subtype _ fun x => ?_).symm
        rw [Finset.mem_sdiff, hEmem, not_and, not_le]
        exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
      have h4 : h ^ 2 * ((L j \ E j).card : ℝ) ≤ Real.exp (-(θ * t / 3)) := by
        rw [h3]
        exact h2 j
      have h5 := (hA j).1
      rw [div_le_iff₀ (by positivity)] at h5
      rw [← div_eq_mul_inv, div_le_iff₀ (hLpos j)]
      refine le_of_mul_le_mul_left (h4.trans ?_) (pow_pos hh 2)
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(θ * t / 3))).le
      linarith
    have hg₁1 : ∑ x, ‖g₁ x‖ ≤ C * t ^ 2 * Real.exp (-(θ * t / 3)) * (Real.sqrt k * n) := by
      have h3 : ∀ x, ‖g₁ x‖ ≤
          ∑ j, if x ∈ L j \ E j then ‖c j‖ * ((L j).card : ℝ)⁻¹ else 0 := by
        intro x
        rw [hg₁]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
        split_ifs
        · rw [norm_mul, norm_inv, Complex.norm_natCast]
        · exact norm_zero
      refine (Finset.sum_le_sum fun x _ => h3 x).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun j => C * t ^ 2 * Real.exp (-(θ * t / 3)) * ‖c j‖)
        fun j _ => ?_).trans ?_
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have h4 := mul_le_mul_of_nonneg_right (hmiss j) (norm_nonneg (c j))
        linarith
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hcsum (by positivity)
    -- the norm of `f`
    have hfoff : ∀ x, x ∉ Finset.univ.biUnion L → f x = 0 := by
      intro x hx
      rw [hfsum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : x ∉ E j := fun h =>
        hx (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ((hEmem j x).1 h).1⟩)
      rw [hF, of_apply, ite_eq_right this, zero_mul]
    have hfon : ∀ j, ∀ x ∈ L j,
        ‖f x‖ ≤ ‖c j‖ * Real.exp (2 * η * t) * ((L j).card : ℝ)⁻¹ := by
      intro j x hx
      have h3 : f x = F x j * c j := by
        rw [hfsum]
        refine Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)
        have : x ∉ E i := fun h =>
          Finset.disjoint_left.1 (hdis i j hij) ((hEmem i x).1 h).1 hx
        rw [hF, of_apply, ite_eq_right this, zero_mul]
      rw [h3, hF, of_apply]
      split_ifs with hxE
      · have h4 := ((hEmem j x).1 hxE).2
        have h5 : ‖P x‖⁻¹ ≤ Real.exp (2 * η * t) := by
          rw [show Real.exp (2 * η * t) = (Real.exp (-(2 * η * t)))⁻¹ by
            rw [Real.exp_neg, inv_inv]]
          exact inv_anti₀ (Real.exp_pos _) h4
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, mul_inv]
        have h6 := mul_le_mul_of_nonneg_left h5
          (mul_nonneg (inv_nonneg.2 (hLpos j).le) (norm_nonneg (c j)))
        linarith
      · rw [zero_mul, norm_zero]
        positivity
    have hf2 : ∑ x, ‖f x‖ ^ 2 ≤ (Real.exp (2 * η * t) * Real.sqrt C * t * h * n) ^ 2 := by
      have h3 : ∑ x, ‖f x‖ ^ 2 = ∑ j, ∑ x ∈ L j, ‖f x‖ ^ 2 := by
        rw [← Finset.sum_biUnion fun i _ j _ hij => hdis i j hij]
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        rw [hfoff x hx, norm_zero, zero_pow two_ne_zero]
      have h4 : ∀ j, ∑ x ∈ L j, ‖f x‖ ^ 2 ≤
          Real.exp (2 * η * t) ^ 2 * (C * t ^ 2 * h ^ 2) * ‖c j‖ ^ 2 := by
        intro j
        refine (Finset.sum_le_sum fun x hx =>
          pow_le_pow_left₀ (norm_nonneg _) (hfon j x hx) 2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have h5 := (hLpos j).ne'
        have e : ((L j).card : ℝ) *
            (‖c j‖ * Real.exp (2 * η * t) * ((L j).card : ℝ)⁻¹) ^ 2 =
            Real.exp (2 * η * t) ^ 2 * ((L j).card : ℝ)⁻¹ * ‖c j‖ ^ 2 := by
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLinv j) (sq_nonneg _)) (sq_nonneg _)
      rw [h3]
      refine (Finset.sum_le_sum fun j _ => h4 j).trans_eq ?_
      rw [← Finset.mul_sum, hcn, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC0.le]
      ring
    have hg₂1 : ∑ x, ‖g₂ x‖ ≤
        Real.exp (-(θ * t / 200)) * Real.exp (2 * η * t) * (Real.sqrt C * t) * n := by
      have h3 : ∑ x, ‖g₂ x‖ = ∑ x ∈ Finset.univ.biUnion L, ‖w x - P x‖ * ‖f x‖ := by
        refine ((Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).trans ?_).symm
        · rw [hfoff x hx, norm_zero, mul_zero]
        · exact Finset.sum_congr rfl fun x _ => by rw [hg₂, norm_mul]
      have h4 : Real.sqrt (∑ x ∈ Finset.univ.biUnion L, ‖w x - P x‖ ^ 2) ≤
          Real.exp (-(θ * t / 200)) / h := by
        rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (pow_pos hh 2),
          ← Real.exp_natCast_mul,
          show ((2 : ℕ) : ℝ) * -(θ * t / 200) = -(θ * t / 100) by push_cast; ring,
          mul_comm]
        exact h1
      have h5 : Real.sqrt (∑ x ∈ Finset.univ.biUnion L, ‖f x‖ ^ 2) ≤
          Real.exp (2 * η * t) * Real.sqrt C * t * h * n := by
        rw [Real.sqrt_le_left (by positivity)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _).trans hf2
      rw [h3]
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      refine (mul_le_mul h4 h5 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    -- the two error terms
    have hrow : ∀ s : ℝ, s ≤ -(η * t) - 3 → Real.exp s ≤ Real.exp (-(η * t)) / 4 := by
      intro s hs
      have h3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      refine (Real.exp_le_exp.2 hs).trans ?_
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h3
    have hk' : Real.sqrt k ≤ Real.exp Λ := by
      refine le_trans ?_ htΛ
      rw [Real.sqrt_le_left ht0.le]
      nlinarith [hk.2]
    have hC' : Real.sqrt C ≤ Real.exp Λ := by
      refine le_trans ?_ hCΛ
      rw [Real.sqrt_le_left hC0.le]
      nlinarith
    have hbg₁ : ‖(WithLp.toLp 2 (B *ᵥ g₁) : EuclideanSpace ℂ (Site l))‖ ≤
        Real.exp (-(η * t)) / 4 * n := by
      refine (hBu g₁).trans
        ((mul_le_mul_of_nonneg_left hg₁1 (Real.exp_pos _).le).trans ?_)
      have h3 : C * t ^ 2 * Real.sqrt k ≤ Real.exp (4 * Λ) := by
        have h4 : C * t ^ 2 * Real.sqrt k ≤
            Real.exp Λ * Real.exp Λ ^ 2 * Real.exp Λ :=
          mul_le_mul (mul_le_mul hCΛ (pow_le_pow_left₀ ht0.le htΛ 2) (sq_nonneg _)
            (Real.exp_pos _).le) hk' (Real.sqrt_nonneg _) (by positivity)
        refine h4.trans_eq ?_
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have h5 := hrow (α * t / 2 + 4 * Λ + -(θ * t / 3)) (by linarith)
      rw [Real.exp_add, Real.exp_add] at h5
      have h6 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (Real.exp_pos (α * t / 2)).le (Real.exp_pos (-(θ * t / 3))).le)
      have h7 := mul_le_mul_of_nonneg_right (h6.trans (le_of_eq_of_le (by ring) h5)) hn0.le
      refine le_of_eq_of_le ?_ h7
      ring
    have hbg₂ : ‖(WithLp.toLp 2 (B *ᵥ g₂) : EuclideanSpace ℂ (Site l))‖ ≤
        Real.exp (-(η * t)) / 4 * n := by
      refine (hBu g₂).trans
        ((mul_le_mul_of_nonneg_left hg₂1 (Real.exp_pos _).le).trans ?_)
      have h3 : Real.sqrt C * t ≤ Real.exp (2 * Λ) := by
        refine (mul_le_mul hC' htΛ ht0.le (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add, two_mul]
      have h5 := hrow (α * t / 2 + -(θ * t / 200) + 2 * η * t + 2 * Λ) (by linarith)
      rw [Real.exp_add, Real.exp_add, Real.exp_add] at h5
      have h6 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (mul_nonneg (Real.exp_pos (α * t / 2)).le
          (Real.exp_pos (-(θ * t / 200))).le) (Real.exp_pos (2 * η * t)).le)
      have h7 := mul_le_mul_of_nonneg_right (h6.trans h5) hn0.le
      refine le_of_eq_of_le ?_ h7
      ring
    have hlow : Real.exp (-(η * t)) / 2 * n ≤
        ‖(WithLp.toLp 2 (B *ᵥ fun x => w x * f x) : EuclideanSpace ℂ (Site l))‖ := by
      have e : (WithLp.toLp 2 (B *ᵥ S) : EuclideanSpace ℂ (Site l)) =
          WithLp.toLp 2 (B *ᵥ fun x => w x * f x) + WithLp.toLp 2 (B *ᵥ g₁) -
            WithLp.toLp 2 (B *ᵥ g₂) := by
        rw [hsplit, mulVec_add, mulVec_sub, WithLp.toLp_add, WithLp.toLp_sub]
        abel
      rw [e] at hspan
      have h3 := hspan.trans ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      linarith
    -- the coordinates of `f`
    have hfc : ∀ x y, cell x = cell y → f x = f y := by
      intro x y hxy
      rw [hfsum, hfsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : x ∈ E j ↔ y ∈ E j := ⟨hEc j x y hxy, hEc j y x hxy.symm⟩
      simp only [hF, of_apply, hiff, hPc x y hxy]
    have hJv : ∀ i, J v i = f (x₀ i) * (N i : ℂ) := fun i => by
      have e : f = (F * D.map Complex.ofReal) *ᵥ v := by rw [hf, hcdef, mulVec_mulVec]
      rw [e, hJdef]
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hfield : ∀ x, f x = ((cellField cell (fun i => z₁ i) x : ℝ) : ℂ) +
        Complex.I * ((cellField cell (fun i => z₂ i) x : ℝ) : ℂ) ∧
        cellField cell (fun i => z₁ i) x = (f x).re ∧
          cellField cell (fun i => z₂ i) x = (f x).im := by
      intro x
      have h3 : cellField cell (fun i => z₁ i) x = (f x).re ∧
          cellField cell (fun i => z₂ i) x = (f x).im := by
        unfold cellField
        rcases hcx : cell x with _ | i
        · have : f x = 0 := by
            refine hfoff x fun hx => ?_
            obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hx
            exact (hL j x hj).1 hcx
          simp [this]
        · have h4 : f x = f (x₀ i) := hfc x (x₀ i) (by rw [hcx, hx₀])
          have h5 : Real.sqrt (Nat.card {y // cell y = some i}) = N i := by rw [hN]
          have h6 := (hN0 i).ne'
          simp only [h5, hz₁, hz₂, hJv, h4, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
          exact ⟨mul_div_cancel_right₀ _ h6, mul_div_cancel_right₀ _ h6⟩
      refine ⟨?_, h3⟩
      rw [h3.1, h3.2, mul_comm Complex.I, Complex.re_add_im]
    have hzf : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← cellField_norm hc (fun i => z₁ i), ← cellField_norm hc (fun i => z₂ i),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [hsq (f x), (hfield x).2.1, (hfield x).2.2]
    have hTf : (WithLp.toLp 2 (B *ᵥ fun x => w x * f x) : EuclideanSpace ℂ (Site l)) =
        T z₁ + Complex.I • T z₂ := by
      have e : (fun x => w x * f x) =
          (fun x => w x * ((cellField cell (fun i => z₁ i) x : ℝ) : ℂ)) +
            Complex.I • fun x => w x * ((cellField cell (fun i => z₂ i) x : ℝ) : ℂ) := by
        funext x
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hfield x).1]
        ring
      rw [hT, hT, e, mulVec_add, mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul]
    have hup : (Real.exp (-(η * t)) / 2 * n) ^ 2 ≤ 2 * (‖T z₁‖ ^ 2 + ‖T z₂‖ ^ 2) := by
      refine (pow_le_pow_left₀ (by positivity) hlow 2).trans ?_
      rw [hTf]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]
      exact add_sq_le
    have hpos : 0 < (Real.exp (-(η * t)) / 2 * n) ^ 2 := by
      have := Real.exp_pos (-(η * t))
      positivity
    refine ⟨?_, by linarith⟩
    have hz : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 ≤
        (Real.exp (2 * η * t) * Real.sqrt C * t * h * n) ^ 2 := hzf ▸ hf2
    have h8 : 4 * C * t ^ 2 ≤ Real.exp (2 * η * t) := by
      have h3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have h4 : 4 * C * t ^ 2 ≤ Real.exp 3 * Real.exp Λ * Real.exp Λ ^ 2 :=
        mul_le_mul (mul_le_mul h3 hCΛ hC0.le (Real.exp_pos _).le)
          (pow_le_pow_left₀ ht0.le htΛ 2) (sq_nonneg _) (by positivity)
      refine h4.trans ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have e8 : Real.exp (-(8 * η * t)) = (Real.exp (-(η * t)) ^ 2) ^ 2 *
        (Real.exp (-(η * t)) ^ 2) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (2 * η * t) = (Real.exp (-(η * t)) ^ 2)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have h9 : 2 * (Real.exp (-(8 * η * t)) / (4 * h ^ 2)) *
        (Real.exp (2 * η * t) * Real.sqrt C * t * h * n) ^ 2 ≤
          (Real.exp (-(η * t)) / 2 * n) ^ 2 / 2 := by
      have hq := Real.exp_pos (-(η * t))
      rw [e2] at h8 ⊢
      rw [e8]
      obtain ⟨q, hq'⟩ : ∃ q, q = Real.exp (-(η * t)) := ⟨_, rfl⟩
      rw [← hq'] at h8 hq ⊢
      have h10 : 4 * C * t ^ 2 * q ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h8 (sq_nonneg q)
        rwa [inv_mul_cancel₀ (pow_pos hq 2).ne'] at this
      have e : 2 * ((q ^ 2) ^ 2 * (q ^ 2) ^ 2 / (4 * h ^ 2)) *
          ((q ^ 2)⁻¹ * Real.sqrt C * t * h * n) ^ 2 =
          (4 * C * t ^ 2 * q ^ 2) * (q ^ 2 * n ^ 2 / 8) := by
        have h11 := Real.sq_sqrt hC0.le
        have h12 := hh.ne'
        have h13 := hq.ne'
        field_simp
        rw [h11]
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right h10 (by positivity)).trans_eq ?_
      ring
    have h14 := mul_le_mul_of_nonneg_left hz
      (by positivity : (0 : ℝ) ≤ 2 * (Real.exp (-(8 * η * t)) / (4 * h ^ 2)))
    linarith
  -- the real space
  obtain ⟨V, hV, hVlow⟩ := singValue_real T _ J main
  refine ⟨V, hr.trans (by exact_mod_cast hV), fun a ha => ?_⟩
  have h3 : Real.sqrt (l2sq (B *ᵥ fun x => w x * ((cellField cell (fun i => a i) x : ℝ) : ℂ))) =
      ‖T a‖ := by
    rw [← hN2, Real.sqrt_sq (norm_nonneg _), hT]
  rw [h3]
  have h4 : Real.exp (-(4 * η * t)) / (2 * h) * ‖a‖ ≤ ‖T a‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    refine le_of_eq_of_le ?_ (hVlow a ha)
    have e : Real.exp (-(8 * η * t)) = Real.exp (-(4 * η * t)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h4
  have h5 : (2 : ℝ) ≤ Real.exp (2 * η * t) := by
    linarith [Real.add_one_le_exp (2 * η * t)]
  have e : Real.exp (-(4 * η * t)) = Real.exp (-(6 * η * t)) * Real.exp (2 * η * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [div_le_div_iff₀ hh (by positivity), e]
  have h6 := mul_le_mul_of_nonneg_left h5
    (mul_nonneg (Real.exp_pos (-(6 * η * t))).le hh.le)
  linarith

end AndersonEdge
