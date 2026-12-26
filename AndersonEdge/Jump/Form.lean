module

public import AndersonEdge.Jump.Root
public import AndersonEdge.Restart.TransferForm
public import AndersonEdge.Jump.Column4

/-!
# The form comparison and the mixed bounds after the change

(35.17) [eq:I18] and the mixed norms of §35.4 [sub:compress-5].
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

section CellHelpers

open Anderson2D.Spatial

/-! ### The distance and the weight -/

/-- The cyclic distance of `t` and `t + v` is the least number of unit steps. -/
private lemma jform_cyc (t v : ZMod l) :
    (v = (cyclicDist t (t + v) : ZMod l) ∨ v = -(cyclicDist t (t + v) : ZMod l)) := by
  have e1 : t - (t + v) = -v := by ring
  have e2 : t + v - t = v := by ring
  unfold cyclicDist
  rw [e1, e2]
  rcases le_total (-v).val v.val with h | h
  · right
    rw [min_eq_left h, ZMod.natCast_zmod_val, neg_neg]
  · left
    rw [min_eq_right h, ZMod.natCast_zmod_val]

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private lemma jform_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero l] in
/-- The torus distance is invariant under translations. -/
private lemma jform_dist_shift (x v : Site l) : torusDist x (x + v) = torusDist 0 (0 + v) := by
  simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    sub_add_cancel_left, add_sub_cancel_left]

/-- Consecutive points of the circle have distance one. -/
private lemma jform_cyc_succ (hl : 2 ≤ l) (t : ZMod l) : cyclicDist t (t + 1) = 1 := by
  have : Fact (1 < l) := ⟨by omega⟩
  have h1 : (t + 1 - t).val = 1 := by rw [add_sub_cancel_left]; exact ZMod.val_one l
  have h2 : (t - (t + 1)).val = l - 1 := by
    have e : t - (t + 1) = -1 := by ring
    rw [e, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  unfold cyclicDist
  rw [h1, h2]
  omega

/-- A step of at most the least side of the arcs stays in an arc or enters the next one. -/
private lemma jform_arc_step {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (t : ZMod l) {w : ℕ} (hw : w ≤ ⌈κm * ℓ⌉₊) :
    cz (t + w) = cz t ∨ ∃ s, cz s = cz t ∧ cz (s + 1) = cz (t + w) := by
  obtain ⟨a, len, h0, hl, hm, -, -⟩ := h (cz t)
  have hp : (t - a).val < len := (hm t).1 rfl
  have et : t = a + ((t - a).val : ZMod l) := by rw [ZMod.natCast_zmod_val]; ring
  rcases lt_or_ge ((t - a).val + w) len with hpw | hpw
  · left
    refine (hm _).2 ?_
    have e : t + w - a = (((t - a).val + w : ℕ) : ZMod l) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    rwa [e, ZMod.val_natCast_of_lt (hpw.trans_le hl)]
  right
  have hs : cz (a + ((len - 1 : ℕ) : ZMod l)) = cz t := by
    refine (hm _).2 ?_
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    omega
  have es : a + ((len - 1 : ℕ) : ZMod l) + 1 = a + (len : ZMod l) := by
    rw [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel h0]
  refine ⟨_, hs, ?_⟩
  rw [es]
  obtain ⟨b, lb, -, hlb, hmb, hlo, -⟩ := h (cz (a + (len : ZMod l)))
  have hq : (a + (len : ZMod l) - b).val < lb := (hmb _).1 rfl
  rcases Nat.eq_zero_or_pos (a + (len : ZMod l) - b).val with hz | hz
  · have eb : a + (len : ZMod l) = b := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 hz)
    refine ((hmb _).2 ?_).symm
    rcases hlo with hlo | hlo
    · have hwb : w ≤ lb := hw.trans (Nat.ceil_le.2 hlo)
      have e : t + w - b = (((t - a).val + w - len : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hpw, Nat.cast_add, ZMod.natCast_zmod_val, ← eb]; ring
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [hlo]
      exact ZMod.val_lt _
  · have h1 : cz (a + ((len - 1 : ℕ) : ZMod l)) = cz (a + (len : ZMod l)) := by
      refine (hmb _).2 ?_
      have e : a + ((len - 1 : ℕ) : ZMod l) - b =
          (((a + (len : ZMod l) - b).val - 1 : ℕ) : ZMod l) := by
        rw [Nat.cast_sub hz, ZMod.natCast_zmod_val, Nat.cast_one, ← es]; ring
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    have h2 := (hm _).1 (h1.symm.trans hs)
    rw [add_sub_cancel_left] at h2
    have h3 : len = l := by
      by_contra hne
      rw [ZMod.val_natCast_of_lt (by omega)] at h2
      omega
    rw [← h1, hs]
    refine ((hm _).2 ?_).symm
    rw [h3]
    exact ZMod.val_lt _

/-- A step along an axis of at most the least side of the cells stays in a cell or enters a
neighbour. -/
private lemma jform_cell_step (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hl : 2 ≤ l) (i : Bool) (a : Site l) {w : ℕ} (hw : w ≤ ⌈κm * ℓ⌉₊) :
    G.cell (a + w • transferForm_unit i) = G.cell a ∨
      G.Adj (G.cell a) (G.cell (a + w • transferForm_unit i)) := by
  by_cases hne : G.cell (a + w • transferForm_unit i) = G.cell a
  · exact Or.inl hne
  refine Or.inr ⟨Ne.symm hne, ?_⟩
  cases i with
  | true =>
    have e : a + w • (transferForm_unit true : Site l) = (a.1 + w, a.2) := by
      simp [transferForm_unit, Prod.ext_iff]
    rw [e] at hne ⊢
    rcases jform_arc_step hG.1 a.1 hw with h | ⟨s, h1, h2⟩
    · have h' : G.cell ((a.1 + w, a.2) : Site l) = G.cell a := Prod.ext h rfl
      exact absurd h' hne
    · refine ⟨(s, a.2), (s + 1, a.2), Prod.ext h1 rfl, Prod.ext h2 rfl, ?_⟩
      have h3 := jform_cyc_succ hl s
      have h4 : cyclicDist a.2 a.2 = 0 := by simp [cyclicDist]
      have h5 : torusDist ((s, a.2) : Site l) (s + 1, a.2) = 1 := by simp [torusDist, h3, h4]
      exact h5
  | false =>
    have e : a + w • (transferForm_unit false : Site l) = (a.1, a.2 + w) := by
      simp [transferForm_unit, Prod.ext_iff]
    rw [e] at hne ⊢
    rcases jform_arc_step hG.2 a.2 hw with h | ⟨s, h1, h2⟩
    · have h' : G.cell ((a.1, a.2 + w) : Site l) = G.cell a := Prod.ext rfl h
      exact absurd h' hne
    · refine ⟨(a.1, s), (a.1, s + 1), Prod.ext rfl h1, Prod.ext rfl h2, ?_⟩
      have h3 := jform_cyc_succ hl s
      have h4 : cyclicDist a.1 a.1 = 0 := by simp [cyclicDist]
      have h5 : torusDist ((a.1, s) : Site l) (a.1, s + 1) = 1 := by simp [torusDist, h3, h4]
      exact h5

/-- A cell has at most `(κ₊ℓ)²` sites. -/
private lemma jform_cell_card (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (I : Fin G.k₁ × Fin G.k₂) :
    ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) ≤ (κp * ℓ) ^ 2 := by
  obtain ⟨a₁, n₁, -, hn₁, h₁, -, hu₁⟩ := hG.1 I.1
  obtain ⟨a₂, n₂, -, hn₂, h₂, -, hu₂⟩ := hG.2 I.2
  have e : (Finset.univ.filter fun a : Site l => G.cell a = I) =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < n₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < n₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, CellGrid.cell,
      Prod.ext_iff, h₁, h₂]
  rw [e, Finset.card_product, compact_card_arc a₁ hn₁, compact_card_arc a₂ hn₂, Nat.cast_mul, sq]
  exact mul_le_mul hu₁ hu₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu₁)

/-- A sum over the sites of a function of the cells. -/
private lemma jform_sum_cell (G : CellGrid l) (φ : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ a : Site l, φ (G.cell a) =
      ∑ I, ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) * φ I := by
  rw [compact_sum_cells G]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]

omit [NeZero l] in
/-- The neighbour part is nonnegative. -/
private lemma jform_nbr_nonneg (G : CellGrid l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) :
    0 ≤ transferForm_nbr G g := by
  classical
  unfold transferForm_nbr
  exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity

/-- One step along an axis: the squared differences sum to at most `(κ₊ℓ)²` times the neighbour
part. -/
private lemma jform_shift_one (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hl : 2 ≤ l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) (i : Bool) {w : ℕ} (hw : w ≤ ⌈κm * ℓ⌉₊) :
    ∑ a, (g (G.cell (a + w • transferForm_unit i)) - g (G.cell a)) ^ 2 ≤
      (κp * ℓ) ^ 2 * transferForm_nbr G g := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin G.k₁ × Fin G.k₂ → ℝ,
      φ = fun I => ∑ I', if G.Adj I I' then (g I - g I') ^ 2 else 0 := ⟨_, rfl⟩
  have h0 : ∀ I I', 0 ≤ if G.Adj I I' then (g I - g I') ^ 2 else 0 := fun I I' => by
    split_ifs <;> positivity
  have hφ0 : ∀ I, 0 ≤ φ I := fun I => by
    rw [hφ]
    exact Finset.sum_nonneg fun I' _ => h0 I I'
  calc ∑ a, (g (G.cell (a + w • transferForm_unit i)) - g (G.cell a)) ^ 2 ≤ ∑ a, φ (G.cell a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases jform_cell_step G hG hl i a hw with h | h
        · rw [h, sub_self, sq, mul_zero]
          exact hφ0 _
        · rw [hφ]
          refine le_trans ?_ (Finset.single_le_sum (fun I' _ => h0 (G.cell a) I')
            (Finset.mem_univ (G.cell (a + w • transferForm_unit i))))
          rw [ite_eq_left h, sub_sq_comm]
    _ = ∑ I, ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) * φ I :=
        jform_sum_cell G φ
    _ ≤ ∑ I, (κp * ℓ) ^ 2 * φ I := Finset.sum_le_sum fun I _ =>
        mul_le_mul_of_nonneg_right (jform_cell_card G hG I) (hφ0 I)
    _ = (κp * ℓ) ^ 2 * transferForm_nbr G g := by rw [← Finset.mul_sum, hφ, transferForm_nbr]

/-- Telescoping over `K` steps: the squared differences grow at most by `K²`. -/
private lemma jform_tele {F : Site l → ℝ} {e : Site l} {σ : ℕ} {M : ℝ}
    (h : ∀ w ≤ σ, ∑ a, (F (a + w • e) - F a) ^ 2 ≤ M) (K : ℕ) :
    ∀ n ≤ (K + 1) * σ, ∑ a, (F (a + n • e) - F a) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 * M := by
  have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (h 0 (Nat.zero_le _))
  induction K with
  | zero =>
    intro n hn
    rw [Nat.cast_zero, zero_add, one_pow, one_mul]
    exact h n (by omega)
  | succ K ih =>
    intro n hn
    rcases le_total n ((K + 1) * σ) with hle | hle
    · refine (ih n hle).trans (mul_le_mul_of_nonneg_right ?_ hM)
      push_cast
      gcongr
      linarith
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hle
    have hwσ : w ≤ σ := by
      have e : (K + 1 + 1) * σ = (K + 1) * σ + σ := by ring
      omega
    have h1 := ih ((K + 1) * σ) le_rfl
    have h2 : ∑ a, (F (a + n • e) - F (a + ((K + 1) * σ) • e)) ^ 2 ≤ M := by
      refine le_trans (le_of_eq ?_) (h w hwσ)
      refine Fintype.sum_equiv (Equiv.addRight (((K + 1) * σ) • e)) _ _ fun a => ?_
      rw [Equiv.coe_addRight, hw, add_nsmul, add_assoc]
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (K : ℝ) + 1 := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hk]; positivity
    rw [← hk] at h1
    have h3 : ∀ x y : ℝ, (x + y) ^ 2 ≤ (1 + k) * x ^ 2 + (1 + 1 / k) * y ^ 2 := fun x y => by
      have e : (1 + k) * x ^ 2 + (1 + 1 / k) * y ^ 2 - (x + y) ^ 2 = (k * x - y) ^ 2 / k := by
        field_simp
        ring
      have : 0 ≤ (k * x - y) ^ 2 / k := by positivity
      linarith
    calc ∑ a, (F (a + n • e) - F a) ^ 2
        ≤ ∑ a, ((1 + k) * (F (a + n • e) - F (a + ((K + 1) * σ) • e)) ^ 2 +
          (1 + 1 / k) * (F (a + ((K + 1) * σ) • e) - F a) ^ 2) :=
          Finset.sum_le_sum fun a _ => by
            have := h3 (F (a + n • e) - F (a + ((K + 1) * σ) • e)) (F (a + ((K + 1) * σ) • e) - F a)
            rwa [sub_add_sub_cancel] at this
      _ ≤ (1 + k) * M + (1 + 1 / k) * (k ^ 2 * M) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
      _ = (((K + 1 : ℕ) : ℝ) + 1) ^ 2 * M := by
          push_cast
          rw [← hk]
          field_simp
          ring

/-- A displacement along an axis in either direction. -/
private lemma jform_signed {F : Site l → ℝ} {v e : Site l} {n : ℕ} {B : ℝ}
    (hv : v = n • e ∨ v = -(n • e)) (h : ∑ a, (F (a + n • e) - F a) ^ 2 ≤ B) :
    ∑ a, (F (a + v) - F a) ^ 2 ≤ B := by
  rcases hv with rfl | rfl
  · exact h
  · refine le_trans (le_of_eq ?_) h
    refine Fintype.sum_equiv (Equiv.addRight (-(n • e))) _ _ fun a => ?_
    rw [Equiv.coe_addRight, neg_add_cancel_right, sub_sq_comm]

/-- The squared differences of a function of the cells over the translation by `v` sum to at most
`4(1 + |v|/(κ₋ℓ))²(κ₊ℓ)²` times the neighbour part. -/
private lemma jform_shift (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ : 0 < κm) (hℓ : 0 < ℓ) (hl : 2 ≤ l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) (v : Site l) :
    ∑ a, (g (G.cell (a + v)) - g (G.cell a)) ^ 2 ≤
      4 * (1 + torusDist 0 (0 + v) / (κm * ℓ)) ^ 2 * ((κp * ℓ) ^ 2 * transferForm_nbr G g) := by
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℝ, F = fun a => g (G.cell a) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (κp * ℓ) ^ 2 * transferForm_nbr G g := ⟨_, rfl⟩
  have hκℓ : 0 < κm * ℓ := mul_pos hκ hℓ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⌈κm * ℓ⌉₊ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Nat.ceil_pos.2 hκℓ
  have hσℓ : κm * ℓ ≤ σ := hσ ▸ Nat.le_ceil _
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (sq_nonneg _) (jform_nbr_nonneg G g)
  obtain ⟨D, hD⟩ : ∃ D, D = torusDist 0 (0 + v) := ⟨_, rfl⟩
  have hone : ∀ i : Bool, ∀ w ≤ σ, ∑ a, (F (a + w • transferForm_unit i) - F a) ^ 2 ≤ M := by
    intro i w hw
    rw [hF, hM]
    exact jform_shift_one G hG hl g i (hσ ▸ hw)
  have hK : ((D / σ : ℕ) : ℝ) + 1 ≤ 1 + D / (κm * ℓ) := by
    have h1 : ((D / σ : ℕ) : ℝ) ≤ (D : ℝ) / σ := Nat.cast_div_le
    have h2 : (D : ℝ) / σ ≤ D / (κm * ℓ) := by gcongr
    linarith
  have hax : ∀ i : Bool, ∀ n ≤ D, ∑ a, (F (a + n • transferForm_unit i) - F a) ^ 2 ≤
      (1 + D / (κm * ℓ)) ^ 2 * M := by
    intro i n hn
    refine (jform_tele (hone i) (D / σ) n (hn.trans ?_)).trans (by gcongr)
    have := Nat.lt_div_mul_add (a := D) hσ0
    rw [add_mul, one_mul]
    omega
  have h1 : ∑ a, (F (a + (v.1, 0)) - F a) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine jform_signed (e := transferForm_unit true) (n := cyclicDist 0 (0 + v.1)) ?_
      (hax true _ ?_)
    · simpa [transferForm_unit, Prod.ext_iff] using jform_cyc 0 v.1
    · rw [hD]
      exact le_max_left _ _
  have h2 : ∑ a, (F (a + (0, v.2)) - F a) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine jform_signed (e := transferForm_unit false) (n := cyclicDist 0 (0 + v.2)) ?_
      (hax false _ ?_)
    · simpa [transferForm_unit, Prod.ext_iff] using jform_cyc 0 v.2
    · rw [hD]
      exact le_max_right _ _
  have h3 : ∑ a, (F (a + v) - F (a + (v.1, 0))) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine le_trans (le_of_eq ?_) h2
    refine Fintype.sum_equiv (Equiv.addRight ((v.1, 0) : Site l)) _ _ fun a => ?_
    have ev : ((v.1, 0) : Site l) + (0, v.2) = v := Prod.ext (add_zero _) (zero_add _)
    rw [Equiv.coe_addRight, add_assoc, ev]
  have e : ∀ a, g (G.cell a) = F a := fun a => by rw [hF]
  simp only [e]
  rw [← hM, ← hD]
  calc ∑ a, (F (a + v) - F a) ^ 2
      ≤ ∑ a, (2 * (F (a + v) - F (a + (v.1, 0))) ^ 2 + 2 * (F (a + (v.1, 0)) - F a) ^ 2) :=
        Finset.sum_le_sum fun a _ => by
          linarith [sq_nonneg (F (a + v) - F (a + (v.1, 0)) - (F (a + (v.1, 0)) - F a))]
    _ ≤ 2 * ((1 + D / (κm * ℓ)) ^ 2 * M) + 2 * ((1 + D / (κm * ℓ)) ^ 2 * M) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
    _ = _ := by ring

omit [NeZero l] in
/-- The lower ratio of the sides to `ℓ` may be decreased. -/
private lemma jform_comparable_min {G : CellGrid l} {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : G.Comparable κm κp ℓ) : G.Comparable (min κm 1) κp ℓ := by
  have key : ∀ {k : ℕ} {cz : ZMod l → Fin k}, ArcComparable cz κm κp ℓ →
      ArcComparable cz (min κm 1) κp ℓ := by
    intro k cz hc i
    obtain ⟨a, len, h0, hl, hiff, hor, hle⟩ := hc i
    exact ⟨a, len, h0, hl, hiff,
      hor.imp_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ).trans, hle⟩
  exact ⟨key h.1, key h.2⟩

omit [NeZero l] in
/-- The two torus distances agree. -/
private lemma jform_dist (x y : Site l) : torusDist x y = Anderson2D.torusDist x y := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, torusDist, cyclicDist]

omit [NeZero l] in
/-- The weight is positive. -/
private lemma jform_w_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) : 0 < jumpW ℓ m x y := by
  unfold jumpW
  positivity

omit [NeZero l] in
/-- The weight is at most one. -/
private lemma jform_w_le {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) (x y : Site l) : jumpW ℓ m x y ≤ 1 := by
  unfold jumpW
  have : 0 ≤ (torusDist x y : ℝ) / ℓ := by positivity
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

omit [NeZero l] in
/-- The weight is symmetric. -/
private lemma jform_w_comm (ℓ : ℝ) (m : ℕ) (x y : Site l) : jumpW ℓ m x y = jumpW ℓ m y x := by
  unfold jumpW
  rw [jform_dist_comm]

/-- Moving the second point by at most `rℓ` costs at most the factor `(1 + r)^m`. -/
private lemma jform_w_move {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r) (m : ℕ) (x z z' : Site l)
    (h : (torusDist z z' : ℝ) ≤ r * ℓ) : jumpW ℓ m x z ≤ (1 + r) ^ m * jumpW ℓ m x z' := by
  have h1 : (torusDist x z' : ℝ) ≤ torusDist x z + torusDist z z' := by
    have := Anderson2D.Spatial.compact_dist_triangle x z z'
    rw [← jform_dist, ← jform_dist, ← jform_dist] at this
    exact_mod_cast this
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 + (torusDist x z : ℝ) / ℓ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + (torusDist x z' : ℝ) / ℓ := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    have : 0 ≤ (torusDist x z : ℝ) / ℓ := by positivity
    linarith
  have hc0 : 0 < c := by
    have : 0 ≤ (torusDist x z' : ℝ) / ℓ := by positivity
    linarith
  have h2 : c ≤ (1 + r) * a := by
    have h3 : (torusDist x z' : ℝ) / ℓ ≤ (torusDist x z : ℝ) / ℓ + r := by
      have e : ((torusDist x z : ℝ) + r * ℓ) / ℓ = (torusDist x z : ℝ) / ℓ + r := by
        field_simp
      rw [← e]
      exact div_le_div_of_nonneg_right (by linarith) hℓ.le
    have h4 : r * 1 ≤ r * a := mul_le_mul_of_nonneg_left ha1 hr
    linarith
  have h5 := pow_le_pow_left₀ hc0.le h2 m
  rw [mul_pow] at h5
  have ha0 : 0 < a := by linarith
  unfold jumpW
  rw [← ha, ← hc, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hc0 _),
    inv_mul_le_iff₀ (pow_pos ha0 _), mul_comm (a ^ m)]
  exact h5

/-! ### The state -/

/-- The cell form splits into the part within the cells and the neighbour part. -/
private lemma jform_form_split (G : CellGrid l) (c f : Site l → ℝ) :
    G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
      transferForm_nbr G (G.cellMean c f) := by
  unfold CellGrid.form transferForm_nbr
  rfl

/-- The cell form with nonnegative masses is nonnegative. -/
private lemma jform_form_nonneg (G : CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) : 0 ≤ G.form c f := by
  rw [jform_form_split]
  exact add_nonneg (sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (jform_nbr_nonneg _ _)

/-- The sizes of a pair of states: `0 < h ≤ 1`, `hℓ² = 1`, `𝔪 ≤ e^b` and `e^{−b} ≤ y ≤ e^b`. -/
private lemma jform_state {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d') :
    0 < d.m ∧ 0 < d.h ∧ d.h ≤ 1 ∧ d.h * ellOf d ^ 2 = 1 ∧ d.m ≤ Real.exp b ∧
      ∀ x, Real.exp (-b) ≤ d.y x ∧ d.y x ≤ Real.exp b := by
  have hm := H.size.1
  have hβ := H.var.1
  have hℓ1 := H.var.2
  have hu : 0 < d.m := by linarith
  have hh : 0 < d.h := by unfold RespData.h; positivity
  have e1 : d.h * ellOf d ^ 2 = 1 := by
    unfold ellOf
    rw [div_pow, one_pow, Real.sq_sqrt hh.le]
    field_simp
  refine ⟨hu, hh, ?_, e1, (Real.log_le_iff_le_exp hu).1 H.size.2, fun x => ⟨H.low x, ?_⟩⟩
  · have h1 : 1 ≤ ellOf d ^ 2 := one_le_pow₀ hℓ1
    have h2 : d.h * 1 ≤ d.h * ellOf d ^ 2 := mul_le_mul_of_nonneg_left h1 hh.le
    linarith
  · have a1 := H.weight x x
    have a2 := jform_w_le (l := l) (ℓ := ellOf d) (by linarith) m x x
    have a3 : d.y x ≤ ‖d.G x x‖ := by
      unfold RespData.y
      rw [(H.diag x).1]
      exact Complex.im_le_norm _
    have := Real.exp_pos b
    have := mul_le_mul_of_nonneg_left a2 this.le
    linarith

/-- The relative change of the values `y` is at most `e^bε`, and the change of `h` is zero. -/
private lemma jform_change {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (hs : Real.exp b * ε ≤ 1 / 2) :
    d'.h = d.h ∧ ∀ x, ∃ t : ℝ, |t| ≤ Real.exp b * ε ∧ d'.y x = d.y x * (1 + t) := by
  refine ⟨?_, fun x => ⟨d'.y x / d.y x - 1, (jump_field H hs x).2.1, ?_⟩⟩
  · unfold RespData.h
    rw [H.var_eq, H.size_eq]
  · have : 0 < d.y x := (Real.exp_pos _).trans_le (H.low x)
    field_simp
    ring

/-- The number of sites of a cell is at least `(min(κ₋, 1)ℓ)²`. -/
private lemma jform_card_low (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ : 0 < κm) (hℓ : 0 ≤ ℓ) (hℓl : ℓ ≤ l) (I : Fin G.k₁ × Fin G.k₂) :
    (min κm 1 * ℓ) ^ 2 ≤ ((univ.filter fun a : Site l => G.cell a = I).card : ℝ) :=
  compact_cell_card G (jform_comparable_min hℓ hG) (lt_min hκ one_pos).le (min_le_right _ _)
    hℓ hℓl I

/-- The masses are positive and every cell mass is between `min(κ₋, 1)²e^{−2b}` and
`κ₊²e^{2b}`. -/
private lemma jform_cellMass {m : ℕ} {b ε κm κp : ℝ} {d d' : RespData l}
    (H : JumpPair m b ε d d') {cg : CellGrid l} (hκ : 0 < κm) (hℓ : ellOf d ≤ l)
    (hcg : cg.Comparable κm κp (ellOf d)) : (∀ x, 0 < d.mass x) ∧
      ∀ I, min κm 1 ^ 2 * Real.exp (-(2 * b)) ≤ cg.cellMass d.mass I ∧
        cg.cellMass d.mass I ≤ κp ^ 2 * Real.exp (2 * b) := by
  obtain ⟨-, hh, -, e1, -, hy⟩ := jform_state H
  have hℓ0 : 0 ≤ ellOf d := by linarith [H.var.2]
  have hE : ∀ s : ℝ, Real.exp (2 * s) = Real.exp s ^ 2 := fun s => by
    rw [← Real.exp_natCast_mul]; norm_num
  have hc : ∀ x, d.h * Real.exp (-(2 * b)) ≤ d.mass x ∧ d.mass x ≤ d.h * Real.exp (2 * b) := by
    intro x
    have a1 : 0 < d.y x := (Real.exp_pos _).trans_le (hy x).1
    have a2 := (hy x).2
    have a3 := (hy x).1
    have a4 : -(2 * b) = 2 * -b := by ring
    unfold RespData.mass
    rw [a4, hE, hE]
    constructor <;> gcongr
  refine ⟨fun x => (mul_pos hh (Real.exp_pos _)).trans_le (hc x).1, fun I => ?_⟩
  have hn1 := jform_card_low cg hcg hκ hℓ0 hℓ I
  have hn2 := jform_cell_card cg hcg I
  have hsum := compact_cellMass_eq cg d.mass I
  have hP := Real.exp_pos (-(2 * b))
  have hP' := Real.exp_pos (2 * b)
  rw [hsum]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (univ.filter fun a : Site l => cg.cell a = I).card = n := ⟨_, rfl⟩
  rw [hn] at hn1 hn2
  constructor
  · calc _ = (min κm 1 * ellOf d) ^ 2 * (d.h * Real.exp (-(2 * b))) := by
          rw [mul_pow]
          linear_combination -(min κm 1 ^ 2 * Real.exp (-(2 * b))) * e1
      _ ≤ n * (d.h * Real.exp (-(2 * b))) := by gcongr
      _ = ∑ _a : Site l with cg.cell _a = I, d.h * Real.exp (-(2 * b)) := by
          rw [sum_const, hn, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun a _ => (hc a).1
  · calc _ ≤ ∑ _a : Site l with cg.cell _a = I, d.h * Real.exp (2 * b) :=
          sum_le_sum fun a _ => (hc a).2
      _ = n * (d.h * Real.exp (2 * b)) := by rw [sum_const, hn, nsmul_eq_mul]
      _ ≤ (κp * ellOf d) ^ 2 * (d.h * Real.exp (2 * b)) := by gcongr
      _ = _ := by
          rw [mul_pow]
          linear_combination (κp ^ 2 * Real.exp (2 * b)) * e1

/-- The squared modulus of an entry of `C`. -/
private lemma jform_normC (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ x, 0 ≤ d.y x) (x z : Site l) :
    ‖d.C x z‖ ^ 2 = d.β ^ 2 * (d.y x * d.y z) * ‖d.G x z‖ ^ 2 := by
  unfold RespData.C
  rw [of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hβ, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x),
    Real.sq_sqrt (hy z)]
  ring

end CellHelpers

/-- (35.17) [eq:I18]: the change of `|C_{xz}|²/u` is at most `Cεe^{Cb}c_xc_zw_m(x, z)`. -/
theorem jump_kernel : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m l : ℕ) [NeZero l] (b ε : ℝ) (d d' : RespData l),
    JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 → ∀ x z,
      |‖d'.C x z‖ ^ 2 - ‖d.C x z‖ ^ 2| / d.m ≤
        C * ε * Real.exp (C * b) * d.mass x * d.mass z * jumpW (ellOf d) m x z := by
  refine ⟨10, by norm_num, ?_⟩
  intro m l _ b ε d d' H hs x z
  obtain ⟨hb1, hε⟩ := H.range
  obtain ⟨hu, hh, -, -, hue, hy⟩ := jform_state H
  have hβ := H.var.1
  have hℓ0 : 0 < ellOf d := by linarith [H.var.2]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have e10 : Real.exp (10 * b) = X ^ 10 := by
    rw [hX, ← Real.exp_natCast_mul]; norm_num
  rw [e10] at hs ⊢
  have hXε : ε * X ≤ 1 / 10 := by
    have h1 : X ≤ X ^ 10 := le_self_pow₀ hX1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hε
    linarith
  have hε1 : ε ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_left hX1 hε
    linarith
  obtain ⟨-, hch⟩ := jform_change H (by rw [← hX, mul_comm]; linarith)
  obtain ⟨t, ht, hyt⟩ := hch x
  obtain ⟨s, hs', hys⟩ := hch z
  rw [← hX, mul_comm] at ht hs'
  have hyx0 : 0 < d.y x := (Real.exp_pos _).trans_le (hy x).1
  have hyz0 : 0 < d.y z := (Real.exp_pos _).trans_le (hy z).1
  obtain ⟨w, hw⟩ : ∃ w, w = jumpW (ellOf d) m x z := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ jform_w_pos hℓ0 m x z
  have hw1 : w ≤ 1 := hw ▸ jform_w_le hℓ0 m x z
  obtain ⟨a, ha⟩ : ∃ a, a = ‖d.G x z‖ := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = ‖d'.G x z‖ := ⟨_, rfl⟩
  have haw : a ≤ X * w := by
    rw [ha, hX, hw]; exact H.weight x z
  have hdiff : |a' - a| ≤ ε * w := by
    rw [ha, ha', hw]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    exact H.near x z
  have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
  have ha0' : 0 ≤ a' := ha' ▸ norm_nonneg _
  have hsq : |a' ^ 2 - a ^ 2| ≤ 3 * X * ε * w := by
    have h1 : a' + a ≤ 3 * X * w := by
      have h2 := (abs_le.1 hdiff).2
      have h3 : ε * w ≤ X * w := mul_le_mul_of_nonneg_right (by linarith) hw0.le
      linarith
    have e : a' ^ 2 - a ^ 2 = (a' - a) * (a' + a) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg ha0' ha0)]
    calc |a' - a| * (a' + a) ≤ ε * w * (3 * X * w) :=
          mul_le_mul hdiff h1 (add_nonneg ha0' ha0) (mul_nonneg hε hw0.le)
      _ = 3 * X * ε * w * w := by ring
      _ ≤ 3 * X * ε * w * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
      _ = _ := mul_one _
  have ht1 : |t| ≤ 1 / 10 := ht.trans hXε
  have hs1 : |s| ≤ 1 / 10 := hs'.trans hXε
  have hE : |(1 + t) * (1 + s) * a' ^ 2 - a ^ 2| ≤ 10 * ε * X ^ 3 * w := by
    have h1 : |(1 + t) * (1 + s)| ≤ 2 := by
      rw [abs_mul]
      have c1 : |1 + t| ≤ 11 / 10 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]; linarith
      have c2 : |1 + s| ≤ 11 / 10 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]; linarith
      exact (mul_le_mul c1 c2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 : |(1 + t) * (1 + s) - 1| ≤ 3 * (ε * X) := by
      have e : (1 + t) * (1 + s) - 1 = t + s + t * s := by ring
      rw [e]
      refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) (abs_mul _ _).le) ?_)
      have c3 : |t| * |s| ≤ ε * X * 1 :=
        mul_le_mul ht (hs1.trans (by norm_num)) (abs_nonneg _) (by positivity)
      linarith
    have e : (1 + t) * (1 + s) * a' ^ 2 - a ^ 2 =
        (1 + t) * (1 + s) * (a' ^ 2 - a ^ 2) + ((1 + t) * (1 + s) - 1) * a ^ 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul ((1 + t) * (1 + s) - 1), abs_of_nonneg (sq_nonneg a)]
    have h3 : a ^ 2 ≤ X ^ 2 * w := by
      have c4 : a ^ 2 ≤ (X * w) ^ 2 := pow_le_pow_left₀ ha0 haw 2
      have c5 : w * w ≤ w * 1 := mul_le_mul_of_nonneg_left hw1 hw0.le
      have c6 : X ^ 2 * (w * w) ≤ X ^ 2 * w := by
        rw [mul_one] at c5
        exact mul_le_mul_of_nonneg_left c5 (sq_nonneg _)
      linear_combination c4 + c6
    have h4 : |(1 + t) * (1 + s)| * |a' ^ 2 - a ^ 2| ≤ 2 * (3 * X * ε * w) :=
      mul_le_mul h1 hsq (abs_nonneg _) (by norm_num)
    have h5 : |(1 + t) * (1 + s) - 1| * a ^ 2 ≤ 3 * (ε * X) * (X ^ 2 * w) :=
      mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
    have h6 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    have h7 : 6 * (ε * w) * X ≤ 6 * (ε * w) * X ^ 3 :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 : 0 ≤ ε * w * X ^ 3 := by positivity
    linear_combination h4 + h5 + h7 + h8
  have eC := jform_normC d hβ.le (fun x => ((Real.exp_pos _).trans_le (hy x).1).le) x z
  have hy'0 : ∀ x, 0 ≤ d'.y x := fun x => by
    obtain ⟨r, hr, hr'⟩ := hch x
    rw [← hX, mul_comm] at hr
    have h1 := (abs_le.1 (hr.trans hXε)).1
    rw [hr']
    exact mul_nonneg ((Real.exp_pos _).trans_le (hy x).1).le (by linarith)
  have eC' := jform_normC d' (by rw [H.var_eq]; exact hβ.le) hy'0 x z
  have eD : ‖d'.C x z‖ ^ 2 - ‖d.C x z‖ ^ 2 =
      d.β ^ 2 * (d.y x * d.y z) * ((1 + t) * (1 + s) * a' ^ 2 - a ^ 2) := by
    rw [eC, eC', H.var_eq, hyt, hys, ha, ha']
    ring
  have hP : 0 ≤ d.β ^ 2 * (d.y x * d.y z) := by positivity
  rw [eD, abs_mul, abs_of_nonneg hP, ← hw]
  have hm3 : d.m ≤ X ^ 7 * (d.y x * d.y z) := by
    have h1 : 1 ≤ X * d.y x := by
      have := mul_le_mul_of_nonneg_left (hy x).1 hX0.le
      rwa [hX, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hX] at this
    have h2 : 1 ≤ X * d.y z := by
      have := mul_le_mul_of_nonneg_left (hy z).1 hX0.le
      rwa [hX, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← hX] at this
    have h3 : 1 ≤ (X * d.y x) * (X * d.y z) := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
    calc d.m ≤ X * 1 := by rw [mul_one, hX]; exact hue
      _ ≤ X ^ 5 * ((X * d.y x) * (X * d.y z)) := mul_le_mul h4 h3 zero_le_one (by positivity)
      _ = _ := by ring
  have hmass : ∀ x, d.mass x = d.β / d.m * d.y x ^ 2 := fun x => by
    unfold RespData.mass RespData.h
    rfl
  rw [hmass, hmass, div_le_iff₀ hu]
  obtain ⟨P, hPdef⟩ : ∃ P, P = 10 * ε * X ^ 3 * w * (d.β ^ 2 * (d.y x * d.y z)) / d.m := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  calc d.β ^ 2 * (d.y x * d.y z) * |(1 + t) * (1 + s) * a' ^ 2 - a ^ 2|
      ≤ d.β ^ 2 * (d.y x * d.y z) * (10 * ε * X ^ 3 * w) := mul_le_mul_of_nonneg_left hE hP
    _ = P * d.m := by
        rw [hPdef]
        field_simp
    _ ≤ P * (X ^ 7 * (d.y x * d.y z)) := mul_le_mul_of_nonneg_left hm3 hP0
    _ = _ := by
        rw [hPdef]
        field_simp

/-- The energy of the kernel `c_xc_zw_m(x, z)` after (35.17) [eq:I18]: if the cell masses are at
most `M`, it is at most `C(1 + M)²` times the cell form, by the cell means and a path between two
cells.
The constant depends on `m` and on the ratios of the sides of the partition to `ℓ` only. -/
theorem weight_energy (m : ℕ) (hm : 5 ≤ m) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (ℓ M : ℝ) (c : Site l → ℝ) (cg : Spatial.CellGrid l),
    1 ≤ ℓ → ℓ ≤ l → (∀ x, 0 < c x) → cg.Comparable κm κp ℓ → (∀ I, cg.cellMass c I ≤ M) →
    ∀ f : Site l → ℝ, ∑ x, ∑ z, c x * c z * jumpW ℓ m x z * (f x - f z) ^ 2 ≤
      C * (1 + M) ^ 2 * cg.form c f := by
  obtain ⟨C₁, hC₁, H₁⟩ := wMass_one m (by omega)
  obtain ⟨C₂, hC₂, H₂⟩ := wMass_one (m - 2) (by omega)
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = min κm 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκd ▸ lt_min hκ one_pos
  have hκp0 : 0 ≤ κp := by linarith
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = (1 + κp) ^ m * C₁ / κ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = ((1 + κp) ^ m) ^ 2 *
      (4 * (1 + κm⁻¹) ^ 2 * C₂ * κp ^ 2) / κ ^ 4 := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  refine ⟨1 + 6 * A₁ + 3 * A₂, by linarith, ?_⟩
  intro l _ ℓ M c cg hℓ1 hℓl hc hcg hM f
  have hℓ0 : 0 < ℓ := by linarith
  have hF0 := jform_form_nonneg cg (fun a => (hc a).le) f
  have hM0 : 0 ≤ M := by
    refine le_trans ?_ (hM (cg.cell 0))
    rw [Spatial.compact_cellMass_eq]
    exact sum_nonneg fun a _ => (hc a).le
  obtain hl2 | hl2 := Nat.lt_or_ge l 2
  · have h1 : l = 1 := by have := NeZero.ne l; omega
    subst h1
    have hf : ∀ x z : Site 1, f x - f z = 0 := fun x z => by
      rw [sub_eq_zero]
      exact congrArg f (Subsingleton.elim (α := ZMod 1 × ZMod 1) x z)
    simp only [hf, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sum_const_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hF0
  obtain ⟨g, hg⟩ : ∃ g, g = cg.cellMean c f := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ a, c a * (f a - g (cg.cell a)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = transferForm_nbr cg g := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]; exact sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hN0 : 0 ≤ N := by rw [hN]; exact jform_nbr_nonneg _ _
  have hform : cg.form c f = V + N := by
    rw [jform_form_split, hV, hN, hg]
  obtain ⟨S, hS⟩ : ∃ S : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l),
      ∀ I, S I = univ.filter fun a : Site l => cg.cell a = I := ⟨_, fun _ => rfl⟩
  have hmem : ∀ I a, a ∈ S I → cg.cell a = I := fun I a ha => by
    rw [hS] at ha
    exact (mem_filter.1 ha).2
  have hsum : ∀ F : Site l → ℝ, ∑ a, F a = ∑ I, ∑ a ∈ S I, F a := fun F => by
    simp only [hS]
    exact Spatial.compact_sum_cells cg F
  have hn0 : 0 < (κ * ℓ) ^ 2 := by positivity
  have hcard : ∀ I, (κ * ℓ) ^ 2 ≤ ((S I).card : ℝ) := fun I => by
    rw [hS, hκd]
    exact jform_card_low cg hcg hκ hℓ0.le hℓl I
  have hdiam : ∀ I, ∀ a ∈ S I, ∀ a' ∈ S I, (torusDist a a' : ℝ) ≤ κp * ℓ := by
    intro I a ha a' ha'
    have h1 : ∀ {k : ℕ} {cz : ZMod l → Fin k}, Spatial.ArcComparable cz κm κp ℓ →
        ∀ s t : ZMod l, cz s = cz t → (cyclicDist s t : ℝ) ≤ κp * ℓ := by
      intro k cz hA s t hst
      obtain ⟨p, len, -, hlen, hiff, -, hu⟩ := hA (cz s)
      have hs1 : (s - p).val < len := (hiff s).1 rfl
      have ht1 : (t - p).val < len := (hiff t).1 hst.symm
      refine le_trans (Nat.cast_le.2 ?_) hu
      have key : ∀ x y : ZMod l, (x - p).val < len → (y - p).val < len →
          (x - p).val ≤ (y - p).val → (y - x).val ≤ len := by
        intro x y _ hy hxy
        have e : y - x = (((y - p).val - (x - p).val : ℕ) : ZMod l) := by
          rw [Nat.cast_sub hxy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        rw [e, ZMod.val_natCast_of_lt (by omega)]
        omega
      unfold cyclicDist
      rcases le_total (s - p).val (t - p).val with h | h
      · exact (min_le_right _ _).trans (key s t hs1 ht1 h)
      · exact (min_le_left _ _).trans (key t s ht1 hs1 h)
    have e : cg.cell a = cg.cell a' := by rw [hmem I a ha, hmem I a' ha']
    have e1 := h1 hcg.1 a.1 a'.1 (congrArg Prod.fst e)
    have e2 := h1 hcg.2 a.2 a'.2 (congrArg Prod.snd e)
    unfold torusDist
    rw [Nat.cast_max]
    exact max_le e1 e2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + κp) ^ m := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hmove : ∀ x J, ∀ z ∈ S J, ∀ z' ∈ S J,
      jumpW ℓ m x z ≤ Q * jumpW ℓ m x z' := fun x J z hz z' hz' =>
    hQ ▸ jform_w_move hℓ0 hκp0 m x z z' (hdiam J z hz z' hz')
  have hw0 : ∀ x z : Site l, 0 ≤ jumpW ℓ m x z := fun x z => (jform_w_pos hℓ0 m x z).le
  -- one point against the sum over a cell
  have havg : ∀ x J, ∀ z ∈ S J,
      (κ * ℓ) ^ 2 * jumpW ℓ m x z ≤ Q * ∑ z' ∈ S J, jumpW ℓ m x z' := fun x J z hz => by
    calc (κ * ℓ) ^ 2 * jumpW ℓ m x z ≤ (S J).card * jumpW ℓ m x z :=
          mul_le_mul_of_nonneg_right (hcard J) (hw0 x z)
      _ = ∑ _z' ∈ S J, jumpW ℓ m x z := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z' ∈ S J, Q * jumpW ℓ m x z' := sum_le_sum fun z' hz' => hmove x J z hz z' hz'
      _ = _ := by rw [mul_sum]
  have hcM : ∀ I, ∑ a ∈ S I, c a ≤ M := fun I => by
    rw [hS, ← Spatial.compact_cellMass_eq]
    exact hM I
  -- the row sums against the masses
  have hrow : ∀ x, ∑ z, c z * jumpW ℓ m x z ≤ A₁ * M := by
    intro x
    have h1 : (κ * ℓ) ^ 2 * ∑ z, c z * jumpW ℓ m x z ≤ M * Q * (C₁ * ℓ ^ 2) := by
      have h2 : ∀ J, ∑ z ∈ S J, c z * ((κ * ℓ) ^ 2 * jumpW ℓ m x z) ≤
          M * (Q * ∑ z' ∈ S J, jumpW ℓ m x z') := fun J => by
        have h3 : 0 ≤ Q * ∑ z' ∈ S J, jumpW ℓ m x z' :=
          mul_nonneg hQ0 (sum_nonneg fun z' _ => hw0 x z')
        calc _ ≤ ∑ z ∈ S J, c z * (Q * ∑ z' ∈ S J, jumpW ℓ m x z') :=
              sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (havg x J z hz) (hc z).le
          _ = (∑ z ∈ S J, c z) * (Q * ∑ z' ∈ S J, jumpW ℓ m x z') := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hcM J) h3
      have h4 : ∑ z, jumpW ℓ m x z ≤ C₁ * ℓ ^ 2 := by
        have := H₁ l ℓ hℓ1 x
        simpa only [mul_one] using this
      calc (κ * ℓ) ^ 2 * ∑ z, c z * jumpW ℓ m x z
          = ∑ J, ∑ z ∈ S J, c z * ((κ * ℓ) ^ 2 * jumpW ℓ m x z) := by
            rw [mul_sum, hsum]
            exact sum_congr rfl fun J _ => sum_congr rfl fun z _ => by ring
        _ ≤ ∑ J, M * (Q * ∑ z' ∈ S J, jumpW ℓ m x z') := sum_le_sum fun J _ => h2 J
        _ = M * Q * ∑ z, jumpW ℓ m x z := by
            rw [hsum, mul_sum]
            exact sum_congr rfl fun J _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (mul_nonneg hM0 hQ0)
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hn0
    rw [hA₁, hQ]
    field_simp
  -- the part within the cells
  have hT1 : ∑ x, ∑ z, c x * c z * jumpW ℓ m x z * (f x - g (cg.cell x)) ^ 2 ≤ A₁ * M * V := by
    rw [hV, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have e : ∑ z, c x * c z * jumpW ℓ m x z * (f x - g (cg.cell x)) ^ 2 =
        (c x * (f x - g (cg.cell x)) ^ 2) * ∑ z, c z * jumpW ℓ m x z := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    rw [e, mul_comm (A₁ * M)]
    exact mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg (hc x).le (sq_nonneg _))
  -- the part between the cells
  have hblock : ∀ I J, ((κ * ℓ) ^ 2) ^ 2 * ∑ x ∈ S I, ∑ z ∈ S J, c x * c z * jumpW ℓ m x z ≤
      M ^ 2 * Q ^ 2 * ∑ x ∈ S I, ∑ z ∈ S J, jumpW ℓ m x z := by
    intro I J
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ x ∈ S I, ∑ z ∈ S J, jumpW ℓ m x z := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; exact sum_nonneg fun x _ => sum_nonneg fun z _ => hw0 x z
    have h1 : ∀ x ∈ S I, ∀ z ∈ S J, ((κ * ℓ) ^ 2) ^ 2 * jumpW ℓ m x z ≤ Q ^ 2 * T := by
      intro x hx z hz
      have h2 : (κ * ℓ) ^ 2 * ∑ z' ∈ S J, jumpW ℓ m x z' ≤ Q * T := by
        have h3 : ∀ z' ∈ S J, (κ * ℓ) ^ 2 * jumpW ℓ m x z' ≤
            Q * ∑ x' ∈ S I, jumpW ℓ m x' z' := fun z' _ => by
          have := havg z' I x hx
          simpa only [jform_w_comm ℓ m z'] using this
        rw [mul_sum, hT, sum_comm, mul_sum]
        exact sum_le_sum h3
      calc ((κ * ℓ) ^ 2) ^ 2 * jumpW ℓ m x z
          = (κ * ℓ) ^ 2 * ((κ * ℓ) ^ 2 * jumpW ℓ m x z) := by ring
        _ ≤ (κ * ℓ) ^ 2 * (Q * ∑ z' ∈ S J, jumpW ℓ m x z') :=
            mul_le_mul_of_nonneg_left (havg x J z hz) hn0.le
        _ = Q * ((κ * ℓ) ^ 2 * ∑ z' ∈ S J, jumpW ℓ m x z') := by ring
        _ ≤ Q * (Q * T) := mul_le_mul_of_nonneg_left h2 hQ0
        _ = _ := by ring
    have hcc : (∑ x ∈ S I, c x) * ∑ z ∈ S J, c z ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul (hcM I) (hcM J) (sum_nonneg fun z _ => (hc z).le) hM0
    calc ((κ * ℓ) ^ 2) ^ 2 * ∑ x ∈ S I, ∑ z ∈ S J, c x * c z * jumpW ℓ m x z
        = ∑ x ∈ S I, ∑ z ∈ S J, c x * c z * (((κ * ℓ) ^ 2) ^ 2 * jumpW ℓ m x z) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ ≤ ∑ x ∈ S I, ∑ z ∈ S J, c x * c z * (Q ^ 2 * T) :=
          sum_le_sum fun x hx => sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_left (h1 x hx z hz) (mul_nonneg (hc x).le (hc z).le)
      _ = ((∑ x ∈ S I, c x) * ∑ z ∈ S J, c z) * (Q ^ 2 * T) := by
          rw [sum_mul_sum, sum_mul]
          exact sum_congr rfl fun x _ => by rw [sum_mul]
      _ ≤ M ^ 2 * (Q ^ 2 * T) :=
          mul_le_mul_of_nonneg_right hcc (mul_nonneg (sq_nonneg _) hT0)
      _ = _ := by rw [hT]; ring
  have hsum2 : ∀ F : Site l → Site l → ℝ,
      ∑ x, ∑ z, F x z = ∑ I, ∑ J, ∑ x ∈ S I, ∑ z ∈ S J, F x z := fun F => by
    rw [hsum]
    refine sum_congr rfl fun I _ => ?_
    rw [sum_comm (s := univ) (t := S I)]
    exact sum_congr rfl fun x _ => hsum _
  have htrans : ∑ x, ∑ z, jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2 ≤
      4 * (1 + κm⁻¹) ^ 2 * C₂ * κp ^ 2 * (ℓ ^ 2) ^ 2 * N := by
    have h1 : ∑ x, ∑ z, jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2 =
        ∑ v : Site l, jumpW ℓ m 0 v * ∑ a, (g (cg.cell (a + v)) - g (cg.cell a)) ^ 2 := by
      have h2 : ∀ x : Site l, ∑ z, jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2 =
          ∑ v : Site l, jumpW ℓ m 0 v * (g (cg.cell (x + v)) - g (cg.cell x)) ^ 2 := by
        intro x
        refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v => ?_).symm
        have e : jumpW ℓ m x (x + v) = jumpW ℓ m 0 v := by
          unfold jumpW
          rw [jform_dist_shift, zero_add]
        rw [Equiv.coe_addLeft, e, sub_sq_comm]
      simp only [h2]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [mul_sum]
    have h3 : ∀ v : Site l, jumpW ℓ m 0 v * ∑ a, (g (cg.cell (a + v)) - g (cg.cell a)) ^ 2 ≤
        jumpW ℓ (m - 2) 0 v * (4 * (1 + κm⁻¹) ^ 2 * ((κp * ℓ) ^ 2 * N)) := by
      intro v
      have h4 := jform_shift cg hcg hκ hℓ0 hl2 g v
      rw [zero_add, ← hN] at h4
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (torusDist 0 v : ℝ) / ℓ := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      have h5 : (torusDist 0 v : ℝ) / (κm * ℓ) = κm⁻¹ * t := by
        rw [ht]
        field_simp
      have h6 : (1 + κm⁻¹ * t) ^ 2 ≤ (1 + κm⁻¹) ^ 2 * (1 + t) ^ 2 := by
        have h7 : 0 ≤ κm⁻¹ := (inv_pos.2 hκ).le
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        linear_combination h7 + ht0
      have h8 : jumpW ℓ m 0 v * (1 + t) ^ 2 = jumpW ℓ (m - 2) 0 v := by
        unfold jumpW
        rw [← ht]
        have e : m = (m - 2) + 2 := by omega
        have h9 : (1 + t) ≠ 0 := by positivity
        conv_lhs => rw [e, pow_add]
        field_simp
      have h10 : 0 ≤ (κp * ℓ) ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
      rw [h5] at h4
      calc _ ≤ jumpW ℓ m 0 v * (4 * ((1 + κm⁻¹) ^ 2 * (1 + t) ^ 2) * ((κp * ℓ) ^ 2 * N)) := by
            refine mul_le_mul_of_nonneg_left (h4.trans ?_) (hw0 _ _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by norm_num)) h10
        _ = _ := by rw [← h8]; ring
    have h11 : ∑ v : Site l, jumpW ℓ (m - 2) 0 v ≤ C₂ * ℓ ^ 2 := by
      have := H₂ l ℓ hℓ1 0
      simpa only [mul_one] using this
    rw [h1]
    refine (sum_le_sum fun v _ => h3 v).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right h11 ?_).trans (le_of_eq (by ring))
    exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hN0)
  have hT2 : ∑ x, ∑ z, c x * c z * jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2 ≤
      A₂ * M ^ 2 * N := by
    have hcongr : ∀ (F : Site l → Site l → ℝ) I J,
        ∑ x ∈ S I, ∑ z ∈ S J, F x z * (g (cg.cell x) - g (cg.cell z)) ^ 2 =
          (∑ x ∈ S I, ∑ z ∈ S J, F x z) * (g I - g J) ^ 2 := fun F I J => by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [hmem I x hx, hmem J z hz]
    have h1 : (((κ * ℓ) ^ 2) ^ 2) * ∑ x, ∑ z, c x * c z * jumpW ℓ m x z *
        (g (cg.cell x) - g (cg.cell z)) ^ 2 ≤
        M ^ 2 * Q ^ 2 * ∑ x, ∑ z, jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2 := by
      rw [hsum2 (fun x z => c x * c z * jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2),
        hsum2 (fun x z => jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2), mul_sum, mul_sum]
      refine sum_le_sum fun I _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun J _ => ?_
      rw [hcongr (fun x z => c x * c z * jumpW ℓ m x z), hcongr (fun x z => jumpW ℓ m x z),
        ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hblock I J) (sq_nonneg _)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left htrans (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) (pow_pos hn0 2)
    rw [hA₂, hQ]
    field_simp
  have hT3 : ∑ x, ∑ z, c x * c z * jumpW ℓ m x z * (f z - g (cg.cell z)) ^ 2 =
      ∑ x, ∑ z, c x * c z * jumpW ℓ m x z * (f x - g (cg.cell x)) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    rw [jform_w_comm ℓ m z x, mul_comm (c z)]
  have hpt : ∀ x z, c x * c z * jumpW ℓ m x z * (f x - f z) ^ 2 ≤
      3 * (c x * c z * jumpW ℓ m x z * (f x - g (cg.cell x)) ^ 2) +
      3 * (c x * c z * jumpW ℓ m x z * (g (cg.cell x) - g (cg.cell z)) ^ 2) +
      3 * (c x * c z * jumpW ℓ m x z * (f z - g (cg.cell z)) ^ 2) := by
    intro x z
    have h1 : (f x - f z) ^ 2 ≤ 3 * (f x - g (cg.cell x)) ^ 2 +
        3 * (g (cg.cell x) - g (cg.cell z)) ^ 2 + 3 * (f z - g (cg.cell z)) ^ 2 := by
      have e : f x - f z = (f x - g (cg.cell x)) + (g (cg.cell x) - g (cg.cell z)) -
          (f z - g (cg.cell z)) := by ring
      rw [e]
      obtain ⟨p, hp⟩ : ∃ p, p = f x - g (cg.cell x) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = g (cg.cell x) - g (cg.cell z) := ⟨_, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, r = f z - g (cg.cell z) := ⟨_, rfl⟩
      rw [← hp, ← hq, ← hr]
      linear_combination sq_nonneg (p - q) + sq_nonneg (p + r) + sq_nonneg (q + r)
    have h2 : 0 ≤ c x * c z * jumpW ℓ m x z :=
      mul_nonneg (mul_nonneg (hc x).le (hc z).le) (hw0 x z)
    exact (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq (by ring))
  refine (sum_le_sum fun x _ => sum_le_sum fun z _ => hpt x z).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  rw [hT3, hform]
  have h1 : A₁ * M * V ≤ A₁ * (1 + M) ^ 2 * V := by
    have : M ≤ (1 + M) ^ 2 := by nlinarith only [hM0]
    gcongr
  have h2 : A₂ * M ^ 2 * N ≤ A₂ * (1 + M) ^ 2 * N := by
    have : M ^ 2 ≤ (1 + M) ^ 2 := pow_le_pow_left₀ hM0 (by linarith) 2
    gcongr
  have h3 : 0 ≤ (1 + M) ^ 2 * (V + N) := mul_nonneg (sq_nonneg _) (add_nonneg hV0 hN0)
  have h4 : 0 ≤ (1 + M) ^ 2 * (3 * A₂ * V + 6 * A₁ * N) := by positivity
  linear_combination 6 * (hT1.trans h1) + 3 * (hT2.trans h2) + h3 + h4

section FormHelpers

open Anderson2D.Spatial

/-! ### The change of the masses in the cell form -/

/-- An arc touches at most three arcs of its partition, itself included. -/
private lemma jform_arc_touch {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
    (h : ArcComparable cz κm κp ℓ) (i : Fin k) :
    (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1).card ≤ 3 := by
  obtain ⟨a, len, h0, hl, hm, -, -⟩ := h i
  have hsub : (Finset.univ.filter fun j => ∃ x y, cz x = i ∧ cz y = j ∧ cyclicDist x y ≤ 1) ⊆
      {i, cz (a + len), cz (a - 1)} := by
    intro j hj
    obtain ⟨x, y, hx, hy, hd⟩ := (Finset.mem_filter.1 hj).2
    obtain ⟨v, rfl⟩ : ∃ v, y = x + v := ⟨y - x, by ring⟩
    have hp : (x - a).val < len := (hm x).1 hx
    have ex : x = a + ((x - a).val : ZMod l) := by rw [ZMod.natCast_zmod_val]; ring
    obtain ⟨p, hpx⟩ : ∃ p, p = (x - a).val := ⟨_, rfl⟩
    rw [← hpx] at hp ex
    have hin : ∀ n : ℕ, n < len → cz (a + n) = i := fun n hn => (hm _).2 (by
      rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hn.trans_le hl)])
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hy]
    have hv := jform_cyc x v
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with hd | hd <;> rw [hd] at hv
    · left
      rcases hv with rfl | rfl <;> simpa using hx
    · rcases hv with rfl | rfl
      · rcases Nat.lt_or_ge (p + 1) len with hlt | hge
        · left
          have := hin _ hlt
          rwa [Nat.cast_add, ← add_assoc, ← ex] at this
        · right; left
          have e : len = p + 1 := by omega
          rw [e, Nat.cast_add, ← add_assoc, ← ex]
      · rcases Nat.eq_zero_or_pos p with hz | hz
        · right; right
          rw [hz, Nat.cast_zero, add_zero] at ex
          rw [ex, Nat.cast_one, sub_eq_add_neg]
        · left
          have := hin (p - 1) (by omega)
          rwa [Nat.cast_sub hz, ← add_sub_assoc, ← ex, sub_eq_add_neg] at this
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

open scoped Classical in
/-- The sum over neighbouring cells of a nonnegative function of the cells. -/
private lemma jform_adj_sum (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (φ : Fin G.k₁ × Fin G.k₂ → ℝ) (hφ : ∀ I, 0 ≤ φ I) :
    ∑ I, ∑ I', (if G.Adj I I' then φ I + φ I' else 0) ≤ 18 * ∑ I, φ I := by
  have hsymm : ∀ I I', G.Adj I I' ↔ G.Adj I' I := by
    have h1 : ∀ I I', G.Adj I I' → G.Adj I' I := by
      rintro I I' ⟨hne, a, b, ha, hb, hd⟩
      exact ⟨hne.symm, b, a, hb, ha, (jform_dist_comm b a).trans hd⟩
    exact fun I I' => ⟨h1 I I', h1 I' I⟩
  have hcard : ∀ I, (Finset.univ.filter fun I' => G.Adj I I').card ≤ 9 := fun I => by
    have hsub : (Finset.univ.filter fun I' => G.Adj I I') ⊆
        (Finset.univ.filter fun j => ∃ x y, G.cx x = I.1 ∧ G.cx y = j ∧ cyclicDist x y ≤ 1) ×ˢ
          (Finset.univ.filter fun j => ∃ x y, G.cy x = I.2 ∧ G.cy y = j ∧ cyclicDist x y ≤ 1) := by
      intro I' hI'
      obtain ⟨-, a, b, rfl, rfl, hd⟩ := (Finset.mem_filter.1 hI').2
      have h1 : cyclicDist a.1 b.1 ≤ 1 := hd ▸ le_max_left _ _
      have h2 : cyclicDist a.2 b.2 ≤ 1 := hd ▸ le_max_right _ _
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨a.1, b.1, rfl, rfl, h1⟩, ⟨a.2, b.2, rfl, rfl, h2⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (jform_arc_touch hG.1 I.1) (jform_arc_touch hG.2 I.2)
  have h1 : ∑ I, ∑ I', (if G.Adj I I' then φ I else 0) ≤ 9 * ∑ I, φ I := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard I) (hφ I)
  have h2 : ∑ I, ∑ I', (if G.Adj I I' then φ I' else 0) =
      ∑ I, ∑ I', if G.Adj I I' then φ I else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    simp only [hsymm I' I]
  have e : ∀ I I', (if G.Adj I I' then φ I + φ I' else 0) =
      (if G.Adj I I' then φ I else 0) + if G.Adj I I' then φ I' else 0 := fun I I' => by
    split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib]
  rw [h2]
  linarith

/-- On one cell: the mean with the second masses is within `2η(V/c(I))^{1/2}` of the mean with the
first, and the squared distance to the mean grows at most by the factor `1 + η`. -/
private lemma jform_cell_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c c' f : ι → ℝ)
    {η : ℝ} (hc : ∀ a, 0 < c a) (h1 : ∀ a, |c' a - c a| ≤ η * c a)
    (h2 : ∀ a, c a ≤ 2 * c' a) {μ μ' V M : ℝ} (hM : M = ∑ a ∈ s, c a)
    (hμ : μ = (∑ a ∈ s, c a * f a) / M) (hμ' : μ' = (∑ a ∈ s, c' a * f a) / ∑ a ∈ s, c' a)
    (hV : V = ∑ a ∈ s, c a * (f a - μ) ^ 2) :
    M * (μ' - μ) ^ 2 ≤ 4 * η ^ 2 * V ∧ ∑ a ∈ s, c' a * (f a - μ') ^ 2 ≤ (1 + η) * V := by
  obtain ⟨M', hM'⟩ : ∃ M', M' = ∑ a ∈ s, c' a := ⟨_, rfl⟩
  have hc' : ∀ a, 0 < c' a := fun a => by linarith [hc a, h2 a]
  have hM0 : 0 < M := hM ▸ Finset.sum_pos (fun a _ => hc a) hs
  have hM0' : 0 < M' := hM' ▸ Finset.sum_pos (fun a _ => hc' a) hs
  have hMM : M ≤ 2 * M' := by
    rw [hM, hM', Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h2 a
  rw [← hM'] at hμ'
  have hV0 : 0 ≤ V := by
    rw [hV]; exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have z1 : ∑ a ∈ s, c a * (f a - μ) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM, hμ, mul_div_cancel₀ _ hM0.ne', sub_self]
  have z2 : ∑ a ∈ s, c' a * (f a - μ) = M' * (μ' - μ) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM', hμ', mul_div_cancel₀ _ hM0'.ne']
  have z3 : M' * (μ' - μ) = ∑ a ∈ s, (c' a - c a) * (f a - μ) := by
    simp only [sub_mul (c' _)]
    rw [Finset.sum_sub_distrib, z1, z2, sub_zero]
  have z4 : (M' * (μ' - μ)) ^ 2 ≤ η ^ 2 * M * V := by
    have a1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => (c' a - c a) / Real.sqrt (c a))
      fun a => Real.sqrt (c a) * (f a - μ)
    have a2 : ∀ a, (c' a - c a) / Real.sqrt (c a) * (Real.sqrt (c a) * (f a - μ)) =
        (c' a - c a) * (f a - μ) := fun a => by
      have := (Real.sqrt_pos.2 (hc a)).ne'
      field_simp
    have a3 : ∀ a, ((c' a - c a) / Real.sqrt (c a)) ^ 2 ≤ η ^ 2 * c a := fun a => by
      rw [div_pow, Real.sq_sqrt (hc a).le, div_le_iff₀ (hc a), ← sq_abs]
      calc |c' a - c a| ^ 2 ≤ (η * c a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h1 a) 2
        _ = _ := by ring
    have a4 : ∀ a, (Real.sqrt (c a) * (f a - μ)) ^ 2 = c a * (f a - μ) ^ 2 := fun a => by
      rw [mul_pow, Real.sq_sqrt (hc a).le]
    simp only [a2, a4] at a1
    rw [z3]
    refine a1.trans ?_
    rw [← hV, hM, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ => a3 a) hV0
  constructor
  · have a1 : M ^ 2 * (μ' - μ) ^ 2 ≤ 4 * (M' * (μ' - μ)) ^ 2 := by
      calc M ^ 2 * (μ' - μ) ^ 2 ≤ (2 * M') ^ 2 * (μ' - μ) ^ 2 := by gcongr
        _ = _ := by ring
    refine le_of_mul_le_mul_left ?_ hM0
    linarith
  · have a1 : ∑ a ∈ s, c' a * (f a - μ') ^ 2 =
        (∑ a ∈ s, c' a * (f a - μ) ^ 2) - M' * (μ' - μ) ^ 2 := by
      have a2 : ∀ a, c' a * (f a - μ') ^ 2 = c' a * (f a - μ) ^ 2 -
          2 * (μ' - μ) * (c' a * (f a - μ)) + c' a * (μ' - μ) ^ 2 := fun a => by ring
      simp only [a2]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, z2, ← Finset.sum_mul,
        ← hM']
      ring
    have a3 : ∑ a ∈ s, c' a * (f a - μ) ^ 2 ≤ (1 + η) * V := by
      rw [hV, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith [(abs_le.1 (h1 a)).2]
    have a4 : 0 ≤ M' * (μ' - μ) ^ 2 := by positivity
    linarith

/-- The cell form with changed masses: at most the factor `1 + (1 + 288/m)η`, for masses of the
cells at least `m`. -/
private lemma jform_mass_change (G : CellGrid l) {κm κp ℓ η m : ℝ} {c c' : Site l → ℝ}
    (hG : G.Comparable κm κp ℓ) (hc : ∀ a, 0 < c a) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hm : 0 < m)
    (h1 : ∀ a, |c' a - c a| ≤ η * c a) (h2 : ∀ a, c a ≤ 2 * c' a) (hM : ∀ I, m ≤ G.cellMass c I)
    (f : Site l → ℝ) : G.form c' f ≤ (1 + (1 + 288 / m) * η) * G.form c f := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Fin G.k₁ × Fin G.k₂ → ℝ, ∀ I, V I =
      ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I), c a * (f a - G.cellMean c f I) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hcell : ∀ I, G.cellMass c I * (G.cellMean c' f I - G.cellMean c f I) ^ 2 ≤
      4 * η ^ 2 * V I ∧ ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
        c' a * (f a - G.cellMean c' f I) ^ 2 ≤ (1 + η) * V I := fun I => by
    obtain ⟨a, ha⟩ := compact_cell_nonempty G hG I
    refine jform_cell_mean _ ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ c c' f hc h1 h2
      (compact_cellMass_eq G c I) ?_ ?_ (hV I)
    · rw [CellGrid.cellMean, Finset.sum_filter]
    · rw [CellGrid.cellMean, compact_cellMass_eq]
      simp only [Finset.sum_filter]
  have hV0 : ∀ I, 0 ≤ V I := fun I => by
    rw [hV]; exact Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hsplit : ∀ w : Site l → ℝ, ∑ a, w a * (f a - G.cellMean w f (G.cell a)) ^ 2 =
      ∑ I, ∑ a ∈ Finset.univ.filter (fun a => G.cell a = I),
        w a * (f a - G.cellMean w f I) ^ 2 := fun w => by
    rw [compact_sum_cells G]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun a ha => by
      rw [(Finset.mem_filter.1 ha).2]
  have hN0 := jform_nbr_nonneg G (G.cellMean c f)
  have hin : ∑ a, c' a * (f a - G.cellMean c' f (G.cell a)) ^ 2 ≤ (1 + η) * ∑ I, V I := by
    rw [hsplit, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => (hcell I).2
  have hδ : ∀ I, (G.cellMean c' f I - G.cellMean c f I) ^ 2 ≤ η ^ 2 * (4 / m * V I) := fun I => by
    have a1 : m * (G.cellMean c' f I - G.cellMean c f I) ^ 2 ≤ 4 * η ^ 2 * V I :=
      (mul_le_mul_of_nonneg_right (hM I) (sq_nonneg _)).trans (hcell I).1
    have a2 : η ^ 2 * (4 / m * V I) = 4 * η ^ 2 * V I / m := by ring
    rw [a2, le_div_iff₀ hm, mul_comm]
    exact a1
  have hpt : ∀ x y Z : ℝ, 0 ≤ Z → y ^ 2 ≤ η ^ 2 * Z →
      (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + 2 * η * Z := by
    intro x y Z hZ hy
    have a1 : |y| ≤ η * Real.sqrt Z := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rwa [mul_pow, Real.sq_sqrt hZ]
    have a2 : x * y ≤ |x| * (η * Real.sqrt Z) := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have a3 : 2 * (|x| * Real.sqrt Z) ≤ x ^ 2 + Z := by
      have := sq_nonneg (|x| - Real.sqrt Z)
      rw [sub_sq, sq_abs, Real.sq_sqrt hZ] at this
      linarith
    have a4 : η * (2 * (|x| * Real.sqrt Z)) ≤ η * (x ^ 2 + Z) := mul_le_mul_of_nonneg_left a3 hη
    have a5 : η ^ 2 * Z ≤ η * Z := by
      refine mul_le_mul_of_nonneg_right ?_ hZ
      calc η ^ 2 = η * η := sq η
        _ ≤ η * 1 := by gcongr
        _ = η := mul_one η
    linarith
  have hout : transferForm_nbr G (G.cellMean c' f) ≤
      (1 + η) * transferForm_nbr G (G.cellMean c f) + 288 / m * η * ∑ I, V I := by
    have a1 := jform_adj_sum G hG V hV0
    calc transferForm_nbr G (G.cellMean c' f)
        ≤ ∑ I, ∑ I', ((1 + η) * (if G.Adj I I' then
            (G.cellMean c f I - G.cellMean c f I') ^ 2 else 0) +
              16 / m * η * (if G.Adj I I' then V I + V I' else 0)) := by
          unfold transferForm_nbr
          refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun I' _ => ?_
          split_ifs with hA
          · have a2 := hpt (G.cellMean c f I - G.cellMean c f I')
              (G.cellMean c' f I - G.cellMean c f I - (G.cellMean c' f I' - G.cellMean c f I'))
              (8 / m * (V I + V I')) (by have := hV0 I; have := hV0 I'; positivity) (by
                have b1 := hδ I
                have b2 := hδ I'
                have b3 := sq_nonneg ((G.cellMean c' f I - G.cellMean c f I) +
                  (G.cellMean c' f I' - G.cellMean c f I'))
                have b4 : η ^ 2 * (8 / m * (V I + V I')) =
                    2 * (η ^ 2 * (4 / m * V I)) + 2 * (η ^ 2 * (4 / m * V I')) := by ring
                rw [b4]
                linarith)
            refine le_trans (le_of_eq ?_) (a2.trans_eq ?_) <;> ring
          · simp
      _ = (1 + η) * transferForm_nbr G (G.cellMean c f) + 16 / m * η *
          ∑ I, ∑ I', (if G.Adj I I' then V I + V I' else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
      _ ≤ (1 + η) * transferForm_nbr G (G.cellMean c f) + 16 / m * η * (18 * ∑ I, V I) := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ I, V I := Finset.sum_nonneg fun I _ => hV0 I
  have e1 : ∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2 = ∑ I, V I := by
    rw [hsplit]
    exact Finset.sum_congr rfl fun I _ => (hV I).symm
  rw [jform_form_split, jform_form_split, e1]
  have a1 : 0 ≤ 288 / m * η * transferForm_nbr G (G.cellMean c f) := by positivity
  linarith

/-- The form of `𝓛` as a sum over pairs of sites. -/
private lemma jform_lap {d : RespData l} (hd : PairForm d) (f : Site l → ℝ) :
    lapForm d f = 1 / 2 * ∑ a, ∑ b, d.T0 a b * (f a - f b) ^ 2 := by
  have e1 : lapForm d f = (∑ a, d.mass a * f a ^ 2) - ∑ a, ∑ b, d.T0 a b * (f a * f b) := by
    unfold lapForm RespData.Lap
    rw [sub_mulVec, dotProduct_sub]
    refine congrArg₂ _ ?_ ?_
    · simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ a, ∑ b, d.T0 a b * f a ^ 2 = ∑ a, d.mass a * f a ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hd.2]
  have e3 : ∑ a, ∑ b, d.T0 a b * f b ^ 2 = ∑ a, d.mass a * f a ^ 2 := by
    rw [Finset.sum_comm, ← e2]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hd.1]
  have e4 : ∀ a b, d.T0 a b * (f a - f b) ^ 2 = d.T0 a b * f a ^ 2 + d.T0 a b * f b ^ 2 -
      2 * (d.T0 a b * (f a * f b)) := fun a b => by ring
  simp only [e4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2, e3]
  ring

/-- The change of the pair weights is bounded by the cell form of the first state. -/
private lemma jform_energy (m : ℕ) (hm : 5 ≤ m) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (b ε : ℝ) (d d' : RespData l) (cg : CellGrid l),
    JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 → ellOf d ≤ l →
    cg.Comparable κm κp (ellOf d) → ∀ f : Site l → ℝ,
      ∑ x, ∑ z, |‖d'.C x z‖ ^ 2 - ‖d.C x z‖ ^ 2| / d.m * (f x - f z) ^ 2 ≤
        C * ε * Real.exp (C * b) * cg.form d.mass f := by
  obtain ⟨C₁, h1, H1⟩ := jump_kernel
  obtain ⟨C₂, h2, H2⟩ := weight_energy m hm κm κp hκ hκp
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * C₂ * (1 + κp ^ 2) ^ 2 := ⟨_, rfl⟩
  have hK1 : C₁ ≤ K := by
    have a1 : 1 ≤ (1 + κp ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg κp])
    have a2 : 1 ≤ C₂ * (1 + κp ^ 2) ^ 2 := one_le_mul_of_one_le_of_one_le h2 a1
    rw [hK, mul_assoc]
    exact le_mul_of_one_le_right (by linarith) a2
  refine ⟨K + 4, by linarith, ?_⟩
  intro l _ b ε d d' cg hP hs hℓ hcg f
  have hb : 0 ≤ b := by linarith [hP.range.1]
  have hε := hP.range.2
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨hmass, hI⟩ := jform_cellMass hP hκ hℓ hcg
  have e1 : C₁ * ε * Real.exp (C₁ * b) ≤ (K + 4) * ε * Real.exp ((K + 4) * b) := by
    have : C₁ ≤ K + 4 := by linarith
    gcongr
  have g1 := H1 m l b ε d d' hP (e1.trans hs)
  have g2 := H2 l (ellOf d) _ d.mass cg hP.var.2 hℓ hmass hcg (fun I => (hI I).2) f
  have g4 := jform_form_nonneg cg (fun a => (hmass a).le) f
  have g0 : 0 ≤ C₁ * ε * Real.exp (C₁ * b) := by positivity
  have hX : 1 ≤ Real.exp (2 * b) := Real.one_le_exp (by linarith)
  calc _ ≤ ∑ x, ∑ z, C₁ * ε * Real.exp (C₁ * b) *
        (d.mass x * d.mass z * jumpW (ellOf d) m x z * (f x - f z) ^ 2) := by
        refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
        refine (mul_le_mul_of_nonneg_right (g1 x z) (sq_nonneg _)).trans (le_of_eq ?_)
        ring
    _ = C₁ * ε * Real.exp (C₁ * b) *
        ∑ x, ∑ z, d.mass x * d.mass z * jumpW (ellOf d) m x z * (f x - f z) ^ 2 := by
        simp only [mul_sum]
    _ ≤ C₁ * ε * Real.exp (C₁ * b) *
        (C₂ * (1 + κp ^ 2 * Real.exp (2 * b)) ^ 2 * cg.form d.mass f) :=
        mul_le_mul_of_nonneg_left g2 g0
    _ ≤ C₁ * ε * Real.exp (C₁ * b) *
        (C₂ * ((1 + κp ^ 2) * Real.exp (2 * b)) ^ 2 * cg.form d.mass f) := by
        have : 1 + κp ^ 2 * Real.exp (2 * b) ≤ (1 + κp ^ 2) * Real.exp (2 * b) := by linarith
        gcongr
    _ = K * ε * Real.exp (C₁ * b + 2 * b + 2 * b) * cg.form d.mass f := by
        rw [hK, Real.exp_add, Real.exp_add]
        ring
    _ ≤ _ := by
        have a1 : C₁ * b + 2 * b + 2 * b ≤ (K + 4) * b := by
          have := mul_le_mul_of_nonneg_right (show C₁ + 4 ≤ K + 4 by linarith) hb
          linarith
        have a2 : K ≤ K + 4 := by linarith
        gcongr

end FormHelpers

/-- The transfer of the form comparison, §35.4 [sub:compress-5]; the constant depends on `m` and on
the ratios of the sides of the partition to `ℓ`. -/
theorem jump_form (m : ℕ) (hm : 5 ≤ m) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (b ε bf Bf : ℝ) (d d' : RespData l)
    (cg : Spatial.CellGrid l),
    JumpPair m b ε d d' → PairForm d → PairForm d' → C * ε * Real.exp (C * b) ≤ 1 →
    ellOf d ≤ l → cg.Comparable κm κp (ellOf d) → 0 ≤ bf → Bf ≤ Real.exp b → bf ≤ Bf →
    FormBounds d cg bf Bf →
      FormBounds d' cg (bf - C * ε * Real.exp (C * b)) (Bf + C * ε * Real.exp (C * b)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := jform_energy m hm κm κp hκ hκp
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = min κm 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκd ▸ lt_min hκ one_pos
  have hκ1 : κ ≤ 1 := hκd ▸ min_le_right _ _
  obtain ⟨K, hKd⟩ : ∃ K, K = 6 + 3456 / κ ^ 2 := ⟨_, rfl⟩
  have hK6 : 6 ≤ K := by
    have : 0 ≤ 3456 / κ ^ 2 := by positivity
    linarith
  refine ⟨K + 2 * C₁ + 4, by linarith, ?_⟩
  intro l _ b ε bf Bf d d' cg hP hd hd' hs hℓl hG hbf hBf hbB hFB
  obtain ⟨hb1, hε⟩ := hP.range
  obtain ⟨hu, -, -, -, -, -⟩ := jform_state hP
  have hb : 0 ≤ b := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hX0 : 0 < X := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = K + 2 * C₁ + 4 := ⟨_, rfl⟩
  rw [← hC] at hs ⊢
  have hC0 : 0 ≤ C := by linarith
  have hX4 : X ^ 4 ≤ Real.exp (C * b) := by
    rw [hX, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hb)
  obtain ⟨E, hE⟩ : ∃ E, E = C₁ * ε * Real.exp (C₁ * b) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hE1 : E ≤ C₁ * ε * Real.exp (C * b) := by
    rw [hE]
    have : C₁ ≤ C := by linarith
    gcongr
  have htot : K * (ε * X ^ 4) + 2 * E ≤ C * ε * Real.exp (C * b) := by
    have h1 : K * (ε * X ^ 4) ≤ K * (ε * Real.exp (C * b)) := by gcongr
    have h2 : (K + 2 * C₁) * (ε * Real.exp (C * b)) ≤ C * (ε * Real.exp (C * b)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε (Real.exp_pos _).le)
    linear_combination h1 + 2 * hE1 + h2
  have hKX : 0 ≤ K * (ε * X ^ 4) := mul_nonneg (by linarith) (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = K * (ε * X ^ 3) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg (by linarith) (by positivity)
  have hθ4 : X * θ = K * (ε * X ^ 4) := by rw [hθ]; ring
  have hθX : θ ≤ K * (ε * X ^ 4) := by
    rw [← hθ4]
    exact le_mul_of_one_le_left hθ0 hX1
  have hθ1 : θ ≤ 1 := by linarith
  have hεX : 6 * (ε * X) ≤ 1 := by
    refine le_trans ?_ hθ1
    have h1 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    rw [hθ]
    exact mul_le_mul hK6 (mul_le_mul_of_nonneg_left h1 hε) (by positivity) (by linarith)
  have hE2 : E ≤ 1 := by linarith
  -- the change of the pair form
  have hpair := H₁ l b ε d d' cg hP (hE ▸ hE2) hℓl hG
  obtain ⟨hmass, hI⟩ := jform_cellMass hP hκ hℓl hG
  have hF0 : ∀ f, 0 ≤ cg.form d.mass f := jform_form_nonneg cg fun a => (hmass a).le
  have hT0 : ∀ a z, |d'.T0 a z - d.T0 a z| = |‖d'.C a z‖ ^ 2 - ‖d.C a z‖ ^ 2| / d.m := by
    intro a z
    unfold RespData.T0
    rw [hP.size_eq, ← sub_div, abs_div, abs_of_pos hu]
  have hlap : ∀ f, |lapForm d' f - lapForm d f| ≤ E * cg.form d.mass f := by
    intro f
    have h1 := hpair f
    rw [← hE] at h1
    have h2 : |∑ a, ∑ z, (d'.T0 a z - d.T0 a z) * (f a - f z) ^ 2| ≤
        ∑ x, ∑ z, |‖d'.C x z‖ ^ 2 - ‖d.C x z‖ ^ 2| / d.m * (f x - f z) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul, hT0, abs_of_nonneg (sq_nonneg (f a - f z))]
    have e : lapForm d' f - lapForm d f =
        1 / 2 * ∑ a, ∑ z, (d'.T0 a z - d.T0 a z) * (f a - f z) ^ 2 := by
      rw [jform_lap hd, jform_lap hd']
      simp only [sub_mul, sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h3 := h2.trans h1
    have h4 := abs_nonneg (∑ a, ∑ z, (d'.T0 a z - d.T0 a z) * (f a - f z) ^ 2)
    linarith
  have hlap0 : ∀ f, 0 ≤ lapForm d' f := fun f => by
    rw [jform_lap hd']
    refine mul_nonneg (by norm_num) (sum_nonneg fun a _ => sum_nonneg fun z _ =>
      mul_nonneg ?_ (sq_nonneg _))
    unfold RespData.T0
    rw [hP.size_eq]
    exact div_nonneg (sq_nonneg _) hu.le
  -- the change of the masses
  obtain ⟨-, hch⟩ := jform_change hP (by rw [← hX, mul_comm]; linarith)
  obtain ⟨η, hη⟩ : ∃ η, η = 3 * (ε * X) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη2 : 2 * η ≤ 1 := by rw [hη]; linarith
  have hh' : d'.h = d.h := by
    unfold RespData.h
    rw [hP.var_eq, hP.size_eq]
  have hm1 : ∀ a, |d'.mass a - d.mass a| ≤ η * d.mass a := fun a => by
    obtain ⟨t, ht, hyt⟩ := hch a
    rw [← hX, mul_comm] at ht
    have e : d'.mass a - d.mass a = d.mass a * (t * (2 + t)) := by
      unfold RespData.mass
      rw [hh', hyt]
      ring
    have ht1 : |t| ≤ 1 := by linarith
    have h2 : |t * (2 + t)| ≤ η := by
      have h3 : |2 + t| ≤ 3 := by
        have := abs_le.1 ht1
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul, hη]
      exact (mul_le_mul ht h3 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    rw [e, abs_mul, abs_of_pos (hmass a), mul_comm η]
    exact mul_le_mul_of_nonneg_left h2 (hmass a).le
  have hm2 : ∀ a, d.mass a ≤ 2 * d'.mass a := fun a => by
    have h1 := (abs_le.1 (hm1 a)).1
    have h2 : 2 * η * d.mass a ≤ 1 * d.mass a := mul_le_mul_of_nonneg_right hη2 (hmass a).le
    linarith
  have hc' : ∀ a, 0 < d'.mass a := fun a => by linarith [hmass a, hm2 a]
  have hm3 : ∀ a, |d.mass a - d'.mass a| ≤ 2 * η * d'.mass a := fun a => by
    rw [abs_sub_comm]
    refine (hm1 a).trans ?_
    calc η * d.mass a ≤ η * (2 * d'.mass a) := mul_le_mul_of_nonneg_left (hm2 a) hη0
      _ = _ := by ring
  have hm4 : ∀ a, d'.mass a ≤ 2 * d.mass a := fun a => by
    have h1 := (abs_le.1 (hm1 a)).2
    have h2 : 2 * η * d.mass a ≤ 1 * d.mass a := mul_le_mul_of_nonneg_right hη2 (hmass a).le
    linarith [hmass a]
  have hcell : ∀ I, κ ^ 2 / X ^ 2 ≤ cg.cellMass d.mass I := fun I => by
    refine le_trans (le_of_eq ?_) (hI I).1
    rw [hκd, hX, Real.exp_neg, ← Real.exp_natCast_mul, div_eq_mul_inv]
    norm_num
  have hcell' : ∀ I, κ ^ 2 / X ^ 2 / 2 ≤ cg.cellMass d'.mass I := fun I => by
    have h1 : cg.cellMass d.mass I ≤ 2 * cg.cellMass d'.mass I := by
      rw [Spatial.compact_cellMass_eq, Spatial.compact_cellMass_eq, mul_sum]
      exact sum_le_sum fun a _ => hm2 a
    linarith [hcell I]
  have hθb : (1 + 288 / (κ ^ 2 / X ^ 2 / 2)) * (2 * η) ≤ θ := by
    have h1 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    calc _ = 6 * (ε * X) + 3456 / κ ^ 2 * (ε * X ^ 3) := by
          rw [hη]
          field_simp
          ring
      _ ≤ 6 * (ε * X ^ 3) + 3456 / κ ^ 2 * (ε * X ^ 3) := by gcongr
      _ = _ := by rw [hθ, hKd]; ring
  have hθa : (1 + 288 / (κ ^ 2 / X ^ 2)) * η ≤ θ := by
    refine le_trans ?_ hθb
    have h1 : 288 / (κ ^ 2 / X ^ 2) ≤ 288 / (κ ^ 2 / X ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (half_le_self (by positivity))
    have h2 : η ≤ 2 * η := by linarith
    gcongr
  have hF1 : ∀ f, cg.form d'.mass f ≤ (1 + θ) * cg.form d.mass f := fun f =>
    (jform_mass_change cg hG hmass hη0 (by linarith) (by positivity) hm1 hm2 hcell f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hF0 f))
  have hF0' : ∀ f, 0 ≤ cg.form d'.mass f := jform_form_nonneg cg fun a => (hc' a).le
  have hF2 : ∀ f, cg.form d.mass f ≤ (1 + θ) * cg.form d'.mass f := fun f =>
    (jform_mass_change cg hG hc' (by linarith) hη2 (by positivity) hm3 hm4 hcell' f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hF0' f))
  -- the two bounds
  obtain ⟨T, hT⟩ : ∃ T, T = C * ε * Real.exp (C * b) := ⟨_, rfl⟩
  rw [← hT] at htot ⊢
  have hBf0 : 0 ≤ Bf := hbf.trans hbB
  have hBθ : Bf * θ ≤ K * (ε * X ^ 4) := by
    rw [← hθ4]
    exact mul_le_mul_of_nonneg_right (hX ▸ hBf) hθ0
  have hT0' : 0 ≤ T := by linarith
  intro f
  obtain ⟨h1, h2⟩ := hFB f
  have h3 := abs_le.1 (hlap f)
  have h5 := hF1 f
  have h6 := hF2 f
  have h7 := hF0 f
  have h8 := hF0' f
  have h9 := hlap0 f
  obtain ⟨F, hF⟩ : ∃ F, F = cg.form d.mass f := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = cg.form d'.mass f := ⟨_, rfl⟩
  rw [← hF] at h1 h2 h3 h5 h6 h7
  rw [← hF'] at h5 h6 h8 ⊢
  constructor
  · rcases le_or_gt bf T with hcase | hcase
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h8).trans h9
    have a1 : (bf - T) * F' ≤ (bf - T) * ((1 + θ) * F) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    have a2 : (bf - T) * (1 + θ) ≤ bf - E := by
      have a3 : bf * θ ≤ Bf * θ := mul_le_mul_of_nonneg_right hbB hθ0
      have a4 : 0 ≤ T * θ := mul_nonneg hT0' hθ0
      linear_combination a3 + a4 + hBθ + htot + hE0
    have a5 : (bf - T) * (1 + θ) * F ≤ (bf - E) * F := mul_le_mul_of_nonneg_right a2 h7
    linear_combination a1 + a5 + h1 + h3.1
  · have a1 : (Bf + E) * F ≤ (Bf + E) * ((1 + θ) * F') :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    have a2 : (Bf + E) * (1 + θ) ≤ Bf + T := by
      have a3 : E * θ ≤ E * 1 := mul_le_mul_of_nonneg_left hθ1 hE0
      linear_combination a3 + hBθ + htot
    have a4 : (Bf + E) * (1 + θ) * F' ≤ (Bf + T) * F' := mul_le_mul_of_nonneg_right a2 h8
    linear_combination a1 + a4 + h2 + h3.2

section NormHelpers

open Anderson2D.Spatial

/-! ### The weighted norms -/

/-- The weighted norms are nonnegative. -/
private lemma jform_w_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    0 ≤ wNorm p c x := by
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The fourth power of `‖u‖_{4,c}`. -/
private lemma jform_w4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- The fourth power of `‖x‖_{4/3,c}`. -/
private lemma jform_w43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ^ 4 = (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  have hS : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hS, ← Real.rpow_natCast]
  norm_num

/-- The change of the masses in the two weighted norms. -/
private lemma jform_w_change {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {r : ℝ}
    (hr : 1 ≤ r) (h : ∀ a, c a ≤ r * c' a) (u : Site l → ℂ) :
    wNorm 4 c' u ≤ r * wNorm 4 c u ∧ wNorm (4 / 3) c u ≤ r * wNorm (4 / 3) c' u := by
  have hr0 : 0 < r := by linarith
  have hr4 : r ≤ r ^ 4 := le_self_pow₀ hr (by norm_num)
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (mul_nonneg hr0.le (jform_w_nonneg 4 hc u)) ?_
    rw [mul_pow, jform_w4 hc, jform_w4 hc', Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : (c' a)⁻¹ ≤ r * (c a)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hc a), inv_mul_le_iff₀ (hc' a), mul_comm]
      exact h a
    have h2 := (inv_pos.2 (hc a)).le
    calc (c' a)⁻¹ * ‖u a‖ ^ 4 ≤ r * (c a)⁻¹ * ‖u a‖ ^ 4 := by gcongr
      _ ≤ r ^ 4 * (c a)⁻¹ * ‖u a‖ ^ 4 := by gcongr
      _ = _ := by ring
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (mul_nonneg hr0.le (jform_w_nonneg _ hc' u)) ?_
    rw [mul_pow, jform_w43 hc, jform_w43 hc']
    have h1 : ∑ a, c a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ) ≤
        r ^ (1 / 3 : ℝ) * ∑ a, c' a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc, ← Real.mul_rpow hr0.le (hc' a).le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hc a).le (h a) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num
    have h3 : ∀ w : Site l → ℝ, (∀ a, 0 < w a) →
        0 ≤ ∑ a, w a ^ (1 / 3 : ℝ) * ‖u a‖ ^ (4 / 3 : ℝ) := fun w hw =>
      Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hw a).le _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    refine (pow_le_pow_left₀ (h3 c hc) h1 3).trans ?_
    rw [mul_pow, h2]
    exact mul_le_mul_of_nonneg_right hr4 (pow_nonneg (h3 c' hc') 3)

/-- Hölder's inequality with the exponents `4, 4, 2`: a nonnegative kernel whose rows and columns
have second norms at most `A^{1/2}` maps the `4/3` norm to the fourth norm. -/
private lemma jform_holder {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {A : ℝ} {z : ι → ℝ}
    (hrow : ∀ a, ∑ b, K a b ^ 2 ≤ A) (hcol : ∀ b, ∑ a, K a b ^ 2 ≤ A) :
    ∑ a, (∑ b, K a b * z b ^ 3) ^ 4 ≤ A ^ 2 * (∑ b, z b ^ 4) ^ 3 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ b, z b ^ 4 := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact Finset.sum_nonneg fun b _ => by positivity
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hA : 0 ≤ A := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hrow i₀)
  have h1 : ∀ a, (∑ b, K a b * z b ^ 3) ^ 4 ≤ A * Z ^ 2 * ∑ b, K a b ^ 2 * z b ^ 4 := by
    intro a
    have a1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => K a b * z b) fun b => z b ^ 2
    have a2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => K a b) fun b => K a b * z b ^ 2
    have e1 : ∀ b, K a b * z b * z b ^ 2 = K a b * z b ^ 3 := fun b => by ring
    have e2 : ∀ b, (z b ^ 2) ^ 2 = z b ^ 4 := fun b => by ring
    have e3 : ∀ b, K a b * (K a b * z b ^ 2) = (K a b * z b) ^ 2 := fun b => by ring
    have e4 : ∀ b, (K a b * z b ^ 2) ^ 2 = K a b ^ 2 * z b ^ 4 := fun b => by ring
    simp only [e1, e2] at a1
    simp only [e3, e4] at a2
    rw [← hZ] at a1
    have a3 : 0 ≤ ∑ b, K a b ^ 2 * z b ^ 4 := Finset.sum_nonneg fun b _ => by positivity
    calc (∑ b, K a b * z b ^ 3) ^ 4 = ((∑ b, K a b * z b ^ 3) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ b, (K a b * z b) ^ 2) * Z) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) a1 2
      _ = (∑ b, (K a b * z b) ^ 2) ^ 2 * Z ^ 2 := by ring
      _ ≤ (A * ∑ b, K a b ^ 2 * z b ^ 4) * Z ^ 2 :=
          mul_le_mul_of_nonneg_right (a2.trans (mul_le_mul_of_nonneg_right (hrow a) a3))
            (sq_nonneg _)
      _ = _ := by ring
  rw [← hZ]
  calc ∑ a, (∑ b, K a b * z b ^ 3) ^ 4 ≤ ∑ a, A * Z ^ 2 * ∑ b, K a b ^ 2 * z b ^ 4 :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = A * Z ^ 2 * ∑ b, (∑ a, K a b ^ 2) * z b ^ 4 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ A * Z ^ 2 * ∑ b, A * z b ^ 4 := by
        have : ∀ b, 0 ≤ z b ^ 4 := fun b => by positivity
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_right (hcol b) (this b)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, ← hZ]; ring

/-- The bound from the `4/3` norm to the fourth norm with masses at least `m`. -/
private lemma jform_mixed {c : Site l → ℝ} {m A Q : ℝ} (hm : 0 < m) (hc : ∀ a, m ≤ c a)
    {K : Site l → Site l → ℝ} (hrow : ∀ a, ∑ b, K a b ^ 2 ≤ A) (hcol : ∀ b, ∑ a, K a b ^ 2 ≤ A)
    (hQ : 0 ≤ Q) (hAQ : A ≤ Q ^ 2 * m) {x y : Site l → ℂ} (hy : ∀ a, ‖y a‖ ≤ ∑ b, K a b * ‖x b‖) :
    wNorm 4 c y ≤ Q * wNorm (4 / 3) c x := by
  have hc0 : ∀ a, 0 < c a := fun a => hm.trans_le (hc a)
  have hA : 0 ≤ A := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hrow 0)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
    (mul_nonneg hQ (jform_w_nonneg _ hc0 x)) ?_
  rw [mul_pow, jform_w4 hc0, jform_w43 hc0]
  obtain ⟨z, hz⟩ : ∃ z : Site l → ℝ, ∀ b, z b = ‖x b‖ ^ (1 / 3 : ℝ) := ⟨_, fun _ => rfl⟩
  have hz3 : ∀ b, z b ^ 3 = ‖x b‖ := fun b => by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hz4 : ∀ b, z b ^ 4 = ‖x b‖ ^ (4 / 3 : ℝ) := fun b => by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ ∑ b, z b ^ 4 := Finset.sum_nonneg fun b _ => by positivity
  have h1 : m * (∑ b, z b ^ 4) ^ 3 ≤ T ^ 3 := by
    have a1 : m ^ (1 / 3 : ℝ) * ∑ b, z b ^ 4 ≤ T := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [hz4]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le (hc b) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have a2 : (m ^ (1 / 3 : ℝ)) ^ 3 = m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
      norm_num
    calc m * (∑ b, z b ^ 4) ^ 3 = (m ^ (1 / 3 : ℝ) * ∑ b, z b ^ 4) ^ 3 := by rw [mul_pow, a2]
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) a1 3
  have h2 := jform_holder (z := z) hrow hcol
  simp only [hz3] at h2
  rw [← hT]
  calc ∑ a, (c a)⁻¹ * ‖y a‖ ^ 4 ≤ ∑ a, m⁻¹ * (∑ b, K a b * ‖x b‖) ^ 4 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have a1 : (c a)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (hc a)
        have a2 := pow_le_pow_left₀ (norm_nonneg _) (hy a) 4
        have a3 : 0 < m⁻¹ := inv_pos.2 hm
        gcongr
    _ ≤ m⁻¹ * (A ^ 2 * (∑ b, z b ^ 4) ^ 3) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 hm).le
    _ ≤ m⁻¹ * ((Q ^ 2 * m) ^ 2 * (∑ b, z b ^ 4) ^ 3) := by gcongr
    _ = Q ^ 4 * (m * (∑ b, z b ^ 4) ^ 3) := by field_simp
    _ ≤ Q ^ 4 * T ^ 3 := by gcongr

/-- The weight `(1 + ρ)^k` lowers the order of `w_m` by `k`. -/
private lemma jform_weight (d : RespData l) {m k : ℕ} (hkm : k ≤ m) (x y : Site l) :
    (1 + d.rho x y) ^ k * jumpW (ellOf d) m x y = jumpW (ellOf d) (m - k) x y := by
  have e : d.rho x y = (torusDist x y : ℝ) / ellOf d := by
    unfold RespData.rho ellOf
    rw [jform_dist, div_div_eq_mul_div, div_one]
  have h0 : 1 + (torusDist x y : ℝ) / ellOf d ≠ 0 := by
    have : 0 ≤ (torusDist x y : ℝ) / ellOf d := by
      unfold ellOf
      positivity
    positivity
  unfold jumpW
  rw [e]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hkm
  rw [Nat.add_sub_cancel, pow_add]
  field_simp

/-- The change of the matrix `C`: `|C' − C| ≤ 3he^{4b}εw_m`. -/
private lemma jform_C {m : ℕ} {b ε : ℝ} {d d' : RespData l} (H : JumpPair m b ε d d')
    (hs : ε * Real.exp b ≤ 1 / 20) (y z : Site l) :
    ‖d'.C y z - d.C y z‖ ≤ 3 * d.h * Real.exp b ^ 4 * ε * jumpW (ellOf d) m y z := by
  obtain ⟨hb1, hε⟩ := H.range
  obtain ⟨hu, hh, -, -, hue, hy⟩ := jform_state H
  have hβ := H.var.1
  have hℓ0 : 0 < ellOf d := by linarith [H.var.2]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  rw [← hX] at hs ⊢
  have hε1 : ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hX1 hε
    linarith
  obtain ⟨-, hch⟩ := jform_change H (by rw [← hX, mul_comm]; linarith)
  obtain ⟨t, ht, hyt⟩ := hch y
  obtain ⟨s, hs', hys⟩ := hch z
  rw [← hX, mul_comm] at ht hs'
  have hyy : 0 ≤ d.y y := ((Real.exp_pos _).trans_le (hy y).1).le
  have hyz : 0 ≤ d.y z := ((Real.exp_pos _).trans_le (hy z).1).le
  obtain ⟨w, hw⟩ : ∃ w, w = jumpW (ellOf d) m y z := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ jform_w_pos hℓ0 m y z
  have htl := abs_le.1 (ht.trans hs)
  have hsl := abs_le.1 (hs'.trans hs)
  have htl' := abs_le.1 ht
  have hsl' := abs_le.1 hs'
  obtain ⟨p, hp⟩ : ∃ p, p = Real.sqrt (1 + t) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (1 + s) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hp2 : p ^ 2 = 1 + t := hp ▸ Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = 1 + s := hq ▸ Real.sq_sqrt (by linarith)
  have hr : |p * q - 1| ≤ ε * X := by
    have h1 : p * q ≤ 1 + ε * X := by linear_combination sq_nonneg (p - q) / 2 + hp2 / 2 +
      hq2 / 2 + htl'.2 / 2 + hsl'.2 / 2
    have h2 : 1 - ε * X ≤ p * q := by
      rcases le_total p q with h | h
      · have h3 : p * p ≤ p * q := mul_le_mul_of_nonneg_left h hp0
        linear_combination h3 + htl'.1 - hp2
      · have h3 : q * q ≤ p * q := mul_le_mul_of_nonneg_right h hq0
        linear_combination h3 + hsl'.1 - hq2
    rw [abs_le]
    constructor <;> linarith
  have e : d'.C y z - d.C y z = (d.β : ℂ) * (Real.sqrt (d.y y) : ℂ) * (Real.sqrt (d.y z) : ℂ) *
      (((p * q : ℝ) : ℂ) * d'.G y z - d.G y z) := by
    have e1 : Real.sqrt (d'.y y) = Real.sqrt (d.y y) * p := by rw [hyt, Real.sqrt_mul hyy, hp]
    have e2 : Real.sqrt (d'.y z) = Real.sqrt (d.y z) * q := by rw [hys, Real.sqrt_mul hyz, hq]
    unfold RespData.C
    rw [of_apply, of_apply, H.var_eq, e1, e2]
    push_cast
    ring
  have hG : ‖d.G y z‖ ≤ X * w := by rw [hX, hw]; exact H.weight y z
  have hΔ : ‖d'.G y z - d.G y z‖ ≤ ε * w := by rw [hw]; exact H.near y z
  have hG' : ‖d'.G y z‖ ≤ 2 * X * w := by
    have h1 := norm_le_norm_add_norm_sub' (d'.G y z) (d.G y z)
    have h2 : ε * w ≤ X * w := mul_le_mul_of_nonneg_right (by linarith) hw0.le
    linarith
  have hin : ‖((p * q : ℝ) : ℂ) * d'.G y z - d.G y z‖ ≤ 3 * X ^ 2 * ε * w := by
    have e1 : ((p * q : ℝ) : ℂ) * d'.G y z - d.G y z =
        (d'.G y z - d.G y z) + ((p * q - 1 : ℝ) : ℂ) * d'.G y z := by
      push_cast
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |p * q - 1| * ‖d'.G y z‖ ≤ ε * X * (2 * X * w) :=
      mul_le_mul hr hG' (norm_nonneg _) (by positivity)
    have h2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h3 : ε * w * 1 ≤ ε * w * X ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linear_combination hΔ + h1 + h3
  have hsq : Real.sqrt (d.y y) * Real.sqrt (d.y z) ≤ X := by
    have h1 : Real.sqrt (d.y y) ≤ Real.sqrt X := Real.sqrt_le_sqrt (hX ▸ (hy y).2)
    have h2 : Real.sqrt (d.y z) ≤ Real.sqrt X := Real.sqrt_le_sqrt (hX ▸ (hy z).2)
    refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.mul_self_sqrt hX0.le]
  have hβX : d.β ≤ d.h * X := by
    have h1 : d.β = d.h * d.m := by
      unfold RespData.h
      rw [div_mul_cancel₀ _ hu.ne']
    rw [h1, hX]
    exact mul_le_mul_of_nonneg_left hue hh.le
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hw, mul_assoc d.β]
  have h1 : d.β * (Real.sqrt (d.y y) * Real.sqrt (d.y z)) ≤ d.h * X * X :=
    mul_le_mul hβX hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hh.le hX0.le)
  exact (mul_le_mul h1 hin (norm_nonneg _)
    (mul_nonneg (mul_nonneg hh.le hX0.le) hX0.le)).trans (le_of_eq (by ring))

end NormHelpers

/-- The transfer of the high data (15.1) [eq:F35], §35.4 [sub:compress-5], for the orders `k` with
`2k + 20 ≤ m`: the moment `J_{2k}` and the weighted mixed norms from `4/3` to `4` on the cells. -/
theorem jump_high (m k : ℕ) (hm : 2 * k + 20 ≤ m) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (b ε Ck : ℝ) (d d' : RespData l)
    (cg : Spatial.CellGrid l),
    JumpPair m b ε d d' → C * ε * Real.exp (C * b) ≤ 1 → ellOf d ≤ l →
    cg.Comparable κm κp (ellOf d) → 0 ≤ Ck → Ck ≤ Real.exp b → EntranceHigh d k Ck cg →
      EntranceHigh d' k (Ck + C * ε * Real.exp (C * b)) cg := by
  obtain ⟨C₁, hC₁, H₁⟩ := wMass_one (m - k) (by omega)
  obtain ⟨C₂, hC₂, H₂⟩ := jump_moment m (2 * k) (by omega)
  refine ⟨C₂ + 5 * C₁ + 20, by linarith, ?_⟩
  intro l _ b ε Ck d d' cg hP hs hℓl _ hCk hCkb hEH
  obtain ⟨C, hC⟩ : ∃ C, C = C₂ + 5 * C₁ + 20 := ⟨_, rfl⟩
  rw [← hC] at hs ⊢
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨hb1, hε⟩ := hP.range
  obtain ⟨hu, hh, -, e1, -, hy⟩ := jform_state hP
  have hb : 0 ≤ b := by linarith
  have hℓ1 := hP.var.2
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hX0 : 0 < X := by linarith
  have hXn : ∀ n : ℕ, (n : ℝ) ≤ C → X ^ n ≤ Real.exp (C * b) := fun n hn => by
    rw [hX, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn hb)
  have hC₂C : C₂ * ε * Real.exp (C₂ * b) ≤ C * ε * Real.exp (C * b) := by
    have : C₂ ≤ C := by linarith
    gcongr
  have hεX : ε * X ≤ 1 / 20 := by
    have h1 : X ≤ Real.exp (C * b) := by
      have := hXn 1 (by push_cast; linarith)
      rwa [pow_one] at this
    have h2 : 20 * (ε * X) ≤ C * (ε * Real.exp (C * b)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h1 hε) (by positivity) hC0
    linear_combination h2 / 20 + hs / 20
  refine ⟨(H₂ l b ε d d' hP (hC₂C.trans hs)).trans (add_le_add hEH.1 hC₂C), ?_⟩
  obtain ⟨hh', hch⟩ := jform_change hP (by rw [← hX, mul_comm]; linarith)
  have hρ : d'.rho = d.rho := by
    funext x y
    unfold RespData.rho
    rw [hh']
  have hρS : ∀ (s : Finset (Site l)) (x : Site l), Probe.rhoSet d' s x = Probe.rhoSet d s x :=
    fun s x => by
      unfold Probe.rhoSet
      rw [hρ]
  have hlow : ∀ a, d.h / X ^ 2 ≤ d.mass a := fun a => by
    have h1 : 1 / X ≤ d.y a := by
      have := (hy a).1
      rwa [Real.exp_neg, ← hX, inv_eq_one_div] at this
    have h2 : d.h * (1 / X) ^ 2 ≤ d.h * d.y a ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hh.le
    unfold RespData.mass
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have hc : ∀ a, 0 < d.mass a := fun a => (by positivity : (0 : ℝ) < d.h / X ^ 2).trans_le (hlow a)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ε * X := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 / 20 := hθ ▸ hεX
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 + 4 * θ := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by linarith
  have hm1 : ∀ a, d.mass a ≤ r * d'.mass a := fun a => by
    obtain ⟨t, ht, hyt⟩ := hch a
    rw [← hX, mul_comm, ← hθ] at ht
    have h1 := (abs_le.1 ht).1
    have h2 : 1 ≤ r * (1 + t) ^ 2 := by
      have h3 : (1 - θ) ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : 1 ≤ r * (1 - θ) ^ 2 := by
        have e : r * (1 - θ) ^ 2 = 1 + θ * (2 - 7 * θ) + 4 * θ ^ 3 := by rw [hr]; ring
        have h5 : 0 ≤ θ * (2 - 7 * θ) := mul_nonneg hθ0 (by linarith)
        have h6 : 0 ≤ θ ^ 3 := pow_nonneg hθ0 3
        linarith
      exact h4.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    have e : d'.mass a = d.mass a * (1 + t) ^ 2 := by
      unfold RespData.mass
      rw [hh', hyt]
      ring
    rw [e]
    calc d.mass a = d.mass a * 1 := (mul_one _).symm
      _ ≤ d.mass a * (r * (1 + t) ^ 2) := mul_le_mul_of_nonneg_left h2 (hc a).le
      _ = _ := by ring
  have hr2 : r ≤ 2 := by linarith
  have hc' : ∀ a, 0 < d'.mass a := fun a => by
    have h1 := (hc a).trans_le (hm1 a)
    exact pos_of_mul_pos_right h1 (by linarith)
  have hmlo' : ∀ a, d.h / X ^ 2 / 2 ≤ d'.mass a := fun a => by
    have h1 := (hlow a).trans (hm1 a)
    have h2 := mul_le_mul_of_nonneg_right hr2 (hc' a).le
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * d.h * X ^ 4 * ε := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hmain : ∀ S S' : Matrix (Site l) (Site l) ℂ, (∀ a z, ‖S' a z - S a z‖ ≤
      B * jumpW (ellOf d) m a z) → ∀ (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l → ℂ),
      wNorm 4 d.mass (fun y => ((1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ k : ℝ) *
        (S *ᵥ Probe.restrictTo (Probe.cellSet cg I) x) y) ≤
          Ck * wNorm (4 / 3) d.mass (Probe.restrictTo (Probe.cellSet cg I) x) →
      wNorm 4 d'.mass (fun y => ((1 + Probe.rhoSet d' (Probe.cellSet cg I) y) ^ k : ℝ) *
        (S' *ᵥ Probe.restrictTo (Probe.cellSet cg I) x) y) ≤ (Ck + C * ε * Real.exp (C * b)) *
          wNorm (4 / 3) d'.mass (Probe.restrictTo (Probe.cellSet cg I) x) := by
    intro S S' hS I x hx
    obtain ⟨xI, hxI⟩ : ∃ xI, xI = Probe.restrictTo (Probe.cellSet cg I) x := ⟨_, rfl⟩
    have hx0 : ∀ z, z ∉ Probe.cellSet cg I → xI z = 0 := fun z hz => by
      rw [hxI, Probe.restrictTo, ite_eq_right hz]
    simp only [hρS]
    rw [← hxI] at hx ⊢
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, ∀ y,
        w y = (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ k := ⟨_, fun _ => rfl⟩
    simp only [← hw] at hx ⊢
    have hw0 : ∀ y, 0 ≤ Probe.rhoSet d (Probe.cellSet cg I) y := fun y => by
      unfold Probe.rhoSet
      split_ifs
      · refine le_inf' _ _ fun z _ => ?_
        unfold RespData.rho
        positivity
      · exact le_rfl
    have hℓ0 : 0 < ellOf d := by linarith
    obtain ⟨K, hK⟩ : ∃ K : Site l → Site l → ℝ, ∀ y z, K y z =
        B * jumpW (ellOf d) (m - k) y z := ⟨_, fun _ _ => rfl⟩
    have hK0 : ∀ y z, 0 ≤ K y z := fun y z => by
      rw [hK]; exact mul_nonneg hB0 (jform_w_pos hℓ0 _ _ _).le
    have hwK : ∀ y z, z ∈ Probe.cellSet cg I → w y * (B * jumpW (ellOf d) m y z) ≤ K y z := by
      intro y z hz
      have a1 : Probe.rhoSet d (Probe.cellSet cg I) y ≤ d.rho y z := by
        unfold Probe.rhoSet
        rw [dite_eq_left_of_eq_true (eq_true ⟨z, hz⟩)]
        exact inf'_le _ hz
      have a2 : w y ≤ (1 + d.rho y z) ^ k := by
        rw [hw]
        have := hw0 y
        exact pow_le_pow_left₀ (by linarith) (by linarith) k
      rw [hK, ← jform_weight d (show k ≤ m by omega)]
      refine le_trans (mul_le_mul_of_nonneg_right a2
        (mul_nonneg hB0 (jform_w_pos hℓ0 m y z).le)) (le_of_eq (by ring))
    obtain ⟨A, hA⟩ : ∃ A, A = B ^ 2 * (C₁ * ellOf d ^ 2) := ⟨_, rfl⟩
    have hrow : ∀ y, ∑ z, K y z ^ 2 ≤ A := fun y => by
      have h1 := H₁ l (ellOf d) hℓ1 y
      simp only [mul_one] at h1
      rw [hA]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [hK, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact pow_le_of_le_one (jform_w_pos hℓ0 _ _ _).le (jform_w_le hℓ0 _ _ _) two_ne_zero
    have hcol : ∀ z, ∑ y, K y z ^ 2 ≤ A := fun z => by
      refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (hrow z)
      rw [hK, hK, jform_w_comm]
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 5 * C₁ * (ε * X ^ 5) := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hAQ : A ≤ Q ^ 2 * (d.h / X ^ 2 / 2) := by
      have eA : A = 9 * C₁ * (d.h * X ^ 8 * ε ^ 2) := by
        rw [hA, hB]
        linear_combination (9 * C₁ * d.h * X ^ 8 * ε ^ 2) * e1
      have eQ : Q ^ 2 * (d.h / X ^ 2 / 2) = 25 * C₁ ^ 2 / 2 * (d.h * X ^ 8 * ε ^ 2) := by
        rw [hQ]
        field_simp
        ring
      have h1 : 9 * C₁ ≤ 25 * C₁ ^ 2 / 2 := by nlinarith only [hC₁]
      rw [eA, eQ]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hv : wNorm 4 d'.mass (fun y => (w y : ℂ) * ((S' - S) *ᵥ xI) y) ≤
        Q * wNorm (4 / 3) d'.mass xI := by
      refine jform_mixed (by positivity) hmlo' hrow hcol hQ0 hAQ fun y => ?_
      have hwy : 0 ≤ w y := by rw [hw]; have := hw0 y; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwy]
      calc w y * ‖((S' - S) *ᵥ xI) y‖ ≤ w y * ∑ z, ‖(S' - S) y z * xI z‖ := by
            gcongr
            exact norm_sum_le _ _
        _ = ∑ z, w y * (‖(S' - S) y z‖ * ‖xI z‖) := by
            rw [mul_sum]
            exact sum_congr rfl fun z _ => by rw [norm_mul]
        _ ≤ ∑ z, K y z * ‖xI z‖ := by
            refine sum_le_sum fun z _ => ?_
            by_cases hz : z ∈ Probe.cellSet cg I
            · rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right (le_trans ?_ (hwK y z hz)) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left (hS y z) hwy
            · rw [hx0 z hz, norm_zero, mul_zero, mul_zero, mul_zero]
    have hx1 := (jform_w_change hc hc' hr1 hm1 fun y => (w y : ℂ) * (S *ᵥ xI) y).1
    have hx2 := (jform_w_change hc hc' hr1 hm1 xI).2
    have hN0 := jform_w_nonneg (4 / 3) hc' xI
    have hsplit : (fun y => (w y : ℂ) * (S' *ᵥ xI) y) =
        fun y => (w y : ℂ) * (S *ᵥ xI) y + (w y : ℂ) * ((S' - S) *ᵥ xI) y := by
      funext y
      rw [sub_mulVec, Pi.sub_apply]
      ring
    have htot : r * (Ck * r) + Q ≤ Ck + C * ε * Real.exp (C * b) := by
      have h1 : r * r ≤ 1 + 9 * θ := by
        have h2 : θ * θ ≤ θ * (1 / 20) := mul_le_mul_of_nonneg_left hθ1 hθ0
        have e : r * r = 1 + 8 * θ + 16 * (θ * θ) := by rw [hr]; ring
        linarith
      have h3 : r * (Ck * r) ≤ Ck + 9 * (ε * X ^ 2) := by
        have h4 : Ck * (r * r) ≤ Ck * (1 + 9 * θ) := mul_le_mul_of_nonneg_left h1 hCk
        have h5 : Ck * θ ≤ X * θ := mul_le_mul_of_nonneg_right (hX ▸ hCkb) hθ0
        have e : X * θ = ε * X ^ 2 := by rw [hθ]; ring
        linear_combination h4 + 9 * h5 + 9 * e
      have h6 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
      have h7 : 9 * (ε * X ^ 2) ≤ 9 * (ε * X ^ 5) := by gcongr
      have h8 : (9 + 5 * C₁) * (ε * X ^ 5) ≤ C * ε * Real.exp (C * b) := by
        have h9 : X ^ 5 ≤ Real.exp (C * b) := hXn 5 (by push_cast; linarith)
        have h10 : 9 + 5 * C₁ ≤ C := by linarith
        rw [mul_assoc C]
        gcongr
      rw [hQ]
      linear_combination h3 + h7 + h8
    rw [hsplit]
    calc _ ≤ wNorm 4 d'.mass (fun y => (w y : ℂ) * (S *ᵥ xI) y) +
          wNorm 4 d'.mass (fun y => (w y : ℂ) * ((S' - S) *ᵥ xI) y) :=
          Probe.detect_wNorm_add 4 (by norm_num) d'.mass hc' _ _
      _ ≤ r * (Ck * (r * wNorm (4 / 3) d'.mass xI)) + Q * wNorm (4 / 3) d'.mass xI := by
          refine add_le_add (hx1.trans ?_) hv
          refine mul_le_mul_of_nonneg_left (hx.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left hx2 hCk
      _ = (r * (Ck * r) + Q) * wNorm (4 / 3) d'.mass xI := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htot hN0
  have hCd : ∀ a z, ‖d'.C a z - d.C a z‖ ≤ B * jumpW (ellOf d) m a z := fun a z => by
    rw [hB, hX]
    exact jform_C hP (hX ▸ hεX) a z
  intro S hS I x
  rcases hS with rfl | hS
  · exact hmain d.C d'.C hCd I x (hEH.2 _ (Or.inl rfl) I x)
  · rw [Set.mem_singleton_iff.1 hS]
    refine hmain d.Cᴴ d'.Cᴴ (fun a z => ?_) I x (hEH.2 _ (Or.inr rfl) I x)
    rw [conjTranspose_apply, conjTranspose_apply, ← star_sub, norm_star, jform_w_comm]
    exact hCd z a

end AndersonEdge
