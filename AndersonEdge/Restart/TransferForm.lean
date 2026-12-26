module

public import Anderson2D.Spatial.Compact
public import AndersonEdge.Restart.Transfer

/-!
# The state after the marks: the form comparison and the high data

§22.3 [sub:restart-5]: the transfer of the two-sided form comparison and of the high data (15.1)
[eq:F35] between two close states, and the base matrix with a real diagonal.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The kernel `T₀` is symmetric and its row sums are the masses, as for every positive root of a
real symmetric matrix; so the form of `𝓛` is a sum over pairs of sites. -/
def PairForm (d : RespData l) : Prop :=
  (∀ a b, d.T0 a b = d.T0 b a) ∧ ∀ a, ∑ b, d.T0 a b = d.mass a

/-! ### The torus distance -/

/-- The cyclic distance of `t` and `t + v` is the least number of unit steps. -/
private lemma tform_cyc (t v : ZMod l) :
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
private lemma tform_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

omit [NeZero l] in
/-- The torus distance is invariant under translations. -/
private lemma tform_dist_shift (x v : Site l) : torusDist x (x + v) = torusDist 0 (0 + v) := by
  simp only [torusDist, cyclicDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    sub_add_cancel_left, add_sub_cancel_left]

/-- Consecutive points of the circle have distance one. -/
private lemma tform_cyc_succ (hl : 2 ≤ l) (t : ZMod l) : cyclicDist t (t + 1) = 1 := by
  have : Fact (1 < l) := ⟨by omega⟩
  have h1 : (t + 1 - t).val = 1 := by rw [add_sub_cancel_left]; exact ZMod.val_one l
  have h2 : (t - (t + 1)).val = l - 1 := by
    have e : t - (t + 1) = -1 := by ring
    rw [e, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  unfold cyclicDist
  rw [h1, h2]
  omega

/-! ### Translations of a function of the cells -/

/-- A step of at most the least side of the arcs stays in an arc or enters the next one. -/
private lemma tform_arc_step {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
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

/-- The two unit vectors of the lattice. -/
def transferForm_unit (i : Bool) : Site l := if i then (1, 0) else (0, 1)

/-- A step along an axis of at most the least side of the cells stays in a cell or enters a
neighbour. -/
private lemma tform_cell_step (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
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
    rcases tform_arc_step hG.1 a.1 hw with h | ⟨s, h1, h2⟩
    · have h' : G.cell ((a.1 + w, a.2) : Site l) = G.cell a := Prod.ext h rfl
      exact absurd h' hne
    · refine ⟨(s, a.2), (s + 1, a.2), Prod.ext h1 rfl, Prod.ext h2 rfl, ?_⟩
      have h3 := tform_cyc_succ hl s
      have h4 : cyclicDist a.2 a.2 = 0 := by simp [cyclicDist]
      have h5 : torusDist ((s, a.2) : Site l) (s + 1, a.2) = 1 := by simp [torusDist, h3, h4]
      exact h5
  | false =>
    have e : a + w • (transferForm_unit false : Site l) = (a.1, a.2 + w) := by
      simp [transferForm_unit, Prod.ext_iff]
    rw [e] at hne ⊢
    rcases tform_arc_step hG.2 a.2 hw with h | ⟨s, h1, h2⟩
    · have h' : G.cell ((a.1, a.2 + w) : Site l) = G.cell a := Prod.ext rfl h
      exact absurd h' hne
    · refine ⟨(a.1, s), (a.1, s + 1), Prod.ext rfl h1, Prod.ext rfl h2, ?_⟩
      have h3 := tform_cyc_succ hl s
      have h4 : cyclicDist a.1 a.1 = 0 := by simp [cyclicDist]
      have h5 : torusDist ((a.1, s) : Site l) (a.1, s + 1) = 1 := by simp [torusDist, h3, h4]
      exact h5

/-- A cell has at most `(κ₊ℓ)²` sites. -/
private lemma tform_cell_card (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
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
private lemma tform_sum_cell (G : CellGrid l) (φ : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∑ a : Site l, φ (G.cell a) =
      ∑ I, ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) * φ I := by
  rw [compact_sum_cells G]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]

open scoped Classical in
/-- The neighbour part of the cell form. -/
def transferForm_nbr (G : CellGrid l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) : ℝ :=
  ∑ I, ∑ I', if G.Adj I I' then (g I - g I') ^ 2 else 0

omit [NeZero l] in
/-- The neighbour part is nonnegative. -/
private lemma tform_nbr_nonneg (G : CellGrid l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) :
    0 ≤ transferForm_nbr G g := by
  classical
  unfold transferForm_nbr
  exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => by split_ifs <;> positivity

/-- One step along an axis: the squared differences sum to at most `(κ₊ℓ)²` times the neighbour
part. -/
private lemma tform_shift_one (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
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
        rcases tform_cell_step G hG hl i a hw with h | h
        · rw [h, sub_self, sq, mul_zero]
          exact hφ0 _
        · rw [hφ]
          refine le_trans ?_ (Finset.single_le_sum (fun I' _ => h0 (G.cell a) I')
            (Finset.mem_univ (G.cell (a + w • transferForm_unit i))))
          rw [ite_eq_left h, sub_sq_comm]
    _ = ∑ I, ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) * φ I :=
        tform_sum_cell G φ
    _ ≤ ∑ I, (κp * ℓ) ^ 2 * φ I := Finset.sum_le_sum fun I _ =>
        mul_le_mul_of_nonneg_right (tform_cell_card G hG I) (hφ0 I)
    _ = (κp * ℓ) ^ 2 * transferForm_nbr G g := by rw [← Finset.mul_sum, hφ, transferForm_nbr]

/-- Telescoping over `K` steps: the squared differences grow at most by `K²`. -/
private lemma tform_tele {F : Site l → ℝ} {e : Site l} {σ : ℕ} {M : ℝ}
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
private lemma tform_signed {F : Site l → ℝ} {v e : Site l} {n : ℕ} {B : ℝ}
    (hv : v = n • e ∨ v = -(n • e)) (h : ∑ a, (F (a + n • e) - F a) ^ 2 ≤ B) :
    ∑ a, (F (a + v) - F a) ^ 2 ≤ B := by
  rcases hv with rfl | rfl
  · exact h
  · refine le_trans (le_of_eq ?_) h
    refine Fintype.sum_equiv (Equiv.addRight (-(n • e))) _ _ fun a => ?_
    rw [Equiv.coe_addRight, neg_add_cancel_right, sub_sq_comm]

/-- The squared differences of a function of the cells over the translation by `v` sum to at most
`4(1 + |v|/(κ₋ℓ))²(κ₊ℓ)²` times the neighbour part. -/
private lemma tform_shift (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκ : 0 < κm) (hℓ : 0 < ℓ) (hl : 2 ≤ l) (g : Fin G.k₁ × Fin G.k₂ → ℝ) (v : Site l) :
    ∑ a, (g (G.cell (a + v)) - g (G.cell a)) ^ 2 ≤
      4 * (1 + torusDist 0 (0 + v) / (κm * ℓ)) ^ 2 * ((κp * ℓ) ^ 2 * transferForm_nbr G g) := by
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℝ, F = fun a => g (G.cell a) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (κp * ℓ) ^ 2 * transferForm_nbr G g := ⟨_, rfl⟩
  have hκℓ : 0 < κm * ℓ := mul_pos hκ hℓ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⌈κm * ℓ⌉₊ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Nat.ceil_pos.2 hκℓ
  have hσℓ : κm * ℓ ≤ σ := hσ ▸ Nat.le_ceil _
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (sq_nonneg _) (tform_nbr_nonneg G g)
  obtain ⟨D, hD⟩ : ∃ D, D = torusDist 0 (0 + v) := ⟨_, rfl⟩
  have hone : ∀ i : Bool, ∀ w ≤ σ, ∑ a, (F (a + w • transferForm_unit i) - F a) ^ 2 ≤ M := by
    intro i w hw
    rw [hF, hM]
    exact tform_shift_one G hG hl g i (hσ ▸ hw)
  have hK : ((D / σ : ℕ) : ℝ) + 1 ≤ 1 + D / (κm * ℓ) := by
    have h1 : ((D / σ : ℕ) : ℝ) ≤ (D : ℝ) / σ := Nat.cast_div_le
    have h2 : (D : ℝ) / σ ≤ D / (κm * ℓ) := by gcongr
    linarith
  have hax : ∀ i : Bool, ∀ n ≤ D, ∑ a, (F (a + n • transferForm_unit i) - F a) ^ 2 ≤
      (1 + D / (κm * ℓ)) ^ 2 * M := by
    intro i n hn
    refine (tform_tele (hone i) (D / σ) n (hn.trans ?_)).trans (by gcongr)
    have := Nat.lt_div_mul_add (a := D) hσ0
    rw [add_mul, one_mul]
    omega
  have h1 : ∑ a, (F (a + (v.1, 0)) - F a) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine tform_signed (e := transferForm_unit true) (n := cyclicDist 0 (0 + v.1)) ?_
      (hax true _ ?_)
    · simpa [transferForm_unit, Prod.ext_iff] using tform_cyc 0 v.1
    · rw [hD]
      exact le_max_left _ _
  have h2 : ∑ a, (F (a + (0, v.2)) - F a) ^ 2 ≤ (1 + D / (κm * ℓ)) ^ 2 * M := by
    refine tform_signed (e := transferForm_unit false) (n := cyclicDist 0 (0 + v.2)) ?_
      (hax false _ ?_)
    · simpa [transferForm_unit, Prod.ext_iff] using tform_cyc 0 v.2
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

/-! ### Exponential weights -/

/-- The scaled sums of half the exponential of (22.7) [eq:G40] over rows and columns are at most
`Ce^{2b}`. -/
private lemma tform_expsum : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (h b : ℝ), 0 < h → h ≤ 1 →
    2 ≤ h * l → 0 ≤ b → ∀ x : Site l,
      (∑ y, Real.exp (-(Real.exp (-b) * (h * torusDist x y) / 2))) ≤
        C * Real.exp b ^ 2 / h ^ 2 := by
  obtain ⟨C, hC, H⟩ := unitMass_sum
  refine ⟨C, hC, fun l _ h b hh hh1 hl hb x => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Site l) (Site l) ℂ, ∀ x y,
      K x y = ((Real.exp b * Real.exp (-(Real.exp (-b) * (h * torusDist x y))) : ℝ) : ℂ) :=
    ⟨fun x y => _, fun _ _ => rfl⟩
  have hKn : ∀ x y, ‖K x y‖ = Real.exp b * Real.exp (-(Real.exp (-b) * (h * torusDist x y))) :=
    fun x y => by rw [hK, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hU : UnitMass h (fun _ : Site l => ((h ^ 2 : ℝ) : ℂ)) 1 := by
    intro x m _ _ hm
    have h1 : ((Packet.latBox x m m).card : ℝ) ≤ m * m := by
      have h2 : (Packet.latBox x m m).card ≤ (Finset.range m ×ˢ Finset.range m).card := by
        unfold Packet.latBox
        exact Finset.card_image_le
      rw [Finset.card_product, Finset.card_range] at h2
      exact_mod_cast h2
    rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ((Packet.latBox x m m).card : ℝ) * h ^ 2 ≤ m * m * h ^ 2 := by gcongr
      _ = (h * m) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) hm
  have h1 := (H l h b 1 K _ hh hh1 hl hb (fun x y => (hKn x y).le) hU x).1
  have e1 : ∀ y, ‖K x y‖ * ‖((h ^ 2 : ℝ) : ℂ)‖ *
      Real.exp (Real.exp (-b) * (h * torusDist x y) / 2) = Real.exp b * h ^ 2 *
        Real.exp (-(Real.exp (-b) * (h * torusDist x y) / 2)) := fun y => by
    obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist x y) := ⟨_, rfl⟩
    have e2 : Real.exp (-(t / 2)) = Real.exp (-t) * Real.exp (t / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hKn, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← ht, e2]
    ring
  have e3 : Real.exp (3 * b) = Real.exp b * Real.exp b ^ 2 := by
    rw [← pow_succ', ← Real.exp_natCast_mul]; norm_num
  simp only [e1] at h1
  rw [← Finset.mul_sum, e3] at h1
  have hX := Real.exp_pos b
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h1.trans_eq ?_)) hX
  · ring
  · ring

/-- `(1 + t)²e^{−2t} ≤ 2e^{−t/2}` for `t ≥ 0`. -/
private lemma tform_poly {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 * Real.exp (-t) ^ 2 ≤ 2 * Real.exp (-(t / 2)) := by
  have h1 : 1 + t ≤ 4 / 3 * Real.exp (3 * t / 4) := by
    linarith [Real.add_one_le_exp (3 * t / 4)]
  calc (1 + t) ^ 2 * Real.exp (-t) ^ 2
      ≤ (4 / 3 * Real.exp (3 * t / 4)) ^ 2 * Real.exp (-t) ^ 2 := by gcongr
    _ = 16 / 9 * Real.exp (-(t / 2)) := by
        rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        congr 1
        · norm_num
        · congr 1
          push_cast
          ring
    _ ≤ _ := by
        have := Real.exp_pos (-(t / 2))
        linarith

/-- The cell form splits into the part within the cells and the neighbour part. -/
private lemma tform_form_eq (G : CellGrid l) (c f : Site l → ℝ) :
    G.form c f = (∑ a, c a * (f a - G.cellMean c f (G.cell a)) ^ 2) +
      transferForm_nbr G (G.cellMean c f) := by
  unfold CellGrid.form transferForm_nbr
  rfl

/-- A pair form with weights at most `Λe^{−2r/X}` is bounded by the cell form: the part within the
cells by the row sums, and the part between the cells by the translations. -/
private lemma tform_pairs (G : CellGrid l) {κm κp ℓ h b S Λ m : ℝ} {c : Site l → ℝ}
    {W : Site l → Site l → ℝ} (hG : G.Comparable κm κp ℓ) (hκ : 0 < κm) (hκ1 : κm ≤ 1)
    (hℓ : 0 < ℓ) (hhℓ : 1 ≤ h * ℓ) (hl : 2 ≤ l) (hh : 0 < h) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ)
    (hm : 0 < m) (hc : ∀ a, m ≤ c a)
    (hS : ∀ x : Site l, (∑ y, Real.exp (-(Real.exp (-b) * (h * torusDist x y) / 2))) ≤ S)
    (hW : ∀ x y, W x y ≤ Λ * Real.exp (-(Real.exp (-b) * (h * torusDist x y))) ^ 2)
    (f : Site l → ℝ) :
    ∑ x, ∑ y, W x y * (f x - f y) ^ 2 ≤
      3 * Λ * S * (2 / m + 8 * Real.exp b ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2) * G.form c f := by
  obtain ⟨g, hg⟩ : ∃ g, g = G.cellMean c f := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Site l → Site l → ℝ,
      ∀ x y, E x y = Real.exp (-(Real.exp (-b) * (h * torusDist x y))) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hX0 : 0 < X := by linarith
  have hXi : Real.exp (-b) = X⁻¹ := by rw [Real.exp_neg, hX]
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hS 0)
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ a, (f a - g (G.cell a)) ^ 2 := ⟨_, rfl⟩
  have hN0 := tform_nbr_nonneg G g
  have hEcomm : ∀ x y, E x y = E y x := fun x y => by rw [hE, hE, tform_dist_comm]
  -- the rows
  have hE2 : ∀ x y, E x y ^ 2 ≤ Real.exp (-(Real.exp (-b) * (h * torusDist x y) / 2)) := by
    intro x y
    rw [hE, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ Real.exp (-b) * (h * torusDist x y) := by positivity
    push_cast
    linarith
  have hrow : ∀ x, ∑ y, E x y ^ 2 ≤ S := fun x =>
    (Finset.sum_le_sum fun y _ => hE2 x y).trans (hS x)
  have h1 : ∑ x, ∑ y, E x y ^ 2 * (f x - g (G.cell x)) ^ 2 ≤ S * V := by
    rw [hV, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)
  have h2 : ∑ x, ∑ y, E x y ^ 2 * (g (G.cell y) - f y) ^ 2 ≤ S * V := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hEcomm, sub_sq_comm]
  -- the translations
  have h3 : ∑ x, ∑ y, E x y ^ 2 * (g (G.cell x) - g (G.cell y)) ^ 2 ≤
      8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * S * transferForm_nbr G g := by
    have e1 : ∑ x, ∑ y, E x y ^ 2 * (g (G.cell x) - g (G.cell y)) ^ 2 =
        ∑ v, E 0 (0 + v) ^ 2 * ∑ x, (g (G.cell (x + v)) - g (G.cell x)) ^ 2 := by
      simp only [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) Finset.sum_comm
      refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v => ?_).symm
      simp only [Equiv.coe_addLeft]
      rw [sub_sq_comm, hE, hE, tform_dist_shift x v]
    rw [e1]
    calc ∑ v, E 0 (0 + v) ^ 2 * ∑ x, (g (G.cell (x + v)) - g (G.cell x)) ^ 2
        ≤ ∑ v : Site l, 8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * transferForm_nbr G g *
          Real.exp (-(Real.exp (-b) * (h * torusDist 0 v) / 2)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h4 := tform_shift G hG hκ hℓ hl g v
          obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist 0 (0 + v)) := ⟨_, rfl⟩
          have ht0 : 0 ≤ t := by rw [ht]; positivity
          have h5 : 1 + torusDist 0 (0 + v) / (κm * ℓ) ≤ X / κm * (1 + t) := by
            have a1 : (torusDist 0 (0 + v) : ℝ) / (κm * ℓ) ≤ X * t / κm := by
              have e : X * t = h * torusDist 0 (0 + v) := by
                rw [ht, hXi]; field_simp
              rw [e, div_le_div_iff₀ (mul_pos hκ hℓ) hκ]
              have a2 : (torusDist 0 (0 + v) : ℝ) * 1 ≤ torusDist 0 (0 + v) * (h * ℓ) := by gcongr
              calc (torusDist 0 (0 + v) : ℝ) * κm = torusDist 0 (0 + v) * 1 * κm := by ring
                _ ≤ torusDist 0 (0 + v) * (h * ℓ) * κm := by gcongr
                _ = _ := by ring
            have a3 : 1 ≤ X / κm := (one_le_div hκ).2 (hκ1.trans hX1)
            calc _ ≤ X / κm + X * t / κm := add_le_add a3 a1
              _ = _ := by ring
          rw [hE, ← ht]
          have e2 : Real.exp (-(Real.exp (-b) * (h * torusDist 0 v) / 2)) =
              Real.exp (-(t / 2)) := by rw [ht, zero_add]
          rw [e2]
          calc Real.exp (-t) ^ 2 * ∑ x, (g (G.cell (x + v)) - g (G.cell x)) ^ 2
              ≤ Real.exp (-t) ^ 2 * (4 * (X / κm * (1 + t)) ^ 2 *
                ((κp * ℓ) ^ 2 * transferForm_nbr G g)) := by
                refine mul_le_mul_of_nonneg_left (h4.trans ?_) (sq_nonneg _)
                gcongr
            _ = 4 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * transferForm_nbr G g *
                ((1 + t) ^ 2 * Real.exp (-t) ^ 2) := by
                field_simp
            _ ≤ 4 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * transferForm_nbr G g *
                (2 * Real.exp (-(t / 2))) :=
                mul_le_mul_of_nonneg_left (tform_poly ht0) (by positivity)
            _ = _ := by ring
      _ ≤ 8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * transferForm_nbr G g * S := by
          rw [← Finset.mul_sum]
          have := hS 0
          gcongr
      _ = _ := by ring
  -- the part within the cells
  have hVc : V ≤ 1 / m * ∑ a, c a * (f a - g (G.cell a)) ^ 2 := by
    rw [hV, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h4 : 1 ≤ 1 / m * c a := by rw [one_div_mul_eq_div]; exact (one_le_div hm).2 (hc a)
    calc (f a - g (G.cell a)) ^ 2 = 1 * (f a - g (G.cell a)) ^ 2 := (one_mul _).symm
      _ ≤ 1 / m * c a * (f a - g (G.cell a)) ^ 2 := by gcongr
      _ = _ := by ring
  have hV0 : 0 ≤ ∑ a, c a * (f a - g (G.cell a)) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hm.le.trans (hc a)) (sq_nonneg _)
  rw [tform_form_eq, ← hg, ← hX]
  calc ∑ x, ∑ y, W x y * (f x - f y) ^ 2
      ≤ ∑ x, ∑ y, 3 * Λ * (E x y ^ 2 * (f x - g (G.cell x)) ^ 2 +
        E x y ^ 2 * (g (G.cell x) - g (G.cell y)) ^ 2 + E x y ^ 2 * (g (G.cell y) - f y) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        obtain ⟨p, hp⟩ : ∃ p, p = f x - g (G.cell x) := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, q = g (G.cell x) - g (G.cell y) := ⟨_, rfl⟩
        obtain ⟨r, hr⟩ : ∃ r, r = g (G.cell y) - f y := ⟨_, rfl⟩
        have e : f x - f y = p + q + r := by rw [hp, hq, hr]; ring
        have h4 : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
          linarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
        have h5 := hW x y
        rw [← hE] at h5
        rw [e, ← hp, ← hq, ← hr]
        calc W x y * (p + q + r) ^ 2 ≤ Λ * E x y ^ 2 * (p + q + r) ^ 2 := by gcongr
          _ ≤ Λ * E x y ^ 2 * (3 * (p ^ 2 + q ^ 2 + r ^ 2)) := by gcongr
          _ = _ := by ring
    _ = 3 * Λ * ((∑ x, ∑ y, E x y ^ 2 * (f x - g (G.cell x)) ^ 2) +
        (∑ x, ∑ y, E x y ^ 2 * (g (G.cell x) - g (G.cell y)) ^ 2) +
        ∑ x, ∑ y, E x y ^ 2 * (g (G.cell y) - f y) ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 3 * Λ * (S * V + 8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * S * transferForm_nbr G g + S * V) := by
        gcongr
    _ ≤ 3 * Λ * (S * (1 / m * ∑ a, c a * (f a - g (G.cell a)) ^ 2) +
        8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * S * transferForm_nbr G g +
        S * (1 / m * ∑ a, c a * (f a - g (G.cell a)) ^ 2)) := by gcongr
    _ ≤ _ := by
        have a1 : 0 ≤ 3 * Λ * S * (2 / m) * transferForm_nbr G g := by positivity
        have a2 : 0 ≤ 3 * Λ * S * (8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2) *
            ∑ a, c a * (f a - g (G.cell a)) ^ 2 := by positivity
        have e : 3 * Λ * S * (2 / m + 8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2) *
            ((∑ a, c a * (f a - g (G.cell a)) ^ 2) + transferForm_nbr G g) =
            3 * Λ * (S * (1 / m * ∑ a, c a * (f a - g (G.cell a)) ^ 2) +
              8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2 * S * transferForm_nbr G g +
              S * (1 / m * ∑ a, c a * (f a - g (G.cell a)) ^ 2)) +
            (3 * Λ * S * (2 / m) * transferForm_nbr G g +
              3 * Λ * S * (8 * X ^ 2 * (κp * ℓ) ^ 2 / κm ^ 2) *
              ∑ a, c a * (f a - g (G.cell a)) ^ 2) := by ring
        rw [e]
        linarith

/-! ### The change of the masses in the cell form -/

/-- An arc touches at most three arcs of its partition, itself included. -/
private lemma tform_arc_touch {k : ℕ} {cz : ZMod l → Fin k} {κm κp ℓ : ℝ}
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
    have hv := tform_cyc x v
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
private lemma tform_adj_sum (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (φ : Fin G.k₁ × Fin G.k₂ → ℝ) (hφ : ∀ I, 0 ≤ φ I) :
    ∑ I, ∑ I', (if G.Adj I I' then φ I + φ I' else 0) ≤ 18 * ∑ I, φ I := by
  have hsymm : ∀ I I', G.Adj I I' ↔ G.Adj I' I := by
    have h1 : ∀ I I', G.Adj I I' → G.Adj I' I := by
      rintro I I' ⟨hne, a, b, ha, hb, hd⟩
      exact ⟨hne.symm, b, a, hb, ha, (tform_dist_comm b a).trans hd⟩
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
    exact Nat.mul_le_mul (tform_arc_touch hG.1 I.1) (tform_arc_touch hG.2 I.2)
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
private lemma tform_cell_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c c' f : ι → ℝ)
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
private lemma tform_mass_change (G : CellGrid l) {κm κp ℓ η m : ℝ} {c c' : Site l → ℝ}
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
    refine tform_cell_mean _ ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ c c' f hc h1 h2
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
  have hN0 := tform_nbr_nonneg G (G.cellMean c f)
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
    have a1 := tform_adj_sum G hG V hV0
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
  rw [tform_form_eq, tform_form_eq, e1]
  have a1 : 0 ≤ 288 / m * η * transferForm_nbr G (G.cellMean c f) := by positivity
  linarith

/-! ### The pair form -/

/-- A state in the domain of a real symmetric base matrix has the pair form. -/
theorem pairForm_state {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ) :
    PairForm (stateData' H0 E γ p) := by
  obtain ⟨ν, q, hν⟩ := hp
  have hf := (rootField_eq' hH hν hγ).2
  have hHs : RealSym (respHam' H0 p.1) := by
    refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · rw [h, diagonal_apply_eq, Complex.ofReal_im]
    · rw [diagonal_apply_ne _ h, Complex.zero_im]
  have hG : (stateData' H0 E γ p).G =
      (fieldPencil (respHam' H0 p.1) E (Grid.remVar γ p.2) (stateData' H0 E γ p).ν)⁻¹ := rfl
  have hνd : (stateData' H0 E γ p).ν = ν := hf
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.2 hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hC, -, -, -, -, hrow, hmass, -⟩ := resp_markov hHs.1 hHs.2 (stateData' H0 E γ p) hm hβ
    (by rw [hνd]; exact hν.1) hG ⟨hν.2.1, hν.2.2.1⟩ (by rw [hG, hνd]; exact hν.2.2.2)
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ p := ⟨_, rfl⟩
  rw [← hd] at hm hC hrow hmass ⊢
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · unfold RespData.T0
    rw [← congrFun (congrFun hC a) b, transpose_apply]
  · have e : ∀ b, d.T0 a b = d.mass a * (d.mass b * d.D a b) := fun b => by
      have h1 := (hmass a).1.ne'
      have h2 := (hmass b).1.ne'
      unfold RespData.T0 RespData.D
      field_simp
    simp only [e]
    rw [← Finset.mul_sum, hrow, mul_one]

/-- The form of `𝓛` as a sum over pairs of sites. -/
private lemma tform_lap {d : RespData l} (hd : PairForm d) (f : Site l → ℝ) :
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

/-! ### Two close states -/

namespace MarkedPair

variable {h b ε : ℝ} {d d' : RespData l}

/-- The ratios `β/u` of the two states agree. -/
private lemma tform_h (hp : MarkedPair h b ε d d') : d'.h = d.h := by
  unfold RespData.h
  rw [hp.size_eq, hp.var_eq]

/-- The length `ℓ`: positive, `ℓ² = u/β` and `hℓ ≥ 1`. -/
private lemma tform_ell (hp : MarkedPair h b ε d d') :
    0 < ellOf d ∧ ellOf d ^ 2 = d.m / d.β ∧ 1 ≤ h * ellOf d := by
  have hh := hp.mesh.1
  obtain ⟨hβ, hβh, -⟩ := hp.var
  have hu : 0 < d.m := by linarith [hp.one_le]
  have h0 : 0 < d.h := div_pos hβ hu
  have h1 : 0 < ellOf d := one_div_pos.2 (Real.sqrt_pos.2 h0)
  have h2 : ellOf d ^ 2 = d.m / d.β := by
    unfold ellOf
    rw [div_pow, one_pow, Real.sq_sqrt h0.le, RespData.h, one_div_div]
  refine ⟨h1, h2, ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, h2, one_pow, ← mul_div_assoc, le_div_iff₀ hβ, one_mul]
  calc d.β ≤ h ^ 2 * 1 := by linarith
    _ ≤ h ^ 2 * d.m := by have := hp.one_le; gcongr

/-- The imaginary parts of the two fields. -/
private lemma tform_y (hp : MarkedPair h b ε d d') (hs : 6 * ε * Real.exp b ^ 2 ≤ 1) (x : Site l) :
    0 < d.y x ∧ 1 ≤ Real.exp b * d.y x ∧ d.y x ≤ Real.exp b ∧ d'.y x ≤ 2 * Real.exp b ∧
      d.y x ≤ 2 * d'.y x ∧ |d'.y x - d.y x| ≤ ε := by
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hp.range.1
  have hX0 : 0 < X := by linarith
  have hε := hp.range.2
  have h1 := hp.low x
  rw [Real.exp_neg, ← hX] at h1
  rw [← hX] at hs ⊢
  have h2 : 1 ≤ X * d.y x := by
    calc 1 = X * X⁻¹ := (mul_inv_cancel₀ hX0.ne').symm
      _ ≤ _ := by gcongr
  have h3 : d.y x ≤ X := (Complex.abs_im_le_norm (d.ν x) |> (le_abs_self _).trans).trans
    ((hp.field x).trans_eq hX.symm)
  have h4 : |d'.y x - d.y x| ≤ ε := by
    have := (Complex.abs_im_le_norm _).trans (hp.field_near x)
    rwa [Complex.sub_im] at this
  have h5 : 6 * ε ≤ d.y x := by
    refine le_of_mul_le_mul_left ?_ hX0
    calc X * (6 * ε) ≤ 6 * ε * X ^ 2 := by
          have : X ≤ X ^ 2 := le_self_pow₀ hX1 two_ne_zero
          calc X * (6 * ε) = 6 * ε * X := by ring
            _ ≤ _ := by gcongr
      _ ≤ X * d.y x := hs.trans h2
  have h6 := abs_le.1 h4
  exact ⟨(inv_pos.2 hX0).trans_le h1, h2, h3, by linarith [h6.2], by linarith [h6.1], h4⟩

/-- The masses of the two states. -/
private lemma tform_mass (hp : MarkedPair h b ε d d') (hs : 6 * ε * Real.exp b ^ 2 ≤ 1)
    (x : Site l) : d.β / d.m / Real.exp b ^ 2 ≤ d.mass x ∧
      |d'.mass x - d.mass x| ≤ 3 * ε * Real.exp b * d.mass x := by
  obtain ⟨hy, h1, -, -, -, h2⟩ := hp.tform_y hs x
  have hε := hp.range.2
  have hu : 0 < d.m := by linarith [hp.one_le]
  have h0 : 0 < d.β / d.m := div_pos hp.var.1 hu
  have hθ : d.h = d.β / d.m := rfl
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hp.range.1
  rw [← hX] at h1 hs ⊢
  unfold RespData.mass
  rw [hp.tform_h, hθ]
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = d.β / d.m := ⟨_, rfl⟩
  rw [← hθd] at h0 ⊢
  constructor
  · rw [div_le_iff₀ (by positivity)]
    calc θ = θ * 1 ^ 2 := by ring
      _ ≤ θ * (X * d.y x) ^ 2 := by gcongr
      _ = _ := by ring
  · have e : θ * d'.y x ^ 2 - θ * d.y x ^ 2 =
        θ * ((d'.y x - d.y x) * (d'.y x + d.y x)) := by ring
    have h3 := abs_le.1 h2
    have h4 : ε ≤ d.y x := by
      have a1 : ε * X ≤ d.y x * X := by
        have : ε * X ≤ ε * X ^ 2 := by gcongr; exact le_self_pow₀ hX1 two_ne_zero
        nlinarith
      exact le_of_mul_le_mul_right a1 (by linarith)
    have h5 : |d'.y x + d.y x| ≤ 3 * d.y x := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e, abs_mul, abs_of_pos h0, abs_mul]
    calc θ * (|d'.y x - d.y x| * |d'.y x + d.y x|) ≤ θ * (ε * (3 * d.y x)) := by gcongr
      _ = θ * (3 * ε * d.y x) * 1 := by ring
      _ ≤ θ * (3 * ε * d.y x) * (X * d.y x) := by gcongr
      _ = _ := by ring

/-- The entries of the two kernels, with `E = exp(−e^{−b}r)`. -/
private lemma tform_entry (hp : MarkedPair h b ε d d') (hs : 6 * ε * Real.exp b ^ 2 ≤ 1)
    (x z : Site l) : ‖d'.G x z‖ ≤ 2 * Real.exp b *
      Real.exp (-(Real.exp (-b) * (h * torusDist x z))) := by
  have h1 := hp.kernel_near x z
  have h2 := hp.decay x z
  have h3 := norm_add_le (d.G x z) (d'.G x z - d.G x z)
  rw [add_sub_cancel] at h3
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(Real.exp (-b) * (h * torusDist x z))) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hX1 := Real.one_le_exp hp.range.1
  have hε := hp.range.2
  have h4 : ε ≤ Real.exp b := by
    have : ε * 1 ≤ ε * Real.exp b ^ 2 := by gcongr; exact one_le_pow₀ hX1
    linarith
  rw [← hE] at h1 h2 ⊢
  calc ‖d'.G x z‖ ≤ Real.exp b * E + ε * E := h3.trans (add_le_add h2 h1)
    _ ≤ Real.exp b * E + Real.exp b * E := by gcongr
    _ = _ := by ring

/-- The change of the pair weights: `|T₀' − T₀| ≤ 15(β²/u)e^{3b}εE²`. -/
private lemma tform_T0 (hp : MarkedPair h b ε d d') (hs : 6 * ε * Real.exp b ^ 2 ≤ 1)
    (x z : Site l) : |d'.T0 x z - d.T0 x z| ≤ 15 * (d.β ^ 2 / d.m) * Real.exp b ^ 3 * ε *
      Real.exp (-(Real.exp (-b) * (h * torusDist x z))) ^ 2 := by
  have hT : ∀ e : RespData l, 0 < e.β → (∀ x, 0 < e.y x) →
      e.T0 x z = e.β ^ 2 / e.m * (e.y x * e.y z * ‖e.G x z‖ ^ 2) := fun e hβ hy => by
    unfold RespData.T0 RespData.C
    rw [of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy x).le,
      Real.sq_sqrt (hy z).le]
    ring
  have hy := hp.tform_y hs
  have hy' : ∀ x, 0 < d'.y x := fun x => by linarith [(hy x).1, (hy x).2.2.2.2.1]
  have hu : 0 < d.m := by linarith [hp.one_le]
  rw [hT d hp.var.1 fun x => (hy x).1, hT d' (by rw [hp.var_eq]; exact hp.var.1) hy', hp.var_eq,
    hp.size_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  obtain ⟨hx, -, hx1, hx2, -, hx3⟩ := hy x
  obtain ⟨hz, -, hz1, hz2, -, hz3⟩ := hy z
  have g1 := hp.decay x z
  have g2 := hp.tform_entry hs x z
  have g3 := (abs_norm_sub_norm_le _ _).trans (hp.kernel_near x z)
  have hε := hp.range.2
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(Real.exp (-b) * (h * torusDist x z))) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ Real.exp_pos b
  rw [← hE] at g1 g2 g3 ⊢
  rw [← hX] at g1 g2 hx1 hx2 hz1 hz2 ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = ‖d.G x z‖ := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = ‖d'.G x z‖ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ norm_nonneg _
  have hg0' : 0 ≤ g' := hg' ▸ norm_nonneg _
  rw [← hg] at g1 g3 ⊢
  rw [← hg'] at g2 g3 ⊢
  have e : d'.y x * d'.y z * g' ^ 2 - d.y x * d.y z * g ^ 2 =
      (d'.y x - d.y x) * d'.y z * g' ^ 2 + d.y x * (d'.y z - d.y z) * g' ^ 2 +
        d.y x * d.y z * ((g' - g) * (g' + g)) := by ring
  have hz' := hy' z
  have a1 : |(d'.y x - d.y x) * d'.y z * g' ^ 2| ≤ ε * (2 * X) * (2 * X * E) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hz', abs_of_nonneg (sq_nonneg g')]
    gcongr
  have a2 : |d.y x * (d'.y z - d.y z) * g' ^ 2| ≤ X * ε * (2 * X * E) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_nonneg (sq_nonneg g')]
    gcongr
  have a3 : |d.y x * d.y z * ((g' - g) * (g' + g))| ≤
      X * X * (ε * E * (2 * X * E + X * E)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hz,
      abs_of_nonneg (add_nonneg hg0' hg0)]
    gcongr
  calc d.β ^ 2 / d.m * |d'.y x * d'.y z * g' ^ 2 - d.y x * d.y z * g ^ 2|
      ≤ d.β ^ 2 / d.m * (ε * (2 * X) * (2 * X * E) ^ 2 + X * ε * (2 * X * E) ^ 2 +
        X * X * (ε * E * (2 * X * E + X * E))) := by
        rw [e]
        have := abs_add_three ((d'.y x - d.y x) * d'.y z * g' ^ 2)
          (d.y x * (d'.y z - d.y z) * g' ^ 2) (d.y x * d.y z * ((g' - g) * (g' + g)))
        gcongr
        linarith
    _ = _ := by ring

end MarkedPair

omit [NeZero l] in
/-- The lower ratio of the sides to `ℓ` may be decreased. -/
private lemma tform_comparable_min {G : CellGrid l} {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : G.Comparable κm κp ℓ) : G.Comparable (min κm 1) κp ℓ := by
  have key : ∀ {k : ℕ} {cz : ZMod l → Fin k}, ArcComparable cz κm κp ℓ →
      ArcComparable cz (min κm 1) κp ℓ := by
    intro k cz hc i
    obtain ⟨a, len, h0, hl, hiff, hor, hle⟩ := hc i
    exact ⟨a, len, h0, hl, hiff,
      hor.imp_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ).trans, hle⟩
  exact ⟨key h.1, key h.2⟩

/-- A constant times a power of `e^b` is absorbed by the exponent. -/
private lemma tform_absorb {b C : ℝ} (hb : 0 ≤ b) (n : ℕ) (hn : (n : ℝ) ≤ C) :
    Real.exp b ^ n ≤ Real.exp (C * b) := by
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn hb)

/-! ### The form comparison -/

/-- The transfer of the form comparison, §22.3 [sub:restart-5]; the constant depends on the ratios
of the sides of the partition to `ℓ`. -/
theorem marked_form (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (h b ε bf Bf : ℝ) (d d' : RespData l) (cg : CellGrid l),
    MarkedPair h b ε d d' → PairForm d → PairForm d' → C * ε * Real.exp (C * b) ≤ 1 →
    ellOf d ≤ l → cg.Comparable κm κp (ellOf d) → 0 ≤ bf → Bf ≤ Real.exp b → bf ≤ Bf →
    FormBounds d cg bf Bf →
      FormBounds d' cg (bf - C * ε * Real.exp (C * b)) (Bf + C * ε * Real.exp (C * b)) := by
  obtain ⟨C₁, hC₁, H⟩ := tform_expsum
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = min κm 1 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκd ▸ lt_min hκ one_pos
  have hκ1 : κ ≤ 1 := hκd ▸ min_le_right _ _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 45 * C₁ * (2 + 8 * κp ^ 2 / κ ^ 2) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 6 + 3456 / κ ^ 2 := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂6 : 7 ≤ K₂ := by
    have : 1 ≤ 1 / κ ^ 2 := (one_le_div (by positivity)).2 (pow_le_one₀ hκ0.le hκ1)
    have e : 3456 / κ ^ 2 = 3456 * (1 / κ ^ 2) := by ring
    rw [hK₂, e]
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = K₂ + 2 * K₁ := ⟨_, rfl⟩
  refine ⟨C, by linarith, ?_⟩
  intro l _ h b ε bf Bf d d' cg hp hd hd' hs hℓl hG hbf hBf hbB hFB
  obtain ⟨hh, hh1, hl⟩ := hp.mesh
  obtain ⟨hb, hε⟩ := hp.range
  obtain ⟨hβ, hβh, -⟩ := hp.var
  obtain ⟨hℓ0, hℓ2, hhℓ⟩ := hp.tform_ell
  have hu : 0 < d.m := by linarith [hp.one_le]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hX0 : 0 < X := by linarith
  have hX7 : X ^ 7 ≤ Real.exp (C * b) := hX ▸ tform_absorb hb 7 (by push_cast; linarith)
  have hloss : (K₂ + 2 * K₁) * (ε * X ^ 7) ≤ C * ε * Real.exp (C * b) := by
    rw [← hC, ← mul_assoc]
    have : 0 ≤ C := by linarith
    gcongr
  have hsmall : K₂ * (ε * X ^ 3) ≤ 1 := by
    refine le_trans ?_ (hloss.trans hs)
    have h1 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ hX1 (by norm_num)
    have h2 : 0 ≤ K₁ * (ε * X ^ 7) := by positivity
    have h3 : K₂ * (ε * X ^ 3) ≤ K₂ * (ε * X ^ 7) := by gcongr
    linarith
  have hs6 : 6 * ε * Real.exp b ^ 2 ≤ 1 := by
    refine le_trans ?_ hsmall
    rw [← hX, ← mul_assoc]
    have h1 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
    gcongr
    linarith
  have hl2 : 2 ≤ l := by
    have h1 : (2 : ℝ) ≤ l := hl.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hh1)
    exact_mod_cast h1
  have hG' := tform_comparable_min hℓ0.le hG
  rw [← hκd] at hG'
  have hmass := hp.tform_mass hs6
  rw [← hX] at hmass
  have hmlo : 0 < d.β / d.m / X ^ 2 := by positivity
  have hc : ∀ a, 0 < d.mass a := fun a => hmlo.trans_le (hmass a).1
  -- the change of the pair form
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 15 * (d.β ^ 2 / d.m) * X ^ 3 * ε := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hT := hp.tform_T0 hs6
  rw [← hX, ← hΛ] at hT
  have hF0 : ∀ f, 0 ≤ cg.form d.mass f := fun f => by
    rw [tform_form_eq]
    exact add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))
      (tform_nbr_nonneg _ _)
  have hcoef : 3 * Λ * (C₁ * Real.exp b ^ 2 / h ^ 2) * (2 / (d.β / d.m / X ^ 2) +
      8 * Real.exp b ^ 2 * (κp * ellOf d) ^ 2 / κ ^ 2) ≤ K₁ * (ε * X ^ 7) := by
    have h1 : d.β / h ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hβh
    rw [← hX, mul_pow κp, hℓ2, hΛ]
    calc _ = d.β / h ^ 2 * (K₁ * (ε * X ^ 7)) := by
          rw [hK₁]
          field_simp
          ring
      _ ≤ 1 * (K₁ * (ε * X ^ 7)) := by gcongr
      _ = _ := one_mul _
  have hpair : ∀ W : Site l → Site l → ℝ, (∀ x y, W x y ≤ |d'.T0 x y - d.T0 x y|) →
      ∀ f, ∑ x, ∑ y, W x y * (f x - f y) ^ 2 ≤ K₁ * (ε * X ^ 7) * cg.form d.mass f :=
    fun W hW f => (tform_pairs cg hG' hκ0 hκ1 hℓ0 hhℓ hl2 hh hb hΛ0 hmlo (fun a => (hmass a).1)
      (H l h b hh hh1 hl hb) (fun x y => (hW x y).trans (hT x y)) f).trans
        (mul_le_mul_of_nonneg_right hcoef (hF0 f))
  have hL1 : ∀ f, lapForm d' f ≤ lapForm d f + K₁ * (ε * X ^ 7) * cg.form d.mass f := fun f => by
    have h1 := hpair (fun x y => d'.T0 x y - d.T0 x y) (fun x y => le_abs_self _) f
    simp only [sub_mul, Finset.sum_sub_distrib] at h1
    rw [tform_lap hd, tform_lap hd']
    have := hF0 f
    have h2 : 0 ≤ K₁ * (ε * X ^ 7) * cg.form d.mass f := by positivity
    linarith
  have hL2 : ∀ f, lapForm d f ≤ lapForm d' f + K₁ * (ε * X ^ 7) * cg.form d.mass f := fun f => by
    have h1 := hpair (fun x y => d.T0 x y - d'.T0 x y)
      (fun x y => by rw [abs_sub_comm]; exact le_abs_self _) f
    simp only [sub_mul, Finset.sum_sub_distrib] at h1
    rw [tform_lap hd, tform_lap hd']
    have := hF0 f
    have h2 : 0 ≤ K₁ * (ε * X ^ 7) * cg.form d.mass f := by positivity
    linarith
  -- the change of the masses
  obtain ⟨η, hη⟩ : ∃ η, η = 3 * ε * X := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη2 : 2 * η ≤ 1 := by
    refine le_trans ?_ hs6
    rw [← hX, hη]
    have : X ≤ X ^ 2 := le_self_pow₀ hX1 two_ne_zero
    calc 2 * (3 * ε * X) = 6 * ε * X := by ring
      _ ≤ _ := by gcongr
  have hm1 : ∀ a, |d'.mass a - d.mass a| ≤ η * d.mass a := fun a => by
    rw [hη]; exact (hmass a).2
  have hm2 : ∀ a, d.mass a ≤ 2 * d'.mass a := fun a => by
    have h1 := (abs_le.1 (hm1 a)).1
    have h2 : 2 * η * d.mass a ≤ 1 * d.mass a := mul_le_mul_of_nonneg_right hη2 (hc a).le
    linarith
  have hc' : ∀ a, 0 < d'.mass a := fun a => by linarith [hc a, hm2 a]
  have hm3 : ∀ a, |d.mass a - d'.mass a| ≤ 2 * η * d'.mass a := fun a => by
    rw [abs_sub_comm]
    refine (hm1 a).trans ?_
    calc η * d.mass a ≤ η * (2 * d'.mass a) := mul_le_mul_of_nonneg_left (hm2 a) hη0
      _ = _ := by ring
  have hm4 : ∀ a, d'.mass a ≤ 2 * d.mass a := fun a => by
    have h1 := (abs_le.1 (hm1 a)).2
    have h2 : 2 * η * d.mass a ≤ 1 * d.mass a := mul_le_mul_of_nonneg_right hη2 (hc a).le
    linarith [hc a]
  have hcell : ∀ I, κ ^ 2 / X ^ 2 ≤ cg.cellMass d.mass I := fun I => by
    have h1 := compact_cell_card cg hG' hκ0.le hκ1 hℓ0.le hℓl I
    rw [compact_cellMass_eq]
    calc κ ^ 2 / X ^ 2 = (κ * ellOf d) ^ 2 * (d.β / d.m / X ^ 2) := by
          rw [mul_pow, hℓ2]
          field_simp
      _ ≤ ((Finset.univ.filter fun a : Site l => cg.cell a = I).card : ℝ) *
          (d.β / d.m / X ^ 2) := by gcongr
      _ ≤ _ := by
          rw [← nsmul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ fun a _ => (hmass a).1
  have hcell' : ∀ I, κ ^ 2 / X ^ 2 / 2 ≤ cg.cellMass d'.mass I := fun I => by
    have h1 : cg.cellMass d.mass I ≤ 2 * cg.cellMass d'.mass I := by
      rw [compact_cellMass_eq, compact_cellMass_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hm2 a
    linarith [hcell I]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = K₂ * (ε * X ^ 3) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθb : (1 + 288 / (κ ^ 2 / X ^ 2 / 2)) * (2 * η) ≤ θ := by
    have h1 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    calc _ = 6 * ε * X + 3456 / κ ^ 2 * (ε * X ^ 3) := by
          rw [hη]
          field_simp
          ring
      _ ≤ 6 * ε * X ^ 3 + 3456 / κ ^ 2 * (ε * X ^ 3) := by gcongr
      _ = _ := by rw [hθ, hK₂]; ring
  have hθa : (1 + 288 / (κ ^ 2 / X ^ 2)) * η ≤ θ := by
    refine le_trans ?_ hθb
    have h1 : 288 / (κ ^ 2 / X ^ 2) ≤ 288 / (κ ^ 2 / X ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (half_le_self (by positivity))
    have h2 : η ≤ 2 * η := by linarith
    gcongr
  have hF1 : ∀ f, cg.form d'.mass f ≤ (1 + θ) * cg.form d.mass f := fun f =>
    (tform_mass_change cg hG hc hη0 (by linarith) (by positivity) hm1 hm2 hcell f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hF0 f))
  have hF0' : ∀ f, 0 ≤ cg.form d'.mass f := fun f => by
    rw [tform_form_eq]
    exact add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc' a).le (sq_nonneg _))
      (tform_nbr_nonneg _ _)
  have hF2 : ∀ f, cg.form d.mass f ≤ (1 + θ) * cg.form d'.mass f := fun f =>
    (tform_mass_change cg hG hc' (by linarith) hη2 (by positivity) hm3 hm4 hcell' f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hF0' f))
  -- the two bounds
  have hθ1 : θ ≤ 1 := hθ ▸ hsmall
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = K₁ * (ε * X ^ 7) := ⟨_, rfl⟩
  have hη₁0 : 0 ≤ η₁ := by rw [hη₁]; positivity
  have hBf0 : 0 ≤ Bf := hbf.trans hbB
  have htot : Bf * θ + 2 * η₁ ≤ C * ε * Real.exp (C * b) := by
    refine le_trans ?_ hloss
    have h1 : Bf * θ ≤ K₂ * (ε * X ^ 7) := by
      calc Bf * θ ≤ X * θ := by rw [hX]; gcongr
        _ = K₂ * (ε * X ^ 4) := by rw [hθ]; ring
        _ ≤ _ := by
          have : X ^ 4 ≤ X ^ 7 := pow_le_pow_right₀ hX1 (by norm_num)
          gcongr
    rw [hη₁]
    linarith
  intro f
  obtain ⟨h1, h2⟩ := hFB f
  have h3 := hL1 f
  have h4 := hL2 f
  have h5 := hF1 f
  have h6 := hF2 f
  have h7 := hF0 f
  have h8 := hF0' f
  rw [← hη₁] at h3 h4
  obtain ⟨F, hF⟩ : ∃ F, F = cg.form d.mass f := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = cg.form d'.mass f := ⟨_, rfl⟩
  rw [← hF] at h1 h2 h3 h4 h5 h6 h7
  rw [← hF'] at h5 h6 h8 ⊢
  have h9 := mul_le_mul_of_nonneg_right htot h8
  have h10 : F ≤ 2 * F' := h6.trans (mul_le_mul_of_nonneg_right (by linarith) h8)
  have h11 : η₁ * F ≤ η₁ * (2 * F') := mul_le_mul_of_nonneg_left h10 hη₁0
  constructor
  · have a1 : F' - θ * F' ≤ F := by
      have a2 : (1 - θ) * F' ≤ (1 - θ) * ((1 + θ) * F) :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
      have a3 : 0 ≤ θ ^ 2 * F := by positivity
      linarith
    have a4 : bf * (F' - θ * F') ≤ bf * F := mul_le_mul_of_nonneg_left a1 hbf
    have a5 : bf * (θ * F') ≤ Bf * (θ * F') := mul_le_mul_of_nonneg_right hbB (by positivity)
    linarith
  · have a1 : Bf * F ≤ Bf * ((1 + θ) * F') := mul_le_mul_of_nonneg_left h6 hBf0
    linarith

/-! ### The weighted norms -/

/-- The weighted norms are nonnegative. -/
private lemma tform_w_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    0 ≤ wNorm p c x := by
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The fourth power of `‖u‖_{4,c}`. -/
private lemma tform_w4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u : Site l → ℂ) :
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
private lemma tform_w43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ^ 4 = (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  have hS : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hS, ← Real.rpow_natCast]
  norm_num

/-- The change of the masses in the two weighted norms. -/
private lemma tform_w_change {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {r : ℝ}
    (hr : 1 ≤ r) (h : ∀ a, c a ≤ r * c' a) (u : Site l → ℂ) :
    wNorm 4 c' u ≤ r * wNorm 4 c u ∧ wNorm (4 / 3) c u ≤ r * wNorm (4 / 3) c' u := by
  have hr0 : 0 < r := by linarith
  have hr4 : r ≤ r ^ 4 := le_self_pow₀ hr (by norm_num)
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (mul_nonneg hr0.le (tform_w_nonneg 4 hc u)) ?_
    rw [mul_pow, tform_w4 hc, tform_w4 hc', Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : (c' a)⁻¹ ≤ r * (c a)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hc a), inv_mul_le_iff₀ (hc' a), mul_comm]
      exact h a
    have h2 := (inv_pos.2 (hc a)).le
    calc (c' a)⁻¹ * ‖u a‖ ^ 4 ≤ r * (c a)⁻¹ * ‖u a‖ ^ 4 := by gcongr
      _ ≤ r ^ 4 * (c a)⁻¹ * ‖u a‖ ^ 4 := by gcongr
      _ = _ := by ring
  · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (mul_nonneg hr0.le (tform_w_nonneg _ hc' u)) ?_
    rw [mul_pow, tform_w43 hc, tform_w43 hc']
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
private lemma tform_holder {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {A : ℝ} {z : ι → ℝ}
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
private lemma tform_mixed {c : Site l → ℝ} {m A Q : ℝ} (hm : 0 < m) (hc : ∀ a, m ≤ c a)
    {K : Site l → Site l → ℝ} (hrow : ∀ a, ∑ b, K a b ^ 2 ≤ A) (hcol : ∀ b, ∑ a, K a b ^ 2 ≤ A)
    (hQ : 0 ≤ Q) (hAQ : A ≤ Q ^ 2 * m) {x y : Site l → ℂ} (hy : ∀ a, ‖y a‖ ≤ ∑ b, K a b * ‖x b‖) :
    wNorm 4 c y ≤ Q * wNorm (4 / 3) c x := by
  have hc0 : ∀ a, 0 < c a := fun a => hm.trans_le (hc a)
  have hA : 0 ≤ A := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hrow 0)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
    (mul_nonneg hQ (tform_w_nonneg _ hc0 x)) ?_
  rw [mul_pow, tform_w4 hc0, tform_w43 hc0]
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
  have h2 := tform_holder (z := z) hrow hcol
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

/-! ### The high data -/

/-- The weight `(1 + ρ)^k` costs `X^k` and half of the exponential. -/
private lemma tform_weight {X t ϱ : ℝ} (k : ℕ) (hX : 1 ≤ X) (hϱ : 0 ≤ ϱ) (ht : 0 ≤ t)
    (h1 : ϱ ≤ X * t) :
    (1 + ϱ) ^ k ≤ 2 ^ (k + 1) * k.factorial * X ^ k * Real.exp (t / 2) := by
  have h2 := Real.pow_div_factorial_le_exp ((1 + t) / 2) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : Real.exp ((1 + t) / 2) ≤ 2 * Real.exp (t / 2) := by
    have a1 : Real.exp (1 / 2) ≤ 2 := by
      have a2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [a2]
      linarith [Real.exp_one_lt_d9]
    rw [add_div, Real.exp_add]
    gcongr
  calc (1 + ϱ) ^ k ≤ (X * (1 + t)) ^ k := by
        gcongr
        linarith
    _ = 2 ^ k * X ^ k * ((1 + t) / 2) ^ k := by
        rw [mul_pow, div_pow]
        field_simp
    _ ≤ 2 ^ k * X ^ k * (2 * Real.exp (t / 2) * k.factorial) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by ring

namespace MarkedPair

variable {h b ε : ℝ} {d d' : RespData l}

/-- The scaled distances of the two states agree. -/
private lemma tform_rho (hp : MarkedPair h b ε d d') : d'.rho = d.rho := by
  funext x y
  unfold RespData.rho
  rw [hp.tform_h]

/-- The scaled distances to a set agree for the two states. -/
private lemma tform_rhoSet (hp : MarkedPair h b ε d d') (S : Finset (Site l)) (x : Site l) :
    Probe.rhoSet d' S x = Probe.rhoSet d S x := by
  unfold Probe.rhoSet
  rw [hp.tform_rho]

/-- The change of the matrix `C`: `|C' − C| ≤ 7βe^{3b}εE`. -/
private lemma tform_C (hp : MarkedPair h b ε d d') (hs : 6 * ε * Real.exp b ^ 2 ≤ 1)
    (x z : Site l) : ‖d'.C x z - d.C x z‖ ≤ 7 * d.β * Real.exp b ^ 3 * ε *
      Real.exp (-(Real.exp (-b) * (h * torusDist x z))) := by
  have g1 := hp.decay x z
  have g2 := hp.tform_entry hs x z
  have g3 := hp.kernel_near x z
  have hε := hp.range.2
  have hβ := hp.var.1
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(Real.exp (-b) * (h * torusDist x z))) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hp.range.1
  have hX0 : 0 < X := by linarith
  have hsq : ∀ x, Real.sqrt (d.y x) ≤ X ∧ Real.sqrt (d'.y x) ≤ 2 * X ∧
      |Real.sqrt (d'.y x) - Real.sqrt (d.y x)| ≤ ε * X := fun x => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp.tform_y hs x
    rw [← hX] at h2 h3 h4
    have hs0 := Real.sqrt_pos.2 h1
    have hs0' := Real.sqrt_nonneg (d'.y x)
    refine ⟨Real.sqrt_le_iff.2 ⟨hX0.le, h3.trans (le_self_pow₀ hX1 two_ne_zero)⟩,
      Real.sqrt_le_iff.2 ⟨by positivity, h4.trans (le_self_pow₀ (by linarith) two_ne_zero)⟩, ?_⟩
    have a1 : (Real.sqrt (d'.y x) - Real.sqrt (d.y x)) *
        (Real.sqrt (d'.y x) + Real.sqrt (d.y x)) = d'.y x - d.y x := by
      have e1 := Real.mul_self_sqrt (by linarith : 0 ≤ d'.y x)
      have e2 := Real.mul_self_sqrt h1.le
      linarith
    have a2 : 1 ≤ X * Real.sqrt (d.y x) := by
      have b1 : (1 : ℝ) ≤ (X * Real.sqrt (d.y x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1.le]
        calc 1 ≤ X * d.y x := h2
          _ ≤ X ^ 2 * d.y x := by gcongr; exact le_self_pow₀ hX1 two_ne_zero
      exact le_of_sq_le_sq (by rwa [one_pow]) (by positivity)
    have a3 : |Real.sqrt (d'.y x) - Real.sqrt (d.y x)| * Real.sqrt (d.y x) ≤ ε := by
      calc _ ≤ |Real.sqrt (d'.y x) - Real.sqrt (d.y x)| *
            |Real.sqrt (d'.y x) + Real.sqrt (d.y x)| := by
            gcongr
            exact (le_add_of_nonneg_left hs0').trans (le_abs_self _)
        _ = |d'.y x - d.y x| := by rw [← abs_mul, a1]
        _ ≤ ε := h6
    calc |Real.sqrt (d'.y x) - Real.sqrt (d.y x)|
        ≤ |Real.sqrt (d'.y x) - Real.sqrt (d.y x)| * (X * Real.sqrt (d.y x)) :=
          le_mul_of_one_le_right (abs_nonneg _) a2
      _ = |Real.sqrt (d'.y x) - Real.sqrt (d.y x)| * Real.sqrt (d.y x) * X := by ring
      _ ≤ ε * X := by gcongr
  rw [← hE] at g1 g2 g3 ⊢
  rw [← hX] at g1 g2 ⊢
  obtain ⟨-, x2, x3⟩ := hsq x
  obtain ⟨x1, -, -⟩ := hsq x
  obtain ⟨z1, z2, z3⟩ := hsq z
  obtain ⟨p, hpx⟩ : ∃ p, p = Real.sqrt (d.y x) := ⟨_, rfl⟩
  obtain ⟨p', hpx'⟩ : ∃ p', p' = Real.sqrt (d'.y x) := ⟨_, rfl⟩
  obtain ⟨q, hqz⟩ : ∃ q, q = Real.sqrt (d.y z) := ⟨_, rfl⟩
  obtain ⟨q', hqz'⟩ : ∃ q', q' = Real.sqrt (d'.y z) := ⟨_, rfl⟩
  have e1 : d.C x z = (d.β : ℂ) * (p : ℂ) * d.G x z * (q : ℂ) := by rw [hpx, hqz]; rfl
  have e2 : d'.C x z = (d.β : ℂ) * (p' : ℂ) * d'.G x z * (q' : ℂ) := by
    rw [hpx', hqz', ← hp.var_eq]; rfl
  have hp0 : 0 ≤ p := hpx ▸ Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := hqz ▸ Real.sqrt_nonneg _
  have hp0' : 0 ≤ p' := hpx' ▸ Real.sqrt_nonneg _
  have hq0' : 0 ≤ q' := hqz' ▸ Real.sqrt_nonneg _
  rw [← hpx] at x1 x3
  rw [← hpx'] at x2 x3
  rw [← hqz] at z1 z3
  rw [← hqz'] at z2 z3
  have e3 : d'.C x z - d.C x z = (d.β : ℂ) * (((p' - p : ℝ) : ℂ) * d'.G x z * (q' : ℂ) +
      (p : ℂ) * (d'.G x z - d.G x z) * (q' : ℂ) + (p : ℂ) * d.G x z * ((q' - q : ℝ) : ℂ)) := by
    rw [e1, e2]
    push_cast
    ring
  have n1 : ‖((p' - p : ℝ) : ℂ) * d'.G x z * (q' : ℂ)‖ ≤ ε * X * (2 * X * E) * (2 * X) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hq0']
    gcongr
  have n2 : ‖(p : ℂ) * (d'.G x z - d.G x z) * (q' : ℂ)‖ ≤ X * (ε * E) * (2 * X) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0,
      Real.norm_of_nonneg hq0']
    gcongr
  have n3 : ‖(p : ℂ) * d.G x z * ((q' - q : ℝ) : ℂ)‖ ≤ X * (X * E) * (ε * X) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0,
      Real.norm_eq_abs (q' - q)]
    gcongr
  have n4 : X * (ε * E) * (2 * X) ≤ 2 * X ^ 3 * ε * E := by
    have : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
    calc X * (ε * E) * (2 * X) = 2 * X ^ 2 * ε * E := by ring
      _ ≤ _ := by gcongr
  rw [e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  calc _ ≤ d.β * (ε * X * (2 * X * E) * (2 * X) + 2 * X ^ 3 * ε * E + X * (X * E) * (ε * X)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add₃_le).trans ?_) hβ.le
        linarith
    _ = _ := by ring

end MarkedPair

/-- The transfer of the high data (15.1) [eq:F35], §22.3 [sub:restart-5]; the constant depends on
the order and on the ratio of the sides to `ℓ`. -/
theorem marked_high (k : ℕ) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (h b ε Ck : ℝ) (d d' : RespData l) (cg : CellGrid l),
    MarkedPair h b ε d d' → C * ε * Real.exp (C * b) ≤ 1 → ellOf d ≤ l →
    cg.Comparable κm κp (ellOf d) → 0 ≤ Ck → Ck ≤ Real.exp b → EntranceHigh d k Ck cg →
      EntranceHigh d' k (Ck + C * ε * Real.exp (C * b)) cg := by
  obtain ⟨C₁, hC₁, H⟩ := tform_expsum
  obtain ⟨C₂, hC₂, HM⟩ := marked_moment (2 * k)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 2 ^ (k + 1) * k.factorial := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₂ + (18 + 28 * F * C₁) + ((k + 5 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hFC : 0 ≤ 28 * F * C₁ := by positivity
  have hk0 : (0 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨C, by linarith, ?_⟩
  intro l _ h b ε Ck d d' cg hp hs hℓl hG hCk hCkb hEH
  obtain ⟨hh, hh1, hl⟩ := hp.mesh
  obtain ⟨hb, hε⟩ := hp.range
  obtain ⟨hβ, hβh, huβ⟩ := hp.var
  have hu : 0 < d.m := by linarith [hp.one_le]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp hb
  have hX0 : 0 < X := by linarith
  have hXk : X ^ (k + 5) ≤ Real.exp (C * b) := hX ▸ tform_absorb hb (k + 5) (by linarith)
  have hC0 : 0 ≤ C := by linarith
  have hC₂C : C₂ * ε * Real.exp (C₂ * b) ≤ C * ε * Real.exp (C * b) := by
    have : C₂ ≤ C := by linarith
    gcongr
  have hs6 : 6 * ε * Real.exp b ^ 2 ≤ 1 := by
    refine le_trans ?_ hs
    have h1 := tform_absorb (C := C) hb 2 (by push_cast; linarith)
    gcongr
    linarith
  refine ⟨(HM l h b ε d d' hp (hC₂C.trans hs)).trans (add_le_add hEH.1 hC₂C), ?_⟩
  have hmass := hp.tform_mass hs6
  rw [← hX] at hmass
  have hmlo : 0 < d.β / d.m / X ^ 2 := by positivity
  have hc : ∀ a, 0 < d.mass a := fun a => hmlo.trans_le (hmass a).1
  obtain ⟨η, hη⟩ : ∃ η, η = 3 * ε * X := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hη2 : 2 * η ≤ 1 := by
    refine le_trans ?_ hs6
    rw [← hX, hη]
    have : X ≤ X ^ 2 := le_self_pow₀ hX1 two_ne_zero
    calc 2 * (3 * ε * X) = 6 * ε * X := by ring
      _ ≤ _ := by gcongr
  have hm1 : ∀ a, d.mass a ≤ 2 * d'.mass a ∧ d.mass a ≤ (1 + 2 * η) * d'.mass a := fun a => by
    have h1 := (abs_le.1 (hmass a).2).1
    rw [← hη] at h1
    have h2 : 2 * η * d.mass a ≤ 1 * d.mass a := mul_le_mul_of_nonneg_right hη2 (hc a).le
    have h3 : d.mass a ≤ 2 * d'.mass a := by linarith
    have h4 : η * d.mass a ≤ η * (2 * d'.mass a) := mul_le_mul_of_nonneg_left h3 hη0
    exact ⟨h3, by linarith⟩
  have hc' : ∀ a, 0 < d'.mass a := fun a => by linarith [hc a, (hm1 a).1]
  have hmlo' : ∀ a, d.β / d.m / X ^ 2 / 2 ≤ d'.mass a := fun a => by
    linarith [(hmass a).1, (hm1 a).1]
  -- the two matrices and their change
  obtain ⟨B, hB⟩ : ∃ B, B = 7 * d.β * X ^ 3 * ε := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hmain : ∀ S S' : Matrix (Site l) (Site l) ℂ, (∀ a z, ‖S' a z - S a z‖ ≤
      B * Real.exp (-(Real.exp (-b) * (h * torusDist a z)))) →
      ∀ (I : Fin cg.k₁ × Fin cg.k₂) (x : Site l → ℂ),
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
    simp only [hp.tform_rhoSet]
    rw [← hxI] at hx ⊢
    obtain ⟨w, hw⟩ : ∃ w : Site l → ℝ, ∀ y,
        w y = (1 + Probe.rhoSet d (Probe.cellSet cg I) y) ^ k := ⟨_, fun _ => rfl⟩
    simp only [← hw] at hx ⊢
    have hw0 : ∀ y, 0 ≤ Probe.rhoSet d (Probe.cellSet cg I) y := fun y => by
      unfold Probe.rhoSet
      split_ifs
      · refine Finset.le_inf' _ _ fun z _ => ?_
        unfold RespData.rho
        positivity
      · exact le_rfl
    obtain ⟨K, hK⟩ : ∃ K : Site l → Site l → ℝ, ∀ y z, K y z =
        F * X ^ k * B * Real.exp (-(Real.exp (-b) * (h * torusDist y z) / 2)) :=
      ⟨_, fun _ _ => rfl⟩
    have hK0 : ∀ y z, 0 ≤ K y z := fun y z => by rw [hK]; positivity
    have hwK : ∀ y z, z ∈ Probe.cellSet cg I →
        w y * (B * Real.exp (-(Real.exp (-b) * (h * torusDist y z)))) ≤ K y z := by
      intro y z hz
      obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-b) * (h * torusDist y z) := ⟨_, rfl⟩
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      have h1 : Probe.rhoSet d (Probe.cellSet cg I) y ≤ X * t := by
        have a1 : Probe.rhoSet d (Probe.cellSet cg I) y ≤ d.rho y z := by
          unfold Probe.rhoSet
          rw [dite_eq_left_of_eq_true (eq_true ⟨z, hz⟩)]
          exact Finset.inf'_le _ hz
        have a2 : Real.sqrt d.h ≤ h := by
          refine Real.sqrt_le_iff.2 ⟨hh.le, ?_⟩
          unfold RespData.h
          exact (div_le_self hβ.le hp.one_le).trans hβh
        have a3 : X * t = torusDist y z * h := by
          rw [ht, Real.exp_neg, ← hX]; field_simp
        refine a1.trans ?_
        rw [a3]
        exact mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg (torusDist y z))
      have h2 := tform_weight k hX1 (hw0 y) ht0 h1
      rw [← hF, ← hw] at h2
      rw [hK, ← ht]
      have h3 : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
        rw [← Real.exp_add]; ring_nf
      calc w y * (B * Real.exp (-t))
          ≤ F * X ^ k * Real.exp (t / 2) * (B * Real.exp (-t)) := by gcongr
        _ = F * X ^ k * B * (Real.exp (t / 2) * Real.exp (-t)) := by ring
        _ = _ := by rw [h3]
    -- rows and columns
    obtain ⟨A, hA⟩ : ∃ A, A = (F * X ^ k * B) ^ 2 * (C₁ * X ^ 2 / h ^ 2) := ⟨_, rfl⟩
    have hrow : ∀ y, ∑ z, K y z ^ 2 ≤ A := fun y => by
      have h1 := H l h b hh hh1 hl hb y
      rw [← hX] at h1
      rw [hA]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hK, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : 0 ≤ Real.exp (-b) * (h * torusDist y z) := by positivity
      exact pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) two_ne_zero
    have hcol : ∀ z, ∑ y, K y z ^ 2 ≤ A := fun z => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hrow z)
      rw [hK, hK, tform_dist_comm]
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 28 * F * C₁ * (ε * X ^ (k + 5)) := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hAQ : A ≤ Q ^ 2 * (d.β / d.m / X ^ 2 / 2) := by
      have h1 : d.m * d.β / h ^ 2 ≤ 8 * C₁ := by
        rw [div_le_iff₀ (by positivity)]
        have : h ^ 2 * 1 ≤ h ^ 2 * C₁ := by gcongr
        linarith [sq_nonneg h]
      calc A = 49 * F ^ 2 * C₁ * ε ^ 2 * X ^ (2 * k + 8) * (d.β / d.m) *
            (d.m * d.β / h ^ 2) := by
            rw [hA, hB]
            field_simp
            ring
        _ ≤ 49 * F ^ 2 * C₁ * ε ^ 2 * X ^ (2 * k + 8) * (d.β / d.m) * (8 * C₁) := by gcongr
        _ = _ := by
            rw [hQ]
            field_simp
            ring
    have hv : wNorm 4 d'.mass (fun y => (w y : ℂ) * ((S' - S) *ᵥ xI) y) ≤
        Q * wNorm (4 / 3) d'.mass xI := by
      refine tform_mixed (by positivity) hmlo' hrow hcol hQ0 hAQ fun y => ?_
      have hwy : 0 ≤ w y := by rw [hw]; have := hw0 y; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwy]
      calc w y * ‖((S' - S) *ᵥ xI) y‖ ≤ w y * ∑ z, ‖(S' - S) y z * xI z‖ := by
            gcongr
            exact norm_sum_le _ _
        _ = ∑ z, w y * (‖(S' - S) y z‖ * ‖xI z‖) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by rw [norm_mul]
        _ ≤ ∑ z, K y z * ‖xI z‖ := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases hz : z ∈ Probe.cellSet cg I
            · rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right (le_trans ?_ (hwK y z hz)) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left (hS y z) hwy
            · rw [hx0 z hz, norm_zero, mul_zero, mul_zero, mul_zero]
    -- the change of the masses
    have hr : (1 : ℝ) ≤ 1 + 2 * η := by linarith
    have hx1 := (tform_w_change hc hc' hr (fun a => (hm1 a).2)
      fun y => (w y : ℂ) * (S *ᵥ xI) y).1
    have hx2 := (tform_w_change hc hc' hr (fun a => (hm1 a).2) xI).2
    have hN0 := tform_w_nonneg (4 / 3) hc' xI
    have hsplit : (fun y => (w y : ℂ) * (S' *ᵥ xI) y) =
        fun y => (w y : ℂ) * (S *ᵥ xI) y + (w y : ℂ) * ((S' - S) *ᵥ xI) y := by
      funext y
      rw [sub_mulVec, Pi.sub_apply]
      ring
    have hr2 : (1 + 2 * η) * (Ck * (1 + 2 * η)) + Q ≤ Ck + C * ε * Real.exp (C * b) := by
      have h1 : (1 + 2 * η) * (Ck * (1 + 2 * η)) ≤ Ck + X * (6 * η) := by
        have a1 : (2 * η) * (2 * η) ≤ 1 * (2 * η) := by gcongr
        have a2 : Ck * (4 * η + (2 * η) * (2 * η)) ≤ X * (6 * η) := by
          rw [hX]
          gcongr
          linarith
        linarith
      have h2 : X * (6 * η) ≤ 18 * (ε * X ^ (k + 5)) := by
        have : X ^ 2 ≤ X ^ (k + 5) := pow_le_pow_right₀ hX1 (by omega)
        calc X * (6 * η) = 18 * (ε * X ^ 2) := by rw [hη]; ring
          _ ≤ _ := by gcongr
      have h3 : (18 + 28 * F * C₁) * (ε * X ^ (k + 5)) ≤ C * ε * Real.exp (C * b) := by
        have : 18 + 28 * F * C₁ ≤ C := by linarith
        rw [mul_assoc C]
        gcongr
      rw [hQ]
      linarith
    rw [hsplit]
    calc _ ≤ wNorm 4 d'.mass (fun y => (w y : ℂ) * (S *ᵥ xI) y) +
          wNorm 4 d'.mass (fun y => (w y : ℂ) * ((S' - S) *ᵥ xI) y) :=
          Probe.detect_wNorm_add 4 (by norm_num) d'.mass hc' _ _
      _ ≤ (1 + 2 * η) * (Ck * ((1 + 2 * η) * wNorm (4 / 3) d'.mass xI)) +
          Q * wNorm (4 / 3) d'.mass xI := by
          refine add_le_add (hx1.trans ?_) hv
          refine mul_le_mul_of_nonneg_left (hx.trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left hx2 hCk
      _ = ((1 + 2 * η) * (Ck * (1 + 2 * η)) + Q) * wNorm (4 / 3) d'.mass xI := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr2 hN0
  have hCd := hp.tform_C hs6
  rw [← hX, ← hB] at hCd
  intro S hS I x
  rcases hS with rfl | hS
  · exact hmain d.C d'.C hCd I x (hEH.2 _ (Or.inl rfl) I x)
  · rw [Set.mem_singleton_iff.1 hS]
    refine hmain d.Cᴴ d'.Cᴴ (fun a z => ?_) I x (hEH.2 _ (Or.inr rfl) I x)
    rw [conjTranspose_apply, conjTranspose_apply, ← star_sub, norm_star, tform_dist_comm]
    exact hCd z a

end AndersonEdge
