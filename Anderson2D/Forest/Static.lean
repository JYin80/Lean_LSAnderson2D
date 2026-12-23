module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pruning and the static selection of §29

One pruning step and its iteration (29.5), the maximum over contributing levels, the static
selection `𝒳_h` of §29.1 and its persistence, and the diameter bounds of paths and parts of
§29.4 and §29.5.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Forest

/-- One pruning step of §29.4: each part of `S` either keeps its vertices of
`𝒳_{h-1}`, or weighs more than `U` and loses at most `δ U`, or is eligible of weight at most
`U`; then `B(S ∖ 𝒳_h) ≤ (1 - δ)⁻¹ B(S ∖ 𝒳_{h-1}) + q_h U`. -/
theorem prune_step {α : Type*} [DecidableEq α] (S : Finset α) (B : α → ℝ) (hB : ∀ x, 0 ≤ B x)
    (parts elig : Finset (Finset α)) (hcover : parts.biUnion id = S)
    (hdisj : (parts : Set (Finset α)).PairwiseDisjoint id) (Xprev X : Finset α) (hX : X ⊆ Xprev)
    {δ U : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hcase : ∀ P ∈ parts, P ∉ elig →
      (∀ x ∈ P, x ∈ Xprev → x ∈ X) ∨
        (U < ∑ x ∈ P, B x ∧ ∑ x ∈ P with x ∈ Xprev, B x ≤ δ * U))
    (helig : ∀ P ∈ parts, P ∈ elig → ∑ x ∈ P, B x ≤ U) :
    ∑ x ∈ S with x ∉ X, B x ≤
      (1 - δ)⁻¹ * (∑ x ∈ S with x ∉ Xprev, B x) + (parts ∩ elig).card * U := by
  classical
  have _ := hX
  have hc1 : 1 ≤ (1 - δ)⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
  have hsplit : ∀ Y : Finset α, ∑ x ∈ S with x ∉ Y, B x = ∑ P ∈ parts, ∑ x ∈ P with x ∉ Y, B x := by
    intro Y
    rw [← hcover, Finset.filter_biUnion, Finset.sum_biUnion]
    · rfl
    · intro P hP Q hQ hPQ
      exact Finset.disjoint_filter_filter (hdisj hP hQ hPQ)
  have hcard : ((parts ∩ elig).card : ℝ) * U = ∑ P ∈ parts, if P ∈ elig then U else 0 := by
    rw [← Finset.filter_mem_eq_inter, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsplit X, hsplit Xprev, Finset.mul_sum, hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  have hnn : 0 ≤ ∑ x ∈ P with x ∉ Xprev, B x := Finset.sum_nonneg fun x _ => hB x
  have hbP : ∑ x ∈ P with x ∉ X, B x ≤ ∑ x ∈ P, B x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hB x
  by_cases he : P ∈ elig
  · simp only [he, ↓reduceIte]
    have := helig P hP he
    have : 0 ≤ (1 - δ)⁻¹ * ∑ x ∈ P with x ∉ Xprev, B x := mul_nonneg (by linarith) hnn
    linarith
  · simp only [he, ↓reduceIte, add_zero]
    rcases hcase P hP he with h1 | ⟨hU, hd⟩
    · have : ∑ x ∈ P with x ∉ X, B x ≤ ∑ x ∈ P with x ∉ Xprev, B x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hB x
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, fun hxp => hx.2 (h1 x hx.1 hxp)⟩
      nlinarith
    · have hsum : ∑ x ∈ P, B x =
          (∑ x ∈ P with x ∉ Xprev, B x) + ∑ x ∈ P with x ∈ Xprev, B x := by
        rw [add_comm, Finset.sum_filter_add_sum_filter_not]
      have h2 : (1 - δ) * ∑ x ∈ P, B x ≤ ∑ x ∈ P with x ∉ Xprev, B x := by
        nlinarith
      have h3 : ∑ x ∈ P, B x ≤ (1 - δ)⁻¹ * ∑ x ∈ P with x ∉ Xprev, B x := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
        linarith
      linarith

/-- First line of (29.5): `E_0 = 0` and `E_{h+1} ≤ (1 - δ)⁻¹ E_h + a_{h+1}` give
`E_J ≤ (1 - δ)^{-J} Σ_{h ≤ J} a_h`. -/
theorem prune_iterate {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (E a : ℕ → ℝ) (hE0 : E 0 = 0)
    (ha : ∀ h, 0 ≤ a h) (hrec : ∀ h, E (h + 1) ≤ (1 - δ)⁻¹ * E h + a (h + 1)) (J : ℕ) :
    E J ≤ (1 - δ)⁻¹ ^ J * ∑ h ∈ Finset.Icc 1 J, a h := by
  have hc1 : 1 ≤ (1 - δ)⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
  induction J with
  | zero => simp [hE0]
  | succ J ih =>
    have hS : 0 ≤ ∑ h ∈ Finset.Icc 1 J, a h := Finset.sum_nonneg fun h _ => ha h
    have hpow : 1 ≤ (1 - δ)⁻¹ ^ (J + 1) := one_le_pow₀ hc1
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := hrec J
    have h2 : (1 - δ)⁻¹ * E J ≤ (1 - δ)⁻¹ * ((1 - δ)⁻¹ ^ J * ∑ h ∈ Finset.Icc 1 J, a h) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h3 : a (J + 1) ≤ (1 - δ)⁻¹ ^ (J + 1) * a (J + 1) := by
      have := ha (J + 1)
      nlinarith
    calc E (J + 1) ≤ (1 - δ)⁻¹ * ((1 - δ)⁻¹ ^ J * ∑ h ∈ Finset.Icc 1 J, a h) + a (J + 1) := by
          linarith
      _ ≤ _ := by
          rw [pow_succ'] at h3 ⊢
          nlinarith

/-- Second line of (29.5), maximum over contributing levels: if `U_h ≤ μ T_h k_h`
whenever `q_h ≠ 0`, then `Σ q_h U_h ≤ μ Σ q_h T_h k_h`. -/
theorem sum_qU_le (J : ℕ) (q U Tk : ℕ → ℝ) (μ : ℝ) (hq : ∀ h, 0 ≤ q h)
    (hμ : ∀ h ∈ Finset.Icc 1 J, q h ≠ 0 → U h ≤ μ * Tk h) :
    ∑ h ∈ Finset.Icc 1 J, q h * U h ≤ μ * ∑ h ∈ Finset.Icc 1 J, q h * Tk h := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  by_cases h0 : q h = 0
  · simp [h0]
  · have := mul_le_mul_of_nonneg_left (hμ h hh h0) (hq h)
    linarith

/-! ### Static selection -/

open Classical in
/-- Weight `B(P)` of the component `P` of `x` in `G` restricted to `X`; zero off `X`. -/
def compWeight {α : Type*} [Fintype α] (G : SimpleGraph α) (X : Finset α) (B : α → ℝ) (x : α) :
    ℝ :=
  ∑ y ∈ X with ∃ (hx : x ∈ X) (hy : y ∈ X),
    (G.induce (X : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩, B y

open Classical in
/-- Static selection of §29.1: `𝒳_0 = {B > 0}`, and `𝒳_{h+1}` is the union of the
components of `G (h + 1)` on `𝒳_h` of weight greater than `θ (h + 1)` (`θ h = δ U_h`). -/
def staticSel {α : Type*} [Fintype α] (G : ℕ → SimpleGraph α) (B : α → ℝ) (θ : ℕ → ℝ) :
    ℕ → Finset α
  | 0 => Finset.univ.filter fun x => 0 < B x
  | h + 1 => (staticSel G B θ h).filter fun x =>
      θ (h + 1) < compWeight (G (h + 1)) (staticSel G B θ h) B x

/-- Persistence, §29.1: two vertices of one static part of level `h + 1` are both in
`𝒳_J` or both outside it, for every `J ≥ h + 1`. -/
theorem staticSel_mem_iff {α : Type*} [Fintype α] (G : ℕ → SimpleGraph α)
    (hG : ∀ h, 1 ≤ h → G h ≤ G (h + 1)) (B : α → ℝ) (θ : ℕ → ℝ) (h : ℕ) {x y : α}
    (hx : x ∈ staticSel G B θ h) (hy : y ∈ staticSel G B θ h)
    (hxy : ((G (h + 1)).induce (staticSel G B θ h : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (J : ℕ) (hJ : h + 1 ≤ J) :
    (x ∈ staticSel G B θ J ↔ y ∈ staticSel G B θ J) := by
  classical
  -- equal components have equal weight
  have hA : ∀ (G' : SimpleGraph α) (X : Finset α) (x y : α) (hx : x ∈ X) (hy : y ∈ X),
      (G'.induce (X : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ →
        compWeight G' X B x = compWeight G' X B y := by
    intro G' X x y hx hy hr
    unfold compWeight
    refine Finset.sum_congr (Finset.filter_congr fun z _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨hx', hz, hxz⟩
      exact ⟨hy, hz, hr.symm.trans hxz⟩
    · rintro ⟨hy', hz, hyz⟩
      exact ⟨hx, hz, hr.trans hyz⟩
  have hmono : ∀ n, G (h + 1) ≤ G (h + 1 + n) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hG (h + 1 + n) (by omega))
  have hsub : ∀ J, staticSel G B θ (J + 1) ⊆ staticSel G B θ J := by
    intro J z hz
    exact (Finset.mem_filter.mp hz).1
  have hmem : ∀ J (z : α), z ∈ staticSel G B θ (J + 1) ↔
      z ∈ staticSel G B θ J ∧ θ (J + 1) < compWeight (G (J + 1)) (staticSel G B θ J) B z := by
    intro J z
    exact Finset.mem_filter
  have hstep : ∀ J (x y : α) (hx : x ∈ staticSel G B θ J) (hy : y ∈ staticSel G B θ J),
      ((G (J + 1)).induce (staticSel G B θ J : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ →
        (x ∈ staticSel G B θ (J + 1) ↔ y ∈ staticSel G B θ (J + 1)) := by
    intro J x y hx hy hr
    rw [hmem, hmem, hA _ _ x y hx hy hr]
    exact ⟨fun hh => ⟨hy, hh.2⟩, fun hh => ⟨hx, hh.2⟩⟩
  have hle' : ∀ J', h + 1 ≤ J' → G (h + 1) ≤ G (J' + 1) := by
    intro J' hJ'
    have := hmono (J' - h)
    rwa [show h + 1 + (J' - h) = J' + 1 by omega] at this
  revert x y
  induction J, hJ using Nat.le_induction with
  | base =>
    intro x y hx hy hxy
    exact hstep h x y hx hy hxy
  | succ J hJ ih =>
    intro x y hx hy hxy
    by_cases hxJ : x ∈ staticSel G B θ J
    · have hyJ : y ∈ staticSel G B θ J := (ih hx hy hxy).1 hxJ
      refine hstep J x y hxJ hyJ ?_
      -- the walk from `x` stays in `𝒳_J` and uses edges of `G (J + 1)`
      have hwalk : ∀ b : (staticSel G B θ h : Set α),
          Relation.ReflTransGen ((G (h + 1)).induce (staticSel G B θ h : Set α)).Adj ⟨x, hx⟩ b →
            ∃ hb : (b : α) ∈ staticSel G B θ J,
              ((G (J + 1)).induce (staticSel G B θ J : Set α)).Reachable ⟨x, hxJ⟩ ⟨b, hb⟩ := by
        intro b hb
        induction hb with
        | refl => exact ⟨hxJ, SimpleGraph.Reachable.refl _⟩
        | @tail b c _ hadj ih' =>
          obtain ⟨hbJ, hr⟩ := ih'
          have hcJ : (c : α) ∈ staticSel G B θ J :=
            (ih b.property c.property (SimpleGraph.Adj.reachable hadj)).1 hbJ
          have hadj' : ((G (J + 1)).induce (staticSel G B θ J : Set α)).Adj
              ⟨b, hbJ⟩ ⟨c, hcJ⟩ := hle' J hJ hadj
          exact ⟨hcJ, hr.trans hadj'.reachable⟩
      obtain ⟨hb, hr⟩ := hwalk ⟨y, hy⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hxy)
      exact hr
    · have hyJ : y ∉ staticSel G B θ J := fun hh => hxJ ((ih hx hy hxy).2 hh)
      exact ⟨fun hh => absurd (hsub J hh) hxJ, fun hh => absurd (hsub J hh) hyJ⟩

end Anderson2D.Forest
