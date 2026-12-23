module

public import Anderson2D.Transmission.Resonant.LongEdge
public import Anderson2D.Transmission.Resonant.Commutator

/-!
# Concatenation and the shell path, §37.5.4 and §37.5.1

Long edges concatenate into a Γ-path for one pair of middle points, a geometric chain joins any
two middle points, and any two far-shell points are joined by a short path of distinct shell
points with large inverse entries on every edge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission.Resonant

open Anderson2D.Transmission

/-! ### Walks in the plane, §37.5.1 [step:W1] -/

/-- The graph on `ℤ²` whose edges join distinct points `p, q` of `J ∖ C` with
`|Γ_{pq}| ≥ τ` and `|Γ_{qp}| ≥ τ`; its paths are the paths of §37.5.1 [step:W1]. -/
def concat_graph (L : ℕ) (Γ : Matrix (punctSet L) (punctSet L) ℂ) (τ : ℝ) :
    SimpleGraph Plane where
  Adj p q := p ≠ q ∧ ∃ (hp : p ∈ punctSet L) (hq : q ∈ punctSet L), p ∉ coreSet L ∧
    q ∉ coreSet L ∧ τ ≤ ‖Γ ⟨p, hp⟩ ⟨q, hq⟩‖ ∧ τ ≤ ‖Γ ⟨q, hq⟩ ⟨p, hp⟩‖
  symm := ⟨fun _ _ ⟨hne, hp, hq, h1, h2, h3, h4⟩ => ⟨hne.symm, hq, hp, h2, h1, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `x` and `y` are joined by a walk of at most `n` edges in the graph `G`. -/
def concat_reach (G : SimpleGraph Plane) (x y : Plane) (n : ℕ) : Prop :=
  ∃ w : G.Walk x y, w.length ≤ n

/-- The ball `B(c, t)` lies in the free region `L + 1 ≤ |x|_∞ ≤ 10L - 2` of §37.5.4
[step:W4], written through the radius `|c|_∞`. -/
def concat_deep (L : ℕ) (c : Plane) (t : ℕ) : Prop :=
  L + 1 + t ≤ planeDist c 0 ∧ planeDist c 0 + t + 2 ≤ 10 * L

/-- The point of radius `|x|_∞ + t` obtained from `x` by moving a maximal coordinate
outwards, §37.5.4 [step:W4]. -/
def concat_out (x : Plane) (t : ℕ) : Plane :=
  if x.2.natAbs ≤ x.1.natAbs then (if 0 ≤ x.1 then x.1 + t else x.1 - t, x.2)
  else (x.1, if 0 ≤ x.2 then x.2 + t else x.2 - t)

/-- The point of radius `|x|_∞ - t` obtained from `x` by clamping both coordinates,
§37.5.4 [step:W4]. -/
def concat_inn (x : Plane) (t : ℕ) : Plane :=
  (max (-((planeDist x 0 : ℤ) - t)) (min x.1 ((planeDist x 0 : ℤ) - t)),
    max (-((planeDist x 0 : ℤ) - t)) (min x.2 ((planeDist x 0 : ℤ) - t)))

section Reach

variable {G : SimpleGraph Plane}

private theorem concat_reach_refl (x : Plane) (n : ℕ) : concat_reach G x x n :=
  ⟨SimpleGraph.Walk.nil, by simp⟩

private theorem concat_reach_mono {x y : Plane} {m n : ℕ} (h : concat_reach G x y m)
    (hmn : m ≤ n) : concat_reach G x y n := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans hmn⟩

private theorem concat_reach_trans {x y z : Plane} {m n : ℕ} (h₁ : concat_reach G x y m)
    (h₂ : concat_reach G y z n) : concat_reach G x z (m + n) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  exact ⟨w₁.append w₂, by rw [SimpleGraph.Walk.length_append]; omega⟩

private theorem concat_reach_symm {x y : Plane} {n : ℕ} (h : concat_reach G x y n) :
    concat_reach G y x n := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hw⟩

private theorem concat_reach_adj {x y : Plane} (h : G.Adj x y) : concat_reach G x y 1 :=
  ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by simp⟩

private theorem concat_walk_of_fun : ∀ (s : ℕ) (p : Fin (s + 1) → Plane),
    (∀ k : Fin s, G.Adj (p k.castSucc) (p k.succ)) → concat_reach G (p 0) (p (Fin.last s)) s
  | 0, p, _ => ⟨SimpleGraph.Walk.nil, by simp⟩
  | s + 1, p, h => by
    have h' : ∀ k : Fin s, G.Adj ((fun k : Fin (s + 1) => p k.succ) k.castSucc)
        ((fun k : Fin (s + 1) => p k.succ) k.succ) := by
      intro k
      have e : k.succ.castSucc = k.castSucc.succ := Fin.ext (by simp)
      have := h k.succ
      simp only [e] at this
      exact this
    obtain ⟨w, hw⟩ := concat_walk_of_fun s (fun k => p k.succ) h'
    have h0 : G.Adj (p 0) (p (0 : Fin (s + 1)).succ) := by simpa using h 0
    refine ⟨SimpleGraph.Walk.cons h0 (w.copy rfl (by simp)), ?_⟩
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
    omega

/-- Along a chain `q₀, …, q_m` whose consecutive points are joined by walks of at most `B`
edges, `q₀` and `q_m` are joined by a walk of at most `m B` edges. -/
private theorem concat_chain_sum (B : ℝ) : ∀ (m : ℕ) (q : Fin (m + 1) → Plane),
    (∀ k : Fin m, ∃ s : ℕ, (s : ℝ) ≤ B ∧ concat_reach G (q k.castSucc) (q k.succ) s) →
    ∃ s : ℕ, (s : ℝ) ≤ m * B ∧ concat_reach G (q 0) (q (Fin.last m)) s
  | 0, q, _ => ⟨0, by simp, concat_reach_refl _ _⟩
  | m + 1, q, h => by
    obtain ⟨s₁, hs₁, h₁⟩ := concat_chain_sum B m (fun k => q k.castSucc) (fun k => by
      obtain ⟨s, hs, hr⟩ := h k.castSucc
      have e : k.castSucc.succ = k.succ.castSucc := Fin.ext (by simp)
      exact ⟨s, hs, by rw [e] at hr; exact hr⟩)
    obtain ⟨s₂, hs₂, h₂⟩ := h (Fin.last m)
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · push_cast
      linarith
    · have := concat_reach_trans h₁ h₂
      simpa using this

end Reach


section Gamma

variable {L : ℕ} {Γ : Matrix (punctSet L) (punctSet L) ℂ}

/-- A Γ-path for a symmetric `Γ` is a walk of the same length in `concat_graph` at any lower
threshold. -/
private theorem concat_reach_of_path (hΓ : ∀ p q, Γ p q = Γ q p) {τ τ' : ℝ} (hτ : τ' ≤ τ)
    {x y : punctSet L} {s : ℕ}
    (h : IsGammaPath Γ τ (fun p => (p : Plane) ∉ coreSet L) x y s) :
    concat_reach (concat_graph L Γ τ') x y s := by
  obtain ⟨p, hinj, h0, hlast, hS, hE⟩ := h
  have := concat_walk_of_fun (G := concat_graph L Γ τ') s (fun k => (p k : Plane)) (fun k => by
    refine ⟨fun he => ?_, (p k.castSucc).property, (p k.succ).property, hS _, hS _, ?_, ?_⟩
    · have h1 := congrArg Fin.val (hinj (Subtype.ext he))
      simp at h1
    · exact hτ.trans (hE k)
    · rw [hΓ]
      exact hτ.trans (hE k))
  rw [h0, hlast] at this
  exact this

/-- A walk in `concat_graph` from a point outside the core contains a Γ-path of distinct points
with the same ends. -/
private theorem concat_path_of_reach {τ : ℝ} {x y : punctSet L} {n : ℕ}
    (hx : (x : Plane) ∉ coreSet L) (h : concat_reach (concat_graph L Γ τ) x y n) :
    ∃ s ≤ n, IsGammaPath Γ τ (fun p => (p : Plane) ∉ coreSet L) x y s := by
  obtain ⟨w₀, hw₀⟩ := h
  set w := w₀.bypass with hw
  have hpath : w.IsPath := w₀.bypass_isPath
  have hlen : w.length ≤ n := (w₀.length_bypass_le_length).trans hw₀
  have hmem : ∀ k ≤ w.length, w.getVert k ∈ punctSet L ∧ w.getVert k ∉ coreSet L := by
    intro k hk
    rcases Nat.lt_or_ge k w.length with hk' | hk'
    · obtain ⟨-, hp, -, hc, -⟩ := w.adj_getVert_succ hk'
      exact ⟨hp, hc⟩
    · have hkl : k = w.length := le_antisymm hk hk'
      by_cases h0 : w.length = 0
      · rw [hkl, h0, SimpleGraph.Walk.getVert_zero]
        exact ⟨x.property, hx⟩
      · obtain ⟨-, -, hq, -, hc, -⟩ := w.adj_getVert_succ (i := w.length - 1) (by omega)
        rw [show w.length - 1 + 1 = w.length by omega] at hq hc
        rw [hkl]
        exact ⟨hq, hc⟩
  refine ⟨w.length, hlen, fun k => ⟨w.getVert k, (hmem k (by omega)).1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have := hpath.getVert_injOn (Set.mem_Iic.2 (by omega : a.val ≤ w.length))
      (Set.mem_Iic.2 (by omega : b.val ≤ w.length)) (congrArg Subtype.val hab)
    exact Fin.ext this
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp [SimpleGraph.Walk.getVert_length])
  · intro k
    exact (hmem k (by omega)).2
  · intro k
    obtain ⟨-, hp, hq, -, -, hτ, -⟩ := w.adj_getVert_succ k.isLt
    simpa using hτ

end Gamma

/-! ### Geometry of the shell, §37.5.4 [step:W4] -/

private theorem concat_dist_comm (x y : Plane) : planeDist x y = planeDist y x := by
  unfold planeDist
  omega

private theorem concat_dist_tri (x y z : Plane) :
    planeDist x z ≤ planeDist x y + planeDist y z := by
  unfold planeDist
  omega

private theorem concat_dist_self (x : Plane) : planeDist x x = 0 := by
  simp [planeDist]

private theorem concat_eq_of_dist {x y : Plane} (h : planeDist x y = 0) : x = y := by
  unfold planeDist at h
  ext <;> omega

private theorem concat_mem_core {L : ℕ} {x : Plane} : x ∈ coreSet L ↔ planeDist x 0 ≤ L := by
  simp only [coreSet, Finset.mem_product, Finset.mem_Icc, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero]
  omega

private theorem concat_mem_cell {L : ℕ} {x : Plane} (h : planeDist x 0 + 1 ≤ 10 * L) :
    x ∈ cellSet L := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h
  omega

private theorem concat_cell_le {L : ℕ} {x : Plane} (h : x ∈ cellSet L) :
    planeDist x 0 ≤ 10 * L := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
  omega

private theorem concat_mem_free {L : ℕ} {x : Plane} : x ∈ freeSet L ↔ concat_deep L x 0 := by
  unfold concat_deep freeSet
  constructor
  · intro h
    have := (Finset.mem_filter.1 h).2
    omega
  · intro h
    exact Finset.mem_filter.2 ⟨concat_mem_cell (by omega), by omega⟩

private theorem concat_mem_mid {L : ℕ} {x : Plane} :
    x ∈ midSet L ↔ L + 2 ≤ planeDist x 0 ∧ planeDist x 0 + 1 ≤ 10 * L := by
  unfold midSet
  constructor
  · intro h
    exact (Finset.mem_filter.1 h).2
  · intro h
    exact Finset.mem_filter.2 ⟨concat_mem_cell h.2, h⟩

private theorem concat_mem_punct {L : ℕ} {x : Plane} (h1 : 1 ≤ planeDist x 0)
    (h2 : planeDist x 0 + 1 ≤ 10 * L) : x ∈ punctSet L := by
  simp only [punctSet, Finset.mem_erase]
  refine ⟨?_, concat_mem_cell h2⟩
  rintro rfl
  simp [planeDist] at h1

private theorem concat_mem_far {L : ℕ} {x : Plane} :
    x ∈ farShell L ↔ x ∈ cellSet L ∧ L + 2 ≤ planeDist x 0 := by
  simp only [farShell, shellSet, Finset.mem_filter, Finset.mem_sdiff, concat_mem_core]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega⟩, h2⟩

private theorem concat_mem_rim {L : ℕ} {x : Plane} (h : x ∈ cellSet L) :
    x ∈ rimSet L ↔ planeDist x 0 = 10 * L := by
  simp only [rimSet, Finset.mem_filter]
  tauto

private theorem concat_deep_mono {L : ℕ} {c : Plane} {t t' : ℕ} (h : concat_deep L c t)
    (ht : t' ≤ t) : concat_deep L c t' := by
  unfold concat_deep at *
  omega

private theorem concat_deep_free {L : ℕ} {c w : Plane} {t : ℕ} (h : concat_deep L c t)
    (hw : planeDist w c ≤ t) : w ∈ freeSet L := by
  have h1 := concat_dist_tri w c 0
  have h2 := concat_dist_tri c w 0
  rw [concat_dist_comm c w] at h2
  rw [concat_mem_free]
  unfold concat_deep at *
  omega

private theorem concat_out_norm (x : Plane) (t : ℕ) :
    planeDist (concat_out x t) 0 = planeDist x 0 + t := by
  unfold concat_out planeDist
  split_ifs <;> simp <;> omega

private theorem concat_out_dist (x : Plane) {a b : ℕ} (h : a ≤ b) :
    planeDist (concat_out x a) (concat_out x b) = b - a := by
  unfold concat_out planeDist
  split_ifs <;> simp <;> omega

private theorem concat_out_zero (x : Plane) : concat_out x 0 = x := by
  unfold concat_out
  split_ifs <;> simp

private theorem concat_out_adj (x : Plane) (a : ℕ) :
    planeAdj (concat_out x a) (concat_out x (a + 1)) := by
  unfold concat_out planeAdj
  split_ifs <;> simp

private theorem concat_inn_norm (x : Plane) {t : ℕ} (h : t ≤ planeDist x 0) :
    planeDist (concat_inn x t) 0 = planeDist x 0 - t := by
  unfold concat_inn
  unfold planeDist at *
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at *
  omega

private theorem concat_inn_dist (x : Plane) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ planeDist x 0) :
    planeDist (concat_inn x a) (concat_inn x b) ≤ b - a := by
  unfold concat_inn
  unfold planeDist at *
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at *
  omega

private theorem concat_inn_zero (x : Plane) : concat_inn x 0 = x := by
  unfold concat_inn planeDist
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Nat.cast_zero] <;> omega

/-- The ball form of the free-neighbourhood condition gives the radius form. -/
private theorem concat_deep_of_ball {L : ℕ} {c : Plane} {t : ℕ}
    (h : ∀ w : Plane, planeDist w c ≤ t → w ∈ freeSet L) : concat_deep L c t := by
  have ho := h (concat_out c t) (by
    have := concat_out_dist c (Nat.zero_le t)
    rw [concat_out_zero] at this
    rw [concat_dist_comm]
    omega)
  rw [concat_mem_free] at ho
  unfold concat_deep at ho
  rw [concat_out_norm] at ho
  refine ⟨?_, by omega⟩
  by_cases ht : t ≤ planeDist c 0
  · have hi := h (concat_inn c t) (by
      have := concat_inn_dist c (Nat.zero_le t) ht
      rw [concat_inn_zero, concat_dist_comm] at this
      omega)
    rw [concat_mem_free] at hi
    unfold concat_deep at hi
    rw [concat_inn_norm c ht] at hi
    omega
  · have hi := h 0 (by rw [concat_dist_comm]; omega)
    rw [concat_mem_free] at hi
    unfold concat_deep at hi
    simp [planeDist] at hi


private theorem concat_deep_shift {L : ℕ} {c w : Plane} {t t' : ℕ} (h : concat_deep L c t)
    (hw : planeDist w c + t' ≤ t) : concat_deep L w t' := by
  have h1 := concat_dist_tri w c 0
  have h2 := concat_dist_tri c w 0
  rw [concat_dist_comm c w] at h2
  unfold concat_deep at *
  omega

private theorem concat_l1_le (p q : Plane) :
    (p.1 - q.1).natAbs + (p.2 - q.2).natAbs ≤ 2 * planeDist p q := by
  unfold planeDist
  omega

private theorem concat_dist_diag (a : Plane) {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1)
    (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) (k : ℕ) : planeDist a (a + (σ₁ * k, σ₂ * k)) = k := by
  unfold planeDist
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp

/-! ### Lattice paths -/

/-- A lattice path from `p` to `q` inside the free region, at cost `10` per lattice step. -/
private theorem concat_lattice {G : SimpleGraph Plane} {L : ℕ}
    (hstep : ∀ p q : Plane, planeAdj p q → concat_deep L p 1 → concat_deep L q 1 →
      concat_reach G p q 10) (q : Plane) :
    ∀ m : ℕ, ∀ p : Plane, (p.1 - q.1).natAbs + (p.2 - q.2).natAbs ≤ m →
      concat_deep L q (planeDist p q + 1) → concat_reach G p q (10 * m) := by
  intro m
  induction m with
  | zero =>
    intro p hp _
    have : p = q := by ext <;> omega
    subst this
    exact concat_reach_refl _ _
  | succ m ih =>
    intro p hp hq
    by_cases hpq : p = q
    · subst hpq
      exact concat_reach_refl _ _
    set p' : Plane := if p.1 < q.1 then (p.1 + 1, p.2) else if q.1 < p.1 then (p.1 - 1, p.2)
      else if p.2 < q.2 then (p.1, p.2 + 1) else (p.1, p.2 - 1) with hp'
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra hc
      push Not at hc
      exact hpq (Prod.ext hc.1 hc.2)
    have hadj : planeAdj p p' := by
      unfold planeAdj
      rw [hp']
      split_ifs <;> simp
    have hl1 : (p'.1 - q.1).natAbs + (p'.2 - q.2).natAbs ≤ m := by
      rw [hp']
      split_ifs <;> simp <;> omega
    have hd : planeDist p' q ≤ planeDist p q := by
      unfold planeDist
      rw [hp']
      split_ifs <;> simp <;> omega
    have h1 := ih p' hl1 (concat_deep_mono hq (by omega))
    have hdp : concat_deep L p 1 := concat_deep_shift hq (le_refl _)
    have hdp' : concat_deep L p' 1 := concat_deep_shift hq (by omega)
    have := concat_reach_trans (hstep p p' hadj hdp hdp') h1
    exact concat_reach_mono this (by ring_nf; omega)

/-- The legs of §37.5.4 [step:W4]: two diagonal legs of lengths `k₁, k₂` followed by at most
one lattice step, all within distance `l = |u - v|_∞` of the start `u`. -/
private theorem concat_legs (u v : Plane) :
    ∃ (k₁ k₂ : ℕ) (σ₁ σ₂ τ₁ τ₂ : ℤ), (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
      (τ₁ = 1 ∨ τ₁ = -1) ∧ (τ₂ = 1 ∨ τ₂ = -1) ∧ k₁ ≤ planeDist u v ∧ k₂ ≤ planeDist u v ∧
      planeDist (u + (σ₁ * k₁, σ₂ * k₁)) u ≤ planeDist u v ∧
      planeDist (u + (σ₁ * k₁, σ₂ * k₁) + (τ₁ * k₂, τ₂ * k₂)) u ≤ planeDist u v ∧
      ((u + (σ₁ * k₁, σ₂ * k₁) + (τ₁ * k₂, τ₂ * k₂)).1 - v.1).natAbs +
        ((u + (σ₁ * k₁, σ₂ * k₁) + (τ₁ * k₂, τ₂ * k₂)).2 - v.2).natAbs ≤ 1 := by
  set dx := v.1 - u.1 with hdx
  set dy := v.2 - u.2 with hdy
  have hd : planeDist u v = max dx.natAbs dy.natAbs := by
    unfold planeDist
    omega
  rw [hd]
  simp only [Prod.fst_add, Prod.snd_add, planeDist]
  rcases le_or_gt dy.natAbs dx.natAbs with h | h
  · rcases le_or_gt 0 dx with h' | h'
    · refine ⟨((dx + dy) / 2).toNat, ((dx - dy) / 2).toNat, 1, 1, 1, -1, by simp, by simp,
        by simp, by simp, ?_⟩
      omega
    · refine ⟨((-dx + dy) / 2).toNat, ((-dx - dy) / 2).toNat, -1, 1, -1, -1, by simp, by simp,
        by simp, by simp, ?_⟩
      omega
  · rcases le_or_gt 0 dy with h' | h'
    · refine ⟨((dy + dx) / 2).toNat, ((dy - dx) / 2).toNat, 1, 1, -1, 1, by simp, by simp,
        by simp, by simp, ?_⟩
      omega
    · refine ⟨((-dy + dx) / 2).toNat, ((-dy - dx) / 2).toNat, 1, -1, -1, -1, by simp, by simp,
        by simp, by simp, ?_⟩
      omega


private theorem concat_dist_le_l1 (p q : Plane) :
    planeDist p q ≤ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs := by
  unfold planeDist
  omega

/-! ### The recursion on scales, §37.5.4 [step:W4] -/

/-- The recursion of §37.5.4 [step:W4]: a pair at distance `l ≤ r₀ Rⁿ` with free
`4l`-neighbourhood of its start is joined by at most `(20 r₀ + 12) 5ⁿ` edges, given unit costs
for lattice steps and one edge between the end balls of radius `k / R` of every diagonal leg of
length `k ≥ r₀` with free `2k`-neighbourhood. -/
private theorem concat_tree {G : SimpleGraph Plane} {L r₀ R : ℕ} (hr₀ : 1 ≤ r₀) (hR : 2 ≤ R)
    (hstep : ∀ p q : Plane, planeAdj p q → concat_deep L p 1 → concat_deep L q 1 →
      concat_reach G p q 10)
    (hlong : ∀ (a : Plane) (σ₁ σ₂ : ℤ) (k : ℕ), (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      r₀ ≤ k → 4 * k ≤ 10 * L → concat_deep L a (2 * k) →
      ∃ i j : Plane, R * planeDist i a ≤ k ∧ R * planeDist j (a + (σ₁ * k, σ₂ * k)) ≤ k ∧
        G.Adj i j) :
    ∀ n : ℕ, ∀ u v : Plane, concat_deep L u (4 * planeDist u v) →
      planeDist u v ≤ r₀ * R ^ n → concat_reach G u v ((20 * r₀ + 12) * 5 ^ n) := by
  have hbase : ∀ u v : Plane, concat_deep L u (4 * planeDist u v) → planeDist u v ≤ r₀ →
      concat_reach G u v (20 * r₀) := by
    intro u v hu hl
    by_cases h0 : planeDist u v = 0
    · rw [concat_eq_of_dist h0]
      exact concat_reach_refl _ _
    have := concat_lattice hstep v _ u (le_refl _)
      (concat_deep_shift hu (by rw [concat_dist_comm]; omega))
    exact concat_reach_mono this (by have := concat_l1_le u v; omega)
  intro n
  induction n with
  | zero =>
    intro u v hu hl
    exact concat_reach_mono (hbase u v hu (by simpa using hl)) (by omega)
  | succ n ih =>
    intro u v hu hl
    set l := planeDist u v with hldef
    have hP : 32 ≤ (20 * r₀ + 12) * 5 ^ n := by
      have := Nat.one_le_pow n 5 (by norm_num)
      nlinarith
    have hK : 20 * r₀ ≤ (20 * r₀ + 12) * 5 ^ n := by
      have := Nat.one_le_pow n 5 (by norm_num)
      nlinarith
    have hP5 : (20 * r₀ + 12) * 5 ^ (n + 1) = 5 * ((20 * r₀ + 12) * 5 ^ n) := by ring
    by_cases hsmall : l ≤ r₀
    · exact concat_reach_mono (hbase u v hu hsmall) (by omega)
    push Not at hsmall
    have hL : 4 * l ≤ 10 * L := by
      unfold concat_deep at hu
      omega
    have hseg : ∀ (a : Plane) (σ₁ σ₂ : ℤ) (k : ℕ), (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
        planeDist a u ≤ l → planeDist (a + (σ₁ * k, σ₂ * k)) u ≤ l → k ≤ l →
        concat_reach G a (a + (σ₁ * k, σ₂ * k)) (2 * ((20 * r₀ + 12) * 5 ^ n) + 1) := by
      intro a σ₁ σ₂ k hσ₁ hσ₂ ha ha' hk
      by_cases hkr : k < r₀
      · have hd := concat_dist_diag a hσ₁ hσ₂ k
        have := concat_lattice hstep (a + (σ₁ * k, σ₂ * k)) _ a (le_refl _)
          (concat_deep_shift hu (by rw [hd]; omega))
        refine concat_reach_mono this ?_
        have := concat_l1_le a (a + (σ₁ * k, σ₂ * k))
        rw [hd] at this
        omega
      push Not at hkr
      obtain ⟨i, j, hi, hj, hij⟩ := hlong a σ₁ σ₂ k hσ₁ hσ₂ hkr (by omega)
        (concat_deep_shift hu (by omega))
      set a' := a + (σ₁ * k, σ₂ * k) with ha'def
      have hi2 : 2 * planeDist i a ≤ k := le_trans (Nat.mul_le_mul_right _ hR) hi
      have hj2 : 2 * planeDist j a' ≤ k := le_trans (Nat.mul_le_mul_right _ hR) hj
      have hRn : r₀ * R ^ (n + 1) = R * (r₀ * R ^ n) := by ring
      have hiR : planeDist i a ≤ r₀ * R ^ n := by
        have : R * planeDist i a ≤ R * (r₀ * R ^ n) := by rw [← hRn]; omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hjR : planeDist j a' ≤ r₀ * R ^ n := by
        have : R * planeDist j a' ≤ R * (r₀ * R ^ n) := by rw [← hRn]; omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have h1 := ih a i (concat_deep_shift hu (by rw [concat_dist_comm a i]; omega))
        (by rw [concat_dist_comm]; exact hiR)
      have hja := concat_dist_tri j a' u
      have h2 := ih j a' (concat_deep_shift hu (by omega)) hjR
      have := concat_reach_trans (concat_reach_trans h1 (concat_reach_adj hij)) h2
      exact concat_reach_mono this (by omega)
    obtain ⟨k₁, k₂, σ₁, σ₂, τ₁, τ₂, hσ₁, hσ₂, hτ₁, hτ₂, hk₁, hk₂, ha₁, ha₂, hv⟩ :=
      concat_legs u v
    have s1 := hseg u σ₁ σ₂ k₁ hσ₁ hσ₂ (by rw [concat_dist_self]; omega) ha₁ hk₁
    have s2 := hseg _ τ₁ τ₂ k₂ hτ₁ hτ₂ ha₁ ha₂ hk₂
    have hdv := concat_dist_le_l1 (u + (σ₁ * k₁, σ₂ * k₁) + (τ₁ * k₂, τ₂ * k₂)) v
    have s3 := concat_lattice hstep v 1 _ hv
      (concat_deep_shift hu (by rw [concat_dist_comm v u]; omega))
    have := concat_reach_trans (concat_reach_trans s1 s2) s3
    exact concat_reach_mono this (by omega)


/-! ### The matrix side, §37.5.1 [step:W1] to §37.5.3 [step:W3] -/

private theorem concat_inv_symm {L : ℕ} {C₀ κ' Kd e : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (h : IsShellMatrix L C₀ κ' Kd e A) :
    ∀ p q, A⁻¹ p q = A⁻¹ q p := by
  intro p q
  have h1 : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, h.symm]
  have := congrFun (congrFun h1 q) p
  simpa [Matrix.transpose_apply] using this

private theorem concat_adj_norm {x y : Plane} (h : planeAdj x y) :
    planeDist y 0 ≤ planeDist x 0 + 1 ∧ planeDist x 0 ≤ planeDist y 0 + 1 := by
  unfold planeAdj at h
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
  omega

/-- Lattice steps inside the free region cost at most ten edges, §37.5.2 [step:W2]. -/
private theorem concat_shell_step {L : ℕ} {C₀ κ' Kd e : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (h : IsShellMatrix L C₀ κ' Kd e A) {τ₀ τ : ℝ}
    (hτ : τ ≤ τ₀)
    (hadj : ∀ i j : punctSet L, (i : Plane) ∈ farShell L → (j : Plane) ∈ farShell L →
      (j : Plane) ∉ rimSet L → planeAdj i j →
      ∃ s : ℕ, s ≤ 10 ∧ IsGammaPath A⁻¹ τ₀ (fun p => (p : Plane) ∉ coreSet L) i j s)
    (p q : Plane) (hpq : planeAdj p q) (hp : concat_deep L p 1) (hq : concat_deep L q 1) :
    concat_reach (concat_graph L A⁻¹ τ) p q 10 := by
  unfold concat_deep at hp hq
  have hp' : p ∈ punctSet L := concat_mem_punct (by omega) (by omega)
  have hq' : q ∈ punctSet L := concat_mem_punct (by omega) (by omega)
  have hpf : p ∈ farShell L := concat_mem_far.2 ⟨concat_mem_cell (by omega), by omega⟩
  have hqf : q ∈ farShell L := concat_mem_far.2 ⟨concat_mem_cell (by omega), by omega⟩
  have hqr : q ∉ rimSet L := by
    rw [concat_mem_rim (concat_mem_cell (by omega))]
    omega
  obtain ⟨s, hs, hpath⟩ := hadj ⟨p, hp'⟩ ⟨q, hq'⟩ hpf hqf hqr hpq
  exact concat_reach_mono (concat_reach_of_path (concat_inv_symm h) hτ hpath) hs

/-- On the free region the rows of `𝒜` are `Adj - e` and their neighbours lie in `J`. -/
private theorem concat_free_rows {L : ℕ} {C₀ κ' Kd e : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (h : IsShellMatrix L C₀ κ' Kd e A) :
    ∀ x : punctSet L, (x : Plane) ∈ freeSet L →
      (∀ y : Plane, planeAdj x y → y ∈ punctSet L) ∧
      ∀ y : punctSet L, A x y = (cellAdj (punctSet L) x y : ℂ) - if x = y then (e : ℂ) else 0 := by
  intro x hx
  have hx' := concat_mem_free.1 hx
  unfold concat_deep at hx'
  refine ⟨fun y hy => ?_, fun y => ?_⟩
  · have := concat_adj_norm hy
    exact concat_mem_punct (by omega) (by omega)
  · have hxc : (x : Plane) ∉ coreSet L := by
      rw [concat_mem_core]
      omega
    have hxcell : (x : Plane) ∈ cellSet L := concat_mem_cell (by omega)
    have hxr : (x : Plane) ∉ rimSet L := by
      rw [concat_mem_rim hxcell]
      omega
    have hxrp : (x : Plane) ∉ rimPlus L := by
      simp only [rimPlus, Finset.mem_filter, not_and, not_le]
      intro _
      omega
    obtain ⟨d, -, hrow⟩ := h.row_shell x hxc hxr
    have hdiag := h.row_free x hxc hxrp
    have hnadj : ¬ planeAdj (x : Plane) x := by
      unfold planeAdj
      simp
    have hd : (d : ℂ) = -(e : ℂ) := by
      rw [← hdiag, hrow x]
      simp [cellAdj, hnadj]
    rw [hrow y]
    split_ifs with hxy
    · rw [hd, sub_eq_add_neg]
    · simp

/-- The tree count: with `R ≥ ρ^{-2}`, `5^{⌊log_R (3L)⌋ + 1} ≤ 15 L^{log 4 / log(1/ρ)}`. -/
private theorem concat_count {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 100) {R L : ℕ}
    (hR : (1 / ρ) ^ 2 ≤ (R : ℝ)) (hL : 1 ≤ L) :
    (5 : ℝ) ^ (Nat.log R (3 * L) + 1) ≤ 15 * (L : ℝ) ^ (Real.log 4 / Real.log (1 / ρ)) := by
  set θ := Real.log 4 / Real.log (1 / ρ) with hθ
  have hρ1 : 100 < 1 / ρ := by
    rw [lt_div_iff₀ hρ]
    linarith
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ Real.log (1 / ρ) := Real.log_le_log (by norm_num) (by linarith)
  have hθ0 : 0 ≤ θ := div_nonneg (Real.log_nonneg (by norm_num)) hlog.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hlog]
    exact hlog4
  have h4 : (1 / ρ) ^ θ = 4 := by
    rw [Real.rpow_def_of_pos (by positivity), hθ, mul_div_cancel₀ _ hlog.ne',
      Real.exp_log (by norm_num)]
  have h16 : (16 : ℝ) ≤ (R : ℝ) ^ θ := by
    have e1 : ((1 / ρ) ^ 2) ^ θ = 16 := by
      rw [← Real.rpow_natCast_mul (by positivity), mul_comm,
        Real.rpow_mul_natCast (by positivity), h4]
      norm_num
    rw [← e1]
    exact Real.rpow_le_rpow (by positivity) hR hθ0
  set m := Nat.log R (3 * L) with hm
  have hRm : ((R : ℝ) ^ m) ≤ 3 * L := by
    have := Nat.pow_log_le_self R (show 3 * L ≠ 0 by omega)
    exact_mod_cast this
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h5 : (5 : ℝ) ^ m ≤ ((R : ℝ) ^ m) ^ θ := by
    calc (5 : ℝ) ^ m ≤ ((R : ℝ) ^ θ) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
      _ = ((R : ℝ) ^ m) ^ θ := by
        rw [← Real.rpow_mul_natCast hR0, mul_comm, Real.rpow_natCast_mul hR0]
  have h3 : ((R : ℝ) ^ m) ^ θ ≤ 3 * (L : ℝ) ^ θ := by
    calc ((R : ℝ) ^ m) ^ θ ≤ (3 * (L : ℝ)) ^ θ := Real.rpow_le_rpow (by positivity) hRm hθ0
      _ = (3 : ℝ) ^ θ * (L : ℝ) ^ θ := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * (L : ℝ) ^ θ := by
        gcongr
        calc (3 : ℝ) ^ θ ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
          _ = 3 := Real.rpow_one 3
  rw [pow_succ]
  linarith


/-! ### Concatenation, §37.5.4 [step:W4] -/

/-- One long edge of §37.5.3 [step:W3] in the graph of large inverse entries: a diagonal leg
of length `k ≥ r₀` with free `2k`-neighbourhood gives an edge between its end balls of radius
`k / R`. -/
private theorem concat_long_step {L R : ℕ} {C₀ κ' Kd e Cle cle : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (hA : IsShellMatrix L C₀ κ' Kd e A)
    (hR3 : 3 ≤ R) (hcle : 0 < cle) (hLc : 9 / cle < L) (hC₀ : 0 ≤ C₀)
    (H : ∀ (a : Plane) (σ₁ σ₂ : ℤ) (r : ℕ), (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      Cle * (1 + C₀) * Real.log L ≤ r →
      (∀ y : Plane, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          |(y.1 : ℝ) - a.1 - t * σ₁ * r| ≤ 2 * (1 / (R : ℝ)) * r ∧
          |(y.2 : ℝ) - a.2 - t * σ₂ * r| ≤ 2 * (1 / (R : ℝ)) * r) → y ∈ freeSet L) →
      ∃ i j : punctSet L, (planeDist i a : ℝ) ≤ 1 / (R : ℝ) * r ∧
        (planeDist j (a + (σ₁ * r, σ₂ * r)) : ℝ) ≤ 1 / (R : ℝ) * r ∧
        cle * (r : ℝ) ^ (-(2 : ℝ)) ≤ ‖A⁻¹ i j‖) :
    ∀ (a : Plane) (σ₁ σ₂ : ℤ) (k : ℕ), (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      ⌈Cle * (1 + C₀) * Real.log L⌉₊ + 1 ≤ k → 4 * k ≤ 10 * L → concat_deep L a (2 * k) →
      ∃ i j : Plane, R * planeDist i a ≤ k ∧ R * planeDist j (a + (σ₁ * k, σ₂ * k)) ≤ k ∧
        (concat_graph L A⁻¹ ((L : ℝ) ^ (-(3 + 2 * C₀)))).Adj i j := by
  intro a σ₁ σ₂ k hσ₁ hσ₂ hk hkL ha
  have hRpos : (0 : ℝ) < R := by
    have : (3 : ℝ) ≤ R := by exact_mod_cast hR3
    linarith
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hLr : (1 : ℝ) ≤ L := by
    have : 0 < (L : ℝ) := lt_trans (by positivity) hLc
    have h1 : 0 < L := by exact_mod_cast this
    exact_mod_cast h1
  have hLpos : (0 : ℝ) < L := by linarith
  have hkr : Cle * (1 + C₀) * Real.log L ≤ k := by
    have h1 := Nat.le_ceil (Cle * (1 + C₀) * Real.log L)
    have h2 : ((⌈Cle * (1 + C₀) * Real.log L⌉₊ : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (by omega : ⌈Cle * (1 + C₀) * Real.log L⌉₊ ≤ k)
    linarith
  have hc : 2 * (1 / (R : ℝ)) * k ≤ k := by
    have : 2 * (1 / (R : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hRpos]
      have : (3 : ℝ) ≤ R := by exact_mod_cast hR3
      linarith
    nlinarith
  have htube : ∀ y : Plane, (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      |(y.1 : ℝ) - a.1 - t * σ₁ * k| ≤ 2 * (1 / (R : ℝ)) * k ∧
      |(y.2 : ℝ) - a.2 - t * σ₂ * k| ≤ 2 * (1 / (R : ℝ)) * k) → y ∈ freeSet L := by
    rintro y ⟨t, ht0, ht1, h1, h2⟩
    apply concat_deep_free ha
    have htk : 0 ≤ t * k := mul_nonneg ht0 hkpos.le
    have htk' : t * k ≤ k := by nlinarith
    have e1 : |(y.1 : ℝ) - a.1| ≤ 2 * k := by
      rw [abs_le] at h1 ⊢
      rcases hσ₁ with rfl | rfl <;> push_cast at h1 <;> constructor <;> nlinarith
    have e2 : |(y.2 : ℝ) - a.2| ≤ 2 * k := by
      rw [abs_le] at h2 ⊢
      rcases hσ₂ with rfl | rfl <;> push_cast at h2 <;> constructor <;> nlinarith
    have f : ∀ z : ℤ, |(z : ℝ)| ≤ 2 * k → z.natAbs ≤ 2 * k := by
      intro z hz
      rw [abs_le] at hz
      have g1 : z ≤ ((2 * k : ℕ) : ℤ) := by
        have : (z : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have g2 : -((2 * k : ℕ) : ℤ) ≤ z := by
        have : -((2 * k : ℕ) : ℝ) ≤ (z : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have f1 := f (y.1 - a.1) (by push_cast; exact e1)
    have f2 := f (y.2 - a.2) (by push_cast; exact e2)
    unfold planeDist
    omega
  obtain ⟨i, j, hi, hj, hij⟩ := H a σ₁ σ₂ k hσ₁ hσ₂ hkr htube
  have hcast : ∀ z : ℕ, (z : ℝ) ≤ 1 / (R : ℝ) * k → R * z ≤ k := by
    intro z hz
    have : (R : ℝ) * z ≤ k := by
      have := mul_le_mul_of_nonneg_left hz hRpos.le
      rwa [show (R : ℝ) * (1 / R * k) = k by field_simp] at this
    exact_mod_cast this
  have hi' := hcast _ hi
  have hj' := hcast _ hj
  have hd := concat_dist_diag a hσ₁ hσ₂ k
  have hia : planeDist (i : Plane) a ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hi'
  have hja : planeDist (j : Plane) a ≤ 2 * k := by
    have h1 := concat_dist_tri (j : Plane) (a + (σ₁ * k, σ₂ * k)) a
    have h2 : planeDist (j : Plane) (a + (σ₁ * k, σ₂ * k)) ≤ k :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) hj'
    have h3 : planeDist (a + (σ₁ * k, σ₂ * k)) a = k := by
      rw [concat_dist_comm]
      exact hd
    omega
  have hic : (i : Plane) ∉ coreSet L := by
    have := concat_mem_free.1 (concat_deep_free (w := (i : Plane)) ha (by omega))
    unfold concat_deep at this
    rw [concat_mem_core]
    omega
  have hjc : (j : Plane) ∉ coreSet L := by
    have := concat_mem_free.1 (concat_deep_free ha hja)
    unfold concat_deep at this
    rw [concat_mem_core]
    omega
  have hne : (i : Plane) ≠ j := by
    intro hij'
    have h1 := concat_dist_tri a (i : Plane) (a + (σ₁ * k, σ₂ * k))
    rw [hd, concat_dist_comm a, hij'] at h1
    have h2 : R * k ≤ 2 * k := by
      calc R * k ≤ R * (planeDist (i : Plane) a + planeDist (j : Plane)
            (a + (σ₁ * k, σ₂ * k))) := Nat.mul_le_mul_left _ (by rw [hij'] at hi' ⊢; omega)
        _ = R * planeDist (i : Plane) a + R * planeDist (j : Plane)
            (a + (σ₁ * k, σ₂ * k)) := by ring
        _ ≤ 2 * k := by omega
    have h3 : 3 * k ≤ R * k := Nat.mul_le_mul_right _ hR3
    omega
  have hthr : (L : ℝ) ^ (-(3 + 2 * C₀)) ≤ cle * (k : ℝ) ^ (-(2 : ℝ)) := by
    have hk3 : (k : ℝ) ≤ 3 * L := by exact_mod_cast (by omega : k ≤ 3 * L)
    have e1 : (L : ℝ) ^ (-(3 + 2 * C₀)) ≤ (L : ℝ) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
    have e2 : (L : ℝ) ^ (-(3 : ℝ)) = 1 / (L : ℝ) ^ 3 := by
      rw [Real.rpow_neg hLpos.le, one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have e3 : (k : ℝ) ^ (-(2 : ℝ)) = 1 / (k : ℝ) ^ 2 := by
      rw [Real.rpow_neg hkpos.le, one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [e2] at e1
    rw [e3]
    refine e1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 : 9 ≤ cle * L := by
      rw [div_lt_iff₀ hcle] at hLc
      linarith
    have h1 : (k : ℝ) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hkpos.le hk3 2
    have h2 : 9 * (L : ℝ) ^ 2 ≤ cle * L * L ^ 2 :=
      mul_le_mul_of_nonneg_right h9 (by positivity)
    have h3 : (3 * (L : ℝ)) ^ 2 = 9 * L ^ 2 := by ring
    have h4 : cle * (L : ℝ) * L ^ 2 = cle * L ^ 3 := by ring
    linarith
  have hji : (L : ℝ) ^ (-(3 + 2 * C₀)) ≤ ‖A⁻¹ j i‖ := by
    calc (L : ℝ) ^ (-(3 + 2 * C₀)) ≤ ‖A⁻¹ i j‖ := hthr.trans hij
      _ = ‖A⁻¹ j i‖ := by rw [concat_inv_symm hA]
  have hadj : (concat_graph L A⁻¹ ((L : ℝ) ^ (-(3 + 2 * C₀)))).Adj (i : Plane) (j : Plane) :=
    ⟨hne, i.property, j.property, hic, hjc, hthr.trans hij, hji⟩
  exact ⟨(i : Plane), (j : Plane), hi', hj', hadj⟩

/-- The count of §37.5.4 [step:W4]: `(20 r₀ + 12) 5ⁿ ≤ C_ρ (1 + log L) L^{log 4 / log(1/ρ)}`
for `r₀ = ⌈C (1 + C₀) log L⌉ + 1` and `n = ⌊log_R (3L)⌋ + 1`. -/
private theorem concat_pair_count {ρ C₀ Cle : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 100)
    (hC₀ : 0 ≤ C₀) {R L s : ℕ} (hR : (1 / ρ) ^ 2 ≤ (R : ℝ)) (hL : 1 ≤ L)
    (hs : s ≤ (20 * (⌈Cle * (1 + C₀) * Real.log L⌉₊ + 1) + 12) * 5 ^ (Nat.log R (3 * L) + 1)) :
    (s : ℝ) ≤ 15 * (20 * (|Cle| * (1 + C₀)) + 52) * (1 + Real.log L) *
      (L : ℝ) ^ (Real.log 4 / Real.log (1 / ρ)) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hLr
  have hC0 : 0 ≤ |Cle| * (1 + C₀) := mul_nonneg (abs_nonneg _) (by linarith)
  have hr₀' : ((⌈Cle * (1 + C₀) * Real.log L⌉₊ + 1 : ℕ) : ℝ) ≤
      |Cle| * (1 + C₀) * Real.log L + 2 := by
    have h1 : ⌈Cle * (1 + C₀) * Real.log L⌉₊ ≤ ⌈|Cle| * (1 + C₀) * Real.log L⌉₊ := by
      apply Nat.ceil_mono
      have hX : 0 ≤ (1 + C₀) * Real.log L := mul_nonneg (by linarith) hlogL
      calc Cle * (1 + C₀) * Real.log L = Cle * ((1 + C₀) * Real.log L) := by ring
        _ ≤ |Cle| * ((1 + C₀) * Real.log L) := mul_le_mul_of_nonneg_right (le_abs_self Cle) hX
        _ = |Cle| * (1 + C₀) * Real.log L := by ring
    have h2 := Nat.ceil_lt_add_one (mul_nonneg hC0 hlogL)
    have h3 : (⌈Cle * (1 + C₀) * Real.log L⌉₊ : ℝ) ≤ ⌈|Cle| * (1 + C₀) * Real.log L⌉₊ := by
      exact_mod_cast h1
    push_cast
    linarith
  have h5 := concat_count hρ hρ' hR hL
  set r₀ : ℕ := ⌈Cle * (1 + C₀) * Real.log L⌉₊ + 1 with hr₀
  set n := Nat.log R (3 * L) + 1 with hn
  have hs' : (s : ℝ) ≤ (20 * r₀ + 12 : ℝ) * 5 ^ n := by exact_mod_cast hs
  have h1 : 20 * (|Cle| * (1 + C₀) * Real.log L + 2) + 12 ≤
      (20 * (|Cle| * (1 + C₀)) + 52) * (1 + Real.log L) := by nlinarith
  calc (s : ℝ) ≤ (20 * r₀ + 12 : ℝ) * 5 ^ n := hs'
    _ ≤ (20 * (|Cle| * (1 + C₀) * Real.log L + 2) + 12) *
        (15 * (L : ℝ) ^ (Real.log 4 / Real.log (1 / ρ))) := by
      gcongr
    _ ≤ (20 * (|Cle| * (1 + C₀)) + 52) * (1 + Real.log L) *
        (15 * (L : ℝ) ^ (Real.log 4 / Real.log (1 / ρ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- Concatenation, §37.5.4, for one pair: `x, y ∈ 𝒰` at distance `l` with the
`4l`-neighbourhood of `x` free are joined by at most
`C_ρ (1 + log L) L^{log 4 / log(1/ρ)}` edges in `Σ` with `|Γ| ≥ L^{-C₁}`. -/
theorem concat_pair (ρ C₀ κ' Kd : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 100) (hC₀ : 0 ≤ C₀)
    (hκ' : 0 < κ') (hKd : 0 ≤ Kd) :
    ∃ Cρ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (e : ℝ) (A : Matrix (punctSet L) (punctSet L) ℂ), IsShellMatrix L C₀ κ' Kd e A →
      ∀ x y : punctSet L, (x : Plane) ∈ midSet L → (y : Plane) ∈ midSet L →
      (∀ w : Plane, planeDist w x ≤ 4 * planeDist (x : Plane) y → w ∈ freeSet L) →
      ∃ s : ℕ, (s : ℝ) ≤ Cρ * (1 + Real.log L) *
          (L : ℝ) ^ (Real.log 4 / Real.log (1 / ρ)) ∧
        IsGammaPath A⁻¹ ((L : ℝ) ^ (-C₁)) (fun p => (p : Plane) ∉ coreSet L) x y s := by
  set R : ℕ := ⌈(1 / ρ) ^ 2⌉₊ with hRdef
  have hρinv : 100 < 1 / ρ := by
    rw [lt_div_iff₀ hρ]
    linarith
  have hR' : (1 / ρ) ^ 2 ≤ (R : ℝ) := Nat.le_ceil _
  have hR100 : (100 : ℝ) < R := by nlinarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hR3 : 3 ≤ R := by
    have : (3 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hρ₀ : 1 / (R : ℝ) < 1 / 100 := by
    rw [div_lt_div_iff₀ hRpos (by norm_num)]
    linarith
  obtain ⟨Cle, cle, hcle, HLE⟩ := long_edge κ' (1 / R) hκ' (by positivity) hρ₀
  obtain ⟨L₁, HA⟩ := shell_adjacent_path C₀ κ' Kd hC₀ hκ' hKd
  refine ⟨15 * (20 * (|Cle| * (1 + C₀)) + 52), 3 + 2 * C₀,
    max (max L₁ 2) (⌈9 / cle⌉₊ + 1), ?_⟩
  intro L hL e A hA x y hx _ hball
  have hL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLc : 9 / cle < L := by
    have h1 : ⌈9 / cle⌉₊ + 1 ≤ L := le_trans (le_max_right _ _) hL
    have h2 : 9 / cle ≤ (⌈9 / cle⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈9 / cle⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτ₀ : (L : ℝ) ^ (-(3 + 2 * C₀)) ≤ (L : ℝ) ^ (-(2 + 2 * C₀)) :=
    Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
  have hstep := concat_shell_step hA hτ₀ (HA L hL₁ e A hA)
  have hFV : freeSet L ⊆ punctSet L := by
    intro w hw
    have := concat_mem_free.1 hw
    unfold concat_deep at this
    exact concat_mem_punct (by omega) (by omega)
  have hlong := concat_long_step hA hR3 hcle hLc hC₀ (HLE C₀ hC₀ L hL2 e hA.energy (punctSet L)
    (freeSet L) A hFV hA.symm hA.unit hA.norm_le hA.inv_norm_le (concat_free_rows hA))
  have hdeep : concat_deep L x (4 * planeDist (x : Plane) y) := concat_deep_of_ball hball
  have hRn : planeDist (x : Plane) y ≤
      (⌈Cle * (1 + C₀) * Real.log L⌉₊ + 1) * R ^ (Nat.log R (3 * L) + 1) := by
    have h1 : 3 * L < R ^ (Nat.log R (3 * L) + 1) :=
      Nat.lt_pow_succ_log_self (show 1 < R by omega) (3 * L)
    have h2 : R ^ (Nat.log R (3 * L) + 1) ≤
        (⌈Cle * (1 + C₀) * Real.log L⌉₊ + 1) * R ^ (Nat.log R (3 * L) + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    unfold concat_deep at hdeep
    omega
  have hreach := concat_tree (by omega) (by omega : 2 ≤ R) hstep hlong _ x y hdeep hRn
  have hxc : (x : Plane) ∉ coreSet L := by
    rw [concat_mem_core]
    have := (concat_mem_mid.1 hx).1
    omega
  obtain ⟨s, hs, hpath⟩ := concat_path_of_reach hxc hreach
  exact ⟨s, concat_pair_count hρ hρ' hC₀ hR' (by omega) hs, hpath⟩


/-! ### The geometric chain, §37.5.4 [step:W4] -/

/-- The graph on `ℤ²` of the moves of §37.5.4 [step:W4] inside `𝒰`: lattice steps, and pairs
`q, q'` at distance `d` whose `4d`-neighbourhoods both lie in the free region. -/
def concat_midGraph (L : ℕ) : SimpleGraph Plane where
  Adj p q := p ≠ q ∧ p ∈ midSet L ∧ q ∈ midSet L ∧
    (planeAdj p q ∨
      (concat_deep L p (4 * planeDist p q) ∧ concat_deep L q (4 * planeDist p q)))
  symm := ⟨fun p q ⟨hne, hp, hq, h⟩ => ⟨hne.symm, hq, hp, by
    rcases h with h | ⟨h1, h2⟩
    · left
      unfold planeAdj at h ⊢
      omega
    · right
      rw [concat_dist_comm q p]
      exact ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem concat_mid_near {L : ℕ} {p q : Plane} (hp : p ∈ midSet L) (hq : q ∈ midSet L)
    (h : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs ≤ 1) :
    concat_reach (concat_midGraph L) p q 1 := by
  by_cases hpq : p = q
  · subst hpq
    exact concat_reach_refl _ _
  · have h1 : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra hc
      push Not at hc
      exact hpq (Prod.ext hc.1 hc.2)
    exact concat_reach_adj ⟨hpq, hp, hq, Or.inl (by unfold planeAdj; omega)⟩

private theorem concat_mid_pair {L : ℕ} {p q : Plane} {t : ℕ} (hne : p ≠ q)
    (hd : planeDist p q ≤ t) (hp : concat_deep L p (4 * t)) (hq : concat_deep L q (4 * t)) :
    concat_reach (concat_midGraph L) p q 1 := by
  have h1 : 1 ≤ planeDist p q := by
    by_contra hc
    exact hne (concat_eq_of_dist (by omega))
  have hp' : p ∈ midSet L := by
    rw [concat_mem_mid]
    unfold concat_deep at hp
    omega
  have hq' : q ∈ midSet L := by
    rw [concat_mem_mid]
    unfold concat_deep at hq
    omega
  exact concat_reach_adj ⟨hne, hp', hq', Or.inr ⟨concat_deep_mono hp (by omega),
    concat_deep_mono hq (by omega)⟩⟩

/-- Moves of size at most `s` along a sequence `P` give a walk from `P a` to `P T` of at most
`c j` edges when `T ≤ a + j s`. -/
private theorem concat_uniform {G : SimpleGraph Plane} (P : ℕ → Plane) (c s T a : ℕ)
    (hs : 1 ≤ s)
    (h : ∀ a' b', a ≤ a' → a' < b' → b' ≤ a' + s → b' ≤ T → concat_reach G (P a') (P b') c) :
    ∀ j a', a ≤ a' → a' ≤ T → T ≤ a' + j * s → concat_reach G (P a') (P T) (c * j) := by
  intro j
  induction j with
  | zero =>
    intro a' _ h1 h2
    have : a' = T := by omega
    subst this
    exact concat_reach_refl _ _
  | succ j ih =>
    intro a' ha h1 h2
    have hjs : (j + 1) * s = j * s + s := by ring
    have hcj : c * (j + 1) = c + c * j := by ring
    by_cases hT : T ≤ a' + s
    · by_cases he : a' = T
      · subst he
        exact concat_reach_refl _ _
      · exact concat_reach_mono (h a' T ha (by omega) hT le_rfl) (by rw [hcj]; omega)
    · have h3 := h a' (a' + s) ha (by omega) le_rfl (by omega)
      have h4 := ih (a' + s) (by omega) (by omega) (by omega)
      exact concat_reach_mono (concat_reach_trans h3 h4) (by rw [hcj])

/-- The radial moves of §37.5.4 [step:W4] along a sequence `P` with depth `g + a` at `P a`:
unit moves and moves of size `t` with `4t ≤ g + a`, `4t ≤ M` reach `P T` in at most
`c (17 + 5n + J)` edges, the depth doubling every five moves until it reaches `M`. -/
private theorem concat_line {G : SimpleGraph Plane} (P : ℕ → Plane) (c : ℕ) (g : ℤ) (M T : ℕ)
    (hg : -1 ≤ g) (hM : 4 ≤ M)
    (h : ∀ a b : ℕ, a < b → b ≤ T →
      (b = a + 1 ∨ (4 * ((b : ℤ) - a) ≤ g + a ∧ 4 * (b - a) ≤ M)) →
      concat_reach G (P a) (P b) c)
    (n J : ℕ) (hn : M ≤ 2 ^ n * 16) (hJ : T ≤ J * (M / 4)) :
    concat_reach G (P 0) (P T) (c * (17 + 5 * n + J)) := by
  have hcap : ∀ a : ℕ, a ≤ T → (M : ℤ) ≤ g + a → concat_reach G (P a) (P T) (c * J) := by
    intro a ha hMa
    exact concat_uniform P c (M / 4) T a (by omega) (fun a' b' h1 h2 h3 h4 =>
      h a' b' h2 h4 (Or.inr ⟨by omega, by omega⟩)) J a le_rfl ha (by omega)
  have phase : ∀ k a : ℕ, a ≤ T → 16 ≤ g + a → (M : ℤ) ≤ 2 ^ k * (g + a) →
      concat_reach G (P a) (P T) (c * (5 * k + J)) := by
    intro k
    induction k with
    | zero =>
      intro a ha _ hM'
      have := hcap a ha (by simpa using hM')
      simpa using this
    | succ k ih =>
      intro a ha hga hM'
      by_cases hc : (M : ℤ) ≤ g + a
      · exact concat_reach_mono (hcap a ha hc) (Nat.mul_le_mul_left c (by omega))
      push Not at hc
      set s := ((g + a) / 4).toNat with hs
      have hs4 : 4 * (s : ℤ) ≤ g + a ∧ g + a ≤ 4 * s + 3 := by omega
      have hstep : ∀ a' b', a ≤ a' → a' < b' → b' ≤ a' + s → b' ≤ T →
          concat_reach G (P a') (P b') c := fun a' b' h1 h2 h3 h4 =>
        h a' b' h2 h4 (Or.inr ⟨by omega, by omega⟩)
      by_cases hfin : T ≤ a + 5 * s
      · have := concat_uniform P c s T a (by omega) hstep 5 a le_rfl ha (by omega)
        exact concat_reach_mono this (Nat.mul_le_mul_left c (by omega))
      · have h1 := concat_uniform P c s (a + 5 * s) a (by omega) (fun a' b' h1 h2 h3 h4 =>
          hstep a' b' h1 h2 h3 (by omega)) 5 a le_rfl (by omega) (by omega)
        have hX : (0 : ℤ) ≤ 2 ^ k := by positivity
        have h5 : 2 * (g + a) ≤ g + ((a + 5 * s : ℕ) : ℤ) := by
          push_cast
          omega
        have h2 := ih (a + 5 * s) (by omega) (by push_cast; omega) (by
          calc (M : ℤ) ≤ 2 ^ (k + 1) * (g + a) := hM'
            _ = 2 ^ k * (2 * (g + a)) := by ring
            _ ≤ 2 ^ k * (g + ((a + 5 * s : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left h5 hX)
        exact concat_reach_mono (concat_reach_trans h1 h2) (le_of_eq (by ring))
  set a₀ : ℕ := min T (16 - g).toNat with ha₀
  have h1 := concat_uniform P c 1 a₀ 0 le_rfl (fun a' b' _ h2 h3 h4 =>
    h a' b' h2 (by omega) (Or.inl (by omega))) 17 0 le_rfl (by omega) (by omega)
  by_cases hT : a₀ = T
  · rw [hT] at h1
    exact concat_reach_mono h1 (Nat.mul_le_mul_left c (by omega))
  · have hX : (0 : ℤ) ≤ 2 ^ n := by positivity
    have h2 := phase n a₀ (by omega) (by omega) (by
      calc (M : ℤ) ≤ 2 ^ n * 16 := by exact_mod_cast hn
        _ ≤ 2 ^ n * (g + a₀) := mul_le_mul_of_nonneg_left (by omega) hX)
    exact concat_reach_mono (concat_reach_trans h1 h2) (le_of_eq (by ring))


/-- One inward unit move by clamping, split into two lattice moves through the point that
clamps only the first coordinate. -/
private theorem concat_inn_step (x : Plane) (a : ℕ) (ha : a + 1 ≤ planeDist x 0) :
    ((concat_inn x a).1 - (concat_inn x (a + 1)).1).natAbs +
        ((concat_inn x a).2 - (concat_inn x a).2).natAbs ≤ 1 ∧
      ((concat_inn x (a + 1)).1 - (concat_inn x (a + 1)).1).natAbs +
        ((concat_inn x a).2 - (concat_inn x (a + 1)).2).natAbs ≤ 1 ∧
      planeDist x 0 ≤ planeDist ((concat_inn x (a + 1)).1, (concat_inn x a).2) 0 + a + 1 ∧
      planeDist ((concat_inn x (a + 1)).1, (concat_inn x a).2) 0 + a ≤ planeDist x 0 := by
  unfold concat_inn
  unfold planeDist at *
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, sub_self] at *
  omega

/-- Every point of `𝒰` reaches the square `|x|_∞ = 5L` by radial moves, §37.5.4 [step:W4]. -/
private theorem concat_to_square {L : ℕ} (hL : 5 ≤ L) (x : Plane) (hx : x ∈ midSet L) :
    ∃ p : Plane, planeDist p 0 = 5 * L ∧
      concat_reach (concat_midGraph L) x p (2 * (23 + 5 * (Nat.log 2 L + 1))) := by
  have hr := concat_mem_mid.1 hx
  have hn : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  rcases le_or_gt (planeDist x 0) (5 * L) with hin | hout
  · -- outward moves
    refine ⟨concat_out x (5 * L - planeDist x 0), by rw [concat_out_norm]; omega, ?_⟩
    have := concat_line (G := concat_midGraph L) (concat_out x) 1
      ((planeDist x 0 : ℤ) - L - 1) (16 * L) (5 * L - planeDist x 0) (by omega) (by omega)
      (fun a b hab hb hc => by
        have hna := concat_out_norm x a
        have hnb := concat_out_norm x b
        rcases hc with rfl | ⟨h1, h2⟩
        · have hadj := concat_out_adj x a
          refine concat_reach_adj ⟨fun he => ?_, ?_, ?_, Or.inl hadj⟩
          · rw [he] at hadj
            unfold planeAdj at hadj
            simp at hadj
          · rw [concat_mem_mid]
            omega
          · rw [concat_mem_mid]
            omega
        · have hd := concat_out_dist x hab.le
          refine concat_mid_pair (t := b - a) (fun he => ?_) hd.le ?_ ?_
          · rw [he, concat_dist_self] at hd
            omega
          · unfold concat_deep
            omega
          · unfold concat_deep
            omega)
      (Nat.log 2 L + 1) 2 (by omega) (by omega)
    rw [concat_out_zero] at this
    exact concat_reach_mono this (by omega)
  · -- inward moves
    refine ⟨concat_inn x (planeDist x 0 - 5 * L), by rw [concat_inn_norm x (by omega)]; omega,
      ?_⟩
    have := concat_line (G := concat_midGraph L) (concat_inn x) 2
      (10 * (L : ℤ) - 2 - planeDist x 0) (4 * (L - 1)) (planeDist x 0 - 5 * L) (by omega)
      (by omega)
      (fun a b hab hb hc => by
        have hna := concat_inn_norm x (t := a) (by omega)
        have hnb := concat_inn_norm x (t := b) (by omega)
        rcases hc with rfl | ⟨h1, h2⟩
        · obtain ⟨e1, e2, e3, e4⟩ := concat_inn_step x a (by omega)
          have hm : ((concat_inn x (a + 1)).1, (concat_inn x a).2) ∈ midSet L := by
            rw [concat_mem_mid]
            omega
          have h1 := concat_mid_near (L := L) (p := concat_inn x a) (by rw [concat_mem_mid]; omega)
            hm e1
          have h2 := concat_mid_near (L := L) (q := concat_inn x (a + 1)) hm
            (by rw [concat_mem_mid]; omega) e2
          exact concat_reach_trans h1 h2
        · have hd := concat_inn_dist x hab.le (by omega)
          refine concat_reach_mono (concat_mid_pair (t := b - a) (fun he => ?_) hd ?_ ?_)
            (by norm_num)
          · rw [he] at hna
            omega
          · unfold concat_deep
            omega
          · unfold concat_deep
            omega)
      (Nat.log 2 L + 1) 6 (by omega) (by omega)
    rw [concat_inn_zero] at this
    exact concat_reach_mono this (by omega)


/-- Moves of size at most `L - 1` along one side of the square `|x|_∞ = 5L`. -/
private theorem concat_sweep {L : ℕ} (hL : 11 ≤ L) (f : ℤ → Plane)
    (hf : ∀ c : ℤ, c.natAbs ≤ 5 * L → planeDist (f c) 0 = 5 * L)
    (hfd : ∀ c c' : ℤ, planeDist (f c) (f c') = (c - c').natAbs) :
    ∀ a b : ℤ, a.natAbs ≤ 5 * L → b.natAbs ≤ 5 * L →
      concat_reach (concat_midGraph L) (f a) (f b) 11 := by
  intro a b ha hb
  wlog hab : a ≤ b generalizing a b
  · exact concat_reach_symm (this b a hb ha (by omega))
  have := concat_uniform (G := concat_midGraph L) (fun t : ℕ => f (a + t)) 1 (L - 1)
    (b - a).toNat 0 (by omega) (fun a' b' _ h2 h3 h4 => by
      have hd := hfd (a + a') (a + b')
      have h5 := hf (a + a') (by omega)
      have h6 := hf (a + b') (by omega)
      refine concat_mid_pair (t := b' - a') (fun he => ?_) (by rw [hd]; omega) ?_ ?_
      · rw [he, concat_dist_self] at hd
        omega
      · unfold concat_deep
        omega
      · unfold concat_deep
        omega) 11 0 le_rfl (by omega) (by omega)
  simp only [Nat.cast_zero, add_zero] at this
  rw [show a + ((b - a).toNat : ℤ) = b by omega] at this
  exact this

/-- Every point of the square `|x|_∞ = 5L` reaches `(5L, 0)` along the boundary. -/
private theorem concat_to_hub {L : ℕ} (hL : 11 ≤ L) (p : Plane) (hp : planeDist p 0 = 5 * L) :
    concat_reach (concat_midGraph L) p ((5 * L : ℤ), 0) 33 := by
  have sR := concat_sweep hL (fun c => ((5 * L : ℤ), c))
    (fun c hc => by unfold planeDist; simp; omega) (fun c c' => by unfold planeDist; simp)
  have sL := concat_sweep hL (fun c => (-(5 * L : ℤ), c))
    (fun c hc => by unfold planeDist; simp; omega) (fun c c' => by unfold planeDist; simp)
  have sT := concat_sweep hL (fun c => (c, (5 * L : ℤ)))
    (fun c hc => by unfold planeDist; simp; omega) (fun c c' => by unfold planeDist; simp)
  have sB := concat_sweep hL (fun c => (c, -(5 * L : ℤ)))
    (fun c hc => by unfold planeDist; simp; omega) (fun c c' => by unfold planeDist; simp)
  have hp' : (p.1 = 5 * L ∨ p.1 = -(5 * L)) ∧ p.2.natAbs ≤ 5 * L ∨
      (p.2 = 5 * L ∨ p.2 = -(5 * L)) ∧ p.1.natAbs ≤ 5 * L := by
    unfold planeDist at hp
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hp
    omega
  have h5 : ((5 * L : ℕ) : ℤ).natAbs ≤ 5 * L := by omega
  have h0 : (0 : ℤ).natAbs ≤ 5 * L := by omega
  have hm5 : (-((5 * L : ℕ) : ℤ)).natAbs ≤ 5 * L := by omega
  rcases hp' with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
  · rw [show p = ((5 * L : ℤ), p.2) from Prod.ext h1 rfl]
    exact concat_reach_mono (sR p.2 0 h2 h0) (by norm_num)
  · rw [show p = (-(5 * L : ℤ), p.2) from Prod.ext h1 rfl]
    have e1 := sL p.2 (5 * L) h2 (by omega)
    have e2 := sT (-(5 * L)) (5 * L) (by omega) (by omega)
    have e3 := sR (5 * L) 0 (by omega) h0
    exact concat_reach_trans (concat_reach_trans e1 e2) e3
  · rw [show p = (p.1, (5 * L : ℤ)) from Prod.ext rfl h1]
    have e1 := sT p.1 (5 * L) h2 (by omega)
    have e3 := sR (5 * L) 0 (by omega) h0
    exact concat_reach_mono (concat_reach_trans e1 e3) (by norm_num)
  · rw [show p = (p.1, -(5 * L : ℤ)) from Prod.ext rfl h1]
    have e1 := sB p.1 (5 * L) h2 (by omega)
    have e3 := sR (-(5 * L)) 0 (by omega) h0
    exact concat_reach_mono (concat_reach_trans e1 e3) (by norm_num)


/-- The geometric part of §37.5.4: any two points of `𝒰` are joined by a chain in `𝒰`
of at most `C (1 + log L)` steps, each a lattice step or a pair whose `4l`-neighbourhood of its
start lies in the free region. -/
theorem mid_chain : ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ x y : Plane, x ∈ midSet L →
    y ∈ midSet L → ∃ (m : ℕ) (q : Fin (m + 1) → Plane), (m : ℝ) ≤ C * (1 + Real.log L) ∧
      q 0 = x ∧ q (Fin.last m) = y ∧ (∀ k, q k ∈ midSet L) ∧
      ∀ k : Fin m, planeAdj (q k.castSucc) (q k.succ) ∨
        ∀ w : Plane, planeDist w (q k.castSucc) ≤ 4 * planeDist (q k.castSucc) (q k.succ) →
          w ∈ freeSet L := by
  refine ⟨200, 11, ?_⟩
  intro L hL x y hx hy
  obtain ⟨p, hp, hxp⟩ := concat_to_square (by omega) x hx
  obtain ⟨p', hp', hyp⟩ := concat_to_square (by omega) y hy
  have h1 := concat_reach_trans hxp (concat_to_hub (by omega) p hp)
  have h2 := concat_reach_trans hyp (concat_to_hub (by omega) p' hp')
  obtain ⟨w, hw⟩ := concat_reach_trans h1 (concat_reach_symm h2)
  refine ⟨w.length, fun k => w.getVert k, ?_, by simp, by simp, ?_, ?_⟩
  · -- the count
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hk : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log L := by
      have h1 : ((2 ^ Nat.log 2 L : ℕ) : ℝ) ≤ L := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h2
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hLr
    have hk' : (Nat.log 2 L : ℝ) ≤ 2 * Real.log L := by nlinarith
    have hw' : (w.length : ℝ) ≤ 158 + 20 * ((Nat.log 2 L : ℕ) + 1 : ℝ) := by
      have : w.length ≤ 158 + 20 * (Nat.log 2 L + 1) := by omega
      exact_mod_cast this
    linarith
  · intro k
    rcases Nat.lt_or_ge k.val w.length with hk | hk
    · exact (w.adj_getVert_succ hk).2.1
    · have : k.val = w.length := by omega
      simp only [this, SimpleGraph.Walk.getVert_length]
      exact hy
  · intro k
    obtain ⟨-, -, -, h⟩ := w.adj_getVert_succ k.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases h with h | ⟨h1, -⟩
    · exact Or.inl h
    · exact Or.inr fun w' hw' => concat_deep_free h1 hw'


/-! ### The shell path, §37.5.1 [step:W1] -/

/-- A point of `Σ'` is joined to a point of `𝒰` by at most ten edges: itself, or for a point of
`Z` its inward neighbour, by §37.5.2 [step:W2]. -/
private theorem concat_rim_in {L : ℕ} {C₀ κ' Kd e : ℝ}
    {A : Matrix (punctSet L) (punctSet L) ℂ} (hA : IsShellMatrix L C₀ κ' Kd e A) {τ₀ τ : ℝ}
    (hτ : τ ≤ τ₀)
    (hadj : ∀ i j : punctSet L, (i : Plane) ∈ farShell L → (j : Plane) ∈ farShell L →
      (j : Plane) ∉ rimSet L → planeAdj i j →
      ∃ s : ℕ, s ≤ 10 ∧ IsGammaPath A⁻¹ τ₀ (fun p => (p : Plane) ∉ coreSet L) i j s)
    (x : punctSet L) (hx : (x : Plane) ∈ farShell L) :
    ∃ x' : Plane, x' ∈ midSet L ∧ concat_reach (concat_graph L A⁻¹ τ) x x' 10 := by
  obtain ⟨hxc, hxr⟩ := concat_mem_far.1 hx
  have hx10 := concat_cell_le hxc
  by_cases hrim : planeDist (x : Plane) 0 + 1 ≤ 10 * L
  · exact ⟨x, concat_mem_mid.2 ⟨hxr, hrim⟩, concat_reach_refl _ _⟩
  obtain ⟨⟨x1, x2⟩, hxp⟩ := x
  simp only at hxc hxr hx10 hrim hx ⊢
  have hcell := hxc
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hcell
  unfold planeDist at hxr hx10 hrim
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hxr hx10 hrim
  set x' : Plane := if x1 = 10 * L then (x1 - 1, x2) else if x1 = -(10 * L) then (x1 + 1, x2)
    else if x2 = 10 * L then (x1, x2 - 1) else (x1, x2 + 1) with hx'
  have hx'n : planeDist x' 0 + 1 = 10 * L := by
    unfold planeDist
    rw [hx']
    split_ifs <;> simp <;> omega
  have hadj' : planeAdj (x1, x2) x' := by
    unfold planeAdj
    rw [hx']
    split_ifs <;> simp
  have hx'c : x' ∈ cellSet L := concat_mem_cell (by omega)
  have hx'p : x' ∈ punctSet L := concat_mem_punct (by omega) (by omega)
  have hx'f : x' ∈ farShell L := concat_mem_far.2 ⟨hx'c, by omega⟩
  have hx'r : x' ∉ rimSet L := by
    rw [concat_mem_rim hx'c]
    omega
  obtain ⟨s, hs, hpath⟩ := hadj ⟨(x1, x2), hxp⟩ ⟨x', hx'p⟩ hx hx'f hx'r hadj'
  exact ⟨x', concat_mem_mid.2 ⟨by omega, by omega⟩,
    concat_reach_mono (concat_reach_of_path (concat_inv_symm hA) hτ hpath) hs⟩

/-- The count of §37.5.1 [step:W1]: the two logarithmic factors and `L^θ` with `θ ≤ δ/2` are
absorbed into `L^δ`. -/
private theorem concat_shell_count {δ θ Cm Cρ B : ℝ} (hδ : 0 < δ) (hθ : θ ≤ δ / 2) {L m s : ℕ}
    (hL : 1 ≤ L) (hm : (m : ℝ) ≤ Cm * (1 + Real.log L))
    (hB : B ≤ 10 + |Cρ| * (1 + Real.log L) * (L : ℝ) ^ θ) (hB0 : 0 ≤ B)
    (hs : (s : ℝ) ≤ 20 + m * B) :
    (s : ℝ) ≤ (20 + 10 * |Cm| * (1 + 4 / δ) + |Cm| * |Cρ| * (1 + 4 / δ) ^ 2) * (L : ℝ) ^ δ := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLr
  set u := 1 + Real.log L with hu
  set a := 1 + 4 / δ with ha
  set v := (L : ℝ) ^ (δ / 4) with hv
  have hv1 : 1 ≤ v := Real.one_le_rpow hLr (by positivity)
  have hu0 : 0 ≤ u := by linarith
  have ha0 : 0 ≤ a := by positivity
  have hua : u ≤ a * v := by
    have h1 := Real.log_le_rpow_div (x := (L : ℝ)) (by positivity) (show 0 < δ / 4 by positivity)
    have e : v / (δ / 4) = 4 / δ * v := by field_simp
    rw [← hv, e] at h1
    have h2 : 0 ≤ 4 / δ := by positivity
    calc u = 1 + Real.log L := rfl
      _ ≤ v + 4 / δ * v := by linarith
      _ = a * v := by rw [ha]; ring
  have hθv : (L : ℝ) ^ θ ≤ v * v := by
    calc (L : ℝ) ^ θ ≤ (L : ℝ) ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le hLr hθ
      _ = v * v := by
        rw [hv, ← Real.rpow_add hLpos]
        congr 1
        ring
  have hδv : v * v * (v * v) = (L : ℝ) ^ δ := by
    rw [hv, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1
    ring
  have hv4 : v ≤ (L : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
  have hLδ : 1 ≤ (L : ℝ) ^ δ := Real.one_le_rpow hLr hδ.le
  have hm' : (m : ℝ) ≤ |Cm| * u := le_trans hm (mul_le_mul_of_nonneg_right (le_abs_self _) hu0)
  have hB' : B ≤ 10 + |Cρ| * u * (v * v) :=
    hB.trans (by gcongr)
  have h1 : (m : ℝ) * B ≤ (|Cm| * u) * (10 + |Cρ| * u * (v * v)) :=
    mul_le_mul hm' hB' hB0 (by positivity)
  have hA1 : 10 * |Cm| * u ≤ 10 * |Cm| * a * (L : ℝ) ^ δ := by
    have : u ≤ a * (L : ℝ) ^ δ := hua.trans (mul_le_mul_of_nonneg_left hv4 ha0)
    calc 10 * |Cm| * u ≤ 10 * |Cm| * (a * (L : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hA2 : |Cm| * |Cρ| * (u ^ 2 * (v * v)) ≤ |Cm| * |Cρ| * (a ^ 2 * (L : ℝ) ^ δ) := by
    have hu2 : u ^ 2 ≤ (a * v) ^ 2 := pow_le_pow_left₀ hu0 hua 2
    have : u ^ 2 * (v * v) ≤ a ^ 2 * (L : ℝ) ^ δ := by
      calc u ^ 2 * (v * v) ≤ (a * v) ^ 2 * (v * v) :=
            mul_le_mul_of_nonneg_right hu2 (by positivity)
        _ = a ^ 2 * (v * v * (v * v)) := by ring
        _ = a ^ 2 * (L : ℝ) ^ δ := by rw [hδv]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e1 : (|Cm| * u) * (10 + |Cρ| * u * (v * v)) =
      10 * |Cm| * u + |Cm| * |Cρ| * (u ^ 2 * (v * v)) := by ring
  have e2 : (20 + 10 * |Cm| * a + |Cm| * |Cρ| * a ^ 2) * (L : ℝ) ^ δ =
      20 * (L : ℝ) ^ δ + 10 * |Cm| * a * (L : ℝ) ^ δ + |Cm| * |Cρ| * (a ^ 2 * (L : ℝ) ^ δ) := by
    ring
  rw [e2]
  linarith

/-- The claim of §37.5.1: any two points of `Σ'` are joined by a path of distinct
shell points of at most `C₁ L^δ` edges with `|Γ_{ij}| ≥ L^{-C₁}` on each edge. -/
theorem shell_path (δ C₀ κ' Kd : ℝ) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) (hκ' : 0 < κ') (hKd : 0 ≤ Kd) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ (e : ℝ) (A : Matrix (punctSet L) (punctSet L) ℂ),
      IsShellMatrix L C₀ κ' Kd e A → ∀ x y : punctSet L, (x : Plane) ∈ farShell L →
      (y : Plane) ∈ farShell L → ∃ s : ℕ, (s : ℝ) ≤ C₁ * (L : ℝ) ^ δ ∧
        IsGammaPath A⁻¹ ((L : ℝ) ^ (-C₁)) (fun p => (p : Plane) ∉ coreSet L) x y s := by
  set ρ : ℝ := Real.exp (-(2 * Real.log 4 / δ + Real.log 200)) with hρdef
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl200 : 0 < Real.log 200 := Real.log_pos (by norm_num)
  have hX : 0 ≤ 2 * Real.log 4 / δ := by positivity
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ' : ρ < 1 / 100 := by
    have h1 : ρ ≤ Real.exp (-Real.log 200) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
    linarith
  have hθ : Real.log 4 / Real.log (1 / ρ) ≤ δ / 2 := by
    have hl : Real.log (1 / ρ) = 2 * Real.log 4 / δ + Real.log 200 := by
      rw [one_div, Real.log_inv, hρdef, Real.log_exp]
      ring
    rw [hl, div_le_iff₀ (by positivity)]
    have : δ / 2 * (2 * Real.log 4 / δ) = Real.log 4 := by
      field_simp
    have h2 : 0 ≤ δ / 2 * Real.log 200 := by positivity
    calc Real.log 4 = δ / 2 * (2 * Real.log 4 / δ) := this.symm
      _ ≤ δ / 2 * (2 * Real.log 4 / δ) + δ / 2 * Real.log 200 := by linarith
      _ = δ / 2 * (2 * Real.log 4 / δ + Real.log 200) := by ring
  obtain ⟨Cρ, Ccp, Lcp, HCP⟩ := concat_pair ρ C₀ κ' Kd hρ hρ' hC₀ hκ' hKd
  obtain ⟨Cm, Lm, HM⟩ := mid_chain
  obtain ⟨Ls, HS⟩ := shell_adjacent_path C₀ κ' Kd hC₀ hκ' hKd
  refine ⟨max (20 + 10 * |Cm| * (1 + 4 / δ) + |Cm| * |Cρ| * (1 + 4 / δ) ^ 2)
    (max Ccp (2 + 2 * C₀)), max (max Lcp Lm) (max Ls 1), ?_⟩
  intro L hL e A hA x y hx hy
  have hLcp : Lcp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLm : Lm ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLs : Ls ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  set C₁ := max (20 + 10 * |Cm| * (1 + 4 / δ) + |Cm| * |Cρ| * (1 + 4 / δ) ^ 2)
    (max Ccp (2 + 2 * C₀)) with hC₁
  have hτ1 : (L : ℝ) ^ (-C₁) ≤ (L : ℝ) ^ (-(2 + 2 * C₀)) :=
    Real.rpow_le_rpow_of_exponent_le hLr
      (by have := le_trans (le_max_right _ _) (le_max_right _ _ : _ ≤ C₁); linarith)
  have hτ2 : (L : ℝ) ^ (-C₁) ≤ (L : ℝ) ^ (-Ccp) :=
    Real.rpow_le_rpow_of_exponent_le hLr
      (by have := le_trans (le_max_left _ _) (le_max_right _ _ : _ ≤ C₁); linarith)
  have hadj := HS L hLs e A hA
  obtain ⟨x', hx'm, hxx'⟩ := concat_rim_in hA hτ1 hadj x hx
  obtain ⟨y', hy'm, hyy'⟩ := concat_rim_in hA hτ1 hadj y hy
  obtain ⟨m, q, hm, hq0, hql, hqm, hqs⟩ := HM L hLm x' y' hx'm hy'm
  set θ := Real.log 4 / Real.log (1 / ρ) with hθdef
  set B := max 10 (|Cρ| * (1 + Real.log L) * (L : ℝ) ^ θ) with hBdef
  have hsteps : ∀ k : Fin m, ∃ s : ℕ, (s : ℝ) ≤ B ∧
      concat_reach (concat_graph L A⁻¹ ((L : ℝ) ^ (-C₁))) (q k.castSucc) (q k.succ) s := by
    intro k
    have hp := concat_mem_mid.1 (hqm k.castSucc)
    have hq := concat_mem_mid.1 (hqm k.succ)
    have hpu : q k.castSucc ∈ punctSet L := concat_mem_punct (by omega) hp.2
    have hqu : q k.succ ∈ punctSet L := concat_mem_punct (by omega) hq.2
    rcases hqs k with hk | hk
    · have hpf : q k.castSucc ∈ farShell L := concat_mem_far.2 ⟨concat_mem_cell hp.2, hp.1⟩
      have hqf : q k.succ ∈ farShell L := concat_mem_far.2 ⟨concat_mem_cell hq.2, hq.1⟩
      have hqr : q k.succ ∉ rimSet L := by
        rw [concat_mem_rim (concat_mem_cell hq.2)]
        omega
      obtain ⟨s, hs, hpath⟩ := hadj ⟨_, hpu⟩ ⟨_, hqu⟩ hpf hqf hqr hk
      refine ⟨s, ?_, concat_reach_of_path (concat_inv_symm hA) hτ1 hpath⟩
      have : (s : ℝ) ≤ 10 := by exact_mod_cast hs
      exact this.trans (le_max_left _ _)
    · obtain ⟨s, hs, hpath⟩ := HCP L hLcp e A hA ⟨_, hpu⟩ ⟨_, hqu⟩ (hqm k.castSucc)
        (hqm k.succ) hk
      refine ⟨s, ?_, concat_reach_of_path (concat_inv_symm hA) hτ2 hpath⟩
      have h0 : 0 ≤ (1 + Real.log L) * (L : ℝ) ^ θ :=
        mul_nonneg (by linarith [Real.log_nonneg hLr]) (by positivity)
      calc (s : ℝ) ≤ Cρ * (1 + Real.log L) * (L : ℝ) ^ θ := hs
        _ = Cρ * ((1 + Real.log L) * (L : ℝ) ^ θ) := by ring
        _ ≤ |Cρ| * ((1 + Real.log L) * (L : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ = |Cρ| * (1 + Real.log L) * (L : ℝ) ^ θ := by ring
        _ ≤ B := le_max_right _ _
  obtain ⟨s, hs, hreach⟩ := concat_chain_sum B m q hsteps
  rw [hq0, hql] at hreach
  have htot := concat_reach_trans (concat_reach_trans hxx' hreach) (concat_reach_symm hyy')
  have hxcore : (x : Plane) ∉ coreSet L := by
    rw [concat_mem_core]
    have := (concat_mem_far.1 hx).2
    omega
  obtain ⟨s', hs', hpath⟩ := concat_path_of_reach hxcore htot
  refine ⟨s', ?_, hpath⟩
  have hB0 : 0 ≤ B := le_trans (by norm_num) (le_max_left _ _)
  have hB : B ≤ 10 + |Cρ| * (1 + Real.log L) * (L : ℝ) ^ θ := by
    have h0 : 0 ≤ |Cρ| * (1 + Real.log L) * (L : ℝ) ^ θ :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith [Real.log_nonneg hLr])) (by positivity)
    exact max_le (by linarith) (by linarith)
  have hs'' : (s' : ℝ) ≤ 20 + m * B := by
    have : (s' : ℝ) ≤ 10 + s + 10 := by exact_mod_cast hs'
    linarith
  have := concat_shell_count hδ hθ hL1 hm hB hB0 hs''
  refine this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))


end Anderson2D.Transmission.Resonant
