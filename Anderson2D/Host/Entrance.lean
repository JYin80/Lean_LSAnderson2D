module

public import Anderson2D.Host.Transfer
public import Anderson2D.Host.Lower

/-!
# The clip on the host and the entrance lemma

The clip (17.7) carried from the primary squares to the host, and Lemma 13: primary squares with
positive roots, the spatial bounds (17.2) and the form comparison (17.3) give the same on the host.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Host

/-! ### The form `𝒟_c` and the scale of the cover -/

section EntranceAux

variable {l : ℕ} [NeZero l]

/-- `𝒟_c(f) ≥ 0` for positive masses. -/
private theorem entrance_form_nonneg (G : CellGrid l) (c f : Site l → ℝ) (hc : ∀ a, 0 < c a) :
    0 ≤ G.form c f := by
  classical
  unfold CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

end EntranceAux

/-! ### Consecutive arcs of given lengths -/

/-- The partial sum `λ_0 + ⋯ + λ_{q−1}` of a sequence of arc lengths (Section 17.3). -/
def entrance_pre (len : ℕ → ℕ) (q : ℕ) : ℕ := ∑ i ∈ Finset.range q, len i

/-- The index of the arc holding the offset `u` among consecutive arcs of lengths
`λ_0, …, λ_{K−1}`: the largest `q < K` with `λ_0 + ⋯ + λ_{q−1} ≤ u` (Section 17.3). -/
def entrance_idx (len : ℕ → ℕ) (K u : ℕ) : ℕ :=
  Nat.findGreatest (fun q => entrance_pre len q ≤ u) (K - 1)

/-- The grid axis of `ℤ/n` made of consecutive arcs of lengths `λ_0, …, λ_{K−1}` starting at
`s₀` (Section 17.3). -/
def entrance_arc {n : ℕ} (len : ℕ → ℕ) (K : ℕ) (hK : 0 < K) (s₀ s : ZMod n) : Fin K :=
  ⟨entrance_idx len K (s - s₀).val, by
    have := Nat.findGreatest_le (P := fun q => entrance_pre len q ≤ (s - s₀).val) (K - 1)
    unfold entrance_idx
    omega⟩

/-- The `q`-th label after `c₀` on a cyclic axis with `k` arcs (Section 17.3). -/
def entrance_lab {k : ℕ} (c₀ : Fin k) (q : ℕ) : Fin k :=
  ⟨(c₀.val + q) % k, Nat.mod_lt _ (Fin.pos c₀)⟩

section EntranceArcs

/-- `Σ_{i < q + 1} λ_i = Σ_{i < q} λ_i + λ_q`. -/
private theorem entrance_pre_succ (len : ℕ → ℕ) (q : ℕ) :
    entrance_pre len (q + 1) = entrance_pre len q + len q :=
  Finset.sum_range_succ _ _

/-- The partial sums are monotone. -/
private theorem entrance_pre_mono (len : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    entrance_pre len a ≤ entrance_pre len b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- Partial sums of lengths in `[1, m]`: `q ≤ Σ_{i < q} λ_i ≤ qm`. -/
private theorem entrance_pre_bounds (len : ℕ → ℕ) {m Q : ℕ} (h : ∀ i < Q, 1 ≤ len i ∧ len i ≤ m) :
    ∀ q ≤ Q, q ≤ entrance_pre len q ∧ entrance_pre len q ≤ q * m := by
  intro q
  induction q with
  | zero => intro _; simp [entrance_pre]
  | succ q ih =>
    intro hq
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := h q (by omega)
    rw [entrance_pre_succ, Nat.succ_mul]
    omega

/-- The index of the arc of `u`: `q < K` and `Σ_{i < q} λ_i ≤ u < Σ_{i ≤ q} λ_i`. -/
private theorem entrance_idx_spec (len : ℕ → ℕ) {K u : ℕ} (hK : 0 < K)
    (hu : u < entrance_pre len K) :
    entrance_idx len K u < K ∧ entrance_pre len (entrance_idx len K u) ≤ u ∧
      u < entrance_pre len (entrance_idx len K u + 1) := by
  have h1 : entrance_idx len K u ≤ K - 1 := Nat.findGreatest_le _
  have h2 : entrance_pre len (entrance_idx len K u) ≤ u :=
    Nat.findGreatest_spec (P := fun q => entrance_pre len q ≤ u) (Nat.zero_le _)
      (by simp [entrance_pre])
  refine ⟨by omega, h2, ?_⟩
  by_cases h3 : entrance_idx len K u + 1 ≤ K - 1
  · have h4 := Nat.findGreatest_is_greatest (P := fun q => entrance_pre len q ≤ u) (n := K - 1)
      (k := entrance_idx len K u + 1) (by unfold entrance_idx; omega) h3
    simp only [not_le] at h4
    exact h4
  · have e : entrance_idx len K u + 1 = K := by omega
    rw [e]
    exact hu

/-- The arc of `u` is the unique `q` with `Σ_{i < q} λ_i ≤ u < Σ_{i ≤ q} λ_i`. -/
private theorem entrance_idx_eq (len : ℕ → ℕ) {K u q : ℕ} (hK : 0 < K)
    (hu : u < entrance_pre len K) (hq1 : entrance_pre len q ≤ u)
    (hq2 : u < entrance_pre len (q + 1)) :
    entrance_idx len K u = q := by
  obtain ⟨-, h2, h3⟩ := entrance_idx_spec len hK hu
  rcases lt_trichotomy (entrance_idx len K u) q with h | h | h
  · have := entrance_pre_mono len (show entrance_idx len K u + 1 ≤ q by omega)
    omega
  · exact h
  · have := entrance_pre_mono len (show q + 1 ≤ entrance_idx len K u by omega)
    omega

/-- `(t − a).val` is `t.val − a.val` or `l + t.val − a.val`. -/
private theorem entrance_val_sub {l : ℕ} [NeZero l] (t a : ZMod l) :
    (a.val ≤ t.val ∧ (t - a).val + a.val = t.val) ∨
      (t.val < a.val ∧ (t - a).val + a.val = t.val + l) := by
  have h := ZMod.val_add (t - a) a
  rw [sub_add_cancel] at h
  have h1 := ZMod.val_lt (t - a)
  have h2 := ZMod.val_lt a
  have h3 := ZMod.val_lt t
  rcases Nat.lt_or_ge ((t - a).val + a.val) l with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    left
    omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
    right
    omega

variable {n : ℕ} [NeZero n]

/-- The arcs of given lengths advance by `0` or `1` (mod `K`) along `ℤ/n`. -/
private theorem entrance_arc_ord (len : ℕ → ℕ) {K : ℕ} (hK : 0 < K)
    (hlen : ∀ q < K, 1 ≤ len q) (hsum : entrance_pre len K = n) (s₀ s : ZMod n) :
    (entrance_arc len K hK s₀ (s + 1)).val = (entrance_arc len K hK s₀ s).val ∨
      (entrance_arc len K hK s₀ (s + 1)).val = ((entrance_arc len K hK s₀ s).val + 1) % K := by
  simp only [entrance_arc]
  have hv : (s + 1 - s₀).val = ((s - s₀).val + 1) % n := by
    rw [show s + 1 - s₀ = (s - s₀) + 1 by ring, ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod]
  rw [hv]
  have hu := ZMod.val_lt (s - s₀)
  generalize (s - s₀).val = u at hu ⊢
  obtain ⟨a1, a2, a3⟩ := entrance_idx_spec len hK (u := u) (by omega)
  rcases Nat.lt_or_ge (u + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    by_cases h4 : u + 1 < entrance_pre len (entrance_idx len K u + 1)
    · left
      exact entrance_idx_eq len hK (by omega) (by omega) h4
    · right
      have e : u + 1 = entrance_pre len (entrance_idx len K u + 1) := by omega
      have hm1 : entrance_idx len K u + 1 < K := by
        by_contra hc
        have := entrance_pre_mono len (show K ≤ entrance_idx len K u + 1 by omega)
        omega
      rw [Nat.mod_eq_of_lt hm1]
      refine entrance_idx_eq len hK (by omega) (le_of_eq e.symm) ?_
      rw [entrance_pre_succ]
      have := hlen _ hm1
      omega
  · have e : u + 1 = n := by omega
    rw [e, Nat.mod_self]
    right
    have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel hK
    have hlast := entrance_pre_succ len (K - 1)
    rw [hK1] at hlast
    have hl1 := hlen (K - 1) (by omega)
    have hm : entrance_idx len K u = K - 1 :=
      entrance_idx_eq len hK (by omega) (by omega) (by rw [hK1]; omega)
    rw [hm, hK1, Nat.mod_self]
    have h0 := hlen 0 hK
    refine entrance_idx_eq len hK (by omega) (by simp [entrance_pre]) ?_
    rw [entrance_pre_succ]
    simp only [entrance_pre, Finset.range_zero, Finset.sum_empty, zero_add]
    omega

/-- The arc of index `q` is `[s₀ + Σ_{i < q} λ_i, s₀ + Σ_{i ≤ q} λ_i)`. -/
private theorem entrance_arc_mem (len : ℕ → ℕ) {K : ℕ} (hK : 0 < K) (hlen : ∀ q < K, 1 ≤ len q)
    (hsum : entrance_pre len K = n) (s₀ s : ZMod n) {q : ℕ} (hq : q < K) :
    (entrance_arc len K hK s₀ s).val = q ↔
      (s - (s₀ + (entrance_pre len q : ZMod n))).val < len q := by
  have hpq : entrance_pre len (q + 1) ≤ n := hsum ▸ entrance_pre_mono len (by omega)
  have hpq' := entrance_pre_succ len q
  have hlq := hlen q hq
  have hv : ((entrance_pre len q : ℕ) : ZMod n).val = entrance_pre len q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hs := entrance_val_sub (s - s₀) (entrance_pre len q : ZMod n)
  rw [hv] at hs
  rw [show s - (s₀ + (entrance_pre len q : ZMod n)) = (s - s₀) - (entrance_pre len q : ZMod n) by
    ring]
  have hu := ZMod.val_lt (s - s₀)
  simp only [entrance_arc]
  constructor
  · intro h
    obtain ⟨-, b2, b3⟩ := entrance_idx_spec len hK (u := (s - s₀).val) (by omega)
    rw [h] at b2 b3
    omega
  · intro h
    exact entrance_idx_eq len hK (by omega) (by omega) (by omega)

/-- Consecutive arcs with lengths in `[ℓ/3, ℓ]` form an axis comparable to `ℓ`. -/
private theorem entrance_arc_comparable (len : ℕ → ℕ) {K : ℕ} (hK : 0 < K)
    (hsum : entrance_pre len K = n) (s₀ : ZMod n) {ℓ : ℝ}
    (hlen : ∀ q < K, 1 ≤ len q ∧ ℓ / 3 ≤ (len q : ℝ) ∧ (len q : ℝ) ≤ ℓ) :
    ArcComparable (entrance_arc len K hK s₀) (1 / 3) 1 ℓ := by
  intro i
  obtain ⟨h1, h2, h3⟩ := hlen i i.isLt
  have hpq : entrance_pre len (i.val + 1) ≤ n := hsum ▸ entrance_pre_mono len i.isLt
  have hpq' := entrance_pre_succ len i.val
  refine ⟨s₀ + (entrance_pre len i : ZMod n), len i, by omega, by omega, fun t => ?_,
    Or.inl (by linarith), by linarith⟩
  rw [Fin.ext_iff]
  exact entrance_arc_mem len hK (fun q hq => (hlen q hq).1) hsum s₀ t i.isLt

/-! ### The arcs of a cyclically ordered axis -/

variable {l : ℕ} [NeZero l]

/-- On a cyclically ordered axis whose arcs are `[st c, st c + ln c)` with `0 < ln c < l`, the arc
after the arc of `c` starts at `st c + ln c` and carries the label `c + 1`. -/
private theorem entrance_next_arc {k : ℕ} (h : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (h (t + 1)).val = (h t).val ∨ (h (t + 1)).val = ((h t).val + 1) % k)
    (hl : 2 ≤ l) {st : Fin k → ZMod l} {ln : Fin k → ℕ} (hln0 : ∀ c, 0 < ln c)
    (hlnl : ∀ c, ln c < l) (hiff : ∀ c t, h t = c ↔ (t - st c).val < ln c) (c : Fin k) :
    (h (st c + (ln c : ZMod l))).val = (c.val + 1) % k ∧
      st (h (st c + (ln c : ZMod l))) = st c + (ln c : ZMod l) := by
  have hlv : ((ln c : ℕ) : ZMod l).val = ln c := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlnl c)]
  have hone : (1 : ZMod l).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1 : h (st c + (ln c : ZMod l)) ≠ c := by
    intro e
    have := (hiff c _).1 e
    rw [show st c + (ln c : ZMod l) - st c = (ln c : ZMod l) by ring, hlv] at this
    omega
  have h2 : h (st c + (ln c : ZMod l) - 1) = c := by
    rw [hiff, show st c + (ln c : ZMod l) - 1 - st c = (ln c : ZMod l) - 1 by ring,
      ZMod.val_sub (by rw [hone, hlv]; exact hln0 c), hone, hlv]
    have := hln0 c
    omega
  have h3 := hord (st c + (ln c : ZMod l) - 1)
  rw [sub_add_cancel, h2] at h3
  have h4 : (h (st c + (ln c : ZMod l))).val = (c.val + 1) % k := by
    rcases h3 with h3 | h3
    · exact absurd (Fin.ext h3) h1
    · exact h3
  refine ⟨h4, ?_⟩
  set t := st c + (ln c : ZMod l) with ht
  set c' := h t with hc'
  have hv : (t - st c').val < ln c' := (hiff c' t).1 rfl
  by_contra hne
  have hv0 : (t - st c').val ≠ 0 := by
    intro e
    rw [ZMod.val_eq_zero, sub_eq_zero] at e
    exact hne e.symm
  have h5 : h (t - 1) = c' := by
    rw [hiff, show t - 1 - st c' = (t - st c') - 1 by ring,
      ZMod.val_sub (by rw [hone]; omega), hone]
    omega
  rw [h2] at h5
  exact h1 h5.symm

/-- The labels `c₀ + q`: `c₀ + 0 = c₀` and `(c₀ + q) + 1 = c₀ + (q + 1)`. -/
private theorem entrance_lab_facts {k : ℕ} (c₀ : Fin k) (q : ℕ) :
    entrance_lab c₀ 0 = c₀ ∧ ((entrance_lab c₀ q).val + 1) % k = (entrance_lab c₀ (q + 1)).val := by
  refine ⟨Fin.ext ?_, ?_⟩
  · simp [entrance_lab, Nat.mod_eq_of_lt c₀.isLt]
  · simp only [entrance_lab]
    rw [Nat.mod_add_mod, add_assoc]

/-- The cyclic distance between the labels `c₀ + q` and `c₀ + q'` is at most `q' − q`. -/
private theorem entrance_lab_dist {k : ℕ} (c₀ : Fin k) {q q' : ℕ} (hqq : q ≤ q') :
    finDist (entrance_lab c₀ q) (entrance_lab c₀ q') ≤ q' - q ∧
      finDist (entrance_lab c₀ q') (entrance_lab c₀ q) ≤ q' - q := by
  have hk : 0 < k := Fin.pos c₀
  have : NeZero k := ⟨by omega⟩
  set d : Fin k := ⟨(q' - q) % k, Nat.mod_lt _ hk⟩ with hd
  have e : entrance_lab c₀ q' = entrance_lab c₀ q + d := by
    apply Fin.ext
    rw [Fin.val_add]
    simp only [entrance_lab, hd]
    rw [← Nat.add_mod]
    congr 1
    omega
  have e' : entrance_lab c₀ q' - entrance_lab c₀ q = d := sub_eq_of_eq_add' e
  have hdv : d.val ≤ q' - q := Nat.mod_le _ _
  unfold finDist
  rw [e']
  exact ⟨(min_le_right _ _).trans hdv, (min_le_left _ _).trans hdv⟩

/-- On a cyclically ordered axis, the arcs of the labels `c₀, c₀ + 1, c₀ + 2, …` are consecutive:
the arc of `c₀ + q` starts at `st c₀ + Σ_{i < q} ln(c₀ + i)`. -/
private theorem entrance_lab_start {k : ℕ} (h : ZMod l → Fin k)
    (hord : ∀ t : ZMod l, (h (t + 1)).val = (h t).val ∨ (h (t + 1)).val = ((h t).val + 1) % k)
    (hl : 2 ≤ l) {st : Fin k → ZMod l} {ln : Fin k → ℕ} (hln0 : ∀ c, 0 < ln c)
    (hlnl : ∀ c, ln c < l) (hiff : ∀ c t, h t = c ↔ (t - st c).val < ln c) (c₀ : Fin k) :
    ∀ q : ℕ, st (entrance_lab c₀ q) =
      st c₀ + (entrance_pre (fun i => ln (entrance_lab c₀ i)) q : ZMod l) := by
  intro q
  induction q with
  | zero => simp [entrance_pre, (entrance_lab_facts c₀ 0).1]
  | succ q ih =>
    obtain ⟨h1, h2⟩ := entrance_next_arc h hord hl hln0 hlnl hiff (entrance_lab c₀ q)
    have e : h (st (entrance_lab c₀ q) + (ln (entrance_lab c₀ q) : ZMod l)) =
        entrance_lab c₀ (q + 1) := by
      apply Fin.ext
      rw [h1]
      exact (entrance_lab_facts c₀ q).2
    rw [e] at h2
    rw [h2, ih, entrance_pre_succ]
    push_cast
    ring

omit [NeZero n] [NeZero l] in
/-- Filling an axis of length `n` after arcs of total length `W ≤ n − p` with
`max(⌊(n − W)/p⌋, 1)` arcs of length `p`, the last one running up to `n`: the total is `n`, the
first partial sums are unchanged, and the new arcs have lengths in `[p, 2p − 1]`. -/
private theorem entrance_fill (len len' : ℕ → ℕ) {m₀ W n p cnt : ℕ}
    (hW : entrance_pre len m₀ = W) (hp : 0 < p) (hWn : W + p ≤ n)
    (hcnt : cnt = max ((n - W) / p) 1)
    (hlen' : ∀ i, len' i = if i < m₀ then len i else
      if i + 1 < m₀ + cnt then p else (n - W) - (cnt - 1) * p) :
    1 ≤ cnt ∧ entrance_pre len' (m₀ + cnt) = n ∧
      (∀ q ≤ m₀, entrance_pre len' q = entrance_pre len q) ∧
      ∀ i, m₀ ≤ i → i < m₀ + cnt → p ≤ len' i ∧ len' i + 1 ≤ 2 * p := by
  have hdiv : 1 ≤ (n - W) / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hc : cnt = (n - W) / p := by rw [hcnt]; exact max_eq_left hdiv
  have a1 := Nat.lt_div_mul_add (a := n - W) hp
  have a2 := Nat.div_mul_le_self (n - W) p
  rw [← hc] at a1 a2
  have hcp : (cnt - 1) * p + p = cnt * p := by
    rw [Nat.sub_mul, one_mul]
    have : p ≤ cnt * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have hpre : ∀ q ≤ m₀, entrance_pre len' q = entrance_pre len q := by
    intro q hq
    unfold entrance_pre
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hlen', ite_eq_left (by omega)]
  have hfill : ∀ j, j + 1 ≤ cnt → entrance_pre len' (m₀ + j) = W + j * p := by
    intro j
    induction j with
    | zero => intro _; simp [hpre m₀ le_rfl, hW]
    | succ j ih =>
      intro hj
      rw [show m₀ + (j + 1) = (m₀ + j) + 1 by ring, entrance_pre_succ, ih (by omega), hlen',
        ite_eq_right (by omega), ite_eq_left (by omega)]
      ring
  refine ⟨by omega, ?_, hpre, fun i hi1 hi2 => ?_⟩
  · have h1 := hfill (cnt - 1) (by omega)
    have h2 := entrance_pre_succ len' (m₀ + (cnt - 1))
    rw [show m₀ + (cnt - 1) + 1 = m₀ + cnt by omega, h1, hlen', ite_eq_right (by omega),
      ite_eq_right (by omega)] at h2
    rw [h2]
    omega
  · rw [hlen', ite_eq_right (by omega)]
    split_ifs <;> omega

omit [NeZero n] [NeZero l] in
/-- `ℓ/3 ≤ ⌈ℓ/3⌉`, `2⌈ℓ/3⌉ ≤ ℓ + 1` and `1 ≤ ⌈ℓ/3⌉` for `ℓ ≥ 1`. -/
private theorem entrance_ceil {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ℓ / 3 ≤ (⌈ℓ / 3⌉₊ : ℝ) ∧ 2 * (⌈ℓ / 3⌉₊ : ℝ) ≤ ℓ + 1 ∧ 1 ≤ ⌈ℓ / 3⌉₊ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'⟩
  rcases le_or_gt ℓ 3 with h | h
  · have h1 : ⌈ℓ / 3⌉₊ ≤ 1 := Nat.ceil_le.2 (by norm_num; linarith)
    have h2 : (⌈ℓ / 3⌉₊ : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  · have := Nat.ceil_lt_add_one (show 0 ≤ ℓ / 3 by linarith)
    linarith

omit [NeZero n] [NeZero l] in
/-- The transplanted axis (Section 17.3): the `2Q + 1` arcs of a cyclically ordered axis `h` of
`ℤ/L` comparable to `ℓ ∈ [1, L)` around the arc of `t₀` (the arc of `t₀` being the `Q`-th) fill
`[a₀, a₀ + W)` with `W ≤ D`. Carried to `ℤ/n` by a map `φ` that translates near `t₀`, and
completed by arcs of lengths in `[ℓ/3, ℓ]`, they give a cyclically ordered axis of `ℤ/n`
comparable to `ℓ` whose first `2Q + 1` arcs are the images of those of `h`. -/
private theorem entrance_axis {L n k : ℕ} [NeZero L] [NeZero n] (h : ZMod L → Fin k)
    (hord : ∀ t : ZMod L, (h (t + 1)).val = (h t).val ∨ (h (t + 1)).val = ((h t).val + 1) % k)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hA : ArcComparable h (1 / 3) 1 ℓ)
    {Q D : ℕ} (hQ : 1 ≤ Q) (hD : (2 * Q + 1) * ⌊ℓ⌋₊ ≤ D) (hDn : 2 * D ≤ n)
    (φ : ZMod L → ZMod n) (t₀ : ZMod L)
    (hφ : ∀ j u : ℕ, j ≤ D → u ≤ D →
      φ (t₀ - (j : ZMod L) + (u : ZMod L)) = φ (t₀ - (j : ZMod L)) + (u : ZMod n)) :
    ∃ (K : ℕ) (hh : ZMod n → Fin K) (a₀ : ZMod L) (W : ℕ) (lab : ℕ → Fin k),
      W ≤ D ∧ 2 * Q + 2 ≤ K ∧
      (∀ s : ZMod n, (hh (s + 1)).val = (hh s).val ∨ (hh (s + 1)).val = ((hh s).val + 1) % K) ∧
      ArcComparable hh (1 / 3) 1 ℓ ∧
      (∀ u < W, (hh (φ (a₀ + (u : ZMod L)))).val < 2 * Q + 1 ∧
        h (a₀ + (u : ZMod L)) = lab (hh (φ (a₀ + (u : ZMod L)))).val) ∧
      (∀ t q, q < 2 * Q + 1 → h t = lab q →
        ∃ u < W, t = a₀ + (u : ZMod L) ∧ (hh (φ (a₀ + (u : ZMod L)))).val = q) ∧
      (∀ s, (hh s).val < 2 * Q + 1 → ∃ u < W, s = φ (a₀ + (u : ZMod L))) ∧
      (∀ q q', q ≤ q' → finDist (lab q) (lab q') ≤ q' - q ∧
        finDist (lab q') (lab q) ≤ q' - q) ∧
      (∃ u₀, 1 ≤ u₀ ∧ u₀ + 1 < W ∧ t₀ = a₀ + (u₀ : ZMod L) ∧ (hh (φ t₀)).val = Q) := by
  classical
  choose st ln hln0 hlnL hiff hlo hhi using hA
  have hL1 : (1 : ℝ) < L := lt_of_le_of_lt hℓ hℓL
  have hL2 : 2 ≤ L := by
    have : 1 < L := by exact_mod_cast hL1
    omega
  have hlnl : ∀ c, ln c < L := fun c => by
    have h1 : (ln c : ℝ) < L := by linarith [hhi c]
    exact_mod_cast h1
  have hlnf : ∀ c, ln c ≤ ⌊ℓ⌋₊ := fun c => Nat.le_floor (by linarith [hhi c])
  have hln3 : ∀ c, ℓ / 3 ≤ (ln c : ℝ) := fun c => by
    rcases hlo c with h1 | h1
    · linarith
    · exact absurd h1 (hlnl c).ne
  have hk : 0 < k := Fin.pos (h t₀)
  have : NeZero k := ⟨by omega⟩
  -- the labels `c₀ + q`, with `c₀ + Q` the label of `t₀`
  obtain ⟨d, hd⟩ : ∃ d : Fin k, d = ⟨Q % k, Nat.mod_lt _ hk⟩ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin k, c₀ = h t₀ - d := ⟨_, rfl⟩
  have hlabQ : entrance_lab c₀ Q = h t₀ := by
    have e : (c₀ + d).val = (h t₀).val := by rw [hc₀, sub_add_cancel]
    rw [Fin.val_add, hd, Nat.add_mod_mod] at e
    exact Fin.ext e
  obtain ⟨lenh, hlenh⟩ : ∃ f : ℕ → ℕ, f = fun i => ln (entrance_lab c₀ i) := ⟨_, rfl⟩
  have hlenh' : ∀ i, lenh i = ln (entrance_lab c₀ i) := fun i => by rw [hlenh]
  have hst : ∀ q, st (entrance_lab c₀ q) = st c₀ + (entrance_pre lenh q : ZMod L) := by
    intro q
    rw [hlenh]
    exact entrance_lab_start h hord hL2 hln0 hlnl hiff c₀ q
  have hlenb : ∀ i < 2 * Q + 2, 1 ≤ lenh i ∧ lenh i ≤ ⌊ℓ⌋₊ := fun i _ => by
    rw [hlenh']
    exact ⟨hln0 _, hlnf _⟩
  have hpb := entrance_pre_bounds lenh hlenb
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = entrance_pre lenh (2 * Q + 1) := ⟨_, rfl⟩
  have hW1 := hpb (2 * Q + 1) (by omega)
  rw [← hW] at hW1
  have hfl : ⌊ℓ⌋₊ ≤ (2 * Q + 1) * ⌊ℓ⌋₊ := Nat.le_mul_of_pos_left _ (by omega)
  have hWD : W ≤ D := by omega
  -- the filling arcs
  obtain ⟨hp1, hp2, hp0⟩ := entrance_ceil hℓ
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = ⌈ℓ / 3⌉₊ := ⟨_, rfl⟩
  rw [← hp] at hp1 hp2 hp0
  have hpℓ : p ≤ ⌊ℓ⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ℕ, cnt = max ((n - W) / p) 1 := ⟨_, rfl⟩
  obtain ⟨len', hlen'⟩ : ∃ len' : ℕ → ℕ, ∀ i, len' i = if i < 2 * Q + 1 then lenh i else
      if i + 1 < 2 * Q + 1 + cnt then p else (n - W) - (cnt - 1) * p := ⟨_, fun _ => rfl⟩
  obtain ⟨hcnt1, hsum, hpre, hlast⟩ :=
    entrance_fill lenh len' hW.symm (by omega) (by omega) hcnt hlen'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * Q + 1 + cnt := ⟨_, rfl⟩
  rw [← hK] at hsum
  have hK0 : 0 < K := by omega
  have hlenK : ∀ q < K, 1 ≤ len' q ∧ ℓ / 3 ≤ (len' q : ℝ) ∧ (len' q : ℝ) ≤ ℓ := by
    intro q hq
    by_cases hq' : q < 2 * Q + 1
    · rw [hlen', ite_eq_left hq', hlenh']
      exact ⟨hln0 _, hln3 _, by linarith [hhi (entrance_lab c₀ q)]⟩
    · obtain ⟨b1, b2⟩ := hlast q (by omega) (by omega)
      have b1' : (p : ℝ) ≤ len' q := by exact_mod_cast b1
      have b2' : (len' q : ℝ) + 1 ≤ 2 * p := by exact_mod_cast b2
      exact ⟨by omega, by linarith, by linarith⟩
  -- the transplanted axis
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ZMod L, a₀ = st c₀ := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ZMod n, s₀ = φ a₀ := ⟨_, rfl⟩
  have hpreW : ∀ q ≤ 2 * Q + 1, entrance_pre lenh q ≤ W := fun q hq => by
    rw [hW]
    exact entrance_pre_mono _ hq
  -- `t₀` in the arc of `c₀ + Q`
  have hv₀ := (hiff (entrance_lab c₀ Q) t₀).1 hlabQ.symm
  obtain ⟨v₀, hv₀def⟩ : ∃ v₀ : ℕ, v₀ = (t₀ - st (entrance_lab c₀ Q)).val := ⟨_, rfl⟩
  rw [← hv₀def, ← hlenh'] at hv₀
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℕ, u₀ = entrance_pre lenh Q + v₀ := ⟨_, rfl⟩
  have hQ1 := entrance_pre_succ lenh Q
  have hQ2 := entrance_pre_succ lenh (Q + 1)
  have hQ3 := hpreW (Q + 1 + 1) (by omega)
  have hQ4 := (hpb Q (by omega)).1
  have hQ5 := (hlenb (Q + 1) (by omega)).1
  have ht₀ : t₀ = a₀ + (u₀ : ZMod L) := by
    have e1 : t₀ = st (entrance_lab c₀ Q) + (v₀ : ZMod L) := by
      rw [hv₀def, ZMod.natCast_zmod_val]
      ring
    rw [e1, hst Q, hu₀, ha₀]
    push_cast
    ring
  have hu₀W : u₀ < W := by omega
  have ha₀' : a₀ = t₀ - (u₀ : ZMod L) := by rw [ht₀]; ring
  -- `φ` translates on `[a₀, a₀ + W)`
  have hshift : ∀ u, u < W → φ (a₀ + (u : ZMod L)) = s₀ + (u : ZMod n) := by
    intro u hu
    rw [hs₀, ha₀']
    exact hφ u₀ u (by omega) (by omega)
  have hval : ∀ u, u < W → (s₀ + (u : ZMod n) - s₀).val = u := by
    intro u hu
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hidx : ∀ u, u < W →
      (entrance_arc len' K hK0 s₀ (s₀ + (u : ZMod n))).val = entrance_idx len' K u := by
    intro u hu
    simp only [entrance_arc]
    rw [hval u hu]
  have hspec : ∀ u, u < W → entrance_idx len' K u < 2 * Q + 1 ∧
      entrance_pre lenh (entrance_idx len' K u) ≤ u ∧
      u < entrance_pre lenh (entrance_idx len' K u + 1) := by
    intro u hu
    obtain ⟨b1, b2, b3⟩ := entrance_idx_spec len' hK0 (u := u) (by omega)
    have b4 : entrance_idx len' K u < 2 * Q + 1 := by
      by_contra hc
      have := entrance_pre_mono len' (show 2 * Q + 1 ≤ entrance_idx len' K u by omega)
      rw [hpre _ le_rfl] at this
      omega
    rw [hpre _ (by omega)] at b2
    rw [hpre _ (by omega)] at b3
    exact ⟨b4, b2, b3⟩
  -- the host label on `[a₀, a₀ + W)`
  have hlabel : ∀ u q, entrance_pre lenh q ≤ u →
      u < entrance_pre lenh (q + 1) → h (a₀ + (u : ZMod L)) = entrance_lab c₀ q := by
    intro u q h1 h2
    rw [hiff, hst q, ← ha₀]
    have e : a₀ + (u : ZMod L) - (a₀ + (entrance_pre lenh q : ZMod L)) =
        ((u - entrance_pre lenh q : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h1]
      ring
    have h3 := entrance_pre_succ lenh q
    have h4 := hlnl (entrance_lab c₀ q)
    have h5 := hlenh' q
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨K, entrance_arc len' K hK0 s₀, a₀, W, entrance_lab c₀, hWD, by omega,
    entrance_arc_ord len' hK0 (fun q hq => (hlenK q hq).1) hsum s₀,
    entrance_arc_comparable len' hK0 hsum s₀ hlenK, ?_, ?_, ?_,
    fun q q' hqq => entrance_lab_dist c₀ hqq, ?_⟩
  · intro u hu
    rw [hshift u hu, hidx u hu]
    obtain ⟨b1, b2, b3⟩ := hspec u hu
    exact ⟨b1, hlabel u _ b2 b3⟩
  · intro t q hq ht
    have hv := (hiff (entrance_lab c₀ q) t).1 ht
    obtain ⟨v, hvdef⟩ : ∃ v : ℕ, v = (t - st (entrance_lab c₀ q)).val := ⟨_, rfl⟩
    rw [← hvdef, ← hlenh'] at hv
    have h3 := entrance_pre_succ lenh q
    have h4 := hpreW (q + 1) (by omega)
    refine ⟨entrance_pre lenh q + v, by omega, ?_, ?_⟩
    · have e1 : t = st (entrance_lab c₀ q) + (v : ZMod L) := by
        rw [hvdef, ZMod.natCast_zmod_val]
        ring
      rw [e1, hst q, ha₀]
      push_cast
      ring
    · rw [hshift _ (by omega), hidx _ (by omega)]
      refine entrance_idx_eq len' hK0 (by omega) ?_ ?_
      · rw [hpre _ (by omega)]
        omega
      · rw [hpre _ (by omega)]
        omega
  · intro s hs
    have hu := ZMod.val_lt (s - s₀)
    obtain ⟨b1, b2, b3⟩ := entrance_idx_spec len' hK0 (u := (s - s₀).val) (by omega)
    have hq : entrance_idx len' K (s - s₀).val < 2 * Q + 1 := hs
    have h4 := entrance_pre_mono len' (show entrance_idx len' K (s - s₀).val + 1 ≤ 2 * Q + 1 by
      omega)
    rw [hpre _ le_rfl, ← hW] at h4
    refine ⟨(s - s₀).val, by omega, ?_⟩
    rw [hshift _ (by omega), ZMod.natCast_zmod_val]
    ring
  · refine ⟨u₀, by omega, by omega, ht₀, ?_⟩
    rw [ht₀, hshift u₀ hu₀W, hidx u₀ hu₀W]
    refine entrance_idx_eq len' hK0 (by omega) ?_ ?_
    · rw [hpre _ (by omega)]
      omega
    · rw [hpre _ (by omega)]
      omega

end EntranceArcs

/-! ### Windows, translations and the transplanted grid -/

section EntranceGeom

/-- `(i − j).val` on `Fin k` is `i.val − j.val` or `k + i.val − j.val`. -/
private theorem entrance_fin_sub {k : ℕ} (i j : Fin k) :
    (j.val ≤ i.val ∧ (i - j).val + j.val = i.val) ∨
      (i.val < j.val ∧ (i - j).val + j.val = i.val + k) := by
  rcases le_or_gt j i with h | h
  · left
    have e := Fin.coe_sub_iff_le.2 h
    have : j.val ≤ i.val := h
    omega
  · right
    have e := Fin.coe_sub_iff_lt.2 h
    have : i.val < j.val := h
    have := i.isLt
    omega

/-- A label within cyclic distance `R` of the label `Q` on `Fin K`, `R ≤ Q`, `Q + R < K`, lies in
`[Q − R, Q + R]`. -/
private theorem entrance_finDist_near {K Q R : ℕ} (hRQ : R ≤ Q) (hK : Q + R < K) {i j : Fin K}
    (hj : j.val = Q) (h : finDist i j ≤ R) : i.val ≤ Q + R ∧ Q ≤ i.val + R := by
  unfold finDist at h
  have h1 := entrance_fin_sub i j
  have h2 := entrance_fin_sub j i
  have := i.isLt
  rcases le_total (i - j).val (j - i).val with h3 | h3
  · rw [min_eq_left h3] at h
    omega
  · rw [min_eq_right h3] at h
    omega

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The cyclic distance between `a + u₀` and `a + u` is at most `W` when `u₀, u < W`. -/
private theorem entrance_cyc_le (a : ZMod l) {u₀ u W : ℕ} (h₀ : u₀ < W) (h : u < W) :
    cyclicDist (a + (u₀ : ZMod l)) (a + (u : ZMod l)) ≤ W := by
  unfold cyclicDist
  rcases le_total u u₀ with h1 | h1
  · have e : a + (u₀ : ZMod l) - (a + (u : ZMod l)) = ((u₀ - u : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h1]
      ring
    rw [e, ZMod.val_natCast]
    exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  · have e : a + (u : ZMod l) - (a + (u₀ : ZMod l)) = ((u - u₀ : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h1]
      ring
    rw [e, ZMod.val_natCast]
    exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))

/-- A point at cyclic distance at most `1` from `a + u₀`, `1 ≤ u₀`, `u₀ + 1 < W ≤ l`, is
`a + u` for some `u < W`. -/
private theorem entrance_cyc_one (a s : ZMod l) {u₀ W : ℕ} (h1 : 1 ≤ u₀) (h2 : u₀ + 1 < W)
    (hW : W ≤ l) (h : cyclicDist (a + (u₀ : ZMod l)) s ≤ 1) : (s - a).val < W := by
  have hone : (1 : ZMod l).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hu₀ : ((u₀ : ℕ) : ZMod l).val = u₀ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold cyclicDist at h
  rcases le_total (a + (u₀ : ZMod l) - s).val (s - (a + (u₀ : ZMod l))).val with h3 | h3
  · rw [min_eq_left h3] at h
    have e : s - a = (u₀ : ZMod l) - (a + (u₀ : ZMod l) - s) := by ring
    rw [e, ZMod.val_sub (by omega), hu₀]
    omega
  · rw [min_eq_right h3] at h
    have e : s - a = (s - (a + (u₀ : ZMod l))) + (u₀ : ZMod l) := by ring
    rw [e, ZMod.val_add, hu₀, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A ball around `y` inside an axis window `[S, S + w)` with `w < l` keeps at least `ρ` sites of
the window on each side of `y`. -/
private theorem entrance_axis_window (S y : ZMod l) (w ρ : ℕ) (hwl : w < l)
    (hball : ∀ t, cyclicDist y t ≤ ρ → (t - S).val < w) :
    ρ ≤ (y - S).val ∧ (y - S).val + ρ < w := by
  have hyS : (y - S).val < w := hball y (by simp [cyclicDist])
  have e : (((y - S).val : ℕ) : ZMod l) = y - S := ZMod.natCast_zmod_val _
  constructor
  · by_contra hcon
    push Not at hcon
    have hb := hball (y - (((y - S).val + 1 : ℕ) : ZMod l)) (by
      unfold cyclicDist
      have e2 : y - (y - (((y - S).val + 1 : ℕ) : ZMod l)) = (((y - S).val + 1 : ℕ) : ZMod l) := by
        ring
      rw [e2, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le ((y - S).val + 1) l).trans (by omega)))
    have h : y - (((y - S).val + 1 : ℕ) : ZMod l) - S = -1 := by
      push_cast
      rw [e]
      ring
    rw [h, ZMod.neg_val, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hb
    split_ifs at hb with h0
    · have := congrArg ZMod.val h0
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
      omega
    · omega
  · by_contra hcon
    push Not at hcon
    have hb := hball (y + ((w - (y - S).val : ℕ) : ZMod l)) (by
      unfold cyclicDist
      have e2 : y + ((w - (y - S).val : ℕ) : ZMod l) - y = ((w - (y - S).val : ℕ) : ZMod l) := by
        ring
      rw [e2, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le (w - (y - S).val) l).trans (by omega)))
    have h : y + ((w - (y - S).val : ℕ) : ZMod l) - S = ((w : ℕ) : ZMod l) := by
      rw [Nat.cast_sub hyS.le, e]
      ring
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hwl] at hb
    omega

/-- The axis map of a window translates: `e(t + u) = e(t) + u` when `(t − S).val + u < L`. -/
private theorem entrance_axisEmb_add {L k n : ℕ} [NeZero L] (i : ℕ) (t : ZMod L) (u : ℕ)
    (h : (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val + u < L) :
    axisEmb L k n i (t + (u : ZMod L)) = axisEmb L k n i t + (u : ZMod n) := by
  have hv : (t + (u : ZMod L) - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val =
      (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)).val + u := by
    rw [show t + (u : ZMod L) - (tileStart L k ((i : ℤ) - 1) : ZMod L) =
        (t - (tileStart L k ((i : ℤ) - 1) : ZMod L)) + (u : ZMod L) by ring, ZMod.val_add,
      ZMod.val_natCast, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt h
  unfold axisEmb
  rw [hv]
  push_cast
  ring

omit [NeZero l] in
/-- The transplanted axis in the form used for cells (Section 17.3): with `𝓡 = [a₀, a₀ + W)`,
`W ≤ D`, the map `φ` carries the arcs of `h` meeting `𝓡` onto arcs of `ĥ`, every arc of `ĥ` of
label at most `2Q` is the image of a part of `𝓡`, and the arcs of `ĥ` within cyclic label distance
`Q − 1` of the arc of `φ t₀` are images of parts of `𝓡` within the same label distance of the arc
of `t₀`. -/
private theorem entrance_axis_cells {L n k : ℕ} [NeZero L] [NeZero n] (h : ZMod L → Fin k)
    (hord : ∀ t : ZMod L, (h (t + 1)).val = (h t).val ∨ (h (t + 1)).val = ((h t).val + 1) % k)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hA : ArcComparable h (1 / 3) 1 ℓ)
    {Q D : ℕ} (hQ : 1 ≤ Q) (hD : (2 * Q + 1) * ⌊ℓ⌋₊ ≤ D) (hDn : 2 * D ≤ n) (hDL : D < L)
    (φ : ZMod L → ZMod n) (t₀ : ZMod L)
    (hφ : ∀ j u : ℕ, j ≤ D → u ≤ D →
      φ (t₀ - (j : ZMod L) + (u : ZMod L)) = φ (t₀ - (j : ZMod L)) + (u : ZMod n)) :
    ∃ (K : ℕ) (hh : ZMod n → Fin K) (a₀ : ZMod L) (W : ℕ),
      W ≤ D ∧
      (∀ s : ZMod n, (hh (s + 1)).val = (hh s).val ∨ (hh (s + 1)).val = ((hh s).val + 1) % K) ∧
      ArcComparable hh (1 / 3) 1 ℓ ∧
      (∀ y x, (y - a₀).val < W → h x = h y → (x - a₀).val < W ∧ hh (φ x) = hh (φ y)) ∧
      (∀ y s, (y - a₀).val < W → hh s = hh (φ y) → ∃ u < W, s = φ (a₀ + (u : ZMod L))) ∧
      (∀ x y, (x - a₀).val < W → (y - a₀).val < W → hh (φ x) = hh (φ y) → h x = h y) ∧
      (∀ s, finDist (hh s) (hh (φ t₀)) ≤ Q - 1 →
        ∃ u < W, s = φ (a₀ + (u : ZMod L)) ∧ finDist (h (a₀ + (u : ZMod L))) (h t₀) ≤ Q - 1) ∧
      (∃ u₀, 1 ≤ u₀ ∧ u₀ + 1 < W ∧ t₀ = a₀ + (u₀ : ZMod L)) := by
  obtain ⟨K, hh, a₀, W, lab, hWD, hK, ord, cmp, A1, A2, A3, A4, ⟨u₀, hu₁, hu₂, ht₀, hq₀⟩⟩ :=
    entrance_axis h hord hℓ hℓL hA hQ hD hDn φ t₀ hφ
  have hval : ∀ u, u < W → ((u : ℕ) : ZMod L).val = u := fun u hu => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdec : ∀ y : ZMod L, y = a₀ + (((y - a₀).val : ℕ) : ZMod L) := fun y => by
    rw [ZMod.natCast_zmod_val]
    ring
  refine ⟨K, hh, a₀, W, hWD, ord, cmp, ?_, ?_, ?_, ?_, ⟨u₀, hu₁, hu₂, ht₀⟩⟩
  · intro y x hy hxy
    obtain ⟨b1, b2⟩ := A1 _ hy
    rw [← hdec y] at b1 b2
    obtain ⟨u, hu, hx, hq⟩ := A2 x _ b1 (hxy.trans b2)
    refine ⟨by rw [hx, add_sub_cancel_left, hval u hu]; exact hu, Fin.ext ?_⟩
    rw [hx, hq]
  · intro y s hy hs
    obtain ⟨b1, -⟩ := A1 _ hy
    rw [← hdec y] at b1
    exact A3 s (by rw [hs]; exact b1)
  · intro x y hx hy hxy
    obtain ⟨-, b2⟩ := A1 _ hx
    obtain ⟨-, c2⟩ := A1 _ hy
    rw [← hdec x] at b2
    rw [← hdec y] at c2
    rw [b2, c2, hxy]
  · intro s hs
    obtain ⟨b1, b2⟩ := entrance_finDist_near (K := K) (R := Q - 1) (by omega) (by omega) hq₀ hs
    obtain ⟨u, hu, hsu⟩ := A3 s (by omega)
    refine ⟨u, hu, hsu, ?_⟩
    obtain ⟨-, c2⟩ := A1 u hu
    obtain ⟨-, d2⟩ := A1 u₀ (by omega)
    rw [← ht₀, hq₀] at d2
    rw [c2, d2, ← hsu]
    rcases le_total (hh s).val Q with h1 | h1
    · have := (A4 _ _ h1).1
      omega
    · have := (A4 _ _ h1).2
      omega

/-- The transplanted grid (Section 17.3): for a cyclically ordered host grid `G` comparable to
`ℓ ∈ [1, L)`, a site `x₀` of the tile `a` and `(2Q + 1)⌊ℓ⌋ ≤ D ≤ N_tile`, there are a cyclically
ordered grid `Ĝ` of the primary square of `a`, comparable to `ℓ`, and a set `𝓡` of at most `D²`
sites within `D` of `x₀`, holding the neighbours of `x₀`, such that the map `e` of the tile
carries the cells of `G` meeting `𝓡` onto cells of `Ĝ`, and the sites of `Ĝ` in cells within grid
distance `Q − 1` of the cell of `e x₀` are images of sites of `𝓡` in cells within grid distance
`Q − 1` of the cell of `x₀`. -/
private theorem entrance_grid {L k n : ℕ} [NeZero L] [NeZero n] (hk4 : 4 ≤ k) (hkL : k ≤ L)
    (hn : n = 6 * tileLen L k) (G : CellGrid L) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L)
    (hG : G.Comparable (1 / 3) 1 ℓ)
    (hox : ∀ t : ZMod L, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod L, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂)
    (x₀ : Site L) {a : ℕ × ℕ} (ha : a = (tileOf L k x₀.1, tileOf L k x₀.2))
    {Q D : ℕ} (hQ : 1 ≤ Q) (hD : (2 * Q + 1) * ⌊ℓ⌋₊ ≤ D) (hDN : D ≤ tileLen L k) :
    ∃ (Gp : CellGrid n) (Rs : Finset (Site L)), Gp.Comparable (1 / 3) 1 ℓ ∧
      (∀ t : ZMod n, (Gp.cx (t + 1)).val = (Gp.cx t).val ∨
        (Gp.cx (t + 1)).val = ((Gp.cx t).val + 1) % Gp.k₁) ∧
      (∀ t : ZMod n, (Gp.cy (t + 1)).val = (Gp.cy t).val ∨
        (Gp.cy (t + 1)).val = ((Gp.cy t).val + 1) % Gp.k₂) ∧
      (∀ x ∈ Rs, torusDist x₀ x ≤ D) ∧ Rs.card ≤ D ^ 2 ∧
      (∀ y, torusDist x₀ y ≤ 1 → y ∈ Rs) ∧
      (∀ y ∈ Rs, ∀ x, G.cell x = G.cell y → x ∈ Rs ∧
        Gp.cell (primEmb L k n a x) = Gp.cell (primEmb L k n a y)) ∧
      (∀ y ∈ Rs, ∀ s, Gp.cell s = Gp.cell (primEmb L k n a y) →
        ∃ x ∈ Rs, primEmb L k n a x = s) ∧
      (∀ x ∈ Rs, ∀ y ∈ Rs, Gp.cell (primEmb L k n a x) = Gp.cell (primEmb L k n a y) →
        G.cell x = G.cell y) ∧
      (∀ s, cellDist Gp (Gp.cell s) (Gp.cell (primEmb L k n a x₀)) ≤ Q - 1 →
        ∃ x ∈ Rs, primEmb L k n a x = s ∧ cellDist G (G.cell x) (G.cell x₀) ≤ Q - 1) := by
  classical
  have hN : 1 ≤ tileLen L k := Nat.div_pos hkL (by omega)
  obtain ⟨-, -, w13⟩ := winLen_bounds (L := L) hk4 a.1
  obtain ⟨-, -, w23⟩ := winLen_bounds (L := L) hk4 a.2
  have hnear : NearTile L k a 0 x₀ := ⟨x₀, by rw [ha], by rw [ha], by simp [torusDist, cyclicDist]⟩
  have hwin : ∀ y, torusDist x₀ y ≤ D → inWindow L k a y := fun y hy =>
    window_depth hk4 hnear (by omega) y hy
  have hb1 : ∀ t, cyclicDist x₀.1 t ≤ D →
      (t - (tileStart L k ((a.1 : ℤ) - 1) : ZMod L)).val < winLen L k a.1 := fun t ht =>
    (hwin (t, x₀.2) (max_le ht (by simp [cyclicDist]))).1
  have hb2 : ∀ t, cyclicDist x₀.2 t ≤ D →
      (t - (tileStart L k ((a.2 : ℤ) - 1) : ZMod L)).val < winLen L k a.2 := fun t ht =>
    (hwin (x₀.1, t) (max_le (by simp [cyclicDist]) ht)).2
  obtain ⟨d1, d1'⟩ := entrance_axis_window _ x₀.1 _ D (by omega) hb1
  obtain ⟨d2, d2'⟩ := entrance_axis_window _ x₀.2 _ D (by omega) hb2
  have hjv : ∀ j : ℕ, j ≤ D → ((j : ℕ) : ZMod L).val = j := fun j hj => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hφ1 : ∀ j u : ℕ, j ≤ D → u ≤ D →
      axisEmb L k n a.1 (x₀.1 - (j : ZMod L) + (u : ZMod L)) =
        axisEmb L k n a.1 (x₀.1 - (j : ZMod L)) + (u : ZMod n) := by
    intro j u hj hu
    apply entrance_axisEmb_add
    rw [show x₀.1 - (j : ZMod L) - (tileStart L k ((a.1 : ℤ) - 1) : ZMod L) =
        (x₀.1 - (tileStart L k ((a.1 : ℤ) - 1) : ZMod L)) - (j : ZMod L) by ring,
      ZMod.val_sub (by rw [hjv j hj]; omega), hjv j hj]
    omega
  have hφ2 : ∀ j u : ℕ, j ≤ D → u ≤ D →
      axisEmb L k n a.2 (x₀.2 - (j : ZMod L) + (u : ZMod L)) =
        axisEmb L k n a.2 (x₀.2 - (j : ZMod L)) + (u : ZMod n) := by
    intro j u hj hu
    apply entrance_axisEmb_add
    rw [show x₀.2 - (j : ZMod L) - (tileStart L k ((a.2 : ℤ) - 1) : ZMod L) =
        (x₀.2 - (tileStart L k ((a.2 : ℤ) - 1) : ZMod L)) - (j : ZMod L) by ring,
      ZMod.val_sub (by rw [hjv j hj]; omega), hjv j hj]
    omega
  have hDL : D < L := by omega
  obtain ⟨K₁, h₁, a₁, W₁, hW₁, ord₁, cmp₁, P1₁, P2₁, P3₁, P4₁, ⟨u₁, u₁a, u₁b, ht₁⟩⟩ :=
    entrance_axis_cells G.cx hox hℓ hℓL hG.1 hQ hD (by omega) hDL (axisEmb L k n a.1) x₀.1 hφ1
  obtain ⟨K₂, h₂, a₂, W₂, hW₂, ord₂, cmp₂, P1₂, P2₂, P3₂, P4₂, ⟨u₂, u₂a, u₂b, ht₂⟩⟩ :=
    entrance_axis_cells G.cy hoy hℓ hℓL hG.2 hQ hD (by omega) hDL (axisEmb L k n a.2) x₀.2 hφ2
  set Gp : CellGrid n := ⟨K₁, K₂, h₁, h₂⟩ with hGp
  set Rs : Finset (Site L) :=
    Finset.univ.filter (fun x : Site L => (x.1 - a₁).val < W₁ ∧ (x.2 - a₂).val < W₂) with hRs
  have hmem : ∀ x, x ∈ Rs ↔ (x.1 - a₁).val < W₁ ∧ (x.2 - a₂).val < W₂ := fun x => by
    simp [hRs]
  have hcell : ∀ s : Site n, Gp.cell s = (h₁ s.1, h₂ s.2) := fun _ => rfl
  have hemb : ∀ x : Site L, primEmb L k n a x = (axisEmb L k n a.1 x.1, axisEmb L k n a.2 x.2) :=
    fun _ => rfl
  have hdec : ∀ (b y : ZMod L), y = b + (((y - b).val : ℕ) : ZMod L) := fun b y => by
    rw [ZMod.natCast_zmod_val]
    ring
  refine ⟨Gp, Rs, ⟨cmp₁, cmp₂⟩, ord₁, ord₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hmem] at hx
    refine max_le ?_ ?_
    · rw [ht₁, hdec a₁ x.1]
      exact (entrance_cyc_le a₁ (by omega) hx.1).trans hW₁
    · rw [ht₂, hdec a₂ x.2]
      exact (entrance_cyc_le a₂ (by omega) hx.2).trans hW₂
  · have hsub : Rs.card ≤ (Finset.range W₁ ×ˢ Finset.range W₂).card := by
      refine Finset.card_le_card_of_injOn (fun x => ((x.1 - a₁).val, (x.2 - a₂).val)) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, hmem] at hx
        simp [hx.1, hx.2]
      · intro x _ x' _ hxx
        simp only [Prod.mk.injEq] at hxx
        exact Prod.ext (sub_left_injective (ZMod.val_injective L hxx.1))
          (sub_left_injective (ZMod.val_injective L hxx.2))
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at hsub
    have : W₁ * W₂ ≤ D * D := Nat.mul_le_mul hW₁ hW₂
    rw [sq]
    omega
  · intro y hy
    rw [hmem]
    have h1 : cyclicDist x₀.1 y.1 ≤ 1 := (le_max_left _ _).trans hy
    have h2 : cyclicDist x₀.2 y.2 ≤ 1 := (le_max_right _ _).trans hy
    rw [ht₁] at h1
    rw [ht₂] at h2
    exact ⟨entrance_cyc_one a₁ y.1 u₁a u₁b (by omega) h1,
      entrance_cyc_one a₂ y.2 u₂a u₂b (by omega) h2⟩
  · intro y hy x hxy
    rw [hmem] at hy
    have e1 : G.cx x.1 = G.cx y.1 := congrArg Prod.fst hxy
    have e2 : G.cy x.2 = G.cy y.2 := congrArg Prod.snd hxy
    obtain ⟨b1, b2⟩ := P1₁ y.1 x.1 hy.1 e1
    obtain ⟨c1, c2⟩ := P1₂ y.2 x.2 hy.2 e2
    refine ⟨(hmem x).2 ⟨b1, c1⟩, ?_⟩
    rw [hcell, hcell, hemb, hemb]
    simp only [b2, c2]
  · intro y hy s hs
    rw [hmem] at hy
    rw [hcell, hcell, hemb] at hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨v₁, hv₁, hs₁⟩ := P2₁ y.1 s.1 hy.1 hs.1
    obtain ⟨v₂, hv₂, hs₂⟩ := P2₂ y.2 s.2 hy.2 hs.2
    refine ⟨(a₁ + (v₁ : ZMod L), a₂ + (v₂ : ZMod L)), (hmem _).2 ⟨?_, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hv₁
    · rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hv₂
    · rw [hemb]
      exact Prod.ext hs₁.symm hs₂.symm
  · intro x hx y hy hxy
    rw [hmem] at hx hy
    rw [hcell, hcell, hemb, hemb] at hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (P3₁ x.1 y.1 hx.1 hy.1 hxy.1) (P3₂ x.2 y.2 hx.2 hy.2 hxy.2)
  · intro s hs
    have h1 : finDist (h₁ s.1) (h₁ (axisEmb L k n a.1 x₀.1)) ≤ Q - 1 :=
      (le_max_left _ _).trans hs
    have h2 : finDist (h₂ s.2) (h₂ (axisEmb L k n a.2 x₀.2)) ≤ Q - 1 :=
      (le_max_right _ _).trans hs
    obtain ⟨v₁, hv₁, hs₁, hd₁⟩ := P4₁ s.1 h1
    obtain ⟨v₂, hv₂, hs₂, hd₂⟩ := P4₂ s.2 h2
    refine ⟨(a₁ + (v₁ : ZMod L), a₂ + (v₂ : ZMod L)), (hmem _).2 ⟨?_, ?_⟩, ?_, max_le hd₁ hd₂⟩
    · rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hv₁
    · rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hv₂
    · rw [hemb]
      exact Prod.ext hs₁.symm hs₂.symm

end EntranceGeom

/-! ### Conductances, energies and tails -/

section EntranceEnergy

variable {l : ℕ} [NeZero l]

/-- The conductance `c_x 𝒫_xz` of the node data of `(K, β, G(ν), ν)` is
`(β²/K) y_x y_z ‖G_xz‖²` (Section 17.3). -/
private theorem entrance_cond {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) (hy : ∀ a, 0 < (ν a).im) (x z : Site l) :
    (SpatialData.ofResp (resp K β H ν)).c x * (SpatialData.ofResp (resp K β H ν)).P x z =
      β ^ 2 / K * ((ν x).im * (ν z).im) * ‖green H β ν x z‖ ^ 2 := by
  have e : (resp K β H ν).C x z = (β : ℂ) * ((Real.sqrt (ν x).im : ℝ) : ℂ) *
      green H β ν x z * ((Real.sqrt (ν z).im : ℝ) : ℂ) := rfl
  have hCn : ‖(resp K β H ν).C x z‖ ^ 2 =
      β ^ 2 * (ν x).im * (ν z).im * ‖green H β ν x z‖ ^ 2 := by
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ.le,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      mul_pow, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy z).le]
    ring
  have hmass : ∀ a, (resp K β H ν).mass a = β / K * (ν a).im ^ 2 := fun _ => rfl
  have hc : ∀ a, (SpatialData.ofResp (resp K β H ν)).c a = (resp K β H ν).mass a := fun _ => rfl
  have hP : (SpatialData.ofResp (resp K β H ν)).P x z =
      (resp K β H ν).D x z * (resp K β H ν).mass z := rfl
  have hD : (resp K β H ν).D x z = ‖(resp K β H ν).C x z‖ ^ 2 /
      (K * (resp K β H ν).mass x * (resp K β H ν).mass z) := rfl
  rw [hc, hP, hD, hCn, hmass, hmass]
  have hx := (hy x).ne'
  have hz := (hy z).ne'
  field_simp

omit [NeZero l] in
/-- The comparison of two conductances `(β²/K) y₁y₂g²`: if `|y_i − y_i'| ≤ η`, `y, y' ∈ [0, 3/2]`,
`g, g' ∈ [0, 4/β]` and `|g − g'| ≤ Δ`, with `β ≤ K` and `KZ ≥ 1`, they differ by at most
`48Zη + 18Δ`. -/
private theorem entrance_cond_diff {β K Z η Δ y₁ y₂ y₁' y₂' g g' : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hβK : β ≤ K) (hKZ : 1 ≤ K * Z) (hη : 0 ≤ η)
    (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 3 / 2) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 3 / 2)
    (hy₂' : 0 ≤ y₂' ∧ y₂' ≤ 3 / 2)
    (hd₁ : |y₁ - y₁'| ≤ η) (hd₂ : |y₂ - y₂'| ≤ η)
    (hg : 0 ≤ g ∧ g ≤ 4 / β) (hg' : 0 ≤ g' ∧ g' ≤ 4 / β) (hgd : |g - g'| ≤ Δ) :
    β ^ 2 / K * (y₁' * y₂') * g' ^ 2 ≤ β ^ 2 / K * (y₁ * y₂) * g ^ 2 + (48 * Z * η + 18 * Δ) := by
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans hgd
  have hA : |y₁' * y₂' - y₁ * y₂| ≤ 3 * η := by
    have e : y₁' * y₂' - y₁ * y₂ = (y₁' - y₁) * y₂' + y₁ * (y₂' - y₂) := by ring
    rw [e]
    have a1 : |y₁' - y₁| ≤ η := by rw [abs_sub_comm]; exact hd₁
    have a2 : |y₂' - y₂| ≤ η := by rw [abs_sub_comm]; exact hd₂
    calc |(y₁' - y₁) * y₂' + y₁ * (y₂' - y₂)| ≤ |(y₁' - y₁) * y₂'| + |y₁ * (y₂' - y₂)| :=
          abs_add_le _ _
      _ = |y₁' - y₁| * y₂' + y₁ * |y₂' - y₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hy₂'.1, abs_of_nonneg hy₁.1]
      _ ≤ η * (3 / 2) + 3 / 2 * η :=
          add_le_add (mul_le_mul a1 hy₂'.2 hy₂'.1 hη) (mul_le_mul hy₁.2 a2 (abs_nonneg _)
            (by norm_num))
      _ = 3 * η := by ring
  have hg2 : g' ^ 2 ≤ 16 / β ^ 2 := by
    have : g' ^ 2 ≤ (4 / β) ^ 2 := pow_le_pow_left₀ hg'.1 hg'.2 2
    rw [div_pow] at this
    norm_num at this
    exact this
  have hgg : |g' ^ 2 - g ^ 2| ≤ Δ * (8 / β) := by
    rw [show g' ^ 2 - g ^ 2 = (g' - g) * (g' + g) by ring, abs_mul,
      abs_of_nonneg (by linarith [hg.1, hg'.1] : 0 ≤ g' + g)]
    have : |g' - g| ≤ Δ := by rw [abs_sub_comm]; exact hgd
    have h8 : g' + g ≤ 8 / β := by
      have e8 : 8 / β = 4 / β + 4 / β := by ring
      linarith [hg.2, hg'.2]
    calc |g' - g| * (g' + g) ≤ Δ * (g' + g) :=
          mul_le_mul_of_nonneg_right this (by linarith [hg.1, hg'.1])
      _ ≤ Δ * (8 / β) := mul_le_mul_of_nonneg_left h8 hΔ
  have hA0 : y₁ * y₂ ≤ 9 / 4 := by nlinarith [hy₁.1, hy₂.1]
  have hA1 : 0 ≤ y₁ * y₂ := mul_nonneg hy₁.1 hy₂.1
  have hmain : y₁' * y₂' * g' ^ 2 - y₁ * y₂ * g ^ 2 ≤
      3 * η * (16 / β ^ 2) + 9 / 4 * (Δ * (8 / β)) := by
    have e : y₁' * y₂' * g' ^ 2 - y₁ * y₂ * g ^ 2 =
        (y₁' * y₂' - y₁ * y₂) * g' ^ 2 + y₁ * y₂ * (g' ^ 2 - g ^ 2) := by ring
    rw [e]
    have b1 : (y₁' * y₂' - y₁ * y₂) * g' ^ 2 ≤ 3 * η * (16 / β ^ 2) := by
      calc (y₁' * y₂' - y₁ * y₂) * g' ^ 2 ≤ |y₁' * y₂' - y₁ * y₂| * g' ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ 3 * η * (16 / β ^ 2) := mul_le_mul hA hg2 (sq_nonneg _) (by linarith)
    have b2 : y₁ * y₂ * (g' ^ 2 - g ^ 2) ≤ 9 / 4 * (Δ * (8 / β)) := by
      calc y₁ * y₂ * (g' ^ 2 - g ^ 2) ≤ y₁ * y₂ * |g' ^ 2 - g ^ 2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hA1
        _ ≤ 9 / 4 * (Δ * (8 / β)) := mul_le_mul hA0 hgg (abs_nonneg _) (by norm_num)
    linarith
  have hu : 0 ≤ β ^ 2 / K := by positivity
  have h1 : β ^ 2 / K * (3 * η * (16 / β ^ 2) + 9 / 4 * (Δ * (8 / β))) =
      48 * η / K + 18 * Δ * (β / K) := by
    field_simp
    ring
  have h2 : 48 * η / K ≤ 48 * Z * η := by
    rw [div_le_iff₀ hK]
    nlinarith
  have h3 : 18 * Δ * (β / K) ≤ 18 * Δ := by
    have : β / K ≤ 1 := by rw [div_le_one hK]; exact hβK
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left hmain hu
  rw [h1] at h4
  nlinarith

omit [NeZero l] in
/-- The clamp `t ↦ min(max(t, 0), 1)` is `1`-Lipschitz. -/
private theorem entrance_clamp (a c : ℝ) :
    (min (max a 0) 1 - min (max c 0) 1) ^ 2 ≤ (a - c) ^ 2 := by
  have h1 := abs_min_sub_min_le_max (max a 0) 1 (max c 0) 1
  have h2 := abs_max_sub_max_le_abs a c 0
  simp only [sub_self, abs_zero] at h1
  have h3 : |min (max a 0) 1 - min (max c 0) 1| ≤ |a - c| :=
    h1.trans (max_le h2 (abs_nonneg _))
  calc (min (max a 0) 1 - min (max c 0) 1) ^ 2 = |min (max a 0) 1 - min (max c 0) 1| ^ 2 :=
        (sq_abs _).symm
    _ ≤ |a - c| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = (a - c) ^ 2 := sq_abs _

/-- A sum over the image of a map injective on the summation set: if `e` maps the sites with `P`
injectively onto the sites with `P̂`, then `Σ_{P̂} F = Σ_P F ∘ e`. -/
private theorem entrance_sum_reindex {n : ℕ} [NeZero n] (e : Site l → Site n)
    (P : Site l → Prop) (Pp : Site n → Prop) [DecidablePred P] [DecidablePred Pp]
    (hinj : Set.InjOn e {x | P x}) (hP : ∀ x, P x → Pp (e x))
    (hPp : ∀ s, Pp s → ∃ x, P x ∧ e x = s) (F : Site n → ℝ) :
    (∑ s, if Pp s then F s else 0) = ∑ x, if P x then F (e x) else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have himg : Finset.univ.filter Pp = (Finset.univ.filter P).image e := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hs
      exact hPp s hs
    · rintro ⟨x, hx, rfl⟩
      exact hP x hx
  rw [himg, Finset.sum_image]
  intro x hx x' hx' h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
  exact hinj hx hx' h

/-- The energy on `B̂ = e(S)` of `ĝ` with `ĝ ∘ e = g ∈ [0, 1]` on `S ⊆ B`, when the conductances
on `e(S)` exceed those on `S` by at most `ε`: `𝓔̂_{B̂}(ĝ) ≤ 𝓔_B(g) + ε|S|²/2`. -/
private theorem entrance_energy_cmp {n : ℕ} [NeZero n] (sd : SpatialData l) (sdp : SpatialData n)
    (e : Site l → Site n) {B S : Finset (Site l)} {Bp : Finset (Site n)} (hS : S ⊆ B)
    (hinj : Set.InjOn e S) (hBp : Bp = S.image e) (g : Site l → ℝ) (gp : Site n → ℝ)
    (hg : ∀ x ∈ S, gp (e x) = g x) (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hcond : ∀ x z, 0 ≤ sd.c x * sd.P x z) {ε : ℝ} (hε : 0 ≤ ε)
    (hcmp : ∀ x ∈ S, ∀ z ∈ S, sdp.c (e x) * sdp.P (e x) (e z) ≤ sd.c x * sd.P x z + ε) :
    pairEnergy sdp Bp gp ≤ pairEnergy sd B g + ε * (S.card : ℝ) ^ 2 / 2 := by
  classical
  unfold pairEnergy
  rw [hBp, Finset.sum_image hinj]
  have hin : ∀ x ∈ S, ∑ b ∈ S.image e, sdp.c (e x) * sdp.P (e x) b * (gp (e x) - gp b) ^ 2 =
      ∑ z ∈ S, sdp.c (e x) * sdp.P (e x) (e z) * (g x - g z) ^ 2 := by
    intro x hx
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hg x hx, hg z hz]
  rw [Finset.sum_congr rfl hin]
  have hd : ∀ x z, 0 ≤ (g x - g z) ^ 2 ∧ (g x - g z) ^ 2 ≤ 1 := fun x z => by
    obtain ⟨a1, a2⟩ := hg01 x
    obtain ⟨b1, b2⟩ := hg01 z
    exact ⟨sq_nonneg _, by nlinarith⟩
  have h1 : ∑ x ∈ S, ∑ z ∈ S, sdp.c (e x) * sdp.P (e x) (e z) * (g x - g z) ^ 2 ≤
      ∑ x ∈ S, ∑ z ∈ S, (sd.c x * sd.P x z * (g x - g z) ^ 2 + ε) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun z hz => ?_
    obtain ⟨d1, d2⟩ := hd x z
    calc sdp.c (e x) * sdp.P (e x) (e z) * (g x - g z) ^ 2 ≤
          (sd.c x * sd.P x z + ε) * (g x - g z) ^ 2 :=
          mul_le_mul_of_nonneg_right (hcmp x hx z hz) d1
      _ ≤ sd.c x * sd.P x z * (g x - g z) ^ 2 + ε := by nlinarith
  have h2 : ∑ x ∈ S, ∑ z ∈ S, (sd.c x * sd.P x z * (g x - g z) ^ 2 + ε) =
      (∑ x ∈ S, ∑ z ∈ S, sd.c x * sd.P x z * (g x - g z) ^ 2) + ε * (S.card : ℝ) ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnn : ∀ x z, 0 ≤ sd.c x * sd.P x z * (g x - g z) ^ 2 := fun x z =>
    mul_nonneg (hcond x z) (sq_nonneg _)
  have h3 : ∑ x ∈ S, ∑ z ∈ S, sd.c x * sd.P x z * (g x - g z) ^ 2 ≤
      ∑ x ∈ B, ∑ z ∈ B, sd.c x * sd.P x z * (g x - g z) ^ 2 := by
    calc ∑ x ∈ S, ∑ z ∈ S, sd.c x * sd.P x z * (g x - g z) ^ 2 ≤
          ∑ x ∈ S, ∑ z ∈ B, sd.c x * sd.P x z * (g x - g z) ^ 2 :=
          Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hS fun z _ _ => hnn x z
      _ ≤ ∑ x ∈ B, ∑ z ∈ B, sd.c x * sd.P x z * (g x - g z) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS fun x _ _ =>
            Finset.sum_nonneg fun z _ => hnn x z
  linarith

end EntranceEnergy

/-! ### Distances, tiles and small numerical facts -/

section EntranceNum

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem entrance_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem entrance_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem entrance_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem entrance_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [entrance_cyclicDist_eq, entrance_cyclicDist_eq, entrance_cyclicDist_eq]
    have h := entrance_valMinAbs_add_le (a - b) (b - c).valMinAbs
    rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
    omega
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

omit [NeZero l] in
/-- A site within `r` of a tile, moved by at most `r'`, lies within `r + r'` of the tile. -/
private theorem entrance_near_trans {L k : ℕ} [NeZero L] {a : ℕ × ℕ} {r r' : ℕ} {x y : Site L}
    (hx : NearTile L k a r x) (hxy : torusDist y x ≤ r') : NearTile L k a (r + r') y := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, (entrance_dist_triangle y x z).trans (by omega)⟩

omit [NeZero l] in
/-- `NearTile` is monotone in the radius. -/
private theorem entrance_near_mono {L k : ℕ} [NeZero L] {a : ℕ × ℕ} {r r' : ℕ} {x : Site L}
    (hx : NearTile L k a r x) (hr : r ≤ r') : NearTile L k a r' x := by
  obtain ⟨z, hz1, hz2, hz⟩ := hx
  exact ⟨z, hz1, hz2, hz.trans hr⟩

omit [NeZero l] in
/-- `|Im u − Im u'| ≤ ‖u − u'‖`. -/
private theorem entrance_im_diff (u u' : ℂ) : |u.im - u'.im| ≤ ‖u - u'‖ := by
  rw [← Complex.sub_im]
  exact Complex.abs_im_le_norm _

omit [NeZero l] in
/-- The mass ratio (Section 17.3): if `y ≥ 1/2` and `|y − y'| ≤ η ≤ 1/100` then
`(3/4)y² ≤ y'² ≤ (4/3)y²`. -/
private theorem entrance_ratio {y y' η : ℝ} (hy : 1 / 2 ≤ y) (hd : |y - y'| ≤ η)
    (hη : η ≤ 1 / 100) : 3 / 4 * y ^ 2 ≤ y' ^ 2 ∧ y' ^ 2 ≤ 4 / 3 * y ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have hlo : y * (49 / 50) ≤ y' := by nlinarith
  have hhi : y' ≤ y * (51 / 50) := by nlinarith
  have hy0 : 0 ≤ y * (49 / 50) := by nlinarith
  constructor
  · nlinarith [mul_le_mul hlo hlo hy0 (hy0.trans hlo)]
  · nlinarith [mul_le_mul hhi hhi (hy0.trans hlo) (by nlinarith)]

omit [NeZero l] in
/-- The clamp `g = min(max((t − lo)/b, 0), 1)` with `b = hi − lo > 0`: `g ≤ 0` iff `t ≤ lo`,
`1 ≤ g` iff `hi ≤ t`, and `0 ≤ g ≤ 1`. -/
private theorem entrance_clamp_iff {lo hi t : ℝ} (hb : lo < hi) :
    (min (max ((t - lo) / (hi - lo)) 0) 1 ≤ 0 ↔ t ≤ lo) ∧
      (1 ≤ min (max ((t - lo) / (hi - lo)) 0) 1 ↔ hi ≤ t) ∧
      0 ≤ min (max ((t - lo) / (hi - lo)) 0) 1 ∧ min (max ((t - lo) / (hi - lo)) 0) 1 ≤ 1 := by
  have hb0 : 0 < hi - lo := by linarith
  refine ⟨?_, ?_, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · constructor
    · intro h
      have h1 : max ((t - lo) / (hi - lo)) 0 ≤ 0 := by
        rcases min_le_iff.1 h with h' | h'
        · exact h'
        · norm_num at h'
      have h2 : (t - lo) / (hi - lo) ≤ 0 := (le_max_left _ _).trans h1
      rw [div_nonpos_iff] at h2
      rcases h2 with ⟨-, h3⟩ | ⟨h3, -⟩
      · linarith
      · linarith
    · intro h
      have h2 : (t - lo) / (hi - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb0.le
      exact (min_le_left _ _).trans (max_le h2 le_rfl)
  · constructor
    · intro h
      have h1 : 1 ≤ max ((t - lo) / (hi - lo)) 0 := h.trans (min_le_left _ _)
      rcases le_max_iff.1 h1 with h' | h'
      · rw [le_div_iff₀ hb0] at h'
        linarith
      · norm_num at h'
    · intro h
      have h2 : 1 ≤ (t - lo) / (hi - lo) := by
        rw [le_div_iff₀ hb0]
        linarith
      exact le_min (h2.trans (le_max_left _ _)) le_rfl

open Filter in
/-- `C (2M^{B₀})^a e^{−M} ≤ 1` for all large `M`. -/
private theorem entrance_ev_poly (C B₀ : ℝ) (a : ℕ) :
    ∀ᶠ M : ℝ in atTop, C * (2 * M ^ B₀) ^ a * Real.exp (-M) ≤ 1 := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B₀ * a) 1 one_pos
  set D := |C| * 2 ^ a + 1 with hD
  have hD0 : 0 < D := by positivity
  have hev : ∀ᶠ M : ℝ in atTop, M ^ (B₀ * a) * Real.exp (-1 * M) < 1 / D :=
    ht (Iio_mem_nhds (by positivity))
  filter_upwards [hev, eventually_gt_atTop 0] with M h1 h2
  rw [neg_one_mul] at h1
  have e : (2 * M ^ B₀) ^ a = 2 ^ a * M ^ (B₀ * a) := by
    rw [mul_pow, Real.rpow_mul h2.le, Real.rpow_natCast]
  rw [e]
  have hX : 0 ≤ M ^ (B₀ * a) * Real.exp (-M) :=
    mul_nonneg (Real.rpow_nonneg h2.le _) (Real.exp_pos _).le
  calc C * (2 ^ a * M ^ (B₀ * a)) * Real.exp (-M) =
        C * 2 ^ a * (M ^ (B₀ * a) * Real.exp (-M)) := by ring
    _ ≤ |C| * 2 ^ a * (M ^ (B₀ * a) * Real.exp (-M)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hX
    _ ≤ D * (M ^ (B₀ * a) * Real.exp (-M)) := mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ D * (1 / D) := mul_le_mul_of_nonneg_left h1.le hD0.le
    _ = 1 := by field_simp

end EntranceNum

/-! ### The clip on the host -/

/-- The clip (17.7) [as:clip] on the host from the clip on the primary squares (Section 17.3,
proof of (17.7)): if every cyclically ordered grid of a primary square comparable to `ℓ`
satisfies the clip at `(α/2, r, C₁)`, then every cyclically ordered host grid comparable to `ℓ`
satisfies it at `(α, r, 4C₁/3)`, for `M ≥ max(100, 8r + 8)`, `N_tile ≥ M^{4000}` and
`10⁵ C₁ N_tile⁵ e^{−M} ≤ 1`. -/
private theorem entrance_core (M : ℝ) (hM : 100 ≤ M) (r : ℕ) (hrM : 8 * (r : ℝ) + 8 ≤ M)
    {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (L : ℕ) [NeZero L] (k : ℕ) (hk4 : 4 ≤ k) (hkL : k ≤ L) (n : ℕ) [NeZero n]
    (hn : n = 6 * tileLen L k) (hNL : k * tileLen L k ≤ L) (hN : M ^ 4000 ≤ (tileLen L k : ℝ))
    (hsmall : 100000 * C₁ * (tileLen L k : ℝ) ^ 5 * Real.exp (-M) ≤ 1)
    (K β : ℝ) (hβ : 0 < β) (hβZ : β⁻¹ ≤ M ^ 100) (hKβ1 : 1 ≤ K / β) (hKβ2 : K / β ≤ M ^ 100)
    (w : ℂ) (hw : w.im = 1)
    (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
    (νp : Fin k × Fin k → Site n → ℂ)
    (hH : RealSym H) (hHR : RangeLe H (M ^ 100)) (hHS : RowSumLe H (M ^ 100))
    (hHp : ∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100))
    (hagree : ∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z)
    (hνp : ∀ a x, ‖νp a x - w‖ ≤ 1 / 16)
    (hpc : ∀ (a : Fin k × Fin k) (Gp : CellGrid n), Gp.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
      (∀ t : ZMod n, (Gp.cx (t + 1)).val = (Gp.cx t).val ∨
        (Gp.cx (t + 1)).val = ((Gp.cx t).val + 1) % Gp.k₁) →
      (∀ t : ZMod n, (Gp.cy (t + 1)).val = (Gp.cy t).val ∨
        (Gp.cy (t + 1)).val = ((Gp.cy t).val + 1) % Gp.k₂) →
      ClipBound (SpatialData.ofResp (resp K β (Hp a) (νp a))) Gp (α / 2) r C₁)
    (ν : Site L → ℂ) (hνw : ∀ x, ‖ν x - w‖ ≤ 1 / 2)
    (hloc : ∀ (a : Fin k × Fin k) (x : Site L),
        NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
          ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5))
    (G : CellGrid L) (hG : G.Comparable (1 / 3) 1 (Real.sqrt (K / β)))
    (hox : ∀ t : ZMod L, (G.cx (t + 1)).val = (G.cx t).val ∨
      (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁)
    (hoy : ∀ t : ZMod L, (G.cy (t + 1)).val = (G.cy t).val ∨
      (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂) :
    ClipBound (SpatialData.ofResp (resp K β H ν)) G α r (4 * C₁ / 3) := by
  classical
  intro f I I' lo hi hII' htl htg
  set N := tileLen L k with hNdef
  set Z := M ^ 100 with hZdef
  set η := Real.exp (-Z ^ 5) with hηdef
  set E := Real.exp (-M) with hEdef
  set ℓ := Real.sqrt (K / β) with hℓdef
  set sd := SpatialData.ofResp (resp K β H ν) with hsd
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hZM : M ≤ Z := by
    rw [hZdef]
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
  have hZ3 : 3 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ40 : Z ^ 40 ≤ (N : ℝ) := by
    rw [hZdef, ← pow_mul]
    exact hN
  have hZN : ∀ j : ℕ, j ≤ 40 → Z ^ j ≤ (N : ℝ) := fun j hj =>
    (pow_le_pow_right₀ hZ1 hj).trans hZ40
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ1
    linarith
  have hβK : β ≤ K := by
    have := (le_div_iff₀ hβ).1 hKβ1
    linarith
  have hβZ1 : 1 ≤ β * Z := by
    have h := mul_le_mul_of_nonneg_left hβZ hβ.le
    rwa [mul_inv_cancel₀ hβ.ne'] at h
  have hKZ : 1 ≤ K * Z := by
    have := mul_le_mul_of_nonneg_right hβK (by linarith : (0 : ℝ) ≤ Z)
    linarith
  -- the fields
  have hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 3 / 2 := fun x => by
    have h1 := (entrance_im_diff (ν x) w).trans (hνw x)
    rw [hw] at h1
    constructor <;> linarith [abs_le.1 h1]
  have hyp : ∀ a s, 1 / 2 ≤ (νp a s).im ∧ (νp a s).im ≤ 3 / 2 := fun a s => by
    have h1 := (entrance_im_diff (νp a s) w).trans (hνp a s)
    rw [hw] at h1
    constructor <;> linarith [abs_le.1 h1]
  have hy0 : ∀ x, 0 < (ν x).im := fun x => by linarith [(hy x).1]
  have hyp0 : ∀ a s, 0 < (νp a s).im := fun a s => by linarith [(hyp a s).1]
  have hGb : ∀ x z, ‖green H β ν x z‖ ≤ 4 / β := fun x z => by
    have h1 := (green_decay hH hZ3 hHR hHS hβ hβZ fun x => (hy x).1).2 x z
    refine h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ (Z ^ 8)⁻¹ * (torusDist x z : ℝ) := by positivity
    linarith
  have hGpb : ∀ a s s', ‖green (Hp a) β (νp a) s s'‖ ≤ 4 / β := fun a s s' => by
    have h1 := (green_decay (hHp a).1 hZ3 (hHp a).2.1 (hHp a).2.2 hβ hβZ
      fun x => (hyp a x).1).2 s s'
    refine h1.trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ (Z ^ 8)⁻¹ * (torusDist s s' : ℝ) := by positivity
    linarith
  -- the small quantities
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE100 : E ≤ 1 / 100 := by
    rw [hEdef, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp M
    linarith
  have hηE : η ≤ E := by
    rw [hηdef, hEdef, Real.exp_le_exp, neg_le_neg_iff]
    calc M ≤ Z := hZM
      _ = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
  -- the lengths
  have hℓ1 : 1 ≤ ℓ := Real.one_le_sqrt.2 hKβ1
  have hℓ50 : ℓ ≤ M ^ 50 := (Real.sqrt_le_left (by positivity)).2 (by rw [← pow_mul]; exact hKβ2)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h801 : 12 * M ^ 801 ≤ M ^ 4000 := by
    have h1 : M ^ 4000 = M ^ 801 * M ^ 3199 := by rw [← pow_add]
    have h2 : 12 ≤ M ^ 3199 := by
      calc (12 : ℝ) ≤ M ^ 1 := by rw [pow_one]; linarith
        _ ≤ M ^ 3199 := pow_le_pow_right₀ hM1 (by norm_num)
    rw [h1]
    nlinarith [pow_pos hM0 801]
  have h51 : M ^ 51 ≤ M ^ 801 := pow_le_pow_right₀ hM1 (by norm_num)
  have h50 : M ^ 50 ≤ M ^ 51 := pow_le_pow_right₀ hM1 (by norm_num)
  have h1_50 : 1 ≤ M ^ 50 := one_le_pow₀ hM1
  have hNLn : N ≤ L := (Nat.le_mul_of_pos_left N (by omega)).trans hNL
  have hN1 : 1 ≤ N := by
    have h : (1 : ℝ) ≤ N := (one_le_pow₀ hM1).trans hN
    exact_mod_cast h
  have hNLr : (N : ℝ) ≤ L := by exact_mod_cast hNLn
  have h1_801 : 1 ≤ M ^ 801 := one_le_pow₀ hM1
  have hℓL : ℓ < L := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = (2 * (3 * r + 1) + 1) * ⌊ℓ⌋₊ := ⟨_, rfl⟩
  have hDR : (D : ℝ) ≤ M ^ 51 := by
    rw [hDdef]
    push_cast
    calc (2 * (3 * (r : ℝ) + 1) + 1) * (⌊ℓ⌋₊ : ℝ) ≤ M * M ^ 50 :=
          mul_le_mul (by linarith) ((Nat.floor_le (by linarith)).trans hℓ50) (Nat.cast_nonneg _)
            (by linarith)
      _ = M ^ 51 := by ring
  have hN3 : N ≤ 3 * (N / 3) + 2 := by omega
  have hN3R : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hN3
  have hDN3 : D ≤ N / 3 := by
    have h : (D : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by linarith
    exact_mod_cast h
  have hDN : D ≤ N := hDN3.trans (Nat.div_le_self _ _)
  obtain ⟨rc, hrc⟩ : ∃ rc : ℕ, rc = N / 3 - D := ⟨_, rfl⟩
  have hDrc : D + rc ≤ N / 3 := by omega
  have hZ8 : Z ^ 8 = M ^ 800 := by rw [hZdef, ← pow_mul]
  have hM801 : M * Z ^ 8 = M ^ 801 := by rw [hZ8, ← pow_succ']
  have hrcR : 2 * M * Z ^ 8 ≤ (rc : ℝ) := by
    have hrcc : (rc : ℝ) = ((N / 3 : ℕ) : ℝ) - D := by rw [hrc, Nat.cast_sub hDN3]
    have : 2 * M * Z ^ 8 = 2 * M ^ 801 := by rw [mul_assoc, hM801]
    rw [hrcc, this]
    linarith
  have hexp_rc : Real.exp (-(Z ^ 8)⁻¹ * rc / 2) ≤ E := by
    rw [hEdef, Real.exp_le_exp]
    have hZ8p : 0 < Z ^ 8 := by positivity
    have h2 : M ≤ (Z ^ 8)⁻¹ * rc / 2 := by
      rw [le_div_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ hZ8p]
      linarith
    linarith
  -- the conductances of the host
  have hcond : ∀ x z, 0 ≤ sd.c x * sd.P x z := fun x z => by
    rw [hsd, entrance_cond hK hβ H ν hy0 x z]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (hy0 x).le (hy0 z).le))
      (sq_nonneg _)
  have hEnn : ∀ (S : Finset (Site L)) (g : Site L → ℝ), 0 ≤ pairEnergy sd S g := fun S g =>
    div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hcond x z) (sq_nonneg _)) (by norm_num)
  rcases le_or_gt hi lo with hb | hb
  · rw [max_eq_right (by linarith : hi - lo ≤ 0)]
    norm_num
    exact mul_nonneg (by positivity) (hEnn _ _)
  -- two sites of `I` and `I'` at distance at most one
  obtain ⟨x₀, y₀, hx₀, hy₀, hd₀, hcase⟩ : ∃ x₀ y₀ : Site L, G.cell x₀ = I ∧ G.cell y₀ = I' ∧
      torusDist x₀ y₀ ≤ 1 ∧ (y₀ = x₀ ∨ (I ≠ I' ∧ torusDist x₀ y₀ = 1)) := by
    rcases hII' with h | ⟨hne, a', b', ha', hb', hd⟩
    · obtain ⟨t₁, len₁, hl₁, -, h1, -⟩ := hG.1 I.1
      obtain ⟨t₂, len₂, hl₂, -, h2, -⟩ := hG.2 I.2
      have e1 : G.cx t₁ = I.1 := (h1 t₁).2 (by simp [hl₁])
      have e2 : G.cy t₂ = I.2 := (h2 t₂).2 (by simp [hl₂])
      have hc : G.cell (t₁, t₂) = I := Prod.ext e1 e2
      exact ⟨(t₁, t₂), (t₁, t₂), hc, h ▸ hc, by simp [torusDist, cyclicDist], Or.inl rfl⟩
    · exact ⟨a', b', ha', hb', hd.le, Or.inr ⟨hne, hd⟩⟩
  -- the tile of `x₀` and the transplanted grid
  have hk1 : 1 ≤ k := by omega
  obtain ⟨A, hA⟩ : ∃ A : Fin k × Fin k, A = (⟨tileOf L k x₀.1, (tileOf_spec hk1 x₀.1).1⟩,
      ⟨tileOf L k x₀.2, (tileOf_spec hk1 x₀.2).1⟩) := ⟨_, rfl⟩
  have haA : ((A.1.val, A.2.val) : ℕ × ℕ) = (tileOf L k x₀.1, tileOf L k x₀.2) := by rw [hA]
  set a : ℕ × ℕ := (A.1.val, A.2.val) with ha
  set e := primEmb L k n a with he
  set sdp := SpatialData.ofResp (resp K β (Hp A) (νp A)) with hsdp
  have hnear0 : NearTile L k a 0 x₀ := ⟨x₀, by rw [haA], by rw [haA], by
    simp [torusDist, cyclicDist]⟩
  obtain ⟨Gp, Rs, hGpC, hGpx, hGpy, hRsD, hRscard, hRs1, hRsP1, hRsP2, hRsP3, hRsP4⟩ :=
    entrance_grid hk4 hkL hn G hℓ1 hℓL hG hox hoy x₀ haA (Q := 3 * r + 1) (D := D) (by omega)
      hDdef.ge hDN
  simp only [Nat.add_sub_cancel] at hRsP4
  have hRsW : ∀ x ∈ Rs, inWindow L k a x := fun x hx =>
    window_depth hk4 hnear0 (by omega) x (hRsD x hx)
  have hRsNear : ∀ x ∈ Rs, NearTile L k a D x := fun x hx =>
    ⟨x₀, by rw [haA], by rw [haA], by rw [entrance_dist_comm]; exact hRsD x hx⟩
  have hinj : Set.InjOn e ↑Rs := (primEmb_injOn hk4 hkL hn a).mono fun x hx => hRsW x hx
  have hx₀R : x₀ ∈ Rs := hRs1 x₀ (by simp [torusDist, cyclicDist])
  have hy₀R : y₀ ∈ Rs := hRs1 y₀ hd₀
  -- the fields along the tile
  have hdiff : ∀ x ∈ Rs, |(ν x).im - (νp A (e x)).im| ≤ E := fun x hx =>
    ((entrance_im_diff _ _).trans (hloc A x (entrance_near_mono (hRsNear x hx)
      (hDN3.trans le_rfl)))).trans hηE
  have hcp : ∀ s, 0 < sdp.c s := fun s =>
    mul_pos (div_pos hβ hK) (pow_pos (hyp0 A s) 2)
  have hratio : ∀ x ∈ Rs, 3 / 4 * sd.c x ≤ sdp.c (e x) ∧ sdp.c (e x) ≤ 4 / 3 * sd.c x :=
    fun x hx => by
      obtain ⟨r1, r2⟩ := entrance_ratio (hy x).1 (hdiff x hx) hE100
      have hc1 : sd.c x = β / K * (ν x).im ^ 2 := rfl
      have hc2 : sdp.c (e x) = β / K * (νp A (e x)).im ^ 2 := rfl
      rw [hc1, hc2]
      have : 0 ≤ β / K := by positivity
      exact ⟨by linarith [mul_le_mul_of_nonneg_left r1 this],
        by linarith [mul_le_mul_of_nonneg_left r2 this]⟩
  -- the clamp
  obtain ⟨g, hg⟩ : ∃ g : Site L → ℝ, g = fun x => min (max ((f x - lo) / (hi - lo)) 0) 1 :=
    ⟨_, rfl⟩
  obtain ⟨gp, hgp⟩ : ∃ gp : Site n → ℝ, gp = fun s => g (Function.invFunOn e ↑Rs s) := ⟨_, rfl⟩
  have hgpe : ∀ x ∈ Rs, gp (e x) = g x := fun x hx => by
    rw [hgp]
    dsimp only
    rw [hinj.leftInvOn_invFunOn hx]
  have hgc : ∀ x, (g x ≤ 0 ↔ f x ≤ lo) ∧ (1 ≤ g x ↔ hi ≤ f x) ∧ 0 ≤ g x ∧ g x ≤ 1 :=
    fun x => by
      rw [hg]
      exact entrance_clamp_iff hb
  -- tails and masses on the primary square
  have hre : ∀ y ∈ Rs, ∀ (Pv : ℝ → Prop) [DecidablePred Pv],
      (∑ s, if Gp.cell s = Gp.cell (e y) ∧ Pv (gp s) then sdp.c s else 0) =
        ∑ x, if G.cell x = G.cell y ∧ Pv (g x) then sdp.c (e x) else 0 := by
    intro y hy Pv _
    refine entrance_sum_reindex e (fun x => G.cell x = G.cell y ∧ Pv (g x))
      (fun s => Gp.cell s = Gp.cell (e y) ∧ Pv (gp s)) ?_ ?_ ?_ sdp.c
    · intro x hx x' hx' hxx
      exact hinj (hRsP1 y hy x hx.1).1 (hRsP1 y hy x' hx'.1).1 hxx
    · rintro x ⟨h1, h2⟩
      obtain ⟨hxR, hc⟩ := hRsP1 y hy x h1
      exact ⟨hc, by rw [hgpe x hxR]; exact h2⟩
    · rintro s ⟨h1, h2⟩
      obtain ⟨x, hxR, rfl⟩ := hRsP2 y hy s h1
      exact ⟨x, ⟨hRsP3 x hxR y hy h1, by rw [← hgpe x hxR]; exact h2⟩, rfl⟩
  have hCM : ∀ y ∈ Rs, Gp.cellMass sdp.c (Gp.cell (e y)) ≤ 4 / 3 * G.cellMass sd.c (G.cell y) ∧
      0 ≤ Gp.cellMass sdp.c (Gp.cell (e y)) := by
    intro y hy
    have h := hre y hy (fun _ => True)
    simp only [and_true] at h
    refine ⟨?_, Finset.sum_nonneg fun s _ => by split_ifs <;> [exact (hcp s).le; exact le_rfl]⟩
    unfold CellGrid.cellMass
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc
    · exact (hratio x (hRsP1 y hy x hc).1).2
    · simp
  have hT1 : 3 / 4 * tailLe G sd.c f I lo ≤ tailLe Gp sdp.c gp (Gp.cell (e x₀)) 0 := by
    have h := hre x₀ hx₀R (fun t => t ≤ 0)
    unfold tailLe
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hc : G.cell x = I ∧ f x ≤ lo
    · have hc' : G.cell x = G.cell x₀ ∧ g x ≤ 0 := ⟨hc.1.trans hx₀.symm, (hgc x).1.2 hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc']
      exact (hratio x (hRsP1 x₀ hx₀R x hc'.1).1).1
    · have hc' : ¬(G.cell x = G.cell x₀ ∧ g x ≤ 0) := fun h' =>
        hc ⟨h'.1.trans hx₀, (hgc x).1.1 h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc', mul_zero]
  have hT2 : 3 / 4 * tailGe G sd.c f I' hi ≤ tailGe Gp sdp.c gp (Gp.cell (e y₀)) 1 := by
    have h := hre y₀ hy₀R (fun t => 1 ≤ t)
    unfold tailGe
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hc : G.cell x = I' ∧ hi ≤ f x
    · have hc' : G.cell x = G.cell y₀ ∧ 1 ≤ g x := ⟨hc.1.trans hy₀.symm, (hgc x).2.1.2 hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc']
      exact (hratio x (hRsP1 y₀ hy₀R x hc'.1).1).1
    · have hc' : ¬(G.cell x = G.cell y₀ ∧ 1 ≤ g x) := fun h' =>
        hc ⟨h'.1.trans hy₀, (hgc x).2.1.1 h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc', mul_zero]
  have ht1 : α / 2 * Gp.cellMass sdp.c (Gp.cell (e x₀)) ≤
      tailLe Gp sdp.c gp (Gp.cell (e x₀)) 0 := by
    obtain ⟨c1, c2⟩ := hCM x₀ hx₀R
    rw [hx₀] at c1
    have h2 := mul_le_mul_of_nonneg_left c1 hα.le
    linarith [mul_nonneg hα.le c2]
  have ht2 : α / 2 * Gp.cellMass sdp.c (Gp.cell (e y₀)) ≤
      tailGe Gp sdp.c gp (Gp.cell (e y₀)) 1 := by
    obtain ⟨c1, c2⟩ := hCM y₀ hy₀R
    rw [hy₀] at c1
    have h2 := mul_le_mul_of_nonneg_left c1 hα.le
    linarith [mul_nonneg hα.le c2]
  have hII : Gp.cell (e y₀) = Gp.cell (e x₀) ∨ Gp.Adj (Gp.cell (e x₀)) (Gp.cell (e y₀)) := by
    rcases hcase with h | ⟨hne, hd1⟩
    · left
      rw [h]
    · right
      refine ⟨fun h => hne ?_, e x₀, e y₀, rfl, rfl, ?_⟩
      · rw [← hx₀, ← hy₀]
        exact hRsP3 x₀ hx₀R y₀ hy₀R h
      · rw [(primEmb_ball hk4 hkL hn a x₀ 1 fun y' hy' =>
          window_depth hk4 hnear0 (by omega) y' hy').1 y₀ hd₀]
        exact hd1
  -- the clip on the primary square
  have hclipP := hpc A Gp hGpC hGpx hGpy gp (Gp.cell (e x₀)) (Gp.cell (e y₀)) 0 1 hII ht1 ht2
  norm_num at hclipP
  -- the comparison of the Green functions on the chart of the tile
  have hchart : ChartPair {x | inWindow L k a x} (fun x => x) e H (Hp A) :=
    { inj₁ := fun _ _ _ _ h => h
      inj₂ := primEmb_injOn hk4 hkL hn _
      ball₁ := fun _ _ _ => ⟨fun _ _ => rfl, fun w' hw' => ⟨w', hw', rfl⟩⟩
      ball₂ := fun y ρ' hy' => primEmb_ball hk4 hkL hn _ y ρ' hy'
      agree := fun y hy' y' hy'' => (hagree A y y' hy' hy'').symm }
  have hcmp : ∀ y z, NearTile L k a D y → inWindow L k a z →
      ‖green H β ν y z - green (Hp A) β (νp A) (e y) (e z)‖ ≤ 2457 * N * E := by
    intro y z hyD hz
    have hx : ∀ y', torusDist y y' ≤ rc → y' ∈ {x | inWindow L k a x} :=
      fun y' hy' => window_depth hk4 hyD (by omega) y' hy'
    have hη' : ∀ y', torusDist y y' ≤ rc → ‖ν y' - νp A (e y')‖ ≤ η := fun y' hy' => by
      refine hloc A y' (entrance_near_mono (entrance_near_trans hyD ?_) hDrc)
      rw [entrance_dist_comm]
      exact hy'
    have hΦ : ∀ y' ∈ {x | inWindow L k a x}, ‖ν y' - νp A (e y')‖ ≤ 1 := fun y' _ => by
      have h1 := hνw y'
      have h2 := hνp A (e y')
      calc ‖ν y' - νp A (e y')‖ = ‖(ν y' - w) - (νp A (e y') - w)‖ := by ring_nf
        _ ≤ ‖ν y' - w‖ + ‖νp A (e y') - w‖ := norm_sub_le _ _
        _ ≤ 1 := by linarith
    have hG' := green_compare hH (hHp A).1 hZ3 hHR hHS (hHp A).2.1 (hHp A).2.2 hβ hβZ
      (fun x => (hy x).1) (fun x => (hyp A x).1) hchart hx hη' hΦ (z := z) hz
    refine hG'.trans ?_
    have h19 := hZN 19 (by norm_num)
    have h17 := hZN 17 (by norm_num)
    calc 2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * rc / 2) + 257 * Z ^ 17 * η
        ≤ 2200 * N * E + 257 * N * E := by gcongr
      _ = 2457 * N * E := by ring
  -- the energies
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Site L),
      S = Rs.filter fun x => cellDist Gp (Gp.cell (e x)) (Gp.cell (e x₀)) ≤ 3 * r := ⟨_, rfl⟩
  have hSR : ∀ x ∈ S, x ∈ Rs := fun x hx => by
    rw [hSdef, Finset.mem_filter] at hx
    exact hx.1
  have hSB : S ⊆ cellBall G (3 * r) I := by
    intro x hx
    rw [hSdef, Finset.mem_filter] at hx
    obtain ⟨x', hx'R, hex, hd⟩ := hRsP4 (e x) hx.2
    have : x' = x := hinj hx'R hx.1 hex
    subst this
    simp only [cellBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hx₀]
    exact hd
  have hBp : cellBall Gp (3 * r) (Gp.cell (e x₀)) = S.image e := by
    ext s
    simp only [cellBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hSdef]
    constructor
    · intro hs
      obtain ⟨x, hxR, rfl, -⟩ := hRsP4 s hs
      exact ⟨x, ⟨hxR, hs⟩, rfl⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
  have hinjS : Set.InjOn e ↑S := hinj.mono fun x hx => hSR x hx
  have hZNE : 48 * Z * E + 18 * (2457 * N * E) ≤ 50000 * N * E := by
    have h1 := hZN 1 (by norm_num)
    rw [pow_one] at h1
    linarith [mul_le_mul_of_nonneg_right h1 hE0, mul_nonneg (Nat.cast_nonneg N) hE0]
  have hcmpS : ∀ x ∈ S, ∀ z ∈ S,
      sdp.c (e x) * sdp.P (e x) (e z) ≤ sd.c x * sd.P x z + 50000 * N * E := by
    intro x hx z hz
    have hxR := hSR x hx
    have hzR := hSR z hz
    rw [hsd, hsdp, entrance_cond hK hβ H ν hy0 x z,
      entrance_cond hK hβ (Hp A) (νp A) (hyp0 A) (e x) (e z)]
    have hgd : |‖green H β ν x z‖ - ‖green (Hp A) β (νp A) (e x) (e z)‖| ≤ 2457 * N * E :=
      (abs_norm_sub_norm_le _ _).trans (hcmp x z (hRsNear x hxR) (hRsW z hzR))
    have h := entrance_cond_diff (Z := Z) hβ hK hβK hKZ hE0
      ⟨(hy0 x).le, (hy x).2⟩ ⟨(hy0 z).le, (hy z).2⟩ ⟨(hyp0 A (e z)).le, (hyp A (e z)).2⟩
      (hdiff x hxR) (hdiff z hzR) ⟨norm_nonneg _, hGb x z⟩ ⟨norm_nonneg _, hGpb A _ _⟩ hgd
    linarith
  have hEcmp := entrance_energy_cmp sd sdp e hSB hinjS hBp g gp
    (fun x hx => hgpe x (hSR x hx)) (fun x => ⟨(hgc x).2.2.1, (hgc x).2.2.2⟩) hcond
    (by positivity) hcmpS
  have hScard : S.card ≤ N ^ 2 := by
    have h1 : S.card ≤ Rs.card := by
      rw [hSdef]
      exact Finset.card_filter_le _ _
    exact h1.trans (hRscard.trans (Nat.pow_le_pow_left hDN 2))
  have hScardR : ((S.card : ℝ)) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have h := Nat.pow_le_pow_left hScard 2
    rw [← pow_mul] at h
    exact_mod_cast h
  have herr : C₁ * (50000 * N * E * (S.card : ℝ) ^ 2 / 2) ≤ 1 / 4 := by
    have hNE : 0 ≤ (N : ℝ) * E := by positivity
    calc C₁ * (50000 * N * E * (S.card : ℝ) ^ 2 / 2) ≤ C₁ * (25000 * (N * E) * (N : ℝ) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ hC₁.le
          linarith [mul_le_mul_of_nonneg_left hScardR hNE]
      _ = 100000 * C₁ * (N : ℝ) ^ 5 * E / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  have hEg : 3 / 4 ≤ C₁ * pairEnergy sd (cellBall G (3 * r) I) g := by
    have h := mul_le_mul_of_nonneg_left hEcmp hC₁.le
    linarith
  -- the Lipschitz step
  have hb0 : 0 < hi - lo := by linarith
  have hgz : ∀ x z, (g x - g z) ^ 2 * (hi - lo) ^ 2 ≤ (f x - f z) ^ 2 := by
    intro x z
    have h := entrance_clamp ((f x - lo) / (hi - lo)) ((f z - lo) / (hi - lo))
    have e1 : ((f x - lo) / (hi - lo) - (f z - lo) / (hi - lo)) ^ 2 =
        (f x - f z) ^ 2 / (hi - lo) ^ 2 := by
      field_simp
      ring
    rw [e1, le_div_iff₀ (by positivity)] at h
    rw [hg]
    exact h
  have hLip : pairEnergy sd (cellBall G (3 * r) I) g * (hi - lo) ^ 2 ≤
      pairEnergy sd (cellBall G (3 * r) I) f := by
    unfold pairEnergy
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgz x z) (hcond x z)
  rw [max_eq_left hb0.le]
  have h1 := mul_le_mul_of_nonneg_right hEg (sq_nonneg (hi - lo))
  have h2 := mul_le_mul_of_nonneg_left hLip hC₁.le
  linarith

/-- `ℓ = (K/β)^{1/2} ≤ L` when `K/β ≤ M^{100}`, `B₀ > 4000`, `M > 1` and there are at least four
tiles per axis. -/
private theorem entrance_sqrt_le_side {M B₀ K β : ℝ} (hM : 1 < M) (hB₀ : 4000 < B₀) {L k : ℕ}
    (hk : k = tileCount L (tileTarget M B₀)) (hk4 : 4 ≤ k) (hKβ : K / β ≤ M ^ 100) :
    Real.sqrt (K / β) ≤ (L : ℝ) := by
  have hN₀ : 1 ≤ tileTarget M B₀ := by
    unfold tileTarget
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)).ne'
  obtain ⟨hN1, hN2, -, -⟩ := tileLen_bounds hN₀ hk hk4
  have hTL : tileTarget M B₀ ≤ L :=
    hN1.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hN2)
  have hLR : (tileTarget M B₀ : ℝ) ≤ L := by exact_mod_cast hTL
  have hMB : M ^ B₀ ≤ (tileTarget M B₀ : ℝ) := by
    unfold tileTarget
    exact Nat.le_ceil _
  have h100 : (M ^ 100 : ℝ) ≤ M ^ B₀ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM.le (by push_cast; linarith)
  have hM100 : (1 : ℝ) ≤ M ^ 100 := one_le_pow₀ hM.le
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by positivity) hL1
  rw [Real.sqrt_le_left (by linarith)]
  linarith

/-- The clip (17.7) on the host (Section 17.3): for primary form constants
`0 < a₋`, `a₊`, primary moment bounds `J₀`, `J₆₀` and a tail level `α > 0` there are `r ≥ 2` and
`C > 0` such that for `B₀ > 4000` and `M ≥ M₀`, primary squares that agree with the host on their
windows, with positive roots within `1/16` of `w` (`Im w = 1`), `J_0 ≤ J₀`, `J_60 ≤ J₆₀` and
(17.3) on some grid comparable to `ℓ = (K/β)^{1/2}`, and a host positive root within
`1/2` of `w` and within `e^{−Z^5}` (`Z = M^{100}`) of the primary root of `a` on the `N_tile/3`
neighbourhood of every tile `a`, the host data satisfy the clip at `(α, r, C)` on every
cyclically ordered host grid comparable to `ℓ`. -/
theorem host_clip (am ap J₀ J₆₀ α : ℝ) (ham : 0 < am) (hα : 0 < α) :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ C : ℝ, 0 < C ∧
      ∀ B₀ : ℝ, 4000 < B₀ → ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : ℕ) [NeZero L] (k : ℕ), k = tileCount L (tileTarget M B₀) →
      4 ≤ k → ∀ (n : ℕ) [NeZero n], n = 6 * tileLen L k →
      ∀ K β : ℝ, 0 < β → β⁻¹ ≤ M ^ 100 → 1 ≤ K / β → K / β ≤ M ^ 100 →
      ∀ w : ℂ, w.im = 1 →
      ∀ (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
        (νp : Fin k × Fin k → Site n → ℂ),
      RealSym H → RangeLe H (M ^ 100) → RowSumLe H (M ^ 100) →
      (∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100)) →
      (∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z) →
      (∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧ (∀ x, ‖νp a x - w‖ ≤ 1 / 16) ∧
        (resp K β (Hp a) (νp a)).J 0 ≤ J₀ ∧ (resp K β (Hp a) (νp a)).J 60 ≤ J₆₀ ∧
        ∃ G : CellGrid n, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) ∧
          FormEquiv (SpatialData.ofResp (resp K β (Hp a) (νp a))) G am ap) →
      ∀ ν : Site L → ℂ, IsPositiveRoot H 0 β ν → (∀ x, ‖ν x - w‖ ≤ 1 / 2) →
      (∀ (a : Fin k × Fin k) (x : Site L),
        NearTile L k (a.1.val, a.2.val) (tileLen L k / 3) x →
          ‖ν x - νp a (primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5)) →
      ∀ G : CellGrid L, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
        (∀ t : ZMod L, (G.cx (t + 1)).val = (G.cx t).val ∨
          (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁) →
        (∀ t : ZMod L, (G.cy (t + 1)).val = (G.cy t).val ∨
          (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂) →
        ClipBound (SpatialData.ofResp (resp K β H ν)) G α r C := by
  obtain ⟨Cg, hCg, hchange⟩ := spatial_changeGrid (1 / 3) 1 (1 / 36) (9 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨r, hr, C₁, hC₁, hclip⟩ := clip (am / Cg) (max ap 0 * Cg) J₀ J₆₀ 9 (1 / 36) (9 / 4)
    (α / 2) (div_pos ham hCg) (by norm_num) (by positivity)
  refine ⟨r, hr, 4 * C₁ / 3, by positivity, ?_⟩
  intro B₀ hB₀
  have hev : ∀ᶠ M : ℝ in Filter.atTop, 100 ≤ M ∧ 8 * (r : ℝ) + 8 ≤ M ∧
      100000 * C₁ * (2 * M ^ B₀) ^ 5 * Real.exp (-M) ≤ 1 :=
    (Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (entrance_ev_poly _ _ _))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max M₁ 100, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro M hM L _ k hk hk4 n _ hn K β hβ hβZ hKβ1 hKβ2 w hw H Hp νp hH hHR hHS hHp hagree hprim
    ν _ hνw hloc G hG hox hoy
  obtain ⟨h100, hrM, hsm⟩ := hM₁ M (le_trans (le_max_left _ _) hM)
  have hM1 : 1 ≤ M := by linarith
  have hMX : M ≤ M ^ B₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) ≤ B₀ by linarith)
    rwa [Real.rpow_one] at this
  have hN₀ : 1 ≤ tileTarget M B₀ := by
    have h1 : M ^ B₀ ≤ (⌈M ^ B₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (1 : ℝ) ≤ ⌈M ^ B₀⌉₊ := by linarith
    exact_mod_cast h2
  obtain ⟨hN1, hNL, hkL, hN4⟩ := tileLen_bounds hN₀ hk hk4
  have hNX : M ^ B₀ ≤ (tileLen L k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN1)
  have hNX2 : (tileLen L k : ℝ) ≤ 2 * M ^ B₀ := by
    have h1 : (4 * tileLen L k : ℝ) < 5 * tileTarget M B₀ := by exact_mod_cast hN4
    have h2 : (tileTarget M B₀ : ℝ) < M ^ B₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hN4000 : M ^ 4000 ≤ (tileLen L k : ℝ) := by
    have h1 : M ^ (4000 : ℝ) ≤ M ^ B₀ := Real.rpow_le_rpow_of_exponent_le hM1 hB₀.le
    rw [show (4000 : ℝ) = ((4000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    linarith
  have hsmall : 100000 * C₁ * (tileLen L k : ℝ) ^ 5 * Real.exp (-M) ≤ 1 := by
    have h5 : (tileLen L k : ℝ) ^ 5 ≤ (2 * M ^ B₀) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNX2 5
    have hE := (Real.exp_pos (-M)).le
    refine le_trans ?_ hsm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) hE
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ1
    linarith
  have hℓ1 : 1 ≤ Real.sqrt (K / β) := Real.one_le_sqrt.2 hKβ1
  have hℓn : Real.sqrt (K / β) ≤ n := by
    have h1 : Real.sqrt (K / β) ≤ M ^ 50 :=
      (Real.sqrt_le_left (by positivity)).2 (by rw [← pow_mul]; exact hKβ2)
    have h2 : M ^ 50 ≤ M ^ 4000 := pow_le_pow_right₀ hM1 (by norm_num)
    have h3 : (tileLen L k : ℝ) ≤ n := by
      rw [hn]
      push_cast
      linarith [(Nat.cast_nonneg (tileLen L k) : (0 : ℝ) ≤ tileLen L k)]
    linarith
  have hpc : ∀ (a : Fin k × Fin k) (Gp : CellGrid n),
      Gp.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
      (∀ t : ZMod n, (Gp.cx (t + 1)).val = (Gp.cx t).val ∨
        (Gp.cx (t + 1)).val = ((Gp.cx t).val + 1) % Gp.k₁) →
      (∀ t : ZMod n, (Gp.cy (t + 1)).val = (Gp.cy t).val ∨
        (Gp.cy (t + 1)).val = ((Gp.cy t).val + 1) % Gp.k₂) →
      ClipBound (SpatialData.ofResp (resp K β (Hp a) (νp a))) Gp (α / 2) r C₁ := by
    intro a Gp hGp hpx hpy
    obtain ⟨hroot, hνpw, hJ0, hJ60, G₀, hG₀, hFE⟩ := hprim a
    have hMk := resp_isMarkov (hHp a).1 hK hβ hroot
    obtain ⟨hBM, hcm⟩ := resp_bounds hβ hKβ1 hℓn (Hp a) hw
      (fun x => (hνpw x).trans (by norm_num))
    have hFE' : FormEquiv (SpatialData.ofResp (resp K β (Hp a) (νp a))) Gp (am / Cg)
        (max ap 0 * Cg) := by
      intro f
      obtain ⟨h1, h2⟩ := hFE f
      have hc1 := (hchange n _ _ G₀ Gp hMk.1 hℓ1 hG₀ hGp (hcm G₀ hG₀) (hcm Gp hGp) f).1
      have hc2 := (hchange n _ _ Gp G₀ hMk.1 hℓ1 hGp hG₀ (hcm Gp hGp) (hcm G₀ hG₀) f).1
      have hf0 := entrance_form_nonneg G₀ _ f hMk.1
      constructor
      · calc am / Cg * Gp.form (SpatialData.ofResp (resp K β (Hp a) (νp a))).c f ≤
            am / Cg * (Cg * G₀.form (SpatialData.ofResp (resp K β (Hp a) (νp a))).c f) :=
              mul_le_mul_of_nonneg_left hc2 (div_pos ham hCg).le
          _ = am * G₀.form (SpatialData.ofResp (resp K β (Hp a) (νp a))).c f := by
              field_simp
          _ ≤ _ := h1
      · calc _ ≤ ap * G₀.form (SpatialData.ofResp (resp K β (Hp a) (νp a))).c f := h2
          _ ≤ max ap 0 * G₀.form (SpatialData.ofResp (resp K β (Hp a) (νp a))).c f :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hf0
          _ ≤ max ap 0 * (Cg * Gp.form (SpatialData.ofResp (resp K β (Hp a) (νp a))).c f) :=
              mul_le_mul_of_nonneg_left hc1 (le_max_right _ _)
          _ = _ := by ring
    intro f I I' lo hi hII' htl htg
    exact hclip n _ Gp (Real.sqrt (K / β)) hMk hℓ1 hGp hpx hpy (hcm Gp hGp) hFE'
      (by rw [resp_Jmom hK hβ]; exact hJ0) (by rw [resp_Jmom hK hβ]; exact hJ60) hBM
      f I I' lo hi hII' htl htg
  exact entrance_core M h100 r hrM hα hC₁ L k hk4 hkL n hn hNL hN4000 hsmall K β hβ hβZ hKβ1
    hKβ2 w hw H Hp νp hH hHR hHS hHp hagree (fun a => (hprim a).2.1) hpc ν hνw hloc G hG hox hoy

/-- Lemma 13: primary squares of side `6N_tile` that agree with the host on their
windows, each with a positive root near `w = m/Y` (`Im w = 1`), (17.2) and
(17.3), give a host positive root near `w` with (17.2) and (17.3), uniformly in the host
side, with `Z = M^{100}` bounding `β⁻¹`, `ℓ² = K/β`, the ranges and the absolute row sums. -/
theorem entrance (𝔅 𝔙 : Finset ℕ) (Cb Cv : ℕ → ℝ) (am ap : ℝ) (ha : 0 < am ∧ am ≤ ap) :
    ∃ Cb' Cv' : ℕ → ℝ, ∃ am' ap' : ℝ, 0 < am' ∧ am' ≤ ap' ∧
      ∀ B₀ : ℝ, 4000 < B₀ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ (L : ℕ) [NeZero L] (k : ℕ), k = tileCount L (tileTarget M B₀) →
      4 ≤ k → ∀ (n : ℕ) [NeZero n], n = 6 * tileLen L k →
      ∀ K β : ℝ, 0 < β → β⁻¹ ≤ M ^ 100 → 1 ≤ K / β → K / β ≤ M ^ 100 →
      ∀ w : ℂ, w.im = 1 →
      ∀ (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
        (νp : Fin k × Fin k → Site n → ℂ),
      RealSym H → RangeLe H (M ^ 100) → RowSumLe H (M ^ 100) →
      (∀ a, RealSym (Hp a) ∧ RangeLe (Hp a) (M ^ 100) ∧ RowSumLe (Hp a) (M ^ 100)) →
      (∀ a x z, inWindow L k (a.1.val, a.2.val) x → inWindow L k (a.1.val, a.2.val) z →
        Hp a (primEmb L k n (a.1.val, a.2.val) x) (primEmb L k n (a.1.val, a.2.val) z) =
          H x z) →
      (∀ a, IsPositiveRoot (Hp a) 0 β (νp a) ∧ (∀ x, ‖νp a x - w‖ ≤ δ) ∧
        AnalyticGap (analyticQ (green (Hp a) β (νp a)) β) δ ∧
        SpatialBounds (resp K β (Hp a) (νp a)) (insert 0 (insert 60 𝔅)) (insert 3 𝔙) Cb Cv ∧
        ∃ G : CellGrid n, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) ∧
          FormEquiv (SpatialData.ofResp (resp K β (Hp a) (νp a))) G am ap) →
      ∃ ν : Site L → ℂ, IsPositiveRoot H 0 β ν ∧ (∀ x, ‖ν x - w‖ ≤ ε) ∧
        AnalyticGap (analyticQ (green H β ν) β) ε ∧ SpatialBounds (resp K β H ν) 𝔅 𝔙 Cb' Cv' ∧
        ∀ G : CellGrid L, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) →
          FormEquiv (SpatialData.ofResp (resp K β H ν)) G am' ap' := by
  -- the low order constants, all before `B₀`
  obtain ⟨α, hα, hlow⟩ := form_lower (Cb 0 + 1) (Cb 60 + 1) 9 (1 / 36) (9 / 4) (by norm_num)
  obtain ⟨r, -, C, hC, hclip⟩ := host_clip am ap (Cb 0) (Cb 60) α ha.1 hα
  obtain ⟨amc, hamc, hlow'⟩ := hlow r C hC
  obtain ⟨apc, hapc, hup⟩ := form_upper (Cb 60 + 1) 9 (9 / 4)
  obtain ⟨Cg, hCg, hchange⟩ :=
    spatial_changeGrid (1 / 3) 1 (1 / 36) (9 / 4) (by norm_num) (by norm_num)
  refine ⟨fun b => Cb b + 1, fun v => max (Cv v + 1) (123 * (Cv 3 + 1)),
    min (amc / Cg) (apc * Cg), apc * Cg, lt_min (div_pos hamc hCg) (mul_pos hapc hCg),
    min_le_right _ _, ?_⟩
  intro B₀ hB₀ ε hε0 hε1
  -- `B₀` and `ε` fixed: the host root, the transfer of (17.2) and the host clip
  obtain ⟨M₁, hM₁, hroot⟩ := host_root B₀ hB₀ ε ⟨hε0, hε1⟩
  obtain ⟨M₂, -, htr⟩ := spatial_transfer (insert 0 (insert 60 𝔅)) 𝔙 Cb Cv B₀ hB₀
  obtain ⟨M₃, -, hcl⟩ := hclip B₀ hB₀
  refine ⟨min (ε / 4) (1 / 16), lt_min (by linarith) (by norm_num), max (max M₁ M₂) M₃,
    lt_of_lt_of_le hM₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro M hM L _ k hk hk4 n _ hn K β hβ hβZ hKβ1 hKβZ w hw H Hp νp hH hR hS hprim hag hp
  have hM1 : M₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : M₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM3 : M₃ ≤ M := (le_max_right _ _).trans hM
  obtain ⟨ν, hνroot, hνw, hνgap, -, hνloc⟩ := hroot M hM1 L k hk hk4 n hn β hβ hβZ w hw H Hp νp
    hH hR hS hprim hag fun a => ⟨(hp a).1, (hp a).2.1, (hp a).2.2.1⟩
  have hν12 : ∀ x, ‖ν x - w‖ ≤ 1 / 2 := fun x => (hνw x).trans hε1
  have hp16 : ∀ a x, ‖νp a x - w‖ ≤ 1 / 16 := fun a x =>
    ((hp a).2.1 x).trans (min_le_right _ _)
  -- (17.2) on the host at `{0, 60} ∪ 𝔅` and `𝔙`
  have hSB := htr M hM2 L k hk hk4 n hn K β hβ hβZ hKβ1 hKβZ w hw H Hp νp hH hR hS hprim hag
    (fun a => ⟨(hp a).1, hp16 a, (hp a).2.2.2.1⟩) ν hνroot hν12 hνloc
  -- the one-torus inputs of (17.3) on the host
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ1
    linarith
  have hℓ : 1 ≤ Real.sqrt (K / β) := Real.one_le_sqrt.2 hKβ1
  have hℓL : Real.sqrt (K / β) ≤ (L : ℝ) :=
    entrance_sqrt_le_side (lt_of_lt_of_le hM₁ hM1) hB₀ hk hk4 hKβZ
  have hmk := resp_isMarkov hH hK hβ hνroot
  obtain ⟨hball, hmass⟩ := resp_bounds hβ hKβ1 hℓL H hw hν12
  have hJ0 : (SpatialData.ofResp (resp K β H ν)).Jmom (Real.sqrt (K / β)) 0 ≤ Cb 0 + 1 := by
    rw [resp_Jmom hK hβ H ν 0]
    exact hSB.1 0 (by simp)
  have hJ60 : (SpatialData.ofResp (resp K β H ν)).Jmom (Real.sqrt (K / β)) 60 ≤ Cb 60 + 1 := by
    rw [resp_Jmom hK hβ H ν 60]
    exact hSB.1 60 (by simp)
  obtain ⟨G₀, hG₀, hox, hoy⟩ := grid_cyclic_exists (l := L) (Real.sqrt (K / β)) hℓ
  have hcl0 := hcl M hM3 L k hk hk4 n hn K β hβ hβZ hKβ1 hKβZ w hw H Hp νp hH hR hS hprim hag
    (fun a => ⟨(hp a).1, hp16 a, (hp a).2.2.2.1.1 0 (by simp), (hp a).2.2.2.1.1 60 (by simp),
      (hp a).2.2.2.2⟩) ν hνroot hν12 hνloc G₀ hG₀ hox hoy
  have hlo := hlow' L (SpatialData.ofResp (resp K β H ν)) G₀ (Real.sqrt (K / β)) hmk hℓ hG₀
    hox hoy (hmass G₀ hG₀) hJ0 hJ60 hball hcl0
  have hhi := hup L (SpatialData.ofResp (resp K β H ν)) G₀ (Real.sqrt (K / β)) hmk hℓ hG₀
    hox hoy (fun I => (hmass G₀ hG₀ I).2) hJ60 hball
  refine ⟨ν, hνroot, hνw, hνgap, ⟨fun b hb => hSB.1 b (by simp [hb]), hSB.2⟩, fun G hG f => ?_⟩
  -- change of grid between `G₀` and `G`
  have hch := (hchange L (SpatialData.ofResp (resp K β H ν)).c (Real.sqrt (K / β)) G G₀ hmk.1
    hℓ hG hG₀ (hmass G hG) (hmass G₀ hG₀) f).1
  have hch' := (hchange L (SpatialData.ofResp (resp K β H ν)).c (Real.sqrt (K / β)) G₀ G hmk.1
    hℓ hG₀ hG (hmass G₀ hG₀) (hmass G hG) f).1
  have hlo_f := hlo f
  have hhi_f := hhi f
  -- closing step: `𝒟_c ≥ 0` and the products of the constants
  have hD0 := entrance_form_nonneg G (SpatialData.ofResp (resp K β H ν)).c f hmk.1
  constructor
  · calc min (amc / Cg) (apc * Cg) * G.form (SpatialData.ofResp (resp K β H ν)).c f
        ≤ amc / Cg * G.form (SpatialData.ofResp (resp K β H ν)).c f :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hD0
      _ ≤ amc / Cg * (Cg * G₀.form (SpatialData.ofResp (resp K β H ν)).c f) :=
          mul_le_mul_of_nonneg_left hch (div_pos hamc hCg).le
      _ = amc * G₀.form (SpatialData.ofResp (resp K β H ν)).c f := by
          field_simp
      _ ≤ _ := hlo_f
  · calc pairEnergy (SpatialData.ofResp (resp K β H ν)) Finset.univ f
        ≤ apc * G₀.form (SpatialData.ofResp (resp K β H ν)).c f := hhi_f
      _ ≤ apc * (Cg * G.form (SpatialData.ofResp (resp K β H ν)).c f) :=
          mul_le_mul_of_nonneg_left hch' hapc.le
      _ = apc * Cg * G.form (SpatialData.ofResp (resp K β H ν)).c f := by ring

end Anderson2D.Host
