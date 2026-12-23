module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists

/-!
# Edges of length two

The edge representation (16.5) [pa:edges] of an input on a list, §16.1 of Proposition 12
[pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The telescoping sum along a path whose edges carry alternating signs, used for (16.5)
[pa:edges]. -/
private lemma edges_alt_sum (g : ℕ → ℝ) {j L : ℕ} (h : j ≤ L) :
    ∑ r ∈ Finset.Ico j L, (-1 : ℝ) ^ (r - j) * (g r + g (r + 1)) =
      g j - (-1 : ℝ) ^ (L - j) * g L := by
  induction L, h using Nat.le_induction with
  | base => simp
  | succ L h ih =>
    rw [Finset.sum_Ico_succ_top h, ih, Nat.sub_add_comm h, pow_succ]
    ring

/-- The weights of (16.5) [pa:edges] on a path of `L` edges whose vertex `pos p` carries the
coefficient `v p`: the alternating partial sums. Under the alternating sum condition they
represent the coefficients as a sum over the edges, and their squares sum to at most
`L(L + 1)‖v‖²`. -/
private lemma edges_weights {ι : Type*} (P : Finset ι) (pos : ι → ℕ) (L : ℕ)
    (hpos : ∀ p ∈ P, pos p ≤ L) (hinj : Set.InjOn pos P) (v : ι → ℝ) :
    (∑ p ∈ P, (-1 : ℝ) ^ pos p * v p = 0 → ∀ g : ℕ → ℝ,
      ∑ r ∈ Finset.range L,
          (∑ p ∈ P, if pos p ≤ r then (-1 : ℝ) ^ (r - pos p) * v p else 0) *
            (g r + g (r + 1)) =
        ∑ p ∈ P, v p * g (pos p)) ∧
    ∑ r ∈ Finset.range L,
        (∑ p ∈ P, if pos p ≤ r then (-1 : ℝ) ^ (r - pos p) * v p else 0) ^ 2 ≤
      L * (L + 1) * ∑ p ∈ P, v p ^ 2 := by
  constructor
  · intro h0 g
    have hpath : ∀ p ∈ P,
        ∑ r ∈ Finset.range L,
            (if pos p ≤ r then (-1 : ℝ) ^ (r - pos p) * v p else 0) * (g r + g (r + 1)) =
          v p * g (pos p) - ((-1 : ℝ) ^ L * g L) * ((-1 : ℝ) ^ pos p * v p) := by
      intro p hp
      have hI : (Finset.range L).filter (fun r => pos p ≤ r) = Finset.Ico (pos p) L := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      have hsign : (-1 : ℝ) ^ (L - pos p) = (-1) ^ L * (-1) ^ pos p := by
        rw [← pow_add, show L + pos p = L - pos p + 2 * pos p by have := hpos p hp; omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter, hI]
      calc ∑ r ∈ Finset.Ico (pos p) L, (-1 : ℝ) ^ (r - pos p) * v p * (g r + g (r + 1))
          = v p * ∑ r ∈ Finset.Ico (pos p) L, (-1 : ℝ) ^ (r - pos p) * (g r + g (r + 1)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = _ := by
            rw [edges_alt_sum g (hpos p hp), hsign]
            ring
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl hpath, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h0, mul_zero, sub_zero]
  · have hcard : P.card ≤ L + 1 := by
      have := Finset.card_le_card_of_injOn pos (t := Finset.range (L + 1))
        (fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (hpos p hp))) hinj
      simpa using this
    have hw : ∀ r, (∑ p ∈ P, if pos p ≤ r then (-1 : ℝ) ^ (r - pos p) * v p else 0) ^ 2 ≤
        (L + 1) * ∑ p ∈ P, v p ^ 2 := by
      intro r
      have habs : |∑ p ∈ P, if pos p ≤ r then (-1 : ℝ) ^ (r - pos p) * v p else 0| ≤
          ∑ p ∈ P, |v p| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        split_ifs
        · simp [abs_mul]
        · simp
      calc _ ≤ (∑ p ∈ P, |v p|) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ P.card * ∑ p ∈ P, |v p| ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ (L + 1) * ∑ p ∈ P, v p ^ 2 := by
            simp only [sq_abs]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine (Finset.sum_le_sum fun r _ => hw r).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- The path of (16.5) [pa:edges] through the sites of a set `P` of one parity class, in the
variable `t = a + b`: the `a` coordinate moves by `0` or `2` when `t` grows by `2`, the path
passes through every site of `P`, and between two sites of `P` it stays in the coordinate
range. -/
private lemma edges_path {a b : Fin kk → ℤ} (ha : StrictMono a) (hb : Monotone b)
    (hab : ∀ i, Even (a i - b i)) {R : ℝ} (hR : ∀ i, |(a i : ℝ)| ≤ R ∧ |(b i : ℝ)| ≤ R)
    (P : Finset (Fin kk)) {p₀ p₁ : Fin kk} (h₀ : p₀ ∈ P) (h₁ : p₁ ∈ P)
    (hpar : ∀ p ∈ P, a p % 2 = a p₀ % 2) :
    ∃ α : ℤ → ℤ, (∀ p ∈ P, α (a p + b p) = a p) ∧
      (∀ t, Even t → α (t + 2) = α t + 2 ∨ α (t + 2) = α t) ∧
      (∀ t, a p₀ + b p₀ ≤ t → t ≤ a p₁ + b p₁ →
        |(α t : ℝ)| ≤ R ∧ |((t - α t : ℤ) : ℝ)| ≤ R) := by
  have hP : P.Nonempty := ⟨p₀, h₀⟩
  obtain ⟨α, hα⟩ : ∃ α : ℤ → ℤ,
      ∀ t, α t = P.inf' hP fun p => a p + max 0 (t - (a p + b p)) := ⟨_, fun _ => rfl⟩
  have hle : ∀ t, ∀ p ∈ P, α t ≤ a p + max 0 (t - (a p + b p)) := fun t p hp =>
    (hα t).trans_le (Finset.inf'_le _ hp)
  have hge : ∀ t x, (∀ p ∈ P, x ≤ a p + max 0 (t - (a p + b p))) → x ≤ α t := fun t x h =>
    (Finset.le_inf' _ _ h).trans_eq (hα t).symm
  have hsite : ∀ p ∈ P, α (a p + b p) = a p := by
    intro p hp
    refine le_antisymm ((hle _ p hp).trans (by simp)) (hge _ _ fun p' _ => ?_)
    rcases le_or_gt p p' with h | h
    · have := ha.monotone h
      omega
    · have := hb h.le
      omega
  have hmono : ∀ t t', t ≤ t' → α t ≤ α t' := fun t t' h =>
    hge _ _ fun p hp => (hle t p hp).trans (by omega)
  have hlip : ∀ t t', t ≤ t' → α t' - (t' - t) ≤ α t := fun t t' h =>
    hge _ _ fun p hp => by
      have := hle t' p hp
      omega
  have hparity : ∀ t, Even t → α t % 2 = a p₀ % 2 := by
    intro t ht
    obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_inf' hP fun p => a p + max 0 (t - (a p + b p))
    rw [← hα t] at e
    have h1 := hpar p hp
    have h2 := Int.even_iff.1 (hab p)
    have h3 := Int.even_iff.1 ht
    omega
  refine ⟨α, hsite, fun t ht => ?_, fun t ht₀ ht₁ => ?_⟩
  · have h1 := hparity t ht
    have h2 := hparity (t + 2) (ht.add even_two)
    have h3 := hmono t (t + 2) (by omega)
    have h4 := hlip t (t + 2) (by omega)
    omega
  · have l₀ := hmono _ _ ht₀
    have u₀ := hmono _ _ ht₁
    have l₁ := hlip _ _ ht₀
    have u₁ := hlip _ _ ht₁
    rw [hsite p₀ h₀] at l₀ l₁
    rw [hsite p₁ h₁] at u₀ u₁
    have A₀ := abs_le.1 (hR p₀).1
    have A₁ := abs_le.1 (hR p₁).1
    have B₀ := abs_le.1 (hR p₀).2
    have B₁ := abs_le.1 (hR p₁).2
    have x₀ : (a p₀ : ℝ) ≤ α t := by exact_mod_cast l₀
    have x₁ : (α t : ℝ) ≤ a p₁ := by exact_mod_cast u₀
    have y₀ : (b p₀ : ℝ) ≤ ((t - α t : ℤ) : ℝ) := by
      exact_mod_cast (show b p₀ ≤ t - α t by omega)
    have y₁ : ((t - α t : ℤ) : ℝ) ≤ b p₁ := by
      exact_mod_cast (show t - α t ≤ b p₁ by omega)
    exact ⟨abs_le.2 ⟨A₀.1.trans x₀, x₁.trans A₁.2⟩, abs_le.2 ⟨B₀.1.trans y₀, y₁.trans B₁.2⟩⟩

/-- Between two indices with no element of the gap set `G` in between, a function whose steps
outside `G` are at most `4` grows by at most `4` per index; for the runs of (16.5)
[pa:edges]. -/
private lemma edges_run_le (s : Fin kk → ℤ) (G : Finset (Fin kk))
    (hG : ∀ i i' : Fin kk, (i' : ℕ) = i + 1 → i ∉ G → s i' - s i ≤ 4) {i j : Fin kk}
    (hij : i ≤ j) (h : (G.filter (· < j)).card = (G.filter (· < i)).card) :
    s j - s i ≤ 4 * ((j : ℤ) - i) := by
  have hno : ∀ g ∈ G, i ≤ g → ¬ g < j := by
    intro g hg hig hgj
    have hss : G.filter (· < i) ⊂ G.filter (· < j) := by
      refine (Finset.ssubset_iff_of_subset
        (Finset.monotone_filter_right G fun k _ hk => lt_of_lt_of_le hk hij)).2 ⟨g, ?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨hg, hgj⟩
      · exact fun hc => absurd (Finset.mem_filter.1 hc).2 (not_lt.2 hig)
    exact (Finset.card_lt_card hss).ne' h
  have key : ∀ n : ℕ, ∀ hn : (i : ℕ) + n < kk, (i : ℕ) + n ≤ j →
      s ⟨i + n, hn⟩ - s i ≤ 4 * n := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hn hle
      have hn' : (i : ℕ) + n < kk := by omega
      have h1 := ih hn' (by omega)
      have h2 : s ⟨i + (n + 1), hn⟩ - s ⟨i + n, hn'⟩ ≤ 4 := by
        refine hG _ _ (by simp only; omega) fun hg => ?_
        exact hno _ hg (Fin.le_def.2 (by simp only; omega))
          (Fin.lt_def.2 (by simp only; omega))
      push_cast
      omega
  have hij' : (i : ℕ) ≤ j := hij
  have hk := key (j - i) (by omega) (by omega)
  have e : (⟨i + (j - i), by omega⟩ : Fin kk) = j := Fin.ext (by simp only; omega)
  rw [e] at hk
  omega

/-- (16.5) [pa:edges]: outside `C(k/D + q + 1)` dimensions, `q` the number of gaps, an input on
the sites is a sum over edges with `Σ|w_e|² ≤ CD²‖v‖²`. -/
theorem edge_rep : ∃ C : ℝ, 1 ≤ C ∧ ∀ (kk : ℕ) (a b : Fin kk → ℤ) (q : ℕ) (Dc R : ℝ),
    StrictMono a → Monotone b → (∀ i, Even (a i - b i)) → 1 ≤ Dc →
    (∀ i, |(a i : ℝ)| ≤ R ∧ |(b i : ℝ)| ≤ R) →
    (Finset.univ.filter fun i : Fin kk => ∃ i' : Fin kk, (i' : ℕ) = i + 1 ∧
      4 < a i' - a i + (b i' - b i)).card ≤ q →
    ∃ (ne : ℕ) (e : Fin ne → (ℤ × ℤ) × Bool) (W : Submodule ℝ (Fin kk → ℝ))
      (w : (Fin kk → ℝ) →ₗ[ℝ] (Fin ne → ℝ)), (ne : ℝ) ≤ C * kk ∧
      (∀ i, Even ((e i).1.1 - (e i).1.2) ∧ |((e i).1.1 : ℝ)| ≤ R ∧ |((e i).1.2 : ℝ)| ≤ R) ∧
      (kk : ℝ) - C * (kk / Dc + q + 1) ≤ Module.finrank ℝ W ∧
      ∀ v ∈ W, ∑ i, w v i ^ 2 ≤ C * Dc ^ 2 * ∑ i, v i ^ 2 ∧
        ∀ f : ℤ × ℤ → ℝ,
          ∑ i, v i * f (a i, b i) = ∑ i, w v i * (f (e i).1 + f (edgeEnd (e i))) := by
  refine ⟨8, by norm_num, fun kk a b q Dc R ha hb hab hD hR hq => ?_⟩
  have hD0 : 0 < Dc := lt_of_lt_of_le one_pos hD
  -- the variable `a + b`
  obtain ⟨s, hs⟩ : ∃ s : Fin kk → ℤ, ∀ i, s i = a i + b i := ⟨_, fun _ => rfl⟩
  have hsm : StrictMono s := fun i j h => by
    have h1 := ha h
    have h2 := hb h.le
    rw [hs, hs]
    omega
  have hse : ∀ i, s i % 2 = 0 := fun i => by
    have := Int.even_iff.1 (hab i)
    rw [hs]
    omega
  -- runs: the maximal blocks of indices with no gap
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (Fin kk), G = Finset.univ.filter fun i : Fin kk =>
      ∃ i' : Fin kk, (i' : ℕ) = i + 1 ∧ 4 < a i' - a i + (b i' - b i) := ⟨_, rfl⟩
  rw [← hGdef] at hq
  obtain ⟨run, hrun⟩ : ∃ run : Fin kk → ℕ, ∀ i, run i = (G.filter (· < i)).card :=
    ⟨_, fun _ => rfl⟩
  have hrun_mono : Monotone run := fun i j h => by
    rw [hrun, hrun]
    exact Finset.card_le_card
      (Finset.monotone_filter_right G fun k _ hk => lt_of_lt_of_le hk h)
  have hrun_q : ∀ i, run i < q + 1 := fun i => by
    rw [hrun]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hq)
  have hstep : ∀ i j : Fin kk, i ≤ j → run j = run i → s j - s i ≤ 4 * ((j : ℤ) - i) := by
    intro i j hij h
    rw [hrun, hrun] at h
    refine edges_run_le s G (fun k k' hk hkG => ?_) hij h
    by_contra hc
    refine hkG ?_
    rw [hGdef]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, k', hk, ?_⟩
    rw [hs, hs] at hc
    omega
  obtain ⟨first, hfirst, hfirst_congr⟩ : ∃ first : Fin kk → Fin kk,
      (∀ i, run (first i) = run i ∧ first i ≤ i) ∧
        ∀ i j, run i = run j → first i = first j := by
    refine ⟨fun i => (Finset.univ.filter fun j => run j = run i).min'
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩, fun i => ⟨?_, ?_⟩, fun i j h => ?_⟩
    · exact (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun j => run j = run i)
        _)).2
    · exact Finset.min'_le (Finset.univ.filter fun j => run j = run i) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    · simp only [h]
  -- parts: run, parity of `a`, window of length `Dc` in `a + b`
  obtain ⟨win, hwindef⟩ : ∃ win : Fin kk → ℤ → ℕ,
      ∀ i t, win i t = ⌊((t - s (first i) : ℤ) : ℝ) / Dc⌋₊ := ⟨_, fun _ _ => rfl⟩
  have hwin_mono : ∀ i t t', t ≤ t' → win i t ≤ win i t' := fun i t t' h => by
    rw [hwindef, hwindef]
    refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hD0.le)
    exact_mod_cast sub_le_sub_right h _
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin kk → ℕ × ℤ × ℕ, ∀ i, κ i = (run i, a i % 2, win i (s i)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Finset (ℕ × ℤ × ℕ), K = Finset.univ.image κ := ⟨_, rfl⟩
  obtain ⟨part, hpartdef⟩ : ∃ part : K → Finset (Fin kk),
      ∀ k, part k = Finset.univ.filter fun i => κ i = k.val := ⟨_, fun _ => rfl⟩
  have hpart : ∀ k : K, ∀ p ∈ part k, κ p = k.val := fun k p hp => by
    rw [hpartdef] at hp
    exact (Finset.mem_filter.1 hp).2
  have hne : ∀ k : K, (part k).Nonempty := fun k => by
    have hk : k.val ∈ Finset.univ.image κ := hKdef ▸ k.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hk
    exact ⟨i, by rw [hpartdef]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ : ∃ p₀ : K → Fin kk,
      (∀ k, p₀ k ∈ part k) ∧ ∀ k, ∀ p ∈ part k, p₀ k ≤ p :=
    ⟨fun k => (part k).min' (hne k), fun k => Finset.min'_mem _ _,
      fun k p hp => Finset.min'_le _ p hp⟩
  obtain ⟨p₁, hp₁, hmax⟩ : ∃ p₁ : K → Fin kk,
      (∀ k, p₁ k ∈ part k) ∧ ∀ k, ∀ p ∈ part k, p ≤ p₁ k :=
    ⟨fun k => (part k).max' (hne k), fun k => Finset.max'_mem _ _,
      fun k p hp => Finset.le_max' _ p hp⟩
  have hk_run : ∀ k : K, ∀ p ∈ part k, run p = k.val.1 := fun k p hp => by
    rw [← hpart k p hp, hκ]
  have hk_par : ∀ k : K, ∀ p ∈ part k, a p % 2 = k.val.2.1 := fun k p hp => by
    rw [← hpart k p hp, hκ]
  have hk_win : ∀ k : K, ∀ p ∈ part k, win p (s p) = k.val.2.2 := fun k p hp => by
    rw [← hpart k p hp, hκ]
  -- positions of the sites on the path of a part
  obtain ⟨pos, hposdef⟩ : ∃ pos : K → Fin kk → ℕ,
      ∀ k p, pos k p = ((s p - s (p₀ k)) / 2).toNat := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : K → ℕ, ∀ k, L k = pos k (p₁ k) := ⟨_, fun _ => rfl⟩
  have hpos : ∀ k, ∀ p ∈ part k, s (p₀ k) + 2 * (pos k p : ℤ) = s p := by
    intro k p hp
    have h1 := hsm.monotone (hmin k p hp)
    have h2 := hse p
    have h3 := hse (p₀ k)
    rw [hposdef]
    omega
  have hposL : ∀ k, ∀ p ∈ part k, pos k p ≤ L k := by
    intro k p hp
    have h1 := hpos k p hp
    have h2 := hpos k _ (hp₁ k)
    have h3 := hsm.monotone (hmax k p hp)
    rw [hLdef]
    omega
  have hinj : ∀ k, Set.InjOn (pos k) (part k) := by
    intro k p hp p' hp' h
    apply hsm.injective
    rw [← hpos k p hp, ← hpos k p' hp', h]
  have hfirst₁ : ∀ k, first (p₁ k) = first (p₀ k) := fun k =>
    hfirst_congr _ _ ((hk_run k _ (hp₁ k)).trans (hk_run k _ (hp₀ k)).symm)
  have hwin : ∀ k : K, ∀ t, s (p₀ k) ≤ t → t ≤ s (p₁ k) → win (p₀ k) t = k.val.2.2 := by
    intro k t h0 h1
    have e1 : win (p₀ k) (s (p₁ k)) = k.val.2.2 := by
      rw [← hk_win k _ (hp₁ k), hwindef, hwindef, hfirst₁]
    exact le_antisymm (e1 ▸ hwin_mono _ _ _ h1)
      (hk_win k _ (hp₀ k) ▸ hwin_mono _ _ _ h0)
  have hlen : ∀ k, 2 * (L k : ℝ) < Dc := by
    intro k
    have h01 := hsm.monotone (hmin k _ (hp₁ k))
    have h1 := hwin k _ le_rfl h01
    have h2 := hwin k _ h01 le_rfl
    rw [hwindef] at h1 h2
    have hfl : (0 : ℝ) ≤ ((s (p₀ k) - s (first (p₀ k)) : ℤ) : ℝ) / Dc :=
      div_nonneg (by exact_mod_cast sub_nonneg.2 (hsm.monotone (hfirst _).2)) hD0.le
    have h3 := Nat.floor_le hfl
    have h4 := Nat.lt_floor_add_one (((s (p₁ k) - s (first (p₀ k)) : ℤ) : ℝ) / Dc)
    rw [h1] at h3
    rw [h2] at h4
    have h5 := h4.trans_le (add_le_add h3 le_rfl)
    rw [div_add_one hD0.ne', div_lt_div_iff_of_pos_right hD0] at h5
    have h6 : 2 * (L k : ℤ) = s (p₁ k) - s (p₀ k) := by
      have := hpos k _ (hp₁ k)
      rw [hLdef]
      omega
    have h7 : 2 * (L k : ℝ) = (s (p₁ k) : ℝ) - s (p₀ k) := by exact_mod_cast h6
    push_cast at h5
    linarith
  -- the path of a part
  have hpath := fun k => edges_path ha hb hab hR (part k) (hp₀ k) (hp₁ k)
    (fun p hp => (hk_par k p hp).trans (hk_par k _ (hp₀ k)).symm)
  choose α hsite hα hαR using hpath
  have hsite' : ∀ k, ∀ p ∈ part k, α k (s p) = a p := fun k p hp => by
    rw [hs]
    exact hsite k p hp
  obtain ⟨vert, hvert⟩ : ∃ vert : K → ℕ → ℤ × ℤ, ∀ k r, vert k r =
      (α k (s (p₀ k) + 2 * r), s (p₀ k) + 2 * r - α k (s (p₀ k) + 2 * r)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨edge, hedgedef⟩ : ∃ edge : (Σ _ : K, ℕ) → (ℤ × ℤ) × Bool, ∀ x, edge x =
      (vert x.1 x.2, decide (α x.1 (s (p₀ x.1) + 2 * x.2 + 2) =
        α x.1 (s (p₀ x.1) + 2 * x.2) + 2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ wt : (Σ _ : K, ℕ) → (Fin kk → ℝ) →ₗ[ℝ] ℝ, ∀ x v, wt x v =
      ∑ p ∈ part x.1, if pos x.1 p ≤ x.2 then (-1 : ℝ) ^ (x.2 - pos x.1 p) * v p else 0 := by
    refine ⟨fun x => ∑ p ∈ part x.1,
      if pos x.1 p ≤ x.2 then (-1 : ℝ) ^ (x.2 - pos x.1 p) • LinearMap.proj p else 0,
      fun x v => ?_⟩
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  obtain ⟨E, hE⟩ : ∃ E : Finset (Σ _ : K, ℕ),
      E = Finset.univ.sigma fun k => Finset.range (L k) := ⟨_, rfl⟩
  have hmemE : ∀ x ∈ E, x.2 < L x.1 := fun x hx => by
    rw [hE] at hx
    exact Finset.mem_range.1 (Finset.mem_sigma.1 hx).2
  have hsumE : ∀ F : (Σ _ : K, ℕ) → ℝ,
      ∑ i, F (E.equivFin.symm i).val = ∑ k : K, ∑ r ∈ Finset.range (L k), F ⟨k, r⟩ := by
    intro F
    rw [Equiv.sum_comp E.equivFin.symm (fun x : E => F x.val), Finset.sum_coe_sort E F, hE,
      Finset.sum_sigma]
  have hsumP : ∀ F : Fin kk → ℝ, ∑ k : K, ∑ p ∈ part k, F p = ∑ i, F i := by
    intro F
    simp only [hpartdef]
    rw [Finset.sum_coe_sort K (fun k => ∑ p ∈ Finset.univ.filter (fun i => κ i = k), F p)]
    refine Finset.sum_fiberwise_of_maps_to (fun i _ => ?_) F
    rw [hKdef]
    exact Finset.mem_image_of_mem κ (Finset.mem_univ i)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin kk → ℝ) →ₗ[ℝ] (K → ℝ), ∀ v k,
      Φ v k = ∑ p ∈ part k, (-1 : ℝ) ^ pos k p * v p :=
    ⟨LinearMap.pi fun k => ∑ p ∈ part k, (-1 : ℝ) ^ pos k p • LinearMap.proj p,
      fun v k => by simp [LinearMap.coe_sum, Finset.sum_apply]⟩
  refine ⟨E.card, fun i => edge (E.equivFin.symm i).val, LinearMap.ker Φ,
    LinearMap.pi fun i => wt (E.equivFin.symm i).val, ?_, fun i => ?_, ?_, fun v hv => ?_⟩
  · -- at most `4 kk` edges: each is fixed by the last site before it, the offset and the parity
    have hlast : ∀ x ∈ E, ∃ i : Fin kk, run i = x.1.val.1 ∧ first i = first (p₀ x.1) ∧
        (s (p₀ x.1) + 2 * (x.2 : ℤ) - s i = 0 ∨ s (p₀ x.1) + 2 * (x.2 : ℤ) - s i = 2) := by
      rintro ⟨k, r⟩ hx
      have hr : r < L k := hmemE _ hx
      have htp : s (p₀ k) + 2 * (r : ℤ) < s (p₁ k) := by
        have := hpos k _ (hp₁ k)
        rw [hLdef] at hr
        omega
      have hS : (Finset.univ.filter fun i => s i ≤ s (p₀ k) + 2 * (r : ℤ)).Nonempty :=
        ⟨p₀ k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
      obtain ⟨i, hi, himax⟩ : ∃ i, s i ≤ s (p₀ k) + 2 * (r : ℤ) ∧
          ∀ j, s j ≤ s (p₀ k) + 2 * (r : ℤ) → j ≤ i :=
        ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, fun j hj =>
          Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
      have h0i : p₀ k ≤ i := himax _ (by omega)
      have hi1 : i < p₁ k := hsm.lt_iff_lt.1 (lt_of_le_of_lt hi htp)
      have hrun1 : run (p₁ k) = run (p₀ k) :=
        (hk_run k _ (hp₁ k)).trans (hk_run k _ (hp₀ k)).symm
      have hruni : run i = run (p₀ k) :=
        le_antisymm (hrun1 ▸ hrun_mono hi1.le) (hrun_mono h0i)
      refine ⟨i, hruni.trans (hk_run k _ (hp₀ k)), hfirst_congr _ _ hruni, ?_⟩
      have hik : (i : ℕ) + 1 < kk := by
        have h1 : (i : ℕ) < p₁ k := hi1
        have h2 := (p₁ k).isLt
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin kk, (j : ℕ) = i + 1 := ⟨⟨_, hik⟩, rfl⟩
      have hij : i < j := Fin.lt_def.2 (by omega)
      have hj1 : j ≤ p₁ k := by
        have h1 : (i : ℕ) < p₁ k := hi1
        exact Fin.le_def.2 (by omega)
      have hrunj : run j = run i :=
        le_antisymm ((hrun_mono hj1).trans_eq (hrun1.trans hruni.symm)) (hrun_mono hij.le)
      have h4 := hstep i j hij.le hrunj
      have hjt : s (p₀ k) + 2 * (r : ℤ) < s j := by
        by_contra hc
        exact absurd (himax j (not_lt.1 hc)) (not_le.2 hij)
      have h5 := hse i
      have h6 := hse j
      have h7 := hse (p₀ k)
      have h8 : (j : ℤ) = i + 1 := by exact_mod_cast hj
      change s (p₀ k) + 2 * (r : ℤ) - s i = 0 ∨ s (p₀ k) + 2 * (r : ℤ) - s i = 2
      omega
    choose last hlrun hlfirst hloff using fun x : E => hlast x.val x.property
    have hcard : E.card ≤ 4 * kk := by
      have hg : Function.Injective fun x : E => (last x,
          decide (s (p₀ x.val.1) + 2 * (x.val.2 : ℤ) - s (last x) = 0),
          decide (x.val.1.val.2.1 = 0)) := by
        intro x y hxy
        simp only [Prod.mk.injEq, decide_eq_decide] at hxy
        obtain ⟨h1, h2, h3⟩ := hxy
        have ht : s (p₀ x.val.1) + 2 * (x.val.2 : ℤ) = s (p₀ y.val.1) + 2 * (y.val.2 : ℤ) := by
          have hx := hloff x
          have hy := hloff y
          rw [h1] at hx h2
          omega
        have hb01 : ∀ k : K, k.val.2.1 = 0 ∨ k.val.2.1 = 1 := fun k => by
          rw [← hk_par k _ (hp₀ k)]
          omega
        have hw : ∀ z : E, z.val.1.val.2.2 = win (last z) (s (p₀ z.val.1) + 2 * (z.val.2 : ℤ)) := by
          intro z
          have hr := hmemE _ z.property
          have hle : s (p₀ z.val.1) + 2 * (z.val.2 : ℤ) ≤ s (p₁ z.val.1) := by
            have := hpos z.val.1 _ (hp₁ z.val.1)
            rw [hLdef] at hr
            omega
          rw [← hwin z.val.1 _ (by omega) hle, hwindef, hwindef, hlfirst]
        have hk : x.val.1 = y.val.1 := by
          refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
          · rw [← hlrun x, ← hlrun y, h1]
          · have hx := hb01 x.val.1
            have hy := hb01 y.val.1
            omega
          · rw [hw x, hw y, h1, ht]
        have hr : x.val.2 = y.val.2 := by
          rw [hk] at ht
          omega
        exact Subtype.ext (Sigma.ext hk (heq_of_eq hr))
      have := Fintype.card_le_of_injective _ hg
      simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
      omega
    have h1 : (E.card : ℝ) ≤ 4 * kk := by exact_mod_cast hcard
    have h2 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    linarith
  · -- the edges have even `a - b` and stay in the range
    dsimp only
    have hx := hmemE _ (E.equivFin.symm i).property
    generalize (E.equivFin.symm i).val = x at hx ⊢
    obtain ⟨k, r⟩ := x
    change r < L k at hx
    have hp := hpos k _ (hp₁ k)
    have ht1 : s (p₀ k) + 2 * (r : ℤ) ≤ s (p₁ k) := by
      rw [hLdef] at hx
      omega
    have hR' := hαR k (s (p₀ k) + 2 * (r : ℤ)) (by rw [← hs]; omega) (by rwa [← hs])
    simp only [hedgedef, hvert]
    refine ⟨?_, hR'⟩
    have := hse (p₀ k)
    rw [Int.even_iff]
    omega
  · -- the dimension: one condition per part
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fin_fun] at hrank
    have hrange : Module.finrank ℝ (LinearMap.range Φ) ≤ K.card :=
      (Submodule.finrank_le _).trans_eq (by simp)
    obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ r, n r = (Finset.univ.filter fun i => run i = r).card :=
      ⟨_, fun _ => rfl⟩
    have hKsub : K ⊆ (Finset.range (q + 1)).biUnion fun r =>
        {r} ×ˢ (({0, 1} : Finset ℤ) ×ˢ Finset.range (⌊4 * (n r : ℝ) / Dc⌋₊ + 1)) := by
      intro k hk
      rw [hKdef] at hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hk
      refine Finset.mem_biUnion.2 ⟨run i, Finset.mem_range.2 (hrun_q i), ?_⟩
      simp only [hκ, Finset.mem_product, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_range, true_and]
      refine ⟨by omega, ?_⟩
      rw [hwindef]
      refine Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hD0.le))
      have h1 := hstep (first i) i (hfirst i).2 (hfirst i).1.symm
      have h2 : (i : ℕ) + 1 - (first i : ℕ) ≤ n (run i) := by
        have hsub : Finset.Icc (first i) i ⊆ Finset.univ.filter fun j => run j = run i := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, le_antisymm (hrun_mono hj.2) ?_⟩
          rw [← (hfirst i).1]
          exact hrun_mono hj.1
        have := Finset.card_le_card hsub
        rwa [Fin.card_Icc, ← hn] at this
      have h3 : s i - s (first i) ≤ 4 * (n (run i) : ℤ) := by
        have : (first i : ℕ) ≤ i := (hfirst i).2
        omega
      exact_mod_cast h3
    have hKcard : (K.card : ℝ) ≤ 8 * kk / Dc + 2 * q + 2 := by
      have hsum : ∑ r ∈ Finset.range (q + 1), (n r : ℝ) = kk := by
        have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
          (t := Finset.range (q + 1)) (f := run) (fun i _ => Finset.mem_range.2 (hrun_q i))
        simp only [Finset.card_univ, Fintype.card_fin, ← hn] at this
        exact_mod_cast this.symm
      have h1 : K.card ≤ ∑ r ∈ Finset.range (q + 1), 2 * (⌊4 * (n r : ℝ) / Dc⌋₊ + 1) := by
        refine (Finset.card_le_card hKsub).trans (Finset.card_biUnion_le.trans_eq ?_)
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
          Finset.card_pair zero_ne_one, Finset.card_range]
      calc (K.card : ℝ)
          ≤ ∑ r ∈ Finset.range (q + 1), 2 * ((⌊4 * (n r : ℝ) / Dc⌋₊ : ℝ) + 1) := by
            exact_mod_cast h1
        _ ≤ ∑ r ∈ Finset.range (q + 1), (8 / Dc * n r + 2) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have := Nat.floor_le (show (0 : ℝ) ≤ 4 * (n r : ℝ) / Dc by positivity)
            have e : 8 / Dc * (n r : ℝ) = 2 * (4 * (n r : ℝ) / Dc) := by ring
            linarith
        _ = 8 * kk / Dc + 2 * q + 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have h1 : (kk : ℝ) ≤ K.card + Module.finrank ℝ (LinearMap.ker Φ) := by
      exact_mod_cast (show kk ≤ K.card + Module.finrank ℝ (LinearMap.ker Φ) by omega)
    have h2 : 8 * ((kk : ℝ) / Dc + q + 1) = 8 * kk / Dc + 8 * q + 8 := by ring
    have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    linarith
  · have hv0 : ∀ k : K, ∑ p ∈ part k, (-1 : ℝ) ^ pos k p * v p = 0 := fun k => by
      rw [← hΦ, LinearMap.mem_ker.1 hv, Pi.zero_apply]
    have hW := fun k => edges_weights (part k) (pos k) (L k) (hposL k) (hinj k) v
    simp only [LinearMap.pi_apply]
    refine ⟨?_, fun f => ?_⟩
    · have hbound : ∀ k : K, (L k : ℝ) * (L k + 1) ≤ Dc ^ 2 := by
        intro k
        have h1 := hlen k
        rcases Nat.eq_zero_or_pos (L k) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_mul]
          exact sq_nonneg _
        · have h2 : (1 : ℝ) ≤ L k := by exact_mod_cast h0
          rw [sq]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) hD0.le
      rw [hsumE fun x => wt x v ^ 2]
      have h0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ∑ k : K, ∑ r ∈ Finset.range (L k), wt ⟨k, r⟩ v ^ 2
          ≤ ∑ k : K, Dc ^ 2 * ∑ p ∈ part k, v p ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [hwt]
            exact (hW k).2.trans (mul_le_mul_of_nonneg_right (hbound k)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = Dc ^ 2 * ∑ i, v i ^ 2 := by rw [← Finset.mul_sum, hsumP fun i => v i ^ 2]
        _ ≤ 8 * Dc ^ 2 * ∑ i, v i ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ h0
            nlinarith [sq_nonneg Dc]
    · rw [← hsumP fun i => v i * f (a i, b i),
        hsumE fun x => wt x v * (f (edge x).1 + f (edgeEnd (edge x)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfst : ∀ r : ℕ, (edge ⟨k, r⟩).1 = vert k r := fun r => by rw [hedgedef]
      have hend : ∀ r : ℕ, edgeEnd (edge ⟨k, r⟩) = vert k (r + 1) := by
        intro r
        have ht : Even (s (p₀ k) + 2 * (r : ℤ)) := by
          have := hse (p₀ k)
          rw [Int.even_iff]
          omega
        have e2 : s (p₀ k) + 2 * ((r + 1 : ℕ) : ℤ) = s (p₀ k) + 2 * (r : ℤ) + 2 := by
          push_cast
          ring
        rw [hedgedef, hvert, hvert, e2]
        unfold edgeEnd
        rcases hα k _ ht with h | h
        · rw [ite_eq_left (decide_eq_true h), h]
          exact Prod.ext rfl (by simp only; omega)
        · rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega), h]
          exact Prod.ext rfl (by simp only; omega)
      have hsv : ∀ p ∈ part k, vert k (pos k p) = (a p, b p) := by
        intro p hp
        rw [hvert, hpos k p hp, hsite' k p hp, hs]
        exact Prod.ext rfl (by simp only; omega)
      simp only [hfst, hend, hwt]
      rw [(hW k).1 (hv0 k) fun r => f (vert k r)]
      exact Finset.sum_congr rfl fun p hp => by rw [hsv p hp]

end Anderson2D.Stage
