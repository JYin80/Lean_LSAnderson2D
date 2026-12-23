module

public import Anderson2D.Assign.Defs
public import Anderson2D.PathWarm.PathGram

/-!
# Families of short paths

The number of short paths, their place in a primary square, and (28.7) [low:M:7] with the loss of
dimension, §§28.4 and 28.6.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.ShortPath

/-- The number of short paths with roots in a square. -/
theorem short_count (l kk : ℕ) [NeZero l] (hk : 1 ≤ kk) :
    Nat.card {p : Fin kk → Site l // IsShortPath p} ≤ 2 * l ^ 2 * 4 ^ (kk - 1) := by
  have key : ∀ p : {p : Fin kk → Site l // IsShortPath p},
      ∃ c : Bool × (Fin (kk - 1) → Fin 4), ∀ (i : ℕ) (h : i + 1 < kk),
        p.val ⟨i + 1, h⟩ - p.val ⟨i, Nat.lt_of_succ_lt h⟩ =
          (![(cond c.1 1 (-1), 0), (2 * cond c.1 1 (-1), 0), (cond c.1 1 (-1), 1),
            (cond c.1 1 (-1), -1)] : Fin 4 → Site l) (c.2 ⟨i, by omega⟩) := by
    rintro ⟨p, σ, hσ, hp⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, σ = cond b 1 (-1) := by
      rcases hσ with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have hj : ∀ i : Fin (kk - 1), ∃ j : Fin 4,
        p ⟨i.val + 1, by omega⟩ - p ⟨i.val, by omega⟩ =
          (![(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)] : Fin 4 → Site l) j := by
      intro i
      have h := hp i.val (by omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
    choose c hc using hj
    refine ⟨(b, c), fun i h => ?_⟩
    rw [← hb]
    exact hc ⟨i, by omega⟩
  choose code hcode using key
  have hinj : Function.Injective fun p : {p : Fin kk → Site l // IsShortPath p} =>
      ((code p).1, p.val ⟨0, by omega⟩, (code p).2) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hb, h0, hc⟩ := h
    have hcq : code p = code q := Prod.ext hb hc
    refine Subtype.ext (funext fun ⟨i, hi⟩ => ?_)
    induction i with
    | zero => exact h0
    | succ i ih =>
      have e1 := hcode p i hi
      have e2 := hcode q i hi
      rw [hcq, ih (Nat.lt_of_succ_lt hi)] at e1
      exact sub_left_injective (e1.trans e2.symm)
  refine (Nat.card_le_card_of_injective _ hinj).trans (le_of_eq ?_)
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

/-- Inside a window of length `w < L`, a coordinate whose two neighbours are in the window is at
distance at least one from both ends. -/
private lemma count_margin {L : ℕ} [NeZero L] (S y : ZMod L) (w : ℕ) (hw : w < L)
    (h0 : (y - S).val < w) (hm : (y - 1 - S).val < w) (hp : (y + 1 - S).val < w) :
    1 ≤ (y - S).val ∧ (y - S).val + 1 < w := by
  have e : (((y - S).val : ℕ) : ZMod L) = y - S := ZMod.natCast_zmod_val _
  constructor
  · by_contra hcon
    have hu : (y - S).val = 0 := by omega
    rw [hu, Nat.cast_zero] at e
    have h : y - 1 - S = (((L - 1 : ℕ)) : ZMod L) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
      linear_combination (-1 : ZMod L) * e
    rw [h, ZMod.val_natCast_of_lt (by omega)] at hm
    omega
  · by_contra hcon
    have hu : (y - S).val + 1 = w := by omega
    have h : y + 1 - S = ((w : ℕ) : ZMod L) := by
      rw [← hu, Nat.cast_add, Nat.cast_one, e]
      ring
    rw [h, ZMod.val_natCast_of_lt hw] at hp
    omega

/-- A point within a quarter tile of the tile `a` is at distance at least one from the boundary of
the window of `a` on both axes. -/
private lemma count_depth {L k : ℕ} [NeZero L] (hk : 4 ≤ k) (hN : 1 ≤ Host.tileLen L k)
    (a : ℕ × ℕ) (x : Site L) (hx : Host.NearTile L k a (Host.tileLen L k / 4) x) :
    (1 ≤ (x.1 - (Host.tileStart L k ((a.1 : ℤ) - 1) : ZMod L)).val ∧
        (x.1 - (Host.tileStart L k ((a.1 : ℤ) - 1) : ZMod L)).val + 1 < Host.winLen L k a.1) ∧
      (1 ≤ (x.2 - (Host.tileStart L k ((a.2 : ℤ) - 1) : ZMod L)).val ∧
        (x.2 - (Host.tileStart L k ((a.2 : ℤ) - 1) : ZMod L)).val + 1 < Host.winLen L k a.2) := by
  have hW : ∀ y : Site L, torusDist x y ≤ 1 → Host.inWindow L k a y :=
    fun y hy => Host.window_depth hk hx (by omega) y hy
  have h1 : ∀ t : ZMod L, cyclicDist t t ≤ 1 := fun t => by simp [cyclicDist]
  have hone : (1 : ZMod L).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le 1 L
  have h2 : ∀ t : ZMod L, cyclicDist t (t - 1) ≤ 1 := fun t => by
    unfold cyclicDist
    apply min_le_of_left_le
    rwa [sub_sub_cancel]
  have h3 : ∀ t : ZMod L, cyclicDist t (t + 1) ≤ 1 := fun t => by
    unfold cyclicDist
    apply min_le_of_right_le
    rwa [add_sub_cancel_left]
  have c0 := hW x (max_le (h1 _) (h1 _))
  have w1 := (Host.winLen_bounds (L := L) hk a.1).2.2
  have w2 := (Host.winLen_bounds (L := L) hk a.2).2.2
  exact ⟨count_margin _ _ _ (by omega) c0.1 (hW (x.1 - 1, x.2) (max_le (h2 _) (h1 _))).1
      (hW (x.1 + 1, x.2) (max_le (h3 _) (h1 _))).1,
    count_margin _ _ _ (by omega) c0.2 (hW (x.1, x.2 - 1) (max_le (h1 _) (h2 _))).2
      (hW (x.1, x.2 + 1) (max_le (h1 _) (h3 _))).2⟩

/-- An increment `e` with `|e| ≤ 2` between two coordinates away from the ends of a window is kept
by the map that reads the position in the window and adds a constant. -/
private lemma count_axis_step {L n : ℕ} [NeZero L] (S t t' : ZMod L) (w off : ℕ) (e : ℤ)
    (hw : w < L) (he : e.natAbs ≤ 2)
    (h0 : 1 ≤ (t - S).val ∧ (t - S).val + 1 < w)
    (h1 : 1 ≤ (t' - S).val ∧ (t' - S).val + 1 < w) (hd : t' - t = (e : ZMod L)) :
    ((((t' - S).val + off : ℕ)) : ZMod n) - ((((t - S).val + off : ℕ)) : ZMod n) = e := by
  have hz : (((((t' - S).val : ℤ) - ((t - S).val : ℤ) - e : ℤ)) : ZMod L) = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ← hd]
    ring
  have h := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
    (by rw [abs_lt]; omega)
  have h' : ((t' - S).val : ℤ) = ((t - S).val : ℤ) + e := by omega
  have h'' := congrArg (fun z : ℤ => (z : ZMod n)) h'
  simp only [Int.cast_add, Int.cast_natCast] at h''
  rw [Nat.cast_add, Nat.cast_add, h'']
  ring

/-- A short path deep in the window of a tile stays short in the primary square. -/
theorem short_emb {L k np : ℕ} [NeZero L] [NeZero np] (hk : 4 ≤ k) (hkL : k ≤ L)
    (hnp : np = 6 * Host.tileLen L k) (a : Tl k) (kk : ℕ) (p : Fin kk → Site L)
    (hp : IsShortPath p)
    (hn : ∀ s, Host.NearTile L k (ix a) (Host.tileLen L k / 4) (p s)) :
    IsShortPath fun s => Host.primEmb L k np (ix a) (p s) := by
  have hN : 1 ≤ Host.tileLen L k := Nat.div_pos hkL (by omega)
  obtain ⟨σ, hσ, hstep⟩ := hp
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ σ = (ε : ZMod L) := by
    rcases hσ with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  refine ⟨(ε : ZMod np), ?_, fun i h => ?_⟩
  · rcases hε with rfl | rfl <;> simp
  have hε2 : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> rfl
  obtain ⟨e₁, e₂, he₁, he₂, d₁, d₂, hmem⟩ : ∃ e₁ e₂ : ℤ, e₁.natAbs ≤ 2 ∧ e₂.natAbs ≤ 2 ∧
      (p ⟨i + 1, h⟩).1 - (p ⟨i, Nat.lt_of_succ_lt h⟩).1 = (e₁ : ZMod L) ∧
      (p ⟨i + 1, h⟩).2 - (p ⟨i, Nat.lt_of_succ_lt h⟩).2 = (e₂ : ZMod L) ∧
      (((e₁ : ZMod np), (e₂ : ZMod np)) : Site np) ∈
        ({((ε : ZMod np), 0), (2 * (ε : ZMod np), 0), ((ε : ZMod np), 1),
          ((ε : ZMod np), -1)} : Set (Site np)) := by
    have hs := hstep i h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with hs | hs | hs | hs
    all_goals
      have s1 := congrArg Prod.fst hs
      have s2 := congrArg Prod.snd hs
      simp only [Prod.fst_sub, Prod.snd_sub] at s1 s2
    · exact ⟨ε, 0, by omega, by decide, s1, by simpa using s2, by simp⟩
    · exact ⟨2 * ε, 0, by omega, by decide, by simpa using s1, by simpa using s2, by simp⟩
    · exact ⟨ε, 1, by omega, by decide, s1, by simpa using s2, by simp⟩
    · exact ⟨ε, -1, by omega, by decide, s1, by simpa using s2, by simp⟩
  have c := count_depth hk hN (ix a) _ (hn ⟨i, Nat.lt_of_succ_lt h⟩)
  have c' := count_depth hk hN (ix a) _ (hn ⟨i + 1, h⟩)
  have w1 := (Host.winLen_bounds (L := L) hk (ix a).1).2.2
  have w2 := (Host.winLen_bounds (L := L) hk (ix a).2).2.2
  have himg : Host.primEmb L k np (ix a) (p ⟨i + 1, h⟩) -
      Host.primEmb L k np (ix a) (p ⟨i, Nat.lt_of_succ_lt h⟩) =
        ((e₁ : ZMod np), (e₂ : ZMod np)) :=
    Prod.ext
      (count_axis_step _ _ _ (Host.winLen L k (ix a).1) _ e₁ (by omega) he₁ c.1 c'.1 d₁)
      (count_axis_step _ _ _ (Host.winLen L k (ix a).2) _ e₂ (by omega) he₂ c.2 c'.2 d₂)
  rw [himg]
  exact hmem

/-- (28.7) [low:M:7] and the loss of dimension. With `log card ≤ C(k + log M)`, `B_u ≤ U ≤
𝔟^{.00012}k` and `log M ≤ C k` the loss `2𝔟^{−.00018}(3U + 4F)` is at most `ηk`, and `4U + 4F` is
below the second cutoff. -/
theorem short_loss (C η : ℝ) (hC : 0 < C) (hη : 0 < η) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M 𝔟 : ℝ, M₀ ≤ M →
    0 < 𝔟 → 𝔟 ≤ 2 * M → M ≤ 2 * 𝔟 ^ (10000 : ℝ) → ∀ kk U Fm : ℝ, Real.log M ≤ C * kk →
      kk ≤ C * M * 𝔟 ^ (-(0.04 : ℝ)) →
    0 ≤ U → U ≤ 𝔟 ^ (0.00012 : ℝ) * kk → 0 ≤ Fm → Fm ≤ C * (kk + Real.log M) →
    2 * (𝔟 ^ (-(0.00018 : ℝ)) * (3 * U + 4 * Fm)) ≤ η * kk ∧
      4 * U + 4 * Fm ≤ M / 2 * 𝔟 ^ (-(0.0105 : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = C * (1 + C) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max 1 (max (((6 + 8 * C₁) / η) ^ ((0.00006 : ℝ)⁻¹))
      ((8 * C * (1 + C₁)) ^ ((0.02938 : ℝ)⁻¹))) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := hB ▸ le_max_left _ _
  refine ⟨max (Real.exp 1) (2 * B ^ (10000 : ℝ)),
    le_trans (Real.one_le_exp (by norm_num)) (le_max_left _ _), ?_⟩
  intro M 𝔟 hM h𝔟 _ hM𝔟 kk U Fm hlog hkk hU0 hU hF0 hF
  have hMe : Real.exp 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := (Real.exp_pos 1).trans_le hMe
  have hL : 1 ≤ Real.log M := (Real.le_log_iff_exp_le hM0).2 hMe
  have hB𝔟 : B ≤ 𝔟 := by
    have h : B ^ (10000 : ℝ) ≤ 𝔟 ^ (10000 : ℝ) := by
      have := (le_max_right _ _).trans hM
      linarith
    exact (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by norm_num)).1 h
  have h𝔟1 : 1 ≤ 𝔟 := hB1.trans hB𝔟
  have big : ∀ X e : ℝ, 0 ≤ X → 0 < e → X ^ e⁻¹ ≤ B → X ≤ 𝔟 ^ e := by
    intro X e hX he h
    have := Real.rpow_le_rpow (by positivity) (h.trans hB𝔟) he.le
    rwa [Real.rpow_inv_rpow hX he.ne'] at this
  have p1 : (6 + 8 * C₁) / η ≤ 𝔟 ^ (0.00006 : ℝ) :=
    big _ _ (by positivity) (by norm_num) (hB ▸ (le_max_left _ _).trans (le_max_right _ _))
  have p2 : 8 * C * (1 + C₁) ≤ 𝔟 ^ (0.02938 : ℝ) :=
    big _ _ (by positivity) (by norm_num) (hB ▸ (le_max_right _ _).trans (le_max_right _ _))
  have hkk0 : 0 < kk := pos_of_mul_pos_right (lt_of_lt_of_le one_pos (hL.trans hlog)) hC.le
  have hF1 : Fm ≤ C₁ * kk := by
    refine hF.trans ?_
    rw [hC₁, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hq : 0 < 𝔟 ^ (0.00012 : ℝ) := Real.rpow_pos_of_pos h𝔟 _
  have hq1 : 1 ≤ 𝔟 ^ (0.00012 : ℝ) := Real.one_le_rpow h𝔟1 (by norm_num)
  constructor
  · have s1 : 𝔟 ^ (-(0.00018 : ℝ)) * 𝔟 ^ (0.00012 : ℝ) = 𝔟 ^ (-(0.00006 : ℝ)) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have s2 : 𝔟 ^ (-(0.00018 : ℝ)) ≤ 𝔟 ^ (-(0.00006 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
    have s3 : (6 + 8 * C₁) * 𝔟 ^ (-(0.00006 : ℝ)) ≤ η := by
      rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h𝔟 _)]
      exact ((div_le_iff₀ hη).1 p1).trans_eq (mul_comm _ _)
    have ht : 0 ≤ 𝔟 ^ (-(0.00018 : ℝ)) := (Real.rpow_pos_of_pos h𝔟 _).le
    calc 2 * (𝔟 ^ (-(0.00018 : ℝ)) * (3 * U + 4 * Fm))
        ≤ 2 * (𝔟 ^ (-(0.00018 : ℝ)) *
            (3 * (𝔟 ^ (0.00012 : ℝ) * kk) + 4 * (C₁ * kk))) := by gcongr
      _ = (6 * (𝔟 ^ (-(0.00018 : ℝ)) * 𝔟 ^ (0.00012 : ℝ))
            + 8 * C₁ * 𝔟 ^ (-(0.00018 : ℝ))) * kk := by ring
      _ ≤ ((6 + 8 * C₁) * 𝔟 ^ (-(0.00006 : ℝ))) * kk := by
          rw [s1, add_mul 6 (8 * C₁)]
          gcongr
      _ ≤ η * kk := mul_le_mul_of_nonneg_right s3 hkk0.le
  · have s4 : 𝔟 ^ (0.00012 : ℝ) * 𝔟 ^ (-(0.04 : ℝ))
        = 𝔟 ^ (-(0.0105 : ℝ)) * 𝔟 ^ (-(0.02938 : ℝ)) := by
      rw [← Real.rpow_add h𝔟, ← Real.rpow_add h𝔟]
      norm_num
    have s5 : 8 * C * (1 + C₁) * 𝔟 ^ (-(0.02938 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟 _)]
      exact p2
    have hF2 : Fm ≤ C₁ * (𝔟 ^ (0.00012 : ℝ) * kk) :=
      hF1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hkk0.le hq1) hC₁0.le)
    have ht : 0 ≤ M / 2 * 𝔟 ^ (-(0.0105 : ℝ)) :=
      mul_nonneg (by linarith) (Real.rpow_pos_of_pos h𝔟 _).le
    calc 4 * U + 4 * Fm
        ≤ 4 * (𝔟 ^ (0.00012 : ℝ) * kk) + 4 * (C₁ * (𝔟 ^ (0.00012 : ℝ) * kk)) := by linarith
      _ = 4 * (1 + C₁) * 𝔟 ^ (0.00012 : ℝ) * kk := by ring
      _ ≤ 4 * (1 + C₁) * 𝔟 ^ (0.00012 : ℝ) * (C * M * 𝔟 ^ (-(0.04 : ℝ))) :=
          mul_le_mul_of_nonneg_left hkk (by positivity)
      _ = (8 * C * (1 + C₁)) * (M / 2) * (𝔟 ^ (0.00012 : ℝ) * 𝔟 ^ (-(0.04 : ℝ))) := by ring
      _ = M / 2 * 𝔟 ^ (-(0.0105 : ℝ)) * (8 * C * (1 + C₁) * 𝔟 ^ (-(0.02938 : ℝ))) := by
          rw [s4]
          ring
      _ ≤ M / 2 * 𝔟 ^ (-(0.0105 : ℝ)) := mul_le_of_le_one_right ht s5

end Anderson2D.ShortPath
