module

public import Anderson2D.Return.Lists
public import Anderson2D.Return.JumpParams

/-!
# Number and size of characteristic lists

The number of characteristic lists from a root, and the size bounds (16.1) under the schedule
(11.2) for all large `M`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Anderson2D.Lists

/-- §16.1, count of lists per root: at most `6 (4 (h+1)⁴)ⁿ`. -/
theorem card_listFrom_le (root : ℤ × ℤ) (n h H : ℕ) :
    {D | IsListFrom root n h H D}.encard ≤ ((6 * (4 * (h + 1) ^ 4) ^ n : ℕ) : ℕ∞) := by
  -- Data: orientation, steps, ray type, selected set, interval endpoints.
  let f : Fin 2 × (Fin n → Fin 2 × Fin (h + 1) × Fin (h + 1)) × Fin 3 × Finset (Fin n) ×
      (Fin n → Fin (h + 1) × Fin (h + 1)) → List (ℤ × ℤ) := fun d =>
    listSites root (![1, -1] d.1)
      (fun j => (((d.2.1 j).2.1 : ℤ) + (d.2.1 j).2.2 + (d.2.1 j).1,
        ((d.2.1 j).2.1 : ℤ) - (d.2.1 j).2.2))
      (![RayType.first, .second, .diag] d.2.2.1) d.2.2.2.1
      (fun j => (d.2.2.2.2 j).1) (fun j => (d.2.2.2.2 j).2)
  have hsub : {D | IsListFrom root n h H D} ⊆ Set.range f := by
    rintro D ⟨σ, step, ray, sel, qs, lo, hi, hσ, hstep, -, hsel, rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s : Fin 2, ![1, -1] s = σ := by
      rcases hσ with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨r, rfl⟩ : ∃ r : Fin 3, ![RayType.first, .second, .diag] r = ray := by
      cases ray
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    -- A forward step is given by its parity and two halves of `x₁ ± x₂`.
    have hcode : ∀ j, ∃ c : Fin 2 × Fin (h + 1) × Fin (h + 1),
        (((c.2.1 : ℤ) + c.2.2 + c.1, (c.2.1 : ℤ) - c.2.2) : ℤ × ℤ) = step j := by
      intro j
      obtain ⟨h1, h2, h3, h4, -⟩ := hstep j
      refine ⟨(⟨(((step j).1 + (step j).2) % 2).toNat, by omega⟩,
        ⟨(((step j).1 + (step j).2) / 2).toNat, by omega⟩,
        ⟨(((step j).1 - (step j).2) / 2).toNat, by omega⟩), ?_⟩
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    choose c hc using hcode
    have hint : ∀ j, ∃ p : Fin (h + 1) × Fin (h + 1),
        j ∈ sel → (p.1 : ℕ) = lo j ∧ (p.2 : ℕ) = hi j := by
      intro j
      by_cases hj : j ∈ sel
      · obtain ⟨-, hq, -, -, hlh, hhq, -, -⟩ := hsel j hj
        exact ⟨(⟨lo j, by omega⟩, ⟨hi j, by omega⟩), fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨(0, 0), fun hj' => absurd hj' hj⟩
    choose p hp using hint
    refine ⟨(s, c, r, sel, p), ?_⟩
    simp only [f, hc, listSites]
    refine List.flatMap_congr fun j hj => ?_
    rw [Finset.mem_sort] at hj
    rw [(hp j hj).1, (hp j hj).2]
  refine (Set.encard_le_encard hsub).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le]
  refine le_of_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]
  rw [show 4 * (h + 1) ^ 4 = 2 * ((h + 1) * (h + 1)) * (2 * ((h + 1) * (h + 1))) by ring,
    mul_pow (2 * ((h + 1) * (h + 1))), mul_pow 2 ((h + 1) * (h + 1))]
  ring

/-- (16.1) [pa:size] under the schedule (11.2) [intro:schedule] (`H = ⌊M^{.001}⌋`,
`h = ⌊H log M⌋`, `n = ⌊ε T / 10⌋`, `C₁ log M ≤ T ≤ R M^{.9895}`): for all large `M`, every
`k` with `n H ≤ 45 k ≤ 45 n H` satisfies `k_l/1000 ≤ k`, `M^{.0009} ≤ k ≤ M^{.991}`,
`n(2h+1) ≤ 135 k log M < M^{.992}`. -/
theorem size_eventually {ε R C₁ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hC₁ : 0 < C₁) :
    ∀ᶠ M : ℝ in atTop, ∀ T : ℝ, C₁ * Real.log M ≤ T → T ≤ R * M ^ (0.9895 : ℝ) →
      ∀ k : ℕ, ⌊ε * T / 10⌋₊ * ⌊M ^ (0.001 : ℝ)⌋₊ ≤ 45 * k →
        k ≤ ⌊ε * T / 10⌋₊ * ⌊M ^ (0.001 : ℝ)⌋₊ →
        ((⌊ε * T / 10⌋₊ * ⌊M ^ (0.001 : ℝ)⌋₊ : ℕ) : ℝ) / 1000 ≤ k ∧
        M ^ (0.0009 : ℝ) ≤ k ∧ (k : ℝ) ≤ M ^ (0.991 : ℝ) ∧
        ((⌊ε * T / 10⌋₊ * (2 * ⌊(⌊M ^ (0.001 : ℝ)⌋₊ : ℝ) * Real.log M⌋₊ + 1) : ℕ) : ℝ) ≤
          135 * k * Real.log M ∧
        135 * k * Real.log M < M ^ (0.992 : ℝ) := by
  filter_upwards [CommonJump.ev_rpow_ge (e := 0.0001) (by norm_num) 46,
    CommonJump.ev_rpow_ge (e := 0.001) (by norm_num) 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (10 / (ε * C₁) + 1),
    CommonJump.ev_rpow_ge (e := 0.0005) (by norm_num) (ε * R / 10),
    CommonJump.ev_log_le (e := 0.0001) (by norm_num),
    CommonJump.ev_rpow_ge (e := 0.0014) (by norm_num) (27 / 2 * ε * R + 1),
    eventually_ge_atTop (1 : ℝ)] with M hA hB hlog hS4 hlogM hS6 hM1
  intro T hT1 hT2 k hk1 hk2
  have hM0 : 0 < M := by linarith
  have radd : ∀ a b : ℝ, M ^ a * M ^ b = M ^ (a + b) := fun a b => (Real.rpow_add hM0 a b).symm
  have pos : ∀ a : ℝ, 0 < M ^ a := fun a => Real.rpow_pos_of_pos hM0 a
  have hlog1 : 1 ≤ Real.log M := by
    have : 0 ≤ 10 / (ε * C₁) := by positivity
    linarith
  set H := ⌊M ^ (0.001 : ℝ)⌋₊ with hHdef
  set n := ⌊ε * T / 10⌋₊ with hndef
  set h := ⌊(H : ℝ) * Real.log M⌋₊ with hhdef
  have hεT : 1 ≤ ε * T / 10 := by
    have h1 : ε * (C₁ * Real.log M) ≤ ε * T := mul_le_mul_of_nonneg_left hT1 hε.le
    have h2 : 10 ≤ ε * C₁ * Real.log M := by
      have := (div_le_iff₀ (by positivity : 0 < ε * C₁)).1
        (show 10 / (ε * C₁) ≤ Real.log M by linarith)
      linarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]; nlinarith
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hεT
  have hnle : (n : ℝ) ≤ ε * T / 10 := Nat.floor_le (by linarith)
  have hHle : (H : ℝ) ≤ M ^ (0.001 : ℝ) := Nat.floor_le (pos _).le
  have hHge : M ^ (0.001 : ℝ) - 1 < H := by
    have : M ^ (0.001 : ℝ) < H + 1 := Nat.lt_floor_add_one _
    linarith
  have hH1 : (1 : ℝ) ≤ H := by
    have : (1 : ℝ) < H := by linarith
    exact this.le
  have hhle : (h : ℝ) ≤ H * Real.log M := Nat.floor_le (by positivity)
  have hk1' : ((n * H : ℕ) : ℝ) ≤ 45 * k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) ≤ ((n * H : ℕ) : ℝ) := by exact_mod_cast hk2
  push_cast at hk1' hk2' ⊢
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- upper bound on `k`
  have hkup : (k : ℝ) ≤ ε * R / 10 * M ^ (0.9905 : ℝ) := by
    calc (k : ℝ) ≤ n * H := hk2'
      _ ≤ (ε * T / 10) * M ^ (0.001 : ℝ) := by
          gcongr
      _ ≤ (ε * (R * M ^ (0.9895 : ℝ)) / 10) * M ^ (0.001 : ℝ) := by
          gcongr
      _ = ε * R / 10 * (M ^ (0.9895 : ℝ) * M ^ (0.001 : ℝ)) := by ring
      _ = ε * R / 10 * M ^ (0.9905 : ℝ) := by rw [radd]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · have e1 : M ^ (0.001 : ℝ) = M ^ (0.0009 : ℝ) * M ^ (0.0001 : ℝ) := by
      rw [radd]; norm_num
    have hp1 : 1 ≤ M ^ (0.0009 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have : (H : ℝ) ≤ n * H := by nlinarith
    nlinarith
  · calc (k : ℝ) ≤ ε * R / 10 * M ^ (0.9905 : ℝ) := hkup
      _ ≤ M ^ (0.0005 : ℝ) * M ^ (0.9905 : ℝ) := by gcongr
      _ = M ^ (0.991 : ℝ) := by rw [radd]; norm_num
  · have hHL : 1 ≤ (H : ℝ) * Real.log M := by nlinarith
    calc (n : ℝ) * (2 * h + 1) ≤ n * (3 * (H * Real.log M)) := by gcongr; linarith
      _ = 3 * (n * H) * Real.log M := by ring
      _ ≤ 3 * (45 * k) * Real.log M := by gcongr
      _ = 135 * k * Real.log M := by ring
  · calc 135 * (k : ℝ) * Real.log M ≤ 135 * (ε * R / 10 * M ^ (0.9905 : ℝ)) * M ^ (0.0001 : ℝ) := by
          gcongr
      _ = 27 / 2 * ε * R * (M ^ (0.9905 : ℝ) * M ^ (0.0001 : ℝ)) := by ring
      _ = 27 / 2 * ε * R * M ^ (0.9906 : ℝ) := by rw [radd]; norm_num
      _ < M ^ (0.0014 : ℝ) * M ^ (0.9906 : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) (pos _)
      _ = M ^ (0.992 : ℝ) := by rw [radd]; norm_num

end Anderson2D.Lists

end
