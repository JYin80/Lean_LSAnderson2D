module

public import Anderson2D.ListTests.ChainRows

/-!
# The extraction at the last time

The extraction of a list at the last time, §25.6: from a site of modulus one, moves to a much
larger modulus inside balls of radius `10nh`, then one application of the extraction of §18.5
with the orientation chosen at the final site.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Lists Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

/-- Membership in the neighbourhood of one site, in max distance. -/
private lemma mem_nbhd_singleton {x z : ℤ × ℤ} {r : ℤ} :
    z ∈ nbhd {x} r ↔ |z.1 - x.1| ≤ r ∧ |z.2 - x.2| ≤ r := by
  simp only [nbhd, Finset.singleton_biUnion, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

/-- The neighbourhood of radius `m` of one site has `(2m + 1)²` sites. -/
private lemma card_nbhd_singleton (x : ℤ × ℤ) (m : ℕ) :
    (nbhd {x} (m : ℤ)).card = (2 * m + 1) ^ 2 := by
  have hc : ∀ a : ℤ, (Finset.Icc (a - m) (a + m)).card = 2 * m + 1 := fun a => by
    rw [Int.card_Icc]; omega
  simp only [nbhd, Finset.singleton_biUnion, Finset.card_product, hc, sq]

/-- Moves to a larger modulus: from a site of modulus one, under the cap `e^{7 L}` on a box of
radius `r ≥ 10nh (70 L / n + 2)`, a site of modulus at least one whose ball of radius `10nh` lies
in the box, with a gain of at most a factor `e^{n/10}` on that ball. -/
private lemma exists_flat {n h r : ℕ} {Lz : ℝ} (hn : 0 < n) (hLz : 0 ≤ Lz)
    (hr : 10 * n * h * (70 * Lz / n + 2) ≤ r) {x₀ : ℤ × ℤ} {u : ℤ × ℤ → ℂ} (h0 : ‖u x₀‖ = 1)
    (hcap : ∀ z ∈ nbhd {x₀} r, ‖u z‖ ≤ Real.exp (7 * Lz)) :
    ∃ x, 1 ≤ ‖u x‖ ∧ nbhd {x} (10 * n * h) ⊆ nbhd {x₀} r ∧
      ∀ y ∈ nbhd {x} (10 * n * h), ‖u y‖ ≤ Real.exp (n / 10) * ‖u x‖ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbox : ∀ m : ℕ, (m : ℝ) ≤ 70 * Lz / n + 1 → 10 * (n : ℤ) * h * m ≤ r := by
    intro m hm
    have : (10 * n * h * m : ℝ) ≤ r :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hr
    exact_mod_cast this
  -- the number of moves is less than `K`
  obtain ⟨K, hKlt, hKle⟩ : ∃ K : ℕ, 70 * Lz / n < K ∧ (K : ℝ) ≤ 70 * Lz / n + 1 := by
    refine ⟨⌊70 * Lz / n⌋₊ + 1, ?_, ?_⟩
    · push_cast; exact Nat.lt_floor_add_one _
    · have := Nat.floor_le (show 0 ≤ 70 * Lz / n by positivity)
      push_cast; linarith
  -- a site reached after `k` moves of length `10nh` has modulus `≥ e^{kn/10}`
  have hcount : ∀ k : ℕ, k ≤ K → ∀ x : ℤ × ℤ, |x.1 - x₀.1| ≤ 10 * n * h * k →
      |x.2 - x₀.2| ≤ 10 * n * h * k → Real.exp (k * n / 10) ≤ ‖u x‖ →
      (k : ℝ) ≤ 70 * Lz / n := by
    intro k hk x hx1 hx2 hgrow
    have hkK : (k : ℝ) ≤ 70 * Lz / n + 1 := le_trans (by exact_mod_cast hk) hKle
    have hx : x ∈ nbhd {x₀} r :=
      mem_nbhd_singleton.2 ⟨hx1.trans (hbox k hkK), hx2.trans (hbox k hkK)⟩
    have := Real.exp_le_exp.1 (hgrow.trans (hcap x hx))
    rw [le_div_iff₀ hnR]
    linarith
  have key : ∀ j k : ℕ, k + j = K → ∀ x : ℤ × ℤ, |x.1 - x₀.1| ≤ 10 * n * h * k →
      |x.2 - x₀.2| ≤ 10 * n * h * k → Real.exp (k * n / 10) ≤ ‖u x‖ →
      ∃ x, 1 ≤ ‖u x‖ ∧ nbhd {x} (10 * n * h) ⊆ nbhd {x₀} r ∧
        ∀ y ∈ nbhd {x} (10 * n * h), ‖u y‖ ≤ Real.exp (n / 10) * ‖u x‖ := by
    intro j
    induction j with
    | zero =>
      intro k hk x hx1 hx2 hgrow
      have h1 := hcount k (by omega) x hx1 hx2 hgrow
      have h2 : (k : ℝ) = K := by exact_mod_cast (by omega : k = K)
      linarith
    | succ j ih =>
      intro k hk x hx1 hx2 hgrow
      have hk70 := hcount k (by omega) x hx1 hx2 hgrow
      have h1x : 1 ≤ ‖u x‖ := (Real.one_le_exp (by positivity)).trans hgrow
      by_cases hflat : ∀ y ∈ nbhd {x} (10 * n * h), ‖u y‖ ≤ Real.exp (n / 10) * ‖u x‖
      · refine ⟨x, h1x, fun z hz => ?_, hflat⟩
        have hb : 10 * (n : ℤ) * h * (k + 1 : ℕ) ≤ r := hbox (k + 1) (by push_cast; linarith)
        have he : 10 * (n : ℤ) * h * (k + 1 : ℕ) = 10 * n * h * k + 10 * n * h := by
          push_cast; ring
        rw [mem_nbhd_singleton] at hz ⊢
        constructor
        · have := abs_sub_le z.1 x.1 x₀.1
          omega
        · have := abs_sub_le z.2 x.2 x₀.2
          omega
      · push Not at hflat
        obtain ⟨y, hy, hbig⟩ := hflat
        rw [mem_nbhd_singleton] at hy
        have he : 10 * (n : ℤ) * h * (k + 1 : ℕ) = 10 * n * h * k + 10 * n * h := by
          push_cast; ring
        refine ih (k + 1) (by omega) y ?_ ?_ ?_
        · have := abs_sub_le y.1 x.1 x₀.1
          omega
        · have := abs_sub_le y.2 x.2 x₀.2
          omega
        · have hsplit : ((k + 1 : ℕ) : ℝ) * n / 10 = n / 10 + k * n / 10 := by
            push_cast; ring
          rw [hsplit, Real.exp_add]
          exact (mul_le_mul_of_nonneg_left hgrow (Real.exp_pos _).le).trans hbig.le
  refine key K 0 (by omega) x₀ (by simp) (by simp) ?_
  simp [h0]

/-- A strictly forward centre of a chain of at most `n` forward steps from `x` has positive
oriented first coordinate and lies within max distance `10nh` of `x`. -/
private lemma fwdCentres_chain {h n m : ℕ} (hh : 1 ≤ h) (hm : m ≤ n) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {x z : ℤ × ℤ} {step : Fin m → ℤ × ℤ} (hst : ∀ i, ForwardStep h (step i))
    (b : Fin m) (hz : z ∈ fwdCentres h σ (chainPt x σ step b)) :
    0 < σ * (z.1 - x.1) ∧ z ∈ nbhd {x} (10 * n * h) := by
  have hsum : ∀ c : ℤ, (∑ i : Fin m, if i < b then c else 0) = (b : ℕ) * c := by
    intro c
    have : Finset.univ.filter (fun i : Fin m => i < b) = Finset.Iio b := by ext i; simp
    rw [← Finset.sum_filter, this, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have hbd : ∀ i, (0 ≤ (step i).1 ∧ (step i).1 ≤ 2 * (h : ℤ) + 1) ∧
      -(h : ℤ) ≤ (step i).2 ∧ (step i).2 ≤ h := by
    intro i
    have := hst i
    unfold ForwardStep at this
    omega
  set S := ∑ i : Fin m, if i < b then step i else 0 with hS
  have hS1 : 0 ≤ S.1 ∧ S.1 ≤ (b : ℕ) * (2 * (h : ℤ) + 1) := by
    rw [hS, Prod.fst_sum, ← hsum]
    refine ⟨Finset.sum_nonneg fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · split_ifs
      · exact (hbd i).1.1
      · exact le_rfl
    · split_ifs
      · exact (hbd i).1.2
      · exact le_rfl
  have hS2 : (b : ℕ) * (-(h : ℤ)) ≤ S.2 ∧ S.2 ≤ (b : ℕ) * (h : ℤ) := by
    rw [hS, Prod.snd_sum, ← hsum, ← hsum]
    refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · split_ifs
      · exact (hbd i).2.1
      · exact le_rfl
    · split_ifs
      · exact (hbd i).2.2
      · exact le_rfl
  simp only [fwdCentres, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hz
  obtain ⟨e, ⟨_, he1, he2, he3, he4⟩, rfl⟩ := hz
  have h1 : (chainPt x σ step b).1 + σ * e.1 - x.1 = σ * (S.1 + e.1) := by
    simp only [chainPt, ← hS]; ring
  have h2 : (chainPt x σ step b).2 + e.2 - x.2 = S.2 + e.2 := by
    simp only [chainPt, ← hS]; ring
  have hpos : 0 < S.1 + e.1 := by omega
  have hbm : ((b : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast (show (b : ℕ) + 1 ≤ n by omega)
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hw : (((b : ℕ) : ℤ) + 1) * (2 * (h : ℤ) + 1) ≤ 10 * n * h := by
    have h3 : (((b : ℕ) : ℤ) + 1) * (2 * (h : ℤ) + 1) ≤ n * (10 * h) :=
      mul_le_mul hbm (by omega) (by positivity) (by positivity)
    linarith
  have hw' : (((b : ℕ) : ℤ) + 1) * (h : ℤ) ≤ 10 * n * h := by
    have h3 : (((b : ℕ) : ℤ) + 1) * (h : ℤ) ≤ n * (10 * h) :=
      mul_le_mul hbm (by omega) (by positivity) (by positivity)
    linarith
  have habs : |σ * (S.1 + e.1)| = S.1 + e.1 := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_neg, abs_of_pos hpos]
  refine ⟨?_, mem_nbhd_singleton.2 ⟨?_, ?_⟩⟩
  · dsimp only
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [h1, ← mul_assoc, hσσ, one_mul]
    exact hpos
  · dsimp only
    rw [h1, habs]
    have he5 : e.1 ≤ 2 * (h : ℤ) + 1 := by omega
    linarith [hS1.2]
  · dsimp only
    rw [h2, abs_le]
    have he5 : -(h : ℤ) ≤ e.2 ∧ e.2 ≤ h := by omega
    constructor
    · linarith [hS2.1, he5.1]
    · linarith [hS2.2, he5.2]

/-- The extraction at the last time on `ℤ²`, where `log Z₀` may exceed `n`: from a site of modulus
one, a cap `e^{7 log Z₀}` and the native equation on a box of radius `r` with `10nh(70 log Z₀/n +
2) ≤ r`, a list from a root in the box with at least a sixth of its sites of modulus `≥ e^{−10n}`.
The forcing is either negligible or at one site. -/
theorem extraction_last : ∃ n₀ : ℕ, ∀ n h H : ℕ, n₀ ≤ n → 2 ≤ H → 2 * H ≤ h →
    ((20 * n * h + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (n / 50) →
    ∀ (r : ℕ) (Lz : ℝ), 0 ≤ Lz → 10 * n * h * (70 * Lz / n + 2) ≤ r →
    ∀ (x₀ : ℤ × ℤ) (u dd f : ℤ × ℤ → ℂ), ‖u x₀‖ = 1 →
    (∀ z ∈ nbhd {x₀} r, NativeAt u dd f z ∧ ‖u z‖ ≤ Real.exp (7 * Lz)) →
    ((∀ z ∈ nbhd {x₀} r, ‖f z‖ ≤ Real.exp (-(9000 * n))) ∨ ∃ xs, ∀ z ≠ xs, f z = 0) →
    (∀ root ∈ nbhd {x₀} r, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ChainLe (fun z => ‖dd z‖) n h σ root (n / 10 ^ 5)) →
    ∃ root ∈ nbhd {x₀} r, ∃ D : List (ℤ × ℤ), IsListFrom root n h H D ∧
      D.length ≤ 6 * D.countP (fun z => decide (Real.exp (-(10 * n)) ≤ ‖u z‖)) := by
  refine ⟨2, fun n h H hn hH hh hcard r Lz hLz hr x₀ u dd f h0 hbox hforce hdiag => ?_⟩
  have hn0 : 0 < n := by omega
  have hh1 : 1 ≤ h := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- the moves to a larger modulus
  obtain ⟨x, hx1, hsub, hflat⟩ := exists_flat hn0 hLz hr h0 (fun z hz => (hbox z hz).2)
  have hxB : x ∈ nbhd {x} (10 * n * h) :=
    mem_nbhd_singleton.2 ⟨by rw [sub_self, abs_zero]; positivity,
      by rw [sub_self, abs_zero]; positivity⟩
  have hux : u x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos hx1)
  obtain ⟨v, hvdef⟩ : ∃ v : ℤ × ℤ → ℂ, ∀ z, v z = u z / u x := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ × ℤ → ℂ, ∀ z, g z = f z / u x := ⟨_, fun _ => rfl⟩
  have hv : ∀ z, ‖v z‖ ≤ ‖u z‖ := fun z => by
    rw [hvdef, norm_div]; exact div_le_self (norm_nonneg _) hx1
  have hg : ∀ z, ‖g z‖ ≤ ‖f z‖ := fun z => by
    rw [hgdef, norm_div]; exact div_le_self (norm_nonneg _) hx1
  have hcB : ((nbhd {x} (10 * n * h)).card : ℝ) ≤ Real.exp (n / 50) := by
    have e : (10 * n * h : ℤ) = ((10 * n * h : ℕ) : ℤ) := by push_cast; ring
    rw [e, card_nbhd_singleton]
    refine le_trans (le_of_eq ?_) hcard
    push_cast; ring
  -- the orientation, chosen at the final site
  obtain ⟨σ, hσ, hF⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ,
      (∀ i, ForwardStep h (step i)) → ∀ b,
      ∑ z ∈ fwdCentres h σ (chainPt x σ step b), ‖g z‖ ≤ Real.exp (-(8000 * n)) := by
    rcases hforce with hsmall | ⟨xs, hxs⟩
    · refine ⟨1, Or.inl rfl, fun m hm step hst b => ?_⟩
      have hin : fwdCentres h 1 (chainPt x 1 step b) ⊆ nbhd {x} (10 * n * h) := fun z hz =>
        (fwdCentres_chain hh1 hm (Or.inl rfl) hst b hz).2
      calc ∑ z ∈ fwdCentres h 1 (chainPt x 1 step b), ‖g z‖
          ≤ ∑ z ∈ nbhd {x} (10 * n * h), ‖g z‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hin fun _ _ _ => norm_nonneg _
        _ ≤ ∑ _z ∈ nbhd {x} (10 * n * h), Real.exp (-(9000 * n)) :=
            Finset.sum_le_sum fun z hz => (hg z).trans (hsmall z (hsub hz))
        _ = (nbhd {x} (10 * n * h)).card * Real.exp (-(9000 * n)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (n / 50) * Real.exp (-(9000 * n)) :=
            mul_le_mul_of_nonneg_right hcB (Real.exp_pos _).le
        _ = Real.exp (n / 50 + -(9000 * n)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(8000 * n)) := Real.exp_le_exp.2 (by linarith)
    · obtain ⟨σ, hσ, hle⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (xs.1 - x.1) ≤ 0 := by
        rcases le_total xs.1 x.1 with hc | hc
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      refine ⟨σ, hσ, fun m hm step hst b => ?_⟩
      rw [Finset.sum_eq_zero fun z hz => ?_]
      · exact (Real.exp_pos _).le
      have hpos := (fwdCentres_chain hh1 hm hσ hst b hz).1
      have hne : z ≠ xs := by rintro rfl; omega
      rw [hgdef, hxs z hne, zero_div, norm_zero]
  -- one extraction for `u / u x` on the ball at the final site
  have heq : ∀ z ∈ nbhd {x} (10 * n * h), NativeAt v dd g z := by
    intro z hz
    have := (hbox z (hsub hz)).1
    unfold NativeAt at this ⊢
    simp only [hvdef, hgdef]
    linear_combination (u x)⁻¹ * this
  have hvB : ∀ z ∈ nbhd {x} (10 * n * h), ‖v z‖ ≤ Real.exp (n / 10) := by
    intro z hz
    rw [hvdef, norm_div, div_le_iff₀ (lt_of_lt_of_le one_pos hx1)]
    exact hflat z hz
  have hvx : ‖v x‖ = 1 := by rw [hvdef, div_self hux, norm_one]
  have hmax : (∃ y ∈ ({x} : Finset (ℤ × ℤ)), ‖v y‖ = 1) ∧
      ∀ y ∈ ({x} : Finset (ℤ × ℤ)), ‖v y‖ ≤ 1 :=
    ⟨⟨x, Finset.mem_singleton_self _, hvx⟩, fun y hy => by
      rw [Finset.mem_singleton.1 hy, hvx]⟩
  have hL2 : ∑ z ∈ nbhd {x} (10 * n * h), ‖v z‖ ^ 2 ≤ Real.exp (n / 50) ^ 14 := by
    calc ∑ z ∈ nbhd {x} (10 * n * h), ‖v z‖ ^ 2
        ≤ ∑ _z ∈ nbhd {x} (10 * n * h), Real.exp (n / 10) ^ 2 :=
          Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hvB z hz) 2
      _ = (nbhd {x} (10 * n * h)).card * Real.exp (n / 10) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (n / 50) * Real.exp (n / 10) ^ 2 :=
          mul_le_mul_of_nonneg_right hcB (sq_nonneg _)
      _ = Real.exp (n / 50 + (n / 10 + n / 10)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (n / 50) ^ 14 := by
          rw [← Real.exp_natCast_mul]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hF' : ∀ root ∈ ({x} : Finset (ℤ × ℤ)), ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ,
      (∀ i, ForwardStep h (step i)) → ∀ b,
      ∑ z ∈ fwdCentres h σ (chainPt root σ step b), ‖g z‖ ≤
        Real.exp (-(4 * (2000 * n) * 1)) := by
    intro root hroot m hm step hst b
    rw [Finset.mem_singleton.1 hroot,
      show -(4 * (2000 * (n : ℝ)) * 1) = -(8000 * n) by ring]
    exact hF m hm step hst b
  have hD' : ∀ root ∈ ({x} : Finset (ℤ × ℤ)), ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ,
      (∀ i, ForwardStep h (step i)) →
      ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), ‖dd z‖ ≤ (n : ℝ) / 10 ^ 5 := by
    intro root hroot
    rw [Finset.mem_singleton.1 hroot]
    exact hdiag x (hsub hxB) σ hσ
  obtain ⟨root, hroot, -, D, hD, hlen⟩ := extraction n h H σ hσ (2000 * n) (10 * n) 1
    (Real.exp (n / 50)) {x} v dd g (by ring) (by linarith) (by linarith) (by linarith) hH hh
    (Real.one_le_exp (by positivity)) (by rw [Real.log_exp]; linarith) heq hmax hL2 hF' hD'
  rw [Finset.mem_singleton] at hroot
  rw [hroot] at hD
  refine ⟨x, hsub hxB, D, hD,
    hlen.trans (Nat.mul_le_mul_left 6 (List.countP_mono_left fun z _ hz => ?_))⟩
  rw [decide_eq_true_eq] at hz ⊢
  rw [mul_one] at hz
  exact hz.trans (hv z)

end Anderson2D.RLists
