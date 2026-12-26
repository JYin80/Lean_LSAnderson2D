module

public import AndersonEdge.Annular.Local

/-!
# The first step of the interior estimate

Cutoff functions, the commutators of the second equation in (21.11) [eq:W33] with a cutoff, and the
`H¹` bound of §21.4 [sub:propagate-4].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Annular

variable {N : ℕ} [NeZero N]

/-! ### The profile of a cutoff -/

/-- The second difference of the square of the positive part lies in `[0, 2 δ²]`. -/
private lemma energy_pos_sq (t δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ max (t + δ) 0 ^ 2 + max (t - δ) 0 ^ 2 - 2 * max t 0 ^ 2 ∧
      max (t + δ) 0 ^ 2 + max (t - δ) 0 ^ 2 - 2 * max t 0 ^ 2 ≤ 2 * δ ^ 2 := by
  have p : ∀ u : ℝ, u ≤ 0 ∧ max u 0 = 0 ∨ 0 ≤ u ∧ max u 0 = u := fun u => by
    rcases le_total u 0 with h | h
    · exact Or.inl ⟨h, max_eq_right h⟩
    · exact Or.inr ⟨h, max_eq_left h⟩
  rcases p (t + δ) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases p (t - δ) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rcases p t with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;> rw [e1, e2, e3] <;> constructor <;>
    nlinarith [mul_nonneg hδ hδ]

/-- A profile of a cutoff: one on `(-∞, 0]`, zero on `[1, ∞)`, `2`-Lipschitz, with second
differences of step `δ` at most `8 δ²`. -/
private lemma energy_profile : ∃ g : ℝ → ℝ, (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧
    (∀ t, t ≤ 0 → g t = 1) ∧ (∀ t, 1 ≤ t → g t = 0) ∧ (∀ t t', |g t - g t'| ≤ 2 * |t - t'|) ∧
    ∀ t δ : ℝ, 0 ≤ δ → |g (t + δ) + g (t - δ) - 2 * g t| ≤ 8 * δ ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = 1 - 2 * max t 0 ^ 2 + 4 * max (t - 1 / 2) 0 ^ 2 -
      2 * max (t - 1) 0 ^ 2 := ⟨_, fun _ => rfl⟩
  have g1 : ∀ t : ℝ, t ≤ 0 → g t = 1 := fun t ht => by
    rw [hg, max_eq_right ht, max_eq_right (show t - 1 / 2 ≤ 0 by linarith),
      max_eq_right (show t - 1 ≤ 0 by linarith)]
    ring
  have g2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → g t = 1 - 2 * t ^ 2 := fun t h0 h1 => by
    rw [hg, max_eq_left h0, max_eq_right (show t - 1 / 2 ≤ 0 by linarith),
      max_eq_right (show t - 1 ≤ 0 by linarith)]
    ring
  have g3 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → g t = 2 * (1 - t) ^ 2 := fun t h0 h1 => by
    rw [hg, max_eq_left (show 0 ≤ t by linarith), max_eq_left (show 0 ≤ t - 1 / 2 by linarith),
      max_eq_right (show t - 1 ≤ 0 by linarith)]
    ring
  have g4 : ∀ t : ℝ, 1 ≤ t → g t = 0 := fun t ht => by
    rw [hg, max_eq_left (show 0 ≤ t by linarith), max_eq_left (show 0 ≤ t - 1 / 2 by linarith),
      max_eq_left (show 0 ≤ t - 1 by linarith)]
    ring
  have reg : ∀ t : ℝ, t ≤ 0 ∧ g t = 1 ∨ 0 ≤ t ∧ t ≤ 1 / 2 ∧ g t = 1 - 2 * t ^ 2 ∨
      1 / 2 ≤ t ∧ t ≤ 1 ∧ g t = 2 * (1 - t) ^ 2 ∨ 1 ≤ t ∧ g t = 0 := fun t => by
    rcases le_total t 0 with h | h
    · exact Or.inl ⟨h, g1 t h⟩
    rcases le_total t (1 / 2) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h', g2 t h h'⟩)
    rcases le_total t 1 with h'' | h''
    · exact Or.inr (Or.inr (Or.inl ⟨h', h'', g3 t h' h''⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h'', g4 t h''⟩))
  have mono : ∀ t t' : ℝ, t ≤ t' → 0 ≤ g t - g t' ∧ g t - g t' ≤ 2 * (t' - t) := by
    intro t t' htt
    rcases reg t with ⟨a, ea⟩ | ⟨a, a', ea⟩ | ⟨a, a', ea⟩ | ⟨a, ea⟩ <;>
      rcases reg t' with ⟨b, eb⟩ | ⟨b, b', eb⟩ | ⟨b, b', eb⟩ | ⟨b, eb⟩ <;>
      rw [ea, eb] <;> constructor <;>
      nlinarith [sq_nonneg (t - 1 / 2), sq_nonneg (t' - 1 / 2), sq_nonneg (t - t'),
        sq_nonneg (1 - t), sq_nonneg (1 - t')]
  refine ⟨g, fun t => ?_, fun t => ?_, g1, g4, fun t t' => ?_, fun t δ hδ => ?_⟩
  · rcases reg t with ⟨a, ea⟩ | ⟨a, a', ea⟩ | ⟨a, a', ea⟩ | ⟨a, ea⟩ <;> rw [ea] <;> nlinarith
  · rcases reg t with ⟨a, ea⟩ | ⟨a, a', ea⟩ | ⟨a, a', ea⟩ | ⟨a, ea⟩ <;> rw [ea] <;> nlinarith
  · rcases le_total t t' with h | h
    · have := mono t t' h
      rw [abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact this.2
    · have := mono t' t h
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_of_nonneg (sub_nonneg.mpr h)]
      exact this.2
  · have h0 := energy_pos_sq t δ hδ
    have h1 := energy_pos_sq (t - 1 / 2) δ hδ
    have h2 := energy_pos_sq (t - 1) δ hδ
    rw [show t - 1 / 2 + δ = t + δ - 1 / 2 by ring,
      show t - 1 / 2 - δ = t - δ - 1 / 2 by ring] at h1
    rw [show t - 1 + δ = t + δ - 1 by ring, show t - 1 - δ = t - δ - 1 by ring] at h2
    rw [hg, hg, hg, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-! ### Centred coordinates on the cycle -/

/-- A step of `k` changes the cyclic absolute value by at most `|k|`. -/
private lemma energy_abs_add (n : ZMod N) (k : ℤ) :
    (n + (k : ZMod N)).valMinAbs.natAbs ≤ n.valMinAbs.natAbs + k.natAbs := by
  have h1 := ZMod.natAbs_min_of_le_div_two N _ k (ZMod.coe_valMinAbs (k : ZMod N))
    (ZMod.natAbs_valMinAbs_le _)
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (add_le_add le_rfl h1))

/-- The cyclic absolute value before a unit step is at most one more than after it. -/
private lemma energy_abs_back (n : ZMod N) (k : ℤ) (hk : k.natAbs = 1) :
    n.valMinAbs.natAbs ≤ (n + (k : ZMod N)).valMinAbs.natAbs + 1 := by
  have h := energy_abs_add (n + (k : ZMod N)) (-k)
  rwa [Int.cast_neg, add_neg_cancel_right, Int.natAbs_neg, hk] at h

/-- Away from the seam a unit step shifts the centred coordinate by one. -/
private lemma energy_step (n : ZMod N) (h : 2 * n.valMinAbs.natAbs + 2 < N) :
    (n + 1).valMinAbs = n.valMinAbs + 1 ∧ (n - 1).valMinAbs = n.valMinAbs - 1 := by
  have h1 := Int.natAbs_eq n.valMinAbs
  constructor <;> rw [ZMod.valMinAbs_spec] <;>
    refine ⟨by simp [ZMod.coe_valMinAbs], ?_, ?_⟩ <;> omega

/-- The torus distance through the centred coordinates of the difference. -/
private lemma energy_dist (a x : Site N) :
    torusDist a x = max (x.1 - a.1).valMinAbs.natAbs (x.2 - a.2).valMinAbs.natAbs := by
  have key : ∀ s t : ZMod N, cyclicDist s t = (t - s).valMinAbs.natAbs := by
    intro s t
    rw [← neg_sub s t, ZMod.natAbs_valMinAbs_neg, cyclicDist, ZMod.valMinAbs_natAbs_eq_min,
      ← neg_sub s t, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  rw [torusDist, key, key]

/-- A unit step changes the torus distance by at most one. -/
private lemma energy_near (a z e : Site N) (he : e = (1, 0) ∨ e = (0, 1)) :
    torusDist a (z + e) ≤ torusDist a z + 1 ∧ torusDist a z ≤ torusDist a (z + e) + 1 := by
  have up : ∀ n : ZMod N, (n + 1).valMinAbs.natAbs ≤ n.valMinAbs.natAbs + 1 := fun n => by
    simpa using energy_abs_add n 1
  have down : ∀ n : ZMod N, n.valMinAbs.natAbs ≤ (n + 1).valMinAbs.natAbs + 1 := fun n => by
    simpa using energy_abs_back n 1 rfl
  rcases he with rfl | rfl <;>
    simp only [energy_dist, Prod.fst_add, Prod.snd_add, add_zero, add_sub_right_comm]
  · have := up (z.1 - a.1)
    have := down (z.1 - a.1)
    omega
  · have := up (z.2 - a.2)
    have := down (z.2 - a.2)
    omega

/-! ### Cutoffs and their commutators -/

/-- Cutoff functions between two concentric balls with bounded first and second differences
(§21.4 [sub:propagate-4]). -/
theorem cut_exists : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h ρ σ : ℝ) (a : Site N), 0 < h →
    h ≤ σ → 0 ≤ ρ → 2 * (ρ + σ) + 4 * h ≤ h * N → ∃ χ : Site N → ℝ,
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, h * torusDist a x ≤ ρ → χ x = 1) ∧
      (∀ x, ρ + σ ≤ h * torusDist a x → χ x = 0) ∧ ∀ x e : Site N, e = (1, 0) ∨ e = (0, 1) →
        |χ (x + e) - χ x| ≤ C * (h / σ) ∧
          |χ (x + e) + χ (x - e) - 2 * χ x| ≤ C * (h / σ) ^ 2 := by
  obtain ⟨g, g0, g1, gone, gzero, glip, gsd⟩ := energy_profile
  refine ⟨16, by norm_num, fun N _ h ρ σ a hh hσ hρ hN => ?_⟩
  have hσ0 : 0 < σ := hh.trans_le hσ
  have hδ : 0 ≤ h / σ := (div_pos hh hσ0).le
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod N → ℝ, ∀ n, φ n = g ((h * n.valMinAbs.natAbs - ρ) / σ) :=
    ⟨_, fun _ => rfl⟩
  have φ0 : ∀ n, 0 ≤ φ n := fun n => by
    rw [hφ]
    exact g0 _
  have φ1 : ∀ n, φ n ≤ 1 := fun n => by
    rw [hφ]
    exact g1 _
  have φone : ∀ n : ZMod N, h * n.valMinAbs.natAbs ≤ ρ → φ n = 1 := fun n hn => by
    rw [hφ]
    exact gone _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ0.le)
  have φzero : ∀ n : ZMod N, ρ + σ ≤ h * n.valMinAbs.natAbs → φ n = 0 := fun n hn => by
    rw [hφ]
    exact gzero _ ((one_le_div hσ0).mpr (by linarith))
  have φd : ∀ n : ZMod N, |φ (n + 1) - φ n| ≤ 16 * (h / σ) ∧
      |φ (n + 1) + φ (n - 1) - 2 * φ n| ≤ 16 * (h / σ) ^ 2 := by
    intro n
    by_cases hs : 2 * n.valMinAbs.natAbs + 2 < N
    · obtain ⟨e1, e2⟩ := energy_step n hs
      rw [hφ (n + 1), hφ (n - 1), hφ n, e1, e2]
      generalize n.valMinAbs = m
      set t := (h * m.natAbs - ρ) / σ with ht
      have tp : (h * ((m.natAbs : ℝ) + 1) - ρ) / σ = t + h / σ := by
        rw [ht]
        ring
      have tm : (h * ((m.natAbs : ℝ) - 1) - ρ) / σ = t - h / σ := by
        rw [ht]
        ring
      have lp : |g (t + h / σ) - g t| ≤ 2 * (h / σ) := by
        refine (glip _ _).trans (le_of_eq ?_)
        rw [add_sub_cancel_left, abs_of_nonneg hδ]
      have lm : |g (t - h / σ) - g t| ≤ 2 * (h / σ) := by
        refine (glip _ _).trans (le_of_eq ?_)
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hδ]
      have sd := gsd t (h / σ) hδ
      have sq0 := sq_nonneg (h / σ)
      rcases lt_trichotomy m 0 with h0 | h0 | h0
      · have a1 : ((m + 1).natAbs : ℝ) = m.natAbs - 1 := by
          have : (m + 1).natAbs + 1 = m.natAbs := by omega
          rw [← this]
          push_cast
          ring
        have a2 : ((m - 1).natAbs : ℝ) = m.natAbs + 1 := by
          have : (m - 1).natAbs = m.natAbs + 1 := by omega
          rw [this]
          push_cast
          ring
        rw [a1, a2, tp, tm]
        refine ⟨by linarith, ?_⟩
        rw [add_comm (g _)]
        linarith
      · have z0 : (m.natAbs : ℝ) = 0 := by simp [h0]
        have a1 : ((m + 1).natAbs : ℝ) = m.natAbs + 1 := by simp [h0]
        have a2 : ((m - 1).natAbs : ℝ) = m.natAbs + 1 := by simp [h0]
        have t0 : t ≤ 0 := by
          rw [ht, z0, mul_zero]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hσ0.le
        have q1 : g t = 1 := gone t t0
        have q2 : g (t - h / σ) = 1 := gone _ (by linarith)
        rw [a1, a2, tp]
        refine ⟨by linarith, ?_⟩
        have e : g (t + h / σ) + g (t + h / σ) - 2 * g t =
            2 * (g (t + h / σ) + g (t - h / σ) - 2 * g t) := by
          rw [q1, q2]
          ring
        rw [e, abs_mul, abs_two]
        linarith
      · have a1 : ((m + 1).natAbs : ℝ) = m.natAbs + 1 := by
          have : (m + 1).natAbs = m.natAbs + 1 := by omega
          rw [this]
          push_cast
          ring
        have a2 : ((m - 1).natAbs : ℝ) = m.natAbs - 1 := by
          have : (m - 1).natAbs + 1 = m.natAbs := by omega
          rw [← this]
          push_cast
          ring
        rw [a1, a2, tp, tm]
        exact ⟨by linarith, by linarith⟩
    · have far : ∀ n' : ZMod N, n.valMinAbs.natAbs ≤ n'.valMinAbs.natAbs + 1 → φ n' = 0 := by
        intro n' hn'
        refine φzero n' ?_
        have h1 : (N : ℝ) ≤ 2 * (n'.valMinAbs.natAbs : ℝ) + 4 := by
          have : N ≤ 2 * n'.valMinAbs.natAbs + 4 := by omega
          exact_mod_cast this
        have h2 := mul_le_mul_of_nonneg_left h1 hh.le
        linarith
      have z1 : φ (n + 1) = 0 := far _ (by simpa using energy_abs_back n 1 rfl)
      have z2 : φ (n - 1) = 0 := far _ (by simpa [sub_eq_add_neg] using energy_abs_back n (-1) rfl)
      have z3 : φ n = 0 := far _ (Nat.le_succ _)
      have sq0 := sq_nonneg (h / σ)
      rw [z1, z2, z3]
      norm_num
      exact ⟨by positivity, sq0⟩
  refine ⟨fun x => φ (x.1 - a.1) * φ (x.2 - a.2), fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x e he => ?_⟩
  · exact ⟨mul_nonneg (φ0 _) (φ0 _), (mul_le_of_le_one_left (φ0 _) (φ1 _)).trans (φ1 _)⟩
  · rw [energy_dist] at hx
    have h1 : h * (x.1 - a.1).valMinAbs.natAbs ≤ ρ :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left _ _) hh.le).trans hx
    have h2 : h * (x.2 - a.2).valMinAbs.natAbs ≤ ρ :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right _ _) hh.le).trans hx
    simp only [φone _ h1, φone _ h2, mul_one]
  · rw [energy_dist] at hx
    rcases max_cases (x.1 - a.1).valMinAbs.natAbs (x.2 - a.2).valMinAbs.natAbs with
      ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hx
    · simp only [φzero _ hx, zero_mul]
    · simp only [φzero _ hx, mul_zero]
  · have prod : ∀ u v B : ℝ, 0 ≤ v → v ≤ 1 → |u| ≤ B → |u * v| ≤ B := by
      intro u v B v0 v1 hu
      rw [abs_mul, abs_of_nonneg v0]
      exact (mul_le_of_le_one_right (abs_nonneg u) v1).trans hu
    have plus : ∀ u a' : ZMod N, u + 1 - a' = u - a' + 1 := fun u a' => by ring
    have minus : ∀ u a' : ZMod N, u - 1 - a' = u - a' - 1 := fun u a' => by ring
    rcases he with rfl | rfl
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
        plus, minus]
      constructor
      · rw [← sub_mul]
        exact prod _ _ _ (φ0 _) (φ1 _) (φd _).1
      · have e : φ (x.1 - a.1 + 1) * φ (x.2 - a.2) + φ (x.1 - a.1 - 1) * φ (x.2 - a.2) -
            2 * (φ (x.1 - a.1) * φ (x.2 - a.2)) =
            (φ (x.1 - a.1 + 1) + φ (x.1 - a.1 - 1) - 2 * φ (x.1 - a.1)) * φ (x.2 - a.2) := by
          ring
        rw [e]
        exact prod _ _ _ (φ0 _) (φ1 _) (φd _).2
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
        plus, minus]
      constructor
      · have e : φ (x.1 - a.1) * φ (x.2 - a.2 + 1) - φ (x.1 - a.1) * φ (x.2 - a.2) =
            (φ (x.2 - a.2 + 1) - φ (x.2 - a.2)) * φ (x.1 - a.1) := by
          ring
        rw [e]
        exact prod _ _ _ (φ0 _) (φ1 _) (φd _).1
      · have e : φ (x.1 - a.1) * φ (x.2 - a.2 + 1) + φ (x.1 - a.1) * φ (x.2 - a.2 - 1) -
            2 * (φ (x.1 - a.1) * φ (x.2 - a.2)) =
            (φ (x.2 - a.2 + 1) + φ (x.2 - a.2 - 1) - 2 * φ (x.2 - a.2)) * φ (x.1 - a.1) := by
          ring
        rw [e]
        exact prod _ _ _ (φ0 _) (φ1 _) (φd _).2

/-- The commutators of the Laplacian and of the drift with a cutoff (§21.4 [sub:propagate-4]). -/
theorem cut_commute {h : ℝ} (hh : h ≠ 0) (Y χ : Site N → ℝ) (w : Site N → ℂ) (x : Site N) :
    annLap h 1 (fun y => (χ y : ℂ) * w y) x = (χ x : ℂ) * annLap h 1 w x +
        w x * annLap h 1 (fun y => (χ y : ℂ)) x -
        nbrSum (fun a b => (((χ b - χ a) / h : ℝ) : ℂ) * ((w b - w a) / (h : ℂ))) x ∧
      drift h Y (fun y => (χ y : ℂ) * w y) x = (χ x : ℂ) * drift h Y w x +
        nbrSum (fun a b => (((Real.exp (Y b - Y a) - 1) / h : ℝ) : ℂ) *
          ((((χ b - χ a) / h : ℝ) : ℂ) * w b)) x := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  constructor <;> simp only [annLap, drift, nbrSum, inv_one, one_mul] <;> push_cast <;>
    field_simp <;> ring

/-- The energy of a product on one bond: the test function `χ² w` in the first equation of
(21.11) [eq:W33] (§21.4 [sub:propagate-4]). -/
theorem bond_energy (w w' : ℂ) (χ χ' : ℝ) :
    ((w' - w) * ((χ' : ℂ) ^ 2 * star w' - (χ : ℂ) ^ 2 * star w)).re =
      ‖(χ' : ℂ) * w' - (χ : ℂ) * w‖ ^ 2 - (χ' - χ) ^ 2 * (w * star w').re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [← Complex.ofReal_pow]
  ring

/-! ### Sums over the torus -/

/-- Summation by parts along one step `e`. -/
private lemma energy_parts (c : Site N → ℝ) (w φ : Site N → ℂ) (e : Site N) :
    ∑ y, φ y * ((c y : ℂ) * (w y - w (y + e)) + (c (y - e) : ℂ) * (w y - w (y - e))) =
      ∑ z, (c z : ℂ) * ((w (z + e) - w z) * (φ (z + e) - φ z)) := by
  have h1 : ∑ y, φ y * ((c (y - e) : ℂ) * (w y - w (y - e))) =
      ∑ z, φ (z + e) * ((c z : ℂ) * (w (z + e) - w z)) := by
    rw [← Equiv.sum_comp (Equiv.addRight e)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The fourth norm of a complex function, from the inequality for real functions applied to the
real and imaginary parts (§21.4 [sub:propagate-4]). -/
private lemma energy_four : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * N → ∀ v : Site N → ℂ, h ^ 2 * ∑ x, ‖v x‖ ^ 4 ≤ C * (h ^ 2 * ∑ x, ‖v x‖ ^ 2) *
      (h ^ 2 * (∑ x, ‖v x‖ ^ 2) +
        ∑ x, (‖v (x + (1, 0)) - v x‖ ^ 2 + ‖v (x + (0, 1)) - v x‖ ^ 2)) := by
  obtain ⟨C, hC, hlad⟩ := Packet.lat_ladyzhenskaya
  refine ⟨2 * C, by positivity, fun N _ h hh h1 hN v => ?_⟩
  set M := h ^ 2 * ∑ x, ‖v x‖ ^ 2 with hM
  set E := ∑ x, (‖v (x + (1, 0)) - v x‖ ^ 2 + ‖v (x + (0, 1)) - v x‖ ^ 2) with hE
  have norm2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  set a : Site N → ℝ := fun x => (v x).re with ha
  set b : Site N → ℝ := fun x => (v x).im with hb
  have hMab : Packet.latMass h a + Packet.latMass h b = M := by
    simp only [Packet.latMass, hM, norm2, ha, hb, Finset.sum_add_distrib, mul_add]
  have ha0 : 0 ≤ Packet.latMass h a := by
    unfold Packet.latMass
    positivity
  have hb0 : 0 ≤ Packet.latMass h b := by
    unfold Packet.latMass
    positivity
  have hM0 : 0 ≤ M := by positivity
  have hga : Packet.latGrad a ≤ E := by
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;>
      (rw [norm2, Complex.sub_re]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hgb : Packet.latGrad b ≤ E := by
    refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_ <;>
      (rw [norm2, Complex.sub_im]; exact le_add_of_nonneg_left (sq_nonneg _))
  have one : ∀ f : Site N → ℝ, 0 ≤ Packet.latMass h f → Packet.latMass h f ≤ M →
      Packet.latGrad f ≤ E →
      h ^ 2 * ∑ x, f x ^ 4 ≤ C * Packet.latMass h f * (M + E) := by
    intro f f0 fM fE
    refine (hlad N h hh h1 hN f).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le f0))
    exact add_le_add fM fE
  have h4a := one a ha0 (by linarith) hga
  have h4b := one b hb0 (by linarith) hgb
  have h4 : ∑ x, ‖v x‖ ^ 4 ≤ 2 * ((∑ x, a x ^ 4) + ∑ x, b x ^ 4) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [show ‖v x‖ ^ 4 = (‖v x‖ ^ 2) ^ 2 by ring, norm2]
    simp only [ha, hb]
    nlinarith [sq_nonneg ((v x).re ^ 2 - (v x).im ^ 2)]
  calc h ^ 2 * ∑ x, ‖v x‖ ^ 4 ≤ h ^ 2 * (2 * ((∑ x, a x ^ 4) + ∑ x, b x ^ 4)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = 2 * (h ^ 2 * (∑ x, a x ^ 4) + h ^ 2 * ∑ x, b x ^ 4) := by ring
    _ ≤ 2 * (C * Packet.latMass h a * (M + E) + C * Packet.latMass h b * (M + E)) :=
        mul_le_mul_of_nonneg_left (add_le_add h4a h4b) zero_le_two
    _ = 2 * C * M * (M + E) := by
        rw [← hMab]
        ring

/-- The potential on a ball of radius at most `15/8`, from four unit balls. -/
private lemma energy_pot {h K r : ℝ} {q : Site N → ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 16)
    (hq : PotLoc K h q) (x : Site N) (hr : r ≤ 15 / 8) :
    h ^ 2 * ∑ y with h * torusDist x y ≤ r, q y ^ 2 ≤ 4 * K := by
  set M := ⌊1 / h⌋₊ with hM
  have hM1 : h * M ≤ 1 := by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ 1 / h by positivity)
    rw [← hM, le_div_iff₀ hh] at h1
    linarith
  have hM2 : 1 - h < h * M := by
    have h1 := Nat.lt_floor_add_one (1 / h)
    rw [← hM, div_lt_iff₀ hh] at h1
    linarith
  set c : Bool × Bool → Site N := fun i =>
    (x.1 + (((if i.1 then (M : ℤ) else -M) : ℤ) : ZMod N),
      x.2 + (((if i.2 then (M : ℤ) else -M) : ℤ) : ZMod N)) with hc
  have one : ∀ n : ZMod N, n.valMinAbs.natAbs ≤ 2 * M → ∃ i : Bool,
      (n - (((if i then (M : ℤ) else -M) : ℤ) : ZMod N)).valMinAbs.natAbs ≤ M := by
    intro n hn
    refine ⟨decide (0 ≤ n.valMinAbs), ?_⟩
    set k : ℤ := if decide (0 ≤ n.valMinAbs) then (M : ℤ) else -M with hk
    have e : n - (k : ZMod N) = ((n.valMinAbs - k : ℤ) : ZMod N) := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs]
    have h1 : (n.valMinAbs - k).natAbs ≤ M := by
      have := Int.natAbs_eq n.valMinAbs
      simp only [decide_eq_true_eq] at hk
      split_ifs at hk <;> omega
    rw [e]
    have h2 := energy_abs_add (0 : ZMod N) (n.valMinAbs - k)
    rw [zero_add, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add] at h2
    exact h2.trans h1
  have cover : ∀ y, h * torusDist x y ≤ r → ∃ i, h * torusDist (c i) y ≤ 1 := by
    intro y hy
    have h1 : torusDist x y ≤ 2 * M := by
      have h2 : h * torusDist x y < h * (2 * M) := by linarith
      have h3 := lt_of_mul_lt_mul_left h2 hh.le
      have h4 : torusDist x y < 2 * M := by exact_mod_cast h3
      omega
    rw [energy_dist] at h1
    obtain ⟨i, hi⟩ := one _ ((le_max_left _ _).trans h1)
    obtain ⟨j, hj⟩ := one _ ((le_max_right _ _).trans h1)
    refine ⟨(i, j), le_trans (mul_le_mul_of_nonneg_left ?_ hh.le) hM1⟩
    have h5 : torusDist (c (i, j)) y ≤ M := by
      rw [energy_dist]
      simp only [hc, ← sub_sub]
      exact max_le hi hj
    exact_mod_cast h5
  have h1 : ∑ y with h * torusDist x y ≤ r, q y ^ 2 ≤
      ∑ i, ∑ y with h * torusDist (c i) y ≤ 1, q y ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    have nn : ∀ i ∈ Finset.univ, 0 ≤ if h * torusDist (c i) y ≤ 1 then q y ^ 2 else 0 :=
      fun i _ => by
        split_ifs
        exacts [sq_nonneg _, le_rfl]
    split_ifs with hy
    · obtain ⟨i, hi⟩ := cover y hy
      refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ i))
      rw [ite_eq_left hi]
    · exact Finset.sum_nonneg nn
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hq (c i)).trans (le_of_eq ?_)
  simp [Finset.card_univ]

/-! ### The energy bound -/

/-- The `H¹` bound of §21.4 [sub:propagate-4]: a solution of the second equation of (21.11)
[eq:W33] on the ball of radius `2s` has bounded energy on the ball of radius `7s/4`. -/
theorem energy_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h s K : ℝ) (Y q : Site N → ℝ)
    (w g : Site N → ℂ) (x : Site N), 0 < h → 100 * h ≤ s → s ≤ 1 → 8 ≤ h * N → 1 ≤ K →
    (∀ y, |Y y| ≤ 1) → PotLoc K h q →
    (∀ y, h * torusDist x y ≤ 2 * s →
      annLap h 1 w y - drift h Y w y - ((q y : ℝ) : ℂ) * w y = g y) →
    ballGrad h x (7 / 4 * s) w ≤ C * K * dataNorm h s x w g ^ 2 := by
  obtain ⟨Cc, hCc, Hcut⟩ := cut_exists
  obtain ⟨Cl, hCl, Hfour⟩ := energy_four
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 2 := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos 2
  refine ⟨2 * E ^ 2 * (162 * Cc ^ 2 + 1) + 1 + 4 * (E ^ 2) ^ 2 * Cl, by positivity, ?_⟩
  intro N _ h s K Y q w g x hh hs hs1 hN hK hY hq heq
  have hs0 : 0 < s := by linarith
  have hh1 : h ≤ 1 / 100 := by linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨χ, χ01, χ1, χ0, χd⟩ := Hcut N h (7 / 4 * s + h) (s / 8 - h) x hh (by linarith)
    (by positivity) (by linarith)
  have far : ∀ y, χ y ≠ 0 → h * torusDist x y ≤ 15 / 8 * s := fun y hy => by
    by_contra hc
    exact hy (χ0 y (by linarith))
  have χsq : ∀ y, χ y ^ 2 ≤ 1 := fun y => pow_le_one₀ (χ01 y).1 (χ01 y).2
  obtain ⟨v, hv⟩ : ∃ v : Site N → ℂ, ∀ y, v y = (χ y : ℂ) * w y := ⟨_, fun _ => rfl⟩
  have vsq : ∀ y, ‖v y‖ ^ 2 = χ y ^ 2 * ‖w y‖ ^ 2 := fun y => by
    rw [hv, norm_mul, Complex.norm_of_nonneg (χ01 y).1, mul_pow]
  set Es := ∑ z, (‖v (z + (1, 0)) - v z‖ ^ 2 + ‖v (z + (0, 1)) - v z‖ ^ 2) with hEs
  have hEs0 : 0 ≤ Es := Finset.sum_nonneg fun _ _ => by positivity
  -- the data
  obtain ⟨D, hD⟩ : ∃ D, D = dataNorm h s x w g := ⟨_, rfl⟩
  rw [← hD]
  set W := Real.sqrt (ballSq h x (2 * s) w) with hW
  set G := Real.sqrt (ballSq h x (2 * s) g) with hG
  have hD' : D = s⁻¹ * W + s * G := hD
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hWD : s⁻¹ * W ≤ D := by
    rw [hD']
    exact le_add_of_nonneg_right (mul_nonneg hs0.le hG0)
  have hGD : s * G ≤ D := by
    rw [hD']
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hs0.le) hW0)
  have hD0 : 0 ≤ D := (mul_nonneg (inv_nonneg.mpr hs0.le) hW0).trans hWD
  set B := Finset.univ.filter fun y : Site N => h * torusDist x y ≤ 2 * s with hB
  have memB : ∀ y, y ∈ B ↔ h * torusDist x y ≤ 2 * s := fun y => by simp [hB]
  have hbw : h ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2 = W ^ 2 :=
    (Real.sq_sqrt (show 0 ≤ ballSq h x (2 * s) w by
      unfold ballSq
      positivity)).symm
  have hWB : W = h * Real.sqrt (∑ y ∈ B, ‖w y‖ ^ 2) := by
    rw [hW, ballSq, ← hB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le]
  have hGB : G = h * Real.sqrt (∑ y ∈ B, ‖g y‖ ^ 2) := by
    rw [hG, ballSq, ← hB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le]
  have hscaled : (h / s) ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2 ≤ D ^ 2 := by
    have e : (h / s) ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2 = (s⁻¹ * W) ^ 2 := by
      rw [mul_pow, ← hbw, div_pow]
      ring
    rw [e]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hs0.le) hW0) hWD 2
  -- the coefficients of the divergence form
  obtain ⟨c1, hc1⟩ : ∃ c : Site N → ℝ, c = fun z => Real.exp (Y z + Y (z + (1, 0))) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : Site N → ℝ, c = fun z => Real.exp (Y z + Y (z + (0, 1))) := ⟨_, rfl⟩
  have cb : ∀ a b : Site N, Real.exp (Y a + Y b) ≤ E ∧ 1 ≤ E * Real.exp (Y a + Y b) := by
    intro a b
    have ha := abs_le.mp (hY a)
    have hb := abs_le.mp (hY b)
    refine ⟨?_, ?_⟩
    · rw [hE]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [hE, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
  have ey : ∀ y, Real.exp (2 * Y y) ≤ E := fun y => by
    rw [two_mul]
    exact (cb y y).1
  -- summation by parts against the test function
  obtain ⟨φ, hφ⟩ : ∃ φ : Site N → ℂ, ∀ y, φ y = (χ y : ℂ) ^ 2 * star (w y) :=
    ⟨_, fun _ => rfl⟩
  have hparts : (h : ℂ) ^ 2 * ∑ y, φ y * annDiv h 1 c1 c2 w y =
      (∑ z, (c1 z : ℂ) * ((w (z + (1, 0)) - w z) * (φ (z + (1, 0)) - φ z))) +
        ∑ z, (c2 z : ℂ) * ((w (z + (0, 1)) - w z) * (φ (z + (0, 1)) - φ z)) := by
    rw [← energy_parts c1 w φ (1, 0), ← energy_parts c2 w φ (0, 1), ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [annDiv, inv_one, one_mul]
    field_simp
    ring
  have heqn : ∑ y, φ y * annDiv h 1 c1 c2 w y =
      ∑ y, φ y * ((Real.exp (2 * Y y) : ℂ) * (g y + (q y : ℂ) * w y)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : χ y = 0
    · simp [hφ, hy]
    · have h1 := heq y ((far y hy).trans (by linarith))
      have h2 : annLap h 1 w y - drift h Y w y = g y + (q y : ℂ) * w y := by
        rw [← h1]
        ring
      rw [hc1, hc2, drift_form hh.ne' Y w y, h2]
  -- real parts, bond by bond
  have hL : ∀ (z e : Site N) (c : ℝ),
      ((c : ℂ) * ((w (z + e) - w z) * (φ (z + e) - φ z))).re = c * ‖v (z + e) - v z‖ ^ 2 -
        c * ((χ (z + e) - χ z) ^ 2 * (w z * star (w (z + e))).re) := by
    intro z e c
    rw [Complex.re_ofReal_mul, hφ, hφ, bond_energy, ← hv, ← hv]
    ring
  have hR : ∀ y, (φ y * ((Real.exp (2 * Y y) : ℂ) * (g y + (q y : ℂ) * w y))).re =
      χ y ^ 2 * Real.exp (2 * Y y) * (star (w y) * g y).re +
        χ y ^ 2 * Real.exp (2 * Y y) * (q y * ‖w y‖ ^ 2) := by
    intro y
    have h2 : star (w y) * w y = (‖w y‖ : ℂ) ^ 2 := Complex.conj_mul' (w y)
    have h1 : φ y * ((Real.exp (2 * Y y) : ℂ) * (g y + (q y : ℂ) * w y)) =
        ((χ y ^ 2 * Real.exp (2 * Y y) : ℝ) : ℂ) *
          (star (w y) * g y + ((q y * ‖w y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hφ, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
      linear_combination (χ y : ℂ) ^ 2 * (Real.exp (2 * Y y) : ℂ) * (q y : ℂ) * h2
    rw [h1, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, mul_add]
  set T1 := ∑ z, c1 z * ‖v (z + (1, 0)) - v z‖ ^ 2 with hT1
  set T2 := ∑ z, c2 z * ‖v (z + (0, 1)) - v z‖ ^ 2 with hT2
  set U1 := ∑ z, c1 z * ((χ (z + (1, 0)) - χ z) ^ 2 * (w z * star (w (z + (1, 0)))).re) with hU1
  set U2 := ∑ z, c2 z * ((χ (z + (0, 1)) - χ z) ^ 2 * (w z * star (w (z + (0, 1)))).re) with hU2
  set P := ∑ y, χ y ^ 2 * Real.exp (2 * Y y) * (star (w y) * g y).re with hP
  set Q := ∑ y, χ y ^ 2 * Real.exp (2 * Y y) * (q y * ‖w y‖ ^ 2) with hQ
  have hre : (T1 - U1) + (T2 - U2) = h ^ 2 * (P + Q) := by
    have h1 := congrArg Complex.re
      (hparts.symm.trans (congrArg (fun t => (h : ℂ) ^ 2 * t) heqn))
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.re_sum] at h1
    simp only [hL, hR, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
    exact h1
  -- the energy is controlled by the elliptic sum
  have hlow : Es ≤ E * (T1 + T2) := by
    rw [hEs, hT1, hT2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (cb z (z + (1, 0))).2
      (sq_nonneg ‖v (z + (1, 0)) - v z‖)
    have h2 := mul_le_mul_of_nonneg_right (cb z (z + (0, 1))).2
      (sq_nonneg ‖v (z + (0, 1)) - v z‖)
    simp only [hc1, hc2]
    nlinarith
  -- the cutoff error
  have hcut : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ z, Real.exp (Y z + Y (z + e)) * ((χ (z + e) - χ z) ^ 2 * (w z * star (w (z + e))).re) ≤
        E * (Cc * (h / (s / 8 - h))) ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2 := by
    intro e he
    obtain ⟨F, hF⟩ : ∃ F : Site N → ℝ, ∀ y, F y = if y ∈ B then ‖w y‖ ^ 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have F0 : ∀ y, 0 ≤ F y := fun y => by
      rw [hF]
      split_ifs
      exacts [sq_nonneg _, le_rfl]
    have hsumF : ∑ z, F z = ∑ y ∈ B, ‖w y‖ ^ 2 := by
      simp only [hF, Finset.sum_ite_mem, Finset.univ_inter]
    have hshift : ∑ z, F (z + e) = ∑ z, F z := Equiv.sum_comp (Equiv.addRight e) F
    have key : ∀ z, Real.exp (Y z + Y (z + e)) *
        ((χ (z + e) - χ z) ^ 2 * (w z * star (w (z + e))).re) ≤
          E * (Cc * (h / (s / 8 - h))) ^ 2 * ((F z + F (z + e)) / 2) := by
      intro z
      have rhs0 : 0 ≤ (F z + F (z + e)) / 2 := by linarith [F0 z, F0 (z + e)]
      by_cases hz : χ (z + e) - χ z = 0
      · rw [hz]
        have : 0 ≤ E * (Cc * (h / (s / 8 - h))) ^ 2 * ((F z + F (z + e)) / 2) :=
          mul_nonneg (mul_nonneg hE0.le (sq_nonneg _)) rhs0
        simpa using this
      have near := energy_near x z e he
      have c1' : (torusDist x (z + e) : ℝ) ≤ torusDist x z + 1 := by exact_mod_cast near.1
      have c2' : (torusDist x z : ℝ) ≤ torusDist x (z + e) + 1 := by exact_mod_cast near.2
      have d1 := mul_le_mul_of_nonneg_left c1' hh.le
      have d2 := mul_le_mul_of_nonneg_left c2' hh.le
      rw [mul_add, mul_one] at d1 d2
      have both : h * torusDist x z ≤ 2 * s ∧ h * torusDist x (z + e) ≤ 2 * s := by
        have : χ z ≠ 0 ∨ χ (z + e) ≠ 0 := by
          by_contra hc
          rw [not_or, not_not, not_not] at hc
          exact hz (by rw [hc.1, hc.2, sub_self])
        rcases this with h1 | h1
        · have := far _ h1
          exact ⟨by linarith, by linarith⟩
        · have := far _ h1
          exact ⟨by linarith, by linarith⟩
      have Fz : F z = ‖w z‖ ^ 2 := by rw [hF, ite_eq_left ((memB z).mpr both.1)]
      have Fe : F (z + e) = ‖w (z + e)‖ ^ 2 := by rw [hF, ite_eq_left ((memB _).mpr both.2)]
      have hR1 : (w z * star (w (z + e))).re ≤ (F z + F (z + e)) / 2 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_star, Fz, Fe]
        linarith [two_mul_le_add_sq ‖w z‖ ‖w (z + e)‖]
      have hχ : (χ (z + e) - χ z) ^ 2 ≤ (Cc * (h / (s / 8 - h))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (χd z e he).1 2
      calc _ ≤ Real.exp (Y z + Y (z + e)) *
              ((χ (z + e) - χ z) ^ 2 * ((F z + F (z + e)) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1 (sq_nonneg _))
              (Real.exp_pos _).le
        _ ≤ E * ((Cc * (h / (s / 8 - h))) ^ 2 * ((F z + F (z + e)) / 2)) :=
            mul_le_mul (cb z (z + e)).1 (mul_le_mul_of_nonneg_right hχ rhs0)
              (mul_nonneg (sq_nonneg _) rhs0) hE0.le
        _ = _ := by ring
    refine (Finset.sum_le_sum fun z _ => key z).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hshift, hsumF]
    ring
  have hratio : h / (s / 8 - h) ≤ 9 * (h / s) := by
    have h1 : 0 < s / 8 - h := by linarith
    rw [div_le_iff₀ h1]
    have h2 : 9 * (h / s) * (s / 8 - h) = h * (9 * (s / 8 - h) / s) := by ring
    have h3 : 1 ≤ 9 * (s / 8 - h) / s := by
      rw [le_div_iff₀ hs0]
      linarith
    rw [h2]
    exact le_mul_of_one_le_right hh.le h3
  have hU : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) →
      ∑ z, Real.exp (Y z + Y (z + e)) * ((χ (z + e) - χ z) ^ 2 * (w z * star (w (z + e))).re) ≤
        81 * E * Cc ^ 2 * D ^ 2 := by
    intro e he
    have h1 : 0 ≤ h / (s / 8 - h) := div_nonneg hh.le (by linarith)
    have h2 : (Cc * (h / (s / 8 - h))) ^ 2 ≤ (Cc * (9 * (h / s))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hCc.le h1) (mul_le_mul_of_nonneg_left hratio hCc.le) 2
    refine (hcut e he).trans ?_
    calc E * (Cc * (h / (s / 8 - h))) ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2
        ≤ E * (Cc * (9 * (h / s))) ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hE0.le)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = 81 * E * Cc ^ 2 * ((h / s) ^ 2 * ∑ y ∈ B, ‖w y‖ ^ 2) := by ring
      _ ≤ 81 * E * Cc ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hscaled (by positivity)
  have hU1' : U1 ≤ 81 * E * Cc ^ 2 * D ^ 2 := by
    rw [hU1, hc1]
    exact hU (1, 0) (Or.inl rfl)
  have hU2' : U2 ≤ 81 * E * Cc ^ 2 * D ^ 2 := by
    rw [hU2, hc2]
    exact hU (0, 1) (Or.inr rfl)
  -- the source
  have hsrc : h ^ 2 * P ≤ E * D ^ 2 := by
    have h1 : P ≤ E * ∑ y ∈ B, ‖w y‖ * ‖g y‖ := by
      rw [Finset.mul_sum, ← Finset.univ_inter B, ← Finset.sum_ite_mem, hP]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : χ y = 0
      · rw [hy]
        split_ifs <;> simp [mul_nonneg hE0.le (mul_nonneg (norm_nonneg (w y)) (norm_nonneg (g y)))]
      rw [ite_eq_left ((memB y).mpr ((far y hy).trans (by linarith)))]
      have h2 : (star (w y) * g y).re ≤ ‖w y‖ * ‖g y‖ :=
        (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
      have h3 : χ y ^ 2 * Real.exp (2 * Y y) ≤ E :=
        (mul_le_of_le_one_left (Real.exp_pos _).le (χsq y)).trans (ey y)
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt B (fun y => ‖w y‖) (fun y => ‖g y‖)
    have h3 : h ^ 2 * ∑ y ∈ B, ‖w y‖ * ‖g y‖ ≤ W * G := by
      rw [hWB, hGB]
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    have h4 : W * G ≤ D ^ 2 := by
      have e : W * G = (s⁻¹ * W) * (s * G) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hs0.ne', one_mul]
      rw [e, sq]
      exact mul_le_mul hWD hGD (mul_nonneg hs0.le hG0) hD0
    calc h ^ 2 * P ≤ h ^ 2 * (E * ∑ y ∈ B, ‖w y‖ * ‖g y‖) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = E * (h ^ 2 * ∑ y ∈ B, ‖w y‖ * ‖g y‖) := by ring
      _ ≤ E * D ^ 2 := mul_le_mul_of_nonneg_left (h3.trans h4) hE0.le
  -- the fourth norm at the mesh `h / s`
  have hfour : h ^ 2 * ∑ y, ‖v y‖ ^ 4 ≤ Cl * (s * D) ^ 2 * (D ^ 2 + Es) := by
    have m1 : 0 < h / s := div_pos hh hs0
    have m2 : h / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
    have m3 : 1 ≤ h / s * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
      linarith
    have h1 := Hfour N (h / s) m1 m2 m3 v
    rw [← hEs] at h1
    have h2 : (h / s) ^ 2 * ∑ y, ‖v y‖ ^ 2 ≤ D ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hscaled
      rw [← Finset.univ_inter B, ← Finset.sum_ite_mem]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [vsq]
      by_cases hy : χ y = 0
      · rw [hy]
        split_ifs <;> simp
      rw [ite_eq_left ((memB y).mpr ((far y hy).trans (by linarith)))]
      exact mul_le_of_le_one_left (sq_nonneg _) (χsq y)
    have h3 : (h / s) ^ 2 * ∑ y, ‖v y‖ ^ 4 ≤ Cl * D ^ 2 * (D ^ 2 + Es) := by
      refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 hCl.le) (add_le_add h2 le_rfl)
        ?_ (mul_nonneg hCl.le (sq_nonneg _)))
      exact add_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hEs0
    have e : h ^ 2 * ∑ y, ‖v y‖ ^ 4 = s ^ 2 * ((h / s) ^ 2 * ∑ y, ‖v y‖ ^ 4) := by
      rw [div_pow]
      field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  -- the potential
  have hpot : h ^ 2 * Q ≤ E * (Real.sqrt (4 * Cl * K) * D * Real.sqrt (D ^ 2 + Es)) := by
    set S := Finset.univ.filter fun y : Site N => h * torusDist x y ≤ 15 / 8 * s with hS
    have h1 : Q ≤ E * ∑ y ∈ S, |q y| * ‖v y‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.univ_inter S, ← Finset.sum_ite_mem, hQ]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : χ y = 0
      · rw [vsq, hy]
        split_ifs <;> simp
      have mem : y ∈ S := by
        rw [hS]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, far y hy⟩
      rw [ite_eq_left mem, vsq]
      have e : χ y ^ 2 * Real.exp (2 * Y y) * (q y * ‖w y‖ ^ 2) =
          Real.exp (2 * Y y) * (q y * (χ y ^ 2 * ‖w y‖ ^ 2)) := by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
          (by positivity)) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (ey y) (by positivity))
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt S (fun y => |q y|) (fun y => ‖v y‖ ^ 2)
    simp only [sq_abs, ← pow_mul] at h2
    have h3 : h ^ 2 * ∑ y ∈ S, q y ^ 2 ≤ 4 * K :=
      energy_pot hh (by linarith) hq x (by linarith)
    have h4 : h ^ 2 * ∑ y ∈ S, ‖v y‖ ^ (2 * 2) ≤ Cl * (s * D) ^ 2 * (D ^ 2 + Es) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun y => by positivity)
        (sq_nonneg _)).trans hfour
    have h5 : h ^ 2 * ∑ y ∈ S, |q y| * ‖v y‖ ^ 2 ≤
        Real.sqrt (h ^ 2 * ∑ y ∈ S, q y ^ 2) *
          Real.sqrt (h ^ 2 * ∑ y ∈ S, ‖v y‖ ^ (2 * 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le]
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq ?_)
      ring
    have h6 : Real.sqrt (4 * K) * Real.sqrt (Cl * (s * D) ^ 2 * (D ^ 2 + Es)) =
        s * (Real.sqrt (4 * Cl * K) * D * Real.sqrt (D ^ 2 + Es)) := by
      rw [Real.sqrt_mul (mul_nonneg hCl.le (sq_nonneg _)), Real.sqrt_mul hCl.le,
        Real.sqrt_sq (mul_nonneg hs0.le hD0), show 4 * Cl * K = 4 * K * Cl by ring,
        Real.sqrt_mul (show 0 ≤ 4 * K by positivity) Cl]
      ring
    have h7 : h ^ 2 * ∑ y ∈ S, |q y| * ‖v y‖ ^ 2 ≤
        Real.sqrt (4 * Cl * K) * D * Real.sqrt (D ^ 2 + Es) := by
      refine h5.trans ((mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt h4)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (h6.trans_le ?_))
      exact mul_le_of_le_one_left (by positivity) hs1
    calc h ^ 2 * Q ≤ h ^ 2 * (E * ∑ y ∈ S, |q y| * ‖v y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = E * (h ^ 2 * ∑ y ∈ S, |q y| * ‖v y‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 hE0.le
  -- conclusion
  have hgrad : ballGrad h x (7 / 4 * s) w ≤ Es := by
    have h1 : ballGrad h x (7 / 4 * s) w =
        ∑ y with h * torusDist x y ≤ 7 / 4 * s,
          (‖v (y + (1, 0)) - v y‖ ^ 2 + ‖v (y + (0, 1)) - v y‖ ^ 2) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : h * torusDist x y ≤ 7 / 4 * s := (Finset.mem_filter.mp hy).2
      have one : ∀ e : Site N, e = (1, 0) ∨ e = (0, 1) → v (y + e) = w (y + e) := by
        intro e he
        have c1' : (torusDist x (y + e) : ℝ) ≤ torusDist x y + 1 := by
          exact_mod_cast (energy_near x y e he).1
        have d1 := mul_le_mul_of_nonneg_left c1' hh.le
        rw [mul_add, mul_one] at d1
        rw [hv, χ1 _ (by linarith), Complex.ofReal_one, one_mul]
      have zero : v y = w y := by
        rw [hv, χ1 _ (by linarith), Complex.ofReal_one, one_mul]
      rw [one _ (Or.inl rfl), one _ (Or.inr rfl), zero]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
  refine hgrad.trans ?_
  set R := Real.sqrt (4 * Cl * K) * D * Real.sqrt (D ^ 2 + Es) with hR'
  have h1 : Es ≤ E ^ 2 * (162 * Cc ^ 2 * D ^ 2 + D ^ 2 + R) := by
    have h2 : T1 + T2 ≤ E * (162 * Cc ^ 2 * D ^ 2 + D ^ 2 + R) := by
      have h3 : T1 + T2 = U1 + U2 + (h ^ 2 * P + h ^ 2 * Q) := by linear_combination hre
      rw [h3]
      linear_combination hU1' + hU2' + hsrc + hpot
    refine hlow.trans ((mul_le_mul_of_nonneg_left h2 hE0.le).trans (le_of_eq ?_))
    ring
  have young : E ^ 2 * R ≤ (D ^ 2 + Es) / 2 + 2 * (E ^ 2) ^ 2 * Cl * K * D ^ 2 := by
    have h2 := two_mul_le_add_sq (Real.sqrt (D ^ 2 + Es))
      (E ^ 2 * Real.sqrt (4 * Cl * K) * D)
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) hEs0), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)] at h2
    have e : E ^ 2 * R = Real.sqrt (D ^ 2 + Es) * (E ^ 2 * Real.sqrt (4 * Cl * K) * D) := by
      rw [hR']
      ring
    rw [e]
    linear_combination h2 / 2
  have h5 : Es ≤ (2 * E ^ 2 * (162 * Cc ^ 2) + 2 * E ^ 2 + 1) * D ^ 2 +
      4 * (E ^ 2) ^ 2 * Cl * K * D ^ 2 := by
    linear_combination 2 * h1 + 2 * young
  refine h5.trans ?_
  have h6 : 0 ≤ (2 * E ^ 2 * (162 * Cc ^ 2 + 1) + 1) * D ^ 2 * (K - 1) :=
    mul_nonneg (by positivity) (by linarith)
  linear_combination h6

end AndersonEdge.Annular
