module

public import AndersonEdge.Cuts.Operator

/-!
# Partition of unity on a torus and the summed localization identity

The hats of §4.1 [ext:3.1], §4.4 [ext:3.4] and §4.6 [ext:3.6]: cosine profiles on nodes of nearly
equal spacing. Their squares sum to one, so one family gives the quadratic partition and the
product hats. The second part compares a compression with its patches.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The number of nodes on a circle of `l` sites with spacing at most `a`, §4.6 [ext:3.6]. -/
def hatNum (l a : ℕ) : ℕ := (l + a - 1) / a

/-- The nodes on the torus: products of rounded equally spaced points, §4.6 [ext:3.6]. -/
def hatNodes (l a : ℕ) [NeZero l] : Finset (Site l) :=
  (Finset.range (hatNum l a) ×ˢ Finset.range (hatNum l a)).image fun k =>
    (((k.1 * l / hatNum l a : ℕ) : ZMod l), ((k.2 * l / hatNum l a : ℕ) : ZMod l))

/-! ### Rounded nodes on one circle -/

/-- There are at least two nodes, they cover the circle with spacing `a`, and the least node gap
`l / n` is at least `a / 2`. -/
private theorem partition_num {l a : ℕ} (ha : 1 ≤ a) (hl : 2 * a ≤ l) :
    2 ≤ hatNum l a ∧ l ≤ hatNum l a * a ∧ a ≤ 2 * (l / hatNum l a) := by
  have h2 : 2 ≤ hatNum l a := by
    unfold hatNum
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have h3 : hatNum l a * a ≤ l + a - 1 := Nat.div_mul_le_self _ _
  have h4 : l + a - 1 < hatNum l a * a + a := Nat.lt_div_mul_add (by omega)
  refine ⟨h2, by omega, ?_⟩
  have h5 : (a + 1) / 2 ≤ l / hatNum l a := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, hatNum l (b + 1) = k + 2 := ⟨hatNum l (b + 1) - 2, by omega⟩
    rw [hk] at h3 ⊢
    have h6 : 2 * ((b + 1 + 1) / 2) ≤ b + 2 := by omega
    have h7 := Nat.mul_le_mul_right (k + 2) h6
    have h8 : (k + 2) * (b + 1) ≤ l + b := by omega
    nlinarith [Nat.zero_le (k * b)]
  omega

/-- Consecutive nodes differ by at least `l / n` and at most `a`. -/
private theorem partition_gap {l a n : ℕ} (hn : 0 < n) (h : l ≤ n * a) (k : ℕ) :
    k * l / n + l / n ≤ (k + 1) * l / n ∧ (k + 1) * l / n ≤ k * l / n + a := by
  rw [add_mul, one_mul]
  refine ⟨Nat.div_add_div_le_add_div, ?_⟩
  refine (Nat.div_le_div_right (Nat.add_le_add_left h _)).trans_eq ?_
  rw [Nat.add_mul_div_left _ _ hn]

/-- Distinct nodes are at least `l / n` apart on the circle. -/
private theorem partition_sep {l a : ℕ} [NeZero l] (ha : 1 ≤ a) (hl : 2 * a ≤ l) :
    ∀ c ∈ (Finset.range (hatNum l a)).image (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)),
      ∀ c' ∈ (Finset.range (hatNum l a)).image (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)),
        c ≠ c' → l / hatNum l a ≤ (c - c').val := by
  obtain ⟨hn2, hln, haq⟩ := partition_num ha hl
  set n := hatNum l a
  have hn0 : 0 < n := by omega
  have hq : 0 < l / n := by omega
  have hmono : ∀ j k, j ≤ k → j * l / n ≤ k * l / n := fun j k h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  have hpn : n * l / n = l := Nat.mul_div_cancel_left l hn0
  have hfar : ∀ j k, j < k → k < n → j * l / n + l / n ≤ k * l / n ∧
      k * l / n + l / n ≤ l := by
    intro j k hjk hk
    refine ⟨(partition_gap hn0 hln j).1.trans (hmono _ _ (by omega)), ?_⟩
    exact (partition_gap hn0 hln k).1.trans ((hmono _ _ (by omega)).trans_eq hpn)
  intro c hc c' hc' hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc'
  rw [Finset.mem_range] at hj hk
  rcases lt_trichotomy k j with h | h | h
  · have h1 := hfar k j h hj
    change l / n ≤ (((j * l / n : ℕ) : ZMod l) - ((k * l / n : ℕ) : ZMod l)).val
    generalize j * l / n = P, k * l / n = Q, l / n = q at h1 hq ⊢
    rw [← Nat.cast_sub (by omega : Q ≤ P), ZMod.val_natCast_of_lt (by omega : P - Q < l)]
    omega
  · exact absurd (by rw [h]) hne
  · have h1 := hfar j k h hk
    change l / n ≤ (((j * l / n : ℕ) : ZMod l) - ((k * l / n : ℕ) : ZMod l)).val
    generalize j * l / n = P, k * l / n = Q, l / n = q at h1 hq ⊢
    have e : (P : ZMod l) - (Q : ZMod l) = ((l - (Q - P) : ℕ) : ZMod l) := by
      rw [Nat.cast_sub (by omega : Q - P ≤ l), Nat.cast_sub (by omega : P ≤ Q), ZMod.natCast_self]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega : l - (Q - P) < l)]
    omega

/-- A set of points at mutual distance at least `q ≥ a / 2`, all within `W` after `b`, has at most
`2 W / a + 1` elements. -/
private theorem partition_count {l a q : ℕ} [NeZero l] (ha : 1 ≤ a) (haq : a ≤ 2 * q)
    {A : Finset (ZMod l)} (hsep : ∀ c ∈ A, ∀ c' ∈ A, c ≠ c' → q ≤ (c - c').val) (b : ZMod l)
    (W : ℕ) (h : ∀ c ∈ A, (c - b).val ≤ W) : (A.card : ℝ) ≤ 2 * W / a + 1 := by
  have hq : 0 < q := by omega
  have key : ∀ c ∈ A, ∀ c' ∈ A, (c - b).val / q = (c' - b).val / q →
      (c' - b).val ≤ (c - b).val → c = c' := by
    intro c hc c' hc' he hle
    by_contra hne
    have hv : (c - c').val = (c - b).val - (c' - b).val := by
      rw [← ZMod.val_sub hle]
      congr 1
      ring
    have h1 := hsep c hc c' hc' hne
    have h2 := Nat.div_add_mod (c - b).val q
    have h3 := Nat.div_add_mod (c' - b).val q
    have h4 := Nat.mod_lt (c - b).val hq
    rw [he] at h2
    omega
  have h1 : A.card ≤ (Finset.range (W / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun c => (c - b).val / q) (fun c hc => ?_) ?_
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (h c hc)))
    · intro c hc c' hc' he
      rcases le_total (c' - b).val (c - b).val with hle | hle
      · exact key c hc c' hc' he hle
      · exact (key c' hc' c hc he.symm hle).symm
  rw [Finset.card_range] at h1
  have h2 : W / q * a ≤ 2 * W := by
    refine (Nat.mul_le_mul_left _ haq).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self W q)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h3 : ((W / q : ℕ) : ℝ) ≤ 2 * W / a := by
    rw [le_div_iff₀ ha0]
    exact_mod_cast h2
  have h4 : (A.card : ℝ) ≤ ((W / q : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  linarith

/-- The quadratic partition of unity on one circle: cosine and sine of the position between two
consecutive nodes. -/
private theorem partition_circle {l a : ℕ} [NeZero l] (ha : 1 ≤ a) (hl : 2 * a ≤ l) :
    ∃ g : ZMod l → ZMod l → ℝ, (∀ c x, 0 ≤ g c x ∧ g c x ≤ 1) ∧
      (∀ c x, g c x ≠ 0 → cyclicDist x c < a) ∧
      (∀ x, ∑ c ∈ (Finset.range (hatNum l a)).image (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)),
        g c x ^ 2 = 1) ∧
      ∀ x, ∑ c ∈ (Finset.range (hatNum l a)).image (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)),
          (g c x - g c (x + 1)) ^ 2 ≤ (Real.pi / a) ^ 2 ∧
        ∀ c, |g c x ^ 2 - g c (x + 1) ^ 2| ≤ Real.pi / a := by
  obtain ⟨hn2, hln, haq⟩ := partition_num ha hl
  set n := hatNum l a with hn
  set p : ℕ → ℕ := fun k => k * l / n with hp
  have hn0 : 0 < n := by omega
  have hp0 : p 0 = 0 := by simp [p]
  have hpn : p n = l := Nat.mul_div_cancel_left l hn0
  have hmono : ∀ j k, j ≤ k → p j ≤ p k := fun j k h =>
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  have hstep : ∀ k, p k + l / n ≤ p (k + 1) ∧ p (k + 1) ≤ p k + a := partition_gap hn0 hln
  have hq : 0 < l / n := by omega
  have harc : ∀ x : ZMod l, ∃ j, j < n ∧ p j ≤ x.val ∧ x.val < p (j + 1) := by
    intro x
    have ht := ZMod.val_lt x
    set t := x.val
    have h0 : 0 < (t + 1) * n := Nat.mul_pos (by omega) hn0
    have h1 : (t + 1) * n ≤ l * n := Nat.mul_le_mul_right _ ht
    refine ⟨((t + 1) * n - 1) / l, ?_, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm n l]
      omega
    · have h2 := Nat.div_mul_le_self ((t + 1) * n - 1) l
      have h3 : ((t + 1) * n - 1) / l * l < (t + 1) * n := by omega
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hn0).2 h3)
    · have h2 := Nat.lt_div_mul_add (a := (t + 1) * n - 1) (b := l) (by omega)
      have h3 : (t + 1) * n ≤ (((t + 1) * n - 1) / l + 1) * l := by
        rw [add_mul _ 1 l, one_mul]
        omega
      exact (Nat.le_div_iff_mul_le hn0).2 h3
  choose J hJn hJl hJr using harc
  have huniq : ∀ x k, p k ≤ x.val → x.val < p (k + 1) → J x = k := by
    intro x k h1 h2
    rcases lt_trichotomy (J x) k with h | h | h
    · have h3 := hmono (J x + 1) k (by omega)
      have h4 := hJr x
      omega
    · exact h
    · have h3 := hmono (k + 1) (J x) (by omega)
      have h4 := hJl x
      omega
  set F : ZMod l → ZMod l → ℝ → ℝ := fun x c θ =>
    if c = (p (J x) : ZMod l) then Real.cos θ
    else if c = (p (J x + 1) : ZMod l) then Real.sin θ else 0 with hF
  set Δ : ZMod l → ℕ := fun x => p (J x + 1) - p (J x) with hΔdef
  set α : ZMod l → ℝ := fun x => Real.pi * ((x.val - p (J x) : ℕ) : ℝ) / (2 * Δ x) with hαdef
  have hxx : ∀ x : ZMod l, (x.val : ZMod l) = x := fun x => ZMod.natCast_zmod_val x
  have htop : ∀ x, p (J x + 1) ≤ l := fun x => (hmono _ _ (Nat.succ_le_of_lt (hJn x))).trans_eq hpn
  have hΔ : ∀ x, 0 < Δ x ∧ Δ x ≤ a ∧ a ≤ 2 * Δ x ∧ x.val - p (J x) < Δ x := by
    intro x
    have h1 := hstep (J x)
    have h2 := hJl x
    have h3 := hJr x
    simp only [Δ]
    omega
  have hal : a < l := by omega
  have hne : ∀ x, (p (J x) : ZMod l) ≠ (p (J x + 1) : ZMod l) := by
    intro x h
    have h1 := hΔ x
    have h2 : (Δ x : ZMod l) = 0 := by
      simp only [Δ]
      rw [Nat.cast_sub (hmono _ _ (Nat.le_succ _)), h, sub_self]
    have h3 := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h3
    omega
  have hmem0 : ∀ x, (p (J x) : ZMod l) ∈ (Finset.range n).image (fun k => (p k : ZMod l)) :=
    fun x => Finset.mem_image.2 ⟨J x, Finset.mem_range.2 (hJn x), rfl⟩
  have hmem1 : ∀ x, (p (J x + 1) : ZMod l) ∈ (Finset.range n).image (fun k => (p k : ZMod l)) := by
    intro x
    rcases (Nat.succ_le_of_lt (hJn x)).lt_or_eq with h | h
    · exact Finset.mem_image.2 ⟨J x + 1, Finset.mem_range.2 h, rfl⟩
    · refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn0, ?_⟩
      rw [show J x + 1 = n from h, hpn, hp0, ZMod.natCast_self, Nat.cast_zero]
  have hα : ∀ x, 0 ≤ α x ∧ α x ≤ Real.pi / 2 := by
    intro x
    have h1 := hΔ x
    have h2 : (0 : ℝ) < 2 * Δ x := by
      have : (0 : ℝ) < Δ x := by exact_mod_cast h1.1
      linarith
    have h3 : ((x.val - p (J x) : ℕ) : ℝ) ≤ Δ x := by exact_mod_cast h1.2.2.2.le
    refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) h2.le, ?_⟩
    simp only [α]
    rw [div_le_iff₀ h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 Real.pi_pos.le]
  -- the two nonzero values on an arc
  have hsum : ∀ (x : ZMod l) (h : ZMod l → ℝ),
      (∀ c, c ≠ (p (J x) : ZMod l) → c ≠ (p (J x + 1) : ZMod l) → h c = 0) →
      ∑ c ∈ (Finset.range n).image (fun k => (p k : ZMod l)), h c =
        h (p (J x)) + h (p (J x + 1)) := by
    intro x h h0
    exact Finset.sum_eq_add _ _ (hne x) (fun c _ hc => h0 c hc.1 hc.2)
      (fun hc => absurd (hmem0 x) hc) (fun hc => absurd (hmem1 x) hc)
  have hF0 : ∀ x θ, F x (p (J x)) θ = Real.cos θ := fun x θ => ite_eq_left rfl
  have hF1 : ∀ x θ, F x (p (J x + 1)) θ = Real.sin θ := fun x θ => by
    simp only [F, ite_eq_right (hne x).symm, ite_true]
  have hFz : ∀ x c θ, c ≠ (p (J x) : ZMod l) → c ≠ (p (J x + 1) : ZMod l) → F x c θ = 0 :=
    fun x c θ h0 h1 => by simp only [F, ite_eq_right h0, ite_eq_right h1]
  have hnode : ∀ k < n, ∀ c, F (p k) c (α (p k)) = if c = (p k : ZMod l) then 1 else 0 := by
    intro k hk c
    have h1 := hstep k
    have h2 : p (k + 1) ≤ l := (hmono _ _ (Nat.succ_le_of_lt hk)).trans_eq hpn
    have hv : (p k : ZMod l).val = p k := ZMod.val_natCast_of_lt (by omega)
    have hJ : J (p k) = k := huniq _ _ hv.ge (by omega)
    have hz : α (p k) = 0 := by
      simp only [α, hJ, hv, Nat.sub_self, Nat.cast_zero, mul_zero, zero_div]
    simp only [F, hJ, hz, Real.cos_zero, Real.sin_zero, ite_self]
  have hnext : ∀ x c, F (x + 1) c (α (x + 1)) = F x c (α x + Real.pi / (2 * Δ x)) := by
    intro x c
    have h1 := hΔ x
    have hl1 := hJl x
    have hr1 := hJr x
    have hΔ0 : (0 : ℝ) < Δ x := by exact_mod_cast h1.1
    have hsucc : x + 1 = ((x.val + 1 : ℕ) : ZMod l) := by rw [Nat.cast_add_one, hxx]
    have hang : α x + Real.pi / (2 * Δ x) =
        Real.pi * ((x.val + 1 - p (J x) : ℕ) : ℝ) / (2 * Δ x) := by
      simp only [α]
      rw [show x.val + 1 - p (J x) = x.val - p (J x) + 1 by omega, Nat.cast_add_one]
      ring
    rcases (Nat.succ_le_of_lt hr1).lt_or_eq with h | h
    · have hv : (x + 1).val = x.val + 1 := by
        rw [hsucc]
        exact ZMod.val_natCast_of_lt (h.trans_le (htop x))
      have hJ : J (x + 1) = J x := huniq _ _ (by omega) (by rw [hv]; exact h)
      have e : α (x + 1) = α x + Real.pi / (2 * Δ x) := by
        rw [hang]
        simp only [α, Δ, hJ, hv]
      rw [e]
      simp only [F, hJ]
    · have hx1 : x + 1 = (p (J x + 1) : ZMod l) := by
        rw [hsucc]
        exact congrArg _ h
      have hhalf : α x + Real.pi / (2 * Δ x) = Real.pi / 2 := by
        rw [hang, show x.val + 1 - p (J x) = Δ x by simp only [Δ]; omega]
        field_simp
      have hk : ∃ k < n, (p k : ZMod l) = (p (J x + 1) : ZMod l) := by
        rcases (Nat.succ_le_of_lt (hJn x)).lt_or_eq with h' | h'
        · exact ⟨J x + 1, h', rfl⟩
        · refine ⟨0, hn0, ?_⟩
          rw [show J x + 1 = n from h', hpn, hp0, ZMod.natCast_self, Nat.cast_zero]
      obtain ⟨k, hk, hkx⟩ := hk
      rw [hx1, ← hkx, hnode k hk, hkx, hhalf]
      simp only [F, Real.cos_pi_div_two, Real.sin_pi_div_two]
      by_cases h0 : c = (p (J x) : ZMod l)
      · rw [ite_eq_left h0, ite_eq_right (h0 ▸ hne x)]
      · rw [ite_eq_right h0]
  have hdiff : ∀ x, 0 ≤ Real.pi / (2 * Δ x) ∧ Real.pi / (2 * Δ x) ≤ Real.pi / a := by
    intro x
    have h1 := hΔ x
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (a : ℝ) ≤ 2 * Δ x := by exact_mod_cast h1.2.2.1
    exact ⟨div_nonneg Real.pi_pos.le (by positivity),
      div_le_div_of_nonneg_left Real.pi_pos.le ha0 h2⟩
  have hsq : ∀ u v : ℝ, |Real.cos u ^ 2 - Real.cos v ^ 2| ≤ |u - v| := by
    intro u v
    have h1 := Real.abs_cos_sub_cos_le (2 * u) (2 * v)
    rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
    rw [Real.cos_sq u, Real.cos_sq v,
      show 1 / 2 + Real.cos (2 * u) / 2 - (1 / 2 + Real.cos (2 * v) / 2) =
        (Real.cos (2 * u) - Real.cos (2 * v)) / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  refine ⟨fun c x => F x c (α x), ?_, ?_, ?_, ?_⟩
  · intro c x
    have h1 := hα x
    have hpi := Real.pi_pos
    have hc : 0 ≤ Real.cos (α x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1.2⟩
    have hs : 0 ≤ Real.sin (α x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h1.1 (by linarith)
    simp only [F]
    split_ifs
    · exact ⟨hc, Real.cos_le_one _⟩
    · exact ⟨hs, Real.sin_le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro c x h
    have h1 := hΔ x
    have hl1 := hJl x
    have hr1 := hJr x
    by_cases h0 : c = (p (J x) : ZMod l)
    · have e : x - c = ((x.val - p (J x) : ℕ) : ZMod l) := by rw [Nat.cast_sub hl1, hxx, h0]
      refine min_lt_of_left_lt ?_
      rw [e, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    · by_cases h2 : c = (p (J x + 1) : ZMod l)
      · have hu : x.val - p (J x) ≠ 0 := by
          intro hu
          apply h
          have hz : α x = 0 := by simp only [α, hu, Nat.cast_zero, mul_zero, zero_div]
          change F x c (α x) = 0
          rw [h2, hF1, hz, Real.sin_zero]
        have e : c - x = ((p (J x + 1) - x.val : ℕ) : ZMod l) := by
          rw [Nat.cast_sub hr1.le, hxx, h2]
        refine min_lt_of_right_lt ?_
        rw [e, ZMod.val_natCast]
        refine (Nat.mod_le _ _).trans_lt ?_
        simp only [Δ] at h1
        omega
      · exact absurd (hFz x c _ h0 h2) h
  · intro x
    rw [hsum x (fun c => F x c (α x) ^ 2) (fun c h0 h1 => by rw [hFz x c _ h0 h1]; ring), hF0, hF1,
      Real.cos_sq_add_sin_sq]
  · intro x
    simp only [hnext]
    have h1 := hdiff x
    set β := α x + Real.pi / (2 * Δ x) with hβ
    have hβα : β - α x = Real.pi / (2 * Δ x) := by rw [hβ]; ring
    have habs : |α x - β| ≤ Real.pi / a := by
      rw [abs_sub_comm, hβα, abs_of_nonneg h1.1]
      exact h1.2
    refine ⟨?_, fun c => ?_⟩
    · rw [hsum x (fun c => (F x c (α x) - F x c β) ^ 2)
        (fun c h0 h2 => by rw [hFz x c _ h0 h2, hFz x c _ h0 h2]; ring), hF0, hF0, hF1, hF1]
      have e : (Real.cos (α x) - Real.cos β) ^ 2 + (Real.sin (α x) - Real.sin β) ^ 2 =
          2 - 2 * Real.cos (β - α x) := by
        rw [Real.cos_sub]
        linear_combination Real.cos_sq_add_sin_sq (α x) + Real.cos_sq_add_sin_sq β
      have h2 := Real.one_sub_sq_div_two_le_cos (x := β - α x)
      have h3 : (β - α x) ^ 2 ≤ (Real.pi / a) ^ 2 := by
        rw [hβα]
        exact pow_le_pow_left₀ h1.1 h1.2 2
      rw [e]
      linarith
    · by_cases h0 : c = (p (J x) : ZMod l)
      · rw [h0, hF0, hF0]
        exact (hsq _ _).trans habs
      · by_cases h2 : c = (p (J x + 1) : ZMod l)
        · rw [h2, hF1, hF1, Real.sin_sq, Real.sin_sq, sub_sub_sub_cancel_left]
          exact (hsq _ _).trans (by rwa [abs_sub_comm])
        · rw [hFz x c _ h0 h2, hFz x c _ h0 h2, sub_self, abs_zero]
          positivity

/-- The quadratic partition of unity of §4.1 [ext:3.1] and §4.6 [ext:3.6]. The squares are the
product hats of §4.4 [ext:3.4]. -/
theorem torusHats {l a : ℕ} [NeZero l] (ha : 1 ≤ a) (hl : 2 * a ≤ l) :
    ∃ θ : Site l → Site l → ℝ, (∀ c x, 0 ≤ θ c x ∧ θ c x ≤ 1) ∧
      (∀ c x, θ c x ≠ 0 → torusDist x c < a) ∧ (∀ x, ∑ c ∈ hatNodes l a, θ c x ^ 2 = 1) ∧
      ∀ x y, hopping l x y ≠ 0 →
        ∑ c ∈ hatNodes l a, (θ c x - θ c y) ^ 2 ≤ (Real.pi / a) ^ 2 ∧
          ∀ c, |θ c x ^ 2 - θ c y ^ 2| ≤ Real.pi / a := by
  obtain ⟨g, h01, hsupp, hsq, hstep⟩ := partition_circle ha hl
  set M := (Finset.range (hatNum l a)).image (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)) with hM
  have hnodes : hatNodes l a = M ×ˢ M :=
    Finset.prodMap_image_product (fun k => ((k * l / hatNum l a : ℕ) : ZMod l))
      (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)) _ _
  have hsum : ∀ F G : ZMod l → ℝ,
      ∑ c ∈ hatNodes l a, F c.1 * G c.2 = (∑ c ∈ M, F c) * ∑ c ∈ M, G c := by
    intro F G
    rw [hnodes, Finset.sum_product, Finset.sum_mul_sum]
  refine ⟨fun c x => g c.1 x.1 * g c.2 x.2, fun c x => ?_, fun c x h => ?_, fun x => ?_,
    fun x y hxy => ?_⟩
  · exact ⟨mul_nonneg (h01 _ _).1 (h01 _ _).1,
      (mul_le_of_le_one_left (h01 _ _).1 (h01 _ _).2).trans (h01 _ _).2⟩
  · exact max_lt (hsupp _ _ (left_ne_zero_of_mul h)) (hsupp _ _ (right_ne_zero_of_mul h))
  · simp only [mul_pow]
    rw [hsum (fun c => g c x.1 ^ 2) (fun c => g c x.2 ^ 2), hsq, hsq, one_mul]
  have hnear : ∀ x y : Site l, y = x + (1, 0) ∨ y = x + (0, 1) →
      ∑ c ∈ hatNodes l a, (g c.1 x.1 * g c.2 x.2 - g c.1 y.1 * g c.2 y.2) ^ 2 ≤
          (Real.pi / a) ^ 2 ∧
        ∀ c : Site l, |(g c.1 x.1 * g c.2 x.2) ^ 2 - (g c.1 y.1 * g c.2 y.2) ^ 2| ≤
          Real.pi / a := by
    have hg1 : ∀ c t, g c t ^ 2 ≤ 1 := fun c t => pow_le_one₀ (h01 c t).1 (h01 c t).2
    intro x y hy
    rcases hy with rfl | rfl
    · simp only [Prod.fst_add, Prod.snd_add, add_zero]
      refine ⟨?_, fun c => ?_⟩
      · simp only [← sub_mul, mul_pow]
        rw [hsum (fun c => (g c x.1 - g c (x.1 + 1)) ^ 2) (fun c => g c x.2 ^ 2), hsq, mul_one]
        exact (hstep x.1).1
      · rw [mul_pow, mul_pow, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (g c.2 x.2))]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 _ _)).trans ((hstep x.1).2 c.1)
    · simp only [Prod.fst_add, Prod.snd_add, add_zero]
      refine ⟨?_, fun c => ?_⟩
      · simp only [← mul_sub, mul_pow]
        rw [hsum (fun c => g c x.1 ^ 2) (fun c => (g c x.2 - g c (x.2 + 1)) ^ 2), hsq, one_mul]
        exact (hstep x.2).1
      · rw [mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (g c.1 x.1))]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg1 _ _)).trans ((hstep x.2).2 c.2)
  have hy : (y = x + (1, 0) ∨ y = x + (0, 1)) ∨ (x = y + (1, 0) ∨ x = y + (0, 1)) := by
    by_contra h
    simp only [not_or] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have h3' : y ≠ x - (1, 0) := fun e => h3 (by rw [e, sub_add_cancel])
    have h4' : y ≠ x - (0, 1) := fun e => h4 (by rw [e, sub_add_cancel])
    exact hxy (by simp [hopping, h1, h2, h3', h4'])
  rcases hy with hy | hy
  · exact hnear x y hy
  · obtain ⟨h1, h2⟩ := hnear y x hy
    refine ⟨le_of_eq_of_le (Finset.sum_congr rfl fun c _ => sub_sq_comm _ _) h1, fun c => ?_⟩
    rw [abs_sub_comm]
    exact h2 c

/-- The number of nodes in an annulus, §4.4 [ext:3.4] and §10.3 [ss:two-cuts:3]. -/
theorem hatNodes_annulus {l a : ℕ} [NeZero l] (ha : 1 ≤ a) (hl : 2 * a ≤ l) (x : Site l)
    {R R' : ℕ} (hR : R ≤ R') :
    (((hatNodes l a).filter fun c => R ≤ torusDist c x ∧ torusDist c x ≤ R').card : ℝ) ≤
      4 * (4 * R' / a + 3) * (2 * (R' - R) / a + 3) := by
  have haq := (partition_num ha hl).2.2
  set M := (Finset.range (hatNum l a)).image (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)) with hM
  have hsep : ∀ c ∈ M, ∀ c' ∈ M, c ≠ c' → l / hatNum l a ≤ (c - c').val := partition_sep ha hl
  have hcount : ∀ (P : ZMod l → Prop) [DecidablePred P] (b : ZMod l) (W : ℕ),
      (∀ c, P c → (c - b).val ≤ W) → ((M.filter P).card : ℝ) ≤ 2 * W / a + 1 := by
    intro P _ b W h
    exact partition_count ha haq
      (fun c hc c' hc' => hsep c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1) b W
      fun c hc => h c (Finset.mem_filter.1 hc).2
  have hback : ∀ (c z : ZMod l) (r : ℕ), (z - c).val ≤ r →
      (c - (z - (r : ZMod l))).val ≤ r - (z - c).val := by
    intro c z r h
    have e : c - (z - (r : ZMod l)) = ((r - (z - c).val : ℕ) : ZMod l) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast]
    exact Nat.mod_le _ _
  have hball : ∀ z : ZMod l,
      ((M.filter fun c => cyclicDist c z ≤ R').card : ℝ) ≤ 4 * R' / a + 2 := by
    intro z
    have hsub : (M.filter fun c => cyclicDist c z ≤ R') ⊆
        (M.filter fun c => (c - z).val ≤ R') ∪ M.filter fun c => (z - c).val ≤ R' := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rcases min_le_iff.1 hc.2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc.1, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc.1, h⟩)
    have h1 := hcount (fun c => (c - z).val ≤ R') z R' fun c h => h
    have h2 := hcount (fun c => (z - c).val ≤ R') (z - R') R' fun c h =>
      (hback c z R' h).trans (Nat.sub_le _ _)
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    rw [Nat.cast_add] at h4
    have e : (4 * R' / a + 2 : ℝ) = (2 * R' / a + 1) + (2 * R' / a + 1) := by ring
    linarith
  have hann : ∀ z : ZMod l,
      ((M.filter fun c => R ≤ cyclicDist c z ∧ cyclicDist c z ≤ R').card : ℝ) ≤
        4 * ((R' : ℝ) - R) / a + 2 := by
    intro z
    have hsub : (M.filter fun c => R ≤ cyclicDist c z ∧ cyclicDist c z ≤ R') ⊆
        (M.filter fun c => R ≤ (c - z).val ∧ (c - z).val ≤ R') ∪
          M.filter fun c => R ≤ (z - c).val ∧ (z - c).val ≤ R' := by
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hcM, h1, h2⟩ := hc
      unfold cyclicDist at h1 h2
      rcases le_total (c - z).val (z - c).val with h | h
      · rw [min_eq_left h] at h1 h2
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hcM, h1, h2⟩)
      · rw [min_eq_right h] at h1 h2
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hcM, h1, h2⟩)
    have h1 := hcount (fun c => R ≤ (c - z).val ∧ (c - z).val ≤ R') (z + R) (R' - R) fun c h => by
      have e : c - (z + (R : ZMod l)) = (((c - z).val - R : ℕ) : ZMod l) := by
        rw [Nat.cast_sub h.1, ZMod.natCast_zmod_val]
        ring
      rw [e, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (Nat.sub_le_sub_right h.2 _)
    have h2 := hcount (fun c => R ≤ (z - c).val ∧ (z - c).val ≤ R') (z - R') (R' - R) fun c h =>
      (hback c z R' h.2).trans (Nat.sub_le_sub_left h.1 _)
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    rw [Nat.cast_add] at h4
    rw [Nat.cast_sub hR] at h1 h2
    have e : 4 * ((R' : ℝ) - R) / a + 2 =
        (2 * ((R' : ℝ) - R) / a + 1) + (2 * ((R' : ℝ) - R) / a + 1) := by ring
    linarith
  have hsub : ((hatNodes l a).filter fun c => R ≤ torusDist c x ∧ torusDist c x ≤ R') ⊆
      (M.filter fun c => R ≤ cyclicDist c x.1 ∧ cyclicDist c x.1 ≤ R') ×ˢ
          (M.filter fun c => cyclicDist c x.2 ≤ R') ∪
        (M.filter fun c => cyclicDist c x.1 ≤ R') ×ˢ
          (M.filter fun c => R ≤ cyclicDist c x.2 ∧ cyclicDist c x.2 ≤ R') := by
    have hnodes : hatNodes l a = M ×ˢ M :=
      Finset.prodMap_image_product (fun k => ((k * l / hatNum l a : ℕ) : ZMod l))
        (fun k => ((k * l / hatNum l a : ℕ) : ZMod l)) _ _
    intro c hc
    rw [Finset.mem_filter, hnodes, Finset.mem_product] at hc
    obtain ⟨⟨hc1, hc2⟩, h1, h2⟩ := hc
    have h3 : cyclicDist c.1 x.1 ≤ R' := (le_max_left _ _).trans h2
    have h4 : cyclicDist c.2 x.2 ≤ R' := (le_max_right _ _).trans h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
    rcases le_max_iff.1 h1 with h | h
    · exact Or.inl ⟨⟨hc1, h, h3⟩, hc2, h4⟩
    · exact Or.inr ⟨⟨hc1, h3⟩, hc2, h, h4⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product] at h1
  have h2 := (Nat.cast_le (α := ℝ)).2 h1
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h2
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hr : (0 : ℝ) ≤ R' / a := by positivity
  have hd : (0 : ℝ) ≤ ((R' : ℝ) - R) / a :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast hR)) ha0.le
  have h3 := mul_le_mul (hann x.1) (hball x.2) (Nat.cast_nonneg _)
    (by rw [mul_div_assoc]; linarith)
  have h4 := mul_le_mul (hball x.1) (hann x.2) (Nat.cast_nonneg _)
    (by rw [mul_div_assoc]; linarith)
  refine h2.trans ((add_le_add h3 h4).trans ?_)
  simp only [mul_div_assoc]
  nlinarith [mul_nonneg hr hd]

variable {n ι : Type*} {K : Matrix n n ℂ}

/-- (4.5) [fmm:ims] summed over a quadratic partition of unity on `D`: the cost is at most `ε` per
unit of mass. -/
theorem localization_sum_le [Fintype n] (hK : K.IsHermitian) {D : Finset n} {N : Finset ι}
    {w : ι → n → ℝ} {ε : ℝ} (hw : ∀ x ∈ D, ∑ c ∈ N, w c x ^ 2 = 1)
    (hε : ∀ x ∈ D, ∑ y ∈ D, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖K x y‖ ≤ 2 * ε) {f : n → ℂ}
    (hf : ∀ x ∉ D, f x = 0) :
    |(∑ c ∈ N, (∑ x, star ((w c x : ℂ) * f x) * K.mulVec (fun y => (w c y : ℂ) * f y) x).re) -
        (∑ x, star (f x) * K.mulVec f x).re| ≤ ε * ∑ x, ‖f x‖ ^ 2 := by
  set Δ : n → n → ℝ := fun x y => ∑ c ∈ N, (w c x - w c y) ^ 2 with hΔ
  have hΔ0 : ∀ x y, 0 ≤ Δ x y := fun x y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ c ∈ N, (∑ x, star ((w c x : ℂ) * f x) *
        K.mulVec (fun y => (w c y : ℂ) * f y) x).re =
      (∑ x, star (f x) * K.mulVec f x).re -
        (∑ x, ∑ y, Δ x y * (K x y * star (f x) * f y).re) / 2 := by
    rw [Finset.sum_congr rfl fun c _ => localization_identity hK (w c) f,
      Finset.sum_sub_distrib]
    congr 1
    · rw [← Complex.re_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ D
      · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, hw x hx, Complex.ofReal_one,
          one_mul]
      · simp [hf x hx]
    · rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  have h2 : ∑ x, ∑ y, Δ x y * (K x y * star (f x) * f y).re =
      ∑ x ∈ D, ∑ y ∈ D, Δ x y * (K x y * star (f x) * f y).re := by
    refine ((Finset.sum_subset (Finset.subset_univ D) fun x _ hx => ?_).trans ?_).symm
    · exact Finset.sum_eq_zero fun y _ => by simp [hf x hx]
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_subset (Finset.subset_univ D)
        fun y _ hy => by simp [hf y hy]
  have h3 : ∑ x ∈ D, ‖f x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ D) fun x _ hx => by simp [hf x hx]
  have h4 : |∑ x ∈ D, ∑ y ∈ D, Δ x y * (K x y * star (f x) * f y).re| ≤
      2 * ε * ∑ x ∈ D, ‖f x‖ ^ 2 := by
    have hterm : ∀ x y, |Δ x y * (K x y * star (f x) * f y).re| ≤
        Δ x y * ‖K x y‖ * ‖f x‖ ^ 2 / 2 + Δ x y * ‖K x y‖ * ‖f y‖ ^ 2 / 2 := by
      intro x y
      have h5 : |(K x y * star (f x) * f y).re| ≤ ‖K x y‖ * (‖f x‖ * ‖f y‖) := by
        refine (Complex.abs_re_le_norm _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc]
      have h6 : ‖f x‖ * ‖f y‖ ≤ (‖f x‖ ^ 2 + ‖f y‖ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq ‖f x‖ ‖f y‖]
      have h7 := mul_le_mul_of_nonneg_left
        (h5.trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))) (hΔ0 x y)
      rw [abs_mul, abs_of_nonneg (hΔ0 x y)]
      linarith
    have hsym : ∑ x ∈ D, ∑ y ∈ D, Δ x y * ‖K x y‖ * ‖f y‖ ^ 2 / 2 =
        ∑ x ∈ D, ∑ y ∈ D, Δ x y * ‖K x y‖ * ‖f x‖ ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have e1 : Δ y x = Δ x y := Finset.sum_congr rfl fun c _ => sub_sq_comm _ _
      have e2 : ‖K y x‖ = ‖K x y‖ := by rw [← hK.apply x y, norm_star]
      rw [e1, e2]
    calc |∑ x ∈ D, ∑ y ∈ D, Δ x y * (K x y * star (f x) * f y).re|
        ≤ ∑ x ∈ D, ∑ y ∈ D, (Δ x y * ‖K x y‖ * ‖f x‖ ^ 2 / 2 +
            Δ x y * ‖K x y‖ * ‖f y‖ ^ 2 / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hterm x y))
      _ = ∑ x ∈ D, (∑ y ∈ D, Δ x y * ‖K x y‖) * ‖f x‖ ^ 2 := by
          simp only [Finset.sum_add_distrib]
          rw [hsym, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x ∈ D, 2 * ε * ‖f x‖ ^ 2 :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hε x hx) (sq_nonneg _)
      _ = 2 * ε * ∑ x ∈ D, ‖f x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  rw [h1, h2, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← h3]
  linarith

/-! ### Eigenvalues through the quadratic form -/

/-- The form of a self-adjoint matrix and the square norm in its eigenbasis. -/
private theorem partition_expand {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (v : m → ℂ) :
    (∑ x, star (v x) * A.mulVec v x).re =
        ∑ i, hA.eigenvalues i * ‖∑ x, star (hA.eigenvectorBasis i x) * v x‖ ^ 2 ∧
      ∑ x, ‖v x‖ ^ 2 = ∑ i, ‖∑ x, star (hA.eigenvectorBasis i x) * v x‖ ^ 2 := by
  have hc : ∀ i, ∑ x, star (hA.eigenvectorBasis i x) * v x =
      inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 v) := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  simp only [hc]
  constructor
  · have h1 : ∑ x, star (v x) * A.mulVec v x =
        inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (A.mulVec v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h2 : ∀ i, inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 (A.mulVec v)) =
        (hA.eigenvalues i : ℂ) * inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 v) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change A.mulVec v ⬝ᵥ star ⇑(hA.eigenvectorBasis i) =
        (hA.eigenvalues i : ℂ) * (v ⬝ᵥ star ⇑(hA.eigenvectorBasis i))
      have h3 : Matrix.vecMul (star ⇑(hA.eigenvectorBasis i)) A =
          star (A.mulVec ⇑(hA.eigenvectorBasis i)) := by
        rw [Matrix.star_mulVec, hA.eq]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, h3, hA.mulVec_eigenvectorBasis,
        star_smul, star_trivial, smul_dotProduct, Complex.real_smul, dotProduct_comm]
    rw [h1, ← hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v)
      (WithLp.toLp 2 (A.mulVec v)), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, ← inner_conj_symm (WithLp.toLp 2 v), mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [hA.eigenvectorBasis.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]

/-- A lower bound of the eigenvalues bounds the form from below. -/
private theorem partition_form_ge {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) {g : ℝ} (h : ∀ i, g ≤ hA.eigenvalues i) (v : m → ℂ) :
    g * ∑ x, ‖v x‖ ^ 2 ≤ (∑ x, star (v x) * A.mulVec v x).re := by
  obtain ⟨h1, h2⟩ := partition_expand hA v
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- Every eigenvalue is a value of the form on a unit vector. -/
private theorem partition_eigen {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (j : m) :
    ∃ v : m → ℂ, (∑ x, star (v x) * A.mulVec v x).re = hA.eigenvalues j ∧
      ∑ x, ‖v x‖ ^ 2 = 1 := by
  have hn : ∑ x, ‖hA.eigenvectorBasis j x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 j, one_pow]
  refine ⟨⇑(hA.eigenvectorBasis j), ?_, hn⟩
  have h1 : ∀ x, star (hA.eigenvectorBasis j x) * A.mulVec (⇑(hA.eigenvectorBasis j)) x =
      (hA.eigenvalues j : ℂ) * ((‖hA.eigenvectorBasis j x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [hA.mulVec_eigenvectorBasis, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow,
      ← Complex.conj_mul', mul_left_comm]
    rfl
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, ← Complex.ofReal_sum, hn,
    Complex.ofReal_one, mul_one, Complex.ofReal_re]

/-- The span of the eigenvectors with eigenvalue at most `T` has the dimension of their number,
and the form on it is at most `T`. -/
private theorem partition_span {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (T : ℝ) :
    ∃ S : ((Finset.univ.filter fun i => hA.eigenvalues i ≤ T : Finset m) → ℂ) →ₗ[ℂ] (m → ℂ),
      Function.Injective S ∧
        ∀ a, (∑ x, star (S a x) * A.mulVec (S a) x).re ≤ T * ∑ x, ‖S a x‖ ^ 2 := by
  set F : Finset m := Finset.univ.filter fun i => hA.eigenvalues i ≤ T with hF
  have ortho : ∀ i j, ∑ x, star (hA.eigenvectorBasis i x) * hA.eigenvectorBasis j x =
      if i = j then 1 else 0 := by
    intro i j
    rw [← orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  set S : (F → ℂ) →ₗ[ℂ] (m → ℂ) :=
    Fintype.linearCombination ℂ fun j : F => ⇑(hA.eigenvectorBasis j) with hS
  have hcoef : ∀ a i, ∑ x, star (hA.eigenvectorBasis i x) * S a x =
      if h : i ∈ F then a ⟨i, h⟩ else 0 := by
    intro a i
    have h1 : ∀ j : F, ∑ x, star (hA.eigenvectorBasis i x) * (a j * hA.eigenvectorBasis j x) =
        a j * if i = (j : m) then 1 else 0 := by
      intro j
      rw [← ortho i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [S, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [h1, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i, h⟩ : F)]
      · simp
      · exact fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e.symm)
      · simp
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by
        rw [e]
        exact j.property)
  refine ⟨S, ?_, fun a => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    funext j
    have := hcoef a j
    simp [ha, j.property] at this
    exact this.symm
  · obtain ⟨e1, e2⟩ := partition_expand hA (S a)
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoef]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (by simpa [F] using h) (sq_nonneg _)
    · simp

/-- A vector with no component on the eigenvalues at most `s` has form at least `s`, with equality
only for the zero vector. -/
private theorem partition_high {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) {s : ℝ} (v : m → ℂ)
    (h : ∀ i, hA.eigenvalues i ≤ s → ∑ x, star (hA.eigenvectorBasis i x) * v x = 0) :
    s * ∑ x, ‖v x‖ ^ 2 ≤ (∑ x, star (v x) * A.mulVec v x).re ∧
      ((∑ x, star (v x) * A.mulVec v x).re ≤ s * ∑ x, ‖v x‖ ^ 2 → ∑ x, ‖v x‖ ^ 2 = 0) := by
  obtain ⟨e1, e2⟩ := partition_expand hA v
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (hA.eigenvalues i - s) *
      ‖∑ x, star (hA.eigenvectorBasis i x) * v x‖ ^ 2 := by
    intro i _
    by_cases hi : hA.eigenvalues i ≤ s
    · rw [h i hi]
      simp
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have hsum : ∑ i, (hA.eigenvalues i - s) * ‖∑ x, star (hA.eigenvectorBasis i x) * v x‖ ^ 2 =
      (∑ x, star (v x) * A.mulVec v x).re - s * ∑ x, ‖v x‖ ^ 2 := by
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
  refine ⟨by linarith [Finset.sum_nonneg hnn], fun hle => ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
  rw [e2]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hi' : hA.eigenvalues i ≤ s
  · rw [h i hi']
    simp
  · rcases mul_eq_zero.1 (h0 i hi) with h1 | h1
    · exact absurd h1 (by linarith [not_le.1 hi'])
    · exact h1

/-! ### Patches -/

/-- Two finite sets give the same sum of a function supported in their intersection. -/
private theorem partition_sum_eq {m M : Type*} [AddCommMonoid M] {D X : Finset m}
    {F : m → M} (h1 : ∀ x ∈ X, F x ≠ 0 → x ∈ D) (h2 : ∀ x ∈ D, F x ≠ 0 → x ∈ X) :
    ∑ x : X, F x = ∑ x : D, F x := by
  classical
  rw [Finset.sum_coe_sort X F, Finset.sum_coe_sort D F, ← Finset.sum_filter_ne_zero X,
    ← Finset.sum_filter_ne_zero D]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h1 x h.1 h.2, h.2⟩, fun h => ⟨h2 x h.1 h.2, h.2⟩⟩

/-- A vector on `D` cut off by a weight supported in the patch `X` has the same square norm and the
same form in the compression to `X` as in the compression to `D`. -/
private theorem partition_patch {m : Type*} (K : Matrix m m ℂ) {D X : Finset m}
    {w : m → ℝ} (hX : ∀ x ∈ D, w x ≠ 0 → x ∈ X) (u : D → ℂ) :
    let v : X → ℂ := fun x => (w x : ℂ) * Function.extend (Subtype.val : D → m) u 0 x
    ∑ x, ‖v x‖ ^ 2 = ∑ x : D, ‖(w x : ℂ) * u x‖ ^ 2 ∧
      ∑ x, star (v x) * (compress K X).mulVec v x =
        ∑ x : D, star ((w x : ℂ) * u x) *
          (compress K D).mulVec (fun y : D => (w y : ℂ) * u y) x := by
  intro v
  set g : m → ℂ := fun x => (w x : ℂ) * Function.extend (Subtype.val : D → m) u 0 x with hg
  have hgD : ∀ x : D, g x = (w x : ℂ) * u x := fun x => by
    simp only [g, Subtype.val_injective.extend_apply]
  have h1 : ∀ x, g x ≠ 0 → x ∈ D := by
    intro x hx
    by_contra h
    refine hx ?_
    have : Function.extend (Subtype.val : D → m) u 0 x = 0 :=
      Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => h (hy ▸ y.property)
    simp only [g, this, mul_zero]
  have h2 : ∀ x ∈ D, g x ≠ 0 → x ∈ X := fun x hx h =>
    hX x hx fun h0 => h (by simp only [g, h0, Complex.ofReal_zero, zero_mul])
  constructor
  · have e := partition_sum_eq (D := D) (X := X) (F := fun x => ‖g x‖ ^ 2)
      (fun x _ h => h1 x fun h0 => h (by rw [h0, norm_zero, zero_pow two_ne_zero]))
      (fun x hx h => h2 x hx fun h0 => h (by rw [h0, norm_zero, zero_pow two_ne_zero]))
    refine e.trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [hgD]
  · have hin : ∀ x : m, ∑ y : X, K x y * g y = ∑ y : D, K x y * g y := fun x =>
      partition_sum_eq (F := fun y => K x y * g y) (fun y _ h => h1 y (right_ne_zero_of_mul h))
        (fun y hy h => h2 y hy (right_ne_zero_of_mul h))
    have hout : ∑ x : X, star (g x) * ∑ y : D, K x y * g y =
        ∑ x : D, star (g x) * ∑ y : D, K x y * g y := by
      refine partition_sum_eq (F := fun x => star (g x) * ∑ y : D, K x y * g y)
        (fun x _ h => h1 x fun h0 => h ?_) (fun x hx h => h2 x hx fun h0 => h ?_)
      · rw [h0, star_zero, zero_mul]
      · rw [h0, star_zero, zero_mul]
    change ∑ x : X, star (g x) * ∑ y : X, K x y * g y =
      ∑ x : D, star ((w x : ℂ) * u x) * ∑ y : D, K x y * ((w y : ℂ) * u y)
    simp only [hin, ← hgD]
    exact hout

/-- The squares of the weights keep the mass of a vector on `D`. -/
private theorem partition_mass {m κ : Type*} {D : Finset m} {N : Finset κ} {w : κ → m → ℝ}
    (hw : ∀ x ∈ D, ∑ c ∈ N, w c x ^ 2 = 1) (u : D → ℂ) :
    ∑ c ∈ N, ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2 = ∑ x : D, ‖u x‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ c, ‖(w c x : ℂ) * u x‖ ^ 2 = w c x ^ 2 * ‖u x‖ ^ 2 := fun c => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Finset.sum_congr rfl fun c _ => h c, ← Finset.sum_mul, hw x x.property, one_mul]

/-- The summed localization identity on the compression to `D`. -/
private theorem partition_loc {m κ : Type*} {K : Matrix m m ℂ} (hK : K.IsHermitian)
    {D : Finset m} {N : Finset κ} {w : κ → m → ℝ} {ε : ℝ}
    (hw : ∀ x ∈ D, ∑ c ∈ N, w c x ^ 2 = 1)
    (hε : ∀ x ∈ D, ∑ y ∈ D, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖K x y‖ ≤ 2 * ε) (u : D → ℂ) :
    ∑ c ∈ N, (∑ x : D, star ((w c x : ℂ) * u x) *
        (compress K D).mulVec (fun y : D => (w c y : ℂ) * u y) x).re ≤
      (∑ x : D, star (u x) * (compress K D).mulVec u x).re + ε * ∑ x : D, ‖u x‖ ^ 2 := by
  have h := localization_sum_le (compress_isHermitian hK D) (D := Finset.univ) (N := N)
    (w := fun c (x : D) => w c x) (ε := ε) (fun x _ => hw x x.property)
    (fun x _ => (Finset.sum_coe_sort D fun y =>
      (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖K x y‖).trans_le (hε x x.property))
    (f := u) (by simp)
  have := (abs_le.1 h).2
  linarith

/-- The gap of a compression from the gaps of the patches, deduction of (D1) in §4.1 [ext:3.1]. The
patches may leave `D`. -/
theorem gap_partition [DecidableEq n] (hK : K.IsHermitian) {D : Finset n} {N : Finset ι}
    {w : ι → n → ℝ} {ε : ℝ} (hw : ∀ x ∈ D, ∑ c ∈ N, w c x ^ 2 = 1)
    (hε : ∀ x ∈ D, ∑ y ∈ D, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖K x y‖ ≤ 2 * ε) {X : ι → Finset n}
    (hX : ∀ c ∈ N, ∀ x ∈ D, w c x ≠ 0 → x ∈ X c) {g : ℝ}
    (hg : ∀ c ∈ N, ∀ i, g ≤ (compress_isHermitian hK (X c)).eigenvalues i) (i : D) :
    g - ε ≤ (compress_isHermitian hK D).eigenvalues i := by
  obtain ⟨u, hu1, hu2⟩ := partition_eigen (compress_isHermitian hK D) i
  have hlow : ∀ c ∈ N, g * ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2 ≤
      (∑ x : D, star ((w c x : ℂ) * u x) *
        (compress K D).mulVec (fun y : D => (w c y : ℂ) * u y) x).re := by
    intro c hc
    obtain ⟨h1, h2⟩ := partition_patch K (hX c hc) u
    rw [← h1, ← h2]
    exact partition_form_ge (compress_isHermitian hK (X c)) (hg c hc) _
  have h1 := Finset.sum_le_sum hlow
  rw [← Finset.mul_sum, partition_mass hw, hu2, mul_one] at h1
  have h2 := partition_loc hK hw hε u
  rw [hu1, hu2, mul_one] at h2
  linarith

/-- The count of a compression from the counts of the patches, deduction of (D2) in
§4.1 [ext:3.1]. -/
theorem specCount_partition [DecidableEq n] (hK : K.IsHermitian) {D : Finset n} {N : Finset ι}
    {w : ι → n → ℝ} {ε : ℝ} (hw : ∀ x ∈ D, ∑ c ∈ N, w c x ^ 2 = 1)
    (hε : ∀ x ∈ D, ∑ y ∈ D, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖K x y‖ ≤ 2 * ε) {X : ι → Finset n}
    (hX : ∀ c ∈ N, ∀ x ∈ D, w c x ≠ 0 → x ∈ X c) (T : ℝ) :
    specCount (compress_isHermitian hK D) T ≤
      ∑ c ∈ N, specCount (compress_isHermitian hK (X c)) (T + ε) := by
  obtain ⟨S, hSinj, hSform⟩ := partition_span (compress_isHermitian hK D) T
  set F' : ∀ c : ι, Finset (X c) := fun c =>
    Finset.univ.filter fun i => (compress_isHermitian hK (X c)).eigenvalues i ≤ T + ε with hF'
  let E : (D → ℂ) →ₗ[ℂ] (n → ℂ) := Function.ExtendByZero.linearMap ℂ ℂ (Subtype.val : D → n)
  let C : (D → ℂ) →ₗ[ℂ] ((c : N) → F' c → ℂ) := LinearMap.pi fun c => LinearMap.pi fun i =>
    ∑ y : X c, (star ((compress_isHermitian hK (X c)).eigenvectorBasis i y) * (w c y : ℂ)) •
      (LinearMap.proj (y : n) ∘ₗ E)
  have hC : ∀ u c i, C u c i = ∑ y : X c,
      star ((compress_isHermitian hK (X c)).eigenvectorBasis i y) *
        ((w c y : ℂ) * Function.extend (Subtype.val : D → n) u 0 y) := by
    intro u c i
    simp only [C, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, mul_assoc]
    rfl
  suffices h : Function.Injective (C ∘ₗ S) by
    have h1 := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    rw [Finset.sum_coe_sort N fun c => (F' c).card] at h1
    exact h1
  rw [injective_iff_map_eq_zero]
  intro a ha
  set u := S a with hu
  have key : ∀ c ∈ N,
      (T + ε) * ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2 ≤
          (∑ x : D, star ((w c x : ℂ) * u x) *
            (compress K D).mulVec (fun y : D => (w c y : ℂ) * u y) x).re ∧
        ((∑ x : D, star ((w c x : ℂ) * u x) *
            (compress K D).mulVec (fun y : D => (w c y : ℂ) * u y) x).re ≤
          (T + ε) * ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2 →
          ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2 = 0) := by
    intro c hc
    obtain ⟨h1, h2⟩ := partition_patch K (hX c hc) u
    rw [← h1, ← h2]
    refine partition_high (compress_isHermitian hK (X c)) _ fun i hi => ?_
    have h3 := congrFun (congrFun ha ⟨c, hc⟩) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    rw [LinearMap.comp_apply, hC] at h3
    exact h3
  have hloc := partition_loc hK hw hε u
  have hT := hSform a
  rw [← hu] at hT
  have hmass := partition_mass hw u
  have hnn : ∀ c ∈ N, 0 ≤ (∑ x : D, star ((w c x : ℂ) * u x) *
        (compress K D).mulVec (fun y : D => (w c y : ℂ) * u y) x).re -
      (T + ε) * ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2 := fun c hc => sub_nonneg.2 (key c hc).1
  have hle : ∑ c ∈ N, ((∑ x : D, star ((w c x : ℂ) * u x) *
        (compress K D).mulVec (fun y : D => (w c y : ℂ) * u y) x).re -
      (T + ε) * ∑ x : D, ‖(w c x : ℂ) * u x‖ ^ 2) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass]
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hle (Finset.sum_nonneg hnn))
  have hu2 : ∑ x : D, ‖u x‖ ^ 2 = 0 := by
    rw [← hmass]
    exact Finset.sum_eq_zero fun c hc => (key c hc).2 (by linarith [h0 c hc])
  have hu0 : u = 0 := by
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hu2 x (Finset.mem_univ _)
    simpa using this
  exact hSinj (by rw [← hu, hu0, map_zero])

/-- The weight of a compression from the weights of the patches, deduction of (D2) in
§4.1 [ext:3.1]. -/
theorem opWeight_partition [DecidableEq n] (hK : K.IsHermitian) {D : Finset n} (hD : D.Nonempty)
    {N : Finset ι} {w : ι → n → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hw : ∀ x ∈ D, ∑ c ∈ N, w c x ^ 2 = 1)
    (hε : ∀ x ∈ D, ∑ y ∈ D, (∑ c ∈ N, (w c x - w c y) ^ 2) * ‖K x y‖ ≤ 2 * ε) {X : ι → Finset n}
    (hX : ∀ c ∈ N, ∀ x ∈ D, w c x ≠ 0 → x ∈ X c) :
    opWeight (compress_isHermitian hK D) ≤
      (3 + 2 * ε) * ∑ c ∈ N, opWeight (compress_isHermitian hK (X c)) := by
  have hN : N.Nonempty := by
    obtain ⟨x, hx⟩ := hD
    refine Finset.ne_empty_iff_nonempty.1 fun h => ?_
    have := hw x hx
    simp [h] at this
  set W : ι → ℝ := fun c => opWeight (compress_isHermitian hK (X c)) with hW
  have hW1 : ∀ c, 1 ≤ W c := fun c => (opWeight_spec _).1
  set s := ∑ c ∈ N, W c with hs
  have hWs : ∀ c ∈ N, W c ≤ s := fun c hc =>
    Finset.single_le_sum (fun d _ => zero_le_one.trans (hW1 d)) hc
  have hs1 : 1 ≤ s := by
    obtain ⟨c, hc⟩ := hN
    exact (hW1 c).trans (hWs c hc)
  have hcount : ∀ T : ℝ, 0 ≤ T →
      (specCount (compress_isHermitian hK D) T : ℝ) ≤ s * (1 + ε) * (1 + T) := by
    intro T hT
    have h1 := specCount_partition hK hw hε hX T
    have h2 : (specCount (compress_isHermitian hK D) T : ℝ) ≤
        ∑ c ∈ N, (specCount (compress_isHermitian hK (X c)) (T + ε) : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ c ∈ N, (specCount (compress_isHermitian hK (X c)) (T + ε) : ℝ) ≤
        s * (1 + (T + ε)) := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_le_sum fun c _ => (opWeight_spec _).2.1 _ (by linarith)
    have h4 : 0 ≤ s * (ε * T) := mul_nonneg (by linarith) (mul_nonneg hε0 hT)
    linarith
  have hbot : ∀ i, -(s - 1 + ε) ≤ (compress_isHermitian hK D).eigenvalues i := by
    intro i
    have h1 := gap_partition hK hw hε hX (g := 1 - s) (fun c hc j =>
      le_trans (by linarith [hWs c hc]) ((opWeight_spec _).2.2.1 j)) i
    linarith
  have h := (opWeight_spec (compress_isHermitian hK D)).2.2.2 (s * (1 + ε)) (s - 1 + ε)
    (by linarith) hcount hbot
  have h2 : ε ≤ s * ε := le_mul_of_one_le_left hε0 hs1
  have h3 : 0 ≤ s * ε := mul_nonneg (by linarith) hε0
  linarith

end AndersonEdge
