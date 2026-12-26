module

public import AndersonEdge.Growth.Times

/-!
# The savings at an observation

The numbers of §38.3 [sub:growth-3]: the entry scale against the saving `c₁a's` of the projection,
the first norms, and the exponent `γ` of (37.3) [eq:L24] at `s⁺`, at a return and at `i`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The exponent of §38.3 [sub:growth-3]: `γ = min(c₁a'/32, 1/256)`, fixed before `R_*` and `C₀`. -/
def growGam (c₁ a : ℝ) : ℝ := min (c₁ * a / 32) (1 / 256)

/-! ### Large sizes -/

/-- `K log u ≤ u^a` for large `u`. -/
private theorem savings_log_le (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ u : ℝ in Filter.atTop, K * Real.log u ≤ u ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with u h1 h2
  have hl := Real.log_nonneg h2
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [le_abs_self K]

/-- A threshold at least one for a property of all large sizes. -/
private theorem savings_threshold {p : ℝ → Prop} (h : ∀ᶠ u : ℝ in Filter.atTop, p u) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → p u := by
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1 h
  exact ⟨max 1 u₀, le_max_left _ _, fun u hu => h u ((le_max_right _ _).trans hu)⟩

/-! ### The entry scale -/

/-- The entry scale at the elapsed time `s` from an observation `r` with `R r ≤ s` is at most `ηs`:
`R_*` and `C₀` are chosen after `η`, §38.3 [sub:growth-3]. -/
theorem entry_late (Ce Cb η : ℝ) (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb) (hη : 0 < η) :
    ∃ R₀ C₁ : ℝ, 2 ≤ R₀ ∧ ∀ R C₀ : ℝ, R₀ ≤ R → C₁ ≤ C₀ → ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u r s : ℝ, u₀ ≤ u →
      0 ≤ r → R * r ≤ s → C₀ * Real.log u ≤ s → s ≤ u →
      Ce * (1 + Cb * (1 + r) + √(1 + s) + (1 + s) / √u) ≤ η * s := by
  have hR : 0 ≤ 8 * Ce * Cb / η := by positivity
  refine ⟨2 + 8 * Ce * Cb / η, 1, by linarith, fun R C₀ hR₀ hC₀ => ?_⟩
  have hlog := Real.tendsto_log_atTop
  obtain ⟨u₀, h1, h⟩ := savings_threshold ((hlog.eventually_ge_atTop 1).and
    ((hlog.eventually_ge_atTop (4 * Ce * (1 + Cb) / η)).and
      ((hlog.eventually_ge_atTop (32 * Ce ^ 2 / η ^ 2)).and
        (Real.tendsto_sqrt_atTop.eventually_ge_atTop (8 * Ce / η + 1)))))
  refine ⟨u₀, h1, fun u r s hu hr hRr hs _ => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h u hu
  have hsl : Real.log u ≤ s := by nlinarith
  have hs1 : 1 ≤ s := a1.trans hsl
  have b1 : Ce * (1 + Cb) ≤ η * s / 4 := by
    have := (div_le_iff₀ hη).1 (a2.trans hsl)
    linarith
  have b2 : Ce * Cb * r ≤ η * s / 8 := by
    have e1 : 8 * Ce * Cb ≤ R * η := (div_le_iff₀ hη).1 (by linarith)
    have e2 := mul_le_mul_of_nonneg_right e1 hr
    have e3 := mul_le_mul_of_nonneg_left hRr hη.le
    linarith
  have b3 : Ce * √(1 + s) ≤ η * s / 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e1 := (div_le_iff₀ (by positivity : 0 < η ^ 2)).1 (a3.trans hsl)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have e2 := mul_le_mul_of_nonneg_right e1 (by linarith : 0 ≤ s)
    have e3 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg Ce)
    linarith
  have hq : 0 < √u := by
    have : 0 ≤ 8 * Ce / η := by positivity
    linarith
  have b4 : Ce * ((1 + s) / √u) ≤ η * s / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hq]
    have e1 : 8 * Ce ≤ √u * η := (div_le_iff₀ hη).1 (by linarith)
    have e2 := mul_le_mul_of_nonneg_right e1 (by linarith : 0 ≤ s)
    have e3 := mul_le_mul_of_nonneg_left hs1 hCe
    linarith
  have hpos : 0 ≤ η * s := by positivity
  linarith

/-- The entry scale at `i` is `o(L)`, §38.3 [sub:growth-3]. -/
theorem entry_insert (C η : ℝ) (hη : 0 < η) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    C * (1 + Real.log u + √(Lower.insertTime u + 2)) ≤ η * Lower.listCost u := by
  have hε : 0 < Lower.fineExp := by unfold Lower.fineExp; norm_num
  have hε2 : 0 < 2 * Lower.fineExp := by positivity
  have hε3 : 0 < Lower.fineExp / 2 := by positivity
  obtain ⟨u₀, h1, h⟩ := savings_threshold ((savings_log_le (4 * |C| / η) hε2).and
    (((tendsto_rpow_atTop hε2).eventually_ge_atTop (4 * |C| / η)).and
      ((tendsto_rpow_atTop hε3).eventually_ge_atTop (4 * |C| / η))))
  refine ⟨u₀, h1, fun u hu => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h u hu
  have hu1 : 1 ≤ u := h1.trans hu
  have hu0 : 0 < u := by linarith
  have hl := Real.log_nonneg hu1
  unfold Lower.insertTime Lower.listCost
  obtain ⟨q, hq⟩ : ∃ q, q = u ^ (3 * Lower.fineExp / 2) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := hq ▸ Real.one_le_rpow hu1 (by positivity)
  have hq2 : u ^ (3 * Lower.fineExp) = q * q := by
    rw [hq, ← Real.rpow_add hu0]; ring_nf
  have hq3 : u ^ (2 * Lower.fineExp) = u ^ (Lower.fineExp / 2) * q := by
    rw [hq, ← Real.rpow_add hu0]; ring_nf
  have hroot : √(u ^ (3 * Lower.fineExp) + 2) ≤ 2 * q := by
    rw [Real.sqrt_le_left (by linarith), hq2]
    nlinarith
  have b1 : |C| * Real.log u ≤ η * u ^ (2 * Lower.fineExp) / 4 := by
    have e := mul_le_mul_of_nonneg_left a1 hη.le
    have e' : η * (4 * |C| / η * Real.log u) = 4 * (|C| * Real.log u) := by field_simp
    linarith
  have b2 : |C| ≤ η * u ^ (2 * Lower.fineExp) / 4 := by
    have := (div_le_iff₀ hη).1 a2
    linarith
  have b3 : |C| * √(u ^ (3 * Lower.fineExp) + 2) ≤ η * u ^ (2 * Lower.fineExp) / 2 := by
    have e1 := mul_le_mul_of_nonneg_left hroot (abs_nonneg C)
    have e2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).1 a3) (by linarith : 0 ≤ q)
    rw [hq3]
    linarith
  calc C * (1 + Real.log u + √(u ^ (3 * Lower.fineExp) + 2))
      ≤ |C| * (1 + Real.log u + √(u ^ (3 * Lower.fineExp) + 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ η * u ^ (2 * Lower.fineExp) := by linarith

/-! ### The first norms -/

/-- The first norms of the discarded map, §38.3 [sub:growth-3]: with `m ≤ u` parts of rank at most
`d' ≤ u` and `∑w_j ≤ u^{1.1}` they are at most `u⁴`. -/
theorem first_power : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u m d' F : ℝ, u₀ ≤ u → 0 ≤ m → m ≤ u → 0 ≤ d' → d' ≤ u →
    0 ≤ F → F ≤ u ^ (1.1 : ℝ) → 2 * (1 + m * d') * F ≤ u ^ 4 := by
  obtain ⟨u₀, h1, h⟩ := savings_threshold
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).eventually_ge_atTop 4)
  refine ⟨u₀, h1, fun u m d' F hu hm hmu hd hdu hF hFu => ?_⟩
  have a1 := h u hu
  have hu1 : 1 ≤ u := h1.trans hu
  have hu0 : 0 < u := by linarith
  have e1 : u ^ (1.1 : ℝ) * u ^ (0.9 : ℝ) = u ^ 2 := by
    rw [← Real.rpow_add hu0, ← Real.rpow_natCast]; norm_num
  have e2 : 4 * F ≤ u ^ 2 := by
    rw [← e1]
    have := mul_le_mul hFu a1 (by norm_num) (by positivity)
    linarith
  have e3 : 1 + m * d' ≤ 2 * u ^ 2 := by
    have := mul_le_mul hmu hdu hd hu0.le
    nlinarith
  calc 2 * (1 + m * d') * F ≤ 2 * (2 * u ^ 2) * F := by gcongr
    _ = u ^ 2 * (4 * F) := by ring
    _ ≤ u ^ 2 * u ^ 2 := by gcongr
    _ = u ^ 4 := by ring

/-! ### The savings -/

/-- `6 ≤ e²`. -/
private theorem savings_six : (6 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

/-- The root of a number at most `e^n` is at most `e^{n/2}`. -/
private theorem savings_sqrt {N n : ℝ} (h : N ≤ Real.exp n) : √N ≤ Real.exp (n / 2) := by
  rw [Real.exp_half]
  exact Real.sqrt_le_sqrt h

/-- The fourth powers in logarithms, at `u = e^l`, `F ≤ u⁴` and `N ≤ e^n`. -/
private theorem savings_fourth {l b b' F N n : ℝ} (hF : F ≤ Real.exp l ^ 4)
    (hN : N ≤ Real.exp n) (hb : b ≤ b') :
    √(Real.exp l) * Real.exp (3 / 2 * b) * √F * √N ≤ Real.exp (5 / 2 * l + 3 / 2 * b' + n / 2) := by
  have h1 : √(Real.exp l) ≤ Real.exp (l / 2) := savings_sqrt le_rfl
  have h2 : √F ≤ Real.exp (4 * l / 2) := savings_sqrt (by
    rwa [← Real.exp_natCast_mul] at hF)
  have h3 : Real.exp (3 / 2 * b) ≤ Real.exp (3 / 2 * b') := Real.exp_le_exp.2 (by linarith)
  calc √(Real.exp l) * Real.exp (3 / 2 * b) * √F * √N
      ≤ Real.exp (l / 2) * Real.exp (3 / 2 * b') * Real.exp (4 * l / 2) * Real.exp (n / 2) := by
        gcongr
        exact savings_sqrt hN
    _ = Real.exp (5 / 2 * l + 3 / 2 * b' + n / 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- The change at a jump is below the saving: `s/256 + 4l + 2 ≤ e^s/24` for `l ≤ s` and `7 ≤ s`. -/
private theorem savings_change {l s : ℝ} (hl : l ≤ s) (hs : 7 ≤ s) :
    s / 256 + 4 * l + 2 ≤ Real.exp s / 24 := by
  have h1 : (1000 : ℝ) ≤ Real.exp 7 := by
    have := Real.exp_one_gt_d9
    calc (1000 : ℝ) ≤ 2.7 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
      _ = Real.exp 7 := by rw [← Real.exp_natCast_mul]; norm_num
  have h2 := Real.add_one_le_exp (s - 7)
  have h3 : Real.exp s = Real.exp 7 * Real.exp (s - 7) := by rw [← Real.exp_add]; ring_nf
  have h4 : 1000 * (s - 6) ≤ Real.exp s := by
    rw [h3]
    exact mul_le_mul h1 (by linarith) (by linarith) (Real.exp_pos _).le
  linarith

/-- (37.3) [eq:L24] at `s⁺` for a return or an observation without a jump, §38.3 [sub:growth-3]: the
discarded trace `N ≤ me^{−c₁a's/2}` at `s⁻`, the fourth powers `S ≤ √ue^{3b/2}F^{1/2}N^{1/2}` with
`b ≤ c₁a's/48`, and the changes at the jump give `N⁺ + S⁺ ≤ e^{−γs}`. -/
theorem saving_late (c₁ a : ℝ) (hc : 0 < c₁ * a) : ∃ C₁ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u s m b F N₁ S₁ N₂ S₂ : ℝ, u₀ ≤ u → C₁ * Real.log u ≤ s → 0 ≤ m → m ≤ u → 0 ≤ F → F ≤ u ^ 4 →
      0 ≤ N₁ → N₁ ≤ m * Real.exp (-(c₁ * (a * s) / 2)) → b ≤ c₁ * (a * s) / 48 →
      S₁ ≤ √u * Real.exp (3 / 2 * b) * √F * √N₁ → N₂ ≤ N₁ + u ^ 4 * Real.exp (-(Real.exp s / 24)) →
      S₂ ≤ 2 * S₁ + u ^ 4 * Real.exp (-(Real.exp s / 24)) →
        N₂ + S₂ ≤ Real.exp (-(growGam c₁ a * s)) := by
  refine ⟨max 1 (32 / (c₁ * a)), Real.exp 7, Real.one_le_exp (by norm_num), ?_⟩
  intro u s m b F N₁ S₁ N₂ S₂ hu hs _ hmu _ hF _ hN₁ hb hS₁ hN₂ hS₂
  have hu0 : 0 < u := (Real.exp_pos 7).trans_le hu
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log u := ⟨_, rfl⟩
  have hul : u = Real.exp l := by rw [hl, Real.exp_log hu0]
  have hl7 : 7 ≤ l := by rw [hl]; exact (Real.le_log_iff_exp_le hu0).2 hu
  rw [← hl] at hs
  have hsl : l ≤ s := by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (32 / (c₁ * a))) (by linarith : 0 ≤ l)
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ * (a * s) := ⟨_, rfl⟩
  have htl : 32 * l ≤ t := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (32 / (c₁ * a))) (by linarith : 0 ≤ l)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hs) hc.le
    have h3 : c₁ * a * (32 / (c₁ * a) * l) = 32 * l := by
      rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
    rw [ht]; linarith
  rw [← ht] at hN₁ hb
  have hγ1 : growGam c₁ a * s ≤ t / 32 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (c₁ * a / 32) (1 / 256)) (by linarith : 0 ≤ s)
    unfold growGam; rw [ht]; linarith
  have hγ2 : growGam c₁ a * s ≤ s / 256 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (c₁ * a / 32) (1 / 256))
      (by linarith : 0 ≤ s)
    unfold growGam; linarith
  have hN : N₁ ≤ Real.exp (l - t / 2) := by
    refine hN₁.trans ?_
    rw [sub_eq_add_neg, Real.exp_add, ← hul]
    gcongr
  rw [hul] at hF hS₁ hN₂ hS₂
  have hS := hS₁.trans (savings_fourth hF hN hb)
  have key : ∀ {p : ℝ}, p + 2 ≤ -(growGam c₁ a * s) →
      6 * Real.exp p ≤ Real.exp (-(growGam c₁ a * s)) := fun {p} hp => by
    refine le_trans ?_ (Real.exp_le_exp.2 hp)
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left savings_six (Real.exp_pos p).le
  have k1 := key (p := l - t / 2) (by linarith)
  have k2 := key (p := 5 / 2 * l + 3 / 2 * (t / 48) + (l - t / 2) / 2) (by linarith)
  have k3 := key (p := 4 * l + -(Real.exp s / 24)) (by
    linarith [savings_change hsl (hl7.trans hsl)])
  rw [Real.exp_add, show 4 * l = ((4 : ℕ) : ℝ) * l by norm_num, Real.exp_natCast_mul] at k3
  have := Real.exp_pos (l - t / 2)
  linarith

/-- (37.3) [eq:L24] at `i⁺`, §38.3 [sub:growth-3]: the discarded trace after (38.5) [eq:L31], and
the fourth powers from the entries at `i⁺`, give `N⁺ + S⁺ ≤ e^{−γL}`. -/
theorem saving_insert (c₁ a : ℝ) (hc : 0 < c₁ * a) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ u s m b F N₂ S₂ : ℝ, u₀ ≤ u → Lower.insertTime u ≤ s → 0 ≤ m → m ≤ u → 0 ≤ F → F ≤ u ^ 4 →
      0 ≤ N₂ → N₂ ≤ m * Real.exp (-(c₁ * (a * s) / 2)) +
        u ^ 4 * Real.exp (-(Lower.listCost u / 40)) → b ≤ Lower.listCost u / 1000 →
      S₂ ≤ √u * Real.exp (3 / 2 * b) * √F * √N₂ →
        N₂ + S₂ ≤ Real.exp (-(growGam c₁ a * Lower.listCost u)) := by
  have hε : 0 < Lower.fineExp := by unfold Lower.fineExp; norm_num
  have hε2 : 0 < 2 * Lower.fineExp := by positivity
  obtain ⟨u₀, h1, h⟩ := savings_threshold ((savings_log_le 1000 hε2).and
    (((tendsto_rpow_atTop hε).eventually_ge_atTop (1 / (20 * (c₁ * a)))).and
      (Real.tendsto_log_atTop.eventually_ge_atTop 7)))
  refine ⟨u₀, h1, ?_⟩
  intro u s m b F N₂ S₂ hu hs _ hmu _ hF _ hN₂ hb hS₂
  obtain ⟨a1, a2, hl7⟩ := h u hu
  have hu0 : 0 < u := by linarith
  have hiL : Lower.insertTime u = u ^ Lower.fineExp * Lower.listCost u := by
    unfold Lower.insertTime Lower.listCost
    rw [← Real.rpow_add hu0]; ring_nf
  have hL0 : 0 < Lower.listCost u := by unfold Lower.listCost; positivity
  replace a1 : 1000 * Real.log u ≤ Lower.listCost u := by unfold Lower.listCost; exact a1
  obtain ⟨L, hL⟩ : ∃ L, L = Lower.listCost u := ⟨_, rfl⟩
  rw [hiL, ← hL] at hs
  rw [← hL] at hN₂ hb a1 hL0 ⊢
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log u := ⟨_, rfl⟩
  have hul : u = Real.exp l := by rw [hl, Real.exp_log hu0]
  rw [← hl] at a1 hl7
  have htL : L / 40 ≤ c₁ * (a * s) / 2 := by
    have e1 := (div_le_iff₀ (by positivity)).1 a2
    have e2 := mul_le_mul_of_nonneg_right e1 hL0.le
    have e3 := mul_le_mul_of_nonneg_left hs hc.le
    linarith
  have hγ : growGam c₁ a * L ≤ L / 256 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (c₁ * a / 32) (1 / 256)) hL0.le
    unfold growGam; linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have key : ∀ p : ℝ, 2 * Real.exp p ≤ Real.exp (p + 1) := fun p => by
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos p).le
  have hN : N₂ ≤ Real.exp (4 * l - L / 40 + 1) := by
    refine le_trans ?_ (key _)
    have e1 : m * Real.exp (-(c₁ * (a * s) / 2)) ≤ Real.exp (4 * l - L / 40) := by
      calc m * Real.exp (-(c₁ * (a * s) / 2)) ≤ Real.exp l * Real.exp (-(L / 40)) := by
            rw [← hul]; gcongr
        _ = Real.exp (l + -(L / 40)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (4 * l - L / 40) := Real.exp_le_exp.2 (by linarith)
    have e2 : u ^ 4 * Real.exp (-(L / 40)) = Real.exp (4 * l - L / 40) := by
      rw [hul, ← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
    linarith
  rw [hul] at hF hS₂
  have hS := hS₂.trans (savings_fourth hF hN hb)
  have k1 := (key _).trans (Real.exp_le_exp.2
    (by linarith : 4 * l - L / 40 + 1 + 1 ≤ -(growGam c₁ a * L)))
  have k2 := (key _).trans (Real.exp_le_exp.2
    (by linarith : 5 / 2 * l + 3 / 2 * (L / 1000) + (4 * l - L / 40 + 1) / 2 + 1 ≤
      -(growGam c₁ a * L)))
  linarith

end AndersonEdge
