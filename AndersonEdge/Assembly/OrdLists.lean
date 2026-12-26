module

public import AndersonEdge.Assembly.Gates
public import AndersonEdge.Common.HostCharts
public import AndersonEdge.Common.CellGauss
public import AndersonEdge.Assembly.PathGrid

/-!
# The lists and the native events of the ordinary levels

§43.4 [sub:joint-4]: the cells, the centers and the lists of the ordinary levels, fixed before the
path, and the native events of these levels, paid once on the original law.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The cells of scaled side of order `e^{−θT_n/32}`, the centers and the sets of the lists at every
ordinary level on every host, §43.4 [sub:joint-4]. -/
structure OrdData where
  /-- The cell of a site. -/
  cell : HostPar → ∀ l : ℕ, ℕ → Site l → ℕ
  /-- The centers. -/
  net : HostPar → ∀ l : ℕ, ℕ → Finset (Site l)
  /-- The sets that a list at a center may contain. -/
  sets : HostPar → ∀ l : ℕ, ℕ → Site l → Finset (Finset (Site l))

/-- The bounds of the data at one ordinary level on one host, at the time `T_n + 1`, which is
between the time of the level and one unit more: the families of §25.5 [sub:common-path-5], the
diameter and the area of the cells. -/
structure OrdData.At (𝒟 : OrdData) (θ cρ Cf : ℝ) (H : HostPar) (l : ℕ) [NeZero l] (n : ℕ) :
    Prop where
  /-- The centers and the sets. -/
  fam : ChartFam Cf cρ H.h (ordScale H.u n + 1) (𝒟.cell H l n) (𝒟.net H l n) (𝒟.sets H l n)
  /-- The diameter of a cell. -/
  small : ∀ x y, 𝒟.cell H l n x = 𝒟.cell H l n y →
    H.h * torusDist x y ≤ Real.exp (-(θ * (ordScale H.u n + 1) / 32))
  /-- The area of a cell. -/
  area : ∀ x, Real.exp (-(θ * (ordScale H.u n + 1) / 32)) ^ 2 / 100 ≤
    H.h ^ 2 * (Nat.card {y // 𝒟.cell H l n y = 𝒟.cell H l n x} : ℝ)

/-- The rule `𝒲` contains every list of the data at the ordinary levels, with `⌊c_l(T_n + 1)⌋`
sets, and the data have their bounds. -/
def OrdData.In (𝒟 : OrdData) (θ cl cρ Cf : ℝ) (𝒲 : ListRule) (H : HostPar) (l : ℕ) [NeZero l] :
    Prop :=
  ∀ n, 1 ≤ n → n ≤ numOrd → 𝒟.At θ cρ Cf H l n ∧ ∀ c ∈ 𝒟.net H l n,
    ∀ L : Fin ⌊cl * (ordScale H.u n + 1)⌋₊ → Finset (Site l),
      IsList H.h H.u 1 1 (𝒟.sets H l n) c L → (⟨_, listMat L⟩ : ListIx l) ∈ 𝒲.fam H l

/-! ### The scales of the ordinary levels -/

/-- An ordinary scale is a power of `u`, (31.3) [eq:R3]. -/
private theorem ordLists_scale_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ordScale u n = u ^ ((1 / 10000 : ℝ) * (13 / 10 + ordRate * ((n : ℝ) - 1))) := by
  unfold ordScale scaleD
  rw [← Real.rpow_mul hu.le]

/-- The first ordinary scale, (31.3) [eq:R3]. -/
private theorem ordLists_scale_one {u : ℝ} (hu : 0 < u) :
    ordScale u 1 = u ^ (13 / 100000 : ℝ) := by
  rw [ordLists_scale_eq hu]
  congr 1
  norm_num

/-- The last ordinary scale is `uD^{−0.04}`, (31.3) [eq:R3]. -/
private theorem ordLists_scale_top {u : ℝ} (hu : 0 < u) :
    ordScale u numOrd = u ^ (1 - 4 / 1000000 : ℝ) := by
  rw [ordLists_scale_eq hu]
  congr 1
  unfold ordRate numOrd
  push_cast
  norm_num

/-- `uD^{−0.04}` as a power of `u`, (31.4) [eq:R4]. -/
private theorem ordLists_uD {u : ℝ} (hu : 0 < u) :
    u * scaleD u ^ (-(4 / 100) : ℝ) = u ^ (1 - 4 / 1000000 : ℝ) := by
  unfold scaleD
  rw [← Real.rpow_mul hu.le, sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
  norm_num

/-- The ordinary scales increase, (31.3) [eq:R3]. -/
private theorem ordLists_scale_mono {u : ℝ} (hu : 1 ≤ u) {m n : ℕ} (h : m ≤ n) :
    ordScale u m ≤ ordScale u n := by
  have h1 : 1 ≤ scaleD u := by unfold scaleD; exact Real.one_le_rpow hu (by norm_num)
  have h2 : (0 : ℝ) ≤ ordRate := by unfold ordRate; norm_num
  have h3 : (m : ℝ) ≤ n := by exact_mod_cast h
  have h4 : ordRate * ((m : ℝ) - 1) ≤ ordRate * ((n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h2
  unfold ordScale
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- The last ordinary time, rounded up, is below every fixed part of `u`, (31.3) [eq:R3]. -/
private theorem ordLists_top_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in Filter.atTop, ordScale u numOrd + 1 ≤ c * u := by
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 1000000 by norm_num)).eventually
    (ge_mem_nhds (half_pos hc))
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop (2 / c)]
    with u h2 h3 h4
  have hu : 0 < u := by linarith
  have e : ordScale u numOrd = u * u ^ (-(4 / 1000000) : ℝ) := by
    rw [ordLists_scale_top hu, sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
  have h5 : u * u ^ (-(4 / 1000000) : ℝ) ≤ u * (c / 2) := mul_le_mul_of_nonneg_left h2 hu.le
  have h6 : 2 ≤ u * c := (div_le_iff₀ hc).1 h4
  rw [e]
  linarith

/-! ### Distances on the torus -/

/-- The cyclic distance is the size of the centred difference. -/
private theorem ordLists_cyc {l : ℕ} [NeZero l] (a b : ZMod l) :
    cyclicDist a b = (b - a).valMinAbs.natAbs := by
  rw [cyclicDist, min_comm, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub b a, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- A site is at distance zero from itself. -/
private theorem ordLists_dist_self {l : ℕ} (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The max distance is symmetric. -/
private theorem ordLists_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The max distance is at most the side. -/
private theorem ordLists_dist_le {l : ℕ} [NeZero l] (x y : Site l) : torusDist x y ≤ l := by
  have h : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact max_le (h _ _) (h _ _)

/-- Sites at distance zero are equal. -/
private theorem ordLists_dist_zero {l : ℕ} [NeZero l] {x y : Site l} (h : torusDist x y = 0) :
    x = y := by
  have key : ∀ a b : ZMod l, cyclicDist a b = 0 → a = b := fun a b hab => by
    rw [ordLists_cyc, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at hab
    exact hab.symm
  unfold torusDist at h
  obtain ⟨h1, h2⟩ := Nat.max_eq_zero_iff.1 h
  exact Prod.ext (key _ _ h1) (key _ _ h2)

/-- A ball of radius `m` of the torus has at most `(2m + 1)²` sites. -/
private theorem ordLists_ball {l : ℕ} [NeZero l] (x : Site l) (m : ℕ) :
    (Finset.univ.filter fun y => torusDist x y ≤ m).card ≤ (2 * m + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun y => torusDist x y ≤ m) ⊆
      ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).image fun p =>
        (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) := by
    intro y hy
    have h := (Finset.mem_filter.1 hy).2
    unfold torusDist at h
    rw [max_le_iff, ordLists_cyc, ordLists_cyc] at h
    refine Finset.mem_image.2 ⟨((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · simp only [ZMod.coe_valMinAbs, add_sub_cancel, Prod.mk.eta]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq, show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by
    omega]

/-! ### The families of the lists -/

/-- The families of §25.5 [sub:common-path-5] on a coarse mesh `h > 1/4`, where the cells are single
sites: every site is a center, and the sets are the single sites within `3t`. -/
private theorem ordLists_coarse {l : ℕ} [NeZero l] {C cρ h t : ℝ} (cell : Site l → ℕ)
    (hC : 625 ≤ C) (hh : 1 / 4 < h) (ht : 1 ≤ t) (hcρ : 0 ≤ cρ)
    (hcell : ∀ x y, cell x = cell y → x = y) :
    ∃ (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l))),
      ChartFam C cρ h t cell net 𝒬 := by
  classical
  have hh0 : 0 < h := by linarith
  have ht0 : 0 < t := by linarith
  have hball : ∀ (x : Site l) (R : ℝ), 0 ≤ R →
      ((Finset.univ.filter fun y => h * torusDist x y ≤ R).card : ℝ) ≤ (8 * R + 1) ^ 2 := by
    intro x R hR
    have hsub : (Finset.univ.filter fun y => h * torusDist x y ≤ R) ⊆
        Finset.univ.filter fun y => torusDist x y ≤ ⌊4 * R⌋₊ := by
      intro y hy
      have h1 := (Finset.mem_filter.1 hy).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
      have := mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := ℝ) (torusDist x y))
      linarith
    have h2 := (Finset.card_le_card hsub).trans (ordLists_ball x _)
    have h3 : (⌊4 * R⌋₊ : ℝ) ≤ 4 * R := Nat.floor_le (by linarith)
    have h4 : ((Finset.univ.filter fun y => h * torusDist x y ≤ R).card : ℝ) ≤
        (2 * (⌊4 * R⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast h2
    exact h4.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine ⟨Finset.univ, fun c => (Finset.univ.filter fun y => h * torusDist c y ≤ 3 * t).image
    fun y => {y}, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x r hr
    have e : Nat.card {c // c ∈ (Finset.univ : Finset (Site l)) ∧ h * torusDist x c ≤ r} =
        (Finset.univ.filter fun c => h * torusDist x c ≤ r).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp
    rw [e]
    refine (hball x r (by linarith)).trans ?_
    have h1 : (8 * r + 1) ^ 2 ≤ (9 * r) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : 81 * r ^ 2 ≤ C * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
    linarith
  · exact fun x => ⟨x, Finset.mem_univ _, by rw [ordLists_dist_self]; norm_num⟩
  · intro c
    refine (Nat.cast_le.2 Finset.card_image_le).trans ((hball c (3 * t) (by linarith)).trans ?_)
    have h1 : (8 * (3 * t) + 1) ^ 2 ≤ (25 * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
    have h3 : 625 * t ^ 4 ≤ C * t ^ 4 := mul_le_mul_of_nonneg_right hC (by positivity)
    nlinarith
  · intro c Q hQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨?_, fun x hx z hz => ?_⟩
    · rw [Finset.card_singleton, Nat.cast_one, mul_one]
      have h1 : 16 ≤ C * t ^ 2 := by nlinarith [one_le_pow₀ ht (n := 2)]
      have h2 : 1 / (C * t ^ 2) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h1
      nlinarith
    · rw [Finset.mem_singleton] at hx ⊢
      rw [← hx]
      exact (hcell x z hz).symm
  · intro c y hy
    refine ⟨{y}, Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩,
      Finset.mem_singleton_self _, fun x hx => ?_⟩
    rw [Finset.mem_singleton.1 hx, ordLists_dist_self, Nat.cast_zero, mul_zero]
    positivity
  · intro c Q hQ x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hQ
    rw [Finset.mem_singleton.1 hx]
    linarith [(Finset.mem_filter.1 hy).2]

/-- The families of §25.5 [sub:common-path-5] stay families with a larger constant. -/
private theorem ordLists_mono {l : ℕ} [NeZero l] {C C' cρ h t : ℝ} {cell : Site l → ℕ}
    {net : Finset (Site l)} {𝒬 : Site l → Finset (Finset (Site l))}
    (H : ChartFam C cρ h t cell net 𝒬) (hC : 0 < C) (hCC : C ≤ C') (ht : 0 < t) :
    ChartFam C' cρ h t cell net 𝒬 where
  count x r hr := (H.count x r hr).trans (mul_le_mul_of_nonneg_right hCC (sq_nonneg r))
  dense := H.dense
  card c := (H.card c).trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  mass c Q hQ := ⟨le_trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right hCC (sq_nonneg t))) (H.mass c Q hQ).1, (H.mass c Q hQ).2⟩
  cover := H.cover
  near := H.near

/-! ### The rule of the ordinary lists -/

/-- The rule of the ordinary lists of the data `𝒟`, §43.4 [sub:joint-4]: the lists of the levels at
which the data have their bounds, with the constant `8` and no test. -/
def ordLists_rule (θ cl cρ Cf : ℝ) (𝒟 : OrdData) : ListRule where
  κ := 8
  fam H l := {s | ∃ (_ : NeZero l) (n : ℕ), 1 ≤ n ∧ n ≤ numOrd ∧ 𝒟.At θ cρ Cf H l n ∧
    ∃ c ∈ 𝒟.net H l n, ∃ L : Fin ⌊cl * (ordScale H.u n + 1)⌋₊ → Finset (Site l),
      IsList H.h H.u 1 1 (𝒟.sets H l n) c L ∧ s = ⟨_, listMat L⟩}
  bad _ _ _ _ := ∅

/-- The rule of the ordinary lists is admissible, §43.4 [sub:joint-4]: the length is at most
`8uD^{−0.04}`, and the lists of one length `k` near a site are at most `u^{8(1+ρ)k}`. -/
private theorem ordLists_rule_ok (θ cρ : ℝ) {cl Cf : ℝ} (hcl : 0 < cl ∧ cl ≤ 1) (hCf : 1 ≤ Cf)
    (𝒟 : OrdData) : (ordLists_rule θ cl cρ Cf 𝒟).Ok := by
  have hN : (0 : ℝ) < numOrd := Nat.cast_pos.2 (by unfold numOrd; positivity)
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 1 ≤ u ∧ 1 / cl ≤ ordScale u 1 ∧
      ordScale u numOrd + 1 ≤ 1 * u ∧ (numOrd : ℝ) * 25 * Cf ≤ u := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 13 / 100000 by norm_num)).eventually_ge_atTop (1 / cl),
      ordLists_top_le one_pos, Filter.eventually_ge_atTop ((numOrd : ℝ) * 25 * Cf)]
      with u h1 h2 h3 h4
    exact ⟨h1, by rwa [ordLists_scale_one (by linarith)], h3, h4⟩
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨by norm_num [ordLists_rule], u₀, fun H l _ hu => ?_⟩
  obtain ⟨hu1, hsmall, htop, hbig⟩ := hu₀ H.u hu
  rw [one_mul] at htop
  have hu0 : 0 < H.u := by linarith
  have hh : 0 < H.h := Real.exp_pos _
  have hCf0 : 0 < Cf := by linarith
  -- the time of a level
  have htle : ∀ m ≤ numOrd, ordScale H.u m + 1 ≤ H.u := fun m hm => by
    linarith [ordLists_scale_mono hu1 hm]
  have htone : ∀ m : ℕ, 1 ≤ ordScale H.u m + 1 := fun m => by
    have : 0 < ordScale H.u m := by
      rw [ordLists_scale_eq hu0]
      exact Real.rpow_pos_of_pos hu0 _
    linarith
  refine { len := ?_, cols := ?_, count := ?_, tests := ?_ }
  · rintro s ⟨-, m, hm1, hm2, -, c, -, L, -, rfl⟩
    change 1 ≤ ⌊cl * (ordScale H.u m + 1)⌋₊ ∧ (⌊cl * (ordScale H.u m + 1)⌋₊ : ℝ) ≤
      8 * H.u * scaleD H.u ^ (-(4 / 100) : ℝ)
    have h1 : 1 ≤ cl * (ordScale H.u m + 1) := by
      have h2 : 1 / cl ≤ ordScale H.u m + 1 := by
        linarith [ordLists_scale_mono hu1 hm1]
      have h3 := mul_le_mul_of_nonneg_left h2 hcl.1.le
      rwa [mul_one_div_cancel hcl.1.ne'] at h3
    have ht0 : (0 : ℝ) ≤ ordScale H.u m + 1 := by linarith [htone m]
    refine ⟨Nat.le_floor (by rw [Nat.cast_one]; exact h1), ?_⟩
    have h2 : (⌊cl * (ordScale H.u m + 1)⌋₊ : ℝ) ≤ cl * (ordScale H.u m + 1) :=
      Nat.floor_le (mul_nonneg hcl.1.le ht0)
    have h3 : cl * (ordScale H.u m + 1) ≤ ordScale H.u m + 1 := mul_le_of_le_one_left ht0 hcl.2
    have h4 := ordLists_scale_mono hu1 hm2
    have h5 : 1 ≤ ordScale H.u numOrd := by
      rw [ordLists_scale_top hu0]
      exact Real.one_le_rpow hu1 (by norm_num)
    rw [mul_assoc, ordLists_uD hu0, ← ordLists_scale_top hu0]
    linarith
  · rintro s ⟨_, m, -, -, -, c, -, L, hL, rfl⟩
    obtain ⟨h1, h2, z, h3, h4⟩ := hL.2.2
    change PrimaryList (5 / 4 * H.h) H.u (8 : ℝ)⁻¹ 8 (listMat L)
    refine ⟨h1, h2, z, h3, fun i j => ⟨?_, ?_⟩⟩
    · refine le_trans ?_ (h4 i j).1
      have := abs_nonneg (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))
      linarith
    · exact (h4 i j).2.trans (by linarith)
  · intro ρ hρ x₀ k
    classical
    have htarget : Real.exp ((ordLists_rule θ cl cρ Cf 𝒟).κ * (1 + ρ) * k * Real.log H.u) =
        H.u ^ (8 * (1 + ρ) * (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hu0]
      change Real.exp (8 * (1 + ρ) * k * Real.log H.u) = _
      ring_nf
    rw [htarget]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have he : {s ∈ (ordLists_rule θ cl cρ Cf 𝒟).fam H l |
          s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
        obtain ⟨-, hsk, x, j, -⟩ := hs
        have := j.isLt
        omega
      rw [he]
      exact ⟨Set.finite_empty, by rw [Set.ncard_empty, Nat.cast_zero]; positivity⟩
    -- the lists of one length near `x₀` lie in a finite set
    let t : ℕ → ℝ := fun m => ordScale H.u m + 1
    let N : ℕ → Finset (Site l) := fun m =>
      (𝒟.net H l m).filter fun c => H.h * torusDist x₀ c ≤ H.u ^ ρ + 3 * t m + 1
    let T : ℕ → Finset (ListIx l) := fun m => (N m).biUnion fun c =>
      (Fintype.piFinset fun _ : Fin ⌊cl * t m⌋₊ => 𝒟.sets H l m c).image
        fun L => ⟨_, listMat L⟩
    let I : Finset ℕ := (Finset.Icc 1 numOrd).filter fun m =>
      ⌊cl * t m⌋₊ = k ∧ 𝒟.At θ cρ Cf H l m
    have hsub : {s ∈ (ordLists_rule θ cl cρ Cf 𝒟).fam H l |
        s.1 = k ∧ s.Near H.h (H.u ^ ρ) x₀} ⊆
        ((I.biUnion T : Finset (ListIx l)) : Set (ListIx l)) := by
      rintro s ⟨⟨_, m, hm1, hm2, hAt, c, hc, L, hL, rfl⟩, hsk, x, j, hx, hnear⟩
      have hsk' : ⌊cl * t m⌋₊ = k := hsk
      have hxL : x ∈ L j := by
        by_contra hcon
        exact hx (show listMat L x j = 0 by simp [listMat, hcon])
      have h1 : H.h * torusDist c x ≤ 3 * t m + 1 := hAt.fam.near c _ (hL.1 j) x hxL
      have h2 : H.h * torusDist x₀ c ≤ H.u ^ ρ + 3 * t m + 1 := by
        have h3 : torusDist x₀ c ≤ torusDist x₀ x + torusDist x c :=
          Anderson2D.Return.transferSquares_torusDist_triangle x₀ x c
        have h4 : (torusDist x₀ c : ℝ) ≤ torusDist x₀ x + torusDist x c := by exact_mod_cast h3
        have h5 := mul_le_mul_of_nonneg_left h4 hh.le
        rw [mul_add, ordLists_dist_comm x₀ x, ordLists_dist_comm x c,
          ← ordLists_dist_comm x₀ x] at h5
        rw [ordLists_dist_comm x₀ x] at h5
        linarith
      refine Finset.mem_biUnion.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm1, hm2⟩, hsk', hAt⟩,
        Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, h2⟩, ?_⟩⟩
      exact Finset.mem_image.2 ⟨L, Fintype.mem_piFinset.2 fun i => hL.1 i, rfl⟩
    refine ⟨(I.biUnion T).finite_toSet.subset hsub, ?_⟩
    have hncard := Set.ncard_le_ncard hsub (I.biUnion T).finite_toSet
    rw [Set.ncard_coe_finset] at hncard
    -- the number of the lists of one level
    let B : ℝ := Cf * (5 * H.u ^ (1 + ρ)) ^ 2 * (Cf * H.u ^ 4) ^ k
    have hB : 0 ≤ B := by positivity
    have hT : ∀ m ∈ I, ((T m).card : ℝ) ≤ B := by
      intro m hm
      obtain ⟨hmI, hmk, hAt⟩ := Finset.mem_filter.1 hm
      have htm : t m ≤ H.u := htle m (Finset.mem_Icc.1 hmI).2
      have htm1 : 1 ≤ t m := htone m
      have h1 : ∀ c ∈ N m, ((Fintype.piFinset fun _ : Fin ⌊cl * t m⌋₊ => 𝒟.sets H l m c).image
          fun L => (⟨_, listMat L⟩ : ListIx l)).card ≤ (𝒟.sets H l m c).card ^ k := by
        intro c _
        refine Finset.card_image_le.trans (le_of_eq ?_)
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hmk]
      have h2 : ((T m).card : ℝ) ≤ ∑ c ∈ N m, ((𝒟.sets H l m c).card : ℝ) ^ k := by
        have := Finset.card_biUnion_le.trans (Finset.sum_le_sum h1)
        exact_mod_cast this
      have h3 : ∀ c ∈ N m, ((𝒟.sets H l m c).card : ℝ) ^ k ≤ (Cf * H.u ^ 4) ^ k := by
        intro c _
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((hAt.fam.card c).trans ?_) k
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) htm 4) hCf0.le
      have hρ1 : 1 ≤ H.u ^ ρ := Real.one_le_rpow hu1 hρ
      have h4 : ((N m).card : ℝ) ≤ Cf * (H.u ^ ρ + 3 * t m + 1) ^ 2 := by
        have h5 := hAt.fam.count x₀ (H.u ^ ρ + 3 * t m + 1) (by linarith)
        have e : Nat.card {c // c ∈ 𝒟.net H l m ∧
            H.h * torusDist x₀ c ≤ H.u ^ ρ + 3 * t m + 1} = (N m).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1
          ext c
          simp [N]
        rwa [e] at h5
      have h6 : H.u ^ ρ + 3 * t m + 1 ≤ 5 * H.u ^ (1 + ρ) := by
        have a1 : H.u ^ ρ ≤ H.u ^ (1 + ρ) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        have a2 : H.u ≤ H.u ^ (1 + ρ) := by
          have := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ 1 + ρ by linarith)
          rwa [Real.rpow_one] at this
        linarith
      have h7 : ((N m).card : ℝ) ≤ Cf * (5 * H.u ^ (1 + ρ)) ^ 2 :=
        h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h6 2) hCf0.le)
      refine h2.trans ((Finset.sum_le_sum h3).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h7 (by positivity)
    have hI : (I.card : ℝ) ≤ numOrd := by
      have h1 : I.card ≤ numOrd := by
        refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast h1
    have hsum : (((I.biUnion T).card : ℕ) : ℝ) ≤ numOrd * B := by
      have h1 : (((I.biUnion T).card : ℕ) : ℝ) ≤ ∑ m ∈ I, ((T m).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine h1.trans ((Finset.sum_le_sum hT).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI hB
    refine (Nat.cast_le.2 hncard).trans (hsum.trans ?_)
    -- the power of `u`
    have hρ2 : (H.u ^ (1 + ρ)) ^ 2 = H.u ^ (2 + 2 * ρ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      congr 1
      push_cast
      ring
    have h5 : (Cf * H.u ^ 4) ^ k ≤ H.u ^ ((5 * k : ℕ) : ℝ) := by
      have h6 : Cf ≤ H.u := by
        refine le_trans ?_ hbig
        have h7 : (1 : ℝ) ≤ numOrd := by
          exact_mod_cast (show 1 ≤ numOrd by unfold numOrd; exact Nat.le_add_left 1 _)
        have h8 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ numOrd * 25 by linarith) hCf0.le
        linarith
      rw [Real.rpow_natCast, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      calc Cf * H.u ^ 4 ≤ H.u * H.u ^ 4 := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = H.u ^ 5 := by ring
    have h9 : (numOrd : ℝ) * B ≤ H.u * (H.u ^ (2 + 2 * ρ) * H.u ^ ((5 * k : ℕ) : ℝ)) := by
      have e : (numOrd : ℝ) * B = (numOrd * 25 * Cf) *
          (H.u ^ (2 + 2 * ρ) * (Cf * H.u ^ 4) ^ k) := by
        rw [← hρ2]
        simp only [B]
        ring
      rw [e]
      exact mul_le_mul hbig (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity) hu0.le
    refine h9.trans ?_
    have e : H.u * (H.u ^ (2 + 2 * ρ) * H.u ^ ((5 * k : ℕ) : ℝ)) =
        H.u ^ (1 + ((2 + 2 * ρ) + ((5 * k : ℕ) : ℝ))) := by
      rw [Real.rpow_add hu0 1, Real.rpow_add hu0 (2 + 2 * ρ), Real.rpow_one]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hρk : ρ ≤ ρ * k := le_mul_of_one_le_right hρ hk1
    push_cast
    nlinarith
  · intro τ _ _ c
    refine ⟨MeasurableSet.empty, ?_, fun _ _ _ => Iff.rfl⟩
    change stdGauss (Site l) ∅ ≤ _
    rw [measure_empty]
    exact zero_le

/-- **The rule of the ordinary lists**, §43.4 [sub:joint-4]: for every `θ` the cells, the centers
and the sets are fixed on every host, and the lists of all ordinary levels form an admissible rule;
the length is at most `uD^{−0.04}`, and the number of lists of length `k` within a power of `u` is a
power of `u^k`. -/
theorem ord_lists (cl cρ : ℝ) (hl : 0 < cl ∧ cl ≤ 1) (hρ : 0 < cρ ∧ cρ ≤ 1 / 400) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 1000) : ∃ (Cf : ℝ) (𝒟 : OrdData) (𝒲 : ListRule), 1 ≤ Cf ∧ 𝒲.Ok ∧
    ∀ cs J : ℝ, 0 < cs → 1 ≤ J → (11 + 2 * J) * cs ≤ 1 / 2 → ∃ u₀ : ℝ, ∀ (H : HostPar) (l : ℕ)
      [NeZero l], u₀ ≤ H.u → HostParams cs J (1 / 2) H.u H.T H.M H.d l →
        𝒟.In θ cl cρ Cf 𝒲 H l := by
  have _ := hθ1
  obtain ⟨C₁, hC₁, hfam⟩ := chartFam_exists cρ hρ
  obtain ⟨Cf, hCf⟩ : ∃ Cf, Cf = max C₁ 625 := ⟨_, rfl⟩
  have hCf1 : 1 ≤ Cf := hCf ▸ hC₁.trans (le_max_left _ _)
  -- one choice of the cells, the centers and the sets at every level on every host
  have hchoice : ∀ (H : HostPar) (l m : ℕ),
      ∃ d : (Site l → ℕ) × Finset (Site l) × (Site l → Finset (Finset (Site l))), ∀ [NeZero l],
        (∃ d' : (Site l → ℕ) × Finset (Site l) × (Site l → Finset (Finset (Site l))),
          ChartFam Cf cρ H.h (ordScale H.u m + 1) d'.1 d'.2.1 d'.2.2 ∧
          (∀ x y, d'.1 x = d'.1 y →
            H.h * torusDist x y ≤ Real.exp (-(θ * (ordScale H.u m + 1) / 32))) ∧
          ∀ x, Real.exp (-(θ * (ordScale H.u m + 1) / 32)) ^ 2 / 100 ≤
            H.h ^ 2 * (Nat.card {y // d'.1 y = d'.1 x} : ℝ)) →
        ChartFam Cf cρ H.h (ordScale H.u m + 1) d.1 d.2.1 d.2.2 ∧
          (∀ x y, d.1 x = d.1 y →
            H.h * torusDist x y ≤ Real.exp (-(θ * (ordScale H.u m + 1) / 32))) ∧
          ∀ x, Real.exp (-(θ * (ordScale H.u m + 1) / 32)) ^ 2 / 100 ≤
            H.h ^ 2 * (Nat.card {y // d.1 y = d.1 x} : ℝ) := by
    intro H l m
    rcases eq_or_ne l 0 with hl0 | hl0
    · exact ⟨(fun _ => 0, ∅, fun _ => ∅), fun {hne} => absurd hl0 hne.out⟩
    have : NeZero l := ⟨hl0⟩
    by_cases hex : ∃ d' : (Site l → ℕ) × Finset (Site l) × (Site l → Finset (Finset (Site l))),
        ChartFam Cf cρ H.h (ordScale H.u m + 1) d'.1 d'.2.1 d'.2.2 ∧
        (∀ x y, d'.1 x = d'.1 y →
          H.h * torusDist x y ≤ Real.exp (-(θ * (ordScale H.u m + 1) / 32))) ∧
        ∀ x, Real.exp (-(θ * (ordScale H.u m + 1) / 32)) ^ 2 / 100 ≤
          H.h ^ 2 * (Nat.card {y // d'.1 y = d'.1 x} : ℝ)
    · obtain ⟨d, hd⟩ := hex
      exact ⟨d, fun _ => hd⟩
    · exact ⟨(fun _ => 0, ∅, fun _ => ∅), fun h => absurd h hex⟩
  choose d hd using hchoice
  obtain ⟨𝒟, h𝒟⟩ : ∃ 𝒟 : OrdData, 𝒟 = ⟨fun H l m => (d H l m).1, fun H l m => (d H l m).2.1,
      fun H l m => (d H l m).2.2⟩ := ⟨_, rfl⟩
  refine ⟨Cf, 𝒟, ordLists_rule θ cl cρ Cf 𝒟, hCf1, ordLists_rule_ok θ cρ hl hCf1 𝒟,
    fun cs J hcs hJ hc => ?_⟩
  obtain ⟨u₁, -, hscale⟩ := host_scale hJ hcs hcs le_rfl hc
  -- the time from which the cells are small
  have hsmall : ∀ᶠ t : ℝ in Filter.atTop, 8 * t * Real.exp (-(θ * t / 32)) ≤ cρ ∧
      4 ≤ θ * t / 32 := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (θ / 32) (by positivity)).eventually
      (ge_mem_nhds (show (0 : ℝ) < cρ / 8 by linarith [hρ.1]))
    filter_upwards [h1, Filter.eventually_ge_atTop (128 / θ)] with t h2 h3
    have e : -(θ / 32) * t = -(θ * t / 32) := by ring
    rw [Real.rpow_one, e] at h2
    have h4 : 128 ≤ t * θ := (div_le_iff₀ hθ).1 h3
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 hsmall
  have hev : ∀ᶠ u : ℝ in Filter.atTop, u₁ ≤ u ∧ 1 ≤ u ∧ 1 / cs ^ 2 ≤ u ∧
      ordScale u numOrd + 1 ≤ 1 * u ∧ t₀ ≤ ordScale u 1 := by
    filter_upwards [Filter.eventually_ge_atTop u₁, Filter.eventually_ge_atTop (1 : ℝ),
      Filter.eventually_ge_atTop (1 / cs ^ 2), ordLists_top_le one_pos,
      (tendsto_rpow_atTop (show (0 : ℝ) < 13 / 100000 by norm_num)).eventually_ge_atTop t₀]
      with u h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, by rwa [ordLists_scale_one (by linarith)]⟩
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨u₀, fun H l _ hu hH m hm1 hm2 => ?_⟩
  obtain ⟨hu1, huone, hucs, htop, hfirst⟩ := hu₀ H.u hu
  rw [one_mul] at htop
  have hs := (hscale H l (1 / 2) le_rfl hu1 hH).1
  obtain ⟨hh, -⟩ := hs.base.mesh
  have hu0 : 0 < H.u := by linarith
  have hAt : 𝒟.At θ cρ Cf H l m := by
    obtain ⟨t, ht⟩ : ∃ t, t = ordScale H.u m + 1 := ⟨_, rfl⟩
    have htt₀ : t₀ ≤ t := by linarith [ordLists_scale_mono huone hm1]
    have htu : t ≤ H.u := by linarith [ordLists_scale_mono huone hm2]
    have ht1 : 1 ≤ t := by
      have : 0 < ordScale H.u m := by
        rw [ordLists_scale_eq hu0]
        exact Real.rpow_pos_of_pos hu0 _
      linarith
    have ht0 : 0 < t := by linarith
    obtain ⟨hsm, hsm4⟩ := ht₀ t htt₀
    have h8t : 8 * t ≤ H.h * l := by
      have h1 : 8 * t ≤ Real.exp (4 * H.T) := by
        have h2 : 1 ≤ H.u * cs ^ 2 := by
          have := (div_le_iff₀ (by positivity)).1 hucs
          linarith
        have h3 := Real.quadratic_le_exp_of_nonneg (x := 4 * (cs * H.u))
          (by positivity)
        have h4 : 8 * H.u ≤ (4 * (cs * H.u)) ^ 2 / 2 := by
          have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * H.u by positivity)
          nlinarith
        have h6 : 0 ≤ 4 * (cs * H.u) := by positivity
        rw [hH.time]
        linarith
      exact h1.trans hs.side.1
    obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = Real.exp (-(θ * t / 32)) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := hρd ▸ Real.exp_pos _
    have hρ1 : ρ ≤ 1 := hρd ▸ Real.exp_le_one_iff.2 (by
      have : 0 ≤ θ * t / 32 := by positivity
      linarith)
    obtain ⟨cell, hdiam, harea⟩ := cells_exist l hh (ρ := ρ) ⟨hρ0, by linarith⟩
    have hex : ∃ (net : Finset (Site l)) (𝒬 : Site l → Finset (Finset (Site l))),
        ChartFam Cf cρ H.h t cell net 𝒬 := by
      by_cases h4 : H.h ≤ 1 / 4
      · have hρc : ρ ≤ cρ / (8 * t) := by
          rw [le_div_iff₀ (by positivity)]
          rw [← hρd] at hsm
          linarith
        obtain ⟨net, 𝒬, hF⟩ := hfam l H.h t cell hh h4 ht1 h8t
          fun x y hxy => (hdiam x y hxy).trans hρc
        exact ⟨net, 𝒬, ordLists_mono hF (by linarith) (hCf ▸ le_max_left _ _) ht0⟩
      · have h5 : 1 / 4 < H.h := not_le.1 h4
        have hρ5 : ρ < H.h := by
          have h6 : ρ ≤ 1 / 5 := by
            have h7 : 5 ≤ Real.exp (θ * t / 32) := by
              have := Real.add_one_le_exp (θ * t / 32)
              linarith
            rw [hρd, Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) h7
          linarith
        refine ordLists_coarse cell (hCf ▸ le_max_right _ _) h5 ht1 hρ.1.le fun x y hxy => ?_
        refine ordLists_dist_zero ?_
        have h6 : H.h * torusDist x y < H.h * 1 := by
          rw [mul_one]
          exact (hdiam x y hxy).trans_lt hρ5
        have h7 : torusDist x y < 1 := by
          exact_mod_cast lt_of_mul_lt_mul_left h6 hh.le
        omega
    obtain ⟨net, 𝒬, hF⟩ := hex
    subst ht hρd
    have h := hd H l m ⟨(cell, net, 𝒬), hF, hdiam, harea⟩
    subst h𝒟
    exact ⟨h.1, h.2.1, h.2.2⟩
  exact ⟨hAt, fun c hc L hL =>
    ⟨inferInstance, m, hm1, hm2, hAt, c, hc, L, hL, rfl⟩⟩

/-- The number of sites on a side of the charts at the time `t`: the scaled side lies in
`[6t, 8t]`. -/
def chartNum (u M t : ℝ) : ℕ := ⌈6 * t / annH u M⌉₊ + 1

/-- The side of a chart is not zero. -/
instance chartNum_ne (u M t : ℝ) : NeZero (chartNum u M t) := ⟨Nat.succ_ne_zero _⟩

/-- The native event of the ordinary level `n`, with the node `ka` near the time `θτ_n`, §43.4
[sub:joint-4]: Lemma 20 [lem:annular] on the charts with centers in the net, and the bound of the
increment from `ka` on the cells. -/
def AsmPath.NatAt (Q : AsmPath l kt n Ωs) (H : HostPar) (𝒟 : OrdData) (θ Cc : ℝ) (ka r : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ChartsGood (chartNum H.u H.M (Q.τ r)) Cc H.u H.M H.d (𝒟.net H l r)
      (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω) ∧
    ∀ x, |∑ y, if 𝒟.cell H l r y = 𝒟.cell H l r x then
        nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (r + 1)) ω y - nativeX Q.g (1 / H.u) Q.n₀ ka ω y else 0| ≤
      H.h ^ 2 * Real.exp (-(7 * θ * Q.τ r / 16)) *
        (Nat.card {y // 𝒟.cell H l r y = 𝒟.cell H l r x} : ℝ)

/-- The nodes `ka r` are between the nodes of the level `r` and at the time `θτ_r`, up to one
unit. -/
def AsmPath.MidNodes (Q : AsmPath l kt n Ωs) (H : HostPar) (θ : ℝ) (ka : ℕ → ℕ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ numOrd → (Q.nd r ≤ ka r ∧ ka r < Q.nd (r + 1)) ∧
    θ * Q.τ r ≤ physTime Q.g H.h (ka r) ∧ physTime Q.g H.h (ka r) ≤ θ * Q.τ r + 1

/-! ### The grid -/

/-- The native potential at a node up to `K` is known at the node `K`, §25.1
[sub:common-path-1]. -/
private theorem ordLists_native_meas {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) {n₀ k K : ℕ} (hn : n₀ ≤ K)
    (hk : k ≤ K) :
    Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => nativeX g γ n₀ k ω := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast K
  have h1 : ∀ m ≤ K, ∀ y : Site l, Measurable fun ω : GridSpace (Site l) n Ωs =>
      gridX g γ m ω y := by
    intro m hm y
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs with hj
    · have hd : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 j :=
        Measurable.of_comap_le
          (le_sup_of_le_right (le_iSup₂_of_le j (hj.trans_le hm) le_rfl))
      exact ((measurable_pi_apply y).comp hd).const_mul _
    · exact measurable_const
  exact Measurable.of_eval fun y => (h1 k hk y).sub (h1 n₀ hn y)

/-- A step of the physical time is at most `1/2` on a grid with `A_F ≥ 0`, (15.4)
[eq:dictionary]. -/
private theorem ordLists_mesh {l n : ℕ} [NeZero l] {g : GridNodes n} {u Ng x N0 AF D h : ℝ}
    (hu : 2 ≤ u) (hAF : 0 ≤ AF) (hs : GridSizes l (1 / u) g Ng x N0 AF D) (k : ℕ) :
    physTime g h (k + 1) - physTime g h k ≤ 1 / 2 := by
  obtain ⟨-, -, h1, -, h2, h3, -⟩ := hs
  rw [one_div_one_div] at h1
  have hNg : 2 ≤ Ng := by linarith
  have h4 : g.mesh ≤ Ng ^ (-(1 : ℝ)) :=
    le_trans h3 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h5 : Ng ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hNg
  have h6 := Anderson2D.Flow.bgm_step_le_mesh g k
  unfold physTime
  linarith

/-- The first node at a physical time at least `t`: it lies between a node before `t` and a node
after `t + 1/2`, §43.4 [sub:joint-4]. -/
private theorem ordLists_node {n : ℕ} (g : GridNodes n) {h t : ℝ} {a b : ℕ}
    (hmesh : ∀ k, physTime g h (k + 1) - physTime g h k ≤ 1 / 2) (ha : physTime g h a < t)
    (hb : t + 1 / 2 < physTime g h b) :
    ∃ k, a ≤ k ∧ k < b ∧ t ≤ physTime g h k ∧ physTime g h k ≤ t + 1 / 2 := by
  have hmono : ∀ {i j : ℕ}, i ≤ j → physTime g h i ≤ physTime g h j := fun hij => by
    unfold physTime
    linarith [gridTime_le g hij]
  have hbS : b ∈ {k : ℕ | t ≤ physTime g h k} :=
    show t ≤ physTime g h b by linarith
  have hmem : t ≤ physTime g h (sInf {k : ℕ | t ≤ physTime g h k}) := Nat.sInf_mem ⟨b, hbS⟩
  obtain ⟨k, hk⟩ : ∃ k, k = sInf {k : ℕ | t ≤ physTime g h k} := ⟨_, rfl⟩
  rw [← hk] at hmem
  have hak : a < k := by
    by_contra hcon
    exact absurd (hmem.trans (hmono (not_lt.1 hcon))) (not_le.2 ha)
  have hpred : physTime g h (k - 1) < t := by
    have h1 : k - 1 < sInf {k : ℕ | t ≤ physTime g h k} := by omega
    exact not_le.1 (Nat.notMem_of_lt_sInf h1)
  have hup : physTime g h k ≤ t + 1 / 2 := by
    have h1 := hmesh (k - 1)
    rw [show k - 1 + 1 = k by omega] at h1
    linarith
  have hkb : k < b := by
    by_contra hcon
    exact absurd ((hmono (not_lt.1 hcon)).trans hup) (not_le.2 hb)
  exact ⟨k, hak.le, hkb, hmem, hup⟩

/-! ### The events of one level -/

/-- The chart event of one center, §25.5 [sub:common-path-5]: a field on the chart with the law of
Lemma 20 [lem:annular] has a gauge outside a set of measure `e^{−cu}`. -/
private theorem ordLists_chart {l n N : ℕ} [NeZero l] [NeZero N] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (μ : Measure (GridSpace (Site l) n Ωs)) {C cA h u γ m : ℝ}
    (hh : 0 < h) (hu : 0 < u) (hγ : 0 < γ) {Φ : GridSpace (Site l) n Ωs → Site N → ℝ}
    (hΦ : Measurable Φ) (hlaw : μ.map Φ = (noiseLaw N).map (Annular.noiseZ h u γ))
    {G : Set (Site N → ℝ)} (hG : IsClosed G)
    (hGm : noiseLaw N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(cA * u))))
    (hY : ∀ X ∈ G, ∃ Y : Site N → ℝ, Annular.AnnGood C h u m Y (Annular.noiseZ h u γ X)) :
    μ {ω | ¬ ∃ Y : Site N → ℝ, Annular.AnnGood C h u m Y (Φ ω)} ≤
      ENNReal.ofReal (Real.exp (-(cA * u))) := by
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have hsγ : 0 < √γ := Real.sqrt_pos.2 hγ
  obtain ⟨k, hk⟩ : ∃ k, k = h * √u / √γ := ⟨_, rfl⟩
  have hinv : ∀ X : Site N → ℝ, (fun x => Annular.noiseZ h u γ X x * k) = X := fun X => by
    funext x
    rw [Annular.noiseZ, hk]
    field_simp
  have hinv' : ∀ W : Site N → ℝ, Annular.noiseZ h u γ (fun x => W x * k) = W := fun W => by
    funext x
    rw [Annular.noiseZ, hk]
    field_simp
  obtain ⟨F, hFd⟩ : ∃ F, F = (fun W : Site N → ℝ => fun x => W x * k) ⁻¹' G := ⟨_, rfl⟩
  have hF : MeasurableSet F := hFd ▸ hG.measurableSet.preimage (by fun_prop)
  have hZ : Measurable fun X : Site N → ℝ => Annular.noiseZ h u γ X := by
    unfold Annular.noiseZ
    fun_prop
  have hsub : {ω | ¬ ∃ Y : Site N → ℝ, Annular.AnnGood C h u m Y (Φ ω)} ⊆ Φ ⁻¹' Fᶜ := by
    intro ω hω hmem
    refine hω ?_
    obtain ⟨Y, hy⟩ := hY _ (show (fun x => Φ ω x * k) ∈ G by rw [hFd] at hmem; exact hmem)
    rw [hinv'] at hy
    exact ⟨Y, hy⟩
  calc μ {ω | ¬ ∃ Y : Site N → ℝ, Annular.AnnGood C h u m Y (Φ ω)} ≤ μ (Φ ⁻¹' Fᶜ) :=
        measure_mono hsub
    _ = (μ.map Φ) Fᶜ := (Measure.map_apply hΦ hF.compl).symm
    _ = ((noiseLaw N).map (Annular.noiseZ h u γ)) Fᶜ := by rw [hlaw]
    _ = noiseLaw N ((fun X => Annular.noiseZ h u γ X) ⁻¹' Fᶜ) := Measure.map_apply hZ hF.compl
    _ ≤ noiseLaw N Gᶜ := by
        refine measure_mono fun X hX hXG => hX ?_
        rw [hFd]
        change (fun x => Annular.noiseZ h u γ X x * k) ∈ G
        rw [hinv]
        exact hXG
    _ ≤ _ := hGm

/-- The guard on the cell values between a node after the time `θt` and a node before the time `t`,
§25.5 [sub:common-path-5]: the increment has a variance at most that of the increment from `θt` to
`t`, so the bound of the latter holds. -/
private theorem ordLists_cells (θ a : ℝ) (hθ : 0 < θ ∧ θ ≤ 1 / 2) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T t τ : ℝ)
      (g : GridNodes n) (n₀ ka k₁ : ℕ) (cell : Site l → ℕ), NatScale ε l u h E T → ka ≤ k₁ →
      k₁ ≤ n →
      θ * t ≤ physTime g h ka → physTime g h k₁ = τ → τ ≤ t → u ^ (13 / 100000 : ℝ) ≤ t →
      t ≤ T →
      (∀ x, Real.exp (-(θ * t / 32)) ^ 2 / 100 ≤ h ^ 2 * (Nat.card {y // cell y = cell x} : ℝ)) →
      gridMeasure P {ω | ¬ ∀ x, |∑ y, if cell y = cell x then
          nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
        h ^ 2 * Real.exp (-(7 * θ * τ / 16)) * (Nat.card {y // cell y = cell x} : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(a * T))) := by
  obtain ⟨ε, hε, hguard⟩ := cell_guard θ a (13 / 100000) hθ (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro l n _ Ωs _ P _ u h E T t τ g n₀ ka k₁ cell hs hk hk₁ hka hτ hτt hut htT harea
  have hu1 := hs.base.size
  obtain ⟨hh, hh1⟩ := hs.base.mesh
  have ht1 : 1 ≤ t := le_trans (Real.one_le_rpow hu1 (by norm_num)) hut
  have hlog : Real.log h ≤ 0 := Real.log_nonpos hh.le hh1
  have hθt0 : 0 < θ * t := mul_pos hθ.1 (by linarith)
  have hθt : θ * t < t := by nlinarith [hθ.2]
  have hγ : (0 : ℝ) < 1 / u := one_div_pos.2 (by linarith)
  -- an auxiliary grid with the physical times `0`, `θt` and `t`
  let g' : GridNodes 2 :=
    { time := ![0, θ * t - 2 * Real.log h, t - 2 * Real.log h]
      time_zero := by simp
      strictMono := Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2
        ⟨show (0 : ℝ) < θ * t - 2 * Real.log h by linarith,
          show θ * t - 2 * Real.log h < t - 2 * Real.log h by linarith⟩) }
  have e1 : g'.time ⟨1, by omega⟩ = θ * t - 2 * Real.log h := by simp [g']
  have e2 : g'.time ⟨2, by omega⟩ = t - 2 * Real.log h := by simp [g']
  have p1 : physTime g' h 1 = θ * t := by
    have : gridTime g' 1 = g'.time ⟨1, by omega⟩ := by simp [gridTime]
    unfold physTime
    rw [this, e1]
    ring
  have p2 : physTime g' h 2 = t := by
    have : gridTime g' 2 = g'.time ⟨2, by omega⟩ := by simp [gridTime]
    unfold physTime
    rw [this, e2]
    ring
  have haux := hguard l 2 (fun _ => Unit) (fun _ => Measure.dirac ()) u h E T t g' 0 1 2 cell hs
    (Nat.zero_le _) one_lt_two le_rfl p1 p2 hut htT harea
  -- the two increments and their variances
  have htime : ∀ (k : ℕ) (hkn : k < n + 1), g.time ⟨k, hkn⟩ = physTime g h k - 2 * Real.log h := by
    intro k hkn
    have : gridTime g k = g.time ⟨k, hkn⟩ := by
      unfold gridTime
      simp only [min_eq_left (Nat.lt_succ_iff.1 hkn)]
    unfold physTime
    rw [this]
    ring
  obtain ⟨v, hv⟩ : ∃ v, v = remVar (1 / u) (g.time ⟨ka, by omega⟩) -
    remVar (1 / u) (g.time ⟨k₁, by omega⟩) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = remVar (1 / u) (g'.time ⟨1, by omega⟩) -
    remVar (1 / u) (g'.time ⟨2, by omega⟩) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    have h1 : g.time ⟨ka, by omega⟩ ≤ g.time ⟨k₁, by omega⟩ :=
      g.strictMono.monotone (Fin.mk_le_mk.2 hk)
    rw [hv, remVar, remVar, sub_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1)) hγ.le
  have hw0 : 0 < w := by
    rw [hw, e1, e2, remVar, remVar, sub_pos]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ
  have hvw : v ≤ w := by
    rw [hv, hw, e1, e2, htime ka (by omega), htime k₁ (by omega), hτ]
    unfold remVar
    refine sub_le_sub (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hγ.le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hγ.le)
    · linarith
    · linarith
  have hmeas : ∀ {m : ℕ} {Ω' : Fin (m + 1) → Type} [∀ k, MeasurableSpace (Ω' k)]
      (g₀ : GridNodes m) (i j : ℕ), Measurable fun ω : GridSpace (Site l) m Ω' =>
        fun y => gridX g₀ (1 / u) j ω y - gridX g₀ (1 / u) i ω y := by
    intro m Ω' _ g₀ i j
    have h1 := ordLists_native_meas (l := l) (Ωs := Ω') g₀ (1 / u) (n₀ := i) (k := j)
      (K := max i j) (le_max_left _ _) (le_max_right _ _)
    exact h1.mono (gridPast_le _) le_rfl
  have law := (gridX_increment (ι := Site l) P g hγ ⟨ka, by omega⟩ ⟨k₁, by omega⟩
    (Fin.mk_le_mk.2 hk)).2
  have law' := (gridX_increment (ι := Site l) (Ωs := fun _ : Fin 3 => Unit)
    (fun _ => Measure.dirac ()) g' hγ ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_le_mk.2 (by omega))).2
  rw [← hv] at law
  rw [← hw] at law'
  -- the bad set of the increment at the time `t`
  obtain ⟨B, hBd⟩ : ∃ B : Set (Site l → ℝ), B = {z | ∃ x,
      h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ) <
        |∑ y, if cell y = cell x then z y else 0|} := ⟨_, rfl⟩
  have hB : MeasurableSet B := by
    have e : B = ⋃ x, {z : Site l → ℝ |
        h ^ 2 * Real.exp (-(7 * θ * t / 16)) * (Nat.card {y // cell y = cell x} : ℝ) <
          |∑ y, if cell y = cell x then z y else 0|} := by
      rw [hBd]
      ext z
      simp
    rw [e]
    refine MeasurableSet.iUnion fun x => measurableSet_lt measurable_const ?_
    have : Measurable fun z : Site l → ℝ => ∑ y, if cell y = cell x then z y else 0 := by
      refine Finset.measurable_sum _ fun y _ => ?_
      split_ifs
      · exact measurable_pi_apply y
      · exact measurable_const
    exact this.norm
  have hauxB : (Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 w.toNNReal) B ≤
      ENNReal.ofReal (Real.exp (-(a * T))) := by
    rw [← law', Measure.map_apply (hmeas g' 1 2) hB]
    refine le_trans (le_of_eq (congrArg _ ?_)) haux
    ext ω
    simp only [hBd, Set.mem_preimage, Set.mem_ofPred_eq, nativeX, sub_sub_sub_cancel_right]
  -- the smaller variance
  obtain ⟨s, hsd⟩ : ∃ s, s = √(v / w) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsd ▸ Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by
    rw [hsd, Real.sqrt_le_one, div_le_one hw0]
    exact hvw
  have hsc : (Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 w.toNNReal).map
        (fun z y => s * z y) =
      Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 v.toNNReal := by
    refine (Measure.pi_map_pi (μ := fun _ : Site l => ProbabilityTheory.gaussianReal 0 w.toNNReal)
      (f := fun _ y => s * y) fun _ => by fun_prop).trans ?_
    refine congrArg Measure.pi (funext fun _ => ?_)
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    refine congrArg _ (NNReal.eq ?_)
    rw [Real.coe_toNNReal v hv0]
    change s ^ 2 * (w.toNNReal : ℝ) = v
    rw [Real.coe_toNNReal w hw0.le, hsd, Real.sq_sqrt (div_nonneg hv0 hw0.le),
      div_mul_cancel₀ _ hw0.ne']
  have hsub : {ω : GridSpace (Site l) n Ωs | ¬ ∀ x, |∑ y, if cell y = cell x then
          nativeX g (1 / u) n₀ k₁ ω y - nativeX g (1 / u) n₀ ka ω y else 0| ≤
        h ^ 2 * Real.exp (-(7 * θ * τ / 16)) * (Nat.card {y // cell y = cell x} : ℝ)} ⊆
      (fun ω y => gridX g (1 / u) k₁ ω y - gridX g (1 / u) ka ω y) ⁻¹' B := by
    intro ω hω
    obtain ⟨x, hx⟩ := not_forall.1 hω
    rw [hBd]
    refine ⟨x, lt_of_le_of_lt ?_ (lt_of_lt_of_eq (not_le.1 hx) ?_)⟩
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (sq_nonneg h)) (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_left hτt (show 0 ≤ 7 * θ by linarith [hθ.1])
      linarith
    · simp only [nativeX, sub_sub_sub_cancel_right]
  have hshrink : (fun (z : Site l → ℝ) y => s * z y) ⁻¹' B ⊆ B := by
    intro z hz
    rw [hBd] at hz ⊢
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, hx.trans_le ?_⟩
    have e : (∑ y, if cell y = cell x then s * z y else 0) =
        s * ∑ y, if cell y = cell x then z y else 0 := by
      rw [Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    rw [e, abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  calc _ ≤ gridMeasure P ((fun ω y => gridX g (1 / u) k₁ ω y - gridX g (1 / u) ka ω y) ⁻¹' B) :=
        measure_mono hsub
    _ = ((gridMeasure P).map fun ω y => gridX g (1 / u) k₁ ω y - gridX g (1 / u) ka ω y) B :=
        (Measure.map_apply (hmeas g ka k₁) hB).symm
    _ = ((Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 w.toNNReal).map
          fun z y => s * z y) B := by rw [law, hsc]
    _ = (Measure.pi fun _ : Site l => ProbabilityTheory.gaussianReal 0 w.toNNReal)
          ((fun (z : Site l → ℝ) y => s * z y) ⁻¹' B) :=
        Measure.map_apply (by fun_prop) hB
    _ ≤ _ := (measure_mono hshrink).trans hauxB

/-- The chart of side `chartNum` has a scaled side in `[6t, 8t]` for a mesh at most one, §43.4
[sub:joint-4]. -/
private theorem ordLists_side {u M t : ℝ} (ha0 : 0 < annH u M) (ha1 : annH u M ≤ 1) (ht : 1 ≤ t) :
    6 * t ≤ annH u M * chartNum u M t ∧ annH u M * chartNum u M t ≤ 8 * t := by
  have h0 : 0 ≤ 6 * t / annH u M := div_nonneg (by linarith) ha0.le
  have h1 := Nat.le_ceil (6 * t / annH u M)
  have h2 := Nat.ceil_lt_add_one h0
  have e : annH u M * (6 * t / annH u M) = 6 * t := mul_div_cancel₀ _ ha0.ne'
  have hN : (chartNum u M t : ℝ) = (⌈6 * t / annH u M⌉₊ : ℝ) + 1 := by
    rw [chartNum, Nat.cast_add, Nat.cast_one]
  rw [hN]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [e] at h3
    linarith
  · have h3 := mul_le_mul_of_nonneg_left h2.le ha0.le
    rw [mul_add, e, mul_one] at h3
    linarith

/-- **The native events of the ordinary levels**, §43.4 [sub:joint-4]: one decreasing family, known
at the levels, with the total failure `e^{−(A₀+5)T}`, on which the native event of every ordinary
level holds. The constant `c_*` is at most `c₀`, which is chosen after `A₀`; the distance to the
edge is at most the absolute `η₁`; and the exponent `AF` of the grid is not negative,
§43.1 [sub:joint-1]. -/
theorem native_levels : ∃ Cc η₁ : ℝ, 0 < Cc ∧ 0 < η₁ ∧ η₁ ≤ 1 / 2 ∧
    ∀ (A₀ θ cρ Cf : ℝ) (𝒟 : OrdData), 0 ≤ A₀ → 0 < θ → θ ≤ 1 / 1000 → 1 ≤ Cf →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cs J : ℝ, 0 < cs → cs ≤ c₀ → 1 ≤ J → (11 + 2 * J) * cs ≤ 1 / 2 →
    ∃ u₀ : ℝ, ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt]
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
      (κ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u → HostParams cs J η₁ H.u H.T H.M H.d l →
      0 ≤ AF → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → (∀ r, 1 ≤ r → r ≤ numOrd → 𝒟.At θ cρ Cf H l r) →
      ∃ (𝒩 : ℕ → Set (GridSpace (Site l) n Ωs)) (ka : ℕ → ℕ), Q.NatEvents H A₀ 𝒩 ∧
        Q.MidNodes H θ ka ∧ ∀ r, 1 ≤ r → r ≤ numOrd → ∀ ω ∈ 𝒩 r, Q.NatAt H 𝒟 θ Cc (ka r) r ω := by
  obtain ⟨d₀, C, κA, δ, cA, uA, hd₀, hC, hκA, hδ, hcA, hann⟩ := Annular.annular_event
  refine ⟨C, min d₀ (1 / 2), hC, lt_min hd₀ (by norm_num), min_le_right _ _, ?_⟩
  intro A₀ θ cρ Cf 𝒟 hA₀ hθ hθ1 hCf
  obtain ⟨εg, hεg, hcells⟩ := ordLists_cells θ (A₀ + 7) ⟨hθ, by linarith⟩
  refine ⟨min (cA / (2 * (A₀ + 18))) εg, lt_min (div_pos hcA (by linarith)) hεg, ?_⟩
  intro cs J hcs hcsc hJ hc
  obtain ⟨hcs1, hcsε⟩ := le_min_iff.1 hcsc
  obtain ⟨u₁, -, hscale⟩ := host_scale hJ hεg hcs hcsε hc
  obtain ⟨u₂, hu₂⟩ := scaleOrder_eventually 0 (show 0 < θ / 4 by positivity)
  -- the sizes of `u`
  have hN : (0 : ℝ) < numOrd := Nat.cast_pos.2 (by unfold numOrd; positivity)
  have hlogsize : ∀ᶠ u : ℝ in Filter.atTop,
      8 * (ordScale u numOrd + 1) * (1 + Real.log u) ≤ κA * u := by
    have hr : (0 : ℝ) < 4 / 1000000 := by norm_num
    have h1 := (tendsto_rpow_neg_atTop hr).add
      (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
    rw [add_zero] at h1
    filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < κA / 16 by positivity)),
      Filter.eventually_ge_atTop (1 : ℝ)] with u h2 h3
    have hu0 : 0 < u := by linarith
    have hlog : 0 ≤ Real.log u := Real.log_nonneg h3
    have e : u ^ (-(4 / 1000000) : ℝ) + Real.log u / u ^ (4 / 1000000 : ℝ) =
        u ^ (-(4 / 1000000) : ℝ) * (1 + Real.log u) := by
      rw [Real.rpow_neg hu0.le]
      ring
    rw [e] at h2
    have etop : ordScale u numOrd = u * u ^ (-(4 / 1000000) : ℝ) := by
      rw [ordLists_scale_top hu0, sub_eq_add_neg, Real.rpow_add hu0, Real.rpow_one]
    have h4 : 1 ≤ ordScale u numOrd := by
      rw [ordLists_scale_top hu0]
      exact Real.one_le_rpow h3 (by norm_num)
    have h5 : 8 * (ordScale u numOrd + 1) ≤ 16 * ordScale u numOrd := by linarith
    refine (mul_le_mul_of_nonneg_right h5 (by linarith)).trans ?_
    rw [etop]
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16 * u by positivity)
    linarith
  have hfirst : ∀ᶠ u : ℝ in Filter.atTop, insertTime u + 1 < θ * ordScale u 1 := by
    have h1 : (0 : ℝ) < 13 / 100000 - 3 * fineExp := by norm_num [fineExp]
    filter_upwards [(tendsto_rpow_atTop h1).eventually_gt_atTop (2 / θ),
      Filter.eventually_ge_atTop (1 : ℝ)] with u h2 h3
    have hu0 : 0 < u := by linarith
    have h4 : 1 ≤ insertTime u := by
      unfold insertTime
      exact Real.one_le_rpow h3 (by norm_num [fineExp])
    have e : ordScale u 1 = u ^ (13 / 100000 - 3 * fineExp) * insertTime u := by
      rw [ordLists_scale_one hu0, insertTime, ← Real.rpow_add hu0, sub_add_cancel]
    have h5 : 2 < θ * u ^ (13 / 100000 - 3 * fineExp) := by
      have := (div_lt_iff₀ hθ).1 h2
      linarith
    have h6 := mul_lt_mul_of_pos_right h5 (show 0 < insertTime u by linarith)
    rw [e]
    linarith
  have hexpsize : ∀ᶠ u : ℝ in Filter.atTop, (numOrd : ℝ) * Cf ≤ Real.exp (cA / 2 * u) :=
    (Real.tendsto_exp_atTop.comp
      (Filter.tendsto_id.const_mul_atTop (half_pos hcA))).eventually_ge_atTop _
  have hev : ∀ᶠ u : ℝ in Filter.atTop, u₁ ≤ u ∧ u₂ ≤ u ∧ uA ≤ u ∧ 2 ≤ u ∧
      ordScale u numOrd + 1 ≤ cs * u ∧
      8 * (ordScale u numOrd + 1) * (1 + Real.log u) ≤ κA * u ∧
      insertTime u + 1 < θ * ordScale u 1 ∧ (numOrd : ℝ) * Cf ≤ Real.exp (cA / 2 * u) ∧
      (numOrd : ℝ) / cs ≤ u ∧ 2 / cs ≤ u ∧ 8 ≤ ordScale u 1 := by
    filter_upwards [Filter.eventually_ge_atTop u₁, Filter.eventually_ge_atTop u₂,
      Filter.eventually_ge_atTop uA, Filter.eventually_ge_atTop (2 : ℝ), ordLists_top_le hcs,
      hlogsize, hfirst, hexpsize, Filter.eventually_ge_atTop ((numOrd : ℝ) / cs),
      Filter.eventually_ge_atTop (2 / cs), Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 13 / 100000 by norm_num)).eventually_ge_atTop 8]
      with u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by rwa [ordLists_scale_one (by linarith)]⟩
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨u₀, ?_⟩
  intro K H l kt n _ _ Ωs _ Q κ a ε' N0 AF D 𝒞 hu hH hAF hQ hAt
  obtain ⟨hU1, hU2, hUA, hu2, htop, hlogs, hins, hexps, hTN, hT2', hos8⟩ := hu₀ H.u hu
  -- the host
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hT : H.T = cs * H.u := hH.time
  have hTnum : (numOrd : ℝ) ≤ H.T := by
    have := (div_le_iff₀ hcs).1 hTN
    linarith
  have hT2 : 2 ≤ H.T := by
    have := (div_le_iff₀ hcs).1 hT2'
    linarith
  have hs := (hscale H l (min d₀ (1 / 2)) (min_le_right _ _) hU1 hH).1
  have hM1 := hH.mass_gt
  have hM0 : 0 < H.M := by linarith
  have hdd0 : H.d ≤ d₀ := hH.gap_le.trans (min_le_left _ _)
  have hdhalf : H.d ≤ 1 / 2 := hH.gap_le.trans (min_le_right _ _)
  have huM : H.u ≤ H.M := by
    have h1 := Real.log_le_sub_one_of_pos hM0
    have h2 := Real.pi_gt_three
    have h3 : Real.log H.M / (4 * Real.pi) ≤ H.M / 12 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : H.M * H.d ≤ H.M * (1 / 2) := mul_le_mul_of_nonneg_left hdhalf hM0.le
    have h5 := hH.size
    linarith
  have ha0 : 0 < annH H.u H.M := Real.sqrt_pos.2 (div_pos hu0 hM0)
  have ha1 : annH H.u H.M ≤ 1 := by
    unfold annH
    rw [Real.sqrt_le_one, div_le_one hM0]
    exact huM
  have hgrid : EdgeGrid H.u H.T H.M H.d H.h :=
    ⟨hM1.le, hH.gap_nonneg, hH.size, by rw [HostPar.h]⟩
  -- the grid and the nodes
  obtain ⟨Ng, x, hG⟩ := hQ.grid
  obtain ⟨hn0, hnd, hlast, hconst⟩ := hQ.nodes
  obtain ⟨-, ⟨-, hins1⟩, hR, htτ⟩ := hQ.times
  have hmono : Monotone Q.nd := by
    refine monotone_nat_of_le_succ fun m => ?_
    rcases le_or_gt m lastLevel with hm | hm
    · exact (hnd m hm).le
    · rw [hconst m hm, hconst (m + 1) (by omega)]
  have hle : ∀ m, Q.nd m ≤ n := fun m => by
    rcases le_or_gt m (lastLevel + 1) with hm | hm
    · exact (hmono hm).trans hlast.le
    · rw [hconst m (by omega)]
      exact hlast.le
  have hn₀ : ∀ m, Q.n₀ ≤ Q.nd m := fun m => hn0.le.trans (hmono (Nat.zero_le m))
  have hNL : numOrd ≤ lastLevel := Nat.le_add_right _ _
  have hmesh : ∀ k, physTime Q.g H.h (k + 1) - physTime Q.g H.h k ≤ 1 / 2 := fun k =>
    ordLists_mesh hu2 hAF hG.sizes k
  -- the times of the levels
  have hτ : ∀ r, 1 ≤ r → r ≤ numOrd → ordScale H.u r ≤ Q.τ r ∧ Q.τ r ≤ ordScale H.u r + 1 := by
    intro r _ hr
    have h := hR r
    rwa [levelScale, ite_eq_left hr] at h
  have hos : ∀ r, 1 ≤ r → 8 ≤ ordScale H.u r := fun r hr =>
    hos8.trans (ordLists_scale_mono hu1 hr)
  have htime : ∀ r, 1 ≤ r → r ≤ numOrd → physTime Q.g H.h (Q.nd (r + 1)) = Q.τ r :=
    fun r hr1 hr2 => htτ r hr1 (hr2.trans hNL)
  have htT : ∀ r, r ≤ numOrd → ordScale H.u r + 1 ≤ H.T := fun r hr => by
    have := ordLists_scale_mono hu1 hr
    linarith
  -- the nodes at the time `θτ_r`
  have hnode : ∀ r, ∃ k, 1 ≤ r → r ≤ numOrd → Q.nd r ≤ k ∧ k < Q.nd (r + 1) ∧
      θ * (ordScale H.u r + 1) ≤ physTime Q.g H.h k ∧
      physTime Q.g H.h k ≤ θ * (ordScale H.u r + 1) + 1 / 2 := by
    intro r
    by_cases hr : 1 ≤ r ∧ r ≤ numOrd
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
    obtain ⟨hr1, hr2⟩ := hr
    have h8 := hos r hr1
    have hθos : θ * (ordScale H.u r + 1) ≤ (ordScale H.u r + 1) / 1000 := by
      have := mul_le_mul_of_nonneg_right hθ1 (show 0 ≤ ordScale H.u r + 1 by linarith)
      linarith
    have hbefore : physTime Q.g H.h (Q.nd r) < θ * (ordScale H.u r + 1) := by
      rcases hr1.eq_or_lt with h1 | h1
      · subst h1
        have h2 : physTime Q.g H.h (Q.nd 1) ≤ insertTime H.u + 1 := hins1
        have h3 : θ * ordScale H.u 1 ≤ θ * (ordScale H.u 1 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ.le
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have hm2 : m ≤ numOrd := by omega
        rw [htime m hm1 hm2]
        have h2 := (hτ m hm1 hm2).2
        have h3 := (hu₂ H.u hU2).ord_step m hm1 hm2
        rw [pow_zero, one_mul, nextScale, ite_eq_left (show m < numOrd by omega)] at h3
        have h4 := hos m hm1
        have h5 : 0 < θ * ordScale H.u (m + 1) := mul_pos hθ (by linarith)
        have h6 : θ * ordScale H.u (m + 1) ≤ θ * (ordScale H.u (m + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hθ.le
        linarith
    have hafter : θ * (ordScale H.u r + 1) + 1 / 2 < physTime Q.g H.h (Q.nd (r + 1)) := by
      rw [htime r hr1 hr2]
      have := (hτ r hr1 hr2).1
      linarith
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ordLists_node Q.g hmesh hbefore hafter
    exact ⟨k, fun _ _ => ⟨hk1, hk2, hk3, hk4⟩⟩
  choose ka hka using hnode
  -- the two events of a level
  let Ec : ℕ → Set (GridSpace (Site l) n Ωs) := fun m =>
    {ω | ChartsGood (chartNum H.u H.M (Q.τ m)) C H.u H.M H.d (𝒟.net H l m)
      (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω)}
  let Ex : ℕ → Set (GridSpace (Site l) n Ωs) := fun m =>
    {ω | ∀ x, |∑ y, if 𝒟.cell H l m y = 𝒟.cell H l m x then
        nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω y -
          nativeX Q.g (1 / H.u) Q.n₀ (ka m) ω y else 0| ≤
      H.h ^ 2 * Real.exp (-(7 * θ * Q.τ m / 16)) *
        (Nat.card {y // 𝒟.cell H l m y = 𝒟.cell H l m x} : ℝ)}
  -- the chart event of a level fails rarely
  have hchart : ∀ m, 1 ≤ m → m ≤ numOrd → gridMeasure Q.P (Ec m)ᶜ ≤
      ENNReal.ofReal (Cf * Real.exp (12 * H.T) * Real.exp (-(cA * H.u))) := by
    intro m hm1 hm2
    have hτm := hτ m hm1 hm2
    have h8 := hos m hm1
    have hτ1 : 1 ≤ Q.τ m := by linarith
    have hτT : Q.τ m ≤ H.T := hτm.2.trans (htT m hm2)
    have hside := ordLists_side ha0 ha1 hτ1
    have hal : Real.exp (5 * H.T - 1) ≤ annH H.u H.M * l := by
      have h1 := (abs_le.1 hH.side).1
      have h2 : 0 < annH H.u H.M * l :=
        mul_pos ha0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l)))
      have h3 : 5 * H.T - 1 ≤ Real.log (annH H.u H.M * l) := by
        have h4 := min_le_right d₀ (1 / 2)
        unfold annH
        linarith
      exact (Real.exp_le_exp.2 h3).trans (Real.exp_log h2).le
    have h8T : 8 * H.T ≤ Real.exp (5 * H.T - 1) := by
      have h1 := Real.quadratic_le_exp_of_nonneg (x := 5 * H.T - 1) (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ 25 * H.T - 1 by linarith) (show 0 ≤ H.T - 1 by linarith)]
    have hNl : chartNum H.u H.M (Q.τ m) ≤ l := by
      have h1 : annH H.u H.M * chartNum H.u H.M (Q.τ m) ≤ annH H.u H.M * l := by
        linarith [hside.2]
      exact_mod_cast le_of_mul_le_mul_left h1 ha0
    have hlogu : 0 ≤ Real.log H.u := Real.log_nonneg hu1
    have hκ : annH H.u H.M * chartNum H.u H.M (Q.τ m) * (1 + Real.log H.u) ≤ κA * H.u := by
      have h1 : annH H.u H.M * chartNum H.u H.M (Q.τ m) ≤ 8 * (ordScale H.u numOrd + 1) := by
        have := ordLists_scale_mono hu1 hm2
        linarith [hside.2, hτm.2]
      exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans hlogs
    have hnet : ((𝒟.net H l m).card : ℝ) ≤ Cf * Real.exp (12 * H.T) := by
      have hhl : 1 ≤ H.h * l := by linarith [hs.base.side]
      have h1 := (hAt m hm1 hm2).fam.count (0 : Site l) (H.h * l) hhl
      have e : Nat.card {c // c ∈ 𝒟.net H l m ∧ H.h * torusDist (0 : Site l) c ≤ H.h * l} =
          (𝒟.net H l m).card := by
        have hall : ∀ c : Site l, H.h * torusDist (0 : Site l) c ≤ H.h * l := fun c =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast ordLists_dist_le (0 : Site l) c)
            hs.base.mesh.1.le
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun c => and_iff_left (hall c)),
          Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [e] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have h2 := pow_le_pow_left₀ (by linarith) hs.side.2 2
      have h3 : Real.exp (6 * H.T) ^ 2 = Real.exp (12 * H.T) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rwa [h3] at h2
    have hone : ∀ c ∈ 𝒟.net H l m, gridMeasure Q.P
        {ω | ¬ ∃ Y : Site (chartNum H.u H.M (Q.τ m)) → ℝ,
          Annular.AnnGood C (annH H.u H.M) H.u (H.d / annH H.u H.M ^ 2) Y fun y =>
            nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω (Annular.chartMap c y) /
              annH H.u H.M ^ 2} ≤ ENNReal.ofReal (Real.exp (-(cA * H.u))) := by
      intro c _
      obtain ⟨⟨hγ1, hγ2⟩, hlaw⟩ := native_chart_law hNl Q.P hu0 (show 1 ≤ H.T by linarith) hgrid
        Q.g (hn₀ (m + 1)) (hle (m + 1)) hG.start.2 (htime m hm1 hm2) ⟨hτ1, hτT⟩ c
      have hedge : H.u = edgeU H.M (4 - H.d) := by
        rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
        exact hH.size
      obtain ⟨G, hGc, hGm, hX⟩ := hann (chartNum H.u H.M (Q.τ m)) H.M H.d (annH H.u H.M) H.u
        (annGam (Q.τ m) H.T) hM1.le hH.gap_nonneg hdd0 hedge (by rw [annH]) hUA
        (by linarith [hside.1]) hγ1 hγ2 hκ
      have hΦ : Measurable fun (ω : GridSpace (Site l) n Ωs)
          (y : Site (chartNum H.u H.M (Q.τ m))) =>
          nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω (Annular.chartMap c y) /
            annH H.u H.M ^ 2 := by
        have h1 := (ordLists_native_meas (l := l) (Ωs := Ωs) Q.g (1 / H.u) (hn₀ (m + 1))
          le_rfl).mono (gridPast_le _) le_rfl
        exact Measurable.of_eval fun y => ((measurable_pi_apply _).comp h1).div_const _
      refine ordLists_chart (gridMeasure Q.P) ha0 hu0 (by linarith) hΦ hlaw hGc hGm fun X hXG => ?_
      obtain ⟨Y, -, hgood⟩ := hX X hXG
      have h0 := hgood 0 (by
        simp only [Pi.zero_apply]
        rw [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
        positivity)
      simp only [Pi.zero_apply, add_zero] at h0
      exact ⟨Y, h0⟩
    have hsub : (Ec m)ᶜ ⊆ ⋃ c ∈ 𝒟.net H l m,
        {ω | ¬ ∃ Y : Site (chartNum H.u H.M (Q.τ m)) → ℝ,
          Annular.AnnGood C (annH H.u H.M) H.u (H.d / annH H.u H.M ^ 2) Y fun y =>
            nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω (Annular.chartMap c y) /
              annH H.u H.M ^ 2} := by
      intro ω hω
      by_contra hcon
      refine hω fun c hc => ?_
      by_contra hY
      exact hcon (Set.mem_iUnion₂.2 ⟨c, hc, hY⟩)
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum hone).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hnet (Real.exp_pos _).le)
  -- the cell event of a level fails rarely
  have hcell : ∀ m, 1 ≤ m → m ≤ numOrd → gridMeasure Q.P (Ex m)ᶜ ≤
      ENNReal.ofReal (Real.exp (-((A₀ + 7) * H.T))) := by
    intro m hm1 hm2
    obtain ⟨-, hk2, hk3, -⟩ := hka m hm1 hm2
    refine hcells l n Ωs Q.P H.u H.h (4 - H.d) H.T (ordScale H.u m + 1) (Q.τ m) Q.g Q.n₀ (ka m)
      (Q.nd (m + 1)) (𝒟.cell H l m) hs hk2.le (hle _) hk3 (htime m hm1 hm2) (hτ m hm1 hm2).2
      ?_ (htT m hm2) (hAt m hm1 hm2).area
    have h1 := ordLists_scale_mono hu1 hm1
    rw [ordLists_scale_one hu0] at h1
    linarith
  -- the family of events
  let 𝒩 : ℕ → Set (GridSpace (Site l) n Ωs) := fun r =>
    ⋂ m ∈ Finset.Icc 1 (min r numOrd), Ec m ∩ Ex m
  have hmem : ∀ r, 1 ≤ r → r ≤ numOrd → ∀ ω ∈ 𝒩 r, ω ∈ Ec r ∩ Ex r := by
    intro r hr1 hr2 ω hω
    exact Set.mem_iInter₂.1 hω r (Finset.mem_Icc.2 ⟨hr1, le_min le_rfl hr2⟩)
  refine ⟨𝒩, ka, ⟨?_, ?_, ?_⟩, ?_, fun r hr1 hr2 ω hω => hmem r hr1 hr2 ω hω⟩
  · intro r
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
    refine Finset.measurableSet_biInter _ fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    obtain ⟨hmr, hmN⟩ := le_min_iff.1 hm2
    have hmK : Q.nd (m + 1) ≤ Q.nd (r + 1) := hmono (by omega)
    have h1 := ordLists_native_meas (l := l) (Ωs := Ωs) Q.g (1 / H.u)
      (n₀ := Q.n₀) (k := Q.nd (m + 1)) (K := Q.nd (r + 1)) (hn₀ _) hmK
    have h2 := ordLists_native_meas (l := l) (Ωs := Ωs) Q.g (1 / H.u)
      (n₀ := Q.n₀) (k := ka m) (K := Q.nd (r + 1)) (hn₀ _) ((hka m hm1 hmN).2.1.le.trans hmK)
    refine MeasurableSet.inter ?_ ?_
    · exact (chartsGood_closed hC hu0 hM0 (𝒟.net H l m)).measurableSet.preimage h1
    · have e : Ex m = ⋂ x, {ω | |∑ y, if 𝒟.cell H l m y = 𝒟.cell H l m x then
            nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω y -
              nativeX Q.g (1 / H.u) Q.n₀ (ka m) ω y else 0| ≤
          H.h ^ 2 * Real.exp (-(7 * θ * Q.τ m / 16)) *
            (Nat.card {y // 𝒟.cell H l m y = 𝒟.cell H l m x} : ℝ)} := by
        ext ω
        simp [Ex]
      rw [e]
      refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
      have h3 : Measurable fun ω : GridSpace (Site l) n Ωs =>
          ∑ y, if 𝒟.cell H l m y = 𝒟.cell H l m x then
            nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω y -
              nativeX Q.g (1 / H.u) Q.n₀ (ka m) ω y else 0 := by
        refine Finset.measurable_sum _ fun y _ => ?_
        split_ifs
        · exact ((measurable_pi_apply y).comp h1).sub ((measurable_pi_apply y).comp h2)
        · exact measurable_const
      exact h3.norm
  · intro r r' h ω hω
    refine Set.mem_iInter₂.2 fun m hm => Set.mem_iInter₂.1 hω m ?_
    exact Finset.Icc_subset_Icc_right (min_le_min_right _ h) hm
  · have hsub : (⋂ r, 𝒩 r)ᶜ ⊆ ⋃ m ∈ Finset.Icc 1 numOrd, ((Ec m)ᶜ ∪ (Ex m)ᶜ) := by
      intro ω hω
      by_contra hcon
      refine hω (Set.mem_iInter.2 fun r => Set.mem_iInter₂.2 fun m hm => ?_)
      have hm' : m ∈ Finset.Icc 1 numOrd := Finset.Icc_subset_Icc_right (min_le_right _ _) hm
      constructor
      · by_contra h
        exact hcon (Set.mem_iUnion₂.2 ⟨m, hm', Or.inl h⟩)
      · by_contra h
        exact hcon (Set.mem_iUnion₂.2 ⟨m, hm', Or.inr h⟩)
    obtain ⟨b, hb⟩ : ∃ b, b = Cf * Real.exp (12 * H.T) * Real.exp (-(cA * H.u)) +
        Real.exp (-((A₀ + 7) * H.T)) := ⟨_, rfl⟩
    have heach : ∀ m ∈ Finset.Icc 1 numOrd,
        gridMeasure Q.P ((Ec m)ᶜ ∪ (Ex m)ᶜ) ≤ ENNReal.ofReal b := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
      rw [hb, ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (Real.exp_pos _).le]
      exact (measure_union_le _ _).trans (add_le_add (hchart m hm1 hm2) (hcell m hm1 hm2))
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum heach).trans ?_))
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT0 : 0 < H.T := by linarith
    -- the charts
    have h1 : (numOrd : ℝ) * (Cf * Real.exp (12 * H.T) * Real.exp (-(cA * H.u))) ≤
        Real.exp (-((A₀ + 6) * H.T)) := by
      have h2 : (A₀ + 18) * H.T ≤ cA / 2 * H.u := by
        have h3 : cs * (2 * (A₀ + 18)) ≤ cA := (le_div_iff₀ (by linarith)).1 hcs1
        have h4 := mul_le_mul_of_nonneg_right h3 hu0.le
        rw [hT]
        linarith
      have e : (numOrd : ℝ) * (Cf * Real.exp (12 * H.T) * Real.exp (-(cA * H.u))) =
          (numOrd * Cf) * Real.exp (12 * H.T - cA * H.u) := by
        rw [sub_eq_add_neg (12 * H.T), Real.exp_add]
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_right hexps (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    -- the cells
    have h5 : (numOrd : ℝ) * Real.exp (-((A₀ + 7) * H.T)) ≤ Real.exp (-((A₀ + 6) * H.T)) := by
      have h6 : (numOrd : ℝ) ≤ Real.exp H.T := by
        linarith [Real.add_one_le_exp H.T]
      refine (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h7 : 2 * Real.exp (-((A₀ + 6) * H.T)) ≤ Real.exp (-((A₀ + 5) * H.T)) := by
      have h8 : (2 : ℝ) ≤ Real.exp H.T := by linarith [Real.add_one_le_exp H.T]
      refine (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [hb, mul_add]
    linarith
  · intro r hr1 hr2
    obtain ⟨hk1, hk2, hk3, hk4⟩ := hka r hr1 hr2
    have hτr := hτ r hr1 hr2
    have h1 : θ * Q.τ r ≤ θ * (ordScale H.u r + 1) := mul_le_mul_of_nonneg_left hτr.2 hθ.le
    have h2 : θ * ordScale H.u r ≤ θ * Q.τ r := mul_le_mul_of_nonneg_left hτr.1 hθ.le
    exact ⟨⟨hk1, hk2⟩, h1.trans hk3, by linarith⟩

end AndersonEdge
