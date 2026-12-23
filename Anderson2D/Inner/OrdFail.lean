module

public import Anderson2D.Inner.Eligible
public import Anderson2D.Inner.Host
public import Anderson2D.Inner.HostAdapter
public import Anderson2D.Inner.LowOrder
public import Anderson2D.Inner.OrdBuffer
public import Anderson2D.Inner.Run
public import Anderson2D.ListTests.OfFail
public import Anderson2D.ListTests.OrdJoint
public import Anderson2D.Trans.OrdFailJoint
public import Anderson2D.Trans.OrdFailMeas
public import Anderson2D.WarmEnd.ListRows

/-!
# The joint failure of tested components

Prescribed tested components all fail with the product of the single rates, §33.4.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Inner

/-! ### Powers of `D` and of `log M` -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem ordFail_dPow {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `D^{−x}` tends to zero. -/
private theorem ordFail_dPow_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℝ => dPow M (-x)) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < x / 10000 by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  rw [ordFail_dPow hM]
  congr 1
  ring

/-- `A log M ≤ M^a` eventually, for `a > 0`. -/
private theorem ordFail_log_le (A : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, A * Real.log M ≤ M ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).def (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hl : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hM
  have h2 : A * Real.log M ≤ (|A| + 1) * Real.log M :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hl
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ |A| + 1)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3

/-- `log M ≤ √T_*` and `1 ≤ T_*` eventually. -/
private theorem ordFail_time : ∀ᶠ M in atTop, Real.log M ≤ √(lastTime M) ∧ 1 ≤ lastTime M := by
  filter_upwards [ordFail_log_le 1 (a := 1 / 4) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with M hA h1
  have hM0 : 0 < M := by linarith
  rw [one_mul] at hA
  have hT : lastTime M = M ^ (1 - 1 / 10 ^ 8 : ℝ) := by
    unfold lastTime
    rw [ordFail_dPow hM0.le]
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0]
    norm_num
  have h2 : √M ≤ lastTime M := by
    rw [hT, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine ⟨hA.trans ?_, (Real.one_le_sqrt.2 h1).trans h2⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Real.sqrt_eq_rpow]
  norm_num

/-- The excess variance is at most `1/M` at the volumes of §33. -/
private theorem ordFail_excess : ∀ᶠ M in atTop, ∀ o : Obs,
    100 * lastTime M ≤ pVol (hostSide o M) → 0 ≤ excessVar o M ∧ excessVar o M ≤ M⁻¹ := by
  filter_upwards [excessVar_le_rpow 1 (b := 1) one_pos, ordFail_time, eventually_gt_atTop (1 : ℝ)]
    with M h1 hT hM o hp
  have hM0 : 0 < M := by linarith
  have h2 := h1 .transmission trivial
  rw [Real.rpow_neg_one] at h2
  cases o with
  | transmission => exact ⟨(Real.exp_pos _).le, h2⟩
  | spectral b E =>
    set L := hostSide (.spectral b E) M with hL
    have hL1 : 1 ≤ L := (hostSide_props (.spectral b E) hM0).1
    have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast hL1
      positivity
    have he : excessVar (.spectral b E) M = ((L : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) := by
      unfold excessVar hostVol
      push_cast
      rfl
    rw [he]
    refine ⟨Real.rpow_nonneg hL0.le _, ?_⟩
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_log (inv_pos.2 hM0), Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    unfold pVol at hp
    have h3 : √(lastTime M) ≤ lastTime M := by
      rw [Real.sqrt_le_left (by linarith [hT.2])]
      nlinarith [hT.2]
    linarith [hT.1, hT.2]

/-- The lengths of the lists increase with the level. -/
private theorem ordFail_listLen_mono {ε C₁ Rs M : ℝ} (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hRs : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) {i j : ℕ} (hij : i ≤ j) :
    listLen ε C₁ Rs M i ≤ listLen ε C₁ Rs M j := by
  unfold listLen listCount levelTime
  refine Nat.mul_le_mul_right _ (Nat.floor_mono ?_)
  have h := pow_le_pow_right₀ hRs (Nat.sub_le_sub_right hij 1)
  have h0 : 0 ≤ C₁ * Real.log M := mul_nonneg hC₁ hM
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h0) hε
  linarith

/-- The level times increase. -/
private theorem ordFail_level {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs) (hM : 0 ≤ Real.log M)
    {i j : ℕ} (hij : i ≤ j) : levelTime C₁ Rs M i ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hij 1))
    (mul_nonneg hC hM)

/-- Every level time is at least `C₁ log M`. -/
private theorem ordFail_level_ge {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) (j : ℕ) : C₁ * Real.log M ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact le_mul_of_one_le_right (mul_nonneg hC hM) (one_le_pow₀ hR)

/-! ### The last node before a time -/

/-- Between two nodes on the two sides of a time there is a node before it at distance at most the
mesh. -/
private theorem ordFail_node {n : ℕ} (g : GridNodes n) {δ s : ℝ} (hm : g.mesh ≤ δ)
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (ha : gridTime g a ≤ s) (hb : s < gridTime g b) :
    ∃ k, a ≤ k ∧ k < b ∧ gridTime g k ≤ s ∧ s ≤ gridTime g k + δ := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd ha (not_le.2 hb)
  | succ b hab ih =>
    rcases le_or_gt (gridTime g b) s with h | h
    · refine ⟨b, hab, Nat.lt_succ_self b, h, ?_⟩
      have h1 : gridTime g (b + 1) - gridTime g b ≤ g.mesh := by
        have h2 := le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
          (Set.finite_range _).bddAbove ⟨b, by omega⟩
        refine le_trans (le_of_eq ?_) h2
        unfold gridTime
        congr 2 <;> ext <;> simp <;> omega
      linarith
    · obtain ⟨k, h1, h2, h3⟩ := ih (by omega) h
      exact ⟨k, h1, h2.trans (Nat.lt_succ_self b), h3⟩

section Site

variable {L : ℕ} [NeZero L]

/-! ### The tests without a change -/

/-- The two inverse tests without a change: the entry cap implies them. -/
private theorem ordFail_empty {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    {ζ a b : ℝ} (hroot : IsPositiveRoot H 0 d.β d.ν) (hG : d.G = Host.green H d.β d.ν)
    (hcap : LogCapLe d ζ) (ha : ζ ≤ a) (hb : ζ ≤ b)
    (x : Site L) : InverseTests d 0 ∅ x (Real.exp a) (Real.exp (-b)) := by
  have hG' : d.G = (fieldPencil H 0 d.β d.ν)⁻¹ := hG
  have hgB : gB d 0 = d.G := by
    unfold gB
    rw [add_zero, hG', Matrix.nonsing_inv_nonsing_inv _ hroot.1]
  unfold InverseTests
  rw [hgB]
  constructor
  · intro w
    have h1 : ∀ a, ((projOn (insert x ∅) * d.G * projOn (insert x ∅)) *ᵥ w) a =
        if a = x then d.G x x * w x else 0 := by
      intro a
      simp only [projOn, mulVec, dotProduct, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [Finset.sum_eq_single x]
      · by_cases ha : a = x
        · subst ha
          simp
        · simp [ha]
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : ‖d.G x x‖ ≤ Real.exp a :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x x))).trans
        (Real.exp_le_exp.2 ha)
    calc ∑ a, ‖((projOn (insert x ∅) * d.G * projOn (insert x ∅)) *ᵥ w) a‖ ^ 2
        = ‖d.G x x * w x‖ ^ 2 := by
          rw [Finset.sum_eq_single x]
          · rw [h1, ite_eq_left rfl]
          · intro b _ hb
            rw [h1, ite_eq_right hb]
            simp
          · simp
      _ = ‖d.G x x‖ ^ 2 * ‖w x‖ ^ 2 := by rw [norm_mul, mul_pow]
      _ ≤ Real.exp a ^ 2 * ∑ a, ‖w a‖ ^ 2 := by
          gcongr
          exact Finset.single_le_sum (f := fun a => ‖w a‖ ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ x)
  · have h3 : d.G x x = d.ν x := by
      rw [hG']
      exact (hroot.2.1 x).symm
    rw [h3]
    have h1 : ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp ζ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    refine (Real.exp_le_exp.2 (neg_le_neg hb)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (hroot.2.2 x), ← one_div]
    linarith [norm_nonneg (d.ν x)]

/-- A field that vanishes is not close to a number of imaginary part one. -/
private theorem ordFail_emp {d : RespData L} {m : ℂ} {ρ : ℝ} (hν : d.ν = 0)
    (hm : m.im = 1) (hL : ρ * ellOf d ≤ L) : ¬ EmpErr d m ρ (1 / 4) := by
  intro he
  have h1 := he 0 0 L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h2 : sqrW (0 : ZMod L) 0 L = Finset.univ := by
    unfold sqrW
    exact Finset.filter_true_of_mem fun a _ => ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have h3 : (1 : ℝ) ≤ ‖m‖ ^ 2 := by
    have h4 := Complex.abs_im_le_norm m
    rw [hm, abs_one] at h4
    exact one_le_pow₀ h4
  have h5 : (L : ℝ) ^ 2 ≤ ∑ a ∈ sqrW (0 : ZMod L) 0 L, ‖d.ν a - m‖ ^ 2 := by
    rw [h2, hν]
    simp only [Pi.zero_apply, zero_sub, norm_neg, Finset.sum_const, nsmul_eq_mul]
    have h6 : ((Finset.univ : Finset (Site L)).card : ℝ) = (L : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [h6]
    exact le_mul_of_one_le_right (by positivity) h3
  have h7 := Real.le_sqrt_of_sq_le h5
  linarith

/-- A ball of the torus has at most `(2r + 1)²` sites. -/
private theorem ordFail_ball (z : Site L) (r : ℕ) :
    (Finset.univ.filter fun x : Site L => torusDist x z ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : (Finset.univ.filter fun x : Site L => torusDist x z ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun k => (z.1 + (k.1 : ZMod L), z.2 + (k.2 : ZMod L)) := by
    have key : ∀ a b : ZMod L, cyclicDist a b ≤ r →
        ∃ k : ℤ, k ∈ Finset.Icc (-(r : ℤ)) r ∧ b + (k : ZMod L) = a := by
      intro a b hab
      unfold cyclicDist at hab
      rcases min_le_iff.1 hab with h | h
      · refine ⟨((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
      · refine ⟨-((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    intro x hx
    have h2 : torusDist x z ≤ r := (Finset.mem_filter.1 hx).2
    unfold torusDist at h2
    obtain ⟨k, hk, hk'⟩ := key x.1 z.1 ((le_max_left _ _).trans h2)
    obtain ⟨m, hm, hm'⟩ := key x.2 z.2 ((le_max_right _ _).trans h2)
    exact Finset.mem_image.2 ⟨(k, m), Finset.mem_product.2 ⟨hk, hm⟩, Prod.ext hk' hm'⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-! ### The joint lemma on lists -/

/-- The projection of a list to the torus keeps the number of its sites. -/
private theorem ordFail_card_listSet {root : ℤ × ℤ} {nn h Hb : ℕ} {D : List (ℤ × ℤ)}
    (hD : IsListFrom root nn h Hb D) (hL : 2 * nn * (2 * h + 1) < L) :
    (listSet L D).card = D.length := by
  rw [listSet, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hD.nodup]
  intro a ha b hb hab
  exact hD.injOn_toSite hL (by simpa using ha) (by simpa using hb) hab

/-- The joint failure of §33.4 for an index set of components whose data are prescribed by the
history at the start `kτ` of the window: they have their properties on an event `Ev` of that
history, and the reference matrix is a function `Hp` of that history plus the increment. The rate is
`τ/10⁶` for each component. -/
theorem ordFail_lists (hO : ListOfFail) {τ α cY : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hα : 0 < α)
    (hα' : α ≤ τ / 10 ^ 5) (hcY : 0 < cY) :
    ∃ T₀ : ℝ, ∀ T K γ Y : ℝ, T₀ ≤ T → cY ≤ Y → 1 ≤ K → γ = 1 / K →
    K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ) →
    ∀ (L : ℕ) [NeZero L] (nn h Hb r : ℕ), (nn : ℝ) ≤ τ / 200 * T / 10 → τ * T / 2000 - 1 ≤ nn →
    2 ≤ Hb → 2 * Hb ≤ h → 40 * nn * h + 40 * h < L →
    (r : ℝ) ≤ (1 / 8000) / 72 * (nn * Hb : ℕ) →
    α * T + 2 + 1 / 8000 * τ / 12 * T * (nn * Hb : ℕ) ≤ K ^ 3 / 4 →
    Real.log (Fintype.card (Site L)) ≤ Real.exp T →
    ∀ (n : ℕ) (g : GridNodes n) (kτ kT : Fin (n + 1)), kτ < kT → g.time kτ ≤ τ * T →
    τ * T ≤ g.time kτ + 1 / 8 → g.time kT = T →
    ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (ι' : Type) [Fintype ι']
    (Ev : Set (GridSpace (Site L) n Ωs))
    (F A : ι' → GridSpace (Site L) n Ωs → Finset (Site L))
    (Δ : ι' → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (Href Hp : GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ)
    (d : GridSpace (Site L) n Ωs → RespData L) (V : GridSpace (Site L) n Ωs → Site L → ℝ)
    (Good : Set (GridSpace (Site L) n Ωs)),
    let Fail : ι' → Set (GridSpace (Site L) n Ωs) := fun i =>
      {ω | ¬ ∀ x, InverseTests (d ω) (Δ i ω) (F i ω) x (Real.exp (5 * τ * T))
        (Real.exp (-(2 * τ * T)))}
    MeasurableSet[gridPast kτ] Ev →
    (∀ i s, MeasurableSet[gridPast kτ] {ω | F i ω = s}) →
    (∀ i s, MeasurableSet[gridPast kτ] {ω | A i ω = s}) →
    (∀ i, Measurable[gridPast kτ] (Δ i)) →
    (∀ i, ∀ ω ∈ Ev, (F i ω).Nonempty) → (∀ i, ∀ ω ∈ Ev, F i ω ⊆ A i ω) →
    (∀ i, ∀ ω ∈ Ev, ((A i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ)) →
    (∀ i, ∀ ω ∈ Ev, RealSym (Δ i ω)) →
    (∀ i, ∀ ω ∈ Ev, ∀ x y, x ∉ F i ω ∨ y ∉ F i ω → Δ i ω x y = 0) →
    (∀ i, ∀ ω ∈ Ev, (Δ i ω).rank ≤ r) →
    (∀ i, ∀ ω ∈ Ev, OpNormLe (Δ i ω) (Real.exp (α * T) ^ (1 / 10 : ℝ))) →
    (∀ ω ∈ Ev, ∀ i j, i ≠ j → ∀ x ∈ A i ω, ∀ y ∈ A j ω,
      Real.exp (10 * T) / 2 ≤ (torusDist x y : ℝ)) →
    (∀ i, ∀ ω ∈ Ev, ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), toSite L root ∈ F i ω →
      IsListFrom root nn h Hb D → listSet L D ⊆ A i ω) →
    Measurable[gridPast kτ] Hp → MeasurableSet Good → Good ⊆ Ev →
    (∀ i, MeasurableSet (Fail i)) →
    (∀ ω ∈ Good, Href ω = Hp ω + diagonal (fun x => (jointXinc g γ 1 kτ kT ω x : ℂ))) →
    (∀ ω ∈ Good, JointGood' (d ω) (Href ω) (Real.exp (α * T)) T ∧
      (d ω).β = K⁻¹ * Real.exp (-T) ∧
      ∀ i, BufferOK (d ω) (Href ω) (Δ i ω) (F i ω) (A i ω) Y (V ω) nn h
          (20 * nn * h + 20 * h) 0 ∧
        ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)), toSite L root ∈ F i ω → IsListFrom root nn h Hb D →
          ListSpace (d ω) D (τ / 200 * T / 2)) →
    JointFailureBound (gridMeasure P) (gridPast kτ) (Good ∩ ⋂ i, Fail i)
      (Real.exp (-(τ / 10 ^ 6 * T * (nn * Hb : ℕ) * Fintype.card ι'))) := by
  obtain ⟨T₁, hO7⟩ := hO τ α cY hτ hτ' hα hα' hcY
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈24 * (3 * τ + 7) / ((1 / 8000 : ℝ) * τ)⌉₊ := ⟨_, rfl⟩
  refine ⟨max T₁ (max (max (30 / τ) (2 / α)) (2000 * (k₀ + 1) / τ)), ?_⟩
  intro T K γ Y hT hY hK hγ hKZ L _ nn h Hb r hn hn' hHb hh hL hr hcut hlog n g kτ kT hτk hgτ hgτ'
    hgT Ωs _ P _ ι' _ Ev F A Δ Href Hp d V Good Fail hEv hFm hAm hΔm hF hFA hAc hΔ hΔF hΔr hΔn hsep
    hbuf hHp hGood hGE hFail hH1 hG
  simp only [max_le_iff] at hT
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT2.1
  have hL' : 2 * nn * (2 * h + 1) < L := by
    have h1 : nn ≤ nn * h := Nat.le_mul_of_pos_right _ (by omega)
    calc 2 * nn * (2 * h + 1) = 4 * (nn * h) + 2 * nn := by ring
      _ ≤ 40 * (nn * h) + 40 * h := by omega
      _ = 40 * nn * h + 40 * h := by ring
      _ < L := hL
  have hkk : k₀ ≤ nn * Hb := by
    have h1 : (k₀ : ℝ) + 1 ≤ τ * T / 2000 := by
      rw [div_le_iff₀ hτ] at hT3
      linarith
    have h2 : (k₀ : ℝ) ≤ nn := by linarith
    have h3 : k₀ ≤ nn := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hrate : τ / 10 ^ 6 * T * (nn * Hb : ℕ) + 1 ≤ 1 / 8000 * τ / 12 * T * (nn * Hb : ℕ) := by
    have h1 : 24 * (3 * τ + 7) / ((1 / 8000 : ℝ) * τ) ≤ (nn * Hb : ℕ) :=
      (Nat.le_ceil _).trans (by rw [← hk₀]; exact_mod_cast hkk)
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : 1344000 ≤ τ * (nn * Hb : ℕ) := by linarith
    have h3 : 1 ≤ T := by
      have h4 := (div_le_iff₀ hτ).1 hT2.1
      by_contra hc
      have h5 : T * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right (not_le.1 hc).le hτ.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 hT0.le
    have h5 : τ / 10 ^ 6 * T * (nn * Hb : ℕ) = T * (τ * (nn * Hb : ℕ)) / 10 ^ 6 := by ring
    have h6 : 1 / 8000 * τ / 12 * T * (nn * Hb : ℕ) = T * (τ * (nn * Hb : ℕ)) / 96000 := by ring
    rw [h5, h6]
    linarith
  have hFc : ∀ i, ∀ ω ∈ Ev, ((F i ω).card : ℝ) ≤ Real.exp (α * T) ^ (1 / 10 : ℝ) := fun i ω hω =>
    (Nat.cast_le.2 (Finset.card_le_card (hFA i ω hω))).trans (hAc i ω hω)
  refine Trans.ord_joint_block (τ := τ) (d₁ := 1 / 8000) (ε := τ / 200) (α := α) (T := T) (K := K)
    (γ := γ) (k := nn * Hb) (r := r) hτ hτ' (by norm_num) (by norm_num) (by positivity) le_rfl hα
    hα' (max_le hT2.1 hT2.2) (by rw [← hk₀]; exact hkk) hr g hK hγ hKZ kτ kT hτk hgτ hgτ' hgT hcut
    hrate P Ev hEv F A Δ (fun i ω => listPairs L nn h Hb (F i ω)) hFm hAm ?_ hΔm hF hFA hFc hAc hΔ
    hΔF hΔr hΔn hsep ?_ Href Hp hHp d Good hGood hGE Fail hFail hH1
    (fun ω hω => ⟨(hG ω hω).1, (hG ω hω).2.1⟩) ?_ ?_ hlog
  · -- the pairs are measurable in the past
    intro i s
    have : {ω | listPairs L nn h Hb (F i ω) = s} =
        ⋃ s' ∈ {s' : Finset (Site L) | listPairs L nn h Hb s' = s}, {ω | F i ω = s'} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s' _ => hFm i s'
  · intro i ω hω p hp
    simp only [listPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨root, D, h1, h2, h3, h4, -⟩ := hp
    exact ⟨h4, by rw [h3]; exact hbuf i ω hω root D h1 h2⟩
  · -- the protected spaces on the subsets
    intro ω hω i p hp
    simp only [listPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨root, D, h1, h2, h3, h4, h5⟩ := hp
    obtain ⟨W, w1, w2, w3⟩ := ((hG ω hω).2.2 i).2 root D h1 h2
    have hgood := (hG ω hω).1
    refine ⟨W ⊓ coordSp p.2, fun v hv => hv.2, ?_, fun v hv => ?_⟩
    · have c1 := coord_inter w1 (h3 ▸ h4)
      rw [ordFail_card_listSet h2 hL'] at c1
      have c2 : (Module.finrank ℝ W : ℝ) + p.2.card ≤
          Module.finrank ℝ (W ⊓ coordSp p.2 : Submodule ℝ (Site L → ℝ)) + D.length := by
        exact_mod_cast c1
      have c3 : (D.length : ℝ) ≤ 6 * p.2.card := by exact_mod_cast h5
      have c4 : ((nn * Hb : ℕ) : ℝ) ≤ 45 * D.length := by exact_mod_cast h2.length_ge
      linarith
    · refine (w3 v hv.1).trans (le_of_eq ?_)
      rw [Rq, l2sq]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hy : 0 ≤ (d ω).β * (d ω).y x := by
        rw [(hG ω hω).2.1]
        exact mul_nonneg (by positivity) (hgood.2.1.2.2 x).le
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hy, hgood.2.2.1]
      rfl
  · -- every failure gives a pair
    intro i ω hω
    obtain ⟨hω1, hω2⟩ := hω
    have hωE := hGE hω1
    obtain ⟨g1, g2, g4⟩ := hG ω hω1
    obtain ⟨b, x, χ, hJ, root, D, h1, h2, h3⟩ := hO7 T K Y hT1 hY L (Href ω) (Δ i ω) (d ω) (F i ω)
      (A i ω) (V ω) nn h Hb g1 g2 hK hKZ hlog (hΔ i ω hωE) (hΔF i ω hωE) (hΔn i ω hωE)
      (hF i ω hωE) (hFA i ω hωE) (hFc i ω hωE) (hAc i ω hωE) hn hn' hHb hh hL (g4 i).1 hω2
    refine ⟨b, x, χ, hJ, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ → Bool, q = fun z => decide (Real.exp (-(τ / 200 * T)) ≤
      ‖jointWitnessVec (gB (d ω) (Δ i ω)) (F i ω) χ (toSite L z)‖) := ⟨_, rfl⟩
    rw [← hq] at h3
    refine ⟨(listSet L D, listSet L (D.filter q)), ?_, ?_⟩
    · simp only [listPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨root, D, h1, h2, rfl, ?_, ?_⟩
      · refine Finset.image_subset_image fun z hz => ?_
        rw [List.mem_toFinset] at hz ⊢
        exact List.mem_of_mem_filter hz
      · have : (listSet L (D.filter q)).card = D.countP q := by
          rw [listSet, Finset.card_image_of_injOn,
            List.toFinset_card_of_nodup (h2.nodup.filter q), List.countP_eq_length_filter]
          intro a ha b hb hab
          have ha' : a ∈ D := List.mem_of_mem_filter (by simpa using ha : a ∈ D.filter q)
          have hb' : b ∈ D := List.mem_of_mem_filter (by simpa using hb : b ∈ D.filter q)
          exact h2.injOn_toSite hL' ha' hb' hab
        rw [this]; exact h3
    · intro z hz
      simp only [listSet, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hz
      obtain ⟨w, ⟨-, hw⟩, rfl⟩ := hz
      rw [hq] at hw
      exact of_decide_eq_true hw

end Site

/-! ### Measurable families of finite sets -/

section Meas

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

/-- The inverse tests at every site are a measurable event of a measurable family of states and
changes, on a fixed support. -/
private theorem ordFail_inv_meas {d : Ω → RespData L} {Δ : Ω → Matrix (Site L) (Site L) ℂ}
    (hG : Measurable fun ω => (d ω).G) (hΔ : Measurable Δ) (S : Finset (Site L)) (a b : ℝ) :
    MeasurableSet {ω | ∀ y, InverseTests (d ω) (Δ ω) S y a b} := by
  have hB : Measurable fun ω => gB (d ω) (Δ ω) := by
    unfold gB
    refine PathWarm.tsEvent_inv_meas (Measurable.of_eval_matrix _ fun i j => ?_)
    simp only [Matrix.add_apply]
    exact (PathWarm.tsEvent_inv_meas hG).eval_matrix.add hΔ.eval_matrix
  have hop : ∀ (M : Ω → Matrix (Site L) (Site L) ℂ), (∀ i j, Measurable fun ω => M ω i j) →
      ∀ t, MeasurableSet {ω | OpNormLe (M ω) t} := by
    intro M hM t
    have hC : IsClosed {N : Site L → Site L → ℂ | OpNormLe (Matrix.of N) t} := by
      have e : {N : Site L → Site L → ℂ | OpNormLe (Matrix.of N) t} =
          ⋂ x : Site L → ℂ, {N | ∑ a, ‖∑ b, N a b * x b‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
        ext N
        simp [OpNormLe, mulVec, dotProduct]
      rw [e]
      exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
    have hM' : Measurable fun ω => (fun i j => M ω i j) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => hM i j
    exact hM' hC.measurableSet
  have e : {ω | ∀ y, InverseTests (d ω) (Δ ω) S y a b} =
      ⋂ y, ({ω | OpNormLe (projOn (insert y S) * gB (d ω) (Δ ω) * projOn (insert y S)) a} ∩
        {ω | b ≤ (gB (d ω) (Δ ω) y y).im}) := by
    ext ω
    simp [InverseTests]
  rw [e]
  refine MeasurableSet.iInter fun y => (hop _ (fun i j => ?_) a).inter ?_
  · simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun k' _ =>
      hB.eval_matrix.const_mul _).mul_const _
  · exact measurableSet_le measurable_const (Complex.measurable_im.comp hB.eval_matrix)

omit [NeZero L] in
/-- The conjunction of two measurable events. -/
private theorem ordFail_and_meas {p q : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | p ω ∧ q ω} := by
  rw [Set.ofPred_and]
  exact hp.inter hq

omit [NeZero L] in
/-- An event that depends on a measurable parameter with finitely many values is measurable when it
is so for every fixed value. -/
private theorem ordFail_param_meas {β : Type*} [Countable β] {O : Ω → β}
    (hO : ∀ s, MeasurableSet {ω | O ω = s}) {p : β → Ω → Prop}
    (hp : ∀ s, MeasurableSet {ω | p s ω}) : MeasurableSet {ω | p (O ω) ω} := by
  have e : {ω | p (O ω) ω} = ⋃ s, ({ω | O ω = s} ∩ {ω | p s ω}) := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun s => (hO s).inter (hp s)

/-- A family of finite sets is measurable when the membership of each point is. -/
private theorem ordFail_finset_meas {α : Type*} [Finite α] {O : Ω → Finset α}
    (hO : ∀ x, MeasurableSet {ω | x ∈ O ω}) (s : Finset α) : MeasurableSet {ω | O ω = s} := by
  have e : {ω | O ω = s} = ⋂ x, {ω | x ∈ O ω ↔ x ∈ s} := by
    ext ω
    simp [Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  by_cases h : x ∈ s
  · simpa [h] using hO x
  · have e : {ω | x ∈ O ω ↔ x ∈ s} = {ω | x ∈ O ω}ᶜ := by
      ext ω
      simp [h]
    rw [e]
    exact (hO x).compl

/-- The survivors of the static selection are a measurable function of the costs. -/
private theorem ordFail_static_meas {α : Type*} [Fintype α] (G : ℕ → SimpleGraph α) (θ : ℕ → ℝ)
    {B : Ω → α → ℝ} (hB : ∀ x, Measurable fun ω => B ω x) (j : ℕ) (s : Finset α) :
    MeasurableSet {ω | staticSel G (B ω) θ j = s} := by
  classical
  induction j generalizing s with
  | zero =>
    refine ordFail_finset_meas (fun x => ?_) s
    simp only [staticSel, Finset.mem_filter, Finset.mem_univ, true_and]
    exact measurableSet_lt measurable_const (hB x)
  | succ j ih =>
    refine ordFail_finset_meas (fun x => ?_) s
    simp only [staticSel, Finset.mem_filter]
    refine ordFail_param_meas ih (p := fun X ω =>
      x ∈ X ∧ θ (j + 1) < compWeight (G (j + 1)) X (B ω) x)
      fun X => ordFail_and_meas (MeasurableSet.const _) (measurableSet_lt measurable_const ?_)
    exact Finset.measurable_sum _ fun y _ => hB y

end Meas

section Graph

variable {α : Type*} [Fintype α]

/-- With fixed edges, thresholds and number of levels, the light components of a measurable set and
the next outstanding set are measurable functions of the costs. -/
private theorem ordFail_graph_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → GraphData α}
    (hB : ∀ x, Measurable fun ω => (D ω).B x)
    (hD : ∀ ω ω', (D ω).Gs = (D ω').Gs ∧ (D ω).Ga = (D ω').Ga ∧ (D ω).U = (D ω').U ∧
      (D ω).δ = (D ω').δ ∧ (D ω).J = (D ω').J)
    {O : Ω → Finset α} (hO : ∀ s, MeasurableSet {ω | O ω = s}) (j : ℕ) :
    (∀ P, MeasurableSet {ω | P ∈ comps ((D ω).act j) (O ω) ∧ (D ω).Light j P}) ∧
      ∀ pass : Ω → Finset α → Prop, (∀ P, MeasurableSet {ω | pass ω P}) →
        ∀ x, MeasurableSet {ω | x ∈ O ω ∧ (¬ (D ω).Light j (compOf ((D ω).act j) (O ω) x) ∨
          ¬ pass ω (compOf ((D ω).act j) (O ω) x))} := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨fun P => by rw [Set.eq_empty_of_isEmpty {ω | _}]; exact MeasurableSet.empty,
      fun _ _ x => by rw [Set.eq_empty_of_isEmpty {ω | _}]; exact MeasurableSet.empty⟩
  -- the marked set
  have hm : ∀ s, MeasurableSet {ω | (D ω).marked = s} := by
    intro s
    have e : ∀ ω, (D ω).marked =
        staticSel (D ω₀).Gs (D ω).B (fun j => (D ω₀).δ * (D ω₀).U j) (D ω₀).J := by
      intro ω
      obtain ⟨h1, -, h3, h4, h5⟩ := hD ω ω₀
      rw [GraphData.marked, h1, h3, h4, h5]
    simp only [e]
    exact ordFail_static_meas _ _ hB _ s
  -- the actual graph as a function of the marked set
  obtain ⟨f, hf⟩ : ∃ f : Finset α → SimpleGraph α, ∀ ω, (D ω).act j = f (D ω).marked := by
    refine ⟨fun m => (D ω₀).Ga j ⊔ SimpleGraph.fromRel fun x y =>
      ((D ω₀).Gs j).Adj x y ∧ x ∈ m ∧ y ∈ m, fun ω => ?_⟩
    obtain ⟨h1, h2, -⟩ := hD ω ω₀
    ext x y
    simp only [GraphData.act, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, h1, h2]
    refine or_congr Iff.rfl ⟨fun h => ⟨h.1.ne, Or.inl h⟩, fun h => h.2.elim id fun h => ?_⟩
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  have hL : ∀ P, MeasurableSet {ω | (D ω).Light j P} := by
    intro P
    have e : {ω | (D ω).Light j P} = {ω | j ≤ (D ω₀).J → ∀ x ∈ P, x ∉ (D ω).marked} ∩
        {ω | ∑ x ∈ P, (D ω).B x ≤ (D ω₀).U j} := by
      ext ω
      obtain ⟨-, -, h3, -, h5⟩ := hD ω ω₀
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      unfold GraphData.Light GraphData.wt
      rw [h3, h5]
    rw [e]
    exact (ordFail_param_meas hm (p := fun m _ => j ≤ (D ω₀).J → ∀ x ∈ P, x ∉ m)
      fun _ => MeasurableSet.const _).inter
        (measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const)
  constructor
  · intro P
    refine ordFail_and_meas ?_ (hL P)
    simp only [hf]
    exact ordFail_param_meas hm (p := fun m ω => P ∈ comps (f m) (O ω)) fun m =>
      ordFail_param_meas hO (p := fun X _ => P ∈ comps (f m) X) fun _ => MeasurableSet.const _
  · intro pass hp x
    simp only [hf]
    refine ordFail_param_meas hm (p := fun m ω => x ∈ O ω ∧
      (¬ (D ω).Light j (compOf (f m) (O ω) x) ∨
      ¬ pass ω (compOf (f m) (O ω) x))) fun m => ordFail_param_meas hO (p := fun X ω => x ∈ X ∧
        (¬ (D ω).Light j (compOf (f m) X x) ∨ ¬ pass ω (compOf (f m) X x))) fun X => ?_
    refine ordFail_and_meas (MeasurableSet.const _) ?_
    rw [Set.ofPred_or]
    exact (hL _).compl.union (hp _).compl

end Graph

/-! ### The tested components of an evolution -/

section Host

variable {lo : LowPar} {pr : CenPar} {e M : ℝ} {h : CenHost}

/-- The support of a set of supertiles is a function of the warm history. -/
private theorem ordFail_supp_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂))
    (s : Finset (Site h.L)) : MeasurableSet[gridPast (h.R.ret 0)] {ω | (h.rs ω).supp P = s} := by
  classical
  have hw := ok.warmData.1
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine ordFail_finset_meas (fun x => ?_) s
  have e1 : {ω : h.Ω | x ∈ (h.rs ω).supp P} = ⋃ A ∈ P, {ω | x ∈ (h.rs ω).cells A} := by
    ext ω
    simp [Resid.supp]
  rw [e1]
  exact Finset.measurableSet_biUnion _ fun A _ =>
    ordFail_param_meas (hw A).2.2.2 (p := fun s _ => x ∈ s) fun _ => MeasurableSet.const _

/-- The change of a set of supertiles is a function of the warm history. -/
private theorem ordFail_Δ_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂)) :
    Measurable[gridPast (h.R.ret 0)] fun ω => (h.rs ω).Δ P := by
  have hw := ok.warmData.1
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Resid.Δ, Matrix.sum_apply, Matrix.add_apply, rdiag, diagonal_apply]
  refine Finset.measurable_sum _ fun A _ => (hw A).2.1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp (hw A).2.2.1)
  · exact measurable_const

/-- The tests of a set of supertiles at the return `j` are an event of the history there. -/
private theorem ordFail_tests_meas (ok : h.OK lo pr e M) (θ : ℝ) (j : ℕ)
    (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret j)] {ω | Tests h.R h.rs θ ω j P} := by
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hmono := ok.coh.1.monotone
  have h0 : h.R.ret 0 ≤ h.R.ret j := hmono (Nat.zero_le j)
  have hG := Trans.ord_datG_meas h.R ok.coh _ _ _ _ _ _ hH (hmono (Nat.sub_le j 1))
  have hs := fun s => gridPast_mono h0 _ (ordFail_supp_meas ok P s)
  have hΔ := (ordFail_Δ_meas ok P).mono (gridPast_mono h0) le_rfl
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
  exact ordFail_param_meas hs (p := fun s ω => ∀ x, InverseTests (h.R.datAt ω (j - 1) (h.R.ret j))
    ((h.rs ω).Δ P) s x (Real.exp (5 * θ * tN h.R j)) (Real.exp (-(2 * θ * tN h.R j))))
    fun s => ordFail_inv_meas hG hΔ s _ _

/-- The outstanding set after level `i` is a function of the history at the return `i`. -/
private theorem ordFail_out_meas (ok : h.OK lo pr e M) (i : ℕ) (s : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret i)] {ω | h.out pr M ω i = s} := by
  classical
  have hw := ok.warmData.1
  induction i generalizing s with
  | zero =>
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
    refine ordFail_finset_meas (fun x => ?_) s
    have e1 : {ω : h.Ω | x ∈ h.out pr M ω 0} = {ω | 0 < (h.rs ω).B x} := by
      ext ω
      exact GraphData.graphs_mem_out_zero _ _
    rw [e1]
    exact measurableSet_lt measurable_const (hw x).1
  | succ i ih =>
    have h01 : h.R.ret i ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.le_succ i)
    have h00 : h.R.ret 0 ≤ h.R.ret (i + 1) := ok.coh.1.monotone (Nat.zero_le _)
    have hB := fun x => (hw x).1.mono (gridPast_mono h00) le_rfl
    have hO := fun s => gridPast_mono h01 _ (ih s)
    have hT := fun P => ordFail_tests_meas ok pr.τ (i + 1) P
    let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (i + 1))
    refine ordFail_finset_meas (fun x => ?_) s
    have e1 : {ω : h.Ω | x ∈ h.out pr M ω (i + 1)} = {ω | x ∈ h.out pr M ω i ∧
        (¬ (h.gd pr M ω).Light (i + 1)
            (compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) x) ∨
          ¬ Tests h.R h.rs pr.τ ω (i + 1)
            (compOf ((h.gd pr M ω).act (i + 1)) (h.out pr M ω i) x))} := by
      ext ω
      exact GraphData.graphs_mem_out_succ _ _ _
    rw [e1]
    exact (ordFail_graph_meas (D := fun ω => h.gd pr M ω) hB
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hO (i + 1)).2
      (fun ω P => Tests h.R h.rs pr.τ ω (i + 1) P) hT x

/-- Being tested at the level `j` is an event of the history at the return `j − 1`. -/
private theorem ordFail_elig_meas (ok : h.OK lo pr e M) (j : ℕ) (P : Finset (TileIndex h.N₁ h.N₂)) :
    MeasurableSet[gridPast (h.R.ret (j - 1))]
      {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P} := by
  have hw := ok.warmData.1
  have h00 : h.R.ret 0 ≤ h.R.ret (j - 1) := ok.coh.1.monotone (Nat.zero_le _)
  have hB := fun x => (hw x).1.mono (gridPast_mono h00) le_rfl
  have hO := ordFail_out_meas (pr := pr) (M := M) ok (j - 1)
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret (j - 1))
  exact (ordFail_graph_meas (D := fun ω => h.gd pr M ω) hB
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hO j).1 P

/-- The `M²` neighbourhood of the residual cells is a function of the warm history. -/
private theorem ordFail_nb_meas (ok : h.OK lo pr e M) (P : Finset (TileIndex h.N₁ h.N₂))
    (s : Finset (Site h.L)) : MeasurableSet[gridPast (h.R.ret 0)] {ω | h.nb M ω P = s} := by
  classical
  have hs := ordFail_supp_meas ok P
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret 0)
  exact ordFail_param_meas hs (p := fun t _ => (Finset.univ.filter fun x : Site h.L =>
    ∃ z ∈ t, (torusDist x z : ℝ) ≤ M ^ 2) = s) fun _ => MeasurableSet.const _

/-! ### The native potential after an earlier node -/

/-- The native potential at a node `k` is a function of the history there. -/
private theorem ordFail_v_meas (ok : h.OK lo pr e M) {k : ℕ} (hk : h.R.ret 0 ≤ k) :
    Measurable[gridPast k] fun ω => h.v ω k := by
  have h0 := ok.warmData.2.1.mono (gridPast_mono hk) le_rfl
  have h1 := PathWarm.tsEvent_gridX_measurable (l := h.L) (Ωs := h.Ωs) (h.R.leg 0).g (h.R.leg 0).γ
    (le_refl k)
  have h2 := PathWarm.tsEvent_gridX_measurable (l := h.L) (Ωs := h.Ωs) (h.R.leg 0).g (h.R.leg 0).γ
    hk
  let _ : MeasurableSpace h.Ω := gridPast k
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp h0).add ((((measurable_pi_apply x).comp h1).sub
    ((measurable_pi_apply x).comp h2)).div_const _)

/-- The protected lists and the native displacement at the return `j` are an event of the history
there. -/
private theorem ordFail_good_meas (ok : h.OK lo pr e M) (j : ℕ) :
    MeasurableSet[gridPast (h.R.ret j)] {ω | h.OrdGood pr M j ω} := by
  classical
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hle : h.R.ret (j - 1) ≤ h.R.ret j := ok.coh.1.monotone (Nat.sub_le j 1)
  have h0 : h.R.ret 0 ≤ h.R.ret j := ok.coh.1.monotone (Nat.zero_le j)
  have hG := Trans.ord_datG_meas h.R ok.coh _ _ _ _ _ _ hH hle
  have hν := uniform_datAt_meas h.R ok.coh _ _ _ _ _ _ hH hle
  have hT := fun P => gridPast_mono hle _ (ordFail_elig_meas (pr := pr) (M := M) ok j P)
  have hS := fun P s => gridPast_mono h0 _ (ordFail_supp_meas ok P s)
  have hv0 := ok.warmData.2.1.mono (gridPast_mono h0) le_rfl
  have hv : ∀ k, h.R.ret 0 ≤ k → k ≤ h.R.ret j →
      Measurable[gridPast (h.R.ret j)] fun ω => h.v ω k := fun k h1 h2 =>
    (ordFail_v_meas ok h1).mono (gridPast_mono h2) le_rfl
  let _ : MeasurableSpace h.Ω := gridPast (h.R.ret j)
  have hB : Measurable fun ω => Rmat (h.R.datAt ω (j - 1) (h.R.ret j)) *
      (h.R.datAt ω (j - 1) (h.R.ret j)).G := by
    refine Measurable.of_eval_matrix _ fun x z => ?_
    simp only [Rmat, diagonal_mul]
    refine Measurable.mul ?_ hG.eval_matrix
    refine Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ?_)
    exact (Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)).const_mul
      (remVar (h.R.leg (j - 1)).γ ((h.R.leg (j - 1)).t (h.R.ret j - h.R.ret (j - 1))))
  have imp : ∀ {p q : h.Ω → Prop}, MeasurableSet {ω | p ω} → MeasurableSet {ω | q ω} →
      MeasurableSet {ω | p ω → q ω} := fun hp hq => by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact hp.compl.union hq
  have hL : ∀ (D : List (ℤ × ℤ)) (lam : ℝ),
      MeasurableSet {ω | ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D lam} := by
    intro D lam
    have h1 := Trans.ord_pathSpace_meas hB (fun i : Fin D.length => toSite h.L (D.get i))
      ((1 - 1 / 100) * (D.length : ℝ)) lam
    have h2 : Finset.univ.image (fun i : Fin D.length => toSite h.L (D.get i)) = listSet h.L D := by
      ext z
      simp only [listSet, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, List.get_mem D i, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, rfl⟩ := List.get_of_mem hw
        exact ⟨i, rfl⟩
    unfold Trans.PathSpace at h1
    rw [h2] at h1
    exact h1
  unfold CenHost.OrdGood
  refine ordFail_and_meas ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun P => ?_
    have h1 : MeasurableSet {ω | ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
        toSite h.L root ∈ (h.rs ω).supp P →
        IsListFrom root (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M) (listBlock M) D →
        ListSpace (h.R.datAt ω (j - 1) (h.R.ret j)) D (pr.τ / 200 * tN h.R j / 2)} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun root => MeasurableSet.iInter fun D => ?_
      have h2 := imp (ordFail_param_meas (hS P) (p := fun s _ => toSite h.L root ∈ s)
        fun _ => MeasurableSet.const _) (imp (MeasurableSet.const (IsListFrom root
          (listCount (pr.τ / 200) pr.C₁ pr.Rs M j) (h.step M) (listBlock M) D))
          (hL D (pr.τ / 200 * tN h.R j / 2)))
      simpa only [Set.ofPred_forall] using h2
    have h3 := imp (hT P) h1
    simpa only [Set.ofPred_forall] using h3
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun h1 => MeasurableSet.iInter
      fun h2 => MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp (((measurable_pi_apply x).comp (hv k h1 h2)).sub
      ((measurable_pi_apply x).comp hv0))

/-- The matrix of the native potential at the node `k` less the outstanding residuals after level
`i`. -/
def ordFail_prev (h : CenHost) (pr : CenPar) (M : ℝ) (i k : ℕ) (ω : h.Ω) :
    Matrix (Site h.L) (Site h.L) ℂ :=
  ctNative h.Y h.u (h.v ω k) - (h.rs ω).Δ (h.out pr M ω i)

/-- It is a function of the history at `k ≥ ret i`. -/
private theorem ordFail_prev_meas (ok : h.OK lo pr e M) {i k : ℕ} (hk : h.R.ret i ≤ k) :
    Measurable[gridPast k] (ordFail_prev h pr M i k) := by
  classical
  have h0 : h.R.ret 0 ≤ k := (ok.coh.1.monotone (Nat.zero_le i)).trans hk
  have hv := ordFail_v_meas ok h0
  have hΔ := fun P => (ordFail_Δ_meas ok P).mono (gridPast_mono h0) le_rfl
  have hO := fun s => gridPast_mono hk _ (ordFail_out_meas (pr := pr) (M := M) ok i s)
  let _ : MeasurableSpace h.Ω := gridPast k
  have h1 : Measurable fun ω => (h.rs ω).Δ (h.out pr M ω i) := by
    intro t ht
    exact ordFail_param_meas hO (p := fun s ω => (h.rs ω).Δ s ∈ t) fun s => hΔ s ht
  refine Measurable.of_eval_matrix _ fun x z => ?_
  refine Measurable.sub ?_ h1.eval_matrix
  have h2 : Measurable fun ω : h.Ω => if x = z then h.v ω k x else 0 := by
    split_ifs
    · exact (measurable_pi_apply x).comp hv
    · exact measurable_const
  have h3 : ∀ ω : h.Ω, ctNative h.Y h.u (h.v ω k) x z = (h.Y : ℂ) *
      ((((((hopping h.L).map Complex.re) x z + if x = z then h.v ω k x else 0 : ℝ)) : ℂ) -
        ((h.u : ℂ) • (1 : Matrix (Site h.L) (Site h.L) ℂ)) x z) := fun ω => by
    simp only [ctNative, Sampling.torusHam, Matrix.smul_apply (h.Y : ℂ), Matrix.sub_apply,
      Matrix.add_apply, Matrix.map_apply, diagonal_apply, smul_eq_mul]
  simp only [h3]
  exact (Measurable.sub_const (Complex.measurable_ofReal.comp (h2.const_add _)) _).const_mul _

/-- At the return `i + 1` the reference matrix is `ordFail_prev` at an earlier node `k` plus the
diagonal of the free increment from `k`. -/
private theorem ordFail_ref_inc (hY : h.Y ≠ 0) {ω : h.Ω} {i k kT : ℕ}
    (hnat : ctNative h.Y h.u (h.v ω kT) = h.Href ω i kT + (h.rs ω).Δ (h.out pr M ω i)) :
    h.Href ω i kT = ordFail_prev h pr M i k ω + diagonal
      (fun x => (jointXinc (h.R.leg 0).g (h.R.leg 0).γ 1 k kT ω x : ℂ)) := by
  have h1 : ctNative h.Y h.u (h.v ω kT) = ctNative h.Y h.u (h.v ω k) + diagonal
      (fun x => (jointXinc (h.R.leg 0).g (h.R.leg 0).γ 1 k kT ω x : ℂ)) := by
    have hY' : (h.Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
    ext x z
    simp only [ctNative, Sampling.torusHam, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, diagonal_apply, smul_eq_mul, jointXinc, CenHost.v]
    split_ifs
    · push_cast
      field_simp
      ring
    · simp
  rw [ordFail_prev, eq_sub_of_add_eq hnat.symm, h1]
  abel

/-- No draw is truncated: an event. -/
private theorem ordFail_untr_meas (h : CenHost) : MeasurableSet h.Untr := by
  have e1 : h.Untr = ⋂ k ∈ Finset.range h.n, ⋂ x : Site h.L,
      {ω | |drawAt ω k x| ≤ (h.R.leg 0).x} := by
    ext ω
    simp [CenHost.Untr]
  rw [e1]
  refine Finset.measurableSet_biInter _ fun k hk => MeasurableSet.iInter fun x => ?_
  have hk' : k < h.n := Finset.mem_range.1 hk
  have h1 : Measurable fun ω : h.Ω => drawAt ω k x := by
    simp only [drawAt, dite_eq_left hk']
    exact (measurable_pi_apply x).comp ((measurable_pi_apply (⟨k, hk'⟩ : Fin h.n)).comp
      (measurable_fst.comp measurable_snd))
  exact measurableSet_le (continuous_abs.measurable.comp h1) measurable_const

end Host

/-! ### The scalar rows -/

/-- The rows of the joint lemma at an ordinary level, for the threshold `T₀` of the extraction of
the lists. -/
structure OrdFail_Row (lo : LowPar) (T₀ : ℝ) (pr : CenPar) (M : ℝ) : Prop where
  /-- The exponent of the tests is positive. -/
  hτ : 0 < pr.τ
  /-- The exponent of the tests is small. -/
  hτ' : pr.τ ≤ 1 / 40000
  /-- The rate of the entries is positive. -/
  hα : 0 < pr.α
  /-- The rate of the entries is small against the exponent of the tests. -/
  hα' : pr.α ≤ pr.τ / 10 ^ 5
  /-- The range of the reference is below `e^{T/8}`. -/
  hC₁ : 4000 * (lo.D₂ + 1) ≤ pr.C₁
  /-- The start is before `τT_1`. -/
  h61 : 61 ≤ pr.C₁ * pr.τ
  /-- The polynomial sizes are below `e^{αT/10}`. -/
  hα10 : 10 * (lo.D₂ + 8) ≤ pr.C₁ * pr.α
  /-- The first level is beyond the threshold. -/
  hT₀ : T₀ ≤ pr.C₁
  /-- The ratio of the level times. -/
  hRs : 2 ≤ pr.Rs
  /-- A return is before the window of the next one. -/
  hRsτ : 1 ≤ pr.Rs * pr.τ
  /-- The volume coefficient. -/
  hcv : pr.cv ≤ 1
  /-- The exponent of the mesh. -/
  hAF : 0 ≤ pr.AF
  /-- `M` is large. -/
  h32 : 32 ≤ M
  /-- `log M` is at least one. -/
  hlog : 1 ≤ Real.log M
  /-- A power of `M` is large. -/
  hM4 : 8 ≤ M ^ (1 / 4 : ℝ)
  /-- The logarithm of `M` against a power. -/
  hCq : (lo.Cq + 1) * Real.log M ≤ M ^ (1 / 4 : ℝ)
  /-- The logarithm of `M` against the last time. -/
  hlogT : Real.log M ≤ lastTime M
  /-- The last time is at most `M`. -/
  hTM : lastTime M ≤ M
  /-- There are at least two ordinary levels. -/
  hJ : 2 ≤ pr.J M
  /-- The ordinary times are below the last time. -/
  hTJ : levelTime pr.C₁ pr.Rs M (pr.J M) ≤ lastTime M
  /-- The lists have at most `M` sites. -/
  hkM : ∀ j ≤ pr.J M, (listLen (pr.τ / 200) pr.C₁ pr.Rs M j : ℝ) ≤ M
  /-- The block, the step and the diameter of the lists. -/
  hlen : ∀ η, 0 ≤ η → η ≤ M⁻¹ → ∀ j, 1 ≤ j → j ≤ pr.J M →
    2 ≤ listBlock M ∧ 2 * listBlock M ≤ stepM M η ∧
      ((20 * listCount (pr.τ / 200) pr.C₁ pr.Rs M j * stepM M η + 20 * stepM M η : ℕ) : ℝ) ≤ M ^ 2
  /-- The excess variance. -/
  hexc : ∀ o : Obs, 100 * lastTime M ≤ pVol (hostSide o M) → 0 ≤ excessVar o M ∧
    excessVar o M ≤ M⁻¹
  /-- The change of a tested component. -/
  hcomp : ∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → ∀ (L : ℕ) [NeZero L] (N₁ N₂ : ℕ)
    (tile : Site L → TileIndex N₁ N₂) (Cs : Finset (TileIndex N₁ N₂)) (r : Resid L N₁ N₂),
    ResidOK lo.D₂ M K tile Cs r → ∀ P : Finset (TileIndex N₁ N₂), (∀ x ∈ P, x ∉ Cs) →
    ∀ j, 1 ≤ j → j ≤ pr.J M → ∑ A ∈ P, r.B A ≤ cenU (pr.τ / 200) pr.C₁ pr.Rs M j →
      OrdComp (r.Δ P) (r.supp P) ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M j⌋₊ (M ^ (lo.D₂ + 2))
  /-- The rank against the length of the lists. -/
  hrank : ∀ K p : ℝ, CenRange (lo.Cq + 1) M K p → ∀ j, 1 ≤ j → j ≤ pr.J M →
    cenRank (pr.τ / 200) pr.C₁ pr.Rs M j ≤ 1 / 576000 * listLen (pr.τ / 200) pr.C₁ pr.Rs M j

/-- The rows hold in the order of the constants. -/
theorem ordFail_row_order (lo : LowPar) (hlo : lo.OK) (T₀ : ℝ → ℝ → ℝ) :
    InOrder fun pr _ M => OrdFail_Row lo (T₀ pr.τ pr.α) pr M := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩ := hlo
  unfold InOrder
  refine Eventually.of_forall fun k => Eventually.of_forall fun H₁ => ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 40000)] with τ ⟨hτ, hτ'⟩
  have hα0 : (0 : ℝ) < τ / 10 ^ 5 := by positivity
  filter_upwards [Ioc_mem_nhdsGT hα0] with α ⟨hα, hα'⟩
  refine Eventually.of_forall fun H₂ => Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (61 / τ), eventually_ge_atTop (10 * (lo.D₂ + 8) / α),
    eventually_ge_atTop (T₀ τ α), eventually_ge_atTop (4000 * (lo.D₂ + 1))] with C₁ h1 h2 h3 h4
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (1 / τ), eventually_ge_atTop (2 : ℝ)] with Rs h5 h6
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ => Eventually.of_forall
    fun H₃ e _ => ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with cv hcv
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with AF h7
  refine Eventually.of_forall fun N0 => ?_
  have hε : 0 < τ / 200 := by positivity
  have hC : 1 < C₁ := by linarith
  have hR : 1 < Rs := by linarith
  filter_upwards [cen_lists hε hC hR one_pos, nat_len hε (by linarith : 0 < C₁) hR,
    ordFail_excess, ordFail_time,
    inner_eligible hε hC hR (by linarith : 1 ≤ lo.Cq + 1) one_pos (by linarith : 1 ≤ lo.D₂),
    cen_schedule_eventually hε (by linarith : 0 < C₁) hR,
    (ordFail_dPow_tendsto (by norm_num : (0 : ℝ) < 1 / 100000)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 576000),
    (ordFail_dPow_tendsto (by norm_num : (0 : ℝ) < 1 / 100000)).eventually_le_const
      (show (0 : ℝ) < 1 / (τ / 200 * Rs / 10) by positivity),
    (ordFail_dPow_tendsto (by norm_num : (0 : ℝ) < 126 / 100000)).eventually_le_const
      (show (0 : ℝ) < 1 / Rs by positivity),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 8,
    ordFail_log_le (lo.Cq + 1) (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_ge_atTop (32 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with M m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < lastTime M := by linarith [m4.2]
  obtain ⟨s1, -, -, -, s5, -, s7, -⟩ := m6
  have hTM : lastTime M ≤ M := by
    unfold lastTime
    refine mul_le_of_le_one_right hM0.le ?_
    rw [ordFail_dPow hM0.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hsq : √(lastTime M) ≤ lastTime M := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [m4.2]
  refine ⟨hτ, hτ', hα, hα', h4, (div_le_iff₀ hτ).1 h1, (div_le_iff₀ hα).1 h2, h3, h6,
    (div_le_iff₀ hτ).1 h5, hcv.2, h7, m12, m13, m10, m11, m4.1.trans hsq, hTM, s1, ?_, ?_, ?_, m3,
    fun K p hK L _ N₁ N₂ tile Cs r hr P hP j hj hjJ hU =>
      ((m5 K p hK).1 L N₁ N₂ tile Cs r hr).2 P hP j hj hjJ hU, ?_⟩
  · have h8 : Rs * dPow M (-(126 / 100000)) ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith)).1 m9
    exact ((div_lt_iff₀ hT0).1 (s5.trans_le h8)).le.trans (one_mul _).le
  · intro j hj
    have h8 : (listLen (τ / 200) C₁ Rs M j : ℝ) ≤ listLen (τ / 200) C₁ Rs M (cenJ C₁ Rs M) := by
      exact_mod_cast ordFail_listLen_mono hε.le (by linarith) hR.le (by linarith) hj
    refine h8.trans (s7.trans ?_)
    have h9 := (le_div_iff₀ (by positivity)).1 m8
    calc τ / 200 * Rs / 10 * M * dPow M (-(1 / 100000))
        = dPow M (-(1 / 100000)) * (τ / 200 * Rs / 10) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right h9 hM0.le
      _ = M := one_mul M
  · intro η h8 h9 j hj hjJ
    obtain ⟨-, a1, a2, -⟩ := m1 η h8 h9 _ (Or.inl ⟨j, hj, hjJ, rfl⟩)
    exact ⟨a1, a2, m2 η h8 h9 j hjJ⟩
  · intro K p hK j hj hjJ
    exact ((m5 K p hK).2.1 j hj hjJ).1.trans (mul_le_mul_of_nonneg_right m7 (Nat.cast_nonneg _))

/-! ### One evolution -/

section Block

variable {lo : LowPar} {T₀ : ℝ} {pr : CenPar} {e M : ℝ} {h : CenHost}

/-- `K = 𝔪/Y` lies between `M^{3/4}` and `M^{5/4}`. -/
private theorem ordFail_K (ok : h.OK lo pr e M) (hr : OrdFail_Row lo T₀ pr M) (hCq : 1 ≤ lo.Cq) :
    M ^ (3 / 4 : ℝ) ≤ h.K M ∧ h.K M ≤ M ^ (5 / 4 : ℝ) := by
  obtain ⟨hlog, h1, h2, -, -⟩ := ok.range.1
  have hM0 : 0 < M := by linarith [hr.h32]
  have hl0 : 0 < Real.log M := by linarith
  have h3 : M ≤ (lo.Cq + 1) * h.K M * Real.log M := (div_le_iff₀ hl0).1 h1
  refine ⟨?_, h2.trans ?_⟩
  · have h4 : M ^ (3 / 4 : ℝ) * ((lo.Cq + 1) * Real.log M) ≤
        h.K M * ((lo.Cq + 1) * Real.log M) := by
      have h5 := mul_le_mul_of_nonneg_left hr.hCq (Real.rpow_nonneg hM0.le (3 / 4))
      rw [← Real.rpow_add hM0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at h5
      linarith
    exact le_of_mul_le_mul_right h4 (mul_pos (by linarith) hl0)
  · have h4 : lo.Cq + 1 ≤ M ^ (1 / 4 : ℝ) :=
      (le_mul_of_one_le_right (by linarith) hlog).trans hr.hCq
    have h5 : M / Real.log M ≤ M := div_le_self hM0.le hlog
    refine (mul_le_mul h4 h5 (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hM0, Real.rpow_one]

/-- `C₁ log M ≤ T_j ≤ T_*`. -/
private theorem ordFail_time_bd (ok : h.OK lo pr e M) (hr : OrdFail_Row lo T₀ pr M)
    (hD₂ : 0 ≤ lo.D₂) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) :
    pr.C₁ * Real.log M ≤ tN h.R m ∧ tN h.R m ≤ lastTime M := by
  have hC : 0 ≤ pr.C₁ := by linarith [hr.hC₁]
  have hR : 1 ≤ pr.Rs := by linarith [hr.hRs]
  have hl : 0 ≤ Real.log M := by linarith [hr.hlog]
  rw [ok.nodes.1 m hm hmJ]
  exact ⟨ordFail_level_ge hC hR hl _, (ordFail_level hC hR hl hmJ).trans hr.hTJ⟩

/-- Supertiles that are not joined at level `m` have sites at distance more than `e^{10T_m}`. -/
private theorem ordFail_far (ok : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M)
    (hC₁ : 2 ≤ pr.C₁) (ω : h.Ω) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ pr.J M)
    {A B : TileIndex h.N₁ h.N₂} (hAB : A ≠ B)
    (hn : ¬ ((h.gd pr M ω).act m).Adj A B) {x z : Site h.L} (hx : h.tile x = A)
    (hz : h.tile z = B) : Real.exp (10 * tN h.R m) < torusDist x z := by
  have hM0 : 0 < M := by linarith
  have hG : ¬ (h.Ga m).Adj A B := fun hc => hn (Or.inl hc)
  rcases hm.lt_or_eq' with hm2 | rfl
  · exact lt_of_not_ge fun hc => hG ((ok.edges m hm2 A B).2.2 ⟨hAB, x, z, hx, hz, hc⟩)
  · have h5 : 6 ≤ indexDist A B := by
      by_contra hc
      exact hG ((ok.first A B).2.2 ⟨hAB, by omega⟩)
    have h6 := (ok.tiles A B x z hx hz).1
    have hσ : M ^ (30 * pr.C₁) ≤ M ^ (30 * pr.C₁) * Real.log M ^ 2 :=
      le_mul_of_one_le_right (Real.rpow_nonneg hM0.le _) (one_le_pow₀ hlog)
    have hσ0 : 0 < M ^ (30 * pr.C₁) := Real.rpow_pos_of_pos hM0 _
    have h7 : (5 : ℝ) ≤ (indexDist A B : ℝ) - 1 := by
      have : (6 : ℝ) ≤ indexDist A B := by exact_mod_cast h5
      linarith
    have h8 : Real.exp (10 * tN h.R 1) = M ^ (10 * pr.C₁) := by
      rw [ok.nodes.1 1 le_rfl hmJ, Real.rpow_def_of_pos hM0]
      congr 1
      simp [levelTime]
      ring
    have h9 : M ^ (10 * pr.C₁) ≤ M ^ (30 * pr.C₁) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h10 := mul_le_mul_of_nonneg_right h7 (hσ0.le.trans hσ)
    rw [h8]
    linarith

/-- Two different tested components of one level are separated. -/
private theorem ordFail_sep (ok : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M)
    (hC₁ : 2 ≤ pr.C₁) {ω : h.Ω} {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ pr.J M)
    {P Q : Finset (TileIndex h.N₁ h.N₂)} (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) m P)
    (hQ : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) m Q)
    (hPQ : P ≠ Q) : Separated ((h.rs ω).supp P) ((h.rs ω).supp Q) (tN h.R m) := by
  intro x hx z hz
  have hres := ok.resid ω
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.1 hz
  have hP1 := hP.1
  have hQ1 := hQ.1
  have hAB : A ≠ B := by
    rintro rfl
    exact hPQ ((graphs_eq_compOf hP1 hA).symm.trans (graphs_eq_compOf hQ1 hB))
  refine ordFail_far ok hlog hM hC₁ ω hm hmJ hAB
    (fun hadj => hPQ ?_) ((hres A).2.2.1 x hxA) ((hres B).2.2.1 z hzB)
  rw [← graphs_eq_compOf hP1 hA, ← graphs_eq_compOf hQ1 hB,
    graphs_compOf_adj (graphs_subset hP1 hA) (graphs_subset hQ1 hB) hadj]

/-- The change of a tested component is an ordinary component of rank at most `r_j`. -/
private theorem ordFail_comp (ok : h.OK lo pr e M) (hr : OrdFail_Row lo T₀ pr M) {ω : h.Ω} {m : ℕ}
    (hm : 1 ≤ m) (hmJ : m ≤ pr.J M) {P : Finset (TileIndex h.N₁ h.N₂)}
    (hP : (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) m P) :
    OrdComp ((h.rs ω).Δ P) ((h.rs ω).supp P) ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M m⌋₊
      (M ^ (lo.D₂ + 2)) :=
  hr.hcomp _ _ ok.range.1 h.L h.N₁ h.N₂ h.tile _ (h.rs ω) (ok.resid ω) P (hP.2.1 hmJ) m hm hmJ
    hP.2.2

/-- The `M²` neighbourhood of the residual cells has at most `(2M² + 1)²` sites per cell. -/
private theorem ordFail_nb_card (M : ℝ) (ω : h.Ω) (S : Finset (TileIndex h.N₁ h.N₂)) :
    ((h.nb M ω S).card : ℝ) ≤ ((h.rs ω).supp S).card * (2 * M ^ 2 + 1) ^ 2 := by
  classical
  have h1 : h.nb M ω S ⊆ ((h.rs ω).supp S).biUnion fun z =>
      Finset.univ.filter fun x : Site h.L => torusDist x z ≤ ⌊M ^ 2⌋₊ := by
    intro x hx
    unfold CenHost.nb at hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor hd⟩⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ordFail_ball z ⌊M ^ 2⌋₊)
  have h3 : ((h.nb M ω S).card : ℝ) ≤
      ((h.rs ω).supp S).card * (2 * (⌊M ^ 2⌋₊ : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  refine h3.trans ?_
  have h4 : (⌊M ^ 2⌋₊ : ℝ) ≤ M ^ 2 := Nat.floor_le (by positivity)
  gcongr

/-- A site belongs to the neighbourhood of a component iff it is near a residual cell. -/
private theorem ordFail_mem_nb {ω : h.Ω} {S : Finset (TileIndex h.N₁ h.N₂)} {x : Site h.L} :
    x ∈ h.nb M ω S ↔ ∃ z ∈ (h.rs ω).supp S, (torusDist x z : ℝ) ≤ M ^ 2 := by
  classical
  unfold CenHost.nb
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- The incoming trace at an ordinary return on the common event: the positive root of the
reference matrix there, with entries at most `e^{αT}`. -/
private theorem ordFail_state (ok : h.OK lo pr e M) (hr : OrdFail_Row lo T₀ pr M) (hlo : lo.OK)
    {ω : h.Ω} {i : ℕ} (hiJ : i + 1 ≤ pr.J M) {q ρ₀ κm : ℝ} (hρ₁ : ρ₀ ≤ 1)
    (hRet : RetGood h.R ω h.cg (tN h.R) pr.α q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms ρ₀ κm
      (i + 1)) :
    (h.R.datAt ω i (h.R.ret (i + 1))).β = (h.K M)⁻¹ * Real.exp (-tN h.R (i + 1)) ∧
      LogCapLe (h.R.datAt ω i (h.R.ret (i + 1))) (pr.α * tN h.R (i + 1)) ∧
      JointGood' (h.R.datAt ω i (h.R.ret (i + 1))) (h.Href ω i (h.R.ret (i + 1)))
        (Real.exp (pr.α * tN h.R (i + 1))) (tN h.R (i + 1)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩ := hlo
  obtain ⟨hK34, hKM⟩ := ordFail_K ok hr hCq
  obtain ⟨hTge, hTle⟩ := ordFail_time_bd ok hr (by linarith) (Nat.succ_pos i) hiJ
  have hM1 : (1 : ℝ) ≤ M := by linarith [hr.h32]
  have hM0 : 0 < M := by linarith
  have hlog := hr.hlog
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK : 0 < h.K M := by linarith
  have hY : 0 < h.Y := (mul_pos hcq (by linarith)).trans_le ok.range.2.1
  have hcap : LogCapLe (h.R.datAt ω i (h.R.ret (i + 1))) (pr.α * tN h.R (i + 1)) := hRet.1.1
  have hgood : EmpErr (h.R.datAt ω i (h.R.ret (i + 1))) h.ms ρ₀ (1 / 4) := hRet.1.2.2.1
  have hd : h.R.datAt ω i (h.R.ret (i + 1)) = stateData' ((h.R.leg i).H0 ω) 0 (1 / h.K M)
      (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) := by
    have h1 := (uniform_datAt_ret h.R ok.coh i ω).1
    rwa [ok.scale.1, ok.scale.2] at h1
  obtain ⟨T, hT⟩ : ∃ T, T = tN h.R (i + 1) := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = h.R.datAt ω i (h.R.ret (i + 1)) := ⟨_, rfl⟩
  rw [← hdd, ← hT] at hd hcap ⊢
  rw [← hdd] at hgood
  rw [← hT] at hTge hTle
  set p : (Site h.L → ℝ) × ℝ :=
    (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, T) with hp
  set H0 := (h.R.leg i).H0 ω with hH0
  have hms : h.ms.im = 1 := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact div_self hY.ne'
  have hell : ellOf d = h.K M * Real.exp (T / 2) := by
    have e1 : d.h = ((h.K M * Real.exp (T / 2))⁻¹) ^ 2 := by
      rw [hd]
      change 1 / h.K M * Real.exp (-T) / (1 / (1 / h.K M)) = _
      rw [mul_inv, mul_pow, ← Real.exp_neg, sq (Real.exp _), ← Real.exp_add]
      rw [show -(T / 2) + -(T / 2) = -T by ring]
      field_simp
    unfold ellOf
    rw [e1, Real.sqrt_sq (by positivity), one_div, inv_inv]
  have hL : ρ₀ * ellOf d ≤ h.L := by
    have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    have h1 : pVol h.L = 1 + 2 * Real.log h.L := by
      unfold pVol
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log (h.K M) ≤ 5 / 4 * Real.log M := by
      rw [← Real.log_rpow hM0]
      exact Real.log_le_log hK hKM
    have h3 : Real.log (h.K M) + T / 2 ≤ Real.log h.L := by
      linarith [ok.vol.2, hr.hlogT]
    rw [hell]
    refine (mul_le_of_le_one_left (by positivity) hρ₁).trans ?_
    calc h.K M * Real.exp (T / 2) = Real.exp (Real.log (h.K M) + T / 2) := by
          rw [Real.exp_add, Real.exp_log hK]
      _ ≤ Real.exp (Real.log h.L) := Real.exp_le_exp.2 h3
      _ = h.L := Real.exp_log hL0
  have hdom : p ∈ rootDomain' H0 0 (1 / h.K M) := by
    by_contra hcon
    refine ordFail_emp ?_ hms hL hgood
    rw [hd]
    change rootField' H0 0 (1 / h.K M) p = 0
    unfold rootField'
    exact dite_eq_right hcon
  have hroot : IsPositiveRoot (respHam' H0 p.1) 0 d.β d.ν := by
    obtain ⟨q', hq'⟩ := (show ∃ ν q, _ from hdom).choose_spec
    have hν : d.ν = (show ∃ ν q, _ from hdom).choose := by
      rw [hd]
      change rootField' H0 0 (1 / h.K M) p = _
      unfold rootField'
      exact dite_eq_left hdom
    rw [hν, hd]
    exact hq'.1
  have hoff : ∀ x z : Site h.L, x ≠ z → respHam' H0 p.1 x z = H0 x z := fun x z hxz => by
    rw [respHam', Matrix.add_apply, diagonal_apply_ne _ hxz, add_zero]
  have hhop := ok.hop i ω
  have hK0 : 0 ≤ h.K M ^ (2 * lo.D₂) := Real.rpow_nonneg hK.le _
  have hKT : h.K M ^ (2 * lo.D₂) ≤ Real.exp (T / 8) := by
    calc h.K M ^ (2 * lo.D₂) ≤ (M ^ (5 / 4 : ℝ)) ^ (2 * lo.D₂) :=
          Real.rpow_le_rpow hK.le hKM (by linarith)
      _ = M ^ (5 / 4 * (2 * lo.D₂)) := (Real.rpow_mul hM0.le _ _).symm
      _ ≤ Real.exp (T / 8) := by
          rw [Real.rpow_def_of_pos hM0]
          refine Real.exp_le_exp.2 ?_
          have h1 := (mul_le_mul_of_nonneg_right hr.hC₁ (by linarith : 0 ≤ Real.log M)).trans hTge
          have h2 : 0 ≤ lo.D₂ * Real.log M := mul_nonneg (by linarith) (by linarith)
          linarith
  have hreal : RealSym (respHam' H0 p.1) := by
    obtain ⟨Ng, hN⟩ := ok.hyps
    have h1 : RealSym H0 := (hN i).2.1.2 ω
    refine ⟨h1.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, h1.2, zero_add, diagonal_apply]
    split_ifs <;> simp
  refine ⟨?_, hcap, hreal, hroot, ?_, fun x z => ?_, fun x => ?_, _, _, fun x z hxz => ?_,
    fun x => ?_, hKT, hKT⟩
  · rw [hd]
    change 1 / h.K M * Real.exp (-T) = _
    rw [one_div]
  · rw [hd]
    rfl
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (hcap x x z))
  · have h1 : ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp (pr.α * T) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hcap x x x))
    rw [inv_le_comm₀ (Real.exp_pos _) (hroot.2.2 x), ← one_div]
    linarith [norm_nonneg (d.ν x)]
  · have hne : x ≠ z := by
      rintro rfl
      rw [torusDist_self, Nat.cast_zero] at hxz
      linarith
    exact (hoff x z hne).trans (hhop.1 x z hxz)
  · exact (Finset.sum_congr rfl fun z hz => congrArg norm
      (hoff x z (Finset.ne_of_mem_erase hz).symm)).trans_le (hhop.2 x)

/-- The threshold of the time in the joint lemma on lists. -/
def ordFail_time₀ (hO : ListOfFail) (cY τ α : ℝ) : ℝ := by
  classical
  exact if hh : 0 < τ ∧ τ ≤ 1 / 2 ∧ 0 < α ∧ α ≤ τ / 10 ^ 5 ∧ 0 < cY then
    (ordFail_lists hO hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2).choose else 0

set_option maxHeartbeats 400000 in
-- the proof checks all hypotheses of the joint lemma at one return
/-- The estimate of §33.4 at one evolution, from the scalar rows, the buffers of the tested
components and the native identity at the ordinary returns. -/
theorem ordFail_of_rows (hO : ListOfFail) (hlo : lo.OK)
    (hr : OrdFail_Row lo (ordFail_time₀ hO lo.cq pr.τ pr.α) pr M)
    (ok : h.OK lo pr e M) (hbuf : ∀ ω ∈ h.warm, h.BufAll pr M ω)
    (hnat : ∀ ω ∈ h.Untr, ∀ j ≤ pr.J M, h.Reach ω (j + 1) →
      ctNative h.Y h.u (h.v ω (h.R.ret (j + 1))) =
        h.Href ω j (h.R.ret (j + 1)) + (h.rs ω).Δ (h.out pr M ω j))
    {i : ℕ} (hiJ : i + 1 ≤ pr.J M) (Q : Finset (Finset (TileIndex h.N₁ h.N₂))) :
    JointFailureBound h.μ (gridPast (h.R.ret i))
      {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.Reach ω (i + 1) ∧
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
          lo.κm (i + 1) ∧ h.OrdGood pr M (i + 1) ω ∧
        ∀ P ∈ Q, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P ∧
          ¬ Tests h.R h.rs pr.τ ω (i + 1) P}
      (Real.exp (-(pr.τ / 10 ^ 6 * Q.card * pr.Tk M (i + 1)))) := by
  classical
  have hlo' := hlo
  obtain ⟨-, -, -, -, -, -, -, hρ₁, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩ := hlo'
  have hτ := hr.hτ
  have hτ40 := hr.hτ'
  have hα := hr.hα
  have hα' := hr.hα'
  have hlog := hr.hlog
  have hM1 : (1 : ℝ) ≤ M := by linarith [hr.h32]
  have hM0 : 0 < M := by linarith
  have hlog0 : 0 < Real.log M := by linarith
  have hC₁0 : 0 < pr.C₁ := by linarith [hr.hC₁]
  have hh : 0 < pr.τ ∧ pr.τ ≤ 1 / 2 ∧ 0 < pr.α ∧ pr.α ≤ pr.τ / 10 ^ 5 ∧ 0 < lo.cq :=
    ⟨hτ, by linarith, hα, hα', hcq⟩
  have hT₀ := hr.hT₀
  unfold ordFail_time₀ at hT₀
  rw [dite_eq_left hh] at hT₀
  have hlists :=
    (ordFail_lists hO hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2).choose_spec
  generalize (ordFail_lists hO hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2).choose = T₁
    at hT₀ hlists
  obtain ⟨hK34, hKM⟩ := ordFail_K ok hr hCq
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hcY : lo.cq ≤ h.Y := (le_mul_of_one_le_right hcq.le hlog).trans ok.range.2.1
  have hY0 : 0 < h.Y := hcq.trans_le hcY
  have hm1 : 1 ≤ i + 1 := by omega
  obtain ⟨hTge, hTle⟩ := ordFail_time_bd ok hr (by linarith) hm1 hiJ
  have hTlev := ok.nodes.1 (i + 1) hm1 hiJ
  obtain ⟨T, hT⟩ : ∃ T, T = tN h.R (i + 1) := ⟨_, rfl⟩
  obtain ⟨nn, hnn⟩ : ∃ nn, nn = listCount (pr.τ / 200) pr.C₁ pr.Rs M (i + 1) := ⟨_, rfl⟩
  rw [← hT] at hTge hTle hTlev
  have hLT : ∀ {a b : ℝ}, 0 ≤ b → a ≤ pr.C₁ * b → a * Real.log M ≤ b * T := by
    intro a b hb h1
    have h2 := mul_le_mul_of_nonneg_right h1 hlog0.le
    have h3 := mul_le_mul_of_nonneg_left hTge hb
    linarith
  have hC₁T : 4000 * (lo.D₂ + 1) * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right hr.hC₁ hlog0.le).trans hTge
  have hΛT : 40000 * Real.log M ≤ T := by
    refine (mul_le_mul_of_nonneg_right ?_ hlog0.le).trans hC₁T
    linarith
  have hT1 : 40000 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hTM : T ≤ M := hTle.trans hr.hTM
  have hT₀T : pr.C₁ ≤ T := (le_mul_of_one_le_right hC₁0.le hlog).trans hTge
  -- the exponents
  have hτT61 : 61 * Real.log M ≤ pr.τ * T := hLT hτ.le hr.h61
  have hαT10 : 10 * (lo.D₂ + 8) * Real.log M ≤ pr.α * T := hLT hα.le hr.hα10
  have hατT : 10 ^ 5 * (pr.α * T) ≤ pr.τ * T := by
    have := mul_le_mul_of_nonneg_right hα' hT0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)] at this
    linarith
  have hτTT : pr.τ * T ≤ T / 40000 := by
    have := mul_le_mul_of_nonneg_right hτ40 hT0.le
    linarith
  have hτT0 : 0 ≤ pr.τ * T := mul_nonneg hτ.le hT0.le
  have hαT0 : 0 ≤ pr.α * T := mul_nonneg hα.le hT0.le
  have hZpow : ∀ {x : ℝ}, x ≤ lo.D₂ + 8 → M ^ x ≤ Real.exp (pr.α * T) ^ (1 / 10 : ℝ) := by
    intro x hx
    rw [Real.rpow_def_of_pos hM0, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hx hlog0.le
    linarith
  -- the lists
  have hexc := hr.hexc h.o (by have h1 := ok.vol.2; rwa [ok.side] at h1)
  obtain ⟨hHb, hstep, hdiam⟩ := hr.hlen _ hexc.1 hexc.2 (i + 1) hm1 hiJ
  change 2 * listBlock M ≤ h.step M at hstep
  change ((20 * listCount (pr.τ / 200) pr.C₁ pr.Rs M (i + 1) * h.step M + 20 * h.step M : ℕ) : ℝ)
    ≤ M ^ 2 at hdiam
  rw [← hnn] at hdiam
  have hnnT : pr.τ / 200 * levelTime pr.C₁ pr.Rs M (i + 1) / 10 = pr.τ * T / 2000 := by
    rw [hTlev]
    ring
  have hnn1 : (nn : ℝ) ≤ pr.τ * T / 2000 := by
    rw [hnn, listCount, hnnT]
    exact Nat.floor_le (by positivity)
  have hnn2 : pr.τ * T / 2000 - 1 ≤ nn := by
    rw [hnn, listCount, hnnT]
    exact (Nat.sub_one_lt_floor _).le
  have hkkM : ((nn * listBlock M : ℕ) : ℝ) ≤ M := by
    have h1 := hr.hkM (i + 1) hiJ
    rw [listLen, ← hnn] at h1
    exact h1
  -- the sizes of the torus
  have hp : pVol h.L = 1 + 2 * Real.log h.L := by
    unfold pVol
    rw [Real.log_pow]
    norm_num
  have hL0 : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
  have hLM : M ^ 4 ≤ (h.L : ℝ) := by
    have h1 := ok.vol.2
    rw [← Real.log_le_log_iff (by positivity) hL0, Real.log_pow]
    push_cast
    linarith
  have hM22 : 32 * M ≤ M ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hr.h32 hM0.le
  have hM24 : 32 * M ^ 2 ≤ M ^ 4 := by
    calc 32 * M ^ 2 ≤ M ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
      _ = M ^ 4 := by ring
  have hLh : 40 * nn * h.step M + 40 * h.step M < h.L := by
    have h1 : (40 * nn * h.step M + 40 * h.step M : ℝ) < h.L := by
      push_cast at hdiam
      linarith [sq_nonneg M]
    exact_mod_cast h1
  -- the window
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hret : h.R.ret i < h.R.ret (i + 1) := ok.coh.1 (Nat.lt_succ_self i)
  have hretn : h.R.ret (i + 1) ≤ h.n :=
    (ok.coh.1.monotone (by omega : i + 1 ≤ pr.J M + 1)).trans ok.nodes.2.2.le
  have hmesh : (h.R.leg 0).g.mesh ≤ 1 / 8 := by
    obtain ⟨-, -, -, -, ⟨-, -, -, -, hVN, hmc, -⟩, -⟩ := hH 0
    have h1 : 8 ≤ Ng := by
      have h2 : (h.L : ℝ) ≤ (h.L : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      linarith
    refine (show (h.R.leg 0).g.mesh ≤ _ from hmc).trans ?_
    calc Ng ^ (-(2 * pr.AF + 36)) ≤ Ng ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hr.hAF])
      _ = 1 / Ng := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h1
  have hstart : gridTime (h.R.leg 0).g (h.R.ret i) ≤ pr.τ * T := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact (show tN h.R 0 ≤ _ from ok.start.2).trans hτT61
    · have h1 : tN h.R i = levelTime pr.C₁ pr.Rs M i := ok.nodes.1 i h0 (by omega)
      change tN h.R i ≤ _
      have h2 : T = levelTime pr.C₁ pr.Rs M i * pr.Rs := by
        rw [hTlev]
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        unfold levelTime
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        ring
      have h3 : 0 ≤ levelTime pr.C₁ pr.Rs M i := by
        have := hr.hRs
        unfold levelTime
        positivity
      rw [h1, h2]
      have := mul_le_mul_of_nonneg_left hr.hRsτ h3
      linarith
  have hTend : pr.τ * T < gridTime (h.R.leg 0).g (h.R.ret (i + 1)) := by
    change _ < tN h.R (i + 1)
    rw [← hT]
    linarith
  obtain ⟨kn, hkn1, hkn2, hkn3, hkn4⟩ := ordFail_node (h.R.leg 0).g hmesh hret.le hretn hstart hTend
  have hkn' : gridTime (h.R.leg 0).g kn = (h.R.leg 0).g.time ⟨kn, by omega⟩ := by
    unfold gridTime
    congr 1
    exact Fin.ext (min_eq_left (by omega))
  have hkT' : gridTime (h.R.leg 0).g (h.R.ret (i + 1)) =
      (h.R.leg 0).g.time ⟨h.R.ret (i + 1), by omega⟩ := by
    unfold gridTime
    congr 1
    exact Fin.ext (min_eq_left hretn)
  -- the event of the past
  obtain ⟨Ev, hEv⟩ : ∃ Ev : Set h.Ω, Ev = {ω | ω ∈ h.warm ∧ ∀ P : {P // P ∈ Q},
      (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P ∧ ((h.rs ω).supp P).Nonempty} :=
    ⟨_, rfl⟩
  have h0i : h.R.ret 0 ≤ h.R.ret i := ok.coh.1.monotone (Nat.zero_le i)
  have h0k : h.R.ret 0 ≤ kn := h0i.trans hkn1
  have hTm : ∀ P, MeasurableSet[gridPast kn]
      {ω | (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P} := fun P =>
    gridPast_mono hkn1 _ (ordFail_elig_meas (pr := pr) (M := M) ok (i + 1) P)
  have hFm : ∀ P s, MeasurableSet[gridPast kn] {ω | (h.rs ω).supp P = s} := fun P s =>
    gridPast_mono h0k _ (ordFail_supp_meas ok P s)
  have hAm : ∀ P s, MeasurableSet[gridPast kn] {ω | h.nb M ω P = s} := fun P s =>
    gridPast_mono h0k _ (ordFail_nb_meas ok P s)
  have hEvm : MeasurableSet[gridPast kn] Ev := by
    have hw := gridPast_mono h0k _ ok.warmData.2.2
    let _ : MeasurableSpace h.Ω := gridPast kn
    rw [hEv, Set.ofPred_and, Set.ofPred_forall]
    refine hw.inter (MeasurableSet.iInter fun P => ?_)
    rw [Set.ofPred_and]
    refine (hTm P).inter ?_
    have e1 : {ω : h.Ω | ((h.rs ω).supp P).Nonempty} = {ω | (h.rs ω).supp P = ∅}ᶜ := by
      ext ω
      exact Finset.ne_empty_iff_nonempty.symm
    rw [e1]
    exact (hFm P _).compl
  have hw : ∀ ω ∈ Ev, ω ∈ h.warm := fun ω hω => by rw [hEv] at hω; exact hω.1
  have hTs : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev,
      (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) (i + 1) P := fun P ω hω => by
    rw [hEv] at hω
    exact (hω.2 P).1
  have hne : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, ((h.rs ω).supp P).Nonempty := fun P ω hω => by
    rw [hEv] at hω
    exact (hω.2 P).2
  -- the components
  have hOC : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, OrdComp ((h.rs ω).Δ P) ((h.rs ω).supp P)
      ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1)⌋₊ (M ^ (lo.D₂ + 2)) := fun P ω hω =>
    ordFail_comp ok hr hm1 hiJ (hTs P ω hω)
  have hP2 : (1 : ℝ) ≤ M ^ (lo.D₂ + 2) := Real.one_le_rpow hM1 (by linarith)
  have hFc : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, (((h.rs ω).supp P).card : ℝ) ≤ M ^ (lo.D₂ + 2) := by
    intro P ω hω
    obtain ⟨⟨-, -, t, h1, -, h3⟩, -⟩ := hOC P ω hω
    linarith
  have hAc : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, ((h.nb M ω P).card : ℝ) ≤
      Real.exp (pr.α * T) ^ (1 / 10 : ℝ) := by
    intro P ω hω
    refine (ordFail_nb_card M ω P).trans (le_trans ?_ (hZpow (le_refl (lo.D₂ + 8))))
    have h1 : (2 * M ^ 2 + 1) ^ 2 ≤ M ^ (6 : ℝ) := by
      have h2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      have h3 : 9 ≤ M ^ 2 := by linarith
      have h4 : (2 * M ^ 2 + 1) ^ 2 ≤ (3 * M ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h5 : (3 * M ^ 2) ^ 2 = 9 * M ^ 4 := by ring
      have h6 : M ^ (6 : ℝ) = M ^ 2 * M ^ 4 := by
        rw [← pow_add]
        exact_mod_cast Real.rpow_natCast M 6
      rw [h6]
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ M ^ 4)
      linarith
    calc (((h.rs ω).supp P).card : ℝ) * (2 * M ^ 2 + 1) ^ 2
        ≤ M ^ (lo.D₂ + 2) * M ^ (6 : ℝ) :=
          mul_le_mul (hFc P ω hω) h1 (by positivity) (by linarith)
      _ = M ^ (lo.D₂ + 8) := by
          rw [← Real.rpow_add hM0]
          congr 1
          ring
  have hFA : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, (h.rs ω).supp P ⊆ h.nb M ω P := fun P ω _ x hx =>
    ordFail_mem_nb.2 ⟨x, hx, by rw [torusDist_self, Nat.cast_zero]; positivity⟩
  have hΔn : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, OpNormLe ((h.rs ω).Δ P)
      (Real.exp (pr.α * T) ^ (1 / 10 : ℝ)) := by
    intro P ω hω x
    obtain ⟨⟨-, -, t, h1, h2, h3⟩, -⟩ := hOC P ω hω
    refine (h2 x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 ?_ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine le_trans ?_ (hZpow (by linarith : lo.D₂ + 2 ≤ lo.D₂ + 8))
    have : (0 : ℝ) ≤ ((h.rs ω).supp P).card := Nat.cast_nonneg _
    linarith
  have hexp10 : 8 * M ^ 2 ≤ Real.exp (10 * T) := by
    have h1 : M ^ 3 ≤ Real.exp (10 * T) := by
      rw [← Real.exp_log (pow_pos hM0 3), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_right (by linarith [hr.h32] : 8 ≤ M) (sq_nonneg M)
    calc 8 * M ^ 2 ≤ M * M ^ 2 := h2
      _ = M ^ 3 := by ring
      _ ≤ _ := h1
  have hsep : ∀ ω ∈ Ev, ∀ P P' : {P // P ∈ Q}, P ≠ P' → ∀ x ∈ h.nb M ω P, ∀ z ∈ h.nb M ω P',
      Real.exp (10 * T) / 2 ≤ (torusDist x z : ℝ) := by
    intro ω hω P P' hPP x hx z hz
    obtain ⟨x', hx', hxx⟩ := ordFail_mem_nb.1 hx
    obtain ⟨z', hz', hzz⟩ := ordFail_mem_nb.1 hz
    have h1 := ordFail_sep ok hlog hM1 (by linarith [hr.hC₁]) hm1 hiJ (hTs P ω hω) (hTs P' ω hω)
      (fun hc => hPP (Subtype.ext hc)) x' hx' z' hz'
    rw [← hT] at h1
    have h2 : (torusDist x' z' : ℝ) ≤ torusDist x x' + torusDist x z + torusDist z z' := by
      have h3 := transferSquares_torusDist_triangle x' x z'
      have h4 := transferSquares_torusDist_triangle x z z'
      rw [transferSquares_torusDist_comm x' x] at h3
      exact_mod_cast h3.trans (by omega)
    linarith [sq_nonneg M]
  have hlistA : ∀ (P : {P // P ∈ Q}), ∀ ω ∈ Ev, ∀ (root : ℤ × ℤ) (D : List (ℤ × ℤ)),
      toSite h.L root ∈ (h.rs ω).supp P → IsListFrom root nn (h.step M) (listBlock M) D →
      listSet h.L D ⊆ h.nb M ω P := by
    intro P ω _ root D h1 h2 z hz
    refine ordFail_mem_nb.2 ⟨_, h1, ?_⟩
    have h3 := list_margin h2 (r := 0) (x := toSite h.L root) (torusDist_self _).le z hz
    rw [transferSquares_torusDist_comm] at h3
    have h4 : nn ≤ nn * h.step M := Nat.le_mul_of_pos_right _ (by omega)
    have h5 : torusDist z (toSite h.L root) ≤ 20 * nn * h.step M + 20 * h.step M := by
      refine h3.trans ?_
      calc 0 + nn * (2 * h.step M + 1) = 2 * (nn * h.step M) + nn := by ring
        _ ≤ 20 * (nn * h.step M) + 20 * h.step M := by omega
        _ = 20 * nn * h.step M + 20 * h.step M := by ring
    exact le_trans (by exact_mod_cast h5) hdiam
  -- the events at the return
  obtain ⟨Good, hGood⟩ : ∃ Good : Set h.Ω, Good = {ω | ω ∈ Ev ∧ ω ∈ h.Untr ∧
      h.Reach ω (i + 1) ∧
        RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
          lo.κm (i + 1) ∧ h.OrdGood pr M (i + 1) ω} := ⟨_, rfl⟩
  have hGm : MeasurableSet Good := by
    rw [hGood]
    simp only [Set.ofPred_and]
    refine (gridPast_le kn _ hEvm).inter ((ordFail_untr_meas h).inter
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
    · exact gridPast_le _ _ (uniform_reach_meas h.R ok.coh _ _ _ _ _ _ hH (i + 1))
    · exact gridPast_le _ _
        (Trans.ord_retGood_meas h.R ok.coh _ _ _ _ _ _ hH _ _ _ _ _ _ _ _ _ _ _ hm1)
    · exact gridPast_le _ _ (ordFail_good_meas ok (i + 1))
  have hGE : Good ⊆ Ev := fun ω hω => by rw [hGood] at hω; exact hω.1
  have hst : ∀ ω ∈ Good, (h.R.datAt ω i (h.R.ret (i + 1))).β = (h.K M)⁻¹ * Real.exp (-T) ∧
      LogCapLe (h.R.datAt ω i (h.R.ret (i + 1))) (pr.α * T) ∧
      JointGood' (h.R.datAt ω i (h.R.ret (i + 1))) (h.Href ω i (h.R.ret (i + 1)))
        (Real.exp (pr.α * T)) T := by
    intro ω hω
    rw [hGood] at hω
    rw [hT]
    exact ordFail_state ok hr hlo hiJ (by linarith) hω.2.2.2.1
  -- the scalars of the joint lemma
  have hrank : (⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ) ≤
      (1 / 8000) / 72 * (nn * listBlock M : ℕ) := by
    have h1 := hr.hrank _ _ ok.range.1 (i + 1) hm1 hiJ
    rw [listLen, ← hnn] at h1
    refine (Nat.cast_le.2 (Nat.floor_le_floor h1)).trans
      ((Nat.floor_le (by positivity)).trans (le_of_eq ?_))
    ring
  have hcut : pr.α * T + 2 + 1 / 8000 * pr.τ / 12 * T * (nn * listBlock M : ℕ) ≤
      h.K M ^ 3 / 4 := by
    obtain ⟨kk, hkk⟩ : ∃ kk : ℝ, kk = (nn * listBlock M : ℕ) := ⟨_, rfl⟩
    have hkk0 : 0 ≤ kk := by rw [hkk]; exact Nat.cast_nonneg _
    rw [← hkk] at hkkM ⊢
    have h1 : 8 * M ^ 2 ≤ h.K M ^ 3 := by
      calc 8 * M ^ 2 ≤ M ^ (1 / 4 : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right hr.hM4 (sq_nonneg _)
        _ = (M ^ (3 / 4 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM0, ← Real.rpow_natCast,
              ← Real.rpow_mul hM0.le]
            norm_num
        _ ≤ h.K M ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hM0.le _) hK34 3
    have h2 : T * kk ≤ M * M := mul_le_mul hTM hkkM hkk0 hM0.le
    have h3 : 1 / 8000 * pr.τ / 12 ≤ 1 := by linarith
    have h4 : 1 / 8000 * pr.τ / 12 * (T * kk) ≤ 1 * (M * M) :=
      mul_le_mul h3 h2 (by positivity) zero_le_one
    have h5 : M + 2 ≤ M * M := by linarith [sq M, hr.h32]
    have h6 : pr.α * T ≤ M := by linarith
    have h7 : 1 / 8000 * pr.τ / 12 * T * kk = 1 / 8000 * pr.τ / 12 * (T * kk) := by ring
    rw [h7]
    linarith [sq M]
  have hlogV : Real.log (Fintype.card (Site h.L)) ≤ Real.exp T := by
    have h1 : ((Fintype.card (Site h.L) : ℕ) : ℝ) = (h.L : ℝ) ^ 2 := by
      have h2 : Fintype.card (Site h.L) = h.L * h.L := by
        change Fintype.card (ZMod h.L × ZMod h.L) = _
        rw [Fintype.card_prod, ZMod.card]
      rw [h2]
      push_cast
      ring
    have h2 : Real.log ((h.L : ℝ) ^ 2) ≤ pVol h.L := by unfold pVol; linarith
    have h3 : pVol h.L ≤ h.K M := ok.vol.1.trans (mul_le_of_le_one_left hK0.le hr.hcv)
    have h4 : M ^ (5 / 4 : ℝ) ≤ Real.exp T := by
      rw [Real.rpow_def_of_pos hM0]
      exact Real.exp_le_exp.2 (by linarith)
    rw [h1]
    linarith
  have hKZ : h.K M ≤ Real.exp (pr.α * T) ^ (1 / 10 : ℝ) := hKM.trans (hZpow (by linarith))
  have key := hlists T (h.K M) (h.R.leg 0).γ h.Y (hT₀.trans hT₀T) hcY hK1 ok.scale.2 hKZ
    h.L nn (h.step M) (listBlock M) ⌊cenRank (pr.τ / 200) pr.C₁ pr.Rs M (i + 1)⌋₊
    (hnn1.trans (le_of_eq (by ring))) hnn2 hHb hstep hLh hrank hcut hlogV h.n (h.R.leg 0).g
    ⟨kn, by omega⟩ ⟨h.R.ret (i + 1), by omega⟩ hkn2 (by rw [← hkn']; exact hkn3)
    (by rw [← hkn']; exact hkn4) (by rw [← hkT', hT]; rfl) h.Ωs h.P {P // P ∈ Q} Ev
    (fun P ω => (h.rs ω).supp P) (fun P ω => h.nb M ω P) (fun P ω => (h.rs ω).Δ P)
    (fun ω => h.Href ω i (h.R.ret (i + 1))) (ordFail_prev h pr M i kn)
    (fun ω => h.R.datAt ω i (h.R.ret (i + 1)))
    (fun ω x => h.v ω (h.R.ret (i + 1)) x - h.u) Good hEvm (fun P s => hFm P s)
    (fun P s => hAm P s) (fun P => (ordFail_Δ_meas ok P).mono (gridPast_mono h0k) le_rfl) hne hFA
    hAc (fun P ω hω => (hOC P ω hω).1.2.1) (fun P ω hω => (hOC P ω hω).1.1)
    (fun P ω hω => (hOC P ω hω).2.2) hΔn hsep hlistA (ordFail_prev_meas ok hkn1) hGm hGE
    (fun P => by
      have h1 := (gridPast_le _ _ (ordFail_tests_meas ok pr.τ (i + 1) P)).compl
      rw [hT]
      exact h1)
    (fun ω hω => ordFail_ref_inc hY0.ne' (by
      rw [hGood] at hω
      exact hnat ω hω.2.1 i (by omega) hω.2.2.1))
    (fun ω hω => ⟨(hst ω hω).2.2, (hst ω hω).1, fun P => ⟨?_, ?_⟩⟩)
  · intro E hE
    refine le_trans (measure_mono (Set.inter_subset_inter_right E ?_))
      ((key E (gridPast_mono hkn1 _ hE)).trans (le_of_eq ?_))
    · rintro ω ⟨hω, hU, hR, hRG, hFl, hPQ⟩
      have hEω : ω ∈ Ev := by
        rw [hEv]
        refine ⟨hω, fun P => ⟨(hPQ P P.property).1, ?_⟩⟩
        -- the tests pass when the support is empty
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        refine (hPQ P P.property).2 fun x => ?_
        obtain ⟨hc1, -⟩ := ordFail_comp ok hr hm1 hiJ (hPQ P P.property).1
        have hΔ : (h.rs ω).Δ P = 0 := by
          ext x z
          exact hc1.1 x z (Or.inl (by rw [hcon]; exact Finset.notMem_empty x))
        obtain ⟨-, hcap, -, hroot, hG, -⟩ := ordFail_state ok hr hlo hiJ (by linarith) hRG
        rw [hΔ, hcon]
        rw [← hT] at hcap ⊢
        exact ordFail_empty hroot hG hcap (by linarith) (by linarith) x
      refine ⟨by rw [hGood]; exact ⟨hEω, hU, hR, hRG, hFl⟩, Set.mem_iInter.2 fun P => ?_⟩
      have h1 := (hPQ P P.property).2
      unfold Tests at h1
      rw [← hT] at h1
      exact h1
    · congr 3
      rw [Fintype.card_coe, CenPar.Tk, ← hTlev, listLen, ← hnn]
      ring
  · -- the buffers
    have hE := hGE hω
    have h1 := hω
    rw [hGood] at h1
    have h2 := hbuf ω (hw ω hE) (i + 1) hm1 hiJ h1.2.2.1 (by
      have h3 := (hst ω hω).2.1
      rw [hT] at h3
      exact h3) h1.2.2.2.2 P (hTs P ω hE)
    rw [hnn]
    exact h2
  · -- the protected lists
    intro root D h1 h2
    have h3 := hω
    rw [hGood] at h3
    rw [hnn] at h2
    have h4 := h3.2.2.2.2.1 P (hTs P ω (hGE hω)) root D h1 h2
    rw [← hT] at h4
    exact h4

end Block

/-- The rows at `lo` are the rows at the low data of the start. -/
theorem ordFail_row_warm {lo : LowPar} {T₀ : ℝ} {pr : CenPar} {M : ℝ}
    (hr : OrdFail_Row lo T₀ pr M) (kt c H₂ : ℝ) : OrdFail_Row (lo.warm kt c H₂) T₀ pr M :=
  { hr with }

/-- `z` prescribed tested components all fail at `T_j` on the common event with conditional
probability at most `exp(−(τ/10^6) z T_jk_j)` given the history at `T_{j−1}`. -/
theorem inner_ordFail' (lo : LowPar) (hlo : lo.OK) (hO : ListOfFail) :
    ForHosts' lo fun lo pr _ M h =>
    ∀ j, 1 ≤ j → j ≤ pr.J M → ∀ Q : Finset (Finset (TileIndex h.N₁ h.N₂)),
      JointFailureBound h.μ (gridPast (h.R.ret (j - 1)))
        {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∧ h.Reach ω j ∧
          RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms lo.ρ₀
            lo.κm j ∧ h.OrdGood pr M j ω ∧
          ∀ P ∈ Q, (h.gd pr M ω).Elig (failR h.R h.rs pr.τ ω) j P ∧ ¬ Tests h.R h.rs pr.τ ω j P}
        (Real.exp (-(pr.τ / 10 ^ 6 * Q.card * pr.Tk M j))) := by
  refine (InLow.and (InLow.and inLow_range (InLow.of_order
    ((ordFail_row_order lo hlo (ordFail_time₀ hO lo.cq)).and (nat_buffer_core lo hlo))))
    (inner_native_id' lo hlo)).mono
    fun kt sl c cx pr e M ⟨⟨⟨hkt, _, hc, _, hH₂⟩, hr, hbuf⟩, hnat⟩ h ok j hj1 hj Q => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact ordFail_of_rows (lo := lo.warm kt c pr.H₂) hO (hlo.warm kt (by linarith) hH₂)
    (ordFail_row_warm hr kt c pr.H₂) ok (hbuf h (lo.warm kt c pr.H₂) rfl ok ok.natDiag)
    (hnat h ok).2 hj Q

end Anderson2D.Inner

end

end
