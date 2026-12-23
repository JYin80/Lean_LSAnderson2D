module

public import Anderson2D.ListTests.Geometry
public import Anderson2D.Return.Locality
public import Anderson2D.Trans.LowOrder
public import Anderson2D.Trans.OrdFailKeep
public import Anderson2D.Trans.PathSpaces
public import Anderson2D.Unif.UniformEst

/-!
# The state at an ordinary return and the floors of the paths

The hypotheses of the transfer at an ordinary return, the closeness of a path space across it, and
the floors (25.3) [low:A:3] of the path spaces, §34.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-! ### Powers of `M` -/

private theorem ordFloor_dPow_eq {M : ℝ} (hM : 0 < M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM.le]
  congr 1
  ring

private theorem ordFloor_dPow_pos {M : ℝ} (hM : 0 < M) (x : ℝ) : 0 < dPow M x := by
  rw [ordFloor_dPow_eq hM]
  exact Real.rpow_pos_of_pos hM _

private theorem ordFloor_dPow_add {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    dPow M x * dPow M y = dPow M (x + y) := by
  rw [ordFloor_dPow_eq hM, ordFloor_dPow_eq hM, ordFloor_dPow_eq hM, ← Real.rpow_add hM]
  congr 1
  ring

private theorem ordFloor_log_le (A : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, A * Real.log M ^ n ≤ M ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).def
    (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hl : 0 ≤ Real.log M := Real.log_nonneg h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hM
  have h2 : A * Real.log M ^ n ≤ (|A| + 1) * Real.log M ^ n :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (pow_nonneg hl _)
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ |A| + 1)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3

private theorem ordFloor_const_le (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, B ≤ M ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop B

private theorem ordFloor_dPow_le {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ M : ℝ in atTop, dPow M (-x) ≤ c := by
  filter_upwards [(tendsto_rpow_neg_atTop (y := x / 10000) (by positivity)).eventually_le_const hc,
    eventually_gt_atTop (0 : ℝ)] with M h hM
  rw [ordFloor_dPow_eq hM, neg_div]
  exact h

private theorem ordFloor_level {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs) (hM : 0 ≤ Real.log M)
    {i j : ℕ} (hij : i ≤ j) : levelTime C₁ Rs M i ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le_sub_right hij 1))
    (mul_nonneg hC hM)

private theorem ordFloor_level_ge {C₁ Rs M : ℝ} (hC : 0 ≤ C₁) (hR : 1 ≤ Rs)
    (hM : 0 ≤ Real.log M) (j : ℕ) : C₁ * Real.log M ≤ levelTime C₁ Rs M j := by
  unfold levelTime
  exact le_mul_of_one_le_right (mul_nonneg hC hM) (one_le_pow₀ hR)

private theorem ordFloor_exp_log {M : ℝ} (hM : 0 < M) {c T : ℝ} (h : c * Real.log M ≤ T) :
    M ^ c ≤ Real.exp T := by
  rw [Real.rpow_def_of_pos hM, mul_comm]
  exact Real.exp_le_exp.2 h

private theorem ordFloor_realSym_sum {ι : Type*} {L : ℕ} (s : Finset ι)
    (M : ι → Matrix (Site L) (Site L) ℂ) (h : ∀ i ∈ s, RealSym (M i)) :
    RealSym (∑ i ∈ s, M i) := by
  classical
  refine ⟨?_, fun x z => ?_⟩
  · induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).1.add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  · rw [Matrix.sum_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2 x z

private theorem ordFloor_opNormLe {L : ℕ} [NeZero L] {A : Matrix (Site L) (Site L) ℂ} {t : ℝ}
    (h : ‖A‖ ≤ t) : OpNormLe A t := by
  intro x
  have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-! ### The change of a component -/

private theorem ordFloor_ordComp {D₂ M K U rk : ℝ} {L : ℕ} [NeZero L] {N₁ N₂ : ℕ}
    {tile : Site L → TileIndex N₁ N₂} {Cs : Finset (TileIndex N₁ N₂)} {r : Resid L N₁ N₂}
    (hr : ResidOK D₂ M K tile Cs r) (hM : 1 ≤ M) {P : Finset (TileIndex N₁ N₂)}
    (hP : ∀ x ∈ P, x ∉ Cs) (hU : ∑ A ∈ P, r.B A ≤ U) (hU2 : 2 * U ≤ M ^ 2)
    (hrk : ((r.Δ P).rank : ℝ) ≤ rk) :
    OrdComp (r.Δ P) (r.supp P) ⌊rk⌋₊ (M ^ (D₂ + 2)) := by
  have hM0 : 0 < M := by linarith
  have hPow : (0 : ℝ) ≤ M ^ D₂ := Real.rpow_nonneg hM0.le _
  have hle : M ^ D₂ ≤ M ^ (D₂ + 2) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hΔ : r.Δ P = ∑ A ∈ P, r.lr A := by
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [((hr A).2.2.2.2.2.2.1 (hP A hA)).1]
    simp [rdiag]
  have hBsum : 0 ≤ ∑ A ∈ P, r.B A := Finset.sum_nonneg fun A _ => (hr A).1
  have hU0 : 0 ≤ U := hBsum.trans hU
  have hcard : ((r.supp P).card : ℝ) ≤ M ^ D₂ * U := by
    have h1 : (r.supp P).card ≤ ∑ A ∈ P, (r.cells A).card := Finset.card_biUnion_le
    have h2 : ((r.supp P).card : ℝ) ≤ ∑ A ∈ P, ((r.cells A).card : ℝ) := by exact_mod_cast h1
    refine h2.trans ((Finset.sum_le_sum fun A hA =>
      (hr A).2.2.2.2.2.2.2.1 (hP A hA)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hPow
  have hnorm : ‖∑ A ∈ P, r.lr A‖ ≤ M ^ D₂ * U := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun A _ =>
      (hr A).2.2.2.2.2.2.2.2.2.2.1).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hU hPow
  have hsize : ((r.supp P).card : ℝ) + M ^ D₂ * U ≤ M ^ (D₂ + 2) := by
    rw [Real.rpow_add hM0, Real.rpow_two]
    have := mul_le_mul_of_nonneg_left hU2 hPow
    linarith
  rw [hΔ]
  refine ⟨⟨fun x z h => ?_, ordFloor_realSym_sum P _ fun A _ => (hr A).2.1,
    M ^ D₂ * U, mul_nonneg hPow hU0, ordFloor_opNormLe hnorm, hsize⟩, ⟨fun x z h => ?_,
    fun x => ?_⟩, ?_⟩
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun A hA => (hr A).2.2.2.1 x z (h.imp (fun h hx => h ?_)
      fun h hz => h ?_)
    · exact Finset.mem_biUnion.2 ⟨A, hA, hx⟩
    · exact Finset.mem_biUnion.2 ⟨A, hA, hz⟩
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun A _ =>
      (hr A).2.2.2.2.2.2.2.2.2.2.2.1 x z (lt_of_le_of_lt hle h)
  · have hoff : ∀ A ∈ P, A ≠ tile x → ∀ z, r.lr A x z = 0 := fun A _ hA z =>
      (hr A).2.2.2.1 x z (Or.inl fun hx => hA ((hr A).2.2.1 x hx).symm)
    by_cases ht : tile x ∈ P
    · have key : ∀ z, (∑ A ∈ P, r.lr A) x z = r.lr (tile x) x z := fun z => by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_single (tile x) (fun A hA h => hoff A hA h z) fun h => absurd ht h
      simp only [key]
      exact ((hr (tile x)).2.2.2.2.2.2.2.2.2.2.2.2 x).trans hle
    · have key : ∀ z, (∑ A ∈ P, r.lr A) x z = 0 := fun z => by
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun A hA => hoff A hA (fun h => ht (h ▸ hA)) z
      simp only [key, norm_zero, Finset.sum_const_zero]
      exact Real.rpow_nonneg hM0.le _
  · rw [← hΔ]
    exact Nat.le_floor hrk

private theorem ordFloor_ordComp_mono {L : ℕ} [NeZero L] {Δ : Matrix (Site L) (Site L) ℂ}
    {F : Finset (Site L)} {r : ℕ} {K K' : ℝ} (h : OrdComp Δ F r K) (hK : K ≤ K') :
    OrdComp Δ F r K' := by
  obtain ⟨⟨h1, h2, t, h3, h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h
  exact ⟨⟨h1, h2, t, h3, h4, h5.trans hK⟩, ⟨fun x z h => h6 x z (lt_of_le_of_lt hK h),
    fun x => (h7 x).trans hK⟩, h8⟩

private theorem ordFloor_ordComp_zero {L : ℕ} [NeZero L] (r : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    OrdComp (0 : Matrix (Site L) (Site L) ℂ) ∅ r K := by
  refine ⟨⟨fun _ _ _ => rfl, ⟨isHermitian_zero, fun _ _ => rfl⟩, 0, le_rfl,
    ordFloor_opNormLe (by simp), by simpa using hK⟩, ⟨fun _ _ _ => rfl, fun x => by simpa using hK⟩,
    by simp⟩

private theorem ordFloor_fourth {L : ℕ} [NeZero L] (c c' : Site L → ℝ) (hc : ∀ a, 0 ≤ c a)
    (hc' : ∀ a, 0 ≤ c' a) (w w' : Site L → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ a, ‖w' a / ((c' a ^ (1 / 4 : ℝ) : ℝ) : ℂ) -
      w a / ((c a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 ≤ B ^ 4) :
    |fourthC c' w' ^ (1 / 4 : ℝ) - fourthC c w ^ (1 / 4 : ℝ)| ≤ B := by
  have : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩
  have hn : ∀ u : Site L → ℂ, ‖WithLp.toLp 4 u‖ = (∑ a, ‖u a‖ ^ 4) ^ (1 / 4 : ℝ) := by
    intro u
    rw [PiLp.norm_eq_sum (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hf : ∀ (c : Site L → ℝ), (∀ a, 0 ≤ c a) → ∀ w : Site L → ℂ,
      fourthC c w = ∑ a, ‖w a / ((c a ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ ^ 4 := by
    intro c hc w
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hc a) _), div_pow,
      ← Real.rpow_natCast (c a ^ (1 / 4 : ℝ)), ← Real.rpow_mul (hc a)]
    norm_num
  rw [hf c' hc', hf c hc, ← hn, ← hn]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, hn]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h
    (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast B 4, ← Real.rpow_mul hB]
  norm_num

/-! ### The rows of the constants -/

/-- The scalar rows used at one return: ranges of the constants of §34 and the size of `M` against
them. -/
structure OrdFailFloor_Row (lo : TrnLow) (pr : CenPar) (M : ℝ) : Prop where
  /-- The order of the moments. -/
  hk : 600 ≤ pr.k
  /-- The ceiling of the sources. -/
  hH₁ : 1 ≤ pr.H₁
  /-- The exponent of the tests is positive. -/
  hτ : 0 < pr.τ
  /-- The exponent of the tests is small. -/
  hτ' : pr.τ ≤ min (1 / 40000) (1 / (1000 * ((pr.k : ℝ) + 15)))
  /-- The exponent of the entries is positive. -/
  hα : 0 < pr.α
  /-- The exponent of the entries is small. -/
  hα' : pr.α ≤ pr.τ / 10 ^ 5
  /-- The ceiling of the pre-return bounds. -/
  hH₂ : 1 ≤ pr.H₂
  /-- The first return time against the polynomial degree. -/
  hC₁ : 4000 * (lo.D₂ + 1) ≤ pr.C₁
  /-- The ratio of the return times. -/
  hRs : 10 ≤ pr.Rs
  /-- The volume constant is positive. -/
  hcv : 0 < pr.cv
  /-- The volume constant is at most one. -/
  hcv' : pr.cv ≤ 1
  /-- `M` is large. -/
  h8 : 8 ≤ M
  /-- `log M` is at least one. -/
  hlog : 1 ≤ Real.log M
  /-- `(C_q + 1) log M` is a small power of `M`. -/
  hKM : (lo.Cq + 1) * Real.log M ≤ M ^ (1 / 4 : ℝ)
  /-- The upper constant of the cells is a small power of `M`. -/
  hκp : lo.κp ≤ M ^ (3 / 4 : ℝ)
  /-- The lower constants of the cells and of the weights. -/
  hρ : 1 / min lo.ρ₀ lo.κm ≤ M ^ (1 / 2 : ℝ)
  /-- The last ordinary time is below the last time. -/
  hTH : levelTime pr.C₁ pr.Rs M (lvJ pr M) ≤ lastTime M
  /-- The last time is large. -/
  hTl : Real.log M ≤ lastTime M
  /-- The weights at the ordinary levels are at most `M`. -/
  hU : ∀ j ≤ lvJ pr M, lvU pr M j ≤ M

/-- `χ` of the pre-return estimates: the upper bound of the cell masses. -/
def ordFailFloor_chi (lo : TrnLow) : ℝ := (max lo.Cm 0 + 1 / 4) ^ 2 * (lo.κp + 1) ^ 2

/-- The lower bound of the cell masses. -/
def ordFailFloor_clo (lo : TrnLow) : ℝ :=
  min ((1 - 1 / 4) ^ 2 * min lo.ρ₀ lo.κm ^ 2) (ordFailFloor_chi lo)

/-! ### Tested components -/

section Host

variable {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}

/-- At an ordinary level the tested components are the light components of the outstanding set. -/
theorem ord_tst_iff {ω : h.Ω} {j : ℕ} (hj : j ≤ lvJ pr M) {P : Finset (TileIndex h.N₁ h.N₂)} :
    h.Tst pr M ω j P ↔ (h.gdT pr M ω).Elig (h.failT pr M ω) j P :=
  ⟨fun H => ⟨H.1, H.2 (by omega)⟩, fun H => ⟨H.1, fun _ => H.2⟩⟩

/-- `M^{3/4} ≤ K ≤ M^{5/4}`. -/
theorem ord_K (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M) (hCq : 1 ≤ lo.Cq) :
    M ^ (3 / 4 : ℝ) ≤ h.K M ∧ h.K M ≤ M ^ (5 / 4 : ℝ) ∧
      M ≤ (lo.Cq + 1) * h.K M * Real.log M := by
  obtain ⟨hlog, h1, h2, -, -⟩ := ok.range.1
  have hM0 : 0 < M := by linarith [hr.h8]
  have hl0 : 0 < Real.log M := by linarith
  have h3 : M ≤ (lo.Cq + 1) * h.K M * Real.log M := (div_le_iff₀ hl0).1 h1
  refine ⟨?_, h2.trans ?_, h3⟩
  · have h4 : M ^ (3 / 4 : ℝ) * ((lo.Cq + 1) * Real.log M) ≤
        h.K M * ((lo.Cq + 1) * Real.log M) := by
      have h5 := mul_le_mul_of_nonneg_left hr.hKM (Real.rpow_nonneg hM0.le (3 / 4))
      rw [← Real.rpow_add hM0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one] at h5
      linarith
    exact le_of_mul_le_mul_right h4 (mul_pos (by linarith) hl0)
  · have h4 : lo.Cq + 1 ≤ M ^ (1 / 4 : ℝ) :=
      (le_mul_of_one_le_right (by linarith) hlog).trans hr.hKM
    refine (mul_le_mul_of_nonneg_right h4 hM0.le).trans (le_of_eq ?_)
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hM0, Real.rpow_one]

/-- The time of an ordinary return. -/
theorem ord_time (ok : h.OK lo pr e M) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ lvJ pr M) :
    tN h.R m = levelTime pr.C₁ pr.Rs M m ∧ tN h.R m = lvT pr M m := by
  have h1 := ok.nodes.1 m hm (by omega)
  exact ⟨h1.trans (ite_eq_left hmJ), h1⟩

/-- `C₁ log M ≤ T_j ≤ T_*`. -/
theorem ord_time_bd (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M) (hD₂ : 0 ≤ lo.D₂) {m : ℕ}
    (hm : 1 ≤ m) (hmJ : m ≤ lvJ pr M) :
    pr.C₁ * Real.log M ≤ tN h.R m ∧ tN h.R m ≤ lastTime M := by
  have hC : 0 ≤ pr.C₁ := by linarith [hr.hC₁]
  have hR : 1 ≤ pr.Rs := by linarith [hr.hRs]
  have hl : 0 ≤ Real.log M := by linarith [hr.hlog]
  rw [(ord_time ok hm hmJ).1]
  exact ⟨ordFloor_level_ge hC hR hl _, (ordFloor_level hC hR hl hmJ).trans hr.hTH⟩

/-- Supertiles that are not joined at level `m` have sites at distance more than `e^{10T_m}`. -/
theorem ord_far (ok : h.OK lo pr e M) (hlog : 1 ≤ Real.log M) (hM : 1 ≤ M)
    (hC₁ : 2 ≤ pr.C₁) (ω : h.Ω) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ lvJ pr M)
    {A B : TileIndex h.N₁ h.N₂} (hAB : A ≠ B)
    (hn : ¬ ((h.gdT pr M ω).act m).Adj A B) {x z : Site h.L} (hx : h.tile x = A)
    (hz : h.tile z = B) : Real.exp (10 * tN h.R m) < torusDist x z := by
  have hM0 : 0 < M := by linarith
  have hG : ¬ (h.Ga m).Adj A B := fun hc => hn (Or.inl hc)
  rcases hm.lt_or_eq' with hm2 | rfl
  · refine lt_of_not_ge fun hc => hG ((ok.edges.2.2 m hm2 A B).2 ⟨hAB, x, z, hx, hz, ?_⟩)
    rwa [← (ord_time ok hm hmJ).2]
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
      rw [(ord_time ok le_rfl hmJ).1, Real.rpow_def_of_pos hM0]
      congr 1
      simp [levelTime]
      ring
    have h9 : M ^ (10 * pr.C₁) ≤ M ^ (30 * pr.C₁) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    have h10 := mul_le_mul_of_nonneg_right h7 (hσ0.le.trans hσ)
    rw [h8]
    linarith

/-- Two different tested components of one level are separated. -/
theorem ord_sep (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M) (hD₂ : 0 ≤ lo.D₂) {ω : h.Ω}
    (hω : ω ∈ h.warm) {m : ℕ} (hm : 1 ≤ m) (hmJ : m ≤ lvJ pr M)
    {P Q : Finset (TileIndex h.N₁ h.N₂)} (hP : h.Tst pr M ω m P) (hQ : h.Tst pr M ω m Q)
    (hPQ : P ≠ Q) : Separated ((h.rs ω).supp P) ((h.rs ω).supp Q) (tN h.R m) := by
  intro x hx z hz
  have hres := (ok.resid ω hω).1
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.1 hz
  have hP1 : P ∈ comps ((h.gdT pr M ω).act m) ((h.gdT pr M ω).out (h.failT pr M ω) (m - 1)) :=
    hP.1
  have hQ1 : Q ∈ comps ((h.gdT pr M ω).act m) ((h.gdT pr M ω).out (h.failT pr M ω) (m - 1)) :=
    hQ.1
  have hAB : A ≠ B := by
    rintro rfl
    exact hPQ ((graphs_eq_compOf hP1 hA).symm.trans (graphs_eq_compOf hQ1 hB))
  refine ord_far ok hr.hlog (by linarith [hr.h8]) (by linarith [hr.hC₁]) ω hm hmJ hAB
    (fun hadj => hPQ ?_) ((hres A).2.2.1 x hxA) ((hres B).2.2.1 z hzB)
  rw [← graphs_eq_compOf hP1 hA, ← graphs_eq_compOf hQ1 hB,
    graphs_compOf_adj (graphs_subset hP1 hA) (graphs_subset hQ1 hB) hadj]

/-- A component that passed at level `m` is far from the components tested later. -/
theorem ord_passed (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M) (hD₂ : 0 ≤ lo.D₂) {ω : h.Ω}
    (hω : ω ∈ h.warm) {m j : ℕ} (hm : 1 ≤ m) (hmj : m < j) (hjJ : j ≤ lvJ pr M)
    {P Q : Finset (TileIndex h.N₁ h.N₂)} (hP : h.Tst pr M ω j P) (hQ : h.Tst pr M ω m Q)
    (hT : Tests h.R h.rs (lvθ pr M m) ω m Q) {x z : Site h.L} (hx : x ∈ (h.rs ω).supp Q)
    (hz : z ∈ (h.rs ω).supp P) : Real.exp (10 * tN h.R m) < torusDist x z := by
  have hres := (ok.resid ω hω).1
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hQ1 : Q ∈ comps ((h.gdT pr M ω).act (k + 1)) ((h.gdT pr M ω).out (h.failT pr M ω) k) :=
    hQ.1
  have hP1 : P ∈ comps ((h.gdT pr M ω).act j) ((h.gdT pr M ω).out (h.failT pr M ω) (j - 1)) :=
    hP.1
  have hL := hQ.2 (by omega)
  have hgone : ∀ y ∈ Q, y ∉ (h.gdT pr M ω).out (h.failT pr M ω) (k + 1) := by
    intro y hy hc
    rw [(h.gdT pr M ω).graphs_mem_out_succ, graphs_eq_compOf hQ1 hy] at hc
    exact hc.2.elim (fun h1 => h1 hL) fun h1 => h1 hT
  have hBout : B ∈ (h.gdT pr M ω).out (h.failT pr M ω) (k + 1) :=
    (h.gdT pr M ω).graphs_out_anti _ (by omega : k + 1 ≤ j - 1) (graphs_subset hP1 hB)
  have hAB : A ≠ B := fun hc => hgone A hA (hc ▸ hBout)
  refine ord_far ok hr.hlog (by linarith [hr.h8]) (by linarith [hr.hC₁]) ω hm (by omega) hAB
    (fun hadj => ?_) ((hres A).2.2.1 x hxA) ((hres B).2.2.1 z hzB)
  have hAout := graphs_subset hQ1 hA
  have hBk := (h.gdT pr M ω).graphs_out_anti (h.failT pr M ω) (Nat.le_succ k) hBout
  have hBQ : B ∈ Q := by
    rw [← graphs_eq_compOf hQ1 hA, ← graphs_compOf_adj hAout hBk hadj]
    exact graphs_self_mem _ hBk
  exact hgone B hBQ hBout

/-- The change of a component tested at an ordinary level is an ordinary component of rank at most
`r_h`. -/
theorem ord_comp (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M) {ω : h.Ω} (hω : ω ∈ h.warm)
    {m : ℕ} (hmJ : m ≤ lvJ pr M) {P : Finset (TileIndex h.N₁ h.N₂)} (hP : h.Tst pr M ω m P)
    (hrk : (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M m ∧
      (h.rs ω).D P = (h.rs ω).Δ P) :
    OrdComp ((h.rs ω).Δ P) ((h.rs ω).supp P) ⌊pathRank (cPath pr) pr.C₁ pr.Rs M m⌋₊
      (M ^ (lo.D₂ + 2)) := by
  have hL := hP.2 (by omega)
  refine ordFloor_ordComp (ok.resid ω hω).1 (by linarith [hr.h8]) (hL.1 hmJ) hL.2 ?_
    (hrk.2 ▸ hrk.1)
  change 2 * lvU pr M m ≤ M ^ 2
  nlinarith [hr.hU m hmJ, hr.h8]

/-! ### The state at a return -/

/-- The incoming trace at the return `i + 1` is the state of the reference matrix there. -/
theorem ord_dR (ok : h.OK lo pr e M) (ω : h.Ω) (i : ℕ) :
    h.dR ω (i + 1) = stateData' ((h.R.leg i).H0 ω) 0 (1 / h.K M)
      (((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2, tN h.R (i + 1)) := by
  have hkk : ∀ j, (h.R.leg j).k₀ = h.R.ret j := ok.coh.2.1
  have hsame := ok.coh.2.2.1
  have hγi : ∀ j, (h.R.leg j).γ = 1 / h.K M := fun j => (hsame j).2.1.trans ok.scale.2
  have hEi : ∀ j, (h.R.leg j).E = 0 := fun j => (hsame j).1.trans ok.scale.1
  have hgi : ∀ j, (h.R.leg j).g = (h.R.leg 0).g := fun j => (hsame j).2.2.2.1
  have hret : h.R.ret i < h.R.ret (i + 1) := ok.coh.1 (Nat.lt_succ_self _)
  have ht : (h.R.leg i).t (h.R.ret (i + 1) - h.R.ret i) = tN h.R (i + 1) := by
    unfold Run.t
    rw [hgi, hkk, Nat.add_sub_cancel' hret.le]
    rfl
  unfold TrnHost.dR LegRun.datAt Run.dat
  rw [Nat.add_sub_cancel, hEi, hγi, ht]

/-- §34.2 at an ordinary return: the estimates of the run give the hypotheses of the transfer
(10.9)–(10.12) for the accepted components, with the reference matrix at the return. -/
theorem ord_state (hlo : lo.OK) (hr : OrdFailFloor_Row lo pr M) (ok : h.OK lo pr e M) {ω : h.Ω}
    (hω : ω ∈ h.warm)
    (hrk : ∀ m, 1 ≤ m → m ≤ lvJ pr M → ∀ P, h.Tst pr M ω m P →
      (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M m ∧
        (h.rs ω).D P = (h.rs ω).Δ P)
    {i : ℕ} (hiJ : i + 1 ≤ lvJ pr M)
    (hRet : RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms
      lo.ρ₀ lo.κm (i + 1)) :
    ∃ Δc Sc, TransferHyp (h.Href ω i (h.R.ret (i + 1))) 0 (h.dR ω (i + 1)) (h.cg (i + 1))
        (h.R.Δacc i ω) Δc Sc lo.κm lo.κp (ordFailFloor_clo lo) (ordFailFloor_chi lo) pr.k
        (fun _ => pr.H₁) lo.gp.q pr.H₂ pr.H₂ (1 / 200) pr.τ pr.α (tN h.R (i + 1))
        ((h.dR ω (i + 1)).m ^ (2 * lo.D₂))
        (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ)) ∧
      (1 ≤ (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ)) ∨
        (2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ : ℝ) = 0 ∧ h.R.Δacc i ω = 0)) := by
  obtain ⟨⟨hq, -, -, hκm, hκm4, hκp, hρ, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩, -⟩ := hlo
  obtain ⟨-, hH₁, hτ, hτ', hα, hα', hH₂, hC₁, hRs, -, -, h8, hlog, -, hκpM, hρM, -, hlogT, -⟩ :=
    id hr
  have hρ₁ : 0 < min lo.ρ₀ lo.κm ∧ min lo.ρ₀ lo.κm ≤ lo.κm := ⟨lt_min hρ hκm, min_le_right _ _⟩
  have hCm : 0 ≤ max lo.Cm 0 := le_max_right _ _
  have hατ : pr.α ≤ pr.τ / 100 :=
    hα'.trans (div_le_div_of_nonneg_left hτ.le (by norm_num) (by norm_num))
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨hK34, hKM, -⟩ := ord_K ok hr hCq
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hKhalf : M ^ (1 / 2 : ℝ) ≤ h.K M :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans hK34
  have hm : 1 ≤ i + 1 := by omega
  obtain ⟨hTge, hTle⟩ := ord_time_bd ok hr (by linarith) hm hiJ
  rw [show h.Href ω i (h.R.ret (i + 1)) = respHam' ((h.R.leg i).H0 ω)
    ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 from rfl]
  have hd := ord_dR ok ω i
  set T := tN h.R (i + 1) with hTdef
  have hvol : 100 * lastTime M ≤ pVol h.L := ok.vol.2
  have hC₁T : 4000 * (lo.D₂ + 1) * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right hC₁ (by linarith)).trans hTge
  have h4T : 4 * Real.log M ≤ T :=
    (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4000 * (lo.D₂ + 1))
      (by linarith)).trans hC₁T
  have hT1 : 1 ≤ T := by linarith
  set H0 := (h.R.leg i).H0 ω with hH0def
  set Z := ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 with hZdef
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hsymi : RealSym H0 := (hH i).2.1.2 ω
  have hγ0 : (0 : ℝ) < 1 / h.K M := one_div_pos.2 hK0
  have hγ1 : 1 / h.K M ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hγinv : 1 / (1 / h.K M) = h.K M := one_div_one_div _
  have hell : Spatial.ellAt (1 / (1 / h.K M)) T = h.K M * Real.exp (T / 2) := by
    rw [hγinv]
    rfl
  have hexp2 : M ^ (2 : ℝ) ≤ Real.exp (T / 2) := ordFloor_exp_log hM0 (by linarith)
  have hdiam : lo.κp * Spatial.ellAt (1 / (1 / h.K M)) T ≤ Real.exp T := by
    rw [hell]
    have h1 : lo.κp * h.K M ≤ Real.exp (T / 2) := by
      refine (mul_le_mul hκpM hKM hK0.le (Real.rpow_nonneg hM0.le _)).trans
        (le_trans (le_of_eq ?_) hexp2)
      rw [← Real.rpow_add hM0]
      norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (T / 2)).le
    rw [← Real.exp_add, add_halves] at h2
    linarith
  set P := h.K M ^ (2 * lo.D₂) with hPdef
  have hmax : max (2 * lo.D₂) 1 = 2 * lo.D₂ := max_eq_left (by linarith)
  have hP1 : 1 ≤ P := Real.one_le_rpow hK1 (by linarith)
  have hch : Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * pr.τ * T)) ^ 2 *
      (P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T))) ≤ 1 := by
    have hτT : 0 ≤ pr.τ * T := mul_nonneg hτ.le (by linarith)
    have hαT : 0 ≤ pr.α * T := mul_nonneg hα.le (by linarith)
    have e1 : P + P ^ 2 * Real.exp (5 * pr.τ * T) ≤ 2 * (P ^ 2 * Real.exp (5 * pr.τ * T)) := by
      have : P ≤ P ^ 2 * Real.exp (5 * pr.τ * T) :=
        (le_self_pow₀ hP1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (by linarith)))
      linarith
    have e2 : P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T)) ≤
        2 * (P * Real.exp (pr.α * T)) := by
      have h1 : Real.exp (-(1 / 200 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : 1 ≤ P * Real.exp (pr.α * T) :=
        one_le_mul_of_one_le_of_one_le hP1 (Real.one_le_exp hαT)
      linarith
    have e3 : 8 * P ^ 5 ≤ Real.exp (T / 250) := by
      have h1 : P ^ 5 ≤ M ^ (25 / 2 * lo.D₂) := by
        have h0 : P ≤ (M ^ (5 / 4 : ℝ)) ^ (2 * lo.D₂) :=
          Real.rpow_le_rpow hK0.le hKM (by linarith)
        refine (pow_le_pow_left₀ (by linarith) h0 5).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, ← Real.rpow_mul hM0.le]
        congr 1
        push_cast
        ring
      have h2 : 8 * M ^ (25 / 2 * lo.D₂) ≤ M ^ (25 / 2 * lo.D₂ + 1) := by
        rw [Real.rpow_add hM0, Real.rpow_one, mul_comm (M ^ (25 / 2 * lo.D₂))]
        exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hM0.le _)
      have h3 : M ^ (25 / 2 * lo.D₂ + 1) ≤ Real.exp (T / 250) := by
        refine ordFloor_exp_log hM0 ?_
        have := mul_le_mul_of_nonneg_right
          (by linarith : 250 * (25 / 2 * lo.D₂ + 1) ≤ 4000 * (lo.D₂ + 1))
          (by linarith : (0 : ℝ) ≤ Real.log M)
        linarith
      linarith
    have e4 : -(1 / 200 * T) + 10 * (pr.τ * T) + pr.α * T ≤ -(T / 250) := by
      have h1 : pr.τ ≤ 1 / 40000 := hτ'.trans (min_le_left _ _)
      have h2 : pr.α ≤ 1 / 40000 := by
        refine hα'.trans (le_trans (div_le_self hτ.le (by norm_num)) h1)
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ T)
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ T)
      linarith
    calc Real.exp (-(1 / 200 * T)) * (P + P ^ 2 * Real.exp (5 * pr.τ * T)) ^ 2 *
          (P * Real.exp (pr.α * T) + Real.exp (-(1 / 200 * T)))
        ≤ Real.exp (-(1 / 200 * T)) * (2 * (P ^ 2 * Real.exp (5 * pr.τ * T))) ^ 2 *
          (2 * (P * Real.exp (pr.α * T))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e1 2)
            (Real.exp_pos _).le) e2 (by positivity) (by positivity)
      _ = 8 * P ^ 5 * Real.exp (-(1 / 200 * T) + 10 * (pr.τ * T) + pr.α * T) := by
          have h1 : Real.exp (5 * pr.τ * T) ^ 2 = Real.exp (10 * (pr.τ * T)) := by
            rw [← Real.exp_natCast_mul]
            congr 1
            push_cast
            ring
          rw [Real.exp_add, Real.exp_add, ← h1]
          ring
      _ ≤ 8 * P ^ 5 * Real.exp (-(T / 250)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e4) (by positivity)
      _ ≤ Real.exp (T / 250) * Real.exp (-(T / 250)) :=
          mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hρℓ : 1 ≤ min lo.ρ₀ lo.κm * Spatial.ellAt (1 / (1 / h.K M)) T := by
    rw [hell, mul_comm]
    refine (div_le_iff₀ hρ₁.1).1 (hρM.trans (hKhalf.trans ?_))
    exact le_mul_of_one_le_right hK0.le (Real.one_le_exp (by linarith))
  have hℓl : Spatial.ellAt (1 / (1 / h.K M)) T ≤ (h.L : ℝ) := by
    rw [hell]
    have hL : (0 : ℝ) < h.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h.L)
    have hp : pVol h.L = 1 + 2 * Real.log h.L := by
      unfold pVol
      rw [Real.log_pow]
      norm_num
    have h1 : Real.log (h.K M) ≤ 5 / 4 * Real.log M := by
      rw [← Real.log_rpow hM0]
      exact Real.log_le_log hK0 hKM
    have h2 : Real.log (h.K M) + T / 2 ≤ Real.log h.L := by linarith
    calc h.K M * Real.exp (T / 2) = Real.exp (Real.log (h.K M) + T / 2) := by
          rw [Real.exp_add, Real.exp_log hK0]
      _ ≤ Real.exp (Real.log h.L) := Real.exp_le_exp.2 h2
      _ = h.L := Real.exp_log hL
  have hHR : HopRange H0 ((1 / (1 / h.K M)) ^ (2 * lo.D₂)) := by
    rw [hγinv]
    exact ok.hop i ω
  have hcomp := ok.comp.2.2 (i + 1) hm (by omega)
  simp only [Nat.add_sub_cancel] at hcomp
  obtain ⟨hnc, hcP⟩ := hcomp
  have hindex : ∀ c < h.R.nc i, ∃ Q : Finset (TileIndex h.N₁ h.N₂),
      (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) Q : ℕ) = c := by
    intro c hc
    rw [hnc] at hc
    exact ⟨(Fintype.equivFin _).symm ⟨c, hc⟩, by rw [Equiv.apply_symm_apply]⟩
  have hKpol : M ^ (lo.D₂ + 2) ≤ P := by
    refine (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : lo.D₂ + 2 ≤
      3 / 4 * (2 * lo.D₂))).trans ?_
    rw [Real.rpow_mul hM0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hK34 (by linarith)
  set r := ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊ with hrdef
  have hOC : ∀ c < h.R.nc i, OrdComp (h.R.comp i c ω) (h.R.supp i c ω) r P := by
    intro c hc
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨c1, c2, -⟩ := hcP Q ω
    rw [hQ] at c1 c2
    rw [c1, c2]
    split_ifs with he
    · have he' := (ord_tst_iff hiJ).2 he
      exact ordFloor_ordComp_mono (ord_comp ok hr hω hiJ he' (hrk _ hm hiJ Q he')) hKpol
    · exact ordFloor_ordComp_zero r (by linarith)
  have hsepc : ∀ c c', c < h.R.nc i → c' < h.R.nc i → c ≠ c' →
      Separated (h.R.supp i c ω) (h.R.supp i c' ω) T := by
    intro c c' hc hc' hne
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨Q', hQ'⟩ := hindex c' hc'
    obtain ⟨-, c2, -⟩ := hcP Q ω
    obtain ⟨-, c2', -⟩ := hcP Q' ω
    rw [hQ] at c2
    rw [hQ'] at c2'
    rw [c2, c2']
    split_ifs with he he'
    · refine ord_sep ok hr (by linarith) hω hm hiJ ((ord_tst_iff hiJ).2 he)
        ((ord_tst_iff hiJ).2 he') fun hc => hne ?_
      rw [← hQ, ← hQ', hc]
    all_goals first
      | exact fun x hx => absurd hx (Finset.notMem_empty x)
      | exact fun x _ z hz => absurd hz (Finset.notMem_empty z)
  have hθ : lvθ pr M (i + 1) = pr.τ := ite_eq_left hiJ
  have hacc : ∀ c < h.R.nc i, (h.R.acc i c ω ↔ ∀ x, InverseTests
      (stateData' H0 0 (1 / h.K M) (Z, T)) (h.R.comp i c ω)
      (h.R.supp i c ω) x (Real.exp (5 * pr.τ * T)) (Real.exp (-(2 * pr.τ * T)))) := by
    intro c hc
    obtain ⟨Q, hQ⟩ := hindex c hc
    obtain ⟨-, -, c3⟩ := hcP Q ω
    have hd' : h.R.datAt ω i (h.R.ret (i + 1)) = stateData' H0 0 (1 / h.K M) (Z, T) := hd
    rw [hQ, hd', hθ] at c3
    exact c3
  have hcg : (h.cg (i + 1)).Comparable lo.κm lo.κp (Spatial.ellAt (1 / (1 / h.K M)) T) := by
    rw [hγinv]
    exact (ok.cells (i + 1)).1
  have hY : 0 < h.Y := hcq.trans_le ok.range.2.1
  have hymm : (1 : ℝ) ≤ h.ms.im := by
    unfold CenHost.ms
    rw [Complex.div_ofReal_im]
    exact le_of_eq (div_self hY.ne').symm
  have hmC : ‖h.ms‖ ≤ max lo.Cm 0 := (ok.entrance ω hω).1.2.2.1.1.trans (le_max_left _ _)
  have hd'' : h.R.datAt ω i (h.R.ret (i + 1)) = stateData' H0 0 (1 / h.K M) (Z, T) := hd
  unfold RetGood at hRet
  simp only [Nat.add_sub_cancel, hd''] at hRet
  obtain ⟨hUG, hEmp, hsrc⟩ := hRet
  obtain ⟨-, ⟨Δc, Sc, hTH⟩, hκ2⟩ := uniform_transferHyp lo.κm lo.κp (min lo.ρ₀ lo.κm) 1
    (max lo.Cm 0) (2 * lo.D₂)
    ⟨hκm, hκm4, hκp⟩ hρ₁ le_rfl hCm pr.k (fun _ => pr.H₁) lo.gp.q pr.H₂ pr.H₂ pr.τ pr.α hτ hα
    hατ h.L H0 0 (1 / h.K M) T Z (h.cg (i + 1)) (h.R.nc i) r (fun c => h.R.comp i c ω)
    (fun c => h.R.supp i c ω) (fun c => h.R.acc i c ω) h.ms lo.ρ₀ hsymi hγ0 hγ1 hT1 hdiam
    (by rw [hγinv, hmax]; exact hch) hρℓ hℓl hHR
    (fun c hc => by rw [hγinv]; exact hOC c hc) hsepc hacc hcg hymm hmC hUG hEmp hsrc
  rw [hmax] at hTH
  have hΔsum : ∀ (inst : DecidablePred fun c => h.R.acc i c ω),
      (∑ c ∈ @Finset.filter ℕ (fun c => h.R.acc i c ω) inst (Finset.range (h.R.nc i)),
        h.R.comp i c ω) = h.R.Δacc i ω := by
    intro inst
    unfold LegRun.Δacc
    congr
  rw [hΔsum] at hTH
  rw [hΔsum] at hκ2
  rw [hd]
  exact ⟨Δc, Sc, hTH, hκ2⟩

end Host

/-! ### Across a return -/

/-- (10.22) across an ordinary return, for the columns on a set far from the accepted components:
the constants are fixed before `C₁`. -/
private theorem ordFloor_jump (lo : TrnLow) (hlo : lo.OK) (k : ℕ) (hk : 600 ≤ k)
    {H₁ τ α H₂ : ℝ} (hH₁ : 1 ≤ H₁) (hτ : 0 < τ)
    (hτ' : τ ≤ min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15)))) (hα : 0 < α)
    (hα' : α ≤ τ / 10 ^ 5) (hH₂ : 1 ≤ H₂) :
    ∃ δ s Clog m₀ : ℝ, 0 < δ ∧ 0 < s ∧ ∀ (pr : CenPar) (e M : ℝ) (h : TrnHost),
      h.OK lo pr e M → pr.k = k → pr.H₁ = H₁ → pr.τ = τ → pr.α = α → pr.H₂ = H₂ →
      OrdFailFloor_Row lo pr M → 3 * Clog ≤ pr.C₁ → m₀ ≤ M ^ (1 / 2 : ℝ) →
      (∀ m, 1 ≤ m → m ≤ lvJ pr M →
        2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M m⌋₊ : ℝ) ≤ s * h.K M) →
      ∀ ω ∈ h.warm, (∀ m, 1 ≤ m → m ≤ lvJ pr M → ∀ P, h.Tst pr M ω m P →
        (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M m ∧
          (h.rs ω).D P = (h.rs ω).Δ P) →
      ∀ i, i + 1 ≤ lvJ pr M →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms
        lo.ρ₀ lo.κm (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      ∀ (md : ℕ) (S : Matrix (Site h.L) (Fin md) ℝ) (U : Finset (Site h.L)),
      (∀ x, x ∉ U → ∀ a, S x a = 0) →
      (∀ Q, h.Tst pr M ω (i + 1) Q → Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) Q →
        ∀ x ∈ (h.rs ω).supp Q, ∀ u ∈ U, Real.exp (8 * tN h.R (i + 1)) ≤ torusDist x u) →
      JumpClose h.R S δ i ω := by
  have hlo' := hlo
  obtain ⟨⟨hq, -, -, hκm, hκm4, hκp, hρ, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, -⟩, -⟩ := hlo
  have hκ : 0 < lo.κm ∧ lo.κm ≤ lo.κp := ⟨hκm, by linarith⟩
  have hρ₁ : 0 < min lo.ρ₀ lo.κm := lt_min hρ hκm
  have hCm : 0 ≤ max lo.Cm 0 := le_max_right _ _
  have hchi : 0 < ordFailFloor_chi lo :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  have hclo : 0 < ordFailFloor_clo lo := lt_min (mul_pos (by norm_num) (pow_pos hρ₁ 2)) hchi
  have hτb : τ ≤ min ((1 / 200 : ℝ) / 200) (1 / (1000 * ((k : ℝ) + 15))) :=
    le_min ((hτ'.trans (min_le_left _ _)).trans_eq (by norm_num)) (hτ'.trans (min_le_right _ _))
  have hατ : α ≤ τ / 100 :=
    hα'.trans (div_le_div_of_nonneg_left hτ.le (by norm_num) (by norm_num))
  obtain ⟨δ, s, Clog, m₀, hδ, hs, htr⟩ := transfer_locality lo.κm lo.κp
    (ordFailFloor_clo lo) (ordFailFloor_chi lo) hκ ⟨hclo, min_le_right _ _⟩ k (fun _ => H₁)
    (by omega) monotone_const (fun _ => hH₁) lo.gp.q H₂ H₂ (1 / 200) τ α (2 * lo.D₂) 1
    (by rw [hq]; norm_num) (by rw [hq]; norm_num) (by linarith) (by linarith) (by norm_num)
    le_rfl hτ hτb hα hατ (by linarith) one_pos le_rfl
  refine ⟨δ, s, Clog, m₀, hδ, hs, ?_⟩
  intro pr e M h ok hk' hH₁' hτ'' hα'' hH₂' hr hClog hm₀ hrank ω hω hrk i hiJ hRet hguard md S U
    hS hsep
  subst hk' hH₁' hτ'' hα'' hH₂'
  obtain ⟨Δc, Sc, hTH, hκ2⟩ := ord_state hlo' hr ok hω hrk hiJ hRet
  have hM1 : 1 ≤ M := by linarith [hr.h8]
  have hM0 : 0 < M := by linarith
  have hlog := hr.hlog
  obtain ⟨hK34, hKM, -⟩ := ord_K ok hr hCq
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1 (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hKhalf : M ^ (1 / 2 : ℝ) ≤ h.K M :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans hK34
  have hm : 1 ≤ i + 1 := by omega
  obtain ⟨hTge, hTle⟩ := ord_time_bd ok hr (by linarith) hm hiJ
  have hd := ord_dR ok ω i
  rw [show h.Href ω i (h.R.ret (i + 1)) = respHam' ((h.R.leg i).H0 ω)
    ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 from rfl] at hTH
  set T := tN h.R (i + 1) with hTdef
  have hvol : 100 * lastTime M ≤ pVol h.L := ok.vol.2
  have hT1 : 1 ≤ T := by nlinarith [hr.hC₁]
  set H0 := (h.R.leg i).H0 ω with hH0def
  set Z := ((h.R.leg i).st ω (h.R.ret (i + 1) - h.R.ret i)).2 with hZdef
  have hkk : ∀ j, (h.R.leg j).k₀ = h.R.ret j := ok.coh.2.1
  have hsame := ok.coh.2.2.1
  have hγi : ∀ j, (h.R.leg j).γ = 1 / h.K M := fun j => (hsame j).2.1.trans ok.scale.2
  have hEi : ∀ j, (h.R.leg j).E = 0 := fun j => (hsame j).1.trans ok.scale.1
  have hgi : ∀ j, (h.R.leg j).g = (h.R.leg 0).g := fun j => (hsame j).2.2.2.1
  set d := h.dR ω (i + 1) with hddef
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hsym1 : RealSym ((h.R.leg (i + 1)).H0 ω) := (hH (i + 1)).2.1.2 ω
  have hγ0 : (0 : ℝ) < 1 / h.K M := one_div_pos.2 hK0
  set Δ := h.R.Δacc i ω with hΔdef
  have hnext : (h.R.leg (i + 1)).H0 ω = H0 + Δ := ok.coh.2.2.2.2.1 i ω
  have hz : (h.R.leg (i + 1)).z₀ ω = Z := ok.coh.2.2.2.2.2 i ω
  have hZ1 : ((h.R.leg (i + 1)).st ω 0).2 = Z := by
    rw [← hz]
    rfl
  have ht1 : (h.R.leg (i + 1)).t 0 = T := by
    unfold Run.t
    rw [hgi, hkk, Nat.add_zero]
    rfl
  set ds := stateData' (H0 + Δ) 0 (1 / h.K M) (Z, T) with hdsdef
  have hds : (h.R.leg (i + 1)).dat ω 0 = ds := by
    unfold Run.dat
    rw [hnext, hEi, hγi, hZ1, ht1]
  have hmem : (Z, T) ∈ rootDomain' (H0 + Δ) 0 (1 / h.K M) := by
    have h1 := hguard.1
    rw [hnext, hEi, hγi, hZ1] at h1
    have h2 : gridTime (h.R.leg (i + 1)).g ((h.R.leg (i + 1)).k₀ + 0) = T := ht1
    rwa [h2] at h1
  obtain ⟨-, -, hroot, hG, -⟩ := dynGenR_state (H0 + Δ) 0 (1 / h.K M) Z T (hnext ▸ hsym1) hγ0
    hmem
  have hresp : respHam' (H0 + Δ) Z = respHam' H0 Z + Δ := by
    unfold respHam'
    abel
  rw [hresp] at hroot hG
  have hdβ : d.β = ds.β := by
    rw [hd]
    exact Eq.trans (b := remVar (1 / h.K M) T) rfl rfl
  have hdmm : d.m = ds.m := by
    rw [hd]
    exact Eq.trans (b := 1 / (1 / h.K M)) rfl rfl
  have hres : ds = restored (respHam' H0 Z) Δ 0 d ds.ν := by
    unfold restored
    rw [hdβ, hdmm]
    change (⟨ds.m, ds.β, ds.G, ds.ν⟩ : RespData h.L) = _
    congr 1
  have hdm : d.m = h.K M := by rw [hd]; exact one_div_one_div _
  have hTp : T ≤ pVol h.L / 100 := by linarith
  have hClogT : Clog * Real.log (Real.exp 1 * d.m) ≤ T := by
    rw [hdm, Real.log_mul (Real.exp_pos 1).ne' hK0.ne', Real.log_exp]
    have h1 : Real.log (h.K M) ≤ 5 / 4 * Real.log M := by
      rw [← Real.log_rpow hM0]
      exact Real.log_le_log hK0 hKM
    have h2 : 0 ≤ Real.log (h.K M) := Real.log_nonneg hK1
    rcases le_or_gt Clog 0 with hc | hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hc (by linarith)).trans (by linarith)
    · have h3 := mul_le_mul_of_nonneg_left (show 1 + Real.log (h.K M) ≤ 3 * Real.log M by
        linarith) hc.le
      have h4 := mul_le_mul_of_nonneg_right hClog (show 0 ≤ Real.log M by linarith)
      linarith
  have hrest : ∀ x z u, (Δ x z ≠ 0 ∨ Δ z x ≠ 0) → u ∈ U → Real.exp (8 * T) ≤ torusDist x u := by
    intro x z u h1 hu
    have hcomp := ok.comp.2.2 (i + 1) hm (by omega)
    simp only [Nat.add_sub_cancel] at hcomp
    obtain ⟨hnc, hcP⟩ := hcomp
    have key : ∀ a b, Δ a b ≠ 0 → ∃ Q, h.Tst pr M ω (i + 1) Q ∧
        Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) Q ∧
        a ∈ (h.rs ω).supp Q ∧ b ∈ (h.rs ω).supp Q := by
      intro a b hab
      classical
      rw [hΔdef] at hab
      unfold LegRun.Δacc at hab
      rw [Matrix.sum_apply] at hab
      obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      rw [Finset.mem_filter, Finset.mem_range] at hc
      obtain ⟨Q, hQ⟩ : ∃ Q : Finset (TileIndex h.N₁ h.N₂),
          (Fintype.equivFin (Finset (TileIndex h.N₁ h.N₂)) Q : ℕ) = c := by
        have hc1 := hc.1
        rw [hnc] at hc1
        exact ⟨(Fintype.equivFin _).symm ⟨c, hc1⟩, by rw [Equiv.apply_symm_apply]⟩
      obtain ⟨c1, c2, c3⟩ := hcP Q ω
      rw [hQ] at c1 c2 c3
      by_cases he : (h.gdT pr M ω).Elig (fun i Q => ¬ Tests h.R h.rs (lvθ pr M i) ω i Q)
        (i + 1) Q
      swap
      · rw [c1, ite_eq_right he] at hne
        exact absurd rfl hne
      have he' := (ord_tst_iff hiJ).2 he
      have h3 := c3.1 hc.2
      rw [c1, c2, ite_eq_left he, ite_eq_left he] at h3
      refine ⟨Q, he', h3, ?_⟩
      rw [c1, ite_eq_left he] at hne
      by_contra hcon
      exact hne ((ord_comp ok hr hω hiJ he' (hrk _ hm hiJ Q he')).1.1 a b (not_and_or.1 hcon))
    obtain ⟨Q, hQ, hT, hx⟩ : ∃ Q, h.Tst pr M ω (i + 1) Q ∧
        Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) Q ∧ x ∈ (h.rs ω).supp Q := by
      rcases h1 with h1 | h1
      · obtain ⟨c, hc, hac, hx, -⟩ := key x z h1
        exact ⟨c, hc, hac, hx⟩
      · obtain ⟨c, hc, hac, -, hx⟩ := key z x h1
        exact ⟨c, hc, hac, hx⟩
    exact hsep Q hQ hT x hx u hu
  obtain ⟨-, -, hv⟩ := htr h.L (respHam' H0 Z) Δ 0 d (h.cg (i + 1)) Δc Sc T
    (2 * ⌊pathRank (cPath pr) pr.C₁ pr.Rs M (i + 1)⌋₊) U ds.ν
    (by rw [hdm]; exact hm₀.trans hKhalf) hClogT hTp
    (by rw [hdm, one_mul]; exact ok.vol.1.trans (mul_le_of_le_one_left hK0.le hr.hcv'))
    hTH (ok.cells (i + 1)).2.1 (ok.cells (i + 1)).2.2 hκ2
    (by rw [hdm, div_le_iff₀ hK0]; exact hrank (i + 1) hm hiJ) hrest (by rw [hdβ]; exact hroot)
  have hlen : legLen h.R i = h.R.ret (i + 1) - h.R.ret i := rfl
  have hd' : (h.R.leg i).dat ω (legLen h.R i) = d := rfl
  have hend : legEnd h.R i = T := rfl
  unfold JumpClose
  dsimp only
  intro θ
  rw [hd', hds, hend]
  have hvθ := hv (colVec S θ) fun a ha => by
    have haU : a ∉ U := fun hc => by
      have := ha a hc
      rw [torusDist_self] at this
      have h0 : (0 : ℝ) < Real.exp (8 * T) / 8 := by positivity
      simp only [Nat.cast_zero] at this
      linarith
    unfold colVec
    rw [Complex.ofReal_eq_zero]
    change ∑ j, S a j * θ j = 0
    exact Finset.sum_eq_zero fun j _ => by rw [hS a haU j, zero_mul]
  rw [← hres] at hvθ
  have hmass : ∀ (f : RespData h.L), 0 ≤ f.β → 0 ≤ f.m → ∀ a, 0 ≤ f.mass a := fun f h1 h2 a =>
    mul_nonneg (div_nonneg h1 h2) (sq_nonneg _)
  have hβ0 : 0 ≤ ds.β := mul_nonneg hγ0.le (Real.exp_pos _).le
  have hm00 : 0 ≤ d.m := by rw [hdm]; exact hK0.le
  refine ⟨hvθ.1, ?_⟩
  refine ordFloor_fourth d.mass ds.mass (hmass d (hdβ ▸ hβ0) hm00) (hmass ds hβ0 (hdmm ▸ hm00)) _ _
    (B := Real.exp (-(δ * Real.exp T)) * Real.sqrt (l2sq (colVec S θ)))
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) ?_
  refine hvθ.2.trans (le_of_eq ?_)
  have hl0 : 0 ≤ l2sq (colVec S θ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, show Real.sqrt (l2sq (colVec S θ)) ^ 4 =
    (Real.sqrt (l2sq (colVec S θ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hl0]

/-! ### Short paths -/

/-- The path of a start, a direction and a list of steps. -/
def ordFailFloor_walk {L k : ℕ} (x : Site L) (σ : ZMod L) (c : Fin k → Fin 4) : ℕ → Site L
  | 0 => x
  | m + 1 => ordFailFloor_walk x σ c m +
      (if hm : m < k then ![(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)] (c ⟨m, hm⟩) else 0)

/-- There are at most `2V4^k` short paths of `k` sites. -/
private theorem ordFloor_count {L : ℕ} [NeZero L] (k : ℕ) :
    {p : Fin k → Site L | IsShortPath p}.ncard ≤ L ^ 2 * 2 * 4 ^ k := by
  classical
  let f : Site L × Bool × (Fin k → Fin 4) → Fin k → Site L := fun q i =>
    ordFailFloor_walk q.1 (if q.2.1 then 1 else -1) q.2.2 i
  have hsub : {p : Fin k → Site L | IsShortPath p} ⊆ Set.range f := by
    rintro p ⟨σ, hσ, hp⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨((0, 0), true, Fin.elim0), funext fun i => i.elim0⟩
    have hstep : ∀ m : Fin k, ∃ a : Fin 4, ∀ h : (m : ℕ) + 1 < k,
        p ⟨m + 1, h⟩ - p m = ![(σ, 0), (2 * σ, 0), (σ, 1), (σ, -1)] a := by
      intro m
      by_cases h : (m : ℕ) + 1 < k
      swap
      · exact ⟨0, fun h' => absurd h' h⟩
      have h1 := hp m h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h1 | h1 | h1 | h1
      · exact ⟨0, fun _ => h1⟩
      · exact ⟨1, fun _ => h1⟩
      · exact ⟨2, fun _ => h1⟩
      · exact ⟨3, fun _ => h1⟩
    choose c hc using hstep
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (1 : ZMod L) else -1) = σ := by
      rcases hσ with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    refine ⟨(p ⟨0, hk⟩, b, c), funext fun i => ?_⟩
    obtain ⟨m, hm⟩ := i
    change ordFailFloor_walk (p ⟨0, hk⟩) (if b then 1 else -1) c m = p ⟨m, hm⟩
    rw [hb]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ordFailFloor_walk, ih (by omega), dite_eq_left (by omega : m < k), ← hc ⟨m, by omega⟩ hm]
      abel
  refine (Set.ncard_le_ncard hsub (Set.finite_range f)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- A source of the warm start whose columns keep a floor gives the space on the path. -/
private theorem ordFloor_space {L : ℕ} [NeZero L] {d₀ d : RespData L} {kk : ℕ} {p : Fin kk → Site L}
    {q : Src L kk} {B dm dm' lam : ℝ} (hq : SrcIn d₀ p B dm q) (hdm : dm' ≤ dm)
    (hk : ∀ θ, Real.exp (-lam) * l2sq (colVec q.1 θ) ≤ Rq d (colVec q.1 θ)) :
    PathSpace d p dm' lam := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := hq
  refine ⟨LinearMap.range q.1.mulVecLin, ?_, hdm.trans (h6.trans ?_), ?_⟩
  · rintro _ ⟨θ, rfl⟩ z hz
    have h7 : ∀ j, q.1 z j = 0 := h1 z fun i hi => hz <|
      Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    simp [mulVec, dotProduct, h7]
  · have h7 : (srcGram d₀ q.1).rank ≤ q.1.rank := by
      rw [srcGram]; exact rank_mul_le_right _ q.1
    rw [h4, ← finrank_range_mulVecLin q.1] at h7
    exact Nat.cast_le.2 h7
  · rintro _ ⟨θ, rfl⟩
    have h7 : ∑ z, (q.1.mulVecLin θ) z ^ 2 = l2sq (colVec q.1 θ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [colVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
    rw [h7]
    exact hk θ

/-! ### One path -/

/-- A return that is reached before the joint stop is reached alive. -/
theorem ord_alive {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost} (ok : h.OK lo pr e M)
    {ω : h.Ω} {i : ℕ} (hi : i < lvJ pr M + 500) (hu : h.Reach ω (i + 1)) :
    h.R.AliveTo ω i (h.R.ret (i + 1)) := by
  have hJ : h.R.J = lvJ pr M + 499 + 1 := ok.comp.1
  have h1 := jointRun_alive_of_uStop h.R ok.coh ω (i + 1) (by omega) hu
  have h2 := (uniform_legIdx_ret h.R ok.coh.1 (i := i) (by omega)).2
  rw [Nat.add_sub_cancel' (ok.coh.1.monotone (Nat.zero_le _))] at h2
  rwa [h2] at h1

/-- The start of the run: the columns of a warm source have the floor `1/(H₁²Y)`. -/
private theorem ordFloor_start {lo : TrnLow} {pr : CenPar} {e M : ℝ} {h : TrnHost}
    (ok : h.OK lo pr e M) (hH₁ : 1 ≤ pr.H₁) (hY : 0 < h.Y) (hγ : 0 < (h.R.leg 0).γ) {ω : h.Ω}
    (hω : ω ∈ h.warm) {kk : ℕ} {p : Fin kk → Site h.L} {dm : ℝ} {q : Src h.L kk}
    (hq : WarmEnd (h.R.datAt ω 0 (h.R.ret 0)) p pr.H₁ h.Y dm q) :
    KeptBound ((h.R.leg 0).dat ω 0) q.1 (1 / (pr.H₁ ^ 2 * h.Y)) pr.H₁ := by
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hRS : RealSym ((h.R.leg 0).H0 ω) := (hH 0).2.1.2 ω
  have hdat : h.R.datAt ω 0 (h.R.ret 0) = (h.R.leg 0).dat ω 0 := by
    unfold LegRun.datAt
    rw [Nat.sub_self]
  have hent := (ok.entrance ω hω).1
  unfold CenHost.LowAt at hent
  rw [hdat] at hent hq
  unfold Run.dat at hent
  have hmem := uniform_entranceLow_root (h := hent)
  obtain ⟨-, hβ, hroot, hG, -⟩ := dynGenR_state _ _ _ _ _ hRS hγ hmem
  refine warmEnd_kept (H := respHam' ((h.R.leg 0).H0 ω) ((h.R.leg 0).st ω 0).2)
    (E := (h.R.leg 0).E) ?_ _ hβ hroot hG (p := p) (dim := dm) (lt_of_lt_of_le one_pos hH₁) hY hq
  exact hRS.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))

/-- A path near a component tested at level `J + 1` that has lost its floor at the return: the run
is alive there, the source of the path is eligible and close to itself across the earlier
returns, and its columns have lost the floor. -/
private theorem ordFloor_incl {lo : TrnLow} (hlo : lo.OK) {pr : CenPar} {e M : ℝ} {h : TrnHost}
    (ok : h.OK lo pr e M) (hr : OrdFailFloor_Row lo pr M) {δ : ℝ}
    (hrk : ∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → ∀ P, h.Tst pr M ω j P →
      (j ≤ lvJ pr M → (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j ∧
        (h.rs ω).D P = (h.rs ω).Δ P ∧
        pathRank (cPath pr) pr.C₁ pr.Rs M j ≤
          dPow M (-(6 / 100000)) * pathLen (cPath pr) pr.C₁ pr.Rs M j) ∧
      ∀ (kk : ℕ) (p : Fin kk → Site h.L), (∀ i, p i ∈ h.nb M ω P) →
        h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A)
    (hjump : ∀ ω ∈ h.warm, ∀ i, i + 1 ≤ lvJ pr M →
      RetGood h.R ω h.cg (tN h.R) pr.α lo.gp.q pr.H₂ pr.H₂ pr.k (fun _ => pr.H₁) h.ms
        lo.ρ₀ lo.κm (i + 1) →
      ((h.R.leg (i + 1)).st ω 0).2 ∈ (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) →
      ∀ (md : ℕ) (S : Matrix (Site h.L) (Fin md) ℝ) (U : Finset (Site h.L)),
      (∀ x, x ∉ U → ∀ a, S x a = 0) →
      (∀ Q, h.Tst pr M ω (i + 1) Q → Tests h.R h.rs (lvθ pr M (i + 1)) ω (i + 1) Q →
        ∀ x ∈ (h.rs ω).supp Q, ∀ u ∈ U, Real.exp (8 * tN h.R (i + 1)) ≤ torusDist x u) →
      JumpClose h.R S δ i ω)
    {J : ℕ} (hjJ : J + 1 ≤ lvJ pr M)
    {p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M (J + 1)) → Site h.L}
    (q : h.Ω → Src h.L (pathLen (cPath pr) pr.C₁ pr.Rs M (J + 1)))
    (hq : ∀ ω ∈ h.warm ∩ {ω | h.pathCost pr M ω p ≤ lvU pr M (J + 1)},
      WarmEnd (h.R.datAt ω 0 (h.R.ret 0)) p pr.H₁ h.Y
        (3 / 4 * lo.d₁ * pathLen (cPath pr) pr.C₁ pr.Rs M (J + 1)) (q ω)) :
    {ω | ω ∈ h.warm ∧ h.OrdRun lo pr M ω ∧
        ∃ P, h.Tst pr M ω (J + 1) P ∧ (∀ i, p i ∈ h.nb M ω P) ∧
        ¬ PathSpace (h.dR ω (J + 1)) p
          (lo.d₁ / 2 * pathLen (cPath pr) pr.C₁ pr.Rs M (J + 1))
          (pr.τ / 200 * tN h.R (J + 1) / 2)} ⊆
      (h.warm ∩ {ω | h.pathCost pr M ω p ≤ lvU pr M (J + 1)}) ∩
        {ω | h.R.AliveTo ω J (h.R.ret (J + 1)) ∧
          (∀ i < J, JumpClose h.R (q ω).1 δ i ω) ∧
          ¬ ∀ θ, Real.exp (-(pr.τ / 200 * legEnd h.R J / 2)) * l2sq (colVec (q ω).1 θ) ≤
            Rq ((h.R.leg J).dat ω (legLen h.R J)) (colVec (q ω).1 θ)} := by
  rintro ω ⟨hw, hgood, P, hP, hnb, hnot⟩
  have hd₁ : 0 < lo.d₁ := hlo.2.2.2.1
  have hD₂ : 0 ≤ lo.D₂ := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hD₂, -⟩, -⟩ := hlo
    linarith
  have hM1 : 1 ≤ M := by linarith [hr.h8]
  have hM0 : 0 < M := by linarith
  have hU : h.pathCost pr M ω p ≤ lvU pr M (J + 1) :=
    ((hrk ω hw (J + 1) (by omega) (by omega) P hP).2 _ p hnb).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun A _ _ => ok.cost.1 ω A).trans (hP.2 (by omega)).2)
  have hW := hq ω ⟨hw, hU⟩
  have hreach := (hgood (J + 1) (Finset.mem_Icc.2 ⟨by omega, hjJ⟩)).1
  have hal := ord_alive ok (i := J) (by omega) hreach
  obtain ⟨g1, g2⟩ := ord_alive_guard h.R ok.coh.1 hal
  refine ⟨⟨hw, hU⟩, hal, fun i hi => ?_, fun hθ => hnot (ordFloor_space hW.1 ?_ hθ)⟩
  · have hguard : ((h.R.leg (i + 1)).st ω 0).2 ∈
        (h.R.leg (i + 1)).guard ω ((h.R.leg (i + 1)).k₀ + 0) := by
      rcases (Nat.succ_le_of_lt hi).lt_or_eq with h1 | h1
      · exact (g1 (i + 1) h1 0 (Nat.zero_le _)).2
      · have h2 : 0 < legLen h.R J := Nat.sub_pos_of_lt (ok.coh.1 (Nat.lt_succ_self _))
        have h3 := (g2 0 h2).2
        rw [← h1] at h3
        exact h3
    refine hjump ω hw i (by omega) (hgood (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2
      hguard _ (q ω).1 (Finset.univ.image p) (fun y hy a => ?_) fun Q hQ hT x hx u hu => ?_
    · exact hW.1.1 y (fun k hk => hy (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)) a
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      have hk := hnb k
      simp only [CenHost.nb, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨z, hz, hzd⟩ := hk
      have hfar := ord_passed ok hr hD₂ hw (by omega) (by omega : i + 1 < J + 1) hjJ hP hQ hT hx hz
      have htri := transferSquares_torusDist_triangle x (p k) z
      have h1 : (torusDist x z : ℝ) ≤ torusDist x (p k) + M ^ 2 := by
        have h3 : (torusDist x z : ℝ) ≤ torusDist x (p k) + torusDist (p k) z := by
          exact_mod_cast htri
        linarith
      obtain ⟨hTge, -⟩ := ord_time_bd ok hr hD₂ (m := i + 1) (by omega) (by omega)
      set T := tN h.R (i + 1)
      have h4T : 2 * Real.log M ≤ T :=
        (mul_le_mul_of_nonneg_right (by linarith [hr.hC₁] : (2 : ℝ) ≤ pr.C₁)
          (by linarith [hr.hlog])).trans hTge
      have hT1 : 1 ≤ T := by linarith [hr.hlog]
      have h4 : M ^ 2 ≤ Real.exp (8 * T) := by
        have := ordFloor_exp_log hM0 (c := 2) (T := 8 * T) (by linarith)
        rwa [Real.rpow_two] at this
      have h5 : 2 * Real.exp (8 * T) ≤ Real.exp (10 * T) := by
        have h6 : 2 ≤ Real.exp (2 * T) := by
          have := Real.add_one_le_exp (2 * T)
          linarith
        have := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (8 * T)).le
        rw [← Real.exp_add, show 8 * T + 2 * T = 10 * T by ring] at this
        linarith
      linarith
  · have : (0 : ℝ) ≤ pathLen (cPath pr) pr.C₁ pr.Rs M (J + 1) := Nat.cast_nonneg _
    nlinarith

/-! ### The union over the levels and the paths -/

/-- The scalar row of the union: `J²·2V4^k·C(1 + M)e^{Ck − cK} ≤ V^{−61}`. -/
private theorem ordFloor_row {M V ce K Ce J : ℝ} {k : ℕ} (hM : 8 ≤ M) (hV : 0 < V)
    (hVK : V ^ 62 ≤ Real.exp (ce * K / 4)) (hJ0 : 0 ≤ J) (hJ : J ≤ M) (hCe0 : 0 ≤ Ce)
    (hCe : Ce ≤ M) (hk : (Ce + 2) * k ≤ ce * K / 4) (h6 : 6 * Real.log M ≤ ce * K / 4) :
    J * (V * 2 * 4 ^ k * (J * (Ce * (1 + M) * Real.exp (Ce * k - ce * K)))) ≤
      V ^ (-61 : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hexpM : Real.exp (Real.log M) = M := Real.exp_log hM0
  have h1 : 2 * J ^ 2 * Ce * (1 + M) ≤ Real.exp (ce * K / 4) := by
    have a1 : J ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hJ0 hJ 2
    have a2 : 2 * J ^ 2 * Ce * (1 + M) ≤ 2 * M ^ 2 * M * (2 * M) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) hCe hCe0
        (by positivity)) (by linarith) (by linarith) (by positivity)
    have a3 : 2 * M ^ 2 * M * (2 * M) ≤ M ^ 6 := by
      have : (4 : ℝ) ≤ M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (pow_nonneg hM0.le 4)
      nlinarith
    have a4 : M ^ 6 = Real.exp (6 * Real.log M) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, hexpM]
    exact (a2.trans a3).trans (a4 ▸ Real.exp_le_exp.2 h6)
  have h2 : (4 : ℝ) ^ k * Real.exp (Ce * k) ≤ Real.exp (ce * K / 4) := by
    have b1 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have b2 : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
      refine (pow_le_pow_left₀ (by norm_num) b1 k).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul, mul_comm]
    refine (mul_le_mul_of_nonneg_right b2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hV61 : V ^ (-61 : ℝ) = (V ^ 61)⁻¹ := by
    rw [Real.rpow_neg hV.le]
    norm_num [Real.rpow_natCast]
  have hcK : 0 ≤ ce * K := by
    have := mul_nonneg (by linarith : 0 ≤ Ce + 2) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have hprod : 2 * J ^ 2 * Ce * (1 + M) * ((4 : ℝ) ^ k * Real.exp (Ce * k)) * V ^ 62 *
      Real.exp (-(ce * K)) ≤ 1 := by
    have hE : Real.exp (ce * K / 4) * Real.exp (ce * K / 4) * Real.exp (ce * K / 4) *
        Real.exp (-(ce * K)) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    refine le_trans ?_ hE
    refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h1 h2 (by positivity)
      (Real.exp_pos _).le) hVK (pow_nonneg hV.le _) (by positivity)) (Real.exp_pos _).le
  rw [hV61, ← one_div, le_div_iff₀ (pow_pos hV 61)]
  refine le_trans (le_of_eq ?_) hprod
  rw [sub_eq_add_neg, Real.exp_add, pow_succ V 61]
  ring

/-- The number of ordinary levels is at most `log M + 2`. -/
theorem ord_level_count {C₁ R M : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C₁ * Real.log M)
    (hR : Real.exp 1 ≤ R) : (pathH C₁ R M : ℝ) ≤ Real.log M + 2 := by
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg hM
  have h1 : dPow M (-(4 / 100)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hM (by norm_num)) (by norm_num)
  have h2 : M ≤ R ^ ⌈Real.log M⌉₊ := by
    calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ⌈Real.log M⌉₊ := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈Real.log M⌉₊ := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le hR _
  have h3 : ⌈Real.log M⌉₊ + 1 ∈
      {l : ℕ | 1 ≤ l ∧ M * dPow M (-(4 / 100)) ≤ levelTime C₁ R M l} := by
    refine ⟨Nat.le_add_left _ _, ?_⟩
    unfold levelTime
    rw [Nat.add_sub_cancel]
    calc M * dPow M (-(4 / 100)) ≤ M := mul_le_of_le_one_right (by linarith) h1
      _ ≤ R ^ ⌈Real.log M⌉₊ := h2
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg ((Real.exp_pos 1).le.trans hR) _) hC
  have h4 : pathH C₁ R M ≤ ⌈Real.log M⌉₊ + 1 := Nat.sInf_le h3
  have h5 : (pathH C₁ R M : ℝ) ≤ ⌈Real.log M⌉₊ + 1 := by exact_mod_cast h4
  linarith [Nat.ceil_lt_add_one hΛ]

/-- `log 20 < 4`. -/
theorem ord_log20 : Real.log 20 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  calc (20 : ℝ) < 2.7 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num

/-- The rows of one return hold in the order of the constants. -/
theorem ord_row_order (lo : TrnLow) (hlo : lo.OK) : InOrder fun pr _ M =>
    OrdFailFloor_Row lo pr M := by
  obtain ⟨⟨-, -, -, hκm, -, -, hρ, -, -, -, -, -, -, -, -, hCq, -, -, hD₂, -⟩, -⟩ := hlo
  unfold InOrder
  refine (eventually_ge_atTop 600).mono fun k hk => ?_
  refine (eventually_ge_atTop (1 : ℝ)).mono fun H₁ hH₁ => ?_
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ hτ
  have hτ1 : 0 < τ := hτ.1
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < τ / 10 ^ 5 by positivity)] with α hα
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (4000 * (lo.D₂ + 1))] with C₁ hC₁
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e _ => ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with cv hcv
  refine Eventually.of_forall fun AF => Eventually.of_forall fun N0 => ?_
  have hC₁0 : 0 < C₁ := by linarith
  have hRs0 : 0 < Rs := by linarith
  have hcp : 0 < τ / 800 := by positivity
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ordFloor_log_le (lo.Cq + 1) 1 (by norm_num : (0 : ℝ) < 1 / 4),
    ordFloor_const_le lo.κp (by norm_num : (0 : ℝ) < 3 / 4),
    ordFloor_const_le (1 / min lo.ρ₀ lo.κm) (by norm_num : (0 : ℝ) < 1 / 2),
    path_schedule_eventually hcp hC₁0 (by linarith : (1 : ℝ) < Rs) one_pos,
    ordFloor_dPow_le (c := 1 / Rs) (by positivity) (x := 399 / 10000) (by norm_num),
    ordFloor_log_le 1 1 (by norm_num : (0 : ℝ) < 1 / 2),
    path_rows (cp := τ / 800) (ε := τ / 200) (C₁ := C₁) (R := Rs) (c₃ := 1) (B := 1) (δ := 1)
      hcp (by nlinarith [ord_log20]) hC₁0 (by linarith) one_pos one_pos one_pos]
    with M h8 hlog h14 hκp hρM hsch hdR hlogh hrow
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  rw [pow_one] at h14 hlogh
  rw [one_mul] at hlogh
  have hd1 : ∀ x : ℝ, 0 ≤ x → dPow M (-x) ≤ 1 := fun x hx => by
    rw [ordFloor_dPow_eq hM0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  obtain ⟨hJ2, -, -, hJ, -⟩ := hsch
  refine ⟨hk, hH₁, hτ.1, hτ.2, hα.1, hα.2, hH₂, hC₁, hRs, hcv.1, hcv.2, h8, hlog, h14, hκp, hρM,
    ?_, ?_, fun j hj => ?_⟩
  · have hJ' : pathJ C₁ Rs M = levelTime C₁ Rs M (pathH C₁ Rs M) * dPow M (3 / 100) := by
      unfold pathJ roundTime
      congr 2
      norm_num
    have h1 : Rs * M * dPow M (-(1 / 100)) =
        Rs * M * dPow M (-(4 / 100)) * dPow M (3 / 100) := by
      rw [mul_assoc (Rs * M), ordFloor_dPow_add hM0]
      norm_num
    rw [hJ', h1] at hJ
    have h2 := (lt_of_mul_lt_mul_right hJ (ordFloor_dPow_pos hM0 _).le).le
    refine h2.trans ?_
    unfold lastTime
    have h3 : Rs * dPow M (-(399 / 10000)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hdR hRs0.le
      rwa [mul_one_div_cancel hRs0.ne'] at this
    have h4 : dPow M (-(4 / 100)) = dPow M (-(399 / 10000)) * dPow M (-(1 / 10000)) := by
      rw [ordFloor_dPow_add hM0]
      norm_num
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg hM0.le (ordFloor_dPow_pos hM0 (-(1 / 10000))).le)
    linarith
  · refine hlogh.trans ?_
    have e1 : lastTime M = M ^ (1 - 1 / 10000 / 10000 : ℝ) := by
      unfold lastTime
      rw [ordFloor_dPow_eq hM0, sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one, neg_div]
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  · unfold lvU
    rw [ite_eq_left hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h1 := (hrow _ le_rfl).1 1 le_rfl (by omega)
      have e : ∀ cp, pathU cp C₁ Rs M 0 = pathU cp C₁ Rs M 1 := fun cp => by
        simp [pathU, pathLen, levelTime]
      change pathU (τ / 800) C₁ Rs M 0 ≤ M
      rw [e]
      refine h1.1.trans ?_
      rw [one_mul]
      exact mul_le_of_le_one_right hM0.le (hd1 _ (by norm_num))
    · refine ((hrow _ le_rfl).1 j hj0 hj).1.trans ?_
      rw [one_mul]
      exact mul_le_of_le_one_right hM0.le (hd1 _ (by norm_num))

/-- The floors at all constants `pr` and sizes `M`, given the ranks and the local costs. -/
def ordFailFloor_concl (lo : TrnLow) (pr : CenPar) (e M : ℝ) : Prop :=
  ∀ h : TrnHost, h.OK lo pr e M → OrdFailFloor_Row lo pr M →
    (∀ ω ∈ h.warm, ∀ j, 1 ≤ j → j ≤ lvJ pr M + 500 → ∀ P, h.Tst pr M ω j P →
      (j ≤ lvJ pr M → (((h.rs ω).D P).rank : ℝ) ≤ pathRank (cPath pr) pr.C₁ pr.Rs M j ∧
        (h.rs ω).D P = (h.rs ω).Δ P ∧
        pathRank (cPath pr) pr.C₁ pr.Rs M j ≤
          dPow M (-(6 / 100000)) * pathLen (cPath pr) pr.C₁ pr.Rs M j) ∧
      ∀ (kk : ℕ) (p : Fin kk → Site h.L), (∀ i, p i ∈ h.nb M ω P) →
        h.pathCost pr M ω p ≤ ∑ A ∈ P with A ∉ (h.gdT pr M ω).marked, (h.rs ω).B A) →
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω} ≤ h.small

set_option maxHeartbeats 1000000 in
-- the proof runs through the whole order of the constants
/-- The floors at given `k, H₁, τ, α, H₂`, for the later constants in their order. The guard of `lo`
may depend on `H₂`: the coefficient of the kept bound is chosen here and not at `H₁`. -/
private theorem ordFloor_tail (lo : TrnLow) (hlo : lo.OK) (hK : LegKeepStmt) {k : ℕ}
    (hk : 600 ≤ k) {H₁ τ α H₂ : ℝ} (hH₁ : 1 ≤ H₁)
    (hτ : τ ∈ Set.Ioc (0 : ℝ) (min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15)))))
    (hα : α ∈ Set.Ioc (0 : ℝ) (τ / 10 ^ 5)) (hH₂ : 1 ≤ H₂) :
    ∀ᶠ Hs : ℝ in atTop, ∀ᶠ C₁ : ℝ in atTop, ∀ᶠ D₁ : ℝ in atTop, ∀ᶠ Rs : ℝ in atTop,
    ∀ᶠ c₂ : ℝ in 𝓝[>] 0, ∀ᶠ c₃ : ℝ in 𝓝[>] 0, ∀ᶠ H₃ : ℝ in atTop, ∀ e : ℝ, 0 < e →
    ∀ᶠ cv : ℝ in 𝓝[>] 0, ∀ᶠ AF : ℝ in atTop, ∀ᶠ N0 : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
    ordFailFloor_concl lo ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ e M := by
  have hlo' := hlo
  obtain ⟨⟨hq, hgpJ, hgpA, -, -, -, -, -, -, -, -, -, -, hcq, -, hCq, -, -, hD₂, hCF, -⟩, -⟩ := hlo'
  have hpow : 0 < lo.pow := by unfold LowPar.pow; linarith
  obtain ⟨H₀, -, hkeep0⟩ := ord_keep_end hK lo.gp
    ⟨by rw [hq]; norm_num, by rw [hq]; norm_num, hgpJ, hgpA⟩ lo.aH lo.pow hpow
  obtain ⟨Hk, hHk⟩ : ∃ Hk : ℝ, Hk = 2 * max H₁ H₀ := ⟨_, rfl⟩
  have hHk1 : H₁ ≤ Hk / 2 := by rw [hHk]; linarith [le_max_left H₁ H₀]
  have hHk0 : H₀ ≤ Hk := by rw [hHk]; linarith [le_max_right H₁ H₀, le_max_left H₁ H₀]
  have hτ1 : 0 < τ := hτ.1
  obtain ⟨δ, s, Clog, m₀, hδ, hs, hjump⟩ :=
    ordFloor_jump lo hlo k hk hH₁ hτ.1 hτ.2 hα.1 hα.2 hH₂
  refine Eventually.of_forall fun Hs => ?_
  filter_upwards [eventually_ge_atTop (max (max 62 (3 * Clog)) (1600 * (H₁ ^ 2 * lo.Cq) / τ))]
    with C₁ hC₁m
  refine Eventually.of_forall fun D₁ => ?_
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with Rs hRs
  refine Eventually.of_forall fun c₂ => Eventually.of_forall fun c₃ =>
    Eventually.of_forall fun H₃ e _ => ?_
  have hτ40 : τ ≤ 1 / 40000 := hτ.2.trans (min_le_left _ _)
  have hε : 0 < τ / 200 := by positivity
  obtain ⟨Ce, ce, γ₀, T₀, hCe, hce, hγ₀, -, AF0, hkeep1⟩ := hkeep0 (τ / 200) δ Hk hε
    (by linarith) hδ hHk0
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < ce / 248 by positivity)] with cv hcv
  filter_upwards [eventually_ge_atTop AF0] with AF hAF
  obtain ⟨N0k, hkeep2⟩ := hkeep1 AF hAF
  filter_upwards [eventually_ge_atTop N0k] with N0 hN0
  have hC₁62 : 62 ≤ C₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hC₁m
  have hC₁l : 3 * Clog ≤ C₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hC₁m
  have hC₁H : 1600 * (H₁ ^ 2 * lo.Cq) ≤ C₁ * τ :=
    (div_le_iff₀ hτ1).1 ((le_max_right _ _).trans hC₁m)
  have hC₁0 : 0 < C₁ := by linarith
  have hRs0 : 0 < Rs := by linarith
  have hcp : 0 < τ / 800 := by positivity
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁, δ₁ = min (s / 2) (ce / (4 * (Ce + 2))) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := hδ₁ ▸ lt_min (by positivity) (by positivity)
  filter_upwards [
    ordFloor_const_le m₀ (by norm_num : (0 : ℝ) < 1 / 2),
    path_rows (cp := τ / 800) (ε := τ / 200) (C₁ := C₁) (R := Rs) (c₃ := 1) (B := lo.Cq + 1)
      (δ := δ₁) hcp (by nlinarith [ord_log20]) hC₁0 (by linarith) one_pos (by linarith) hδ₁0,
    ordFloor_log_le (24 * (lo.Cq + 1) / ce) 2 one_pos,
    ordFloor_const_le (1 / γ₀) (by norm_num : (0 : ℝ) < 3 / 4),
    Real.tendsto_log_atTop.eventually_ge_atTop T₀,
    eventually_ge_atTop Ce]
    with M hm₀ hrow h48 hγ₀M hTM hCeM
  obtain ⟨pr, hpr⟩ : ∃ pr : CenPar,
    pr = ⟨k, H₁, τ, α, H₂, Hs, C₁, D₁, Rs, c₂, c₃, H₃, cv, AF, N0⟩ := ⟨_, rfl⟩
  rw [← hpr]
  intro h ok hr hrk
  have h8 := hr.h8
  have hlog := hr.hlog
  have hM1 : (1 : ℝ) < M := by linarith
  have hM0 : 0 < M := by linarith
  have hlog0 : 0 < Real.log M := by linarith
  rw [Real.rpow_one] at h48
  obtain ⟨hK34, hKM, hMK⟩ := ord_K ok hr hCq
  have hK1 : 1 ≤ h.K M := (Real.one_le_rpow hM1.le (by norm_num)).trans hK34
  have hK0 : 0 < h.K M := by linarith
  have hY0 : 0 < h.Y := hcq.trans_le ok.range.2.1
  obtain ⟨J, hJdef⟩ : ∃ J, J = lvJ pr M := ⟨_, rfl⟩
  have ek : pr.k = k := by rw [hpr]
  have eH₁ : pr.H₁ = H₁ := by rw [hpr]
  have eτ : pr.τ = τ := by rw [hpr]
  have eα : pr.α = α := by rw [hpr]
  have eH₂ : pr.H₂ = H₂ := by rw [hpr]
  have eC₁ : pr.C₁ = C₁ := by rw [hpr]
  have eRs : pr.Rs = Rs := by rw [hpr]
  have ecv : pr.cv = cv := by rw [hpr]
  have eAF : pr.AF = AF := by rw [hpr]
  have eN0 : pr.N0 = N0 := by rw [hpr]
  have hJH : J = pathH C₁ Rs M := by rw [hJdef, lvJ, eC₁, eRs]
  have ecp : cPath pr = τ / 800 := by rw [cPath, eτ]
  -- the number of levels
  have hJM : (J : ℝ) ≤ M := by
    have h1 : 1 ≤ C₁ * Real.log M := by nlinarith
    have h2 := ord_level_count (R := Rs) hM1.le h1
      (Real.exp_one_lt_three.le.trans (by linarith))
    have h3 := Real.log_le_sub_one_of_pos (show 0 < M / 2 by linarith)
    rw [Real.log_div hM0.ne' two_ne_zero] at h3
    have h4 := Real.log_two_lt_d9
    rw [hJH]
    linarith
  -- the lengths of the paths and the ranks against `K`
  have hKB : M / (2 * (lo.Cq + 1) * (1 + Real.log M)) ≤ h.K M := by
    have h1 : 0 < lo.Cq + 1 := by linarith
    rw [div_le_iff₀ (by positivity)]
    have := mul_nonneg (mul_nonneg h1.le hK0.le) hlog0.le
    have := mul_nonneg h1.le hK0.le
    linarith
  have hlen : ∀ m, 1 ≤ m → m ≤ J → (pathLen (cPath pr) pr.C₁ pr.Rs M m : ℝ) ≤ δ₁ * h.K M := by
    intro m hm hmJ
    rw [ecp, eC₁, eRs]
    have := ((hrow _ hKB).1 m hm (hJH ▸ hmJ)).2.1
    rwa [div_le_iff₀ hK0] at this
  have hrank : ∀ m, 1 ≤ m → m ≤ lvJ pr M →
      2 * (⌊pathRank (cPath pr) pr.C₁ pr.Rs M m⌋₊ : ℝ) ≤ s * h.K M := by
    intro m hm hmJ
    have h0 : pathRank (cPath pr) pr.C₁ pr.Rs M m ≤ pathLen (cPath pr) pr.C₁ pr.Rs M m := by
      rw [pathRank_eq _ _ _ hM0]
      refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
      rw [ordFloor_dPow_eq hM0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM1.le (by norm_num)
    have h1 : 0 ≤ pathRank (cPath pr) pr.C₁ pr.Rs M m := by
      rw [pathRank_eq _ _ _ hM0]
      exact mul_nonneg (ordFloor_dPow_pos hM0 _).le (Nat.cast_nonneg _)
    have h2 := Nat.floor_le h1
    have h3 := hlen m hm (hJdef ▸ hmJ)
    have h4 : δ₁ * h.K M ≤ s / 2 * h.K M :=
      mul_le_mul_of_nonneg_right (hδ₁ ▸ min_le_left _ _) hK0.le
    linarith
  have hjump' := hjump pr e M h ok ek eH₁ eτ eα eH₂ hr (eC₁ ▸ hC₁l) hm₀ hrank
  have hjump'' := fun ω hω => hjump' ω hω fun m hm hmJ P hP =>
    let H := (hrk ω hω m hm (by omega) P hP).1 hmJ
    ⟨H.1, H.2.1⟩
  -- the legs
  obtain ⟨Ng, hH⟩ := ok.hyps
  have hRH : ∀ i, RunHyps (h.R.leg i) lo.gp lo.aH Ng N0k AF lo.pow := fun i => by
    obtain ⟨a, b, c, d, ⟨e1, e2, e3, e4, e5⟩, f⟩ := hH i
    rw [eN0] at e4
    rw [eAF] at e5
    exact ⟨a, b, c, d, ⟨e1, e2, e3, hN0.trans e4, e5⟩, f⟩
  have hγpos : 0 < (h.R.leg 0).γ := by
    rw [ok.scale.2]
    exact one_div_pos.2 hK0
  have hγ : (h.R.leg 0).γ ≤ γ₀ := by
    rw [ok.scale.2, one_div_le hK0 hγ₀]
    exact hγ₀M.trans hK34
  have hend : ∀ i, i + 1 ≤ J → legEnd h.R i = levelTime C₁ Rs M (i + 1) := fun i hi => by
    have := (ord_time ok (m := i + 1) (by omega) (hJdef ▸ hi)).1
    rw [eC₁, eRs] at this
    exact this
  have hlev0 : levelTime C₁ Rs M (0 + 1) = C₁ * Real.log M := by simp [levelTime]
  have hratio : ∀ i, i + 1 < J → 10 * legEnd h.R i ≤ legEnd h.R (i + 1) := by
    intro i hi
    rw [hend i (by omega), hend (i + 1) (by omega)]
    unfold levelTime
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    have h0 : 0 ≤ C₁ * Real.log M * Rs ^ i :=
      mul_nonneg (mul_nonneg hC₁0.le hlog0.le) (pow_nonneg hRs0.le _)
    have := mul_le_mul_of_nonneg_left hRs h0
    linarith
  -- one path
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ m, B m = Ce * (1 + M) * Real.exp (Ce * m - ce * h.K M) :=
    ⟨_, fun _ => rfl⟩
  have hone : ∀ j, 1 ≤ j → j ≤ J → ∀ p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M j) → Site h.L,
      IsShortPath p → h.μ {ω | ω ∈ h.warm ∧ h.OrdRun lo pr M ω ∧
        ∃ P, h.Tst pr M ω j P ∧ (∀ i, p i ∈ h.nb M ω P) ∧
        ¬ PathSpace (h.dR ω j) p (lo.d₁ / 2 * pathLen (cPath pr) pr.C₁ pr.Rs M j)
          (pr.τ / 200 * tN h.R j / 2)} ≤
      ENNReal.ofReal (J * B (pathLen (cPath pr) pr.C₁ pr.Rs M j)) := by
    intro j hj1 hjJ p hp
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hiJ : i + 1 ≤ lvJ pr M := hJdef ▸ hjJ
    obtain ⟨-, q, hqm, hq⟩ := ok.paths.1 (i + 1) hj1 hiJ p hp
    refine (measure_mono (ordFloor_incl hlo ok hr hrk hjump'' hiJ q hq)).trans ?_
    have hT₀ : T₀ ≤ legEnd h.R 0 := by
      rw [hend 0 (by omega), hlev0]
      exact hTM.trans (le_mul_of_one_le_left hlog0.le (by linarith))
    have hgrid : gridTime (h.R.leg 0).g (h.R.ret 0) + 1 ≤ legEnd h.R 0 := by
      have h1 : gridTime (h.R.leg 0).g (h.R.ret 0) ≤ 61 * Real.log M := ok.start.2
      have h2 := mul_le_mul_of_nonneg_right hC₁62 hlog0.le
      rw [hend 0 (by omega), hlev0]
      linarith
    have hb : Real.exp (-(τ / 200 * legEnd h.R 0 / 8)) ≤ 1 / (H₁ ^ 2 * h.Y) := by
      rw [hend 0 (by omega), hlev0, Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (mul_pos (pow_pos (by linarith) 2) hY0) ?_
      have h1 : H₁ ^ 2 * h.Y ≤ H₁ ^ 2 * lo.Cq * Real.log M := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ok.range.2.2.1 (sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_right hC₁H hlog0.le
      have h3 := Real.add_one_le_exp (τ / 200 * (C₁ * Real.log M) / 8)
      linarith
    have key := hkeep2 h.L h.n h.Ωs h.P h.R Ng ok.coh hRH hγ hT₀ hgrid i
      (((ok.coh.1.monotone (by omega : i + 1 ≤ lvJ pr M + 500))).trans ok.nodes.2.le)
      (fun i' hi' => hratio i' (by omega)) _ (fun ω => (q ω).1) (1 / (H₁ ^ 2 * h.Y))
      (h.warm ∩ {ω | h.pathCost pr M ω p ≤ lvU pr M (i + 1)}) (measurable_fst.comp hqm) hb
      (fun ω hω => by
        have h1 := ordFloor_start ok (by rw [eH₁]; exact hH₁) hY0 hγpos hω.1 (hq ω hω)
        rw [eH₁] at h1
        exact keptBound_mono le_rfl hHk1 h1)
    rw [← eτ] at key
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ((i : ℝ) + 1) ≤ J := by exact_mod_cast hjJ
    have hle : legEnd h.R i ≤ M := by
      refine ((ord_time_bd ok hr (by linarith) (m := i + 1) (by omega) hiJ).2).trans ?_
      unfold lastTime
      refine mul_le_of_le_one_right hM0.le ?_
      rw [ordFloor_dPow_eq hM0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hM1.le (by norm_num)
    have hge : 0 ≤ legEnd h.R i :=
      (mul_nonneg (by rw [eC₁]; exact hC₁0.le) hlog0.le).trans
        (ord_time_bd ok hr (by linarith) (m := i + 1) (by omega) hiJ).1
    rw [hB, ok.scale.2, div_div_eq_mul_div, div_one]
    refine mul_le_mul h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (by linarith)) (Real.exp_pos _).le) ?_ (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  -- the union
  classical
  have hcov : {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
        ¬ ∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω} ⊆
      ⋃ j ∈ Finset.Icc 1 J, ⋃ p ∈ (Set.toFinite
        {p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M j) → Site h.L | IsShortPath p}).toFinset,
        {ω | ω ∈ h.warm ∧ h.OrdRun lo pr M ω ∧
          ∃ P, h.Tst pr M ω j P ∧ (∀ i, p i ∈ h.nb M ω P) ∧
          ¬ PathSpace (h.dR ω j) p (lo.d₁ / 2 * pathLen (cPath pr) pr.C₁ pr.Rs M j)
            (pr.τ / 200 * tN h.R j / 2)} := by
    rintro ω ⟨hw, -, hgood, hnot⟩
    push Not at hnot
    obtain ⟨j, hj1, hj2, hnf⟩ := hnot
    unfold TrnHost.OrdFloor at hnf
    push Not at hnf
    obtain ⟨P, hP, p, hp, hnb, hns⟩ := hnf
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hJdef ▸ hj2⟩, Set.mem_iUnion₂.2 ⟨p, ?_, ?_⟩⟩
    · exact (Set.Finite.mem_toFinset _).2 hp
    · exact ⟨hw, hgood, P, hP, hnb, hns⟩
  have hV : (1 : ℝ) ≤ (h.L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ h.L := by exact_mod_cast NeZero.one_le
    nlinarith
  have hV0 : (0 : ℝ) < (h.L : ℝ) ^ 2 := by linarith
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    rw [hB]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  have hlevel : ∀ j ∈ Finset.Icc 1 J, h.μ (⋃ p ∈ (Set.toFinite
        {p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M j) → Site h.L | IsShortPath p}).toFinset,
        {ω | ω ∈ h.warm ∧ h.OrdRun lo pr M ω ∧
          ∃ P, h.Tst pr M ω j P ∧ (∀ i, p i ∈ h.nb M ω P) ∧
          ¬ PathSpace (h.dR ω j) p (lo.d₁ / 2 * pathLen (cPath pr) pr.C₁ pr.Rs M j)
            (pr.τ / 200 * tN h.R j / 2)}) ≤
      ENNReal.ofReal (((h.L : ℝ) ^ 2) ^ (-61 : ℝ) / J) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    obtain ⟨m, hm⟩ : ∃ m, m = pathLen (cPath pr) pr.C₁ pr.Rs M j := ⟨_, rfl⟩
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      hone j hj1 hj2 p ((Set.Finite.mem_toFinset _).1 hp)).trans ?_)
    rw [← Set.ncard_eq_toFinset_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hJ0, mul_comm]
    have hc : (({p : Fin (pathLen (cPath pr) pr.C₁ pr.Rs M j) → Site h.L |
        IsShortPath p}.ncard : ℕ) : ℝ) ≤ (h.L : ℝ) ^ 2 * 2 * 4 ^ m := by
      rw [hm]
      exact_mod_cast ordFloor_count _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (mul_nonneg hJ0.le (hB0 _))) hJ0.le).trans ?_
    rw [← hm, hB]
    refine ordFloor_row h8 hV0 ?_ hJ0.le hJM (by linarith) hCeM ?_ ?_
    · have h1 : pVol h.L ≤ ce / 248 * h.K M := by
        refine ok.vol.1.trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [ecv]
        exact hcv.2
      have h2 : Real.log ((h.L : ℝ) ^ 2) ≤ pVol h.L := by unfold pVol; linarith
      rw [← Real.exp_log hV0, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    · have h1 : (m : ℝ) ≤ ce / (4 * (Ce + 2)) * h.K M := by
        rw [hm]
        exact (hlen j hj1 hj2).trans (mul_le_mul_of_nonneg_right (hδ₁ ▸ min_le_right _ _) hK0.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Ce + 2)
      refine h2.trans (le_of_eq ?_)
      field_simp
    · have h1 := mul_le_mul_of_nonneg_left h48 hce.le
      have e1 : ce * (24 * (lo.Cq + 1) / ce * Real.log M ^ 2) =
          24 * Real.log M * ((lo.Cq + 1) * Real.log M) := by
        field_simp
      have h2 : 24 * Real.log M * ((lo.Cq + 1) * Real.log M) ≤
          ce * h.K M * ((lo.Cq + 1) * Real.log M) := by
        rw [← e1]
        refine h1.trans ((mul_le_mul_of_nonneg_left hMK hce.le).trans (le_of_eq (by ring)))
      have := le_of_mul_le_mul_right h2 (mul_pos (by linarith) hlog0)
      linarith
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ hlevel).trans ?_))
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold CenHost.small
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos J with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · rw [mul_div_cancel₀ _ (by positivity)]

/-- The floors in the order of the constants, for low data `lo H₂`. -/
private theorem ordFloor_order (lo : ℝ → TrnLow) (hlo : ∀ H, 1 ≤ H → (lo H).OK)
    (hK : LegKeepStmt) : InOrder fun pr e M => ordFailFloor_concl (lo pr.H₂) pr e M := by
  unfold InOrder
  filter_upwards [eventually_ge_atTop 600] with k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₁ hH₁
  have hτ0 : (0 : ℝ) < min (1 / 40000) (1 / (1000 * ((k : ℝ) + 15))) :=
    lt_min (by norm_num) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hτ0] with τ hτ
  filter_upwards [Ioc_mem_nhdsGT (div_pos hτ.1 (by positivity : (0 : ℝ) < 10 ^ 5))] with α hα
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H₂ hH₂
  exact ordFloor_tail (lo H₂) (hlo H₂ hH₂) hK hk hH₁ hτ hα hH₂

/-- The rows do not read the guard: they hold at the low data of the start. -/
theorem ordFailFloor_row_warm {lo : TrnLow} {pr : CenPar} {M : ℝ} (hr : OrdFailFloor_Row lo pr M)
    (kt c H : ℝ) : OrdFailFloor_Row (lo.warm kt c H) pr M :=
  { hr with }

/-- The floors at every ordinary return in the new order, for every evolution at the low data of the
start, §34.3. -/
theorem ord_floors' (lo : TrnLow) (hlo : lo.OK) (hK : LegKeepStmt) : ForTrn' lo fun lo pr _ M h =>
    h.μ {ω | ω ∈ h.warm ∧ ω ∈ h.Untr ∩ h.Phys pr M ∧ h.OrdRun lo pr M ω ∧
      ¬ ∀ j, 1 ≤ j → j ≤ lvJ pr M → h.OrdFloor lo pr M j ω} ≤ h.small := by
  have hT : InLow fun kt _ c _ pr e M => ordFailFloor_concl (lo.warm kt c pr.H₂) pr e M := by
    refine Eventually.of_forall fun kt => Eventually.of_forall fun sl => ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    exact Eventually.of_forall fun cx =>
      ordFloor_order (fun H => lo.warm kt c H) (fun H hH => hlo.warm kt hc hH) hK
  exact (InLow.and (InLow.of_order (ord_row_order lo hlo))
    (InLow.and (trn_ranks' lo hlo) hT)).mono fun kt _ c _ pr _ _ ⟨h3, h4, h5⟩ h ok =>
      h5 h ok (ordFailFloor_row_warm h3 kt c pr.H₂) (h4 h ok)

end Anderson2D.Trans
