module

public import AndersonEdge.Assembly.Late
public import AndersonEdge.Assembly.Legs
public import AndersonEdge.Assembly.Lower
public import Anderson2D.Return.AfterJump
public import Anderson2D.Trans.OrdLegs

/-!
# The records across two changes

The output of a leg is the start of the next leg after the change at the node. The step is made
twice in a row, across the change at `i` and across a restoration.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Assign Anderson2D.Return Anderson2D.Trans AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The orders of the moments of a state are nonnegative. -/
theorem moment_nonneg {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) (k : ℕ) : 0 ≤ d.J k := by
  unfold RespData.J
  refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
  rw [pow_mul]
  exact mul_nonneg (mul_nonneg (hd b) (pow_nonneg (sq_nonneg _) _)) (sq_nonneg _)

/-- The high data with a larger constant. -/
theorem high_const {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) {k : ℕ} {C C' : ℝ} (hC : C ≤ C')
    {G : CellGrid l} (h : EntranceHigh d k C G) : EntranceHigh d k C' G := by
  refine ⟨h.1.trans hC, fun S hS I x => (h.2 S hS I x).trans (mul_le_mul_of_nonneg_right hC ?_)⟩
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hd a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- **A record in the constants of the next leg**: a start record with a smaller loss `τ`, a smaller
high constant and smaller scales is one with the larger constants. -/
theorem start_weaken {c : LegLow} {τ τ' : ℝ} (hτ : τ ≤ τ') (hq : 0 ≤ c.qin + τ) {k : ℕ}
    {Ck Ck' b b' e e' : ℝ} (h1 : Ck ≤ Ck') (h2 : b ≤ b') (h3 : e ≤ e') {m₀ : ℂ} {G : CellGrid l}
    {H₀ : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hγ : 0 < γ) {Z : Site l → ℝ}
    (h : StartState (c.marked τ) k Ck b e m₀ G H₀ E γ s Z) :
    StartState (c.marked τ') k Ck' b' e' m₀ G H₀ E γ s Z := by
  have hm := fun a => ordLegs_mass_nonneg H₀ E hγ (Z, s) a
  have hf := fun f => afterJump_form_nonneg G _ f hm
  refine ⟨h.root, opNormLe_mono h.gap hq ?_, fun x z => (h.cap x z).trans h2, h.center, ?_,
    h.part_cmp, fun f => ⟨?_, ?_⟩, fun j hj => (h.moments j hj).trans ?_, high_const hm h1 h.high⟩
  · change c.qin + τ ≤ c.qin + τ'; linarith
  · intro x₀ y₀ R hR
    exact (h.emp x₀ y₀ R hR).trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (hf f)) (h.form f).1
    change c.b - τ' ≤ c.b - τ; linarith
  · refine (h.form f).2.trans (mul_le_mul_of_nonneg_right ?_ (hf f))
    change c.B + τ ≤ c.B + τ'; linarith
  · change c.K j + τ ≤ c.K j + τ'; linarith

/-- The initial estimate of the sources with a larger constant. -/
theorem kernel_weaken {d : RespData l} {C C' r X : ℝ} (hC : C ≤ C') (hr : 0 ≤ r)
    (h : KernelStart d C r X) : KernelStart d C' r X := by
  have h1 : C * (1 + r) ≤ C' * (1 + r) := mul_le_mul_of_nonneg_right hC (by linarith)
  refine ⟨fun x z => (h.1 x z).trans ?_, fun x => ⟨(h.2 x).1, (h.2 x).2.trans
    (Real.exp_le_exp.2 h1)⟩⟩
  gcongr

/-- **The logarithm of the entries across the change at `i`**: with the constant `C_b ≥ 10` of the
scale at `s_w`, the bound (34.1) [eq:L15] at the end of the leg from `s_w` is at most
`C_b(1 + √i + log u) − 1` for large `u`. The constant `C_D` of the leg only moves the threshold,
because `i/√u` is small against `√i`. -/
theorem entry_at_insert (O CD Cb : ℝ) (hCD : 0 ≤ CD) (hCb : 10 ≤ Cb) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u t : ℝ, u₀ ≤ u → 0 ≤ t → t ≤ insertTime u + 1 →
      O * (1 + Cb * (1 + Real.log u)) + √(1 + t) + CD * ((1 + t) / √u) + 1 ≤
        Cb * (1 + √(insertTime u) + Real.log u) := by
  have hCb0 : 0 < Cb := by linarith
  have hexp : (0 : ℝ) < 3 * fineExp / 2 := by unfold fineExp; norm_num
  have hs : ∀ u : ℝ, 0 < u → √(insertTime u) = u ^ (3 * fineExp / 2) := by
    intro u hu
    unfold insertTime
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]; congr 1; ring
  -- the logarithm is small against the root of `i`, and so is `i/√u`
  have h1 : Filter.Tendsto (fun u : ℝ => u ^ (3 * fineExp / 2)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hexp
  have h2 := (isLittleO_log_rpow_atTop hexp).def
    (show 0 < Cb / (4 * (|O| * Cb + 1)) by positivity)
  have h2' := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 3 * fineExp / 2 by
    unfold fineExp; norm_num)).eventually_ge_atTop (24 * CD / Cb)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 ((h2.and (h1.eventually_ge_atTop
    (max 1 (4 * (|O| * (1 + Cb) + 1) / Cb)))).and h2')
  refine ⟨max u₀ 1, le_max_right _ _, fun u t hu ht ht' => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu' : 0 < u := one_pos.trans_le hu1
  obtain ⟨⟨h3, h4⟩, h4'⟩ := hu₀ u ((le_max_left _ _).trans hu)
  rw [← hs u hu'] at h3 h4
  have hsplit : √u = u ^ (1 / 2 - 3 * fineExp / 2) * √(insertTime u) := by
    rw [hs u hu', ← Real.rpow_add hu', Real.sqrt_eq_rpow]; congr 1; ring
  obtain ⟨s, hsd⟩ : ∃ s, s = √(insertTime u) := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v, v = u ^ (1 / 2 - 3 * fineExp / 2 : ℝ) := ⟨_, rfl⟩
  have hi0 : 0 ≤ insertTime u := by unfold insertTime; positivity
  have hs2 : s ^ 2 = insertTime u := by rw [hsd]; exact Real.sq_sqrt hi0
  rw [← hsd] at h3 h4 hsplit ⊢
  rw [← hvd] at h4' hsplit
  have hs1 : 1 ≤ s := (le_max_left _ _).trans h4
  have hv0 : 0 < v := by rw [hvd]; positivity
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by linarith)] at h3
  have h5 : 4 * (|O| * (1 + Cb) + 1) ≤ Cb * s := by
    have := (le_max_right _ _).trans h4
    rwa [div_le_iff₀ hCb0, mul_comm s] at this
  have h6 : 4 * (|O| * Cb * Real.log u) ≤ Cb * s := by
    have h7 : |O| * Cb * Real.log u ≤ (|O| * Cb + 1) * Real.log u := by nlinarith
    have h8 : (|O| * Cb + 1) * Real.log u ≤ (|O| * Cb + 1) *
        (Cb / (4 * (|O| * Cb + 1)) * s) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h9 : (|O| * Cb + 1) * (Cb / (4 * (|O| * Cb + 1)) * s) = Cb * s / 4 := by
      field_simp
    linarith
  have h7 : √(1 + t) ≤ 2 * s := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h8 : CD * ((1 + t) / √u) ≤ Cb * s / 8 := by
    have h9 : (1 + t) / √u ≤ 3 * s / v := by
      rw [hsplit, div_le_div_iff₀ (by positivity) hv0]
      nlinarith [mul_nonneg hv0.le (by nlinarith : 0 ≤ 3 * s ^ 2 - (1 + t))]
    have h10 : 24 * CD ≤ v * Cb := by rwa [div_le_iff₀ hCb0] at h4'
    have h11 : CD * (3 * s / v) ≤ Cb * s / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hv0]
      nlinarith [mul_le_mul_of_nonneg_right h10 (by linarith : (0 : ℝ) ≤ s)]
    exact (mul_le_mul_of_nonneg_left h9 hCD).trans h11
  have h10 : √(1 + t) ≤ Cb * s / 5 := by nlinarith
  have h11 : O * (1 + Cb * (1 + Real.log u)) ≤ |O| * (1 + Cb * (1 + Real.log u)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  nlinarith [mul_nonneg hCb0.le hlog]

section OnPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- The diagonal that is moved at `i`, for the outstanding set after the selection. -/
def AsmPath.eAt (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (ω : GridSpace (Site l) n Ωs) (x : Site l) : ℝ := ∑ a ∈ Q.left K H ω 0, Q.e ω a x

/-- The moved diagonal of the outstanding set. -/
def AsmPath.PeAt (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (ω : GridSpace (Site l) n Ωs) (x : Site l) : ℝ := ∑ a ∈ Q.left K H ω 0, Q.Pe ω a x

/-- The operators before and after the change at `i`, (35.2) [eq:I2]: hopping, the signed layers and
one diagonal, which the change replaces by the moved one. -/
theorem op_split {κ : ℝ} (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar)
    (hR : Q.Resid H κ) (ω : GridSpace (Site l) n Ωs) : ∃ (nl : ℕ) (cg : Fin nl → CellGrid l)
      (Bl : Fin nl → Matrix (Site l) (Site l) ℂ), SignedLayers H.h (H.u ^ κ) cg Bl ∧
      Q.op K H 0 ω = Anderson2D.hopping l -
        ((∑ j, Bl j) + diagonal fun x => (Q.eAt K H ω x : ℂ)) ∧
      Q.op K H 1 ω = Q.op K H 0 ω +
        diagonal fun x => ((Q.eAt K H ω x - Q.PeAt K H ω x : ℝ) : ℂ) := by
  obtain ⟨nl, cg, Bl, h1, h2⟩ := hR.layers ω (Q.left K H ω 0)
  have hsum : ∀ (f : TileIndex kt kt → Site l → ℝ), ∑ a ∈ Q.left K H ω 0,
      (Q.Rs ω a + diagonal fun x => (f a x : ℂ)) = (∑ j, Bl j) +
        diagonal fun x => ((∑ a ∈ Q.left K H ω 0, f a x : ℝ) : ℂ) := by
    intro f
    rw [Finset.sum_add_distrib, h2]
    congr 1
    ext x z
    rw [Matrix.sum_apply]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [Matrix.diagonal_apply_ne _ hxz]
  have h0 : Q.op K H 0 ω = Anderson2D.hopping l -
      ((∑ j, Bl j) + diagonal fun x => (Q.eAt K H ω x : ℂ)) := by
    have h4 : ∀ a, Q.R (min 0 1) ω a = Q.Rs ω a + diagonal fun x => (Q.e ω a x : ℂ) := fun a => by
      simp [AsmPath.R]
    unfold AsmPath.op tileOp AsmPath.eAt
    rw [Finset.sum_congr rfl fun a _ => h4 a, hsum]
  have hl : Q.left K H ω 1 = Q.left K H ω 0 := by
    unfold AsmPath.left
    rw [ite_eq_left (by unfold lastLevel numLate; omega), ite_eq_left (Nat.zero_le _)]
  have h3 : Q.op K H 1 ω = Anderson2D.hopping l -
      ((∑ j, Bl j) + diagonal fun x => (Q.PeAt K H ω x : ℂ)) := by
    have h4 : ∀ a, Q.R (min 1 1) ω a = Q.Rs ω a + diagonal fun x => (Q.Pe ω a x : ℂ) := fun a => by
      simp [AsmPath.R]
    unfold AsmPath.op tileOp AsmPath.PeAt
    rw [hl, Finset.sum_congr rfl fun a _ => h4 a, hsum]
  refine ⟨nl, cg, Bl, h1, h0, ?_⟩
  rw [h3, h0]
  ext x z
  by_cases hxz : x = z
  · subst hxz
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq, Complex.ofReal_sub]
    ring
  · simp [Matrix.diagonal_apply_ne _ hxz]

/-- The conclusion of §35 [sec:compress] for the low data `c`, the loss `τ` and the constant `C_G`:
the statement of `jump_node` after the choice of `C_G`. -/
def ChangeAt (κ : ℝ) (c : LegLow) (τ CG : ℝ) : Prop :=
  ∀ C : ℝ, 3 ≤ C → ∀ m k : ℕ, 2 * k + 20 ≤ m → (∀ j ∈ c.low, j + 3 ≤ m) → ∀ Ck : ℝ, 0 ≤ Ck →
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (l : ℕ) [NeZero l]
    (u h E r bi ee : ℝ) (m₀ : ℂ) (G : CellGrid l) (Z₁ e Pe : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ), u₀ ≤ u →
    let H0 := Anderson2D.hopping l - ((∑ j, B j) + diagonal fun x => (e x : ℂ))
    let d := stateData' H0 E (1 / u) (Z₁, r + -(2 * Real.log h))
    JumpIn κ (2 * m) u h E r (jumpLog C u) Z₁ (fun x => -e x) cg B d →
    JumpRule h (listCost u) (sizeCut u) e Pe →
    (∀ x, ∑ z with (AndersonEdge.torusDist x z : ℝ) ≤ ellOf d, |e z| ≤ u ^ κ) →
    |r - insertTime u| ≤ 1 → Real.log l ≤ 14 * u → ellOf d ≤ l →
    StartState c k Ck bi ee m₀ G H0 E (1 / u) (r + -(2 * Real.log h)) Z₁ →
      JumpOut (c.marked τ) k m (Ck + τ) (bi + τ) (ee + τ) (jumpLog C u)
        (Real.exp (-(listCost u / 32))) CG r (-(2 * Real.log h)) m₀ G H0 (fun x => e x - Pe x) E
        (1 / u) Z₁

/-- **The change at `i` on the path**, §35 [sec:compress] with the constants of the schedule, after
the constants `y` of the legs: from the left limit at `i` to the start of the next leg, for a host
in the ranges of §35, on the native event and the weighted bound (35.7) [eq:I8]. -/
def ChangeStep (up : ℕ → ℕ) (R : LegRule) (J D κ : ℝ) (𝒞 : SiteFam) (w : WarmConst) (CG : ℝ)
    (y : ℕ → LegCore) : Prop :=
  ∀ Cb : ℝ, 10 ≤ Cb → ∀ (tol : ℝ) (x : ℕ → LegPar), LegsFit up R J D y tol x →
    ∀ C : ℝ, 3 ≤ C → ∃ u₀ : ℝ, ∀ (θ cV CL : ℝ) (𝒲 : ListRule) (C4 : ℕ → ℝ)
      (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀ a ε N0 AF : ℝ), u₀ ≤ H.u →
      Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
      RestartScale l H.u H.h (4 - H.d) → Real.log l ≤ 14 * H.u →
      ∀ ω : GridSpace (Site l) n Ωs, Q.LeftState (stageOf w x CG θ Cb 𝒲 cV CL C4) H 0 ω →
      let d := nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op (stageOf w x CG θ Cb 𝒲 cV CL C4) H 0 ω) (Q.nd 1)
        ω
      ellOf d ≤ l →
      LocalGood H.h (H.u ^ κ) 0 (H.u ^ κ) (nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1 →
      WBound (ellOf d) (2 * (2 * (x 1).k + 20)) d.G (Real.exp (jumpLog C H.u)) →
      (∀ z, Real.exp (-jumpLog C H.u) ≤ d.y z) →
        Q.StartRec (stageOf w x CG θ Cb 𝒲 cV CL C4) H 1 ω ∧
          JumpPair (2 * (x 1).k + 20) (jumpLog C H.u) (Real.exp (-(listCost H.u / 32))) d
            (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op (stageOf w x CG θ Cb 𝒲 cV CL C4) H 1 ω) (Q.nd 1)
              ω)

/-- The constant `C_G` of the change at `i` reads the low data at `s_w` and the output of the first
leg only, and it comes before the rule of the ceilings and before the constants of all other legs:
it belongs to the fixed loss `legLoss O₀`. The change is taken a second time at the loss
`min(legLoss O₀, e_M)`, which only moves the threshold in `u`. -/
theorem change_on_path {J D κ : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ} (hκ : 0 ≤ κ)
    (hup : ∀ k, k ≤ up k) {c₀ : LegLow} {O₀ : LegOut} (hc₀ : c₀.First) (hO₀ : O₀.Holds) :
    ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG → ∀ (R : LegRule) (y : ℕ → LegCore), (y 0).c = c₀ →
      (y 0).O = O₀ → ChangeStep up R J D κ 𝒞 w CG y := by
  -- `C_G` at the fixed loss, from the low data at `s_w` and the output of the first leg
  obtain ⟨CG₀, hker⟩ : ∃ CG₀ : ℝ, ChangeAt κ (nextLow c₀ O₀ (1 / 32)) (legLoss O₀) CG₀ := by
    have h2 : 0 < legLoss O₀ := lt_min (by norm_num) (half_pos hO₀.form.1)
    have h3 : legLoss O₀ ≤ O₀.bf / 2 := min_le_right _ _
    have h4 : legLoss O₀ ≤ 1 / 32 := min_le_left _ _
    have h5 : (nextLow c₀ O₀ (1 / 32)).b = O₀.bf := rfl
    have h6 : (nextLow c₀ O₀ (1 / 32)).qin = 1 / 32 := rfl
    obtain ⟨CG₀, -, h⟩ := jump_node κ hκ (nextLow c₀ O₀ (1 / 32))
      (nextLow_ok hc₀.ok hO₀ (by norm_num)) (legLoss O₀)
      ⟨h2, by rw [h5]; linarith [hO₀.form.1], by rw [h6]; linarith⟩
    exact ⟨CG₀, h⟩
  refine ⟨CG₀, fun CG hCG R y hyc hyO Cb hCb tol x hx C hC => ?_⟩
  rw [← hyc, ← hyO, ← hx.2.1 0] at hker
  obtain ⟨hlow, hok, hnext⟩ := hx.1
  have hy := hok 0 (Nat.zero_le _)
  have hN := hnext 0 (Nat.succ_pos _)
  have hlow' : (nextLow (x 0).c (x 0).O (1 / 32)).low = lowOrders lastLevel := hlow.low
  set c := nextLow (x 0).c (x 0).O (1 / 32) with hcd
  have hc : c.Ok := nextLow_ok hy.low hy.out (by norm_num)
  have h2 : 0 < legLoss (x 0).O := lt_min (by norm_num) (half_pos hy.out.form.1)
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = min (legLoss (x 0).O) (x 0).eM := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτd]; exact lt_min h2 hy.pos.2.2.2
  have hτ1 : τ ≤ legLoss (x 0).O := by rw [hτd]; exact min_le_left _ _
  have hτ2 : τ ≤ (x 0).eM := by rw [hτd]; exact min_le_right _ _
  have h3 : legLoss (x 0).O ≤ (x 0).O.bf / 2 := min_le_right _ _
  have h4 : legLoss (x 0).O ≤ 1 / 32 := min_le_left _ _
  have h5 : c.b = (x 0).O.bf := rfl
  have h6 : c.qin = 1 / 32 := rfl
  obtain ⟨CG₁, -, hnode⟩ := jump_node κ hκ c hc τ
    ⟨hτ0, by rw [h5]; linarith [hy.out.form.1], by rw [h6]; linarith⟩
  obtain ⟨u₁, hu₁, hent⟩ := entry_at_insert (x 0).O.C (x 0).CD Cb hy.pos.1.le hCb
  have hk600 : 600 ≤ (x 1).k := (hok 1 (by unfold lastLevel; omega)).stop.2.2.2
  obtain ⟨Ck, hCk⟩ : ∃ Ck, Ck = max 0 ((x 0).O.K 0 + (x 0).Ch) := ⟨_, rfl⟩
  have hord : ∀ j ∈ c.low, j + 3 ≤ 2 * (x 1).k + 20 := fun j hj => by
    have h1 : 1 ≤ lastLevel + 1 := by omega
    have h7 := (hok 1 h1).stop
    have h8 := h7.2.2.1.order.2 j (by
      rw [hx.1.lists 1 h1, returnsLeft_ends.2.1, ← hlow']
      exact hj)
    have h9 := h7.2.1
    omega
  have hCk0 : 0 ≤ Ck := by rw [hCk]; exact le_max_left _ _
  obtain ⟨u₂, hu₂, hnode⟩ := hnode C hC (2 * (x 1).k + 20) (x 1).k le_rfl hord Ck hCk0
  obtain ⟨u₄, -, hker⟩ := hker C hC (2 * (x 1).k + 20) (x 1).k le_rfl hord Ck hCk0
  obtain ⟨u₃, hu₃, hrad⟩ := jump_radius
  refine ⟨max (max u₁ u₄) (max u₂ u₃), fun θ cV CL 𝒲 C4 H l kt n _ _ Ωs _ Q A₀ a ε N0 AF hu hQ
    hscale hvol ω
    hL hell hnat hW hlow => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨g₁, g₄⟩, g₂, g₃⟩ := hu
  set K := stageOf w x CG θ Cb 𝒲 cV CL C4 with hK
  have hu2 : 2 ≤ H.u := hu₂.trans g₂
  have hu0 : 0 < H.u := by linarith
  have hlogu : 0 ≤ Real.log H.u := Real.log_nonneg (by linarith)
  have hh0 : 0 < H.h := Real.exp_pos _
  obtain ⟨nl, cg, Bl, hlay, hop0, hop1⟩ := op_split Q K H hQ.resid ω
  -- the clock
  obtain ⟨ht0, ht1, -⟩ := hQ.times
  have hclock : gridTime Q.g (Q.nd 1) = Q.t H 1 + -(2 * Real.log H.h) := by
    unfold AsmPath.t physTime; ring
  have hi0 : 1 ≤ insertTime H.u := by
    unfold insertTime
    exact Real.one_le_rpow (by linarith) (by unfold fineExp; norm_num)
  have ht : 0 ≤ Q.t H 1 := by linarith
  -- the state before the change
  set Z := (nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1 with hZ
  have hL' : StartState c (x 0).k (x 0).Ch (K.bl H.u Q.τ 0 (Q.t H 1)) ((x 0).e + (x 0).eM) Q.m₀
      (Q.G 1) (Q.op K H 0 ω) (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd 1)) Z := hL
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' (Q.op K H 0 ω) (4 - H.d) (1 / H.u)
      (Z, gridTime Q.g (Q.nd 1)) := ⟨_, rfl⟩
  have hdd : nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω = d := by rw [hd]; rfl
  rw [hdd] at hell hW hlow
  have hγ : 0 < 1 / H.u := one_div_pos.2 hu0
  have hmass : ∀ a, 0 ≤ d.mass a := by
    rw [hd]; exact fun a => ordLegs_mass_nonneg _ _ hγ _ a
  -- the high data at the order of the next leg
  have hhigh : EntranceHigh d (x 1).k Ck (Q.G 1) := by
    have h7 : EntranceHigh d (x 0).k (x 0).Ch (Q.G 1) := by rw [hd]; exact hL'.high
    refine high_const hmass ?_ (high_mono hmass ((hup _).trans hN.order) h7)
    have h8 : d.J 0 ≤ (x 0).O.K 0 := by
      rw [hd]; exact hL'.moments 0 (by rw [hlow']; exact (lowOrders_ok _).1)
    rw [hCk]
    exact le_trans (by linarith) (le_max_right _ _)
  have hCk' : Ck = (x 0).O.K 0 + (x 0).Ch := by
    rw [hCk]
    refine max_eq_right ?_
    have h7 := hL'.moments 0 (by rw [hlow']; exact (lowOrders_ok _).1)
    have h8 := hL'.high.1
    rw [← hd] at h7 h8
    have h9 := moment_nonneg hmass 0
    have h10 := moment_nonneg hmass (2 * (x 0).k)
    have h11 : c.K 0 = (x 0).O.K 0 := rfl
    linarith
  have hS : StartState c (x 1).k Ck (K.bl H.u Q.τ 0 (Q.t H 1)) ((x 0).e + (x 0).eM) Q.m₀ (Q.G 1)
      (Q.op K H 0 ω) (4 - H.d) (1 / H.u) (gridTime Q.g (Q.nd 1)) Z :=
    { hL' with high := by rw [← hd]; exact hhigh }
  -- the input of §35
  have hneg : Q.op K H 0 ω = (Anderson2D.hopping l - ∑ j, Bl j) +
      diagonal fun x => ((-Q.eAt K H ω x : ℝ) : ℂ) := by
    rw [hop0]
    ext y z
    by_cases hyz : y = z
    · subst hyz
      simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq, Complex.ofReal_neg]
      ring
    · simp [Matrix.diagonal_apply_ne _ hyz]
  obtain ⟨hs1, hs2⟩ := state_shift (Anderson2D.hopping l - ∑ j, Bl j) (4 - H.d) (1 / H.u)
    (gridTime Q.g (Q.nd 1)) Z fun x => -Q.eAt K H ω x
  rw [← hneg] at hs1 hs2
  have hclock' : gridTime Q.g (Q.nd 1) = Q.t H 1 - 2 * Real.log H.h := by rw [hclock]; ring
  have hjl : Real.log H.u ≤ jumpLog C H.u ∧ 1 ≤ jumpLog C H.u := by
    unfold jumpLog
    have := Real.sqrt_nonneg (insertTime H.u)
    constructor <;> nlinarith
  have hIn : JumpIn κ (2 * (2 * (x 1).k + 20)) H.u H.h (4 - H.d) (Q.t H 1) (jumpLog C H.u) Z
      (fun x => -Q.eAt K H ω x) cg Bl d :=
    { scale := hscale
      range := ⟨hu2, ht, hjl.2, hjl.1⟩
      native := hnat
      marked := fun y m h7 h8 h9 => by
        simpa only [neg_sq, AsmPath.eAt] using hQ.resid.localSq ω (Q.left K H ω 0) y m h7 h8 h9
      blocks := hlay
      root := by rw [← hclock']; exact hs1.1 hL'.root
      state := by rw [← hclock', hd]; exact hs2
      weight := hW
      low := hlow }
  have hell' : H.h * ellOf d = H.u * Real.exp (Q.t H 1 / 2) := (jumpIn_basic hIn).2.2.1
  have hnear : ∀ y, ∑ z with (AndersonEdge.torusDist y z : ℝ) ≤ ellOf d,
      |Q.eAt K H ω z| ≤ H.u ^ κ := by
    intro y
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      fun _ _ _ => abs_nonneg _) (hQ.resid.near ω (Q.left K H ω 0) y)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    calc H.h * AndersonEdge.torusDist y z ≤ H.h * ellOf d := mul_le_mul_of_nonneg_left hz hh0.le
      _ ≤ _ := by rw [hell']; exact hrad H.u (Q.t H 1) g₃ (by linarith)
  -- the change
  have hout := hnode l H.u H.h (4 - H.d) (Q.t H 1) (K.bl H.u Q.τ 0 (Q.t H 1))
    ((x 0).e + (x 0).eM) Q.m₀ (Q.G 1) Z (Q.eAt K H ω) (Q.PeAt K H ω) nl cg Bl g₂
  dsimp only at hout
  rw [← hclock, ← hop0, ← hd] at hout
  have ht1' : |Q.t H 1 - insertTime H.u| ≤ 1 :=
    abs_le.2 ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
  have hout := hout hIn (hQ.resid.jump ω (Q.left K H ω 0)) hnear ht1' hvol hell hS
  have hout' := hker l H.u H.h (4 - H.d) (Q.t H 1) (K.bl H.u Q.τ 0 (Q.t H 1))
    ((x 0).e + (x 0).eM) Q.m₀ (Q.G 1) Z (Q.eAt K H ω) (Q.PeAt K H ω) nl cg Bl g₄
  dsimp only at hout'
  rw [← hclock, ← hop0, ← hd] at hout'
  have hout' := hout' hIn (hQ.resid.jump ω (Q.left K H ω 0)) hnear ht1' hvol hell hS
  have hst := hout.start
  rw [← hclock, ← hop1] at hst
  refine ⟨⟨?_, ?_⟩, ?_⟩
  rotate_right
  · have h7 := hout.pair
    rw [← hclock, ← hop1, ← hd] at h7
    rw [hdd]
    exact h7
  · have h7 : K.bl H.u Q.τ 0 (Q.t H 1) + τ ≤ K.b H.u Q.τ 1 := by
      have h8 := hent H.u (Q.t H 1) g₁ ht (by linarith)
      have h9 : K.bl H.u Q.τ 0 (Q.t H 1) = (x 0).O.C * (1 + Cb * (1 + Real.log H.u)) +
          √(1 + Q.t H 1) + (x 0).CD * ((1 + Q.t H 1) / √H.u) := rfl
      have h10 : K.b H.u Q.τ 1 = Cb * (1 + √(insertTime H.u) + Real.log H.u) := rfl
      rw [h9, h10]; linarith
    have h8 : K.c 1 = c.marked (legLoss (x 0).O) := hN.low
    rw [h8]
    refine start_weaken hτ1 (by rw [h6]; linarith) ?_ h7 ?_ hγ hst
    · have h9 : K.Ck 1 = (x 0).O.K 0 + (x 0).Ch + 1 := hN.high
      rw [h9, hCk']; linarith
    · have h9 := hN.emp
      have h10 : K.e 1 = (x 1).e := rfl
      rw [h10]; linarith
  · have h7 := kernel_weaken hCG ht hout'.kernel
    rw [← hclock, ← hop1] at h7
    exact h7

end OnPath

/-- (L) [eq:lower] from the gates: the legs, §§35, 42, 43.2, the bound (38.2) [eq:D11] at the
selected sites, §§39 to 41 at these sites with the probability of (40.2) [eq:D13], the path, (43.2)
[eq:L45] and the last leg. The constant of the scalar of (38.2) comes before the gate of §§39 to 41,
the smallness `ε` and the thresholds of §40 come from (40.2). -/
theorem lower_of_gates (hP : PathStmt) (hC : GateStmt ChangeClaim) (hR : GateStmt RestoreClaim)
    (hL : GateStmt ListClaim) (hG : ∃ C : ℝ → ℝ, GateStmt (GrowthClaim C))
    (hS : ∀ (C : ℝ → ℝ) (ε R₀ : ℝ), 0 < ε → ∀ k₀ : ℕ, GateStmt (SiteClaim C ε R₀ k₀))
    (hF : RemovalStmt) (hT : LastStmt) : LowerStmt := by
  obtain ⟨c, hc, ε, hε, R₀, k₀, hD⟩ := centered_frozen
  obtain ⟨C, hG⟩ := hG
  exact lower_of_frame hP (node_of_gates leg_gate hC hR hL (late_of_sections hc hD
    (sections_of_sites hG (hS C ε R₀ hε k₀)))) hF hT

/-- A statement on the paths that holds for `c_*` small after `J_ref`, for a rule of the tests that
contains a given one, and for `u` large after `κ`, `θ` and `c_*`, holds after the legs. -/
theorem afterLegs_of_path {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore} (hJ : 1 ≤ J) (𝒲₀ : ListRule) (h𝒲₀ : 𝒲₀.Ok)
    {S : ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero l]
      [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs → Prop}
    (h : ∀ θ : ℝ, 0 < θ → ∀ 𝒲 : ListRule, 𝒲.Ok → 𝒲₀.Sub 𝒲 → ∀ b : ℝ, 0 < b → ∀ cs : ℝ, 0 < cs →
      (11 + 2 * J) * cs ≤ 1 / 2 → ∃ u₀ : ℝ, ∀ (x : ℕ → LegPar) (K : StageConst) (H : HostPar)
      (η : ℝ) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (ε N0 AF : ℝ), u₀ ≤ H.u →
      HostParams cs J (1 / 2) H.u H.T H.M H.d l → K.θ = θ → K.rule = 𝒲 →
      Q.Ok K H A₀ κ 𝒞 a ε N0 AF D → S x K H b η Q) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y S := by
  refine ⟨1, one_pos, fun θ hθ _ => ⟨0, fun Cb _ => ⟨1, one_pos, fun x _ =>
    ⟨𝒲₀, h𝒲₀, fun 𝒲 h1 h2 cV _ => ⟨0, 0, id, fun CL C4 _ _ _ => ⟨1, one_pos, fun b hb _ =>
    ⟨1, one_pos, fun ε _ _ => ⟨1 / (2 * (11 + 2 * J)), by positivity, fun cs hcs hcs' => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have h3 : (11 + 2 * J) * cs ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hcs'
    linarith
  obtain ⟨u₀, h⟩ := h θ hθ 𝒲 h1 h2 b hb cs hcs h3
  exact ⟨0, fun AF _ => ⟨0, fun N0 _ η _ => ⟨1 / 2, u₀, by norm_num, fun H l kt n _ _ Ωs _ Q hu hH
    hQ => h x _ H η l kt n Ωs Q ε N0 AF hu hH rfl rfl hQ⟩⟩⟩

end AndersonEdge
