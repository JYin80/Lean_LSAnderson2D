module

public import AndersonEdge.Assembly.Joins
public import AndersonEdge.Assembly.PathGrid

/-!
# The path at the time `i`

The passage from one gate to another, §43.1 [sub:joint-1], and the ranges of §35 [sec:compress] for
the state of the path before the change at `i`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- **The first lines of a gate**: a statement up to the legs implies another one when the failure
power is at least `D₁`, `C_G ≥ 0`, the low data at `s_w` are the first ones and the constants of the
legs have legs with any small errors, §43.1 [sub:joint-1]. -/
theorem LegsFrame.use {A₀ J : ℝ} {T T' : ∀ (_a _κ : ℝ) (_𝒞 : SiteFam) (_w : WarmConst) (_D : ℝ)
    (_up : ℕ → ℕ) (_R : LegRule) (_CG : ℝ) (_y : ℕ → LegCore), Prop} (D₁ : ℝ)
    (h : LegsFrame A₀ J T)
    (hT : 10 ≤ A₀ → 1 ≤ J → ∀ (a κ : ℝ) (𝒞 : SiteFam) (w : WarmConst) (D : ℝ) (up : ℕ → ℕ)
      (R : LegRule) (CG : ℝ) (y : ℕ → LegCore), 0 < a → 0 < κ → 𝒞.Ok κ → w.Ok κ → D₁ ≤ D → 0 ≤ CG →
        (y 0).c.First → CoresOk up R J D y → T a κ 𝒞 w D up R CG y → T' a κ 𝒞 w D up R CG y) :
    LegsFrame A₀ J T' := by
  intro hA hJ
  obtain ⟨D₀, up₀, h⟩ := h hA hJ
  refine ⟨max D₀ D₁, up₀, fun D up hD hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO => ?_⟩
  obtain ⟨CG₀, h⟩ := h D up ((le_max_left _ _).trans hD) hup a κ 𝒞 w ha hκ h𝒞 hw c₀ O₀ hc hO
  refine ⟨max CG₀ 0, fun CG hCG => ?_⟩
  obtain ⟨R₀, h⟩ := h CG ((le_max_left _ _).trans hCG)
  exact ⟨R₀, fun R hR y hyc hyO hy => hT hA hJ a κ 𝒞 w D up R CG y ha hκ h𝒞 hw
    ((le_max_right _ _).trans hD) ((le_max_right _ _).trans hCG) (by rw [hyc]; exact hc) hy
    (h R hR y hyc hyO hy)⟩

/-- A statement after the legs implies another one if the implication holds on every path when the
errors of the legs are small after the constant of the entries, which is at least `B`, `c_*` is
small after the rate `b`, the exponent of the grid is nonnegative, and `u` is large after `c_*`. -/
theorem AfterLegs.imp_late {A₀ J κ a D CG : ℝ} {𝒞 : SiteFam} {w : WarmConst} {up : ℕ → ℕ}
    {R : LegRule} {y : ℕ → LegCore}
    {S S' : ∀ (_x : ℕ → LegPar) (_K : StageConst) (_H : HostPar) (_b _η : ℝ) {l kt n : ℕ} [NeZero l]
      [NeZero kt] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)], AsmPath l kt n Ωs → Prop}
    (h : AfterLegs A₀ J κ 𝒞 w a D up R CG y S)
    (B : ℝ) (hS : ∀ Cb : ℝ, B ≤ Cb → ∃ t : ℝ, 0 < t ∧ ∀ x : ℕ → LegPar, LegsFit up R J D y t x →
      ∀ b : ℝ, 0 < b → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ c₁ → ∃ u₁ : ℝ,
      ∀ (θ : ℝ) (𝒲 : ListRule) (cV CL : ℝ) (C4 : ℕ → ℝ) (H : HostPar) (η : ℝ) (l kt n : ℕ)
        [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (Q : AsmPath l kt n Ωs) (ε N0 AF : ℝ), 0 ≤ θ → θ ≤ 1 → 0 ≤ AF → u₁ ≤ H.u → 1 ≤ H.T →
        H.T ≤ H.u → HostParams cs J (1 / 2) H.u H.T H.M H.d l →
        Q.Ok (stageOf w x CG θ Cb 𝒲 cV CL C4) H A₀ κ 𝒞 a ε N0 AF D →
        S x (stageOf w x CG θ Cb 𝒲 cV CL C4) H b η Q →
        S' x (stageOf w x CG θ Cb 𝒲 cV CL C4) H b η Q) :
    AfterLegs A₀ J κ 𝒞 w a D up R CG y S' := by
  obtain ⟨p₂, q₂, h⟩ := h
  refine ⟨min p₂ 1, lt_min q₂ one_pos, fun θ h2 h3 => ?_⟩
  obtain ⟨p₃, h⟩ := h θ h2 (h3.trans (min_le_left _ _))
  refine ⟨max p₃ B, fun Cb h4 => ?_⟩
  obtain ⟨t₀, s₀, h⟩ := h Cb ((le_max_left _ _).trans h4)
  obtain ⟨t₁, s₁, hS⟩ := hS Cb ((le_max_right _ _).trans h4)
  refine ⟨min t₀ t₁, lt_min s₀ s₁, fun x hx => ?_⟩
  obtain ⟨𝒲₀, w₀, h⟩ := h x (hx.mono (min_le_left _ _))
  refine ⟨𝒲₀, w₀, fun 𝒲 w₁ w₂ cV hcV => ?_⟩
  obtain ⟨p₄, r₄, g, h⟩ := h 𝒲 w₁ w₂ cV hcV
  refine ⟨p₄, r₄, g, fun CL C4 h5 h6 h7 => ?_⟩
  obtain ⟨p₅, q₅, h⟩ := h CL C4 h5 h6 h7
  refine ⟨p₅, q₅, fun b h8 h9 => ?_⟩
  obtain ⟨c₁, hc₁, hS⟩ := hS x (hx.mono (min_le_right _ _)) b h8
  obtain ⟨p₆, q₆, h⟩ := h b h8 h9
  refine ⟨p₆, q₆, fun ε h10 h11 => ?_⟩
  obtain ⟨c₀, q₈, h⟩ := h ε h10 h11
  refine ⟨min c₀ (min c₁ 1), lt_min q₈ (lt_min hc₁ one_pos), fun cs h14 h15 => ?_⟩
  obtain ⟨u₁, hu₁⟩ := hS cs h14 (h15.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨r₆, h⟩ := h cs h14 (h15.trans (min_le_left _ _))
  refine ⟨max r₆ 0, fun AF h12 => ?_⟩
  obtain ⟨p₇, h⟩ := h AF ((le_max_left _ _).trans h12)
  refine ⟨p₇, fun N0 h13 η hη => ?_⟩
  obtain ⟨p₉, r₉, q₉, h⟩ := h N0 h13 η hη
  refine ⟨min p₉ (1 / 2), max r₉ (max u₁ (1 / cs)), lt_min q₉ (by norm_num),
    fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, g₂, g₃⟩ := hu
  have h16 : 0 < H.u := (one_div_pos.2 h14).trans_le g₃
  have h17 : 1 ≤ H.T := by
    rw [hH.time]; rwa [div_le_iff₀ h14, mul_comm] at g₃
  have h18 : H.T ≤ H.u := by
    rw [hH.time]
    exact mul_le_of_le_one_left h16.le (h15.trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact hu₁ θ 𝒲 cV CL C4 H η l kt n Ωs Q ε N0 AF h2.le (h3.trans (min_le_right _ _))
    ((le_max_right _ _).trans h12) g₂ h17 h18
    { hH with gap_le := hH.gap_le.trans (min_le_right _ _),
              side := hH.side.trans (min_le_right _ _) } hQ
    (h H l kt n Ωs Q g₁ { hH with gap_le := hH.gap_le.trans (min_le_left _ _),
                                  side := hH.side.trans (min_le_left _ _) } hQ)

section Path

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}

/-- The signed layers with a larger constant. -/
theorem signedLayers_mono {h M M' : ℝ} (hh : M ≤ M') {nl : ℕ} {cg : Fin nl → CellGrid l}
    {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hD : SignedLayers h M cg D) :
    SignedLayers h M' cg D :=
  ⟨hD.one_le.trans hh, hD.layers.trans hh, hD.real, hD.block,
    fun j => opNormLe_mono (hD.norm j) (mul_nonneg (by linarith [hD.one_le]) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _)),
    fun j I => (hD.rank j I).trans hh, fun j x y h => (hD.range j x y h).trans hh,
    fun j x m h1 h2 h3 => (hD.meet j x m h1 h2 h3).trans hh⟩

/-- **The structural properties of the path at a larger power of `u`**: the estimate of the native
potential of §24.1 [sub:native-legs-1] asks for a power at least three, and the change at `i` is
made at the power `max κ 3`. -/
theorem AsmPath.Ok.mono_pow {A₀ κ κ' a ε N0 AF D : ℝ} {𝒞 : SiteFam}
    (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hκ : κ ≤ κ') (hu : 1 ≤ H.u) :
    Q.Ok K H A₀ κ' 𝒞 a ε N0 AF D := by
  have hp : H.u ^ κ ≤ H.u ^ κ' := Real.rpow_le_rpow_of_exponent_le hu hκ
  have hR := hQ.resid
  obtain ⟨t1, t2, t3, t4, t5⟩ := hQ.tiles
  obtain ⟨St, hSt⟩ := hQ.centers
  have hs : 0 ≤ sizeCut H.u + Real.log H.u := add_nonneg (by
    unfold sizeCut; exact Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hu)
  exact { hQ with
    tiles := ⟨t1, ⟨t2.symm, t2.nonneg, t2.self, t2.width.trans hp, fun x y z =>
      (t2.triangle x y z).trans (by linarith)⟩, t3, t4, fun a b x hx z hz =>
        ⟨(t5 a b x hx z hz).1, (t5 a b x hx z hz).2.trans (by linarith)⟩⟩
    resid := { hR with
      real := fun ω a => ⟨(hR.real ω a).1, fun x => ((hR.real ω a).2 x).trans hp⟩
      layers := fun ω S => by
        obtain ⟨nl, cg, Bl, h1, h2⟩ := hR.layers ω S
        exact ⟨nl, cg, Bl, signedLayers_mono hp h1, h2⟩
      factor := fun a => by
        obtain ⟨N, W, s, r, h1, h2⟩ := hR.factor a
        exact ⟨N, W, s, r, h1, fun ω =>
          ⟨{ (h2 ω).1 with cols := (h2 ω).1.cols.trans hp }, (h2 ω).2⟩⟩
      localSq := fun ω S x m h1 h2 h3 => (hR.localSq ω S x m h1 h2 h3).trans
        (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
      near := fun ω S x => (hR.near ω S x).trans hp }
    centers := ⟨St, { hSt with
      good := fun ω hω S h1 h2 h3 => by
        have h := hSt.good ω hω S h1 h2 h3
        exact { h with
          mem := fun j => by
            obtain ⟨a, ha, z, hz, h4⟩ := h.mem j
            exact ⟨a, ha, z, hz, h4.trans (by linarith)⟩
          top := fun hf j => (h.top hf j).trans
            (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
          count := h.count.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ hs)) } }⟩ }

/-- The length at `i` against the scaled side: `log u + (i + 1)/2 ≤ 4c_*u` for large `u`. -/
private theorem changeIn_length {cs : ℝ} (hcs : 0 < cs) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → Real.log u + (insertTime u + 1) / 2 ≤ 4 * (cs * u) := by
  have h1 := Real.isLittleO_log_id_atTop.def hcs
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 - 3 * fineExp by
    unfold fineExp; norm_num)).eventually_ge_atTop (1 / cs)
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1 ((h1.and h2).and
    ((Filter.eventually_ge_atTop (1 / cs)).and (Filter.eventually_ge_atTop 1)))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h u hu
  have hu0 : 0 < u := by linarith
  rw [div_le_iff₀ hcs] at h2 h3
  rw [id, Real.norm_of_nonneg (Real.log_nonneg h4), Real.norm_of_nonneg hu0.le] at h1
  have h5 : insertTime u ≤ cs * u := by
    have h6 : u ^ (1 - 3 * fineExp) * u ^ (3 * fineExp) = u := by
      rw [← Real.rpow_add hu0, sub_add_cancel, Real.rpow_one]
    have h7 : 0 ≤ u ^ (3 * fineExp) := Real.rpow_nonneg hu0.le _
    unfold insertTime
    calc u ^ (3 * fineExp) = 1 * u ^ (3 * fineExp) := (one_mul _).symm
      _ ≤ u ^ (1 - 3 * fineExp) * cs * u ^ (3 * fineExp) := mul_le_mul_of_nonneg_right h2 h7
      _ = cs * u := by rw [mul_right_comm, h6, mul_comm]
  linarith

/-- The node of `i` is not after the last node of a stage. -/
private theorem changeIn_nodes {f : ℕ → ℕ} {N : ℕ} (h : ∀ m ≤ N, f m < f (m + 1)) :
    ∀ m, m ≤ N → f 1 ≤ f (m + 1)
  | 0, _ => le_rfl
  | m + 1, hm => (changeIn_nodes h m (by omega)).trans (h (m + 1) hm).le

/-- **The ranges of the host at `i`**, §35 [sec:compress]: `log N ≤ 14u` for `(11 + 2J)c_* ≤ 1/2`,
the scaled correlation length at `i` is shorter than the torus, and the native potential at the
node of `i` has the local bounds of §24.1 [sub:native-legs-1], except with probability
`e^{−(A₀+7)T}`. -/
theorem insert_ranges (A₀ : ℝ) (hA : 0 ≤ A₀) {κ J cs : ℝ} (hκ : 3 ≤ κ) (hJ : 1 ≤ J) (hcs : 0 < cs)
    (hc : (11 + 2 * J) * cs ≤ 1 / 2) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (K : StageConst) (H : HostPar) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (κ₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam),
      u₀ ≤ H.u → HostParams cs J (1 / 2) H.u H.T H.M H.d l → Q.Ok K H A₀ κ₀ 𝒞 a ε N0 AF D →
      RestartScale l H.u H.h (4 - H.d) ∧ Real.log l ≤ 14 * H.u ∧
      (∀ ω : GridSpace (Site l) n Ωs,
        ellOf (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω) ≤ l) ∧
      gridMeasure Q.P {ω : GridSpace (Site l) n Ωs | LocalGood H.h (H.u ^ κ) 0 (H.u ^ κ)
        (nodePt Q.g H.u Q.n₀ (Q.nd 1) ω).1}ᶜ ≤ ENNReal.ofReal (Real.exp (-((A₀ + 7) * H.T))) := by
  obtain ⟨u₁, hu₁, hs⟩ := host_scale hJ one_pos hcs (by nlinarith) hc
  obtain ⟨u₂, hs₂⟩ := natEvent_prob κ (A₀ + 7) hκ (by linarith)
  obtain ⟨u₃, hs₃⟩ := changeIn_length hcs
  refine ⟨max 2 (max u₁ (max u₂ u₃)), le_max_left _ _,
    fun K H l kt n _ _ Ωs _ Q κ₀ a ε N0 AF D 𝒞 hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₀, g₁, g₂, g₃⟩ := hu
  have hu0 : 0 < H.u := by linarith
  obtain ⟨hN, -, -⟩ := hs H l (1 / 2) le_rfl g₁ hH
  have hsc := hN.base
  have hT : H.T ≤ H.u := by simpa using hN.clock
  have hh := hsc.mesh.1
  have l0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hvol : Real.log l ≤ 14 * H.u := by
    have l1 := Real.log_le_log (mul_pos hh l0) hN.side.2
    rw [Real.log_exp, Real.log_mul hh.ne' l0.ne'] at l1
    have l2 := hsc.log_le
    rw [one_div, Real.log_inv] at l2
    linarith
  obtain ⟨Ng, z, hg⟩ := hQ.grid
  obtain ⟨hn₀, hn₁⟩ := hg.start
  have hstart : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by
    unfold physTime at hn₁; linarith
  have h01 : Q.nd 0 < Q.nd 1 := hQ.nodes.2.1 0 (Nat.zero_le _)
  have h1n : Q.nd 1 ≤ n :=
    (changeIn_nodes hQ.nodes.2.1 _ le_rfl).trans hQ.nodes.2.2.1.le
  refine ⟨hsc, hvol, fun ω => ?_, ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d, d = nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω := ⟨_, rfl⟩
    have hm : d.m = H.u := by rw [hd, nodeSt, stateData', one_div_one_div]
    have hβ : d.β = Real.exp (-(Q.t H 1 + -(2 * Real.log H.h))) / d.m := by
      have e : Q.t H 1 + -(2 * Real.log H.h) = gridTime Q.g (Q.nd 1) := by
        unfold AsmPath.t physTime; ring
      rw [hm, e, hd, nodeSt, stateData', nodePt, remVar]
      ring
    rw [← hd, ellOf_elapsed d (by rw [hm]; exact hu0) hβ, hm]
    have h2 := hs₃ H.u g₃
    rw [← hH.time] at h2
    have h3 : (Q.t H 1 + -(2 * Real.log H.h)) / 2 = Q.t H 1 / 2 - Real.log H.h := by ring
    rw [h3, Real.exp_sub, Real.exp_log hh, ← mul_div_assoc, div_le_iff₀ hh, mul_comm (l : ℝ)]
    refine le_trans ?_ hN.side.1
    calc H.u * Real.exp (Q.t H 1 / 2) = Real.exp (Real.log H.u + Q.t H 1 / 2) := by
          rw [Real.exp_add, Real.exp_log hu0]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [hQ.times.2.1.2])
  · refine (measure_mono (Set.compl_subset_compl.2 fun ω hω => ?_)).trans
      ((hs₂ l H.u H.h (4 - H.d) g₂ hsc hvol n Q.g Q.n₀ Ωs Q.P hn₀ hstart).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · exact hω (Q.nd 1) (hQ.nodes.1.trans h01).le h1n
    · have := mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ A₀ + 7)
      linarith

/-- (35.5) [eq:I5] at `i` on the path: the states before and after the change at the node of `i`,
with the logarithm `C(1 + √i + log u)`. -/
def AsmPath.PairAt (Q : AsmPath l kt n Ωs) (K : StageConst) (H : HostPar) (C : ℝ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  JumpPair (2 * K.k 1 + 20) (jumpLog C H.u) (Real.exp (-(listCost H.u / 32)))
    (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 0 ω) (Q.nd 1) ω)
    (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H 1 ω) (Q.nd 1) ω)

end Path

end AndersonEdge
