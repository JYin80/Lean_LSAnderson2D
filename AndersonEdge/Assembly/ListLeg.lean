module

public import AndersonEdge.Assembly.ChangeIn
public import AndersonEdge.Assembly.ListGram

/-!
# The lists on a leg

§43.2 [sub:joint-2]: (43.1) [eq:L43] on the leg from a stage to its left limit, the ceiling of the
fourth norms, and the first half of the gate of the lists.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.Return Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- Finitely many real numbers have an upper bound. -/
private theorem listLeg_upper (N : ℕ) (f : ℕ → ℝ) : ∃ M : ℝ, ∀ m < N, f m ≤ M := by
  obtain ⟨M, hM⟩ := ((Set.finite_Iio N).image f).bddAbove
  exact ⟨M, fun m hm => hM ⟨m, hm, rfl⟩⟩

/-- The ceiling of the fourth norms at the end of a leg: from (34.2) [eq:restr] the normalized
fourth norm of a protected list is at most half of the next ceiling, which is a fixed function of
the ceiling at the start. -/
theorem fourth_on_path (A₀ J : ℝ) : LegsFrame A₀ J fun a κ 𝒞 w D up R CG y =>
    AfterLegs A₀ J κ 𝒞 w a D up R CG y fun _ K H _ _ _ _ _ _ _ _ _ Q => ∀ m ≤ lastLevel,
      gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧
        Q.GramAt K H (K.CL * (m + 3 / 2)) m (Q.nd (m + 1)) ω ∧
        ¬ Q.FourthAt K H (K.C4 (m + 1) / 2) m (Q.nd (m + 1)) ω}) ≤ failUnit (A₀ + 1) H := by
  intro hA hJ
  obtain ⟨CV, hCV⟩ := guard_const
  refine ⟨A₀ + 8, fun k => k + 300, fun D up hD hup a κ 𝒞 w ha hκ _ hw c₀ O₀ _ _ =>
    ⟨0, fun CG hCG => ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => 0⟩, fun R _ y _ _ hy => ?_⟩⟩⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨x₀, hx₀⟩ := hy 1 one_pos
  -- the constants of the legs before the errors
  have hyk : ∀ m ≤ lastLevel, 300 ≤ (y m).k := by
    intro m hm
    have h1 := (hx₀.1.2.2 m (by omega)).order
    rw [← hx₀.2.1 m]
    exact (Nat.le_add_left _ _).trans ((hup (x₀ (m + 1)).k).trans h1)
  have hstop : ∀ m ≤ lastLevel, (y m).S.k = (y m).k ∧ (y m).S.Ok (y m).c.low := by
    intro m hm
    have h1 := (hx₀.1.2.1 m (by omega)).stop
    rw [← hx₀.2.1 m]
    exact ⟨h1.2.1, h1.2.2.1⟩
  -- the sources
  choose! C0 Cκ a₀ csr εr hRpos AFr N0r hRm using fun m (hm : m ≤ lastLevel) =>
    listGram_sources CV CG hCG (y m) D hD0 m (hyk m hm) (hstop m hm).1 (hstop m hm).2
  -- the ceiling and the empirical error
  obtain ⟨Cm, hCm⟩ := listLeg_upper (lastLevel + 1) fun m => 4 * C0 m ^ 2
  have hCm4 : ∀ m ≤ lastLevel, 4 * C0 m ^ 2 ≤ Cm := fun m hm => hCm m (by omega)
  obtain ⟨tol, htol, htolm⟩ := listGram_small (lastLevel + 1) εr fun m hm =>
    (hRpos m (by omega)).2.2.2.2
  -- the legs
  obtain ⟨AF', hAF'⟩ : ∃ AF' : StageConst → ℝ → ℝ → ℝ, AF' = fun _ _ _ =>
      ∑ m ∈ Finset.range (lastLevel + 1), |AFr m| := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : StageConst → ℝ → ℝ → ℝ → ℝ, N' = fun _ _ _ AF =>
      ∑ m ∈ Finset.range (lastLevel + 1), |N0r m AF| := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ₀, h⟩ := legs_on_path A₀ J κ 𝒞 w a D up R CG hJ hD0 ha hκ hw y hy
    (fun _ => tol) (fun _ => htol) AF' N'
  refine ⟨θ₀, hθ₀, fun θ h2 h3 => ?_⟩
  obtain ⟨Cb₀, h⟩ := h θ h2 h3
  refine ⟨Cb₀, fun Cb h4 => ?_⟩
  obtain ⟨t₀, s₀, h⟩ := h Cb h4
  refine ⟨min t₀ tol, lt_min s₀ htol, fun x hx => ?_⟩
  obtain ⟨𝒲₀, w₀, h⟩ := h x (hx.mono (min_le_left _ _))
  refine ⟨𝒲₀, w₀, fun 𝒲 w₁ w₂ cV hcV => ?_⟩
  obtain ⟨p₄, r₄, g, h⟩ := h 𝒲 w₁ w₂ cV hcV
  have hκ' : 0 ≤ 𝒲.κ := zero_le_one.trans w₁.1
  have hK1 : 0 ≤ 𝒲.κ * (κ + 4) := mul_nonneg hκ' (by linarith)
  refine ⟨max p₄ 1, r₄, fun c => max (g c) Cm, fun CL C4 h5 h6 h7 => ?_⟩
  obtain ⟨p₅, q₅, h⟩ := h CL C4 ((le_max_left _ _).trans h5) h6
    fun m => (le_max_left _ _).trans (h7 m)
  refine ⟨p₅, q₅, fun b h8 h9 => ?_⟩
  obtain ⟨p₆, q₆, h⟩ := h b h8 h9
  refine ⟨p₆, q₆, fun ε h10 h11 => ?_⟩
  obtain ⟨c₁, q₈, h⟩ := h ε h10 h11
  obtain ⟨c₂, hc₂, hc₂m⟩ := listGram_small (lastLevel + 1)
    (fun m => min (csr m / (A₀ + 9)) (a₀ m / 24)) fun m hm => by
      have hm' : m ≤ lastLevel := by omega
      have h1 := (hRpos m hm').2.2.1
      have h2 := (hRpos m hm').2.2.2.1
      have hA9 : 0 < A₀ + 9 := by linarith
      exact lt_min (div_pos h2 hA9) (by positivity)
  refine ⟨min c₁ c₂, lt_min q₈ hc₂, fun cs h14 h15 => ?_⟩
  obtain ⟨r₆, h⟩ := h cs h14 (h15.trans (min_le_left _ _))
  refine ⟨r₆, fun AF h12 => ?_⟩
  obtain ⟨p₇, h⟩ := h AF h12
  refine ⟨p₇, fun N0 h13 η hη => ?_⟩
  obtain ⟨p₉, u₉, q₉, h⟩ := h N0 h13 η hη
  -- the sizes for `u` large
  have hCL1 : 1 ≤ CL := (le_max_right _ _).trans h5
  have hCL0 : 0 ≤ CL := by linarith
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ → ℝ, M0 = fun m => 400 * Cκ m + 200 * (CL * (m + 3 / 2)) + 4 :=
    ⟨_, rfl⟩
  have hM04 : ∀ m ≤ lastLevel, 4 ≤ M0 m := fun m hm => by
    have h1 := (hRpos m hm).2.1
    have h2 := mul_nonneg hCL0 (show (0 : ℝ) ≤ m + 3 / 2 by positivity)
    rw [hM0]; change 4 ≤ 400 * Cκ m + 200 * (CL * (m + 3 / 2)) + 4; linarith
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ → ℕ, Kx = fun u => ⌊𝒲.κ * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ :=
    ⟨_, rfl⟩
  have hbig : ∀ m ∈ Finset.range (lastLevel + 1), ∀ᶠ u : ℝ in Filter.atTop,
      3 ≤ u ∧ (Kx u : ℝ) ≤ u ∧
      Real.log u + 𝒲.κ * (κ + 4) * Kx u * Real.log u ≤ a₀ m * u / 2 ∧ (Kx u : ℝ) ≤ a₀ m * u ∧
      8 * M0 m * Real.log u ≤ insertTime u ∧ 16 * M0 m ^ 2 ≤ insertTime u ∧
      16 * M0 m ^ 2 ≤ u ∧ 4 * M0 m * Kx u ≤ u ∧ 1 ≤ Real.log u := by
    intro m hm
    have hm' : m ≤ lastLevel := by have := Finset.mem_range.1 hm; omega
    have ha₀ := (hRpos m hm').2.2.1
    have hM := hM04 m hm'
    have hM00 : 0 < M0 m := by linarith
    have G1 := listGram_growth hκ' (show 0 < a₀ m / (4 * (1 + 𝒲.κ * (κ + 4))) by positivity) 0
    have G3 := listGram_growth hκ' (show 0 < 1 / (8 * M0 m) by positivity) (16 * M0 m ^ 2)
    filter_upwards [G1, G3, Filter.eventually_ge_atTop (3 : ℝ),
      Filter.eventually_ge_atTop (16 * M0 m ^ 2)] with u g1 g3 g4 g5
    have hu0 : 0 < u := by linarith
    simp only [← show Kx u = ⌊𝒲.κ * u * scaleD u ^ (-(4 / 100) : ℝ)⌋₊ by rw [hKx]] at g1 g3
    obtain ⟨a1, a2, a3, -, -, -, a7, -⟩ := g1
    obtain ⟨-, c2, -, c4, c5, -, -, -⟩ := g3
    have hKu : (Kx u : ℝ) ≤ u := by
      refine c2.trans (mul_le_of_le_one_left hu0.le ?_)
      rw [div_le_one (by positivity)]
      linarith
    have hsum : Real.log u + 𝒲.κ * (κ + 4) * Kx u * Real.log u ≤ a₀ m * u / 2 := by
      have h1 := mul_le_mul_of_nonneg_left a1 hK1
      have h2 : (1 + 𝒲.κ * (κ + 4)) * (a₀ m / (4 * (1 + 𝒲.κ * (κ + 4))) * u) =
          a₀ m * u / 4 := by
        have : (1 + 𝒲.κ * (κ + 4)) ≠ 0 := by positivity
        field_simp
      have h3 := mul_nonneg ha₀.le hu0.le
      linarith
    have hKa : (Kx u : ℝ) ≤ a₀ m * u :=
      a2.trans (mul_le_mul_of_nonneg_right (div_le_self ha₀.le (by linarith)) hu0.le)
    have h8l : 8 * M0 m * Real.log u ≤ insertTime u := by
      have h1 := mul_le_mul_of_nonneg_left c4 (show 0 ≤ 8 * M0 m by positivity)
      have h2 : 8 * M0 m * (1 / (8 * M0 m) * insertTime u) = insertTime u := by field_simp
      rwa [h2] at h1
    have h4K : 4 * M0 m * Kx u ≤ u := by
      have h1 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 4 * M0 m by positivity)
      have h2 : 4 * M0 m * (1 / (8 * M0 m) * u) = u / 2 := by field_simp; ring
      rw [h2] at h1
      linarith
    exact ⟨g4, hKu, hsum, hKa, h8l, c5, g5, h4K, a7⟩
  have htimes : ∀ m ∈ Finset.range (lastLevel + 1), ∀ᶠ u : ℝ in Filter.atTop,
      ∀ (t τ : ℕ → ℝ), t 0 = 60 * Real.log u → insertTime u ≤ t 1 → t 1 ≤ insertTime u + 1 →
        RoundedTimes u τ → (∀ r, 1 ≤ r → r ≤ lastLevel → t (r + 1) = τ r) →
        ∀ j ≤ lastLevel, insertTime u ≤ t (j + 1) ∧ t j ≤ 1 / M0 m * t (j + 1) := by
    intro m hm
    have hm' : m ≤ lastLevel := by have := Finset.mem_range.1 hm; omega
    have hM := hM04 m hm'
    exact listGram_times (one_div_pos.2 (by linarith))
      (by rw [div_le_one (by linarith)]; linarith)
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.1
    (((Filter.eventually_all_finset _).2 hbig).and ((Filter.eventually_all_finset _).2 htimes))
  obtain ⟨-, uW, hWat⟩ := w₁
  refine ⟨min p₉ 1, max u₉ (max (max u₁ uW) (1 / cs)), lt_min q₉ one_pos,
    fun H l kt n _ _ Ωs _ Q hu hH hQ => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g₁, ⟨g₂, g₄⟩, g₃⟩ := hu
  have hH' : HostParams cs J p₉ H.u H.T H.M H.d l :=
    { hH with
      gap_le := hH.gap_le.trans (min_le_left _ _)
      side := hH.side.trans (min_le_left _ _) }
  obtain ⟨hp, AF1, hAF1, hlegs⟩ := h H l kt n Ωs Q g₁ hH' hQ
  intro m hm
  have hmr : m ∈ Finset.range (lastLevel + 1) := Finset.mem_range.2 (by omega)
  obtain ⟨hb, ht'⟩ := hu₁ H.u g₂
  obtain ⟨k1, k5, k6, k7, k11, k12, k13, k14, k15⟩ := hb m hmr
  obtain ⟨K, hK⟩ : ∃ K, K = stageOf w x CG θ Cb 𝒲 cV CL C4 := ⟨_, rfl⟩
  rw [← hK] at hQ hlegs hAF1 ⊢
  have hKrule : K.rule = 𝒲 := by rw [hK]; rfl
  have hKCL : K.CL = CL := by rw [hK]; rfl
  have hKC4 : K.C4 = C4 := by rw [hK]; rfl
  have hKCG : K.CG = CG := by rw [hK]; rfl
  have hu0 : 0 < H.u := by linarith
  have hu1 : 1 ≤ H.u := by linarith
  have hlu : 0 ≤ Real.log H.u := Real.log_nonneg hu1
  have hT : H.T = cs * H.u := hH.time
  have hT1 : 1 ≤ H.T := by
    rw [hT]; rwa [div_le_iff₀ h14, mul_comm] at g₃
  have hT0 : 0 < H.T := by linarith
  rcases (Q.Reach K H m).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Set.empty_inter, measure_empty]; exact zero_le
  obtain ⟨hcleg, hleg⟩ := hlegs m (by omega)
  obtain ⟨L, hL, l1, l2, l3, l4, l5, l6, l7, -, -⟩ := hleg h0
  have hxm := hx.1.2.1 m (by omega)
  have hxy : (x m).toLegCore = y m := hx.2.1 m
  have hxc : (x m).c = (y m).c := congrArg LegCore.c hxy
  have hxO : (x m).O = (y m).O := congrArg LegCore.O hxy
  have hxS : (x m).S = (y m).S := congrArg LegCore.S hxy
  have htolx : (x m).e ≤ tol := by
    have h1 := hx.2.2 m (by omega)
    have h2 := hxm.pos.2.2.2
    exact (le_add_of_nonneg_right (by linarith)).trans (h1.trans (min_le_right _ _))
  have hadm2 := l4 htolx
  -- the stop of the sources and the failure of the leg
  obtain ⟨τ, hτ, hτgood, hlegbad⟩ := listGram_stop (CV := CV) hCV Q K H m (x m) hxm
    (hx.1.lists m (by omega)) hu0 hT0 hp hcleg L hL l1 l2 l3 l5 l6 l7 hadm2
  rw [hxS, hxO] at hτ
  rw [hxc] at hadm2
  -- the thresholds
  have hAF1r : AFr m ≤ AF1 := by
    refine (le_abs_self _).trans (le_trans ?_ hAF1)
    rw [hAF']
    exact Finset.single_le_sum (f := fun m => |AFr m|) (fun i _ => abs_nonneg _) hmr
  have hN1r : N0r m AF1 ≤ N' K b (H.T / H.u) AF1 := by
    refine (le_abs_self _).trans ?_
    rw [hN']
    exact Finset.single_le_sum (f := fun m => |N0r m AF1|) (fun i _ => abs_nonneg _) hmr
  have hγ : L.γ = 1 / H.u := hL.data.1
  have hγ0 : (0 : ℝ) < 1 / H.u := one_div_pos.2 hu0
  have huS : L.uSize = H.u := by rw [Leg.uSize, hγ, one_div_one_div]
  have hk₀ : L.k₀ = Q.nd m := hL.nodes.2.1
  have hg : L.g = Q.g := hL.nodes.1
  have hstopn : L.k₀ + L.nT = Q.nd (m + 1) := by
    rw [hL.nodes.2.2, AsmPath.stop, ite_eq_left hm]
  have hLt : ∀ j, L.t j = gridTime Q.g (Q.nd m + j) := fun j => by
    rw [← hg, ← hk₀]; rfl
  -- the protected lists and their frames
  have hWa : K.rule.At H l := by rw [hKrule]; exact hWat H l g₄
  have hlenL : ∀ s ∈ K.rule.fam H l, 1 ≤ s.1 ∧ s.1 ≤ Kx H.u := by
    intro s hs
    have h1 := hWa.len s hs
    refine ⟨h1.1, ?_⟩
    rw [hKx]
    refine Nat.le_floor ?_
    rw [hKrule] at h1
    exact h1.2
  obtain ⟨Tk, hTkm, hTkc, hprot⟩ :=
    listGram_prot Q K H m hQ hκ.le hWa k1 (Kx H.u) hlenL
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (ListIx l), T = (Finset.Icc 1 (Kx H.u)).biUnion Tk :=
    ⟨_, rfl⟩
  have hTm : ∀ s ∈ T, s ∈ K.rule.fam H l ∧ 1 ≤ s.1 ∧ s.1 ≤ Kx H.u := by
    intro s hs
    rw [hTdef, Finset.mem_biUnion] at hs
    obtain ⟨k, hk, hsk⟩ := hs
    obtain ⟨h1, -⟩ := hTkm k s hsk
    exact ⟨h1, hlenL s h1⟩
  have hnd : ∀ j ≤ lastLevel + 1, Q.nd 0 ≤ Q.nd j := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (hQ.nodes.2.1 j (by omega)).le
  let X : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (Q.dm s.1)) ℝ :=
    fun s ω => s.2 * Q.V s ω
  have hXm : ∀ s : ListIx l, Measurable[gridPast L.k₀] (X s) := by
    intro s
    have h1 : Measurable[gridPast L.k₀] (Q.V s) :=
      (hQ.frames.1 s).mono (gridPast_mono (hk₀ ▸ hnd m (by omega))) le_rfl
    refine (AsmPath.meas_matrix _).2 fun x i => ?_
    change Measurable[gridPast L.k₀] fun ω => ∑ j, s.2 x j * Q.V s ω j i
    exact Finset.measurable_sum _ fun j _ => (((AsmPath.meas_matrix _).1 h1) j i).const_mul _
  have horth : ∀ ω, ∀ s ∈ T, (Q.V s ω)ᵀ * Q.V s ω = 1 := fun ω s hs =>
    hQ.frames.2.1 ω s (hTm s hs).1
  -- the restrictions of all lists at once
  have hcs1 : cs ≤ min (csr m / (A₀ + 9)) (a₀ m / 24) :=
    (h15.trans (min_le_right _ _)).trans (hc₂m m (by omega))
  have h12T : 12 * H.T ≤ a₀ m * H.u / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (hcs1.trans (min_le_right _ _)) hu0.le
    rw [hT]; linarith only [h1]
  have hcsrT : (A₀ + 8) * H.T ≤ csr m * H.u := by
    have hA9 : 0 < A₀ + 9 := by linarith only [hA]
    have h1 := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hA9).1 (hcs1.trans (min_le_left _ _))) hu0.le
    have h2 : (A₀ + 8) * H.T ≤ (A₀ + 9) * H.T :=
      mul_le_mul_of_nonneg_right (by linarith only) hT0.le
    rw [hT] at h2 ⊢
    linarith only [h1, h2]
  have hTcard : (T.card : ℝ) ≤ Real.exp (a₀ m * H.u) := by
    rw [hTdef]
    refine listGram_card Tk hTkc hu1 (by rw [hKrule]; exact hK1) k5 ?_
    rw [hKrule]; linarith only [k6, h12T]
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = L.A ∩ {ω | KernelStart (L.dat ω 0) CG
      (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)) ∧ ∃ v : Fin T.card,
        ∑ i, (∑ y, |X (T.equivFin.symm v).val ω y i|) ^ 2 ≤ H.u ^ 2 ∧
        ∃ j ≤ τ ω, (L.st ω j).1 = true ∧ ¬ RestrAt (L.dat ω j)
          (respKap (Cκ m) (1 / 100) (physTime Q.g H.h (Q.nd m)) (L.el j)) 0 (fun _ => C0 m)
          (X (T.equivFin.symm v).val ω)} := ⟨_, rfl⟩
  have hBrm : gridMeasure Q.P Br ≤ ENNReal.ofReal (Real.exp (-(csr m * H.u))) := by
    have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) Q.P) :=
      Anderson2D.Assign.run_grid_prob Q.P
    have h1 := listGram_adm_mono (listGram_adm_mono hadm2 le_rfl hN1r)
      (htolm m (by omega)) le_rfl
    have hdim : ∀ v : Fin T.card, (Q.dm (T.equivFin.symm v).val.1 : ℝ) ≤ a₀ m * H.u := by
      intro v
      have h2 := (T.equivFin.symm v).property
      refine le_trans ?_ k7
      exact_mod_cast ((hQ.frames.2.2 _ (hTm _ h2).2.1).1).trans (hTm _ h2).2.2
    have h2 := hRm m hm AF1 hAF1r l n Ωs Q.P L τ T.card
      (fun v => Q.dm (T.equivFin.symm v).val.1) (fun v => X (T.equivFin.symm v).val)
      (physTime Q.g H.h (Q.nd m)) (-(2 * Real.log H.h)) h1 hτ l5.clock.1 l5.clock.2 l5.late
      (by rwa [huS]) (by rwa [huS]) (fun v => hXm _)
    rw [huS] at h2
    rw [hBr]
    exact h2.trans (mul_le_of_le_one_right zero_le prob_le_one)
  -- the times
  obtain ⟨n1, n2, n3, n4⟩ := hQ.times
  obtain ⟨t1, t2⟩ := ht' m hmr (Q.t H) Q.τ n1 n2.1 n2.2 n3 n4 m hm
  change insertTime H.u ≤ physTime Q.g H.h (Q.nd (m + 1)) at t1
  change physTime Q.g H.h (Q.nd m) ≤ 1 / M0 m * physTime Q.g H.h (Q.nd (m + 1)) at t2
  obtain ⟨t, ht⟩ : ∃ t, t = physTime Q.g H.h (Q.nd (m + 1)) := ⟨_, rfl⟩
  obtain ⟨tm, htmdef⟩ : ∃ tm, tm = physTime Q.g H.h (Q.nd m) := ⟨_, rfl⟩
  rw [← ht] at t1 t2
  rw [← htmdef] at t2
  have hM := hM04 m hm
  have hM00 : 0 < M0 m := by linarith
  have ht0 : 0 < t := by
    have h1 : 0 < insertTime H.u := Real.rpow_pos_of_pos hu0 _
    linarith
  have htm0 : 0 ≤ tm := by
    have h1 := l5.late
    rw [huS, ← htmdef] at h1
    linarith
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = 1 / M0 m := ⟨_, rfl⟩
  rw [← hη'] at t2
  have hηM : η' * M0 m = 1 := by rw [hη', one_div_mul_cancel hM00.ne']
  have hη0 : 0 < η' := by rw [hη']; exact one_div_pos.2 hM00
  have htT : L.el L.nT = t - tm := by
    rw [Leg.el, hLt, hLt, Nat.add_zero, ← hk₀, hstopn, ht, htmdef, ← hk₀]
    unfold physTime; ring
  -- the two failures
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = L.A ∩ {ω | ∃ j ≤ L.nT,
      ¬ RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM L ω j} := ⟨_, rfl⟩
  have hsub : Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧
      Q.GramAt K H (K.CL * (m + 3 / 2)) m (Q.nd (m + 1)) ω ∧
      ¬ Q.FourthAt K H (K.C4 (m + 1) / 2) m (Q.nd (m + 1)) ω} ⊆ Bl ∪ Br := by
    rintro ω ⟨hreach, hleft, hgram, hnot⟩
    by_contra hbad
    simp only [Set.mem_union, not_or] at hbad
    obtain ⟨hnl, hnr⟩ := hbad
    have hωA : ω ∈ L.A := hL.event ▸ hreach
    have hgood : ∀ j ≤ L.nT,
        RespGood (x m).c (x m).O (x m).S (1 / 8) (x m).Ch (x m).CD (x m).eM L ω j := by
      intro j hj
      by_contra h
      exact hnl (hBl ▸ ⟨hωA, j, hj, h⟩)
    obtain ⟨hτω, halive⟩ := hτgood ω hgood
    apply hnot
    intro s hs θ'
    have hsT : s ∈ T := hTdef ▸ hprot ω s hs
    have hrec := hreach m le_rfl
    have hz₀ : L.z₀ ω = nativeX L.g L.γ Q.n₀ L.k₀ ω := by
      rw [hL.state, hg, hk₀, hγ, nodePt]
    have hfirst : L.dat ω 0 =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd m) ω := by
      have h1 : (L.st ω 0).2 = L.z₀ ω := by rw [Run.st, frozenSeq]
      rw [Run.dat, h1, hz₀, hL.data.2.1, hL.data.2.2, hγ, hLt, Nat.add_zero, hg, hk₀, nodeSt,
        nodePt]
    have hnT : L.k₀ + L.nT ≤ n := hadm2.nodes
    have hsec : (L.st ω L.nT).2 = nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω := by
      rw [nativeX_state L (n₀ := Q.n₀) hnT hz₀ (halive _ le_rfl), hg, hγ, hstopn]
    have hlast : L.dat ω L.nT =
        nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω := by
      rw [Run.dat, hsec, hL.data.2.1, hL.data.2.2, hγ, hLt, ← hk₀, hstopn, nodeSt, nodePt]
    have hsym : RealSym (Q.op K H m ω) := by
      have h1 := hadm2.base.2 ω
      rwa [show L.toRun.H0 ω = Q.op K H m ω from congrFun hL.data.2.2 ω] at h1
    have hroot : (nativeX Q.g (1 / H.u) Q.n₀ (Q.nd (m + 1)) ω, gridTime Q.g (Q.nd (m + 1))) ∈
        rootDomain' (Q.op K H m ω) (4 - H.d) (1 / H.u) := hleft.root
    have hward : ∀ f' : Fin (Q.dm s.1) → ℝ,
        f' ⬝ᵥ (srcGram (L.dat ω L.nT) (X s ω) *ᵥ f') =
          Rq (L.dat ω L.nT) (colVec (X s ω) f') := by
      intro f'
      rw [hlast]
      exact listGram_ward hsym hγ0 hroot (X s ω) f'
    have hmass : ∀ z, 0 < (L.dat ω L.nT).mass z := by
      rw [hlast]
      exact sourcesSteps_mass_pos hsym hγ0 hroot
    -- the restriction at the end of the leg
    have hrestr : RestrAt (L.dat ω L.nT) (respKap (Cκ m) (1 / 100) tm (L.el L.nT)) 0
        (fun _ => C0 m) (X s ω) := by
      by_contra h
      apply hnr
      rw [hBr]
      have hker : KernelStart (L.dat ω 0) CG (physTime Q.g H.h (Q.nd m))
          (-(2 * Real.log H.h)) := by
        rw [hfirst, ← hKCG]; exact hrec.start.kernel
      refine ⟨hωA, hker, T.equivFin ⟨s, hsT⟩, ?_⟩
      rw [Equiv.symm_apply_apply, ← htmdef]
      refine ⟨?_, L.nT, hτω.ge, halive _ le_rfl, h⟩
      refine (list_first (hWa.cols s (hTm s hsT).1) (horth ω s hsT)).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans ?_ k5) 2)
      exact_mod_cast (hTm s hsT).2.2
    -- the regularizer at the end is below the Gram bound
    set f : ℝ := 1 + Real.log H.u + √t + t / √H.u + t * s.1 / H.u with hf
    have hgramθ : Real.exp (-(K.CL * (m + 3 / 2) * f)) * ∑ j, θ' j ^ 2 ≤
        Rq (L.dat ω L.nT) (colVec (X s ω) θ') := by
      have h1 := hgram s hs θ'
      rw [← hlast, ← ht] at h1
      exact h1.trans_eq (hward θ')
    have hfη : f ≤ η' * t := by
      have h4M : 0 < 4 * M0 m := by linarith only [hM00]
      have e1 : 1 + Real.log H.u ≤ t / (4 * M0 m) := by
        rw [le_div_iff₀ h4M]
        have h1 := mul_le_mul_of_nonneg_left k15 h4M.le
        linarith only [h1, k11, t1]
      have hsq : ∀ z : ℝ, 16 * M0 m ^ 2 ≤ z → 4 * M0 m ≤ √z := fun z hz =>
        Real.le_sqrt_of_sq_le (by linarith only [hz])
      have e2 : √t ≤ t / (4 * M0 m) := by
        rw [le_div_iff₀ h4M]
        have h1 := mul_le_mul_of_nonneg_left (hsq t (k12.trans t1)) (Real.sqrt_nonneg t)
        rwa [Real.mul_self_sqrt ht0.le] at h1
      have e3 : t / √H.u ≤ t / (4 * M0 m) := div_le_div_of_nonneg_left ht0.le h4M (hsq _ k13)
      have e4 : t * s.1 / H.u ≤ t / (4 * M0 m) := by
        rw [div_le_div_iff₀ hu0 h4M]
        have h2 : (s.1 : ℝ) ≤ Kx H.u := by exact_mod_cast (hTm s hsT).2.2
        have h3 := mul_le_mul_of_nonneg_left h2 h4M.le
        have h1 := mul_le_mul_of_nonneg_left (h3.trans k14) ht0.le
        linarith only [h1]
      have e5 : η' * t = t / (4 * M0 m) + t / (4 * M0 m) + t / (4 * M0 m) + t / (4 * M0 m) := by
        rw [hη']; field_simp; ring
      rw [e5, hf]
      linarith only [e1, e2, e3, e4]
    have hκle : respKap (Cκ m) (1 / 100) tm (L.el L.nT) ≤
        Real.exp (-(K.CL * (m + 3 / 2) * f)) := by
      unfold respKap
      refine Real.exp_le_exp.2 ?_
      have hC := (hRpos m hm).2.1
      have hcg : 0 ≤ CL * (m + 3 / 2) := mul_nonneg hCL0 (by positivity)
      have hηt : 1 ≤ η' * t := by
        have h1 : M0 m ≤ t := by
          have h2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ 4 * M0 m by linarith only [hM00])
          have h3 : M0 m ≤ 16 * M0 m ^ 2 := by
            rw [sq]; linarith only [h2, hM00]
          linarith only [h3, k12, t1]
        rw [hη', one_div_mul_eq_div, le_div_iff₀ hM00, one_mul]; exact h1
      have hη2 : η' ≤ 1 / 4 := by
        rw [hη']; exact one_div_le_one_div_of_le (by norm_num) hM
      have h1 : tm ≤ t / 2 := by
        have h2 := mul_le_mul_of_nonneg_right hη2 ht0.le
        linarith only [h2, t2, ht0]
      have h2 : Cκ m * (1 + tm) ≤ Cκ m * (2 * (η' * t)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hηt, t2]) hC
      have h3 : CL * (m + 3 / 2) * f ≤ CL * (m + 3 / 2) * (η' * t) :=
        mul_le_mul_of_nonneg_left hfη hcg
      have h4 : (400 * Cκ m + 200 * (CL * (m + 3 / 2))) * (η' * t) ≤ t := by
        have h5 : η' * (400 * Cκ m + 200 * (CL * (m + 3 / 2))) ≤ 1 := by
          have h6 := mul_le_mul_of_nonneg_left (show
            400 * Cκ m + 200 * (CL * (m + 3 / 2)) ≤ M0 m by rw [hM0]; linarith only) hη0.le
          linarith only [h6, hηM]
        have h7 := mul_le_mul_of_nonneg_right h5 ht0.le
        linarith only [h7]
      rw [htT, hKCL]
      linarith only [h1, h2, h3, h4]
    have hκθ : respKap (Cκ m) (1 / 100) tm (L.el L.nT) * ∑ j, θ' j ^ 2 ≤
        Rq (L.dat ω L.nT) (colVec (X s ω) θ') :=
      (mul_le_mul_of_nonneg_right hκle (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hgramθ
    have h1 := listGram_ceiling (L.dat ω L.nT) (X s ω) (hRpos m hm).1 hmass hrestr θ'
      (hward θ') hκθ
    have hR0 : 0 ≤ Rq (L.dat ω L.nT) (colVec (X s ω) θ') :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hC4 : 2 * C0 m ^ 2 ≤ K.C4 (m + 1) / 2 := by
      have h2 := hCm4 m hm
      have h3 : Cm ≤ C4 (m + 1) := (le_max_right _ _).trans (h7 m)
      rw [hKC4]; linarith only [h2, h3]
    change √(Fq (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω)
      (colVec (X s ω) θ')) ≤ K.C4 (m + 1) / 2 *
        Rq (nodeSt Q.g H.u (4 - H.d) Q.n₀ (Q.op K H m ω) (Q.nd (m + 1)) ω) (colVec (X s ω) θ')
    rw [← hlast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC4 hR0)
    refine (Real.sqrt_le_left (mul_nonneg (by positivity) hR0)).2 (h1.trans_eq ?_)
    ring
  -- the measures
  have hunit : 0 ≤ Real.exp (-((A₀ + 8) * H.T)) := (Real.exp_pos _).le
  have hPl : gridMeasure Q.P Bl ≤ ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T))) := by
    rw [hBl]
    refine hlegbad.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    exact mul_le_mul_of_nonneg_right hD hT0.le
  have hPr : gridMeasure Q.P Br ≤ ENNReal.ofReal (Real.exp (-((A₀ + 8) * H.T))) :=
    hBrm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hcsrT)))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hPl hPr).trans ?_))
  rw [← ENNReal.ofReal_add hunit hunit]
  unfold failUnit
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-((A₀ + 1 + 5) * H.T)) =
      Real.exp (-((A₀ + 8) * H.T)) * Real.exp (2 * H.T) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (2 : ℝ) ≤ Real.exp (2 * H.T) := by
    have := Real.add_one_le_exp (2 * H.T)
    linarith only [this, hT1]
  rw [h1]
  have h7 := mul_le_mul_of_nonneg_left h2 hunit
  linarith only [h7]

/-- Two units at the power `A₀ + 1` are one unit at `A₀`. -/
theorem two_failUnit (A₀ : ℝ) {H : HostPar} (hT : 1 ≤ H.T) :
    2 * failUnit (A₀ + 1) H ≤ failUnit A₀ H := by
  have h : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  unfold failUnit
  rw [h, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-((A₀ + 5) * H.T)) = Real.exp H.T * Real.exp (-((A₀ + 1 + 5) * H.T)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp H.T]) (Real.exp_pos _).le

/-- **(43.1) [eq:L43] on a leg**: one unit for the lists of a stage up to the left limit. -/
def ListLegClaim : PathClaim := @fun A₀ _ K H _ _ _ _ _ _ _ _ _ Q => ∀ m ≤ lastLevel,
  gridMeasure Q.P (Q.Reach K H m ∩ {ω | Q.LeftState K H m ω ∧ ¬ Q.LeftLists K H m ω}) ≤
    failUnit A₀ H

/-- The gate of the lists on a leg, from the Gram matrices and the fourth norms. -/
theorem list_leg : GateStmt ListLegClaim := by
  intro A₀ J
  refine ((gram_on_path A₀ J).and (fourth_on_path A₀ J)).use 0 ?_
  rintro - - a κ 𝒞 w D up R CG y - - - - - - - - ⟨h1, h2⟩
  refine (h1.and h2).imp_late 0 fun Cb _ => ⟨1, one_pos, fun x _ b _ => ⟨1, one_pos, fun cs _ _ =>
    ⟨0, fun θ 𝒲 cV CL C4 H η l kt n _ _ Ωs _ Q ε N0 AF _ _ _ _ hT _ _ _ hw m hm => ?_⟩⟩⟩
  obtain ⟨g1, g2⟩ := hw
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (g1 m hm) (g2 m hm)).trans ((two_mul _).symm.le.trans (two_failUnit A₀ hT))))
  rintro ω ⟨h3, h4, h5⟩
  by_cases h6 : Q.GramAt (stageOf w x CG θ Cb 𝒲 cV CL C4) H
      ((stageOf w x CG θ Cb 𝒲 cV CL C4).CL * (m + 3 / 2)) m (Q.nd (m + 1)) ω
  · exact Or.inr ⟨h3, h4, h6, fun h7 => h5 ((listAt_iff ..).2 ⟨h6, h7⟩)⟩
  · exact Or.inl ⟨h3, h4, h6⟩

end AndersonEdge
