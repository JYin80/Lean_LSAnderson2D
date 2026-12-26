module

public import AndersonEdge.Native.Continue
public import AndersonEdge.Native.Transfer
public import AndersonEdge.Sources.Forms

/-!
# Restricted sources on the physical lattice

§24.2 [sub:native-legs-2]: the bounds (24.6) [eq:G62] for a family of at most `e^{C_UT}` coefficient
spaces, at every site and for every pair of sites, before the marks; and the conclusions of
§24.1 [sub:native-legs-1] together with them.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace AndersonEdge

/-- The regularizer `κ_s = e^{C_κ(1+r)}e^{−(s−r)/100}` of §24.2 [sub:native-legs-2] is at least
`e^{−T/100}` for `s ≤ T`. -/
theorem srcKap_lower {Cκ r s T : ℝ} (hC : 0 ≤ Cκ) (hr : 0 ≤ r) (hs : s ≤ T) (X : ℝ) :
    Real.exp (-(T / 100)) ≤ srcKap (Real.exp (Cκ * (1 + r))) (r + X) (s + X) := by
  unfold srcKap
  rw [← Real.exp_add, Real.exp_le_exp]
  have := mul_nonneg hC (show (0 : ℝ) ≤ 1 + r by linarith)
  linarith

/-- (24.6) [eq:G62] at one state for all sites: the coefficient spaces `W v` with every site, and
every pair of sites, through the order `m`. -/
def SourcesAt {l : ℕ} [NeZero l] (d : RespData l) (ϖ : ℝ) (m : ℕ) (S : ℕ → ℝ) {card : ℕ}
    {dim : Fin card → ℕ} (W : ∀ v, Matrix (Site l) (Fin (dim v)) ℝ) : Prop :=
  (∀ v x, SourceFirst d ϖ m S (W v) x) ∧ ∀ x z, SourceFirst d ϖ m S (siteCol z) x

section Pre

/-- The truncation level grows with its power. -/
private lemma sources_trunc_mono {V n : ℕ} {Ng D D' : ℝ} (hN : 1 ≤ Ng) (h : D' ≤ D) :
    truncCap V n Ng D' ≤ truncCap V n Ng D := by
  unfold truncCap
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hN)

/-- Sides in `[ℓ/2, 2ℓ]` lie in `[ℓ/4, 4ℓ]`. -/
private lemma sources_cells {l : ℕ} {G : Spatial.CellGrid l} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : G.Comparable (1 / 2) 2 ℓ) : G.Comparable (1 / 4) 4 ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz (1 / 2) 2 ℓ →
      Spatial.ArcComparable cz (1 / 4) 4 ℓ := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
    · rcases hlo with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr h1
    · linarith
  exact ⟨key _ h.1, key _ h.2⟩

end Pre

section Lemmas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The sizes of an interval at the smallness `ε`, the threshold `N₀` and the truncation power `D`
give the sizes at a larger smallness, a lower threshold and a power `D' ≤ A_F + 2`. -/
private lemma sources_adm_mono [∀ k, MeasurableSpace (Ωs k)] {c : LegLow}
    {ε ε' N0 N0' AF Dt Dt' : ℝ} {L : Leg l n Ωs} (he : ε ≤ ε') (hN : N0' ≤ N0)
    (hD : Dt' + 2 ≤ max (Dt + 2) (AF + 4)) (h : L.Adm c ε N0 AF Dt) : L.Adm c ε' N0' AF Dt' := by
  have hu : 0 ≤ L.uSize := (one_div_pos.2 h.grid.1).le
  have hp := mul_le_mul_of_nonneg_right he (zero_le_one.trans h.one_le_p)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.grid
  have hNg : 1 ≤ L.Ng := ((one_le_div g1).2 g2).trans (g3.trans g5)
  exact { h with
    grid := ⟨g1, g2, g3, hN.trans g4, g5, g6, g7,
      (sources_trunc_mono hNg (max_le hD (le_max_right _ _))).trans g8, g9⟩
    p_small := h.p_small.trans (mul_le_mul_of_nonneg_right he hu)
    log_small := h.log_small.trans hp
    bi_small := ⟨h.bi_small.1, h.bi_small.2.trans hp⟩
    bs_small := ⟨h.bs_small.1, h.bs_small.2.trans hp⟩
    ei_small := ⟨h.ei_small.1, h.ei_small.2.trans he⟩ }

/-- The stop of the sources has more tests than the common stop, so it is not later. -/
private lemma sources_tau_le [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (c : LegLow)
    (S : LegStop) (KV KJ : ℝ) (ν : ℕ) (ω : GridSpace (Site l) n Ωs) :
    L.srcTau c S KV KJ ν ω ≤ L.tau c S ω := by
  refine (firstBad_le_iff _ _ ω _).2 ?_
  rcases (firstBad_le_iff _ _ ω _).1 (le_refl (L.tau c S ω)) with h | ⟨i, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, h1, h2, fun h4 => h3 h4.1⟩

/-- The node times of an interval are at most the last time of the grid. -/
private lemma sources_time_last (L : Leg l n Ωs) (j : ℕ) : L.t j ≤ gridTime L.g n :=
  L.g.strictMono.monotone (Fin.mk_le_mk.2 (by simp))

/-- On the good event the stop of the sources is the last node: the masses of the cells give the
masses of the balls, and the low moments at the orders `0` and `ν` are bounded. -/
private lemma sources_tau_eq [∀ k, MeasurableSpace (Ωs k)] {Cc : ℝ}
    (HM : ∀ (l : ℕ) [NeZero l] (d : RespData l) (Gr : Spatial.CellGrid l) (mhi : ℝ), 0 < d.h →
      1 / d.h ≤ (l : ℝ) ^ 2 → Gr.Comparable (1 / 4) 4 (ellOf d) →
      (∀ I, Gr.cellMass d.mass I ≤ mhi) →
      ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if d.rho a b ≤ R then d.mass b else 0) ≤ Cc * mhi * R ^ 2)
    {L : Leg l n Ωs} {c : LegLow} (hc : c.Ok) {S : LegStop} {O : LegOut} {q Ch CD : ℝ} {k ν : ℕ}
    (hν : ν ∈ c.low) {ε N0 AF Dt : ℝ} (hε : 0 < ε) (hA : L.Adm c ε N0 AF Dt)
    {ω : GridSpace (Site l) n Ωs}
    (H : ∀ j ≤ L.nT, LegGood c O q k Ch CD L ω j ∧ L.NodeOK c S ω j) :
    L.nT ≤ L.srcTau c S (Cc * O.mhi) (max (O.K 0) (O.K ν)) ν ω := by
  rcases (firstBad_le_iff _ _ ω _).1
    (le_refl (L.srcTau c S (Cc * O.mhi) (max (O.K 0) (O.K ν)) ν ω)) with h | ⟨i, -, hi, hbad⟩
  · exact h
  · refine absurd ⟨(H i hi).2, ?_, ?_, ?_⟩ hbad
    · have hγ : 0 < L.γ := hA.grid.1
      have hs := (L.sizes hε hA).2.2 i i le_rfl hi
      have hell : ellOf (L.dat ω i) = Spatial.ellAt L.uSize (L.t i) :=
        Spatial.empiricalLineRun_ellOf (L.H0 ω) L.E hγ _
      have hu : 0 < L.uSize := one_div_pos.2 hγ
      have hpos : 0 < Spatial.ellAt L.uSize (L.t i) := hu.trans_le hs.2.2.2.1
      have hh : 0 < (L.dat ω i).h := by
        have h1 : 0 < ellOf (L.dat ω i) := hell ▸ hpos
        unfold ellOf at h1
        exact Real.sqrt_pos.1 (one_div_pos.1 h1)
      refine HM l (L.dat ω i) (L.Gs i) O.mhi hh ?_ ?_ fun I => ?_
      · have e : 1 / (L.dat ω i).h = ellOf (L.dat ω i) ^ 2 := by
          unfold ellOf
          rw [div_pow, one_pow, Real.sq_sqrt hh.le]
        rw [e, hell]
        exact pow_le_pow_left₀ hpos.le hs.2.2.2.2 2
      · rw [hell]
        exact sources_cells hpos (hA.cells i hi)
      · refine ((H i hi).1.cells (L.Gs i) ?_ I).2
        rw [hell]
        exact sources_cells hpos (hA.cells i hi)
    · exact ((H i hi).1.moments 0 hc.orders.1).trans (le_max_left _ _)
    · exact ((H i hi).1.moments ν hν).trans (le_max_right _ _)

/-- The number of coefficient spaces: `e^{MT}` spaces with `e^{NT}` labels and all pairs of labels
are at most `e^{a₀u}` once `(M + 2N + 1)T ≤ a₀u`. -/
private lemma sources_count {M N T w x y : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hT : 1 ≤ T)
    (hx : x ≤ Real.exp (M * T)) (hy0 : 0 ≤ y) (hy : y ≤ Real.exp (N * T))
    (hw : (M + 2 * N + 1) * T ≤ w) : x * y + y * y ≤ Real.exp w := by
  have hT0 : 0 ≤ T := by linarith
  have h1 : x * y ≤ Real.exp ((M + 2 * N) * T) := by
    calc x * y ≤ Real.exp (M * T) * Real.exp (N * T) :=
          mul_le_mul hx hy hy0 (Real.exp_pos _).le
      _ = Real.exp ((M + N) * T) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hT0)
  have h2 : y * y ≤ Real.exp ((M + 2 * N) * T) := by
    calc y * y ≤ Real.exp (N * T) * Real.exp (N * T) := mul_le_mul hy hy hy0 (Real.exp_pos _).le
      _ = Real.exp ((0 + 2 * N) * T) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hT0)
  have h3 : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  calc x * y + y * y ≤ 2 * Real.exp ((M + 2 * N) * T) := by linarith
    _ ≤ Real.exp T * Real.exp ((M + 2 * N) * T) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp ((M + 2 * N + 1) * T) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 hw

/-- Three failures `e^{−(a+1)T}` are at most `e^{−aT}` for `T ≥ 2`. -/
private lemma sources_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B I₁ I₂ I₃ : Set Ω}
    {a T : ℝ} (hsub : B ⊆ I₁ ∪ I₂ ∪ I₃) (hT : 2 ≤ T)
    (h1 : μ I₁ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T))))
    (h2 : μ I₂ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T))))
    (h3 : μ I₃ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * T)))) :
    μ B ≤ ENNReal.ofReal (Real.exp (-(a * T))) := by
  have h0 := (Real.exp_pos (-((a + 1) * T))).le
  refine (measure_mono hsub).trans (((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)).trans ?_)
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (add_nonneg h0 h0) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 3 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  calc _ = 3 * Real.exp (-((a + 1) * T)) := by ring
    _ ≤ Real.exp T * Real.exp (-((a + 1) * T)) := mul_le_mul_of_nonneg_right h4 h0
    _ = _ := by rw [← Real.exp_add]; ring_nf

end Lemmas

/-- (24.6) [eq:G62] up to the stop of the sources: Proposition 18 [pr:sources] at the
representatives of the spacing `e^{−(24m+108)T}`, and the transfer to all sites on `𝓗`. The family
has at most `e^{C_UT}` spaces of dimension at most `εu`, measurable at `r`; the failure is
`e^{−c_*u}` conditionally on the past of `r`. The output constants `C` do not depend on `C_U`. -/
theorem native_sources (κ B KV KJ CG : ℝ) (hκ : 3 ≤ κ) (hB : 160 ≤ B) (hCG : 0 ≤ CG)
    (j₀ ν : ℕ) (hν : 2 * j₀ + 2 ≤ ν) :
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m k : ℕ, j₀ ≤ m → 2 * m + 200 < k →
    ∃ Cκ : ℝ, 0 < Cκ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ (c : LegLow) (S : LegStop) (Ck CU : ℝ), c.Ok → S.Ok c.low → S.k = k → S.δ = δ →
    ∃ cs ε : ℝ, 0 < cs ∧ 0 < ε ∧ ∀ Dt : ℝ, 0 < Dt →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (h T r : ℝ) (n₀ : ℕ) (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
        (card : ℕ) (dim : Fin card → ℕ)
        (W : GridSpace (Site l) n Ωs → ∀ v, Matrix (Site l) (Fin (dim v)) ℝ),
        L.OnNative κ B ε h T r 0 n₀ U (fun _ => 0) → L.gp = S.gp → L.Adm c ε N0 AF Dt →
        L.Low c → L.High k Ck → (card : ℝ) ≤ Real.exp (CU * T) →
        (∀ v, (dim v : ℝ) + 1 ≤ ε * L.uSize) →
        (∀ v, Measurable[gridPast L.k₀] fun ω => W ω v) →
      gridMeasure P (L.A ∩ (L.Hev ∩ {ω | KernelStart (L.dat ω 0) CG r (-(2 * Real.log h)) ∧
          ∃ j ≤ L.srcTau c S KV KJ ν ω, (L.st ω j).1 = true ∧
            ¬ SourcesAt (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t 0) (L.t j)) m C
                (W ω)})) ≤
        ENNReal.ofReal (Real.exp (-(cs * L.uSize))) * gridMeasure P L.A := by
  classical
  have _ := hB
  obtain ⟨Cl, hCl, H⟩ := leg_sources_join KV KJ CG hCG j₀ ν 0 hν
  refine ⟨fun j => 4 * Cl j, fun j => by linarith [hCl j], fun m k hm hk => ?_⟩
  obtain ⟨Cκ, hCκ, H⟩ := H m k hm hk
  refine ⟨Cκ, hCκ, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCC, H⟩ := H δ hδ
  refine ⟨fun j => 4 * C j, fun j => by linarith [hC j], fun j hj => by dsimp only; rw [hCC j hj],
    ?_⟩
  intro c S Ck CU hc hS hSk hSδ
  obtain ⟨a₀, cs, ε₁, ha₀, hcs, hε₁, H⟩ := H S c.low hS hSk hSδ
  obtain ⟨_, ε₂, -, hε₂, A₂, HC⟩ := natContact_caps c hc S hS Ck
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = 24 * m + 108 := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨ε₃, hε₃, HL⟩ := natLabels_exist Bm (by linarith)
  obtain ⟨ε₄, hε₄, HX⟩ := sourceFirst_site κ Bm hκ m hBm.ge
  obtain ⟨ε₅, hε₅, HZ⟩ := sourceFirst_col κ Bm hκ m hBm.ge
  obtain ⟨M, hM⟩ : ∃ M, M = max CU 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ le_max_right _ _
  have hMU : CU ≤ M := hM ▸ le_max_left _ _
  obtain ⟨K, hK⟩ : ∃ K, K = M + 2 * (4 * Bm + 12) + 1 := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨ε, h0, e1, e2, e3, e4, e5, e6, e7⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε ≤ ε₄ ∧ ε ≤ ε₅ ∧ ε ≤ a₀ ∧ ε ≤ a₀ / K := by
    refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ (min a₀ (a₀ / K))), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨cs, ε, hcs, h0, fun Dt hDt => ?_⟩
  obtain ⟨A₁, H⟩ := H c Dt hDt
  refine ⟨max A₁ A₂, fun AF hAF => ?_⟩
  obtain ⟨N₁, H⟩ := H AF ((le_max_left _ _).trans hAF)
  obtain ⟨N₂, HC⟩ := HC AF ((le_max_right _ _).trans hAF)
  refine ⟨max N₁ N₂, ?_⟩
  intro l _ n Ωs _ P _ L h T r n₀ U card dim W hL hgp hadm hlow hhigh hcard hdim hW
  have hu1 : 1 ≤ L.uSize := hL.scale.base.size
  have hu0 : 0 ≤ L.uSize := zero_le_one.trans hu1
  have hT1 : 1 ≤ T := by rw [← hL.clock]; exact hadm.one_le_p
  have hT0 : 0 ≤ T := by linarith
  have hr0 : 0 ≤ r := by linarith [Real.log_nonneg hu1, hL.start_time.2.1]
  have hKT : K * T ≤ a₀ * L.uSize := by
    calc K * T ≤ K * (a₀ / K * L.uSize) := mul_le_mul_of_nonneg_left
          (hL.scale.clock.trans (mul_le_mul_of_nonneg_right e7 hu0)) hK0.le
      _ = a₀ * L.uSize := by field_simp
  -- the representatives of the spacing `e^{−(24m+108)T}`
  obtain ⟨o, ho, hoc, -⟩ := HL l L.uSize h L.E T (hL.scale.mono h0 e3 hT0)
  obtain ⟨R, hR⟩ : ∃ R : Finset (Site l), R = Finset.univ.image o := ⟨_, rfl⟩
  have hoR : ∀ x, o x ∈ R := fun x => hR ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [← hR] at hoc
  -- the family: the spaces with every representative, and the pairs of representatives
  let I := (Fin card × R) ⊕ (R × R)
  let dI : I → ℕ := Sum.elim (fun v => dim v.1) fun _ => 1
  let WI : ∀ i : I, GridSpace (Site l) n Ωs → Matrix (Site l) (Fin (dI i)) ℝ := fun i =>
    match i with
    | Sum.inl v => fun ω => W ω v.1
    | Sum.inr v => fun _ => siteCol (v.2 : Site l)
  let oI : I → Site l := Sum.elim (fun v => v.2) fun v => v.1
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hcI : (Fintype.card I : ℝ) = card * R.card + R.card * R.card := by
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    push_cast
    ring
  have hdI : ∀ i : I, (dI i : ℝ) + 1 ≤ a₀ * L.uSize := by
    rintro (v | v)
    · exact (hdim v.1).trans (mul_le_mul_of_nonneg_right e6 hu0)
    · have h1 : (2 : ℝ) ≤ K * T := by
        calc (2 : ℝ) = 2 * 1 := by norm_num
          _ ≤ K * T := mul_le_mul hK2 hT1 zero_le_one hK0.le
      have h2 : ((dI (Sum.inr v) : ℕ) : ℝ) = 1 := Nat.cast_one
      rw [h2]
      linarith
  have hWI : ∀ i : I, Measurable[gridPast (L.k₀ + 0)] (WI i) := by
    rintro (v | v)
    · exact hW v.1
    · exact measurable_const
  have hX0 : 0 ≤ -(2 * Real.log h) := by
    linarith [Real.log_nonpos hL.scale.base.mesh.1.le hL.scale.base.mesh.2]
  have hstart : L.t 0 = r + -(2 * Real.log h) := by linarith [hL.start_time.1]
  have hadm₁ : L.Adm c ε₁ N₁ AF Dt := sources_adm_mono e1 (le_max_left _ _) (le_max_left _ _) hadm
  have hadm₂ : L.Adm c ε₂ N₂ AF Dt := sources_adm_mono e2 (le_max_right _ _) (le_max_left _ _) hadm
  have hmain := H l n Ωs P L (L.srcTau c S KV KJ ν) 0 (Fintype.card I) (fun v => dI (e v))
    (fun v => WI (e v)) (fun v => oI (e v)) r (-(2 * Real.log h)) hadm₁
    (Leg.srcTau_stop hS L hadm₁ hgp KV KJ ν) (Nat.zero_le _) hX0 hstart hL.start_time.2.1
    (by
      rw [hcI]
      exact sources_count hM0 (by linarith) hT1
        (hcard.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hMU hT0)))
        (Nat.cast_nonneg _) hoc (by rw [← hK]; exact hKT))
    (fun v => hdI (e v)) fun v => hWI (e v)
  refine (measure_mono ?_).trans hmain
  rintro ω ⟨hA, hH, hker, j, hj, hal, hbad⟩
  refine ⟨hA, hker, ?_⟩
  by_contra hno
  refine hbad ?_
  -- the bounds at the representatives
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = srcKap (Real.exp (Cκ * (1 + r))) (L.t 0) (L.t j) := ⟨_, rfl⟩
  rw [← hϖ]
  have hgood : ∀ i : I, SourceFirst (L.dat ω j) ϖ m C (WI i ω) (oI i) := by
    intro i
    obtain ⟨v, rfl⟩ := e.surjective i
    by_contra hv
    exact hno ⟨v, j, hj, Nat.zero_le j, hal, fun h' => hv (hϖ ▸ h'.1)⟩
  -- the state at the node
  have hjn : j ≤ L.nT := hj.trans (firstBad_le _ _ ω)
  obtain ⟨hroot, hcap, -⟩ := HC l n Ωs L Dt hgp hadm₂ hlow (by rw [hSk]; exact hhigh) ω hA j
    (hj.trans (sources_tau_le L c S KV KJ ν ω)) hal
  rw [hL.clock] at hcap
  have hst₄ := onNative_state (interval_onNative_mono h0 e4 hL) ⟨hA, hH⟩ hjn hal hroot hcap
  have hst₅ := onNative_state (interval_onNative_mono h0 e5 hL) ⟨hA, hH⟩ hjn hal hroot hcap
  have hϖT : Real.exp (-(T / 100)) ≤ ϖ := by
    have h1 : L.t j + 2 * Real.log h ≤ T := by
      linarith [sources_time_last L j, hL.last.2]
    have h2 := srcKap_lower hCκ.le hr0 h1 (-(2 * Real.log h))
    rwa [← hstart, add_neg_cancel_right, ← hϖ] at h2
  have hmono : ∀ i, 0 ≤ 2 * C i ∧ 2 * C i ≤ 4 * C i := fun i => by
    constructor <;> linarith [hC i]
  refine ⟨fun v x => ?_, fun x z => ?_⟩
  · have h1 : SourceFirst (L.dat ω j) ϖ m C (W ω v) (o x) := hgood (Sum.inl (v, ⟨o x, hoR x⟩))
    exact sourceFirst_mono (HX l L.uSize h L.E T ϖ _ (U ω) (L.dat ω j) o (dim v) (W ω v) C hst₄ ho
      hC hϖT x h1) le_rfl le_rfl hmono
  · have h1 : SourceFirst (L.dat ω j) ϖ m C (siteCol (o z)) (o x) :=
      hgood (Sum.inr (⟨o x, hoR x⟩, ⟨o z, hoR z⟩))
    have h2 := HX l L.uSize h L.E T ϖ _ (U ω) (L.dat ω j) o 1 (siteCol (o z)) C hst₄ ho hC hϖT x h1
    have h3 := HZ l L.uSize h L.E T ϖ _ (U ω) (L.dat ω j) o (fun j => 2 * C j) hst₅ ho
      (fun i => by linarith [hC i]) hϖT x z h2
    exact sourceFirst_mono h3 le_rfl le_rfl fun i => by constructor <;> linarith [hC i]

/-- The conclusions of §24.1 [sub:native-legs-1] and (24.6) [eq:G62] at every node of one interval
before the marks, except for a joint failure `e^{−aT}`. The low constants `O` and `Clow` do not
depend on the orders `m, k`, and `B` is fixed before all of them. The initial estimate
(24.3) [eq:G61] at `r` is part of the event. -/
theorem native_interval (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 160 ≤ B) (c : LegLow) (hc : c.Ok) (q : ℝ)
    (hq : c.qin < q ∧ q < 1) :
    ∃ O : LegOut, O.Holds ∧ ∀ (CG : ℝ) (j₀ ν : ℕ), 0 ≤ CG → 2 * j₀ + 2 ≤ ν → ν ∈ c.low →
    ∃ Clow : ℕ → ℝ, (∀ j, 1 ≤ Clow j) ∧ ∀ m kmin : ℕ, j₀ ≤ m →
    ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ 2 * m + 200 < k ∧ (∀ j ∈ c.low, j < k) ∧ ∃ Cκ : ℝ, 0 < Cκ ∧
    ∀ Ck : ℝ, ∃ (S : LegStop) (Ch Cb : ℝ) (C : ℕ → ℝ), S.gp.q = q ∧ S.k = k ∧ S.Ok c.low ∧
      0 < Cb ∧ (∀ j, 1 ≤ C j) ∧ (∀ j ≤ j₀, C j = Clow j) ∧
    ∀ a CU : ℝ, 0 < a → ∃ CD ε : ℝ, 0 < CD ∧ 0 < ε ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (L : Leg l n Ωs)
        (h T r : ℝ) (n₀ : ℕ) (U : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
        (card : ℕ) (dim : Fin card → ℕ)
        (W : GridSpace (Site l) n Ωs → ∀ v, Matrix (Site l) (Fin (dim v)) ℝ),
        L.OnNative κ B ε h T r 0 n₀ U (fun _ => 0) → L.gp = S.gp → L.Adm c ε N0 AF (a + 1) →
        L.Low c → L.High k Ck → Cb * Real.log L.uSize ≤ L.bs →
        (card : ℝ) ≤ Real.exp (CU * T) → (∀ v, (dim v : ℝ) + 1 ≤ ε * L.uSize) →
        (∀ v, Measurable[gridPast L.k₀] fun ω => W ω v) →
      gridMeasure P (L.A ∩ {ω | KernelStart (L.dat ω 0) CG r (-(2 * Real.log h)) ∧
          ∃ j ≤ L.nT, ¬ ((LegGood c O q k Ch CD L ω j ∧ L.NodeOK c S ω j) ∧
            SourcesAt (L.dat ω j) (srcKap (Real.exp (Cκ * (1 + r))) (L.t 0) (L.t j)) m C
              (W ω))}) ≤
        ENNReal.ofReal (Real.exp (-(a * T))) := by
  obtain ⟨O, hO, H1⟩ := native_continuation κ B hκ hB c hc q hq
  obtain ⟨Cc, -, HM⟩ := mass_of_cells
  refine ⟨O, hO, fun CG j₀ ν hCG hν hνl => ?_⟩
  obtain ⟨Clow, hClow, H2⟩ := native_sources κ B (Cc * O.mhi) (max (O.K 0) (O.K ν)) CG hκ hB hCG
    j₀ ν hν
  refine ⟨Clow, hClow, fun m kmin hm => ?_⟩
  obtain ⟨k, hk, hk6, hkl, H1⟩ := H1 (max kmin (2 * m + 201))
  have hk1 : kmin ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 * m + 200 < k := (le_max_right _ _).trans hk
  obtain ⟨Cκ, hCκ, H2⟩ := H2 m k hm hk2
  refine ⟨k, hk1, hk6, hk2, hkl, Cκ, hCκ, fun Ck => ?_⟩
  obtain ⟨S, Ch, Cb, hSq, hSk, hS, hCb, H1⟩ := H1 Ck
  obtain ⟨C, hC, hCC, H2⟩ := H2 S.δ hS.weight.1
  refine ⟨S, Ch, Cb, C, hSq, hSk, hS, hCb, hC, hCC, fun a CU ha => ?_⟩
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨CD, ε₁, hCD, hε₁, A₁, H1⟩ := H1 (a + 1) ha1
  obtain ⟨cs, ε₂, hcs, hε₂, H2⟩ := H2 c S Ck CU hc hS hSk rfl
  obtain ⟨A₂, H2⟩ := H2 (a + 1) ha1
  obtain ⟨ε₃, hε₃, HS⟩ := natScale_sizes
  obtain ⟨u₀, HE⟩ := natEvent_prob κ (a + 1) hκ ha1
  obtain ⟨ε, h0, e1, e2, e3, e4, e5, e6⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε ≤ 1 / 3 ∧ ε ≤ cs / (a + 1) ∧ u₀ ≤ 1 / ε := by
    obtain ⟨M, hM⟩ : ∃ M, M = max 1 u₀ := ⟨_, rfl⟩
    have hM0 : 0 < M := one_pos.trans_le (hM ▸ le_max_left _ _)
    obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (min ε₁ ε₂) (min ε₃ (1 / 3))) (min (cs / (a + 1)) (1 / M)) :=
      ⟨_, rfl⟩
    have h0 : 0 < ε := by rw [hε]; positivity
    have h1 : ε ≤ 1 / M := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h2 := one_div_le_one_div_of_le h0 h1
    rw [one_div_one_div] at h2
    refine ⟨ε, h0, ?_, ?_, ?_, ?_, ?_, (hM ▸ le_max_right 1 u₀).trans h2⟩ <;> rw [hε] <;> simp
  refine ⟨CD, ε, hCD, h0, max (max A₁ A₂) a, fun AF hAF => ?_⟩
  obtain ⟨⟨hA1, hA2⟩, hAa⟩ : (A₁ ≤ AF ∧ A₂ ≤ AF) ∧ a ≤ AF := by simpa only [max_le_iff] using hAF
  obtain ⟨N₁, H1⟩ := H1 AF hA1
  obtain ⟨N₂, H2⟩ := H2 AF hA2
  refine ⟨max N₁ N₂, ?_⟩
  intro l _ n Ωs _ P _ L h T r n₀ U card dim W hL hgp hadm hlow hhigh hbs hcard hdim hW
  have hu1 : 1 ≤ L.uSize := hL.scale.base.size
  have hu0 : 0 ≤ L.uSize := zero_le_one.trans hu1
  have hT0 : 0 ≤ T := by linarith [hadm.one_le_p, hL.clock]
  -- `T ≥ 3`, as `log u ≤ T/3` and `u ≥ 3`
  have hT3 : 3 ≤ T := by
    have h3 : 3 ≤ L.uSize := by
      have h4 := (one_div_le_one_div_of_le h0 e4).trans hL.scale.large
      norm_num at h4
      exact h4
    have h5 : 1 ≤ Real.log L.uSize := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h6 := h5.trans (hL.scale.log_small.trans (mul_le_mul_of_nonneg_right e4 hT0))
    linarith
  -- the failure of the conclusions of the continuation
  have f1 := H1 l n Ωs P L h T r 0 n₀ U (fun _ => 0) (interval_onNative_mono h0 e1 hL) hgp
    (sources_adm_mono e1 (le_max_left _ _) (le_max_of_le_right (by linarith)) hadm) hlow hhigh hbs
  -- the failure of the sources on `𝓗` up to their stop
  have f2 := condFailP_of_size (p := T) (D := a + 1)
    (H2 l n Ωs P L h T r n₀ U card dim W (interval_onNative_mono h0 e2 hL) hgp
    (sources_adm_mono e2 (le_max_right _ _) (le_max_left _ _) hadm) hlow hhigh hcard
    (fun v => (hdim v).trans (mul_le_mul_of_nonneg_right e2 hu0)) hW) (by
      calc (a + 1) * T ≤ (a + 1) * (cs / (a + 1) * L.uSize) := mul_le_mul_of_nonneg_left
            (hL.scale.clock.trans (mul_le_mul_of_nonneg_right e5 hu0)) ha1.le
        _ = cs * L.uSize := by field_simp)
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  unfold CondFailP at f2
  replace f2 := f2.trans (mul_le_of_le_one_right' prob_le_one)
  -- the complement of `𝓗`
  have hlog : Real.log l ≤ 14 * L.uSize :=
    (HS l L.uSize h L.E T 0 (hL.scale.mono h0 e3 hT0) le_rfl hT0).2.2.2.2.2.2
  have f3 := HE l L.uSize h L.E (e6.trans hL.scale.large) hL.scale.base hlog n L.g n₀ Ωs P
    (hL.prefix_time.1.trans ((Nat.le_add_right _ _).trans hL.last.1)) hL.prefix_time.2
  have hγ : 1 / L.uSize = L.γ := by unfold Leg.uSize; exact one_div_one_div _
  rw [hγ, ← hL.event] at f3
  have hTu : T ≤ L.uSize := hL.scale.clock.trans (mul_le_of_le_one_left hu0 (by linarith))
  replace f3 := f3.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left hTu ha1.le))))
  refine sources_union ?_ (by linarith) f1 f2 f3
  rintro ω ⟨hA, hker, j, hj, hbad⟩
  by_cases hG : ∀ i ≤ L.nT, LegGood c O q k Ch CD L ω i ∧ L.NodeOK c S ω i
  · by_cases hH : ω ∈ L.Hev
    · refine Or.inl (Or.inr ⟨hA, hH, hker, j, hj.trans ?_, (hG j hj).1.alive,
        fun hs => hbad ⟨hG j hj, hs⟩⟩)
      exact sources_tau_eq HM hc hνl h0 hadm hG
    · exact Or.inr hH
  · push Not at hG
    obtain ⟨i, hi, hi'⟩ := hG
    exact Or.inl (Or.inl ⟨hA, i, hi, fun h' => hi' h'.1 h'.2⟩)

end AndersonEdge
