module

public import Anderson2D.HostWarm.Assembly
public import Anderson2D.HostWarm.Stmts
public import Anderson2D.ShortPath.AuxPath
public import Anderson2D.ShortPath.Count
public import Anderson2D.ShortPath.First
public import Anderson2D.ShortPath.Rank
public import Anderson2D.ShortPath.Run
public import Anderson2D.Trans.Host
public import Anderson2D.Unif.UnifEstimates

/-!
# Warm sources on the short paths of one host

Proposition 20 [low:M:warm] with the constants before the number of moments, and the sources
(28.3) [low:M:3] for all lengths of §34 on one host.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner Anderson2D.PathWarm Anderson2D.Stage
open Anderson2D.Assign Anderson2D.ShortPath
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-- The conclusion of Proposition 20 [low:M:warm] with its binders, for one number of moments (the
statement `WarmStmt` at the parameters of the transition range). -/
def WarmTr (κ : ℝ) (Mo : ℕ) (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ) : Prop :=
  ∃ C27 C' : ℝ, 0 < C27 ∧ 1 ≤ C' ∧ ∀ B₀ aρ acap : ℝ, 4000 < B₀ → 19 ≤ aρ →
  ∀ δ : ℝ, 0 < δ → ∃ (δ' L₀s : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ Ag M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np]
    [NeZero k], k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k →
    np = 6 * Host.tileLen L k → F.At (TsWindow κ) aρ B₀ L₀ Ag M np →
    ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)], SeedRich F Ωs P →
  ∀ (I : Type) [Fintype I] (la : I → Tl k) (lev : I → ℕ) (kk : I → ℕ)
    (pS : ∀ i, Fin (kk i) → Site L),
    (∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s)) →
    (∀ i, (kk i : ℝ) ≤ M) →
    (∀ i, AdmPath F.𝔪 F.𝔟 np (kk i) fun s => Host.primEmb L k np (ix (la i)) (pS i s)) →
  ∃ (W : HistProp np n) (Wx : I → HistProp np n)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) I)
    (Aw : Set (GridSpace (Site L) n Ωs)),
    AsgOut F (HaT M F.𝔟) (2 ^ 21) la lev W Wx P As Aw ∧
    WarmOut F (HaT M F.𝔟) (F.𝔟 ^ (-(0.00018 : ℝ))) (F.𝔟 ^ (0.000016 : ℝ))
      (M / 2 * F.𝔟 ^ (-(0.0105 : ℝ))) acap M Yo δ' CP C27 C' d₁ w Mo Cb Cv am ap la kk pS As Aw

/-- Proposition 20 with the constants before the number of moments. -/
def WarmPathsIn (κ : ℝ) : Prop :=
  ∃ (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < d₁ ∧ d₁ ≤ 1 ∧ 0 < am ∧ am ≤ ap ∧
    ∀ Mo : ℕ, 60 ≤ Mo → WarmTr κ Mo CP d₁ am ap Cb Cv

/-- The window of one length `k` with its threshold `U`: `1 ≤ k ≤ 𝔪𝔟^{−.039}`, `Λ ≤ C₀k ≤
C₀²M𝔟^{−.04}`, `0 ≤ U ≤ 𝔟^{.00012}k`. -/
def PathOK (C₀ M 𝔪 𝔟 : ℝ) (kk : ℕ) (U : ℝ) : Prop :=
  1 ≤ kk ∧ (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-(0.039 : ℝ)) ∧ Real.log M ≤ C₀ * kk ∧
    (kk : ℝ) ≤ C₀ * M * 𝔟 ^ (-(0.04 : ℝ)) ∧ 0 ≤ U ∧ U ≤ 𝔟 ^ (0.00012 : ℝ) * kk

/-- `WarmPaths` on the host of §28: for finitely many lengths on one host of any side
there are one assignment with the outputs `AsgOut`, `WarmOut`, one event of probability `1`, and
for each mask one root of the reference host, with `WarmPaths` for every length; a path is
eligible where `B_u ≤ U_r` on the window of a tile within a quarter tile of the path. The
constants precede the number of moments. -/
def HostPaths (κ : ℝ) : Prop :=
  ∃ (CP d₁ am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < d₁ ∧ d₁ ≤ 1 ∧ 0 < am ∧ am ≤ ap ∧
  ∀ Mo : ℕ, 60 ≤ Mo → ∃ C27 C' : ℝ, 0 < C27 ∧ 1 ≤ C' ∧
  ∀ B₀ aρ acap C₀ : ℝ, 4000 < B₀ → 19 ≤ aρ → 1 ≤ C₀ → ∀ δ : ℝ, 0 < δ →
  ∃ L₀s : ℝ, ∀ L₀ : ℝ, L₀s ≤ L₀ → ∃ Ag M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
  ∀ (n : ℕ) (F : Fr n) (L k np : ℕ) [NeZero L] [NeZero np] [NeZero k],
    k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k → np = 6 * Host.tileLen L k →
    F.At (TsWindow κ) aρ B₀ L₀ Ag M np → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  ∀ (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)], SeedRich F Ωs P →
  ∀ (J : Type) [Fintype J] (kr : J → ℕ) (U : J → ℝ), (Fintype.card J : ℝ) ≤ M →
    (∀ r, PathOK C₀ M F.𝔪 F.𝔟 (kr r) (U r)) →
  ∃ (I : Type) (_ : Fintype I) (la : I → Tl k) (lev kk : I → ℕ) (pS : ∀ i, Fin (kk i) → Site L)
    (W : HistProp np n) (Wx : I → HistProp np n) (δ' : ℝ)
    (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) I)
    (Aw : Set (GridSpace (Site L) n Ωs)),
    δ' ≤ δ ∧ AsgOut F (HaT M F.𝔟) (2 ^ 21) la lev W Wx P As Aw ∧
    WarmOut F (HaT M F.𝔟) (F.𝔟 ^ (-(0.00018 : ℝ))) (F.𝔟 ^ (0.000016 : ℝ))
      (M / 2 * F.𝔟 ^ (-(0.0105 : ℝ))) acap M Yo δ' CP C27 C' d₁ w Mo Cb Cv am ap la kk pS As Aw ∧
  ∀ mk : Finset (Tl k), ∃ ν : GridSpace (Site L) n Ωs → Site L → ℂ,
    (∀ ω ∈ Aw, IsPositiveRoot ((As mk).host Yo F ω) 0 (F.bo Yo) (ν ω)) ∧
    ∀ r, ∃ Elig : (Fin (kr r) → Site L) → Set (GridSpace (Site L) n Ωs),
      (∀ p : Fin (kr r) → Site L, IsShortPath p →
        ∃ a : Tl k, (∀ s, Host.NearTile L k (ix a) (Host.tileLen L k / 4) (p s)) ∧
          Elig p = {ω | (As mk).Bu F natD (HaT M F.𝔟) mk ω a ≤ U r}) ∧
      WarmPaths (F.k F.N)
        (fun ω => Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω)) C' Yo (3 / 4 * d₁)
        (kr r) Aw Elig

/-! ### Sources on the paths of one length -/

/-- The sources of one root of the host on the paths of one length: the eligible sets and
`WarmPaths`, for a family that contains every short path of that length. -/
private theorem hostPaths_elig {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type}
    [Finite I] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (F : Fr n)
    (hk : StrictMono F.k) (hN : F.k F.N ≤ n) {Hact Hrej pr bmax Yo C' d₁ : ℝ} {la : I → Tl k}
    {lev kk : I → ℕ} {pS : ∀ i, Fin (kk i) → Site L} {W : HistProp np n} {Wx : I → HistProp np n}
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {Aw : Set (GridSpace (Site L) n Ωs)} (h : AsgOut F Hact Hrej la lev W Wx P As Aw)
    (hpr : 0 ≤ pr) (mk : Finset (Tl k)) (d : GridSpace (Site L) n Ωs → RespData L)
    (h2 : ∀ i, ∃ q : GridSpace (Site L) n Ωs → Src L (kk i), Measurable[gridPast (F.k F.N)] q ∧
      ∀ ω ∈ Aw, 4 * (As mk).Bu F natD Hact mk ω (la i) + 4 * (As mk).Fx F la ω i ≤ bmax →
        WarmEnd (d ω) (pS i) C' Yo (d₁ * kk i - 2 * (pr * (3 * (As mk).Bu F natD Hact mk ω (la i) +
          4 * (As mk).Fx F la ω i))) (q ω))
    (kk₀ : ℕ) (U Fm dm : ℝ)
    (hF : ∀ ω ∈ Aw, ∀ i, kk i = kk₀ → (As mk).Fx F la ω i ≤ Fm) (hb : 4 * U + 4 * Fm ≤ bmax)
    (hd : dm * (kk₀ : ℝ) ≤ d₁ * kk₀ - 2 * (pr * (3 * U + 4 * Fm)))
    (hcov : ∀ p : Fin kk₀ → Site L, IsShortPath p →
      ∃ (i : I) (e : kk₀ = kk i), ∀ s, pS i (Fin.cast e s) = p s) :
    ∃ Elig : (Fin kk₀ → Site L) → Set (GridSpace (Site L) n Ωs),
      (∀ p, IsShortPath p → ∃ (i : I) (e : kk₀ = kk i), (∀ s, pS i (Fin.cast e s) = p s) ∧
        Elig p = {ω | (As mk).Bu F natD Hact mk ω (la i) ≤ U}) ∧
      WarmPaths (F.k F.N) d C' Yo dm kk₀ Aw Elig := by
  classical
  have := Fintype.ofFinite I
  let In : (Fin kk₀ → Site L) → I → Prop := fun p i =>
    ∃ e : kk₀ = kk i, ∀ s, pS i (Fin.cast e s) = p s
  let Elig : (Fin kk₀ → Site L) → Set (GridSpace (Site L) n Ωs) := fun p =>
    if hD : ∃ i : I, In p i then {ω | (As mk).Bu F natD Hact mk ω (la hD.choose) ≤ U} else ∅
  have hE : ∀ p (hD : ∃ i : I, In p i),
      Elig p = {ω | (As mk).Bu F natD Hact mk ω (la hD.choose) ≤ U} := fun p hD => dite_eq_left hD
  refine ⟨Elig, fun p hp => ?_, fun p hp => ?_⟩
  · have hc : ∃ i : I, In p i := hcov p hp
    obtain ⟨e, he⟩ := hc.choose_spec
    exact ⟨_, e, he, hE p hc⟩
  · have hc : ∃ i : I, In p i := hcov p hp
    rw [hE p hc]
    obtain ⟨e, he⟩ := hc.choose_spec
    generalize hc.choose = i at e he ⊢
    refine ⟨measurableSet_le (cost_meas F hk hN P h mk (la i)) measurable_const, ?_⟩
    obtain ⟨q, hq, hq'⟩ := h2 i
    have key : ∀ (K : ℕ) (e : kk₀ = K) (p' : Fin K → Site L) (_ : ∀ s, p' (Fin.cast e s) = p s)
        (q : GridSpace (Site L) n Ωs → Src L K) (_ : Measurable[gridPast (F.k F.N)] q)
        (T : Set (GridSpace (Site L) n Ωs)) (dim : ℝ),
        (∀ ω ∈ T, WarmEnd (d ω) p' C' Yo dim (q ω)) →
        ∃ q' : GridSpace (Site L) n Ωs → Src L kk₀, Measurable[gridPast (F.k F.N)] q' ∧
          ∀ ω ∈ T, WarmEnd (d ω) p C' Yo dim (q' ω) := by
      intro K e p' hp' q hq T dim hT
      subst e
      have : p' = p := funext hp'
      subst this
      exact ⟨q, hq, hT⟩
    refine key (kk i) e (pS i) he q hq _ _ fun ω hω => warmEnd_mono (hq' ω hω.1 ?_) ?_
    · have a1 := hF ω hω.1 i e.symm
      have a2 : (As mk).Bu F natD Hact mk ω (la i) ≤ U := hω.2
      linarith
    · have a1 := hF ω hω.1 i e.symm
      have a2 : (As mk).Bu F natD Hact mk ω (la i) ≤ U := hω.2
      have a3 : pr * (3 * (As mk).Bu F natD Hact mk ω (la i) + 4 * (As mk).Fx F la ω i) ≤
          pr * (3 * U + 4 * Fm) := mul_le_mul_of_nonneg_left (by linarith) hpr
      rw [← e]
      linarith

/-- The two numerical premises of the path spaces under `PathOK`, for `F ≤ C(k + Λ)`: the ceiling
`4U + 4F ≤ bmax` and the dimension `¾d₁k`; from `short_loss`. -/
theorem path_loss (C₀ C d₁ : ℝ) (hC₀ : 1 ≤ C₀) (hC : 0 < C) (hd : 0 < d₁) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧
    ∀ M 𝔪 : ℝ, M₀ ≤ M → ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * M → M ≤ 2 * 𝔟 ^ (10000 : ℝ) →
    ∀ (kk : ℕ) (U Fm : ℝ), PathOK C₀ M 𝔪 𝔟 kk U → 0 ≤ Fm → Fm ≤ C * (kk + Real.log M) →
      4 * U + 4 * Fm ≤ M / 2 * 𝔟 ^ (-(0.0105 : ℝ)) ∧
      3 / 4 * d₁ * (kk : ℝ) ≤ d₁ * kk - 2 * (𝔟 ^ (-(0.00018 : ℝ)) * (3 * U + 4 * Fm)) := by
  obtain ⟨M₀, h1, h⟩ := short_loss (max C C₀) (d₁ / 4) (by positivity) (by positivity)
  refine ⟨M₀, h1, fun M 𝔪 hM 𝔟 b0 b1 b2 kk U Fm hP f0 f1 => ?_⟩
  obtain ⟨-, -, p3, p4, p5, p6⟩ := hP
  have hM1 : 1 ≤ M := h1.trans hM
  have hl := Real.log_nonneg hM1
  have hk : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  have hb : 0 < 𝔟 ^ (-(0.04 : ℝ)) := Real.rpow_pos_of_pos b0 _
  obtain ⟨a1, a2⟩ := h M 𝔟 hM b0 b1 b2 kk U Fm
    (p3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk))
    (p4.trans (by gcongr; exact le_max_right _ _)) p5 p6 f0
    (f1.trans (by gcongr; exact le_max_left _ _))
  exact ⟨a2, by linarith⟩

/-- `Λ` is below any multiple of `M D^{−.05}`, and `D → ∞`. -/
private theorem hostPaths_large (c : ℝ) : ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧
    1 ≤ Transmission.transD M ∧
    c ≤ Transmission.transD M ^ (0.001 : ℝ) ∧ c ≤ Real.log M ∧
    c * Real.log M ≤ M * Transmission.transD M ^ (-(0.05 : ℝ)) := by
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  have h2 : Tendsto (fun M : ℝ => Transmission.transD M) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h3 := (tendsto_rpow_atTop (y := (0.001 : ℝ)) (by norm_num)).comp h2
  filter_upwards [h1, h3.eventually_ge_atTop c, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop c] with M h1 h3 hM h4
  have hM0 : 0 < M := by linarith
  have hD : 1 ≤ Transmission.transD M := Real.one_le_rpow hM (by norm_num)
  refine ⟨hM, hD, h3, h4, ?_⟩
  have hl := Real.log_nonneg hM
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h1
  have h5 : c * Real.log M ≤ M ^ (1 / 2 : ℝ) := by
    calc c * Real.log M ≤ (|c| + 1) * Real.log M :=
          mul_le_mul_of_nonneg_right ((le_abs_self c).trans (by linarith)) hl
      _ ≤ (|c| + 1) * (1 / (|c| + 1) * M ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  refine h5.trans ?_
  have e : M * Transmission.transD M ^ (-(0.05 : ℝ)) = M ^ (1 + 1 / 10000 * -(0.05 : ℝ)) := by
    rw [Transmission.transD, ← Real.rpow_mul hM0.le, Real.rpow_add hM0, Real.rpow_one]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

/-- The lengths `k_1, …, k_H, k_*` with the thresholds `U_1, …, U_H, U_*` meet the premises of
`HostPaths` at the frame base `𝔟 = D`, for a constant that depends on `c_path, C₁, R_*` only. -/
theorem pathFam_ok (cp C₁ Rs : ℝ) (hcp : 0 < cp) (hC₁ : 0 < C₁) (hRs : 1 < Rs) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ M : ℝ in atTop, ∀ 𝔪 : ℝ, M / 2 ≤ 𝔪 →
      (∀ j, 1 ≤ j → j ≤ pathH C₁ Rs M →
        PathOK C₀ M 𝔪 (dPow M 1) (pathLen cp C₁ Rs M j) (pathU cp C₁ Rs M j)) ∧
      PathOK C₀ M 𝔪 (dPow M 1) (termLen M) (termU M) := by
  refine ⟨max 1 (max (2 / (cp * C₁)) (cp * Rs)), le_max_left _ _, ?_⟩
  generalize hC₀ : max 1 (max (2 / (cp * C₁)) (cp * Rs)) = C₀
  have c1 : 1 ≤ C₀ := hC₀ ▸ le_max_left _ _
  have c2 : 2 / (cp * C₁) ≤ C₀ := hC₀ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have c3 : cp * Rs ≤ C₀ := hC₀ ▸ (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [hostPaths_large (max 2 (max (2 * (cp * Rs)) (max C₁ (2 / (cp * C₁)))))]
    with M h 𝔪 hm
  obtain ⟨hM, hD, h1, h2, h3⟩ := h
  simp only [max_le_iff] at h1 h2
  obtain ⟨h11, h12, -, -⟩ := h1
  obtain ⟨h21, -, -, h24⟩ := h2
  have hl : 0 < Real.log M := by linarith
  have hM0 : 0 < M := by linarith
  have h31 : 2 * Real.log M ≤ M * Transmission.transD M ^ (-(0.05 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le).trans h3
  have h32 : C₁ * Real.log M ≤ M * Transmission.transD M ^ (-(0.05 : ℝ)) :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))) hl.le).trans h3
  have hU : ∀ y : ℝ, dPow M y = Transmission.transD M ^ y := fun _ => rfl
  have hC1l : 0 < C₁ * Real.log M := by positivity
  obtain ⟨f1, f2, f3⟩ := firstLevel_spec (C₁ := C₁) (R := Rs) (M := M)
    (θ := M * dPow M (-(4 / 100))) hC1l hRs
  unfold PathOK pathU termU termLen pathLen pathH
  rw [hU 1, Real.rpow_one]
  simp only [hU] at f1 f2 f3 ⊢
  generalize Transmission.transD M = D at *
  have hD0 : 0 < D := by linarith
  have hmono : ∀ {x y : ℝ}, x ≤ y → D ^ x ≤ D ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hD h
  have e4 : D ^ (-(4 / 100) : ℝ) = D ^ (-(0.04 : ℝ)) := by norm_num
  have e5 : D ^ (-(5 / 100) : ℝ) = D ^ (-(0.05 : ℝ)) := by norm_num
  have e12 : D ^ (12 / 100000 : ℝ) = D ^ (0.00012 : ℝ) := by norm_num
  have e39 : D ^ (0.001 : ℝ) * D ^ (-(0.04 : ℝ)) = D ^ (-(0.039 : ℝ)) := by
    rw [← Real.rpow_add hD0]; norm_num
  have p4 : 0 < D ^ (-(0.04 : ℝ)) := Real.rpow_pos_of_pos hD0 _
  have half : ∀ x : ℝ, 2 ≤ x → 1 ≤ ⌊x⌋₊ ∧ x / 2 ≤ (⌊x⌋₊ : ℝ) := fun x hx =>
    ⟨(Nat.one_le_floor_iff x).2 (by linarith), by linarith [Nat.lt_floor_add_one x]⟩
  rw [e4] at f1 f2 f3 ⊢
  rw [e5, e12]
  refine ⟨fun j hj hjH => ?_, ?_⟩
  · have hT0 : C₁ * Real.log M ≤ levelTime C₁ Rs M j :=
      le_mul_of_one_le_right hC1l.le (one_le_pow₀ hRs.le)
    have hT1 : levelTime C₁ Rs M j ≤ Rs * (M * D ^ (-(0.04 : ℝ))) := by
      have hθ : 0 ≤ M * D ^ (-(0.04 : ℝ)) := by positivity
      rcases Nat.lt_or_ge 1 j with h | h
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h5 := f3 i (by omega) (by omega)
        have h6 : levelTime C₁ Rs M (i + 1) = Rs * levelTime C₁ Rs M i := by
          unfold levelTime
          rw [Nat.add_sub_cancel]
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]; ring
        rw [h6]
        exact mul_le_mul_of_nonneg_left h5.le (by linarith)
      · have h7 : j = 1 := by omega
        subst h7
        have h8 : levelTime C₁ Rs M 1 = C₁ * Real.log M := by simp [levelTime]
        rw [h8]
        exact (h32.trans (mul_le_mul_of_nonneg_left (hmono (by norm_num)) hM0.le)).trans
          (le_mul_of_one_le_left hθ hRs.le)
    generalize levelTime C₁ Rs M j = T at hT0 hT1
    have hcc : 0 < cp * C₁ := by positivity
    have h9 : 2 ≤ cp * T := by
      rw [div_le_iff₀ hcc] at h24
      nlinarith
    obtain ⟨k1, k2⟩ := half _ h9
    have k3 : (⌊cp * T⌋₊ : ℝ) ≤ cp * T := Nat.floor_le (by linarith)
    generalize (⌊cp * T⌋₊) = kk at *
    have k4 : (kk : ℝ) ≤ cp * Rs * (M * D ^ (-(0.04 : ℝ))) :=
      k3.trans (by calc cp * T ≤ cp * (Rs * (M * D ^ (-(0.04 : ℝ)))) := by gcongr
                    _ = _ := by ring)
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    refine ⟨k1, ?_, ?_, ?_, by positivity, le_rfl⟩
    · refine k4.trans ?_
      rw [← e39]
      calc cp * Rs * (M * D ^ (-(0.04 : ℝ))) =
            (2 * (cp * Rs)) * (M / 2 * D ^ (-(0.04 : ℝ))) := by ring
        _ ≤ D ^ (0.001 : ℝ) * (𝔪 * D ^ (-(0.04 : ℝ))) := by gcongr
        _ = _ := by ring
    · calc Real.log M = 2 / (cp * C₁) * (cp * (C₁ * Real.log M) / 2) := by field_simp
        _ ≤ C₀ * kk := by
            refine mul_le_mul c2 (le_trans ?_ k2) (by positivity) (by linarith)
            have := mul_le_mul_of_nonneg_left hT0 hcp.le
            linarith
    · refine k4.trans ?_
      calc cp * Rs * (M * D ^ (-(0.04 : ℝ))) ≤ C₀ * (M * D ^ (-(0.04 : ℝ))) := by gcongr
        _ = _ := by ring
  · have h9 : 2 ≤ M * D ^ (-(0.05 : ℝ)) := by linarith
    obtain ⟨k1, k2⟩ := half _ h9
    have k3 : (⌊M * D ^ (-(0.05 : ℝ))⌋₊ : ℝ) ≤ M * D ^ (-(0.05 : ℝ)) := Nat.floor_le (by linarith)
    generalize (⌊M * D ^ (-(0.05 : ℝ))⌋₊) = kk at *
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    have h45 : D ^ (-(0.05 : ℝ)) ≤ D ^ (-(0.04 : ℝ)) := hmono (by norm_num)
    refine ⟨k1, ?_, ?_, ?_, by positivity, ?_⟩
    · refine k3.trans ?_
      rw [← e39]
      calc M * D ^ (-(0.05 : ℝ)) ≤ M * D ^ (-(0.04 : ℝ)) := by gcongr
        _ = 2 * (M / 2 * D ^ (-(0.04 : ℝ))) := by ring
        _ ≤ D ^ (0.001 : ℝ) * (𝔪 * D ^ (-(0.04 : ℝ))) := by gcongr
        _ = _ := by ring
    · calc Real.log M ≤ 1 * (M * D ^ (-(0.05 : ℝ)) / 2) := by linarith
        _ ≤ C₀ * kk := mul_le_mul c1 k2 (by positivity) (by linarith)
    · refine k3.trans ?_
      calc M * D ^ (-(0.05 : ℝ)) ≤ 1 * (M * D ^ (-(0.04 : ℝ))) := by rw [one_mul]; gcongr
        _ ≤ C₀ * (M * D ^ (-(0.04 : ℝ))) := by gcongr
        _ = _ := by ring
    · have h10 : 2 * D ^ (-(12 / 10) : ℝ) ≤ D ^ (-(0.05 : ℝ)) := by
        calc 2 * D ^ (-(12 / 10) : ℝ) ≤ D ^ (0.001 : ℝ) * D ^ (-(12 / 10) : ℝ) := by gcongr
          _ = D ^ (0.001 + -(12 / 10) : ℝ) := (Real.rpow_add hD0 _ _).symm
          _ ≤ _ := hmono (by norm_num)
      have h11' : (1 : ℝ) ≤ D ^ (0.00012 : ℝ) := Real.one_le_rpow hD (by norm_num)
      calc M * D ^ (-(12 / 10) : ℝ) = M * (2 * D ^ (-(12 / 10) : ℝ)) / 2 := by ring
        _ ≤ M * D ^ (-(0.05 : ℝ)) / 2 := by gcongr
        _ ≤ kk := k2
        _ ≤ _ := le_mul_of_one_le_left hk0 h11'

/-! ### The primary runs of all orders on one root -/

/-- The histories reached through the intersected tests are the ones reached through both. -/
private theorem hostPaths_reached {Ω : Type*} (S₁ S₂ : Set Ω) (T₁ T₂ : ℕ → Set Ω) (j : ℕ) :
    stageReached (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j =
      stageReached S₁ T₁ j ∩ stageReached S₂ T₂ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stageReached, ih]; ext ω; simp only [Set.mem_inter_iff]; tauto

/-- The rejection rates of two runs add on the intersected tests. -/
private theorem hostPaths_rej {Ω : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {S₁ S₂ : Set Ω} {T₁ T₂ : ℕ → Set Ω} {j : ℕ} {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁)
    (h₂ : 0 ≤ r₂) (a : JointFailureBound P 𝒢 (stageRej S₁ T₁ j) r₁)
    (b : JointFailureBound P 𝒢 (stageRej S₂ T₂ j) r₂) :
    JointFailureBound P 𝒢 (stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j) (r₁ + r₂) := by
  intro E hE
  have hsub : E ∩ stageRej (S₁ ∩ S₂) (fun j => T₁ j ∩ T₂ j) j ⊆
      (E ∩ stageRej S₁ T₁ j) ∪ (E ∩ stageRej S₂ T₂ j) := by
    rintro ω ⟨hE, hω, hn⟩
    rw [hostPaths_reached] at hω
    by_cases h : ω ∈ T₁ j
    · exact Or.inr ⟨hE, hω.2, fun h' => hn ⟨h, h'⟩⟩
    · exact Or.inl ⟨hE, hω.1, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add h₁ h₂, add_mul]
  exact add_le_add (a E hE) (b E hE)

/-- Two local runs on one frame: the intersected start events and tests have the properties of both
runs, and the failure rates add. -/
private theorem hostPaths_inter {l n : ℕ} [NeZero l] {F : Fr n} {Cc r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁)
    (h₂ : 0 ≤ r₂) {W₁ W₂ : HistProp l n} (H₁ : LocalRun l F Cc r₁ W₁)
    (H₂ : LocalRun l F Cc r₂ W₂) :
    LocalRun l F Cc (r₁ + r₂) fun κ h j => W₁ κ h j ∧ W₂ κ h j := by
  intro Ωs _ P _ κ
  obtain ⟨S₁, T₁, a1, a2, a3, a4⟩ := H₁ Ωs P κ
  obtain ⟨S₂, T₂, b1, b2, b3, b4⟩ := H₂ Ωs P κ
  refine ⟨S₁ ∩ S₂, fun c j => T₁ c j ∩ T₂ c j, ?_, a2.inter b2, ?_, fun c hc => ?_⟩
  · intro c c' j ω hcc
    simp only [Set.mem_inter_iff, a1 c c' j ω hcc, b1 c c' j ω hcc]
  · have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
      unfold gridMeasure; infer_instance
    have m2 : MeasurableSet S₂ := gridPast_le _ _ b2
    have h6 := measureReal_union_add_inter (μ := gridMeasure (ι := Site l) P) (s := S₁) m2
    have h7 : (gridMeasure (ι := Site l) P).real (S₁ ∪ S₂) ≤ 1 := measureReal_le_one
    linarith
  · obtain ⟨c1, c2, c3⟩ := a4 c hc
    obtain ⟨d1, d2, d3⟩ := b4 c hc
    refine ⟨fun j hj => (c1 j hj).inter (d1 j hj),
      fun j hj => hostPaths_rej h₁ h₂ (c2 j hj) (d2 j hj), fun j hj ω hω => ?_⟩
    rw [hostPaths_reached] at hω
    exact ⟨c3 j hj ω hω.1, d3 j hj ω hω.2⟩

/-- The bounds of a primary matrix hold for a larger accuracy, and read `C_b`, `C_v` at the orders
up to `M_o` only. -/
private theorem hostPaths_primOut_mono {l : ℕ} [NeZero l] {Z K β δ δ' CP am ap : ℝ} {w : ℂ} {Mo : ℕ}
    {Cb Cv Cb' Cv' : ℕ → ℝ} {H : Matrix (Site l) (Site l) ℂ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (hb : ∀ b ≤ Mo, Cb b = Cb' b) (hv : ∀ b ≤ Mo, Cv b = Cv' b)
    (h : PrimOut Z K β w δ CP Mo Cb Cv am ap H) : PrimOut Z K β w δ' CP Mo Cb' Cv' am ap H := by
  obtain ⟨a1, a2, a3, ν, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨a1, a2, a3, ν, a4, fun x => (a5 x).trans hδ, fun v => (a6 v).trans ?_,
    fun 𝔅 𝔙 h1 h2 => ?_, a8, a9⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hδ 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · obtain ⟨b1, b2⟩ := a7 𝔅 𝔙 h1 h2
    refine ⟨fun b hb' => ?_, fun v hv' => ?_⟩
    · rw [← hb b (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h1 hb')))]
      exact b1 b hb'
    · rw [← hv v (Nat.lt_succ_iff.1 (Finset.mem_range.1 (h2 hv')))]
      exact b2 v hv'

/-- The bounds of the orders up to `M_o` and those of the order `M_o + 1` of one matrix belong to
one positive root. -/
private theorem hostPaths_primOut_step {l : ℕ} [NeZero l] {Z K β δ CP CP' am ap am' ap' : ℝ} {w : ℂ}
    {Mo : ℕ} {Cb Cv Cb' Cv' : ℕ → ℝ} {H : Matrix (Site l) (Site l) ℂ} (hβ : 0 < β) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hb : Cb (Mo + 1) = Cb' (Mo + 1)) (hv : Cv (Mo + 1) = Cv' (Mo + 1))
    (h : PrimOut Z K β w δ CP Mo Cb Cv am ap H)
    (h' : PrimOut Z K β w δ CP' (Mo + 1) Cb' Cv' am' ap' H) :
    PrimOut Z K β w δ CP (Mo + 1) Cb Cv am ap H := by
  classical
  obtain ⟨a1, a2, a3, ν, a4, a5, a6, a7, a8, a9⟩ := h
  obtain ⟨-, -, -, ν', b4, -, -, b7, -, -⟩ := h'
  obtain rfl : ν' = ν := positiveRoot_unique a1.1 a1.2 hβ ⟨h0, h1⟩ a4 a6 b4
  refine ⟨a1, a2, a3, ν', a4, a5, a6, fun 𝔅 𝔙 h1 h2 => ?_, a8, a9⟩
  have hsub : ∀ S : Finset ℕ, S ⊆ Finset.range (Mo + 1 + 1) →
      (S.filter fun b => b ≤ Mo) ⊆ Finset.range (Mo + 1) := fun S _ b hb =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hb).2)
  have htop : ∀ S : Finset ℕ, S ⊆ Finset.range (Mo + 1 + 1) → ∀ b ∈ S, ¬ b ≤ Mo → b = Mo + 1 :=
    fun S hS b hb hn => by have := Finset.mem_range.1 (hS hb); omega
  obtain ⟨c1, c2⟩ := a7 _ _ (hsub 𝔅 h1) (hsub 𝔙 h2)
  obtain ⟨d1, d2⟩ := b7 𝔅 𝔙 h1 h2
  refine ⟨fun b hb' => ?_, fun v hv' => ?_⟩
  · by_cases hle : b ≤ Mo
    · exact c1 b (Finset.mem_filter.2 ⟨hb', hle⟩)
    · obtain rfl := htop 𝔅 h1 b hb' hle
      rw [hb]
      exact d1 _ hb'
  · by_cases hle : v ≤ Mo
    · exact c2 v (Finset.mem_filter.2 ⟨hv', hle⟩)
    · obtain rfl := htop 𝔙 h2 v hv' hle
      rw [hv]
      exact d2 _ hv'

/-- The primary runs read `C_b`, `C_v` at the orders up to `M_o` only. -/
private theorem hostPaths_prim_congr {win : ℝ → ℝ → Prop} {Mt : MtTy} {Cc CP am ap : ℝ} {Mo : ℕ}
    {Cb Cv Cb' Cv' : ℕ → ℝ} (hb : ∀ b ≤ Mo, Cb b = Cb' b) (hv : ∀ b ≤ Mo, Cv b = Cv' b)
    (h : PrimAt win Mt Cc Mo CP Cb Cv am ap) : PrimAt win Mt Cc Mo CP Cb' Cv' am ap := by
  intro aρ B₀ DS δ haρ hB₀ hDS hδ
  obtain ⟨L₀s, h⟩ := h aρ B₀ DS δ haρ hB₀ hDS hδ
  refine ⟨L₀s, fun L₀ hL₀ => ?_⟩
  obtain ⟨θ₀, Ag, M₀, t1, t2, h⟩ := h L₀ hL₀
  refine ⟨θ₀, Ag, M₀, t1, t2, fun θ e1 e2 e3 Ag' hAg M hM n F l _ hAt Yo w hN => ?_⟩
  exact (h θ e1 e2 e3 Ag' hAg M hM n F l hAt Yo w hN).mono le_rfl fun κ H j hW =>
    ⟨hW.1, fun e => hostPaths_primOut_mono hδ.le le_rfl hb hv (hW.2 e)⟩

/-- The primary runs of the orders up to `M_o` with the primary run of the order `M_o + 1`: the
lines, the passive bound and the form bounds of the first run hold at the order `M_o + 1`. -/
private theorem hostPaths_prim_step {win : ℝ → ℝ → Prop} {Mt Mt' : MtTy}
    {cY Cν Cc CP CP' am ap am' ap' : ℝ} {Mo : ℕ} {Cb Cv Cb' Cv' : ℕ → ℝ} (hF : WinOK win cY Cν)
    (hb : Cb (Mo + 1) = Cb' (Mo + 1)) (hv : Cv (Mo + 1) = Cv' (Mo + 1))
    (h : PrimAt win Mt Cc Mo CP Cb Cv am ap)
    (h' : PrimAt win Mt' Cc (Mo + 1) CP' Cb' Cv' am' ap') :
    PrimAt win Mt Cc (Mo + 1) CP Cb Cv am ap := by
  intro aρ B₀ DS δ haρ hB₀ hDS hδ
  have hη : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hη1 : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨L1, h⟩ := h aρ B₀ (DS + 1) _ haρ hB₀ (by linarith) hη
  obtain ⟨L2, h'⟩ := h' aρ B₀ (DS + 1) _ haρ hB₀ (by linarith) hη
  refine ⟨max 1 (max L1 L2), fun L₀ hL₀ => ?_⟩
  simp only [max_le_iff] at hL₀
  obtain ⟨l0, l1, l2⟩ := hL₀
  obtain ⟨θ₁, A1, M1, t1, t2, h⟩ := h L₀ l1
  obtain ⟨θ₂, A2, M2, u1, u2, h'⟩ := h' L₀ l2
  obtain ⟨M3, -, hF⟩ := hF aρ B₀ L₀ Cc l0
  refine ⟨θ₁, max A1 A2, max 2 (max M1 (max M2 M3)), t1, t2,
    fun θ e1 e2 e3 Ag hAg M hM n F l _ hAt Yo w hN => ?_⟩
  simp only [max_le_iff] at hAg hM
  obtain ⟨m0, m1, m2, m3⟩ := hM
  have hM0 : 0 < M := by linarith
  obtain ⟨-, -, -, -, -, -, -, hn⟩ := hF M m3 Ag F l hAt
  obtain ⟨-, -, -, -, hβ, -⟩ := hn Yo w hN
  have r0 : 0 ≤ M ^ (-(DS + 1)) := Real.rpow_nonneg hM0.le _
  refine (hostPaths_inter r0 r0 (h θ e1 e2 e3 Ag hAg.1 M m1 n F l hAt Yo w hN)
    (h' θ₂ le_rfl u2 le_rfl Ag hAg.2 M m2 n F l hAt Yo w hN)).mono ?_ fun κ H j hW => ?_
  · have e : M ^ (-DS) = M ^ (-(DS + 1)) * M := by
      rw [← Real.rpow_add_one hM0.ne']; ring_nf
    rw [e]
    nlinarith
  · exact ⟨hW.1.1, fun e => hostPaths_primOut_mono hη.le (min_le_left _ _) (fun _ _ => rfl)
      (fun _ _ => rfl) (hostPaths_primOut_step hβ hη.le hη1 hb hv (hW.1.2 e) (hW.2.2 e))⟩

/-- The primary runs of the transition range with the constants before the number of moments: the
lines, the passive bound and the form bounds are those of the order `60`, and `C_b(j)`, `C_v(j)` are
those of the order `max(j, 60)`. -/
private theorem hostPaths_prim (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hCc : 0 < Cc) :
    ∃ (CP CI Cb' CZ : ℝ) (Cb Cv : ℕ → ℝ) (am ap : ℝ), 0 < CP ∧ 0 < CZ ∧ 0 < am ∧ am ≤ ap ∧
      ∀ Mo : ℕ, 60 ≤ Mo → PrimAt (TsWindow κ) (MtT CP CI Cb' CZ) Cc Mo CP Cb Cv am ap := by
  have hS := sets_two κ hκ Cc (Regrade.rg_path_export κ hκ Cc hCc Stage.prop_units)
  obtain ⟨cY, Cν, -, -, hF⟩ := winOK_transition κ hκ
  choose CP CI Cb' CZ Cb Cv am ap h1 h2 h3 h4 h5 using
    fun Mo => primAt_transition κ hκ Cc hCc hS Mo
  refine ⟨CP 60, CI 60, Cb' 60, CZ 60, fun j => Cb (max j 60) j, fun j => Cv (max j 60) j, am 60,
    ap 60, h1 60, h2 60, h3 60, h4 60, fun Mo hMo => ?_⟩
  induction Mo, hMo using Nat.le_induction with
  | base =>
    exact hostPaths_prim_congr (fun b hb => by rw [max_eq_right hb])
      (fun b hb => by rw [max_eq_right hb]) (h5 60)
  | succ Mo hMo ih =>
    exact hostPaths_prim_step hF (by rw [max_eq_left (by omega)])
      (by rw [max_eq_left (by omega)]) ih (h5 (Mo + 1))

/-- The lines of the transition range read the past only. -/
private theorem hostPaths_mt_past (CP CI Cb CZ Cc : ℝ) (θ : ℝ × ℝ) (n : ℕ) (F : Fr n) (l : ℕ)
    [NeZero l] (hk : StrictMono F.k) : PastProp F (MtT CP CI Cb CZ Cc θ F l) := by
  intro κ a b H hW j hj
  have h := hW j hj
  rwa [(hist_past hk H).1 j hj, H.cell j hj] at h

/-- The producer of `WarmPathsIn`: `primAt_transition` and `path_aux` at the orders `60, …,
Mo` on one positive root, and `warm_out`. -/
theorem warmPathsIn (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : WarmPathsIn κ := by
  obtain ⟨cY, Cν, h1, h2, hF⟩ := winOK_transition κ hκ
  obtain ⟨Cc, hCc, hcells⟩ := cells_exist
  obtain ⟨CP, CI, Cb', CZ, Cb, Cv, am, ap, hCP, hCZ, ham, hap, hP⟩ := hostPaths_prim κ hκ Cc hCc
  obtain ⟨Cw, d, hCw, hd, hA⟩ := path_aux κ hκ Cc hCc
    (Regrade.rg_path_export κ hκ Cc hCc Stage.prop_units)
    (source_run source_pair stage_estimate) (term_run stage_dir) CP CI Cb' CZ 60 Cb Cv am ap
    (hP 60 le_rfl)
  have hA' : AuxAt (TsWindow κ) (MtT CP CI Cb' CZ) Cc AdmPath Cw (min d 1) := by
    intro aρ B₀ δ haρ hB₀ hδ
    obtain ⟨L₀s, hA⟩ := hA aρ B₀ δ haρ hB₀ hδ
    refine ⟨L₀s, fun L₀ hL₀ => ?_⟩
    obtain ⟨θ₀, Ag, M₀, t1, t2, hA⟩ := hA L₀ hL₀
    refine ⟨θ₀, Ag, M₀, t1, t2, fun θ e1 e2 e3 Ag' hAg M hM n F l _ hAt kk p hp => ?_⟩
    refine (hA θ e1 e2 e3 Ag' hAg M hM n F l hAt kk p hp).mono le_rfl fun κ' H j hW =>
      ⟨hW.1, fun e => ?_⟩
    obtain ⟨ν, a1, a2, a3, a4, q, a5⟩ := hW.2 e
    exact ⟨ν, a1, a2, a3, a4, q, warmEnd_mono a5
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))⟩
  refine ⟨CP, min d 1, am, ap, Cb, Cv, hCP, lt_min hd one_pos, min_le_right _ _, ham, hap,
    fun Mo hMo => ?_⟩
  obtain ⟨C27, C', c1, c2, h⟩ := warm_out (TsWindow κ) (MtT CP CI Cb' CZ) AdmPath HaT _
    (fun _ 𝔟 => 𝔟 ^ (0.000016 : ℝ)) _ _ Cc hCc hcells Mo cY Cν CP Cw (min d 1) am ap Cb Cv hMo h1
    h2 hCP hCw ⟨ham, hap⟩ hF (hostPaths_mt_past CP CI Cb' CZ)
    (price_transition κ hκ CP CI Cb' CZ hCP hCZ)
    (price_free _ _ cY Cν h1 hF (mtT_met _ _ _ _ hCZ)) (hP Mo hMo) hA'
  have hR : RejOK fun _ => 2 ^ 21 := by
    have h := rejOK_T
    rwa [show (2 : ℝ) ^ 19 * 4 = 2 ^ 21 by norm_num] at h
  exact ⟨C27, C', c1, c2, fun B₀ aρ acap hB haρ δ hδ => h B₀ aρ acap hB haρ _ hR δ hδ⟩

/-! ### The family of all short paths near the tiles -/

/-- Two sites whose coordinates differ by integers of size at most `s` are at distance at most `s`.
-/
private theorem hostPaths_dist {L : ℕ} [NeZero L] (x y : Site L) (s : ℕ) (e₁ e₂ : ℤ)
    (h₁ : e₁.natAbs ≤ s) (h₂ : e₂.natAbs ≤ s) (d₁ : x.1 = y.1 + (e₁ : ZMod L))
    (d₂ : x.2 = y.2 + (e₂ : ZMod L)) : torusDist x y ≤ s := by
  have hn : ∀ m : ℕ, ((m : ℕ) : ZMod L).val ≤ m := fun m => by
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  have key : ∀ (a b : ZMod L) (e : ℤ), a = b + (e : ZMod L) → cyclicDist a b ≤ e.natAbs := by
    rintro a b e rfl
    unfold cyclicDist
    rcases Int.natAbs_eq e with h | h
    · refine min_le_of_left_le ?_
      have : b + (e : ZMod L) - b = ((e.natAbs : ℕ) : ZMod L) := by
        rw [add_sub_cancel_left]
        conv_lhs => rw [h]
        exact Int.cast_natCast _
      rw [this]
      exact hn _
    · refine min_le_of_right_le ?_
      have : b - (b + (e : ZMod L)) = ((e.natAbs : ℕ) : ZMod L) := by
        rw [sub_add_cancel_left]
        conv_lhs => rw [h]
        rw [Int.cast_neg, neg_neg]
        exact Int.cast_natCast _
      rw [this]
      exact hn _
  exact max_le ((key _ _ _ d₁).trans h₁) ((key _ _ _ d₂).trans h₂)

/-- A short path stays within two sites per step of its first site. -/
private theorem hostPaths_diam {L kk : ℕ} [NeZero L] (p : Fin kk → Site L) (hp : IsShortPath p)
    (h0 : 0 < kk) (s : Fin kk) : torusDist (p s) (p ⟨0, h0⟩) ≤ 2 * s := by
  obtain ⟨σ, hσ, hstep⟩ := hp
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, ε.natAbs = 1 ∧ σ = (ε : ZMod L) := by
    rcases hσ with h | h
    · exact ⟨1, rfl, by simp [h]⟩
    · exact ⟨-1, rfl, by simp [h]⟩
  have key : ∀ (i : ℕ) (h : i < kk), ∃ e₁ e₂ : ℤ, e₁.natAbs ≤ 2 * i ∧ e₂.natAbs ≤ 2 * i ∧
      (p ⟨i, h⟩).1 = (p ⟨0, h0⟩).1 + (e₁ : ZMod L) ∧
      (p ⟨i, h⟩).2 = (p ⟨0, h0⟩).2 + (e₂ : ZMod L) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, 0, by simp, by simp, by simp, by simp⟩
    | succ i ih =>
      intro h
      obtain ⟨e₁, e₂, a1, a2, a3, a4⟩ := ih (Nat.lt_of_succ_lt h)
      obtain ⟨f₁, f₂, b1, b2, b3⟩ : ∃ f₁ f₂ : ℤ, f₁.natAbs ≤ 2 ∧ f₂.natAbs ≤ 2 ∧
          p ⟨i + 1, h⟩ - p ⟨i, Nat.lt_of_succ_lt h⟩ = ((f₁ : ZMod L), (f₂ : ZMod L)) := by
        have hs := hstep i h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hs | hs | hs | hs
        · exact ⟨ε, 0, by omega, by decide, by rw [hs]; simp⟩
        · exact ⟨2 * ε, 0, by omega, by decide, by rw [hs]; simp⟩
        · exact ⟨ε, 1, by omega, by decide, by rw [hs]; simp⟩
        · exact ⟨ε, -1, by omega, by decide, by rw [hs]; simp⟩
      have c1 := congrArg Prod.fst b3
      have c2 := congrArg Prod.snd b3
      simp only [Prod.fst_sub, Prod.snd_sub] at c1 c2
      refine ⟨e₁ + f₁, e₂ + f₂, by omega, by omega, ?_, ?_⟩
      · rw [sub_eq_iff_eq_add.1 c1, a3]; push_cast; ring
      · rw [sub_eq_iff_eq_add.1 c2, a4]; push_cast; ring
  obtain ⟨e₁, e₂, a1, a2, a3, a4⟩ := key s s.isLt
  exact hostPaths_dist _ _ _ e₁ e₂ a1 a2 a3 a4

/-- A path of few sites against the length of a tile is within a quarter tile of the tile of its
first site. -/
private theorem hostPaths_near {L k kk : ℕ} [NeZero L] (hk : 1 ≤ k) (p : Fin kk → Site L)
    (hp : IsShortPath p) (h0 : 0 < kk) (hs : 8 * kk ≤ Host.tileLen L k) :
    ∃ a : Tl k, ∀ s, Host.NearTile L k (ix a) (Host.tileLen L k / 4) (p s) := by
  obtain ⟨t1, -⟩ := Host.tileOf_spec (L := L) hk (p ⟨0, h0⟩).1
  obtain ⟨t2, -⟩ := Host.tileOf_spec (L := L) hk (p ⟨0, h0⟩).2
  refine ⟨(⟨_, t1⟩, ⟨_, t2⟩), fun s => ⟨p ⟨0, h0⟩, rfl, rfl, ?_⟩⟩
  have h1 := hostPaths_diam p hp h0 s
  have h2 := s.isLt
  omega

/-- The bound `F ≤ C(k + log M)` from the number `2l²4^{k−1}` of short paths of `k` sites on the
square of side `l ≤ M^{B₀+1}`, for at most `M` levels and at most `61 log M` stages. The side of the
host does not occur. -/
private theorem hostPaths_count (B₀ : ℝ) (hB : 0 < B₀) : ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ,
    Real.exp 1 ≤ M → ∀ np kk N J c : ℕ, 1 ≤ np → (np : ℝ) ≤ M ^ (B₀ + 1) → (J : ℝ) ≤ M →
      (N : ℝ) + 1 ≤ 61 * Real.log M → c ≤ 2 * np ^ 2 * 4 ^ (kk - 1) →
      8 * (Real.log c + Real.log J +
        (N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp (2 ^ 21))) ≤
          C * (kk + Real.log M) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log (2 * Host.costConst (1 / 2)) := ⟨_, rfl⟩
  have hcc : 1 ≤ 2 * Host.costConst (1 / 2) := by
    unfold Host.costConst
    have := Real.one_le_exp (x := (1 + √(2 * Real.log (1 / (1 / 2)))) ^ 2 / 4) (by positivity)
    linarith
  have hc00 : 0 ≤ c₀ := hc₀ ▸ Real.log_nonneg hcc
  refine ⟨8 * (2 * (B₀ + 1) + 4 + 61 * (c₀ + 2 ^ 21)), by positivity,
    fun M hM np kk N J c hnp hnpM hJ hN hc => ?_⟩
  have hM0 : 0 < M := (Real.exp_pos 1).trans_le hM
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log M := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ, Real.le_log_iff_exp_le hM0]; exact hM
  rw [← hΛ] at hN ⊢
  have hkk : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ)); linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have l1 : Real.log c ≤ 1 + 2 * ((B₀ + 1) * Λ) + 2 * kk := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    have h1 : (c : ℝ) ≤ 2 * (np : ℝ) ^ 2 * 4 ^ (kk - 1) := by exact_mod_cast hc
    have hnp0 : (0 : ℝ) < np := by exact_mod_cast hnp
    have h2 : Real.log np ≤ (B₀ + 1) * Λ := by
      rw [hΛ, ← Real.log_rpow hM0]
      exact Real.log_le_log hnp0 hnpM
    have h3 : ((kk - 1 : ℕ) : ℝ) * Real.log 4 ≤ kk * 2 := by
      have : ((kk - 1 : ℕ) : ℝ) ≤ kk := by exact_mod_cast Nat.sub_le kk 1
      gcongr
    calc Real.log c ≤ _ := Real.log_le_log (Nat.cast_pos.2 h0) h1
      _ = Real.log 2 + 2 * Real.log np + ((kk - 1 : ℕ) : ℝ) * Real.log 4 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
          (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith
  have l2 : Real.log J ≤ Λ := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      linarith
    · rw [hΛ]
      exact Real.log_le_log (Nat.cast_pos.2 h0) hJ
  have l3 : (N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp (2 ^ 21)) ≤
      61 * (c₀ + 2 ^ 21) * Λ := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp, ← hc₀]
    calc ((N : ℝ) + 1) * (c₀ + 2 ^ 21) ≤ 61 * Λ * (c₀ + 2 ^ 21) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by ring
  have l4 : 0 ≤ (2 * (B₀ + 1) + 2 + 61 * (c₀ + 2 ^ 21)) * kk := by positivity
  nlinarith

/-- The family of all short paths of finitely many lengths near the tiles: the premises on the
family in Proposition 20 [low:M:warm], the number `2l²4^{k−1}` of its members of one length near
one tile, and every short path of the given lengths is a member. -/
private theorem hostPaths_family {L k np : ℕ} [NeZero L] [NeZero np] (hk4 : 4 ≤ k)
    (hkL : k ≤ L) (hnp : np = 6 * Host.tileLen L k) {J : Type} [Fintype J] (kr : J → ℕ)
    (h1 : ∀ r, 1 ≤ kr r) (hs : ∀ r, 8 * kr r ≤ Host.tileLen L k) :
    ∃ (I : Type) (_ : Fintype I) (la : I → Tl k) (lev kk : I → ℕ) (pS : ∀ i, Fin (kk i) → Site L),
      (∀ i s, Host.NearTile L k (ix (la i)) (Host.tileLen L k / 4) (pS i s)) ∧
      (∀ i, ∃ r, kk i = kr r) ∧
      (∀ i, IsShortPath fun s => Host.primEmb L k np (ix (la i)) (pS i s)) ∧
      (∀ i, Nat.card {i' // la i' = la i ∧ lev i' = lev i} ≤ 2 * np ^ 2 * 4 ^ (kk i - 1)) ∧
      (∀ i, Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i') ≤ Fintype.card J) ∧
      ∀ r (p : Fin (kr r) → Site L), IsShortPath p →
        ∃ (i : I) (e : kr r = kk i), ∀ s, pS i (Fin.cast e s) = p s := by
  classical
  let T : J × Tl k → Type := fun x => {p : Fin (kr x.1) → Site L // IsShortPath p ∧
    ∀ s, Host.NearTile L k (ix x.2) (Host.tileLen L k / 4) (p s)}
  let I : Type := Σ x : J × Tl k, T x
  have : ∀ x, Finite (T x) := fun x => inferInstanceAs (Finite {p : Fin (kr x.1) → Site L // _})
  have : Finite I := inferInstanceAs (Finite (Σ x : J × Tl k, T x))
  let la : I → Tl k := fun i => i.1.2
  let lev : I → ℕ := fun i => Fintype.equivFin J i.1.1
  refine ⟨I, Fintype.ofFinite I, la, lev, fun i => kr i.1.1, fun i => i.2.val,
    fun i => i.2.property.2, fun i => ⟨i.1.1, rfl⟩, fun i => short_emb hk4 hkL hnp (la i) _ _
      i.2.property.1 i.2.property.2, fun i => ?_, fun i => ?_, fun r p hp => ?_⟩
  · refine le_trans ?_ (short_count np (kr i.1.1) (h1 i.1.1))
    have key : ∀ i' : {i' // la i' = la i ∧ lev i' = lev i}, i'.val.1 = i.1 := fun i' =>
      Prod.ext ((Fintype.equivFin J).injective (Fin.ext i'.property.2)) i'.property.1
    let g : ∀ x : J × Tl k, T x → {p : Fin (kr x.1) → Site np // IsShortPath p} := fun x p =>
      ⟨fun s => Host.primEmb L k np (ix x.2) (p.val s),
        short_emb hk4 hkL hnp x.2 _ p.val p.property.1 p.property.2⟩
    have hg : ∀ x, Function.Injective (g x) := fun x p p' hpp => by
      refine Subtype.ext (funext fun s => ?_)
      have hin : ∀ q : T x, Host.inWindow L k (ix x.2) (q.val s) := fun q =>
        Host.window_depth hk4 (ρ := 0) (q.property.2 s) (by omega) _
          (by simp [torusDist, cyclicDist])
      exact Host.primEmb_injOn hk4 hkL hnp (ix x.2) (hin p) (hin p')
        (congrFun (congrArg Subtype.val hpp) s)
    let f : {i' // la i' = la i ∧ lev i' = lev i} →
        {p : Fin (kr i.1.1) → Site np // IsShortPath p} := fun i' => g i.1 (key i' ▸ i'.val.2)
    have hf : Function.Injective f := by
      intro i₁ i₂ h12
      have h9 := hg i.1 h12
      obtain ⟨⟨x, p⟩, hx⟩ := i₁
      obtain ⟨⟨y, p'⟩, hy⟩ := i₂
      have h1 : x = i.1 := key ⟨⟨x, p⟩, hx⟩
      have h2 : y = i.1 := key ⟨⟨y, p'⟩, hy⟩
      subst h1
      subst h2
      obtain rfl : p = p' := h9
      rfl
    exact Nat.card_le_card_of_injective f hf
  · have : (Set.range fun i' : {i' // la i' = la i} => lev i') ⊆
        Set.range fun j : Fin (Fintype.card J) => (j : ℕ) := by
      rintro _ ⟨i', rfl⟩
      exact ⟨_, rfl⟩
    have h3 := Nat.card_mono (Set.finite_range _) this
    rwa [Nat.card_range_of_injective Fin.val_injective, Nat.card_fin] at h3
  · obtain ⟨a, ha⟩ := hostPaths_near (by omega) p hp (h1 r) (hs r)
    exact ⟨⟨(r, a), p, hp, ha⟩, rfl, fun s => rfl⟩

/-- `8M ≤ N_tile` for tiles of length at least `M^{B₀}`. -/
private theorem hostPaths_tile {L k : ℕ} {M B₀ : ℝ} (hB : 4000 < B₀) (hM : 100 ≤ M)
    (hk : k = Host.tileCount L (Host.tileTarget M B₀)) (hk4 : 4 ≤ k) :
    k ≤ L ∧ 8 * M ≤ (Host.tileLen L k : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hN₀ : 1 ≤ Host.tileTarget M B₀ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  obtain ⟨t1, -, hkL, -⟩ := Host.tileLen_bounds hN₀ hk hk4
  refine ⟨hkL, ?_⟩
  calc 8 * M ≤ M * M := by gcongr; linarith
    _ = M ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    _ ≤ M ^ B₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (Host.tileTarget M B₀ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast t1

/-- A length of `PathOK` is at most `M` when `𝔪 ≤ M` and `1 ≤ 𝔟`. -/
private theorem hostPaths_len {C₀ M 𝔪 𝔟 U : ℝ} {kk : ℕ} (h : PathOK C₀ M 𝔪 𝔟 kk U) (h𝔪 : 0 ≤ 𝔪)
    (hM : 𝔪 ≤ M) (h𝔟 : 1 ≤ 𝔟) : (kk : ℝ) ≤ M :=
  (h.2.1.trans (mul_le_of_le_one_right h𝔪
    (Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num)))).trans hM

/-- The charge `F ≤ C(k + log M)` of the auxiliary squares, from the count of the family. -/
private theorem hostPaths_charge {n L k np : ℕ} [NeZero L] [NeZero np] {κ I : Type}
    {Ωs : Fin (n + 1) → Type} {F : Fr n} {A : Asg L k np n (GridSpace (Site L) n Ωs) κ I}
    {la : I → Tl k} {lev : I → ℕ} {ω : GridSpace (Site L) n Ωs} {i : I} {C M : ℝ} {kk : ℕ}
    (h : FxOK F (2 ^ 21) la lev A ω)
    (hc : 8 * (Real.log (Nat.card {i' // la i' = la i ∧ lev i' = lev i}) +
      Real.log (Nat.card (Set.range fun i' : {i' // la i' = la i} => lev i')) +
        (F.N + 1) * Real.log (2 * Host.costConst (1 / 2) * Real.exp (2 ^ 21))) ≤
          C * (kk + Real.log M)) : A.Fx F la ω i ≤ C * (kk + Real.log M) := by
  have h1 := h i
  linarith

/-- One assignment for all lengths: the family of all short paths of the given lengths near the
tiles, with `short_count`, `short_emb`, `short_loss`. -/
theorem hostPaths_of (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (h : WarmPathsIn κ) : HostPaths κ := by
  obtain ⟨CP, d₁, am, ap, Cb, Cv, hCP, hd0, hd1, ham, hap, h⟩ := h
  refine ⟨CP, d₁, am, ap, Cb, Cv, hCP, hd0, hd1, ham, hap, fun Mo hMo => ?_⟩
  obtain ⟨cY, Cν, -, -, hW⟩ := winOK_transition κ hκ
  obtain ⟨C27, C', hC27, hC', h⟩ := h Mo hMo
  refine ⟨C27, C', hC27, hC', fun B₀ aρ acap C₀ hB₀ haρ hC₀ δ hδ => ?_⟩
  obtain ⟨δ', L1, -, hδ', h⟩ := h B₀ aρ acap hB₀ haρ δ hδ
  refine ⟨max 1 L1, fun L₀ hL₀ => ?_⟩
  obtain ⟨l1, l2⟩ := max_le_iff.1 hL₀
  obtain ⟨Ag, M1, h⟩ := h L₀ l2
  obtain ⟨M2, -, hW⟩ := hW aρ B₀ L₀ 1 l1
  obtain ⟨C, hC, hcnt⟩ := hostPaths_count B₀ (by linarith)
  obtain ⟨M3, -, hloss⟩ := path_loss C₀ C d₁ hC₀ hC hd0
  refine ⟨Ag, max M1 (max M2 (max M3 (max (Real.exp 1) 100))),
    fun M hM n F L k np _ _ _ hk hk4 hnp hAt Yo w hN Ωs _ P _ hSe J _ kr U hJ hOK => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨m1, m2, m3, m4, m5⟩ := hM
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨⟨-, h𝔟, -, -, hkm, hkN, -, -⟩, -, -, -, -, hNΛ, -, -⟩ := hW M m2 Ag F np hAt
  obtain ⟨a1, a2, a3, a4, a5, -, -, -, a9, -⟩ := id hAt
  obtain ⟨hkL, ht⟩ := hostPaths_tile hB₀ m5 hk hk4
  have hkM : ∀ r, (kr r : ℝ) ≤ M := fun r => hostPaths_len (hOK r) (by linarith) a1 h𝔟
  have hs : ∀ r, 8 * kr r ≤ Host.tileLen L k := fun r => by
    have h1 : ((8 * kr r : ℕ) : ℝ) ≤ Host.tileLen L k := by
      push_cast
      linarith [hkM r]
    exact_mod_cast h1
  obtain ⟨I, _, la, lev, kk, pS, hnear, hkk, hemb, hc1, hc2, hcov⟩ :=
    hostPaths_family hk4 hkL hnp kr (fun r => (hOK r).1) hs
  obtain ⟨W, Wx, As, Aw, hA, hO⟩ := h M m1 n F L k np hk hk4 hnp hAt Yo w hN Ωs P hSe I la lev kk
    pS hnear (fun i => by obtain ⟨r, e⟩ := hkk i; rw [e]; exact hkM r)
    fun i => ⟨by obtain ⟨r, e⟩ := hkk i; rw [e]; exact (hOK r).1,
      by obtain ⟨r, e⟩ := hkk i; rw [e]; exact (hOK r).2.1, hemb i⟩
  refine ⟨I, inferInstance, la, lev, kk, pS, W, Wx, δ', As, Aw, hδ', hA, hO, fun mk => ?_⟩
  -- one root for all lengths
  obtain ⟨ν, -, h1, h2⟩ := hO.trans mk
  refine ⟨ν, fun ω hω => (h1 ω hω).1, fun r => ?_⟩
  obtain ⟨b1, b2⟩ := hloss M F.𝔪 m3 F.𝔟 a3 (by linarith)
    (by linarith) (kr r) (U r) _ (hOK r) (by positivity) le_rfl
  obtain ⟨Elig, e1, e2⟩ := hostPaths_elig F hkm hkN P hA (Real.rpow_nonneg a3.le _) mk
    (fun ω => Host.resp (F.Ko Yo) (F.bo Yo) ((As mk).host Yo F ω) (ν ω)) h2
    (kr r) (U r) _ (3 / 4 * d₁) (fun ω hω i e => hostPaths_charge (hA.comp ω hω mk).2.2 (e ▸
      hcnt M m4 np (kk i) F.N _ _ NeZero.one_le a9 ((Nat.cast_le.2 (hc2 i)).trans hJ) hNΛ (hc1 i)))
    b1 b2 (hcov r)
  refine ⟨Elig, fun p hp => ?_, e2⟩
  obtain ⟨i, e, h3, h4⟩ := e1 p hp
  exact ⟨la i, fun s => h3 s ▸ hnear i _, h4⟩

end Anderson2D.Trans
