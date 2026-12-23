module

public import Anderson2D.Inner.FirstContactTools
public import Anderson2D.Inner.LegExit

/-!
# The nodes of an exiting leg

The bounds at one node of a leg whose earlier nodes lie in the guard, §33.7: the legs are alive up
to the node, the stopped comparison reaches it, and its gap, its cell masses and its comparisons
are those of §18.2 [re:uniform].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Unif Anderson2D.Probe

noncomputable section

namespace Anderson2D.Inner

section Node

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A node in the guard with a draw below the truncation level is followed by an alive node. -/
theorem first_step (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {j : ℕ}
    (h : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j))
    (hd : ∀ y, |drawAt ω (r.k₀ + j) y| ≤ r.x) : (r.st ω (j + 1)).1 = true := by
  unfold Run.st at h ⊢
  rw [Spatial.empiricalStep_move _ _ _ _ _ _ ω j h hd]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An alive node has alive earlier nodes. -/
theorem first_alive_mono (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) {i j : ℕ}
    (hij : i ≤ j) (h : (r.st ω j).1 = true) : (r.st ω i).1 = true := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact h
  · unfold Run.st at h ⊢
    exact (Spatial.empiricalStep_alive _ _ _ _ _ _ ω j h i hlt).1.1

/-- If the end nodes of the legs before `p` are alive and in the guard, with draws below the
truncation level, and node `j` of leg `p` is alive, the legs are alive up to `ret p + j`. -/
theorem first_aliveTo (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs)
    {p j : ℕ} (hprev : ∀ p' < p, ((R.leg p').st ω (R.ret (p' + 1) - R.ret p')).1 = true ∧
      ((R.leg p').st ω (R.ret (p' + 1) - R.ret p')).2 ∈
        (R.leg p').guard ω (R.ret p' + (R.ret (p' + 1) - R.ret p')))
    (hdr : ∀ p' < p, ∀ y, |drawAt ω (R.ret (p' + 1)) y| ≤ (R.leg 0).x)
    (hj : ((R.leg p).st ω j).1 = true) : R.AliveTo ω p (R.ret p + j) := by
  intro i' hi' j' h1 h2
  have hlen : R.ret i' < R.ret (i' + 1) := hR.1 (Nat.lt_succ_self _)
  split_ifs at h2 with hlt
  · obtain ⟨a, b⟩ := hprev i' hlt
    have hk := hR.2.1 i'
    refine first_alive_mono (R.leg i') ω (j := R.ret (i' + 1) - R.ret i' + 1) (by omega)
      (first_step (R.leg i') ω ⟨a, by rw [hk]; exact b⟩ fun y => ?_)
    rw [hk, show R.ret i' + (R.ret (i' + 1) - R.ret i') = R.ret (i' + 1) by omega,
      (hR.2.2.1 i').2.2.2.2]
    exact hdr i' hlt y
  · obtain rfl : i' = p := by omega
    exact first_alive_mono (R.leg i') ω
      (by have := h2.trans (min_le_right _ _); omega) hj

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- If the legs are alive up to the node `ret 0 + k` of leg `p ≤ J`, the joint stop is at least
`k`. -/
theorem first_le_uStop (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (ω : GridSpace (Site l) n Ωs) {p k : ℕ} (hp : p ≤ R.J) (hk : R.ret 0 + k ≤ R.ret (p + 1))
    (hkn : R.ret 0 + k ≤ n) (h : R.AliveTo ω p (R.ret 0 + k)) : k ≤ R.uStop ω := by
  by_contra hc
  have hu : R.uStop ω ≤ k - 1 := by omega
  have hpJ : R.ret (p + 1) ≤ R.ret (R.J + 1) := hret.monotone (by omega)
  unfold LegRun.uStop at hu
  rw [firstBad_le_iff] at hu
  rcases hu with hu | ⟨i, hi, -, hb⟩
  · omega
  · obtain ⟨-, h2, h3⟩ := first_legIdx_spec R hret (k := R.ret 0 + i) (by omega) (by omega)
    have hqp : R.legIdx (R.ret 0 + i) ≤ p := by
      by_contra hlt
      have := hret.monotone (show p + 1 ≤ R.legIdx (R.ret 0 + i) by omega)
      omega
    refine hb fun i' hi' j' h4 h5 => h i' (hi'.trans hqp) j' h4 (h5.trans ?_)
    generalize R.legIdx (R.ret 0 + i) = q at h2 h3 hqp hi'
    split_ifs with c1 c2 c2
    · exact le_rfl
    · omega
    · exact (min_le_left _ _).trans (by omega)
    · exact min_le_min_left _ (by omega)

/-- The stop `τ°` of the comparison passes every node `k ≤ ret J − ret 0` reached before the joint
stop, with no forbidden return before `k` and the band (9.2), (6.1) at every earlier node. -/
theorem first_le_tauCirc (R : LegRun l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hR : R.OK) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (h0n : R.ret 0 ≤ n)
    (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) (m : ℂ) (ρ₁ η : ℝ) (ω : GridSpace (Site l) n Ωs)
    {k : ℕ} (hk : k ≤ R.uStop ω) (hkJ : R.ret 0 + k ≤ min (R.ret R.J) n)
    (hBd : ∀ i, 1 ≤ i → R.ret i < R.ret 0 + k → ω ∉ Bd i)
    (hband : ∀ j < k, uniform_band R m ρ₁ η j ω) : k ≤ uniform_tauCirc R Bd m ρ₁ η ω := by
  have hret : StrictMono R.ret := hR.1
  have hJJ : R.ret R.J < R.ret (R.J + 1) := hret (Nat.lt_succ_self _)
  have hkJ' := hkJ.trans (min_le_left _ _)
  have hkn := hkJ.trans (min_le_right _ _)
  have hflat : R.uStop ω ≤ uniform_tauFlat R ω := (leg_tauFlat_feeds R gp aH Ng N0 AF D hR hH h0n
    (fun ω => firstBad (fun j ω => ¬ R.ActAt ω j) (min (R.ret (R.J + 1)) n - R.ret 0) ω)
    R.uStop (uniform_tauFlat R) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2.2.2.2.2 ω
  obtain ⟨hσ0, hσ1⟩ := (leg_tauCirc_sigma R Bd).choose_spec
  unfold uniform_tauCirc
  refine le_min (hk.trans hflat) (le_min ?_ (le_min ?_ (by omega)))
  · classical
    by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i
    · have hs := Nat.find_spec hex
      have e : uniform_sigmaG R Bd ω = R.ret (Nat.find hex) - R.ret 0 :=
        hσ1 ω (Nat.find hex) hs.1 hs.2.1 hs.2.2 fun i' h1 h2 hb =>
          Nat.find_min hex h2 ⟨h1, by omega, hb⟩
      rw [e]
      by_contra hc
      exact hBd _ hs.1 (by omega) hs.2.2
    · have e : uniform_sigmaG R Bd ω = min (R.ret (R.J + 1)) n - R.ret 0 :=
        hσ0 ω fun i h1 h2 hb => hex ⟨i, h1, h2, hb⟩
      rw [e]
      omega
  · by_contra hc
    have hu : uniform_sigmaB R m ρ₁ η ω ≤ k - 1 := by omega
    unfold uniform_sigmaB at hu
    rw [firstBad_le_iff] at hu
    rcases hu with hu | ⟨i, hi, -, hb⟩
    · omega
    · exact hb (hband i (by omega))

/-- The comparisons `LegComp` at the incoming trace of a node `k ≥ 1` of a track, at every
accuracy of `W` (§9.2.4 [sc-B19-12], §6.1.3): from the node comparisons of each accuracy applied to
the track stopped at that incoming trace. -/
theorem first_nodeEnd {l : ℕ} [NeZero l]
    (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε : ℝ) (W : Finset ℝ) (hW : (1 : ℝ) ∈ W)
    (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : κm ≤ 1 / 2 ∧ 2 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ)
    (k : ℕ) (hcons : T.Consistent) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hs1 : ∀ j < k, T.s (j + 1) - T.s j ≤ 1)
    (hB : (trackStopAt T k).BasicHyp m κm κp mlo mhi bin Bin J0 J60 k)
    (hη0 : 0 ≤ η) (hηW : ∀ w ∈ W, η ≤ η0F w) (hMD : (trackStopAt T k).MassDrift η k)
    (hΛ0 : 0 ≤ Λ) (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w)
    (hRet : (trackStopAt T k).Returns m κm κp 1 Λ lam k) (he0 : 0 ≤ e)
    (heW : ∀ w ∈ W, e ≤ e0F w) (hCH : T.CompareHyp e k) (d : RespData l)
    (hd : Spatial.SpatialData.ofResp d = T.pre k) (hh : 0 < d.h)
    (hℓ : ellOf d = Spatial.ellAt m (T.s k)) :
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) →
      LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε Rst W := by
  have hcons' := first_stop_consistent hcons k
  have hCH' := first_stop_compare T (le_refl k) le_rfl hCH
  have hd' : Spatial.SpatialData.ofResp d = (trackStopAt T k).dat k := by
    rw [hd]
    exact (Function.update_self (f := T.dat) k (T.pre k)).symm
  intro G hG
  have hℓ0 : 0 ≤ ellOf d := by unfold ellOf; positivity
  have hGκ := first_comparable_mono G hℓ0 hκ.1 hκ.2 hG
  have hw : ∀ w ∈ W, LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w} :=
    fun w hw => hNC w hw (trackStopAt T k) m η Λ e lam k hcons' hs hs1 hB hη0 (hηW w hw)
      hMD hΛ0 (hΛW w hw) hRet he0 (heW w hw) hCH' d hd' hh hℓ G hGκ
  refine ⟨(hw 1 hW).1, fun w hwW => ?_⟩
  have h := (hw w hwW).2 w (Finset.mem_singleton_self w)
  rw [hRst w hwW]
  exact h

/-- (9.2) with error `1/4` and `Im m ≥ 1` at a state puts it in the root domain: off the domain the
field is `0`. -/
theorem first_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    {m : ℂ} {ρ₁ : ℝ} (hm : 1 ≤ m.im) (hℓ : ρ₁ * ellOf (stateData' H0 E γ p) ≤ l)
    (h : EmpErr (stateData' H0 E γ p) m ρ₁ (1 / 4)) : p ∈ rootDomain' H0 E γ := by
  by_contra hp
  have hν : (stateData' H0 E γ p).ν = 0 := by
    change rootField' H0 E γ p = 0
    unfold rootField'
    exact dite_eq_right hp
  have h1 := h 0 0 l hℓ
  have hsq : sqrW (0 : ZMod l) 0 l = Finset.univ := by
    unfold sqrW
    exact Finset.filter_true_of_mem fun a _ => ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    rw [show Fintype.card (Site l) = l * l by
      simp [Site, Fintype.card_prod, ZMod.card]]
    push_cast
    ring
  rw [hsq, hν] at h1
  simp only [Pi.zero_apply, zero_sub, norm_neg, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard] at h1
  rw [← mul_pow, Real.sqrt_sq (by positivity)] at h1
  have h2 : 1 ≤ ‖m‖ := hm.trans ((le_abs_self _).trans (Complex.abs_im_le_norm m))
  nlinarith

/-- The masses of a state are nonnegative. -/
theorem first_mass_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (a : Site l) : 0 ≤ (stateData' H0 E γ p).mass a := by
  change 0 ≤ remVar γ _ / (1 / γ) * _ ^ 2
  unfold remVar
  positivity

/-- The node tests of a leg at the schedule of (9.18)–(9.19), after the start: `J₀ + J₆₀` is at
most the sum of the ceilings at the start and the global norm is at most `(A∘ + A₊)²`. -/
theorem first_tests {k : ℕ} {δk δn Cinit i A0 Ap lamA lamOp s C₀ H env : ℝ}
    {d : RespData l} {G : Spatial.CellGrid l} {Hc Hp : ℕ → ℝ} (hA0 : 0 ≤ A0) (hAp : 0 ≤ Ap)
    (hlam : 0 ≤ lamA) (hs : i ≤ s) (hp0 : 0 ≤ Hp 0) (hp60 : 0 ≤ Hp 60) (hc : ∀ a, 0 ≤ d.mass a)
    (h : NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) d s i G C₀ {0, 60, 120} Hc
      (Function.update Hp 120 H) env) :
    d.J 0 + d.J 60 ≤ Hc 0 + Hp 0 + (Hc 60 + Hp 60) ∧ GlobalNorm d ((A0 + Ap) ^ 2) := by
  have hceil : ∀ {a b : ℝ}, 0 ≤ b → ceilH a b i s ≤ a + b := fun {a b} hb => by
    unfold ceilH
    have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [mul_le_mul_of_nonneg_left this hb]
  constructor
  · have h0 := h.1 0 (by simp)
    have h60 := h.1 60 (by simp)
    rw [Function.update_of_ne (by norm_num)] at h0 h60
    exact add_le_add (h0.trans (hceil hp0)) (h60.trans (hceil hp60))
  · refine continuationTheoremSteps_globalNorm_mono (fun S hS x => (h.2.1.2 S hS).1 x) ?_ hc
    change (A0 + Ap * Real.exp (-(lamA * (max s i - i)))) ^ 2 ≤ _
    have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ lamA * (max s i - i) := mul_nonneg hlam (by linarith [le_max_right s i])
      linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hAp
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- `1/h_s = 𝔪²e^s` at a state, `𝔪 = 1/γ`. -/
theorem first_inv_h (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) :
    1 / (stateData' H0 E γ p).h = (1 / γ) ^ 2 * Real.exp p.2 := by
  change 1 / (remVar γ p.2 / (1 / γ)) = _
  unfold remVar
  rw [Real.exp_neg]
  have := Real.exp_pos p.2
  field_simp

omit [NeZero l] in
/-- The volume bounds at a time `t ≤ p/100` with `log 𝔪 ≤ t`, for `l ≥ 32`: `𝔪²e^t ≤ l²/2` and
`𝔪e^t/8 ≤ (l²/4)²`. -/
theorem first_volume {γ t : ℝ} (hγ : 0 < γ) (hl : (32 : ℝ) ≤ l)
    (hlog : Real.log (1 / γ) ≤ t) (ht : t ≤ pVol l / 100) :
    (1 / γ) ^ 2 * Real.exp t ≤ (l : ℝ) ^ 2 / 2 ∧
      1 / γ * Real.exp t / 8 ≤ ((l : ℝ) ^ 2 / 4) ^ 2 := by
  have hm : 0 < 1 / γ := by positivity
  have hl0 : (0 : ℝ) < l := by linarith
  have hp : 0 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (show (1 : ℝ) ≤ (l : ℝ) ^ 2 by nlinarith)
    linarith
  have h1 : 1 / γ ≤ Real.exp t := (Real.log_le_iff_le_exp hm).1 hlog
  have he : Real.exp (pVol l) ≤ 3 * (l : ℝ) ^ 2 := by
    rw [pVol, Real.exp_add, Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (sq_nonneg _)
  have h2 : Real.exp (pVol l / 2) ≤ 2 * l := by
    have e : Real.exp (pVol l / 2) ^ 2 = Real.exp (pVol l) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e]
    nlinarith
  have h3 : (1 / γ) ^ 2 * Real.exp t ≤ Real.exp (pVol l / 2) := by
    calc (1 / γ) ^ 2 * Real.exp t ≤ Real.exp t ^ 2 * Real.exp t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h1 2) (Real.exp_pos _).le
      _ = Real.exp (3 * t) := by
          rw [← pow_succ, ← Real.exp_natCast_mul]
          norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : 1 / γ * Real.exp t ≤ Real.exp (pVol l / 2) := by
    calc 1 / γ * Real.exp t ≤ Real.exp t * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h5 : (32 : ℝ) * l ≤ (l : ℝ) ^ 2 := by nlinarith
  constructor
  · linarith
  · have h6 : (l : ℝ) ^ 2 ≤ ((l : ℝ) ^ 2 / 4) ^ 2 := by nlinarith
    linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The bounds that put an alive node in the margin guard of the guard `(1/8, c, H, K_V, c)`: the
gap `3/32`, cell masses at most `m_hi` on a `(1/2, 2)` grid with `144m_hi ≤ K_V`,
`J₀ + J₆₀ ≤ 2S` with `8S ≤ c`, the global norm `A² + e`, `e ≤ 1`, with `A + 1 ≤ H`, the field and
`1/h` at most `l²/2`. -/
theorem first_inner
    (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (G : Spatial.CellGrid l)
    {c H KV A mhi S e : ℝ} (hgp : r.gp = ⟨1 / 8, c, H, KV, c⟩) (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hR : RealSym (r.H0 ω)) (hdom : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ)
    (hgap : OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) (3 / 32)) (hmhi : 0 ≤ mhi)
    (hG : G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)))
    (hmass : ∀ I, G.cellMass (r.dat ω j).mass I ≤ mhi) (hKV : 144 * mhi ≤ KV)
    (hJ : (r.dat ω j).J 0 + (r.dat ω j).J 60 ≤ 2 * S) (hS : 0 ≤ S) (hSc : 8 * S ≤ c)
    (hc : 2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV / 2 * (2 * S))) ≤ c)
    (hGN : GlobalNorm (r.dat ω j) (A ^ 2 + e)) (he : e ≤ 1) (hA : 1 ≤ A) (hAH : A + 1 ≤ H)
    (hF : ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ (l : ℝ) ^ 2 / 2)
    (hh : (1 / r.γ) ^ 2 * Real.exp (r.t j) ≤ (l : ℝ) ^ 2 / 2) :
    (r.st ω j).2 ∈ innerGuard r ω (r.k₀ + j) := by
  obtain ⟨⟨hcp, -, hD0, hP⟩, hh0⟩ := uniform_state_markov hR hγ hdom
  have hcp' : ∀ a, 0 < (r.dat ω j).mass a := hcp
  have hD0' : ∀ a b, 0 ≤ (r.dat ω j).D a b := hD0
  have hP' : ∀ a, ∑ b, (r.dat ω j).P a b = 1 := fun a => by
    rw [← hP a]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hJ0 := detect_J_nonneg (r.dat ω j) hcp' 0
  have hJ60 := detect_J_nonneg (r.dat ω j) hcp' 60
  have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
    Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ _
  have hcap : MassCap (r.dat ω j) (KV / 2) := by
    have h1 := massCap_of_cells (1 / 2) 2 mhi (by norm_num) hmhi l (r.dat ω j) G hcp' hh0
      (by rw [hell]; exact i9_ell_one hγ hγ1 (chain_time_nonneg r.g _)) (by rw [hell]; exact hG)
      hmass
    exact continuationTheoremSteps_massCap_mono h1 (by linarith)
  have hinv := first_inv_h (r.H0 ω) r.E hγ ((r.st ω j).2, r.t j)
  have hh1 : 1 / (r.dat ω j).h ≤ (l : ℝ) ^ 2 / 2 := hinv.trans_le hh
  unfold innerGuard
  rw [hgp]
  refine ⟨⟨hdom, ⟨?_, ?_, ?_, ?_, hcap, ?_⟩, hF⟩, hh1⟩
  · exact continuationTheoremSteps_opNorm_mono hgap (by norm_num) (by norm_num)
  · change (r.dat ω j).J 0 ≤ c / 2
    linarith
  · intro x
    refine (hGN _ (Set.mem_insert _ _) x).trans (mul_le_mul_of_nonneg_right ?_
      (continuationTheoremSteps_wNorm_nonneg _ (fun a => (hcp' a).le) x))
    change A ^ 2 + e ≤ (H - 1 / 2) ^ 2
    nlinarith
  · refine (highClosure_I40 (r.dat ω j) (KV / 2) (2 * S) hcp' hD0' hP' hcap (by linarith)).trans ?_
    change _ ≤ c / 2
    linarith
  · have := sq_nonneg (l : ℝ)
    exact hh1.trans (by linarith)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The start of a leg lies in the margin guard of `(1/8, c, H, K_V, c)`: the node-0 premises
`LegStart`, the root domain, the gap `3/32` and cell masses at most `m_hi`, with the rows of the
guard constants and `log 𝔪 ≤ i ≤ p/100`. -/
theorem first_startIn (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs)
    {c H KV mhi i δk δn Cinit A0 Ap lamA lamOp C₀ H120p Cin env ic ie κm κp : ℝ} {k : ℕ}
    {Hc Hp : ℕ → ℝ} (hgp : r.gp = ⟨1 / 8, c, H, KV, c⟩) (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hR : RealSym (r.H0 ω)) (hdom : ((r.st ω 0).2, r.t 0) ∈ rootDomain' (r.H0 ω) r.E r.γ)
    (hgap : OpNormLe (analyticQ (r.dat ω 0).G (r.dat ω 0).β) (3 / 32)) (hmhi : 0 ≤ mhi)
    (hκ : κm ≤ 1 / 2 ∧ 2 ≤ κp)
    (hmass : ∀ G : Spatial.CellGrid l, G.Comparable κm κp (Spatial.ellAt (1 / r.γ) (r.t 0)) →
      ∀ I, G.cellMass (r.dat ω 0).mass I ≤ mhi) (hKV : 144 * mhi ≤ KV)
    (hLS : LegStart (r.dat ω 0) r.γ i k δk δn Cinit A0 Ap lamA lamOp C₀ Hc Hp H120p Cin env ic ie)
    (hi : r.t 0 = i) (hA0 : 1 ≤ A0) (hAp : 0 ≤ Ap) (hlA : 0 ≤ lamA) (hp0 : 0 ≤ Hp 0)
    (hp60 : 0 ≤ Hp 60)
    (hSc : 8 * max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60)) ≤ c)
    (hc : 2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) *
      Real.sqrt (KV / 2 * (2 * max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60))))) ≤ c)
    (hAH : A0 + Ap + 1 ≤ H) (henv : env ≤ (l : ℝ) ^ 2 / 2) (hl : (32 : ℝ) ≤ l)
    (ht : i ≤ pVol l / 100) : (r.st ω 0).2 ∈ innerGuard r ω (r.k₀ + 0) := by
  obtain ⟨hLE, hlog, -⟩ := hLS
  have hℓ1 : 1 ≤ Spatial.ellAt (1 / r.γ) (r.t 0) := i9_ell_one hγ hγ1 (chain_time_nonneg r.g _)
  obtain ⟨G, hG, hGr⟩ := highImprove_grid l _ hℓ1
  obtain ⟨hNT, -⟩ := hLE G (by rw [← hi]; exact hG) hGr
  obtain ⟨hJ, hGN⟩ := first_tests (by linarith) hAp hlA le_rfl hp0 hp60
    (d := r.dat ω 0) (first_mass_nonneg (r.H0 ω) r.E hγ _) hNT
  have hS := le_max_right 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60))
  have hS1 := le_max_left 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60))
  have hv := first_volume hγ hl hlog ht
  refine first_inner r ω 0 G hgp hγ hγ1 hR hdom hgap hmhi hG
    (hmass G (first_comparable_mono G (by linarith) hκ.1 hκ.2 hG)) hKV
    (S := max 1 (Hc 0 + Hp 0 + (Hc 60 + Hp 60))) (by linarith) (by linarith) hSc hc
    (A := A0 + Ap) (e := 0) (by simpa using hGN) zero_le_one (by linarith) hAH
    (fun a => (hNT.2.2.2 a).trans henv) ?_
  rw [hi]
  exact hv.1

/-- The tracked bounds of leg `p` at its node `j`: the gap `3/32`, cell masses at most `m_hi` on
every comparable grid, and, when the node is alive and in the guard, the comparisons `LegComp` and
the field bound `env`. -/
def first_Trk (R : LegRun l n Ωs) (κm κp mlo mhi b B Cε env : ℝ) (Rst : ℝ → ℝ)
    (W : Finset ℝ) (p j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  OpNormLe (analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β) (3 / 32) ∧
    (∀ G : Spatial.CellGrid l,
      G.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
      ∀ I, G.cellMass ((R.leg p).dat ω j).mass I ≤ mhi) ∧
    (((R.leg p).st ω j).1 = true ∧ ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω ((R.leg p).k₀ + j) →
      (∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
          mlo mhi b B Cε Rst W) ∧
      ∀ a, ‖((R.leg p).dat ω j).ν a‖ + 1 / ((R.leg p).dat ω j).y a ≤ env)

/-- `‖M‖ ≤ t` for a measurable matrix is a measurable event. -/
theorem first_opNormLe_meas {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    MeasurableSet {ω | OpNormLe (M ω) t} := by
  have hC : IsClosed {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} := by
    have e : {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} =
        ⋂ x : Site l → ℂ, {N | ∑ a, ‖(N *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
      ext N
      simp [OpNormLe]
    rw [e]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2
  exact hM hC.measurableSet

/-- The tracked bounds of leg `p` at its node `j` are an event of the past at `ret p + j`. -/
theorem first_Trk_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (κm κp mlo mhi b B Cε env : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) (p j : ℕ) :
    MeasurableSet[gridPast (R.ret p + j)]
      {ω | first_Trk R κm κp mlo mhi b B Cε env Rst W p j ω} := by
  have hG := first_datG_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hν := uniform_datν_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hal := unifLegGood_aliveGuard_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hLC := first_trk_meas R hR gp aH Ng N0 AF D hH p j
    (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) κm κp mlo mhi b B Cε Rst W
  rw [hR.2.1 p] at hG hν hal
  unfold first_Trk
  rw [hR.2.1 p]
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (R.ret p + j)
  have := first_cellGrid_countable (l := l)
  have hc : Measurable fun ω => ((R.leg p).dat ω j).mass :=
    uniform_mass_meas (1 / (R.leg p).γ) (remVar (R.leg p).γ ((R.leg p).t j))
      (G := fun ω => ((R.leg p).dat ω j).G) hν
  have hνa : ∀ a, Measurable fun ω => ((R.leg p).dat ω j).ν a := fun a =>
    (measurable_pi_apply a).comp hν
  have hQ : Measurable fun ω => analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun z => ?_
    have h1 : Measurable fun ω => ((R.leg p).dat ω j).G x z := hG.eval_matrix
    exact (h1.pow_const 2).const_mul (((remVar (R.leg p).γ ((R.leg p).t j) : ℝ)) : ℂ)
  rw [Set.ofPred_and, Set.ofPred_and]
  refine (first_opNormLe_meas hQ _).inter (MeasurableSet.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun G => first_imp_meas fun _ => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun I =>
      measurableSet_le (first_cellMass_meas G hc I) measurable_const
  · have hF : MeasurableSet {ω | ∀ a, ‖((R.leg p).dat ω j).ν a‖ + 1 / ((R.leg p).dat ω j).y a ≤
        env} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun a => measurableSet_le ?_ measurable_const
      exact (hνa a).norm.add (measurable_const.div (Complex.measurable_im.comp (hνa a)))
    have e := hal.compl.union (hLC.inter hF)
    refine (congrArg MeasurableSet ?_).mp e
    ext ω
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto

/-- The bounds of leg `p < J` at its node `j ≤ ret (p + 1) − ret p` when the legs are alive up to
it: (9.2) with error `1/4`, the gap `3/32` from the gap line with `q_in ≤ 1/32`, `q = 1/8` and error
terms at most `1/48`, and the cell masses on every comparable grid. -/
theorem first_nodeBounds (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs)
    (p j : ℕ) (hp : p < R.J) (hj : j ≤ R.ret (p + 1) - R.ret p)
    (hal : R.AliveTo ω p (R.ret p + j)) (m : ℂ) (ρ₁ κm κp Cm qin q a c Cj : ℝ) (rk : ℕ → ℕ)
    (rate : ℕ → ℝ) (Gj : ℕ → Set (GridSpace (Site l) n Ωs)) (hγ : 0 < (R.leg 0).γ)
    (hGj : ∀ i' < p, ω ∈ Gj i') (hrate : rate p ≤ 1 / 4)
    (hMR : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
      R.AliveTo ω i j ∧ ¬ EmpErr (R.datAt ω i j) m ρ₁ (rate i))
    (hGL : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
      R.AliveTo ω i j ∧
      ¬ OpNormLe (R.legQ ω i j)
        (Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0))) * qin +
          (1 - Real.exp (-(gridTime (R.leg 0).g j - gridTime (R.leg 0).g (R.ret 0)))) *
            (q ^ 2 + a) + c + Cj * (∑ i' ∈ Finset.range i, (rk i' : ℝ)) * (R.leg 0).γ))
    (hqin0 : 0 ≤ qin) (hqin : qin ≤ 1 / 32) (hq : q = 1 / 8) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 48)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 48) (hCj : 0 ≤ Cj)
    (hd : Cj * (∑ i' ∈ Finset.range R.J, (rk i' : ℝ)) * (R.leg 0).γ ≤ 1 / 48)
    (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp) (hρ₁ : 0 < ρ₁ ∧ ρ₁ ≤ κm)
    (hργ : 1 ≤ ρ₁ * (1 / (R.leg 0).γ)) (hm : 1 ≤ m.im) (hmC : ‖m‖ ≤ Cm)
    (hℓl : Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) ≤ l) :
    EmpErr ((R.leg p).dat ω j) m ρ₁ (1 / 4) ∧
      OpNormLe (analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β) (3 / 32) ∧
      ∀ G : Spatial.CellGrid l,
        G.Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        ∀ I, G.cellMass ((R.leg p).dat ω j).mass I ≤ (Cm + 1 / 4) ^ 2 * (κp + 1) ^ 2 := by
  have hret : StrictMono R.ret := hR.1
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hdat : R.datAt ω p (R.ret p + j) = (R.leg p).dat ω j := by
    unfold LegRun.datAt
    rw [Nat.add_sub_cancel_left]
  have hE : EmpErr ((R.leg p).dat ω j) m ρ₁ (1 / 4) := by
    by_contra hE
    refine hMR ⟨p, hp.le, R.ret p + j, by omega, by omega, hGj, hal, fun h => hE ?_⟩
    rw [hdat] at h
    exact i9_empErr_mono h hrate
  refine ⟨hE, ?_, fun G hG I => ?_⟩
  · set e := Real.exp (-(gridTime (R.leg 0).g (R.ret p + j) - gridTime (R.leg 0).g (R.ret 0)))
      with he
    have hΔ : 0 ≤ gridTime (R.leg 0).g (R.ret p + j) - gridTime (R.leg 0).g (R.ret 0) :=
      sub_nonneg.2 (chain_time_mono _ ((hret.monotone (Nat.zero_le p)).trans
        (Nat.le_add_right _ _)))
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hs : (∑ i' ∈ Finset.range p, (rk i' : ℝ)) ≤ ∑ i' ∈ Finset.range R.J, (rk i' : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hp.le)
        fun _ _ _ => Nat.cast_nonneg _
    have hs0 : 0 ≤ ∑ i' ∈ Finset.range p, (rk i' : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hd' : Cj * (∑ i' ∈ Finset.range p, (rk i' : ℝ)) * (R.leg 0).γ ≤ 1 / 48 := by
      refine le_trans ?_ hd
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hCj) hγ.le
    have hd0 : 0 ≤ Cj * (∑ i' ∈ Finset.range p, (rk i' : ℝ)) * (R.leg 0).γ := by positivity
    have h1 : e * qin ≤ e * (1 / 32) := mul_le_mul_of_nonneg_left hqin he0.le
    have h2 : (1 - e) * (q ^ 2 + a) ≤ (1 - e) * (1 / 32 + a) :=
      mul_le_mul_of_nonneg_left (by rw [hq]; linarith) (by linarith)
    have h3 : (1 - e) * a ≤ a := by nlinarith
    have h4 : 0 ≤ (1 - e) * (q ^ 2 + a) := mul_nonneg (by linarith) (by positivity)
    have h5 : 0 ≤ e * qin := mul_nonneg he0.le hqin0
    by_contra hcon
    refine hGL ⟨p, hp.le, R.ret p + j, by omega, by omega, hGj, hal, fun h => hcon ?_⟩
    have h6 := first_opNormLe_mono (by linarith) (show _ ≤ (3 / 32 : ℝ) by nlinarith) h
    unfold LegRun.legQ at h6
    rwa [hdat] at h6
  · have hℓ : ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
      rw [← hdat, uniform_ellOf_datAt R hR hγ (Nat.le_add_right _ _), first_leg_t R hR]
    have hγp : 0 < (R.leg p).γ := by rw [(hR.2.2.1 p).2.1]; exact hγ
    have ht0 : 0 ≤ (R.leg p).t j := chain_time_nonneg _ _
    have hm1 : 1 / (R.leg 0).γ ≤ Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
      unfold Spatial.ellAt
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
    rw [← hℓ] at hG hm1 hℓl
    exact (uniform_cellMass_bounds ((R.leg p).dat ω j) m ρ₁ (1 / 4) 1 Cm κm κp G
      (first_dat_h (R.leg p) hγp ω j) hρ₁.1 hρ₁.2 (by linarith [hκ.2.1, hκ.2.2])
      (by linarith [hκ.2.1, hρ₁.2]) (hργ.trans (mul_le_mul_of_nonneg_left hm1 hρ₁.1.le)) hℓl hG hE
      (by norm_num) hm (by norm_num) hmC I).2

/-- The comparisons `LegComp` of leg `p < J` at a node `j ≥ 1` with `ret p + j = ret 0 + k₁`, at
every accuracy of `W` and on every grid `(1/2, 2)`-comparable at the node scale: the node
comparisons of §6.1.3 on the track of the legs stopped at the incoming trace of `k₁`. -/
theorem first_trkEnd
    (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε η₀ Λ e₀ : ℝ) (W : Finset ℝ)
    (hW : (1 : ℝ) ∈ W) (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : 0 < κm ∧ κm ≤ 1 / 4 ∧ 4 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (hη₀ : 0 ≤ η₀) (hηW : ∀ w ∈ W, η₀ ≤ η0F w) (hΛ0 : 0 ≤ Λ)
    (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w) (he₀ : 0 ≤ e₀) (heW : ∀ w ∈ W, e₀ ≤ e0F w)
    (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ) (Gr : ℕ → Spatial.CellGrid l)
    (lam : ℕ → ℝ) (ω : GridSpace (Site l) n Ωs) (p : ℕ)
    (hp : p < R.J) (k₁ : ℕ) (hk₁ : R.ret 0 + k₁ ≤ R.ret (p + 1)) (hkn : R.ret 0 + k₁ ≤ n)
    (hcons : (R.legTrack Gr ω).Consistent)
    (hsn : ∀ j, R.ret 0 + j < n → (R.legTrack Gr ω).s j < (R.legTrack Gr ω).s (j + 1) ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ 1)
    (hB : (trackStopAt (R.legTrack Gr ω) k₁).BasicHyp
      (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60 k₁)
    (hMD : (trackStopAt (R.legTrack Gr ω) k₁).MassDrift η₀ k₁)
    (hRet : (trackStopAt (R.legTrack Gr ω) k₁).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k₁)
    (hCH : (R.legTrack Gr ω).CompareHyp e₀ k₁) (j : ℕ) (hj : 1 ≤ j)
    (hjk : R.ret p + j = R.ret 0 + k₁) :
    ∀ G : Spatial.CellGrid l,
      G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
      LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
        mlo' mhi' b' B' Cε Rst W := by
  have hret : StrictMono R.ret := hR.1
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hidx : R.legIdx (R.ret 0 + k₁ - 1) = p :=
    first_legIdx_eq R hret hp.le (by omega) (by omega)
  have hdat : (R.leg p).dat ω j = R.datAt ω p (R.ret p + j) := by
    unfold LegRun.datAt
    rw [Nat.add_sub_cancel_left]
  have hd : Spatial.SpatialData.ofResp ((R.leg p).dat ω j) = (R.legTrack Gr ω).pre k₁ := by
    change _ = Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + k₁ - 1)) (R.ret 0 + k₁))
    rw [hidx, ← hjk, hdat]
  have hγp : 0 < (R.leg p).γ := by rw [(hR.2.2.1 p).2.1]; exact hγ
  have hh : 0 < ((R.leg p).dat ω j).h := first_dat_h (R.leg p) hγp ω j
  have hℓt : ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
    rw [hdat, uniform_ellOf_datAt R hR hγ (Nat.le_add_right _ _), first_leg_t R hR]
  have hℓ : ellOf ((R.leg p).dat ω j) =
      Spatial.ellAt (1 / (R.leg 0).γ) ((R.legTrack Gr ω).s k₁) := by
    rw [hℓt, first_leg_t R hR]
    change _ = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret 0 + k₁))
    rw [hjk]
  rw [← hℓt]
  exact first_nodeEnd κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε W hW RsF e0F η0F Λ0F
    Rst ⟨by linarith [hκ.2.1], by linarith [hκ.2.2]⟩ hNC hRst (R.legTrack Gr ω)
    (1 / (R.leg 0).γ) η₀ Λ e₀ lam k₁ hcons (fun j' hj' => (hsn j' (by omega)).1)
    (fun j' hj' => (hsn j' (by omega)).2) hB hη₀ hηW hMD hΛ0 hΛW hRet he₀ heW hCH _ hd hh hℓ

/-- The envelope row: with `0 ≤ i_e ≤ p/100`, `0 ≤ v ≤ p/100`, `pγ ≤ 1` and
`p ≥ 10⁴(C_X + 1)²`, the envelope `i_e + C_X(√(1 + v) + v√γ)`, `C_X(1 + log(2 + v))` of a leg
gives `|ν| + 1/y ≤ L²/4`. -/
theorem first_envRow {d : RespData l} {ie CX v γ : ℝ} (hCX : 0 ≤ CX)
    (hl : (2 : ℝ) ≤ l) (hie : ie ≤ pVol l / 100) (hv0 : 0 ≤ v) (hv : v ≤ pVol l / 100)
    (hpγ : pVol l * γ ≤ 1) (hp : 10 ^ 4 * (CX + 1) ^ 2 ≤ pVol l)
    (h : EnvLe d (ie + CX * (Real.sqrt (1 + v) + v * Real.sqrt γ))
      (CX * (1 + Real.log (2 + v)))) (a : Site l) :
    ‖d.ν a‖ + 1 / d.y a ≤ (l : ℝ) ^ 2 / 4 := by
  set P := pVol l with hP
  have hP4 : 10 ^ 4 ≤ P := by nlinarith
  have hs : 100 * (CX + 1) ≤ Real.sqrt P := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hs0 : 0 ≤ Real.sqrt P := Real.sqrt_nonneg _
  have hsP : Real.sqrt P ^ 2 = P := Real.sq_sqrt (by linarith)
  have h1 : Real.sqrt (1 + v) ≤ Real.sqrt P := Real.sqrt_le_sqrt (by linarith)
  have h2 : v * Real.sqrt γ ≤ Real.sqrt P := by
    have h3 : Real.sqrt P * Real.sqrt γ ≤ 1 := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_one.2 hpγ
    have h4 : v ≤ Real.sqrt P * Real.sqrt P := by nlinarith
    calc v * Real.sqrt γ ≤ Real.sqrt P * Real.sqrt P * Real.sqrt γ :=
          mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = Real.sqrt P * (Real.sqrt P * Real.sqrt γ) := by ring
      _ ≤ Real.sqrt P * 1 := mul_le_mul_of_nonneg_left h3 hs0
      _ = Real.sqrt P := mul_one _
  have h5 : Real.log (2 + v) ≤ 2 * Real.sqrt P := by
    have h6 : 2 + v ≤ P := by linarith
    have h7 : Real.log P = 2 * Real.log (Real.sqrt P) := by
      rw [Real.log_sqrt (by linarith)]
      ring
    have h8 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt P by nlinarith)
    have h9 := Real.log_le_log (by linarith) h6
    linarith
  have h6 : 0 ≤ Real.log (2 + v) := Real.log_nonneg (by linarith)
  set t := ie + CX * (Real.sqrt (1 + v) + v * Real.sqrt γ) with ht
  set c := CX * (1 + Real.log (2 + v)) with hc
  have hc0 : 0 ≤ c := mul_nonneg hCX (by linarith)
  have hsum : t + c ≤ P / 2 := by
    have h7 : CX * (Real.sqrt (1 + v) + v * Real.sqrt γ) + c ≤ CX * (1 + 4 * Real.sqrt P) := by
      rw [hc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hCX
    have h8 : CX * Real.sqrt P ≤ P / 100 := by nlinarith
    have h9 : CX ≤ P / 100 := by nlinarith
    rw [ht]
    nlinarith
  obtain ⟨h7, h8⟩ := h a
  have h9 : 1 / d.y a ≤ Real.exp (t + c) :=
    (le_max_right _ _).trans (h7.trans (Real.exp_le_exp.2 (by linarith)))
  have h10 : ‖d.ν a‖ ≤ Real.exp (t + c) := (le_max_left _ _).trans h8
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have h11 : 8 * Real.exp (t + c) ≤ (l : ℝ) ^ 2 := by
    have e8 : (8 : ℝ) = Real.exp (3 * Real.log 2) := by
      rw [show (3 : ℝ) * Real.log 2 = ((3 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_natCast_mul,
        Real.exp_log two_pos]
      norm_num
    rw [e8, ← Real.exp_add, ← Real.exp_log hl0]
    apply Real.exp_le_exp.2
    have h12 : P = 1 + Real.log ((l : ℝ) ^ 2) := rfl
    have := Real.log_two_lt_d9
    linarith
  linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The comparisons `LegComp` are monotone in the upper bound of the cell masses. -/
theorem first_legComp_mono {d : RespData l} {ℓ : ℝ} {G : Spatial.CellGrid l}
    {κm κp mlo mhi mhi' b B Cε : ℝ} {Rst : ℝ → ℝ} {W : Finset ℝ} (h : mhi ≤ mhi')
    (hC : LegComp d ℓ G κm κp mlo mhi b B Cε Rst W) :
    LegComp d ℓ G κm κp mlo mhi' b B Cε Rst W :=
  ⟨fun G' hG' => ⟨fun I => ⟨((hC.1 G' hG').1 I).1, ((hC.1 G' hG').1 I).2.trans h⟩,
    (hC.1 G' hG').2⟩, hC.2⟩

end Node

end Anderson2D.Inner
