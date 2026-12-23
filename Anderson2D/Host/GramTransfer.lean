module

public import Anderson2D.Host.Patch
public import Anderson2D.Host.Compare
public import Anderson2D.PathWarm.PathGram
public import Anderson2D.Return.SourceSpace
public import Anderson2D.Stage.AsmStmts

/-!
# Transfer of a Gram bound to the host

The Gram comparison between a primary square and the host, §24.5 [rg:sources].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-! ### The torus distance -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private lemma gramTransfer_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- The triangle inequality for the cyclic distance. -/
private lemma gramTransfer_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [gramTransfer_cyclicDist_eq, gramTransfer_cyclicDist_eq, gramTransfer_cyclicDist_eq]
  have h := ZMod.natAbs_min_of_le_div_two l ((a - b) + ((b - c).valMinAbs : ZMod l)).valMinAbs
    ((a - b).valMinAbs + (b - c).valMinAbs)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

omit [NeZero l] in
/-- The torus distance of a site to itself vanishes. -/
private lemma gramTransfer_torusDist_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The torus distance is symmetric. -/
private lemma gramTransfer_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  have h : ∀ a b : ZMod l, cyclicDist a b = cyclicDist b a := fun a b => by
    rw [gramTransfer_cyclicDist_eq, gramTransfer_cyclicDist_eq, ← neg_sub,
      ZMod.natAbs_valMinAbs_neg]
  rw [torusDist, torusDist, h x.1, h x.2]

/-- The triangle inequality for the torus distance. -/
private lemma gramTransfer_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := gramTransfer_cyclicDist_triangle x.1 y.1 z.1
  have h2 := gramTransfer_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-! ### The form bound and the two error terms -/

/-- A quadratic form in `q` variables with all entries at most `δ` is at most `δ q ‖v‖²`. -/
private lemma gramTransfer_form {q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {D : Fin q → Fin q → ℝ}
    (hD : ∀ i j, |D i j| ≤ δ) (v : Fin q → ℝ) :
    |∑ i, ∑ j, v i * D i j * v j| ≤ (q : ℝ) * δ * ∑ i, v i ^ 2 := by
  have h1 : |∑ i, ∑ j, v i * D i j * v j| ≤ ∑ i, ∑ j, δ * (|v i| * |v j|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, mul_right_comm, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hD i j) (by positivity)
  have h2 : ∑ i, ∑ j, δ * (|v i| * |v j|) = δ * (∑ i, |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h3 : (∑ i, |v i|) ^ 2 ≤ (q : ℝ) * ∑ i, v i ^ 2 := by
    simpa [sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun i => |v i|)
  calc |∑ i, ∑ j, v i * D i j * v j| ≤ δ * (∑ i, |v i|) ^ 2 := h1.trans_eq h2
    _ ≤ δ * ((q : ℝ) * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left h3 hδ
    _ = (q : ℝ) * δ * ∑ i, v i ^ 2 := by ring

/-- For `Z ≥ 10⁴`, `q ≤ Z` and a radius `r ≥ 0.8 Z^{40}`, `q` times the entry error
`2200 Z^{19} e^{−θr/2} + 257 Z^{17} e^{−Z^5}`, `θ = Z^{−8}`, is at most `e^{−Z^4}`. -/
private lemma gramTransfer_error {Z q r : ℝ} (hZ : 10000 ≤ Z) (hq : q ≤ Z)
    (hr : 4 / 5 * Z ^ 40 ≤ r) :
    q * (2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) +
      257 * Z ^ 17 * Real.exp (-Z ^ 5)) ≤ Real.exp (-Z ^ 4) := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ3 : (21 : ℝ) ≤ Z ^ 3 :=
    le_trans (by linarith) (le_self_pow₀ hZ1 (by norm_num : (3 : ℕ) ≠ 0))
  have h21 : Z ^ 21 ≤ Real.exp (Z ^ 4) := by
    have h1 : Z ≤ Real.exp Z := by linarith [Real.add_one_le_exp Z]
    refine (pow_le_pow_left₀ hZ0.le h1 21).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : Z ^ 4 = Z ^ 3 * Z := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZ3) hZ0.le
  have hA : 4400 * Z ^ 20 ≤ Real.exp (Z ^ 4) := by
    refine le_trans ?_ h21
    rw [pow_succ' Z 20]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hB : 514 * Z ^ 18 ≤ Real.exp (Z ^ 4) := by
    refine le_trans ?_ hA
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hZ1 (by norm_num)) (by positivity)
      (by norm_num)
  have h32 : 5 * Z ^ 4 ≤ Z ^ 32 := by
    have h : (5 : ℝ) ≤ Z ^ 28 :=
      le_trans (by linarith) (le_self_pow₀ hZ1 (by norm_num : (28 : ℕ) ≠ 0))
    calc 5 * Z ^ 4 ≤ Z ^ 28 * Z ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = Z ^ 32 := by rw [← pow_add]
  have h5 : 2 * Z ^ 4 ≤ Z ^ 5 := by
    rw [pow_succ' Z 4]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hdec : Real.exp (-(Z ^ 8)⁻¹ * r / 2) ≤ Real.exp (-(2 / 5 * Z ^ 32)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : 4 / 5 * Z ^ 32 ≤ (Z ^ 8)⁻¹ * r := by
      rw [le_inv_mul_iff₀ (by positivity)]
      calc Z ^ 8 * (4 / 5 * Z ^ 32) = 4 / 5 * Z ^ 40 := by ring
        _ ≤ r := hr
    rw [neg_mul]
    linarith
  have hT1 : 4400 * Z ^ 20 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) ≤ Real.exp (-Z ^ 4) := by
    refine (mul_le_mul hA hdec (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hT2 : 514 * Z ^ 18 * Real.exp (-Z ^ 5) ≤ Real.exp (-Z ^ 4) := by
    refine (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
  have h : Z * (2200 * Z ^ 19 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) +
      257 * Z ^ 17 * Real.exp (-Z ^ 5)) =
      (4400 * Z ^ 20 * Real.exp (-(Z ^ 8)⁻¹ * r / 2) +
        514 * Z ^ 18 * Real.exp (-Z ^ 5)) / 2 := by ring
  rw [h]
  linarith

/-! ### The comparison -/

/-- The imaginary parts of the host resolvent and of the primary resolvent agree as quadratic
forms on at most `M` sites near a tile, up to `e^{−Z^4}`, `Z = M^{100}`; the threshold `M₀`
precedes the host side `L` (§24.5 [rg:sources], from the premises and conclusion of `host_root`).
-/
theorem rg_gram_host (B₀ : ℝ) (hB₀ : 4000 < B₀) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) :
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    ∀ (L : ℕ) [NeZero L] (k : ℕ), k = Host.tileCount L (Host.tileTarget M B₀) → 4 ≤ k →
    ∀ (n : ℕ) [NeZero n], n = 6 * Host.tileLen L k →
    ∀ β : ℝ, 0 < β → β⁻¹ ≤ M ^ 100 → ∀ w : ℂ, w.im = 1 →
    ∀ (H : Matrix (Site L) (Site L) ℂ) (Hp : Fin k × Fin k → Matrix (Site n) (Site n) ℂ)
      (νp : Fin k × Fin k → Site n → ℂ) (ν : Site L → ℂ),
    RealSym H → Host.RangeLe H (M ^ 100) → Host.RowSumLe H (M ^ 100) →
    (∀ a, RealSym (Hp a) ∧ Host.RangeLe (Hp a) (M ^ 100) ∧ Host.RowSumLe (Hp a) (M ^ 100)) →
    (∀ a x z, Host.inWindow L k (a.1.val, a.2.val) x → Host.inWindow L k (a.1.val, a.2.val) z →
      Hp a (Host.primEmb L k n (a.1.val, a.2.val) x) (Host.primEmb L k n (a.1.val, a.2.val) z) =
        H x z) →
    (∀ a x, ‖νp a x - w‖ ≤ 1 / 16) → (∀ x, ‖ν x - w‖ ≤ ε) →
    (∀ (a : Fin k × Fin k) (x : Site L),
      Host.NearTile L k (a.1.val, a.2.val) (Host.tileLen L k / 3) x →
        ‖ν x - νp a (Host.primEmb L k n (a.1.val, a.2.val) x)‖ ≤ Real.exp (-(M ^ 100) ^ 5)) →
    ∀ (a : Fin k × Fin k) (q : ℕ) (p : Fin q → Site L), (q : ℝ) ≤ M →
    (∀ i, Host.NearTile L k (a.1.val, a.2.val) (Host.tileLen L k / 4) (p i)) →
    ∀ v : Fin q → ℝ,
      |∑ i, ∑ j, v i * ((Host.green H β ν (p i) (p j)).im -
        (Host.green (Hp a) β (νp a) (Host.primEmb L k n (a.1.val, a.2.val) (p i))
          (Host.primEmb L k n (a.1.val, a.2.val) (p j))).im) * v j| ≤
      Real.exp (-(M ^ 100) ^ 4) * ∑ i, v i ^ 2 := by
  obtain ⟨-, hε1⟩ := hε
  have hB : 0 < B₀ - 4000 := by linarith
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hB).eventually_ge_atTop (10 : ℝ))
  refine ⟨max M₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right M₁ 2), ?_⟩
  intro M hM L _ k hk hk4 n _ hn β hβ hβZ w hw H Hp νp ν hH hR hS hprim hag hνp hν hclose
    a q p hq hp v
  have hM2 : 2 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  have h10 := hM₁ M ((le_max_left _ _).trans hM)
  have hZ : (10000 : ℝ) ≤ M ^ 100 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hM2 100)
  have hMZ : M ≤ M ^ 100 := le_self_pow₀ (by linarith) (by norm_num)
  have hN₀ : 1 ≤ Host.tileTarget M B₀ := Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos hM0 _)
  obtain ⟨hNlo, -, hkL, -⟩ := Host.tileLen_bounds hN₀ hk hk4
  have hN : 10 * (M ^ 100) ^ 40 ≤ (Host.tileLen L k : ℝ) := by
    have h4 : M ^ (4000 : ℝ) = (M ^ 100) ^ 40 := by
      rw [← pow_mul]
      exact_mod_cast Real.rpow_natCast M 4000
    calc 10 * (M ^ 100) ^ 40 ≤ M ^ (B₀ - 4000) * M ^ (4000 : ℝ) := by
          rw [h4]
          exact mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = M ^ B₀ := by rw [← Real.rpow_add hM0, sub_add_cancel]
      _ ≤ (Host.tileTarget M B₀ : ℝ) := Nat.le_ceil _
      _ ≤ (Host.tileLen L k : ℝ) := by exact_mod_cast hNlo
  set N := Host.tileLen L k with hNdef
  set r := N / 3 - N / 4 with hrdef
  have hr : 4 / 5 * (M ^ 100) ^ 40 ≤ (r : ℝ) := by
    have h12 : N ≤ 12 * r + 11 := by omega
    have h12' : (N : ℝ) ≤ 12 * (r : ℝ) + 11 := by exact_mod_cast h12
    have h40 : (10000 : ℝ) ≤ (M ^ 100) ^ 40 :=
      hZ.trans (le_self_pow₀ (le_trans (by norm_num) hZ) (by norm_num : (40 : ℕ) ≠ 0))
    linarith
  have him : ∀ (u : ℂ) (c : ℝ), ‖u - w‖ ≤ c → c ≤ 1 / 2 → 1 / 2 ≤ u.im := by
    intro u c h hc
    have h' := (Complex.abs_im_le_norm (u - w)).trans (h.trans hc)
    rw [Complex.sub_im, hw] at h'
    have := (abs_le.1 h').1
    linarith
  set e := Host.primEmb L k n (a.1.val, a.2.val) with he
  have hC : Host.ChartPair {x | Host.inWindow L k (a.1.val, a.2.val) x} id e H (Hp a) :=
    ⟨Set.injOn_id _, Host.primEmb_injOn hk4 hkL hn _,
      fun _ _ _ => ⟨fun _ _ => rfl, fun z hz => ⟨z, hz, rfl⟩⟩,
      fun y ρ hy => Host.primEmb_ball hk4 hkL hn _ y ρ hy,
      fun y hy y' hy' => (hag a y y' hy hy').symm⟩
  have hp4 : N / 4 + 0 ≤ N := by omega
  have hmem : ∀ j, Host.inWindow L k (a.1.val, a.2.val) (p j) := fun j =>
    Host.window_depth hk4 (hp j) hp4 (p j) (by rw [gramTransfer_torusDist_self])
  have hΦ : ∀ y ∈ {x | Host.inWindow L k (a.1.val, a.2.val) x},
      ‖ν (id y) - νp a (e y)‖ ≤ 1 := by
    intro y _
    refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
    rw [norm_sub_rev w]
    exact (add_le_add (hν y) (hνp a _)).trans (by linarith)
  have hentry : ∀ i j, |(Host.green H β ν (p i) (p j)).im -
      (Host.green (Hp a) β (νp a) (e (p i)) (e (p j))).im| ≤
      2200 * (M ^ 100) ^ 19 * Real.exp (-((M ^ 100) ^ 8)⁻¹ * r / 2) +
        257 * (M ^ 100) ^ 17 * Real.exp (-(M ^ 100) ^ 5) := by
    intro i j
    have hx : ∀ y, torusDist (p i) y ≤ r → Host.inWindow L k (a.1.val, a.2.val) y :=
      fun y hy => Host.window_depth hk4 (hp i) (by omega : N / 4 + r ≤ N) y hy
    have hη : ∀ y, torusDist (p i) y ≤ r →
        ‖ν (id y) - νp a (e y)‖ ≤ Real.exp (-(M ^ 100) ^ 5) := by
      intro y hy
      refine hclose a y ?_
      obtain ⟨z, hz1, hz2, hz⟩ := hp i
      refine ⟨z, hz1, hz2, (gramTransfer_torusDist_triangle y (p i) z).trans ?_⟩
      rw [gramTransfer_torusDist_comm y]
      omega
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    exact Host.green_compare hH (hprim a).1 (le_trans (by norm_num) hZ) hR hS (hprim a).2.1
      (hprim a).2.2 hβ hβZ (fun x => him _ _ (hν x) hε1)
      (fun x => him _ _ (hνp a x) (by norm_num)) hC hx hη hΦ (hmem j)
  refine (gramTransfer_form (by positivity) hentry v).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact gramTransfer_error hZ (hq.trans hMZ) hr

end Anderson2D.Regrade
