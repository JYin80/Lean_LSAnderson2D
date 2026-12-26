module

public import Anderson2D.Boundary.Elementary
public import AndersonEdge.Readings.Entry
public import AndersonEdge.Readings.Literal

/-!
# The square of §50 and its entry tests

The patch of radius `75 √r` in the two regimes, with its layers, and the tests (49.5) [eq:P69] in
the form used in §§48, 50: with powers of `r` for the fine test, with constants for adjacent sites;
§§49.4, 49.5 [sub:readings-4], [sub:readings-5]. In §§48–50 `r = k = u`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge.Readings

open Packet Pins Anderson2D.Boundary

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The scaled distance from the marked site. -/
def Patch.radOf (p : Patch N κ) (x : Site N) : ℝ := sdist p.h x 0

open Classical in
/-- The cells inside the square of radius `R`. -/
def Patch.cellsIn (p : Patch N κ) (R : ℝ) : Finset κ :=
  Finset.univ.filter fun l => ∀ x ∈ p.cell l, p.radOf x ≤ R

open Classical in
/-- The cells between the radii `R₁` and `R`. -/
def Patch.cellsRing (p : Patch N κ) (R₁ R : ℝ) : Finset κ :=
  Finset.univ.filter fun l => ∀ x ∈ p.cell l, R₁ ≤ p.radOf x ∧ p.radOf x ≤ R

/-- Two cells with neighbouring sites. -/
def Patch.AdjCell (p : Patch N κ) (l m : κ) : Prop :=
  ∃ x ∈ p.cell l, ∃ y ∈ p.cell m, hopping N x y ≠ 0

/-- The literal regime: every cell is one site, with the unit reading there, and the centre is a
site of the patch. -/
structure Patch.IsLiteral (p : Patch N κ) : Prop where
  /-- The scale of the cells is the mesh. -/
  scale : p.ρ = p.h
  /-- The cells and readings. -/
  site : ∃ y : κ → Site N, (∀ l, p.cell l = {y l}) ∧
    (∀ l x, p.e l x = if x = y l then (p.h ^ 2)⁻¹ else 0) ∧ ∃ l, y l = 0 ∧ p.o = p.e l

/-- A patch of radius `75 √r` about the marked site `0`, with at most `r^{Cn}` cells, in the fine
regime (cells of scale `r^{-20}`) or in the literal regime (`h ≥ r^{-Cn}`), and with the form guard
of (49.1) [eq:P65] at `m₀ = √(k/r)`. The size `k` of the volume satisfies `r ≤ k ≤ r^{20/19}`. -/
structure IsSquare (C Cg Cn r k : ℝ) (p : Patch N κ) : Prop where
  /-- The cells and readings. -/
  patch : IsPatch C r⁻¹ p
  /-- The form guard. -/
  guard : GuardOK Cg (Real.sqrt (k / r)) p.h (p.regionOf Finset.univ) p.V
  /-- The two sizes. -/
  range : 1 ≤ r ∧ r ≤ k ∧ k ≤ r ^ (20 / 19 : ℝ)
  /-- The number of cells. -/
  card : (Fintype.card κ : ℝ) ≤ r ^ Cn
  /-- The mesh is not smaller than an exponential. -/
  mesh : Real.exp (-(Cn * k)) ≤ p.h
  /-- The patch contains the square of radius `75 √r`. -/
  lower : ∀ x, p.radOf x ≤ 75 * Real.sqrt r → x ∈ p.regionOf Finset.univ
  /-- It is contained in the square of radius `76 √r`. -/
  upper : ∀ x ∈ p.regionOf Finset.univ, p.radOf x ≤ 76 * Real.sqrt r
  /-- The torus is larger. -/
  room : 400 * Real.sqrt r ≤ p.h * N
  /-- The central reading is in the cell of the marked site. -/
  centre : ∃ l, 0 ∈ p.cell l ∧ IsReading p.h p.ρ C r⁻¹ (p.cell l) p.o
  /-- The two regimes. -/
  regime : (p.ρ = r ^ (-20 : ℝ) ∧ p.h ≤ r ^ (-21 : ℝ)) ∨
    (p.IsLiteral ∧ r ^ (-Cn) ≤ p.h ∧ k ≤ C * r)

/-! ### Distances on the torus -/

section Torus

variable {N : ℕ} [NeZero N]

private lemma square_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma square_dist (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, square_cyc, square_cyc]

private lemma square_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  simp [sdist, square_dist]

omit [NeZero N] in
private lemma square_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

private lemma square_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [square_dist]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma square_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
    {x y : Site N} (hx : x ∈ Q) (hy : y ∈ Q) : sdist h x y ≤ C * ρ := by
  obtain ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩ := hQ
  have key : ∀ (c : ZMod N) (i j m : ℕ), i < m → j < m →
      cyclicDist (c + (i : ZMod N)) (c + (j : ZMod N)) ≤ m := by
    intro c i j m hi hj
    rw [cyclicDist, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rcases le_total i j with hij | hij
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← Nat.cast_sub hij, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 := key a.1 _ _ _ i1 j1
  have h2 := key a.2 _ _ _ i2 j2
  rw [sdist, torusDist]
  rcases max_cases (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)))
    (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N))) with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) hh.le).trans u1
  · rw [e]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) hh.le).trans u2

omit [NeZero N] in
private lemma square_box_ne {h b C : ℝ} {Q : Finset (Site N)} (hQ : IsBox h b C Q) :
    Q.Nonempty := by
  obtain ⟨a, m₁, m₂, rfl, h1, h2, -⟩ := hQ
  exact Finset.Nonempty.image ⟨(0, 0), by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨h1, h2⟩⟩ _

end Torus

/-! ### Larger constants and smaller sets -/

section Mono

variable {N : ℕ} {κ : Type*}

private lemma square_box_mono {h b C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hb : 0 ≤ b)
    {Q : Finset (Site N)} (hQ : IsBox h b C Q) : IsBox h b C' Q := by
  obtain ⟨a, m₁, m₂, e, h1, h2, h3, h4, l1, u1, l2, u2⟩ := hQ
  have a1 : b / C' ≤ b / C := div_le_div_of_nonneg_left hb hC hCC
  have a2 : C * b ≤ C' * b := mul_le_mul_of_nonneg_right hCC hb
  exact ⟨a, m₁, m₂, e, h1, h2, h3, h4, a1.trans l1, u1.trans a2, a1.trans l2, u2.trans a2⟩

private lemma square_read_mono [NeZero N] {h ρ C C' η : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (hρ : 0 < ρ) {Q : Finset (Site N)} {e : Site N → ℝ}
    (he : IsReading h ρ C η Q e) : IsReading h ρ C' η Q e where
  supp := by
    obtain ⟨T, hT, hb, hz⟩ := he.supp
    exact ⟨T, hT, square_box_mono hC hCC hρ.le hb, hz⟩
  mass := he.mass.trans (by gcongr)
  total := he.total
  margin x hx y hy := (div_le_div_of_nonneg_left hρ.le hC hCC).trans (he.margin x hx y hy)

private lemma square_geo_mono [NeZero N] {C C' η b R : ℝ}
    (hC : 0 < C) (hCC : C ≤ C') {p : Patch N κ} {Q : Finset (Site N)} {K : Finset κ}
    (hG : p.SparseGeo C η b R Q K) (hR : 2 * C' * R ≤ p.h * N) : p.SparseGeo C' η b R Q K := by
  have hp := hG.patch
  have hρ : 0 < p.ρ := hp.mesh_pos.trans_le hp.mesh_le
  obtain ⟨r1, r2, r3⟩ := hG.scales
  have hb : 0 ≤ b := hρ.le.trans r1
  obtain ⟨Q', hQ', hQQ⟩ := hG.square
  obtain ⟨t, t1, t2, t3⟩ := hG.isSparse.tile
  exact ⟨⟨hp.mesh_pos, hp.mesh_le, hp.scale_le, hp.side,
    fun l => square_box_mono hC hCC hρ.le (hp.box l), hp.disj,
    fun l => square_read_mono hC hCC hρ (hp.read l),
    hp.read_o.imp fun _ h => square_read_mono hC hCC hρ h, hp.room⟩, hG.scales,
    ⟨Q', square_box_mono hC hCC (hb.trans r2) hQ', hQQ⟩, hR,
    ⟨⟨t, fun l hl => ⟨square_box_mono hC hCC hb (t1 l hl).1, (t1 l hl).2⟩, t2,
      fun x => (t3 x).trans hCC⟩, hG.isSparse.cells⟩⟩

private lemma square_guard_mono [NeZero N] {C m₀ h : ℝ} {S S' : Set (Site N)} {V : Site N → ℝ}
    (hS : S' ⊆ S) (hg : GuardOK C m₀ h S V) : GuardOK C m₀ h S' V := by
  have key : ∀ f : Site N → ℝ, SuppIn S' f → SuppIn S f := fun f hf x hx =>
    hf x fun h' => hx (hS h')
  exact ⟨fun s h1 h2 a f hf => hg.small s h1 h2 a f fun x hx => hf x fun h' => hx ⟨hS h'.1, h'.2⟩,
    fun f hf => hg.lower f (key f hf), fun f g hf hg' => hg.upper f g (key f hf) (key g hg')⟩

private lemma square_local_mono [NeZero N] (h : ℝ) {S S' : Set (Site N)} (hS : S' ⊆ S)
    (v : Site N → ℂ) : bondOn S' v + massOn h S' v ≤ bondOn S v + massOn h S v := by
  have key : ∀ {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a : ℝ}, (P' → P) → 0 ≤ a →
      (if P' then a else 0) ≤ if P then a else 0 := fun {P P' _ _ a} hP ha => by
    by_cases h' : P'
    · rw [ite_eq_left h', ite_eq_left (hP h')]
    · rw [ite_eq_right h']
      split_ifs
      exacts [ha, le_rfl]
  refine add_le_add (Finset.sum_le_sum fun x _ => add_le_add ?_ ?_)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (sq_nonneg _))
  · exact key (fun h' => ⟨hS h'.1, hS h'.2⟩) (sq_nonneg _)
  · exact key (fun h' => ⟨hS h'.1, hS h'.2⟩) (sq_nonneg _)
  · exact key (fun h' => hS h') (sq_nonneg _)

end Mono

/-! ### The powers of `r` in (49.5) [eq:P69] -/

open Filter Topology in
/-- The error terms of (49.5) [eq:P69] for large `r`, with `L = 1 + D log r`. -/
private lemma square_large {K c₁ c K₁ Cz D θ β : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c)
    (hD : 0 < D) (hθ : 0 < θ) (hβ : θ < β) : ∃ r₀ : ℝ, ∀ r, r₀ ≤ r →
    2 ≤ r ∧ K * Cz ≤ r ^ (0.08 : ℝ) ∧ K ≤ r ^ β ∧ K₁ ≤ r ^ β ∧ K ≤ r ^ (1 / 2 : ℝ) ∧
      K₁ * (2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ)) ≤ 1 ∧ r ^ (-(7 / 1900) : ℝ) ≤ c₁ ∧
      Cz * r ^ (-2 : ℝ) * (1 + D * Real.log r) ≤ c₁ ∧
      (r⁻¹ + (2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ)) + r ^ (-(7 / 1900) : ℝ) +
        Cz * r ^ (-2 : ℝ) * (1 + D * Real.log r) + r⁻¹) * (1 + D * Real.log r) ≤ 1 / 2 ∧
      r ^ (D * K₁) * Real.exp (r ^ θ / 2) *
        Real.exp (-(c * r ^ β / Real.sqrt (1 + D * Real.log r))) ≤ 1 / 2 ∧
      2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ) ≤ Real.exp (-(2 * Real.pi * (1 + 2 * K₁))) := by
  have pw : ∀ {s : ℝ}, 0 < s → Tendsto (fun r : ℝ => r ^ (-s)) atTop (𝓝 0) := fun hs =>
    tendsto_rpow_neg_atTop hs
  have pt : ∀ {s : ℝ}, 0 < s → Tendsto (fun r : ℝ => r ^ s) atTop atTop := fun hs =>
    tendsto_rpow_atTop hs
  have lg : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun r : ℝ => r ^ (-s) * (1 + D * Real.log r)) atTop (𝓝 0) := fun {s} hs => by
    have h1 := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
    have h2 := (pw hs).add (h1.const_mul D)
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [Real.rpow_neg hr.le]
    field_simp
  have δ0 : Tendsto (fun r : ℝ => 2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ)) atTop (𝓝 0) := by
    have := ((pw (s := 0.04) (by norm_num)).const_mul 2).add
      ((pw (s := 0.08) (by norm_num)).const_mul Cz)
    simpa using this
  have S0 : Tendsto (fun r : ℝ => Cz * r ^ (-2 : ℝ) * (1 + D * Real.log r)) atTop (𝓝 0) := by
    have := (lg (s := 2) (by norm_num)).const_mul Cz
    rw [mul_zero] at this
    exact this.congr fun r => by ring
  have inv : ∀ r : ℝ, r⁻¹ = r ^ (-1 : ℝ) := fun r => (Real.rpow_neg_one r).symm
  have A0 : Tendsto (fun r : ℝ => (r⁻¹ + (2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ)) +
      r ^ (-(7 / 1900) : ℝ) + Cz * r ^ (-2 : ℝ) * (1 + D * Real.log r) + r⁻¹) *
        (1 + D * Real.log r)) atTop (𝓝 0) := by
    have h1 := lg (s := 1) one_pos
    have h2 := lg (s := 0.04) (by norm_num)
    have h3 := lg (s := 0.08) (by norm_num)
    have h4 := lg (s := 7 / 1900) (by norm_num)
    have h5 := ((((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul Cz)).add h4).add
      ((h1.mul h1).const_mul Cz)
    simp only [mul_zero, add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have e : r ^ (-2 : ℝ) = r ^ (-1 : ℝ) * r ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hr]
      norm_num
    rw [inv, e]
    ring
  have E0 : ∀ᶠ r : ℝ in atTop, r ^ (D * K₁) * Real.exp (r ^ θ / 2) *
      Real.exp (-(c * r ^ β / Real.sqrt (1 + D * Real.log r))) ≤ 1 / 2 := by
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = (β - θ) / 2 := ⟨_, rfl⟩
    have γ0 : 0 < γ := by linarith
    have q1 : ∀ᶠ r : ℝ in atTop, r ^ (-(2 * γ)) * (1 + D * Real.log r) < c ^ 2 :=
      (lg (s := 2 * γ) (by linarith)).eventually_lt_const (by positivity)
    have q2 : Tendsto (fun r : ℝ => D * K₁ * (Real.log r / r ^ θ)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop hθ).tendsto_div_nhds_zero.const_mul (D * K₁)
    filter_upwards [q1, q2.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      (pt γ0).eventually_ge_atTop 2, (pt hθ).eventually_ge_atTop (Real.log 2),
      eventually_ge_atTop 1] with r h1 h2 h3 h4 h5
    have hr : 0 < r := by linarith
    have hL : 0 < 1 + D * Real.log r := by
      have := Real.log_nonneg h5
      positivity
    have rθ : 0 < r ^ θ := Real.rpow_pos_of_pos hr _
    have s1 : Real.sqrt (1 + D * Real.log r) ≤ c * r ^ γ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e : (c * r ^ γ) ^ 2 = c ^ 2 * r ^ (2 * γ) := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ γ), ← Real.rpow_mul hr.le]
        norm_num [mul_comm]
      rw [Real.rpow_neg hr.le, inv_mul_lt_iff₀ (by positivity)] at h1
      rw [e]
      linarith
    have s2 : 2 * r ^ θ ≤ c * r ^ β / Real.sqrt (1 + D * Real.log r) := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hL)]
      have e : r ^ β = r ^ θ * r ^ γ * r ^ γ := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr, show θ + γ + γ = β by rw [hγ]; ring]
      calc 2 * r ^ θ * Real.sqrt (1 + D * Real.log r) ≤ 2 * r ^ θ * (c * r ^ γ) := by gcongr
        _ ≤ r ^ γ * r ^ θ * (c * r ^ γ) := by gcongr
        _ = c * r ^ β := by rw [e]; ring
    have s3 : D * K₁ * Real.log r ≤ r ^ θ / 2 := by
      have := mul_le_mul_of_nonneg_right h2.le rθ.le
      rw [mul_assoc, div_mul_cancel₀ _ rθ.ne'] at this
      linarith
    rw [Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add]
    calc _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hβ0 : 0 < β := hθ.trans hβ
  have B0 : Tendsto (fun r : ℝ => K₁ * (2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ))) atTop
      (𝓝 0) := by simpa using δ0.const_mul K₁
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 2,
    (pt (s := 0.08) (by norm_num)).eventually_ge_atTop (K * Cz),
    (pt hβ0).eventually_ge_atTop K, (pt hβ0).eventually_ge_atTop K₁,
    (pt (s := 1 / 2) (by norm_num)).eventually_ge_atTop K, B0.eventually_le_const one_pos,
    (pw (s := 7 / 1900) (by norm_num)).eventually_le_const hc₁, S0.eventually_le_const hc₁,
    A0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num), E0,
    δ0.eventually_le_const (Real.exp_pos _)] with r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ### The four neighbours -/

section Hopping

variable {N : ℕ} [NeZero N]

private lemma square_hop_symm (x y : Site N) : hopping N x y = hopping N y x := by
  have a : ∀ d : Site N, (y = x + d) = (x = y - d) := fun d => by
    rw [eq_iff_iff, eq_sub_iff_add_eq, eq_comm]
  have b : ∀ d : Site N, (y = x - d) = (x = y + d) := fun d => by
    rw [eq_iff_iff, eq_sub_iff_add_eq, eq_comm]
  simp only [hopping, Matrix.of_apply, a, b]
  ring

private lemma square_hop_sum (v : Site N → ℂ) (x : Site N) : ∑ y, hopping N x y * v y =
    v (x + (1, 0)) + v (x - (1, 0)) + v (x + (0, 1)) + v (x - (0, 1)) := by
  simp only [hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma square_hop_mem {x y : Site N} (h : hopping N x y ≠ 0) :
    y ∈ ({x + (1, 0), x - (1, 0), x + (0, 1), x - (0, 1)} : Finset (Site N)) := by
  by_contra h0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
  refine h ?_
  rw [hopping, Matrix.of_apply, ite_eq_right h0.1, ite_eq_right h0.2.1, ite_eq_right h0.2.2.1,
    ite_eq_right h0.2.2.2]
  norm_num

private lemma square_hop_card (x : Site N) :
    (Finset.univ.filter fun y => hopping N x y ≠ 0).card ≤ 4 :=
  (Finset.card_le_card fun _ hy => square_hop_mem (Finset.mem_filter.1 hy).2).trans
    Finset.card_le_four

private lemma square_hop_dist {x y : Site N} (h : hopping N x y ≠ 0) : torusDist y x ≤ 1 := by
  have h1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have h3 := square_hop_mem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl | rfl <;> simpa [square_dist] using by assumption

/-- On a torus of side at least three the four neighbours are different from each other and from
the site. -/
private lemma square_hop_one (hN : 3 ≤ N) {x y : Site N} (h : hopping N x y ≠ 0) :
    hopping N x y = 1 ∧ x ≠ y := by
  have e1 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have e2 : (1 : ZMod N) ≠ -1 := fun h0 => by
    have h1 : ((2 : ℕ) : ZMod N) = 0 := by
      push_cast
      linear_combination h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd two_pos h1
    omega
  have e3 := e2.symm
  have h3 := square_hop_mem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with rfl | rfl | rfl | rfl <;>
    simp [hopping, sub_eq_add_neg, Prod.ext_iff, e1, e2, e3]

private lemma square_hop_self (hN : 3 ≤ N) (x : Site N) : hopping N x x = 0 := by
  by_contra h
  exact (square_hop_one hN h).2 rfl

private lemma square_hop_norm (hN : 3 ≤ N) (x y : Site N) : ‖hopping N x y‖ ≤ 1 := by
  by_cases h : hopping N x y = 0
  · rw [h, norm_zero]
    exact zero_le_one
  · rw [(square_hop_one hN h).1, norm_one]

end Hopping

/-! ### The pencil -/

section Pencil

open Matrix
open scoped ComplexOrder

private lemma square_arr_apply {V ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) (x y : V) :
    arrA A J z x y = A x y + ∑ m, (J x m : ℂ) * z m * J y m := by
  rw [arrA, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, colC, Matrix.map_apply, Matrix.transpose_apply]

/-- Passive coefficients preserve the height. -/
private lemma square_arr_height {V ι : Type*} [DecidableEq V] [Fintype ι]
    [DecidableEq ι] {ε : ℝ} {A : Matrix V V ℂ} (hA : HasHeight ε A) (J : Matrix V ι ℝ) {z : ι → ℂ}
    (hz : ∀ m, (z m).im ≤ 0) : HasHeight ε (arrA A J z) := by
  have hJ : (colC J)ᴴ = (colC J)ᵀ := by
    ext m x
    simp only [colC, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
  have hJ' : ((colC J)ᵀ)ᴴ = colC J := by rw [← hJ, Matrix.conjTranspose_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [arrA, Matrix.transpose_add, hA.symm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have pos : (colC J * diagonal (fun m => ((-(z m).im : ℝ) : ℂ)) * (colC J)ᴴ).PosSemidef :=
      (Matrix.PosSemidef.diagonal fun m =>
        Complex.zero_le_real.2 (neg_nonneg.2 (hz m))).mul_mul_conjTranspose_same _
    have e : (2 * Complex.I)⁻¹ • ((arrA A J z)ᴴ - arrA A J z) - (ε : ℂ) • (1 : Matrix V V ℂ) =
        ((2 * Complex.I)⁻¹ • (Aᴴ - A) - (ε : ℂ) • (1 : Matrix V V ℂ)) +
          colC J * diagonal (fun m => ((-(z m).im : ℝ) : ℂ)) * (colC J)ᴴ := by
      have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      have hd : (diagonal fun m => ((-(z m).im : ℝ) : ℂ)) =
          (2 * Complex.I)⁻¹ • (diagonal (star z) - diagonal z) := by
        rw [Matrix.diagonal_sub, ← Matrix.diagonal_smul]
        refine congrArg _ (funext fun m => ?_)
        have hz' : star (z m) - z m = -((z m).im : ℂ) * (2 * Complex.I) := by
          apply Complex.ext <;> simp
          ring
        simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
        rw [hz']
        push_cast
        linear_combination ((z m).im : ℂ) * hI
      rw [arrA, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ',
        Matrix.diagonal_conjTranspose, hJ, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, ← Matrix.mul_assoc]
      simp only [smul_sub, smul_add]
      abel
    rw [e]
    exact hA.height.add pos

/-- A reading at one site for a source at one site is an entry of the inverse. -/
private lemma square_arrE {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableEq ι] (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (z : ι → ℂ) {g : V → ℝ} {j : ι} {a b : V}
    (hg : ∀ x, g x = if x = a then 1 else 0) (hJ : ∀ x, J x j = if x = b then 1 else 0) :
    arrE A J z g j = (arrA A J z)⁻¹ a b := by
  have h1 : (fun x => (g x : ℂ)) = Pi.single a 1 := by
    ext x
    rw [hg, Pi.single_apply]
    split_ifs <;> simp
  have h2 : (fun x => (J x j : ℂ)) = Pi.single b 1 := by
    ext x
    rw [hJ, Pi.single_apply]
    split_ifs <;> simp
  rw [arrE, arrV, h1, h2, Matrix.mulVec_single_one, single_one_dotProduct, arrG, Matrix.col_apply]

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [NeZero N] [Fintype κ] in
/-- The sites and readings of the literal regime. -/
private lemma square_literal_cols {p : Patch N κ} (hh : p.h ≠ 0) (T : Finset κ) {y : κ → Site N}
    (he : ∀ l x, p.e l x = if x = y l then (p.h ^ 2)⁻¹ else 0) (x : Site N) (m : κ) :
    p.h ^ 2 * p.e m x = (if x = y m then 1 else 0) ∧
      p.colsOf T x m = if m ∈ T ∧ x = y m then 1 else 0 := by
  have h1 : p.h ^ 2 * p.e m x = if x = y m then 1 else 0 := by
    rw [he]
    split_ifs
    · exact mul_inv_cancel₀ (pow_ne_zero 2 hh)
    · exact mul_zero _
  refine ⟨h1, ?_⟩
  rw [Patch.colsOf, Matrix.of_apply, h1]
  split_ifs <;> simp_all

/-- The rows of the pencil at the sites of the cells in `T`, in the literal regime. -/
private lemma square_literal_row {p : Patch N κ} (hh : 0 < p.h) (hh1 : p.h ≤ 1) (hN : 3 ≤ N)
    {T : Finset κ} {y : κ → Site N} (hy : Function.Injective y) (hcell : ∀ l, p.cell l = {y l})
    (he : ∀ l x, p.e l x = if x = y l then (p.h ^ 2)⁻¹ else 0) {l₀ : κ} (h0 : y l₀ = 0)
    (ho : p.o = p.e l₀) {z₀ : ℂ} {Z : Matrix (Site N) (Site N) ℂ} (hZ : p.IsExt T z₀ Z) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hz₀ : ‖z₀‖ ≤ 1) {z : κ → ℂ} (hz : ∀ m, ‖z m‖ ≤ 1) {B : ℝ}
    {l : κ} (hl : l ∈ T) (hV : p.h ^ 2 * |p.V (y l)| ≤ B) :
    ‖arrA (p.matOf ε Z) (p.colsOf T) z (y l) (y l)‖ ≤ 7 + B ∧
      ∀ x, x ≠ y l → arrA (p.matOf ε Z) (p.colsOf T) z (y l) x = -hopping N (y l) x := by
  have hO : ∀ x x', p.h ^ 4 * p.o x * p.o x' = if x = 0 ∧ x' = 0 then 1 else 0 := fun x x' => by
    have a := (square_literal_cols hh.ne' T he x l₀).1
    have b := (square_literal_cols hh.ne' T he x' l₀).1
    rw [h0, ← ho] at a b
    calc p.h ^ 4 * p.o x * p.o x' = (p.h ^ 2 * p.o x) * (p.h ^ 2 * p.o x') := by ring
      _ = _ := by
        rw [a, b]
        split_ifs <;> simp_all
  have hmem : y l ∈ p.regionOf T := ⟨l, hl, by rw [hcell]; exact Finset.mem_singleton_self _⟩
  have hJ := fun x m => (square_literal_cols hh.ne' T he x m).2
  constructor
  · have s1 : ∑ m, (p.colsOf T (y l) m : ℂ) * z m * p.colsOf T (y l) m = z l := by
      rw [Finset.sum_eq_single l (fun m _ hm => ?_) fun h => absurd (Finset.mem_univ l) h]
      · rw [hJ, ite_eq_left ⟨hl, rfl⟩]
        simp
      · rw [hJ, ite_eq_right fun h => hm (hy h.2).symm]
        simp
    have e : arrA (p.matOf ε Z) (p.colsOf T) z (y l) (y l) =
        4 + ((p.h ^ 2 * p.V (y l) : ℝ) : ℂ) + z₀ * ((if y l = 0 ∧ y l = 0 then 1 else 0 : ℝ) : ℂ) +
          -(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I) + z l := by
      rw [square_arr_apply, s1, Patch.matOf, Matrix.sub_apply, hZ.loc _ hmem, hO, latForm]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, square_hop_self hN, smul_eq_mul]
      ring
    have n1 : ‖((p.h ^ 2 * p.V (y l) : ℝ) : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact hV
    have n2 : ‖z₀ * ((if y l = 0 ∧ y l = 0 then 1 else 0 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      split_ifs <;> simp [hz₀]
    have n3 : ‖-(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      calc ε * p.h ^ 2 ≤ 1 * 1 := mul_le_mul hε1 (pow_le_one₀ hh.le hh1) (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have n4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [e]
    calc _ ≤ ‖(4 : ℂ)‖ + ‖((p.h ^ 2 * p.V (y l) : ℝ) : ℂ)‖ +
          ‖z₀ * ((if y l = 0 ∧ y l = 0 then 1 else 0 : ℝ) : ℂ)‖ +
          ‖-(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I)‖ + ‖z l‖ :=
          (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)
      _ ≤ _ := by linarith [hz l]
  · intro x hx
    have s1 : ∑ m, (p.colsOf T (y l) m : ℂ) * z m * p.colsOf T x m = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases h1 : m ∈ T ∧ y l = y m
      · have h2 : ¬ (m ∈ T ∧ x = y m) := fun h => hx (h.2.trans h1.2.symm)
        rw [hJ x, ite_eq_right h2]
        simp
      · rw [hJ (y l), ite_eq_right h1]
        simp
    have hO' : ¬ (y l = 0 ∧ x = 0) := fun h => hx (h.2.trans h.1.symm)
    rw [square_arr_apply, s1, Patch.matOf, Matrix.sub_apply, hZ.loc _ hmem, hO, latForm,
      ite_eq_right hO']
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hx.symm,
      Matrix.diagonal_apply_ne _ hx.symm, smul_eq_mul, Complex.ofReal_zero]
    ring

omit [NeZero N] in
/-- The additional damping at the cells in `K` is a diagonal term at their sites. -/
private lemma square_literal_damp {p : Patch N κ} (hh : p.h ≠ 0) {T K : Finset κ} (hK : K ⊆ T)
    {y : κ → Site N} (hy : Function.Injective y)
    (he : ∀ l x, p.e l x = if x = y l then (p.h ^ 2)⁻¹ else 0) (A : Matrix (Site N) (Site N) ℂ)
    (z : κ → ℂ) (a : ℂ) :
    arrA A (p.colsOf T) (fun m => z m - if m ∈ K then a else 0) =
      arrA A (p.colsOf T) z - diagonal fun x => if x ∈ K.image y then a else 0 := by
  have hJ := fun x m => (square_literal_cols hh T he x m).2
  have key : ∀ x x', ∑ m, (p.colsOf T x m : ℂ) * (if m ∈ K then a else 0) * p.colsOf T x' m =
      diagonal (fun x => if x ∈ K.image y then a else 0) x x' := by
    intro x x'
    by_cases hx : x = x' ∧ x ∈ K.image y
    · obtain ⟨rfl, h1⟩ := hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h1
      rw [Matrix.diagonal_apply_eq, ite_eq_left h1, Finset.sum_eq_single m (fun m' _ hm' => ?_)
        fun h => absurd (Finset.mem_univ m) h]
      · rw [hJ, ite_eq_left ⟨hK hm, rfl⟩, ite_eq_left hm]
        simp
      · rw [hJ, ite_eq_right fun h => hm' (hy h.2).symm]
        simp
    · have e : diagonal (fun x => if x ∈ K.image y then a else 0) x x' = 0 := by
        by_cases h1 : x = x'
        · subst h1
          rw [Matrix.diagonal_apply_eq, ite_eq_right fun h => hx ⟨rfl, h⟩]
        · exact Matrix.diagonal_apply_ne _ h1
      rw [e]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases h2 : m ∈ K
      · by_cases h3 : m ∈ T ∧ x = y m
        · have h4 : ¬ (m ∈ T ∧ x' = y m) := fun h =>
            hx ⟨h3.2.trans h.2.symm, Finset.mem_image.2 ⟨m, h2, h3.2.symm⟩⟩
          rw [hJ x' m, ite_eq_right h4]
          simp
        · rw [hJ x m, ite_eq_right h3]
          simp
      · rw [ite_eq_right h2]
        simp
  ext x x'
  rw [Matrix.sub_apply, square_arr_apply, square_arr_apply, ← key, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  ring

end Pencil

/-! ### Lifts of two readings -/

section Lift

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The mass of a reading is bounded from below, by the Cauchy-Schwarz inequality on its support. -/
private lemma square_read_mass {h ρ C η : ℝ} (hC : 0 < C) (hρ1 : ρ ≤ 1)
    (hh : 0 < h) (hη : η ≤ 1 / 2) {Q : Finset (Site N)} {e : Site N → ℝ}
    (he : IsReading h ρ C η Q e) : 1 ≤ 4 * C ^ 2 * latMass h e := by
  obtain ⟨Q', -, ⟨a, m₁, m₂, rfl, -, -, -, -, -, u1, -, u2⟩, hz⟩ := he.supp
  have h1 : 1 / 2 ≤ latPair h e fun _ => 1 := by
    have := (abs_le.1 (he.total.trans hη)).1
    linarith
  have h2 : (latPair h e fun _ => 1) = h ^ 2 * ∑ x ∈ latBox a m₁ m₂, e x * 1 := by
    rw [latPair, ← Finset.sum_subset (Finset.subset_univ (latBox a m₁ m₂)) fun x _ hx => by
      rw [hz x hx, zero_mul]]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (latBox a m₁ m₂) e fun _ => 1
  have h4 : ∑ x ∈ latBox a m₁ m₂, e x ^ 2 ≤ ∑ x, e x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h5 : ∑ _x ∈ latBox a m₁ m₂, (1 : ℝ) ^ 2 ≤ m₁ * m₂ := by
    rw [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, latBox]
    refine (Nat.cast_le.2 Finset.card_image_le).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
  have h6 : 0 ≤ ∑ x, e x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h7 : h * m₁ ≤ C := u1.trans (mul_le_of_le_one_right hC.le hρ1)
  have h8 : h * m₂ ≤ C := u2.trans (mul_le_of_le_one_right hC.le hρ1)
  have h9 : (h * m₁) * (h * m₂) ≤ C * C := mul_le_mul h7 h8 (by positivity) hC.le
  have t1 : (1 / 2 : ℝ) ^ 2 ≤ (h ^ 2 * ∑ x ∈ latBox a m₁ m₂, e x * 1) ^ 2 := by
    rw [← h2]
    gcongr
  have t2 : (h ^ 2 * ∑ x ∈ latBox a m₁ m₂, e x * 1) ^ 2 ≤ C ^ 2 * latMass h e := by
    calc _ = h ^ 4 * (∑ x ∈ latBox a m₁ m₂, e x * 1) ^ 2 := by ring
      _ ≤ h ^ 4 * ((∑ x, e x ^ 2) * (m₁ * m₂)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul h4 h5 ?_ h6)) (by positivity)
          exact Finset.sum_nonneg fun _ _ => by positivity
      _ = (h * m₁) * (h * m₂) * latMass h e := by rw [latMass]; ring
      _ ≤ C * C * latMass h e :=
          mul_le_mul_of_nonneg_right h9 (mul_nonneg (sq_nonneg _) h6)
      _ = _ := by ring
  linarith

private lemma square_vecSq_smul (a : ℂ) (f : Site N → ℝ) :
    vecSq (fun x => a * (f x : ℂ)) = ‖a‖ ^ 2 * ∑ x, f x ^ 2 := by
  rw [vecSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma square_norm_add (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_le a b
  have h2 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma square_vecSq_add (f g : Site N → ℂ) :
    vecSq (fun x => f x + g x) ≤ 2 * vecSq f + 2 * vecSq g := by
  rw [vecSq, vecSq, vecSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => square_norm_add _ _

private lemma square_vecSq_hop (f : Site N → ℂ) :
    vecSq (fun x => ∑ y, hopping N x y * f y) ≤ 16 * vecSq f := by
  have c : ∀ d : Site N, ∑ x, ‖f (x + d)‖ ^ 2 = vecSq f := fun d =>
    Equiv.sum_comp (Equiv.addRight d) fun x => ‖f x‖ ^ 2
  have c' : ∀ d : Site N, ∑ x, ‖f (x - d)‖ ^ 2 = vecSq f := fun d =>
    Equiv.sum_comp (Equiv.subRight d) fun x => ‖f x‖ ^ 2
  calc _ ≤ ∑ x, (4 * ‖f (x + (1, 0))‖ ^ 2 + 4 * ‖f (x - (1, 0))‖ ^ 2 +
        (4 * ‖f (x + (0, 1))‖ ^ 2 + 4 * ‖f (x - (0, 1))‖ ^ 2)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h0 := (square_hop_sum f x).trans (add_assoc _ _ _)
        refine (le_of_eq (congrArg (fun t => ‖t‖ ^ 2) h0)).trans ?_
        have h1 := square_norm_add (f (x + (1, 0)) + f (x - (1, 0)))
          (f (x + (0, 1)) + f (x - (0, 1)))
        have h2 := square_norm_add (f (x + (1, 0))) (f (x - (1, 0)))
        have h3 := square_norm_add (f (x + (0, 1))) (f (x - (0, 1)))
        linarith
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c, c']
        ring

/-- The pencil on a function supported in the cells of `T`. -/
private lemma square_apply_supp (p : Patch N κ) {T : Finset κ} {z₀ : ℂ}
    {Z : Matrix (Site N) (Site N) ℂ} (hZ : p.IsExt T z₀ Z) (ε : ℝ) (z : κ → ℂ) (φ : Site N → ℂ)
    (hφ : ∀ x, φ x ≠ 0 → x ∈ p.regionOf T) (x : Site N) :
    Matrix.mulVec (arrA (p.matOf ε Z) (p.colsOf T) z) φ x =
      (4 * φ x + -∑ y, hopping N x y * φ y) +
        ((((p.h ^ 2 * p.V x : ℝ) : ℂ) * φ x + -(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * φ x)) +
          (z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * (∑ y, (p.o y : ℂ) * φ y) +
            ∑ m, (p.colsOf T x m : ℂ) * (z m * ∑ y, (p.colsOf T y m : ℂ) * φ y))) := by
  have s1 : ∀ y, Z x y * φ y = 4 * (if x = y then φ y else 0) - hopping N x y * φ y +
      (if x = y then ((p.h ^ 2 * p.V y : ℝ) : ℂ) * φ y else 0) +
        z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * ((p.o y : ℂ) * φ y) := fun y => by
    by_cases h : φ y = 0
    · simp [h]
    · have e : Z x y = Z y x := congrFun (congrFun hZ.passive.symm y) x
      rw [e, hZ.loc y (hφ y h) x, latForm, square_hop_symm x y]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul, eq_comm (a := y)]
      split_ifs <;> push_cast <;> ring
  have s2 : ∑ y, Z x y * φ y = 4 * φ x - (∑ y, hopping N x y * φ y) +
      ((p.h ^ 2 * p.V x : ℝ) : ℂ) * φ x +
        z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * ∑ y, (p.o y : ℂ) * φ y := by
    simp only [s1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have s3 : ∑ y, (∑ m, (p.colsOf T x m : ℂ) * z m * p.colsOf T y m) * φ y =
      ∑ m, (p.colsOf T x m : ℂ) * (z m * ∑ y, (p.colsOf T y m : ℂ) * φ y) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by ring
  have s4 : ∑ y, ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * (1 : Matrix (Site N) (Site N) ℂ) x y * φ y =
      ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * φ x := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  calc _ = ∑ y, (Z x y * φ y -
        ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * (1 : Matrix (Site N) (Site N) ℂ) x y * φ y +
          (∑ m, (p.colsOf T x m : ℂ) * z m * p.colsOf T y m) * φ y) := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [square_arr_apply, Patch.matOf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, s2, s3, s4]
        ring

end Lift

/-- (49.5) [eq:P69] in powers of `r`, for `R' = b r^β` and a collar bound `exp (r^θ)`, `θ < β`. The
text uses `β = 0.06` with a polynomial collar bound and `β = 0.20` with `exp (C r^{0.16})`. The
sparse set is chosen before the coefficients `z` and the exterior. -/
theorem entry_power : ∀ C Cg Cn Cz θ β : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → 1 ≤ Cz → 0 < θ → θ < β →
    β ≤ 1 / 4 → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ W : ℝ, Cn + 2 ≤ W → ∃ r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ) [NeZero N]
    (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (T : Finset κ) (b : ℝ) (l j : κ)
    (g : Site N → ℝ), r₀ ≤ r → IsSquare C Cg Cn r k p → p.ρ * r ^ (0.08 : ℝ) ≤ Cz * b →
    b * r ^ β ≤ r ^ (-0.03 : ℝ) → IsReading p.h p.ρ C r⁻¹ (p.cell l) g → j ∈ T →
    (∀ x ∈ p.cell l, ∀ y ∈ p.cell j, sdist p.h x y ≤ b * r ^ (-0.04 : ℝ)) →
    (∀ x, ∀ y ∈ p.cell l, sdist p.h x y ≤ K₀ * (b * r ^ β) → x ∈ p.regionOf T) →
    ∃ K ⊆ T, j ∉ K ∧ l ∉ K ∧ (K.card : ℝ) ≤ K₀ * r ^ (2 * β) ∧
      (∀ m ∈ K, ∀ x ∈ p.cell m, ∀ y ∈ p.cell l, sdist p.h x y ≤ K₀ * (b * r ^ β)) ∧
      ∀ (z₀ : ℂ) (Z : Matrix (Site N) (Site N) ℂ) (ε : ℝ) (z : κ → ℂ), p.IsExt T z₀ Z →
      0 < ε → ε ≤ r⁻¹ → z₀.im ≤ 0 → ‖z₀‖ ≤ Cz * r ^ (-W) →
      (∀ m, (z m).im ≤ 0 ∧ ‖z m‖ ≤ Cz * r ^ (-W)) →
      let z' : κ → ℂ := fun m => z m - if m ∈ K then Complex.I else 0
      let v : Site N → ℂ := Matrix.mulVec (arrG (p.matOf ε Z) (p.colsOf T) z') fun x =>
        ((p.h ^ 2 * p.e j x : ℝ) : ℂ)
      let Y : Set (Site N) := {x | ∃ y ∈ p.cell l, b * r ^ β / 2 ≤ sdist p.h x y ∧
        sdist p.h x y ≤ K₀ * (b * r ^ β)}
      bondOn Y v + massOn p.h Y v ≤ Real.exp (r ^ θ) →
        1 ≤ ‖arrE (p.matOf ε Z) (p.colsOf T) z' (fun x => p.h ^ 2 * g x) j‖ := by
  intro C Cg Cn Cz θ β hC hCg hCn hCz hθ hθβ hβ4
  obtain ⟨K, hK, E⟩ := exists_sparse C hC
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = C + K := ⟨_, rfl⟩
  obtain ⟨c₁, c, K₁, hc₁, hc, hK₁, F⟩ := full_entry K₂ Cg (by linarith) hCg
  refine ⟨K + C, by linarith, fun W hW => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = max 20 Cn := ⟨_, rfl⟩
  have hD20 : 20 ≤ D := hD ▸ le_max_left _ _
  have hDn : Cn ≤ D := hD ▸ le_max_right _ _
  obtain ⟨r₀, hr₀⟩ := square_large (K := K₂) (c₁ := c₁) (c := c) (K₁ := K₁) (Cz := Cz) (D := D)
    hc₁ hc (by linarith) hθ hθβ
  refine ⟨r₀, ?_⟩
  intro r k N _ κ _ _ p T b l j g hr hsq hρb hR3 hg hjT hlj hreg
  obtain ⟨r2, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hr₀ r hr
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  have hβ0 : 0 < β := hθ.trans hθβ
  have hCK : C ≤ K₂ := by linarith
  have hKK : K ≤ K₂ := by linarith
  have hK2 : 0 < K₂ := by linarith
  -- the scales
  have rp : ∀ s : ℝ, 0 < r ^ s := fun s => Real.rpow_pos_of_pos r0 s
  have hb : 0 < b := by
    have : 0 < Cz * b := (mul_pos hρ (rp _)).trans_le hρb
    exact pos_of_mul_pos_right this (by linarith)
  have hρb' : p.ρ ≤ Cz * r ^ (-0.08 : ℝ) * b := by
    have e : r ^ (-0.08 : ℝ) = (r ^ (0.08 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg r0.le]
    rw [e, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (rp _)]
    exact hρb
  have hKρ : K₂ * p.ρ ≤ b := by
    have h1 : K₂ * Cz * p.ρ ≤ r ^ (0.08 : ℝ) * p.ρ := mul_le_mul_of_nonneg_right l1 hρ.le
    have h2 : Cz * (K₂ * p.ρ) ≤ Cz * b := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  obtain ⟨R, hR⟩ : ∃ R, R = b * r ^ β := ⟨_, rfl⟩
  have hRb : R / b = r ^ β := by rw [hR, mul_div_cancel_left₀ _ hb.ne']
  have hKb : K₂ * b ≤ R := by rw [hR, mul_comm]; gcongr
  have hK1b : K₁ * b ≤ R := by rw [hR, mul_comm]; gcongr
  have hbR : b ≤ R := (le_mul_of_one_le_left hb.le (by linarith)).trans hKb
  have hR0 : 0 < R := hb.trans_le hbR
  rw [← hR] at hR3 hreg ⊢
  have hR1 : R ≤ 1 := hR3.trans (Real.rpow_le_one_of_one_le_of_nonpos r1 (by norm_num))
  have hρR : p.ρ ≤ R := by
    have : p.ρ ≤ K₂ * p.ρ := le_mul_of_one_le_left hρ.le (by linarith)
    linarith
  have hhalf : 2 * K₂ * R ≤ p.h * N := by
    have h1 : K₂ ≤ Real.sqrt r := by rw [Real.sqrt_eq_rpow]; exact l4
    have h2 : 2 * K₂ * R ≤ 2 * K₂ * 1 := by gcongr
    linarith [hsq.room, Real.sqrt_nonneg r]
  -- the sparse set
  obtain ⟨y, hy⟩ := square_box_ne (hp.box l)
  obtain ⟨y', hy'⟩ := square_box_ne (hp.box j)
  have hKR : K * R ≤ K₂ * R := by gcongr
  have hKR' : K * R ≤ (K + C) * R := by gcongr; linarith
  obtain ⟨Q, K', hKT, hcard, hG, hRQ, hQ, hhole⟩ := E N κ p r⁻¹ T y b R hp
    (le_trans (by gcongr) hKρ) (le_trans (by gcongr) hKb) hR1 (le_trans (by gcongr) hhalf)
    fun x hx => hreg x y hy (hx.trans hKR')
  have hd1 : r ^ (-0.04 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hdb : b * r ^ (-0.04 : ℝ) < b := mul_lt_of_lt_one_right hb hd1
  refine ⟨K', hKT, fun hj => ?_, fun hl => ?_, ?_, fun m hm x hx y₁ hy₁ => ?_, ?_⟩
  · have h1 := (hhole j hj y' hy').1
    have h2 := hlj y hy y' hy'
    rw [square_comm] at h2
    linarith
  · have h1 := (hhole l hl y hy).1
    rw [square_self] at h1
    linarith
  · refine hcard.trans ?_
    rw [hRb, ← Real.rpow_natCast, ← Real.rpow_mul r0.le, show β * ((2 : ℕ) : ℝ) = 2 * β by
      push_cast; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (rp _).le
  · have h1 := square_tri hh x y y₁
    have h2 := (hhole m hm x hx).2
    have h3 := square_diam hh (hp.box l) hy hy₁
    have h4 : C * p.ρ ≤ C * R := by gcongr
    linarith
  intro z₀ Z ε z hZ hε hεr hz₀ hz₀n hz z' v Y hcol
  -- the logarithms
  have hk : r ≤ k := hsq.range.2.1
  have hρD : r ^ (-D) ≤ p.ρ := by
    rcases hsq.regime with ⟨h1, -⟩ | ⟨h1, h2, -⟩
    · rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le r1 (by linarith)
    · rw [h1.scale]
      exact (Real.rpow_le_rpow_of_exponent_le r1 (by linarith)).trans h2
  have hlog : ∀ t, 0 < t → t ≤ 1 → Real.log (t / p.ρ) ≤ D * Real.log r := fun t h0 h1 => by
    rw [Real.log_div h0.ne' hρ.ne']
    have a1 := Real.log_nonpos h0.le h1
    have a2 := Real.log_le_log (rp _) hρD
    rw [Real.log_rpow r0] at a2
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + D * Real.log r := ⟨_, rfl⟩
  have hℓ := hlog R hR0 hR1
  have hℓb := hlog b hb (hbR.trans hR1)
  have hℓ0 : 0 ≤ Real.log (R / p.ρ) := Real.log_nonneg ((one_le_div hρ).2 hρR)
  have hℓb0 : 0 ≤ Real.log (b / p.ρ) := Real.log_nonneg ((one_le_div hρ).2 (by
    have : p.ρ ≤ K₂ * p.ρ := le_mul_of_one_le_left hρ.le (by linarith)
    linarith))
  rw [← hL] at l7 l8 l9
  obtain ⟨S, hS⟩ : ∃ S, S = Cz * r ^ (-2 : ℝ) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; have := rp (-2); positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * r ^ (-0.04 : ℝ) + Cz * r ^ (-0.08 : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; have := rp (-0.04); have := rp (-0.08); positivity
  rw [← hδ] at l5 l8 l10
  rw [← hS] at l7 l8
  -- the potential
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = Real.sqrt (k / r) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m₀ := by
    rw [hm₀, Real.one_le_sqrt, one_le_div r0]
    exact hk
  have hmR : m₀ * R ≤ r ^ (-(7 / 1900) : ℝ) := by
    have h1 : m₀ ≤ r ^ (1 / 38 : ℝ) := by
      rw [hm₀]
      refine Real.sqrt_le_iff.2 ⟨(rp _).le, ?_⟩
      rw [div_le_iff₀ r0, ← Real.rpow_natCast, ← Real.rpow_mul r0.le]
      calc k ≤ r ^ (20 / 19 : ℝ) := hsq.range.2.2
        _ = r ^ (1 / 38 * ((2 : ℕ) : ℝ)) * r ^ (1 : ℝ) := by
            rw [← Real.rpow_add r0]
            norm_num
        _ = _ := by rw [Real.rpow_one]
    calc m₀ * R ≤ r ^ (1 / 38 : ℝ) * r ^ (-0.03 : ℝ) := by gcongr
      _ = _ := by
          rw [← Real.rpow_add r0]
          norm_num
  have hWS : Cz * r ^ (-W) ≤ S := by
    rw [hS]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith))
      (by linarith)
  have hsmall : p.SparseSmall Cg c₁ m₀ R S Q z := by
    refine ⟨⟨hm1, square_guard_mono (fun x hx => ?_) (hm₀ ▸ hsq.guard)⟩, hmR.trans l6,
      fun m => (hz m).1, ?_, ?_⟩
    · obtain ⟨m, -, hm⟩ := (hQ x hx).2
      exact ⟨m, Finset.mem_univ _, hm⟩
    · calc ∑ m, ‖z m‖ ≤ ∑ _m : κ, Cz * r ^ (-W) := Finset.sum_le_sum fun m _ => (hz m).2
        _ = Fintype.card κ * (Cz * r ^ (-W)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ ≤ r ^ Cn * (Cz * r ^ (-W)) := by
            have := rp (-W)
            exact mul_le_mul_of_nonneg_right hsq.card (by positivity)
        _ = Cz * r ^ (Cn + -W) := by rw [Real.rpow_add r0]; ring
        _ ≤ S := by
            rw [hS]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by linarith))
              (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hS0.le) l7
      linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * (b * r ^ (-0.04 : ℝ)) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; have := rp (-0.04); positivity
  have hdρ : d + p.ρ ≤ δ * b := by
    rw [hd, hδ]
    linarith
  have hcell : ∀ x, x ∈ p.cell l ∨ x ∈ p.cell j → sdist p.h x y ≤ d := by
    have h1 : ∀ x ∈ p.cell j, sdist p.h x y ≤ b * r ^ (-0.04 : ℝ) := fun x hx => by
      rw [square_comm]
      exact hlj y hy x hx
    have h2 : 0 ≤ b * r ^ (-0.04 : ℝ) := by have := rp (-0.04); positivity
    rintro x (hx | hx)
    · linarith [hlj x hx y' hy', h1 y' hy', square_tri hh x y' y]
    · linarith [h1 x hx]
  have hη : r⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos r2
  have hr' : 0 < r⁻¹ := by positivity
  have hΓ : Real.exp (r ^ θ) = Real.exp (r ^ θ / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have hY : {x | x ∈ Q ∧ R / 2 ≤ sdist p.h x y} ⊆ Y := fun x hx =>
    ⟨y, hy, hx.2, (hQ x hx.1).1.trans hKR'⟩
  have main := F N κ p T z₀ Z r⁻¹ b R d m₀ S ε (Real.exp (r ^ θ / 2)) y Q K' z l j g hr'.le hη
    (square_geo_mono (by linarith) hKK hG hhalf) hsmall (hz₀n.trans hWS) hz₀ hε (by linarith) hZ
    hKT hjT (fun x hx => (hQ x hx).2) hRQ (fun m hm x hx => (hhole m hm x hx).1) hd0
    (by
      calc K₁ * (d + p.ρ) ≤ K₁ * (δ * b) := by gcongr
        _ = K₁ * δ * b := by ring
        _ ≤ 1 * b := by gcongr
        _ = b := one_mul b) hK1b
    (square_read_mono (by linarith) hCK hρ hg) hcell (Real.exp_pos _).le
    ((square_local_mono p.h hY v).trans (hcol.trans hΓ.le))
  refine le_trans ?_ main
  -- the final comparison
  have hq : 0 < d + p.ρ := by linarith
  have t1 : 1 + 2 * K₁ ≤ (2 * Real.pi)⁻¹ * Real.log (b / (d + p.ρ)) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), Real.le_log_iff_exp_le (by positivity),
      le_div_iff₀ hq]
    calc Real.exp ((1 + 2 * K₁) * (2 * Real.pi)) * (d + p.ρ)
        ≤ Real.exp ((1 + 2 * K₁) * (2 * Real.pi)) *
          (Real.exp (-(2 * Real.pi * (1 + 2 * K₁))) * b) := by gcongr; exact hdρ.trans (by gcongr)
      _ = b := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          rw [Real.exp_zero, one_mul]
  have t2 : (d + p.ρ) / b ≤ δ := (div_le_iff₀ hb).2 hdρ
  have t3 : (r⁻¹ + (d + p.ρ) / b + m₀ * R + S * (1 + Real.log (R / p.ρ)) + ε) *
      (1 + Real.log (R / p.ρ)) ≤ 1 / 2 := by
    refine le_trans ?_ l8
    have hRL : 1 + Real.log (R / p.ρ) ≤ L := by linarith
    have h0 : 0 < (d + p.ρ) / b := by positivity
    have h1 := rp (-(7 / 1900))
    have h2 : 0 ≤ L := by linarith
    have h3 : 0 ≤ r⁻¹ + δ + r ^ (-(7 / 1900) : ℝ) + S * L + r⁻¹ := by positivity
    gcongr
  have t4 : p.ρ ^ (-K₁) * Real.exp (r ^ θ / 2) *
      Real.exp (-(c * (R / b) / Real.sqrt (1 + Real.log (b / p.ρ)))) ≤ 1 / 2 := by
    refine le_trans ?_ l9
    have h1 : p.ρ ^ (-K₁) ≤ r ^ (D * K₁) := by
      calc p.ρ ^ (-K₁) ≤ (r ^ (-D)) ^ (-K₁) :=
            Real.rpow_le_rpow_of_nonpos (rp _) hρD (by linarith)
        _ = _ := by rw [← Real.rpow_mul r0.le, neg_mul_neg]
    have h2 : 1 + Real.log (b / p.ρ) ≤ L := by linarith
    rw [hRb]
    have h3 : 0 < Real.sqrt (1 + Real.log (b / p.ρ)) := Real.sqrt_pos.2 (by linarith)
    have h4 := rp β
    gcongr
  have t5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left t3 1) t4)
    (show 0 ≤ K₁ by linarith)
  linarith

/-- The adjacent-site version of (49.5) [eq:P69] in the literal regime, for an edge and for a path
of two edges. No collar bound is needed. -/
theorem entry_literal : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ R₀ c : ℝ, 1 ≤ R₀ ∧ 0 < c ∧
    ∀ (r k : ℝ) (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ)
    (T : Finset κ) (l j : κ), 2 ≤ r → IsSquare C Cg Cn r k p → p.IsLiteral → k ≤ C * r → l ∈ T →
    j ∈ T → l ≠ j →
    (p.AdjCell l j ∧ (∀ m, p.AdjCell l m ∨ p.AdjCell j m → m ∈ T)) ∨
      (¬ p.AdjCell l j ∧ ∃ i ∈ T, p.AdjCell l i ∧ p.AdjCell i j ∧
        ∀ m, p.AdjCell l m ∨ p.AdjCell i m ∨ p.AdjCell j m → m ∈ T) →
    (∀ x ∈ p.cell l, p.radOf x ≤ 72 * Real.sqrt r) →
    ∃ K ⊆ T, l ∉ K ∧ j ∉ K ∧ K.card ≤ 8 ∧
      (∀ m ∈ K, p.AdjCell l m ∨ p.AdjCell j m ∨
        ∃ i, p.AdjCell l i ∧ p.AdjCell i j ∧ p.AdjCell i m) ∧
      ∀ (z₀ : ℂ) (Z : Matrix (Site N) (Site N) ℂ) (ε : ℝ) (z : κ → ℂ), p.IsExt T z₀ Z →
      0 < ε → ε ≤ 1 → z₀.im ≤ 0 → ‖z₀‖ ≤ 1 → (∀ m, (z m).im ≤ 0 ∧ ‖z m‖ ≤ 1) →
        c ≤ ‖arrE (p.matOf ε Z) (p.colsOf T)
          (fun m => z m - if m ∈ K then (R₀ : ℂ) * Complex.I else 0)
            (fun x => p.h ^ 2 * p.e l x) j‖ := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 7 + 5 * Cg * C := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ 5 * Cg * C := by positivity
    linarith
  obtain ⟨R₁, c₁, hR₁, hc₁, H₁⟩ := edge_entry Λ hΛ1
  obtain ⟨R₂, c₂, hR₂, hc₂, H₂⟩ := corner_entry Λ hΛ1
  refine ⟨max R₁ R₂, min c₁ c₂, hR₁.trans (le_max_left _ _), lt_min hc₁ hc₂, ?_⟩
  intro r k N _ κ _ _ p T l j hr hsq hlit hk hlT hjT hlj hgeo hrad
  classical
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hh1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  obtain ⟨y, hcell, he, l₀, h0, ho⟩ := hlit.site
  have r0 : 0 < r := by linarith
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 (by linarith)
  have hN : 3 ≤ N := by
    have h1 : p.h * N ≤ 1 * N := mul_le_mul_of_nonneg_right hh1 (Nat.cast_nonneg _)
    have h2 : ((3 : ℕ) : ℝ) ≤ N := by
      push_cast
      linarith [hsq.room]
    exact_mod_cast h2
  have hyc : ∀ m, y m ∈ p.cell m := fun m => by rw [hcell]; exact Finset.mem_singleton_self _
  have hy : Function.Injective y := fun a b hab => by
    by_contra h
    exact Finset.disjoint_left.1 (hp.disj a b h) (hyc a) (hab ▸ hyc b)
  have adj : ∀ a b, p.AdjCell a b ↔ hopping N (y a) (y b) ≠ 0 := fun a b => by
    constructor
    · rintro ⟨x, hx, x', hx', h⟩
      rw [hcell, Finset.mem_singleton] at hx hx'
      rwa [hx, hx'] at h
    · exact fun h => ⟨_, hyc a, _, hyc b, h⟩
  have adj_symm : ∀ a b, p.AdjCell a b → p.AdjCell b a := fun a b h => by
    rw [adj] at h ⊢
    rwa [square_hop_symm]
  have adj_ne : ∀ a b, p.AdjCell a b → a ≠ b := fun a b h hab =>
    (square_hop_one hN ((adj a b).1 h)).2 (congrArg y hab)
  -- the neighbours are sites of the patch
  have step : ∀ x x' : Site N, hopping N x x' ≠ 0 → p.radOf x' ≤ p.radOf x + p.h :=
    fun x x' h => by
      have h1 := square_tri hh x' x 0
      have h2 : sdist p.h x' x ≤ p.h * 1 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast square_hop_dist h) hh.le
      rw [Patch.radOf, Patch.radOf]
      linarith
  have inside : ∀ x, p.radOf x ≤ 75 * Real.sqrt r → ∃ m, x = y m := fun x hx => by
    obtain ⟨m, -, hm⟩ := hsq.lower x hx
    rw [hcell, Finset.mem_singleton] at hm
    exact ⟨m, hm⟩
  have rad_l := hrad (y l) (hyc l)
  -- the potential
  have hV : ∀ m, p.h ^ 2 * |p.V (y m)| ≤ 5 * Cg * C := fun m => by
    have h1 := guard_site hh hh1 hsq.guard.small
      (show y m ∈ p.regionOf Finset.univ from ⟨m, Finset.mem_univ _, hyc m⟩)
    have h2 : Real.sqrt (k / r) ≤ C := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      rw [div_le_iff₀ r0]
      refine hk.trans (mul_le_mul_of_nonneg_right ?_ r0.le)
      nlinarith
    calc _ ≤ 5 * Cg * Real.sqrt (k / r) * p.h := h1
      _ ≤ 5 * Cg * C * 1 := by gcongr
      _ = _ := mul_one _
  -- the entry of the array and the entry of the inverse
  have entry : ∀ (K : Finset κ), K ⊆ T → ∀ (A : Matrix (Site N) (Site N) ℂ) (z : κ → ℂ) (a : ℂ),
      arrE A (p.colsOf T) (fun m => z m - if m ∈ K then a else 0) (fun x => p.h ^ 2 * p.e l x) j =
        (arrA A (p.colsOf T) z -
          Matrix.diagonal fun x => if x ∈ K.image y then a else 0)⁻¹ (y l) (y j) := by
    intro K hK A z a
    rw [← square_literal_damp hh.ne' hK hy he A z a]
    refine square_arrE _ _ _ (fun x => (square_literal_cols hh.ne' T he x l).1) fun x => ?_
    rw [(square_literal_cols hh.ne' T he x j).2]
    simp only [hjT, true_and]
  have hop_card : ∀ a, (Finset.univ.filter fun m => p.AdjCell a m).card ≤ 4 := fun a =>
    (Finset.card_le_card_of_injOn y (fun m hm => by
      have h1 := (Finset.mem_filter.1 hm).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (adj a m).1 h1⟩) hy.injOn).trans
      (square_hop_card (y a))
  have img : ∀ (K : Finset κ) m, y m ∈ K.image y ↔ m ∈ K := fun K m =>
    ⟨fun h => by obtain ⟨m', h1, h2⟩ := Finset.mem_image.1 h; exact hy h2 ▸ h1,
      Finset.mem_image_of_mem y⟩
  rcases hgeo with ⟨hadj, hT⟩ | ⟨hnadj, i, hiT, hli, hij, hT⟩
  · -- an edge
    obtain ⟨K, hK⟩ : ∃ K : Finset κ, ∀ m, m ∈ K ↔
        (p.AdjCell l m ∨ p.AdjCell j m) ∧ m ≠ l ∧ m ≠ j :=
      ⟨Finset.univ.filter fun m => (p.AdjCell l m ∨ p.AdjCell j m) ∧ m ≠ l ∧ m ≠ j,
        fun m => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have hKT : K ⊆ T := fun m hm => hT m ((hK m).1 hm).1
    have hKc : K.card ≤ 8 := by
      refine (Finset.card_le_card (t := (Finset.univ.filter fun m => p.AdjCell l m) ∪
        Finset.univ.filter fun m => p.AdjCell j m) fun m hm => ?_).trans
          ((Finset.card_union_le _ _).trans (add_le_add (hop_card l) (hop_card j)))
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact ((hK m).1 hm).1.imp (fun h => ⟨Finset.mem_univ _, h⟩)
        fun h => ⟨Finset.mem_univ _, h⟩
    refine ⟨K, hKT, fun h => ((hK l).1 h).2.1 rfl, fun h => ((hK j).1 h).2.2 rfl, hKc,
      fun m hm => ((hK m).1 hm).1.imp_right Or.inl, ?_⟩
    intro z₀ Z ε z hZ hε hε1 _ hz₀ hz
    have row := fun m (hm : m ∈ T) => square_literal_row hh hh1 hN hy hcell he h0 ho hZ hε.le hε1
      hz₀ (fun m => (hz m).2) hm (hV m)
    have hA := square_arr_height (ext_solves hp hε hZ).1 (p.colsOf T) fun m => (hz m).1
    rw [entry K hKT]
    have rad_j := step _ _ ((adj l j).1 hadj)
    -- the other sites of a row
    have off : ∀ m, m = l ∨ m = j → ∀ x ∉ K.image y, x ≠ y l → x ≠ y j → hopping N (y m) x = 0 := by
      intro m hm x hx h1 h2
      by_contra h3
      have hrm : p.radOf (y m) ≤ 72 * Real.sqrt r + p.h := by
        rcases hm with rfl | rfl <;> linarith
      obtain ⟨m', rfl⟩ := inside x (by linarith [step _ _ h3])
      refine hx ((img K m').2 ((hK m').2 ⟨?_, fun h => h1 (h ▸ rfl),
        fun h => h2 (h ▸ rfl)⟩))
      rcases hm with rfl | rfl
      exacts [Or.inl ((adj _ _).2 h3), Or.inr ((adj _ _).2 h3)]
    have nl : y l ∉ K.image y := fun h => ((hK l).1 ((img K l).1 h)).2.1 rfl
    have nj : y j ∉ K.image y := fun h => ((hK j).1 ((img K j).1 h)).2.2 rfl
    refine (min_le_left _ _).trans (H₁ _ _ _ _ (y l) (y j) (K.image y)
      (mul_pos hε (pow_pos hh 2)) hA (le_max_left _ _) (fun h => hlj (hy h)) nl nj
      (Finset.card_image_le.trans hKc) ?_ (hΛ ▸ (row l hlT).1) (hΛ ▸ (row j hjT).1)
      (fun x hx => ⟨?_, ?_⟩) fun x hx h1 h2 => ⟨?_, ?_⟩)
    · rw [(row l hlT).2 _ fun h => hlj (hy h).symm, (square_hop_one hN ((adj l j).1 hadj)).1]
    · rw [(row l hlT).2 x fun h => nl (h ▸ hx), norm_neg]
      exact square_hop_norm hN _ _
    · rw [(row j hjT).2 x fun h => nj (h ▸ hx), norm_neg]
      exact square_hop_norm hN _ _
    · rw [(row l hlT).2 x h1, off l (Or.inl rfl) x hx h1 h2, neg_zero]
    · rw [(row j hjT).2 x h2, off j (Or.inr rfl) x hx h1 h2, neg_zero]
  · -- a path of two edges
    have hil : i ≠ l := (adj_ne _ _ hli).symm
    have hij' : i ≠ j := adj_ne _ _ hij
    obtain ⟨K, hK⟩ : ∃ K : Finset κ, ∀ m, m ∈ K ↔
        (p.AdjCell l m ∨ p.AdjCell i m ∨ p.AdjCell j m) ∧ m ≠ l ∧ m ≠ i ∧ m ≠ j :=
      ⟨Finset.univ.filter fun m => (p.AdjCell l m ∨ p.AdjCell i m ∨ p.AdjCell j m) ∧
        m ≠ l ∧ m ≠ i ∧ m ≠ j,
        fun m => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have hKT : K ⊆ T := fun m hm => hT m ((hK m).1 hm).1
    have hKc : K.card ≤ 8 := by
      have nb : ∀ a m, m ∈ (Finset.univ.filter fun m => p.AdjCell a m) ↔ p.AdjCell a m :=
        fun a m => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      have c1 : ((Finset.univ.filter fun m => p.AdjCell l m).erase i).card ≤ 3 := by
        rw [Finset.card_erase_of_mem ((nb _ _).2 hli)]
        have := hop_card l
        omega
      have c2 : (((Finset.univ.filter fun m => p.AdjCell i m).erase l).erase j).card ≤ 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hlj.symm, (nb _ _).2 hij⟩),
          Finset.card_erase_of_mem ((nb _ _).2 (adj_symm _ _ hli))]
        have := hop_card i
        omega
      have c3 : ((Finset.univ.filter fun m => p.AdjCell j m).erase i).card ≤ 3 := by
        rw [Finset.card_erase_of_mem ((nb _ _).2 (adj_symm _ _ hij))]
        have := hop_card j
        omega
      refine (Finset.card_le_card (t := (Finset.univ.filter fun m => p.AdjCell l m).erase i ∪
        (((Finset.univ.filter fun m => p.AdjCell i m).erase l).erase j ∪
          (Finset.univ.filter fun m => p.AdjCell j m).erase i)) fun m hm => ?_).trans
          ((Finset.card_union_le _ _).trans ((add_le_add c1 ((Finset.card_union_le _ _).trans
            (add_le_add c2 c3))).trans (by norm_num)))
      obtain ⟨h1, h2, h3, h4⟩ := (hK m).1 hm
      simp only [Finset.mem_union, Finset.mem_erase, nb]
      tauto
    refine ⟨K, hKT, fun h => ((hK l).1 h).2.1 rfl, fun h => ((hK j).1 h).2.2.2 rfl, hKc,
      fun m hm => ?_, ?_⟩
    · rcases ((hK m).1 hm).1 with h | h | h
      exacts [Or.inl h, Or.inr (Or.inr ⟨i, hli, hij, h⟩), Or.inr (Or.inl h)]
    intro z₀ Z ε z hZ hε hε1 _ hz₀ hz
    have row := fun m (hm : m ∈ T) => square_literal_row hh hh1 hN hy hcell he h0 ho hZ hε.le hε1
      hz₀ (fun m => (hz m).2) hm (hV m)
    have hA := square_arr_height (ext_solves hp hε hZ).1 (p.colsOf T) fun m => (hz m).1
    rw [entry K hKT]
    have rad_i := step _ _ ((adj l i).1 hli)
    have rad_j := step _ _ ((adj i j).1 hij)
    have off : ∀ m, m = l ∨ m = i ∨ m = j → ∀ x ∉ K.image y, x ≠ y l → x ≠ y i → x ≠ y j →
        hopping N (y m) x = 0 := by
      intro m hm x hx h1 h2 h3
      by_contra h4
      have hrm : p.radOf (y m) ≤ 72 * Real.sqrt r + 2 * p.h := by
        rcases hm with rfl | rfl | rfl <;> linarith
      obtain ⟨m', rfl⟩ := inside x (by linarith [step _ _ h4])
      refine hx ((img K m').2 ((hK m').2 ⟨?_, fun h => h1 (h ▸ rfl), fun h => h2 (h ▸ rfl),
        fun h => h3 (h ▸ rfl)⟩))
      rcases hm with rfl | rfl | rfl
      exacts [Or.inl ((adj _ _).2 h4), Or.inr (Or.inl ((adj _ _).2 h4)),
        Or.inr (Or.inr ((adj _ _).2 h4))]
    have nl : y l ∉ K.image y := fun h => ((hK l).1 ((img K l).1 h)).2.1 rfl
    have ni : y i ∉ K.image y := fun h => ((hK i).1 ((img K i).1 h)).2.2.1 rfl
    have nj : y j ∉ K.image y := fun h => ((hK j).1 ((img K j).1 h)).2.2.2 rfl
    have near : ∀ m ∈ T, y m ∉ K.image y → ∀ x ∈ K.image y,
        ‖arrA (p.matOf ε Z) (p.colsOf T) z (y m) x‖ ≤ 1 := fun m hm h x hx => by
      rw [(row m hm).2 x fun h' => h (h' ▸ hx), norm_neg]
      exact square_hop_norm hN _ _
    refine (min_le_right _ _).trans (H₂ _ _ _ _ (y l) (y i) (y j) (K.image y)
      (mul_pos hε (pow_pos hh 2)) hA (le_max_right _ _) (fun h => hlj (hy h))
      (fun h => hil (hy h).symm) (fun h => hij' (hy h)) nl ni nj
      (Finset.card_image_le.trans hKc) ?_ ?_ ?_ (hΛ ▸ (row l hlT).1) (hΛ ▸ (row i hiT).1)
      (hΛ ▸ (row j hjT).1)
      (fun x hx => ⟨near l hlT nl x hx, near i hiT ni x hx, near j hjT nj x hx⟩)
      fun x hx h1 h2 h3 => ⟨?_, ?_, ?_⟩)
    · rw [(row l hlT).2 _ fun h => hil (hy h), (square_hop_one hN ((adj l i).1 hli)).1]
    · rw [(row i hiT).2 _ fun h => hij' (hy h).symm, (square_hop_one hN ((adj i j).1 hij)).1]
    · rw [(row l hlT).2 _ fun h => hlj (hy h).symm, not_not.1 fun h => hnadj ((adj l j).2 h),
        neg_zero]
    · rw [(row l hlT).2 x h1, off l (Or.inl rfl) x hx h1 h2 h3, neg_zero]
    · rw [(row i hiT).2 x h2, off i (Or.inr (Or.inl rfl)) x hx h1 h2 h3, neg_zero]
    · rw [(row j hjT).2 x h3, off j (Or.inr (Or.inr rfl)) x hx h1 h2 h3, neg_zero]

/-- The compact lifts of a pair of readings, for the lower bound of the defect in §48.3
[sub:fractional-3]. -/
theorem lift_pair : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ C' r₀ : ℝ, ∀ (r k : ℝ) (N : ℕ)
    [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (T : Finset κ) (i j : κ)
    (z₀ : ℂ) (Z : Matrix (Site N) (Site N) ℂ) (ε : ℝ) (z : κ → ℂ), r₀ ≤ r →
    IsSquare C Cg Cn r k p → i ∈ T → j ∈ T → i ≠ j → p.IsExt T z₀ Z → 0 ≤ ε → ε ≤ 1 →
    ‖z₀‖ ≤ 1 → (∀ m, ‖z m‖ ≤ 1) → ∀ c : Fin 2 → ℂ, ∃ φ : Site N → ℂ,
      (∀ x, φ x ≠ 0 → x ∈ p.cell i ∨ x ∈ p.cell j) ∧
      ![∑ x, (p.colsOf T x i : ℂ) * φ x, ∑ x, (p.colsOf T x j : ℂ) * φ x] = c ∧
      vecSq (Matrix.mulVec (arrA (p.matOf ε Z) (p.colsOf T) z) φ) ≤
        Real.exp (C' * k) * vecSq c := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨A, hA⟩ : ∃ A, A = (136 + 200 * Cg ^ 2 + 8 * C ^ 4) * (8 * C ^ 2) + 16 * C ^ 2 :=
    ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨2 * Cn + A, 2, ?_⟩
  intro r k N _ κ _ _ p T i j z₀ Z ε z hr hsq hiT hjT hij hZ hε hε1 hz₀ hz c
  have hp := hsq.patch
  have hh := hp.mesh_pos
  have hh1 : p.h ≤ 1 := hp.mesh_le.trans hp.scale_le
  have hρ : 0 < p.ρ := hh.trans_le hp.mesh_le
  have r0 : 0 < r := by linarith
  have hk1 : 1 ≤ k := hsq.range.1.trans hsq.range.2.1
  have hη : r⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hr
  -- the readings
  have supp : ∀ m x, p.e m x ≠ 0 → x ∈ p.cell m := fun m x hx => by
    obtain ⟨Q', hQ', -, h0⟩ := (hp.read m).supp
    by_contra h
    exact hx (h0 x fun h' => h (hQ' h'))
  have sq0 : ∀ e : Site N → ℝ, 0 ≤ ∑ x, e x ^ 2 := fun e => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have upper : ∀ e : Site N → ℝ, latMass p.h e ≤ (C / p.ρ) ^ 2 →
      p.h ^ 4 * ∑ x, e x ^ 2 ≤ C ^ 2 := fun e he => by
    have h1 : p.h * (C / p.ρ) ≤ C := by
      rw [mul_div_assoc', div_le_iff₀ hρ, mul_comm]
      exact mul_le_mul_of_nonneg_left hp.mesh_le hC0.le
    calc _ = p.h ^ 2 * latMass p.h e := by rw [latMass]; ring
      _ ≤ p.h ^ 2 * (C / p.ρ) ^ 2 := by gcongr
      _ = (p.h * (C / p.ρ)) ^ 2 := by ring
      _ ≤ C ^ 2 := by gcongr
  obtain ⟨γ, hγ⟩ : ∃ γ : κ → ℝ, ∀ m, γ m = latMass p.h (p.e m) := ⟨_, fun _ => rfl⟩
  have γl : ∀ m, 1 ≤ 4 * C ^ 2 * γ m := fun m => by
    rw [hγ]
    exact square_read_mass hC0 hp.scale_le hh hη (hp.read m)
  have γ0 : ∀ m, 0 < γ m := fun m =>
    pos_of_mul_pos_right (one_pos.trans_le (γl m)) (by positivity)
  -- the lift
  obtain ⟨φ, hφ⟩ : ∃ φ : Site N → ℂ, ∀ x, φ x = c 0 * ((γ i)⁻¹ : ℝ) * (p.e i x : ℂ) +
      c 1 * ((γ j)⁻¹ : ℝ) * (p.e j x : ℂ) := ⟨_, fun _ => rfl⟩
  have hφs : ∀ x, φ x ≠ 0 → x ∈ p.cell i ∨ x ∈ p.cell j := fun x hx => by
    by_contra h
    rw [not_or] at h
    refine hx ?_
    rw [hφ, not_not.1 (mt (supp i x) h.1), not_not.1 (mt (supp j x) h.2)]
    simp
  have cross : ∀ m m', m ≠ m' → ∑ x, (p.e m x : ℂ) * (p.e m' x : ℂ) = 0 := fun m m' hm => by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : p.e m x = 0
    · rw [h, Complex.ofReal_zero, zero_mul]
    · have h' : p.e m' x = 0 := by
        by_contra h'
        exact Finset.disjoint_left.1 (hp.disj m m' hm) (supp m x h) (supp m' x h')
      rw [h', Complex.ofReal_zero, mul_zero]
  have self : ∀ m, (p.h : ℂ) ^ 2 * ∑ x, (p.e m x : ℂ) * (p.e m x : ℂ) = γ m := fun m => by
    rw [hγ, latMass]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun x _ => (sq _).symm)
  have read : ∀ m, ∑ x, (p.colsOf T x m : ℂ) * φ x = if m ∈ T then
      c 0 * ((γ i)⁻¹ : ℝ) * ((p.h : ℂ) ^ 2 * ∑ x, (p.e m x : ℂ) * (p.e i x : ℂ)) +
        c 1 * ((γ j)⁻¹ : ℝ) * ((p.h : ℂ) ^ 2 * ∑ x, (p.e m x : ℂ) * (p.e j x : ℂ)) else 0 := by
    intro m
    by_cases hm : m ∈ T
    · rw [ite_eq_left hm]
      simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hm, hφ, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    · rw [ite_eq_right hm]
      simp only [Patch.colsOf, Matrix.of_apply, ite_eq_right hm, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero]
  have γc : ∀ m, (((γ m)⁻¹ : ℝ) : ℂ) * γ m = 1 := fun m => by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (γ0 m).ne', Complex.ofReal_one]
  have read_i : ∑ x, (p.colsOf T x i : ℂ) * φ x = c 0 := by
    rw [read, ite_eq_left hiT, self, cross i j hij, mul_zero, mul_zero, add_zero, mul_assoc, γc,
      mul_one]
  have read_j : ∑ x, (p.colsOf T x j : ℂ) * φ x = c 1 := by
    rw [read, ite_eq_left hjT, self, cross j i hij.symm, mul_zero, mul_zero, zero_add, mul_assoc,
      γc, mul_one]
  have read_ne : ∀ m, m ≠ i → m ≠ j → ∑ x, (p.colsOf T x m : ℂ) * φ x = 0 := fun m h1 h2 => by
    rw [read, cross m i h1, cross m j h2]
    simp
  refine ⟨φ, hφs, ?_, ?_⟩
  · rw [read_i, read_j]
    ext t
    fin_cases t <;> rfl
  -- the size of the lift
  obtain ⟨v, hv⟩ : ∃ v, v = vecSq c := ⟨_, rfl⟩
  have hv' : v = ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 := by rw [hv, vecSq, Fin.sum_univ_two]
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  have part : ∀ (a : ℂ) m, vecSq (fun x => a * ((γ m)⁻¹ : ℝ) * (p.e m x : ℂ)) ≤
      4 * C ^ 2 * p.h⁻¹ ^ 2 * ‖a‖ ^ 2 := fun a m => by
    have e : ∑ x, p.e m x ^ 2 = p.h⁻¹ ^ 2 * γ m := by
      rw [hγ, latMass]
      field_simp
    have h1 : (γ m)⁻¹ ≤ 4 * C ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (γ0 m)]
      exact γl m
    rw [square_vecSq_smul, e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (γ0 m))]
    calc _ = (γ m)⁻¹ * p.h⁻¹ ^ 2 * ‖a‖ ^ 2 := by
          have := (γ0 m).ne'
          field_simp
      _ ≤ _ := by gcongr
  have size : vecSq φ ≤ 8 * C ^ 2 * p.h⁻¹ ^ 2 * v := by
    have h1 : vecSq φ ≤ _ := (le_of_eq (congrArg vecSq (funext hφ))).trans (square_vecSq_add _ _)
    rw [hv']
    linarith [part (c 0) i, part (c 1) j]
  have hφ0 : 0 ≤ vecSq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the terms of the pencil
  have reg : ∀ x, φ x ≠ 0 → x ∈ p.regionOf T := fun x hx =>
    (hφs x hx).elim (fun h => ⟨i, hiT, h⟩) fun h => ⟨j, hjT, h⟩
  have scale : ∀ (a : Site N → ℂ) (B : ℝ), 0 ≤ B → (∀ x, φ x ≠ 0 → ‖a x‖ ^ 2 ≤ B) →
      vecSq (fun x => a x * φ x) ≤ B * vecSq φ := fun a B _ ha => by
    rw [vecSq, vecSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_pow]
    by_cases h : φ x = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (ha x h) (sq_nonneg _)
  have neg : ∀ f : Site N → ℂ, vecSq (fun x => -f x) = vecSq f := fun f => by
    simp only [vecSq, norm_neg]
  have b1 : vecSq (fun x => 4 * φ x) ≤ 16 * vecSq φ :=
    scale (fun _ => 4) 16 (by norm_num) fun _ _ => by norm_num
  have b2 : vecSq (fun x => -∑ y, hopping N x y * φ y) ≤ 16 * vecSq φ :=
    (neg _).le.trans (square_vecSq_hop φ)
  have b3 : vecSq (fun x => ((p.h ^ 2 * p.V x : ℝ) : ℂ) * φ x) ≤ 25 * Cg ^ 2 * k * vecSq φ := by
    refine scale _ _ (by positivity) fun x hx => ?_
    obtain ⟨m, -, hm⟩ := reg x hx
    have h1 := guard_site hh hh1 hsq.guard.small
      (show x ∈ p.regionOf Finset.univ from ⟨m, Finset.mem_univ _, hm⟩)
    have h2 : 5 * Cg * Real.sqrt (k / r) * p.h ≤ 5 * Cg * Real.sqrt k := by
      calc _ ≤ 5 * Cg * Real.sqrt (k / r) * 1 := by gcongr
        _ = 5 * Cg * Real.sqrt (k / r) := mul_one _
        _ ≤ _ := by
            gcongr
            exact div_le_self (by linarith) hsq.range.1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.h)]
    calc _ ≤ (5 * Cg * Real.sqrt k) ^ 2 := by
          have := h1.trans h2
          gcongr
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          ring
  have b4 : vecSq (fun x => -(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * φ x)) ≤ 1 * vecSq φ := by
    refine (neg _).le.trans (scale (fun _ => ((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I) 1 zero_le_one
      fun x _ => ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine pow_le_one₀ (by positivity) ?_
    calc ε * p.h ^ 2 ≤ 1 * 1 := mul_le_mul hε1 (pow_le_one₀ hh.le hh1) (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have b5 : vecSq (fun x => z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * ∑ y, (p.o y : ℂ) * φ y) ≤
      C ^ 4 * vecSq φ := by
    obtain ⟨_, ho⟩ := hp.read_o
    have h1 := upper p.o ho.mass
    have h2 : ‖∑ y, (p.o y : ℂ) * φ y‖ ^ 2 ≤ (∑ y, p.o y ^ 2) * vecSq φ := by
      have a1 : ‖∑ y, (p.o y : ℂ) * φ y‖ ≤ ∑ y, |p.o y| * ‖φ y‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      refine (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans
        ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
      simp only [sq_abs, vecSq]
    have h3 : ‖z₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz₀
    have e : (fun x => z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * ∑ y, (p.o y : ℂ) * φ y) =
        fun x => z₀ * (∑ y, (p.o y : ℂ) * φ y) * ((p.h ^ 4 * p.o x : ℝ) : ℂ) :=
      funext fun x => by ring
    have h4 := sq0 p.o
    rw [e, square_vecSq_smul, norm_mul, mul_pow]
    calc _ ≤ 1 * ((∑ y, p.o y ^ 2) * vecSq φ) * ∑ x, (p.h ^ 4 * p.o x) ^ 2 := by gcongr
      _ = (p.h ^ 4 * ∑ y, p.o y ^ 2) ^ 2 * vecSq φ := by
          simp only [mul_pow, ← Finset.mul_sum]
          ring
      _ ≤ (C ^ 2) ^ 2 * vecSq φ := by
          have : 0 ≤ p.h ^ 4 * ∑ y, p.o y ^ 2 := by positivity
          gcongr
      _ = _ := by ring
  have col : ∀ (a : ℂ) m, m ∈ T → vecSq (fun x => (z m * a) * (p.colsOf T x m : ℂ)) ≤
      C ^ 2 * ‖a‖ ^ 2 := fun a m hm => by
    have h1 := upper (p.e m) (hp.read m).mass
    have h2 : ‖z m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz m)
    have h3 := sq0 (p.e m)
    have e : ∑ x, p.colsOf T x m ^ 2 = p.h ^ 4 * ∑ x, p.e m x ^ 2 := by
      simp only [Patch.colsOf, Matrix.of_apply, ite_eq_left hm, mul_pow, ← Finset.mul_sum]
      ring
    rw [square_vecSq_smul, e, norm_mul, mul_pow]
    calc _ ≤ 1 * ‖a‖ ^ 2 * C ^ 2 := by gcongr
      _ = _ := by ring
  have b6 : vecSq (fun x => ∑ m, (p.colsOf T x m : ℂ) * (z m * ∑ y, (p.colsOf T y m : ℂ) * φ y)) ≤
      2 * C ^ 2 * v := by
    have e : (fun x => ∑ m, (p.colsOf T x m : ℂ) * (z m * ∑ y, (p.colsOf T y m : ℂ) * φ y)) =
        fun x => (z i * c 0) * (p.colsOf T x i : ℂ) + (z j * c 1) * (p.colsOf T x j : ℂ) := by
      funext x
      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun m _ hm => ?_, Finset.sum_pair hij,
        read_i, read_j, mul_comm, mul_comm (p.colsOf T x j : ℂ)]
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [read_ne m hm.1 hm.2, mul_zero, mul_zero]
    rw [e, hv']
    linarith [square_vecSq_add (fun x => (z i * c 0) * (p.colsOf T x i : ℂ))
      fun x => (z j * c 1) * (p.colsOf T x j : ℂ), col (c 0) i hiT, col (c 1) j hjT]
  -- the sum
  have total : vecSq (Matrix.mulVec (arrA (p.matOf ε Z) (p.colsOf T) z) φ) ≤
      (136 + 200 * Cg ^ 2 * k + 8 * C ^ 4) * vecSq φ + 16 * C ^ 2 * v := by
    refine (le_of_eq (congrArg vecSq (funext (square_apply_supp p hZ ε z φ reg)))).trans ?_
    refine (square_vecSq_add _ _).trans ?_
    have d1 := square_vecSq_add (fun x => 4 * φ x) fun x => -∑ y, hopping N x y * φ y
    have d2 := square_vecSq_add
      (fun x => ((p.h ^ 2 * p.V x : ℝ) : ℂ) * φ x + -(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * φ x))
      fun x => z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * (∑ y, (p.o y : ℂ) * φ y) +
        ∑ m, (p.colsOf T x m : ℂ) * (z m * ∑ y, (p.colsOf T y m : ℂ) * φ y)
    have d3 := square_vecSq_add (fun x => ((p.h ^ 2 * p.V x : ℝ) : ℂ) * φ x)
      fun x => -(((ε * p.h ^ 2 : ℝ) : ℂ) * Complex.I * φ x)
    have d4 := square_vecSq_add
      (fun x => z₀ * ((p.h ^ 4 * p.o x : ℝ) : ℂ) * ∑ y, (p.o y : ℂ) * φ y)
      fun x => ∑ m, (p.colsOf T x m : ℂ) * (z m * ∑ y, (p.colsOf T y m : ℂ) * φ y)
    linarith
  refine total.trans ?_
  have hi : 1 ≤ p.h⁻¹ := (one_le_inv₀ hh).2 hh1
  have hi2 : 1 ≤ p.h⁻¹ ^ 2 := one_le_pow₀ hi
  have mesh : p.h⁻¹ ^ 2 ≤ Real.exp (2 * Cn * k) := by
    have h1 : p.h⁻¹ ≤ Real.exp (Cn * k) := by
      rw [← neg_neg (Cn * k), Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hsq.mesh
    calc _ ≤ Real.exp (Cn * k) ^ 2 := by gcongr
      _ = _ := by
          rw [← Real.exp_natCast_mul]
          exact congrArg Real.exp (by push_cast; ring)
  calc _ ≤ (136 * k + 200 * Cg ^ 2 * k + 8 * C ^ 4 * k) * (8 * C ^ 2 * p.h⁻¹ ^ 2 * v) +
        16 * C ^ 2 * (k * p.h⁻¹ ^ 2) * v := by
        have g1 : 1 ≤ k * p.h⁻¹ ^ 2 := one_le_mul_of_one_le_of_one_le hk1 hi2
        have g2 : 136 + 200 * Cg ^ 2 * k + 8 * C ^ 4 ≤
            136 * k + 200 * Cg ^ 2 * k + 8 * C ^ 4 * k := by
          have : 8 * C ^ 4 ≤ 8 * C ^ 4 * k := le_mul_of_one_le_right (by positivity) hk1
          linarith
        refine add_le_add (mul_le_mul g2 size hφ0 (by positivity)) ?_
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) g1) hv0
    _ = A * k * p.h⁻¹ ^ 2 * v := by rw [hA]; ring
    _ ≤ Real.exp (A * k) * Real.exp (2 * Cn * k) * v := by
        have g : A * k ≤ Real.exp (A * k) := by linarith [Real.add_one_le_exp (A * k)]
        gcongr
    _ = _ := by
        rw [← Real.exp_add, hv]
        exact congrArg (fun t => Real.exp t * vecSq c) (by ring)

end AndersonEdge.Readings
