module

public import AndersonEdge.Pins.ArrayMoment
public import AndersonEdge.Readings.Reconstruct
public import AndersonEdge.Screen.Basic

/-!
# The current of a piece in terms of near pairs

A piece of the cut, §51.3 [sub:screen-3], expanded in the pair currents of the readings at small
distance, by (49.4) [eq:P68] in the fine regime and directly in the literal regime.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge.Screen

open Pins Readings Anderson2D.Boundary

/-! ### Cells and radii -/

section Geometry

variable {N : ℕ} [NeZero N] {κ : Type*}

private lemma expand_cyc (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma expand_torus (x y : Site N) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, expand_cyc, expand_cyc]

omit [NeZero N] in
private lemma expand_comm (h : ℝ) (x y : Site N) : sdist h x y = sdist h y x := by
  simp only [sdist, torusDist, cyclicDist, min_comm]

private lemma expand_tri {h : ℝ} (hh : 0 < h) (x y z : Site N) :
    sdist h x z ≤ sdist h x y + sdist h y z := by
  have key : ∀ a b c : ZMod N, (a - c).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := fun a b c => by
    have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h1 := key x.1 y.1 z.1
  have h2 := key x.2 y.2 z.2
  have h3 : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [expand_torus]
    omega
  have h4 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by exact_mod_cast h3
  simp only [sdist]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h4 hh.le

/-- The two ends of a bond are at distance at most `h`. -/
private lemma expand_step {h : ℝ} (hh : 0 < h) {d : Site N} (hd : d = (1, 0) ∨ d = (0, 1))
    (x : Site N) : sdist h x (x + d) ≤ h := by
  have h1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod N).trans_le (Nat.mod_le _ _))
  have h2 : (-1 : ZMod N).valMinAbs.natAbs ≤ 1 := by rwa [ZMod.natAbs_valMinAbs_neg]
  have a : torusDist x (x + d) ≤ 1 := by
    rcases hd with rfl | rfl <;> simpa [expand_torus] using by assumption
  have b : (torusDist x (x + d) : ℝ) ≤ 1 := by exact_mod_cast a
  rw [sdist]
  exact mul_le_of_le_one_right hh.le b

omit [NeZero N] in
/-- Two sites of a rectangle of scale `ρ` are at distance at most `C ρ`. -/
private lemma expand_diam {h ρ C : ℝ} (hh : 0 < h) {Q : Finset (Site N)} (hQ : IsBox h ρ C Q)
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
  simp only [Packet.latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx hy
  obtain ⟨i, ⟨i1, i2⟩, rfl⟩ := hx
  obtain ⟨j, ⟨j1, j2⟩, rfl⟩ := hy
  have h1 : (cyclicDist (a.1 + (i.1 : ZMod N)) (a.1 + (j.1 : ZMod N)) : ℝ) ≤ m₁ := by
    exact_mod_cast key a.1 _ _ _ i1 j1
  have h2 : (cyclicDist (a.2 + (i.2 : ZMod N)) (a.2 + (j.2 : ZMod N)) : ℝ) ≤ m₂ := by
    exact_mod_cast key a.2 _ _ _ i2 j2
  rw [sdist, torusDist, Nat.cast_max, mul_max_of_nonneg _ _ hh.le]
  exact max_le ((mul_le_mul_of_nonneg_left h1 hh.le).trans u1)
    ((mul_le_mul_of_nonneg_left h2 hh.le).trans u2)

private lemma expand_mem_ring [Fintype κ] {p : Patch N κ} {R₁ R : ℝ} {l : κ} :
    l ∈ p.cellsRing R₁ R ↔ ∀ x ∈ p.cell l, R₁ ≤ p.radOf x ∧ p.radOf x ≤ R := by
  classical
  rw [Patch.cellsRing, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- The sites with radius between `45 √u` and `54 √u` are at distance at least `√u` from the
complement of the cells between `40 √u` and `56 √u`. -/
private lemma expand_away [Fintype κ] {C Cg Cn u : ℝ} {p : Patch N κ}
    (hp : IsSquare C Cg Cn u u p) (hC : 0 ≤ C) (hu : C ≤ Real.sqrt u) {x : Site N}
    (h1 : 45 * Real.sqrt u ≤ p.radOf x) (h2 : p.radOf x ≤ 54 * Real.sqrt u) :
    x ∈ p.awayFrom (p.regionOf (p.cellsRing (40 * Real.sqrt u) (56 * Real.sqrt u)))ᶜ
      (Real.sqrt u) := by
  have hh := hp.patch.mesh_pos
  have L0 := Real.sqrt_nonneg u
  have rad : ∀ y z : Site N, p.radOf y ≤ sdist p.h y z + p.radOf z := fun y z =>
    expand_tri hh y z 0
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  have a1 := rad x y
  have a2 := rad y x
  rw [expand_comm] at a2
  obtain ⟨l, -, hl⟩ := hp.lower y (by linarith)
  refine hy ⟨l, expand_mem_ring.2 fun z hz => ?_, hl⟩
  have d : sdist p.h y z ≤ Real.sqrt u := (expand_diam hh (hp.patch.box l) hl hz).trans
    ((mul_le_of_le_one_right hC hp.patch.scale_le).trans hu)
  have b1 := rad y z
  have b2 := rad z y
  rw [expand_comm] at b2
  constructor <;> linarith

private lemma expand_patch_mono {C η η' : ℝ} {p : Patch N κ} (h : IsPatch C η p) (hη : η ≤ η') :
    IsPatch C η' p :=
  ⟨h.mesh_pos, h.mesh_le, h.scale_le, h.side, h.box, h.disj,
    fun l => ⟨(h.read l).toIsBump, (h.read l).total.trans hη, (h.read l).margin⟩,
    h.read_o.imp fun _ e => ⟨e.toIsBump, e.total.trans hη, e.margin⟩, h.room⟩

private lemma expand_guard_mono {C m₀ h : ℝ} {S S' : Set (Site N)} {V : Site N → ℝ}
    (hS : S' ⊆ S) (hg : GuardOK C m₀ h S V) : GuardOK C m₀ h S' V := by
  have key : ∀ f : Site N → ℝ, Packet.SuppIn S' f → Packet.SuppIn S f := fun f hf x hx =>
    hf x fun h' => hx (hS h')
  exact ⟨fun s h1 h2 a f hf => hg.small s h1 h2 a f fun x hx => hf x fun h' => hx ⟨hS h'.1, h'.2⟩,
    fun f hf => hg.lower f (key f hf), fun f g hf hg' => hg.upper f g (key f hf) (key g hg')⟩

/-- The equation without central term and forcing passes to fewer cells, with the same
multipliers. -/
private lemma expand_restrict {C η ε : ℝ} {p : Patch N κ} (hp : IsPatch C η p) {S T : Finset κ}
    (hS : S ⊆ T) {v : Site N → ℂ} (hv : p.SolvesCells T ε 0 v 0) : p.SolvesCells S ε 0 v 0 := by
  obtain ⟨a, ha⟩ := hv
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨l, hl, hxl⟩ := hx
  rw [ha x ⟨l, hS hl, hxl⟩]
  refine congrArg (_ + · + _) (Finset.sum_subset hS fun m _ hm => ?_).symm
  have h0 : p.e m x = 0 := by
    obtain ⟨Q, hQ, -, h1⟩ := (hp.read m).supp
    refine h1 x fun hx => ?_
    exact Finset.disjoint_left.1 (hp.disj l m fun e => hm (e ▸ hl)) hxl (hQ hx)
  rw [h0, Complex.ofReal_zero, mul_zero]

private lemma expand_mass_univ (h : ℝ) (v : Site N → ℂ) :
    massOn h Set.univ v = h ^ 2 * vecSq v := by
  simp only [massOn, Set.mem_univ, ite_true, vecSq]

end Geometry

/-! ### The size of the error -/

/-- The three errors of (49.4) [eq:P68] for large `u`: the boundary of the ring, the far pairs and
the height. -/
private lemma expand_large {K c C₃ D Cn : ℝ} (hK : 0 < K) (hc : 0 < c) : ∃ u₀ : ℝ, ∀ u : ℝ,
    u₀ ≤ u → ∀ Cs : ℝ, C₃ + D + 1 ≤ Cs →
      Real.exp (Cn * u * K) * Real.exp (-(c * u ^ (20.5 : ℝ))) + u ^ (20 * K) *
        (Real.exp (-(c * u ^ 2)) + Real.exp (-(Cs * u))) ≤ Real.exp (-((C₃ + D) * u)) := by
  obtain ⟨u₁, L⟩ := Filter.eventually_atTop.1
    (Real.isLittleO_log_id_atTop.bound (show 0 < (40 * K)⁻¹ by positivity))
  refine ⟨max u₁ (max 4 ((|Cn * K| + |C₃ + D| + 1) / c)), fun u hu Cs hCs => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨g1, g2, g3⟩ := hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  rw [div_le_iff₀ hc] at g3
  have a1 := le_abs_self (Cn * K)
  have a2 := le_abs_self (C₃ + D)
  have a3 := abs_nonneg (Cn * K)
  have big : (|Cn * K| + |C₃ + D| + 1) * u ≤ c * u ^ 2 := by nlinarith
  have hpow : u ^ 2 ≤ u ^ (20.5 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le u1 (by norm_num)
  have hlog : u ^ (20 * K) ≤ Real.exp (u / 2) := by
    have h1 := (Real.le_norm_self _).trans (L u g1)
    rw [id, Real.norm_of_nonneg u0.le, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    rw [Real.rpow_def_of_pos u0]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-((C₃ + D) * u) - u / 2) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  have t1 : Real.exp (Cn * u * K) * Real.exp (-(c * u ^ (20.5 : ℝ))) ≤ X := by
    rw [hX, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hpow hc.le
    nlinarith
  have t2 : u ^ (20 * K) * Real.exp (-(c * u ^ 2)) ≤ X := by
    refine (mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le).trans ?_
    rw [hX, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have t3 : u ^ (20 * K) * Real.exp (-(Cs * u)) ≤ X := by
    refine (mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le).trans ?_
    rw [hX, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have t4 : 3 * X ≤ Real.exp (-((C₃ + D) * u)) := by
    have h1 : 3 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have h2 : Real.exp (-((C₃ + D) * u)) = Real.exp (u / 2) * X := by
      rw [hX, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 X0.le
  rw [mul_add]
  linarith

/-! ### The expansion -/

/-- The fine regime: (49.4) [eq:P68] on the cells between the radii `40 √u` and `56 √u`. -/
theorem current_fine : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ K : ℝ, ∀ C₃ D : ℝ, 0 ≤ C₃ →
    0 ≤ D → ∃ C₄ : ℝ, ∀ Cs : ℝ, C₄ ≤ Cs → ∃ u₀ : ℝ, ∀ (u : ℝ) (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Patch N κ) (ι : Type) (mid : ι → Finset (Site N))
    (β₁ β₂ : Site N → ℝ), u₀ ≤ u → IsSquare C Cg Cn u u p → 8 * p.h ≤ p.ρ →
    IsPiece p.h p.ρ (Real.sqrt u) mid 0 β₁ β₂ →
    ∃ γ : κ → κ → ℝ, (∀ l m, |γ l m| ≤ u ^ K) ∧ (∀ l m, γ l m ≠ 0 → NearPair 1 u p l m) ∧
      ∀ (v : Site N → ℂ) (T : Finset κ), p.cellsRing (40 * Real.sqrt u) (56 * Real.sqrt u) ⊆ T →
        p.SolvesCells T (Real.exp (-(Cs * u))) 0 v 0 → vecSq v ≤ Real.exp (C₃ * u) →
        |bondCur β₁ β₂ v| ≤ (∑ l, ∑ m, |γ l m| *
          |(star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im|) + Real.exp (-(D * u)) := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨c₁, c, K, hc₁, hc, hK, H⟩ := current_pairs C Cg hC hCg
  refine ⟨20 * K, fun C₃ D hC₃ hD => ⟨C₃ + D + 1, fun Cs hCs => ?_⟩⟩
  obtain ⟨u₁, L⟩ := expand_large (C₃ := C₃) (D := D) (Cn := Cn) hK hc
  refine ⟨max u₁ (max 2 (max c₁⁻¹ (max (C ^ 2) ((1000 * K) ^ 2)))), ?_⟩
  intro u N _ κ _ _ p ι mid β₁ β₂ hu hp h8 hβ
  simp only [max_le_iff] at hu
  obtain ⟨g1, g2, g3, g4, g5⟩ := hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have hP := hp.patch
  have hh := hP.mesh_pos
  have hh1 : p.h ≤ 1 := hP.mesh_le.trans hP.scale_le
  have hC0 : 0 ≤ C := by linarith
  have hCu : C ≤ Real.sqrt u := Real.le_sqrt_of_sq_le g4
  have hKu : 1000 * K ≤ Real.sqrt u := Real.le_sqrt_of_sq_le g5
  have L0 : 0 < Real.sqrt u := Real.sqrt_pos.2 u0
  have hρu : p.ρ = u ^ (-20 : ℝ) := by
    rcases hp.regime with h | h
    · exact h.1
    · rw [h.1.scale] at h8
      linarith
  have hρ : 0 < p.ρ := hh.trans_le hP.mesh_le
  obtain ⟨S, hS⟩ : ∃ S, S = p.cellsRing (40 * Real.sqrt u) (56 * Real.sqrt u) := ⟨_, rfl⟩
  have away : ∀ x, 45 * Real.sqrt u ≤ p.radOf x ∧ p.radOf x ≤ 54 * Real.sqrt u →
      x ∈ p.awayFrom (p.regionOf S)ᶜ (Real.sqrt u) := fun x hx =>
    hS ▸ expand_away hp hC0 hCu hx.1 hx.2
  have hguard : GuardOK Cg 1 p.h (p.regionOf S) p.V := by
    have h1 := hp.guard
    rw [div_self u0.ne', Real.sqrt_one] at h1
    refine expand_guard_mono (fun x hx => ?_) h1
    obtain ⟨l, -, hl⟩ := hx
    exact ⟨l, Finset.mem_univ _, hl⟩
  have hη : u⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos g2
  have hsmall : 1 * p.ρ ≤ c₁ := by
    rw [one_mul, hρu]
    calc u ^ (-20 : ℝ) ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le u1 (by norm_num)
      _ ≤ c₁ := by
          rw [Real.rpow_neg_one]
          exact inv_le_of_inv_le₀ hc₁ g3
  have hB : K * (1000 / Real.sqrt u) ≤ 1 := by
    rw [mul_div_assoc', div_le_one L0]
    linarith
  have hρK : p.ρ ^ (-K) = u ^ (20 * K) := by
    rw [hρu, ← Real.rpow_mul u0.le]
    exact congrArg (u ^ ·) (by ring)
  obtain ⟨γ, G1, G2, G3⟩ := H N κ p 1 S (expand_patch_mono hP hη) le_rfl hguard hsmall
    (Real.sqrt u) (p.ρ * u ^ 2) (1000 / Real.sqrt u) β₁ β₂ L0.le (by positivity) (by positivity)
    (fun x => by
      have h1 := hβ.slope h8 x
      rw [show p.h * (1000 / Real.sqrt u) = 1000 * p.h / Real.sqrt u by ring]
      exact h1)
    (fun x hx => ⟨away _ (hβ.radius₁ x hx _ (Or.inl rfl)), away _ (hβ.radius₁ x hx _ (Or.inr rfl))⟩)
    (fun x hx => ⟨away _ (hβ.radius₂ x hx _ (Or.inl rfl)), away _ (hβ.radius₂ x hx _ (Or.inr rfl))⟩)
  refine ⟨fun l m => if l ∈ S ∧ m ∈ S then γ l m else 0, fun l m => ?_, fun l m hlm => ?_, ?_⟩
  · have h1 : |γ l m| ≤ u ^ (20 * K) := (G1 l m).trans <| by
      rw [hρK, mul_right_comm]
      exact mul_le_of_le_one_left (Real.rpow_nonneg u0.le _) hB
    beta_reduce
    split_ifs
    · exact h1
    · rw [abs_zero]
      exact Real.rpow_nonneg u0.le _
  · beta_reduce at hlm
    split_ifs at hlm with hm
    · obtain ⟨h1, h2⟩ := G2 l m hlm
      refine ⟨h1, hS ▸ hm, by rwa [one_mul], fun hl => ?_⟩
      rw [hl.scale] at h8
      linarith
    · exact absurd rfl hlm
  intro v T hT hv hcap
  have hCs0 : 0 ≤ Cs := by linarith
  have key := G3 (Real.exp (-(Cs * u))) v (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (expand_restrict hP (hS ▸ hT) hv)
  -- the error
  have err : K * (1000 / Real.sqrt u) * (p.h ^ (-K) * Real.exp (-(c * Real.sqrt u / p.ρ)) +
      p.ρ ^ (-K) * (Real.exp (-(c * (p.ρ * u ^ 2) / p.ρ)) + Real.exp (-(Cs * u)))) *
        massOn p.h Set.univ v ≤ Real.exp (-(D * u)) := by
    have e1 : c * Real.sqrt u / p.ρ = c * u ^ (20.5 : ℝ) := by
      rw [hρu, Real.rpow_neg u0.le, div_inv_eq_mul, Real.sqrt_eq_rpow, mul_assoc,
        ← Real.rpow_add u0]
      norm_num
    have e2 : c * (p.ρ * u ^ 2) / p.ρ = c * u ^ 2 := by
      field_simp
    have e3 : p.h ^ (-K) ≤ Real.exp (Cn * u * K) := by
      rw [Real.rpow_neg hh.le, ← Real.inv_rpow hh.le, Real.exp_mul]
      refine Real.rpow_le_rpow (inv_nonneg.2 hh.le) ?_ hK.le
      rw [← neg_neg (Cn * u), Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hp.mesh
    have V0 : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e4 : massOn p.h Set.univ v ≤ Real.exp (C₃ * u) := by
      rw [expand_mass_univ]
      exact (mul_le_of_le_one_left V0 (pow_le_one₀ hh.le hh1)).trans hcap
    have M0 : 0 ≤ massOn p.h Set.univ v := by
      rw [expand_mass_univ]
      positivity
    have P0 := Real.rpow_nonneg hh.le (-K)
    have P1 := Real.rpow_nonneg u0.le (20 * K)
    rw [e1, e2, hρK]
    calc _ ≤ 1 * Real.exp (-((C₃ + D) * u)) * Real.exp (C₃ * u) := by
          refine mul_le_mul (mul_le_mul hB ((add_le_add_left (mul_le_mul_of_nonneg_right e3
            (Real.exp_pos _).le) _).trans (L u g1 Cs hCs)) (by positivity) zero_le_one) e4 M0
            (by positivity)
      _ = _ := by
          rw [one_mul, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
  have sum : |∑ l ∈ S, ∑ m ∈ S, γ l m * (star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im| ≤
      ∑ l, ∑ m, |if l ∈ S ∧ m ∈ S then γ l m else 0| *
        |(star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l hl => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun l _ _ =>
        Finset.sum_nonneg fun m _ => by positivity))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun m _ _ => by positivity))
    rw [ite_eq_left ⟨hl, hm⟩, abs_mul]
  have tri := abs_sub_abs_le_abs_sub (bondCur β₁ β₂ v)
    (∑ l ∈ S, ∑ m ∈ S, γ l m * (star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im)
  have key' := key.trans err
  rw [bondCur] at tri ⊢
  linarith

/-- The bonds in one direction as pairs of cells, when the cells are the sites. -/
private lemma expand_bonds {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] {y : κ → Site N}
    (hy : Function.Injective y) (d : Site N) {β : Site N → ℝ}
    (h1 : ∀ x, β x ≠ 0 → (∃ l, y l = x) ∧ ∃ m, y m = x + d) (F : Site N → Site N → ℝ) :
    ∑ x, β x * F x (x + d) =
      ∑ l, ∑ m, (if y m = y l + d then β (y l) else 0) * F (y l) (y m) := by
  symm
  refine Fintype.sum_of_injective y hy _ _ (fun x hx => ?_) fun l => ?_
  · have h0 : β x = 0 := by
      by_contra h
      exact hx (h1 x h).1
    rw [h0, zero_mul]
  · by_cases h : β (y l) = 0
    · simp [h]
    · obtain ⟨m, hm⟩ := (h1 _ h).2
      rw [Finset.sum_eq_single m (fun m' _ hne => ?_) fun h' => absurd (Finset.mem_univ m) h',
        ite_eq_left hm, hm]
      rw [ite_eq_right fun h' => hne (hy (h'.trans hm.symm)), zero_mul]

/-- The reading of a cell in the literal regime is the value at its site. -/
private lemma expand_value {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) {e : Site N → ℝ} {y : Site N}
    (he : ∀ x, e x = if x = y then (h ^ 2)⁻¹ else 0) (v : Site N → ℂ) : pairC h e v = v y := by
  rw [pairC, Finset.sum_eq_single y (fun x _ hx => by rw [he, ite_eq_right hx]; simp)
    fun h' => absurd (Finset.mem_univ y) h', he, ite_eq_left rfl]
  have : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  push_cast
  field_simp

/-- Two sites joined by a bond are neighbours. -/
private lemma expand_hop {N : ℕ} [NeZero N] {d : Site N} (hd : d = (1, 0) ∨ d = (0, 1))
    (x : Site N) : hopping N x (x + d) ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp only [hopping, Matrix.of_apply, Complex.add_re, Complex.zero_re] at this
  rcases hd with rfl | rfl <;> split_ifs at this <;> norm_num at *

/-- The literal regime: the bonds are pairs of neighbouring readings. -/
theorem current_literal {N : ℕ} [NeZero N] {κ : Type} [Fintype κ] {p : Patch N κ}
    {C Cg Cn u : ℝ} (hu : 4 ≤ u) (hp : IsSquare C Cg Cn u u p) (hl : p.IsLiteral) {ι : Type}
    {mid : ι → Finset (Site N)} {β₁ β₂ : Site N → ℝ}
    (hβ : IsPiece p.h p.ρ (Real.sqrt u) mid 0 β₁ β₂) :
    ∃ γ : κ → κ → ℝ, (∀ l m, |γ l m| ≤ 2) ∧ (∀ l m, γ l m ≠ 0 → NearPair 1 u p l m) ∧
      ∀ v : Site N → ℂ, |bondCur β₁ β₂ v| ≤ ∑ l, ∑ m, |γ l m| *
        |(star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im| := by
  obtain ⟨y, y1, y2, -⟩ := hl.site
  have hP := hp.patch
  have hh := hP.mesh_pos
  have hh1 : p.h ≤ 1 := hP.mesh_le.trans hP.scale_le
  have u1 : 1 ≤ u := by linarith
  have L1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 u1
  have hy : Function.Injective y := fun l m h => by
    by_contra hne
    have h1 := hP.disj l m hne
    rw [y1, y1, h, Finset.disjoint_self_iff_empty] at h1
    exact (Finset.singleton_nonempty _).ne_empty h1
  have cov : ∀ x, 45 * Real.sqrt u ≤ sdist p.h x 0 ∧ sdist p.h x 0 ≤ 54 * Real.sqrt u →
      ∃ l, y l = x := fun x hx => by
    have h1 : p.radOf x ≤ 75 * Real.sqrt u := by
      rw [Patch.radOf]
      linarith [hx.2]
    obtain ⟨l, -, h2⟩ := hp.lower x h1
    rw [y1, Finset.mem_singleton] at h2
    exact ⟨l, h2.symm⟩
  have hN : (1 : ZMod N) ≠ 0 := by
    have h1 : (1 : ℝ) < N := by
      have h2 := hp.room
      have h3 : p.h * N ≤ 1 * N := mul_le_mul_of_nonneg_right hh1 (Nat.cast_nonneg N)
      linarith
    have : Fact (1 < N) := ⟨by exact_mod_cast h1⟩
    exact one_ne_zero
  -- a bond gives a near pair
  have near : ∀ (β : Site N → ℝ) (d : Site N), d = (1, 0) ∨ d = (0, 1) →
      (∀ x, β x ≠ 0 → ∀ z, z = x ∨ z = x + d →
        45 * Real.sqrt u ≤ sdist p.h z 0 ∧ sdist p.h z 0 ≤ 54 * Real.sqrt u) →
      ∀ l m, (if y m = y l + d then β (y l) else 0) ≠ 0 → NearPair 1 u p l m := by
    intro β d hd hr l m hlm
    split_ifs at hlm with hm
    · have ring : ∀ i, (45 * Real.sqrt u ≤ sdist p.h (y i) 0 ∧ sdist p.h (y i) 0 ≤
          54 * Real.sqrt u) → i ∈ p.cellsRing (40 * Real.sqrt u) (56 * Real.sqrt u) := by
        intro i hi
        refine expand_mem_ring.2 fun x hx => ?_
        rw [y1, Finset.mem_singleton] at hx
        rw [Patch.radOf, hx]
        constructor <;> linarith [hi.1, hi.2]
      have ml : y l ∈ p.cell l := by rw [y1]; exact Finset.mem_singleton_self _
      have mm : y l + d ∈ p.cell m := by rw [y1, hm]; exact Finset.mem_singleton_self _
      refine ⟨fun h => ?_, ⟨ring l (hr _ hlm _ (Or.inl rfl)), ring m (hr _ hlm _ (Or.inr hm))⟩,
        ⟨_, ml, _, mm, ?_⟩, fun _ => ⟨_, ml, _, mm, expand_hop hd _⟩⟩
      · rw [h, left_eq_add] at hm
        rcases hd with rfl | rfl
        · exact hN (Prod.ext_iff.1 hm).1
        · exact hN (Prod.ext_iff.1 hm).2
      · refine (expand_step hh hd _).trans ?_
        rw [one_mul, hl.scale]
        exact le_mul_of_one_le_right hh.le (one_le_pow₀ u1)
    · exact absurd rfl hlm
  have n1 := near β₁ (1, 0) (Or.inl rfl) hβ.radius₁
  have n2 := near β₂ (0, 1) (Or.inr rfl) hβ.radius₂
  refine ⟨fun l m => (if y m = y l + (1, 0) then β₁ (y l) else 0) +
    if y m = y l + (0, 1) then β₂ (y l) else 0, fun l m => ?_, fun l m hlm => ?_, fun v => ?_⟩
  · have h1 : ∀ (P : Prop) [Decidable P] (a : ℝ), |a| ≤ 1 → |if P then a else 0| ≤ 1 := by
      intro P _ a ha
      split_ifs
      · exact ha
      · rw [abs_zero]
        exact zero_le_one
    refine (abs_add_le _ _).trans ?_
    linarith [h1 (y m = y l + (1, 0)) _ (hβ.size (y l)).1,
      h1 (y m = y l + (0, 1)) _ (hβ.size (y l)).2]
  · by_cases h1 : (if y m = y l + (1, 0) then β₁ (y l) else 0) = 0
    · refine n2 l m fun h2 => hlm ?_
      beta_reduce
      rw [h1, h2, add_zero]
    · exact n1 l m h1
  · have val : ∀ l, pairC p.h (p.e l) v = v (y l) := fun l => expand_value hh.ne' (y2 l) v
    have e : bondCur β₁ β₂ v = ∑ l, ∑ m, ((if y m = y l + (1, 0) then β₁ (y l) else 0) +
        if y m = y l + (0, 1) then β₂ (y l) else 0) * (star (v (y l)) * v (y m)).im := by
      rw [bondCur, Finset.sum_add_distrib,
        expand_bonds hy (1, 0) (fun x hx => ⟨cov _ (hβ.radius₁ x hx _ (Or.inl rfl)),
          cov _ (hβ.radius₁ x hx _ (Or.inr rfl))⟩) fun a b => (star (v a) * v b).im,
        expand_bonds hy (0, 1) (fun x hx => ⟨cov _ (hβ.radius₂ x hx _ (Or.inl rfl)),
          cov _ (hβ.radius₂ x hx _ (Or.inr rfl))⟩) fun a b => (star (v a) * v b).im]
      simp only [← Finset.sum_add_distrib, add_mul]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_))
    rw [abs_mul, val, val]

/-- Both regimes, for the response of the first array at real pins. -/
theorem reading_current : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ K : ℝ, ∀ C₃ D : ℝ, 0 ≤ C₃ →
    0 ≤ D → ∃ C₄ : ℝ, ∀ Cs : ℝ, C₄ ≤ Cs → ∃ u₀ : ℝ, ∀ (u : ℝ) (N : ℕ) [NeZero N] (κ : Type)
    [Fintype κ] [DecidableEq κ] (p : Patch N κ) (ι : Type) (mid : ι → Finset (Site N))
    (β₁ β₂ : Site N → ℝ), u₀ ≤ u → IsSquare C Cg Cn u u p →
    IsPiece p.h p.ρ (Real.sqrt u) mid 0 β₁ β₂ →
    ∃ γ : κ → κ → ℝ, (∀ l m, |γ l m| ≤ u ^ K) ∧ (∀ l m, γ l m ≠ 0 → NearPair 1 u p l m) ∧
      ∀ (Z : Matrix (Site N) (Site N) ℂ) (q : Site N → ℂ) (t : κ → ℝ),
        let T := p.cellsRing (20 * Real.sqrt u) (76 * Real.sqrt u)
        let A := p.matOf (Real.exp (-(Cs * u))) Z
        let v := arrG A (p.colsOf T) (pinC t) *ᵥ q
        p.IsExt T 0 Z → (∀ x, p.radOf x < 80 * Real.sqrt u → q x = 0) →
        vecSq v ≤ Real.exp (C₃ * u) →
        |bondCur β₁ β₂ v| ≤ (∑ l, ∑ m, |γ l m| *
          |(star (arrR A (p.colsOf T) (pinC t) q l) * arrR A (p.colsOf T) (pinC t) q m).im|) +
            Real.exp (-(D * u)) := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨K, H⟩ := current_fine C Cg Cn hC hCg hCn
  refine ⟨max K 1, fun C₃ D hC₃ hD => ?_⟩
  obtain ⟨C₄, H⟩ := H C₃ D hC₃ hD
  refine ⟨C₄, fun Cs hCs => ?_⟩
  obtain ⟨u₁, H⟩ := H Cs hCs
  refine ⟨max u₁ 8, ?_⟩
  intro u N _ κ _ _ p ι mid β₁ β₂ hu hp hβ
  simp only [max_le_iff] at hu
  obtain ⟨g1, g2⟩ := hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have L0 : 0 < Real.sqrt u := Real.sqrt_pos.2 u0
  -- both regimes, for the readings
  have main : ∃ γ : κ → κ → ℝ, (∀ l m, |γ l m| ≤ u ^ max K 1) ∧
      (∀ l m, γ l m ≠ 0 → NearPair 1 u p l m) ∧ ∀ (v : Site N → ℂ) (T : Finset κ),
        p.cellsRing (40 * Real.sqrt u) (56 * Real.sqrt u) ⊆ T →
        p.SolvesCells T (Real.exp (-(Cs * u))) 0 v 0 → vecSq v ≤ Real.exp (C₃ * u) →
        |bondCur β₁ β₂ v| ≤ (∑ l, ∑ m, |γ l m| *
          |(star (pairC p.h (p.e l) v) * pairC p.h (p.e m) v).im|) + Real.exp (-(D * u)) := by
    rcases hp.regime with ⟨h1, h2⟩ | ⟨hl, -⟩
    · have h8 : 8 * p.h ≤ p.ρ := by
        have h3 : u ^ (-20 : ℝ) = u * u ^ (-21 : ℝ) := by
          rw [← Real.rpow_one_add' u0.le (by norm_num)]
          norm_num
        rw [h1, h3]
        exact mul_le_mul g2 h2 hp.patch.mesh_pos.le u0.le
      obtain ⟨γ, G1, G2, G3⟩ := H u N κ p ι mid β₁ β₂ g1 hp h8 hβ
      exact ⟨γ, fun l m => (G1 l m).trans
        (Real.rpow_le_rpow_of_exponent_le u1 (le_max_left _ _)), G2, G3⟩
    · obtain ⟨γ, G1, G2, G3⟩ := current_literal (by linarith) hp hl hβ
      refine ⟨γ, fun l m => (G1 l m).trans ?_, G2, fun v _ _ _ _ =>
        (G3 v).trans (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
      calc (2 : ℝ) ≤ u ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le u1 (le_max_right _ _)
  obtain ⟨γ, G1, G2, G3⟩ := main
  refine ⟨γ, G1, G2, ?_⟩
  intro Z q t T A v hZ hq hcap
  have hT : p.cellsRing (40 * Real.sqrt u) (56 * Real.sqrt u) ⊆ T := fun l hl =>
    expand_mem_ring.2 fun x hx => by
      have h1 := expand_mem_ring.1 hl x hx
      constructor <;> linarith [h1.1, h1.2]
  have hq0 : ∀ x ∈ p.regionOf T, q x = 0 := fun x hx => by
    obtain ⟨l, hl, hxl⟩ := hx
    exact hq x (by linarith [(expand_mem_ring.1 hl x hxl).2])
  obtain ⟨s1, s2⟩ := (ext_solves hp.patch (Real.exp_pos (-(Cs * u))) hZ).2 (pinC t) q
    (fun l => by rw [pinC, Complex.ofReal_im]) (Or.inl hq0)
  refine (G3 v T hT s1 hcap).trans (le_of_eq (congrArg (· + _) ?_))
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases h : γ l m = 0
  · rw [h, abs_zero, zero_mul, zero_mul]
  · have h1 := (G2 l m h).radii
    rw [s2 l (hT h1.1), s2 m (hT h1.2)]

end AndersonEdge.Screen
