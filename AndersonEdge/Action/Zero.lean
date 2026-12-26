module

public import AndersonEdge.Action.Compact
public import AndersonEdge.Action.Interp
public import AndersonEdge.Gs.Lemma14

/-!
# Lemma 14

Continuity of `I_h(τ)` for `0 ≤ h ≤ 1` and the convergence of minimizing sequences when the mesh
converges, to a positive limit or to zero.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace AndersonEdge

open MeasureTheory
open scoped ENNReal

/-! ### Comparison of the step functions with functions in `H¹` -/

/-- The `p`-th power of the norm in `L^p`, for a natural number `p`. -/
private lemma actZero_norm_pow {p : ℕ} (hp : p ≠ 0) {w : ℝ × ℝ → ℂ} (hw : MemLp w p) :
    (eLpNorm w p).toReal ^ p = ∫ x, ‖w x‖ ^ p := by
  have h0 : 0 ≤ ∫ x, ‖w x‖ ^ p := integral_nonneg fun _ => by positivity
  rw [hw.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp) (ENNReal.natCast_ne_top p)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), Real.rpow_inv_natCast_pow h0 hp]

/-- If `‖u - v‖_p → 0` and `‖v‖_p` is bounded below, the quotient of the integrals of `|u|^p` and
`|v|^p` tends to one. -/
private lemma actZero_ratio {ι : Type*} {l : Filter ι} {p : ℕ} (hp : 1 ≤ p)
    {u v : ι → ℝ × ℝ → ℂ} (hu : ∀ i, MemLp (u i) p) (hv : ∀ i, MemLp (v i) p) {c : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ i in l, c ≤ ∫ x, ‖v i x‖ ^ p)
    (hD : Tendsto (fun i => ∫ x, ‖u i x - v i x‖ ^ p) l (𝓝 0)) :
    Tendsto (fun i => (∫ x, ‖u i x‖ ^ p) / ∫ x, ‖v i x‖ ^ p) l (𝓝 1) := by
  have p0 : p ≠ 0 := Nat.one_le_iff_ne_zero.1 hp
  have : Fact ((1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  let N : (ℝ × ℝ → ℂ) → ℝ := fun w => (eLpNorm w p).toReal
  have Np : ∀ {w}, MemLp w p → N w ^ p = ∫ x, ‖w x‖ ^ p := fun hw => actZero_norm_pow p0 hw
  have N0 : ∀ w, 0 ≤ N w := fun _ => ENNReal.toReal_nonneg
  have tri : ∀ i, |N (u i) - N (v i)| ≤ N (u i - v i) := fun i => by
    have h1 := abs_norm_sub_norm_le ((hu i).toLp (u i)) ((hv i).toLp (v i))
    rwa [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h1
  have hN : Tendsto (fun i => N (u i - v i)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => (∫ x, ‖u i x - v i x‖ ^ p) ^ ((p : ℝ)⁻¹)) l (𝓝 0) := by
      have h2 := hD.rpow_const (p := (p : ℝ)⁻¹) (Or.inr (by positivity))
      rwa [Real.zero_rpow (by positivity)] at h2
    refine h1.congr fun i => ?_
    have h3 := Np ((hu i).sub (hv i))
    simp only [Pi.sub_apply] at h3
    rw [← h3, Real.pow_rpow_inv_natCast (N0 _) p0]
  set c₁ : ℝ := c ^ ((p : ℝ)⁻¹) with hc1
  have c1 : 0 < c₁ := Real.rpow_pos_of_pos hc _
  have c1p : c₁ ^ p = c := Real.rpow_inv_natCast_pow hc.le p0
  have hNv : ∀ᶠ i in l, c₁ ≤ N (v i) := hV.mono fun i hi => by
    rw [← Np (hv i), ← c1p] at hi
    exact (pow_le_pow_iff_left₀ c1.le (N0 _) p0).1 hi
  have hq : Tendsto (fun i => N (u i) / N (v i)) l (𝓝 1) := by
    have h1 : Tendsto (fun i => N (u i - v i) / c₁) l (𝓝 0) := by simpa using hN.div_const c₁
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (hNv.mono fun i hi => ?_) h1)
    have h2 : 0 < N (v i) := c1.trans_le hi
    rw [Real.norm_eq_abs, div_sub_one h2.ne', abs_div, abs_of_pos h2]
    exact div_le_div₀ (N0 _) (tri i) c1 hi
  have h1 := hq.pow p
  rw [one_pow] at h1
  exact h1.congr fun i => by rw [div_pow, Np (hu i), Np (hv i)]

/-- The interpolants of a family of unit vectors of bounded action on meshes tending to zero, proof
of Lemma 14 [pt:compact]: their distance to the step functions tends to zero in `L²`, their masses
tend to one, and their quartic integrals are asymptotic to those of the lattice vectors. -/
private lemma actZero_interp {ι : Type*} {l : Filter ι} {h τ : ι → ℝ} {τ' B : ℝ} (hτ' : 0 < τ')
    (hh0 : ∀ i, 0 < h i) (hh : Tendsto h l (𝓝 0)) (hτ : Tendsto τ l (𝓝 τ')) {f : ι → Plane → ℂ}
    (hf : ∀ i, IsUnitVec (f i)) (hB : ∀ᶠ i in l, meshAction (h i) (τ i) (f i) ≤ B) :
    ∃ u u₁ u₂ : ι → ℝ × ℝ → ℂ, (∀ i, MemH (u i) (u₁ i) (u₂ i)) ∧
      (∀ i, cKin (u₁ i) (u₂ i) ≤ kinetic (h i) (f i)) ∧
      Tendsto (fun i => cMass fun x => u i x - stepFun (h i) (f i) x) l (𝓝 0) ∧
      Tendsto (fun i => cMass (u i)) l (𝓝 1) ∧
      Tendsto (fun i => cQuart (u i) / meshQuart (h i) (f i)) l (𝓝 1) ∧
      ∀ᶠ i in l, 0 < meshQuart (h i) (f i) := by
  choose u u₁ u₂ hH hK hM hQ using fun i => step_interp (hh0 i) (hf i).1
  have hS := fun i => step_integrals (hh0 i) (hf i).1
  have k0 : ∀ i, 0 ≤ kinetic (h i) (f i) := fun i =>
    (integral_nonneg fun _ => by positivity).trans (hK i)
  set B' : ℝ := max B 1 with hB'
  have B0 : 0 < B' := lt_max_of_lt_right one_pos
  have co : ∀ᶠ i in l, kinetic (h i) (f i) ≤ B' ∧
      (τ' / 2) ^ 2 / (2 * B') ≤ meshQuart (h i) (f i) := by
    filter_upwards [hB, hτ.eventually (lt_mem_nhds (half_lt_self hτ'))] with i hi ht
    have t0 : 0 < τ i := (half_pos hτ').trans ht
    obtain ⟨h1, h2⟩ := meshAction_coercive (hh0 i) t0 (hf i) (hi.trans (le_max_left B 1))
    refine ⟨h1, (div_le_div_of_nonneg_right ?_ (by positivity)).trans h2⟩
    exact pow_le_pow_left₀ (half_pos hτ').le ht.le 2
  have hc : 0 < (τ' / 2) ^ 2 / (2 * B') := by positivity
  have hh2 : Tendsto (fun i => h i ^ 2) l (𝓝 0) := by simpa using hh.pow 2
  have dM : Tendsto (fun i => cMass fun x => u i x - stepFun (h i) (f i) x) l (𝓝 0) := by
    have h1 : Tendsto (fun i => 6 * h i ^ 2 * B') l (𝓝 0) := by
      simpa using (hh2.const_mul 6).mul_const B'
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
      (co.mono fun i hi => (hM i).trans ?_) h1
    exact mul_le_mul_of_nonneg_left hi.1 (by positivity)
  have dQ : Tendsto (fun i => cQuart fun x => u i x - stepFun (h i) (f i) x) l (𝓝 0) := by
    have h1 : Tendsto (fun i => 54 * h i ^ 2 * B' ^ 2) l (𝓝 0) := by
      simpa using (hh2.const_mul 54).mul_const (B' ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)
      (co.mono fun i hi => (hQ i).trans ?_) h1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (k0 i) hi.1 2) (by positivity)
  have m1 : ∀ i, cMass (stepFun (h i) (f i)) = 1 := fun i => (hS i).2.2.1.trans (hf i).2
  refine ⟨u, u₁, u₂, hH, hK, dM, ?_, ?_, co.mono fun i hi => hc.trans_le hi.2⟩
  · have h1 := actZero_ratio (p := 2) one_le_two (u := u) (v := fun i => stepFun (h i) (f i))
      (fun i => by exact_mod_cast (hH i).1) (fun i => by exact_mod_cast (hS i).1) one_pos
      (Eventually.of_forall fun i => (m1 i).ge) dM
    refine h1.congr fun i => ?_
    have h2 : ∫ x, ‖stepFun (h i) (f i) x‖ ^ 2 = 1 := m1 i
    rw [h2, div_one, cMass]
  · have h1 := actZero_ratio (p := 4) (by norm_num) (u := u) (v := fun i => stepFun (h i) (f i))
      (fun i => by exact_mod_cast (gn_memH (hH i)).1) (fun i => by exact_mod_cast (hS i).2.1) hc
      (co.mono fun i hi => hi.2.trans_eq (hS i).2.2.2.symm) dQ
    refine h1.congr fun i => ?_
    have h2 : ∫ x, ‖stepFun (h i) (f i) x‖ ^ 4 = meshQuart (h i) (f i) := (hS i).2.2.2
    rw [h2, cQuart]

/-- The sharp inequality bounds the quotient (5.3) [pt:action] of a lattice vector from below by the
integrals of its interpolant. -/
private lemma actZero_lower {τ κ m K Q d F : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hm : 0 < m) (hF : 0 < F)
    (hK : K ≤ d) (hQ : Q ≤ κ * (m * K)) :
    2 * τ / (κ * m) * (Q / F) ≤ (τ + d) ^ 2 / (2 * F) := by
  have hκm : 0 < κ * m := mul_pos hκ hm
  have h1 : Q / (κ * m) ≤ d := ((div_le_iff₀ hκm).2 (by linarith)).trans hK
  rw [le_div_iff₀ (by positivity)]
  calc 2 * τ / (κ * m) * (Q / F) * (2 * F) = 4 * τ * (Q / (κ * m)) := by
        field_simp
        ring
    _ ≤ 4 * τ * d := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (τ + d) ^ 2 := by nlinarith [sq_nonneg (τ - d)]

/-! ### Continuity of the infimum -/

/-- Existence of a minimizer on every mesh `h > 0`, Lemma 14 [pt:compact]. -/
private lemma actZero_exists {h τ : ℝ} (hh : 0 < h) (hτ : 0 < τ) :
    ∃ f, IsUnitVec f ∧ meshAction h τ f = meshRate h τ := by
  obtain ⟨f, hf, h1⟩ := lattice_exists (mul_pos (pow_pos hh 2) hτ)
  obtain ⟨h2, h3⟩ := meshRate_scale hh τ
  exact ⟨f, hf, by rw [h2, h3, h1]⟩

/-- The value at mesh zero in (5.3) [pt:action]. -/
private lemma actZero_rate_zero (τ : ℝ) : meshRate 0 τ = 2 * τ / gnConst := by
  rw [meshRate, ite_eq_left rfl]

/-- The upper half of the continuity at mesh zero in Lemma 14 [pt:compact], by samples of a smooth
function. -/
private lemma actZero_upper {ι : Type*} {l : Filter ι} {h τ : ι → ℝ} {τ' : ℝ} (hτ' : 0 < τ')
    (hh0 : ∀ i, 0 < h i) (hh : Tendsto h l (𝓝 0)) (hτ : Tendsto τ l (𝓝 τ')) {b : ℝ}
    (hb : 2 * τ' / gnConst < b) : ∀ᶠ i in l, meshRate (h i) (τ i) < b := by
  obtain ⟨φ, hφ, hm, hA⟩ := action_near hτ' (half_pos (sub_pos.2 hb))
  obtain ⟨sm, sk, sq⟩ := step_sample (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2
  have hw : Tendsto h l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hh0⟩
  have hQ : 0 < cQuart φ := by
    have h4 : (fun x => ‖φ x‖ ^ 4) ≠ 0 := fun h0 => by
      have h1 : ∀ x, φ x = 0 := fun x =>
        norm_eq_zero.1 ((pow_eq_zero_iff four_ne_zero).1 (congrFun h0 x))
      simp [cMass, h1] at hm
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h4
    have c4 : Continuous fun x => ‖φ x‖ ^ 4 := hφ.1.continuous.norm.pow 4
    have s4 : HasCompactSupport fun x => ‖φ x‖ ^ 4 :=
      hφ.2.comp_left (g := fun t : ℝ => ‖t‖ ^ 4) (by simp)
    exact c4.integral_pos_of_hasCompactSupport_nonneg_ne_zero s4 (fun _ => by positivity) hx
  rw [hm] at sm
  have hlim := (((hτ.mul (sm.comp hw)).add (sk.comp hw)).pow 2).div ((sq.comp hw).const_mul 2)
    (by positivity)
  have hlt : (τ' * 1 + cKin (pd (1, 0) φ) (pd (0, 1) φ)) ^ 2 / (2 * cQuart φ) < b := by
    rw [mul_one]
    refine lt_of_le_of_lt hA ?_
    linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), (sq.comp hw).eventually (lt_mem_nhds hQ),
    hτ.eventually (lt_mem_nhds hτ'), (sm.comp hw).eventually (lt_mem_nhds one_pos)]
    with i h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2 h4
  have hmem : Memℓp (fun x : Plane => ((h i * φ (h i * x.1, h i * x.2) : ℝ) : ℂ)) 2 := by
    refine memℓp_gen ?_
    have h5 : Summable fun x : Plane => ‖((h i * φ (h i * x.1, h i * x.2) : ℝ) : ℂ)‖ ^ 2 := by
      by_contra h6
      rw [mass, tsum_eq_zero_of_not_summable h6] at h4
      exact lt_irrefl _ h4
    simpa using h5
  refine lt_of_le_of_lt ?_ h1
  simp only [Pi.div_apply]
  rw [le_div_iff₀ (by positivity)]
  have h7 := (meshRate_le (hh0 i) h3 hmem).2
  linarith

/-- The continuity at mesh zero in Lemma 14 [pt:compact], for positive meshes. -/
private lemma actZero_tendsto {ι : Type*} {l : Filter ι} {h τ : ι → ℝ} {τ' : ℝ} (hτ' : 0 < τ')
    (hh0 : ∀ i, 0 < h i) (hτ0 : ∀ i, 0 < τ i) (hh : Tendsto h l (𝓝 0)) (hτ : Tendsto τ l (𝓝 τ')) :
    Tendsto (fun i => meshRate (h i) (τ i)) l (𝓝 (meshRate 0 τ')) := by
  rw [actZero_rate_zero]
  have hκ := gnConst_pos
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => actZero_upper hτ' hh0 hh hτ hb⟩
  choose f hf hfm using fun i => actZero_exists (hh0 i) (hτ0 i)
  obtain ⟨u, u₁, u₂, hH, hK, -, hm, hq, hF⟩ := actZero_interp (B := 2 * τ' / gnConst + 1) hτ' hh0
    hh hτ hf ((actZero_upper hτ' hh0 hh hτ (lt_add_one _)).mono fun i hi => (hfm i).trans_le hi.le)
  have hlim := ((hτ.const_mul 2).div (hm.const_mul gnConst) (by positivity)).mul hq
  rw [mul_one, mul_one] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds ha), hF, hm.eventually (lt_mem_nhds one_pos)]
    with i h1 h2 h3
  rw [← hfm i]
  exact lt_of_lt_of_le h1 (actZero_lower (hτ0 i) hκ h3 h2 (hK i) (gn_memH (hH i)).2)

/-- Lemma 14 [pt:compact], first assertion: `I_h(τ)` is continuous for `0 ≤ h ≤ 1`, `τ > 0`. -/
theorem meshRate_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => meshRate p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Ioi 0) := by
  rintro ⟨h₀, τ₀⟩ ⟨⟨hh, -⟩, hτ⟩
  have hτ : 0 < τ₀ := hτ
  have hh : 0 ≤ h₀ := hh
  rcases hh.eq_or_lt with rfl | hh
  · -- the points of the segment `h = 0` and the points with `h > 0`
    have h1 : Tendsto (fun p : ℝ × ℝ => meshRate p.1 p.2)
        (𝓝 ((0 : ℝ), τ₀) ⊓ 𝓟 {p | p.1 = 0}) (𝓝 (meshRate 0 τ₀)) := by
      have h2 : Tendsto (fun p : ℝ × ℝ => 2 * p.2 / gnConst) (𝓝 ((0 : ℝ), τ₀))
          (𝓝 (meshRate 0 τ₀)) := by
        rw [actZero_rate_zero]
        exact ((continuous_snd.tendsto ((0 : ℝ), τ₀)).const_mul 2).div_const gnConst
      refine (h2.mono_left inf_le_left).congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with p hp
      rw [show p.1 = 0 from hp, actZero_rate_zero]
    have h3 : Tendsto (fun p : ℝ × ℝ => meshRate p.1 p.2)
        (𝓝 ((0 : ℝ), τ₀) ⊓ 𝓟 {p | 0 < p.1 ∧ 0 < p.2}) (𝓝 (meshRate 0 τ₀)) := by
      rw [← map_comap_setCoe_val, tendsto_map'_iff]
      exact actZero_tendsto (h := fun p : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} => p.val.1)
        (τ := fun p => p.val.2) hτ (fun p => p.property.1) (fun p => p.property.2)
        ((continuous_fst.tendsto ((0 : ℝ), τ₀)).comp tendsto_comap)
        ((continuous_snd.tendsto ((0 : ℝ), τ₀)).comp tendsto_comap)
    refine (h1.sup h3).mono_left ?_
    rw [nhdsWithin, ← inf_sup_left, sup_principal]
    refine inf_le_inf_left _ (principal_mono.2 ?_)
    rintro ⟨h, τ⟩ ⟨⟨h4, -⟩, h5⟩
    exact (eq_or_lt_of_le h4).imp Eq.symm fun h6 => ⟨h6, h5⟩
  · have hpos : 0 < h₀ ^ 2 * τ₀ := by positivity
    have h1 : ContinuousAt latticeRate (h₀ ^ 2 * τ₀) :=
      latticeRate_continuousOn.continuousAt (Ioi_mem_nhds hpos)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => (p.1 ^ 2)⁻¹ * latticeRate (p.1 ^ 2 * p.2)) (h₀, τ₀) :=
      ((continuous_fst.pow 2).continuousAt.inv₀ (pow_pos hh 2).ne').mul
        (ContinuousAt.comp_of_eq (f := fun p : ℝ × ℝ => p.1 ^ 2 * p.2) (g := latticeRate) h1
          ((continuous_fst.pow 2).mul continuous_snd).continuousAt rfl)
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hh)] with p hp
    exact (meshRate_scale hp p.2).1.symm

/-! ### Convergence of minimizing sequences -/

/-- Lemma 14 [pt:compact] for `h_n → h' > 0`: convergence in `ℓ²` without interpolation. -/
theorem lemma14_pos {h τ : ℕ → ℝ} {h' τ' : ℝ} (hh' : 0 < h') (hτ' : 0 < τ')
    (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 h')) (hτ : Tendsto τ atTop (𝓝 τ'))
    {f : ℕ → Plane → ℂ} (hf : ∀ n, IsUnitVec (f n))
    (hA : Tendsto (fun n => meshAction (h n) (τ n) (f n)) atTop (𝓝 (meshRate h' τ'))) :
    ∃ (k : ℕ → ℕ) (z : ℕ → Plane) (g : Plane → ℂ), StrictMono k ∧ IsUnitVec g ∧
      meshAction h' τ' g = meshRate h' τ' ∧
      Tendsto (fun n => mass fun x => f (k n) (x + z n) - g x) atTop (𝓝 0) := by
  obtain ⟨r, a⟩ := meshRate_scale hh' τ'
  have h2 : 0 < h' ^ 2 := pow_pos hh' 2
  have hA' : Tendsto (fun n => latticeAction (h n ^ 2 * τ n) (f n)) atTop
      (𝓝 (latticeRate (h' ^ 2 * τ'))) := by
    have h1 := (hh.pow 2).mul hA
    rw [r, mul_inv_cancel_left₀ h2.ne'] at h1
    refine h1.congr fun n => ?_
    rw [(meshRate_scale (hh0 n) (τ n)).2, mul_inv_cancel_left₀ (pow_pos (hh0 n) 2).ne']
  obtain ⟨k, z, g, hk, hg, hm, hl⟩ := lattice_compact (mul_pos h2 hτ') ((hh.pow 2).mul hτ) hf hA'
  exact ⟨k, z, g, hk, hg, by rw [a, r, hm], hl⟩

/-- Lemma 14 [pt:compact] for `h_n → 0`: convergence of the step functions in `L²(ℝ²)`. The limit is
the dilation by `√τ'` of a complex optimizer. -/
theorem lemma14_mesh {h τ : ℕ → ℝ} {τ' : ℝ} (hτ' : 0 < τ') (hh0 : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 τ')) {f : ℕ → Plane → ℂ}
    (hf : ∀ n, IsUnitVec (f n))
    (hA : Tendsto (fun n => meshAction (h n) (τ n) (f n)) atTop (𝓝 (meshRate 0 τ'))) :
    ∃ (k : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (g g₁ g₂ : ℝ × ℝ → ℂ), StrictMono k ∧ IsOptimizer g g₁ g₂ ∧
      Tendsto (fun n => cMass fun x => stepFun (h (k n)) (f (k n)) (x + z n) -
        Real.sqrt τ' • g (Real.sqrt τ' • x)) atTop (𝓝 0) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [actZero_rate_zero] at hA
  have hκ := gnConst_pos
  obtain ⟨u, u₁, u₂, hH, hK, hd, hm, hq, hF⟩ := actZero_interp hτ' hh0 hh hτ hf
    ((hA.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hi => hi.le)
  -- the interpolants are a minimizing sequence at mesh zero
  have hC : Tendsto (fun n => cAction (τ n) (u n) (u₁ n) (u₂ n)) atTop (𝓝 (2 * τ' / gnConst)) := by
    have lo := (hτ.const_mul 2).div (hm.const_mul gnConst) (by positivity)
    rw [mul_one] at lo
    have up := hA.div hq one_ne_zero
    rw [div_one] at up
    have ev : ∀ᶠ n in atTop, 0 < τ n ∧ 0 < cMass (u n) ∧ 0 < meshQuart (h n) (f n) ∧
        0 < cQuart (u n) := by
      filter_upwards [hτ.eventually (lt_mem_nhds hτ'), hm.eventually (lt_mem_nhds one_pos), hF,
        hq.eventually (lt_mem_nhds one_pos)] with n h1 h2 h3 h4
      exact ⟨h1, h2, h3, (div_pos_iff_of_pos_right h3).1 h4⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up (ev.mono ?_) (ev.mono ?_)
    · rintro n ⟨h1, h2, -, h4⟩
      have h5 := actZero_lower h1 hκ h2 h4 le_rfl (gn_memH (hH n)).2
      rwa [div_self h4.ne', mul_one] at h5
    · rintro n ⟨h1, -, h3, h4⟩
      have h5 : 0 ≤ cKin (u₁ n) (u₂ n) := integral_nonneg fun _ => by positivity
      have h6 : (τ n + cKin (u₁ n) (u₂ n)) ^ 2 ≤ (τ n + kinetic (h n) (f n)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hK n]) 2
      have h7 : meshAction (h n) (τ n) (f n) / (cQuart (u n) / meshQuart (h n) (f n)) =
          (τ n + kinetic (h n) (f n)) ^ 2 / (2 * cQuart (u n)) := by
        rw [meshAction]
        field_simp
      simp only [Pi.div_apply]
      rw [h7, cAction]
      exact div_le_div_of_nonneg_right h6 (by positivity)
  obtain ⟨k, z, g, g₁, g₂, hk, hg, hl, -⟩ := lemma14_zero hτ' hτ hH hm hC
  refine ⟨k, z, g, g₁, g₂, hk, hg, ?_⟩
  -- passage from the interpolants to the step functions
  have hG : MemLp (fun x => √τ' • g (√τ' • x)) 2 :=
    (memH_dilate hg.1 (Real.sqrt_pos.2 hτ')).1.const_smul (√τ')
  have hb : ∀ n, (cMass fun x => stepFun (h (k n)) (f (k n)) (x + z n) - √τ' • g (√τ' • x)) ≤
      2 * (cMass fun x => u (k n) (x + z n) - √τ' • g (√τ' • x)) +
        2 * cMass fun x => u (k n) x - stepFun (h (k n)) (f (k n)) x := fun n => by
    have mu : MemLp (fun x => u (k n) (x + z n)) 2 := (memH_translate (hH (k n)) (z n)).1
    have md : MemLp (fun x => u (k n) x - stepFun (h (k n)) (f (k n)) x) 2 :=
      (hH (k n)).1.sub (step_integrals (hh0 (k n)) (hf (k n)).1).1
    have i1 : Integrable fun x => ‖u (k n) (x + z n) - √τ' • g (√τ' • x)‖ ^ 2 :=
      (mu.sub hG).integrable_norm_pow two_ne_zero
    have i2 : Integrable fun x =>
        ‖u (k n) (x + z n) - stepFun (h (k n)) (f (k n)) (x + z n)‖ ^ 2 :=
      (md.integrable_norm_pow two_ne_zero).comp_add_right (z n)
    have e : (cMass fun x => u (k n) x - stepFun (h (k n)) (f (k n)) x) =
        ∫ x, ‖u (k n) (x + z n) - stepFun (h (k n)) (f (k n)) (x + z n)‖ ^ 2 :=
      (integral_add_right_eq_self
        (fun x => ‖u (k n) x - stepFun (h (k n)) (f (k n)) x‖ ^ 2) (z n)).symm
    rw [e, cMass, cMass, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      ((i1.const_mul _).add (i2.const_mul _)) (Eventually.of_forall fun x => ?_)
    have h1 : ‖stepFun (h (k n)) (f (k n)) (x + z n) - √τ' • g (√τ' • x)‖ ≤
        ‖u (k n) (x + z n) - √τ' • g (√τ' • x)‖ +
          ‖u (k n) (x + z n) - stepFun (h (k n)) (f (k n)) (x + z n)‖ := by
      refine (norm_sub_le _ _).trans' (le_of_eq (congrArg norm ?_))
      abel
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (add_sq_le.trans_eq ?_)
    ring
  have hlim := (hl.const_mul 2).add ((hd.comp hk.tendsto_atTop).const_mul 2)
  rw [mul_zero, add_zero] at hlim
  exact squeeze_zero (fun n => integral_nonneg fun _ => by positivity) hb hlim

end AndersonEdge
