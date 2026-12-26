module

public import AndersonEdge.Jump.Cells
public import AndersonEdge.Jump.State
public import AndersonEdge.Response.Forms
public import AndersonEdge.Response.Kernel

/-!
# The kernel after the change

(35.20) [eq:I21], §35.4 [sub:compress-5], as the initial estimate that the sources of the next leg
read, for point sums and for the literal diagonal.
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Grid AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-! ### Monotonicity and the literal rule -/

/-- `PotForm` is monotone in the scale. -/
private theorem kernel_jump_potForm_mono {l : ℕ} [NeZero l] {a b : ℝ} (h : a ≤ b) {Z : Site l → ℝ}
    (H : PotForm a Z) : PotForm b Z := fun f => (H f).trans (by
  have : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith)

/-- `SignedLayers` is monotone in the power `K`. -/
private theorem kernel_jump_layers_mono {l : ℕ} [NeZero l] {h K K' : ℝ} {nl : ℕ}
    {cg : Fin nl → Spatial.CellGrid l} {D : Fin nl → Matrix (Site l) (Site l) ℂ} (hK : K ≤ K')
    (H : SignedLayers h K cg D) : SignedLayers h K' cg D where
  one_le := H.one_le.trans hK
  layers := H.layers.trans hK
  real := H.real
  block := H.block
  norm := fun j x => (H.norm j x).trans (by
    have := H.one_le
    have h2 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr)
  rank := fun j I => (H.rank j I).trans hK
  range := fun j x y hx => (H.range j x y hx).trans hK
  meet := fun j x m h1 h2 h3 => (H.meet j x m h1 h2 h3).trans hK

/-- The local second norm on scaled unit balls of a diagonal with (23.1) [eq:localdiag] at `u^κ`. -/
private theorem kernel_jump_localSq_pow {κ u h : ℝ} (hκ : 0 ≤ κ) (hu : 3 ≤ u) {l : ℕ} [NeZero l]
    {e : Site l → ℝ} (hh : 0 < h ∧ h ≤ 1) (hl : 2 ≤ h * l) (hD : LocalDiag h (u ^ κ) e) :
    LocalSq h (u ^ (κ + 2)) e := by
  have hu1 : 1 ≤ u := by linarith
  have h0 := localSq_of_diag hh hl (Real.rpow_nonneg (by linarith) κ) hD
  intro x
  refine (h0 x).trans ?_
  have h3 : 3 * √(u ^ κ) ≤ u ^ (κ + 2) := by
    rw [Real.rpow_add (by linarith)]
    have h5 : 1 ≤ u ^ κ := Real.one_le_rpow hu1 hκ
    have h4 : √(u ^ κ) ≤ u ^ κ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h6 : (3 : ℝ) ≤ u ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have h7 : 0 ≤ √(u ^ κ) := Real.sqrt_nonneg _
    rw [mul_comm]
    exact mul_le_mul h4 h6 (by norm_num) (by linarith)
  have h8 : 0 < h := hh.1
  gcongr

/-- (35.19) [eq:I20] for the literal diagonal, `Pd = d`. -/
private theorem kernel_jump_literal (κ : ℝ) (hκ : 0 ≤ κ) : ∃ κ' u₀ : ℝ, 0 < κ' ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (h E : ℝ) (e : Site l → ℝ), RestartScale l u h E →
      LocalDiag h (u ^ κ) e → PotForm (u ^ κ' * h ^ 2) fun x => -e x := by
  obtain ⟨C, hC, H⟩ := localSq_formSmall
  refine ⟨2 * (κ + 2) + 1, max 3 (4 * C), by linarith, ?_⟩
  intro u hu l _ h E e hS hD
  have hu3 : 3 ≤ u := (le_max_left _ _).trans hu
  have hu4 : 4 * C ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h1 := H l h (u ^ (κ + 2)) (1 / 4) hS.mesh.1 hS.mesh.2 (by linarith [hS.side])
    (Real.one_le_rpow (by linarith) (by linarith)) (by norm_num) (by norm_num) e
    (kernel_jump_localSq_pow hκ hu3 hS.mesh hS.side hD)
  have h2 := (formSmall_rules h1 h1).2.1 (fun x => -e x) (fun x => by rw [abs_neg])
  refine kernel_jump_potForm_mono ?_ ((formSmall_rules h2 h2).2.2 le_rfl)
  have h3 : u ^ (2 * (κ + 2) + 1) = (u ^ (κ + 2)) ^ 2 * u := by
    rw [Real.rpow_add hu0, Real.rpow_one, mul_comm (2 : ℝ), Real.rpow_mul hu0.le, Real.rpow_two]
  rw [h3]
  have h4 : 0 ≤ (u ^ (κ + 2)) ^ 2 := sq_nonneg _
  have h5 : C * (u ^ (κ + 2)) ^ 2 / (1 / 4) = (u ^ (κ + 2)) ^ 2 * (4 * C) := by ring
  rw [h5]
  gcongr

/-! ### The moved diagonal, the initial estimate and the matrix -/

/-- (35.19) [eq:I20] for the moved diagonal: `−Pd` is small against the form at a scale `u^{κ'}h²`,
for both rules of §35 [sec:compress] at the cost `L = u^{2ε}`. -/
theorem rule_potForm (κ : ℝ) (hκ : 0 ≤ κ) : ∃ κ' u₀ : ℝ, 0 < κ' ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (l : ℕ) [NeZero l] (h E : ℝ) (e Pe : Site l → ℝ), RestartScale l u h E →
      LocalDiag h (u ^ κ) e → JumpRule h (listCost u) (sizeCut u) e Pe →
        PotForm (u ^ κ' * h ^ 2) fun x => -Pe x := by
  obtain ⟨κ₁, u₁, hκ₁, H1⟩ := points_potForm (κ + 2) 8 (by linarith) (by norm_num)
  obtain ⟨κ₂, u₂, -, H2⟩ := kernel_jump_literal κ hκ
  refine ⟨max κ₁ κ₂, max 3 (max u₁ u₂), lt_max_of_lt_left hκ₁, ?_⟩
  intro u hu l _ h E e Pe hS hD hP
  simp only [max_le_iff] at hu
  obtain ⟨a0, a1, a2⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hh := hS.mesh
  have hmono : ∀ {c}, c ≤ max κ₁ κ₂ → u ^ c * h ^ 2 ≤ u ^ max κ₁ κ₂ * h ^ 2 := fun hc => by
    gcongr
  rcases hP with ⟨-, ι, J, corner, s₁, s₂, p, hC, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨n, hF, hn⟩ := hC.family
    have hSq := kernel_jump_localSq_pow hκ a0 hh hS.side hD
    have hlog : Real.log (1 / h) ≤ 8 * u := by linarith [hS.log_le]
    have hz : ∀ j ∈ J, |∑ x ∈ Packet.latBox (corner j) (s₁ j) (s₂ j), e x| ≤
        ∑ x ∈ Packet.latBox (corner j) (s₁ j) (s₂ j), |e x| := fun j _ =>
      Finset.abs_sum_le_sum_abs _ _
    have h9 := H1 u a1 l h hh.1 hh.2 (by linarith [hS.side]) hlog ι J J corner s₁ s₂ n hF hn
      (Finset.Subset.refl J) e hSq _ (fun _ => -1) p hz (fun _ _ => by simp) hC.anchor
    refine kernel_jump_potForm_mono (hmono (le_max_left _ _)) ?_
    convert h9 using 2
    unfold pointDiag
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · exact kernel_jump_potForm_mono (hmono (le_max_right _ _)) (H2 u a2 l h E _ hS hD)

/-- (35.20) [eq:I21] as `KernelStart` at the elapsed time `r ≥ 60 log u`: the state of
`A − ∑_jB_j − diag(d) + diag(U) + diag(Z₁)`, `U = d − Pd`, that is of the native potential, the
signed blocks
and `−Pd`. The constant `C_G` comes before the orders of the sources of the next leg. -/
theorem jump_kernelStart (κ C₁ : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C₁) : ∃ CG u₀ : ℝ, 1 ≤ CG ∧
    ∀ (l : ℕ) [NeZero l] (u h E r : ℝ) (Z₁ e Pe : Site l → ℝ) (nl : ℕ)
    (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d' : RespData l),
    u₀ ≤ u → RestartScale l u h E → 60 * Real.log u ≤ r → LocalGood h (u ^ κ) 0 (u ^ κ) Z₁ →
    LocalDiag h (u ^ κ) e → JumpRule h (listCost u) (sizeCut u) e Pe →
    SignedLayers h (u ^ κ) cg B →
    let H0 := Anderson2D.hopping l - ((∑ j, B j) + diagonal fun x => (e x : ℂ))
    (Z₁, r - 2 * Real.log h) ∈
      rootDomain' (H0 + diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) E (1 / u) →
    d' = stateData' (H0 + diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) E (1 / u)
      (Z₁, r - 2 * Real.log h) →
    (∀ x, ‖d'.ν x‖ + 1 / d'.y x ≤ Real.exp (C₁ * (1 + r))) →
      KernelStart d' CG r (-(2 * Real.log h)) := by
  obtain ⟨κ', u₁, -, H1⟩ := rule_potForm κ hκ
  obtain ⟨K, hK⟩ : ∃ K, K = max κ κ' := ⟨_, rfl⟩
  have hK1 : κ ≤ K := hK ▸ le_max_left _ _
  have hK2 : κ' ≤ K := hK ▸ le_max_right _ _
  obtain ⟨CG, hCG, H2⟩ := respKernel_start K C₁ (hκ.trans hK1) hC
  refine ⟨CG, max 2 u₁, hCG, ?_⟩
  intro l _ u h E r Z₁ e Pe nl cg B d' hu hS hr hZ hD hP hB H0 hdom hd hcap
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu1 : u₁ ≤ u := (le_max_right _ _).trans hu
  have hpow : ∀ {c}, c ≤ K → u ^ c ≤ u ^ K := fun hc =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) hc
  have hpow2 : ∀ {c}, c ≤ K → u ^ c * h ^ 2 ≤ u ^ K * h ^ 2 := fun hc =>
    mul_le_mul_of_nonneg_right (hpow hc) (sq_nonneg h)
  have hmat : H0 + diagonal (fun x => ((e x - Pe x : ℝ) : ℂ)) =
      (Anderson2D.hopping l - ∑ j, B j) + diagonal fun x => ((-Pe x : ℝ) : ℂ) := by
    have h2 : (diagonal fun x => ((e x - Pe x : ℝ) : ℂ)) =
        (diagonal fun x => (e x : ℂ)) + diagonal fun x => ((-Pe x : ℝ) : ℂ) := by
      rw [diagonal_add]
      exact congrArg diagonal (funext fun x => by push_cast; ring)
    simp only [H0, h2]
    abel
  rw [hmat] at hdom hd
  obtain ⟨m1, m2⟩ := state_shift (Anderson2D.hopping l - ∑ j, B j) E (1 / u)
    (r - 2 * Real.log h) Z₁ fun x => -Pe x
  exact (H2 l u h E r Z₁ (fun x => -Pe x) nl cg B d' hu2 hS hr
    (kernel_jump_potForm_mono (hpow2 hK1) hZ.full)
    (kernel_jump_potForm_mono (hpow2 hK2) (H1 u hu1 l h E e Pe hS hD hP))
    (kernel_jump_layers_mono (hpow hK1) hB) (m1.1 hdom) (hd.trans m2) hcap).1

end AndersonEdge
