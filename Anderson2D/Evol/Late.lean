module

public import Anderson2D.Evol.LateBarrier
public import Anderson2D.Evol.LateSteps

/-!
# (13.3) and (13.4) of §13.9 to the final node

The successful history of §13.9 on the grid path, and (13.3), (13.4) continued from `s₁` with
the late barrier, joined to §13.3 in the high ratio and to §13.8 in the low ratio.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

section Late

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The successful history of §13.9 on the grid path `ω` up to the last node, with
`Λ_𝔟 = log 𝔟`, `s₁ = 3 log Y`, `Y = Im m`, `K = 𝔪/Y`: at every node the positive solution
continues, (13.3) holds with `Δ = C_*Y^{−.15}` and `‖(I − Q)⁻¹‖ ≤ C_a`, (13.4)
holds in both ranges, and the two integrals of `b` after (13.4) hold as left
Riemann sums over the nodes. -/
def LateGood (E 𝔪 𝔟 ρ Ca Cs Bs : ℝ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | let Y := m.im
    let Λ := Real.log 𝔟
    let s₁ := 3 * Real.log Y
    let d0 := clData E (1 / 𝔪) Y (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let Δ := Cs * Y ^ (-(0.15 : ℝ))
    let dk : ℕ → RespData l := fun k => clData E (1 / 𝔪) Y (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    (∀ k : ℕ, k ≤ n →
      let d := dk k
      let s := gridTime g k
      let Q := analyticQ d.G d.β
      (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
      supNorm (fun x => d.ν x - m / (Y : ℂ)) + opNorm (Q - refQ (analyticQ d0.G d0.β) s) ≤ Δ ∧
      IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca ∧
      LoewnerLe ((1 - Δ) • refL d0.Lap c₀ s) d.Lap ∧
      LoewnerLe d.Lap ((1 + Δ) • refL d0.Lap c₀ s) ∧
      (s ≤ s₁ → d.J 0 / d.m ≤ Ca * Real.exp (-s) / Y ^ 2 ∧
        bQty d ≤ Cs * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 * s))) ∧
      (s₁ ≤ s → d.J 0 / d.m ≤ envPlus Bs d.m Y s₁ s ∧
        bQty d ≤ Cs * Λ * Real.sqrt (envPlus Bs d.m Y s₁ s))) ∧
    (∀ j ∈ ({1, 2} : Finset ℕ), ∑ k ∈ Finset.range n,
      (gridTime g (k + 1) - gridTime g k) * bQty (dk k) ^ j ≤
        Cs * Y ^ (-((j : ℝ) / 2)) * (1 + Real.log Y) ^ (6 * j)) ∧
    ∑ k ∈ Finset.range n, (if s₁ ≤ gridTime g k then
      (gridTime g (k + 1) - gridTime g k) * bQty (dk k) else 0) ≤ Cs / Y}

end Late

/-! ### The arithmetic of the union bound -/

/-- `u^a·u^b = u^c` for `a + b = c`, `u > 0`. -/
private theorem lat_rp {u : ℝ} (hu : 0 < u) {a b c : ℝ} (h : a + b = c) :
    u ^ a * u ^ b = u ^ c := by
  rw [← Real.rpow_add hu, h]

/-- `u·u^a = u^{1+a}`, `u > 0`. -/
private theorem lat_rp1 {u : ℝ} (hu : 0 < u) (a : ℝ) : u * u ^ a = u ^ (1 + a) := by
  rw [Real.rpow_add hu, Real.rpow_one]

/-- `e^{−3} ≤ 1/16`. -/
private theorem lat_exp3 : Real.exp (-3) ≤ 1 / 16 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [Real.exp_neg, e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  have h2 : (2.7 : ℝ) * 2.7 ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num)
    (by positivity)
  have h3 : (2.7 : ℝ) * 2.7 * 2.7 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_le_mul h2 h1 (by norm_num) (by positivity)
  linarith

/-- The Gaussian tail of the scalar maximal inequality at `r = 1/16` over the `V ≤ 𝔪^{2C_L}`
sites. -/
private theorem lat_tail {𝔪 V σ2 CL DS : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ Real.log 𝔪) (hσ : 0 < σ2)
    (hV : V ≤ 𝔪 ^ (2 * CL))
    (h : 512 * σ2 * (2 * CL + DS + 3) * Real.log 𝔪 ≤ 1) :
    V * Real.exp (-(1 / 16) ^ 2 / (2 * Real.sqrt σ2 ^ 2)) ≤ 𝔪 ^ (-DS) / 16 := by
  rw [Real.sq_sqrt hσ.le]
  have h1 : (2 * CL + DS + 3) * Real.log 𝔪 ≤ (1 / 16) ^ 2 / (2 * σ2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-(1 / 16) ^ 2 / (2 * σ2)) ≤ Real.exp (-((2 * CL + DS + 3) * Real.log 𝔪)) :=
    Real.exp_le_exp.2 (by rw [neg_div]; linarith)
  have h3 : Real.exp (-(3 * Real.log 𝔪)) ≤ 1 / 16 :=
    (Real.exp_le_exp.2 (by linarith)).trans lat_exp3
  have e : 𝔪 ^ (2 * CL) * Real.exp (-((2 * CL + DS + 3) * Real.log 𝔪)) =
      𝔪 ^ (-DS) * Real.exp (-(3 * Real.log 𝔪)) := by
    rw [Real.rpow_def_of_pos h𝔪, Real.rpow_def_of_pos h𝔪, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc V * Real.exp (-(1 / 16) ^ 2 / (2 * σ2)) ≤
        𝔪 ^ (2 * CL) * Real.exp (-((2 * CL + DS + 3) * Real.log 𝔪)) :=
        mul_le_mul hV h2 (by positivity) (by positivity)
    _ = 𝔪 ^ (-DS) * Real.exp (-(3 * Real.log 𝔪)) := e
    _ ≤ 𝔪 ^ (-DS) * (1 / 16) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `V^x ≤ 𝔪^{−D_*}/𝔪` for `x ≤ −1 − D_*` and `1 ≤ 𝔪 ≤ V`. -/
private theorem lat_Vpow {V 𝔪 DS x : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hx : x ≤ -1 - DS) : V ^ x ≤ 𝔪 ^ (-DS) / 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  calc V ^ x ≤ V ^ (-1 - DS) := Real.rpow_le_rpow_of_exponent_le (h𝔪1.trans hV) hx
    _ ≤ 𝔪 ^ (-1 - DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith)
    _ = 𝔪 ^ (-DS) / 𝔪 := by
        rw [sub_eq_add_neg, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

/-- The cubic remainders of the Taylor steps of `X_x`: `K_X t_c + K_X√δ_g Λ ≤ 1/64`. -/
private theorem lat_rem {V 𝔪 u κ A₁ Ag mesh : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hu1 : 1 ≤ u)
    (hκ : 0 ≤ κ) (hA : A₁ + 1 ≤ Ag / 2) (hmesh : mesh ≤ V ^ (-Ag))
    (h : 512 * κ * (u / 𝔪) ≤ 1) :
    κ * V ^ A₁ * V ^ (-(A₁ + 1)) + κ * V ^ A₁ * (Real.sqrt mesh * (1 * u)) ≤ 1 / 64 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hsq : Real.sqrt mesh ≤ V ^ (-(A₁ + 1)) := by
    calc Real.sqrt mesh ≤ Real.sqrt (V ^ (-Ag)) := Real.sqrt_le_sqrt hmesh
      _ = V ^ (-Ag / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf
      _ ≤ V ^ (-(A₁ + 1)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have e : V ^ A₁ * V ^ (-(A₁ + 1)) = V⁻¹ := by
    rw [lat_rp hV0 (by ring : A₁ + -(A₁ + 1) = -1), Real.rpow_neg_one]
  have hVi : V⁻¹ ≤ 𝔪⁻¹ := inv_anti₀ h𝔪0 hV
  have hP : 0 ≤ V ^ A₁ := by positivity
  have hP' : 0 ≤ V ^ (-(A₁ + 1)) := by positivity
  calc κ * V ^ A₁ * V ^ (-(A₁ + 1)) + κ * V ^ A₁ * (Real.sqrt mesh * (1 * u)) ≤
        κ * V ^ A₁ * V ^ (-(A₁ + 1)) + κ * V ^ A₁ * (V ^ (-(A₁ + 1)) * (7 * u)) := by
        gcongr
        linarith
    _ = κ * (V ^ A₁ * V ^ (-(A₁ + 1))) * (1 + 7 * u) := by ring
    _ ≤ κ * 𝔪⁻¹ * (1 + 7 * u) := by rw [e]; gcongr
    _ ≤ κ * 𝔪⁻¹ * (8 * u) := by
        gcongr
        linarith
    _ = 512 * κ * (u / 𝔪) / 64 := by field_simp; ring
    _ ≤ 1 / 64 := by linarith

/-- The chaos of the stopped second-order coefficients over the `V` sites at `r = 1/32`. -/
private theorem lat_chB {V 𝔪 κ A₁ Ag DS S : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hAg : 6 + 2 * A₁ + DS ≤ Ag) (hS : S ≤ V ^ (-Ag))
    (h : 98304 * κ ^ 2 ≤ 𝔪) :
    V * (12 * V ^ 4 * (κ * V ^ A₁) ^ 2 * S / (1 / 32) ^ 2) ≤ 𝔪 ^ (-DS) / 8 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have e4 : V ^ 4 = V ^ (4 : ℝ) := (Real.rpow_ofNat V 4).symm
  have e2 : (V ^ A₁) ^ 2 = V ^ (A₁ * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]; norm_num
  have e : V * V ^ 4 * (V ^ A₁) ^ 2 * V ^ (-Ag) = V ^ (5 + 2 * A₁ - Ag) := by
    rw [e4, e2, lat_rp1 hV0, lat_rp hV0 rfl, lat_rp hV0 rfl]
    congr 1
    ring
  have hX := lat_Vpow h𝔪1 hV hDS (by linarith : 5 + 2 * A₁ - Ag ≤ -1 - DS)
  have hP : 0 ≤ V * V ^ 4 * (V ^ A₁) ^ 2 := by positivity
  have h1 : V * V ^ 4 * (V ^ A₁) ^ 2 * S ≤ 𝔪 ^ (-DS) / 𝔪 :=
    (mul_le_mul_of_nonneg_left hS hP).trans (e ▸ hX)
  have hk : 98304 * κ ^ 2 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  calc V * (12 * V ^ 4 * (κ * V ^ A₁) ^ 2 * S / (1 / 32) ^ 2) =
        12288 * κ ^ 2 * (V * V ^ 4 * (V ^ A₁) ^ 2 * S) := by ring
    _ ≤ 12288 * κ ^ 2 * (𝔪 ^ (-DS) / 𝔪) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 98304 * κ ^ 2 / 𝔪 * (𝔪 ^ (-DS) / 8) := by ring
    _ ≤ 1 * (𝔪 ^ (-DS) / 8) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := one_mul _

/-- The step ball of radius `r₁ = C₁^{−1}V^{−A₁}`. -/
private theorem lat_ballB {V 𝔪 C₁ A₁ Ag DS S : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hC₁ : 0 < C₁) (hAg : 2 + 4 * A₁ + DS ≤ Ag) (hS : S ≤ V ^ (-Ag))
    (h : 4096 * C₁ ^ 4 ≤ 𝔪) :
    256 * V * S / (1 / C₁ * V ^ (-A₁)) ^ 4 ≤ 𝔪 ^ (-DS) / 16 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hPA : 0 < V ^ A₁ := by positivity
  have e : 256 * V * S / (1 / C₁ * V ^ (-A₁)) ^ 4 = 256 * C₁ ^ 4 * (V * (V ^ A₁) ^ 4 * S) := by
    rw [Real.rpow_neg hV0.le]
    field_simp
  have e4 : (V ^ A₁) ^ 4 = V ^ (A₁ * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]; norm_num
  have e' : V * (V ^ A₁) ^ 4 * V ^ (-Ag) = V ^ (1 + 4 * A₁ - Ag) := by
    rw [e4, lat_rp1 hV0, lat_rp hV0 rfl]
    congr 1
    ring
  have hX := lat_Vpow h𝔪1 hV hDS (by linarith : 1 + 4 * A₁ - Ag ≤ -1 - DS)
  have h1 : V * (V ^ A₁) ^ 4 * S ≤ 𝔪 ^ (-DS) / 𝔪 :=
    (mul_le_mul_of_nonneg_left hS (by positivity)).trans (e' ▸ hX)
  have hk : 4096 * C₁ ^ 4 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  rw [e]
  calc 256 * C₁ ^ 4 * (V * (V ^ A₁) ^ 4 * S) ≤ 256 * C₁ ^ 4 * (𝔪 ^ (-DS) / 𝔪) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4096 * C₁ ^ 4 / 𝔪 * (𝔪 ^ (-DS) / 16) := by ring
    _ ≤ 1 * (𝔪 ^ (-DS) / 16) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := one_mul _

/-- The mesh against the step ball: `δ_g ≤ r₁/2`. -/
private theorem lat_ballMesh {V 𝔪 C₁ A₁ Ag mesh : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V)
    (hC₁ : 0 < C₁) (hAg : A₁ + 1 ≤ Ag) (hmesh : mesh ≤ V ^ (-Ag)) (h : 2 * C₁ ≤ 𝔪) :
    mesh ≤ 1 / C₁ * V ^ (-A₁) / 2 := by
  have hV0 : 0 < V := by linarith
  have h1 : V ^ (-Ag) ≤ V ^ (-A₁) * V⁻¹ := by
    rw [← Real.rpow_neg_one, lat_rp hV0 rfl]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : V⁻¹ ≤ 1 / (2 * C₁) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc mesh ≤ V ^ (-A₁) * V⁻¹ := hmesh.trans h1
    _ ≤ V ^ (-A₁) * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- The cubic sum of the steps at the level `t_c = V^{−(A₁+1)}`. -/
private theorem lat_cubeB {V 𝔪 A₁ Ag DS S : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hAg : 6 + 2 * A₁ + 2 * DS ≤ Ag) (hS0 : 0 ≤ S) (hS : S ≤ V ^ (-(Ag / 2)))
    (h : 32 ≤ 𝔪) :
    2 * Real.sqrt (2 / Real.pi) * V * S / V ^ (-(A₁ + 1)) ≤ 𝔪 ^ (-DS) / 16 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hpi : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have e : V * V ^ (-(Ag / 2)) / V ^ (-(A₁ + 1)) = V ^ (2 + A₁ - Ag / 2) := by
    rw [lat_rp1 hV0, div_eq_mul_inv, ← Real.rpow_neg hV0.le, lat_rp hV0 rfl]
    congr 1
    ring
  have hX := lat_Vpow h𝔪1 hV hDS (by linarith : 2 + A₁ - Ag / 2 ≤ -1 - DS)
  have h1 : V * S / V ^ (-(A₁ + 1)) ≤ 𝔪 ^ (-DS) / 𝔪 := by
    refine le_trans ?_ (e ▸ hX)
    gcongr
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  have hk : 32 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h
  have h0 : 0 ≤ V * S / V ^ (-(A₁ + 1)) := by positivity
  calc 2 * Real.sqrt (2 / Real.pi) * V * S / V ^ (-(A₁ + 1)) =
        2 * Real.sqrt (2 / Real.pi) * (V * S / V ^ (-(A₁ + 1))) := by ring
    _ ≤ 2 * 1 * (𝔪 ^ (-DS) / 𝔪) := by gcongr
    _ = 32 / 𝔪 * (𝔪 ^ (-DS) / 16) := by ring
    _ ≤ 1 * (𝔪 ^ (-DS) / 16) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := one_mul _

/-- `𝔪^{−(D_*+2)} ≤ 𝔪^{−D_*}/4` for `𝔪 ≥ 2`. -/
private theorem lat_cmpB {𝔪 DS : ℝ} (h : 2 ≤ 𝔪) : 𝔪 ^ (-(DS + 2)) ≤ 𝔪 ^ (-DS) / 4 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  rw [show -(DS + 2) = -DS + -2 by ring, Real.rpow_add h𝔪0, Real.rpow_neg h𝔪0.le (2 : ℝ),
    Real.rpow_two]
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  have h4 : (4 : ℝ) ≤ 𝔪 ^ 2 := by nlinarith
  have : (𝔪 ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
  calc 𝔪 ^ (-DS) * (𝔪 ^ 2)⁻¹ ≤ 𝔪 ^ (-DS) * (1 / 4) := mul_le_mul_of_nonneg_left this hM.le
    _ = _ := by ring

/-- A set with a bound on its measure, named. -/
private theorem lat_ex {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {b : ℝ}
    (h : μ.real S ≤ b) : ∃ S' : Set α, μ.real S' ≤ b ∧ S' = S := ⟨S, h, rfl⟩

/-- A family of sets with a bound on their measures, named. -/
private theorem lat_exf {α β : Type*} [MeasurableSpace α] {μ : Measure α} {T : β → Set α}
    {b : ℝ} (h : ∀ x, μ.real (T x) ≤ b) :
    ∃ S : β → Set α, (∀ x, μ.real (S x) ≤ b) ∧ S = T := ⟨T, h, rfl⟩

/-- The mesh condition is monotone in the exponent for `V ≥ 1`. -/
private theorem lat_mesh_mono {n : ℕ} {g : GridNodes n} {V A A' : ℝ} (h : g.MeshCond V A)
    (hV : 1 ≤ V) (hA : A' ≤ A) : g.MeshCond V A' :=
  h.trans (Real.rpow_le_rpow_of_exponent_le hV (by linarith))

/-- `e^{0.02} ≤ 1.03` and `e^{0.04} ≤ 1.05`. -/
private theorem lat_exp_small : Real.exp 0.02 ≤ 1.03 ∧ Real.exp 0.04 ≤ 1.05 := by
  have h1 := Real.exp_bound_div_one_sub_of_interval' (x := 0.02) (by norm_num) (by norm_num)
  have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 0.04) (by norm_num) (by norm_num)
  constructor
  · refine h1.le.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    norm_num
  · refine h2.le.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    norm_num

/-- `b` of the data of §13 is nonnegative. -/
private theorem lat_bQty_nonneg (d : RespData l) : 0 ≤ bQty d := by
  unfold bQty
  have h1 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun t ht => ht.1
  have h2 : 0 ≤ supNorm d.v := Real.iSup_nonneg fun _ => norm_nonneg _
  have h3 := Real.sqrt_nonneg (d.J 0 / d.m)
  linarith

section Assembly

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}

set_option hygiene false
local notation "§ν[" k "]" => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k) §ν[k]
local notation "§D0" => clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
local notation "§f[" k "]" => (if 3 * Real.log m.im - 1 ≤ gridTime g k then
  envPlus Bs (𝔪 / m.im) m.im (3 * Real.log m.im) (gridTime g k) else 0)

/-- The successful history of §13.9 from the node results: at every node (13.3) with error
`C_cΔ' ≤ C_*Y^{−.15}`, `J₀ ≤ B₃/2` and (13.9) [cl:basic]; at the nodes with `s ≤ s₁` the early
bounds of (13.4) [cl:envelope]; the two integrals after (13.4) as left Riemann sums through the
late sums `C₁/Y`, `C₃/Y`. -/
private theorem lat_good {E 𝔪 𝔟 ρ Ab Ca Cs Bs Cac Csc Δ' Cb Ce Cbe C₁ C₃ cg Cg : ℝ} {m : ℂ}
    {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}
    (h𝔪1 : 1 ≤ 𝔪) (hY1 : 1 ≤ m.im) (hu1 : 1 ≤ Real.log 𝔪)
    (hΛ : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hAb : 0 ≤ Ab) (hBs : 0 < Bs) (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) (hmesh1 : g.mesh ≤ 1)
    (hT : g.time (Fin.last n) ≤ 1 * Real.log 𝔪)
    (hCac0 : 0 ≤ Cac) (hCac : Cac ≤ Ca) (hCe : Ce ≤ Ca) (hCb : 0 ≤ Cb) (hCbe : 0 ≤ Cbe)
    (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hW : Csc * Δ' ≤ Cs * m.im ^ (-(0.15 : ℝ)))
    (hCs2 : 2 * Ab * Cb ≤ Cs) (hCs3 : 53 * Cbe + C₁ ≤ Cs) (hCs4 : 28 * Cbe ^ 2 + C₃ ≤ Cs)
    (hI1 : Cb * (1 + Real.log 𝔪) * lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) (1 / 2) ≤
      C₁ / m.im)
    (hI3 : (Cb * (1 + Real.log 𝔪)) ^ 2 * lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) 1 ≤
      C₃ / m.im)
    (hnode : ∀ k ≤ n, ((rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
      supNorm (fun x => (§D[k]).ν x - m / (m.im : ℂ)) +
        opNorm (analyticQ (§D[k]).G (§D[k]).β - refQ (analyticQ (§D0).G (§D0).β)
          (gridTime g k)) ≤ Csc * Δ' ∧
      (IsUnit (1 - analyticQ (§D[k]).G (§D[k]).β).det ∧
        OpNormLe (1 - analyticQ (§D[k]).G (§D[k]).β)⁻¹ Cac) ∧
      LoewnerLe ((1 - Csc * Δ') • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k))
        (§D[k]).Lap ∧
      LoewnerLe (§D[k]).Lap ((1 + Csc * Δ') • refL (§D0).Lap ((§D0).β / (§D0).m)
        (gridTime g k))) ∧
      (§D[k]).J 0 ≤ lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) (gridTime g k) / 2 ∧
      bQty (§D[k]) ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ((§D[k]).J 0 / (𝔪 / m.im)))
    (hearly : ∀ k ≤ n, gridTime g k ≤ 3 * Real.log m.im →
      (§D[k]).J 0 / (§D[k]).m ≤ Ce * Real.exp (-(gridTime g k)) / m.im ^ 2 ∧
      bQty (§D[k]) ≤ Cbe * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
        Real.exp (-(0.02 * gridTime g k))) :
    ω ∈ LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY0
  have hKm : ∀ k, (§D[k]).m = 𝔪 / m.im := fun k =>
    (show (1 : ℝ) / (1 / 𝔪 * m.im) = 𝔪 / m.im by field_simp)
  have hu0 : 0 ≤ Real.log 𝔪 := by linarith
  have hlY : 0 ≤ Real.log m.im := Real.log_nonneg hY1
  obtain ⟨-, -, hΔ0, -, -, hmono, hsb⟩ := lateSteps_grid g
  have hlb : 0 < Real.log 𝔟 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hAb (not_lt.1 h)
    linarith
  have hf0 : ∀ k, 0 ≤ §f[k] := fun k => by
    split_ifs
    · unfold envPlus; positivity
    · exact le_rfl
  have hCbe' : Cbe ≤ Cs := by linarith
  have hC₁' : C₁ ≤ Cs := by linarith
  have hC₃' : C₃ ≤ Cs := by nlinarith
  have hCbl : Cb * (1 + Real.log 𝔪) ≤ Cs * Real.log 𝔟 := by
    calc Cb * (1 + Real.log 𝔪) ≤ Cb * (2 * (Ab * Real.log 𝔟)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCb
      _ = 2 * Ab * Cb * Real.log 𝔟 := by ring
      _ ≤ Cs * Real.log 𝔟 := mul_le_mul_of_nonneg_right hCs2 hlb.le
  have hCb0 : 0 ≤ Cb * (1 + Real.log 𝔪) := by positivity
  -- the late bound on `b`
  have hbl : ∀ k ≤ n, 3 * Real.log m.im ≤ gridTime g k →
      bQty (§D[k]) ≤ Cb * (1 + Real.log 𝔪) * §f[k] ^ (1 / 2 : ℝ) := by
    intro k hk hs
    have hs' : 3 * Real.log m.im - 1 ≤ gridTime g k := by linarith
    simp only [hs', ↓reduceIte]
    rw [← Real.sqrt_eq_rpow]
    refine (hnode k hk).2.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hCb0)
    exact (lateSteps_envB hBs hK0 hY0 (by linarith)).2 (hnode k hk).2.1
  -- the pointwise bounds of the integrands
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Cbe * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hpt : ∀ k < n, bQty (§D[k]) ≤ A * Real.exp (-(0.02 * gridTime g k)) +
      Cb * (1 + Real.log 𝔪) * §f[k] ^ (1 / 2 : ℝ) := by
    intro k hk
    have h1 : 0 ≤ A * Real.exp (-(0.02 * gridTime g k)) := by positivity
    have h2 : 0 ≤ Cb * (1 + Real.log 𝔪) * §f[k] ^ (1 / 2 : ℝ) :=
      mul_nonneg hCb0 (Real.rpow_nonneg (hf0 k) _)
    by_cases hs : gridTime g k ≤ 3 * Real.log m.im
    · have := (hearly k hk.le hs).2
      rw [← hA] at this
      linarith
    · have := hbl k hk.le (le_of_not_ge hs)
      linarith
  have hY12 : 1 / m.im ≤ m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 := by
    have h1 : 1 / m.im ≤ m.im ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have h2 : 1 ≤ (1 + Real.log m.im) ^ 6 := one_le_pow₀ (by linarith)
    have h3 : 0 ≤ m.im ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  obtain ⟨he2, he4⟩ := lat_exp_small
  have hrs1 := lateSteps_rsExp g hmesh1 (a := 0.02) (by norm_num) n
  have hrs2 := lateSteps_rsExp g hmesh1 (a := 0.04) (by norm_num) n
  have hR1 := lateSteps_rsEnv (s₁ := 3 * Real.log m.im) g hmesh1 hBs.le hK0 hY0
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n ((hsb n).2.trans hT)
  have hR2 := lateSteps_rsEnv (s₁ := 3 * Real.log m.im) g hmesh1 hBs.le hK0 hY0
    (by norm_num : (0 : ℝ) < 1) le_rfl n ((hsb n).2.trans hT)
  -- the late sum of `Δs·b`
  have hlate1 : ∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) *
      (Cb * (1 + Real.log 𝔪) * §f[k] ^ (1 / 2 : ℝ)) ≤ C₁ / m.im := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hR1 hCb0).trans hI1)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [LateGood, Set.mem_ofPred_eq]
  refine ⟨fun k hk => ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩, hJ, hb⟩ := hnode k hk
    have hR := lateSteps_refL_nonneg h𝔪0 hcg hm hgap ((hsb k).1)
    refine ⟨h1, h2.trans hW, h3, lateSteps_opNormLe_mono h4 hCac0 hCac,
      fun f => (lateSteps_smul_mono hR (by linarith) f).trans (h5 f),
      fun f => (h6 f).trans (lateSteps_smul_mono hR (by linarith) f), fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨he1, he2'⟩ := hearly k hk hs
      refine ⟨he1.trans ?_, he2'.trans ?_⟩
      · gcongr
      · gcongr
    · rw [hKm k]
      refine ⟨(lateSteps_envB hBs hK0 hY0 (by linarith)).2 hJ, ?_⟩
      refine hb.trans ?_
      have hs0 := Real.sqrt_le_sqrt ((lateSteps_envB hBs hK0 hY0 (by linarith)).2 hJ)
      have := mul_le_mul hCbl hs0 (Real.sqrt_nonneg _) (hCb0.trans hCbl)
      linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have hsum : ∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) * bQty (§D[k]) ^ 1 ≤
          A * (∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) *
            Real.exp (-(0.02 * gridTime g k))) +
          ∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) *
            (Cb * (1 + Real.log 𝔪) * §f[k] ^ (1 / 2 : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [pow_one]
        have := mul_le_mul_of_nonneg_left (hpt k (Finset.mem_range.1 hk)) (hΔ0 k)
        linarith
      have hE1 : A * ∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) *
          Real.exp (-(0.02 * gridTime g k)) ≤ 53 * A := by
        have : Real.exp (0.02 * 1) * (1 / 1 + 1 / 0.02) ≤ 53 := by
          rw [mul_one]; norm_num; linarith
        exact (mul_le_mul_of_nonneg_left (hrs1.trans this) hA0).trans (le_of_eq (mul_comm _ _))
      have e : (-(((1 : ℕ) : ℝ) / 2)) = -(1 / 2 : ℝ) := by norm_num
      rw [e, show 6 * 1 = 6 by norm_num]
      have h3 : C₁ / m.im ≤ C₁ * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hY12 hC₁
      have h4 : 0 ≤ m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 := by positivity
      calc _ ≤ 53 * A + C₁ / m.im := by linarith
        _ ≤ (53 * Cbe + C₁) * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6) := by
            rw [hA]; linarith
        _ ≤ Cs * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6) :=
            mul_le_mul_of_nonneg_right hCs3 h4
        _ = _ := by ring
    · have hpt2 : ∀ k < n, bQty (§D[k]) ^ 2 ≤ A ^ 2 * Real.exp (-(0.04 * gridTime g k)) +
          (Cb * (1 + Real.log 𝔪)) ^ 2 * §f[k] ^ (1 : ℝ) := by
        intro k hk
        have hb0 := lat_bQty_nonneg (§D[k])
        rw [Real.rpow_one]
        have e1 : A ^ 2 * Real.exp (-(0.04 * gridTime g k)) =
            (A * Real.exp (-(0.02 * gridTime g k))) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
        have h1 : 0 ≤ (Cb * (1 + Real.log 𝔪)) ^ 2 * §f[k] := mul_nonneg (sq_nonneg _) (hf0 k)
        have h2 : 0 ≤ A * Real.exp (-(0.02 * gridTime g k)) := by positivity
        by_cases hs : gridTime g k ≤ 3 * Real.log m.im
        · have := (hearly k hk.le hs).2
          rw [← hA] at this
          rw [e1]
          have := pow_le_pow_left₀ hb0 this 2
          linarith
        · have h3 := hbl k hk.le (le_of_not_ge hs)
          have h4 := pow_le_pow_left₀ hb0 h3 2
          have e2 : (Cb * (1 + Real.log 𝔪) * §f[k] ^ (1 / 2 : ℝ)) ^ 2 =
              (Cb * (1 + Real.log 𝔪)) ^ 2 * §f[k] := by
            rw [mul_pow, ← Real.rpow_natCast (§f[k] ^ (1 / 2 : ℝ)),
              ← Real.rpow_mul (hf0 k)]
            norm_num
          have : 0 ≤ A ^ 2 * Real.exp (-(0.04 * gridTime g k)) := by positivity
          linarith
      have hsum : ∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) * bQty (§D[k]) ^ 2 ≤
          A ^ 2 * (∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) *
            Real.exp (-(0.04 * gridTime g k))) +
          (Cb * (1 + Real.log 𝔪)) ^ 2 * ∑ k ∈ Finset.range n,
            (gridTime g (k + 1) - gridTime g k) * §f[k] ^ (1 : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        have := mul_le_mul_of_nonneg_left (hpt2 k (Finset.mem_range.1 hk)) (hΔ0 k)
        linarith
      have hE2 : A ^ 2 * ∑ k ∈ Finset.range n, (gridTime g (k + 1) - gridTime g k) *
          Real.exp (-(0.04 * gridTime g k)) ≤ 28 * A ^ 2 := by
        have : Real.exp (0.04 * 1) * (1 / 1 + 1 / 0.04) ≤ 28 := by
          rw [mul_one]; norm_num; linarith
        exact (mul_le_mul_of_nonneg_left (hrs2.trans this) (sq_nonneg _)).trans
          (le_of_eq (mul_comm _ _))
      have hL2 : (Cb * (1 + Real.log 𝔪)) ^ 2 * ∑ k ∈ Finset.range n,
          (gridTime g (k + 1) - gridTime g k) * §f[k] ^ (1 : ℝ) ≤ C₃ / m.im :=
        (mul_le_mul_of_nonneg_left hR2 (sq_nonneg _)).trans hI3
      have e : (-(((2 : ℕ) : ℝ) / 2)) = -1 := by norm_num
      rw [e, show 6 * 2 = 12 by norm_num]
      have hA2 : A ^ 2 = Cbe ^ 2 * (m.im ^ (-1 : ℝ) * (1 + Real.log m.im) ^ 12) := by
        rw [hA, mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (m.im ^ (-(1 / 2 : ℝ))),
          ← Real.rpow_mul hY0.le]
        norm_num
        ring
      have h12 : 1 ≤ (1 + Real.log m.im) ^ 12 := one_le_pow₀ (by linarith)
      have h3 : C₃ / m.im ≤ C₃ * (m.im ^ (-1 : ℝ) * (1 + Real.log m.im) ^ 12) := by
        rw [div_eq_mul_one_div, one_div, ← Real.rpow_neg_one]
        have : 0 ≤ m.im ^ (-1 : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right this h12) hC₃
      have h4 : 0 ≤ m.im ^ (-1 : ℝ) * (1 + Real.log m.im) ^ 12 := by positivity
      calc _ ≤ 28 * A ^ 2 + C₃ / m.im := by linarith
        _ ≤ (28 * Cbe ^ 2 + C₃) * (m.im ^ (-1 : ℝ) * (1 + Real.log m.im) ^ 12) := by
            rw [hA2]; linarith
        _ ≤ Cs * (m.im ^ (-1 : ℝ) * (1 + Real.log m.im) ^ 12) :=
            mul_le_mul_of_nonneg_right hCs4 h4
        _ = _ := by ring
  · refine le_trans ?_ (hlate1.trans (div_le_div_of_nonneg_right hC₁' hY0.le))
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases hs : 3 * Real.log m.im ≤ gridTime g k
    · simp only [hs, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hbl k (Finset.mem_range.1 hk).le hs) (hΔ0 k)
    · simp only [hs, ↓reduceIte]
      exact mul_nonneg (hΔ0 k) (mul_nonneg hCb0 (Real.rpow_nonneg (hf0 k) _))

end Assembly


set_option maxHeartbeats 1000000 in
-- the assembly of the failure events and the union bound is one proof
/-- (13.3) and (13.4) of §13.9 on the grid, continued from `s₁` with
the late barrier and joined at `s₁` to §13.3 in the high ratio and to §13.8 (the hypothesis
`LowRatioOut`) in the low ratio. For the window exponent and the free gap constants there are
absolute `C_a`, `B_*`; for every `C_L ≥ 4`, `D_* > 0`, base exponent `A_b ≥ 1` and `a_ρ ≥ 19`
there are `C_*`, `A_g`, `𝔪₀` such that for `𝔪 ≥ 𝔪₀`, a base `0 < 𝔟 ≤ 2𝔪` with
`𝔪 ≤ 𝔟^{A_b}`, the window, the free root, the free gap data, and every grid with final time at
most `d₀ log 𝔟`, `d₀ = 10⁻¹⁰`, and mesh `≤ V^{−A_g}`, the successful history of §13.9 fails with
probability at most `𝔪^{−D_*}`. -/
theorem cl_late (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (hlo : LowRatioOut aE cg Cg) :
    ∃ Ca Bs : ℝ, 0 < Ca ∧ 0 < Bs ∧
    ∀ CL DS Ab aρ : ℝ, 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    (gridMeasure P).real
      (LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g)ᶜ ≤
      𝔪 ^ (-DS) := by
  have hc : 0 < min 1 cg := lt_min one_pos hcg
  have hCa1 : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc]
    linarith [min_le_left 1 cg]
  -- the absolute constants: (13.15) at `θ = 1/150`, the comparison, §13.3, §13.8, the scales
  obtain ⟨δθ, sθ, Cθ, 𝔪θ, hδθ, hinj⟩ := cl_inj cg Cg aE hcg haE (1 / 150) (by norm_num)
  obtain ⟨Cac, hCac, hcmp⟩ := cl_comparison aE cg Cg haE hcg hCg
  obtain ⟨Cah, Bsh, sss, Ceh, -, -, -, -, hhr⟩ := cl_highRatio aE cg Cg haE hcg hCg
  obtain ⟨Cal, Cε, -, -, hlo'⟩ := hlo
  obtain ⟨𝔪sc, hscale⟩ := late_scales aE haE
  obtain ⟨Bs, hBsdef⟩ : ∃ Bs : ℝ, Bs = 192 * max Cθ 1 := ⟨_, rfl⟩
  have hBs : 0 < Bs := by rw [hBsdef]; positivity
  have hCθB : 6 * Cθ ≤ 3 / 64 * Bs := by
    rw [hBsdef]; linarith [le_max_left Cθ 1, le_max_right Cθ 1]
  obtain ⟨Ca, hCadef⟩ : ∃ Ca : ℝ, Ca = max (max Cac 2) Cε := ⟨_, rfl⟩
  have hCa2 : 2 ≤ Ca := hCadef ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hCacCa : Cac ≤ Ca := hCadef ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hCεCa : Cε ≤ Ca := hCadef ▸ le_max_right _ _
  refine ⟨Ca, Bs, by linarith, hBs, ?_⟩
  intro CL DS Ab aρ hCL hDS hAb haρ
  -- the constants after `C_L, D_*`
  obtain ⟨C₄, hC₄, hfour⟩ := cl_fourth (4 / min 1 cg) (2 * CL + 10) hCa1 (by linarith)
  obtain ⟨δ₄, hδ₄, hfour'⟩ := hfour (1 / 64) (by norm_num)
  obtain ⟨Cb, hCb, hbq⟩ := bQty_le (4 / min 1 cg) (2 * CL + 10) hCa1 (by linarith)
  obtain ⟨Csc, δ₀, Agc, 𝔪c, hCsc, hδ₀, hcmp'⟩ :=
    hcmp CL (DS + 2) 1 aρ hCL (by linarith) one_pos (by norm_num) haρ
  obtain ⟨Csh, Cd, Agh, 𝔪h, -, hCd, hhr'⟩ :=
    hhr CL (DS + 2) 1 aρ hCL (by linarith) one_pos (by norm_num) haρ
  obtain ⟨Csl, Agl, 𝔪l, hCsl, hlo''⟩ :=
    hlo' CL (DS + 2) 1 aρ hCL (by linarith) one_pos (by norm_num) haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨C₁, A₁, 𝔪e, hC₁, hA₁, hexp⟩ :=
    highRatioSteps_expand aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪s, hmeas⟩ := hiStep_measurable aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min aE 1 / (4 * Real.pi) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; have := lt_min haE one_pos; positivity
  obtain ⟨Ce, hCedef⟩ : ∃ Ce : ℝ, Ce = max 2 Cε := ⟨_, rfl⟩
  have hCe2 : 2 ≤ Ce := hCedef ▸ le_max_left _ _
  have hCεCe : Cε ≤ Ce := hCedef ▸ le_max_right _ _
  have hCeCa : Ce ≤ Ca := by rw [hCedef]; exact max_le hCa2 hCεCa
  obtain ⟨Cbe, hCbedef⟩ : ∃ Cbe : ℝ, Cbe = max 1 Csl := ⟨_, rfl⟩
  have hCbe1 : 1 ≤ Cbe := hCbedef ▸ le_max_left _ _
  have hCslCbe : Csl ≤ Cbe := hCbedef ▸ le_max_right _ _
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = C₁ * (1 + 77) ^ 3 / Bs := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * CL + DS + 3 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; linarith
  obtain ⟨C1', hC1'⟩ : ∃ C : ℝ, C = 204 * Cb / c + 1 := ⟨_, rfl⟩
  obtain ⟨C2', hC2'⟩ : ∃ C : ℝ, C = 204 / c + 2 := ⟨_, rfl⟩
  obtain ⟨C3', hC3'⟩ : ∃ C : ℝ, C = 1 + 408 * Cb ^ 2 / c ^ 2 := ⟨_, rfl⟩
  have hC1'0 : 0 ≤ C1' := by rw [hC1']; positivity
  have hC2'0 : 0 ≤ C2' := by rw [hC2']; positivity
  have hC3'0 : 0 ≤ C3' := by rw [hC3']; positivity
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = Cd + 1 + C1' + Real.sqrt (101 + 1 / c + C2') := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hWdef]; positivity
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = min (min δ₀ (min 1 cg / (8 * Csc))) (δθ / (3 * Csc)) :=
    ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := hε₀ ▸ lt_min (lt_min hδ₀ (by positivity)) (by positivity)
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = max (max (Csc * W) (2 * Ab * Cb))
      (max (53 * Cbe + C1') (28 * Cbe ^ 2 + C3')) := ⟨_, rfl⟩
  have hCsW : Csc * W ≤ Cs := hCsdef ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hCs2 : 2 * Ab * Cb ≤ Cs := hCsdef ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hCs3 : 53 * Cbe + C1' ≤ Cs := hCsdef ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hCs4 : 28 * Cbe ^ 2 + C3' ≤ Cs := hCsdef ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hCs : 0 < Cs := lt_of_lt_of_le (by positivity) hCsW
  obtain ⟨U₀, hU₀⟩ : ∃ U : ℝ, U = max (max (max 1 (1 / c))
      (max (6 * Ce / c) (Real.exp ((sθ + 1) / 3 - Real.log c))))
      (max (max (Real.exp (2 - 3 * Real.log c)) (136 / (c ^ 4 * δ₄ ^ 3)))
        (8 * (104448 * C₄ * M) ^ 3 / c ^ 4)) := ⟨_, rfl⟩
  -- the thresholds on `𝔪`
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop,
      (𝔪θ ≤ 𝔪 ∧ 𝔪c ≤ 𝔪 ∧ 𝔪h ≤ 𝔪 ∧ 𝔪l ≤ 𝔪 ∧ 𝔪b ≤ 𝔪 ∧ 𝔪e ≤ 𝔪 ∧ 𝔪s ≤ 𝔪 ∧ 𝔪sc ≤ 𝔪) ∧
      (32 ≤ 𝔪 ∧ 98304 * κ ^ 2 ≤ 𝔪 ∧ 4096 * C₁ ^ 4 ≤ 𝔪 ∧ 2 * C₁ ≤ 𝔪 ∧ U₀ ≤ Real.log 𝔪) ∧
      (4 * Cb ^ 2 * Bs * (Real.log 𝔪 ^ (7 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        Bs ^ 2 * (Real.log 𝔪 ^ (11 : ℝ) / 𝔪 ^ (2 : ℝ)) ≤ 1 ∧
        Bs * (Real.log 𝔪 ^ (4 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        1 * (Real.log 𝔪 ^ (2 : ℝ) / 𝔪 ^ (1 / 3 : ℝ)) ≤ 1 ∧
        2 * Bs * (Real.log 𝔪 ^ (5 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        8 * (1024 * C₄ * M) ^ 3 * Bs * (Real.log 𝔪 ^ (7 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        512 * κ * (Real.log 𝔪 ^ (1 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        W * c ^ (-(0.15 : ℝ)) * Real.log 𝔪 ^ (-(0.15 : ℝ)) ≤ ε₀) := by
    have hL := Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_ge_atTop 𝔪θ, Filter.eventually_ge_atTop 𝔪c,
      Filter.eventually_ge_atTop 𝔪h, Filter.eventually_ge_atTop 𝔪l,
      Filter.eventually_ge_atTop 𝔪b, Filter.eventually_ge_atTop 𝔪e,
      Filter.eventually_ge_atTop 𝔪s, Filter.eventually_ge_atTop 𝔪sc,
      Filter.eventually_ge_atTop 32, Filter.eventually_ge_atTop (98304 * κ ^ 2),
      Filter.eventually_ge_atTop (4096 * C₁ ^ 4), Filter.eventually_ge_atTop (2 * C₁),
      hL.eventually_ge_atTop U₀,
      highRatioSteps_logPow (4 * Cb ^ 2 * Bs) 7 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (Bs ^ 2) 11 2 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow Bs 4 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow 1 2 (1 / 3) 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (2 * Bs) 5 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (8 * (1024 * C₄ * M) ^ 3 * Bs) 7 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (512 * κ) 1 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logNeg (W * c ^ (-(0.15 : ℝ))) 0.15 ε₀ (by norm_num) hε₀0]
      with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨h9, h10, h11, h12, h13⟩,
      ⟨h14, h15, h16, h17, h18, h19, h20, h21⟩⟩
  obtain ⟨𝔪N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Cs, max (max (max Agc Agh) Agl) 0 + 8 * A₁ + 2 * DS + 20, 𝔪N, hCs, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟 h𝔪𝔟 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh
  obtain ⟨⟨h𝔪θ, h𝔪c, h𝔪h, h𝔪l, h𝔪b, h𝔪e, h𝔪s, h𝔪sc⟩, ⟨h𝔪32, h𝔪κ, h𝔪C₁, h𝔪C₁', hU⟩,
    ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩⟩ := hN 𝔪 h𝔪
  -- the scales
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h hγ.le
  have hU1 : 1 ≤ U₀ := hU₀ ▸ le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))
  have hUc : 1 / c ≤ U₀ := hU₀ ▸ le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))
  have hUe : 6 * Ce / c ≤ U₀ := hU₀ ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))
  have hUθ : Real.exp ((sθ + 1) / 3 - Real.log c) ≤ U₀ := hU₀ ▸ le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hUl : Real.exp (2 - 3 * Real.log c) ≤ U₀ := hU₀ ▸ le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hU4 : 136 / (c ^ 4 * δ₄ ^ 3) ≤ U₀ := hU₀ ▸ le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hUs : 8 * (104448 * C₄ * M) ^ 3 / c ^ 4 ≤ U₀ := hU₀ ▸ le_trans (le_max_right _ _)
    (le_max_right _ _)
  have hu1 : 1 ≤ Real.log 𝔪 := hU1.trans hU
  have hu0 : 0 < Real.log 𝔪 := by linarith
  obtain ⟨hYlo, hYu⟩ := hscale 𝔪 h𝔪sc l hl E hE m hm
  have hcY : c * Real.log 𝔪 ≤ m.im := hcdef ▸ hYlo
  have hY1 : 1 ≤ m.im := by
    refine le_trans ?_ hcY
    have := mul_le_mul_of_nonneg_left (hUc.trans hU) hc0.le
    rwa [mul_one_div_cancel hc0.ne'] at this
  have hYCe : 6 * Ce ≤ m.im := by
    refine le_trans ?_ hcY
    have := mul_le_mul_of_nonneg_left (hUe.trans hU) hc0.le
    rwa [mul_div_cancel₀ _ hc0.ne'] at this
  have hlogY : Real.log c + Real.log (Real.log 𝔪) ≤ Real.log m.im := by
    rw [← Real.log_mul hc0.ne' hu0.ne']
    exact Real.log_le_log (by positivity) hcY
  have hlogu : ∀ t : ℝ, Real.exp t ≤ Real.log 𝔪 → t ≤ Real.log (Real.log 𝔪) := fun t h => by
    have := Real.log_le_log (Real.exp_pos t) h
    rwa [Real.log_exp] at this
  have hsθ : sθ ≤ 3 * Real.log m.im - 1 := by
    have := hlogu _ (hUθ.trans hU)
    linarith
  have hll : 2 * Real.log (Real.log 𝔪) < 3 * Real.log m.im - 1 := by
    have := hlogu _ (hUl.trans hU)
    linarith
  have hT1 : g.time (Fin.last n) ≤ 1 * Real.log 𝔪 := by
    refine hT.trans ?_
    rcases le_total (Real.log 𝔟) 0 with h0 | h0
    · have : (1e-10 : ℝ) * Real.log 𝔟 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) h0
      linarith
    · have h2 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
        rw [← Real.log_mul (by norm_num) h𝔪0.ne']
        exact Real.log_le_log h𝔟0 h𝔟
      have h3 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have : (1e-10 : ℝ) * Real.log 𝔟 ≤ 1e-10 * (1 + Real.log 𝔪) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      linarith
  have hΛ : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  have hK : 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im := by field_simp
  -- the sites
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl1 : 𝔪 ≤ (l : ℝ) := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl
  have hV𝔪 : 𝔪 ≤ V := hl1.trans (le_self_pow₀ (h𝔪1.trans hl1) (by norm_num))
  have hV1 : 1 ≤ V := h𝔪1.trans hV𝔪
  have hV0 : 0 < V := by linarith
  have hVC : V ≤ 𝔪 ^ (2 * CL) := by
    have h2 : (l : ℝ) ^ 2 ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ (by positivity) hlC 2
    rw [hV]
    refine h2.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
    ring_nf
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    rw [hV]; simp [Fintype.card_prod, ZMod.card, sq]
  -- the mesh
  set Ag : ℝ := max (max (max Agc Agh) Agl) 0 + 8 * A₁ + 2 * DS + 20 with hAg
  have hAg0 : 0 ≤ max (max (max Agc Agh) Agl) 0 := le_max_right _ _
  have hAgA : max (max Agc Agh) Agl ≤ max (max (max Agc Agh) Agl) 0 := le_max_left _ _
  have hmeshV : g.mesh ≤ V ^ (-Ag) := hmesh
  have hmc : g.MeshCond ((l : ℝ) ^ 2) Agc := lat_mesh_mono hmesh hV1
    (by linarith [le_max_left Agc Agh, le_max_left (max Agc Agh) Agl])
  have hmh : g.MeshCond ((l : ℝ) ^ 2) Agh := lat_mesh_mono hmesh hV1
    (by linarith [le_max_right Agc Agh, le_max_left (max Agc Agh) Agl])
  have hml : g.MeshCond ((l : ℝ) ^ 2) Agl := lat_mesh_mono hmesh hV1
    (by linarith [le_max_right (max Agc Agh) Agl])
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hmesh0 : 0 ≤ g.mesh := (lateSteps_grid g).2.1
  -- the late barrier
  have hb := lateBarrier_facts Bs (𝔪 / m.im) m.im (3 * Real.log m.im) hBs hK0 hY
  dsimp only at hb
  obtain ⟨hBc, hBlo, -, -, -, -, hBj⟩ := hb
  have hBpos : ∀ s, 0 < lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) s := fun s =>
    lt_of_lt_of_le hBs (hBlo s)
  have hBdiff : ∀ s, DifferentiableAt ℝ (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) s :=
    fun s => hBc.differentiable (by norm_num) s
  have hκB : ∀ s, 6 * Cθ / lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) s ≤ 3 / 64 :=
    fun s => by
      rw [div_le_iff₀ (hBpos s)]
      have := hBlo s
      linarith
  -- the thresholds in the form of the steps
  have hq1 : 4 * Cb ^ 2 * Bs * Real.log 𝔪 ^ 7 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hp1; exact hp1
  have hq2 : Bs ^ 2 * Real.log 𝔪 ^ 11 ≤ 𝔪 ^ 2 := by
    rw [Real.rpow_ofNat, Real.rpow_ofNat, mul_div_assoc', div_le_one (by positivity)] at hp2
    exact hp2
  have hq3 : Bs * Real.log 𝔪 ^ 4 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hp3; exact hp3
  have hq4 : Real.log 𝔪 ^ 2 ≤ 𝔪 ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_ofNat, one_mul, div_le_one (by positivity)] at hp4; exact hp4
  have hq5 : 2 * Bs * Real.log 𝔪 ^ 5 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hp5; exact hp5
  have hq6 : 8 * (1024 * C₄ * M) ^ 3 * Bs * Real.log 𝔪 ^ 7 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hp6; exact hp6
  have hq7 : 512 * κ * (Real.log 𝔪 / 𝔪) ≤ 1 := by
    rw [Real.rpow_one, Real.rpow_one] at hp7; exact hp7
  have hq9 : 4 * Cb ^ 2 * Bs * Real.log 𝔪 ^ 5 ≤ 𝔪 := by
    refine le_trans ?_ hq1
    have : Real.log 𝔪 ^ 5 ≤ Real.log 𝔪 ^ 7 := pow_le_pow_right₀ hu1 (by norm_num)
    have h0 : 0 ≤ 4 * Cb ^ 2 * Bs := by positivity
    exact mul_le_mul_of_nonneg_left this h0
  have hq4' : 136 ≤ c ^ 4 * δ₄ ^ 3 * Real.log 𝔪 := by
    have := hU4.trans hU
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hqs : 8 * (104448 * C₄ * M) ^ 3 ≤ c ^ 4 * Real.log 𝔪 := by
    have := hUs.trans hU
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  -- the tolerances of the stop: the early ones and the late Riemann sums
  obtain ⟨dMe, hdMe⟩ : ∃ d : ℝ, d = max (Cd * Real.log 𝔪 ^ (-(3 / 4 : ℝ)))
      (m.im ^ (-(0.45 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨bMe, hbMe⟩ : ∃ b : ℝ, b = max (100 * Real.log 𝔪 ^ (-(7 / 3 : ℝ)))
      (m.im ^ (-(1.3 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨dM, hdMdef⟩ : ∃ d : ℝ, d = dMe + Cb * (1 + Real.log 𝔪) *
      lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) (1 / 2) := ⟨_, rfl⟩
  obtain ⟨bM, hbMdef⟩ : ∃ b : ℝ, b = bMe +
      (lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) (2 / 3) +
        lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) 1) := ⟨_, rfl⟩
  have hrs0 : ∀ p : ℝ, 0 < p → 0 < lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) p :=
    fun p hp => lateSteps_rsC_pos hBs.le hK0 hY (by linarith) hp
  have hdMe0 : 0 ≤ dMe := hdMe ▸ le_max_of_le_right (by positivity)
  have hbMe0 : 0 ≤ bMe := hbMe ▸ le_max_of_le_right (by positivity)
  have hdM0 : 0 ≤ dM := by
    rw [hdMdef]; have := hrs0 (1 / 2) (by norm_num); positivity
  have hbM0 : 0 ≤ bM := by
    rw [hbMdef]; have := hrs0 (2 / 3) (by norm_num); have := hrs0 1 one_pos; positivity
  have hdM : dMe + Cb * (1 + Real.log 𝔪) *
      lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) (1 / 2) ≤ dM := hdMdef ▸ le_rfl
  have hbM : bMe + (lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) (2 / 3) +
      lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) 1) ≤ bM := hbMdef ▸ le_rfl
  have hT1' := lateSteps_T1 hc0 hY1 hYu hcY h𝔪0 hBs.le hCb.le hq1
  have hT2' := lateSteps_T2 hc0 hY1 hYu hcY h𝔪0 hBs.le hq2 hq3
  have hT3' := lateSteps_T3 hc0 hY1 hYu hcY h𝔪0 hBs.le hq9
  rw [← hC1'] at hT1'
  rw [← hC2'] at hT2'
  rw [← hC3'] at hT3'
  have hΔW : dM + Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤
      W * m.im ^ (-(0.15 : ℝ)) := by
    rw [hdMdef, hbMdef, hdMe, hbMe, hWdef]
    exact lateSteps_Δ hc0 hY1 hYu hcY h𝔪0 hCd.le hC1'0 hC2'0 hT1' hT2' hq4
  have hWε : W * m.im ^ (-(0.15 : ℝ)) ≤ ε₀ := by
    refine le_trans ?_ hp8
    have h1 : m.im ^ (-(0.15 : ℝ)) ≤ (c * Real.log 𝔪) ^ (-(0.15 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hcY (by norm_num)
    rw [Real.mul_rpow hc0.le hu0.le] at h1
    have := mul_le_mul_of_nonneg_left h1 hW0.le
    linarith
  set Δ' := dM + Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) with hΔ'
  have hΔε : Δ' ≤ ε₀ := hΔW.trans hWε
  have hΔ0 : 0 ≤ Δ' := by positivity
  have hη0 : 0 ≤ Csc * Δ' := by positivity
  have hη : Csc * Δ' ≤ min 1 cg / 8 := by
    have h := hΔε.trans (hε₀ ▸ (min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hηθ : 3 * (Csc * Δ') ≤ δθ := by
    have h := hΔε.trans (hε₀ ▸ min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hΔδ : Δ' ≤ δ₀ := hΔε.trans (hε₀ ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hW' : Csc * Δ' ≤ Cs * m.im ^ (-(0.15 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hΔW hCsc.le
    have h2 := mul_le_mul_of_nonneg_right hCsW (by positivity : (0 : ℝ) ≤ m.im ^ (-(0.15 : ℝ)))
    linarith
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  -- the early event: §13.3 in the high ratio, §13.8 in the low ratio
  obtain ⟨Early, hEarly⟩ : ∃ S : Set (GridSpace (Site l) n Ωs), S = {ω | ∀ k ≤ n,
      gridTime g k ≤ 3 * Real.log m.im →
      (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dMe ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bMe ∧
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
          ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).m ≤
        Ce * Real.exp (-(gridTime g k)) / m.im ^ 2 ∧
      bQty (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)) ≤
        Cbe * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
          Real.exp (-(0.02 * gridTime g k))} := ⟨_, rfl⟩
  have hEarlyP : (gridMeasure P).real Earlyᶜ ≤ 𝔪 ^ (-(DS + 2)) := by
    have hYL : ∀ s : ℝ, 0 ≤ m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
        Real.exp (-(0.02 * s)) := fun s => by
      have := Real.log_nonneg hY1
      positivity
    have he0 : ∀ s : ℝ, 0 ≤ Real.exp (-s) / m.im ^ 2 := fun s => by positivity
    by_cases hratio : Real.log 𝔪 ^ 2 < |E| / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im
    · have h := hhr' 𝔪 h𝔪h l hl hlC E hE m hm hgap hratio n Ωs P g hT1 hmh
      dsimp only at h
      refine le_trans (measureReal_mono ?_) h
      intro ω hω hG
      apply hω
      rw [hEarly]
      intro k hk hs
      obtain ⟨-, -, -, -, -, -, -, he, hbk, hI1, hI2, -⟩ := hG k hk hs
      rw [neg_mul] at hbk
      refine ⟨hI1.trans (hdMe ▸ le_max_left _ _), hI2.trans (hbMe ▸ le_max_left _ _),
        he.trans ?_, hbk.trans ?_⟩
      · rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hCe2 (he0 _)
      · have h0 := hYL (gridTime g k)
        calc _ = 1 * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
              Real.exp (-(0.02 * gridTime g k))) := by ring
          _ ≤ Cbe * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
              Real.exp (-(0.02 * gridTime g k))) := mul_le_mul_of_nonneg_right hCbe1 h0
          _ = _ := by ring
    · have h := hlo'' 𝔪 h𝔪l l hl hlC E hE m hm hgap (not_lt.1 hratio) n Ωs P g hT1 hml
      dsimp only at h
      refine le_trans (measureReal_mono ?_) h
      intro ω hω hG
      apply hω
      rw [hEarly]
      intro k hk hs
      obtain ⟨-, -, -, -, -, -, hI1, hI2, he, hbk⟩ := hG k hk hs
      rw [neg_mul] at hbk
      refine ⟨hI1.trans (hdMe ▸ le_max_right _ _), hI2.trans (hbMe ▸ le_max_right _ _),
        he.trans ?_, hbk.trans ?_⟩
      · rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hCεCe (he0 _)
      · have h0 := hYL (gridTime g k)
        calc _ = Csl * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
              Real.exp (-(0.02 * gridTime g k))) := by ring
          _ ≤ Cbe * (m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
              Real.exp (-(0.02 * gridTime g k))) := mul_le_mul_of_nonneg_right hCslCbe h0
          _ = _ := by ring
  -- (13.15) at `θ = 1/150`, the branches, (13.17) and (13.9) at the late barrier
  have hinj' := hinj 𝔪 h𝔪θ l hl E hE m hm hgap
  dsimp only at hinj'
  have hinj'' : ∀ (s : ℝ) (d : RespData l), (∀ x, 0 < d.mass x) →
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
      (∀ a, ∑ b, d.P a b = 1) →
      (∀ x, (1 - δθ) * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-s)) ≤
          d.mass x ∧
        d.mass x ≤ (1 + δθ) * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-s))) →
      LoewnerLe ((1 - δθ) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) d.Lap →
      LoewnerLe d.Lap ((1 + δθ) • refL
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) →
      sθ ≤ s → 𝔪 * Real.exp (s / 2) / m.im ^ (3 / 2 : ℝ) ≤ l →
      ∀ f : Site l → ℝ,
        ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ 1 / 150 * (∑ x, d.mass x * f x ^ 2) +
          (if s ≤ 2 * Real.log (Real.log 𝔪) then 𝔪 ^ (0.6 : ℝ) else Cθ) *
            (∑ x, d.mass x * |f x|) ^ 2 :=
    fun s d h1 h2 h3 h4 h5 h6 h7 h8 h9 f => (hinj' s d h1 h2 h3 h4 h5 h6 h7 h8 h9 f).1
  have hbranch' : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 →
      p.2 ≤ 1 * Real.log 𝔪 → comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∃ U : Set ((Site l → ℝ) × ℝ),
        BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪
          (fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0) U p ∧
        (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ := fun p ν₀ h1 h2 h3 => by
    have h := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ h1 h2 h3
    dsimp only at h
    exact ⟨_, h.1, h.2.1⟩
  have hfour'' : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (x : Site l),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
      (branchCl E (1 / 𝔪) m.im ν p).J 0 ≤
        lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) p.2 →
      3 * Real.log m.im - 2 ≤ p.2 →
      (gen (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν
          (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) x p' : ℂ)) p).re ≤
          -(1 + deriv (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) p.2 /
            lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) p.2) *
            fourthX E (1 / 𝔪) m.im ν (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) x p +
            6 * (∑ i, (branchCl E (1 / 𝔪) m.im ν p).mass i *
              (branchCl E (1 / 𝔪) m.im ν p).D i x *
              ∑ k, (branchCl E (1 / 𝔪) m.im ν p).P i k *
                (branchCl E (1 / 𝔪) m.im ν p).D k x) /
              lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) p.2 + 1 / 64 ∧
        ∑ j, ‖noiseCoef (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν
          (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) x p' : ℂ)) p j‖ ^ 2 ≤
          C₄ * (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im) p.2 / (𝔪 / m.im)) ^
            (1 / 3 : ℝ) := fun ν U p x hS hJ hs => by
    have hm' : (branchCl E (1 / 𝔪) m.im ν p).m = 𝔪 / m.im := hK
    have h := hfour' l E (1 / 𝔪) m.im 𝔪 ν U p
      (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) x hS (hBpos _) (hBdiff _) hJ
      (by rw [hm']; exact lateSteps_δ4 hc0 hY1 hYu hcY h𝔪0 hBs hδ₄.le hq5 hq4' hs)
    dsimp only at h
    rw [hm'] at h
    exact h
  have hbq' : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
      bQty (branchCl E (1 / 𝔪) m.im ν p) ≤ Cb * (1 + Real.log 𝔪) *
        Real.sqrt ((branchCl E (1 / 𝔪) m.im ν p).J 0 / (𝔪 / m.im)) := fun ν U p hS => by
    have hm' : (branchCl E (1 / 𝔪) m.im ν p).m = 𝔪 / m.im := hK
    have h := hbq l E (1 / 𝔪) m.im 𝔪 ν U p hS
    rw [hm'] at h
    exact h
  have hexp' := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap hY1 n Ωs g hT1
    (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) Bs 77 hBs (by norm_num) hBc hBlo hBj
  dsimp only at hexp'
  rw [← hκdef] at hexp'
  have hKx : 0 ≤ κ * V ^ A₁ := by positivity
  have hrem := lat_rem h𝔪1 hV𝔪 hu1 hκ0 (by linarith : A₁ + 1 ≤ Ag / 2) hmeshV hq7
  -- the stop `τ₃` of §13.9 and the claim after (13.7) at it
  have hτ : IsStopIdx (ι := Site l) 0 (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
      (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM) :=
    hiStop_isStopIdx E (1 / 𝔪) ρ m g _ dM bM
  have hstop : ∀ j, MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs |
      j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
        (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n} := by
    intro j
    have h := (hτ j).compl
    rw [Nat.zero_add] at h
    by_cases hj : j < n
    · convert h using 1
      ext ω
      simp [hj]
    · have he : {ω : GridSpace (Site l) n Ωs |
          j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
            (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (min_le_right _ _).trans (not_lt.mp hj)
      rw [he]
      exact @MeasurableSet.empty _ (gridPast j)
  have hstopW : ∀ j, MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs |
      lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
      j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
        (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n} := by
    intro j
    by_cases hk : lateSteps_k1 g (3 * Real.log m.im) ≤ j
    · simp only [hk, true_and]
      exact hstop j
    · simp only [hk, false_and, Set.ofPred_false]
      exact @MeasurableSet.empty _ (gridPast j)
  have hcl := hcmp' 𝔪 h𝔪c l hl hlC E hE m hm hgap dM bM hdM0 hbM0 hΔδ n Ωs P g hT1 hmc
    (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
      (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM) hτ
    (fun ω k hk => (hiStop_prefix E (1 / 𝔪) ρ m g _ hdM0 hbM0 ω).1 k hk)
  dsimp only at hcl
  obtain ⟨S0, hS0, hS0e⟩ := lat_ex hcl
  -- the scalar maximal inequality for `±` the stopped first-order coefficient from `k₁`
  have hpred := hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT1
    (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im))
  dsimp only at hpred
  obtain ⟨σ2, hσ2def⟩ : ∃ σ2 : ℝ, σ2 = 2 * C₄ *
      lateSteps_rsC Bs (𝔪 / m.im) m.im (1 * Real.log 𝔪) (1 / 3) := ⟨_, rfl⟩
  have hσ2 : 0 < σ2 := by rw [hσ2def]; have := hrs0 (1 / 3) (by norm_num); positivity
  have hcapω : ∀ (x : Site l) (ω : GridSpace (Site l) n Ωs),
      ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, (if lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
        j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
          (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n then
          hiStep_linProc E 𝔪 cg ρ m g (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) x j ω
          else 0) y ^ 2 ≤ σ2 := fun x ω => by
    rw [hσ2def]
    exact lateSteps_cap (ω := ω) (h𝔪1 := h𝔪1) (hY1 := hY1) (hT := hT1) (hbranch := hbranch')
      (hfour := hfour'') (hBs := hBs) (hK0 := hK0) (hmesh1 := hmesh1) hC₄.le hdM0 hbM0 x
  have hsig : 512 * σ2 * (2 * CL + DS + 3) * Real.log 𝔪 ≤ 1 := by
    rw [hσ2def, ← hMdef]
    exact lateSteps_sig hc0 hY1 hYu hcY h𝔪0 hBs.le hC₄.le hM0.le hq6 hqs
  have htail := lat_tail h𝔪0 hu1 hσ2 hVC hsig
  obtain ⟨S1, hS1, hS1'⟩ : ∃ S : Site l → Set (GridSpace (Site l) n Ωs),
      (∀ x, (gridMeasure P).real (S x) ≤
        Real.exp (-(1 / 16) ^ 2 / (2 * Real.sqrt σ2 ^ 2))) ∧
      ∀ ω, (∀ x, ω ∉ S x) → ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
        Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
          j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
            (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n then
            hiStep_linProc E 𝔪 cg ρ m g (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im))
              x j ω else 0) y * drawAt ω j y < 1 / 16 := by
    refine ⟨_, fun x => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (grid_scalar_maximal P g hγ (fun j ω => if lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
        j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
          (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n then
          hiStep_linProc E 𝔪 cg ρ m g (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im))
            x j ω else 0)
        (fun j => Measurable.ite (hstopW j) ((hpred x j).1) measurable_const)
        (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl)
        (fun _ _ _ => rfl) (Real.sqrt_pos.2 hσ2) (by norm_num)
        (fun ω => by rw [Real.sq_sqrt hσ2.le]; exact hcapω x ω)), ?_⟩
    intro ω hω x i hi
    by_contra h
    exact hω x ⟨i, hi, not_lt.1 h⟩
  obtain ⟨S2, hS2, hS2'⟩ : ∃ S : Site l → Set (GridSpace (Site l) n Ωs),
      (∀ x, (gridMeasure P).real (S x) ≤
        Real.exp (-(1 / 16) ^ 2 / (2 * Real.sqrt σ2 ^ 2))) ∧
      ∀ ω, (∀ x, ω ∉ S x) → ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
        Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
          j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
            (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n then
            -hiStep_linProc E 𝔪 cg ρ m g (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im))
              x j ω else 0) y * drawAt ω j y < 1 / 16 := by
    refine ⟨_, fun x => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (grid_scalar_maximal P g hγ (fun j ω => if lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
        j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
          (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n then
          -hiStep_linProc E 𝔪 cg ρ m g (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im))
            x j ω else 0)
        (fun j => Measurable.ite (hstopW j) ((hpred x j).1.neg) measurable_const)
        (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl)
        (fun _ _ _ => rfl) (Real.sqrt_pos.2 hσ2) (by norm_num)
        (fun ω => by
          rw [Real.sq_sqrt hσ2.le]
          refine le_trans (le_of_eq ?_) (hcapω x ω)
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp)), ?_⟩
    intro ω hω x i hi
    by_contra h
    exact hω x ⟨i, hi, not_lt.1 h⟩
  -- the chaos of the stopped second-order coefficient from `k₁`
  obtain ⟨S3, hS3, hS3e⟩ := lat_exf (fun x => grid_quadChaos P g (γ := 1 / 𝔪) (h := κ * V ^ A₁)
    (r := 1 / 32) (by norm_num)
    (fun j ω => if lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
      j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
        (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n then
      hiStep_quadProc E 𝔪 cg ρ m g (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) x j ω
      else 0)
    (fun j => Measurable.ite (hstopW j) ((hpred x j).2) measurable_const)
    (fun j ω a b => by
      by_cases hj : lateSteps_k1 g (3 * Real.log m.im) ≤ j ∧
          j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
            (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n
      · simp only [hj, and_self, ↓reduceIte]
        by_cases hg : comparisonStep_good E 𝔪 cg ρ m g ω j
        · exact (hexp' x ω j hg).1 a b
        · simp only [hiStep_quadProc, hg, ↓reduceIte, Matrix.zero_apply, abs_zero]
          exact hKx
      · simp only [hj, ↓reduceIte, Matrix.zero_apply, abs_zero]
        exact hKx))
  simp only [hcard] at hS3
  -- the step ball and the cubic sum
  have hr₁0 : 0 < 1 / C₁ * V ^ (-A₁) := by positivity
  have hmr := lat_ballMesh h𝔪1 hV𝔪 hC₁0 (by linarith : A₁ + 1 ≤ Ag) hmeshV h𝔪C₁'
  obtain ⟨S4, hS4, hS4e⟩ := lat_ex (grid_stepBall (ι := Site l) (Ωs := Ωs) P g (1 / 𝔪) hr₁0 hmr)
  rw [hcard] at hS4
  have htc0 : 0 < V ^ (-(A₁ + 1)) := by positivity
  obtain ⟨S5, hS5, hS5e⟩ := lat_ex (grid_cubeSum (ι := Site l) (Ωs := Ωs) P g (1 / 𝔪) htc0)
  rw [hcard] at hS5
  -- the step-variance sums
  obtain ⟨hs2, hs32⟩ := stepVar_sum_pow_le g hγ
  have hs2' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ V ^ (-Ag) := by
    refine hs2.trans (le_trans ?_ hmeshV)
    exact mul_le_of_le_one_left hmesh0 (pow_le_one₀ hγ.le hγ1)
  have hs32' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) ≤ V ^ (-(Ag / 2)) := by
    refine hs32.trans (le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.rpow_le_one hγ.le hγ1 (by norm_num))) ?_)
    calc Real.sqrt g.mesh ≤ Real.sqrt (V ^ (-Ag)) := Real.sqrt_le_sqrt hmeshV
      _ = V ^ (-(Ag / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf
  have hs32'0 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (highRatioSteps_stepVar g hγ.le j).1 _
  have hBch := lat_chB (κ := κ) h𝔪1 hV𝔪 hDS.le (by linarith : 6 + 2 * A₁ + DS ≤ Ag) hs2' h𝔪κ
  have hBball := lat_ballB h𝔪1 hV𝔪 hDS.le hC₁0 (by linarith : 2 + 4 * A₁ + DS ≤ Ag) hs2' h𝔪C₁
  have hBcube := lat_cubeB (A₁ := A₁) h𝔪1 hV𝔪 hDS.le (by linarith : 6 + 2 * A₁ + 2 * DS ≤ Ag)
    hs32'0 hs32' h𝔪32
  have hBcmp := lat_cmpB (DS := DS) (by linarith : (2 : ℝ) ≤ 𝔪)
  -- off the failure events the history is successful
  have hsub : (LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g)ᶜ ⊆
      Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪ S4 ∪ S5 := by
    intro ω hω
    by_contra hS
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_exists,
      not_not] at hS
    obtain ⟨⟨⟨⟨⟨⟨hE0, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hS
    rw [hEarly] at hE0
    rw [hS0e] at h0
    rw [hS3e] at h3
    rw [hS4e] at h4
    rw [hS5e] at h5
    have hcmpω : ∀ k ≤ min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g
        (lateBarrier Bs (𝔪 / m.im) m.im (3 * Real.log m.im)) dM bM ω) n,
        (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
        supNorm (fun x => (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
          ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).ν x - m / (m.im : ℂ)) +
          opNorm (analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
            ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).G
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
              ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).β -
            refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
              (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) (gridTime g k)) ≤
          Csc * Δ' ∧
        (IsUnit (1 - analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
            ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).G
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
              ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).β).det ∧
          OpNormLe (1 - analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
            ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).G
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
              ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).β)⁻¹ Cac) ∧
        LoewnerLe ((1 - Csc * Δ') • refL
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
          ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
            (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) (gridTime g k))
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
            ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).Lap ∧
        LoewnerLe (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
            ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).Lap
          ((1 + Csc * Δ') • refL
            (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
            ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
              (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) (gridTime g k)) := by
      intro k hk
      have h : ¬ _ := fun hh => h0 ⟨k, hk, hh⟩
      simp only [not_or, not_not, not_lt] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨Option.isNone_eq_false_iff.1 (Bool.eq_false_iff.2 h1), h2, h3, h4, h5⟩
    have hcore := lateSteps_core (h𝔪1 := h𝔪1) (hY1 := hY1) (hcg := hcg) (hm := hm)
      (hgap := hgap) (hl4 := hl) (hT := hT1) (hη0 := hη0) (hη := hη) (hηθ := hηθ)
      (hcmp := hcmpω) (hinj := hinj'') (hbranch := hbranch') (hfour := hfour'') (hbq := hbq')
      (hBs := hBs) (hK := hK) (hK0 := hK0) (hκ := hκB) (hsθ := hsθ) (hll := hll)
      (hmesh1 := hmesh1) (hCb := hCb)
      (hearly := fun k hk hs => ⟨(hE0 k hk hs).1, (hE0 k hk hs).2.1, (hE0 k hk hs).2.2.1⟩)
      (hCe := by linarith) (hYCe := hYCe) (hdM := hdM) (hbM := hbM)
      (hexp := fun x k hg => hexp' x ω k hg) (hmax := hS1' ω h1) (hmax' := hS2' ω h2)
      (hch := fun x i hi => by
        by_contra h
        exact h3 x ⟨i, hi, not_lt.1 h⟩)
      (hball := fun j hj => by
        simp only [Set.mem_ofPred_eq, not_exists, not_le] at h4
        have h := h4 ⟨j, hj⟩
        rw [← gridTime_succ_sub g ⟨j, hj⟩] at h
        exact h)
      (hcube := by
        by_contra h
        exact h5 (not_lt.1 h))
      (hKx := hKx) (hrem := hrem)
    refine hω (lat_good h𝔪1 hY1 hu1 hΛ (by linarith) hBs hcg hm hgap hmesh1 hT1 hCac.le hCacCa
      hCeCa hCb.le (by linarith) hC1'0 hC3'0 hW' hCs2 hCs3 hCs4 hT1' hT3' (fun k hk => ?_)
      (fun k hk hs => ⟨(hE0 k hk hs).2.2.1, (hE0 k hk hs).2.2.2⟩))
    obtain ⟨hk1, hk2, hk3⟩ := hcore k hk
    exact ⟨hcmpω k hk1, hk2, hk3⟩
  -- the union bound
  have hU : (gridMeasure P).real (Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪
      S4 ∪ S5) ≤
      (gridMeasure P).real Earlyᶜ + (gridMeasure P).real S0 +
        (∑ x, (gridMeasure P).real (S1 x)) + (∑ x, (gridMeasure P).real (S2 x)) +
        (∑ x, (gridMeasure P).real (S3 x)) + (gridMeasure P).real S4 +
        (gridMeasure P).real S5 := by
    have u := fun s t => measureReal_union_le (μ := gridMeasure (ι := Site l) P) s t
    have i1 := measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site l) P) S1
    have i2 := measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site l) P) S2
    have i3 := measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site l) P) S3
    have u6 := u (Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪ S4) S5
    have u5 := u (Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x)) S4
    have u4 := u (Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x)) (⋃ x, S3 x)
    have u3 := u (Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x)) (⋃ x, S2 x)
    have u2 := u (Earlyᶜ ∪ S0) (⋃ x, S1 x)
    have u1 := u Earlyᶜ S0
    linarith
  have hsc : ∀ (F : Site l → ℝ) (c : ℝ), (∀ x, F x ≤ c) → ∑ x, F x ≤ V * c := fun F c hF => by
    calc ∑ x, F x ≤ ∑ _x : Site l, c := Finset.sum_le_sum fun x _ => hF x
      _ = V * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hP1 := hsc _ _ hS1
  have hP2 := hsc _ _ hS2
  have hP3 := hsc _ _ hS3
  have hMp : 0 < 𝔪 ^ (-DS) := by positivity
  calc (gridMeasure P).real (LateGood (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g)ᶜ ≤
        (gridMeasure P).real (Earlyᶜ ∪ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪
          S4 ∪ S5) := measureReal_mono hsub
    _ ≤ 𝔪 ^ (-DS) := by linarith


end Anderson2D.Evol
