module

public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.Budget
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Interval1
public import Anderson2D.Native.Interval2Reg
public import Anderson2D.Native.History
public import Anderson2D.Native.Shift
public import Anderson2D.Native.Rows
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.GridStep
public import Anderson2D.Grid.Trunc
public import Anderson2D.Host.Spatial

/-!
# Initial bounds, the joint bound and admission

(40.11) [ct:initial], (40.12) [ct:joint], the admission `y > b^{1/5}` at the regularized root,
the producers of cell grids and grid nodes, and two identities of the scales.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

/-- The torus Hamiltonian is symmetric. -/
private theorem initial_ham_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

/-- The scaled base matrix `Y(Ĥ_v − E)` shifted by a real diagonal is real symmetric. -/
private theorem initial_realSym (Y E : ℝ) (v Z : Site L → ℝ) :
    RealSym (respHam' (ctNative Y E v) Z) := by
  have hent : ∀ x z, respHam' (ctNative Y E v) Z x z =
      ((Y * (torusHam L v x z - if x = z then E else 0) + if x = z then Z x else 0 : ℝ) : ℂ) := by
    intro x z
    by_cases h : x = z
    · subst h
      simp [respHam', ctNative]
    · simp [respHam', ctNative, h]
  refine ⟨Matrix.IsHermitian.ext fun x z => ?_, fun x z => by rw [hent]; exact Complex.ofReal_im _⟩
  rw [hent, hent, star_def, Complex.conj_ofReal, (initial_ham_symm v).apply x z]
  by_cases h : x = z
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The scaled pencil of (40.6) at `z = −i` over the potential `v + Y⁻¹Z + w` is the pencil of
the base `ctNative` shifted by `Z` and by the diagonal `Yw − iY(a + δ)`. -/
private theorem initial_pencil_eq (Y E δ η β : ℝ) (v Z w a : Site L → ℝ) (hY : 0 < Y)
    (hβ : β = Y ^ 2 * η) (ν : Site L → ℂ) :
    fieldPencil ((Y : ℂ) • ((torusHam L (v + Y⁻¹ • Z + w)).map (fun t => (t : ℂ)) +
      (-Complex.I) • diagonal (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * δ) • 1)) (Y * E)
      (Y ^ 2 * η) ν =
    fieldPencil (respHam' (ctNative Y E v) Z + diagonal (fun x =>
      ((Y * w x : ℝ) : ℂ) - Complex.I * ((Y * (a x + δ) : ℝ) : ℂ))) 0 β ν := by
  have hH : ∀ i j, torusHam L (v + Y⁻¹ • Z + w) i j =
      torusHam L v i j + (if i = j then Y⁻¹ * Z i + w i else 0) := by
    intro i j
    simp only [torusHam, Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  subst hβ
  ext i j
  by_cases h : i = j
  · subst h
    simp only [fieldPencil, respHam', ctNative, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul,
      hH, ite_true]
    push_cast
    field_simp
    ring
  · simp only [fieldPencil, respHam', ctNative, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h,
      smul_eq_mul, hH, h, ite_false]
    push_cast
    ring

/-- The field of the regularized state at `−i` over `v + Y⁻¹Z + w` is the positive root of the
scaled pencil. -/
private theorem initial_regState_nu (Y E δ γ s : ℝ) (v Z w a : Site L → ℝ) (hY : 0 < Y)
    (hγ : 0 < γ) (hδ : 0 < δ) (ha : ∀ x, 0 ≤ a x) (ν' : Site L → ℂ)
    (hroot : IsPositiveRoot (respHam' (ctNative Y E v) Z + diagonal (fun x =>
      ((Y * w x : ℝ) : ℂ) - Complex.I * ((Y * (a x + δ) : ℝ) : ℂ))) 0 (remVar γ s) ν') :
    (ctRegState Y E δ γ s (v + Y⁻¹ • Z + w) a (-Complex.I)).ν = ν' := by
  have hβ0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = remVar γ s / Y ^ 2 := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hβη : remVar γ s = Y ^ 2 * η := by rw [hη]; field_simp
  have hpe := initial_pencil_eq Y E δ η (remVar γ s) v Z w a hY hβη ν'
  obtain ⟨hs1, hs2, hs3⟩ := hroot
  have hsc := ctRoot_scaled (torusHam L (v + Y⁻¹ • Z + w)) a E δ η Y hY (-Complex.I) ν'
    (by rw [hpe]; exact hs1) (fun x => by rw [hpe]; exact hs2 x) (fun x => (hs3 x).le)
  have huniq := ctRoot_exists_unique (torusHam L (v + Y⁻¹ • Z + w)) (initial_ham_symm _) a ha E δ η
    hδ hη0 (-Complex.I) (by simp)
  have hctRoot : ctRoot (torusHam L (v + Y⁻¹ • Z + w)) a E δ η (-Complex.I) =
      fun x => (Y : ℂ) * ν' x := by
    have hex : ∃ ν, IsCtRoot (torusHam L (v + Y⁻¹ • Z + w)) a E δ η (-Complex.I) ν :=
      ⟨_, hsc.1⟩
    unfold ctRoot
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact huniq.unique hex.choose_spec hsc.1
  funext x
  change ((Y⁻¹ : ℝ) : ℂ) * ctRoot (torusHam L (v + Y⁻¹ • Z + w)) a E δ (remVar γ s / Y ^ 2)
    (-Complex.I) x = ν' x
  rw [← hη, hctRoot]
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have : ((Y⁻¹ : ℝ) : ℂ) * (Y : ℂ) = 1 := by push_cast; field_simp
  rw [← mul_assoc, this, one_mul]

/-- For `0 < b ≤ 1/1024`: `b^{1/5} + 4 b^{−5} b^{100} < b^{1/10}`. -/
private theorem initial_admit_num (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1 / 1024) :
    b ^ (1 / 5 : ℝ) + 4 * (b ^ (-(5 : ℝ)) * b ^ (100 : ℕ)) < b ^ (1 / 10 : ℝ) := by
  have ht0 : 0 < b ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hb _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  rw [← ht] at ht0 ⊢
  have htb : t ^ 10 = b := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  have ht2 : b ^ (1 / 5 : ℝ) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  have h95 : b ^ (-(5 : ℝ)) * b ^ (100 : ℕ) = t ^ 950 := by
    have e : b ^ (-(5 : ℝ)) * b ^ (100 : ℕ) = b ^ 95 := by
      rw [Real.rpow_neg hb.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e, ← htb, ← pow_mul]
  have htle : t ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have : (1 / 2 : ℝ) ^ 10 < t ^ 10 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [htb] at this
    norm_num at this
    linarith
  rw [ht2, h95]
  have h1 : t ^ 2 ≤ t / 2 := by nlinarith
  have h2 : t ^ 950 ≤ t * (1 / 16) := by
    have h3 : t ^ 949 ≤ (1 / 2) ^ 949 := pow_le_pow_left₀ ht0.le htle 949
    have h16 : ((1 / 2 : ℝ)) ^ 949 ≤ 1 / 16 := by
      calc ((1 / 2 : ℝ)) ^ 949 ≤ (1 / 2) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
        _ = 1 / 16 := by norm_num
    calc t ^ 950 = t * t ^ 949 := by ring
      _ ≤ t * (1 / 16) := mul_le_mul_of_nonneg_left (h3.trans h16) ht0.le
  linarith

/-- A cyclic window `{t : (t − a).val < w}` meets at most `w / (κ₋ℓ) + 2` arcs of a partition
into cyclic arcs comparable to `ℓ`. -/
private theorem initial_arc_window {k : ℕ} {cz : ZMod L → Fin k} {κm κp ℓ : ℝ} (hκm : 0 < κm)
    (hℓ : 0 < ℓ) (h : ArcComparable cz κm κp ℓ) (a : ZMod L) (w : ℕ) :
    ((Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card : ℝ) ≤
      w / (κm * ℓ) + 2 := by
  have hκℓ : 0 < κm * ℓ := mul_pos hκm hℓ
  choose b lb hlb0 hlbl hmem' hlow' _ using h
  have hstart : ∀ j, cz (b j) = j := fun j => (hmem' j _).2 (by simpa using hlb0 j)
  have hw0 : (0 : ℝ) ≤ w / (κm * ℓ) := by positivity
  by_cases hfull : ∃ j₀, lb j₀ = L
  · obtain ⟨j₀, hj₀⟩ := hfull
    have hall : ∀ t, cz t = j₀ := fun t => (hmem' j₀ t).2 (by rw [hj₀]; exact ZMod.val_lt _)
    have hsub : (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j) ⊆ {j₀} :=
      fun j hj => by
        obtain ⟨t, -, ht⟩ := (Finset.mem_filter.1 hj).2
        rw [Finset.mem_singleton, ← ht, hall t]
    have := (Finset.card_le_card hsub).trans (by simp : ({j₀} : Finset (Fin k)).card ≤ 1)
    have h1 : ((Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card : ℝ)
        ≤ 1 := by exact_mod_cast this
    linarith
  · have hlow : ∀ j, κm * ℓ ≤ lb j := fun j => (hlow' j).resolve_right fun e => hfull ⟨j, e⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈κm * ℓ⌉₊ = m := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ Nat.ceil_pos.2 hκℓ
    have hmlb : ∀ j, m ≤ lb j := fun j => hm ▸ Nat.ceil_le.2 (hlow j)
    have hmle : κm * ℓ ≤ m := hm ▸ Nat.le_ceil _
    obtain ⟨T, hT⟩ : ∃ T, (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j
        ).filter (fun j => (b j - a).val < w) = T := ⟨_, rfl⟩
    have hsub : (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j) ⊆
        insert (cz a) T := by
      intro j hj
      obtain ⟨t, hs, htj⟩ := (Finset.mem_filter.1 hj).2
      have hr : (t - b j).val < lb j := (hmem' j t).1 htj
      rw [Finset.mem_insert, ← hT]
      rcases le_or_gt (t - b j).val (t - a).val with hle | hlt
      · refine Or.inr (Finset.mem_filter.2 ⟨hj, ?_⟩)
        have e : b j - a = (t - a) - (t - b j) := by ring
        rw [e, ZMod.val_sub hle]
        omega
      · refine Or.inl (((hmem' j a).2 ?_).symm)
        have e : a - b j = (t - b j) - (t - a) := by ring
        rw [e, ZMod.val_sub hlt.le]
        omega
    have hTlen : ∀ j ∈ T, (b j - a).val < w := fun j hj => by
      rw [← hT] at hj
      exact (Finset.mem_filter.1 hj).2
    have key : ∀ j j', (b j - a).val ≤ (b j' - a).val →
        (b j - a).val / m = (b j' - a).val / m → j = j' := by
      intro j j' hle e
      have hd : (b j' - a).val - (b j - a).val < m := by
        have h1 := Nat.div_add_mod (b j - a).val m
        have h2 := Nat.div_add_mod (b j' - a).val m
        have h3 := Nat.mod_lt (b j' - a).val hm0
        rw [e] at h1
        omega
      have hv : (b j' - b j).val < lb j := by
        have e' : b j' - b j = (b j' - a) - (b j - a) := by ring
        rw [e', ZMod.val_sub hle]
        exact hd.trans_le (hmlb j)
      exact ((hmem' j _).2 hv).symm.trans (hstart j')
    have hTcard : T.card ≤ w / m + 1 := by
      have hmaps : ∀ j ∈ T, (b j - a).val / m ∈ Finset.range (w / m + 1) := fun j hj =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hTlen j hj).le))
      have hinj : Set.InjOn (fun j => (b j - a).val / m) T := fun j _ j' _ e => by
        rcases le_total (b j - a).val (b j' - a).val with hle | hle
        · exact key j j' hle e
        · exact (key j' j hle e.symm).symm
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have h1 : (Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card ≤
        w / m + 2 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have h2 : (((Finset.univ.filter fun j : Fin k => ∃ t, (t - a).val < w ∧ cz t = j).card : ℕ) : ℝ)
        ≤ ((w / m : ℕ) : ℝ) + 2 := by exact_mod_cast h1
    have h3 : ((w / m : ℕ) : ℝ) ≤ (w : ℝ) / m := Nat.cast_div_le
    have h4 : (w : ℝ) / m ≤ w / (κm * ℓ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hκℓ hmle
    linarith

/-- A point within cyclic distance `R` of `v` lies in the window of length `2R + 1` starting at
`v − R`. -/
private theorem initial_window (u v : ZMod L) (R : ℕ) (h : cyclicDist v u ≤ R) :
    (u - (v - R)).val < 2 * R + 1 := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h1 | h1
  · have e : u - (v - (R : ZMod L)) = ((R - (v - u).val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · have e : u - (v - (R : ZMod L)) = (((u - v).val + R : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- The mass of a cell is at most `C₀²`, by the cell test on the field. -/
private theorem initial_cell_mass (d : RespData L) (G : CellGrid L) (C₀ : ℝ) (hh0 : 0 ≤ d.h)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (I : Fin G.k₁ × Fin G.k₂) : ∑ a ∈ cellSet G I, d.mass a ≤ C₀ ^ 2 := by
  have h1 : ∀ a, d.mass a ≤ d.h * ‖d.ν a‖ ^ 2 := fun a => by
    unfold RespData.mass RespData.y
    refine mul_le_mul_of_nonneg_left ?_ hh0
    have := Complex.abs_im_le_norm (d.ν a)
    nlinarith [abs_nonneg (d.ν a).im, sq_abs (d.ν a).im]
  calc ∑ a ∈ cellSet G I, d.mass a ≤ ∑ a ∈ cellSet G I, d.h * ‖d.ν a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = d.h * ∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2 := by rw [Finset.mul_sum]
    _ = (Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hh0, Real.sq_sqrt (Finset.sum_nonneg fun a _ => by positivity)]
    _ ≤ C₀ ^ 2 := pow_le_pow_left₀ (by positivity) (hcell I) 2

/-- The mass of a scaled ball: `c(B_r(b)) ≤ C₀² ((2r + 1)/κ₋ + 2)²`, from the cell test and the
number of cells meeting a window. -/
private theorem initial_ball_mass (d : RespData L) (G : CellGrid L) (C₀ κm κp : ℝ)
    (hκ : 0 < κm) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (hcomp : G.Comparable κm κp (ellOf d)) (b : Site L) (r : ℝ) (hr : 0 ≤ r) :
    ∑ x, (if d.rho b x ≤ r then d.mass x else 0) ≤ C₀ ^ 2 * ((2 * r + 1) / κm + 2) ^ 2 := by
  have hs0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh0
  have hs1 : Real.sqrt d.h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hℓ : ellOf d = 1 / Real.sqrt d.h := rfl
  have hℓ1 : 1 ≤ ellOf d := by rw [hℓ, le_div_iff₀ hs0]; linarith
  have hℓ0 : 0 < ellOf d := by linarith
  have hsℓ : Real.sqrt d.h * ellOf d = 1 := by rw [hℓ]; field_simp
  have hmass0 : ∀ x, 0 ≤ d.mass x := fun x => by unfold RespData.mass; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ⌊r * ellOf d⌋₊ = R := ⟨_, rfl⟩
  have hRle : (R : ℝ) ≤ r * ellOf d := hR ▸ Nat.floor_le (by positivity)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Finset (Fin G.k₁), S₁ = Finset.univ.filter fun j =>
      ∃ t, (t - (b.1 - R)).val < 2 * R + 1 ∧ G.cx t = j := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Finset (Fin G.k₂), S₂ = Finset.univ.filter fun j =>
      ∃ t, (t - (b.2 - R)).val < 2 * R + 1 ∧ G.cy t = j := ⟨_, rfl⟩
  have hball : ∀ x : Site L, d.rho b x ≤ r → G.cell x ∈ S₁ ×ˢ S₂ := by
    intro x hx
    have h1 : (torusDist b x : ℝ) ≤ r * ellOf d := by
      have h0 : (torusDist b x : ℝ) * Real.sqrt d.h ≤ r := hx
      calc (torusDist b x : ℝ) = (torusDist b x : ℝ) * (Real.sqrt d.h * ellOf d) := by
            rw [hsℓ, mul_one]
        _ = ((torusDist b x : ℝ) * Real.sqrt d.h) * ellOf d := by ring
        _ ≤ r * ellOf d := mul_le_mul_of_nonneg_right h0 hℓ0.le
    have h2 : torusDist b x ≤ R := hR ▸ Nat.le_floor h1
    have h3 : cyclicDist b.1 x.1 ≤ R := (le_max_left _ _).trans h2
    have h4 : cyclicDist b.2 x.2 ≤ R := (le_max_right _ _).trans h2
    rw [Finset.mem_product, hS₁, hS₂]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨x.1, initial_window x.1 b.1 R h3, rfl⟩, ⟨x.2, initial_window x.2 b.2 R h4, rfl⟩⟩
  have hcount : ((S₁ ×ˢ S₂).card : ℝ) ≤ ((2 * r + 1) / κm + 2) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
    have e1 := initial_arc_window hκ hℓ0 hcomp.1 (b.1 - R) (2 * R + 1)
    have e2 := initial_arc_window hκ hℓ0 hcomp.2 (b.2 - R) (2 * R + 1)
    rw [← hS₁] at e1
    rw [← hS₂] at e2
    have hb : ((2 * R + 1 : ℕ) : ℝ) / (κm * ellOf d) + 2 ≤ (2 * r + 1) / κm + 2 := by
      have h5 : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * r + 1) * ellOf d := by
        push_cast
        nlinarith
      have h6 : ((2 * R + 1 : ℕ) : ℝ) / (κm * ellOf d) ≤ (2 * r + 1) / κm := by
        rw [div_le_div_iff₀ (by positivity) hκ]
        nlinarith
      linarith
    exact mul_le_mul (e1.trans hb) (e2.trans hb) (Nat.cast_nonneg _) (by positivity)
  calc ∑ x, (if d.rho b x ≤ r then d.mass x else 0)
      ≤ ∑ x, (if G.cell x ∈ S₁ ×ˢ S₂ then d.mass x else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hball x h1) h2
        · exact hmass0 x
        · exact le_rfl
    _ = ∑ I ∈ S₁ ×ˢ S₂, ∑ a ∈ cellSet G I, d.mass a := by
        have e : ∀ x, (if G.cell x ∈ S₁ ×ˢ S₂ then d.mass x else 0) =
            ∑ I ∈ S₁ ×ˢ S₂, (if G.cell x = I then d.mass x else 0) := fun x => by
          rw [Finset.sum_ite_eq]
        simp_rw [e]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [cellSet, Finset.sum_filter]
    _ ≤ ∑ I ∈ S₁ ×ˢ S₂, C₀ ^ 2 :=
        Finset.sum_le_sum fun I _ => initial_cell_mass d G C₀ hh0.le hcell I
    _ = ((S₁ ×ˢ S₂).card : ℝ) * C₀ ^ 2 := by simp
    _ ≤ ((2 * r + 1) / κm + 2) ^ 2 * C₀ ^ 2 :=
        mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = C₀ ^ 2 * ((2 * r + 1) / κm + 2) ^ 2 := by ring

/-- The decay sum `∑_x c_x (1 + ρ_bx)^{−6}` is bounded by the mass of the balls of integer radius
and the series `∑ (j + 1)^{−4}`. -/
private theorem initial_decay_sum (d : RespData L) (G : CellGrid L) (C₀ κm κp : ℝ)
    (hκ : 0 < κm) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (hcomp : G.Comparable κm κp (ellOf d)) (b : Site L) :
    ∑ x, d.mass x / (1 + d.rho b x) ^ 6 ≤
      C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := by
  have hmass0 : ∀ x, 0 ≤ d.mass x := fun x => by unfold RespData.mass; positivity
  have hrho0 : ∀ x, 0 ≤ d.rho b x := fun x => by unfold RespData.rho; positivity
  obtain ⟨jx, hjx⟩ : ∃ jx : Site L → ℕ, ∀ x, jx x = ⌊d.rho b x⌋₊ := ⟨_, fun _ => rfl⟩
  have hpt : ∀ x, d.mass x / (1 + d.rho b x) ^ 6 ≤ d.mass x / (1 + (jx x : ℝ)) ^ 6 := by
    intro x
    have h1 : (jx x : ℝ) ≤ d.rho b x := by rw [hjx]; exact Nat.floor_le (hrho0 x)
    have h2 : (1 + (jx x : ℝ)) ^ 6 ≤ (1 + d.rho b x) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    exact div_le_div_of_nonneg_left (hmass0 x) (by positivity) h2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Finset.univ.sup jx + 1 := ⟨_, rfl⟩
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Site L)), jx x ∈ Finset.range N := fun x _ =>
    Finset.mem_range.2 (by
      rw [hN]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := jx) (Finset.mem_univ x)))
  have hK : ∀ y : ℕ, (2 * ((y : ℝ) + 1) + 1) / κm + 2 ≤ (3 + 2 * κm) / κm * ((y : ℝ) + 1) := by
    intro y
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    rw [div_add' _ _ _ hκ.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκ]
    nlinarith
  have hfib : ∀ y : ℕ, ∑ x ∈ Finset.univ.filter (fun x => jx x = y),
      d.mass x / (1 + (jx x : ℝ)) ^ 6 ≤
      C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * (1 / ((y : ℝ) + 1) ^ 4) := by
    intro y
    have h1 : ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x / (1 + (jx x : ℝ)) ^ 6 =
        (1 / (1 + (y : ℝ)) ^ 6) * ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
      ring
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x ≤
        ∑ x, (if d.rho b x ≤ (y : ℝ) + 1 then d.mass x else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h3 h4
      · exact le_rfl
      · exfalso
        apply h4
        have : d.rho b x < (jx x : ℝ) + 1 := by rw [hjx]; exact Nat.lt_floor_add_one _
        rw [h3] at this
        linarith
      · exact hmass0 x
      · exact le_rfl
    have h3 := initial_ball_mass d G C₀ κm κp hκ hh0 hh1 hcell hcomp b ((y : ℝ) + 1) (by positivity)
    have h4 : C₀ ^ 2 * ((2 * ((y : ℝ) + 1) + 1) / κm + 2) ^ 2 ≤
        C₀ ^ 2 * (((3 + 2 * κm) / κm) ^ 2 * ((y : ℝ) + 1) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hK y) 2
    have h5 : (0 : ℝ) < 1 / (1 + (y : ℝ)) ^ 6 := by positivity
    calc _ = (1 / (1 + (y : ℝ)) ^ 6) * ∑ x ∈ Finset.univ.filter (fun x => jx x = y), d.mass x := h1
      _ ≤ (1 / (1 + (y : ℝ)) ^ 6) * (C₀ ^ 2 * (((3 + 2 * κm) / κm) ^ 2 * ((y : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) h5.le
      _ = C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * (1 / ((y : ℝ) + 1) ^ 4) := by
          field_simp
          ring
  have hsum : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 4) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 4))
    simpa [Nat.cast_add, Nat.cast_one] using this
  calc ∑ x, d.mass x / (1 + d.rho b x) ^ 6 ≤ ∑ x, d.mass x / (1 + (jx x : ℝ)) ^ 6 :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ y ∈ Finset.range N, ∑ x ∈ Finset.univ.filter (fun x => jx x = y),
          d.mass x / (1 + (jx x : ℝ)) ^ 6 := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ y ∈ Finset.range N, C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * (1 / ((y : ℝ) + 1) ^ 4) :=
        Finset.sum_le_sum fun y _ => hfib y
    _ = C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑ y ∈ Finset.range N, 1 / ((y : ℝ) + 1) ^ 4 := by
        rw [Finset.mul_sum]
    _ ≤ C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)

/-- `(1 + t)^N ≤ 2^N (1 + t^N)` for `t ≥ 0`. -/
private theorem initial_pow_split (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  rcases le_total t 1 with h | h
  · have h1 : (1 + t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have h2 : 0 ≤ t ^ N := by positivity
    have h3 : (0 : ℝ) ≤ 2 ^ N := by positivity
    nlinarith
  · have h1 : (1 + t) ^ N ≤ (2 * t) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    rw [mul_pow] at h1
    have h3 : (0 : ℝ) ≤ 2 ^ N := by positivity
    have h4 : (0 : ℝ) ≤ t ^ N := by positivity
    nlinarith

/-- `t^M ≤ 1 + t^N` for `t ≥ 0` and `M ≤ N`. -/
private theorem initial_pow_le (t : ℝ) (ht : 0 ≤ t) {M N : ℕ} (h : M ≤ N) :
    t ^ M ≤ 1 + t ^ N := by
  rcases le_total t 1 with h1 | h1
  · have := pow_le_one₀ ht h1 (n := M)
    have h2 : 0 ≤ t ^ N := by positivity
    linarith
  · have := pow_le_pow_right₀ h1 h
    linarith

/-- The moment `∑_x c_x (1 + ρ_bx)^p D_bx` is bounded, for `p ≤ k`: Cauchy–Schwarz against the
decay sum, with `J₀ + J_{2n} ≤ C_n`. -/
private theorem initial_moment (k n : ℕ) (hn : k + 20 ≤ n) (d : RespData L) (G : CellGrid L)
    (C₀ Cn κm κp : ℝ) (hκ : 0 < κm) (hm : 0 < d.m) (hh0 : 0 < d.h)
    (hh1 : d.h ≤ 1) (hy : ∀ a, 0 < d.y a)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (hcomp : G.Comparable κm κp (ellOf d)) (hJ : d.J 0 + d.J (2 * n) ≤ Cn) (p : ℕ)
    (hp : p ≤ k) (b : Site L) :
    ∑ x, d.mass x * (1 + d.rho b x) ^ p * d.D b x ≤
      (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
        (2 ^ (2 * k + 7) * Cn) + 1 := by
  have hmass0 : ∀ x, 0 < d.mass x := fun x => by
    unfold RespData.mass
    have := hy x
    positivity
  have hD0 : ∀ a x, 0 ≤ d.D a x := fun a x => by
    unfold RespData.D
    have := hmass0 a
    have := hmass0 x
    positivity
  have hrho0 : ∀ x, 0 ≤ d.rho b x := fun x => by unfold RespData.rho; positivity
  have hdecay := initial_decay_sum d G C₀ κm κp hκ hh0 hh1 hcell hcomp b
  -- the weighted second moment of `D`
  have hJ0 : ∑ x, d.mass x * d.D b x ^ 2 ≤ d.J 0 := by
    have e : ∑ x, d.mass x * d.D b x ^ 2 = ∑ x, d.mass x * d.rho b x ^ (2 * 0) * d.D b x ^ 2 := by
      simp
    rw [e]
    exact le_ciSup (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * 0) * d.D a x ^ 2)
      (Set.finite_range _).bddAbove b
  have hJ2 : ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2 ≤ d.J (2 * n) :=
    le_ciSup (f := fun a => ∑ x, d.mass x * d.rho a x ^ (2 * (2 * n)) * d.D a x ^ 2)
      (Set.finite_range _).bddAbove b
  have hpt : ∀ x, (1 + d.rho b x) ^ (2 * p + 6) ≤
      2 ^ (2 * p + 6) * (2 + d.rho b x ^ (2 * (2 * n))) := by
    intro x
    have h1 := initial_pow_split (d.rho b x) (hrho0 x) (2 * p + 6)
    have h2 := initial_pow_le (d.rho b x) (hrho0 x) (M := 2 * p + 6) (N := 2 * (2 * n))
      (by omega)
    have h3 : (0 : ℝ) ≤ 2 ^ (2 * p + 6) := by positivity
    nlinarith
  have hE : ∑ x, d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2 ≤
      2 ^ (2 * k + 7) * Cn := by
    have h1 : ∑ x, d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2 ≤
        2 ^ (2 * p + 6) * (2 * (∑ x, d.mass x * d.D b x ^ 2) +
          ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by
      calc ∑ x, d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2
          ≤ ∑ x, 2 ^ (2 * p + 6) * (2 * (d.mass x * d.D b x ^ 2) +
              d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := hpt x
            have h4 : 0 ≤ d.mass x * d.D b x ^ 2 := by have := hmass0 x; positivity
            calc d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2
                = (d.mass x * d.D b x ^ 2) * (1 + d.rho b x) ^ (2 * p + 6) := by ring
              _ ≤ (d.mass x * d.D b x ^ 2) * (2 ^ (2 * p + 6) * (2 + d.rho b x ^ (2 * (2 * n)))) :=
                  mul_le_mul_of_nonneg_left this h4
              _ = 2 ^ (2 * p + 6) * (2 * (d.mass x * d.D b x ^ 2) +
                    d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by ring
        _ = 2 ^ (2 * p + 6) * (2 * (∑ x, d.mass x * d.D b x ^ 2) +
              ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h5 : 0 ≤ ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2 :=
      Finset.sum_nonneg fun x _ => by have := hmass0 x; have := hrho0 x; positivity
    have h6 : (2 : ℝ) ^ (2 * p + 6) ≤ 2 ^ (2 * k + 6) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h7 : 2 * (∑ x, d.mass x * d.D b x ^ 2) +
        ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2
        ≤ 2 * Cn := by linarith
    have h8 : (0 : ℝ) ≤ 2 * (∑ x, d.mass x * d.D b x ^ 2) +
        ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2 := by
      have : 0 ≤ ∑ x, d.mass x * d.D b x ^ 2 :=
        Finset.sum_nonneg fun x _ => by have := hmass0 x; positivity
      linarith
    calc _ ≤ 2 ^ (2 * p + 6) * (2 * (∑ x, d.mass x * d.D b x ^ 2) +
          ∑ x, d.mass x * d.rho b x ^ (2 * (2 * n)) * d.D b x ^ 2) := h1
      _ ≤ 2 ^ (2 * k + 6) * (2 * Cn) :=
          mul_le_mul h6 h7 h8 (by positivity)
      _ = 2 ^ (2 * k + 7) * Cn := by ring
  -- Cauchy–Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (d.mass x) / (1 + d.rho b x) ^ 3)
    (fun x => Real.sqrt (d.mass x) * (1 + d.rho b x) ^ (p + 3) * d.D b x)
  have hfg : ∀ x, Real.sqrt (d.mass x) / (1 + d.rho b x) ^ 3 *
      (Real.sqrt (d.mass x) * (1 + d.rho b x) ^ (p + 3) * d.D b x) =
      d.mass x * (1 + d.rho b x) ^ p * d.D b x := by
    intro x
    have h2 : (1 + d.rho b x) ^ 3 ≠ 0 := by have := hrho0 x; positivity
    have h3 : (1 + d.rho b x) ≠ 0 := by have := hrho0 x; positivity
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (d.mass x) := ⟨_, rfl⟩
    have h1 : s * s = d.mass x := by rw [hs]; exact Real.mul_self_sqrt (hmass0 x).le
    rw [← hs, ← h1, pow_add]
    field_simp
  have hf2 : ∀ x, (Real.sqrt (d.mass x) / (1 + d.rho b x) ^ 3) ^ 2 =
      d.mass x / (1 + d.rho b x) ^ 6 := by
    intro x
    rw [div_pow, Real.sq_sqrt (hmass0 x).le, ← pow_mul]
  have hg2 : ∀ x, (Real.sqrt (d.mass x) * (1 + d.rho b x) ^ (p + 3) * d.D b x) ^ 2 =
      d.mass x * (1 + d.rho b x) ^ (2 * p + 6) * d.D b x ^ 2 := by
    intro x
    rw [mul_pow, mul_pow, Real.sq_sqrt (hmass0 x).le, ← pow_mul]
    congr 2
    ring
  simp only [hfg, hf2, hg2] at hcs
  set S := ∑ x, d.mass x * (1 + d.rho b x) ^ p * d.D b x with hS
  have hS2 : S ^ 2 ≤ (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
      (2 ^ (2 * k + 7) * Cn) := by
    refine hcs.trans (mul_le_mul hdecay hE ?_ ?_)
    · exact Finset.sum_nonneg fun x _ => by
        have := hmass0 x; have := hrho0 x; have := hD0 b x; positivity
    · have : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := tsum_nonneg fun j => by positivity
      positivity
  nlinarith [sq_nonneg (S - 1)]

/-- The torus distance is at most the side. -/
private theorem initial_torusDist_le (a x : Site L) : (torusDist a x : ℝ) ≤ L := by
  have h1 : cyclicDist a.1 x.1 ≤ L := (min_le_left _ _).trans (ZMod.val_lt _).le
  have h2 : cyclicDist a.2 x.2 ≤ L := (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast max_le h1 h2

/-- The squared scaled distance is at most `hV`, `V = L²`. -/
private theorem initial_rho_sq (d : RespData L) (hh0 : 0 ≤ d.h) (a x : Site L) :
    d.rho a x ^ 2 ≤ d.h * (L : ℝ) ^ 2 := by
  unfold RespData.rho
  rw [mul_pow, Real.sq_sqrt hh0, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (initial_torusDist_le a x) 2) hh0

/-- The total mass `∑_x c_x ≤ C₁ (1 + hV)`, `V = L²`. -/
private theorem initial_total_mass (d : RespData L) (G : CellGrid L) (C₀ κm κp : ℝ)
    (hκ : 0 < κm) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (hcomp : G.Comparable κm κp (ellOf d)) :
    ∑ x, d.mass x ≤ 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 * (1 + d.h * (L : ℝ) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (L : ℝ) * Real.sqrt d.h := ⟨_, rfl⟩
  have hs0 : 0 ≤ Real.sqrt d.h := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hall : ∀ x : Site L, d.rho 0 x ≤ u := by
    intro x
    rw [hu]
    unfold RespData.rho
    exact mul_le_mul_of_nonneg_right (initial_torusDist_le _ _) hs0
  have h1 := initial_ball_mass d G C₀ κm κp hκ hh0 hh1 hcell hcomp 0 u hu0
  have e : ∑ x, d.mass x = ∑ x, (if d.rho 0 x ≤ u then d.mass x else 0) :=
    Finset.sum_congr rfl fun x _ => by simp [hall x]
  rw [e]
  refine h1.trans ?_
  have hu2 : u ^ 2 = d.h * (L : ℝ) ^ 2 := by
    rw [hu, mul_pow, Real.sq_sqrt hh0.le]
    ring
  have h2 : (2 * u + 1) / κm + 2 ≤ (2 + 2 * κm) / κm * (1 + u) := by
    rw [div_add' _ _ _ hκ.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκ]
    nlinarith
  have h3 : ((2 * u + 1) / κm + 2) ^ 2 ≤ ((2 + 2 * κm) / κm) ^ 2 * (2 * (1 + u ^ 2)) := by
    calc ((2 * u + 1) / κm + 2) ^ 2 ≤ ((2 + 2 * κm) / κm * (1 + u)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
      _ = ((2 + 2 * κm) / κm) ^ 2 * (1 + u) ^ 2 := by rw [mul_pow]
      _ ≤ ((2 + 2 * κm) / κm) ^ 2 * (2 * (1 + u ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - u)]) (sq_nonneg _)
  calc C₀ ^ 2 * ((2 * u + 1) / κm + 2) ^ 2
      ≤ C₀ ^ 2 * (((2 + 2 * κm) / κm) ^ 2 * (2 * (1 + u ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 * (1 + d.h * (L : ℝ) ^ 2) := by rw [hu2]; ring

/-- `‖C_ab‖² = 𝔪 c_a c_b D_ab`. -/
private theorem initial_C_sq (d : RespData L) (hmass : ∀ a, 0 < d.mass a) (hm : 0 < d.m)
    (a b : Site L) : ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := by
  unfold RespData.D
  have := hmass a
  have := hmass b
  field_simp

/-- The moment `∑_{a,x} ρ_ax^p ‖C_ax‖² ≤ 𝔪 (∑_a c_a) C_S` for `p ≤ k`. -/
private theorem initial_C_moment (k n : ℕ) (hn : k + 20 ≤ n) (d : RespData L) (G : CellGrid L)
    (C₀ Cn κm κp : ℝ) (hκ : 0 < κm) (hm : 0 < d.m) (hh0 : 0 < d.h) (hh1 : d.h ≤ 1)
    (hy : ∀ a, 0 < d.y a)
    (hcell : ∀ I, Real.sqrt d.h * Real.sqrt (∑ a ∈ cellSet G I, ‖d.ν a‖ ^ 2) ≤ C₀)
    (hcomp : G.Comparable κm κp (ellOf d)) (hJ : d.J 0 + d.J (2 * n) ≤ Cn) (p : ℕ)
    (hp : p ≤ k) :
    ∑ a, ∑ x, d.rho a x ^ p * ‖d.C a x‖ ^ 2 ≤ d.m * (∑ a, d.mass a) *
      ((C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
        (2 ^ (2 * k + 7) * Cn) + 1) := by
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    unfold RespData.mass
    have := hy x
    positivity
  have hrho0 : ∀ a x, 0 ≤ d.rho a x := fun a x => by unfold RespData.rho; positivity
  have hD0 : ∀ a x, 0 ≤ d.D a x := fun a x => by
    unfold RespData.D
    have := hmass a
    have := hmass x
    positivity
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ∑ x, d.rho a x ^ p * ‖d.C a x‖ ^ 2 =
      d.m * d.mass a * ∑ x, d.mass x * d.rho a x ^ p * d.D a x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [initial_C_sq d hmass hm a x]
    ring
  have h2 : ∑ x, d.mass x * d.rho a x ^ p * d.D a x ≤
      ∑ x, d.mass x * (1 + d.rho a x) ^ p * d.D a x := by
    refine Finset.sum_le_sum fun x _ => ?_
    have : d.rho a x ^ p ≤ (1 + d.rho a x) ^ p :=
      pow_le_pow_left₀ (hrho0 a x) (by linarith) p
    have := hD0 a x
    have := hmass x
    gcongr
  have h3 := initial_moment k n hn d G C₀ Cn κm κp hκ hm hh0 hh1 hy hcell hcomp hJ p hp a
  rw [h1]
  have h4 : 0 ≤ d.m * d.mass a := by have := hmass a; positivity
  calc d.m * d.mass a * ∑ x, d.mass x * d.rho a x ^ p * d.D a x
      ≤ d.m * d.mass a * ((C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 *
          ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) * (2 ^ (2 * k + 7) * Cn) + 1) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) h4
    _ = d.m * d.mass a * ((C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 *
          ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) * (2 ^ (2 * k + 7) * Cn) + 1) := rfl

/-- `∑_{a,b} ‖C_ab‖² ≤ 𝔪 ∑_x c_x`, by the column identity. -/
private theorem initial_C_total (d : RespData L)
    (hward : ∀ x, ∑ a, ‖d.C a x‖ ^ 2 ≤ d.m * d.mass x) :
    ∑ a, ∑ b, ‖d.C a b‖ ^ 2 ≤ d.m * ∑ x, d.mass x := by
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => hward x

/-- The weights of the two-copy matrix are nonnegative. -/
private theorem initial_twoW_nonneg (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L)
    (i : Site L ⊕ Site L) : 0 ≤ twoW Y δ a d i := by
  cases i <;> simp only [twoW, Sum.elim_inl, Sum.elim_inr] <;> exact Real.sqrt_nonneg _

/-- The modulus of an entry of the two-copy matrix. -/
private theorem initial_T_norm (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L)
    (i j : Site L ⊕ Site L) :
    ‖ctTwo Y δ a d i j‖ =
      twoW Y δ a d i * ‖d.G (twoSite i) (twoSite j)‖ * twoW Y δ a d j := by
  unfold ctTwo
  rw [Matrix.of_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (initial_twoW_nonneg Y δ a d i),
    Real.norm_of_nonneg (initial_twoW_nonneg Y δ a d j)]

/-- The modulus of an entry of `C = β[√y]G[√y]`. -/
private theorem initial_C_norm (d : RespData L) (hβ : 0 ≤ d.β) (a b : Site L) :
    ‖d.C a b‖ = d.β * Real.sqrt (d.y a) * ‖d.G a b‖ * Real.sqrt (d.y b) := by
  unfold RespData.C
  rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hβ, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The active block of the two-copy matrix is `C` in modulus. -/
private theorem initial_T_inl (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hβ : 0 ≤ d.β)
    (a₁ a₂ : Site L) :
    ‖ctTwo Y δ a d (Sum.inl a₁) (Sum.inl a₂)‖ = ‖d.C a₁ a₂‖ := by
  rw [initial_T_norm, initial_C_norm d hβ]
  simp only [twoW, twoSite, Sum.elim_inl, id]
  have h := Real.mul_self_sqrt hβ
  rcases le_or_gt 0 (d.y a₁) with h1 | h1
  · rcases le_or_gt 0 (d.y a₂) with h2 | h2
    · rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
      conv_rhs => rw [← h]
      ring
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ h2.le),
        Real.sqrt_eq_zero_of_nonpos h2.le]
      ring
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ h1.le),
      Real.sqrt_eq_zero_of_nonpos h1.le]
    ring

/-- If `B ≤ β[y]`, every entry of the two-copy matrix is at most the matching entry of `C`. -/
private theorem initial_T_le (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hβ : 0 ≤ d.β)
    (hB : ∀ x, Y * (a x + δ) ≤ d.β * d.y x) (i j : Site L ⊕ Site L) :
    ‖ctTwo Y δ a d i j‖ ≤ ‖d.C (twoSite i) (twoSite j)‖ := by
  have hw : ∀ i, twoW Y δ a d i ≤ Real.sqrt (d.β * d.y (twoSite i)) := by
    intro i
    cases i with
    | inl x => exact le_rfl
    | inr x => exact Real.sqrt_le_sqrt (hB x)
  have hsq : ∀ i, Real.sqrt (d.β * d.y (twoSite i)) = Real.sqrt d.β * Real.sqrt (d.y (twoSite i)) :=
    fun i => Real.sqrt_mul hβ _
  rw [initial_T_norm, initial_C_norm d hβ]
  have h := Real.mul_self_sqrt hβ
  calc twoW Y δ a d i * ‖d.G (twoSite i) (twoSite j)‖ * twoW Y δ a d j
      ≤ Real.sqrt (d.β * d.y (twoSite i)) * ‖d.G (twoSite i) (twoSite j)‖ *
          Real.sqrt (d.β * d.y (twoSite j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)) (hw j)
          (initial_twoW_nonneg Y δ a d j) (by positivity)
    _ = d.β * Real.sqrt (d.y (twoSite i)) * ‖d.G (twoSite i) (twoSite j)‖ *
          Real.sqrt (d.y (twoSite j)) := by
        rw [hsq i, hsq j]
        conv_rhs => rw [← h]
        ring

/-- Summing a function of the lattice site over the two copies gives twice the sum. -/
private theorem initial_sum_two (φ : Site L → ℝ) :
    ∑ i : Site L ⊕ Site L, φ (twoSite i) = 2 * ∑ a, φ a := by
  rw [Fintype.sum_sum_type]
  simp only [twoSite, Sum.elim_inl, Sum.elim_inr, id]
  ring

/-- Summing over both indices of the two-copy matrix gives four times the sum. -/
private theorem initial_sum_four (F : Site L → Site L → ℝ) :
    ∑ i : Site L ⊕ Site L, ∑ j : Site L ⊕ Site L, F (twoSite i) (twoSite j) =
      4 * ∑ a, ∑ b, F a b := by
  have h1 : ∀ i : Site L ⊕ Site L, ∑ j : Site L ⊕ Site L, F (twoSite i) (twoSite j) =
      2 * ∑ b, F (twoSite i) b := fun i => initial_sum_two (fun b => F (twoSite i) b)
  simp_rw [h1]
  rw [← Finset.mul_sum, initial_sum_two (fun a => ∑ b, F a b)]
  ring

/-- The scalars of the regularized state: `𝔪 = 1/γ > 0`, `β = γe^{−s} > 0`, `h = β/𝔪 ∈ (0, 1]`
and `𝔪h = β`. -/
private theorem initial_scalars (Y E δ γ s : ℝ) (v a : Site L → ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hs : 0 ≤ s) :
    0 < (ctRegState Y E δ γ s v a (-Complex.I)).m ∧
      0 < (ctRegState Y E δ γ s v a (-Complex.I)).β ∧
      0 < (ctRegState Y E δ γ s v a (-Complex.I)).h ∧
      (ctRegState Y E δ γ s v a (-Complex.I)).h ≤ 1 ∧
      (ctRegState Y E δ γ s v a (-Complex.I)).m * (ctRegState Y E δ γ s v a (-Complex.I)).h =
        (ctRegState Y E δ γ s v a (-Complex.I)).β := by
  have hm : 0 < 1 / γ := one_div_pos.2 hγ
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hm1 : 1 ≤ 1 / γ := (one_le_div hγ).2 hγ1
  have hβ1 : remVar γ s ≤ 1 := by
    unfold remVar
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-s)]
  refine ⟨hm, hβ, div_pos hβ hm, ?_, ?_⟩
  · exact (div_le_self hβ.le hm1).trans hβ1
  · change 1 / γ * (remVar γ s / (1 / γ)) = remVar γ s
    field_simp

/-- The column identity `∑_a ‖C_ax‖² ≤ 𝔪 c_x`, from `∑_i ‖𝒯_{i,x}‖² = βy_x²`. -/
private theorem initial_ward_C (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hβ : 0 ≤ d.β)
    (hhm : d.m * d.h = d.β)
    (hcol : ∀ x, ∑ i, ‖ctTwo Y δ a d i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2) (x : Site L) :
    ∑ b, ‖d.C b x‖ ^ 2 ≤ d.m * d.mass x := by
  have h1 : ∑ b, ‖d.C b x‖ ^ 2 = ∑ b, ‖ctTwo Y δ a d (Sum.inl b) (Sum.inl x)‖ ^ 2 :=
    Finset.sum_congr rfl fun b _ => by rw [initial_T_inl Y δ a d hβ]
  have h2 := hcol x
  rw [Fintype.sum_sum_type] at h2
  have h3 : 0 ≤ ∑ b, ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => by positivity
  have h4 : d.m * d.mass x = d.β * d.y x ^ 2 := by
    unfold RespData.mass
    rw [← hhm]
    ring
  rw [h1, h4]
  linarith

/-- (40.11) [ct:initial]: if `B ≤ β[y]`, the four blocks are contractions of `C`, so
`𝓔_f ≤ C_*KV` for every `1`-Lipschitz `f` and `J ≤ C_*`. -/
theorem ct_initial (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ s env : ℝ) (v a : Site L → ℝ)
      (G : CellGrid L), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s → (∀ x, 0 ≤ a x) →
      CtRegTests (ctRegState Y E δ γ s v a (-Complex.I)) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctRegState Y E δ γ s v a (-Complex.I))) →
      (∀ x, Y * (a x + δ) ≤ (ctRegState Y E δ γ s v a (-Complex.I)).β *
        (ctRegState Y E δ γ s v a (-Complex.I)).y x) →
      (∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctEnergy (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I))) f ≤
          Cst * (ctRegState Y E δ γ s v a (-Complex.I)).m * (L : ℝ) ^ 2) ∧
      ctJ k (ctRegState Y E δ γ s v a (-Complex.I))
        (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I))) ≤ Cst := by
  have _hq := hq
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ, CS = (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 *
      ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) * (2 ^ (2 * k + 7) * Cn) + 1 := ⟨_, rfl⟩
  have hC₀ := hC.1
  have hCn := hC.2
  have hκm := hκ.1
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hT0 : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := tsum_nonneg fun j => by positivity
  have hCS1 : 1 ≤ CS := by
    rw [hCS]
    have : 0 ≤ (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
      (2 ^ (2 * k + 7) * Cn) := by positivity
    linarith
  have hCS0 : 0 < CS := by linarith
  refine ⟨4 * C₁ * CS, by positivity, ?_⟩
  intro L _ Y E δ γ s env v a G hY hδ hγ hγ1 hs ha htests hcomp hB
  obtain ⟨d, hd⟩ : ∃ d : RespData L, d = ctRegState Y E δ γ s v a (-Complex.I) := ⟨_, rfl⟩
  obtain ⟨hm, hβ, hh0, hh1, hhm⟩ := initial_scalars Y E δ γ s v a hγ hγ1 hs
  have hcol := (ct_full Y E δ γ s v a hY hδ hγ ha).2.2.2.2
  rw [← hd] at htests hcomp hB hm hβ hh0 hh1 hhm hcol ⊢
  obtain ⟨-, hyenv, hcell, hJ, -⟩ := htests
  have hy : ∀ x, 0 < d.y x := fun x => (hyenv x).1
  have hward := initial_ward_C Y δ a d hβ.le hhm hcol
  have hTle := initial_T_le Y δ a d hβ.le hB
  have htot := initial_total_mass d G C₀ κm κp hκm hh0 hh1 hcell hcomp
  rw [← hC₁] at htot
  have hCtot := initial_C_total d hward
  have hmom : ∀ p, p ≤ k → ∑ a', ∑ x, d.rho a' x ^ p * ‖d.C a' x‖ ^ 2 ≤
      d.m * (∑ a', d.mass a') * CS := fun p hp => by
    rw [hCS]
    exact initial_C_moment k n hn d G C₀ Cn κm κp hκm hm hh0 hh1 hy hcell hcomp hJ p hp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ a', d.mass a' := ⟨_, rfl⟩
  obtain ⟨Vr, hVr⟩ : ∃ Vr : ℝ, Vr = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hVr0' : 0 < Vr := by rw [hVr]; positivity
  have hVr0 : 0 ≤ Vr := hVr0'.le
  rw [← hM] at htot hCtot hmom
  rw [← hVr] at htot
  have hM0 : 0 ≤ M := by
    rw [hM]
    refine Finset.sum_nonneg fun x _ => ?_
    unfold RespData.mass
    have := hy x
    positivity
  have hrho_sq : ∀ a' b', d.rho a' b' ^ 2 = (torusDist a' b' : ℝ) ^ 2 * d.h := fun a' b' => by
    unfold RespData.rho
    rw [mul_pow, Real.sq_sqrt hh0.le]
  have hrho_le : ∀ a' b', d.rho a' b' ^ 2 ≤ d.h * Vr := fun a' b' => by
    rw [hVr]; exact initial_rho_sq d hh0.le a' b'
  have hhV0 : 0 ≤ d.h * Vr := by positivity
  rw [← hVr]
  refine ⟨?_, ?_⟩
  · intro f hf
    have hE1 : ctEnergy (ctTwo Y δ a d) f ≤
        2 * ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 * (f a' - f b') ^ 2 := by
      unfold ctEnergy
      have h1 : ∑ i, ∑ j, ‖ctTwo Y δ a d i j‖ ^ 2 * (f (twoSite i) - f (twoSite j)) ^ 2 ≤
          ∑ i, ∑ j, ‖d.C (twoSite i) (twoSite j)‖ ^ 2 * (f (twoSite i) - f (twoSite j)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hTle i j) 2)
          (sq_nonneg _)
      have h2 := initial_sum_four (fun a' b' => ‖d.C a' b'‖ ^ 2 * (f a' - f b') ^ 2)
      linarith
    have hE2 : ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 * (f a' - f b') ^ 2 ≤
        ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 * (torusDist a' b' : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := abs_le.1 (hf a' b')
      exact sq_le_sq' h.1 h.2
    have hmV : 0 ≤ 4 * C₁ * d.m * Vr := by positivity
    have hfin : 4 * C₁ * d.m * Vr ≤ 4 * C₁ * CS * d.m * Vr := by
      calc 4 * C₁ * d.m * Vr = (4 * C₁ * d.m * Vr) * 1 := by ring
        _ ≤ (4 * C₁ * d.m * Vr) * CS := mul_le_mul_of_nonneg_left hCS1 hmV
        _ = 4 * C₁ * CS * d.m * Vr := by ring
    by_cases hV : d.h * Vr ≤ 1
    · have h1 : ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 * (torusDist a' b' : ℝ) ^ 2 ≤
          Vr * ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b' _ => ?_
        have h3 : (torusDist a' b' : ℝ) ^ 2 ≤ Vr := by
          rw [hVr]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (initial_torusDist_le a' b') 2
        calc ‖d.C a' b'‖ ^ 2 * (torusDist a' b' : ℝ) ^ 2 ≤ ‖d.C a' b'‖ ^ 2 * Vr :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = Vr * ‖d.C a' b'‖ ^ 2 := by ring
      have hM2 : M ≤ 2 * C₁ := by
        calc M ≤ C₁ * (1 + d.h * Vr) := htot
          _ ≤ C₁ * 2 := mul_le_mul_of_nonneg_left (by linarith) hC₁0.le
          _ = 2 * C₁ := by ring
      have hS : ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 ≤ d.m * (2 * C₁) :=
        hCtot.trans (mul_le_mul_of_nonneg_left hM2 hm.le)
      have hΘ := h1.trans (mul_le_mul_of_nonneg_left hS hVr0)
      calc ctEnergy (ctTwo Y δ a d) f ≤ _ := hE1
        _ ≤ 2 * (Vr * (d.m * (2 * C₁))) := by linarith
        _ = 4 * C₁ * d.m * Vr := by ring
        _ ≤ 4 * C₁ * CS * d.m * Vr := hfin
    · push Not at hV
      have h1 : (∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 * (torusDist a' b' : ℝ) ^ 2) * d.h =
          ∑ a', ∑ b', d.rho a' b' ^ 2 * ‖d.C a' b'‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [hrho_sq]
        ring
      have h2 := hmom 2 (by omega)
      have hM2 : M ≤ C₁ * (2 * (d.h * Vr)) := by
        calc M ≤ C₁ * (1 + d.h * Vr) := htot
          _ ≤ C₁ * (2 * (d.h * Vr)) := mul_le_mul_of_nonneg_left (by linarith) hC₁0.le
      have h3 : (∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 * (torusDist a' b' : ℝ) ^ 2) * d.h ≤
          (2 * C₁ * CS * d.m * Vr) * d.h := by
        rw [h1]
        calc _ ≤ d.m * M * CS := h2
          _ ≤ d.m * (C₁ * (2 * (d.h * Vr))) * CS := by
              gcongr
          _ = (2 * C₁ * CS * d.m * Vr) * d.h := by ring
      have h4 := le_of_mul_le_mul_right h3 hh0
      calc ctEnergy (ctTwo Y δ a d) f ≤ _ := hE1
        _ ≤ 2 * (2 * C₁ * CS * d.m * Vr) := by linarith
        _ = 4 * C₁ * CS * d.m * Vr := by ring
  · unfold ctJ
    rw [← hVr]
    have hβV : 0 < d.β * Vr := mul_pos hβ hVr0'
    rw [div_le_iff₀ hβV]
    have hnum : ∑ b', ∑ x, d.rho b' x ^ k * ‖ctTwo Y δ a d (Sum.inr b') (Sum.inl x)‖ ^ 2 ≤
        ∑ b', ∑ x, d.rho b' x ^ k * ‖d.C b' x‖ ^ 2 := by
      refine Finset.sum_le_sum fun b' _ => Finset.sum_le_sum fun x _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by unfold RespData.rho; positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) (hTle (Sum.inr b') (Sum.inl x)) 2
    have hmV : 0 ≤ 4 * C₁ * d.β * Vr := by positivity
    by_cases hV : d.h * Vr ≤ 1
    · have h1 : ∑ b', ∑ x, d.rho b' x ^ k * ‖d.C b' x‖ ^ 2 ≤
          (d.h * Vr) * ∑ b', ∑ x, ‖d.C b' x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hr0 : 0 ≤ d.rho b' x := by unfold RespData.rho; positivity
        have hr1 : d.rho b' x ≤ 1 := by
          by_contra hgt
          push Not at hgt
          nlinarith [hrho_le b' x]
        have h3 : d.rho b' x ^ k ≤ d.h * Vr :=
          (pow_le_pow_of_le_one hr0 hr1 (by omega : 2 ≤ k)).trans (hrho_le b' x)
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      have hM2 : M ≤ 2 * C₁ := by
        calc M ≤ C₁ * (1 + d.h * Vr) := htot
          _ ≤ C₁ * 2 := mul_le_mul_of_nonneg_left (by linarith) hC₁0.le
          _ = 2 * C₁ := by ring
      have hS : ∑ a', ∑ b', ‖d.C a' b'‖ ^ 2 ≤ d.m * (2 * C₁) :=
        hCtot.trans (mul_le_mul_of_nonneg_left hM2 hm.le)
      have h5 : (d.h * Vr) * (d.m * (2 * C₁)) = 2 * C₁ * d.β * Vr := by rw [← hhm]; ring
      have h6 : 2 * C₁ * d.β * Vr ≤ (4 * C₁ * d.β * Vr) * CS := by
        have : 2 * C₁ * d.β * Vr ≤ (4 * C₁ * d.β * Vr) * 1 := by nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hCS1 hmV)
      have h7 : (4 * C₁ * d.β * Vr) * CS = 4 * C₁ * CS * (d.β * Vr) := by ring
      have h8 := h1.trans (mul_le_mul_of_nonneg_left hS hhV0)
      linarith
    · push Not at hV
      have hM2 : M ≤ C₁ * (2 * (d.h * Vr)) := by
        calc M ≤ C₁ * (1 + d.h * Vr) := htot
          _ ≤ C₁ * (2 * (d.h * Vr)) := mul_le_mul_of_nonneg_left (by linarith) hC₁0.le
      have h2 := hmom k le_rfl
      have h3 : d.m * M * CS ≤ d.m * (C₁ * (2 * (d.h * Vr))) * CS := by gcongr
      have h4 : d.m * (C₁ * (2 * (d.h * Vr))) * CS = 2 * C₁ * CS * (d.β * Vr) := by
        rw [← hhm]; ring
      have h5 : 0 ≤ C₁ * CS * (d.β * Vr) := by positivity
      linarith

/-- (40.12) [ct:joint]: `∑_x s_x²H_x² + ‖(1 + ρ)^{k/2} ∘ U‖²_HS ≤ C_*βV(1 + J)` where the tests
hold. -/
theorem ct_joint (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ s env : ℝ) (v a : Site L → ℝ)
      (G : CellGrid L), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s → (∀ x, 0 ≤ a x) →
      CtRegTests (ctRegState Y E δ γ s v a (-Complex.I)) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctRegState Y E δ γ s v a (-Complex.I))) →
      1 / (ctRegState Y E δ γ s v a (-Complex.I)).h ≤ (L : ℝ) ^ 2 →
      (∑ x, (ctRegState Y E δ γ s v a (-Complex.I)).β *
          (ctRegState Y E δ γ s v a (-Complex.I)).y x ^ 2 *
          ctHsq k (ctRegState Y E δ γ s v a (-Complex.I))
            (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I))) x) +
        ∑ b, ∑ x, (1 + (ctRegState Y E δ γ s v a (-Complex.I)).rho b x) ^ k *
          ‖ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)) (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
      Cst * (ctRegState Y E δ γ s v a (-Complex.I)).β * (L : ℝ) ^ 2 *
        (1 + ctJ k (ctRegState Y E δ γ s v a (-Complex.I))
          (ctTwo Y δ a (ctRegState Y E δ γ s v a (-Complex.I)))) := by
  have _hq := hq
  have _hk := hk
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * C₀ ^ 2 * ((2 + 2 * κm) / κm) ^ 2 := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ, CS = (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 *
      ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) * (2 ^ (2 * k + 7) * Cn) + 1 := ⟨_, rfl⟩
  have hC₀ := hC.1
  have hCn := hC.2
  have hκm := hκ.1
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hT0 : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4 := tsum_nonneg fun j => by positivity
  have hCS1 : 1 ≤ CS := by
    rw [hCS]
    have : 0 ≤ (C₀ ^ 2 * ((3 + 2 * κm) / κm) ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 4) *
      (2 ^ (2 * k + 7) * Cn) := by positivity
    linarith
  have hCS0 : 0 < CS := by linarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (1 + 2 ^ k + CS) * (2 * C₁) := ⟨_, rfl⟩
  have hK10 : 0 < K1 := by rw [hK1]; positivity
  refine ⟨K1 + (1 + 2 ^ k), by positivity, ?_⟩
  intro L _ Y E δ γ s env v a G hY hδ hγ hγ1 hs ha htests hcomp hhV
  obtain ⟨d, hd⟩ : ∃ d : RespData L, d = ctRegState Y E δ γ s v a (-Complex.I) := ⟨_, rfl⟩
  obtain ⟨hm, hβ, hh0, hh1, hhm⟩ := initial_scalars Y E δ γ s v a hγ hγ1 hs
  have hcol := (ct_full Y E δ γ s v a hY hδ hγ ha).2.2.2.2
  rw [← hd] at htests hcomp hhV hm hβ hh0 hh1 hhm hcol ⊢
  obtain ⟨-, hyenv, hcell, hJ, -⟩ := htests
  have hy : ∀ x, 0 < d.y x := fun x => (hyenv x).1
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    unfold RespData.mass
    have := hy x
    positivity
  have htot := initial_total_mass d G C₀ κm κp hκm hh0 hh1 hcell hcomp
  rw [← hC₁] at htot
  have hmom : ∑ a', ∑ x, d.rho a' x ^ k * ‖d.C a' x‖ ^ 2 ≤
      d.m * (∑ a', d.mass a') * CS := by
    rw [hCS]
    exact initial_C_moment k n hn d G C₀ Cn κm κp hκm hm hh0 hh1 hy hcell hcomp hJ k le_rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ a', d.mass a' := ⟨_, rfl⟩
  obtain ⟨Vr, hVr⟩ : ∃ Vr : ℝ, Vr = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hVr0 : 0 < Vr := by rw [hVr]; positivity
  rw [← hM] at htot hmom
  rw [← hVr] at htot hhV
  rw [← hVr]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun x _ => (hmass x).le
  have hV1 : 1 ≤ d.h * Vr := by
    rw [div_le_iff₀ hh0] at hhV
    linarith
  -- the three sums of the unit-block entries
  obtain ⟨Wsum, hW⟩ : ∃ W : ℝ, W = ∑ b, ∑ x, d.rho b x ^ k *
      ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ b, ∑ x, ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ a', ∑ x, d.rho a' x ^ k * ‖d.C a' x‖ ^ 2 := ⟨_, rfl⟩
  rw [← hA] at hmom
  have hm_mass : ∀ x, d.m * d.mass x = d.β * d.y x ^ 2 := fun x => by
    unfold RespData.mass
    rw [← hhm]
    ring
  have hS0 : ∑ x, d.β * d.y x ^ 2 = d.m * M := by
    rw [hM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (hm_mass x).symm
  have hW0 : 0 ≤ Wsum := by
    rw [hW]
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ => by
      have : 0 ≤ d.rho b x := by unfold RespData.rho; positivity
      positivity
  -- the first sum splits as `S0 + A + W`
  have hH : ∑ x, d.β * d.y x ^ 2 * ctHsq k d (ctTwo Y δ a d) x =
      (∑ x, d.β * d.y x ^ 2) + (A + Wsum) := by
    have h1 : ∀ x, d.β * d.y x ^ 2 * ctHsq k d (ctTwo Y δ a d) x =
        d.β * d.y x ^ 2 + ((∑ a', d.rho a' x ^ k * ‖d.C a' x‖ ^ 2) +
          ∑ b, d.rho b x ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2) := by
      intro x
      have hne : d.β * d.y x ^ 2 ≠ 0 := by have := hy x; positivity
      unfold ctHsq
      rw [Fintype.sum_sum_type]
      simp only [twoSite, Sum.elim_inl, Sum.elim_inr, id]
      simp_rw [initial_T_inl Y δ a d hβ.le]
      rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hW]
    rw [Finset.sum_comm (f := fun x a' => d.rho a' x ^ k * ‖d.C a' x‖ ^ 2),
      Finset.sum_comm (f := fun x b => d.rho b x ^ k *
        ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2)]
  -- the second sum
  have hB2 : ∑ b, ∑ x, (1 + d.rho b x) ^ k *
      ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤ 2 ^ k * (Q + Wsum) := by
    rw [hQ, hW, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hr0 : 0 ≤ d.rho b x := by unfold RespData.rho; positivity
    have h1 := initial_pow_split (d.rho b x) hr0 k
    have h2 : 0 ≤ ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 := by positivity
    calc (1 + d.rho b x) ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2
        ≤ (2 ^ k * (1 + d.rho b x ^ k)) * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = 2 ^ k * (‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 +
            d.rho b x ^ k * ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2) := by ring
  have hQS : Q ≤ ∑ x, d.β * d.y x ^ 2 := by
    rw [hQ, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 := hcol x
    rw [Fintype.sum_sum_type] at h2
    have h3 : 0 ≤ ∑ a', ‖ctTwo Y δ a d (Sum.inl a') (Sum.inl x)‖ ^ 2 :=
      Finset.sum_nonneg fun b _ => by positivity
    linarith
  -- the total mass
  have hmM : d.m * M ≤ 2 * C₁ * (d.β * Vr) := by
    have h1 : M ≤ C₁ * (2 * (d.h * Vr)) := by
      calc M ≤ C₁ * (1 + d.h * Vr) := htot
        _ ≤ C₁ * (2 * (d.h * Vr)) := mul_le_mul_of_nonneg_left (by linarith) hC₁0.le
    calc d.m * M ≤ d.m * (C₁ * (2 * (d.h * Vr))) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = 2 * C₁ * (d.β * Vr) := by rw [← hhm]; ring
  -- the mixed moment
  have hJ0 : 0 ≤ ctJ k d (ctTwo Y δ a d) := by
    unfold ctJ
    rw [← hVr, ← hW]
    positivity
  have hJW : ctJ k d (ctTwo Y δ a d) * (d.β * Vr) = Wsum := by
    unfold ctJ
    rw [← hVr, ← hW]
    exact div_mul_cancel₀ _ (mul_pos hβ hVr0).ne'
  have hβV : 0 < d.β * Vr := mul_pos hβ hVr0
  rw [hH]
  have e1 : (∑ x, d.β * d.y x ^ 2) + (A + Wsum) + ∑ b, ∑ x, (1 + d.rho b x) ^ k *
      ‖ctTwo Y δ a d (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
      (d.m * M) * (1 + CS + 2 ^ k) + (1 + 2 ^ k) * Wsum := by
    have : d.m * M * CS ≥ A := by linarith
    nlinarith [hB2, hQS, hS0, hmom]
  have e2 : (d.m * M) * (1 + CS + 2 ^ k) ≤ K1 * (d.β * Vr) := by
    rw [hK1]
    calc (d.m * M) * (1 + CS + 2 ^ k) ≤ (2 * C₁ * (d.β * Vr)) * (1 + CS + 2 ^ k) :=
          mul_le_mul_of_nonneg_right hmM (by positivity)
      _ = (1 + 2 ^ k + CS) * (2 * C₁) * (d.β * Vr) := by ring
  have e3 : (1 + 2 ^ k) * Wsum = (1 + 2 ^ k) * (ctJ k d (ctTwo Y δ a d)) * (d.β * Vr) := by
    rw [← hJW]
    ring
  have e4 : 0 ≤ K1 * (d.β * Vr) * ctJ k d (ctTwo Y δ a d) := by positivity
  have e5 : 0 ≤ (1 + 2 ^ k) * (d.β * Vr) := by positivity
  calc _ ≤ (d.m * M) * (1 + CS + 2 ^ k) + (1 + 2 ^ k) * Wsum := e1
    _ ≤ K1 * (d.β * Vr) + (1 + 2 ^ k) * (ctJ k d (ctTwo Y δ a d)) * (d.β * Vr) := by
        rw [← e3]; linarith
    _ ≤ (K1 + (1 + 2 ^ k)) * d.β * Vr * (1 + ctJ k d (ctTwo Y δ a d)) := by
        nlinarith [e4, e5]

/-- Admission: a gapped positive root with field `≤ b^{−1/10}` and a
perturbation `Y(|w| + D + δ) ≤ b^{100}` give `y > b^{1/5}` at the regularized root at `−i`
(`ct_shift` and uniqueness of the root of (40.6) [ct:ward]). -/
theorem ct_admit (q cκ : ℝ) (hq : 0 ≤ q ∧ q < 1) (hc : 0 < cκ ∧ cκ ≤ 1) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (L : ℕ) [NeZero L], 1 + Real.log ((L : ℝ) ^ 2) ≤ b ^ (-(1 / 2 : ℝ)) →
    ∀ (Y E δ γ s : ℝ) (v Z w a : Site L → ℝ), 0 < Y → 0 < δ → 0 < γ → (∀ x, 0 ≤ a x) →
      cκ ^ 2 * b ≤ remVar γ s → remVar γ s ≤ 1 →
      (Z, s) ∈ rootDomain' (ctNative Y E v) 0 γ →
      OpNormLe (analyticQ (stateData' (ctNative Y E v) 0 γ (Z, s)).G
        (stateData' (ctNative Y E v) 0 γ (Z, s)).β) q →
      (∀ x, ‖(stateData' (ctNative Y E v) 0 γ (Z, s)).ν x‖ +
        1 / (stateData' (ctNative Y E v) 0 γ (Z, s)).y x ≤ b ^ (-(1 / 10 : ℝ))) →
      (∀ x, Y * (|w x| + a x + δ) ≤ b ^ (100 : ℕ)) →
      ∀ x, b ^ (1 / 5 : ℝ) < (ctRegState Y E δ γ s (v + Y⁻¹ • Z + w) a (-Complex.I)).y x := by
  obtain ⟨b₁, hb₁0, -, hsh⟩ := ct_shift q cκ hq hc
  refine ⟨min b₁ (1 / 1024), lt_min hb₁0 (by norm_num), ?_⟩
  intro b hb hbb L _ hvol Y E δ γ s v Z w a hY hδ hγ ha hlow hβ1 hmem hgap hfield hpert x
  have hb1 : b ≤ b₁ := hbb.trans (min_le_left _ _)
  have hb2 : b ≤ 1 / 1024 := hbb.trans (min_le_right _ _)
  obtain ⟨ν₁, q₁, hg₁⟩ := hmem
  have hRS0 : RealSym (ctNative Y E v) := by
    have := initial_realSym Y E v 0
    simpa [respHam'] using this
  have hrf := (rootField_eq' (p := (Z, s)) hRS0 hg₁ hγ).2
  have hpr : IsPositiveRoot (respHam' (ctNative Y E v) Z) 0 (remVar γ s)
      (rootField' (ctNative Y E v) 0 γ (Z, s)) := by
    rw [hrf]
    exact hg₁.1
  have hU : ∀ x, ‖((Y * w x : ℝ) : ℂ) - Complex.I * ((Y * (a x + δ) : ℝ) : ℂ)‖ ≤ b ^ 100 := by
    intro x
    have h1 := hpert x
    have hax := ha x
    calc _ ≤ ‖((Y * w x : ℝ) : ℂ)‖ + ‖Complex.I * ((Y * (a x + δ) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = Y * |w x| + Y * (a x + δ) := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hY,
            abs_of_pos (by positivity : 0 < a x + δ)]
      _ = Y * (|w x| + a x + δ) := by ring
      _ ≤ b ^ 100 := h1
  obtain ⟨ν', hν', hdist, -, -, -⟩ := hsh b hb hb1 L hvol (remVar γ s) hlow hβ1
    (respHam' (ctNative Y E v) Z) 0 (rootField' (ctNative Y E v) 0 γ (Z, s))
    (initial_realSym Y E v Z) hpr hgap (fun x => hfield x)
    (fun x => ((Y * w x : ℝ) : ℂ) - Complex.I * ((Y * (a x + δ) : ℝ) : ℂ)) (b ^ 100) hU le_rfl
  have hnu := initial_regState_nu Y E δ γ s v Z w a hY hγ hδ ha ν' hν'
  change b ^ (1 / 5 : ℝ) < ((ctRegState Y E δ γ s (v + Y⁻¹ • Z + w) a (-Complex.I)).ν x).im
  rw [hnu]
  have hy0 : 0 < (rootField' (ctNative Y E v) 0 γ (Z, s) x).im := hpr.2.2 x
  have hy1 : b ^ (1 / 10 : ℝ) ≤ (rootField' (ctNative Y E v) 0 γ (Z, s) x).im := by
    have h1 : 1 / (rootField' (ctNative Y E v) 0 γ (Z, s) x).im ≤ b ^ (-(1 / 10 : ℝ)) := by
      have h := hfield x
      have h0 : 0 ≤ ‖rootField' (ctNative Y E v) 0 γ (Z, s) x‖ := norm_nonneg _
      change ‖rootField' (ctNative Y E v) 0 γ (Z, s) x‖ +
        1 / (rootField' (ctNative Y E v) 0 γ (Z, s) x).im ≤ _ at h
      linarith
    rw [Real.rpow_neg hb.le, ← one_div, div_le_div_iff₀ hy0 (Real.rpow_pos_of_pos hb _)] at h1
    nlinarith
  have hd := (Complex.abs_im_le_norm (ν' x - rootField' (ctNative Y E v) 0 γ (Z, s) x)).trans
    (hdist x)
  rw [Complex.sub_im] at hd
  have hnum := initial_admit_num b hb hb2
  have := (abs_le.1 hd).1
  linarith


/-- a cell grid comparable to `ℓ` at any `κ₋ > 0`, `4κ₋ ≤ κ₊`, `κ₋ℓ ≥ 1`. -/
theorem ct_cellGrid_exists (κm κp ℓ : ℝ) (hκ : 0 < κm ∧ 4 * κm ≤ κp) (hℓ : 1 ≤ κm * ℓ) :
    ∃ G : CellGrid L, G.Comparable κm κp ℓ := by
  have hℓ0 : 0 < ℓ := by
    by_contra h
    push Not at h
    nlinarith [hκ.1]
  obtain ⟨G, hG, -⟩ := Host.grid_cyclic_exists (l := L) (3 * κm * ℓ) (by nlinarith)
  have key : ∀ {k : ℕ} (cz : ZMod L → Fin k), ArcComparable cz (1 / 3) 1 (3 * κm * ℓ) →
      ArcComparable cz κm κp ℓ := by
    intro k cz h i
    obtain ⟨a, len, h1, h2, h3, h4, h5⟩ := h i
    refine ⟨a, len, h1, h2, h3, ?_, ?_⟩
    · rcases h4 with h4 | h4
      · left
        linarith
      · exact Or.inr h4
    · nlinarith
  exact ⟨G, key _ hG.1, key _ hG.2⟩

/-- A grid through `s₀ < s₁ < s₂` with mesh at most `ε`, and at most `s₂ / ε + 5` steps. -/
private theorem initial_nodes (s₀ s₁ s₂ ε : ℝ) (hs : 0 < s₀ ∧ s₀ < s₁ ∧ s₁ < s₂) (hε : 0 < ε) :
    ∃ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)), k₀ < k₁ ∧ g.time k₀ = s₀ ∧
      g.time k₁ = s₁ ∧ g.time (Fin.last n) = s₂ ∧ g.mesh ≤ ε ∧ 1 ≤ n ∧
      (n : ℝ) ≤ s₂ / ε + 5 := by
  obtain ⟨hs0, hs01, hs12⟩ := hs
  have hs2 : 0 < s₂ := by linarith
  have hsε : 0 < s₂ / ε := div_pos hs2 hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ⌈s₂ / ε⌉₊ = M := ⟨_, rfl⟩
  have hM1 : 0 < M := hM ▸ Nat.ceil_pos.2 hsε
  have hMr : s₂ / ε ≤ M := hM ▸ Nat.le_ceil _
  have hMlt : (M : ℝ) < s₂ / ε + 1 := hM ▸ Nat.ceil_lt_add_one hsε.le
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = s₂ / M := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτM : (M : ℝ) * τ = s₂ := by rw [hτ]; field_simp
  have hτε : τ ≤ ε := by
    have h1 : s₂ ≤ M * ε := by
      have := mul_le_mul_of_nonneg_right hMr hε.le
      rwa [div_mul_cancel₀ _ hε.ne'] at this
    nlinarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, S = insert 0 (insert s₀ (insert s₁ (insert s₂
      ((Finset.range (M + 1)).image (fun j : ℕ => (j : ℝ) * τ))))) := ⟨_, rfl⟩
  have hSmem : ∀ x ∈ S, 0 ≤ x ∧ x ≤ s₂ := by
    intro x hx
    rw [hS] at hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
    · exact ⟨le_rfl, hs2.le⟩
    · exact ⟨hs0.le, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hs2.le, le_rfl⟩
    · refine ⟨by positivity, ?_⟩
      rw [← hτM]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 hj) hτ0.le
  have h0S : (0 : ℝ) ∈ S := by rw [hS]; simp
  have hs0S : s₀ ∈ S := by rw [hS]; simp
  have hs1S : s₁ ∈ S := by rw [hS]; simp
  have hs2S : s₂ ∈ S := by rw [hS]; simp
  have hcard2 : 2 ≤ S.card := by
    have h : ({0, s₀} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0S
      · exact hs0S
    have := Finset.card_le_card h
    rwa [Finset.card_pair hs0.ne'.symm] at this
  have hcardle : S.card ≤ M + 5 := by
    rw [hS]
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_image_le).trans (by simp))))))))
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) ↪o ℝ, e = S.orderEmbOfFin hn := ⟨_, rfl⟩
  have hemem : ∀ i, e i ∈ S := fun i => by rw [he]; exact Finset.orderEmbOfFin_mem S hn i
  have herange : ∀ x ∈ S, ∃ i, e i = x := fun x hx => by
    have : x ∈ Set.range (S.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rw [he]; exact this
  have he0 : e 0 = 0 := by
    obtain ⟨i, hi⟩ := herange 0 h0S
    refine le_antisymm ?_ (hSmem _ (hemem 0)).1
    rw [← hi]
    exact e.monotone (Fin.zero_le _)
  have hel : e (Fin.last n) = s₂ := by
    obtain ⟨i, hi⟩ := herange s₂ hs2S
    refine le_antisymm (hSmem _ (hemem _)).2 ?_
    rw [← hi]
    exact e.monotone (Fin.le_last _)
  obtain ⟨k₀, hk₀⟩ := herange s₀ hs0S
  obtain ⟨k₁, hk₁⟩ := herange s₁ hs1S
  have hmesh : ∀ k : Fin n, e k.succ - e k.castSucc ≤ ε := by
    intro k
    by_contra hlt
    push Not at hlt
    set x := e k.castSucc with hx
    set y := e k.succ with hy
    have hxS := hSmem _ (hemem k.castSucc)
    have hyS := hSmem _ (hemem k.succ)
    have hx0 : 0 ≤ x / τ := div_nonneg hxS.1 hτ0.le
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌊x / τ⌋₊ = j := ⟨_, rfl⟩
    have hj1 : (j : ℝ) ≤ x / τ := hj ▸ Nat.floor_le hx0
    have hj2 : x / τ < j + 1 := hj ▸ Nat.lt_floor_add_one _
    have hj3 : (j : ℝ) * τ ≤ x := by rwa [le_div_iff₀ hτ0] at hj1
    have hj4 : x < ((j : ℝ) + 1) * τ := by rwa [div_lt_iff₀ hτ0] at hj2
    have hp1 : ((j : ℝ) + 1) * τ ≤ x + τ := by nlinarith
    have hp2 : ((j : ℝ) + 1) * τ < y := by linarith
    have hjM : j + 1 ≤ M := by
      have : ((j : ℝ) + 1) * τ < M * τ := by rw [hτM]; linarith [hyS.2]
      have := lt_of_mul_lt_mul_right this hτ0.le
      exact_mod_cast (by exact_mod_cast this : ((j + 1 : ℕ) : ℝ) < M).le
    have hpS : ((j : ℝ) + 1) * τ ∈ S := by
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j + 1, by omega, by push_cast; ring⟩)))
    obtain ⟨m, hm⟩ := herange _ hpS
    have h1 : k.castSucc < m := e.lt_iff_lt.1 (by rw [hm]; exact hj4)
    have h2 : m < k.succ := e.lt_iff_lt.1 (by rw [hm]; exact hp2)
    rw [Fin.lt_def] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  refine ⟨n, ⟨e, he0, e.strictMono⟩, k₀, k₁, ?_, hk₀, hk₁, hel, ?_, by omega, ?_⟩
  · exact e.lt_iff_lt.1 (by rw [hk₀, hk₁]; exact hs01)
  · exact Real.iSup_le (fun k => hmesh k) hε.le
  · have : (n : ℝ) + 1 ≤ M + 5 := by exact_mod_cast (hn ▸ hcardle)
    linarith


/-- grid nodes through `s₀ < s₁ < s₂` meeting `GridSizes` at any `N₀`, `A_F ≥ 0`, `D = 60`. -/
theorem ct_gridNodes_exists (L : ℕ) [NeZero L] (γ s₀ s₁ s₂ N₀ AF : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 ∧ 1 / γ ≤ (L : ℝ) ^ 2) (hs : 0 < s₀ ∧ s₀ < s₁ ∧ s₁ < s₂)
    (hAF : 0 ≤ AF) :
    ∃ (n : ℕ) (g : GridNodes n) (k₀ k₁ : Fin (n + 1)) (Ng x : ℝ), k₀ < k₁ ∧ g.time k₀ = s₀ ∧
      g.time k₁ = s₁ ∧ g.time (Fin.last n) = s₂ ∧ GridSizes L γ g Ng x N₀ AF 60 := by
  obtain ⟨hs0, hs01, hs12⟩ := hs
  have hs2 : 0 < s₂ := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * AF + 36 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = max (60 + 2) (AF + 4) := ⟨_, rfl⟩
  have hD'0 : 0 ≤ D' := by rw [hD']; exact (by norm_num : (0 : ℝ) ≤ 60 + 2).trans (le_max_left _ _)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (Site L) : ℝ) := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    rw [hd]
    exact_mod_cast Fintype.card_pos
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2 * Real.log (2 * d * (s₂ + 5)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2 * A + 2 * (D' + 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hc₂0 : 0 < c₂ := by rw [hc₂]; linarith
  have hev : ∀ᶠ N : ℝ in Filter.atTop, c₁ + c₂ * Real.log N ≤ N := by
    have h1 := Real.isLittleO_log_id_atTop.def (c := 1 / (2 * c₂)) (by positivity)
    filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop (2 * c₁)]
      with N hN h1N h2N
    have hlog : Real.log N ≤ 1 / (2 * c₂) * N := by
      have := (le_abs_self (Real.log N)).trans hN
      simpa [Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < N)] using this
    have : c₂ * Real.log N ≤ N / 2 := by
      calc c₂ * Real.log N ≤ c₂ * (1 / (2 * c₂) * N) := mul_le_mul_of_nonneg_left hlog hc₂0.le
        _ = N / 2 := by field_simp
    linarith
  obtain ⟨Ng, hNg, hNge⟩ := (hev.and (Filter.eventually_ge_atTop
    (max N₀ (max ((L : ℝ) ^ 2) 1)))).exists
  have hN₀ : N₀ ≤ Ng := (le_max_left _ _).trans hNge
  have hLN : (L : ℝ) ^ 2 ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hNge
  have hN1 : 1 ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hNge
  have hNpos : 0 < Ng := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Ng ^ (-A) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact Real.rpow_pos_of_pos hNpos _
  obtain ⟨n, g, k₀, k₁, hk, hk₀, hk₁, hkl, hmesh, hn1, hnle⟩ :=
    initial_nodes s₀ s₁ s₂ ε ⟨hs0, hs01, hs12⟩ hε0
  have hinv : 1 / ε = Ng ^ A := by
    rw [hε, Real.rpow_neg hNpos.le, one_div, inv_inv]
  have hnle' : (n : ℝ) ≤ (s₂ + 5) * Ng ^ A := by
    have h1 : 1 ≤ Ng ^ A := Real.one_le_rpow hN1 hA0
    have : s₂ / ε = s₂ * Ng ^ A := by rw [div_eq_mul_one_div, hinv]
    rw [this] at hnle
    nlinarith
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : 0 < 2 * (n : ℝ) * d := by positivity
  have hlog : Real.log (2 * (n : ℝ) * d) ≤ Real.log (2 * d * (s₂ + 5)) + A * Real.log Ng := by
    have h1 : 2 * (n : ℝ) * d ≤ 2 * d * (s₂ + 5) * Ng ^ A := by nlinarith
    calc Real.log (2 * (n : ℝ) * d) ≤ Real.log (2 * d * (s₂ + 5) * Ng ^ A) :=
          Real.log_le_log hpos h1
      _ = Real.log (2 * d * (s₂ + 5)) + A * Real.log Ng := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hNpos _).ne',
            Real.log_rpow hNpos]
  have hrad : 2 * Real.log (2 * (n : ℝ) * d) + 2 * (D' + 2) * Real.log Ng ≤ Ng := by
    have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hN1
    have : c₁ + c₂ * Real.log Ng ≤ Ng := hNg
    rw [hc₁, hc₂] at this
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max 1 (truncCap (Fintype.card (Site L)) n Ng D') :=
    ⟨_, rfl⟩
  have htc : truncCap (Fintype.card (Site L)) n Ng D' ≤ Real.sqrt Ng := by
    unfold truncCap
    refine Real.sqrt_le_sqrt ?_
    rw [← hd]
    exact hrad
  have hxs : x ≤ Real.sqrt Ng := by
    rw [hx]
    exact max_le (by rw [Real.one_le_sqrt]; exact hN1) htc
  refine ⟨n, g, k₀, k₁, Ng, x, hk, hk₀, hk₁, hkl, hγ.1, hγ.2.1, hγ.2.2, hN₀, hLN, ?_, ?_, ?_, ?_⟩
  · unfold GridNodes.MeshCond
    rw [← hA, ← hε]
    exact hmesh
  · rw [hx]; exact le_max_left _ _
  · rw [hx, ← hD']
    exact le_max_right _ _
  · calc x ^ 2 ≤ Real.sqrt Ng ^ 2 :=
        pow_le_pow_left₀ (by rw [hx]; exact (zero_le_one.trans (le_max_left _ _))) hxs 2
      _ = Ng := Real.sq_sqrt hNpos.le

/-- the auxiliary side is the host side of Proposition 19 [prop:sharp]. -/
theorem auxSide_eq_hostSide (M : ℝ) : auxSide M = hostSide .transmission M := by
  unfold auxSide hostSide volP
  congr 2
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- at the terminal time `T_g` the remaining variance is `β = Y²η_f`. -/
theorem ct_eta_terminal (M Y : ℝ) (hM : 1 < M) (hY : 0 < Y) :
    remVar (Y / trialMass M) (obsTime .transmission M Y) / Y ^ 2 = etaF M := by
  have hm : 0 < trialMass M := by
    unfold trialMass etaF
    have : 0 < M := by linarith
    positivity
  have he : 0 < etaF M := by
    unfold etaF
    positivity
  have hx : 0 < trialMass M * Y * etaF M := by positivity
  unfold remVar obsTime
  rw [trialMassOf_transmission]
  simp only [excessVar]
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hx]
  field_simp

end Anderson2D.Native
