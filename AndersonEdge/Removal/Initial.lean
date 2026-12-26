module

public import AndersonEdge.Exposure.Main
public import AndersonEdge.Incident.Main
public import AndersonEdge.Incoming.BoxMean
public import AndersonEdge.Lists.WarmClosed
public import AndersonEdge.Removal.Terminal
public import AndersonEdge.Screen.Main

/-!
# Proposition 27 and Lemma 28 for a class of comparison laws

The tile of §§44–47 is chosen before the central shift law `ν` that defines `F_c`. The estimates
(44.2)–(44.5) [eq:A3], [eq:A4], [eq:A5], [eq:A6] and the screen of §51 hold for every `ν` with the
properties (47.2) [eq:P52] and for every number `n ≥ 1` of ordinary pieces.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation

/-! ### The matrix on the contacts at one site per unit -/

/-- The coordinates of a contact at one site per unit: the same residue on a torus of the same
side. -/
private theorem tileInitial_coord {N N' : ℕ} [NeZero N] (h : N' = N) (u : ZMod N) (k : ℕ) :
    (((u + (k : ZMod N)).val : ℕ) : ZMod N') = ((u.val : ℕ) : ZMod N') + (k : ZMod N') := by
  subst h
  simp

/-- The coordinate map of the contacts is a bijection. -/
private theorem tileInitial_coord_bij {N N' : ℕ} [NeZero N] (h : N' = N) :
    Function.Bijective fun u : ZMod N => ((u.val : ℕ) : ZMod N') := by
  subst h
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  exact Function.bijective_id

/-- A contact at one site per unit has the coordinates of its unit. -/
private theorem tileInitial_site {N : ℕ} (z : Site N) :
    contactSite N 1 z = (((z.1.val : ℕ) : ZMod (N * 1)), ((z.2.val : ℕ) : ZMod (N * 1))) := by
  unfold contactSite
  rw [Nat.mul_one z.1.val, Nat.mul_one z.2.val]

/-- At one site per unit every site is a contact, once. -/
private theorem tileInitial_bij (N : ℕ) [NeZero N] : Function.Bijective (contactSite N 1) := by
  have h := tileInitial_coord_bij (Nat.mul_one N)
  have hfun : contactSite N 1 = Prod.map (fun u : ZMod N => ((u.val : ℕ) : ZMod (N * 1)))
      (fun u : ZMod N => ((u.val : ℕ) : ZMod (N * 1))) := funext tileInitial_site
  rw [hfun]
  exact h.prodMap h

/-- At one site per unit the squared chords on the two tori agree. -/
private theorem tileInitial_chord (N : ℕ) [NeZero N] (i j : Site N) :
    chordSq (N * 1) (contactSite N 1 i) (contactSite N 1 j) = chordSq N i j := by
  have hv : ∀ u : ZMod N, (((u.val : ℕ) : ZMod (N * 1))).val = u.val := fun u =>
    ZMod.val_natCast_of_lt (lt_of_lt_of_eq (ZMod.val_lt u) (Nat.mul_one N).symm)
  have hN : ((N * 1 : ℕ) : ℝ) = N := by rw [Nat.mul_one]
  rw [tileInitial_site, tileInitial_site]
  simp only [chordSq, hv, hN]

/-- At one site per unit nothing is eliminated: the scattering matrix on the contacts is the one on
the sites, also when the pencil is singular. -/
private theorem tileInitial_scat {N : ℕ} [NeZero N] (H : Matrix (Site (N * 1)) (Site (N * 1)) ℝ)
    (a : Site (N * 1) → ℝ) (E : ℝ) (i j : Site N) :
    scatMatrix (contactHam (contactSite N 1) E H) (fun z => a (contactSite N 1 z)) E 0 i j =
      scatMatrix H a E 0 (contactSite N 1 i) (contactSite N 1 j) := by
  have hκ := tileInitial_bij N
  have hrange : ∀ x : Site (N * 1), x ∈ Set.range (contactSite N 1) := hκ.2
  have : IsEmpty ↥(Set.range (contactSite N 1))ᶜ := ⟨fun x => x.property (hrange x)⟩
  refine (scatMatrix_contactHam (contactSite N 1) hκ.1 E H a (fun x hx => absurd (hrange x) hx)
    ?_ i j).2
  rw [Matrix.det_isEmpty]
  exact isUnit_one

/-- The energy of a contact is the energy of its site. -/
private theorem tileInitial_siteEnergy {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    {S' : Matrix (Site (N * 1)) (Site (N * 1)) ℂ}
    (h : ∀ i j, S i j = S' (contactSite N 1 i) (contactSite N 1 j)) (x : Site N) :
    siteEnergy S x = siteEnergy S' (contactSite N 1 x) := by
  unfold siteEnergy
  refine Fintype.sum_bijective _ (tileInitial_bij N) _ _ fun j => ?_
  have h1 : (S - 1) x j = (S' - 1) (contactSite N 1 x) (contactSite N 1 j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply, h]
    simp only [(tileInitial_bij N).1.eq_iff]
  rw [tileInitial_chord]
  simp only [scatW, h1]

/-- The transmission energies on the two tori agree. -/
private theorem tileInitial_transEnergy {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    {S' : Matrix (Site (N * 1)) (Site (N * 1)) ℂ}
    (h : ∀ i j, S i j = S' (contactSite N 1 i) (contactSite N 1 j)) :
    transEnergy S = transEnergy S' := by
  rw [transEnergy_eq_sum_siteEnergy, transEnergy_eq_sum_siteEnergy]
  exact Fintype.sum_bijective _ (tileInitial_bij N) _ _ (tileInitial_siteEnergy h)

/-- The box of contacts with corner `z` is the box of sites whose corner is the site of `z`. -/
private theorem tileInitial_boxAvg {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    {S' : Matrix (Site (N * 1)) (Site (N * 1)) ℂ}
    (h : ∀ i j, S i j = S' (contactSite N 1 i) (contactSite N 1 j)) (l : ℕ) (z : Site N) :
    boxAvg N l (siteEnergy S) z = boxAvg (N * 1) l (siteEnergy S') (contactSite N 1 z) := by
  have hbox : boxSq (N * 1) l (contactSite N 1 z) = (boxSq N l z).image (contactSite N 1) := by
    unfold boxSq
    rw [Finset.image_image]
    refine Finset.image_congr fun p _ => ?_
    simp only [Function.comp_apply, tileInitial_site, tileInitial_coord (Nat.mul_one N)]
  unfold boxAvg
  rw [hbox, Finset.sum_image fun x _ y _ hxy => (tileInitial_bij N).1 hxy]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => tileInitial_siteEnergy h x)

/-- The time-zero matrix on the contacts is the time-zero matrix on the sites. -/
private theorem tileInitial_units {P m : ℕ} [NeZero P] [NeZero m] (s : TileScale) (t : Tile P 1)
    (w : Site m → t.Sample) (i j : Site (P * m)) : startUnits s t m w i j =
      startSites s t m w (contactSite (P * m) 1 i) (contactSite (P * m) 1 j) := by
  unfold startUnits startSites
  exact tileInitial_scat _ _ _ i j

/-- For a pure law the matrix `S(0)` of the experiment on the sites is the time-zero matrix. -/
private theorem tileInitial_sites_ae {P m n : ℕ} [NeZero P] [NeZero m] {χ : ℝ → ℝ}
    {s : TileScale} {A τ : ℝ} {t : Tile P 1} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hp : s.p' = 0) :
    ∀ᵐ w ∂startLaw s t ν m, (tileSites χ s A τ t ν m n).initial w = startSites s t m w := by
  refine (startUnits_ae (χ := χ) (A := A) (τ := τ) (ν := ν) (m := m) (n := n) h hp).mono
    fun (w : Site m → t.Sample) hw => ?_
  set a : Site (P * m * 1) → ℝ := atCentres P 1 m fun c => if (w c).1 = 1 then s.p else 0 with ha
  have hS : (tileSites χ s A τ t ν m n).initial w = scatMatrix (startHam s t m w) a s.E 0 := by
    simp only [Removal.initial, tileSites, startHam, ha]
  have hR : (tileRemoval χ s A τ t ν m n).initial w =
      scatMatrix (contactHam (contactSite (P * m) 1) s.E (startHam s t m w))
        (fun z => a (contactSite (P * m) 1 z)) s.E 0 := by
    simp only [Removal.initial, tileRemoval, startHam, ha]
  have hw' := hR.symm.trans hw
  refine hS.trans ?_
  ext x y
  obtain ⟨i, rfl⟩ := (tileInitial_bij (P * m)).2 x
  obtain ⟨j, rfl⟩ := (tileInitial_bij (P * m)).2 y
  exact (tileInitial_scat _ a s.E i j).symm.trans
    ((congrFun (congrFun hw' i) j).trans (tileInitial_units s t w i j))

/-! ### The energy at the time zero -/

/-- With no closed piece the state is the matrix `S(0)`, for every value of the shifts. -/
private theorem tileInitial_state_empty (e : Removal) (hn : 0 < e.ncp) (w : e.Ω)
    (y : Fin e.m → ℝ) : e.state w ∅ y = e.initial w := by
  have hncp : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : e.closed ∅ = ∅ := by simp [Removal.closed]
  have h1 : physHam (e.ham w) (e.str w) (∅ : Finset e.Lab) (y ∘ e.lab) = e.ham w := by
    simp [physHam]
  have h2 : physAbsorb (e.str w) e.τ (∅ : Finset e.Lab) = e.str w := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  unfold Removal.state Removal.initial physCopyState
  rw [hc, h1, h2]

/-- At the time zero the clock mixture of a state function that ignores the shifts is its value at
the empty set. -/
private theorem tileInitial_clockMix_zero {m : ℕ} (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) {c : ℝ} (hF : ∀ y, F ∅ y = c) :
    clockMix ν F 0 = c := by
  unfold clockMix
  rw [Finset.sum_eq_single ∅]
  · have : IsProbabilityMeasure (stateLaw ν ∅) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      infer_instance
    simp only [hF, integral_const, smul_eq_mul, probReal_univ, one_mul]
    simp [clockWeight]
  · intro A _ hA
    have : A.card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
    simp [clockWeight, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The energy at the time zero is the energy of `S(0)`. -/
private theorem tileInitial_energy_zero (e : Removal) (hn : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  have hmix : ∀ w, clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) 0 =
      transEnergy (e.initial w) := fun w =>
    tileInitial_clockMix_zero _ _ fun y => congrArg transEnergy (tileInitial_state_empty e hn w y)
  unfold Removal.energy Removal.mean
  simp only [hmix]

/-- The bounds (44.3)–(44.5) of the removal from the time-zero bounds on the torus of sites and the
terminal aperture. -/
theorem timeBounds_of_sites {P : ℕ} [NeZero P] {χ : ℝ → ℝ} {s : TileScale}
    {A τ K Cin Cbox T : ℝ} {t : Tile P 1} {ν : Measure ℝ} {m n l₀ : ℕ} [NeZero m]
    (h : t.IsTileLaw s) (hp : s.p' = 0) (hn : 1 ≤ n)
    (h1 : (((P * m * 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ∫ w, transEnergy (startSites s t m w) ∂startLaw s t ν m ≤ Cin * K)
    (h2 : ∀ z : Site (P * m * 1), ∫ w, max (boxAvg (P * m * 1) l₀
      (siteEnergy (startSites s t m w)) z - Cbox * K) 0 ∂startLaw s t ν m ≤ K ^ (-500 : ℝ))
    (h3 : (((tileRemoval χ s A τ t ν m n).N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy
      ((tileRemoval χ s A τ t ν m n).initial w) ∂(tileRemoval χ s A τ t ν m n).law ≤
        Real.exp (2 * K))
    (h4 : (((tileRemoval χ s A τ t ν m n).N : ℝ) ^ 2)⁻¹ * (tileRemoval χ s A τ t ν m n).mean
      (fun w B y => ∑ i, scatAlpha ((tileRemoval χ s A τ t ν m n).state w B y) i) T ≤
        Real.exp (-T + 2 * K)) :
    TimeBounds (tileRemoval χ s A τ t ν m n) K Cin Cbox 1 T l₀ := by
  have hae := startUnits_ae (χ := χ) (A := A) (τ := τ) (ν := ν) (m := m) (n := n) h hp
  have hU := fun w => tileInitial_units (m := m) s t w
  have hN : ((P * m * 1 : ℕ) : ℝ) = ((P * m : ℕ) : ℝ) := congrArg Nat.cast (Nat.mul_one (P * m))
  refine ⟨h3, ?_, fun z => ?_, ?_⟩
  · have hd : ∫ w, transEnergy ((tileRemoval χ s A τ t ν m n).initial w) ∂startLaw s t ν m =
        ∫ w, transEnergy (startSites s t m w) ∂startLaw s t ν m :=
      integral_congr_ae (hae.mono fun w hw =>
        (congrArg transEnergy hw).trans (tileInitial_transEnergy (hU w)))
    rw [hN, ← hd] at h1
    exact (tileInitial_energy_zero _ (show 0 < n from hn)).trans_le h1
  · refine le_of_eq_of_le (integral_congr_ae (hae.mono fun w hw => ?_))
      (h2 (contactSite (P * m) 1 z))
    exact (congrArg (fun S => max (boxAvg (P * m) l₀ (siteEnergy S) z - Cbox * K) 0) hw).trans
      (congrArg (fun a : ℝ => max (a - Cbox * K) 0) (tileInitial_boxAvg (hU w) l₀ z))
  · rw [one_mul]
    exact h4

/-! ### Assembly -/

/-- The bound (53.1) [eq:G106] from the screen of §51 on the torus of sites. -/
private theorem tileInitial_hasFourth {χ : ℝ → ℝ} {P m n : ℕ} [NeZero P] [NeZero m]
    {M E η L₀ δ A τ a₀ Bch CΘ C₀ : ℝ} {t : Tile P 1} {ν : Measure ℝ}
    (ht : t.IsTileLaw (edgeTile M E η a₀ Bch CΘ C₀))
    (H : ScreenBounds (tileSites χ (edgeTile M E η a₀ Bch CΘ C₀) A τ t ν m n)
      (Set.range (centreSite P 1 m)) P (edgeMesh M E) (edgeP M E) η L₀ δ) :
    Incoming.HasFourth M E η (edgeTile M E η a₀ Bch CΘ C₀) t ν m := by
  intro c
  have hae := tileInitial_sites_ae (χ := χ) (A := A) (τ := τ) (ν := ν) (m := m) (n := n) ht rfl
  refine le_trans (le_of_eq ?_) (H.moment _ ⟨c, rfl⟩)
  refine integral_congr_ae (hae.mono fun w hw => ?_)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hw]
  rfl

/-- `P ⌈X/P⌉` is at most `2X`. -/
private theorem tileInitial_side {X : ℝ} {P : ℕ} (hP : 0 < P) (hX : (P : ℝ) ≤ X) :
    ((P * ⌈X / P⌉₊ : ℕ) : ℝ) ≤ 2 * X := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h2 := Nat.ceil_lt_add_one (div_nonneg (hP'.le.trans hX) hP'.le)
  have h3 : (P : ℝ) * (X / P) = X := by field_simp
  push_cast
  nlinarith

/-- Proposition 27 [pr:initial] and Lemma 28 [lem:screen] on one tile law. The constants `C_in`,
`C_box` precede `C_T`, `C_N`; all constants, the threshold on `K` and the tile precede the central
shift law `ν` and the number `n` of ordinary pieces. -/
theorem tile_initial {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ d₀ Cin Cbox Cst : ℝ, 0 < d₀ ∧ d₀ ≤ 1 ∧ 0 < Cin ∧ 0 < Cbox ∧ 0 < Cst ∧
    ∀ CT CN Cs D ξ L₀ η a₀ : ℝ, 1 ≤ CT → 100 * (4 + CT) ≤ CN → 2 * CT ≤ Cs → 0 < ξ → 0 < η →
      η ≤ 1 / 2 → 1 < a₀ →
    ∃ Bch CΘ C₀ K₀ : ℝ, 0 < Bch ∧ 0 < C₀ ∧
    ∀ M E : ℝ, 1 < M → 4 - d₀ ≤ E → E ≤ 4 → K₀ ≤ edgeScale M E →
    ∀ (P m : ℕ) [NeZero P] [NeZero m], IsPitch M P → m = ⌈Real.exp (CN * edgeScale M E) / P⌉₊ →
    let K := edgeScale M E
    let u := edgeU M E
    let s := edgeTile M E η a₀ Bch CΘ C₀
    let Astar := u ^ (-C₀)
    ∃ t : Tile P 1, t.IsTileLaw s ∧
      ∀ τ : ℝ, Real.exp (-(Cs * K)) ≤ τ → τ ≤ Real.exp (-(2 * (CT * K))) → ∀ n : ℕ, 1 ≤ n →
        LocalIncident χ s Astar τ ξ (u ^ (-600 : ℝ)) (u ^ (604 : ℝ))
          (((P * m : ℕ) : ℝ) ^ (-D)) t n ∧
        ∀ ν : Measure ℝ, IsCentralShift 3 Astar s.p s.R ν →
          TimeBounds (tileRemoval χ s Astar τ t ν m n) K Cin Cbox Cst (CT * K)
            ⌈(edgeMesh M E)⁻¹ * Real.exp u⌉₊ ∧
          ScreenBounds (tileSites χ s Astar τ t ν m n) (Set.range (centreSite P 1 m)) P
            (edgeMesh M E) (edgeP M E) η L₀ (((P * m : ℕ) : ℝ) ^ (-L₀)) := by
  obtain ⟨d₁, c, hd₁, hd₁1, hc, h⟩ := pinned_exists
  obtain ⟨d₂, hd₂, hI⟩ := pinned_incident hχ
  obtain ⟨d₃, Cin, Cbox, hd₃, hCin, hCbox, hB⟩ := Incoming.start_box edgeLists_holds
  refine ⟨min (min d₁ d₂) (min d₃ (1 / 2)), Cin, Cbox, 1, by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), hCin, hCbox, one_pos, ?_⟩
  intro CT CN Cs D ξ L₀ η a₀ hCT hCN hCs hξ hη hη' ha
  have hπ := Real.pi_gt_three
  have hCN5 : 500 ≤ CN := by linarith
  -- the exponents of the tile
  obtain ⟨D₁, a₁, hS⟩ := pinned_screen CN L₀ η hCN5 hη hη'
  set D₀ : ℝ := |D| * ((CN + 1) * (4 * Real.pi)) + 1 with hD₀
  have hD₀' : 0 < D₀ := by positivity
  obtain ⟨D₂, a₂, hI⟩ := hI D₀ hD₀'
  obtain ⟨K₄, hF⟩ := screen_fourth η hη hη'
  obtain ⟨B₁, hS⟩ := hS (max D₁ D₂) (max (max a₁ a₂) 2) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨B, hBp, h⟩ := h c (max D₁ D₂) η a₀ (max (max a₁ a₂) 2) hc le_rfl hη hη' ha
    (one_lt_two.trans_le (le_max_right _ _))
  obtain ⟨C₁, hC₁, h⟩ := h (max B B₁) (le_max_left _ _)
  obtain ⟨m₀, hm₀, h⟩ := h C₁ le_rfl
  obtain ⟨W₁, hS⟩ := hS (max B B₁) (le_max_right _ _) c C₁ (max m₀ 7) (le_max_right _ _)
  obtain ⟨W₂, hI⟩ := hI (max D₁ D₂) (max (max a₁ a₂) 2) c ξ C₁ (max m₀ 7) η a₀ (max B B₁) m₀ m₀
    (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)) hc hξ hC₁ hη hη'
    (lt_max_of_lt_left hBp) hm₀
  let W := max m₀ (max W₁ W₂)
  have w1 : W₁ ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have w2 : W₂ ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  -- the thresholds
  obtain ⟨K₁, h⟩ := h (max m₀ 7) m₀ m₀ W (le_max_left _ _) le_rfl le_rfl (le_max_left _ _)
  obtain ⟨K₂, hS⟩ := hS W w1
  obtain ⟨K₃, hI⟩ := hI W w2
  obtain ⟨K₅, hB⟩ := hB CN C₁ η m₀ m₀ hCN5 hC₁ hη hη'
  refine ⟨max B B₁, m₀, m₀, max (max K₁ K₂) (max K₃ (max K₄ (max K₅ (4 * Real.pi)))),
    lt_max_of_lt_left hBp, hm₀, ?_⟩
  intro M E hM hE hE4 hK P m _ _ hP hmt
  simp only [max_le_iff] at hK
  obtain ⟨⟨k1, k2⟩, k3, k4, k5, k6⟩ := hK
  have hE1 : 4 - d₁ ≤ E := by
    linarith [min_le_left (min d₁ d₂) (min d₃ (1 / 2)), min_le_left d₁ d₂]
  have hE2 : 4 - d₂ ≤ E := by
    linarith [min_le_left (min d₁ d₂) (min d₃ (1 / 2)), min_le_right d₁ d₂]
  have hE3 : 4 - d₃ ≤ E := by
    linarith [min_le_right (min d₁ d₂) (min d₃ (1 / 2)), min_le_left d₃ (1 / 2)]
  have hE7 : 7 / 2 ≤ E := by
    linarith [min_le_right (min d₁ d₂) (min d₃ (1 / 2)), min_le_right d₃ (1 / 2)]
  intro K u s Astar
  obtain ⟨p, hp⟩ := h M E hM hE1 hE4 k1 P hP trivial
  -- `u` and `K`
  have hE' : |E| = E := abs_of_nonneg (by linarith)
  have h0 : 0 ≤ M * (4 - E) := mul_nonneg (by linarith) (by linarith)
  have hlM : 0 < Real.log M := Real.log_pos hM
  have hKe : K = M * (4 - E) + Real.log M := by
    change edgeScale M E = _; unfold edgeScale; rw [hE']
  have hue : 4 * Real.pi * u = 4 * Real.pi * (M * (4 - E)) + Real.log M := by
    change 4 * Real.pi * edgeU M E = _; unfold edgeU; rw [hE']; field_simp
  have hKu : K ≤ 4 * Real.pi * u := by rw [hKe, hue]; nlinarith
  have hu1 : 1 ≤ u := by
    have := k6.trans hKu
    exact le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < 4 * Real.pi by positivity)
  have hK12 : 12 ≤ K := by
    have : 4 * Real.pi ≤ K := k6
    linarith
  -- the side
  have hN : ((P * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * K) := by
    refine hmt ▸ tileInitial_side (Nat.pos_of_ne_zero (NeZero.ne P)) ?_
    have h1 := (abs_le.1 hP.2).2
    have hsq : Real.sqrt M ≤ Real.exp (K / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.2 (by rw [hKe]; linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
    have h3 : (102 : ℝ) ≤ Real.exp (13 * K) := by linarith [Real.add_one_le_exp (13 * K)]
    calc (P : ℝ) ≤ 102 * Real.exp (K / 2) := by linarith
      _ ≤ Real.exp (13 * K) * Real.exp (K / 2) := by gcongr
      _ = Real.exp (13 * K + K / 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hN1 : (1 : ℝ) ≤ ((P * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P * m))
  have hδ : Real.exp (-(D₀ * u)) ≤ ((P * m : ℕ) : ℝ) ^ (-D) := by
    have hl : Real.log ((P * m : ℕ) : ℝ) ≤ (CN + 1) * K := by
      have h2 := Real.log_le_log (by linarith) hN
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
      nlinarith [Real.log_two_lt_d9]
    have hl0 : 0 ≤ Real.log ((P * m : ℕ) : ℝ) := Real.log_nonneg hN1
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have h3 : Real.log ((P * m : ℕ) : ℝ) * D ≤ D₀ * u := by
      calc Real.log ((P * m : ℕ) : ℝ) * D ≤ Real.log ((P * m : ℕ) : ℝ) * |D| := by
            gcongr; exact le_abs_self D
        _ ≤ (CN + 1) * K * |D| := by gcongr
        _ ≤ (CN + 1) * (4 * Real.pi * u) * |D| := by gcongr
        _ ≤ D₀ * u := by rw [hD₀]; nlinarith
    linarith
  refine ⟨p.toTile, hp.tile, fun τ hτ1 hτ2 n hn => ?_⟩
  have hτ0 : 0 < τ := (Real.exp_pos _).trans_le hτ1
  have hTK : 0 ≤ CT * K := by nlinarith
  have hτ3 : τ ≤ Real.exp (-(CT * K)) := hτ2.trans (Real.exp_le_exp.2 (by linarith))
  have hτ4 : τ ≤ 1 := hτ3.trans (Real.exp_le_one_iff.2 (by linarith))
  have hA : 0 < Astar := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨?_, fun ν hν => ?_⟩
  · exact LocalIncident.mono hχ hp.tile hA hτ0 hτ4 hξ le_rfl le_rfl hδ
      (hI M E hM hE2 hE4 k3 P hP p hp τ hτ0 hτ4 n hn)
  have hs : Screen.ScreenSetting CN K₂ M E η a₀ (max B B₁) m₀ m₀ (max D₁ D₂) (max (max a₁ a₂) 2)
      c C₁ (max m₀ 7) W P m p ν :=
    ⟨hM, ⟨hE7, hE4⟩, k2, hP, hmt, hp, hν.prob, hν.support⟩
  have hb := hS M E a₀ m₀ m₀ P m p ν hs χ Astar τ n
  have hf := hF M E a₀ _ m₀ m₀ hM hE7 hE4 k4 P m n hP p.toTile ν hp.tile hν.prob hν.support χ Astar
    τ L₀ _ hb
  have ht := edge_terminal hχ hM (by linarith) hE4 hη' hP (m := m) hp.tile hν.prob hν.support hA hτ0
    hτ3 hn hTK
  obtain ⟨h1, h2⟩ := hB M E a₀ _ _ _ _ _ _ P m p ν hM hE3 hE7 hE4 k5 hP hmt hp hν
    (tileInitial_hasFourth hp.tile hb)
  exact ⟨timeBounds_of_sites hp.tile rfl hn h1 h2 hf ht, hb⟩

end AndersonEdge
