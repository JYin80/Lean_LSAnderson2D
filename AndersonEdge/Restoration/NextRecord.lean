module

public import AndersonEdge.Assembly.Rules
public import AndersonEdge.Common.State
public import AndersonEdge.Returns.ElapsedRoot

/-!
# The record after a return at every level

§42.3 [sub:restoration-3]: the state at the restored root, for free exponents of the tests, a free
charge `κ` and no scale of the path. The errors of the form, of the gap and of the empirical error
are multiples of `κ/u`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-- The constants of a return at a level that are fixed before the exponents of the tests, §42.3
[sub:restoration-3]. -/
structure RetConst where
  /-- The order after the return. -/
  k : ℕ
  /-- The source constants. -/
  S : ℕ → ℝ
  /-- The lower bound of the masses of the cells. -/
  clo : ℝ
  /-- The upper bound of the masses of the cells. -/
  chi : ℝ
  /-- The gap before the return. -/
  q : ℝ
  /-- The bound of the moments before the return. -/
  Hn : ℝ
  /-- The bound of the weighted cells before the return. -/
  An : ℝ
  /-- The power of `u` that bounds the changes. -/
  Cpol : ℝ

/-- The constants are in the ranges of a return on a partition with sides in `[ℓ/4, 4ℓ]` for
every gap below one before the return. -/
def RetConst.Ok (r : RetConst) : Prop :=
  FixedConst (1 / 4) 4 r.clo r.chi r.k r.S r.q r.Hn r.Cpol ∧ 0 < r.An

/-- The ceiling of the moment of order `j` after a return, `4(C_i(1 + S_i)^{2i+6} + 1)⁴` with
`i = j/2`. -/
def momentCeil (Cj S : ℕ → ℝ) (j : ℕ) : ℝ :=
  4 * (Cj (j / 2) * (1 + S (j / 2)) ^ (2 * (j / 2) + 6) + 1) ^ 4

/-! ### Tools -/

section Tools

variable {l : ℕ}

/-- The restored state has the factor `h = β/𝔪` of the state before the return, (15.4)
[eq:dictionary]. -/
private lemma nextRec_h (H Δ : Matrix (Site l) (Site l) ℂ) [NeZero l] (E : ℝ) (d : RespData l)
    (ν' : Site l → ℂ) : (restored H Δ E d ν').h = d.h := by
  have h1 : (restored H Δ E d ν').m = d.m := by simp only [restored]
  have h2 : (restored H Δ E d ν').β = d.β := by simp only [restored]
  rw [RespData.h, RespData.h, h1, h2]

/-- The restored state has the length `ℓ` of the state before the return, (15.4)
[eq:dictionary]. -/
private lemma nextRec_ell (H Δ : Matrix (Site l) (Site l) ℂ) [NeZero l] (E : ℝ) (d : RespData l)
    (ν' : Site l → ℂ) : ellOf (restored H Δ E d ν') = ellOf d := by
  rw [ellOf, ellOf, nextRec_h]

/-- The masses of the restored state are `h(Im ν')²`. -/
private lemma nextRec_mass (H Δ : Matrix (Site l) (Site l) ℂ) [NeZero l] (E : ℝ) (d : RespData l)
    (ν' : Site l → ℂ) (a : Site l) :
    (restored H Δ E d ν').mass a = d.h * (ν' a).im ^ 2 := by
  have h1 : (restored H Δ E d ν').y a = (ν' a).im := by simp only [RespData.y, restored]
  rw [RespData.mass, nextRec_h, h1]

/-- The triangle inequality for the operator norm, for the gap after the return, (25.11)
[eq:G105]. -/
private lemma nextRec_opNorm [NeZero l] {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : OpNormLe A a) (hB : OpNormLe (B - A) b) : OpNormLe B (a + b) := by
  intro x
  have hx : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : Real.sqrt (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ a * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hA x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have h2 : Real.sqrt (∑ i, ‖((B - A) *ᵥ x) i‖ ^ 2) ≤ b * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hB x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  have h3 : Real.sqrt (∑ i, ‖(B *ᵥ x) i‖ ^ 2) ≤ (a + b) * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    have h4 := norm_add_le (WithLp.toLp 2 (A *ᵥ x)) (WithLp.toLp 2 ((B - A) *ᵥ x))
    rw [← WithLp.toLp_add, ← add_mulVec, add_sub_cancel, EuclideanSpace.norm_eq,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h4
    exact h4.trans ((add_le_add h1 h2).trans_eq (by ring))
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h5

/-- The triangle inequality on a square, for the empirical error of (A) [eq:gap]. -/
private lemma nextRec_sqrtAdd (s : Finset (Site l)) (f g : Site l → ℂ) :
    Real.sqrt (∑ a ∈ s, ‖f a + g a‖ ^ 2) ≤
      Real.sqrt (∑ a ∈ s, ‖f a‖ ^ 2) + Real.sqrt (∑ a ∈ s, ‖g a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 fun a : s => f a) (WithLp.toLp 2 fun a : s => g a)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq] at h
  simp only [Pi.add_apply] at h
  rwa [Finset.sum_coe_sort s fun a => ‖f a + g a‖ ^ 2,
    Finset.sum_coe_sort s fun a => ‖f a‖ ^ 2, Finset.sum_coe_sort s fun a => ‖g a‖ ^ 2] at h

/-- The cap of the entries after the return as the entrance scale of the logarithm, (25.11)
[eq:G105]: `log(2 + |G| + 1/y) ≤ X + 1` for `X ≥ 1.03`. -/
private lemma nextRec_cap [NeZero l] {d : RespData l} {X : ℝ} (h : LogCapLe d X) (hX : 1.03 ≤ X)
    (hy : ∀ x, 0 < d.y x) (x z : Site l) :
    Real.log (2 + (‖d.G x z‖ + 1 / d.y x)) ≤ X + 1 := by
  have h1 := h x x z
  have h2 : ‖d.G x z‖ ≤ Real.exp X := (le_max_right _ _).trans ((le_max_right _ _).trans h1)
  have h3 : 1 / d.y x ≤ Real.exp X := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
    linarith [norm_nonneg (d.ν x)]
  have h4 : 0 < 1 / d.y x := one_div_pos.2 (hy x)
  have h5 : 0 < 2 + (‖d.G x z‖ + 1 / d.y x) := by linarith [norm_nonneg (d.G x z)]
  rw [Real.log_le_iff_le_exp h5]
  have h6 : (2.79 : ℝ) ≤ Real.exp X := by
    have h7 : Real.exp 1.03 ≤ Real.exp X := Real.exp_le_exp.2 hX
    have h8 : Real.exp 1.03 = Real.exp 1 * Real.exp 0.03 := by
      rw [← Real.exp_add]
      norm_num
    have h9 : (1.03 : ℝ) ≤ Real.exp 0.03 := by
      have := Real.add_one_le_exp (0.03 : ℝ)
      linarith
    have h10 := mul_le_mul Real.exp_one_gt_d9.le h9 (by norm_num) (Real.exp_pos 1).le
    linarith
  have h11 : Real.exp (X + 1) = Real.exp X * Real.exp 1 := Real.exp_add _ _
  have h12 := mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le (Real.exp_pos X).le
  nlinarith

/-- The weighted cell bounds of (B) [eq:regular] after the return, from the weighted bound of the
restored operator on each cell, (25.11) [eq:G105]. -/
private lemma nextRec_weighted [NeZero l] {ds : RespData l} {G : CellGrid l} {k : ℕ} {Ak C' : ℝ}
    (hA : Ak ≤ C') (hc : ∀ a, 0 ≤ ds.mass a) (hne : ∀ I, (Probe.cellSet G I).Nonempty)
    (hW : ∀ U : Finset (Site l), U.Nonempty →
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.C Ak ∧
      WeightedOpLe ds U (fun a => (1 + Probe.rhoSet ds U a) ^ k) ds.Cᴴ Ak) :
    CellWeighted ds k C' G := by
  intro S hS I x
  have h1 : WeightedOpLe ds (Probe.cellSet G I)
      (fun a => (1 + Probe.rhoSet ds (Probe.cellSet G I) a) ^ k) S Ak := by
    obtain ⟨h1, h2⟩ := hW _ (hne I)
    rcases hS with rfl | hS
    · exact h1
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      exact h2
  have h2 := h1 (Probe.restrictTo (Probe.cellSet G I) x) fun a ha => by
    simp [Probe.restrictTo, ha]
  refine h2.trans (mul_le_mul_of_nonneg_right hA ?_)
  unfold wNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The operator bound is monotone in the constant. -/
private lemma nextRec_opNormMono [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (h : OpNormLe M s) (hs : 0 ≤ s) (hst : s ≤ t) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The errors `b(1 − C_Jρ) − ρ` and `B(1 + C_Jρ) + ρ` of the form are at most `η` when
`ρ(1 + C_JB) ≤ η`, §42.3 [sub:restoration-3]. -/
private lemma nextRec_formLoss {bf Bf CJ ρ η : ℝ} (hb : bf ≤ Bf) (hC : 0 ≤ CJ) (hρ : 0 ≤ ρ)
    (h : ρ * (1 + CJ * Bf) ≤ η) :
    bf - η ≤ bf * (1 - CJ * ρ) - ρ ∧ Bf * (1 + CJ * ρ) + ρ ≤ Bf + η := by
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg hC hρ)
  constructor <;> linarith

end Tools

/-! ### The record -/

/-- The form of the cells after a change of the masses, on one partition, §42.3
[sub:restoration-3]: with the error `λ` of the form at the new root and of the masses in every cell
the constants become `b(1 − C_Jλ) − λ` and `B(1 + C_Jλ) + λ`. -/
theorem form_after (κm κp mlo : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hm : 0 < mlo) :
    ∃ CJ : ℝ, 0 < CJ ∧ ∀ (l : ℕ) [NeZero l] (d ds : RespData l) (G : CellGrid l)
      (ℓ lam bf Bf : ℝ), 1 ≤ ℓ → G.Comparable κm κp ℓ → 0 ≤ bf → bf ≤ Bf →
      (∀ a, 0 < d.mass a) → (∀ a, 0 < ds.mass a) → (∀ I, mlo ≤ G.cellMass d.mass I) →
      FormBounds d G bf Bf → 0 ≤ lam → lam ≤ 1 →
      (∀ I, ∑ a ∈ Probe.cellSet G I, (√(ds.mass a) - √(d.mass a)) ^ 2 ≤ lam ^ 2) →
      (∀ f : Site l → ℝ, |f ⬝ᵥ (ds.Lap *ᵥ f) -
        G.jumpMap d.mass ds.mass f ⬝ᵥ (d.Lap *ᵥ G.jumpMap d.mass ds.mass f)| ≤
          lam * G.form ds.mass f) →
      FormBounds ds G (bf * (1 - CJ * lam) - lam) (Bf * (1 + CJ * lam) + lam) := by
  obtain ⟨CJ, hCJ, HJ⟩ := spatial_jumpForm mlo hm
  refine ⟨CJ, hCJ, ?_⟩
  intro l _ d ds G ℓ lam bf Bf _ hG hbf hbB hc hcs hmlo hF h0 h1 hamp hform f
  have hamp' : ∀ I, √(∑ a, if G.cell a = I then
      (√(ds.mass a) - √(d.mass a)) ^ 2 else 0) ≤ lam := fun I => by
    have h := hamp I
    rw [Probe.cellSet, Finset.sum_filter] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq h0)
  have hj := abs_le.1 (HJ l G κm κp ℓ d.mass ds.mass lam hG hc hcs hmlo h0 h1 hamp' f)
  obtain ⟨hlo, hhi⟩ := hF (G.jumpMap d.mass ds.mass f)
  have hf := abs_le.1 (hform f)
  have hlow : bf * (G.form ds.mass f - CJ * lam * G.form ds.mass f) ≤
      bf * G.form d.mass (G.jumpMap d.mass ds.mass f) :=
    mul_le_mul_of_nonneg_left (by linarith [hj.1]) hbf
  have hupp : Bf * G.form d.mass (G.jumpMap d.mass ds.mass f) ≤
      Bf * (G.form ds.mass f + CJ * lam * G.form ds.mass f) :=
    mul_le_mul_of_nonneg_left (by linarith [hj.2]) (hbf.trans hbB)
  unfold lapForm at hlo hhi ⊢
  constructor
  · linarith [hf.1]
  · linarith [hf.2]

/-- The conclusions of a return at one state, with the errors `λ`, on the partition `G` before the
return: a unique positive root with a gap, the gap `q + λ`, the logarithm `18τt + 1`, the
empirical error increased by `λ` around every center, the form with `b(1 − C_Jλ) − λ` and
`B(1 + C_Jλ) + λ`, the moments and the weighted cells. -/
structure NextState {l : ℕ} [NeZero l] (H Δ : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
    (G : CellGrid l) (r : RetConst) (ρ₀ CJ lam τ t : ℝ) (K : ℕ → ℝ) (Ck : ℝ) (ν' : Site l → ℂ) :
    Prop where
  /-- The root with a gap. -/
  root : ∃ q < (1 : ℝ), IsGappedRoot (H + Δ) E d.β q ν'
  /-- The root is unique. -/
  unique : ∀ ν'' : Site l → ℂ, IsPositiveRoot (H + Δ) E d.β ν'' → ν'' = ν'
  /-- The gap. -/
  gap : OpNormLe (analyticQ (restored H Δ E d ν').G d.β) (r.q + lam)
  /-- The field. -/
  field : ∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * t)
  /-- The logarithm of the entries. -/
  cap : ∀ x z, Real.log (2 + (‖(restored H Δ E d ν').G x z‖ + 1 / (restored H Δ E d ν').y x)) ≤
    18 * τ * t + 1
  /-- The empirical error. -/
  emp : ∀ (m₀ : ℂ) (e : ℝ), EmpErr d m₀ ρ₀ e → EmpErr (restored H Δ E d ν') m₀ ρ₀ (e + lam)
  /-- The form. -/
  form : ∀ bf Bf : ℝ, 0 < bf → bf ≤ Bf → FormBounds d G bf Bf →
    FormBounds (restored H Δ E d ν') G (bf * (1 - CJ * lam) - lam) (Bf * (1 + CJ * lam) + lam)
  /-- The moments. -/
  moments : ∀ j ≤ r.k, (restored H Δ E d ν').J (2 * j) ≤ K (2 * j)
  /-- The high data. -/
  high : EntranceHigh (restored H Δ E d ν') r.k Ck G

/-- **The next record at every level**, §42.3 [sub:restoration-3], from the root of (25.11)
[eq:G105] in elapsed time. The constants of the low moments are chosen before the order, the high
constant before the exponents, and the error is `λ = Cκ/u`. -/
theorem next_record {clo chi : ℝ} (hc : 0 < clo ∧ clo ≤ chi) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ ∀ r : RetConst, r.clo = clo → r.chi = chi → r.Ok →
    ∃ Ck CJ C C₀ s m₀ : ℝ, 0 < CJ ∧ 0 < C ∧ 1 ≤ C₀ ∧ 0 < s ∧ ∀ b τ α : ℝ, TestExp r.k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ : ℝ),
      m₀ ≤ d.m → C₀ * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc (1 / 4) 4 r.clo r.chi r.k r.S r.q r.Hn r.An b τ α t X
        (d.m ^ r.Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s →
      ∃ ν' : Site l → ℂ, NextState H Δall E d cg r ρ₀ CJ (C * (κ / d.m)) τ t (momentCeil Cj r.S)
        Ck ν' := by
  obtain ⟨Cj, hCj, HR⟩ := elapsed_root (κm := 1 / 4) (κp := 4) ⟨by norm_num, by norm_num⟩ hc
  refine ⟨Cj, hCj, fun r hr1 hr2 hr => ?_⟩
  obtain ⟨hF, hAn⟩ := hr
  subst hr1 hr2
  obtain ⟨C₀, hC₀, HR⟩ := HR hF ρ₀ 1 hρ₀ one_pos
  obtain ⟨Ak, C, s, m₀, -, hC, hs, HR⟩ := HR r.An hAn
  obtain ⟨C₁, hC₁, HC⟩ := elapsed_cap hF
  obtain ⟨-, s', m₁, -, hs', HC⟩ := HC r.An hAn
  obtain ⟨CJ, hCJ, HJ⟩ := form_after (1 / 4) 4 r.clo ⟨by norm_num, by norm_num⟩ hc.1
  have hq := hF.gap
  refine ⟨max Ak (4 * (Cj r.k * (1 + r.S r.k) ^ (2 * r.k + 6) + 1) ^ 4), CJ, C, max C₀ C₁,
    min (min s s') (min (1 / C) ((1 - r.q) / 2 / C)), max (max m₀ m₁) 1, hCJ, hC,
    le_max_of_le_left hC₀, lt_min (lt_min hs hs') (lt_min (one_div_pos.2 hC)
      (div_pos (by linarith [hq.2]) hC)), ?_⟩
  intro b τ α hT l _ H Δall E d cg Δc Sc t X κ hm hlog hR hκ hκs
  simp only [max_le_iff] at hm
  obtain ⟨⟨m1, m2⟩, m3⟩ := hm
  simp only [le_min_iff] at hκs
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hκs
  have hm0 : 0 < d.m := by linarith
  have hl1 : 1 ≤ Real.log (Real.exp 1 * d.m) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm0.ne', Real.log_exp]
    linarith [Real.log_nonneg m3]
  have hl2 : ∀ c, c ≤ max C₀ C₁ → c * Real.log (Real.exp 1 * d.m) ≤ α * t := fun c hc =>
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans hlog
  obtain ⟨hex, htr⟩ := HR b τ α hT l H Δall E d cg Δc Sc t X κ m1 (hl2 _ (le_max_left _ _)) hR hκ s1
  obtain ⟨ν', hν, huniq⟩ := hex
  have hcap := HC b τ α hT l H Δall E d cg Δc Sc t X κ m2 (hl2 _ (le_max_right _ _)) hR hκ s2 ν' hν
  obtain ⟨-, -, -, hgap, hamp, hfield, hemp, hform, hmom, hweig, -, -⟩ := htr ν' hν
  have hκ0 : 0 ≤ κ := by
    rcases hκ with h | h
    · linarith
    · rw [h.1]
  have hlam0 : 0 ≤ C * (κ / d.m) := mul_nonneg hC.le (div_nonneg hκ0 hm0.le)
  have hlam1 : C * (κ / d.m) ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hC).1 s3
  have hlam2 : C * (κ / d.m) ≤ (1 - r.q) / 2 := by rw [mul_comm]; exact (le_div_iff₀ hC).1 s4
  -- the size of the exponents
  have hτα : α * t ≤ τ / 100 * t := by
    have h1 : 0 < α * t := lt_of_lt_of_le one_pos (hl1.trans ((le_mul_of_one_le_left (by linarith)
      hC₀).trans (hl2 _ (le_max_left _ _))))
    have h2 : 0 < t := (mul_pos_iff_of_pos_left hT.cap.1).1 h1
    exact mul_le_mul_of_nonneg_right hT.cap.2 h2.le
  have hτt : 1.03 ≤ 18 * τ * t := by
    have h1 : 1 ≤ α * t := hl1.trans ((le_mul_of_one_le_left (by linarith) hC₀).trans
      (hl2 _ (le_max_left _ _)))
    linarith
  have ht : 0 ≤ t := by
    have h1 : 0 < τ := hT.test.1
    by_contra hcon
    have := mul_neg_of_pos_of_neg h1 (not_le.1 hcon)
    linarith
  -- the restored state
  have hroot := hR.root
  have hell : 1 ≤ ellOf d := by
    rw [ellOf_eq_ellAt d (t + X) hm0 hR.width, ellAt]
    exact one_le_mul_of_one_le_of_one_le m3 (Real.one_le_exp (by linarith [hR.shift.1]))
  have hβ : 0 < d.β := by rw [hR.width]; positivity
  have hh0 : 0 < d.h := by rw [RespData.h]; positivity
  have hys : ∀ x, 0 < (restored H Δall E d ν').y x := fun x => by
    have h1 : (restored H Δall E d ν').y x = (ν' x).im := by simp only [RespData.y, restored]
    rw [h1]
    exact hν.2.2 x
  have hmd : ∀ a, 0 < d.mass a := fun a => by
    rw [RespData.mass]
    exact mul_pos hh0 (pow_pos (hroot.2.2 a) 2)
  have hms : ∀ a, 0 < (restored H Δall E d ν').mass a := fun a => by
    rw [nextRec_mass]
    exact mul_pos hh0 (pow_pos (hν.2.2 a) 2)
  have hne : ∀ I, (Probe.cellSet cg I).Nonempty := fun I => by
    by_contra hcon
    have h1 : cg.cellMass d.mass I = 0 := by
      unfold CellGrid.cellMass
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · exact absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ hcon
      · rfl
    linarith [(hR.mass I).1, hc.1]
  have hgap' : OpNormLe (analyticQ (restored H Δall E d ν').G d.β) (r.q + C * (κ / d.m)) :=
    nextRec_opNorm hq.1 hlam0 hR.pre.1 hgap
  refine ⟨ν', ⟨(1 + r.q) / 2, by linarith [hq.2], hν, by linarith [hq.1], by linarith [hq.2],
    nextRec_opNormMono hgap' (add_nonneg hq.1 hlam0) (by linarith)⟩, huniq, hgap', hfield,
    nextRec_cap hcap hτt hys, fun c e he x₀ y₀ R hR' => ?_, fun bf Bf h1 h2 h3 => ?_,
    fun j hj => ?_, ⟨(hmom _ le_rfl).trans (le_max_right _ _),
      nextRec_weighted (le_max_left _ _) (fun a => (hms a).le) hne hweig⟩⟩
  · rw [nextRec_ell] at hR'
    have h1 := he x₀ y₀ R hR'
    have h2 := hemp x₀ y₀ R hR'
    have h3 := nextRec_sqrtAdd (sqrW x₀ y₀ R) (fun a => (restored H Δall E d ν').ν a - d.ν a)
      (fun a => d.ν a - c)
    simp only [sub_add_sub_cancel] at h3
    rw [add_mul]
    linarith
  · exact HJ l d _ cg (ellOf d) _ bf Bf hell hR.grid h1.le h2 hmd hms (fun I => (hR.mass I).1) h3
      hlam0 hlam1 hamp hform
  · unfold momentCeil
    rw [Nat.mul_div_cancel_left _ two_pos]
    exact hmom j hj

/-- What a return with the constants `r` gives in the constants of the next leg, for the output `O`
before it: for every loss `η` there are a bound `s` of the relative charge and a constant `M` for
the size and the logarithm, both before the exponents, such that all errors are at most `η`. -/
def RecTail (r : RetConst) (O : LegOut) (ρ₀ : ℝ) (K : ℕ → ℝ) (Ck : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ s M : ℝ, 0 < s ∧ ∀ b τ α : ℝ, TestExp r.k b τ α →
    ∀ (l : ℕ) [NeZero l] (H Δall : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l)
      (cg : CellGrid l) (Δc : Fin cg.k₁ × Fin cg.k₂ → Matrix (Site l) (Site l) ℂ)
      (Sc : Fin cg.k₁ × Fin cg.k₂ → Finset (Site l)) (t X κ e : ℝ) (m₀ : ℂ),
      M ≤ d.m → M * Real.log (Real.exp 1 * d.m) ≤ α * t →
      ReturnHyp H E d cg Δall Δc Sc (1 / 4) 4 r.clo r.chi r.k r.S r.q r.Hn r.An b τ α t X
        (d.m ^ r.Cpol) κ →
      (1 ≤ κ ∨ (κ = 0 ∧ Δall = 0)) → κ / d.m ≤ s → EmpErr d m₀ ρ₀ e →
      FormBounds d cg O.bf O.Bf →
      ∃ ν' : Site l → ℂ, (∃ q < (1 : ℝ), IsGappedRoot (H + Δall) E d.β q ν') ∧
        (∀ x, ‖ν' x‖ + 1 / (ν' x).im ≤ Real.exp (7 * τ * t)) ∧
        let ds := restored H Δall E d ν'
        OpNormLe (analyticQ ds.G ds.β) (r.q + η) ∧
        (∀ x z, Real.log (2 + (‖ds.G x z‖ + 1 / ds.y x)) ≤ 18 * τ * t + 1) ∧
        EmpErr ds m₀ ρ₀ (e + η) ∧ FormBounds ds cg (O.bf - η) (O.Bf + η) ∧
        (∀ j ≤ r.k, ds.J (2 * j) ≤ K (2 * j)) ∧ EntranceHigh ds r.k Ck cg

/-- The conclusions of `NextState` in the constants of the next leg: `λ(1 + C_JB) ≤ η` is enough,
§42.3 [sub:restoration-3]. -/
theorem rec_tail {O : LegOut} (hO : O.Holds) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧ ∀ r : RetConst, r.clo = O.mlo → r.chi = O.mhi → r.Ok →
      ∃ Ck : ℝ, RecTail r O ρ₀ (momentCeil Cj r.S) Ck := by
  obtain ⟨Cj, hCj, h⟩ := next_record hO.cells ρ₀ hρ₀
  refine ⟨Cj, hCj, fun r h1 h2 hr => ?_⟩
  obtain ⟨Ck, CJ, C, C₀, s, M₀, hCJ, hC, hC₀, hs, h⟩ := h r h1 h2 hr
  refine ⟨Ck, fun η hη => ?_⟩
  have hB : 0 < 1 + CJ * O.Bf := by
    have := hO.form.1.trans_le hO.form.2
    positivity
  refine ⟨min s (η / (C * (1 + CJ * O.Bf))), max M₀ C₀, lt_min hs (by positivity), ?_⟩
  intro b τ α hT l _ H Δ E d cg Δc Sc t X κ e m₀ hM hlog hR hκ hsm hE hF
  have hm := hR.size_pos
  have hβ : 0 < d.β := by rw [hR.width]; positivity
  have hle : (1 : ℝ) ≤ d.m := (hC₀.trans (le_max_right _ _)).trans hM
  have hlog0 : 0 ≤ Real.log (Real.exp 1 * d.m) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hle)
  obtain ⟨ν', hν⟩ := h b τ α hT l H Δ E d cg Δc Sc t X κ ((le_max_left _ _).trans hM)
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hlog0).trans hlog) hR hκ
    (hsm.trans (min_le_left _ _))
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = C * (κ / d.m) := ⟨_, rfl⟩
  rw [← hlam] at hν
  have hκ0 : 0 ≤ κ := by
    rcases hκ with h | h
    · linarith
    · exact h.1.ge
  have hl0 : 0 ≤ lam := by rw [hlam]; positivity
  have hl1 : lam * (1 + CJ * O.Bf) ≤ η := by
    have h1 := hsm.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hlam]; linarith
  have hl2 : lam ≤ η := by
    have h1 : 0 ≤ CJ * O.Bf := by have := hO.form.1.trans_le hO.form.2; positivity
    nlinarith
  obtain ⟨f1, f2⟩ := nextRec_formLoss hO.form.2 hCJ.le hl0 hl1
  have hms : ∀ (ν'' : Site l → ℂ) a, 0 ≤ (restored H Δ E d ν'').mass a := fun ν'' a => by
    rw [nextRec_mass, RespData.h]
    positivity
  have hf := fun f => afterJump_form_nonneg cg (restored H Δ E d ν').mass f fun a => hms ν' a
  exact ⟨ν', hν.root, hν.field, nextRec_opNormMono hν.gap (add_nonneg hr.1.gap.1 hl0)
    (add_le_add le_rfl hl2),
    hν.cap,
    fun x₀ y₀ R hR' => (hν.emp m₀ e hE x₀ y₀ R hR').trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg R)),
    fun f => ⟨(mul_le_mul_of_nonneg_right f1 (hf f)).trans
      (hν.form _ _ hO.form.1 hO.form.2 hF f).1,
      (hν.form _ _ hO.form.1 hO.form.2 hF f).2.trans (mul_le_mul_of_nonneg_right f2 (hf f))⟩,
    hν.moments, hν.high⟩

end AndersonEdge
