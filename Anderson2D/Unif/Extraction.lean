module

public import Anderson2D.Return.TransferData
public import Anderson2D.Return.Lists
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.SourceObjects

/-!
# The rectangle bound and the extraction of Section 18.5

Forward squares, their strictly forward centres and far boundary, the native lattice equation,
chains of forward moves, the rectangle bound (18.10), and the extraction of a list from a
maximizer under forcing and diagonal bounds on all partial chains.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

/-- The forward square of §18.5 at `c`, orientation `σ` of the first coordinate: relative
doubled characteristic coordinates `0 ≤ e₁ ± e₂ ≤ 2h + 1`. -/
def fwdSq (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter
      fun e => 0 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧
        0 ≤ e.1 - e.2 ∧ e.1 - e.2 ≤ 2 * (h : ℤ) + 1).image
    fun e => (c.1 + σ * e.1, c.2 + e.2)

/-- The strictly forward centres of the forward square (`e₁ ± e₂ > 0`). -/
def fwdCentres (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter
      fun e => 0 < e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧
        0 < e.1 - e.2 ∧ e.1 - e.2 ≤ 2 * (h : ℤ) + 1).image
    fun e => (c.1 + σ * e.1, c.2 + e.2)

/-- The far boundary `max(p₁, p₂) ≥ h` of the forward square. -/
def farBd (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter
      fun e => 0 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧
        0 ≤ e.1 - e.2 ∧ e.1 - e.2 ≤ 2 * (h : ℤ) + 1 ∧
        2 * (h : ℤ) ≤ max (e.1 + e.2) (e.1 - e.2)).image
    fun e => (c.1 + σ * e.1, c.2 + e.2)

/-- The native lattice equation `Σ_{|e|₁=1} u(z+e) = d_z u(z) + f_z` at `z`. -/
def NativeAt (u dd f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : Prop :=
  u (z.1 + 1, z.2) + u (z.1 - 1, z.2) + u (z.1, z.2 + 1) + u (z.1, z.2 - 1) = dd z * u z + f z

/-- The point of a chain before move `b`. -/
def chainPt (root : ℤ × ℤ) (σ : ℤ) {m : ℕ} (step : Fin m → ℤ × ℤ) (b : Fin m) : ℤ × ℤ :=
  (root.1 + σ * (∑ i : Fin m, if i < b then step i else 0).1,
    root.2 + (∑ i : Fin m, if i < b then step i else 0).2)

/-- The `r`-neighbourhood of `F` in max distance. -/
def nbhd (F : Finset (ℤ × ℤ)) (r : ℤ) : Finset (ℤ × ℤ) :=
  F.biUnion fun x => Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2 - r) (x.2 + r)

/-- The site at relative position `e` of the forward square based at `c` with orientation `σ`. -/
def extraction_site (σ : ℤ) (c e : ℤ × ℤ) : ℤ × ℤ := (c.1 + σ * e.1, c.2 + e.2)

/-- The relative positions of the forward square. -/
def extraction_sq (h : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter
      fun e => 0 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧
        0 ≤ e.1 - e.2 ∧ e.1 - e.2 ≤ 2 * (h : ℤ) + 1

/-- The relative positions of the strictly forward centres. -/
def extraction_cen (h : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter
      fun e => 0 < e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧
        0 < e.1 - e.2 ∧ e.1 - e.2 ≤ 2 * (h : ℤ) + 1

/-- The relative positions of the far boundary. -/
def extraction_far (h : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1) ×ˢ Finset.Icc (-(2 * h + 1 : ℤ)) (2 * h + 1)).filter
      fun e => 0 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧
        0 ≤ e.1 - e.2 ∧ e.1 - e.2 ≤ 2 * (h : ℤ) + 1 ∧
        2 * (h : ℤ) ≤ max (e.1 + e.2) (e.1 - e.2)

private lemma fwdSq_eq (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    fwdSq h σ c = (extraction_sq h).image (extraction_site σ c) := rfl

private lemma fwdCentres_eq (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    fwdCentres h σ c = (extraction_cen h).image (extraction_site σ c) := rfl

private lemma farBd_eq (h : ℕ) (σ : ℤ) (c : ℤ × ℤ) :
    farBd h σ c = (extraction_far h).image (extraction_site σ c) := rfl

private lemma mem_extraction_sq {h : ℕ} {e : ℤ × ℤ} : e ∈ extraction_sq h ↔
    0 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧ 0 ≤ e.1 - e.2 ∧
      e.1 - e.2 ≤ 2 * (h : ℤ) + 1 := by
  unfold extraction_sq
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun hh => hh.2
  · exact fun hh => ⟨by omega, hh⟩

private lemma mem_extraction_cen {h : ℕ} {e : ℤ × ℤ} : e ∈ extraction_cen h ↔
    0 < e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧ 0 < e.1 - e.2 ∧
      e.1 - e.2 ≤ 2 * (h : ℤ) + 1 := by
  unfold extraction_cen
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun hh => hh.2
  · exact fun hh => ⟨by omega, hh⟩

private lemma mem_extraction_far {h : ℕ} {e : ℤ × ℤ} : e ∈ extraction_far h ↔
    0 ≤ e.1 + e.2 ∧ e.1 + e.2 ≤ 2 * (h : ℤ) + 1 ∧ 0 ≤ e.1 - e.2 ∧
      e.1 - e.2 ≤ 2 * (h : ℤ) + 1 ∧ 2 * (h : ℤ) ≤ max (e.1 + e.2) (e.1 - e.2) := by
  unfold extraction_far
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun hh => hh.2
  · exact fun hh => ⟨by omega, hh⟩

private lemma extraction_site_injective {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (c : ℤ × ℤ) :
    Function.Injective (extraction_site σ c) := by
  intro e e' hee
  simp only [extraction_site, Prod.mk.injEq] at hee
  obtain ⟨h1, h2⟩ := hee
  rcases hσ with rfl | rfl <;> ext <;> omega

private lemma extraction_alt (g : ℕ → ℂ) (A : ℕ) :
    ∑ a ∈ Finset.range A, (-1 : ℂ) ^ a * (g a + g (a + 1)) = g 0 - (-1) ^ A * g A := by
  induction A with
  | zero => simp
  | succ A ih => rw [Finset.sum_range_succ, ih]; ring

private lemma extraction_alt2 (V : ℕ → ℕ → ℂ) (A B : ℕ) :
    ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
      (-1 : ℂ) ^ (a + b) * (V (a + 1) (b + 1) + V a b + V (a + 1) b + V a (b + 1)) =
    V 0 0 - (-1) ^ A * V A 0 - (-1) ^ B * V 0 B + (-1) ^ (A + B) * V A B := by
  rw [Finset.sum_comm]
  have h1 : ∀ b, ∑ a ∈ Finset.range A, (-1 : ℂ) ^ (a + b) *
      (V (a + 1) (b + 1) + V a b + V (a + 1) b + V a (b + 1)) =
      (-1) ^ b * ((V 0 b - (-1) ^ A * V A b) + (V 0 (b + 1) - (-1) ^ A * V A (b + 1))) := by
    intro b
    have e1 := extraction_alt (fun a => V a b) A
    have e2 := extraction_alt (fun a => V a (b + 1)) A
    calc _ = (-1 : ℂ) ^ b * ((∑ a ∈ Finset.range A, (-1) ^ a * (V a b + V (a + 1) b)) +
          (∑ a ∈ Finset.range A, (-1) ^ a * (V a (b + 1) + V (a + 1) (b + 1)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [pow_add]; ring
      _ = _ := by rw [e1, e2]
  rw [Finset.sum_congr rfl fun b _ => h1 b]
  have e3 := extraction_alt (fun b => V 0 b - (-1) ^ A * V A b) B
  rw [e3, pow_add]; ring

private lemma extraction_alt_bound (v d g : ℤ × ℤ → ℂ) (e0 : ℤ × ℤ) (A B : ℕ)
    (heq : ∀ a < A, ∀ b < B, NativeAt v d g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)) :
    ‖v e0‖ ≤ ‖v (e0.1 + A, e0.2 + A)‖ + ‖v (e0.1 + B, e0.2 - B)‖ +
      ‖v (e0.1 + A + B, e0.2 + A - B)‖ +
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
        (‖d (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖ *
          ‖v (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖ +
          ‖g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖) := by
  set V : ℕ → ℕ → ℂ := fun a b => v (e0.1 + a + b, e0.2 + a - b) with hV
  have hid := extraction_alt2 V A B
  have hterm : ∀ a < A, ∀ b < B, (-1 : ℂ) ^ (a + b) *
      (V (a + 1) (b + 1) + V a b + V (a + 1) b + V a (b + 1)) =
      (-1) ^ (a + b) * (d (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) *
          v (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) +
        g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)) := by
    intro a ha b hb
    have := heq a ha b hb
    unfold NativeAt at this
    rw [← this]
    simp only [hV]
    congr 1
    have e1 : (e0.1 + ((a + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ), e0.2 + ((a + 1 : ℕ) : ℤ) -
        ((b + 1 : ℕ) : ℤ)) = (e0.1 + 1 + (a : ℤ) + b + 1, e0.2 + (a : ℤ) - b) := by
      ext <;> simp <;> ring
    have e2 : (e0.1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) = (e0.1 + 1 + (a : ℤ) + b - 1,
        e0.2 + (a : ℤ) - b) := by
      refine Prod.ext ?_ rfl
      simp only; ring
    have e3 : (e0.1 + ((a + 1 : ℕ) : ℤ) + (b : ℤ), e0.2 + ((a + 1 : ℕ) : ℤ) - (b : ℤ)) =
        (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b + 1) := by
      ext <;> simp <;> ring
    have e4 : (e0.1 + (a : ℤ) + ((b + 1 : ℕ) : ℤ), e0.2 + (a : ℤ) - ((b + 1 : ℕ) : ℤ)) =
        (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b - 1) := by
      ext <;> simp <;> ring
    rw [e1, e2, e3, e4]
  have hsum : ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, (-1 : ℂ) ^ (a + b) *
      (d (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) *
          v (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) +
        g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)) =
      V 0 0 - (-1) ^ A * V A 0 - (-1) ^ B * V 0 B + (-1) ^ (A + B) * V A B := by
    rw [← hid]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    exact (hterm a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)).symm
  have hV0 : V 0 0 = v e0 := by simp [hV]
  have hVA0 : V A 0 = v (e0.1 + A, e0.2 + A) := by simp [hV]
  have hV0B : V 0 B = v (e0.1 + B, e0.2 - B) := by simp [hV]
  have hVAB : V A B = v (e0.1 + A + B, e0.2 + A - B) := rfl
  set X := ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, (-1 : ℂ) ^ (a + b) *
      (d (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) *
          v (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) +
        g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)) with hX
  have hv0 : v e0 = X + (-1) ^ A * V A 0 + (-1) ^ B * V 0 B - (-1) ^ (A + B) * V A B := by
    rw [← hV0]; linear_combination (-1 : ℂ) * hsum
  have hnorm : ∀ (k : ℕ) (z : ℂ), ‖(-1 : ℂ) ^ k * z‖ = ‖z‖ := by
    intro k z; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hXb : ‖X‖ ≤ ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
      (‖d (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖ *
          ‖v (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖ +
        ‖g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [hnorm]
    exact (norm_add_le _ _).trans (by rw [norm_mul])
  rw [hv0]
  calc ‖X + (-1) ^ A * V A 0 + (-1) ^ B * V 0 B - (-1) ^ (A + B) * V A B‖
      ≤ ‖X‖ + ‖(-1 : ℂ) ^ A * V A 0‖ + ‖(-1 : ℂ) ^ B * V 0 B‖ +
        ‖(-1 : ℂ) ^ (A + B) * V A B‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by
        rw [hnorm, hnorm, hnorm, hVA0, hV0B, hVAB]
        linarith

/-- The centres of a rectangle of `A × B` unit squares whose lowest vertex is `e₀`. -/
def extraction_rect (e0 : ℤ × ℤ) (A B : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range A ×ˢ Finset.range B).image fun ab : ℕ × ℕ =>
    (e0.1 + 1 + (ab.1 : ℤ) + ab.2, e0.2 + (ab.1 : ℤ) - ab.2)

private lemma sum_extraction_rect (e0 : ℤ × ℤ) (A B : ℕ) (φ : ℤ × ℤ → ℝ) :
    ∑ j ∈ extraction_rect e0 A B, φ j =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
        φ (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) := by
  unfold extraction_rect
  rw [Finset.sum_image, Finset.sum_product]
  intro x _ y _ hxy
  simp only [Prod.mk.injEq] at hxy
  ext <;> omega

private lemma mem_extraction_rect {e0 : ℤ × ℤ} {A B : ℕ} {j : ℤ × ℤ} :
    j ∈ extraction_rect e0 A B ↔ ∃ a < A, ∃ b < B,
      (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b) = j := by
  unfold extraction_rect
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

private lemma extraction_prod_telescope {ι : Type*} [LinearOrder ι] (Y : Finset ι)
    (x : ι → ℝ) :
    1 + ∑ j ∈ Y, x j * ∏ k ∈ Y.filter (j < ·), (1 + x k) = ∏ j ∈ Y, (1 + x j) := by
  induction Y using Finset.induction_on_min with
  | empty => simp
  | insert m Y hm ih =>
    have hmY : m ∉ Y := fun hh => lt_irrefl _ (hm m hh)
    rw [Finset.sum_insert hmY, Finset.prod_insert hmY]
    have h1 : (insert m Y).filter (m < ·) = Y := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hk | hk, hlt⟩
        · exact absurd hk (ne_of_gt hlt)
        · exact hk
      · intro hk; exact ⟨Or.inr hk, hm k hk⟩
    have h2 : ∀ j ∈ Y, (insert m Y).filter (j < ·) = Y.filter (j < ·) := by
      intro j hj
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hk | hk, hlt⟩
        · exact absurd (hk ▸ hlt) (not_lt.mpr (hm j hj).le)
        · exact ⟨hk, hlt⟩
      · rintro ⟨hk, hlt⟩; exact ⟨Or.inr hk, hlt⟩
    rw [h1, Finset.sum_congr rfl fun j hj => by rw [h2 j hj]]
    rw [← ih]
    ring

private lemma extraction_gronwall {ι : Type*} [LinearOrder ι] (X : Finset ι) (a x : ι → ℝ)
    (W : ℝ) (hW : 0 ≤ W) (hx : ∀ i, 0 ≤ x i)
    (hstep : ∀ i ∈ X, ∃ R ⊆ X.filter (i < ·), a i ≤ W + ∑ j ∈ R, x j * a j) :
    ∀ i ∈ X, a i ≤ W * ∏ j ∈ X.filter (i < ·), (1 + x j) := by
  suffices H : ∀ n : ℕ, ∀ i ∈ X, (X.filter (i < ·)).card = n →
      a i ≤ W * ∏ j ∈ X.filter (i < ·), (1 + x j) from fun i hi => H _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi hn
    obtain ⟨R, hR, hai⟩ := hstep i hi
    have hIH : ∀ j ∈ X.filter (i < ·), a j ≤ W * ∏ k ∈ X.filter (j < ·), (1 + x k) := by
      intro j hj
      have hjX := (Finset.mem_filter.mp hj).1
      have hij := (Finset.mem_filter.mp hj).2
      refine ih _ ?_ j hjX rfl
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, hj, by simp⟩
      · intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, hij.trans hk.2⟩
    have hprod : ∀ j, 0 ≤ ∏ k ∈ X.filter (j < ·), (1 + x k) := fun j =>
      Finset.prod_nonneg fun k _ => by linarith [hx k]
    have hY : ∀ j ∈ X.filter (i < ·),
        X.filter (j < ·) = (X.filter (i < ·)).filter (j < ·) := by
      intro j hj
      have hij := (Finset.mem_filter.mp hj).2
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hk, hjk⟩; exact ⟨⟨hk, hij.trans hjk⟩, hjk⟩
      · rintro ⟨⟨hk, _⟩, hjk⟩; exact ⟨hk, hjk⟩
    calc a i ≤ W + ∑ j ∈ R, x j * a j := hai
      _ ≤ W + ∑ j ∈ R, x j * (W * ∏ k ∈ X.filter (j < ·), (1 + x k)) := by
          exact add_le_add_right (Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hIH j (hR hj)) (hx j)) W
      _ ≤ W + ∑ j ∈ X.filter (i < ·), x j * (W * ∏ k ∈ X.filter (j < ·), (1 + x k)) := by
          refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hR fun j _ _ => ?_) W
          exact mul_nonneg (hx j) (mul_nonneg hW (hprod j))
      _ = W * (1 + ∑ j ∈ X.filter (i < ·), x j *
            ∏ k ∈ (X.filter (i < ·)).filter (j < ·), (1 + x k)) := by
          rw [mul_add, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hY j hj]; ring
      _ = W * ∏ j ∈ X.filter (i < ·), (1 + x j) := by
          rw [extraction_prod_telescope]

private lemma extraction_rect_first (h : ℕ) (v d g : ℤ × ℤ → ℂ) (Ub : ℝ)
    (hcen : ∀ e ∈ extraction_cen h, NativeAt v d g e)
    (hU : ∀ e ∈ extraction_far h, ‖v e‖ ≤ Ub) :
    ∀ e ∈ extraction_sq h, ‖v e‖ ≤ (3 * Ub + ∑ e ∈ extraction_cen h, ‖g e‖) *
      Real.exp (∑ e ∈ extraction_sq h, ‖d e‖) := by
  have hUb : 0 ≤ Ub := by
    have hmem : (2 * (h : ℤ), (0 : ℤ)) ∈ extraction_far h := by
      rw [mem_extraction_far]
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega, le_max_of_le_left (by omega)⟩
    exact (norm_nonneg _).trans (hU _ hmem)
  have hG : 0 ≤ ∑ e ∈ extraction_cen h, ‖g e‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set W : ℝ := 3 * Ub + ∑ e ∈ extraction_cen h, ‖g e‖ with hWdef
  have hW0 : 0 ≤ W := by rw [hWdef]; linarith
  set X : Finset (ℤ ×ₗ ℤ) := (extraction_sq h).map toLex.toEmbedding with hXdef
  have hXmem : ∀ i : ℤ ×ₗ ℤ, i ∈ X ↔ ofLex i ∈ extraction_sq h := by
    intro i; simp [hXdef]
  have hcenSq : ∀ e ∈ extraction_cen h, e ∈ extraction_sq h := by
    intro e he
    rw [mem_extraction_cen] at he
    rw [mem_extraction_sq]
    omega
  have key := extraction_gronwall X (fun i => ‖v (ofLex i)‖) (fun i => ‖d (ofLex i)‖) W hW0
    (fun _ => norm_nonneg _) ?_
  · intro e he
    have h1 := key (toLex e) (by rw [hXmem]; exact he)
    simp only [ofLex_toLex] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hW0)
    calc ∏ j ∈ X.filter (toLex e < ·), (1 + ‖d (ofLex j)‖)
        ≤ ∏ j ∈ X.filter (toLex e < ·), Real.exp ‖d (ofLex j)‖ :=
          Finset.prod_le_prod₀ (fun j _ => by positivity)
            (fun j _ => by linarith [Real.add_one_le_exp ‖d (ofLex j)‖])
      _ = Real.exp (∑ j ∈ X.filter (toLex e < ·), ‖d (ofLex j)‖) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (∑ j ∈ X, ‖d (ofLex j)‖) := by
          apply Real.exp_le_exp.mpr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => norm_nonneg _
      _ = Real.exp (∑ e ∈ extraction_sq h, ‖d e‖) := by
          rw [hXdef, Finset.sum_map]; rfl
  · intro i hi
    have hi' : ofLex i ∈ extraction_sq h := (hXmem i).mp hi
    set e0 : ℤ × ℤ := ofLex i with he0
    by_cases hfar : e0 ∈ extraction_far h
    · refine ⟨∅, Finset.empty_subset _, ?_⟩
      simp only [Finset.sum_empty, add_zero]
      calc ‖v e0‖ ≤ Ub := hU e0 hfar
        _ ≤ W := by rw [hWdef]; linarith
    · rw [mem_extraction_sq] at hi'
      rw [mem_extraction_far] at hfar
      obtain ⟨A, B, hA, hB⟩ : ∃ A B : ℕ, e0.1 + e0.2 + 2 * (A : ℤ) = 2 * h + (e0.1 + e0.2) % 2 ∧
          e0.1 - e0.2 + 2 * (B : ℤ) = 2 * h + (e0.1 + e0.2) % 2 :=
        ⟨((2 * h + (e0.1 + e0.2) % 2 - (e0.1 + e0.2)) / 2).toNat,
          ((2 * h + (e0.1 + e0.2) % 2 - (e0.1 - e0.2)) / 2).toNat, by omega, by omega⟩
      have hmax : ¬ 2 * (h : ℤ) ≤ max (e0.1 + e0.2) (e0.1 - e0.2) := fun hh => hfar
        ⟨hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2, hh⟩
      have hs0 : e0.1 + e0.2 ≤ 2 * (h : ℤ) - 1 := by
        by_contra hc; exact hmax (le_max_of_le_left (by omega))
      have ht0 : e0.1 - e0.2 ≤ 2 * (h : ℤ) - 1 := by
        by_contra hc; exact hmax (le_max_of_le_right (by omega))
      have hrect : extraction_rect e0 A B ⊆ extraction_cen h := by
        intro j hj
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_extraction_rect.mp hj
        rw [mem_extraction_cen]
        simp only
        omega
      have hcorner : ∀ p : ℤ × ℤ, (0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2 * (h : ℤ) + 1 ∧ 0 ≤ p.1 - p.2 ∧
          p.1 - p.2 ≤ 2 * (h : ℤ) + 1 ∧ 2 * (h : ℤ) ≤ max (p.1 + p.2) (p.1 - p.2)) →
          ‖v p‖ ≤ Ub := fun p hp => hU p (mem_extraction_far.mpr hp)
      have h1 := hcorner (e0.1 + A, e0.2 + A)
        ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
          le_max_of_le_left (by simp only; omega)⟩
      have h2 := hcorner (e0.1 + B, e0.2 - B)
        ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
          le_max_of_le_right (by simp only; omega)⟩
      have h3 := hcorner (e0.1 + A + B, e0.2 + A - B)
        ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
          le_max_of_le_left (by simp only; omega)⟩
      have hb := extraction_alt_bound v d g e0 A B (fun a ha b hb => hcen _ (by
        rw [mem_extraction_cen]; simp only; omega))
      refine ⟨(extraction_rect e0 A B).map toLex.toEmbedding, ?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_map_equiv, Finset.mem_filter] at hj ⊢
        have hjc := hrect hj
        refine ⟨(hXmem j).mpr (hcenSq _ hjc), ?_⟩
        obtain ⟨a, ha, b, hb, hj'⟩ := mem_extraction_rect.mp hj
        have hj1 : (ofLex j).1 = e0.1 + 1 + a + b := by
          have := congrArg Prod.fst hj'
          simpa using this.symm
        rw [Prod.Lex.lt_iff, hj1]
        left
        simp only [he0]
        omega
      · rw [Finset.sum_map]
        simp only [Equiv.coe_toEmbedding, ofLex_toLex]
        rw [sum_extraction_rect e0 A B (fun j => ‖d j‖ * ‖v j‖)]
        have hgsum : ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B,
            ‖g (e0.1 + 1 + (a : ℤ) + b, e0.2 + (a : ℤ) - b)‖ ≤ ∑ e ∈ extraction_cen h, ‖g e‖ := by
          rw [← sum_extraction_rect e0 A B (fun j => ‖g j‖)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hrect fun _ _ _ => norm_nonneg _
        simp only [Finset.sum_add_distrib] at hb
        rw [hWdef]
        linarith

private lemma extraction_rect_second (h : ℕ) (v d g : ℤ × ℤ → ℂ) (Lb : ℝ)
    (hcen : ∀ e ∈ extraction_cen h, NativeAt v d g e)
    (hL : ∀ e ∈ extraction_sq h, ‖v e‖ ≤ Lb) (q : ℕ) (hqh : q ≤ h) :
    ‖v (0, 0)‖ ≤ ‖v ((q : ℤ), (q : ℤ))‖ + ‖v ((q : ℤ), -(q : ℤ))‖ + ‖v (2 * (q : ℤ), 0)‖ +
      (∑ e ∈ extraction_sq h, ‖d e‖) * Lb + ∑ e ∈ extraction_cen h, ‖g e‖ := by
  have hcenSq : ∀ e ∈ extraction_cen h, e ∈ extraction_sq h := by
    intro e he
    rw [mem_extraction_cen] at he
    rw [mem_extraction_sq]
    omega
  have hLb : 0 ≤ Lb := by
    refine (norm_nonneg _).trans (hL (0, 0) ?_)
    rw [mem_extraction_sq]; dsimp only; omega
  have hrect : extraction_rect (0, 0) q q ⊆ extraction_cen h := by
    intro j hj
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_extraction_rect.mp hj
    rw [mem_extraction_cen]
    dsimp only
    omega
  have hb := extraction_alt_bound v d g (0, 0) q q (fun a ha b hb => hcen _ (by
    rw [mem_extraction_cen]; dsimp only; omega))
  have e1 : ((q : ℤ) + (q : ℤ), (q : ℤ) + -(q : ℤ)) = (2 * (q : ℤ), 0) := by
    ext <;> simp; ring
  have s1 := sum_extraction_rect (0, 0) q q (fun j => ‖d j‖ * ‖v j‖)
  have s2 := sum_extraction_rect (0, 0) q q (fun j => ‖g j‖)
  simp only [zero_add, sub_eq_add_neg] at hb s1 s2
  rw [e1] at hb
  simp only [Finset.sum_add_distrib] at hb
  rw [← s1, ← s2] at hb
  have h1 : ∑ j ∈ extraction_rect (0, 0) q q, ‖d j‖ * ‖v j‖ ≤
      (∑ e ∈ extraction_sq h, ‖d e‖) * Lb := by
    calc ∑ j ∈ extraction_rect (0, 0) q q, ‖d j‖ * ‖v j‖
        ≤ ∑ j ∈ extraction_rect (0, 0) q q, ‖d j‖ * Lb :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hL j (hcenSq j (hrect hj))) (norm_nonneg _)
      _ = (∑ j ∈ extraction_rect (0, 0) q q, ‖d j‖) * Lb := by rw [Finset.sum_mul]
      _ ≤ (∑ e ∈ extraction_sq h, ‖d e‖) * Lb := by
          refine mul_le_mul_of_nonneg_right ?_ hLb
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => hcenSq j (hrect hj))
            fun _ _ _ => norm_nonneg _
  have h2 : ∑ j ∈ extraction_rect (0, 0) q q, ‖g j‖ ≤ ∑ e ∈ extraction_cen h, ‖g e‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hrect fun _ _ _ => norm_nonneg _
  linarith

private lemma extraction_nativeAt_site {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (u dd f : ℤ × ℤ → ℂ)
    (c e : ℤ × ℤ) (hz : NativeAt u dd f (extraction_site σ c e)) :
    NativeAt (fun e => u (extraction_site σ c e)) (fun e => dd (extraction_site σ c e))
      (fun e => f (extraction_site σ c e)) e := by
  unfold NativeAt at hz ⊢
  simp only [extraction_site] at hz ⊢
  rcases hσ with rfl | rfl
  · ring_nf at hz ⊢
    exact hz
  · ring_nf at hz ⊢
    linear_combination hz

/-- (18.10): `L ≤ (3U + F_b)e^{D'_b}` and
`b₀ ≤ |u(q,0)| + |u(0,q)| + |u(q,q)| + D'_bL + F_b` for `1 ≤ q ≤ h`. -/
theorem rectangle (h : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (c : ℤ × ℤ) (u dd f : ℤ × ℤ → ℂ)
    (heq : ∀ z ∈ fwdCentres h σ c, NativeAt u dd f z) (Ub Lb : ℝ)
    (hU : ∀ z ∈ farBd h σ c, ‖u z‖ ≤ Ub) (hL : ∀ z ∈ fwdSq h σ c, ‖u z‖ ≤ Lb) :
    (∀ z ∈ fwdSq h σ c, ‖u z‖ ≤ (3 * Ub + ∑ z ∈ fwdCentres h σ c, ‖f z‖) *
      Real.exp (∑ z ∈ fwdSq h σ c, ‖dd z‖)) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ h → ‖u c‖ ≤
      ‖u (c.1 + σ * (rayPoint .first q).1, c.2 + (rayPoint .first q).2)‖ +
      ‖u (c.1 + σ * (rayPoint .second q).1, c.2 + (rayPoint .second q).2)‖ +
      ‖u (c.1 + σ * (rayPoint .diag q).1, c.2 + (rayPoint .diag q).2)‖ +
      (∑ z ∈ fwdSq h σ c, ‖dd z‖) * Lb + ∑ z ∈ fwdCentres h σ c, ‖f z‖ := by
  have hinj := extraction_site_injective hσ c
  have hcen : ∀ e ∈ extraction_cen h, NativeAt (fun e => u (extraction_site σ c e))
      (fun e => dd (extraction_site σ c e)) (fun e => f (extraction_site σ c e)) e := by
    intro e he
    refine extraction_nativeAt_site hσ u dd f c e (heq _ ?_)
    rw [fwdCentres_eq]
    exact Finset.mem_image_of_mem _ he
  have hsq : ∑ z ∈ fwdSq h σ c, ‖dd z‖ = ∑ e ∈ extraction_sq h, ‖dd (extraction_site σ c e)‖ := by
    rw [fwdSq_eq, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  have hce : ∑ z ∈ fwdCentres h σ c, ‖f z‖ =
      ∑ e ∈ extraction_cen h, ‖f (extraction_site σ c e)‖ := by
    rw [fwdCentres_eq, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [fwdSq_eq] at hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    rw [hsq, hce]
    exact extraction_rect_first h _ _ _ Ub hcen
      (fun e he => hU _ (by rw [farBd_eq]; exact Finset.mem_image_of_mem _ he)) e he
  · intro q _ hqh
    have := extraction_rect_second h (fun e => u (extraction_site σ c e))
      (fun e => dd (extraction_site σ c e)) (fun e => f (extraction_site σ c e)) Lb hcen
      (fun e he => hL _ (by rw [fwdSq_eq]; exact Finset.mem_image_of_mem _ he)) q hqh
    rw [hsq, hce]
    simpa [extraction_site, rayPoint] using this

private lemma extraction_interval (H q : ℕ) (hH : 2 ≤ H) (hq : H ≤ q) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 q) (hcard : q ≤ 6 * S.card) :
    ∃ lo hi : ℕ, 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ q ∧ H ≤ 3 * (hi - lo + 1) ∧ hi - lo + 1 ≤ H ∧
      hi - lo + 1 ≤ 6 * (S.filter (fun x => lo ≤ x ∧ x ≤ hi)).card := by
  obtain ⟨k, hk⟩ : ∃ k, k = (q + H - 1) / H := ⟨_, rfl⟩
  have hHpos : 0 < H := by omega
  have hdm := Nat.div_add_mod (q + H - 1) H
  have hmod := Nat.mod_lt (q + H - 1) hHpos
  rw [← hk] at hdm
  have hkH : q ≤ H * k := by omega
  have hk3 : H * k ≤ q + H - 1 := by omega
  have hk1 : 1 ≤ k := by
    by_contra hc
    have : k = 0 := by omega
    subst this
    omega
  have hkpos : 0 < k := hk1
  set a : ℕ → ℕ := fun i => i * q / k with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have hak : a k = q := by
    change k * q / k = q
    exact Nat.mul_div_cancel_left q hkpos
  have ha_mono : Monotone a := fun i j hij => Nat.div_le_div_right (Nat.mul_le_mul_right q hij)
  have hup : ∀ i, a (i + 1) ≤ a i + H := by
    intro i
    have : (i + 1) * q ≤ i * q + k * H := by nlinarith
    calc a (i + 1) = (i + 1) * q / k := rfl
      _ ≤ (i * q + k * H) / k := Nat.div_le_div_right this
      _ = i * q / k + H := Nat.add_mul_div_left _ _ hkpos
  have hqk : H ≤ 3 * (q / k) := by
    have hm1 := Nat.mul_div_le q k
    have hm2 := Nat.lt_mul_div_succ q hkpos
    obtain ⟨m, hm⟩ : ∃ m, m = q / k := ⟨_, rfl⟩
    rw [← hm] at hm1 hm2 ⊢
    by_cases hk2 : k = 1
    · subst hk2
      have : q / 1 = q := Nat.div_one q
      omega
    · by_contra hcon
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hH3 : 3 * m + 1 ≤ H := by omega
      have h1 : (3 * m + 1) * (k' + 1) ≤ H * (k' + 1) := Nat.mul_le_mul_right _ hH3
      have e1 : H * (k' + 2) = H * (k' + 1) + H := by ring
      have hA : H * (k' + 1) + 1 ≤ q := by omega
      nlinarith [Nat.zero_le (m * k')]
  have hlow : ∀ i, q / k ≤ a (i + 1) - a i := by
    intro i
    have : a i + q / k ≤ a (i + 1) := by
      refine (Nat.le_div_iff_mul_le hkpos).mpr ?_
      have h1 := Nat.div_mul_le_self (i * q) k
      have h2 := Nat.div_mul_le_self q k
      calc (i * q / k + q / k) * k = i * q / k * k + q / k * k := add_mul _ _ _
        _ ≤ i * q + q := Nat.add_le_add h1 h2
        _ = (i + 1) * q := by ring
    omega
  set g : ℕ → ℕ := fun x => (S.filter (· ≤ x)).card with hg
  have hg_mono : Monotone g := fun x y hxy => Finset.card_le_card (fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩)
  have hc : ∀ x y, x ≤ y → (S.filter (fun z => x + 1 ≤ z ∧ z ≤ y)).card + g x = g y := by
    intro x y hxy
    simp only [hg]
    rw [add_comm, ← Finset.card_union_of_disjoint]
    · congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hz, h1⟩ | ⟨hz, h1, h2⟩)
        · exact ⟨hz, h1.trans hxy⟩
        · exact ⟨hz, h2⟩
      · rintro ⟨hz, h1⟩
        by_cases hzx : z ≤ x
        · exact Or.inl ⟨hz, hzx⟩
        · exact Or.inr ⟨hz, by omega, h1⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter] at hz1 hz2
      omega
  have hgq : g q = S.card := by
    simp only [hg]
    congr 1
    exact Finset.filter_true_of_mem fun z hz => (Finset.mem_Icc.mp (hS hz)).2
  have hg0 : g 0 = 0 := by
    simp only [hg]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz
    have := (Finset.mem_Icc.mp (hS hz)).1
    omega
  have hsumc : ∑ i ∈ Finset.range k, (S.filter (fun z => a i + 1 ≤ z ∧ z ≤ a (i + 1))).card =
      S.card := by
    have := Finset.sum_range_tsub (hg_mono.comp ha_mono) k
    simp only [Function.comp] at this
    rw [hak, ha0, hgq, hg0] at this
    rw [← Nat.sub_zero S.card, ← this]
    exact Finset.sum_congr rfl fun i _ => by
      have := hc (a i) (a (i + 1)) (ha_mono (Nat.le_succ i))
      omega
  have hsuml : ∑ i ∈ Finset.range k, (a (i + 1) - a i) = q := by
    have := Finset.sum_range_tsub ha_mono k
    rw [hak, ha0] at this
    omega
  obtain ⟨i, hi, hi6⟩ : ∃ i ∈ Finset.range k,
      a (i + 1) - a i ≤ 6 * (S.filter (fun z => a i + 1 ≤ z ∧ z ≤ a (i + 1))).card := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ i ∈ Finset.range k, 6 * (S.filter (fun z => a i + 1 ≤ z ∧ z ≤ a (i + 1))).card <
        ∑ i ∈ Finset.range k, (a (i + 1) - a i) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hkpos⟩ hcon
    rw [← Finset.mul_sum, hsumc, hsuml] at hlt
    omega
  have hik := Finset.mem_range.mp hi
  have hlen3 : H ≤ 3 * (a (i + 1) - a i) := by
    have := hlow i
    omega
  have hlen1 : 1 ≤ a (i + 1) - a i := by omega
  have hupi := hup i
  have hik' : a (i + 1) ≤ q := by
    calc a (i + 1) ≤ a k := ha_mono hik
      _ = q := hak
  refine ⟨a i + 1, a (i + 1), ?_, ?_, hik', ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega

private lemma extraction_far_forward {h : ℕ} {e : ℤ × ℤ} (he : e ∈ extraction_far h) :
    ForwardStep h e := by
  rw [mem_extraction_far] at he
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  unfold ForwardStep
  rcases le_total (e.1 + e.2) (e.1 - e.2) with hle | hle
  · rw [max_eq_right hle] at h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    omega
  · rw [max_eq_left hle] at h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    omega

private lemma extraction_ray_forward (h : ℕ) (r : RayType) (q : ℕ) (h1 : h ≤ 2 * q)
    (h2 : q ≤ h) : ForwardStep h (rayPoint r (q : ℤ)) := by
  unfold ForwardStep
  cases r <;> simp only [rayPoint] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma extraction_pigeon {ι : Type*} (I : Finset ι) (P : RayType → ι → Prop)
    [∀ r i, Decidable (P r i)] (hP : ∀ i ∈ I, ∃ r, P r i) :
    ∃ r, I.card ≤ 3 * (I.filter (P r)).card := by
  classical
  have hsub : I ⊆ (I.filter (P .first) ∪ I.filter (P .second)) ∪ I.filter (P .diag) := by
    intro i hi
    obtain ⟨r, hr⟩ := hP i hi
    simp only [Finset.mem_union, Finset.mem_filter]
    cases r <;> tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (I.filter (P .first) ∪ I.filter (P .second)) (I.filter (P .diag))
  have h3 := Finset.card_union_le (I.filter (P .first)) (I.filter (P .second))
  by_cases ha : I.card ≤ 3 * (I.filter (P .first)).card
  · exact ⟨_, ha⟩
  by_cases hb : I.card ≤ 3 * (I.filter (P .second)).card
  · exact ⟨_, hb⟩
  exact ⟨.diag, by omega⟩

private lemma extraction_step (h : ℕ) (hh : 1 ≤ h) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (u dd f : ℤ × ℤ → ℂ) (p : ℤ × ℤ)
    (heq : ∀ z ∈ fwdCentres h σ p, NativeAt u dd f z) (hb : 0 < ‖u p‖)
    (hF : 16 * ∑ z ∈ fwdCentres h σ p, ‖f z‖ ≤
      ‖u p‖ * Real.exp (-(∑ z ∈ fwdSq h σ p, ‖dd z‖))) :
    ∃ e : ℤ × ℤ, ForwardStep h e ∧
      (1 / 256 < ∑ z ∈ fwdSq h σ p, ‖dd z‖ →
        ‖u p‖ * Real.exp (-(∑ z ∈ fwdSq h σ p, ‖dd z‖)) / 4 ≤ ‖u (extraction_site σ p e)‖) ∧
      (∑ z ∈ fwdSq h σ p, ‖dd z‖ ≤ 1 / 256 →
        (∃ e' ∈ extraction_far h, 8 * ‖u p‖ < ‖u (extraction_site σ p e')‖) →
        8 * ‖u p‖ < ‖u (extraction_site σ p e)‖) ∧
      (∑ z ∈ fwdSq h σ p, ‖dd z‖ ≤ 1 / 256 →
        (∀ e' ∈ extraction_far h, ‖u (extraction_site σ p e')‖ ≤ 8 * ‖u p‖) →
        ∃ (r : RayType) (q : ℕ), e = rayPoint r (q : ℤ) ∧ h ≤ 2 * q ∧ q ≤ h ∧
          ‖u p‖ / 4 ≤ ‖u (extraction_site σ p e)‖ ∧
          q ≤ 6 * ((Finset.Icc 1 q).filter fun q' : ℕ =>
            ‖u p‖ / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q' : ℤ)))‖).card) := by
  classical
  set D : ℝ := ∑ z ∈ fwdSq h σ p, ‖dd z‖ with hD
  set F : ℝ := ∑ z ∈ fwdCentres h σ p, ‖f z‖ with hFdef
  set b : ℝ := ‖u p‖ with hbdef
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hfar0 : (2 * (h : ℤ), (0 : ℤ)) ∈ extraction_far h := by
    rw [mem_extraction_far]
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, le_max_of_le_left (by omega)⟩
  have hsq0 : ((0 : ℤ), (0 : ℤ)) ∈ extraction_sq h := by
    rw [mem_extraction_sq]; dsimp only; omega
  obtain ⟨eF, heF, hmaxF⟩ := Finset.exists_max_image (extraction_far h)
    (fun e => ‖u (extraction_site σ p e)‖) ⟨_, hfar0⟩
  obtain ⟨eL, heL, hmaxL⟩ := Finset.exists_max_image (extraction_sq h)
    (fun e => ‖u (extraction_site σ p e)‖) ⟨_, hsq0⟩
  set Ub : ℝ := ‖u (extraction_site σ p eF)‖ with hUb
  set Lb : ℝ := ‖u (extraction_site σ p eL)‖ with hLb
  have hU : ∀ z ∈ farBd h σ p, ‖u z‖ ≤ Ub := by
    intro z hz
    rw [farBd_eq] at hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    exact hmaxF e he
  have hL : ∀ z ∈ fwdSq h σ p, ‖u z‖ ≤ Lb := by
    intro z hz
    rw [fwdSq_eq] at hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    exact hmaxL e he
  obtain ⟨R1, R2⟩ := rectangle h σ hσ p u dd f heq Ub Lb hU hL
  have hp0 : extraction_site σ p (0, 0) = p := by simp [extraction_site]
  have hpmem : p ∈ fwdSq h σ p := by
    rw [fwdSq_eq]
    exact Finset.mem_image.mpr ⟨_, hsq0, hp0⟩
  have hLmem : extraction_site σ p eL ∈ fwdSq h σ p := by
    rw [fwdSq_eq]; exact Finset.mem_image_of_mem _ heL
  have hb1 : b ≤ (3 * Ub + F) * Real.exp D := R1 p hpmem
  have hLb1 : Lb ≤ (3 * Ub + F) * Real.exp D := R1 _ hLmem
  have hexp : Real.exp D * Real.exp (-D) = 1 := by rw [← Real.exp_add]; simp
  have hexppos : 0 < Real.exp (-D) := Real.exp_pos _
  have hbU : b * Real.exp (-D) ≤ 3 * Ub + F := by
    calc b * Real.exp (-D) ≤ ((3 * Ub + F) * Real.exp D) * Real.exp (-D) :=
          mul_le_mul_of_nonneg_right hb1 hexppos.le
      _ = 3 * Ub + F := by rw [mul_assoc, hexp, mul_one]
  have hexp1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hforw : ForwardStep h eF := extraction_far_forward heF
  by_cases hA : 1 / 256 < D
  · refine ⟨eF, hforw, fun _ => ?_, fun hD' => absurd hD' (not_le.mpr hA),
      fun hD' => absurd hD' (not_le.mpr hA)⟩
    have hbe : 0 ≤ b * Real.exp (-D) := by positivity
    change b * Real.exp (-D) / 4 ≤ Ub
    linarith
  by_cases hB : ∃ e' ∈ extraction_far h, 8 * b < ‖u (extraction_site σ p e')‖
  · obtain ⟨e', he', hlt⟩ := hB
    refine ⟨eF, hforw, fun hD' => absurd hD' hA, fun _ _ => ?_, fun _ hC => ?_⟩
    · exact lt_of_lt_of_le hlt (hmaxF e' he')
    · exact absurd (hC e' he') (not_le.mpr hlt)
  -- the remaining case
  have hD1 : D ≤ 1 / 256 := not_lt.mp hA
  have hB' : ∀ e' ∈ extraction_far h, ‖u (extraction_site σ p e')‖ ≤ 8 * b := by
    intro e' he'
    by_contra hcon
    exact hB ⟨e', he', not_le.mp hcon⟩
  have hUb8 : Ub ≤ 8 * b := hB' eF heF
  have hF16 : F ≤ b / 16 := by
    have : b * Real.exp (-D) ≤ b := by nlinarith
    linarith
  have hexpD : Real.exp D ≤ 256 / 255 := by
    have h1 : 255 / 256 ≤ Real.exp (-D) := by linarith [Real.add_one_le_exp (-D)]
    have h2 : Real.exp D * (255 / 256) ≤ 1 := by
      calc Real.exp D * (255 / 256) ≤ Real.exp D * Real.exp (-D) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := hexp
    linarith
  have hLb26 : Lb ≤ 26 * b := by
    have h1 : (3 * Ub + F) ≤ 24 * b + b / 16 := by linarith
    have h2 : 0 ≤ 3 * Ub + F := by
      have : 0 ≤ Ub := (norm_nonneg _)
      linarith
    calc Lb ≤ (3 * Ub + F) * Real.exp D := hLb1
      _ ≤ (24 * b + b / 16) * (256 / 255) :=
          mul_le_mul h1 hexpD (Real.exp_pos _).le (by linarith)
      _ ≤ 26 * b := by linarith
  have hLb0 : 0 ≤ Lb := norm_nonneg _
  have hDL : D * Lb ≤ 26 * b / 256 := by
    have : D * Lb ≤ (1 / 256) * Lb := mul_le_mul_of_nonneg_right hD1 hLb0
    linarith
  -- a large ray value at every index
  have hray : ∀ q : ℕ, 1 ≤ q → q ≤ h → ∃ r : RayType,
      b / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q : ℤ)))‖ := by
    intro q hq1 hqh
    have h2 := R2 q hq1 hqh
    by_contra hcon
    push Not at hcon
    have c1 := hcon .first
    have c2 := hcon .second
    have c3 := hcon .diag
    simp only [extraction_site] at c1 c2 c3
    linarith
  set I : Finset ℕ := Finset.Icc ((h + 1) / 2) h with hI
  obtain ⟨r, hr⟩ := extraction_pigeon I
    (fun r q => b / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q : ℤ)))‖)
    (fun q hq => hray q (by simp only [hI, Finset.mem_Icc] at hq; omega)
      (by simp only [hI, Finset.mem_Icc] at hq; omega))
  set L := I.filter (fun q : ℕ => b / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q : ℤ)))‖)
    with hL'
  have hIcard : h + 1 ≤ 2 * I.card := by simp only [hI, Nat.card_Icc]; omega
  have hLne : L.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hqL : L.max' hLne ∈ L := Finset.max'_mem _ _
  have hLle : ∀ x ∈ L, x ≤ L.max' hLne := fun x hx => Finset.le_max' _ _ hx
  obtain ⟨q, hq⟩ : ∃ q, q = L.max' hLne := ⟨_, rfl⟩
  rw [← hq] at hqL hLle
  have hqI : q ∈ I := (Finset.mem_filter.mp hqL).1
  have hq1 : (h + 1) / 2 ≤ q ∧ q ≤ h := Finset.mem_Icc.mp hqI
  have hlarge : b / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q : ℤ)))‖ :=
    (Finset.mem_filter.mp hqL).2
  have hsub : L ⊆ (Finset.Icc 1 q).filter fun q' : ℕ =>
      b / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q' : ℤ)))‖ := by
    intro x hx
    have hxI := (Finset.mem_filter.mp hx).1
    have hxl := (Finset.mem_filter.mp hx).2
    have hx1 : (h + 1) / 2 ≤ x ∧ x ≤ h := Finset.mem_Icc.mp hxI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hLle x hx⟩, hxl⟩
  have hcard6 : q ≤ 6 * ((Finset.Icc 1 q).filter fun q' : ℕ =>
      b / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q' : ℤ)))‖).card := by
    have := Finset.card_le_card hsub
    omega
  exact ⟨rayPoint r (q : ℤ), extraction_ray_forward h r q (by omega) hq1.2,
    fun hD' => absurd hD' hA, fun _ hB'' => absurd hB'' hB,
    fun _ _ => ⟨r, q, rfl, by omega, hq1.2, hlarge, hcard6⟩⟩

private lemma extraction_range'_countP (a k : ℕ) (φ : ℕ → Bool) :
    (List.range' a k).countP φ = ((Finset.Ico a (a + k)).filter fun i => φ i = true).card := by
  rw [Nat.Ico_eq_range', Nat.add_sub_cancel_left, List.countP_eq_length_filter]
  simp [Finset.filter, Multiset.filter, Finset.card, Multiset.card]

private lemma extraction_site_listSites (root : ℤ × ℤ) (σ : ℤ) {n : ℕ} (step : Fin n → ℤ × ℤ)
    (ray : RayType) (j : Fin n) (q : ℕ) :
    extraction_site σ (chainPt root σ step j) (rayPoint ray (q : ℤ)) =
      (root.1 + σ * ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray (q : ℤ)).1,
        root.2 + ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray (q : ℤ)).2) := by
  simp only [extraction_site, chainPt, Prod.fst_add, Prod.snd_add]
  ext <;> simp only <;> ring

private lemma extraction_listSites_eq (root : ℤ × ℤ) (σ : ℤ) {n : ℕ} (step : Fin n → ℤ × ℤ)
    (ray : RayType) (sel : Finset (Fin n)) (lo hi : Fin n → ℕ) :
    listSites root σ step ray sel lo hi = (sel.sort (· ≤ ·)).flatMap fun j =>
      (List.range' (lo j) (hi j - lo j + 1)).map fun q : ℕ =>
        (root.1 + σ * ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q).1,
          root.2 + ((∑ i : Fin n, if i < j then step i else 0) + rayPoint ray q).2) := by
  unfold listSites
  congr 1
  funext j
  generalize List.range' (lo j) (hi j - lo j + 1) = l
  change List.map _ (List.flatMap (fun a : ℕ => [(a : ℤ)]) l) = _
  rw [List.map_flatMap, List.map_eq_flatMap (l := l)]
  rfl

private lemma extraction_listSites_length (root : ℤ × ℤ) (σ : ℤ) {n : ℕ}
    (step : Fin n → ℤ × ℤ) (ray : RayType) (sel : Finset (Fin n)) (lo hi : Fin n → ℕ) :
    (listSites root σ step ray sel lo hi).length = ∑ j ∈ sel, (hi j - lo j + 1) := by
  simp only [extraction_listSites_eq, List.length_flatMap, List.length_map, List.length_range']
  rw [← List.sum_toFinset _ (Finset.sort_nodup sel (· ≤ ·)), Finset.sort_toFinset]

private lemma extraction_listSites_countP (root : ℤ × ℤ) (σ : ℤ) {n : ℕ}
    (step : Fin n → ℤ × ℤ) (ray : RayType) (sel : Finset (Fin n)) (lo hi : Fin n → ℕ)
    (hlohi : ∀ j ∈ sel, lo j ≤ hi j) (P : ℤ × ℤ → Bool) :
    (listSites root σ step ray sel lo hi).countP P =
      ∑ j ∈ sel, ((Finset.Icc (lo j) (hi j)).filter fun q : ℕ =>
        P (extraction_site σ (chainPt root σ step j) (rayPoint ray (q : ℤ))) = true).card := by
  rw [extraction_listSites_eq, List.countP_flatMap]
  rw [← List.sum_toFinset _ (Finset.sort_nodup sel (· ≤ ·)), Finset.sort_toFinset]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.comp, List.countP_map]
  rw [extraction_range'_countP]
  have : lo j + (hi j - lo j + 1) = hi j + 1 := by have := hlohi j hj; omega
  rw [this]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Function.comp,
    extraction_site_listSites]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

private lemma extraction_mem_nbhd {F : Finset (ℤ × ℤ)} {root z : ℤ × ℤ} (hroot : root ∈ F) {r : ℤ}
    (h1 : |z.1 - root.1| ≤ r) (h2 : |z.2 - root.2| ≤ r) : z ∈ nbhd F r := by
  unfold nbhd
  rw [Finset.mem_biUnion]
  refine ⟨root, hroot, ?_⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  rw [abs_le] at h1 h2
  omega

private lemma extraction_forward_default (h : ℕ) : ForwardStep h ((h : ℤ), 0) := by
  unfold ForwardStep
  dsimp only
  omega

private lemma extraction_site_bound {h : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x y : ℤ × ℤ} {e : ℤ × ℤ}
    (he : ForwardStep h e) (hx : y = extraction_site σ x e) :
    |y.1 - x.1| ≤ 2 * (h : ℤ) + 1 ∧ |y.2 - x.2| ≤ h := by
  unfold ForwardStep at he
  subst hx
  simp only [extraction_site]
  rw [abs_le, abs_le]
  rcases hσ with rfl | rfl <;> omega

private lemma extraction_site_bound' {h : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x y : ℤ × ℤ}
    {e : ℤ × ℤ} (he : e ∈ extraction_sq h) (hx : y = extraction_site σ x e) :
    |y.1 - x.1| ≤ 2 * (h : ℤ) + 1 ∧ |y.2 - x.2| ≤ h := by
  rw [mem_extraction_sq] at he
  subst hx
  simp only [extraction_site]
  rw [abs_le, abs_le]
  rcases hσ with rfl | rfl <;> omega

open scoped Classical in
/-- The extraction of §18.5: with the native equation on the `10nh`-neighbourhood
of `F`, `max_F |u| = 1`, `‖P_Au‖ ≤ Z⁷`, forcing `F_b ≤ e^{−4τT}` and `Σ_b D'_b ≤ 10^{−5}n`
on all partial chains, a list of Definition 11 from a maximizer with at least a
sixth of its sites at `|u| ≥ e^{−εT}`. -/
theorem extraction (n h H : ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (τ ε T Z : ℝ)
    (F : Finset (ℤ × ℤ)) (u dd f : ℤ × ℤ → ℂ) (hε : ε = τ / 200) (hτT : 2250 < τ * T)
    (hn : (n : ℝ) ≤ ε * T / 10) (hn' : τ * T / 2000 - 1 ≤ n) (hH : 2 ≤ H) (hh : 2 * H ≤ h)
    (hZ : 1 ≤ Z) (hlogZ : Real.log Z ≤ τ * T / 10 ^ 5)
    (heq : ∀ z ∈ nbhd F (10 * n * h), NativeAt u dd f z)
    (hmax : (∃ x ∈ F, ‖u x‖ = 1) ∧ ∀ x ∈ F, ‖u x‖ ≤ 1)
    (hL2 : ∑ z ∈ nbhd F (10 * n * h), ‖u z‖ ^ 2 ≤ Z ^ 14)
    (hforce : ∀ root ∈ F, ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) →
      ∀ b, ∑ z ∈ fwdCentres h σ (chainPt root σ step b), ‖f z‖ ≤ Real.exp (-(4 * τ * T)))
    (hdiag : ∀ root ∈ F, ∀ m ≤ n, ∀ step : Fin m → ℤ × ℤ, (∀ i, ForwardStep h (step i)) →
      ∑ b, ∑ z ∈ fwdSq h σ (chainPt root σ step b), ‖dd z‖ ≤ (n : ℝ) / 10 ^ 5) :
    ∃ root ∈ F, ‖u root‖ = 1 ∧ ∃ D : List (ℤ × ℤ), IsListFrom root n h H D ∧
      D.length ≤ 6 * D.countP (fun z => decide (Real.exp (-(ε * T)) ≤ ‖u z‖)) := by
  have hh4 : 4 ≤ h := by omega
  have hxn : (n : ℝ) ≤ τ * T / 2000 := by
    rw [hε] at hn; linarith
  have hn1 : 1 ≤ n := by
    by_contra hc
    have : n = 0 := by omega
    subst this
    simp at hn'
    linarith
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨root, hrootF, hroot1⟩ := hmax.1
  -- numerical facts
  have hexp1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have hexp1' : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : 4 ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp4 : 16 ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexpm2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp2
  -- the data of the chain
  obtain ⟨Dp, hDp⟩ : ∃ Dp : ℤ × ℤ → ℝ, ∀ p, Dp p = ∑ z ∈ fwdSq h σ p, ‖dd z‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Fp, hFp⟩ : ∃ Fp : ℤ × ℤ → ℝ, ∀ p, Fp p = ∑ z ∈ fwdCentres h σ p, ‖f z‖ :=
    ⟨_, fun _ => rfl⟩
  have hD0 : ∀ p, 0 ≤ Dp p := fun p => by
    rw [hDp]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hstep : ∀ p : ℤ × ℤ, ∃ (e : ℤ × ℤ) (r : RayType) (q : ℕ), ForwardStep h e ∧
      ((∀ z ∈ fwdCentres h σ p, NativeAt u dd f z) ∧ 0 < ‖u p‖ ∧
        16 * Fp p ≤ ‖u p‖ * Real.exp (-Dp p) →
      (1 / 256 < Dp p → ‖u p‖ * Real.exp (-Dp p) / 4 ≤ ‖u (extraction_site σ p e)‖) ∧
      (Dp p ≤ 1 / 256 → (∃ e' ∈ extraction_far h, 8 * ‖u p‖ < ‖u (extraction_site σ p e')‖) →
        8 * ‖u p‖ < ‖u (extraction_site σ p e)‖) ∧
      (Dp p ≤ 1 / 256 → (∀ e' ∈ extraction_far h, ‖u (extraction_site σ p e')‖ ≤ 8 * ‖u p‖) →
        (e = rayPoint r (q : ℤ) ∧ h ≤ 2 * q ∧ q ≤ h ∧
          ‖u p‖ / 4 ≤ ‖u (extraction_site σ p e)‖ ∧
          q ≤ 6 * ((Finset.Icc 1 q).filter fun q' : ℕ =>
            ‖u p‖ / 4 ≤ ‖u (extraction_site σ p (rayPoint r (q' : ℤ)))‖).card))) := by
    intro p
    by_cases hp : (∀ z ∈ fwdCentres h σ p, NativeAt u dd f z) ∧ 0 < ‖u p‖ ∧
        16 * Fp p ≤ ‖u p‖ * Real.exp (-Dp p)
    · obtain ⟨e, he, hA, hB, hC⟩ := extraction_step h (by omega) σ hσ u dd f p hp.1 hp.2.1
        (by rw [hFp, hDp] at hp; exact hp.2.2)
      simp only [← hDp] at hA hB hC
      by_cases hcond : Dp p ≤ 1 / 256 ∧
          ∀ e' ∈ extraction_far h, ‖u (extraction_site σ p e')‖ ≤ 8 * ‖u p‖
      · obtain ⟨r, q, hrq⟩ := hC hcond.1 hcond.2
        exact ⟨e, r, q, he, fun _ => ⟨hA, hB, fun _ _ => hrq⟩⟩
      · exact ⟨e, .first, 0, he, fun _ => ⟨hA, hB, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩⟩
    · exact ⟨_, .first, 0, extraction_forward_default h, fun hh => absurd hh hp⟩
  choose stp ray qq hstpF hstp using hstep
  obtain ⟨pt, hpt0, hptS⟩ : ∃ pt : ℕ → ℤ × ℤ, pt 0 = root ∧
      ∀ j, pt (j + 1) = extraction_site σ (pt j) (stp (pt j)) :=
    ⟨fun j => Nat.rec root (fun _ p => extraction_site σ p (stp p)) j, rfl, fun _ => rfl⟩
  -- displacement
  have hdisp : ∀ j : ℕ, |(pt j).1 - root.1| ≤ (j : ℤ) * (2 * h + 1) ∧
      |(pt j).2 - root.2| ≤ (j : ℤ) * h := by
    intro j
    induction j with
    | zero => simp [hpt0]
    | succ j ih =>
      have hb := extraction_site_bound hσ (hstpF (pt j)) (hptS j)
      have e1 : ((j + 1 : ℕ) : ℤ) * (2 * h + 1) = (j : ℤ) * (2 * h + 1) + (2 * h + 1) := by
        push_cast; ring
      have e2 : ((j + 1 : ℕ) : ℤ) * h = (j : ℤ) * h + h := by push_cast; ring
      rw [e1, e2]
      constructor
      · calc |(pt (j + 1)).1 - root.1| ≤ |(pt (j + 1)).1 - (pt j).1| + |(pt j).1 - root.1| := by
              have := abs_sub_le (pt (j + 1)).1 (pt j).1 root.1
              exact this
          _ ≤ _ := by linarith [hb.1, ih.1]
      · calc |(pt (j + 1)).2 - root.2| ≤ |(pt (j + 1)).2 - (pt j).2| + |(pt j).2 - root.2| := by
              have := abs_sub_le (pt (j + 1)).2 (pt j).2 root.2
              exact this
          _ ≤ _ := by linarith [hb.2, ih.2]
  -- the chain stays inside the neighbourhood
  have hbound1 : ∀ j : ℕ, j + 1 ≤ n → (j : ℤ) * (2 * h + 1) + (2 * h + 1) ≤ 10 * n * h ∧
      (j : ℤ) * h + h ≤ 10 * n * h := by
    intro j hj
    have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
    have hh0 : (0 : ℤ) ≤ h := by positivity
    constructor
    · nlinarith
    · nlinarith
  have hbound2 : (n : ℤ) * (2 * h + 1) ≤ 10 * n * h ∧ (n : ℤ) * h ≤ 10 * n * h := by
    have hh0 : (0 : ℤ) ≤ h := by positivity
    have hn0 : (0 : ℤ) ≤ n := by positivity
    have hh1 : (1 : ℤ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    constructor
    · nlinarith
    · nlinarith
  have hcen_nbhd : ∀ j : ℕ, j < n → ∀ z ∈ fwdCentres h σ (pt j), z ∈ nbhd F (10 * n * h) := by
    intro j hj z hz
    rw [fwdCentres_eq] at hz
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hz
    have he'sq : e' ∈ extraction_sq h := by
      rw [mem_extraction_cen] at he'; rw [mem_extraction_sq]; omega
    have hb := extraction_site_bound' hσ he'sq
      (rfl : extraction_site σ (pt j) e' = extraction_site σ (pt j) e')
    have hd := hdisp j
    have hbd := hbound1 j hj
    refine extraction_mem_nbhd hrootF ?_ ?_
    · calc |(extraction_site σ (pt j) e').1 - root.1|
          ≤ |(extraction_site σ (pt j) e').1 - (pt j).1| + |(pt j).1 - root.1| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith [hb.1, hd.1, hbd.1]
    · calc |(extraction_site σ (pt j) e').2 - root.2|
          ≤ |(extraction_site σ (pt j) e').2 - (pt j).2| + |(pt j).2 - root.2| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith [hb.2, hd.2, hbd.2]
  have hptn : pt n ∈ nbhd F (10 * n * h) := by
    refine extraction_mem_nbhd hrootF ?_ ?_
    · exact (hdisp n).1.trans hbound2.1
    · exact (hdisp n).2.trans hbound2.2
  -- the chain as a list of moves
  have hptsum : ∀ j : ℕ, pt j = (root.1 + σ * (∑ i ∈ Finset.range j, stp (pt i)).1,
      root.2 + (∑ i ∈ Finset.range j, stp (pt i)).2) := by
    intro j
    induction j with
    | zero => simp [hpt0]
    | succ j ih =>
      have h1 : (pt j).1 = root.1 + σ * (∑ i ∈ Finset.range j, stp (pt i)).1 :=
        congrArg Prod.fst ih
      have h2 : (pt j).2 = root.2 + (∑ i ∈ Finset.range j, stp (pt i)).2 :=
        congrArg Prod.snd ih
      rw [hptS j, Finset.sum_range_succ]
      ext
      · simp only [extraction_site, Prod.fst_add]; rw [h1]; ring
      · simp only [extraction_site, Prod.snd_add]; rw [h2]; ring
  obtain ⟨step, hstepdef⟩ : ∃ step : Fin n → ℤ × ℤ, ∀ i : Fin n, step i = stp (pt i) :=
    ⟨fun i => stp (pt i), fun _ => rfl⟩
  have hFS : ∀ i : Fin n, ForwardStep h (step i) := fun i => by rw [hstepdef]; exact hstpF _
  have hcp : ∀ b : Fin n, chainPt root σ step b = pt b := by
    intro b
    have hsum : (∑ i : Fin n, if i < b then step i else 0) =
        ∑ i ∈ Finset.range b, stp (pt i) := by
      have h1 : (∑ i : Fin n, if i < b then step i else 0) =
          ∑ i : Fin n, (fun k : ℕ => if k < (b : ℕ) then stp (pt k) else 0) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.lt_def, hstepdef]
      rw [h1, Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < (b : ℕ) then stp (pt k) else 0) n]
      calc ∑ k ∈ Finset.range n, (if k < (b : ℕ) then stp (pt k) else 0)
          = ∑ k ∈ Finset.range b, (if k < (b : ℕ) then stp (pt k) else 0) :=
            (Finset.sum_subset (Finset.range_subset_range.mpr b.isLt.le) (fun k hk hk' => by
              simp only [Finset.mem_range] at hk hk'
              simp [hk'])).symm
        _ = ∑ k ∈ Finset.range b, stp (pt k) :=
            Finset.sum_congr rfl fun k hk => by
              simp only [Finset.mem_range] at hk
              simp [hk]
    unfold chainPt
    rw [hsum, hptsum b]
  -- forcing and diagonal bounds on the chain
  have hforce' : ∀ j : ℕ, j < n → Fp (pt j) ≤ Real.exp (-(4 * τ * T)) := by
    intro j hj
    have := hforce root hrootF n le_rfl step hFS ⟨j, hj⟩
    rw [hcp, ← hFp] at this
    exact this
  have hdiag' : ∑ i ∈ Finset.range n, Dp (pt i) ≤ (n : ℝ) / 10 ^ 5 := by
    have := hdiag root hrootF n le_rfl step hFS
    simp only [hcp, ← hDp] at this
    rw [Finset.sum_range]
    exact this
  -- the growth invariant
  obtain ⟨isB, hisB⟩ : ∃ isB : ℤ × ℤ → Prop, ∀ p, isB p ↔ (¬ 1 / 256 < Dp p ∧
      ∃ e' ∈ extraction_far h, 8 * ‖u p‖ < ‖u (extraction_site σ p e')‖) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ j, Φ j = 3 * (∑ i ∈ Finset.range j,
      (if isB (pt i) then (1 : ℝ) else 0)) - 2 * j - (∑ i ∈ Finset.range j, Dp (pt i)) :=
    ⟨_, fun _ => rfl⟩
  have hΦ0 : Φ 0 = 0 := by rw [hΦ]; simp
  have hΦS : ∀ j, Φ (j + 1) = Φ j + 3 * (if isB (pt j) then (1 : ℝ) else 0) - 2 - Dp (pt j) := by
    intro j
    rw [hΦ, hΦ, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    ring
  have hΦlow : ∀ j : ℕ, j < n → -2 * (n : ℝ) - (n : ℝ) / 10 ^ 5 ≤ Φ j - Dp (pt j) := by
    intro j hj
    have h1 : ∑ i ∈ Finset.range (j + 1), Dp (pt i) ≤ (n : ℝ) / 10 ^ 5 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
        fun i _ _ => hD0 _).trans hdiag'
    have h2 : 0 ≤ ∑ i ∈ Finset.range j, (if isB (pt i) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    have h3 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [hΦ, Finset.sum_range_succ] at *
    linarith
  have hhyp : ∀ j : ℕ, j < n → Real.exp (Φ j) ≤ ‖u (pt j)‖ →
      (∀ z ∈ fwdCentres h σ (pt j), NativeAt u dd f z) ∧ 0 < ‖u (pt j)‖ ∧
        16 * Fp (pt j) ≤ ‖u (pt j)‖ * Real.exp (-Dp (pt j)) := by
    intro j hj hIH
    refine ⟨fun z hz => heq z (hcen_nbhd j hj z hz), lt_of_lt_of_le (Real.exp_pos _) hIH, ?_⟩
    have h1 := hforce' j hj
    have h2 := hΦlow j hj
    calc 16 * Fp (pt j) ≤ 16 * Real.exp (-(4 * τ * T)) := by linarith
      _ ≤ Real.exp 4 * Real.exp (-(4 * τ * T)) :=
          mul_le_mul_of_nonneg_right hexp4 (Real.exp_pos _).le
      _ = Real.exp (4 + -(4 * τ * T)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (Φ j + -Dp (pt j)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = Real.exp (Φ j) * Real.exp (-Dp (pt j)) := by rw [Real.exp_add]
      _ ≤ ‖u (pt j)‖ * Real.exp (-Dp (pt j)) :=
          mul_le_mul_of_nonneg_right hIH (Real.exp_pos _).le
  have hinv : ∀ j : ℕ, j ≤ n → Real.exp (Φ j) ≤ ‖u (pt j)‖ := by
    intro j
    induction j with
    | zero => intro _; rw [hΦ0, hpt0, hroot1]; simp
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      have hIH := ih hjn.le
      obtain ⟨hA, hB, hC⟩ := hstp (pt j) (hhyp j hjn hIH)
      have hb0 : 0 < ‖u (pt j)‖ := lt_of_lt_of_le (Real.exp_pos _) hIH
      have hD0j := hD0 (pt j)
      have hexpD1 : Real.exp (-Dp (pt j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexpD0 : 0 < Real.exp (-Dp (pt j)) := Real.exp_pos _
      rw [hptS j, hΦS]
      by_cases hAj : 1 / 256 < Dp (pt j)
      · have hnB : ¬ isB (pt j) := fun hh => ((hisB _).mp hh).1 hAj
        simp only [hnB, ↓reduceIte]
        have := hA hAj
        calc Real.exp (Φ j + 3 * 0 - 2 - Dp (pt j))
            = Real.exp (Φ j) * Real.exp (-2) * Real.exp (-Dp (pt j)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ ‖u (pt j)‖ * (1 / 4) * Real.exp (-Dp (pt j)) := by gcongr
          _ ≤ _ := by linarith
      · by_cases hBj : ∃ e' ∈ extraction_far h, 8 * ‖u (pt j)‖ < ‖u (extraction_site σ (pt j) e')‖
        · have hisBj : isB (pt j) := (hisB _).mpr ⟨hAj, hBj⟩
          simp only [hisBj, ↓reduceIte]
          have := hB (not_lt.mp hAj) hBj
          calc Real.exp (Φ j + 3 * 1 - 2 - Dp (pt j))
              = Real.exp (Φ j) * Real.exp 1 * Real.exp (-Dp (pt j)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ ‖u (pt j)‖ * 3 * 1 := by gcongr
            _ ≤ _ := by linarith
        · have hnB : ¬ isB (pt j) := fun hh => hBj ((hisB _).mp hh).2
          simp only [hnB, ↓reduceIte]
          have hBj' : ∀ e' ∈ extraction_far h, ‖u (extraction_site σ (pt j) e')‖ ≤
              8 * ‖u (pt j)‖ := by
            intro e' he'
            by_contra hcon
            exact hBj ⟨e', he', not_le.mp hcon⟩
          have := (hC (not_lt.mp hAj) hBj').2.2.2.1
          calc Real.exp (Φ j + 3 * 0 - 2 - Dp (pt j))
              = Real.exp (Φ j) * Real.exp (-2) * Real.exp (-Dp (pt j)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ ‖u (pt j)‖ * (1 / 4) * 1 := by gcongr
            _ ≤ _ := by linarith
  -- the growth bound
  have hZpos : 0 < Z := by linarith
  have hbn : ‖u (pt n)‖ ≤ Z ^ 7 := by
    have h1 : ‖u (pt n)‖ ^ 2 ≤ Z ^ 14 :=
      (Finset.single_le_sum (f := fun z => ‖u z‖ ^ 2) (fun _ _ => by positivity) hptn).trans hL2
    have h2 : (0 : ℝ) ≤ Z ^ 7 := by positivity
    by_contra hcon
    push Not at hcon
    have h3 : Z ^ 14 = (Z ^ 7) ^ 2 := by ring
    nlinarith [norm_nonneg (u (pt n))]
  have hZ7 : Real.exp (7 * Real.log Z) = Z ^ 7 := by
    have := Real.exp_natCast_mul 7 (Real.log Z)
    rw [Real.exp_log hZpos] at this
    exact_mod_cast this
  have hΦn : Φ n ≤ 7 * Real.log Z := by
    have := (hinv n le_rfl).trans hbn
    rw [← hZ7] at this
    exact Real.exp_le_exp.mp this
  -- counts of the three kinds of moves
  have hpoint : ∀ i : ℕ, (if 1 / 256 < Dp (pt i) then (1 : ℝ) else 0) +
      (if isB (pt i) then (1 : ℝ) else 0) +
      (if (¬ 1 / 256 < Dp (pt i) ∧ ¬ ∃ e' ∈ extraction_far h,
          8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖) then (1 : ℝ) else 0) = 1 := by
    intro i
    by_cases hA : 1 / 256 < Dp (pt i)
    · have : ¬ isB (pt i) := fun hh => ((hisB _).mp hh).1 hA
      simp only [hA, this, not_true_eq_false, false_and, ↓reduceIte]
      norm_num
    · by_cases hB : ∃ e' ∈ extraction_far h, 8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖
      · have : isB (pt i) := (hisB _).mpr ⟨hA, hB⟩
        simp only [hA, this, hB, not_true_eq_false, not_false_eq_true, and_false, ↓reduceIte]
        norm_num
      · have : ¬ isB (pt i) := fun hh => hB ((hisB _).mp hh).2
        simp only [hA, this, hB, not_false_eq_true, and_true, ↓reduceIte]
        norm_num
  have hsum3 : (∑ i ∈ Finset.range n, (if 1 / 256 < Dp (pt i) then (1 : ℝ) else 0)) +
      (∑ i ∈ Finset.range n, (if isB (pt i) then (1 : ℝ) else 0)) +
      (∑ i ∈ Finset.range n, (if (¬ 1 / 256 < Dp (pt i) ∧ ¬ ∃ e' ∈ extraction_far h,
          8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖) then (1 : ℝ) else 0)) = n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ => hpoint i]
    simp
  have hAsum : (∑ i ∈ Finset.range n, (if 1 / 256 < Dp (pt i) then (1 : ℝ) else 0)) ≤
      256 * ((n : ℝ) / 10 ^ 5) := by
    calc (∑ i ∈ Finset.range n, (if 1 / 256 < Dp (pt i) then (1 : ℝ) else 0))
        ≤ ∑ i ∈ Finset.range n, 256 * Dp (pt i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hA : 1 / 256 < Dp (pt i)
          · simp only [hA, ↓reduceIte]; linarith
          · simp only [hA, ↓reduceIte]; linarith [hD0 (pt i)]
      _ = 256 * ∑ i ∈ Finset.range n, Dp (pt i) := by rw [Finset.mul_sum]
      _ ≤ 256 * ((n : ℝ) / 10 ^ 5) := by linarith
  have hBsum : 3 * (∑ i ∈ Finset.range n, (if isB (pt i) then (1 : ℝ) else 0)) ≤
      7 * (τ * T / 10 ^ 5) + 2 * n + (n : ℝ) / 10 ^ 5 := by
    have h1 := hΦn
    rw [hΦ] at h1
    have h2 := Real.log_le_sub_one_of_pos hZpos
    linarith [hdiag']
  have hCsum : (n : ℝ) ≤ 5 * (∑ i ∈ Finset.range n, (if (¬ 1 / 256 < Dp (pt i) ∧
      ¬ ∃ e' ∈ extraction_far h, 8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖) then
      (1 : ℝ) else 0)) := by
    linarith
  -- the moves of the third kind
  obtain ⟨SC, hSC⟩ : ∃ SC : Finset (Fin n), SC = Finset.univ.filter fun i : Fin n =>
      (¬ 1 / 256 < Dp (pt i) ∧ ¬ ∃ e' ∈ extraction_far h,
        8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖) := ⟨_, rfl⟩
  have hSCcard : n ≤ 5 * SC.card := by
    have h1 : (∑ i ∈ Finset.range n, (if (¬ 1 / 256 < Dp (pt i) ∧
        ¬ ∃ e' ∈ extraction_far h, 8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖) then
        (1 : ℝ) else 0)) = (SC.card : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (if (¬ 1 / 256 < Dp (pt i) ∧
        ¬ ∃ e' ∈ extraction_far h, 8 * ‖u (pt i)‖ < ‖u (extraction_site σ (pt i) e')‖) then
        (1 : ℝ) else 0)) n, hSC, Finset.sum_boole]
    have : (n : ℝ) ≤ 5 * (SC.card : ℝ) := by rw [← h1]; exact hCsum
    exact_mod_cast this
  obtain ⟨rs, hrs⟩ := extraction_pigeon SC (fun (r : RayType) (i : Fin n) => ray (pt i) = r)
    (fun i _ => ⟨_, rfl⟩)
  obtain ⟨sel, hsel⟩ : ∃ sel : Finset (Fin n), sel = SC.filter fun i : Fin n => ray (pt i) = rs :=
    ⟨_, rfl⟩
  have hselcard : n ≤ 15 * sel.card := by rw [hsel]; omega
  have hselmem : ∀ j ∈ sel, ¬ 1 / 256 < Dp (pt j) ∧ (¬ ∃ e' ∈ extraction_far h,
      8 * ‖u (pt j)‖ < ‖u (extraction_site σ (pt j) e')‖) ∧ ray (pt j) = rs := by
    intro j hj
    rw [hsel, Finset.mem_filter, hSC, Finset.mem_filter] at hj
    exact ⟨hj.1.2.1, hj.1.2.2, hj.2⟩
  have hεT : ε * T = τ * T / 200 := by rw [hε]; ring
  have hlarge : ∀ j : ℕ, j < n → Real.exp (-(ε * T)) ≤ ‖u (pt j)‖ / 4 := by
    intro j hj
    have h1 := hinv j hj.le
    have h2 := hΦlow j hj
    have h3 := hD0 (pt j)
    have h4 : Real.exp (Φ j - 2) ≤ ‖u (pt j)‖ / 4 := by
      calc Real.exp (Φ j - 2) = Real.exp (Φ j) * Real.exp (-2) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ ‖u (pt j)‖ * (1 / 4) :=
            mul_le_mul h1 hexpm2 (Real.exp_pos _).le (norm_nonneg _)
        _ = _ := by ring
    refine le_trans ?_ h4
    apply Real.exp_le_exp.mpr
    rw [hεT]
    linarith
  have hCspec : ∀ j : Fin n, j ∈ sel → stp (pt j) = rayPoint rs (qq (pt j) : ℤ) ∧
      h ≤ 2 * qq (pt j) ∧ qq (pt j) ≤ h ∧
      ‖u (pt j)‖ / 4 ≤ ‖u (extraction_site σ (pt j) (stp (pt j)))‖ ∧
      qq (pt j) ≤ 6 * ((Finset.Icc 1 (qq (pt j))).filter fun q' : ℕ =>
        ‖u (pt j)‖ / 4 ≤ ‖u (extraction_site σ (pt j) (rayPoint rs (q' : ℤ)))‖).card := by
    intro j hj
    obtain ⟨hA, hB, hr⟩ := hselmem j hj
    obtain ⟨-, -, hC⟩ := hstp (pt j) (hhyp j j.isLt (hinv j j.isLt.le))
    obtain ⟨c1, c2, c3, c4, c5⟩ := hC (not_lt.mp hA) (by
      intro e' he'
      by_contra hcon
      exact hB ⟨e', he', not_le.mp hcon⟩)
    rw [hr] at c1 c5
    exact ⟨c1, c2, c3, c4, c5⟩
  have hint : ∀ j : Fin n, ∃ lo hi : ℕ, j ∈ sel → (1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ qq (pt j) ∧
      H ≤ 3 * (hi - lo + 1) ∧ hi - lo + 1 ≤ H ∧
      hi - lo + 1 ≤ 6 * (((Finset.Icc 1 (qq (pt j))).filter fun q' : ℕ =>
        ‖u (pt j)‖ / 4 ≤ ‖u (extraction_site σ (pt j) (rayPoint rs (q' : ℤ)))‖).filter
          fun x => lo ≤ x ∧ x ≤ hi).card) := by
    intro j
    by_cases hj : j ∈ sel
    · obtain ⟨s1, s2, s3, s4, s5⟩ := hCspec j hj
      obtain ⟨lo, hi, l1, l2, l3, l4, l5, l6⟩ := extraction_interval H (qq (pt j)) hH
        (by omega) _ (Finset.filter_subset _ _) s5
      exact ⟨lo, hi, fun _ => ⟨l1, l2, l3, l4, l5, l6⟩⟩
    · exact ⟨0, 0, fun hh => absurd hh hj⟩
  choose lo hi hlohi using hint
  obtain ⟨qs, hqs⟩ : ∃ qs : Fin n → ℕ, ∀ j, qs j = qq (pt j) := ⟨fun j => qq (pt j), fun _ => rfl⟩
  refine ⟨root, hrootF, hroot1, listSites root σ step rs sel lo hi,
    ⟨σ, step, rs, sel, qs, lo, hi, hσ, hFS, hselcard, ?_, rfl⟩, ?_⟩
  · intro j hj
    obtain ⟨s1, s2, s3, s4, s5⟩ := hCspec j hj
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hlohi j hj
    rw [hqs]
    refine ⟨s2, s3, ?_, l1, l2, l3, l4, l5⟩
    rw [hstepdef]; exact s1
  · rw [extraction_listSites_length,
      extraction_listSites_countP root σ step rs sel lo hi (fun j hj => (hlohi j hj).2.1)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hlohi j hj
    refine l6.trans (Nat.mul_le_mul_left 6 (Finset.card_le_card ?_))
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
    refine ⟨⟨hq3, hq4⟩, ?_⟩
    rw [hcp, decide_eq_true_iff]
    exact (hlarge j j.isLt).trans hq2

end Anderson2D.Unif
