module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists

/-!
# The coordinates of a characteristic list

The characteristic coordinates of a list of Definition 11 [pa:lists] and the deletion of the steep
indices, §16.1 of Proposition 12 [pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- `listSites` with the interval parameter `q` taken in `ℕ`; Definition 11 [pa:lists]. -/
private lemma listSites_natCast (root : ℤ × ℤ) (σ : ℤ) {n : ℕ} (step : Fin n → ℤ × ℤ)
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

/-- In a concatenation of blocks, none of which has a consecutive pair in `R`, at most one
consecutive pair per block is in `R`; used for the steep indices of §16.1. -/
private lemma card_le_length_of_flatMap {α β : Type*} (R : α → α → Prop) (f : β → List α)
    (bs : List β) (hf : ∀ c ∈ bs, (f c).IsChain fun x y => ¬ R x y) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ∃ h : i + 1 < (bs.flatMap f).length,
      R ((bs.flatMap f)[i]'(Nat.lt_of_succ_lt h)) ((bs.flatMap f)[i + 1])) :
    s.card ≤ bs.length := by
  induction bs generalizing s with
  | nil =>
    have : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨h, -⟩ := hs i hi
      simp at h
    simp [this]
  | cons c bs ih =>
    set t := (s.filter fun i => (f c).length ≤ i).image fun i => i - (f c).length with ht
    have hsub : s ⊆ insert ((f c).length - 1) (t.image fun i => i + (f c).length) := by
      intro i hi
      obtain ⟨h, hR⟩ := hs i hi
      rw [Finset.mem_insert]
      rcases lt_trichotomy (i + 1) (f c).length with h1 | h1 | h1
      · simp only [List.flatMap_cons] at hR
        rw [List.getElem_append_left (Nat.lt_of_succ_lt h1), List.getElem_append_left h1] at hR
        exact absurd hR ((hf c List.mem_cons_self).getElem i h1)
      · left
        omega
      · right
        have hle : (f c).length ≤ i := by omega
        refine Finset.mem_image.2 ⟨i - (f c).length, ?_, by omega⟩
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, hle⟩, rfl⟩
    have htc : t.card ≤ bs.length := by
      refine ih (fun d hd => hf d (List.mem_cons_of_mem _ hd)) t fun k hk => ?_
      rw [ht, Finset.mem_image] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      rw [Finset.mem_filter] at hi
      obtain ⟨h, hR⟩ := hs i hi.1
      have hle := hi.2
      have e1 : i + 1 - (f c).length = i - (f c).length + 1 := by omega
      simp only [List.flatMap_cons] at hR
      rw [List.getElem_append_right hle,
        List.getElem_append_right (Nat.le_succ_of_le hle)] at hR
      simp only [e1] at hR
      refine ⟨?_, hR⟩
      rw [List.flatMap_cons, List.length_append] at h
      omega
    calc s.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (t.image fun i => i + (f c).length).card + 1 := Finset.card_insert_le _ _
      _ ≤ t.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (c :: bs).length := Nat.add_le_add_right htc 1

/-- The coordinates of a list, §16.1: after a reflection and possibly an interchange, `a` is
strictly increasing, `b` is nondecreasing, both are at most `2n(2h+1)`, and all but `n`
consecutive increments of `a + b` are at most `4`. -/
theorem list_coords {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)} (hD : IsListFrom root n h H D) :
    ∃ (σ τ : ℤ) (a b : Fin D.length → ℤ), (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      StrictMono a ∧ Monotone b ∧ (∀ i, Even (a i - b i)) ∧
      (∀ (l : ℕ) (i : Fin D.length), listSite l D i = abSite l root σ τ (a i, b i)) ∧
      (∀ i, |a i| ≤ 2 * n * (2 * h + 1) ∧ |b i| ≤ 2 * n * (2 * h + 1)) ∧
      (Finset.univ.filter fun i : Fin D.length => ∃ i' : Fin D.length, (i' : ℕ) = i + 1 ∧
        4 < a i' - a i + (b i' - b i)).card ≤ n := by
  have hdist : ∀ x ∈ D, |x.1 - root.1| ≤ n * (2 * h + 1) ∧ |x.2 - root.2| ≤ n * (2 * h + 1) :=
    fun x hx => hD.dist_le hx
  obtain ⟨σ, step, ray, sel, qs, lo, hi, hσ, hstep, -, hsel, hDeq⟩ := hD
  -- The interchange `τ` and the slope `c` of the second coordinate along the common ray.
  obtain ⟨τ, c, hτ, hc0, hαr, hβr, hfst, hnn⟩ : ∃ τ c : ℤ, (τ = 1 ∨ τ = -1) ∧ 0 ≤ c ∧
      (∀ q, (rayPoint ray q).1 + τ * (rayPoint ray q).2 = 2 * q) ∧
      (∀ q, (rayPoint ray q).1 - τ * (rayPoint ray q).2 = c * q) ∧
      (∀ q, (rayPoint ray (q + 1)).1 ≤ (rayPoint ray q).1 + 2) ∧
      ∀ x, ForwardStep h x → 0 ≤ x.1 + τ * x.2 ∧ 0 ≤ x.1 - τ * x.2 := by
    cases ray with
    | first =>
      refine ⟨1, 0, Or.inl rfl, le_rfl, fun q => ?_, fun q => ?_, fun q => ?_, fun x hx => ?_⟩
      · simp only [rayPoint]; ring
      · simp only [rayPoint]; ring
      · simp only [rayPoint]; omega
      · obtain ⟨h1, -, h3, -⟩ := hx
        omega
    | second =>
      refine ⟨-1, 0, Or.inr rfl, le_rfl, fun q => ?_, fun q => ?_, fun q => ?_, fun x hx => ?_⟩
      · simp only [rayPoint]; ring
      · simp only [rayPoint]; ring
      · simp only [rayPoint]; omega
      · obtain ⟨h1, -, h3, -⟩ := hx
        omega
    | diag =>
      refine ⟨1, 2, Or.inl rfl, by norm_num, fun q => ?_, fun q => ?_, fun q => ?_,
        fun x hx => ?_⟩
      · simp only [rayPoint]; ring
      · simp only [rayPoint]; ring
      · simp only [rayPoint]; omega
      · obtain ⟨h1, -, h3, -⟩ := hx
        omega
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ' : ∀ z : ℤ, σ * (σ * z) = z := fun z => by rw [← mul_assoc, hσσ, one_mul]
  obtain ⟨α, hα⟩ : ∃ α : ℤ × ℤ →+ ℤ, ∀ x, α x = x.1 + τ * x.2 :=
    ⟨AddMonoidHom.fst ℤ ℤ + τ • AddMonoidHom.snd ℤ ℤ, fun x => by simp⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ × ℤ →+ ℤ, ∀ x, β x = x.1 - τ * x.2 :=
    ⟨AddMonoidHom.fst ℤ ℤ - τ • AddMonoidHom.snd ℤ ℤ, fun x => by simp⟩
  -- The displacement of the step sum before step `j`.
  let P : Fin n → ℤ × ℤ := fun j => ∑ i : Fin n, if i < j then step i else 0
  let site : Fin n → ℕ → ℤ × ℤ := fun j q =>
    (root.1 + σ * (P j + rayPoint ray q).1, root.2 + (P j + rayPoint ray q).2)
  have hD' : D = (sel.sort (· ≤ ·)).flatMap fun j =>
      (List.range' (lo j) (hi j - lo j + 1)).map (site j) := by
    rw [hDeq, listSites_natCast]
  let A : ℤ × ℤ → ℤ := fun x => α (σ * (x.1 - root.1), x.2 - root.2)
  let B : ℤ × ℤ → ℤ := fun x => β (σ * (x.1 - root.1), x.2 - root.2)
  have hdisp : ∀ j q, (σ * ((site j q).1 - root.1), (site j q).2 - root.2) =
      P j + rayPoint ray q := by
    intro j q
    simp only [site, add_sub_cancel_left, hσσ']
  have hA : ∀ j (q : ℕ), A (site j q) = α (P j) + 2 * q := by
    intro j q
    simp only [A, hdisp, map_add]
    rw [hα (rayPoint ray q), hαr]
  have hB : ∀ j (q : ℕ), B (site j q) = β (P j) + c * q := by
    intro j q
    simp only [B, hdisp, map_add]
    rw [hβ (rayPoint ray q), hβr]
  have hPmono : ∀ φ : ℤ × ℤ →+ ℤ, (∀ i, 0 ≤ φ (step i)) → ∀ j j' : Fin n, j < j' →
      φ (P j) + φ (step j) ≤ φ (P j') := by
    intro φ hφ j j' hjj
    have hj1 : φ (step j) = ∑ i, if i = j then φ (step i) else 0 := by simp
    simp only [P, map_sum, apply_ite φ, map_zero]
    rw [hj1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi0 := hφ i
    rcases lt_trichotomy i j with h1 | rfl | h1
    · simp [h1, h1.ne, h1.trans hjj]
    · simp [hjj]
    · rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne']
      split_ifs <;> simp [hi0]
  have hpair : D.Pairwise fun x y => A x < A y ∧ B x ≤ B y := by
    rw [hD', List.pairwise_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · refine (List.pairwise_lt_range' (s := lo j) (n := hi j - lo j + 1)).map _ fun q q' hqq => ?_
      rw [hA, hA, hB, hB]
      have h1 : (q : ℤ) < q' := by exact_mod_cast hqq
      exact ⟨by omega, add_le_add_right (mul_le_mul_of_nonneg_left h1.le hc0) _⟩
    refine (Finset.sortedLT_sort sel).pairwise.imp_of_mem fun {j j'} hj hj' hjj x hx y hy => ?_
    rw [Finset.mem_sort] at hj hj'
    simp only [List.mem_map, List.mem_range'_1] at hx hy
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', rfl⟩ := hy
    obtain ⟨-, -, hs, -, h5, h6, -, -⟩ := hsel j hj
    obtain ⟨-, -, -, h4', -, -, -, -⟩ := hsel j' hj'
    have hmα := hPmono α (fun i => by rw [hα]; exact (hnn _ (hstep i)).1) j j' hjj
    have hmβ := hPmono β (fun i => by rw [hβ]; exact (hnn _ (hstep i)).2) j j' hjj
    rw [hs, hα (rayPoint ray (qs j)), hαr] at hmα
    rw [hs, hβ (rayPoint ray (qs j)), hβr] at hmβ
    rw [hA, hA, hB, hB]
    have hq1 : q ≤ qs j := by omega
    have hq2 : 1 ≤ q' := by omega
    have hcq : c * (q : ℤ) ≤ c * (qs j : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hq1) hc0
    have hcq' : 0 ≤ c * (q' : ℤ) := mul_nonneg hc0 (Int.natCast_nonneg _)
    exact ⟨by omega, by omega⟩
  -- The steep indices: at most one for each selected step.
  have hsteep : ∀ s : Finset ℕ, (∀ i ∈ s, ∃ h : i + 1 < D.length,
      4 < A (D[i + 1]) - A (D[i]'(Nat.lt_of_succ_lt h)) +
        (B (D[i + 1]) - B (D[i]'(Nat.lt_of_succ_lt h)))) → s.card ≤ n := by
    intro s hs
    have key := card_le_length_of_flatMap (fun x y => 4 < A y - A x + (B y - B x))
      (fun j => (List.range' (lo j) (hi j - lo j + 1)).map (site j)) (sel.sort (· ≤ ·))
      (fun j _ => by
        rw [List.isChain_map]
        refine (List.isChain_range' (lo j) (hi j - lo j + 1) 1).imp fun q q' hqq => ?_
        subst hqq
        rw [hA, hA, hB, hB, not_lt]
        have h1 := hfst q
        have h2 := hαr q
        have h3 := hβr q
        have h4 := hαr ((q : ℤ) + 1)
        have h5 := hβr ((q : ℤ) + 1)
        push_cast
        omega) s (by rw [← hD']; exact hs)
    rw [Finset.length_sort] at key
    exact key.trans (by simpa using sel.card_le_univ)
  have hsum : ∀ x : ℤ × ℤ, A x + B x = 2 * (σ * (x.1 - root.1)) := by
    intro x
    simp only [A, B, hα, hβ]; ring
  have hdiff : ∀ x : ℤ × ℤ, A x - B x = 2 * (τ * (x.2 - root.2)) := by
    intro x
    simp only [A, B, hα, hβ]; ring
  have hget := List.pairwise_iff_get.1 hpair
  refine ⟨σ, τ, fun i => A (D.get i), fun i => B (D.get i), hσ, hτ,
    fun i j hij => (hget i j hij).1, fun i j hij => ?_, fun i => ?_, fun m i => ?_,
    fun i => ?_, ?_⟩
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hget i j hlt).2
  · exact ⟨τ * ((D.get i).2 - root.2), (hdiff _).trans (two_mul _)⟩
  · have hττ : ∀ z : ℤ, τ * (τ * z) = z := by
      intro z
      rcases hτ with rfl | rfl <;> simp
    unfold listSite abSite
    refine congrArg (toSite m) (Prod.ext ?_ ?_)
    · simp only [hsum, Int.mul_ediv_cancel_left _ (two_ne_zero' ℤ), hσσ']
      ring
    · simp only [hdiff, Int.mul_ediv_cancel_left _ (two_ne_zero' ℤ), hττ]
      ring
  · have hx := hdist _ (List.get_mem D i)
    have hσa : |σ * ((D.get i).1 - root.1)| = |(D.get i).1 - root.1| := by
      rcases hσ with rfl | rfl <;> simp [abs_sub_comm]
    have hτa : |τ * ((D.get i).2 - root.2)| = |(D.get i).2 - root.2| := by
      rcases hτ with rfl | rfl <;> simp [abs_sub_comm]
    simp only [A, B, hα, hβ]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [hσa, hτa]
      linarith [hx.1, hx.2]
    · refine (abs_sub _ _).trans ?_
      rw [hσa, hτa]
      linarith [hx.1, hx.2]
  · rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine hsteep _ fun k hk => ?_
    rw [Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    obtain ⟨-, i', hi', hlt⟩ := Finset.mem_filter.1 hi
    refine ⟨hi' ▸ i'.isLt, ?_⟩
    simpa only [List.get_eq_getElem, hi'] using hlt

/-- The slope deletion, "A lower bound along the free level curves": for `λ > 0` all but `3Δ/λ`
indices satisfy `b_j − b_i ≤ λ(a_j − a_i)`, where `Δ` bounds the variation of `b`. -/
theorem slope_delete {a b : Fin kk → ℤ} (ha : StrictMono a) (hb : Monotone b) {lam Δ : ℝ}
    (hl : 0 < lam) (hΔ : 0 ≤ Δ) (hB : ∀ i j, ((b j - b i : ℤ) : ℝ) ≤ Δ) :
    ∃ s : Finset (Fin kk), lam * ((kk : ℝ) - s.card) ≤ 3 * Δ ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → ((b j - b i : ℤ) : ℝ) ≤ lam * ((a j - a i : ℤ) : ℝ) := by
  -- The kept indices are those at which `g = b − λa` attains its running minimum.
  set g : Fin kk → ℝ := fun i => (b i : ℝ) - lam * (a i : ℝ) with hg
  set s : Finset (Fin kk) := Finset.univ.filter fun j => ∀ i < j, g j ≤ g i with hs
  refine ⟨s, ?_, fun i _ j hj hij => ?_⟩
  swap
  · have h1 : g j ≤ g i := (Finset.mem_filter.1 hj).2 i hij
    simp only [hg] at h1
    push_cast
    linarith
  rcases Nat.eq_zero_or_pos kk with h0 | h0
  · have : s.card = 0 := by
      have := s.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    rw [this, h0]
    simp [hΔ]
  have key : ∀ (k : ℕ) (hk : k < kk), ∃ m : ℝ, (∀ i ≤ (⟨k, hk⟩ : Fin kk), m ≤ g i) ∧
      (∃ i ≤ (⟨k, hk⟩ : Fin kk), m = g i) ∧
      lam * ((Finset.Iic (⟨k, hk⟩ : Fin kk)).filter (· ∉ s)).card ≤
        lam * (a ⟨k, hk⟩ : ℝ) + m - (b ⟨0, h0⟩ : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hle : ∀ i ≤ (⟨0, hk⟩ : Fin kk), i = ⟨0, hk⟩ := fun i hi =>
        Fin.ext (Nat.le_zero.1 hi)
      refine ⟨g ⟨0, hk⟩, fun i hi => (hle i hi) ▸ le_rfl, ⟨_, le_rfl, rfl⟩, ?_⟩
      have he : (Finset.Iic (⟨0, hk⟩ : Fin kk)).filter (· ∉ s) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i hi => not_not.2 ?_
        rw [hle i (Finset.mem_Iic.1 hi)]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      rw [he]
      simp [hg]
    | succ k ih =>
      intro hk
      have hk' : k < kk := Nat.lt_of_succ_lt hk
      obtain ⟨m, hm, ⟨i₀, hi₀, hmi⟩, hcard⟩ := ih hk'
      set p : Fin kk := ⟨k, hk'⟩ with hp
      set q : Fin kk := ⟨k + 1, hk⟩ with hq
      have hpq : p < q := Nat.lt_succ_self k
      have hIic : Finset.Iic q = insert q (Finset.Iic p) := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, hp, hq]
        omega
      have hqp : q ∉ Finset.Iic p := by
        rw [Finset.mem_Iic]
        exact not_le.2 hpq
      have hbelow : ∀ i : Fin kk, i < q → i ≤ p := fun i hi => Nat.lt_succ_iff.1 hi
      have hsplit : ∀ i ≤ q, i = q ∨ i ≤ p := fun i hi =>
        hi.eq_or_lt.imp_right (hbelow i)
      by_cases hqs : q ∈ s
      · have hrec := (Finset.mem_filter.1 hqs).2
        refine ⟨g q, fun i hi => ?_, ⟨q, le_rfl, rfl⟩, ?_⟩
        · rcases hi.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact hrec i hlt
        rw [hIic, Finset.filter_insert, ite_eq_right (not_not.2 hqs)]
        have h1 : m ≤ g p := hm p le_rfl
        have h2 : (b p : ℝ) ≤ b q := by exact_mod_cast hb hpq.le
        simp only [hg] at h1 ⊢
        linarith
      · have hlt : ∃ i < q, g i < g q := by
          by_contra hcon
          push Not at hcon
          exact hqs (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
        obtain ⟨i, hi, hgi⟩ := hlt
        have hmq : m ≤ g q := (hm i (hbelow i hi)).trans hgi.le
        refine ⟨m, fun j hj => ?_, ⟨i₀, hi₀.trans hpq.le, hmi⟩, ?_⟩
        · rcases hsplit j hj with rfl | hj'
          · exact hmq
          · exact hm j hj'
        rw [hIic, Finset.filter_insert, ite_eq_left hqs,
          Finset.card_insert_of_notMem fun h => hqp (Finset.mem_filter.1 h).1]
        have h1 : (a p : ℝ) + 1 ≤ a q := by exact_mod_cast Int.add_one_le_iff.2 (ha hpq)
        have h2 := mul_le_mul_of_nonneg_left h1 hl.le
        push_cast
        linarith
  obtain ⟨m, hm, -, hcard⟩ := key (kk - 1) (by omega)
  set p : Fin kk := ⟨kk - 1, by omega⟩ with hp
  have htop : Finset.Iic p = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => Finset.mem_Iic.2 ?_
    exact Nat.le_sub_one_of_lt i.isLt
  have hcompl : ((Finset.univ.filter (· ∉ s)).card : ℝ) = (kk : ℝ) - s.card := by
    have h1 : Finset.univ.filter (· ∉ s) = sᶜ := by
      ext i
      simp
    have h2 : s.card ≤ kk := by simpa using s.card_le_univ
    rw [h1, Finset.card_compl, Fintype.card_fin, Nat.cast_sub h2]
  rw [htop, hcompl] at hcard
  have h1 : m ≤ g p := hm p le_rfl
  have h2 := hB ⟨0, h0⟩ p
  push_cast at h2
  simp only [hg] at h1
  linarith

/-- The list window makes the list sites distinct on the torus of side `≥ 𝔪^{32}`. -/
theorem listSite_inj {h₀ aμ 𝔪 𝔟 Ab : ℝ} (h𝔪 : 2 ≤ 𝔪) (hh₀ : 0 ≤ h₀) (haμ : 0 ≤ aμ) (hAb : 1 ≤ Ab)
    (h𝔟 : 0 < 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) {l : ℕ} [NeZero l] (hl : 𝔪 ^ 32 ≤ (l : ℝ))
    {root : ℤ × ℤ} {n h H : ℕ} {D : List (ℤ × ℤ)} (hD : IsListFrom root n h H D)
    (hw : ListWin h₀ aμ 𝔪 𝔟 n h H D.length) : Function.Injective (listSite l D) := by
  obtain ⟨-, hH, hh, hk⟩ := hw
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra hlt
    have := Real.rpow_le_one h𝔟.le (not_le.1 hlt).le (by linarith : (0 : ℝ) ≤ Ab)
    linarith
  have hk1 : (D.length : ℝ) ≤ 𝔪 := hk.trans (by
    have := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by linarith : -aμ ≤ 0)
    nlinarith)
  have hH1 : (1 : ℝ) ≤ H := (Real.one_le_rpow h𝔟1 hh₀).trans hH
  have hnH : ((n : ℝ) * H) ≤ 45 * D.length := by exact_mod_cast hD.length_ge
  have hlog : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n : ℝ) * h ≤ 45 * 𝔪 ^ 2 := by
    calc (n : ℝ) * h ≤ n * (H * Real.log 𝔪) := by gcongr
      _ = (n * H) * Real.log 𝔪 := by ring
      _ ≤ (45 * 𝔪) * 𝔪 := by
          refine mul_le_mul (hnH.trans (by linarith)) hlog hlog0 (by linarith)
      _ = _ := by ring
  have h2 : (n : ℝ) ≤ 45 * 𝔪 := by nlinarith
  have h3 : (2 * n * (2 * h + 1) : ℝ) < l := by
    have h4 : (2 * n * (2 * h + 1) : ℝ) ≤ 270 * 𝔪 ^ 2 := by nlinarith
    have h5 : (270 : ℝ) * 𝔪 ^ 2 < 𝔪 ^ 32 := by
      have : (2 : ℝ) ^ 30 ≤ 𝔪 ^ 30 := pow_le_pow_left₀ (by norm_num) h𝔪 30
      have h6 : 𝔪 ^ 32 = 𝔪 ^ 30 * 𝔪 ^ 2 := by ring
      rw [h6]
      have : (270 : ℝ) < 𝔪 ^ 30 := lt_of_lt_of_le (by norm_num) this
      have h7 : 0 < 𝔪 ^ 2 := by positivity
      exact mul_lt_mul_of_pos_right this h7
    linarith
  have h4 : 2 * n * (2 * h + 1) < l := by exact_mod_cast h3
  intro i j hij
  have := hD.injOn_toSite h4 (List.get_mem D i) (List.get_mem D j) hij
  exact (List.Nodup.get_inj_iff hD.nodup).1 this

end Anderson2D.Stage

end
