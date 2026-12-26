/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.UpperBound
public import HorizonLawUndefeatedHorseRaceBets.TwoHorses
public import HorizonLawUndefeatedHorseRaceBets.Rotation

/-!
# Statements of the written proof in their full form

The main theorems use some lemmas of the written proof in a weaker or a one-sided form. This file
proves the full forms: a median point lies in the simplex, merging horses does not decrease the last
horizon when the horizons of the merged race are bounded, Lemma 3 is an equivalence for one and for
two horses, `D(q)` for a fraction `q` with denominator `b` in lowest terms is the set of multiples
of `1 / b`, and for a large binomial variance an integer at distance more than `1` from the mean has
a tail of probability less than `1 / 2`.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {m n : ℕ}

/-- The remark after Lemma 1 of the written proof. -/
theorem IsMedianPoint.mem_simplex {p x : Fin m → ℝ} (h1 : ∑ i, p i = 1)
    (hx : IsMedianPoint n p x) : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = n := by
  classical
  have full : ∀ g : Fin m → ℝ, ¬ ∀ w : Fin n → Fin m, ∑ i, g i * x i < runSum g w := by
    intro g hall
    have h2 := hx g
    have h3 : {w : Fin n → Fin m | ∑ i, g i * x i < runSum g w} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [h3, mass_univ h1] at h2
    norm_num at h2
  constructor
  · intro i
    by_contra hneg
    refine full (fun a => if a = i then 1 else 0) fun w => ?_
    have h2 : 0 ≤ runSum (fun a => if a = i then (1 : ℝ) else 0) w :=
      Finset.sum_nonneg fun t _ => by dsimp only; split_ifs <;> norm_num
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith
  · rcases lt_trichotomy (∑ i, x i) n with h | h | h
    · refine absurd (fun w => ?_) (full fun _ => 1)
      simpa [runSum] using h
    · exact h
    · refine absurd (fun w => ?_) (full fun _ => -1)
      simpa [runSum] using h

/-- The horizons in terms of half-space medians. -/
theorem mem_horizons_iff {p o : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (ho : ∀ i, 0 < o i) (hn : 1 ≤ n) : n ∈ horizons p o ↔ ∃ x, IsMedianPoint n p x := by
  constructor
  · rintro ⟨-, b, hb, h⟩
    exact ⟨_, (undefeated_iff_isMedianPoint hp ho hb).mp h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨h2, h3⟩ := hx.mem_simplex h1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : IsBet fun i => x i / n :=
      ⟨fun i => div_nonneg (h2 i) hnR.le, by rw [← Finset.sum_div, h3]; field_simp⟩
    refine ⟨hn, _, hb, (undefeated_iff_isMedianPoint hp ho hb).mpr ?_⟩
    have h4 : (fun i => (n : ℝ) * (x i / n)) = x := by funext i; field_simp
    rwa [h4]

/-- Lemma 2 of the written proof, for the sets of horizons. -/
theorem horizons_subset_merge {k : ℕ} {p o : Fin m → ℝ} {o' : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (ho : ∀ i, 0 < o i) (ho' : ∀ j, 0 < o' j) (f : Fin m → Fin k) :
    horizons p o ⊆ horizons (fun j => ∑ i with f i = j, p i) o' := by
  intro n hn
  obtain ⟨x, hx⟩ := (mem_horizons_iff hp h1 ho hn.1).mp hn
  refine (mem_horizons_iff (fun j => Finset.sum_nonneg fun i _ => hp i) ?_ ho' hn.1).mpr
    ⟨_, hx.merge f⟩
  rw [Finset.sum_fiberwise]; exact h1

/-- Lemma 2 of the written proof, for the last horizon. -/
theorem lastHorizon_le_merge {k : ℕ} {p o : Fin m → ℝ} {o' : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (ho : ∀ i, 0 < o i) (ho' : ∀ j, 0 < o' j) (f : Fin m → Fin k)
    (hb : BddAbove (horizons (fun j => ∑ i with f i = j, p i) o')) :
    lastHorizon p o ≤ lastHorizon (fun j => ∑ i with f i = j, p i) o' :=
  csSup_le' fun _ hn => le_csSup hb (horizons_subset_merge hp h1 ho ho' f hn)

/-- Lemma 3 of the written proof for two horses, as an equivalence. -/
theorem isMedianPoint_pairPoint_iff {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {u v : Fin m} (huv : u ≠ v) {r q : ℝ} (hu : p u = (1 - r) * q)
    (hv : p v = (1 - r) * (1 - q)) {k : ℝ} (hk0 : 0 ≤ k) (hkn : k ≤ n) :
    IsMedianPoint n p (pairPoint n u v k) ↔
      1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ k} ∧
      1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | k ≤ (runSumInt (ind u) w : ℝ)} := by
  constructor
  · intro h
    have g := pair_of_isMedianPoint_aux hp h1 (fun i => by
      unfold pairPoint; split_ifs <;> linarith) h huv hu hv
      fun i hiu hiv => by simp [pairPoint, hiu, hiv]
    simpa [pairPoint] using g
  · rintro ⟨h2, h3⟩
    exact isMedianPoint_pairPoint hp h1 huv hu hv h2 h3

/-- The last sentence of Lemma 3 for two horses: the coordinate is an integer. -/
theorem pairPoint_integer {u v : Fin m} (huv : u ≠ v) {r q : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hn : 1 ≤ n) {k : ℝ}
    (hle : 1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ k})
    (hge : 1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | k ≤ (runSumInt (ind u) w : ℝ)}) :
    ∃ j : ℤ, k = j := by
  have hbet := isBet_pair huv hq0 hq1
  have hpow : (1 - r) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hpow0 : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have hcompl := mass_add_compl (n := n) hbet.2 {w | (runSumInt (ind u) w : ℝ) ≤ k}
  by_contra hcon
  push Not at hcon
  have hle2 : mass n (pair u v q) {w | k ≤ (runSumInt (ind u) w : ℝ)} ≤
      mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ k}ᶜ :=
    mass_mono hbet.1 fun w hw => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      exact lt_of_le_of_ne hw (hcon _)
  have h2 := mul_le_mul_of_nonneg_left hle2 hpow0
  have h3 : (1 - r) ^ n * (mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ k} +
      mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ k}ᶜ) = (1 - r) ^ n := by
    rw [hcompl, mul_one]
  linarith

/-- Lemma 3 of the written proof for one horse, as an equivalence. -/
theorem isMedianPoint_single_iff {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (u : Fin m) : IsMedianPoint n p (fun i => if i = u then (n : ℝ) else 0) ↔
      1 / 2 ≤ p u ^ n := by
  classical
  have hone : mass n p {fun _ => u} = p u ^ n := by
    simp [mass, Set.indicator_apply, recordProb]
  constructor
  · intro h
    have h2 := h fun i => if i = u then 0 else 1
    have h3 : ∑ i, (if i = u then (0 : ℝ) else 1) * (if i = u then (n : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
    rw [h3] at h2
    have h4 := mass_add_compl (n := n) h1
      {w | 0 < runSum (fun i => if i = u then (0 : ℝ) else 1) w}
    have h5 := mass_mono (n := n) hp
      (A := {w | 0 < runSum (fun i => if i = u then (0 : ℝ) else 1) w}ᶜ)
      (B := {fun _ => u}) fun w hw => by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
        have hnn : ∀ t ∈ Finset.univ, (0 : ℝ) ≤ if w t = u then (0 : ℝ) else 1 := fun t _ => by
          split_ifs <;> norm_num
        have h6 : runSum (fun i => if i = u then (0 : ℝ) else 1) w = 0 :=
          le_antisymm hw (Finset.sum_nonneg hnn)
        have h7 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h6
        funext t
        by_contra hne
        have := h7 t (Finset.mem_univ t)
        simp [hne] at this
    rw [hone] at h5
    linarith
  · intro h g
    have h3 : ∑ i, g i * (if i = u then (n : ℝ) else 0) = g u * n := by simp
    rw [h3]
    have h4 := mass_add_compl (n := n) h1 {w | g u * n < runSum g w}
    have h5 := mass_mono (n := n) hp (A := {fun _ => u}) (B := {w | g u * n < runSum g w}ᶜ) (by
      rintro w rfl
      simp [runSum, mul_comm])
    rw [hone] at h5
    linarith

/-- Statement (3) of the written proof: once the variance is large, an integer `k` at distance more
than `1` from the mean has a tail of probability less than `1 / 2`. -/
theorem tail_lt_half_of_far : ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ (m n : ℕ) (p : Fin m → ℝ) (j : Fin m) (k : ℤ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → V₀ ≤ n * (p j * (1 - p j)) →
    ((k : ℝ) < n * p j - 1 → mass n p {w | runSumInt (ind j) w ≤ k} < 1 / 2) ∧
    (n * p j + 1 < k → mass n p {w | k ≤ runSumInt (ind j) w} < 1 / 2) := by
  obtain ⟨C, hC, h⟩ := binomial_expansion
  obtain ⟨V₀, hV₀, hpk⟩ := exists_div_le_peak hC (e := 1 / 6) (by norm_num)
  refine ⟨V₀, hV₀, fun m n p j k hp h1 hV => ?_⟩
  have hj0 := hp j
  have hj1 : p j ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  have hdiv := hpk _ hV
  have hpos := peak_pos (by linarith : 0 < (n : ℝ) * (p j * (1 - p j)))
  constructor
  · intro hk
    have a1 := Int.floor_le (n * p j - 1)
    have a2 := Int.lt_floor_add_one (n * p j - 1)
    have hle : k ≤ ⌊n * p j - 1⌋ := Int.le_floor.mpr hk.le
    set k' := ⌊n * p j - 1⌋
    have g := (abs_le.mp (h m n p j k' hp h1 (hV₀.trans hV)
      (by rw [abs_le]; constructor <;> linarith)).1).2
    have hmono := mass_mono (n := n) hp (A := {w | runSumInt (ind j) w ≤ k})
      (B := {w | runSumInt (ind j) w ≤ k'}) fun w hw => le_trans hw hle
    have hc : (k' : ℝ) - centre n (p j) + 1 / 2 ≤ -(1 / 3) := by rw [centre]; linarith
    have := mul_le_mul_of_nonneg_left hc hpos.le
    linarith
  · intro hk
    have a1 := Int.le_ceil (n * p j + 1)
    have a2 := Int.ceil_lt_add_one (n * p j + 1)
    have hle : ⌈n * p j + 1⌉ ≤ k := Int.ceil_le.mpr hk.le
    set k' := ⌈n * p j + 1⌉
    have g := (abs_le.mp (h m n p j k' hp h1 (hV₀.trans hV)
      (by rw [abs_le]; constructor <;> linarith)).2).2
    have hmono := mass_mono (n := n) hp (A := {w | k ≤ runSumInt (ind j) w})
      (B := {w | k' ≤ runSumInt (ind j) w}) fun w hw => le_trans hle hw
    have hc : centre n (p j) - (k' : ℝ) + 1 / 2 ≤ -(1 / 3) := by rw [centre]; linarith
    have := mul_le_mul_of_nonneg_left hc hpos.le
    linarith

/-- The description of `D(q)` for a fraction `q` in Section 7 of the written proof. -/
theorem mem_orbitClosure_rat_iff (x : ℚ) (t : UnitAddCircle) :
    t ∈ orbitClosure (x : ℝ) ↔ ∃ j : ℤ, t = (((j : ℝ) / x.den : ℝ) : UnitAddCircle) := by
  have hb : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  constructor
  · intro ht
    have hcl : IsClosed {s : UnitAddCircle | x.den • s = 0} :=
      isClosed_eq (continuous_const_smul _) continuous_const
    have h0 : x.den • t = 0 := by
      refine closure_minimal ?_ hcl ht
      rintro _ ⟨n, rfl⟩
      change x.den • ((((n : ℝ) + 1) * (x : ℝ) : ℝ) : UnitAddCircle) = 0
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
      refine ⟨(n + 1) * x.num, ?_⟩
      have hx : (x.den : ℝ) * (x : ℝ) = x.num := by exact_mod_cast x.den_mul_eq_num
      rw [zsmul_eq_mul, mul_one]
      push_cast
      linear_combination -((n : ℝ) + 1) * hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
    change x.den • ((y : ℝ) : UnitAddCircle) = 0 at h0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨j, hj⟩ := h0
    refine ⟨j, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hj
    change ((y : ℝ) : UnitAddCircle) = _
    congr 1
    rw [hj]; field_simp
  · rintro ⟨j, rfl⟩
    exact rat_mem_orbitClosure x j

end HorizonLawUndefeatedHorseRaceBets
