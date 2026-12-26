/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Probabilities of sets of records

For weights `p` on `m` horses, `mass n p A` is the total weight of the records of `n` races in `A`.
When `p` is a probability vector this is the probability of `A`. `runSum v w` is the sum over the
races of the value of `v` at the winner, so it is the linear functional `v` of the win counts.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

variable {m n : ℕ}

/-- The total weight of the records of `n` races that lie in `A`. -/
def mass (n : ℕ) (p : Fin m → ℝ) (A : Set (Fin n → Fin m)) : ℝ :=
  ∑ w, A.indicator (recordProb p) w

/-- The sum over the races of the value of `v` at the winner. -/
def runSum (v : Fin m → ℝ) (w : Fin n → Fin m) : ℝ :=
  ∑ t, v (w t)

/-- The sum over the races of the integer value of `l` at the winner. -/
def runSumInt (l : Fin m → ℤ) (w : Fin n → Fin m) : ℤ :=
  ∑ t, l (w t)

/-- The point `x` is a median point of the win counts of `n` races: for every linear functional `v`
the probability that `v` is larger at the win counts than at `x` is at most `1 / 2`. This is
condition (H) of the written proof. -/
def IsMedianPoint (n : ℕ) (p : Fin m → ℝ) (x : Fin m → ℝ) : Prop :=
  ∀ v : Fin m → ℝ, mass n p {w | ∑ i, v i * x i < runSum v w} ≤ 1 / 2

theorem runSumInt_cast (l : Fin m → ℤ) (w : Fin n → Fin m) :
    ((runSumInt l w : ℤ) : ℝ) = runSum (fun i => (l i : ℝ)) w := by
  simp [runSumInt, runSum]

/-- The product rule behind every computation with independent races. -/
theorem sum_prod_records {R : Type} [CommSemiring R] (g : Fin m → R) :
    ∑ w : Fin n → Fin m, ∏ t, g (w t) = (∑ i, g i) ^ n := by
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  simp

theorem sum_recordProb (n : ℕ) (p : Fin m → ℝ) :
    ∑ w : Fin n → Fin m, recordProb p w = (∑ i, p i) ^ n :=
  sum_prod_records p

theorem recordProb_nonneg {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (w : Fin n → Fin m) :
    0 ≤ recordProb p w :=
  Finset.prod_nonneg fun t _ => hp (w t)

theorem mass_univ {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) : mass n p Set.univ = 1 := by
  simp [mass, sum_recordProb, h1]

theorem mass_empty (p : Fin m → ℝ) : mass n p ∅ = 0 := by simp [mass]

theorem mass_nonneg {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (A : Set (Fin n → Fin m)) :
    0 ≤ mass n p A :=
  Finset.sum_nonneg fun w _ => Set.indicator_nonneg (fun w _ => recordProb_nonneg hp w) w

theorem mass_mono {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) {A B : Set (Fin n → Fin m)} (h : A ⊆ B) :
    mass n p A ≤ mass n p B :=
  Finset.sum_le_sum fun w _ =>
    Set.indicator_le_indicator_of_subset h (fun w => recordProb_nonneg hp w) w

theorem mass_union {p : Fin m → ℝ} {A B : Set (Fin n → Fin m)} (h : Disjoint A B) :
    mass n p (A ∪ B) = mass n p A + mass n p B := by
  simp only [mass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [Set.indicator_union_of_disjoint h]

theorem mass_add_compl {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) (A : Set (Fin n → Fin m)) :
    mass n p A + mass n p Aᶜ = 1 := by
  rw [← mass_union disjoint_compl_right, Set.union_compl_self, mass_univ h1]

theorem mass_le_one {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (A : Set (Fin n → Fin m)) : mass n p A ≤ 1 := by
  linarith [mass_add_compl (n := n) h1 A, mass_nonneg hp Aᶜ]

theorem mass_trichotomy {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) (l : Fin m → ℤ) (k : ℤ) :
    mass n p {w | k < runSumInt l w} + mass n p {w | runSumInt l w < k} +
      mass n p {w | runSumInt l w = k} = 1 := by
  rw [← mass_union, ← mass_union, ← mass_univ (n := n) h1]
  · congr 1
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega
  · rw [Set.disjoint_left]
    intro w hw hw'
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hw hw'
    omega
  · rw [Set.disjoint_left]
    intro w hw hw'
    simp only [Set.mem_ofPred_eq] at hw hw'
    omega

/-- The final wealth is the product over the races of the return `b i * o i` on the winner `i`. -/
theorem finalWealth_eq_prod_races (o b : Fin m → ℝ) (w : Fin n → Fin m) :
    finalWealth o b w = ∏ t, b (w t) * o (w t) := by
  simp only [finalWealth, winCount]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := w)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => b i * o i), Finset.prod_const]
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

/-- The odds cancel in a comparison of two bets on the same record. -/
theorem finalWealth_lt_iff {o : Fin m → ℝ} (ho : ∀ i, 0 < o i) (b c : Fin m → ℝ)
    (w : Fin n → Fin m) :
    finalWealth o b w < finalWealth o c w ↔ ∏ t, b (w t) < ∏ t, c (w t) := by
  rw [finalWealth_eq_prod_races, finalWealth_eq_prod_races, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  exact mul_lt_mul_iff_left₀ (Finset.prod_pos fun t _ => ho (w t))

theorem beatProb_eq_mass {o : Fin m → ℝ} (ho : ∀ i, 0 < o i) (p b c : Fin m → ℝ) :
    beatProb n p o b c = mass n p {w | ∏ t, b (w t) < ∏ t, c (w t)} := by
  classical
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ∏ t, b (w t) < ∏ t, c (w t)
  · rw [ite_eq_left ((finalWealth_lt_iff ho b c w).mpr h), Set.indicator_of_mem (by exact h)]
  · rw [ite_eq_right (mt (finalWealth_lt_iff ho b c w).mp h),
      Set.indicator_of_notMem (by exact h)]

/-- Merging horses: the image of the record law under a map of the horses is the record law of the
merged weights. This is the step `AN` is multinomial in Lemma 2 of the written proof. -/
theorem mass_preimage {k : ℕ} (p : Fin m → ℝ) (f : Fin m → Fin k) (A : Set (Fin n → Fin k)) :
    mass n p {w | f ∘ w ∈ A} = mass n (fun j => ∑ i with f i = j, p i) A := by
  classical
  have key : ∀ w' : Fin n → Fin k, recordProb (fun j => ∑ i with f i = j, p i) w' =
      ∑ w : Fin n → Fin m with f ∘ w = w', recordProb p w := by
    intro w'
    simp only [recordProb]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp [Fintype.mem_piFinset, funext_iff]
  simp only [mass, Set.indicator_apply, key]
  rw [← Finset.sum_fiberwise (g := fun w : Fin n → Fin m => f ∘ w)]
  refine Finset.sum_congr rfl fun w' _ => ?_
  by_cases h : w' ∈ A
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ite_eq_left]
    simpa [(Finset.mem_filter.mp hw).2] using h
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [ite_eq_right]
    simpa [(Finset.mem_filter.mp hw).2] using h

end HorizonLawUndefeatedHorseRaceBets
