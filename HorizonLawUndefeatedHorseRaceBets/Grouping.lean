/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.RangeLarge
public import HorizonLawUndefeatedHorseRaceBets.RangeSmall
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Merging a race into three groups of horses

The two ranges of the expected count of the rarest of three horses are combined, and the result is
carried to any larger number of horses by merging them into three groups (Proposition 5 and
Section 5 of the written proof).
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Real

variable {m n : ℕ}

/-- Three horses with parameters in decreasing order, all ranges of `n c` together. -/
theorem sorted_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c q : ℝ) (x : Fin 3 → ℝ), Sorted c q → 1 ≤ n →
    IsMedianPoint n (tri c q) x → 0 ≤ x 2 → (n : ℝ) ^ 3 * (q * c ^ 2) ≤ C := by
  obtain ⟨L, hL, hlarge⟩ := no_median_large
  obtain ⟨C, hC, hsmall⟩ := median_small hL
  refine ⟨C, hC, fun n c q x h hn hx hx0 => ?_⟩
  rcases le_total L (n * c) with hle | hle
  · exact absurd hx (hlarge n c q x h hn hle)
  · calc _ = n * q * (n * c) ^ 2 := by ring
      _ ≤ C := hsmall n c q x h hn hle hx hx0

/-- Three horses in any order. -/
theorem three_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p x : Fin 3 → ℝ) (d₁ d₂ : ℝ), 0 ≤ d₁ → 0 < d₂ →
    (∀ i, d₂ ≤ p i) → (∀ i, d₁ ≤ 1 - p i) → ∑ i, p i = 1 → 1 ≤ n → (∀ i, 0 ≤ x i) →
    IsMedianPoint n p x → (n : ℝ) ^ 3 * (d₁ * d₂ ^ 2) ≤ C := by
  obtain ⟨C, hC, hb⟩ := sorted_bound
  refine ⟨2 * C, by positivity, fun n p x d₁ d₂ h1 h2 hp2 hp1 hsum hn hx0 hx => ?_⟩
  set s := Tuple.sort fun i => -p i with hs
  have hmono := Tuple.monotone_sort fun i => -p i
  have a01 : p (s 1) ≤ p (s 0) := by
    have := hmono (show (0 : Fin 3) ≤ 1 by decide)
    simpa using this
  have a12 : p (s 2) ≤ p (s 1) := by
    have := hmono (show (1 : Fin 3) ≤ 2 by decide)
    simpa using this
  have hsum' : p (s 0) + p (s 1) + p (s 2) = 1 := by
    rw [← hsum, ← Equiv.sum_comp s p, Fin.sum_univ_three]
  have g0 := hp2 (s 0)
  have g1 := hp2 (s 1)
  have g2 := hp2 (s 2)
  have hmerge : ∀ y : Fin 3 → ℝ, (fun j => ∑ i with s.symm i = j, y i) = fun j => y (s j) := by
    intro y; funext j
    have : (Finset.univ.filter fun i => s.symm i = j) = {s j} := by
      ext i; simp [Equiv.symm_apply_eq]
    rw [this, Finset.sum_singleton]
  have hm := hx.merge s.symm
  rw [hmerge, hmerge] at hm
  set c := p (s 2) with hc
  have hc1 : 0 < 1 - c := by linarith
  set q := p (s 1) / (1 - c) with hq
  have hq1 : (1 - c) * q = p (s 1) := by rw [hq]; field_simp
  have htri : (fun j => p (s j)) = tri c q := by
    funext j
    fin_cases j
    · change p (s 0) = (1 - c) * (1 - q)
      rw [mul_sub, hq1]; linarith
    · exact hq1.symm
    · rfl
  rw [htri] at hm
  have hsort : Sorted c q := ⟨by linarith, by linarith, by
    rw [hq, div_le_iff₀ hc1]; linarith, by rw [hq1]; exact a12⟩
  have hfin := hb n c q _ hsort hn hm (hx0 _)
  have hq2 : p (s 1) ≤ q := by
    rw [← hq1]; exact mul_le_of_le_one_left hsort.q_pos.le (by linarith)
  have hd1 : d₁ ≤ 2 * q := by linarith [hp1 (s 0)]
  have hd2 : d₂ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h2.le g2 2
  calc (n : ℝ) ^ 3 * (d₁ * d₂ ^ 2) ≤ (n : ℝ) ^ 3 * (2 * q * c ^ 2) := by
        have := hsort.q_pos
        gcongr
    _ = 2 * ((n : ℝ) ^ 3 * (q * c ^ 2)) := by ring
    _ ≤ _ := by linarith

/-- Any number of horses, merged into the groups `A`, `B` and the rest. -/
theorem group_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (p x : Fin m → ℝ) (A B : Finset (Fin m))
    (d₁ d₂ : ℝ), 0 ≤ d₁ → 0 < d₂ → Disjoint A B →
    d₂ ≤ ∑ i ∈ A, p i → d₂ ≤ ∑ i ∈ B, p i → d₂ ≤ 1 - ∑ i ∈ A, p i - ∑ i ∈ B, p i →
    d₁ ≤ 1 - ∑ i ∈ A, p i → d₁ ≤ 1 - ∑ i ∈ B, p i → d₁ ≤ ∑ i ∈ A, p i + ∑ i ∈ B, p i →
    ∑ i, p i = 1 → 1 ≤ n → (∀ i, 0 ≤ x i) → IsMedianPoint n p x →
    (n : ℝ) ^ 3 * (d₁ * d₂ ^ 2) ≤ C := by
  classical
  obtain ⟨C, hC, hb⟩ := three_bound
  refine ⟨C, hC, fun m n p x A B d₁ d₂ h1 h2 hAB a1 a2 a3 b1 b2 b3 hsum hn hx0 hx => ?_⟩
  set f : Fin m → Fin 3 := fun i => if i ∈ A then 0 else if i ∈ B then 1 else 2 with hf
  have hm := hx.merge f
  have e0 : ∑ i with f i = 0, p i = ∑ i ∈ A, p i := by
    congr 1; ext i
    simp only [hf, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h h' <;> simp [h]
  have e1 : ∑ i with f i = 1, p i = ∑ i ∈ B, p i := by
    congr 1; ext i
    simp only [hf, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h h'
    · simp [Finset.disjoint_left.mp hAB h]
    · simp [h']
    · simp [h']
  have htot : ∑ j : Fin 3, ∑ i with f i = j, p i = 1 := by
    rw [Finset.sum_fiberwise]; exact hsum
  have e2 : ∑ i with f i = 2, p i = 1 - ∑ i ∈ A, p i - ∑ i ∈ B, p i := by
    rw [Fin.sum_univ_three, e0, e1] at htot; linarith
  refine hb n _ _ d₁ d₂ h1 h2 (fun j => ?_) (fun j => ?_) htot hn
    (fun j => Finset.sum_nonneg fun i _ => hx0 i) hm
  · fin_cases j
    · exact e0.symm ▸ a1
    · exact e1.symm ▸ a2
    · exact e2.symm ▸ a3
  · fin_cases j
    · change d₁ ≤ 1 - ∑ i with f i = 0, p i
      rw [e0]; exact b1
    · change d₁ ≤ 1 - ∑ i with f i = 1, p i
      rw [e1]; exact b2
    · change d₁ ≤ 1 - ∑ i with f i = 2, p i
      rw [e2]; linarith

/-- Small terms can be collected until their sum passes a given level by at most one term. -/
theorem exists_subset_sum {ι : Type} [DecidableEq ι] {f : ι → ℝ} {M θ : ℝ} (hθ : 0 ≤ θ)
    (hM : 0 ≤ M) (s : Finset ι) (hf : ∀ i ∈ s, f i ≤ M) (hs : θ ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, θ ≤ ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ θ + M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, hs, by rw [Finset.sum_empty]; linarith⟩
  | insert a s ha ih =>
    rcases le_or_gt θ (∑ i ∈ s, f i) with h | h
    · obtain ⟨t, h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h
      exact ⟨t, h1.trans (Finset.subset_insert a s), h2⟩
    · refine ⟨insert a s, subset_rfl, hs, ?_⟩
      rw [Finset.sum_insert ha]
      have := hf a (Finset.mem_insert_self a s)
      linarith

/-- The upper bound for every number of horses, in terms of the two largest probabilities. -/
theorem median_horizon_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (p x : Fin m → ℝ) (u v : Fin m),
    u ≠ v → (∀ i, 0 < p i) → ∑ i, p i = 1 → p v ≤ p u → (∀ i, i ≠ u → p i ≤ p v) →
    0 < 1 - p u - p v → 1 ≤ n → (∀ i, 0 ≤ x i) → IsMedianPoint n p x →
    (n : ℝ) ^ 3 * ((1 - p u) * (1 - p u - p v) ^ 2) ≤ C := by
  obtain ⟨C, hC, hb⟩ := group_bound
  refine ⟨729 * C, by positivity, fun m n p x u v huv hp hsum hvu hle hr hn hx0 hx => ?_⟩
  have pu := hp u
  have pv := hp v
  have hle' : ∀ i, p i ≤ p u := fun i => by
    by_cases h : i = u
    · rw [h]
    · exact (hle i h).trans hvu
  have hbig := hb m n p x
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  set e := 1 - p u with he
  have hr1 : (e - p v) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
  rcases le_or_gt (e - p v) (p v) with hA | hA
  · -- the two likely horses and the rest
    have g := hbig {u} {v} e (e - p v) (by linarith) hr (by simpa using huv)
    simp only [Finset.sum_singleton] at g
    have := g (by linarith) hA (by linarith) le_rfl (by linarith) (by linarith) hsum hn hx0 hx
    linarith
  rcases le_or_gt (1 / 3) (p u) with hB | hB
  · -- the favourite and two groups of the others
    have hsumE : ∑ i ∈ Finset.univ.erase u, p i = e := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ u)
      linarith
    obtain ⟨t, ht, t1, t2⟩ := exists_subset_sum (f := p) (M := p v) (θ := e / 4) (by linarith)
      pv.le (Finset.univ.erase u) (fun i hi => hle i (Finset.ne_of_mem_erase hi))
      (by rw [hsumE]; linarith)
    have hd : Disjoint ({u} : Finset (Fin m)) t := by
      rw [Finset.disjoint_singleton_left]
      exact fun h => Finset.notMem_erase u _ (ht h)
    have g := hbig {u} t (e / 4) (e / 4) (by linarith) (by linarith) hd
    simp only [Finset.sum_singleton] at g
    have g' := g (by linarith) t1 (by linarith) (by linarith) (by linarith) (by linarith)
      hsum hn hx0 hx
    have e1 : (n : ℝ) ^ 3 * (e * (e - p v) ^ 2) ≤ (n : ℝ) ^ 3 * (e * e ^ 2) := by
      have : 0 ≤ e := by linarith
      gcongr
    have e2 : (n : ℝ) ^ 3 * (e / 4 * (e / 4) ^ 2) = (n : ℝ) ^ 3 * (e * e ^ 2) / 64 := by ring
    linarith
  · -- three groups of small horses
    obtain ⟨A, -, t1, t2⟩ := exists_subset_sum (f := p) (M := 1 / 3) (θ := 1 / 9) (by norm_num)
      (by norm_num) Finset.univ (fun i _ => (hle' i).trans hB.le) (by rw [hsum]; norm_num)
    have hsumA : ∑ i ∈ Finset.univ \ A, p i = 1 - ∑ i ∈ A, p i := by
      have := Finset.sum_sdiff (f := p) (Finset.subset_univ A)
      linarith
    obtain ⟨B, hBs, s1, s2⟩ := exists_subset_sum (f := p) (M := 1 / 3) (θ := 1 / 9) (by norm_num)
      (by norm_num) (Finset.univ \ A) (fun i _ => (hle' i).trans hB.le)
      (by rw [hsumA]; linarith)
    have hd : Disjoint A B := (Finset.disjoint_sdiff).mono_right hBs
    have g := hbig A B (1 / 9) (1 / 9) (by norm_num) (by norm_num) hd t1 s1 (by linarith)
      (by linarith) (by linarith) (by linarith) hsum hn hx0 hx
    have e1 : e * (e - p v) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ e := by linarith
      have h1 : e ≤ 1 := by linarith
      calc e * (e - p v) ^ 2 ≤ 1 * 1 ^ 2 := by gcongr; linarith
        _ = 1 := by norm_num
    have e2 := mul_le_mul_of_nonneg_left e1 hn0
    have e3 : (n : ℝ) ^ 3 * (1 / 9 * (1 / 9) ^ 2) = (n : ℝ) ^ 3 / 729 := by ring
    linarith

end HorizonLawUndefeatedHorseRaceBets
