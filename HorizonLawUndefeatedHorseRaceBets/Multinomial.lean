/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Records
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The win counts are multinomial
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

variable {m n : ℕ}

theorem sum_winCount (w : Fin n → Fin m) : ∑ i, winCount w i = n := by
  simp only [winCount]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
  simp

theorem prod_races_eq_prod_pow {R : Type} [CommMonoid R] (g : Fin m → R) (w : Fin n → Fin m) :
    ∏ t, g (w t) = ∏ i, g i ^ winCount w i := by
  simp only [winCount]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := w)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g i), Finset.prod_const]
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

/-- The number of records with given win counts, read off from the multinomial theorem for
polynomials. -/
theorem card_winCount_eq (k : Fin m → ℕ) (hk : ∑ i, k i = n) :
    (Finset.univ.filter fun w : Fin n → Fin m => winCount w = k).card =
      Nat.multinomial Finset.univ k := by
  classical
  have mon : ∀ j : Fin m → ℕ, ∏ i, (MvPolynomial.X i : MvPolynomial (Fin m) ℕ) ^ j i =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j) 1 := by
    intro j
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  have h1 := sum_prod_records (n := n) (fun i => (MvPolynomial.X i : MvPolynomial (Fin m) ℕ))
  rw [Finset.sum_pow_eq_sum_piAntidiag] at h1
  have h2 := congrArg (fun q => q.coeff (Finsupp.equivFunOnFinite.symm k)) h1
  simp only [prod_races_eq_prod_pow, mon, MvPolynomial.coeff_sum, ← map_natCast
    (MvPolynomial.C (σ := Fin m) (R := ℕ)), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq] at h2
  rw [Finset.card_filter]
  rw [h2]
  simp [Finset.mem_piAntidiag, hk]

/-- The win counts are multinomial, and the records carry a probability distribution. -/
theorem winCount_multinomial_aux (p : Fin m → ℝ) (hpos : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    (∀ w : Fin n → Fin m, 0 < recordProb p w ∧ ∑ i, winCount w i = n) ∧
    ∑ w : Fin n → Fin m, recordProb p w = 1 ∧
    ∀ k : Fin m → ℕ, ∑ i, k i = n →
      ∑ w : Fin n → Fin m, (if winCount w = k then recordProb p w else 0) =
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i, p i ^ k i := by
  refine ⟨fun w => ⟨Finset.prod_pos fun t _ => hpos (w t), sum_winCount w⟩,
    by rw [sum_recordProb, hsum, one_pow], fun k hk => ?_⟩
  rw [← Finset.sum_filter, ← card_winCount_eq k hk, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [recordProb, prod_races_eq_prod_pow, (Finset.mem_filter.mp hw).2]

end HorizonLawUndefeatedHorseRaceBets
