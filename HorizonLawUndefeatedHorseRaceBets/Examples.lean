/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Supplement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Two and three races between three horses

The probability of an event in two or three races as a finite sum, and the largest probability of an
open half-plane through the point `(1, 1, 1)` for three races between three equally likely horses.
These are the computations by hand in the written proof.
-/

@[expose] public section

namespace HorizonLawUndefeatedHorseRaceBets

/-- The mass of an event in two races, as a sum over the two winners. -/
theorem mass_two {m : ℕ} (p : Fin m → ℝ) (A : Set (Fin 2 → Fin m)) [DecidablePred (· ∈ A)] :
    mass 2 p A = ∑ i, ∑ j, if ![i, j] ∈ A then p i * p j else 0 := by
  rw [mass, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin m)) _ _ fun w => ?_
  have hw : ![w 0, w 1] = w := by ext t; fin_cases t <;> rfl
  simp [Set.indicator_apply, recordProb, Fin.prod_univ_two, hw]

/-- The mass of an event in three races with three equally likely horses, as a sum over the three
winners. -/
theorem mass_three (g : Fin 3 → ℝ) (s : ℝ) :
    mass 3 (fun _ : Fin 3 => 1 / 3) {w | s < runSum g w} =
      ∑ i, ∑ j, ∑ k, if s < g i + (g j + g k) then 1 / 27 else 0 := by
  classical
  rw [mass, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 3 => Fin 3), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun w => ?_
  have h2 : (Fin.cons i w : Fin 3 → Fin 3) 2 = w 1 := rfl
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, runSum, recordProb, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  norm_num [Fin.consEquiv, h2]

/-- With three equally likely horses and three races, every open half-plane whose boundary contains
the point `(1, 1, 1)` has mass at most `11/27`. -/
theorem uniform_three_races_le (g : Fin 3 → ℝ) :
    mass 3 (fun _ : Fin 3 => 1 / 3) {w | ∑ i, g i * 1 < runSum g w} ≤ 11 / 27 := by
  rw [mass_three]
  simp only [Fin.sum_univ_three, mul_one]
  generalize g 0 = a
  generalize g 1 = b
  generalize g 2 = c
  set F : ℝ → ℝ := fun y => if a + b + c < y then 1 / 27 else 0 with hF
  have hF0 : ∀ y, F y ≤ 1 / 27 := fun y => by simp only [hF]; split_ifs <;> norm_num
  have hnn : ∀ y, 0 ≤ F y := fun y => by simp only [hF]; split_ifs <;> norm_num
  have hpair : ∀ y z, y + z = 2 * (a + b + c) → F y + F z ≤ 1 / 27 := fun y z hyz => by
    simp only [hF]; split_ifs <;> linarith
  have htri : F (3 * a) + F (3 * b) + F (3 * c) ≤ 2 / 27 := by
    simp only [hF]; split_ifs <;> linarith
  have hmid : F (a + b + c) = 0 := by simp [hF]
  have h1 := hpair (2 * a + b) (2 * c + b) (by ring)
  have h2 := hpair (2 * a + c) (2 * b + c) (by ring)
  have h3 := hpair (2 * b + a) (2 * c + a) (by ring)
  change F _ + F _ + F _ + (F _ + F _ + F _) + (F _ + F _ + F _) +
    (F _ + F _ + F _ + (F _ + F _ + F _) + (F _ + F _ + F _)) +
    (F _ + F _ + F _ + (F _ + F _ + F _) + (F _ + F _ + F _)) ≤ _
  clear_value F
  ring_nf at h1 h2 h3 htri hmid ⊢
  linarith

/-- The value `11/27` is attained. -/
theorem uniform_three_races_eq :
    mass 3 (fun _ : Fin 3 => 1 / 3) {w | ∑ i, (![2, 1, -3] : Fin 3 → ℝ) i * 1 <
      runSum ![2, 1, -3] w} = 11 / 27 := by
  rw [mass_three]
  norm_num [Fin.sum_univ_three]

end HorizonLawUndefeatedHorseRaceBets
