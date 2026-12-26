/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Records

/-!
# Odds and order do not matter

The set of horizons with an undefeated bet, and so the last horizon, is unchanged when the horses
are relisted and when positive odds are replaced by other positive odds.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

variable {m n : ℕ}

theorem IsBet.comp_perm {b : Fin m → ℝ} (hb : IsBet b) (s : Equiv.Perm (Fin m)) :
    IsBet (b ∘ s) :=
  ⟨fun i => hb.1 (s i), by rw [← hb.2]; exact Equiv.sum_comp s b⟩

/-- Relisting the horses relabels the records and keeps every comparison of two bets. -/
theorem beatProb_comp_perm {o o' : Fin m → ℝ} (ho : ∀ i, 0 < o i) (ho' : ∀ i, 0 < o' i)
    (p b c : Fin m → ℝ) (s : Equiv.Perm (Fin m)) :
    beatProb n (p ∘ s) o' (b ∘ s) (c ∘ s) = beatProb n p o b c := by
  classical
  rw [beatProb_eq_mass ho', beatProb_eq_mass ho]
  simp only [mass]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) s) _ _ fun w => ?_
  simp [Set.indicator_apply, recordProb]

theorem horizons_subset_comp_perm {o o' : Fin m → ℝ} (ho : ∀ i, 0 < o i) (ho' : ∀ i, 0 < o' i)
    (p : Fin m → ℝ) (s : Equiv.Perm (Fin m)) : horizons p o ⊆ horizons (p ∘ s) o' := by
  rintro n ⟨hn, b, hb, h⟩
  refine ⟨hn, b ∘ s, hb.comp_perm s, fun c hc => ?_⟩
  have hc' : c = (c ∘ s.symm) ∘ s := by ext i; simp
  rw [hc', beatProb_comp_perm ho ho']
  exact h _ (hc.comp_perm s.symm)

theorem horizons_comp_perm {o o' : Fin m → ℝ} (ho : ∀ i, 0 < o i) (ho' : ∀ i, 0 < o' i)
    (p : Fin m → ℝ) (s : Equiv.Perm (Fin m)) : horizons (p ∘ s) o' = horizons p o := by
  refine Set.Subset.antisymm ?_ (horizons_subset_comp_perm ho ho' p s)
  have h := horizons_subset_comp_perm ho' ho (p ∘ s) s.symm
  have h2 : (p ∘ s) ∘ s.symm = p := by ext i; simp
  rwa [h2] at h

end HorizonLawUndefeatedHorseRaceBets
