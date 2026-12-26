/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Records
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Undefeated bets are half-space medians

Lemma 1 and Lemma 2 of the written proof. For nonnegative win probabilities and positive odds, a bet
`b` is undefeated at horizon `n` exactly when `n b` is a median point of the win counts. A median
point stays one when horses are merged.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Filter Topology

variable {m n : ℕ}

theorem runSum_sub_const (v : Fin m → ℝ) (a : ℝ) (w : Fin n → Fin m) :
    runSum (fun i => v i - a) w = runSum v w - n * a := by
  simp [runSum, Finset.sum_sub_distrib]

/-- The rival bets of the second half of Lemma 1. -/
def rival (b v : Fin m → ℝ) (e : ℝ) (i : Fin m) : ℝ :=
  (1 - e ^ 2) * (b i * (1 + e * v i)) + e ^ 2 / m

theorem isBet_rival {b v : Fin m → ℝ} (hb : IsBet b) (hv : ∑ i, v i * b i = 0) {e : ℝ}
    (he : e ^ 2 ≤ 1) (hev : ∀ i, 0 ≤ 1 + e * v i) : IsBet (rival b v e) := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hb.1 i
    have h2 := hev i
    have h3 : 0 ≤ 1 - e ^ 2 := by linarith
    unfold rival
    positivity
  · have hm : (m : ℝ) ≠ 0 := by
      rintro h
      have : m = 0 := by exact_mod_cast h
      subst this
      simpa using hb.2
    have h : ∑ i, b i * (1 + e * v i) = 1 := by
      have : ∀ i, b i * (1 + e * v i) = b i + e * (v i * b i) := fun i => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hb.2]
      ring
    simp only [rival, Finset.sum_add_distrib, ← Finset.mul_sum, h, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem eventually_rival_wins {b v : Fin m → ℝ} (hb : IsBet b) (w : Fin n → Fin m)
    (hw : 0 < runSum v w) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ 2 ≤ 1 → (∀ i, 0 ≤ 1 + e * v i) →
      ∏ t, b (w t) < ∏ t, rival b v e (w t) := by
  have hpos : ∀ e : ℝ, 0 < e → e ^ 2 ≤ 1 → (∀ i, 0 ≤ 1 + e * v i) → ∀ t,
      (1 - e ^ 2) * (b (w t) * (1 + e * v (w t))) < rival b v e (w t) := by
    intro e he _ _ t
    have hm : (0 : ℝ) < m := by exact_mod_cast (w t).pos
    unfold rival
    have : 0 < e ^ 2 / m := by positivity
    linarith
  by_cases hz : ∃ t, b (w t) = 0
  · obtain ⟨t, ht⟩ := hz
    filter_upwards [self_mem_nhdsWithin] with e he h1 h2
    rw [Finset.prod_eq_zero (Finset.mem_univ t) ht]
    refine Finset.prod_pos fun s _ => lt_of_le_of_lt ?_ (hpos e he h1 h2 s)
    have := hb.1 (w s)
    have := h2 (w s)
    have h3 : 0 ≤ 1 - e ^ 2 := by linarith
    positivity
  · push Not at hz
    have hbpos : ∀ t, 0 < b (w t) := fun t => lt_of_le_of_ne (hb.1 _) (Ne.symm (hz t))
    have hd : HasDerivAt (fun e : ℝ => ∏ t, ((1 - e ^ 2) * (1 + e * v (w t)))) (runSum v w) 0 := by
      have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun t (e : ℝ) => (1 - e ^ 2) * (1 + e * v (w t))) (f' := fun t => v (w t)) (x := 0)
        (fun t _ => by
          have h1 : HasDerivAt (fun e : ℝ => 1 - e ^ 2) 0 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1
          have h2 : HasDerivAt (fun e : ℝ => 1 + e * v (w t)) (v (w t)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (w t))).const_add 1
          simpa using h1.fun_mul h2)
      simpa [runSum] using h
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hw)
    have hs' := (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => ne_of_gt hx)) hs
    filter_upwards [self_mem_nhdsWithin, hs'] with e he hsl h1 h2
    have he' : (0 : ℝ) < e := he
    have hgt : 1 < ∏ t, ((1 - e ^ 2) * (1 + e * v (w t))) := by
      have hsl' : (0 : ℝ) < slope (fun e : ℝ => ∏ t, ((1 - e ^ 2) * (1 + e * v (w t)))) 0 e := hsl
      rw [slope_def_field] at hsl'
      have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < e - 0)).mp hsl'
      simp at this
      linarith
    have hprod : 0 < ∏ t, b (w t) := Finset.prod_pos fun t _ => hbpos t
    calc ∏ t, b (w t) < (∏ t, b (w t)) * ∏ t, ((1 - e ^ 2) * (1 + e * v (w t))) := by
          nlinarith
      _ = ∏ t, (1 - e ^ 2) * (b (w t) * (1 + e * v (w t))) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun t _ => by ring
      _ ≤ ∏ t, rival b v e (w t) := by
          refine Finset.prod_le_prod₀ (fun t _ => ?_) fun t _ => (hpos e he' h1 h2 t).le
          have := hbpos t
          have := h2 (w t)
          have h3 : 0 ≤ 1 - e ^ 2 := by linarith
          positivity

/-- The first half of Lemma 1: for each rival, a linear functional that vanishes at `b` and is
positive at the win counts of every record on which the rival wins. -/
theorem runSum_pos_of_wins {b c : Fin m → ℝ} (hb : IsBet b) (hc : IsBet c) :
    ∃ v : Fin m → ℝ, ∑ i, v i * b i = 0 ∧ ∀ w : Fin n → Fin m,
      ∏ t, b (w t) < ∏ t, c (w t) → 0 < runSum v w := by
  classical
  set s : ℝ := ∑ i with 0 < b i, c i with hs
  have hs1 : s ≤ 1 := by
    rw [← hc.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hc.1 i
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hc.1 i
  have hbz : ∀ i, ¬ 0 < b i → b i = 0 := fun i h => le_antisymm (not_lt.mp h) (hb.1 i)
  refine ⟨fun i => if 0 < b i then c i / b i - s else n + 1, ?_, fun w hw => ?_⟩
  · have h1 : ∀ i, (if 0 < b i then c i / b i - s else (n + 1 : ℝ)) * b i =
        (if 0 < b i then c i else 0) - s * b i := by
      intro i
      split_ifs with h
      · field_simp
      · rw [hbz i h]; ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hb.2, ← Finset.sum_filter]
    rw [← hs]; ring
  · have hge : ∀ i, -1 ≤ (if 0 < b i then c i / b i - s else (n + 1 : ℝ)) := by
      intro i
      split_ifs with h
      · have : 0 ≤ c i / b i := div_nonneg (hc.1 i) h.le
        linarith
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    by_cases hz : ∃ t, ¬ 0 < b (w t)
    · obtain ⟨t, ht⟩ := hz
      rw [runSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), ite_eq_right ht]
      have h2 : ∑ x ∈ Finset.univ.erase t, (-1 : ℝ) ≤ ∑ x ∈ Finset.univ.erase t,
          (if 0 < b (w x) then c (w x) / b (w x) - s else (n + 1 : ℝ)) :=
        Finset.sum_le_sum fun x _ => hge (w x)
      have h3 : ((Finset.univ.erase t).card : ℝ) ≤ n := by
        have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin n))) (a := t)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      simp only [Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    · push Not at hz
      have hprod : 0 < ∏ t, b (w t) := Finset.prod_pos fun t _ => hz t
      have h1 : 1 < ∏ t, c (w t) / b (w t) := by
        rw [Finset.prod_div_distrib, lt_div_iff₀ hprod, one_mul]
        exact hw
      have h2 : ∏ t, c (w t) / b (w t) ≤ Real.exp (∑ t, (c (w t) / b (w t) - 1)) := by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun t _ => div_nonneg (hc.1 _) (hz t).le) fun t _ => ?_
        linarith [Real.add_one_le_exp (c (w t) / b (w t) - 1)]
      have h3 : 0 < ∑ t, (c (w t) / b (w t) - 1) := by
        by_contra hcon
        have := Real.exp_le_one_iff.mpr (not_lt.mp hcon)
        linarith
      refine lt_of_lt_of_le h3 (Finset.sum_le_sum fun t _ => ?_)
      have := hz t
      simp only [ite_eq_left this]
      linarith

/-- Lemma 1 of the written proof. -/
theorem undefeated_iff_isMedianPoint {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) {o : Fin m → ℝ}
    (ho : ∀ i, 0 < o i) {b : Fin m → ℝ} (hb : IsBet b) :
    Undefeated n p o b ↔ IsMedianPoint n p fun i => n * b i := by
  constructor
  · intro h v
    set a := ∑ i, v i * b i with ha
    have hv : ∑ i, (v i - a) * b i = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hb.2]
      rw [← ha]; ring
    have hset : {w : Fin n → Fin m | ∑ i, v i * (n * b i) < runSum v w} =
        {w | 0 < runSum (fun i => v i - a) w} := by
      ext w
      have : ∑ i, v i * (n * b i) = n * a := by
        rw [ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Set.mem_ofPred_eq, this, runSum_sub_const, sub_pos]
    rw [hset]
    have hall : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ w : Fin n → Fin m,
        0 < runSum (fun i => v i - a) w → e ^ 2 ≤ 1 → (∀ i, 0 ≤ 1 + e * (v i - a)) →
          ∏ t, b (w t) < ∏ t, rival b (fun i => v i - a) e (w t) := by
      refine eventually_all.mpr fun w => ?_
      by_cases hw : 0 < runSum (fun i => v i - a) w
      · filter_upwards [eventually_rival_wins hb w hw] with e he _ using he
      · exact Eventually.of_forall fun e hw' => absurd hw' hw
    have hsq : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ 2 ≤ 1 := by
      refine nhdsWithin_le_nhds ?_
      have : Tendsto (fun e : ℝ => e ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact this.eventually (ge_mem_nhds one_pos)
    have hlin : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ 1 + e * (v i - a) := by
      refine nhdsWithin_le_nhds (eventually_all.mpr fun i => ?_)
      have : Tendsto (fun e : ℝ => 1 + e * (v i - a)) (𝓝 0) (𝓝 1) := by
        have hc : Continuous fun e : ℝ => 1 + e * (v i - a) := by fun_prop
        simpa using hc.tendsto 0
      exact this.eventually (le_mem_nhds one_pos)
    obtain ⟨e, h1, h2, h3⟩ := (hall.and (hsq.and hlin)).exists
    have := h _ (isBet_rival hb hv h2 h3)
    rw [beatProb_eq_mass ho] at this
    exact le_trans (mass_mono hp fun w hw => h1 w hw h2 h3) this
  · intro h c hc
    obtain ⟨v, hv, hw⟩ := runSum_pos_of_wins (n := n) hb hc
    rw [beatProb_eq_mass ho]
    refine le_trans (mass_mono hp fun w hw' => ?_) (h v)
    have : ∑ i, v i * (n * b i) = 0 := by
      have : ∑ i, v i * (n * b i) = n * ∑ i, v i * b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hv, mul_zero]
    simpa only [Set.mem_ofPred_eq, this] using hw w hw'

/-- Lemma 2 of the written proof, for median points. -/
theorem IsMedianPoint.merge {k : ℕ} {p x : Fin m → ℝ} (h : IsMedianPoint n p x)
    (f : Fin m → Fin k) :
    IsMedianPoint n (fun j => ∑ i with f i = j, p i) (fun j => ∑ i with f i = j, x i) := by
  classical
  intro v
  rw [← mass_preimage]
  refine le_of_eq_of_le ?_ (h fun i => v (f i))
  congr 1
  ext w
  have : ∑ j, v j * ∑ i with f i = j, x i = ∑ i, v (f i) * x i := by
    rw [← Finset.sum_fiberwise (g := f)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  simp [this, runSum]

end HorizonLawUndefeatedHorseRaceBets
