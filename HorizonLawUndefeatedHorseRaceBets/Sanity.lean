/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Main
public import HorizonLawUndefeatedHorseRaceBets.Examples
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Tests of the definitions and witnesses for the hypotheses

Every definition has a test that holds and a test that fails. Each group of hypotheses in the two
theorems of `Challenge.lean` has a witness.
-/

@[expose] public section

namespace HorizonLawUndefeatedHorseRaceBets.Sanity

open Filter Topology

/-! ## Bets, win counts and record probabilities -/

/-- Staking everything on one horse is a bet, although the other stakes are zero. -/
theorem isBet_single : IsBet (![1, 0, 0] : Fin 3 → ℝ) := by
  refine ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩

/-- Stakes that add up to `3/2` are not a bet. -/
theorem not_isBet_of_sum : ¬ IsBet (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) := by
  rintro ⟨-, h⟩
  norm_num [Fin.sum_univ_three] at h

/-- Stakes that add up to `1` with a negative entry are not a bet. -/
theorem not_isBet_of_neg : ¬ IsBet (![1, 1, -1] : Fin 3 → ℝ) := by
  rintro ⟨h, -⟩
  have := h 2
  norm_num at this

/-- Horse `0` wins two of the three races `0, 1, 0`. -/
theorem winCount_example : winCount (![0, 1, 0] : Fin 3 → Fin 3) 0 = 2 := by decide

/-- Horse `2` does not win any race of the record `0, 1, 0`. -/
theorem winCount_example_ne : winCount (![0, 1, 0] : Fin 3 → Fin 3) 2 ≠ 1 := by decide

/-- The record `0, 1` has probability `1/2 * 1/4`. -/
theorem recordProb_example :
    recordProb (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) (![0, 1] : Fin 2 → Fin 3) = 1 / 8 := by
  norm_num [recordProb, Fin.prod_univ_two]

/-- The record `1, 1` has probability `1/16`, not `1/4`. -/
theorem recordProb_example_ne :
    recordProb (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) (![1, 1] : Fin 2 → Fin 3) ≠ 1 / 4 := by
  norm_num [recordProb, Fin.prod_univ_two]

/-! ## Final wealth -/

/-- Zero stakes on horses that win no race do not reduce the wealth, because `0 ^ 0 = 1`. -/
theorem finalWealth_zero_stake :
    finalWealth (fun _ => 2) (![1, 0, 0] : Fin 3 → ℝ) (![0, 0] : Fin 2 → Fin 3) = 4 := by
  rw [finalWealth_eq_prod_races]
  norm_num [Fin.prod_univ_two]

/-- A win of a horse without a stake loses everything, so the wealth is not `2`. -/
theorem finalWealth_ruin_ne :
    finalWealth (fun _ => 2) (![1, 0, 0] : Fin 3 → ℝ) (![0, 1] : Fin 2 → Fin 3) ≠ 2 := by
  rw [finalWealth_eq_prod_races]
  norm_num [Fin.prod_univ_two]

/-! ## Comparing two bets -/

/-- With one race the probability of beating a bet is a sum over the winner. -/
theorem beatProb_one {m : ℕ} (p o b c : Fin m → ℝ) :
    beatProb 1 p o b c = ∑ i, if b i * o i < c i * o i then p i else 0 := by
  simp only [beatProb, finalWealth_eq_prod_races, recordProb, Fin.prod_univ_one]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun w => rfl

/-- In one race with three equally likely horses, equal stakes on two horses beat equal stakes on
all three with probability `2/3`. -/
theorem beatProb_example :
    beatProb 1 (fun _ => 1 / 3) (fun _ => 1) (fun _ => 1 / 3) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)
      = 2 / 3 := by
  rw [beatProb_one]
  norm_num [Fin.sum_univ_three]

/-- A bet does not beat itself with probability `1`: ties are not wins. -/
theorem beatProb_self_ne :
    beatProb 1 (fun _ => 1 / 3) (fun _ => 1) (fun _ => 1 / 3) (fun _ : Fin 3 => 1 / 3) ≠ 1 := by
  rw [beatProb_one]
  norm_num

/-- With a favourite of probability `3/5`, staking everything on it is undefeated for one race. -/
theorem undefeated_favourite :
    Undefeated 1 (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) (fun _ => 1) ![1, 0, 0] := by
  intro c hc
  have h0 : c 0 ≤ 1 := by
    have h := hc.2
    rw [Fin.sum_univ_three] at h
    linarith [hc.1 1, hc.1 2]
  rw [beatProb_one, Fin.sum_univ_three]
  have : ¬ ((![1, 0, 0] : Fin 3 → ℝ) 0 * 1 < c 0 * 1) := by simpa using h0
  rw [ite_eq_right this]
  split_ifs <;> norm_num

/-- With three equally likely horses no bet is undefeated for one race. A rival moves the stake on
one horse to the other two. -/
theorem not_undefeated_uniform (b : Fin 3 → ℝ) (hb : IsBet b) :
    ¬ Undefeated 1 (fun _ => 1 / 3) (fun _ => 1) b := by
  intro h
  obtain ⟨hb0, hb1⟩ := hb
  rw [Fin.sum_univ_three] at hb1
  have h0 := hb0 0
  have h1 := hb0 1
  have h2 := hb0 2
  by_cases hp : 0 < b 0
  · have := h ![0, b 1 + b 0 / 2, b 2 + b 0 / 2]
      ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]; linarith⟩
    rw [beatProb_one, Fin.sum_univ_three, ite_eq_right (by simpa using h0),
      ite_eq_left (by simpa using hp), ite_eq_left (by simpa using hp)] at this
    norm_num at this
  · by_cases hq : 0 < b 1
    · have := h ![b 0 + b 1 / 2, 0, b 2 + b 1 / 2]
        ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]; linarith⟩
      rw [beatProb_one, Fin.sum_univ_three, ite_eq_left (by simpa using hq),
        ite_eq_right (by simpa using h1), ite_eq_left (by simpa using hq)] at this
      norm_num at this
    · have hr : 0 < b 2 := by linarith
      have := h ![b 0 + b 2 / 2, b 1 + b 2 / 2, 0]
        ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]; linarith⟩
      rw [beatProb_one, Fin.sum_univ_three, ite_eq_left (by simpa using hr),
        ite_eq_left (by simpa using hr), ite_eq_right (by simpa using h2)] at this
      norm_num at this

/-! ## Horizons -/

/-- One race is a horizon with an undefeated bet when the favourite has probability `3/5`. -/
theorem one_mem_horizons :
    1 ∈ horizons (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) (fun _ => 1) :=
  ⟨le_rfl, _, isBet_single, undefeated_favourite⟩

/-- One race is not such a horizon when the three horses are equally likely. -/
theorem one_notMem_horizons_uniform :
    ¬ (1 ∈ horizons (fun _ : Fin 3 => (1 / 3 : ℝ)) (fun _ => 1)) := by
  rintro ⟨-, b, hb, h⟩
  exact not_undefeated_uniform b hb h

/-- The horizon `0` never counts. -/
theorem zero_notMem_horizons {m : ℕ} (p o : Fin m → ℝ) : ¬ (0 ∈ horizons p o) :=
  fun h => absurd h.1 (by norm_num)

/-- A set of horizons that can be worked out by hand. The weights `1, 1/4, 1/4` do not add up to
`1`, so this only tests the definition and is not a race. The only horizon is `1`. -/
theorem horizons_weights :
    horizons (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ => 1) = {1} := by
  ext n
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, b, hb, h⟩
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    have hp : ∀ w : Fin n → Fin 3, 0 ≤ recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) w := fun w =>
      Finset.prod_nonneg fun t _ => by generalize w t = i; fin_cases i <;> norm_num
    have hb1 := hb.2
    rw [Fin.sum_univ_three] at hb1
    by_cases h0 : b 0 = 1
    · -- the rival with equal stakes wins on every record that is not constantly `0`
      have hz1 : b 1 = 0 := by linarith [hb.1 1, hb.1 2]
      have hz2 : b 2 = 0 := by linarith [hb.1 1, hb.1 2]
      have hc := h (fun _ => 1 / 3) ⟨fun _ => by norm_num, by norm_num⟩
      have key : ∑ w : Fin n → Fin 3, recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) w
          - recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ : Fin n => 0) ≤
          beatProb n ![1, 1 / 4, 1 / 4] (fun _ => 1) b (fun _ => 1 / 3) := by
        rw [beatProb, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ : Fin n => (0 : Fin 3)))]
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w hw => ?_) ?_
        · have hw' : ∃ t, w t ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact (Finset.mem_erase.mp hw).1 (funext hcon)
          obtain ⟨t, ht⟩ := hw'
          rw [ite_eq_left]
          rw [finalWealth_eq_prod_races, finalWealth_eq_prod_races,
            Finset.prod_eq_zero (Finset.mem_univ t)]
          · positivity
          · have : b (w t) = 0 := by
              generalize w t = i at ht
              fin_cases i
              · exact absurd rfl ht
              · exact hz1
              · exact hz2
            simp [this]
        · split_ifs
          · exact hp _
          · exact le_rfl
      rw [sum_recordProb] at key
      have h1 : recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ : Fin n => 0) = 1 := by
        simp [recordProb]
      have h2 : (∑ i, (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) i) = 3 / 2 := by
        norm_num [Fin.sum_univ_three]
      have h3 : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
      rw [h1, h2] at key
      norm_num at h3 hc
      linarith
    · -- staking everything on horse `0` wins on the constant record
      have hlt : b 0 < 1 := lt_of_le_of_ne (by linarith [hb.1 1, hb.1 2]) h0
      have hc := h ![1, 0, 0] isBet_single
      have : recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ : Fin n => 0) ≤
          beatProb n ![1, 1 / 4, 1 / 4] (fun _ => 1) b ![1, 0, 0] := by
        rw [beatProb]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w : Fin n → Fin 3 =>
          if finalWealth (fun _ => 1) b w < finalWealth (fun _ => 1) ![1, 0, 0] w then
            recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) w else 0) (fun w _ => ?_)
          (Finset.mem_univ (fun _ : Fin n => (0 : Fin 3))))
        · have : finalWealth (fun _ => 1) b (fun _ : Fin n => (0 : Fin 3)) <
              finalWealth (fun _ => 1) (![1, 0, 0] : Fin 3 → ℝ) (fun _ : Fin n => (0 : Fin 3)) := by
            rw [finalWealth_eq_prod_races, finalWealth_eq_prod_races]
            simpa using pow_lt_one₀ (hb.1 0) hlt (by omega)
          simp only [ite_eq_left this]
        · split_ifs
          · exact hp _
          · exact le_rfl
      have h1 : recordProb (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ : Fin n => 0) = 1 := by
        simp [recordProb]
      linarith
  · rintro rfl
    refine ⟨le_rfl, _, isBet_single, fun c hc => ?_⟩
    have h0 : c 0 ≤ 1 := by
      have h := hc.2
      rw [Fin.sum_univ_three] at h
      linarith [hc.1 1, hc.1 2]
    rw [beatProb_one, Fin.sum_univ_three]
    have : ¬ ((![1, 0, 0] : Fin 3 → ℝ) 0 * 1 < c 0 * 1) := by simpa using h0
    rw [ite_eq_right this]
    split_ifs <;> norm_num

/-- The last horizon for the weights of `horizons_weights` is `1`. -/
theorem lastHorizon_weights :
    lastHorizon (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ => 1) = 1 := by
  rw [lastHorizon, horizons_weights, csSup_singleton]

/-- The last horizon for the weights of `horizons_weights` is not `0`. -/
theorem lastHorizon_weights_ne :
    lastHorizon (![1, 1 / 4, 1 / 4] : Fin 3 → ℝ) (fun _ => 1) ≠ 0 := by
  rw [lastHorizon_weights]
  exact one_ne_zero

/-- For a race with a favourite of probability `3/5`, the last horizon is at least `1`. -/
theorem one_le_lastHorizon :
    1 ≤ lastHorizon (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) (fun _ => 1) :=
  le_csSup (horizons_bddAbove le_rfl (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three]) fun _ => one_pos) one_mem_horizons

/-! ## Worked examples -/

/-- For `p = (9, 9, 2)/20` and two races, equal stakes on the two likely horses are undefeated. -/
theorem undefeated_zero_stake :
    Undefeated 2 (![9 / 20, 9 / 20, 1 / 10] : Fin 3 → ℝ) (fun _ => 1) ![1 / 2, 1 / 2, 0] := by
  classical
  have hp : ∀ i, 0 ≤ (![9 / 20, 9 / 20, 1 / 10] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have h1 : ∑ i, (![9 / 20, 9 / 20, 1 / 10] : Fin 3 → ℝ) i = 1 := by
    norm_num [Fin.sum_univ_three]
  have hb : IsBet (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  refine (undefeated_iff_isMedianPoint hp (fun _ => one_pos) hb).mpr ?_
  have hx : (fun i => ((2 : ℕ) : ℝ) * (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) i) =
      pairPoint 2 (0 : Fin 3) 1 1 := by
    funext i; fin_cases i <;> norm_num [pairPoint]
  rw [hx]
  have hrun : ∀ i j : Fin 3, runSumInt (ind (0 : Fin 3)) ![i, j] = ind 0 i + ind 0 j :=
    fun i j => by simp only [runSumInt, Fin.sum_univ_two]; rfl
  refine isMedianPoint_pairPoint (r := 1 / 10) (q := 1 / 2) hp h1 (by decide) (by norm_num)
    (by norm_num) ?_ ?_ <;>
  · rw [mass_two]
    simp only [Set.mem_ofPred_eq, hrun]
    norm_num [Fin.sum_univ_three, pair, ind]

/-- The rival `(1, 0, 0)` beats that bet when horse `0` wins both races, although its own stake on
horse `1` is zero. -/
theorem zero_stake_beaten_on_record :
    finalWealth (fun _ => 1) (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) (![0, 0] : Fin 2 → Fin 3) <
      finalWealth (fun _ => 1) (![1, 0, 0] : Fin 3 → ℝ) (![0, 0] : Fin 2 → Fin 3) := by
  rw [finalWealth_eq_prod_races, finalWealth_eq_prod_races]
  norm_num [Fin.prod_univ_two]

/-- With three equally likely horses, a bet without a stake on one of them is not undefeated at any
horizon `n ≥ 1`. -/
theorem not_undefeated_of_zero_stake {n : ℕ} (hn : 1 ≤ n) {b : Fin 3 → ℝ} (hb : IsBet b)
    {i : Fin 3} (hi : b i = 0) : ¬ Undefeated n (fun _ => 1 / 3) (fun _ => 1) b := by
  intro h
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    exact not_undefeated_uniform b hb h
  · have hp : ∀ i : Fin 3, 0 ≤ (fun _ : Fin 3 => (1 / 3 : ℝ)) i := fun _ => by norm_num
    have h1 : ∑ i : Fin 3, (fun _ : Fin 3 => (1 / 3 : ℝ)) i = 1 := by norm_num
    have hx := (undefeated_iff_isMedianPoint hp (fun _ => one_pos) hb).mp h
    obtain ⟨u, v, huv, hrest⟩ : ∃ u v : Fin 3, u ≠ v ∧ ∀ j, j ≠ u → j ≠ v → j = i := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide⟩
    have g := (pair_of_isMedianPoint_aux (r := 1 / 3) (q := 1 / 2) hp h1
      (fun j => mul_nonneg (Nat.cast_nonneg n) (hb.1 j)) hx huv (by norm_num) (by norm_num)
      fun j hj hj' => by rw [hrest j hj hj', hi, mul_zero]).1
    have hbet := isBet_pair huv (q := 1 / 2) (by norm_num) (by norm_num)
    have hm := mass_le_one (n := n) hbet.1 hbet.2
      {w | (runSumInt (ind u) w : ℝ) ≤ (n : ℝ) * b u}
    have hpow : (1 - 1 / 3 : ℝ) ^ n ≤ (1 - 1 / 3) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    have h3 : (1 - 1 / 3 : ℝ) ^ n * mass n (pair u v (1 / 2))
        {w | (runSumInt (ind u) w : ℝ) ≤ (n : ℝ) * b u} ≤ (1 - 1 / 3) ^ 2 * 1 :=
      mul_le_mul hpow hm (mass_nonneg hbet.1 _) (by norm_num)
    norm_num at h3 g
    linarith

/-- With three equally likely horses, equal stakes on all of them are undefeated for three races. -/
theorem undefeated_uniform_three :
    Undefeated 3 (fun _ : Fin 3 => 1 / 3) (fun _ => 1) fun _ => 1 / 3 := by
  refine (undefeated_iff_isMedianPoint (fun _ => by norm_num) (fun _ => one_pos)
    ⟨fun _ => by norm_num, by norm_num⟩).mpr fun g => ?_
  have h := uniform_three_races_le g
  norm_num at h ⊢
  linarith

/-! ## The rotation and the number `d(q)` -/

/-- Every point of `D(k⁻¹)` is killed by `k`. -/
theorem nsmul_eq_zero_of_mem_orbitClosure {k : ℕ} (hk : k ≠ 0) {t : UnitAddCircle}
    (ht : t ∈ orbitClosure (1 / k)) : k • t = 0 := by
  have hcl : IsClosed {s : UnitAddCircle | k • s = 0} :=
    isClosed_eq (continuous_const_smul k) continuous_const
  refine closure_minimal ?_ hcl ht
  rintro _ ⟨n, rfl⟩
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  change k • ((((n : ℝ) + 1) * (1 / k) : ℝ) : UnitAddCircle) = 0
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
  exact ⟨n + 1, by field_simp; simp⟩

/-- The class `0` lies in `D(1/2)`, because two steps of length `1/2` go once around. -/
theorem zero_mem_orbitClosure_half : (0 : UnitAddCircle) ∈ orbitClosure (1 / 2) := by
  refine subset_closure ⟨1, ?_⟩
  change ((((1 : ℕ) : ℝ) + 1) * (1 / 2) : ℝ) = (0 : UnitAddCircle)
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨1, by norm_num⟩

/-- The class of `1/4` does not lie in `D(1/2)`. -/
theorem quarter_notMem_orbitClosure_half :
    ¬ (((1 / 4 : ℝ) : UnitAddCircle) ∈ orbitClosure (1 / 2)) := by
  intro h
  have h2 := nsmul_eq_zero_of_mem_orbitClosure (k := 2) two_ne_zero (by exact_mod_cast h)
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨z, hz⟩ := h2
  norm_num at hz
  have : (2 * z : ℝ) = 1 := by linarith
  have : (2 * z : ℤ) = 1 := by exact_mod_cast this
  omega

/-- `d(1/2) = 1/2`. -/
theorem edgeDepth_half : edgeDepth (1 / 2) = 1 / 2 := by
  have hbdd : BddBelow (Set.range fun t : orbitClosure (1 / 2) =>
      ‖(t : UnitAddCircle) - (((1 - 2 * (1 / 2)) / 6 : ℝ) : UnitAddCircle)‖) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
  have hle := ciInf_le hbdd ⟨0, zero_mem_orbitClosure_half⟩
  have hge : 0 ≤ ⨅ t : orbitClosure (1 / 2),
      ‖(t : UnitAddCircle) - (((1 - 2 * (1 / 2)) / 6 : ℝ) : UnitAddCircle)‖ :=
    Real.iInf_nonneg fun _ => norm_nonneg _
  norm_num at hle hge
  rw [edgeDepth]
  norm_num
  linarith

/-- `d(1/3) = 4/9`: the points of `D(1/3)` are the multiples of `1/3`, and the one nearest to `1/18`
is `0`. -/
theorem edgeDepth_third : edgeDepth (1 / 3) = 4 / 9 := by
  have hx : ((1 - 2 * (1 / 3)) / 6 : ℝ) = 1 / 18 := by norm_num
  have hzero : (0 : UnitAddCircle) ∈ orbitClosure (1 / 3) := by
    refine subset_closure ⟨2, ?_⟩
    change ((((2 : ℕ) : ℝ) + 1) * (1 / 3) : ℝ) = (0 : UnitAddCircle)
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have hbdd : BddBelow (Set.range fun t : orbitClosure (1 / 3) =>
      ‖(t : UnitAddCircle) - ((1 / 18 : ℝ) : UnitAddCircle)‖) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
  have hr18 : round (1 / 18 : ℝ) = 0 := by
    rw [round_eq_zero_iff]; constructor <;> norm_num
  have hr6 : round (1 / 6 : ℝ) = 0 := by
    rw [round_eq_zero_iff]; constructor <;> norm_num
  have hle := ciInf_le hbdd ⟨0, hzero⟩
  have hge : 1 / 18 ≤ ⨅ t : orbitClosure (1 / 3),
      ‖(t : UnitAddCircle) - ((1 / 18 : ℝ) : UnitAddCircle)‖ := by
    have : Nonempty (orbitClosure (1 / 3)) := ⟨⟨0, hzero⟩⟩
    refine le_ciInf fun t => ?_
    have h3 := nsmul_eq_zero_of_mem_orbitClosure (k := 3) three_ne_zero (by exact_mod_cast t.2)
    have h6 : 3 • ((t : UnitAddCircle) - ((1 / 18 : ℝ) : UnitAddCircle)) =
        -((1 / 6 : ℝ) : UnitAddCircle) := by
      rw [nsmul_sub, h3, zero_sub, ← AddCircle.coe_nsmul]
      norm_num
    have hn : ‖3 • ((t : UnitAddCircle) - ((1 / 18 : ℝ) : UnitAddCircle))‖ = 1 / 6 := by
      rw [h6, norm_neg, UnitAddCircle.norm_eq, hr6]
      norm_num
    have := norm_nsmul_le (n := 3) (a := (t : UnitAddCircle) - ((1 / 18 : ℝ) : UnitAddCircle))
    rw [hn] at this
    norm_num at this ⊢
    linarith
  have h0 : ‖(0 : UnitAddCircle) - ((1 / 18 : ℝ) : UnitAddCircle)‖ = 1 / 18 := by
    rw [zero_sub, norm_neg, UnitAddCircle.norm_eq, hr18]
    norm_num
  rw [edgeDepth, hx]
  have := le_antisymm (hle.trans_eq h0) hge
  rw [this]
  norm_num

/-- `d(1/3)` is not `1/2`. -/
theorem edgeDepth_third_ne : edgeDepth (1 / 3) ≠ 1 / 2 := by
  rw [edgeDepth_third]
  norm_num

/-! ## The scale `Q(p)` -/

/-- For `p = (1/2, 7/16, 1/16)` the scale is `(1/2 * (1/16) ^ 2) ^ (-1/3) = 8`. -/
theorem horizonScale_example :
    horizonScale le_rfl (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) = 8 := by
  have h : ((1 - (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) 0) *
      (1 - (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) 0 -
        (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) 1) ^ 2) = (8 : ℝ) ^ (-3 : ℝ) := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  change ((1 - (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) 0) *
      (1 - (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) 0 -
        (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) 1) ^ 2) ^ (-(1 / 3) : ℝ) = 8
  rw [h, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- For the same `p` the scale is not `1`. -/
theorem horizonScale_example_ne :
    horizonScale le_rfl (![1 / 2, 7 / 16, 1 / 16] : Fin 3 → ℝ) ≠ 1 := by
  rw [horizonScale_example]
  norm_num

/-! ## Witnesses for the hypotheses -/

/-- The hypotheses of `winCount_multinomial` hold for three equally likely horses. -/
theorem winCount_multinomial_nonvacuous :
    ∃ (m : ℕ), ∃ (_n : ℕ), ∃ (p : Fin m → ℝ), ∃ _ : (∀ i, 0 < p i), ∃ _ : ∑ i, p i = 1, True :=
  ⟨3, 2, fun _ => 1 / 3, fun _ => by norm_num, by norm_num, trivial⟩

/-- The hypotheses of parts 1 and 3 of `uniform_last_horizon` hold together: positive probabilities
in decreasing order with sum `1`, two different vectors of positive odds, and a permutation that
changes `p`. -/
theorem uniform_last_horizon_parts_one_three_nonvacuous :
    ∃ (m : ℕ) (p o o' : Fin m → ℝ) (σ : Equiv.Perm (Fin m)), 3 ≤ m ∧ (∀ i, 0 < p i) ∧
      ∑ i, p i = 1 ∧ (∀ i, 0 < o i) ∧ (∀ i, 0 < o' i) ∧ Antitone p ∧ p ∘ σ ≠ p ∧ o ≠ o' ∧
      BddAbove (horizons p o) := by
  have base : ∃ (m : ℕ) (p o o' : Fin m → ℝ) (σ : Equiv.Perm (Fin m)), 3 ≤ m ∧ (∀ i, 0 < p i) ∧
        ∑ i, p i = 1 ∧ (∀ i, 0 < o i) ∧ (∀ i, 0 < o' i) ∧ Antitone p ∧ p ∘ σ ≠ p ∧ o ≠ o' := by
    refine ⟨3, ![3 / 5, 1 / 5, 1 / 5], fun _ => 1, fun _ => 2, Equiv.swap 0 1, le_rfl, ?_, ?_,
      fun _ => one_pos, fun _ => two_pos, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
    · refine Fin.antitone_iff_succ_le.mpr fun i => ?_
      fin_cases i <;> norm_num
    · intro h
      have := congrFun h 0
      norm_num at this
    · intro h
      have := congrFun h 0
      norm_num at this
  obtain ⟨m, p, o, o', σ, hm, hp, h1, ho, ho', ha, hs, hne⟩ := base
  exact ⟨m, p, o, o', σ, hm, hp, h1, ho, ho', ha, hs, hne, horizons_bddAbove hm hp h1 ho⟩

/-- The hypotheses of part 2 of `uniform_last_horizon` hold for an irrational `q`. The other case,
`q = 1/2`, is `edgeDepth_half`. -/
theorem uniform_last_horizon_part_two_nonvacuous :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Irrational q ∧ edgeDepth q = 1 / 2 := by
  have hirr : Irrational (√2 - 1) := by exact_mod_cast irrational_sqrt_two.sub_natCast 1
  refine ⟨√2 - 1, ?_, ?_, hirr, edgeDepth_eq_half (Or.inl hirr)⟩
  · have : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt] <;> norm_num
    linarith
  · have : √2 < (2 : ℝ) := by
      rw [Real.sqrt_lt'] <;> norm_num
    linarith

/-- The hypotheses of part 4 of `uniform_last_horizon` hold for three horses, `q = 1/3` and
`r j = 1 / (j + 2)`. -/
theorem uniform_last_horizon_part_four_nonvacuous :
    ∃ (m : ℕ) (u v : Fin m) (q : ℝ) (r : ℕ → ℝ) (p o : ℕ → Fin m → ℝ),
      3 ≤ m ∧ u ≠ v ∧ 0 < q ∧ q < 1 ∧ (∀ j i, 0 < p j i) ∧ (∀ j, ∑ i, p j i = 1) ∧
      (∀ j i, 0 < o j i) ∧ (∀ j, p j u = (1 - r j) * q) ∧ (∀ j, p j v = (1 - r j) * (1 - q)) ∧
      Tendsto r atTop (𝓝 0) ∧
      ∀ j, BddAbove (horizons (p j) (o j)) := by
  have base : ∃ (m : ℕ) (u v : Fin m) (q : ℝ) (r : ℕ → ℝ) (p o : ℕ → Fin m → ℝ),
        3 ≤ m ∧ u ≠ v ∧ 0 < q ∧ q < 1 ∧ (∀ j i, 0 < p j i) ∧ (∀ j, ∑ i, p j i = 1) ∧
        (∀ j i, 0 < o j i) ∧ (∀ j, p j u = (1 - r j) * q) ∧ (∀ j, p j v = (1 - r j) * (1 - q)) ∧
        Tendsto r atTop (𝓝 0) := by
    have hr0 : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 2) := fun j => by positivity
    have hr1 : ∀ j : ℕ, 1 / ((j : ℝ) + 2) < 1 := fun j => by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    refine ⟨3, 0, 1, 1 / 3, fun j => 1 / ((j : ℝ) + 2),
      fun j => ![(1 - 1 / ((j : ℝ) + 2)) * (1 / 3), (1 - 1 / ((j : ℝ) + 2)) * (1 - 1 / 3),
        1 / ((j : ℝ) + 2)],
      fun _ _ => 1, le_rfl, by decide, by norm_num, by norm_num, ?_, ?_, fun _ _ => one_pos,
      fun _ => rfl, fun _ => rfl, ?_⟩
    · intro j i
      have h1 : 0 < 1 - 1 / ((j : ℝ) + 2) := sub_pos.mpr (hr1 j)
      fin_cases i
      · exact mul_pos h1 (by norm_num)
      · exact mul_pos h1 (by norm_num)
      · exact hr0 j
    · intro j
      rw [Fin.sum_univ_three]
      change (1 - 1 / ((j : ℝ) + 2)) * (1 / 3) + (1 - 1 / ((j : ℝ) + 2)) * (1 - 1 / 3) +
        1 / ((j : ℝ) + 2) = 1
      ring
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun j => ?_
      simp only [Function.comp]
      push_cast
      ring
  obtain ⟨m, u, v, q, r, p, o, hm, huv, h0, h1, hp, hsum, ho, hu, hv, hr⟩ := base
  exact ⟨m, u, v, q, r, p, o, hm, huv, h0, h1, hp, hsum, ho, hu, hv, hr, fun j =>
    horizons_bddAbove hm (hp j) (hsum j) (ho j)⟩

end HorizonLawUndefeatedHorseRaceBets.Sanity
