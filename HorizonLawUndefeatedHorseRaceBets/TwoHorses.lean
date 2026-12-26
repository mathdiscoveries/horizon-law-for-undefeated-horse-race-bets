/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.HalfSpace
public import HorizonLawUndefeatedHorseRaceBets.Binomial

/-!
# Bets on one or two horses

Lemma 3 of the written proof. The horses `u` and `v` have the probabilities `(1 - r) q` and
`(1 - r) (1 - q)`. A median point without mass on the other horses is described by the number of
wins of `u` in `n` races between `u` and `v` alone, whose win probabilities are `pair u v q`.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

variable {m n : ℕ}

/-- The vector with entry `q` at `u`, entry `1 - q` at `v`, and zero elsewhere. -/
def pair (u v : Fin m) (q : ℝ) (i : Fin m) : ℝ := if i = u then q else if i = v then 1 - q else 0

theorem sum_mul_pair {u v : Fin m} (huv : u ≠ v) (q : ℝ) (g : Fin m → ℝ) :
    ∑ i, g i * pair u v q i = g u * q + g v * (1 - q) := by
  have h : ∀ i, g i * pair u v q i =
      (if i = u then g u * q else 0) + (if i = v then g v * (1 - q) else 0) := by
    intro i
    by_cases h1 : i = u
    · subst h1; simp [pair, huv]
    · by_cases h2 : i = v
      · subst h2; simp [pair, h1]
      · simp [pair, h1, h2]
  simp [h, Finset.sum_add_distrib]

theorem isBet_pair {u v : Fin m} (huv : u ≠ v) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsBet (pair u v q) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold pair; split_ifs <;> linarith
  · have := sum_mul_pair huv q fun _ => 1
    simp only [one_mul] at this
    rw [this]; ring

/-- Conditioning on the event that only `u` and `v` win. -/
theorem mass_pair {p : Fin m → ℝ} {u v : Fin m} (huv : u ≠ v) {r q : ℝ}
    (hu : p u = (1 - r) * q) (hv : p v = (1 - r) * (1 - q)) (A : Set (Fin n → Fin m)) :
    mass n p {w | (∀ t, w t = u ∨ w t = v) ∧ w ∈ A} = (1 - r) ^ n * mass n (pair u v q) A := by
  classical
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ t, w t = u ∨ w t = v
  · have h1 : recordProb p w = (1 - r) ^ n * recordProb (pair u v q) w := by
      simp only [recordProb]
      have h2 : (1 - r) ^ n = ∏ _t : Fin n, (1 - r) := by simp
      rw [h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      rcases hw t with h | h
      · rw [h, hu]; simp [pair]
      · rw [h, hv]; simp [pair, huv.symm]
    by_cases hA : w ∈ A
    · rw [Set.indicator_of_mem (by exact ⟨hw, hA⟩), Set.indicator_of_mem hA, h1]
    · rw [Set.indicator_of_notMem (by exact fun h => hA h.2), Set.indicator_of_notMem hA, mul_zero]
  · rw [Set.indicator_of_notMem (by exact fun h => hw h.1)]
    push Not at hw
    obtain ⟨t, h1, h2⟩ := hw
    have h3 : recordProb (pair u v q) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by simp [pair, h1, h2])
    simp [Set.indicator_apply, h3]

theorem runSumInt_ind_nonneg (j : Fin m) (w : Fin n → Fin m) : 0 ≤ runSumInt (ind j) w :=
  Finset.sum_nonneg fun t _ => by unfold ind; split_ifs <;> norm_num

theorem runSumInt_ind_le (j : Fin m) (w : Fin n → Fin m) : runSumInt (ind j) w ≤ n := by
  have : runSumInt (ind j) w ≤ ∑ _t : Fin n, (1 : ℤ) :=
    Finset.sum_le_sum fun t _ => by unfold ind; split_ifs <;> norm_num
  simpa using this

/-- A linear functional on a record in which only `u` and `v` win. -/
theorem runSum_on_pair {u v : Fin m} (huv : u ≠ v) (g : Fin m → ℝ) {w : Fin n → Fin m}
    (hw : ∀ t, w t = u ∨ w t = v) :
    runSum g w = g v * n + (g u - g v) * (runSumInt (ind u) w : ℝ) := by
  have h : ∀ t, g (w t) = g v + (g u - g v) * ((ind u (w t) : ℤ) : ℝ) := by
    intro t
    rcases hw t with h | h
    · rw [h]; simp [ind]
    · rw [h]; simp [ind, huv.symm]
  rw [runSum, Finset.sum_congr rfl fun t _ => h t, Finset.sum_add_distrib, ← Finset.mul_sum,
    runSumInt]
  push_cast
  simp
  ring

theorem exists_of_mass_pos {p : Fin m → ℝ} {A : Set (Fin n → Fin m)} (h : 0 < mass n p A) :
    ∃ w, w ∈ A := by
  by_contra hcon
  push Not at hcon
  have : A = ∅ := Set.eq_empty_of_forall_notMem hcon
  rw [this, mass_empty] at h
  exact lt_irrefl _ h

theorem pos_of_mul_half {a b : ℝ} (ha : 0 ≤ a) (h : 1 / 2 ≤ a * b) : 0 < b := by
  by_contra hb
  have := mul_nonpos_of_nonneg_of_nonpos ha (not_lt.mp hb)
  linarith

/-- The point with `k` on the horse `u`, `n - k` on the horse `v` and zero elsewhere. -/
def pairPoint (n : ℕ) (u v : Fin m) (k : ℝ) (i : Fin m) : ℝ :=
  if i = u then k else if i = v then n - k else 0

theorem sum_mul_pairPoint {u v : Fin m} (huv : u ≠ v) (k : ℝ) (g : Fin m → ℝ) :
    ∑ i, g i * pairPoint n u v k i = g v * n + (g u - g v) * k := by
  have h : ∀ i, g i * pairPoint n u v k i =
      (if i = u then g u * k else 0) + (if i = v then g v * (n - k) else 0) := by
    intro i
    by_cases h1 : i = u
    · subst h1; simp [pairPoint, huv]
    · by_cases h2 : i = v
      · subst h2; simp [pairPoint, h1]
      · simp [pairPoint, h1, h2]
  simp [h, Finset.sum_add_distrib]
  ring

/-- Lemma 3 of the written proof, the direction from the two inequalities to a median point. -/
theorem isMedianPoint_pairPoint {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {u v : Fin m} (huv : u ≠ v) {r q : ℝ} (hu : p u = (1 - r) * q)
    (hv : p v = (1 - r) * (1 - q)) {k : ℝ}
    (hle : 1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ k})
    (hge : 1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | k ≤ (runSumInt (ind u) w : ℝ)}) :
    IsMedianPoint n p (pairPoint n u v k) := by
  intro g
  rw [sum_mul_pairPoint huv]
  have hcompl := mass_add_compl (n := n) h1 {w | g v * n + (g u - g v) * k < runSum g w}
  rw [← mass_pair huv hu hv] at hle hge
  rcases le_total (g v) (g u) with h | h
  · have h3 := mass_mono (n := n) hp (A := {w | (∀ t, w t = u ∨ w t = v) ∧
        w ∈ {w | (runSumInt (ind u) w : ℝ) ≤ k}})
      (B := {w | g v * n + (g u - g v) * k < runSum g w}ᶜ) (fun w hw => by
        have h5 := mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr h)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, runSum_on_pair huv g hw.1]
        linarith)
    linarith
  · have h3 := mass_mono (n := n) hp (A := {w | (∀ t, w t = u ∨ w t = v) ∧
        w ∈ {w | k ≤ (runSumInt (ind u) w : ℝ)}})
      (B := {w | g v * n + (g u - g v) * k < runSum g w}ᶜ) (fun w hw => by
        have h5 := mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr h)
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, runSum_on_pair huv g hw.1]
        linarith)
    linarith

/-- The horizons `n ≥ 1` at which some bet without a stake on a horse other than `u` and `v` is
undefeated. The rivals are all bets. -/
def pairHorizons (p o : Fin m → ℝ) (u v : Fin m) : Set ℕ :=
  {n | 1 ≤ n ∧ ∃ b : Fin m → ℝ, IsBet b ∧ (∀ i, i ≠ u → i ≠ v → b i = 0) ∧ Undefeated n p o b}

theorem pairHorizons_subset (p o : Fin m → ℝ) (u v : Fin m) :
    pairHorizons p o u v ⊆ horizons p o :=
  fun _ ⟨hn, b, hb, _, h⟩ => ⟨hn, b, hb, h⟩

/-- The two inequalities of Lemma 3 give a horizon with an undefeated bet on `u` and `v`. -/
theorem mem_pairHorizons {p o : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (ho : ∀ i, 0 < o i) (hn : 1 ≤ n) {u v : Fin m} (huv : u ≠ v) {r q : ℝ} (hr : r ≤ 1)
    (hu : p u = (1 - r) * q) (hv : p v = (1 - r) * (1 - q)) (k : ℤ)
    (hle : 1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | runSumInt (ind u) w ≤ k})
    (hge : 1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | k ≤ runSumInt (ind u) w}) :
    n ∈ pairHorizons p o u v := by
  have hr' : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : 0 ≤ k := by
    obtain ⟨w, hw⟩ := exists_of_mass_pos (pos_of_mul_half hr' hle)
    exact (runSumInt_ind_nonneg u w).trans hw
  have hkn : k ≤ n := by
    obtain ⟨w, hw⟩ := exists_of_mass_pos (pos_of_mul_half hr' hge)
    exact le_trans hw (runSumInt_ind_le u w)
  have hk0R : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hb : IsBet (pair u v ((k : ℝ) / n)) :=
    isBet_pair huv (by positivity) (by rw [div_le_one hnR]; exact hknR)
  refine ⟨hn, _, hb, fun i hiu hiv => by simp [pair, hiu, hiv],
    (undefeated_iff_isMedianPoint hp ho hb).mpr ?_⟩
  have hx : (fun i => (n : ℝ) * pair u v ((k : ℝ) / n) i) = pairPoint n u v k := by
    funext i
    unfold pair pairPoint
    split_ifs
    · field_simp
    · field_simp
    · ring
  rw [hx]
  exact isMedianPoint_pairPoint hp h1 huv hu hv (by exact_mod_cast hle) (by exact_mod_cast hge)

/-- The converse direction of Lemma 3, for a median point without mass on the other horses. -/
theorem pair_of_isMedianPoint_aux {p x : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx0 : ∀ i, 0 ≤ x i) (hx : IsMedianPoint n p x) {u v : Fin m} (huv : u ≠ v) {r q : ℝ}
    (hu : p u = (1 - r) * q) (hv : p v = (1 - r) * (1 - q))
    (hzx' : ∀ i, i ≠ u → i ≠ v → x i = 0) :
    1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | (runSumInt (ind u) w : ℝ) ≤ x u} ∧
    1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | x u ≤ (runSumInt (ind u) w : ℝ)} := by
  classical
  set z : Fin m → ℝ := fun i => if i = u ∨ i = v then 0 else 1 with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => by simp only [hz]; split_ifs <;> norm_num
  have hzx : ∑ i, z i * x i = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases h : i = u ∨ i = v
    · simp [hz, h]
    · push Not at h
      rw [hzx' i h.1 h.2, mul_zero]
  -- a large weight on the other horses
  have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 1 / 2 ≤ mass n p {w | (∀ t, w t = u ∨ w t = v) ∧
      w ∈ {w | e * (runSumInt (ind u) w : ℝ) ≤ e * x u}} := by
    intro e he
    set M : ℝ := x u + n + 1 with hM
    have hM0 : 0 ≤ M := by have := hx0 u; positivity
    set g : Fin m → ℝ := fun i => e * (ind u i : ℝ) + M * z i with hg
    have hgx : ∑ i, g i * x i = e * x u := by
      have h5 : ∀ i, g i * x i = e * ((ind u i : ℝ) * x i) + M * (z i * x i) := fun i => by
        rw [hg]; ring
      rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hzx]
      simp [ind]
    have h2 := hx g
    rw [hgx] at h2
    have h3 := mass_add_compl (n := n) h1 {w | e * x u < runSum g w}
    have h4 : mass n p {w | e * x u < runSum g w}ᶜ ≤ mass n p {w | (∀ t, w t = u ∨ w t = v) ∧
        w ∈ {w | e * (runSumInt (ind u) w : ℝ) ≤ e * x u}} := by
      refine mass_mono hp fun w hw => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
      have hrun : runSum g w = e * (runSumInt (ind u) w : ℝ) + M * runSum z w := by
        rw [runSumInt_cast]
        simp only [runSum, hg, Finset.sum_add_distrib, Finset.mul_sum]
      have hL0 : (0 : ℝ) ≤ runSumInt (ind u) w := by exact_mod_cast runSumInt_ind_nonneg u w
      have hLn : (runSumInt (ind u) w : ℝ) ≤ n := by exact_mod_cast runSumInt_ind_le u w
      have hzw : runSum z w = 0 := by
        by_contra hne
        have h6 : 1 ≤ runSum z w := by
          have : ∃ t, ¬ (w t = u ∨ w t = v) := by
            by_contra hcon
            push Not at hcon
            exact hne (Finset.sum_eq_zero fun t _ => by simp [hz, hcon t])
          obtain ⟨t, ht⟩ := this
          calc (1 : ℝ) = z (w t) := by simp [hz, ht]
            _ ≤ _ := Finset.single_le_sum (f := fun t => z (w t)) (fun t _ => hz0 (w t))
              (Finset.mem_univ t)
        have h7 : M * 1 ≤ M * runSum z w := mul_le_mul_of_nonneg_left h6 hM0
        have := hx0 u
        rcases he with rfl | rfl <;> linarith
      refine ⟨fun t => ?_, ?_⟩
      · by_contra hcon
        have h8 : z (w t) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hz0 (w t)).mp hzw t
          (Finset.mem_univ t)
        simp [hz, hcon] at h8
      · simp only [Set.mem_ofPred_eq]
        rw [hrun, hzw] at hw
        linarith
    linarith
  rw [← mass_pair huv hu hv, ← mass_pair huv hu hv]
  constructor
  · refine (key 1 (Or.inl rfl)).trans (mass_mono hp fun w hw => ⟨hw.1, ?_⟩)
    have h2 := hw.2
    simpa only [Set.mem_ofPred_eq, one_mul] using h2
  · refine (key (-1) (Or.inr rfl)).trans (mass_mono hp fun w hw => ⟨hw.1, ?_⟩)
    have h2 := hw.2
    simpa only [Set.mem_ofPred_eq, neg_one_mul, neg_le_neg_iff] using h2

/-- The converse direction for any median point, when the other horses are likely not to win. -/
theorem pair_of_isMedianPoint {p x : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx0 : ∀ i, 0 ≤ x i) (hx : IsMedianPoint n p x) {u v : Fin m} (huv : u ≠ v) {r q : ℝ}
    (hu : p u = (1 - r) * q) (hv : p v = (1 - r) * (1 - q)) (hhalf : 1 / 2 < (1 - r) ^ n)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | runSumInt (ind u) w ≤ ⌊x u⌋} ∧
    1 / 2 ≤ (1 - r) ^ n * mass n (pair u v q) {w | ⌊x u⌋ ≤ runSumInt (ind u) w} := by
  classical
  -- the other horses carry no mass of the median point
  set z : Fin m → ℝ := fun i => if i = u ∨ i = v then 0 else 1 with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i => by simp only [hz]; split_ifs <;> norm_num
  have hzx0 : 0 ≤ ∑ i, z i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hz0 i) (hx0 i)
  have hall : (1 - r) ^ n = mass n p {w | (∀ t, w t = u ∨ w t = v) ∧ w ∈ Set.univ} := by
    have hb := isBet_pair huv hq0 hq1
    rw [mass_pair huv hu hv, mass_univ hb.2, mul_one]
  have hzx : ∑ i, z i * x i = 0 := by
    by_contra hne
    have hpos : 0 < ∑ i, z i * x i := lt_of_le_of_ne hzx0 (Ne.symm hne)
    have h2 := hx fun i => -z i
    have h3 : mass n p {w | (∀ t, w t = u ∨ w t = v) ∧ w ∈ Set.univ} ≤
        mass n p {w | ∑ i, -z i * x i < runSum (fun i => -z i) w} := by
      refine mass_mono hp fun w hw => ?_
      have h4 : runSum (fun i => -z i) w = 0 := Finset.sum_eq_zero fun t _ => by
        simp [hz, hw.1 t]
      simp only [Set.mem_ofPred_eq, h4, neg_mul, Finset.sum_neg_distrib]
      linarith
    linarith
  have hzx' : ∀ i, i ≠ u → i ≠ v → x i = 0 := fun i hiu hiv => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hz0 i) (hx0 i)).mp hzx i
      (Finset.mem_univ i)
    simpa [hz, hiu, hiv] using h
  obtain ⟨g1, g2⟩ := pair_of_isMedianPoint_aux hp h1 hx0 hx huv hu hv hzx'
  have hbet := isBet_pair huv hq0 hq1
  have hr' : 0 ≤ (1 - r) ^ n := by linarith
  constructor
  · refine g1.trans (mul_le_mul_of_nonneg_left (mass_mono hbet.1 fun w hw => ?_) hr')
    exact Int.le_floor.mpr hw
  · refine g2.trans (mul_le_mul_of_nonneg_left (mass_mono hbet.1 fun w hw => ?_) hr')
    have h3 := (Int.floor_le (x u)).trans hw
    exact_mod_cast h3

/-- Lemma 3 of the written proof for one horse, the direction that the lower bound uses. The bet
stakes everything on `u`. -/
theorem mem_horizons_of_single {p o : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (ho : ∀ i, 0 < o i) (hn : 1 ≤ n) (u : Fin m) (hu : 1 / 2 ≤ p u ^ n) : n ∈ horizons p o := by
  classical
  have hb : IsBet (fun i => if i = u then (1 : ℝ) else 0) :=
    ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩
  refine ⟨hn, _, hb, (undefeated_iff_isMedianPoint hp ho hb).mpr fun g => ?_⟩
  have h2 := mass_add_compl (n := n) h1
    {w | ∑ i, g i * (n * if i = u then (1 : ℝ) else 0) < runSum g w}
  have h3 : p u ^ n ≤
      mass n p {w | ∑ i, g i * (n * if i = u then (1 : ℝ) else 0) < runSum g w}ᶜ := by
    have h4 : ({fun _ => u} : Set (Fin n → Fin m)) ⊆
        {w | ∑ i, g i * (n * if i = u then (1 : ℝ) else 0) < runSum g w}ᶜ := by
      rintro w rfl
      simp [runSum, mul_comm]
    refine le_trans (le_of_eq ?_) (mass_mono hp h4)
    simp [mass, Set.indicator_apply, recordProb]
  linarith

end HorizonLawUndefeatedHorseRaceBets
