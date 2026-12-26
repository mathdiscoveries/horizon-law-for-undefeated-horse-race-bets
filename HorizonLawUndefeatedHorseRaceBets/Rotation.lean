/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HorizonLawUndefeatedHorseRaceBets.Defs
public import Mathlib.NumberTheory.WellApproximable
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The rotation by `q` and the number `d(q)`

The orbit `q, 2 q, 3 q, …` in `ℝ / ℤ` is dense for irrational `q`, and it visits every multiple of
`1 / b` when `q` is a fraction with denominator `b` in lowest terms. This gives the values of
`d(q)` and the bounded return gaps of Lemma 6 of the written proof.
-/

@[expose] public noncomputable section

namespace HorizonLawUndefeatedHorseRaceBets

open Filter Topology

/-- The class of the target `(1 - 2 q) / 6` in the circle. -/
def phase (q : ℝ) : UnitAddCircle := (((1 - 2 * q) / 6 : ℝ) : UnitAddCircle)

/-- Bounds the distance to the nearest integer by the distance to a chosen one. -/
theorem norm_coe_le_abs_sub (x : ℝ) (z : ℤ) : ‖(x : UnitAddCircle)‖ ≤ |x - z| := by
  rw [UnitAddCircle.norm_eq]
  exact round_le x z

theorem coe_nat_mul (n : ℕ) (q : ℝ) :
    (((n : ℝ) * q : ℝ) : UnitAddCircle) = n • (q : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

theorem nsmul_mem_orbitClosure {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    (((n : ℝ) * q : ℝ) : UnitAddCircle) ∈ orbitClosure q := by
  refine subset_closure ⟨n - 1, ?_⟩
  change ((((n - 1 : ℕ) : ℝ) + 1) * q : ℝ) = (((n : ℝ) * q : ℝ) : UnitAddCircle)
  congr 2
  rw [Nat.cast_sub hn]
  ring

theorem orbitClosure_nonempty (q : ℝ) : (orbitClosure q).Nonempty :=
  ⟨_, nsmul_mem_orbitClosure le_rfl q⟩

theorem exists_nsmul_near_of_mem {q : ℝ} {t : UnitAddCircle} (ht : t ∈ orbitClosure q) {e : ℝ}
    (he : 0 < e) : ∃ n : ℕ, 1 ≤ n ∧ ‖(((n : ℝ) * q : ℝ) : UnitAddCircle) - t‖ < e := by
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := Metric.mem_closure_iff.mp ht e he
  refine ⟨n + 1, by omega, ?_⟩
  rw [dist_eq_norm, ← norm_neg, neg_sub] at h
  simpa using h

/-! ## Irrational rotations -/

/-- Density of the forward orbit, from the density of the two-sided orbit and the approximation of
real numbers by fractions, both in Mathlib. -/
theorem exists_nsmul_near_of_irrational {q : ℝ} (hq : Irrational q) (t : UnitAddCircle) {e : ℝ}
    (he : 0 < e) : ∃ n : ℕ, 1 ≤ n ∧ ‖(((n : ℝ) * q : ℝ) : UnitAddCircle) - t‖ < e := by
  have hd : DenseRange (· • (q : UnitAddCircle) : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hq)
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hd t (e / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / e)
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  obtain ⟨j, hj, hj2⟩ := AddCircle.exists_norm_nsmul_le (T := (1 : ℝ))
    ((z.natAbs + 1) • (q : UnitAddCircle)) hkpos
  have hj1 : 1 ≤ j := (Set.mem_Icc.mp hj).1
  have hsmall : ‖j • ((z.natAbs + 1) • (q : UnitAddCircle))‖ < e / 2 := by
    refine lt_of_le_of_lt hj2 ?_
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 / e * (e / 2) = 1 := by field_simp
    have h2 := mul_lt_mul_of_pos_right hk (half_pos he)
    push_cast
    linarith
  have hpos : 1 ≤ z + (j * (z.natAbs + 1) : ℕ) := by
    have h1 : (z.natAbs + 1) ≤ j * (z.natAbs + 1) := Nat.le_mul_of_pos_left _ hj1
    omega
  refine ⟨(z + (j * (z.natAbs + 1) : ℕ)).toNat, by omega, ?_⟩
  have hcast : ((((z + (j * (z.natAbs + 1) : ℕ)).toNat : ℝ) * q : ℝ) : UnitAddCircle) =
      z • (q : UnitAddCircle) + j • ((z.natAbs + 1) • (q : UnitAddCircle)) := by
    rw [coe_nat_mul, ← natCast_zsmul, Int.toNat_of_nonneg (by omega), add_zsmul, natCast_zsmul,
      mul_nsmul']
  rw [hcast]
  have h1 : ‖z • (q : UnitAddCircle) - t‖ < e / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact hz
  calc _ = ‖(z • (q : UnitAddCircle) - t) + j • ((z.natAbs + 1) • (q : UnitAddCircle))‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < e := by linarith

theorem mem_orbitClosure_of_irrational {q : ℝ} (hq : Irrational q) (t : UnitAddCircle) :
    t ∈ orbitClosure q := by
  refine Metric.mem_closure_iff.mpr fun e he => ?_
  obtain ⟨n, hn, h⟩ := exists_nsmul_near_of_irrational hq t he
  refine ⟨_, ⟨n - 1, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  convert h using 5
  rw [Nat.cast_sub hn]
  ring

/-! ## Rational rotations -/

theorem rat_period (x : ℚ) (n i : ℕ) :
    ((((n + i * x.den : ℕ) : ℝ) * (x : ℝ) : ℝ) : UnitAddCircle) =
      (((n : ℝ) * (x : ℝ) : ℝ) : UnitAddCircle) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨i * x.num, ?_⟩
  have h : (x : ℝ) * x.den = x.num := by exact_mod_cast Rat.mul_den_eq_num x
  push_cast
  rw [zsmul_eq_mul]
  push_cast
  linear_combination -(i : ℝ) * h

/-- Every multiple of `1 / b` is on the orbit of a fraction with denominator `b`. -/
theorem rat_mem_orbitClosure (x : ℚ) (j : ℤ) :
    (((j : ℝ) / x.den : ℝ) : UnitAddCircle) ∈ orbitClosure (x : ℝ) := by
  have hb : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have hcop : IsCoprime x.num (x.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using x.reduced)
  obtain ⟨u, v, huv⟩ := hcop
  -- a positive integer congruent to `j u` modulo the denominator
  set N : ℤ := (j * u) % x.den + x.den with hN
  have hNpos : 1 ≤ N := by
    have := Int.emod_nonneg (j * u) hb.ne'
    omega
  have h := nsmul_mem_orbitClosure (n := N.toNat) (by omega) (x : ℝ)
  convert h using 1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  have hNc : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ N)
  have hx : (x : ℝ) = x.num / x.den := by exact_mod_cast (Rat.num_div_den x).symm
  have hbR : (x.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨j * v + ((j * u) / x.den - 1) * x.num, ?_⟩
  have h1 : (N : ℝ) = j * u - x.den * ((j * u) / (x.den : ℤ) : ℤ) + x.den := by
    have := Int.emod_add_mul_ediv (j * u) x.den
    have h2 : N = j * u - x.den * ((j * u) / (x.den : ℤ)) + x.den := by omega
    exact_mod_cast h2
  have h3 : (u : ℝ) * x.num + v * x.den = 1 := by exact_mod_cast huv
  rw [hNc, hx, h1, zsmul_eq_mul]
  push_cast
  field_simp
  linear_combination (j : ℝ) * h3

/-! ## The values of `d(q)` -/

theorem edgeDepth_ge {q : ℝ} {t : UnitAddCircle} (ht : t ∈ orbitClosure q) :
    1 / 2 - ‖t - phase q‖ ≤ edgeDepth q := by
  have hbdd : BddBelow (Set.range fun t : orbitClosure q => ‖(t : UnitAddCircle) - phase q‖) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
  have h : (⨅ t : orbitClosure q, ‖(t : UnitAddCircle) - phase q‖) ≤ ‖t - phase q‖ :=
    ciInf_le hbdd ⟨t, ht⟩
  change _ ≤ 1 / 2 - ⨅ t : orbitClosure q, ‖(t : UnitAddCircle) - phase q‖
  linarith

theorem edgeDepth_le_half (q : ℝ) : edgeDepth q ≤ 1 / 2 := by
  have : 0 ≤ ⨅ t : orbitClosure q, ‖(t : UnitAddCircle) - phase q‖ :=
    Real.iInf_nonneg fun _ => norm_nonneg _
  change 1 / 2 - (⨅ t : orbitClosure q, ‖(t : UnitAddCircle) - phase q‖) ≤ _
  linarith

theorem edgeDepth_attained (q : ℝ) : ∃ t ∈ orbitClosure q,
    (∀ s ∈ orbitClosure q, ‖t - phase q‖ ≤ ‖s - phase q‖) ∧
      edgeDepth q = 1 / 2 - ‖t - phase q‖ := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc : IsCompact (orbitClosure q) := isClosed_closure.isCompact
  obtain ⟨t, ht, hmin⟩ := hc.exists_isMinOn (orbitClosure_nonempty q)
    (f := fun s => ‖s - phase q‖) (by fun_prop)
  refine ⟨t, ht, fun s hs => hmin hs, le_antisymm ?_ (edgeDepth_ge ht)⟩
  have : Nonempty (orbitClosure q) := ⟨⟨t, ht⟩⟩
  have : ‖t - phase q‖ ≤ ⨅ s : orbitClosure q, ‖(s : UnitAddCircle) - phase q‖ :=
    le_ciInf fun s => hmin s.2
  change 1 / 2 - (⨅ t : orbitClosure q, ‖(t : UnitAddCircle) - phase q‖) ≤ _
  linarith

theorem edgeDepth_of_phase_mem {q : ℝ} (h : phase q ∈ orbitClosure q) : edgeDepth q = 1 / 2 := by
  refine le_antisymm (edgeDepth_le_half q) ?_
  have := edgeDepth_ge h
  simpa using this

theorem edgeDepth_one_half : edgeDepth (1 / 2) = 1 / 2 := by
  refine edgeDepth_of_phase_mem ?_
  have h := nsmul_mem_orbitClosure (n := 2) (by norm_num) (1 / 2)
  convert h using 1
  rw [phase, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by norm_num⟩

theorem edgeDepth_eq_half {q : ℝ} (h : Irrational q ∨ q = 1 / 2) : edgeDepth q = 1 / 2 := by
  rcases h with h | rfl
  · exact edgeDepth_of_phase_mem (mem_orbitClosure_of_irrational h _)
  · exact edgeDepth_one_half

theorem third_le_edgeDepth {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 1 / 3 ≤ edgeDepth q := by
  by_cases hq : Irrational q
  · rw [edgeDepth_eq_half (Or.inl hq)]; norm_num
  · obtain ⟨x, rfl⟩ : ∃ x : ℚ, (x : ℝ) = q := by
      simpa [Irrational] using hq
    have hx0 : 0 < x := by exact_mod_cast h0
    have hx1 : x < 1 := by exact_mod_cast h1
    have hnum : 0 < x.num := Rat.num_pos.mpr hx0
    have hlt : x.num < x.den := Rat.num_lt_denom_iff.mpr hx1
    by_cases h2 : x.den = 2
    · have hx : x = 1 / 2 := by
        have h3 : x.num = 1 := by omega
        rw [← Rat.num_div_den x, h2, h3]; norm_num
      rw [hx]
      push_cast
      rw [edgeDepth_one_half]
      norm_num
    · have h3 : 3 ≤ x.den := by omega
      have h3R : (3 : ℝ) ≤ x.den := by exact_mod_cast h3
      set y : ℝ := (1 - 2 * (x : ℝ)) / 6 with hy
      have hmem := rat_mem_orbitClosure x (round (y * x.den))
      refine le_trans ?_ (edgeDepth_ge hmem)
      have hle : ‖(((round (y * x.den) : ℤ) / x.den : ℝ) : UnitAddCircle) - phase x‖ ≤ 1 / 6 := by
        rw [phase, ← AddCircle.coe_sub]
        refine le_trans (norm_coe_le_abs_sub _ 0) ?_
        rw [Int.cast_zero, sub_zero]
        have hr := abs_sub_round (y * x.den)
        rw [abs_sub_comm] at hr
        have : ((round (y * x.den) : ℤ) : ℝ) / x.den - y =
            ((round (y * x.den) : ℤ) - y * x.den) / x.den := by field_simp
        rw [← hy, this, abs_div, abs_of_pos (by linarith : (0 : ℝ) < x.den),
          div_le_iff₀ (by linarith)]
        linarith
      linarith

/-! ## Bounded return gaps -/

/-- Lemma 6 of the written proof for one point `t`. -/
theorem exists_return_gap {q : ℝ} {t : UnitAddCircle} (ht : t ∈ orbitClosure q) {e : ℝ}
    (he : 0 < e) : ∃ G : ℕ, ∀ n₀ : ℕ, ∃ n : ℕ, n₀ < n ∧ n ≤ n₀ + G ∧
      ‖(((n : ℝ) * q : ℝ) : UnitAddCircle) - t‖ < e := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  by_cases hq : Irrational q
  · let U : ℕ → Set UnitAddCircle := fun i =>
      {x | ‖x + (((i : ℝ) * q : ℝ) : UnitAddCircle) - t‖ < e ∧ 1 ≤ i}
    have hopen : ∀ i, IsOpen (U i) := fun i => by
      by_cases hi : 1 ≤ i
      · simp only [U, hi, and_true]
        exact isOpen_lt (by fun_prop) continuous_const
      · simp [U, hi]
    have hcov : (Set.univ : Set UnitAddCircle) ⊆ ⋃ i, U i := by
      intro x _
      obtain ⟨i, hi, h⟩ := exists_nsmul_near_of_irrational hq (t - x) he
      refine Set.mem_iUnion.mpr ⟨i, ?_, hi⟩
      convert h using 2
      abel
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
    refine ⟨F.sup id, fun n₀ => ?_⟩
    obtain ⟨i, hiF, hi⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ
      (((n₀ : ℝ) * q : ℝ) : UnitAddCircle)))
    have hle : i ≤ F.sup id := Finset.le_sup (f := id) hiF
    have h1 : 1 ≤ i := hi.2
    refine ⟨n₀ + i, by omega, by omega, ?_⟩
    have := hi.1
    rw [← AddCircle.coe_add] at this
    convert this using 4
    push_cast
    ring
  · obtain ⟨x, rfl⟩ : ∃ x : ℚ, (x : ℝ) = q := by
      simpa [Irrational] using hq
    obtain ⟨n₁, -, hn₁⟩ := exists_nsmul_near_of_mem ht he
    refine ⟨n₁ + x.den, fun n₀ => ⟨n₁ + (n₀ / x.den + 1) * x.den, ?_, ?_, ?_⟩⟩
    · have := Nat.lt_div_mul_add (a := n₀) x.den_pos
      rw [add_mul, one_mul]
      omega
    · have := Nat.div_mul_le_self n₀ x.den
      rw [add_mul, one_mul]
      omega
    · rw [rat_period]
      exact hn₁

/-- Lemma 6 of the written proof: one block length `G` serves every point `t` of `D(q)`. -/
theorem exists_uniform_return_gap (q : ℝ) {e : ℝ} (he : 0 < e) : ∃ G : ℕ, ∀ t ∈ orbitClosure q,
    ∀ n₀ : ℕ, ∃ n : ℕ, n₀ < n ∧ n ≤ n₀ + G ∧
      ‖(((n : ℝ) * q : ℝ) : UnitAddCircle) - t‖ < e := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc : IsCompact (orbitClosure q) := isClosed_closure.isCompact
  obtain ⟨F, hF, hcov⟩ := hc.elim_nhds_subcover (fun t => Metric.ball t (e / 2))
    fun t _ => Metric.ball_mem_nhds t (half_pos he)
  choose! g hg using fun t (ht : t ∈ orbitClosure q) => exists_return_gap ht (half_pos he)
  refine ⟨F.sup g, fun t ht n₀ => ?_⟩
  obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.mp (hcov ht)
  obtain ⟨n, n1, n2, n3⟩ := hg y (hF y hy) n₀
  have hle : g y ≤ F.sup g := Finset.le_sup hy
  refine ⟨n, n1, by omega, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hty
  have e1 : (((n : ℝ) * q : ℝ) : UnitAddCircle) - t =
      ((((n : ℝ) * q : ℝ) : UnitAddCircle) - y) - (t - y) := by abel
  rw [e1]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end HorizonLawUndefeatedHorseRaceBets
