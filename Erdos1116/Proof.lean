/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Erdos1116.LocalRoot
import Erdos1116.StageStep
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.LiminfLimsup

/-!
# Erdős Problem 1116 (JSP-000927) — Complete Formal Proof

This module completes the formalization of Sakari Toppila's 1976 solution [To76, Theorem 3]
(and Gol'dberg's 1978 theorem [Go78]) to Erdős Problem 1116 (Hayman [Ha74, Problem 1.25]):
constructing an entire function `f : ℂ → ℂ` such that for every pair of distinct finite values
`a ≠ b` in `ℂ`, `limsup_{r → ∞} n(r, a) / n(r, b) = ∞`.

We prove:
* `Erdos1116.erdos_1116`: the exact statement matching `FormalConjectures/ErdosProblems/1116.lean`
  (entire `f`, open-disc divisor count `aPointCount`, `UnboundedCountRatio`),
* `Erdos1116.erdos_1116_meromorphic`: the meromorphic formulation on `Set.univ`,
* `Erdos1116.erdos_1116_closed_disc`: the closed-disc convention (`|z| ≤ r`, [To76, p. 565]),
* `Erdos1116.erdos_1116_limsup_top`: the `EReal`-valued `Filter.limsup = ⊤` formulation.
-/

open Filter Topology Metric Set Complex
open scoped Classical

namespace Erdos1116

/-! ### 1. Infinitely-often rational angle schedule and phase alignment -/

/-- Enumeration of `ℚ` hitting every rational infinitely often via `Nat.unpair`. -/
def enumRat (n : ℕ) : ℚ :=
  (Encodable.decode (α := ℚ) n.unpair.1).getD 0

lemma exists_ge_enumRat_eq (q : ℚ) (N₀ : ℕ) : ∃ n ≥ N₀, enumRat n = q := by
  refine ⟨Nat.pair (Encodable.encode q) N₀, Nat.right_le_pair _ _, ?_⟩
  simp [enumRat, Nat.unpair_pair, Encodable.encodek]

/-- Target phase angle `ψ_n = 2 π q_n` at stage `n`. -/
noncomputable def stageAngle (n : ℕ) : ℝ :=
  2 * Real.pi * (enumRat n : ℝ)

/-- For any nonzero complex difference `d = b - a ≠ 0` and any stage threshold `N₀`, there exists
`n ≥ N₀` whose phase `ψ_n = stageAngle n` aligns with `arg d` closely enough that
`Re(d * exp (-i ψ_n)) ≥ ‖d‖ / 2`. -/
lemma exists_stage_angle_aligned (d : ℂ) (_hd : d ≠ 0) (N₀ : ℕ) :
    ∃ n ≥ N₀, ‖d‖ / 2 ≤ (d * Complex.exp (-(stageAngle n : ℂ) * Complex.I)).re := by
  let α : ℝ := Complex.arg d
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlt : α / (2 * Real.pi) - 1 / 16 < α / (2 * Real.pi) + 1 / 16 := by linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  obtain ⟨n, hnN₀, hqn⟩ := exists_ge_enumRat_eq q N₀
  refine ⟨n, hnN₀, ?_⟩
  have hdiff_abs : |α - stageAngle n| ≤ 1 / 2 := by
    have hrew : α - stageAngle n = (2 * Real.pi) * (α / (2 * Real.pi) - (q : ℝ)) := by
      unfold stageAngle
      rw [hqn]
      field_simp [h2pi_pos.ne']
    rw [hrew, abs_mul, abs_of_pos h2pi_pos]
    have habs_q : |α / (2 * Real.pi) - (q : ℝ)| ≤ 1 / 16 :=
      abs_le.mpr ⟨by linarith only [hq2], by linarith only [hq1]⟩
    have hpi4 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    calc (2 * Real.pi) * |α / (2 * Real.pi) - (q : ℝ)|
        ≤ 8 * (1 / 16 : ℝ) := mul_le_mul hpi4 habs_q (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hd_polar : (‖d‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = d :=
    Complex.norm_mul_exp_arg_mul_I d
  have hprod : d * Complex.exp (-(stageAngle n : ℂ) * Complex.I) =
      (‖d‖ : ℂ) * Complex.exp (((α - stageAngle n : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [← hd_polar]
    rw [mul_assoc, ← Complex.exp_add]
    have hexp_eq :
        (α : ℂ) * Complex.I + -(stageAngle n : ℂ) * Complex.I =
          ((α - stageAngle n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_eq]
  rw [hprod]
  let z : ℂ := Complex.exp (((α - stageAngle n : ℝ) : ℂ) * Complex.I)
  change ‖d‖ / 2 ≤ ((‖d‖ : ℂ) * z).re
  have hmul_re : ((‖d‖ : ℂ) * z).re = ‖d‖ * z.re := by
    simp [Complex.mul_re]
  rw [hmul_re]
  have hz_close : ‖z - 1‖ ≤ 1 / 2 :=
    le_trans (norm_exp_ofReal_mul_I_sub_one_le (α - stageAngle n)) hdiff_abs
  have hz_re : (1 / 2 : ℝ) ≤ z.re := by
    have h1 : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
    rw [norm_sub_rev] at h1
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith only [h1, hz_close]
  have hd_pos : 0 ≤ ‖d‖ := norm_nonneg d
  have hm := mul_le_mul_of_nonneg_left hz_re hd_pos
  linarith only [hm]

/-! ### 2. Inductive stage sequence and Cauchy tail bounds -/

/-- Recursive bundle of `(StageState n, NextStageSpec n)` driven by `stageAngle`. -/
noncomputable def stageBundle :
    (n : ℕ) → Σ S : StageState n, NextStageSpec n S (stageAngle n)
  | 0 => ⟨baseStageState, Classical.choice (exists_next_stage 0 baseStageState (stageAngle 0))⟩
  | n + 1 =>
      let S' := (stageBundle n).2.next
      ⟨S', Classical.choice (exists_next_stage (n + 1) S' (stageAngle (n + 1)))⟩

/-- Stage state `S_n` at step `n`. -/
noncomputable def seq (n : ℕ) : StageState n := (stageBundle n).1

/-- Stage transition witness `stepSpec n : NextStageSpec n (seq n) (stageAngle n)`. -/
noncomputable def stepSpec (n : ℕ) : NextStageSpec n (seq n) (stageAngle n) := (stageBundle n).2

@[simp]
lemma stepSpec_next (n : ℕ) : (stepSpec n).next = seq (n + 1) := rfl

lemma seq_r_step (n : ℕ) : 4 * (seq n).r < (seq (n + 1)).r := (stepSpec n).hr_step

lemma seq_r_ge_pow (n : ℕ) : (4 : ℝ) ^ n ≤ (seq n).r := by
  induction n with
  | zero =>
      simpa using (seq 0).hr
  | succ n ih =>
      have hstep := seq_r_step n
      rw [pow_succ']
      linarith only [ih, hstep]

lemma seq_r_mono {m k : ℕ} (hmk : m ≤ k) : (seq m).r ≤ (seq k).r := by
  induction hmk with
  | refl => exact le_rfl
  | @step j _ ih =>
      have h1 : 1 ≤ (seq j).r := (seq j).hr
      have h2 : 4 * (seq j).r < (seq (j + 1)).r := seq_r_step j
      linarith only [ih, h1, h2]

lemma seq_τ_step (n : ℕ) : (seq (n + 1)).τ ≤ (seq n).τ / 2 := (stepSpec n).hτ_step

lemma seq_τ_le_div_pow (m : ℕ) : ∀ d : ℕ, (seq (m + d)).τ ≤ (seq m).τ / (2 : ℝ) ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := seq_τ_le_div_pow m d
      have hstep : (seq (m + d + 1)).τ ≤ (seq (m + d)).τ / 2 := seq_τ_step (m + d)
      calc (seq (m + (d + 1))).τ
          = (seq (m + d + 1)).τ := by rw [Nat.add_assoc]
        _ ≤ (seq (m + d)).τ / 2 := hstep
        _ ≤ ((seq m).τ / (2 : ℝ) ^ d) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = (seq m).τ / (2 : ℝ) ^ (d + 1) := by rw [div_div, pow_succ]

lemma seq_τ_le_inv_pow (n : ℕ) : (seq n).τ ≤ 1 / (2 : ℝ) ^ n := by
  have h := seq_τ_le_div_pow 0 n
  rw [Nat.zero_add] at h
  have h0 : (seq 0).τ = 1 := rfl
  rwa [h0] at h

lemma nat_lt_two_pow (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ']
      linarith only [ih, h1]

/-- Telescoping Cauchy tail bound on `closedBall 0 (2 * r_m)` for both `(seq k).P` and its
derivative. -/
lemma seq_tail_bound (m : ℕ) :
    ∀ (d : ℕ) {z : ℂ}, z ∈ closedBall (0 : ℂ) (2 * (seq m).r) →
      ‖(seq (m + d)).P z - (seq m).P z‖ ≤ (seq m).τ * (1 - 1 / (2 : ℝ) ^ d) ∧
      ‖deriv (seq (m + d)).P z - deriv (seq m).P z‖ ≤ (seq m).τ * (1 - 1 / (2 : ℝ) ^ d)
  | 0, z, _ => by simp
  | d + 1, z, hz => by
      obtain ⟨ihP, ihD⟩ := seq_tail_bound m d hz
      have hrm : 2 * (seq m).r ≤ 2 * (seq (m + d)).r := by
        have := seq_r_mono (Nat.le_add_right m d)
        linarith only [this]
      have hz_md : z ∈ closedBall (0 : ℂ) (2 * (seq (m + d)).r) :=
        closedBall_subset_closedBall hrm hz
      obtain ⟨hstepP, hstepD⟩ := (stepSpec (m + d)).hcauchy z hz_md
      rw [stepSpec_next] at hstepP hstepD
      have hτ_md : (seq (m + d)).τ / 2 ≤ (seq m).τ / (2 : ℝ) ^ (d + 1) := by
        calc (seq (m + d)).τ / 2
            ≤ ((seq m).τ / (2 : ℝ) ^ d) / 2 :=
              div_le_div_of_nonneg_right (seq_τ_le_div_pow m d) (by norm_num)
          _ = (seq m).τ / (2 : ℝ) ^ (d + 1) := by rw [div_div, pow_succ]
      have hgeom : (seq m).τ * (1 - 1 / (2 : ℝ) ^ d) + (seq m).τ / (2 : ℝ) ^ (d + 1) =
          (seq m).τ * (1 - 1 / (2 : ℝ) ^ (d + 1)) := by
        have h2 : ((2 : ℝ) ^ d) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [h2]
        ring
      have hidx : m + (d + 1) = m + d + 1 := (Nat.add_assoc m d 1).symm
      rw [hidx]
      constructor
      · have hrew : (seq (m + d + 1)).P z - (seq m).P z =
            ((seq (m + d)).P z - (seq m).P z) + ((seq (m + d + 1)).P z - (seq (m + d)).P z) := by
          ring
        rw [hrew]
        calc ‖((seq (m + d)).P z - (seq m).P z) + ((seq (m + d + 1)).P z - (seq (m + d)).P z)‖
            ≤ ‖(seq (m + d)).P z - (seq m).P z‖ + ‖(seq (m + d + 1)).P z - (seq (m + d)).P z‖ :=
              norm_add_le _ _
          _ ≤ (seq m).τ * (1 - 1 / (2 : ℝ) ^ d) + (seq m).τ / (2 : ℝ) ^ (d + 1) :=
              add_le_add ihP (le_trans hstepP hτ_md)
          _ = (seq m).τ * (1 - 1 / (2 : ℝ) ^ (d + 1)) := hgeom
      · have hrew : deriv (seq (m + d + 1)).P z - deriv (seq m).P z =
            (deriv (seq (m + d)).P z - deriv (seq m).P z) +
              (deriv (seq (m + d + 1)).P z - deriv (seq (m + d)).P z) := by
          ring
        rw [hrew]
        calc ‖(deriv (seq (m + d)).P z - deriv (seq m).P z) +
                (deriv (seq (m + d + 1)).P z - deriv (seq (m + d)).P z)‖
            ≤ ‖deriv (seq (m + d)).P z - deriv (seq m).P z‖ +
                ‖deriv (seq (m + d + 1)).P z - deriv (seq (m + d)).P z‖ :=
              norm_add_le _ _
          _ ≤ (seq m).τ * (1 - 1 / (2 : ℝ) ^ d) + (seq m).τ / (2 : ℝ) ^ (d + 1) :=
              add_le_add ihD (le_trans hstepD hτ_md)
          _ = (seq m).τ * (1 - 1 / (2 : ℝ) ^ (d + 1)) := hgeom

lemma seq_tail_le_τ {m k : ℕ} (hmk : m ≤ k) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (2 * (seq m).r)) :
    ‖(seq k).P z - (seq m).P z‖ ≤ (seq m).τ ∧
    ‖deriv (seq k).P z - deriv (seq m).P z‖ ≤ (seq m).τ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  obtain ⟨hP, hD⟩ := seq_tail_bound m d hz
  have h1 : 1 - 1 / (2 : ℝ) ^ d ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d := by positivity
    linarith only [this]
  have hmul : (seq m).τ * (1 - 1 / (2 : ℝ) ^ d) ≤ (seq m).τ := by
    calc (seq m).τ * (1 - 1 / (2 : ℝ) ^ d)
        ≤ (seq m).τ * 1 := mul_le_mul_of_nonneg_left h1 (seq m).hτ_pos.le
      _ = (seq m).τ := mul_one _
  exact ⟨le_trans hP hmul, le_trans hD hmul⟩

/-! ### 3. Locally uniform convergence and entire limit `toppilaEntire` -/

/-- The limit entire function `f(z) = lim_{n → ∞} P_n(z)`. -/
noncomputable def toppilaEntire (z : ℂ) : ℂ :=
  Filter.atTop.limUnder (fun n ↦ (seq n).P z)

lemma exists_stage_covering_radius (R : ℝ) : ∃ m : ℕ, R < (seq m).r := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 R)
  refine ⟨m, ?_⟩
  have hR_lt_m : R < (m : ℝ) := lt_of_le_of_lt (le_max_right 0 R) hm
  have hm_lt_2 : (m : ℝ) < (2 : ℝ) ^ m := nat_lt_two_pow m
  have h2_le_4 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h4_le_r : (4 : ℝ) ^ m ≤ (seq m).r := seq_r_ge_pow m
  linarith only [hR_lt_m, hm_lt_2, h2_le_4, h4_le_r]

lemma seq_P_cauchySeq (z : ℂ) : CauchySeq (fun n ↦ (seq n).P z) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_stage_covering_radius ‖z‖
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / ε)
  let N := max m₀ m₁
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hzN : z ∈ closedBall (0 : ℂ) (2 * (seq N).r) := by
    rw [mem_closedBall_zero_iff]
    have h1 : (seq m₀).r ≤ (seq N).r := seq_r_mono (le_max_left m₀ m₁)
    have h2 : 1 ≤ (seq N).r := (seq N).hr
    linarith only [hm₀, h1, h2]
  have hmN := (seq_tail_le_τ hm hzN).1
  have hnN := (seq_tail_le_τ hn hzN).1
  have hτN_lt : (seq N).τ < ε / 2 := by
    have hτ1 : (seq N).τ ≤ 1 / (2 : ℝ) ^ N := seq_τ_le_inv_pow N
    have hpow : (m₁ : ℝ) < (2 : ℝ) ^ N :=
      lt_of_lt_of_le (nat_lt_two_pow m₁)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right m₀ m₁))
    have h2ε_pos : 0 < 2 / ε := div_pos (by norm_num) hε
    have hpow_gt : 2 / ε < (2 : ℝ) ^ N := lt_trans hm₁ hpow
    have hinv : 1 / (2 : ℝ) ^ N < 1 / (2 / ε) :=
      one_div_lt_one_div_of_lt h2ε_pos hpow_gt
    have heq : 1 / (2 / ε) = ε / 2 := by field_simp [hε.ne']
    rw [heq] at hinv
    exact lt_of_le_of_lt hτ1 hinv
  rw [dist_eq_norm]
  have hrew : (seq m).P z - (seq n).P z =
      ((seq m).P z - (seq N).P z) - ((seq n).P z - (seq N).P z) := by ring
  rw [hrew]
  have htri := norm_sub_le ((seq m).P z - (seq N).P z) ((seq n).P z - (seq N).P z)
  linarith only [htri, hmN, hnN, hτN_lt]

lemma seq_P_tendsto_pointwise (z : ℂ) :
    Tendsto (fun n ↦ (seq n).P z) atTop (𝓝 (toppilaEntire z)) :=
  (seq_P_cauchySeq z).tendsto_limUnder

lemma toppilaEntire_approx_P (m : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (2 * (seq m).r)) :
    ‖toppilaEntire z - (seq m).P z‖ ≤ (seq m).τ := by
  have hcont : Continuous (fun w : ℂ ↦ ‖w - (seq m).P z‖) :=
    (continuous_id.sub continuous_const).norm
  have htend : Tendsto (fun k ↦ ‖(seq k).P z - (seq m).P z‖) atTop
      (𝓝 ‖toppilaEntire z - (seq m).P z‖) :=
    (hcont.tendsto (toppilaEntire z)).comp (seq_P_tendsto_pointwise z)
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
  exact (seq_tail_le_τ hk hz).1

lemma seq_P_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun n ↦ (seq n).P) toppilaEntire atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨m₀, hm₀⟩ := exists_stage_covering_radius R
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / ε)
  let N := max m₀ m₁
  rw [eventually_atTop]
  refine ⟨N, fun n hn z hzK ↦ ?_⟩
  have hzn : z ∈ closedBall (0 : ℂ) (2 * (seq n).r) := by
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hzK)
    have hr1 : (seq m₀).r ≤ (seq n).r := seq_r_mono (le_trans (le_max_left m₀ m₁) hn)
    have hr2 : 1 ≤ (seq n).r := (seq n).hr
    rw [mem_closedBall_zero_iff]
    linarith only [hzR, hm₀, hr1, hr2]
  have happr := toppilaEntire_approx_P n hzn
  have hτ_lt : (seq n).τ < ε := by
    have hτ1 : (seq n).τ ≤ 1 / (2 : ℝ) ^ n := seq_τ_le_inv_pow n
    have hpow : (m₁ : ℝ) < (2 : ℝ) ^ n :=
      lt_of_lt_of_le (nat_lt_two_pow m₁)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_trans (le_max_right m₀ m₁) hn))
    have h1ε_pos : 0 < 1 / ε := one_div_pos.mpr hε
    have hinv : 1 / (2 : ℝ) ^ n < 1 / (1 / ε) :=
      one_div_lt_one_div_of_lt h1ε_pos (lt_trans hm₁ hpow)
    rw [one_div_one_div] at hinv
    exact lt_of_le_of_lt hτ1 hinv
  rw [dist_eq_norm]
  exact lt_of_le_of_lt happr hτ_lt

/-- `toppilaEntire` is entire (`Differentiable ℂ toppilaEntire`). -/
theorem toppilaEntire_differentiable : Differentiable ℂ toppilaEntire := by
  rw [← differentiableOn_univ]
  refine seq_P_tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_univ
  exact Eventually.of_forall fun n ↦ (seq n).asymp.diff.differentiableOn

lemma toppilaEntire_approx_deriv (m : ℕ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (2 * (seq m).r)) :
    ‖deriv toppilaEntire z - deriv (seq m).P z‖ ≤ (seq m).τ := by
  have hd_loc : TendstoLocallyUniformlyOn (deriv ∘ fun n ↦ (seq n).P) (deriv toppilaEntire)
      atTop Set.univ :=
    seq_P_tendstoLocallyUniformlyOn.deriv
      (Eventually.of_forall fun n ↦ (seq n).asymp.diff.differentiableOn) isOpen_univ
  have hpt : Tendsto (fun k ↦ deriv (seq k).P z) atTop (𝓝 (deriv toppilaEntire z)) :=
    hd_loc.tendsto_at (mem_univ z)
  have hcont : Continuous (fun w : ℂ ↦ ‖w - deriv (seq m).P z‖) :=
    (continuous_id.sub continuous_const).norm
  have htend : Tendsto (fun k ↦ ‖deriv (seq k).P z - deriv (seq m).P z‖) atTop
      (𝓝 ‖deriv toppilaEntire z - deriv (seq m).P z‖) :=
    (hcont.tendsto (deriv toppilaEntire z)).comp hpt
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
  exact (seq_tail_le_τ hk hz).2

/-- Zeros of any prefix `(seq m).P` persist in `toppilaEntire` by multiplicative factorization. -/
lemma toppilaEntire_eq_zero_of_seq_zero {m : ℕ} {z : ℂ} (h0 : (seq m).P z = 0) :
    toppilaEntire z = 0 := by
  have hall : ∀ d : ℕ, (seq (m + d)).P z = 0 := by
    intro d
    induction d with
    | zero => simpa using h0
    | succ d ih =>
        obtain ⟨G, hG⟩ := (stepSpec (m + d)).hfactor
        rw [stepSpec_next] at hG
        rw [← Nat.add_assoc, hG z, ih, zero_mul]
  have hev : (fun k ↦ (seq k).P z) =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
    rw [EventuallyEq, eventually_atTop]
    refine ⟨m, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hall d
  exact tendsto_nhds_unique (seq_P_tendsto_pointwise z) (tendsto_const_nhds.congr' hev.symm)

/-! ### 4. Stage root isolation, local contraction for `toppilaEntire`, and `b`-count upper bound -/

/-- Scaled root center `z_{n, k} = r_{n+1} * w_{n, k}` at stage `n`. -/
noncomputable def stageRootCenter (n : ℕ) (k : Fin (stepSpec n).N) : ℂ :=
  ((seq (n + 1)).r : ℂ) * unitRoot (stepSpec n).N (stepSpec n).t (stepSpec n).θ (stepSpec n).δ k

/-- Scaled isolation radius `ρ_n = σ_n * r_{n+1}` around each stage-`n` root center. -/
noncomputable def stageRootRadius (n : ℕ) : ℝ :=
  (stepSpec n).σ * (seq (n + 1)).r

lemma stageRootRadius_pos (n : ℕ) : 0 < stageRootRadius n := by
  unfold stageRootRadius
  exact mul_pos (stepSpec n).hσ_pos (lt_of_lt_of_le zero_lt_one (seq (n + 1)).hr)

lemma stageRootBall_subset_two_r (n : ℕ) (k : Fin (stepSpec n).N) :
    closedBall (stageRootCenter n k) (stageRootRadius n) ⊆
      closedBall (0 : ℂ) (2 * (seq (n + 1)).r) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  rw [mem_closedBall, dist_eq_norm] at hz
  let r' := (seq (n + 1)).r
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one (seq (n + 1)).hr
  have hδb := (stepSpec n).hδ_bounds
  have hw_le : ‖unitRoot (stepSpec n).N (stepSpec n).t (stepSpec n).θ (stepSpec n).δ k‖ ≤ 5 / 4 :=
    le_trans (unitRoot_norm_bounds _ _ _ hδb.1.le k).2 hδb.2.le
  have hcenter : ‖stageRootCenter n k‖ ≤ (5 / 4 : ℝ) * r' := by
    unfold stageRootCenter
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
    have hm := mul_le_mul_of_nonneg_left hw_le hr'_pos.le
    linarith only [hm]
  have hrad : stageRootRadius n ≤ (1 / 4 : ℝ) * r' := by
    unfold stageRootRadius
    exact mul_le_mul_of_nonneg_right (stepSpec n).hσ_lt_quarter.le hr'_pos.le
  have htri : ‖z‖ ≤ ‖z - stageRootCenter n k‖ + ‖stageRootCenter n k‖ := by
    have := norm_add_le (z - stageRootCenter n k) (stageRootCenter n k)
    simpa using this
  change ‖z‖ ≤ 2 * r'
  linarith only [htri, hz, hcenter, hrad, hr'_pos]

/-- Quantitative local derivative estimates transferred from `(seq (n + 1)).P` to the entire limit
`toppilaEntire` on `closedBall (stageRootCenter n k) (stageRootRadius n)`. -/
lemma toppilaEntire_local_deriv (n : ℕ) (k : Fin (stepSpec n).N) :
    let z_k := stageRootCenter n k
    let ρ := stageRootRadius n
    let ε_n := 1 / (10 * ((n : ℝ) + 1))
    toppilaEntire z_k = 0 ∧
    (3 / 4 : ℝ) * ‖deriv (seq (n + 1)).P z_k‖ ≤ ‖deriv toppilaEntire z_k‖ ∧
    ‖deriv toppilaEntire z_k - deriv (seq (n + 1)).P z_k‖ ≤
      (ε_n / 8) * ‖deriv (seq (n + 1)).P z_k‖ ∧
    deriv toppilaEntire z_k ≠ 0 ∧
    2 * ((n : ℝ) + 1) ≤ ‖deriv toppilaEntire z_k‖ * ρ / 2 ∧
    (∀ z ∈ closedBall z_k ρ,
      ‖deriv toppilaEntire z - deriv toppilaEntire z_k‖ ≤ ε_n * ‖deriv toppilaEntire z_k‖) := by
  intro z_k ρ ε_n
  have hloc := (stepSpec n).hlocal_deriv k
  rw [stepSpec_next] at hloc
  obtain ⟨hdP_ne, hτ_le, hcap, hdP_osc⟩ := hloc
  have hzero_P : (seq (n + 1)).P z_k = 0 := by
    have hr := (stepSpec n).hroots k
    rwa [stepSpec_next] at hr
  have hf_zero : toppilaEntire z_k = 0 := toppilaEntire_eq_zero_of_seq_zero hzero_P
  have hzk_in : z_k ∈ closedBall (0 : ℂ) (2 * (seq (n + 1)).r) :=
    stageRootBall_subset_two_r n k (mem_closedBall_self (stageRootRadius_pos n).le)
  have hdiff_zk : ‖deriv toppilaEntire z_k - deriv (seq (n + 1)).P z_k‖ ≤
      (ε_n / 8) * ‖deriv (seq (n + 1)).P z_k‖ :=
    le_trans (toppilaEntire_approx_deriv (n + 1) hzk_in) hτ_le
  have hε_le : ε_n ≤ 1 / 10 := by
    dsimp [ε_n]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hL_ge : (3 / 4 : ℝ) * ‖deriv (seq (n + 1)).P z_k‖ ≤ ‖deriv toppilaEntire z_k‖ := by
    have htri := norm_sub_norm_le (deriv (seq (n + 1)).P z_k)
      (deriv (seq (n + 1)).P z_k - deriv toppilaEntire z_k)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have h1 : (ε_n / 8) * ‖deriv (seq (n + 1)).P z_k‖ ≤
        (1 / 4 : ℝ) * ‖deriv (seq (n + 1)).P z_k‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith only [hε_le]
    linarith only [htri, hdiff_zk, h1]
  have hdP_pos : 0 < ‖deriv (seq (n + 1)).P z_k‖ := norm_pos_iff.mpr hdP_ne
  have hdf_ne : deriv toppilaEntire z_k ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hL_ge)
  have hrad_cap : 2 * ((n : ℝ) + 1) ≤ ‖deriv toppilaEntire z_k‖ * ρ / 2 := by
    have hρ_nonneg : 0 ≤ ρ := (stageRootRadius_pos n).le
    have hm := mul_le_mul_of_nonneg_right hL_ge hρ_nonneg
    change 4 * ((n : ℝ) + 2) ≤ (1 / 4 : ℝ) * ‖deriv (seq (n + 1)).P z_k‖ * ρ at hcap
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [hm, hcap, hn0]
  refine ⟨hf_zero, hL_ge, hdiff_zk, hdf_ne, hrad_cap, fun z hz ↦ ?_⟩
  have hz_two : z ∈ closedBall (0 : ℂ) (2 * (seq (n + 1)).r) :=
    stageRootBall_subset_two_r n k hz
  have hd1 : ‖deriv toppilaEntire z - deriv (seq (n + 1)).P z‖ ≤
      (ε_n / 8) * ‖deriv (seq (n + 1)).P z_k‖ :=
    le_trans (toppilaEntire_approx_deriv (n + 1) hz_two) hτ_le
  have hd2 : ‖deriv (seq (n + 1)).P z - deriv (seq (n + 1)).P z_k‖ ≤
      (ε_n / 4) * ‖deriv (seq (n + 1)).P z_k‖ :=
    hdP_osc z hz
  have hrew : deriv toppilaEntire z - deriv toppilaEntire z_k =
      (deriv toppilaEntire z - deriv (seq (n + 1)).P z) +
      (deriv (seq (n + 1)).P z - deriv (seq (n + 1)).P z_k) -
      (deriv toppilaEntire z_k - deriv (seq (n + 1)).P z_k) := by ring
  rw [hrew]
  have htri1 := norm_sub_le
    ((deriv toppilaEntire z - deriv (seq (n + 1)).P z) +
      (deriv (seq (n + 1)).P z - deriv (seq (n + 1)).P z_k))
    (deriv toppilaEntire z_k - deriv (seq (n + 1)).P z_k)
  have htri2 := norm_add_le
    (deriv toppilaEntire z - deriv (seq (n + 1)).P z)
    (deriv (seq (n + 1)).P z - deriv (seq (n + 1)).P z_k)
  have hsum : ‖(deriv toppilaEntire z - deriv (seq (n + 1)).P z) +
      (deriv (seq (n + 1)).P z - deriv (seq (n + 1)).P z_k) -
      (deriv toppilaEntire z_k - deriv (seq (n + 1)).P z_k)‖ ≤
      (ε_n / 2) * ‖deriv (seq (n + 1)).P z_k‖ := by
    have hcomb : (ε_n / 8) * ‖deriv (seq (n + 1)).P z_k‖ +
        (ε_n / 4) * ‖deriv (seq (n + 1)).P z_k‖ +
        (ε_n / 8) * ‖deriv (seq (n + 1)).P z_k‖ =
        (ε_n / 2) * ‖deriv (seq (n + 1)).P z_k‖ := by ring
    linarith only [htri1, htri2, hd1, hd2, hdiff_zk, hcomb]
  have hε_pos : 0 ≤ ε_n := by dsimp [ε_n]; positivity
  calc ‖(deriv toppilaEntire z - deriv (seq (n + 1)).P z) +
          (deriv (seq (n + 1)).P z - deriv (seq (n + 1)).P z_k) -
          (deriv toppilaEntire z_k - deriv (seq (n + 1)).P z_k)‖
      ≤ (ε_n / 2) * ‖deriv (seq (n + 1)).P z_k‖ := hsum
    _ ≤ (ε_n / 2) * ((4 / 3 : ℝ) * ‖deriv toppilaEntire z_k‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hL_ge]
    _ = ((2 / 3 : ℝ) * ε_n) * ‖deriv toppilaEntire z_k‖ := by ring
    _ ≤ ε_n * ‖deriv toppilaEntire z_k‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith only [hε_pos]

lemma toppilaEntire_injOn_stageBall (n : ℕ) (k : Fin (stepSpec n).N) :
    InjOn toppilaEntire (closedBall (stageRootCenter n k) (stageRootRadius n)) := by
  obtain ⟨_, _, _, hdf_ne, _, hosc⟩ := toppilaEntire_local_deriv n k
  have hε : 1 / (10 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact local_injOn_closedBall toppilaEntire_differentiable hdf_ne hε hosc

lemma toppilaEntire_deriv_ne_zero_on_stageBall (n : ℕ) (k : Fin (stepSpec n).N)
    {z : ℂ} (hz : z ∈ closedBall (stageRootCenter n k) (stageRootRadius n)) :
    deriv toppilaEntire z ≠ 0 := by
  obtain ⟨_, _, _, hdf_ne, _, hosc⟩ := toppilaEntire_local_deriv n k
  have hε : 1 / (10 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact local_deriv_ne_zero_on_closedBall hdf_ne hε hosc hz

/-- Existence and first-order Taylor expansion of the unique `c`-root of `toppilaEntire` in
`closedBall (stageRootCenter n k) (stageRootRadius n)` whenever `‖c‖ ≤ 2 * (n + 1)`. -/
lemma exists_stage_c_root (n : ℕ) (k : Fin (stepSpec n).N) {c : ℂ}
    (hc : ‖c‖ ≤ 2 * ((n : ℝ) + 1)) :
    ∃ w ∈ closedBall (stageRootCenter n k) (stageRootRadius n),
      toppilaEntire w = c ∧
      w ∈ ball (stageRootCenter n k) (stageRootRadius n) ∧
      ‖(w - stageRootCenter n k) - c / deriv toppilaEntire (stageRootCenter n k)‖ ≤
        (4 * (1 / (10 * ((n : ℝ) + 1))) / 3) *
          (‖c‖ / ‖deriv toppilaEntire (stageRootCenter n k)‖) := by
  obtain ⟨hf_zero, _, _, hdf_ne, hrad_cap, hosc⟩ := toppilaEntire_local_deriv n k
  have hε0 : (0 : ℝ) ≤ 1 / (10 * ((n : ℝ) + 1)) := by positivity
  have hε : 1 / (10 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact local_exists_root_in_closedBall toppilaEntire_differentiable (stageRootRadius_pos n)
    hf_zero hdf_ne hε0 hε hosc (le_trans hc hrad_cap)

/-- Every `c`-point of `toppilaEntire` in the `n`-th annulus `2 * r_n ≤ ‖z‖ ≤ 2 * r_{n+1}`
(for `‖c‖ ≤ 2 * (n + 1)`) lies inside one of the `N_n` isolation balls. -/
lemma annulus_root_in_stageBall (n : ℕ) {c z : ℂ}
    (hc : ‖c‖ ≤ 2 * ((n : ℝ) + 1))
    (hz1 : 2 * (seq n).r ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2 * (seq (n + 1)).r)
    (hfz : toppilaEntire z = c) :
    ∃ k : Fin (stepSpec n).N,
      z ∈ closedBall (stageRootCenter n k) (stageRootRadius n) := by
  by_contra hnone
  have hout : ∀ k : Fin (stepSpec n).N,
      z ∉ ball (stageRootCenter n k) (stageRootRadius n / 2) := by
    intro k hk
    apply hnone
    refine ⟨k, ?_⟩
    have hrad : stageRootRadius n / 2 ≤ stageRootRadius n := by
      have hp := stageRootRadius_pos n
      linarith only [hp]
    exact ball_subset_closedBall (ball_subset_ball hrad hk)
  have hout' : ∀ k : Fin (stepSpec n).N,
      z ∉ ball (((stepSpec n).next.r : ℂ) *
        unitRoot (stepSpec n).N (stepSpec n).t (stepSpec n).θ (stepSpec n).δ k)
        ((stepSpec n).σ * (stepSpec n).next.r / 2) := hout
  have hlarge := (stepSpec n).hannulus_large z hz1 hz2 hout'
  rw [stepSpec_next] at hlarge
  have happr := toppilaEntire_approx_P (n + 1) (mem_closedBall_zero_iff.mpr hz2)
  rw [hfz] at happr
  have hτ_le1 : (seq (n + 1)).τ ≤ 1 := (seq (n + 1)).hτ_le
  have htri := norm_sub_norm_le ((seq (n + 1)).P z) ((seq (n + 1)).P z - toppilaEntire z)
  rw [sub_sub_cancel, norm_sub_rev, hfz] at htri
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith only [hlarge, happr, hτ_le1, htri, hc, hn0]

/-- Inductive upper bound on `aPointCountOn toppilaEntire (closedBall 0 (2 * r_{m₀ + d})) c`:
once `‖c‖ ≤ 2 * (m₀ + 1)`, each subsequent stage adds at most `N_m` simple `c`-points, so the
total count up to `2 * r_n` is at most `C₀ + D_n`. -/
lemma aPointCount_closedBall_two_r_le (m₀ : ℕ) {c : ℂ}
    (hc : ‖c‖ ≤ 2 * ((m₀ : ℝ) + 1)) :
    ∀ d : ℕ,
      aPointCountOn toppilaEntire (closedBall (0 : ℂ) (2 * (seq (m₀ + d)).r)) c ≤
        aPointCountOn toppilaEntire (closedBall (0 : ℂ) (2 * (seq m₀).r)) c +
          (seq (m₀ + d)).D
  | 0 => by simp
  | d + 1 => by
      let m := m₀ + d
      have ihm := aPointCount_closedBall_two_r_le m₀ hc d
      have hcm : ‖c‖ ≤ 2 * ((m : ℝ) + 1) := by
        have hm0 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_add_right m₀ d)
        linarith only [hc, hm0]
      choose w hw_mem hw_val _ _ using fun k : Fin (stepSpec m).N ↦ exists_stage_c_root m k hcm
      let T : Finset ℂ := Finset.univ.image w
      have hT_card : T.card ≤ (stepSpec m).N :=
        le_trans Finset.card_image_le (by simp)
      have hsplit := aPointCountOn_le_add_card_of_split
        (f := toppilaEntire)
        (U := closedBall (0 : ℂ) (2 * (seq (m + 1)).r))
        (V := closedBall (0 : ℂ) (2 * (seq m).r))
        (R := 2 * (seq (m + 1)).r) (R_V := 2 * (seq m).r) (R₀ := 2 * (seq m).r)
        (a := c)
        toppilaEntire_differentiable Subset.rfl Subset.rfl
        (fun z _ hz ↦ hz) T
        (fun z hzU hznot hfz ↦ by
          have hz2 : ‖z‖ ≤ 2 * (seq (m + 1)).r := mem_closedBall_zero_iff.mp hzU
          have hz1 : 2 * (seq m).r ≤ ‖z‖ :=
            (lt_of_not_ge fun hle ↦ hznot (mem_closedBall_zero_iff.mpr hle)).le
          obtain ⟨k, hzk⟩ := annulus_root_in_stageBall m hcm hz1 hz2 hfz
          have heq : z = w k :=
            toppilaEntire_injOn_stageBall m k hzk (hw_mem k) (hfz.trans (hw_val k).symm)
          refine ⟨?_, toppilaEntire_deriv_ne_zero_on_stageBall m k hzk⟩
          rw [heq]
          exact Finset.mem_image_of_mem w (Finset.mem_univ k))
      have hD_step : (seq (m + 1)).D = (seq m).D + (stepSpec m).N := by
        have hd := (stepSpec m).hD_step
        rwa [stepSpec_next] at hd
      have hidx : m₀ + (d + 1) = m + 1 := (Nat.add_assoc m₀ d 1).symm
      rw [hidx]
      dsimp only [m] at hsplit hD_step hT_card ⊢
      omega

/-! ### 5. Radial expansion of inner `a`-points and `b`-points and separation by `Q_n` -/

/-- Elementary two-sided modulus estimate for `(r : ℂ) + δw` when `0 < r` and `‖δw‖ ≤ r / 2`. -/
lemma norm_real_add_bounds {r : ℝ} {δw : ℂ} (hr : 0 < r) (hδ : ‖δw‖ ≤ r / 2) :
    r + δw.re ≤ ‖(r : ℂ) + δw‖ ∧ ‖(r : ℂ) + δw‖ ≤ r + δw.re + ‖δw‖ ^ 2 / r := by
  have hre_eq : ((r : ℂ) + δw).re = r + δw.re := by simp
  have hlow : r + δw.re ≤ ‖(r : ℂ) + δw‖ := by
    rw [← hre_eq]
    exact Complex.re_le_norm ((r : ℂ) + δw)
  refine ⟨hlow, ?_⟩
  have hre_abs : -‖δw‖ ≤ δw.re := by
    have := neg_abs_le δw.re
    have habs : |δw.re| ≤ ‖δw‖ := Complex.abs_re_le_norm δw
    linarith only [this, habs]
  have hX_half : r / 2 ≤ r + δw.re := by linarith only [hδ, hre_abs]
  have hRHS_nonneg : 0 ≤ r + δw.re + ‖δw‖ ^ 2 / r := by
    have hq : 0 ≤ ‖δw‖ ^ 2 / r := by positivity
    linarith only [hX_half, hr, hq]
  have hsq_lhs : ‖(r : ℂ) + δw‖ ^ 2 = (r + δw.re) ^ 2 + δw.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have him_le : δw.im ^ 2 ≤ ‖δw‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre2 : 0 ≤ δw.re * δw.re := mul_self_nonneg δw.re
    have heq : δw.im ^ 2 = δw.im * δw.im := sq δw.im
    linarith only [hre2, heq]
  have hsq_le : ‖(r : ℂ) + δw‖ ^ 2 ≤ (r + δw.re + ‖δw‖ ^ 2 / r) ^ 2 := by
    rw [hsq_lhs]
    have hcross : ‖δw‖ ^ 2 ≤ 2 * (r + δw.re) * (‖δw‖ ^ 2 / r) := by
      have hm : 2 * (r / 2) * (‖δw‖ ^ 2 / r) ≤ 2 * (r + δw.re) * (‖δw‖ ^ 2 / r) := by
        have hq : 0 ≤ ‖δw‖ ^ 2 / r := by positivity
        have h2X : 2 * (r / 2) ≤ 2 * (r + δw.re) := by linarith only [hX_half]
        exact mul_le_mul_of_nonneg_right h2X hq
      have hsimp : 2 * (r / 2) * (‖δw‖ ^ 2 / r) = ‖δw‖ ^ 2 := by
        field_simp [hr.ne']
      rwa [hsimp] at hm
    have hsq_term : 0 ≤ (‖δw‖ ^ 2 / r) ^ 2 := sq_nonneg _
    have hexp : (r + δw.re + ‖δw‖ ^ 2 / r) ^ 2 =
        (r + δw.re) ^ 2 + 2 * (r + δw.re) * (‖δw‖ ^ 2 / r) + (‖δw‖ ^ 2 / r) ^ 2 := by ring
    rw [hexp]
    linarith only [him_le, hcross, hsq_term]
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRHS_nonneg] at habs

/-- First-order radial expansion of the unique inner `c`-root `w` (`k < t_n`) around
`stageRootCenter n k = r_{n+1} * u_k`. -/
lemma inner_root_norm_approx {n : ℕ} (hn1 : 1 ≤ n)
    {k : Fin (stepSpec n).N} (hk : k.1 < (stepSpec n).t)
    {c w : ℂ} (hc : ‖c‖ ≤ ((n : ℝ) + 1) / 4)
    (hw_first :
      ‖(w - stageRootCenter n k) - c / deriv toppilaEntire (stageRootCenter n k)‖ ≤
        (4 * (1 / (10 * ((n : ℝ) + 1))) / 3) *
          (‖c‖ / ‖deriv toppilaEntire (stageRootCenter n k)‖)) :
    let r' := (seq (n + 1)).r
    let M_scale := ‖(seq n).A‖ * ((stepSpec n).N : ℝ) * r' ^ ((seq n).D - 1)
    let ψ := stageAngle n
    |(‖w‖ - r') - (c * Complex.exp (-(ψ : ℂ) * Complex.I)).re / M_scale| ≤
      (5 * (‖c‖ + 1) ^ 2 / ((n : ℝ) + 1)) / M_scale := by
  intro r' M_scale ψ
  let sp := stepSpec n
  let u_k := rotRoot sp.N sp.θ k
  let z_k := stageRootCenter n k
  let L_f := deriv toppilaEntire z_k
  let L_P := deriv (seq (n + 1)).P z_k
  let ε_n : ℝ := 1 / (10 * ((n : ℝ) + 1))
  let E_ψ : ℂ := (M_scale : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)
  have hr'_ge1 : 1 ≤ r' := (seq (n + 1)).hr
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one hr'_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε_le20 : ε_n ≤ 1 / 20 := by
    dsimp [ε_n]
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn_ge1])
  have hzk_eq : z_k = (r' : ℂ) * u_k := by
    unfold z_k stageRootCenter unitRoot
    rw [if_pos hk]
  have hM_ge : ((n : ℝ) + 1) ≤ M_scale := sp.hinner_phase.1
  have hphase_all := sp.hinner_phase.2
  have hM_pos : 0 < M_scale := lt_of_lt_of_le hn_pos hM_ge
  have hE_norm : ‖E_ψ‖ = M_scale := by
    dsimp [E_ψ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hM_pos]
  have hE_ne : E_ψ ≠ 0 := norm_pos_iff.mp (by rw [hE_norm]; exact hM_pos)
  have hphase_P : ‖(u_k * L_P) / E_ψ - 1‖ ≤ ε_n / 2 := by
    have hp := hphase_all k hk
    change ‖(u_k * deriv (seq (n + 1)).P ((r' : ℂ) * u_k)) / E_ψ - 1‖ ≤
      1 / (20 * ((n : ℝ) + 1)) at hp
    have heq : 1 / (20 * ((n : ℝ) + 1)) = ε_n / 2 := by
      dsimp [ε_n]
      field_simp [hn_pos.ne']
      ring
    rw [← hzk_eq, heq] at hp
    exact hp
  obtain ⟨_, _, hLf_LP, hLf_ne, _, _⟩ := toppilaEntire_local_deriv n k
  have hu_norm : ‖u_k‖ = 1 := norm_rotRoot sp.N sp.θ k
  have hu_ne : u_k ≠ 0 := rotRoot_ne_zero sp.N sp.θ k
  have hLP_le_2M : ‖L_P‖ ≤ 2 * M_scale := by
    have htri := norm_sub_norm_le ((u_k * L_P) / E_ψ) 1
    rw [norm_one] at htri
    have hq : ‖(u_k * L_P) / E_ψ‖ ≤ 2 := by linarith only [htri, hphase_P, hε_le20]
    rw [norm_div, norm_mul, hu_norm, one_mul, hE_norm] at hq
    exact (div_le_iff₀ hM_pos).mp hq
  have hphase_f : ‖(u_k * L_f) / E_ψ - 1‖ ≤ ε_n := by
    have hrew : (u_k * L_f) / E_ψ - 1 =
        (u_k * (L_f - L_P)) / E_ψ + ((u_k * L_P) / E_ψ - 1) := by ring
    rw [hrew]
    have h1 : ‖(u_k * (L_f - L_P)) / E_ψ‖ ≤ ε_n / 4 := by
      rw [norm_div, norm_mul, hu_norm, one_mul, hE_norm]
      refine (div_le_iff₀ hM_pos).mpr ?_
      calc ‖L_f - L_P‖ ≤ (ε_n / 8) * ‖L_P‖ := hLf_LP
        _ ≤ (ε_n / 8) * (2 * M_scale) :=
            mul_le_mul_of_nonneg_left hLP_le_2M (by dsimp [ε_n]; positivity)
        _ = (ε_n / 4) * M_scale := by ring
    have htri := norm_add_le ((u_k * (L_f - L_P)) / E_ψ) ((u_k * L_P) / E_ψ - 1)
    have hε0 : 0 ≤ ε_n := by dsimp [ε_n]; positivity
    linarith only [htri, h1, hphase_P, hε0]
  have hLf_ge_half : (1 / 2 : ℝ) * M_scale ≤ ‖L_f‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - (u_k * L_f) / E_ψ)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    have hq : (1 / 2 : ℝ) ≤ ‖(u_k * L_f) / E_ψ‖ := by linarith only [htri, hphase_f, hε_le20]
    rw [norm_div, norm_mul, hu_norm, one_mul, hE_norm] at hq
    exact (le_div_iff₀ hM_pos).mp hq
  have hLf_pos : 0 < ‖L_f‖ := lt_of_lt_of_le (by positivity) hLf_ge_half
  have hinv_phase : ‖E_ψ / (u_k * L_f) - 1‖ ≤ 2 * ε_n := by
    have hrew : E_ψ / (u_k * L_f) - 1 =
        (1 - (u_k * L_f) / E_ψ) / ((u_k * L_f) / E_ψ) := by
      have hLf_ne' : L_f ≠ 0 := hLf_ne
      field_simp [hu_ne, hLf_ne', hE_ne]
    rw [hrew, norm_div, norm_sub_rev]
    have hden : (1 / 2 : ℝ) ≤ ‖(u_k * L_f) / E_ψ‖ := by
      rw [norm_div, norm_mul, hu_norm, one_mul, hE_norm]
      exact (le_div_iff₀ hM_pos).mpr hLf_ge_half
    calc ‖(u_k * L_f) / E_ψ - 1‖ / ‖(u_k * L_f) / E_ψ‖
        ≤ ε_n / (1 / 2 : ℝ) :=
          div_le_div₀ (by dsimp [ε_n]; positivity) hphase_f (by norm_num) hden
      _ = 2 * ε_n := by ring
  let δw : ℂ := (w - z_k) / u_k
  let δ₀ : ℂ := (c * Complex.exp (-(ψ : ℂ) * Complex.I)) / (M_scale : ℂ)
  have hw_decomp : w / u_k = (r' : ℂ) + δw := by
    dsimp [δw]
    rw [hzk_eq]
    field_simp [hu_ne]
    ring
  have hw_norm_eq : ‖w‖ = ‖(r' : ℂ) + δw‖ := by
    have : ‖w / u_k‖ = ‖w‖ := by rw [norm_div, hu_norm, div_one]
    rw [← this, hw_decomp]
  have hδ0_eq : c / E_ψ = δ₀ := by
    dsimp [E_ψ, δ₀]
    have hexp_inv : (Complex.exp ((ψ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-(ψ : ℂ) * Complex.I) := by
      rw [neg_mul, Complex.exp_neg]
    rw [div_eq_mul_inv, mul_inv, ← hexp_inv]
    ring
  have hδ0_norm : ‖δ₀‖ = ‖c‖ / M_scale := by
    dsimp [δ₀]
    have hexp1 : ‖Complex.exp (-(ψ : ℂ) * Complex.I)‖ = 1 := by
      have : -(ψ : ℂ) * Complex.I = (((-ψ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_div, norm_mul, hexp1, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hM_pos]
  have hδw_sub_δ0 : ‖δw - δ₀‖ ≤ (5 * ε_n * ‖c‖) / M_scale := by
    have hstep1 : ‖δw - c / (u_k * L_f)‖ ≤ (3 * ε_n * ‖c‖) / M_scale := by
      have hrew : δw - c / (u_k * L_f) = ((w - z_k) - c / L_f) / u_k := by
        dsimp [δw]
        field_simp [hu_ne, hLf_ne]
      rw [hrew, norm_div, hu_norm, div_one]
      calc ‖(w - z_k) - c / L_f‖
          ≤ (4 * ε_n / 3) * (‖c‖ / ‖L_f‖) := hw_first
        _ ≤ (4 * ε_n / 3) * (‖c‖ / ((1 / 2 : ℝ) * M_scale)) := by
            apply mul_le_mul_of_nonneg_left _ (by dsimp [ε_n]; positivity)
            exact div_le_div_of_nonneg_left (norm_nonneg c) (by positivity) hLf_ge_half
        _ = (8 / 3 : ℝ) * ((ε_n * ‖c‖) / M_scale) := by
            field_simp [hM_pos.ne']
            ring
        _ ≤ (3 * ε_n * ‖c‖) / M_scale := by
            have heq : (3 * ε_n * ‖c‖) / M_scale = 3 * ((ε_n * ‖c‖) / M_scale) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [ε_n]; positivity)
    have hstep2 : ‖c / (u_k * L_f) - δ₀‖ ≤ (2 * ε_n * ‖c‖) / M_scale := by
      have hrew : c / (u_k * L_f) - δ₀ = δ₀ * (E_ψ / (u_k * L_f) - 1) := by
        rw [← hδ0_eq]
        field_simp [hE_ne, hu_ne, hLf_ne]
      rw [hrew, norm_mul, hδ0_norm]
      calc (‖c‖ / M_scale) * ‖E_ψ / (u_k * L_f) - 1‖
          ≤ (‖c‖ / M_scale) * (2 * ε_n) :=
            mul_le_mul_of_nonneg_left hinv_phase (by positivity)
        _ = (2 * ε_n * ‖c‖) / M_scale := by ring
    have hrew : δw - δ₀ = (δw - c / (u_k * L_f)) + (c / (u_k * L_f) - δ₀) := by ring
    rw [hrew]
    calc ‖(δw - c / (u_k * L_f)) + (c / (u_k * L_f) - δ₀)‖
        ≤ ‖δw - c / (u_k * L_f)‖ + ‖c / (u_k * L_f) - δ₀‖ := norm_add_le _ _
      _ ≤ (3 * ε_n * ‖c‖) / M_scale + (2 * ε_n * ‖c‖) / M_scale := add_le_add hstep1 hstep2
      _ = (5 * ε_n * ‖c‖) / M_scale := by ring
  have hδw_norm_le : ‖δw‖ ≤ (2 * ‖c‖) / M_scale := by
    have htri : ‖δw‖ ≤ ‖δw - δ₀‖ + ‖δ₀‖ := by
      have := norm_add_le (δw - δ₀) δ₀
      simpa using this
    rw [hδ0_norm] at htri
    have h5 : (5 * ε_n * ‖c‖) / M_scale ≤ ‖c‖ / M_scale := by
      apply div_le_div_of_nonneg_right _ hM_pos.le
      have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
      have hm := mul_le_mul_of_nonneg_right hε_le20 hc0
      linarith only [hm, hc0]
    calc ‖δw‖ ≤ ‖δw - δ₀‖ + ‖c‖ / M_scale := htri
      _ ≤ (5 * ε_n * ‖c‖) / M_scale + ‖c‖ / M_scale := add_le_add hδw_sub_δ0 le_rfl
      _ ≤ ‖c‖ / M_scale + ‖c‖ / M_scale := add_le_add h5 le_rfl
      _ = (2 * ‖c‖) / M_scale := by ring
  have hδw_half_r : ‖δw‖ ≤ r' / 2 := by
    have h1 : (2 * ‖c‖) / M_scale ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]
      linarith only [hc, hM_ge]
    have h2 : (1 / 2 : ℝ) ≤ r' / 2 := by linarith only [hr'_ge1]
    exact le_trans hδw_norm_le (le_trans h1 h2)
  obtain ⟨hmod_low, hmod_high⟩ := norm_real_add_bounds hr'_pos hδw_half_r
  rw [← hw_norm_eq] at hmod_low hmod_high
  have hδ0_re : δ₀.re = (c * Complex.exp (-(ψ : ℂ) * Complex.I)).re / M_scale := by
    dsimp [δ₀]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
  have hre_diff : |δw.re - δ₀.re| ≤ (5 * ε_n * ‖c‖) / M_scale := by
    have h1 : |δw.re - δ₀.re| = |(δw - δ₀).re| := by simp
    rw [h1]
    exact le_trans (Complex.abs_re_le_norm (δw - δ₀)) hδw_sub_δ0
  have hquad_err : ‖δw‖ ^ 2 / r' ≤ (4 * ‖c‖ ^ 2 / ((n : ℝ) + 1)) / M_scale := by
    have hsq : ‖δw‖ ^ 2 ≤ ((2 * ‖c‖) / M_scale) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδw_norm_le 2
    calc ‖δw‖ ^ 2 / r'
        ≤ ‖δw‖ ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hr'_ge1
      _ = ‖δw‖ ^ 2 := div_one _
      _ ≤ ((2 * ‖c‖) / M_scale) ^ 2 := hsq
      _ = (4 * ‖c‖ ^ 2 / M_scale) / M_scale := by
          field_simp [hM_pos.ne']
          ring
      _ ≤ (4 * ‖c‖ ^ 2 / ((n : ℝ) + 1)) / M_scale := by
          apply div_le_div_of_nonneg_right _ hM_pos.le
          exact div_le_div_of_nonneg_left (by positivity) hn_pos hM_ge
  have htot_err : (5 * ε_n * ‖c‖) / M_scale + (4 * ‖c‖ ^ 2 / ((n : ℝ) + 1)) / M_scale ≤
      (5 * (‖c‖ + 1) ^ 2 / ((n : ℝ) + 1)) / M_scale := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hM_pos.le
    have h5e : 5 * ε_n * ‖c‖ = (‖c‖ / 2) / ((n : ℝ) + 1) := by
      dsimp [ε_n]
      field_simp [hn_pos.ne']
      ring
    rw [h5e, ← add_div]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
    have hexp : 5 * (‖c‖ + 1) ^ 2 - (‖c‖ / 2 + 4 * ‖c‖ ^ 2) =
        ‖c‖ ^ 2 + (19 / 2 : ℝ) * ‖c‖ + 5 := by ring
    have hpos_rem : 0 ≤ ‖c‖ ^ 2 + (19 / 2 : ℝ) * ‖c‖ + 5 := by positivity
    linarith only [hexp, hpos_rem]
  rw [← hδ0_re]
  obtain ⟨hre_l, hre_u⟩ := abs_le.mp hre_diff
  have hq0 : 0 ≤ ‖δw‖ ^ 2 / r' := by positivity
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hmod_low, hre_l, hq0, hquad_err, htot_err]
  · linarith only [hmod_high, hre_u, hquad_err, htot_err]

/-! ### 6. Master counting ratio theorem (open and closed discs simultaneously) -/

/-- Master simultaneous open- and closed-disc unbounded ratio theorem for `toppilaEntire`. -/
theorem toppilaEntire_unbounded_both (a b : ℂ) (hab : a ≠ b) (M : ℕ) (R : ℝ) :
    ∃ Q : ℝ, R < Q ∧
      0 < aPointCount toppilaEntire Q b ∧
      M * aPointCount toppilaEntire Q b < aPointCount toppilaEntire Q a ∧
      0 < aPointCountClosed toppilaEntire Q b ∧
      M * aPointCountClosed toppilaEntire Q b < aPointCountClosed toppilaEntire Q a := by
  let B_ab : ℝ := max ‖a‖ ‖b‖ + 1
  have hB_pos : 0 < B_ab := by
    have : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
    linarith only [this]
  have ha_le_B : ‖a‖ ≤ B_ab := by
    have := le_max_left ‖a‖ ‖b‖
    dsimp [B_ab]
    linarith only [this]
  have hb_le_B : ‖b‖ ≤ B_ab := by
    have := le_max_right ‖a‖ ‖b‖
    dsimp [B_ab]
    linarith only [this]
  have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt B_ab
  have ha_m₀ : ‖a‖ ≤ 2 * ((m₀ : ℝ) + 1) := by
    have hm0_pos : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith only [ha_le_B, hm₀, hm0_pos]
  have hb_m₀ : ‖b‖ ≤ 2 * ((m₀ : ℝ) + 1) := by
    have hm0_pos : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith only [hb_le_B, hm₀, hm0_pos]
  let C₀ : ℕ := aPointCountOn toppilaEntire (closedBall (0 : ℂ) (2 * (seq m₀).r)) b
  obtain ⟨m_R, hm_R⟩ := exists_stage_covering_radius (max 0 R)
  obtain ⟨m_err, hm_err⟩ := exists_nat_gt (50 * (B_ab + 1) ^ 2 / ‖b - a‖ + 4 * B_ab + 2)
  let N₀ : ℕ := max (max (m₀ + 1) (m_R + 1)) (max m_err (M * (C₀ + 1) + 1))
  obtain ⟨n, hn_N₀, halign⟩ := exists_stage_angle_aligned (b - a) (sub_ne_zero.mpr hab.symm) N₀
  have hn_m₀ : m₀ + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_N₀
  have hn_mR : m_R + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_N₀
  have hn_err : m_err ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_N₀
  have hn_MC : M * (C₀ + 1) + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_N₀
  have hn1 : 1 ≤ n := by omega
  have hn_err_real : 50 * (B_ab + 1) ^ 2 / ‖b - a‖ + 4 * B_ab + 2 < (n : ℝ) :=
    lt_of_lt_of_le hm_err (Nat.cast_le.mpr hn_err)
  have ha_quarter : ‖a‖ ≤ ((n : ℝ) + 1) / 4 := by
    have hpos_q : 0 ≤ 50 * (B_ab + 1) ^ 2 / ‖b - a‖ := by positivity
    linarith only [ha_le_B, hn_err_real, hpos_q]
  have hb_quarter : ‖b‖ ≤ ((n : ℝ) + 1) / 4 := by
    have hpos_q : 0 ≤ 50 * (B_ab + 1) ^ 2 / ‖b - a‖ := by positivity
    linarith only [hb_le_B, hn_err_real, hpos_q]
  have ha_2n : ‖a‖ ≤ 2 * ((n : ℝ) + 1) := by linarith only [ha_quarter, norm_nonneg a]
  have hb_2n : ‖b‖ ≤ 2 * ((n : ℝ) + 1) := by linarith only [hb_quarter, norm_nonneg b]
  let sp := stepSpec n
  let r' := (seq (n + 1)).r
  let ψ := stageAngle n
  let M_scale : ℝ := ‖(seq n).A‖ * (sp.N : ℝ) * r' ^ ((seq n).D - 1)
  have hM_ge : ((n : ℝ) + 1) ≤ M_scale := sp.hinner_phase.1
  have hM_pos : 0 < M_scale := lt_of_lt_of_le (by positivity) hM_ge
  let α_re : ℝ := (a * Complex.exp (-(ψ : ℂ) * Complex.I)).re
  let β_re : ℝ := (b * Complex.exp (-(ψ : ℂ) * Complex.I)).re
  have hβ_sub_α : ‖b - a‖ / 2 ≤ β_re - α_re := by
    have hrew : β_re - α_re = ((b - a) * Complex.exp (-(ψ : ℂ) * Complex.I)).re := by
      dsimp [α_re, β_re]
      rw [sub_mul, Complex.sub_re]
    rwa [hrew]
  let Q : ℝ := r' + (α_re + β_re) / (2 * M_scale)
  choose wa hwa_mem hwa_val _ hwa_first using
    fun k : Fin sp.N ↦ exists_stage_c_root n k ha_2n
  choose wb hwb_mem hwb_val _ hwb_first using
    fun k : Fin sp.N ↦ exists_stage_c_root n k hb_2n
  have herr_small : ∀ {c : ℂ}, ‖c‖ ≤ B_ab →
      (5 * (‖c‖ + 1) ^ 2 / ((n : ℝ) + 1)) / M_scale ≤ ‖b - a‖ / (10 * M_scale) := by
    intro c hcB
    have hnum_le : 5 * (‖c‖ + 1) ^ 2 ≤ 5 * (B_ab + 1) ^ 2 := by
      have h1 : ‖c‖ + 1 ≤ B_ab + 1 := by linarith only [hcB]
      have h2 : (‖c‖ + 1) ^ 2 ≤ (B_ab + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      linarith only [h2]
    have hn_gt : 50 * (B_ab + 1) ^ 2 / ‖b - a‖ ≤ (n : ℝ) + 1 := by
      linarith only [hn_err_real, hB_pos]
    have h1 : 5 * (B_ab + 1) ^ 2 / ((n : ℝ) + 1) ≤ ‖b - a‖ / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm := (div_le_iff₀ hba_pos).mp hn_gt
      linarith only [hm]
    have h2 : 5 * (‖c‖ + 1) ^ 2 / ((n : ℝ) + 1) ≤ ‖b - a‖ / 10 :=
      le_trans (div_le_div_of_nonneg_right hnum_le (by positivity)) h1
    calc (5 * (‖c‖ + 1) ^ 2 / ((n : ℝ) + 1)) / M_scale
        ≤ (‖b - a‖ / 10) / M_scale := div_le_div_of_nonneg_right h2 hM_pos.le
      _ = ‖b - a‖ / (10 * M_scale) := by rw [div_div]
  have hwa_lt_Q : ∀ k : Fin sp.N, k.1 < sp.t → ‖wa k‖ < Q := by
    intro k hk
    have happr := inner_root_norm_approx hn1 hk ha_quarter (hwa_first k)
    have herr := herr_small ha_le_B
    have hu := (abs_le.mp happr).2
    have hgap : 0 < ‖b - a‖ / M_scale := div_pos hba_pos hM_pos
    have h1 : ‖wa k‖ ≤ r' + α_re / M_scale + ‖b - a‖ / (10 * M_scale) := by
      linarith only [hu, herr]
    have h2 : r' + α_re / M_scale + ‖b - a‖ / (10 * M_scale) < Q := by
      dsimp [Q]
      have hdiv_gap : (‖b - a‖ / 2) / M_scale ≤ (β_re - α_re) / M_scale :=
        div_le_div_of_nonneg_right hβ_sub_α hM_pos.le
      have hrew1 : r' + (α_re + β_re) / (2 * M_scale) =
          r' + α_re / M_scale + (1 / 2 : ℝ) * ((β_re - α_re) / M_scale) := by
        field_simp [hM_pos.ne']
        ring
      have hrew2 : (‖b - a‖ / 2) / M_scale = (1 / 2 : ℝ) * (‖b - a‖ / M_scale) := by ring
      have hrew3 : ‖b - a‖ / (10 * M_scale) = (1 / 10 : ℝ) * (‖b - a‖ / M_scale) := by
        field_simp [hM_pos.ne']
      rw [hrew1, hrew3]
      rw [hrew2] at hdiv_gap
      linarith only [hdiv_gap, hgap]
    exact lt_of_le_of_lt h1 h2
  have hQ_lt_wb : ∀ k : Fin sp.N, k.1 < sp.t → Q < ‖wb k‖ := by
    intro k hk
    have happr := inner_root_norm_approx hn1 hk hb_quarter (hwb_first k)
    have herr := herr_small hb_le_B
    have hl := (abs_le.mp happr).1
    have hgap : 0 < ‖b - a‖ / M_scale := div_pos hba_pos hM_pos
    have h1 : r' + β_re / M_scale - ‖b - a‖ / (10 * M_scale) ≤ ‖wb k‖ := by
      linarith only [hl, herr]
    have h2 : Q < r' + β_re / M_scale - ‖b - a‖ / (10 * M_scale) := by
      dsimp [Q]
      have hdiv_gap : (‖b - a‖ / 2) / M_scale ≤ (β_re - α_re) / M_scale :=
        div_le_div_of_nonneg_right hβ_sub_α hM_pos.le
      have hrew1 : r' + (α_re + β_re) / (2 * M_scale) =
          r' + β_re / M_scale - (1 / 2 : ℝ) * ((β_re - α_re) / M_scale) := by
        field_simp [hM_pos.ne']
        ring
      have hrew2 : (‖b - a‖ / 2) / M_scale = (1 / 2 : ℝ) * (‖b - a‖ / M_scale) := by ring
      have hrew3 : ‖b - a‖ / (10 * M_scale) = (1 / 10 : ℝ) * (‖b - a‖ / M_scale) := by
        field_simp [hM_pos.ne']
      rw [hrew1, hrew3]
      rw [hrew2] at hdiv_gap
      linarith only [hdiv_gap, hgap]
    exact lt_of_lt_of_le h2 h1
  have ht_pos : 0 < sp.t := by
    have ht200 := stageT_ge_200 n (seq n).asymp.hD
    have hteq : sp.t = stageT n (seq n).D := sp.ht_eq
    omega
  have hN_gt_t : sp.t < sp.N := by
    rw [sp.hN_eq]
    have ht200 := stageT_ge_200 n (seq n).asymp.hD
    have hteq : sp.t = stageT n (seq n).D := sp.ht_eq
    have ht2 : 2 ≤ sp.t := by omega
    calc sp.t < sp.t * 2 := by omega
      _ ≤ sp.t * sp.t := Nat.mul_le_mul_left sp.t ht2
      _ ≤ (sp.t * sp.t) * sp.t := Nat.le_mul_of_pos_right _ (by omega)
      _ = sp.t ^ 3 := by ring
  let k₀ : Fin sp.N := ⟨0, lt_trans ht_pos hN_gt_t⟩
  have hk₀_lt : k₀.1 < sp.t := ht_pos
  have hQ_gt_2rn : 2 * (seq n).r < Q := by
    have hwa0_lt : ‖wa k₀‖ < Q := hwa_lt_Q k₀ hk₀_lt
    have hwa0_mem := hwa_mem k₀
    rw [mem_closedBall, dist_eq_norm] at hwa0_mem
    have hc0 : ‖stageRootCenter n k₀‖ = r' := by
      unfold stageRootCenter unitRoot
      rw [if_pos hk₀_lt, norm_mul, norm_rotRoot, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (seq (n + 1)).hr)]
    have hrad : stageRootRadius n ≤ (1 / 4 : ℝ) * r' :=
      mul_le_mul_of_nonneg_right sp.hσ_lt_quarter.le (lt_of_lt_of_le zero_lt_one (seq (n + 1)).hr).le
    have htri := norm_sub_norm_le (stageRootCenter n k₀) (stageRootCenter n k₀ - wa k₀)
    rw [sub_sub_cancel, norm_sub_rev, hc0] at htri
    have hr_step : 4 * (seq n).r < r' := seq_r_step n
    have hSr : 1 ≤ (seq n).r := (seq n).hr
    linarith only [hwa0_lt, hwa0_mem, hrad, htri, hr_step, hSr]
  have hQ_lt_r_plus_ρ : Q < r' + stageRootRadius n := by
    have hwb0_gt : Q < ‖wb k₀‖ := hQ_lt_wb k₀ hk₀_lt
    have hwb0_mem := hwb_mem k₀
    rw [mem_closedBall, dist_eq_norm] at hwb0_mem
    have hc0 : ‖stageRootCenter n k₀‖ = r' := by
      unfold stageRootCenter unitRoot
      rw [if_pos hk₀_lt, norm_mul, norm_rotRoot, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (seq (n + 1)).hr)]
    have htri : ‖wb k₀‖ ≤ ‖wb k₀ - stageRootCenter n k₀‖ + ‖stageRootCenter n k₀‖ := by
      have := norm_add_le (wb k₀ - stageRootCenter n k₀) (stageRootCenter n k₀)
      simpa using this
    rw [hc0] at htri
    linarith only [hwb0_gt, hwb0_mem, htri]
  have hR_lt_Q : R < Q := by
    have h1 : R < (seq m_R).r := lt_of_le_of_lt (le_max_right 0 R) hm_R
    have h2 : (seq m_R).r ≤ (seq n).r := seq_r_mono (by omega)
    have h3 : 1 ≤ (seq n).r := (seq n).hr
    linarith only [h1, h2, h3, hQ_gt_2rn]
  have hno_b_in_annulus : ∀ z : ℂ, ‖z‖ ≤ Q → z ∉ closedBall (0 : ℂ) (2 * (seq n).r) →
      toppilaEntire z ≠ b := by
    intro z hzQ hznot hzb
    have hz1 : 2 * (seq n).r ≤ ‖z‖ :=
      (lt_of_not_ge fun hle ↦ hznot (mem_closedBall_zero_iff.mpr hle)).le
    have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one (seq (n + 1)).hr
    have hrad_q : stageRootRadius n ≤ (1 / 4 : ℝ) * r' :=
      mul_le_mul_of_nonneg_right sp.hσ_lt_quarter.le hr'_pos.le
    have hz2 : ‖z‖ ≤ 2 * r' := by linarith only [hzQ, hQ_lt_r_plus_ρ, hrad_q, hr'_pos]
    obtain ⟨k, hzk⟩ := annulus_root_in_stageBall n hb_2n hz1 hz2 hzb
    by_cases hk : k.1 < sp.t
    · have heq : z = wb k :=
        toppilaEntire_injOn_stageBall n k hzk (hwb_mem k) (hzb.trans (hwb_val k).symm)
      have hgt := hQ_lt_wb k hk
      rw [← heq] at hgt
      linarith only [hzQ, hgt]
    · rw [mem_closedBall, dist_eq_norm] at hzk
      have hc_outer : ‖stageRootCenter n k‖ = sp.δ * r' := by
        unfold stageRootCenter unitRoot
        rw [if_neg hk, norm_mul, norm_mul, norm_rotRoot, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hr'_pos, abs_of_pos (lt_trans zero_lt_one sp.hδ_bounds.1)]
        ring
      have hgap : 4 * stageRootRadius n < (sp.δ - 1) * r' := by
        unfold stageRootRadius
        have hm := mul_lt_mul_of_pos_right sp.hσ_lt_gap hr'_pos
        linarith only [hm]
      have htri := norm_sub_norm_le (stageRootCenter n k) (stageRootCenter n k - z)
      rw [sub_sub_cancel, norm_sub_rev, hc_outer] at htri
      have hrad_pos : 0 < stageRootRadius n := stageRootRadius_pos n
      have hsp_eq : sp.δ * r' - stageRootRadius n = r' + ((sp.δ - 1) * r' - stageRootRadius n) := by
        ring
      linarith only [hzQ, hQ_lt_r_plus_ρ, hzk, hgap, htri, hrad_pos, hsp_eq]
  have hb_upper_closed : aPointCountClosed toppilaEntire Q b ≤ C₀ + (seq n).D := by
    rw [aPointCountClosed_eq_on]
    have hsplit := aPointCountOn_le_add_card_of_split
      (f := toppilaEntire)
      (U := closedBall (0 : ℂ) Q)
      (V := closedBall (0 : ℂ) (2 * (seq n).r))
      (R := Q) (R_V := 2 * (seq n).r) (R₀ := 2 * (seq n).r)
      (a := b)
      toppilaEntire_differentiable Subset.rfl Subset.rfl
      (fun z _ hz ↦ hz) ∅
      (fun z hzU hznot hzb ↦
        (hno_b_in_annulus z (mem_closedBall_zero_iff.mp hzU) hznot hzb).elim)
    rw [Finset.card_empty, add_zero] at hsplit
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hn_m₀)
    have hprev := aPointCount_closedBall_two_r_le m₀ hb_m₀ d
    rw [← hd_eq] at hprev
    exact le_trans hsplit hprev
  have hb_open_le_closed : aPointCount toppilaEntire Q b ≤ aPointCountClosed toppilaEntire Q b := by
    rw [aPointCount_eq_on, aPointCountClosed_eq_on]
    have hsplit := aPointCountOn_le_add_card_of_split
      (f := toppilaEntire)
      (U := ball (0 : ℂ) Q)
      (V := closedBall (0 : ℂ) Q)
      (R := Q) (R_V := Q) (R₀ := Q)
      (a := b)
      toppilaEntire_differentiable ball_subset_closedBall Subset.rfl
      (fun z _ hz ↦ hz) ∅
      (fun z hzU hznot _ ↦ (hznot (ball_subset_closedBall hzU)).elim)
    simpa using hsplit
  have hb_pos_open : 0 < aPointCount toppilaEntire Q b := by
    rw [aPointCount_eq_on]
    have hN_m0 : 0 < (stepSpec m₀).N := by
      have h8 := stageN_ge_8 m₀ (seq m₀).asymp.hD
      have hN_eq : (stepSpec m₀).N = stageN m₀ (seq m₀).D := by
        rw [(stepSpec m₀).hN_eq, (stepSpec m₀).ht_eq]
        rfl
      omega
    obtain ⟨w₀, hw₀_mem, hw₀_val, _, _⟩ :=
      exists_stage_c_root m₀ ⟨0, hN_m0⟩ hb_m₀
    have hw₀_in_two : w₀ ∈ closedBall (0 : ℂ) (2 * (seq (m₀ + 1)).r) :=
      stageRootBall_subset_two_r m₀ ⟨0, hN_m0⟩ hw₀_mem
    have hw₀_lt_Q : w₀ ∈ ball (0 : ℂ) Q := by
      rw [mem_ball_zero_iff]
      have h1 : ‖w₀‖ ≤ 2 * (seq (m₀ + 1)).r := mem_closedBall_zero_iff.mp hw₀_in_two
      have h2 : (seq (m₀ + 1)).r ≤ (seq n).r := seq_r_mono hn_m₀
      linarith only [h1, h2, hQ_gt_2rn]
    have hcard := aPointCountOn_ge_card_of_simple_roots
      (f := toppilaEntire) (U := ball (0 : ℂ) Q) (R := Q) (a := b)
      toppilaEntire_differentiable ball_subset_closedBall {w₀}
      (fun z hz ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hz
        rwa [hz])
      (fun z hz ↦ by
        rw [Finset.mem_singleton] at hz
        rw [hz]
        exact ⟨hw₀_val, toppilaEntire_deriv_ne_zero_on_stageBall m₀ ⟨0, hN_m0⟩ hw₀_mem⟩)
    have hcard1 : 1 ≤ aPointCountOn toppilaEntire (ball (0 : ℂ) Q) b := by simpa using hcard
    omega
  let I_inner : Finset (Fin sp.N) := Finset.univ.filter fun k : Fin sp.N ↦ k.1 < sp.t
  have hI_card : I_inner.card = sp.t := by
    have hbij : Finset.image (fun i : Fin sp.t ↦ (⟨i.1, lt_trans i.2 hN_gt_t⟩ : Fin sp.N))
        Finset.univ = I_inner := by
      ext k
      simp only [I_inner, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact i.2
      · intro hk
        exact ⟨⟨k.1, hk⟩, rfl⟩
    rw [← hbij, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact Fin.ext (congrArg (fun x : Fin sp.N ↦ x.1) hij)
  have hwa_inj : InjOn wa (I_inner : Set (Fin sp.N)) := by
    intro j _ k _ hjk_eq
    by_contra hne
    have hdisj : Disjoint (closedBall (stageRootCenter n j) (stageRootRadius n))
        (closedBall (stageRootCenter n k) (stageRootRadius n)) := sp.hdisjoint j k hne
    exact Set.disjoint_left.mp hdisj (hwa_mem j) (hjk_eq ▸ hwa_mem k)
  let S_a : Finset ℂ := I_inner.image wa
  have hSa_card : S_a.card = sp.t := by
    rw [Finset.card_image_of_injOn hwa_inj, hI_card]
  have hSa_in_ball : (S_a : Set ℂ) ⊆ ball (0 : ℂ) Q := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨k, hkI, rfl⟩ := hz
    rw [Finset.mem_filter] at hkI
    rw [mem_ball_zero_iff]
    exact hwa_lt_Q k hkI.2
  have hSa_roots : ∀ z ∈ S_a, toppilaEntire z = a ∧ deriv toppilaEntire z ≠ 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨k, _, rfl⟩ := hz
    exact ⟨hwa_val k, toppilaEntire_deriv_ne_zero_on_stageBall n k (hwa_mem k)⟩
  have ha_lower_open : sp.t ≤ aPointCount toppilaEntire Q a := by
    rw [aPointCount_eq_on, ← hSa_card]
    exact aPointCountOn_ge_card_of_simple_roots toppilaEntire_differentiable
      ball_subset_closedBall S_a hSa_in_ball hSa_roots
  have ha_lower_closed : sp.t ≤ aPointCountClosed toppilaEntire Q a := by
    rw [aPointCountClosed_eq_on, ← hSa_card]
    exact aPointCountOn_ge_card_of_simple_roots toppilaEntire_differentiable
      Subset.rfl S_a (hSa_in_ball.trans ball_subset_closedBall) hSa_roots
  have hratio_strict : M * (C₀ + (seq n).D) < sp.t := by
    rw [sp.ht_eq]
    have hD2 : 2 ≤ (seq n).D := (seq n).asymp.hD
    have h1 : M * (C₀ + (seq n).D) ≤ (M * (C₀ + 1)) * (seq n).D := by
      have hcD : C₀ + (seq n).D ≤ (C₀ + 1) * (seq n).D := by
        calc C₀ + (seq n).D ≤ C₀ * (seq n).D + 1 * (seq n).D :=
              Nat.add_le_add (Nat.le_mul_of_pos_right C₀ (by omega)) (by simp)
          _ = (C₀ + 1) * (seq n).D := (Nat.add_mul C₀ 1 (seq n).D).symm
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left M hcD
    have h2 : M * (C₀ + 1) < 50 * (n + 2) := by omega
    have h3 : (M * (C₀ + 1)) * (seq n).D < (50 * (n + 2)) * (seq n).D :=
      Nat.mul_lt_mul_of_pos_right h2 (by omega)
    exact lt_of_le_of_lt h1 h3
  have hb_upper_open : aPointCount toppilaEntire Q b ≤ C₀ + (seq n).D :=
    le_trans hb_open_le_closed hb_upper_closed
  refine ⟨Q, hR_lt_Q, hb_pos_open, ?_, lt_of_lt_of_le hb_pos_open hb_open_le_closed, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left M hb_upper_open)
      (lt_of_lt_of_le hratio_strict ha_lower_open)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left M hb_upper_closed)
      (lt_of_lt_of_le hratio_strict ha_lower_closed)

/-! ### 7. Main Theorems for Erdős Problem 1116 (JSP-000927) -/

/-- **Erdős Problem 1116** (Hayman 1974 Problem 1.25; solved by Toppila [To76, Theorem 3] and
Gol'dberg [Go78]): there exists an entire function `f : ℂ → ℂ` such that for every pair of
distinct finite values `a ≠ b`, `limsup_{r → ∞} n(r, a) / n(r, b) = ∞`.
Matches `FormalConjectures/ErdosProblems/1116.lean` verbatim. -/
theorem erdos_1116 :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b := by
  refine ⟨toppilaEntire, toppilaEntire_differentiable, fun a b hab M R ↦ ?_⟩
  obtain ⟨Q, hRQ, hb_pos, hab_lt, _, _⟩ := toppilaEntire_unbounded_both a b hab M R
  exact ⟨Q, hRQ, hb_pos, hab_lt⟩

/-- Meromorphic formulation of **Erdős Problem 1116** (`MeromorphicOn f Set.univ`). -/
theorem erdos_1116_meromorphic :
    ∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧
      ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b := by
  obtain ⟨f, hf, hratio⟩ := erdos_1116
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  exact ⟨f, han.meromorphicOn, hratio⟩

/-- Closed-disc formulation of **Erdős Problem 1116** (`|z| ≤ r`, matching the closed-disc
counting convention of Toppila [To76, p. 565]). -/
theorem erdos_1116_closed_disc :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ a b : ℂ, a ≠ b → UnboundedCountRatioClosed f a b := by
  refine ⟨toppilaEntire, toppilaEntire_differentiable, fun a b hab M R ↦ ?_⟩
  obtain ⟨Q, hRQ, _, _, hb_pos_c, hab_lt_c⟩ := toppilaEntire_unbounded_both a b hab M R
  exact ⟨Q, hRQ, hb_pos_c, hab_lt_c⟩

/-- Bridge from `UnboundedCountRatio` to `EReal`-valued `Filter.limsup = ⊤`. -/
lemma limsup_ratio_eq_top_of_unbounded {f : ℂ → ℂ} {a b : ℂ}
    (h : UnboundedCountRatio f a b) :
    Filter.limsup
      (fun r : ℝ ↦ (((aPointCount f r a : ℝ) / (aPointCount f r b : ℝ) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
  rw [Filter.limsup_eq, sInf_eq_top]
  intro x hx
  induction x using EReal.rec with
  | bot =>
      change ∀ᶠ _ in atTop, _ at hx
      rw [eventually_atTop] at hx
      obtain ⟨R, hR⟩ := hx
      have h0 : (0 : ℝ) ≤ (aPointCount f R a : ℝ) / (aPointCount f R b : ℝ) := by positivity
      have hle := hR R le_rfl
      have hbot : (⊥ : EReal) < ((0 : ℝ) : EReal) := EReal.bot_lt_coe 0
      have hcoe : ((0 : ℝ) : EReal) ≤
          (((aPointCount f R a : ℝ) / (aPointCount f R b : ℝ) : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr h0
      exact False.elim ((lt_of_lt_of_le hbot (le_trans hcoe hle)).false)
  | coe M_real =>
      change ∀ᶠ _ in atTop, _ at hx
      rw [eventually_atTop] at hx
      obtain ⟨R, hR⟩ := hx
      obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (max 0 M_real)
      obtain ⟨r, hrR, hpos_b, hlt_ab⟩ := h M_nat R
      have hle_r := EReal.coe_le_coe_iff.mp (hR r hrR.le)
      have hb_pos : (0 : ℝ) < (aPointCount f r b : ℝ) := Nat.cast_pos.mpr hpos_b
      have hab_real : (M_nat : ℝ) * (aPointCount f r b : ℝ) < (aPointCount f r a : ℝ) := by
        exact_mod_cast hlt_ab
      have hdiv_gt : (M_nat : ℝ) < (aPointCount f r a : ℝ) / (aPointCount f r b : ℝ) :=
        (lt_div_iff₀ hb_pos).mpr hab_real
      have hM_lt : M_real < (M_nat : ℝ) := lt_of_le_of_lt (le_max_right 0 M_real) hM_nat
      exact False.elim ((lt_irrefl M_real) (lt_of_lt_of_le (lt_trans hM_lt hdiv_gt) hle_r))
  | top => rfl

/-- `EReal` `Filter.limsup = ⊤` formulation of **Erdős Problem 1116**. -/
theorem erdos_1116_limsup_top :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ a b : ℂ, a ≠ b →
        Filter.limsup
          (fun r : ℝ ↦ (((aPointCount f r a : ℝ) / (aPointCount f r b : ℝ) : ℝ) : EReal))
          Filter.atTop = ⊤ := by
  obtain ⟨f, hf, hratio⟩ := erdos_1116
  exact ⟨f, hf, fun a b hab ↦ limsup_ratio_eq_top_of_unbounded (hratio a b hab)⟩

end Erdos1116
