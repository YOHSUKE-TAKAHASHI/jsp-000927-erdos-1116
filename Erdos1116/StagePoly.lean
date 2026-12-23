/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Toppila's Perturbed Roots-of-Unity Stage Polynomials

This module constructs and analyzes the unit-scale polynomial factor used at stage `n` of Toppila's
entire function [To76, Section 7, Proof of Theorem 3]:
for `N = t ^ 3` (`t ≥ 2`) and rotation angle `θ ∈ ℝ`, let
`u_k = exp (i (θ + 2 π k / N))` (`k : Fin N`).
Placing the first `t` roots at radius `1` (`u_k` for `k < t`) and the remaining `N - t` roots at
radius `δ > 1` (`δ * u_k` for `k ≥ t`) defines
`G(w) = ∏ k : Fin N, (1 - w / w_k)`.

When `δ = 1`, `G(w) = 1 - (w exp(-i θ)) ^ N` identically, so `u_k * G'(u_k) = -N` for every `k`.
Choosing the explicit perturbation `δ = 1 + 1 / (200 * (n + 1) * N * 2 ^ N) ∈ (1, 5/4)` yields:
1. `1 / 4 ≤ ‖G(w)‖` for all `‖w‖ ≤ 1 / 2`,
2. `‖u_k * deriv G u_k - (-N)‖ ≤ 1 / (200 * (n + 1))` uniformly for all `k < t`,
3. `((2 * σ) / 5) ^ N ≤ ‖G(w)‖` outside `⋃ k, ball w_k (σ / 2)`.
-/

open Filter Topology Metric Set Complex
open scoped Polynomial

namespace Erdos1116

/-- Finite-product Lipschitz perturbation bound when all factors are bounded by `M ≥ 1`. -/
lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (A B : ι → ℂ) {M ε : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hA : ∀ i ∈ s, ‖A i‖ ≤ M) (hB : ∀ i ∈ s, ‖B i‖ ≤ M)
    (hdiff : ∀ i ∈ s, ‖A i - B i‖ ≤ ε) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ (s.card : ℝ) * M ^ s.card * ε := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hAs : ∀ i ∈ s, ‖A i‖ ≤ M := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
      have hBs : ∀ i ∈ s, ‖B i‖ ≤ M := fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
      have hdiffs : ∀ i ∈ s, ‖A i - B i‖ ≤ ε := fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi)
      have hih := ih hAs hBs hdiffs
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hrew :
          A a * ∏ i ∈ s, A i - B a * ∏ i ∈ s, B i =
            (A a - B a) * (∏ i ∈ s, A i) + B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by ring
      have hprodA : ‖∏ i ∈ s, A i‖ ≤ M ^ s.card := by
        rw [norm_prod]
        calc ∏ i ∈ s, ‖A i‖
            ≤ ∏ _i ∈ s, M := Finset.prod_le_prod (fun i _ ↦ norm_nonneg _) hAs
          _ = M ^ s.card := by simp
      have hM0 : 0 ≤ M := by linarith
      have hpow_le : M ^ s.card ≤ M ^ (s.card + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hM0 _) hM
      rw [hrew]
      calc ‖(A a - B a) * ∏ i ∈ s, A i + B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i)‖
          ≤ ‖(A a - B a) * ∏ i ∈ s, A i‖ + ‖B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i)‖ :=
            norm_add_le _ _
        _ = ‖A a - B a‖ * ‖∏ i ∈ s, A i‖ + ‖B a‖ * ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ := by
            simp
        _ ≤ ε * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card * ε) := by
            have h1 : ‖A a - B a‖ * ‖∏ i ∈ s, A i‖ ≤ ε * M ^ s.card :=
              mul_le_mul (hdiff a (Finset.mem_insert_self a s)) hprodA (norm_nonneg _) hε
            have h2 : ‖B a‖ * ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ M * ((s.card : ℝ) * M ^ s.card * ε) :=
              mul_le_mul (hB a (Finset.mem_insert_self a s)) hih (norm_nonneg _) hM0
            linarith
        _ ≤ ε * M ^ (s.card + 1) + (s.card : ℝ) * M ^ (s.card + 1) * ε := by
            have h1 : ε * M ^ s.card ≤ ε * M ^ (s.card + 1) :=
              mul_le_mul_of_nonneg_left hpow_le hε
            have h2 : M * ((s.card : ℝ) * M ^ s.card * ε) = (s.card : ℝ) * M ^ (s.card + 1) * ε := by
              rw [pow_succ]
              ring
            linarith
        _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * ε := by
            push_cast
            ring

/-- For `0 < φ < 2 * π`, `exp (i φ) ≠ 1`. -/
lemma exp_ofReal_mul_I_ne_one_of_pos_of_lt_two_pi {φ : ℝ} (h0 : 0 < φ) (h2 : φ < 2 * Real.pi) :
    Complex.exp ((φ : ℂ) * Complex.I) ≠ 1 := by
  intro heq
  have hre : Real.cos φ = 1 := by
    have := congrArg Complex.re heq
    simpa [Complex.exp_ofReal_mul_I_re] using this
  have him : Real.sin φ = 0 := by
    have := congrArg Complex.im heq
    simpa [Complex.exp_ofReal_mul_I_im] using this
  rcases lt_trichotomy φ Real.pi with hlt | rfl | hgt
  · have := Real.sin_pos_of_pos_of_lt_pi h0 hlt
    linarith
  · rw [Real.cos_pi] at hre
    norm_num at hre
  · have hsub0 : 0 < φ - Real.pi := by linarith
    have hsubpi : φ - Real.pi < Real.pi := by linarith
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hsub0 hsubpi
    have hsin_eq : Real.sin (φ - Real.pi) = - Real.sin φ := Real.sin_sub_pi φ
    linarith

/-- Rotated `N`-th roots of unity `exp (i (θ + 2 π k / N))`. -/
noncomputable def rotRoot (N : ℕ) (θ : ℝ) (k : Fin N) : ℂ :=
  Complex.exp ((((θ + 2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I)

lemma norm_rotRoot (N : ℕ) (θ : ℝ) (k : Fin N) : ‖rotRoot N θ k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma rotRoot_ne_zero (N : ℕ) (θ : ℝ) (k : Fin N) : rotRoot N θ k ≠ 0 :=
  Complex.exp_ne_zero _

lemma rotRoot_eq_mul_zero (N : ℕ) (θ : ℝ) (k : Fin N) :
    rotRoot N θ k = Complex.exp ((θ : ℂ) * Complex.I) * rotRoot N 0 k := by
  unfold rotRoot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rotRoot_unrot_pow (N : ℕ) (hN : 0 < N) (θ : ℝ) (k : Fin N) :
    (rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I)) ^ N = 1 := by
  rw [rotRoot_eq_mul_zero]
  have hcancel :
      Complex.exp ((θ : ℂ) * Complex.I) * rotRoot N 0 k * Complex.exp (-(θ : ℂ) * Complex.I) =
        rotRoot N 0 k := by
    calc Complex.exp ((θ : ℂ) * Complex.I) * rotRoot N 0 k * Complex.exp (-(θ : ℂ) * Complex.I)
        = (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) * rotRoot N 0 k := by ring
      _ = Complex.exp ((θ : ℂ) * Complex.I + (-(θ : ℂ) * Complex.I)) * rotRoot N 0 k := by
          rw [← Complex.exp_add]
      _ = rotRoot N 0 k := by simp
  rw [hcancel]
  unfold rotRoot
  rw [← Complex.exp_nat_mul]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : (N : ℂ) * ((((0 + 2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (k.1 : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hNne]
    ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

lemma rotRoot_injective (N : ℕ) (hN : 0 < N) (θ : ℝ) :
    Function.Injective (rotRoot N θ) := by
  have haux : ∀ {j k : Fin N}, j.1 < k.1 → rotRoot N θ j ≠ rotRoot N θ k := by
    intro j k hlt hjk
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let φ : ℝ := 2 * Real.pi * ((k.1 : ℝ) - (j.1 : ℝ)) / (N : ℝ)
    have hφ0 : 0 < φ := by
      dsimp [φ]
      apply div_pos _ hNpos
      exact mul_pos (by positivity : 0 < 2 * Real.pi) (sub_pos.mpr (Nat.cast_lt.mpr hlt))
    have hφ2 : φ < 2 * Real.pi := by
      dsimp [φ]
      rw [div_lt_iff₀ hNpos]
      have hkN : (k.1 : ℝ) < N := Nat.cast_lt.mpr k.2
      have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg j.1
      nlinarith [Real.pi_pos]
    have hdiff : Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
      have h1 : rotRoot N θ k / rotRoot N θ j = 1 :=
        (div_eq_one_iff_eq (rotRoot_ne_zero N θ j)).mpr hjk.symm
      unfold rotRoot at h1
      rw [← Complex.exp_sub] at h1
      convert h1 using 2
      dsimp [φ]
      push_cast
      field_simp [hNpos.ne']
      ring
    exact exp_ofReal_mul_I_ne_one_of_pos_of_lt_two_pi hφ0 hφ2 hdiff
  intro j k hjk
  rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
  · exact (haux hlt hjk).elim
  · exact Fin.ext heq
  · exact (haux hgt hjk.symm).elim

/-- Exact factorization identity `∏ k : Fin N, (1 - w / u_k) = 1 - (w exp(-i θ)) ^ N`. -/
lemma prod_one_sub_div_rotRoot (N : ℕ) (hN : 0 < N) (θ : ℝ) (w : ℂ) :
    ∏ k : Fin N, (1 - w / rotRoot N θ k) =
      1 - (w * Complex.exp (-(θ : ℂ) * Complex.I)) ^ N := by
  let y : ℂ := w * Complex.exp (-(θ : ℂ) * Complex.I)
  have hfactor : ∀ k : Fin N, w / rotRoot N θ k = y / rotRoot N 0 k := by
    intro k
    dsimp [y]
    rw [rotRoot_eq_mul_zero]
    have h1 : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      rw [neg_mul, Complex.exp_neg]
    rw [h1]
    field_simp [Complex.exp_ne_zero, rotRoot_ne_zero]
  simp_rw [hfactor]
  let P : ℂ[X] := (∏ k : Fin N, (1 - Polynomial.C (rotRoot N 0 k)⁻¹ * Polynomial.X)) -
    (1 - Polynomial.X ^ N)
  have hdeg1 : (∏ k : Fin N, (1 - Polynomial.C (rotRoot N 0 k)⁻¹ * Polynomial.X)).natDegree ≤ N := by
    calc (∏ k : Fin N, (1 - Polynomial.C (rotRoot N 0 k)⁻¹ * Polynomial.X)).natDegree
        ≤ ∑ k : Fin N, (1 - Polynomial.C (rotRoot N 0 k)⁻¹ * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k : Fin N, 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          refine max_le (by simp) ?_
          calc (Polynomial.C (rotRoot N 0 k)⁻¹ * Polynomial.X).natDegree
              ≤ (Polynomial.C (rotRoot N 0 k)⁻¹).natDegree + (Polynomial.X : ℂ[X]).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by simp
            _ = 1 := by ring
      _ = N := by simp
  have hdeg2 : (1 - (Polynomial.X : ℂ[X]) ^ N).natDegree ≤ N := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hdegP : P.natDegree ≤ N := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg1 hdeg2)
  let S : Finset ℂ := insert 0 (Finset.univ.image (rotRoot N 0))
  have h0not : (0 : ℂ) ∉ Finset.univ.image (rotRoot N 0) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k hk ↦ rotRoot_ne_zero N 0 k hk
  have hcardS : S.card = N + 1 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ (rotRoot_injective N hN 0),
        Finset.card_fin]
  have hevalS : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    dsimp [S] at hx
    rcases Finset.mem_insert.mp hx with rfl | hximg
    · simp [P, Polynomial.eval_prod, zero_pow hN.ne']
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hximg
      simp only [P, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      have hprod0 : ∏ x : Fin N, (1 - (rotRoot N 0 x)⁻¹ * rotRoot N 0 j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [inv_mul_cancel₀ (rotRoot_ne_zero N 0 j), sub_self]
      have hpow1 : rotRoot N 0 j ^ N = 1 := by
        simpa using rotRoot_unrot_pow N hN 0 j
      rw [hprod0, hpow1, sub_self, sub_zero]
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S hevalS (by omega)
  have hevaly : P.eval y = 0 := by simp [hP0]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at hevaly
  have hlhs : (∏ k : Fin N, (1 - y / rotRoot N 0 k)) =
      ∏ k : Fin N, (1 - (rotRoot N 0 k)⁻¹ * y) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  rw [hlhs]
  exact sub_eq_zero.mp hevaly

/-- Derivative of a finite product of normalized linear factors `∏ k, (1 - w / c k)`. -/
lemma hasDerivAt_prod_one_sub_div {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∏ k ∈ s, (1 - z / c k))
      (∑ k ∈ s, (-(c k)⁻¹) * ∏ j ∈ s.erase k, (1 - w / c j)) w := by
  have hlin : ∀ k ∈ s, HasDerivAt (fun z : ℂ ↦ 1 - z / c k) (-(c k)⁻¹) w := by
    intro k _
    have h1 : HasDerivAt (fun z : ℂ ↦ z / c k) ((c k)⁻¹) w := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id w).mul_const (c k)⁻¹
    exact h1.const_sub (1 : ℂ)
  have hprod := HasDerivAt.finsetProd (x := w) (u := s)
    (f := fun k z ↦ 1 - z / c k) (f' := fun k ↦ -(c k)⁻¹) hlin
  have hfun : (∏ i ∈ s, fun z : ℂ ↦ 1 - z / c i) = (fun z : ℂ ↦ ∏ k ∈ s, (1 - z / c k)) := by
    ext z
    simp [Finset.prod_apply]
  have hval : (∑ i ∈ s, (∏ j ∈ s.erase i, (1 - w / c j)) • -(c i)⁻¹) =
      ∑ k ∈ s, (-(c k)⁻¹) * ∏ j ∈ s.erase k, (1 - w / c j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rwa [hfun, hval] at hprod

/-- Evaluation of `c k * deriv (∏ j, (1 - · / c j)) (c k)` at one of the roots `c k ≠ 0`. -/
lemma root_mul_deriv_prod_one_sub_div {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ)
    {k : ι} (hk : k ∈ s) (hck : c k ≠ 0) :
    c k * deriv (fun z : ℂ ↦ ∏ j ∈ s, (1 - z / c j)) (c k) =
      - ∏ j ∈ s.erase k, (1 - c k / c j) := by
  rw [(hasDerivAt_prod_one_sub_div s c (c k)).deriv, Finset.mul_sum]
  rw [Finset.sum_eq_single k]
  · calc c k * (-(c k)⁻¹ * ∏ j ∈ s.erase k, (1 - c k / c j))
        = -(c k * (c k)⁻¹) * ∏ j ∈ s.erase k, (1 - c k / c j) := by ring
      _ = - ∏ j ∈ s.erase k, (1 - c k / c j) := by
          rw [mul_inv_cancel₀ hck, neg_one_mul]
  · intro m _ hmk
    have hk_in : k ∈ s.erase m := Finset.mem_erase.mpr ⟨hmk.symm, hk⟩
    have h0 : ∏ j ∈ s.erase m, (1 - c k / c j) = 0 :=
      Finset.prod_eq_zero hk_in (by rw [div_self hck, sub_self])
    simp [h0]
  · intro hnot
    exact (hnot hk).elim

/-- Unit-scale roots of Toppila's stage polynomial: radius `1` for `k < t`, radius `δ` for `k ≥ t`. -/
noncomputable def unitRoot (N t : ℕ) (θ δ : ℝ) (k : Fin N) : ℂ :=
  if k.1 < t then rotRoot N θ k else (δ : ℂ) * rotRoot N θ k

/-- Unit-scale stage polynomial `G(w) = ∏ k : Fin N, (1 - w / w_k)`. -/
noncomputable def stageUnitPoly (N t : ℕ) (θ δ : ℝ) (w : ℂ) : ℂ :=
  ∏ k : Fin N, (1 - w / unitRoot N t θ δ k)

/-- Explicit perturbation parameter `δ_n = 1 + 1 / (200 * (n + 1) * N * 2 ^ N)`. -/
noncomputable def explicitDelta (n N : ℕ) : ℝ :=
  1 + 1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N)

lemma explicitDelta_bounds (n N : ℕ) (hN : 1 ≤ N) :
    1 < explicitDelta n N ∧ explicitDelta n N < 5 / 4 := by
  unfold explicitDelta
  have hden : 200 ≤ 200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h12 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (N : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
    have h123 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N :=
      one_le_mul_of_one_le_of_one_le h12 h3
    linarith
  have hpos : 0 < 1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N) := by positivity
  have hsmall : 1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) hden
  constructor <;> linarith

lemma unitRoot_norm_bounds (N t : ℕ) (θ : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) (k : Fin N) :
    1 ≤ ‖unitRoot N t θ δ k‖ ∧ ‖unitRoot N t θ δ k‖ ≤ δ := by
  unfold unitRoot
  split_ifs
  · simp [norm_rotRoot, hδ]
  · have h0 : 0 ≤ δ := by linarith
    simp [norm_rotRoot, Complex.norm_real, abs_of_nonneg h0, hδ]

lemma unitRoot_ne_zero (N t : ℕ) (θ : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) (k : Fin N) :
    unitRoot N t θ δ k ≠ 0 := by
  have h1 := (unitRoot_norm_bounds N t θ hδ k).1
  exact norm_pos_iff.mp (by linarith)

lemma unitRoot_injective {N t : ℕ} {θ δ : ℝ} (hN : 0 < N) (hδ : 1 ≤ δ) :
    Function.Injective (unitRoot N t θ δ) := by
  intro j k hjk
  have hdir : ∀ m : Fin N, unitRoot N t θ δ m / (‖unitRoot N t θ δ m‖ : ℂ) = rotRoot N θ m := by
    intro m
    unfold unitRoot
    split_ifs
    · simp [norm_rotRoot]
    · have hδpos : 0 < δ := by linarith
      simp [norm_rotRoot, Complex.norm_real, abs_of_pos hδpos]
      field_simp [Complex.ofReal_ne_zero.mpr hδpos.ne']
  have hrot : rotRoot N θ j = rotRoot N θ k := by
    rw [← hdir j, ← hdir k, hjk]
  exact rotRoot_injective N hN θ hrot

lemma stageUnitPoly_zero (N t : ℕ) (θ δ : ℝ) : stageUnitPoly N t θ δ 0 = 1 := by
  simp [stageUnitPoly]

lemma stageUnitPoly_differentiable (N t : ℕ) (θ δ : ℝ) :
    Differentiable ℂ (stageUnitPoly N t θ δ) :=
  fun w ↦ (hasDerivAt_prod_one_sub_div Finset.univ (unitRoot N t θ δ) w).differentiableAt

lemma stageUnitPoly_apply_unitRoot (N t : ℕ) (θ : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) (k : Fin N) :
    stageUnitPoly N t θ δ (unitRoot N t θ δ k) = 0 := by
  unfold stageUnitPoly
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [div_self (unitRoot_ne_zero N t θ hδ k), sub_self]

lemma stageUnitPoly_deriv_at_unitRoot_ne_zero {N t : ℕ} {θ δ : ℝ}
    (hN : 0 < N) (hδ : 1 ≤ δ) (k : Fin N) :
    deriv (stageUnitPoly N t θ δ) (unitRoot N t θ δ k) ≠ 0 := by
  intro h0
  have hmul : unitRoot N t θ δ k * deriv (stageUnitPoly N t θ δ) (unitRoot N t θ δ k) = 0 := by
    rw [h0, mul_zero]
  have hform :
      unitRoot N t θ δ k * deriv (stageUnitPoly N t θ δ) (unitRoot N t θ δ k) =
        - ∏ j ∈ Finset.univ.erase k, (1 - unitRoot N t θ δ k / unitRoot N t θ δ j) := by
    exact root_mul_deriv_prod_one_sub_div Finset.univ (unitRoot N t θ δ)
      (Finset.mem_univ k) (unitRoot_ne_zero N t θ hδ k)
  rw [hform, neg_eq_zero, Finset.prod_eq_zero_iff] at hmul
  obtain ⟨j, hj, hzero⟩ := hmul
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have heq : unitRoot N t θ δ k = unitRoot N t θ δ j :=
    (div_eq_one_iff_eq (unitRoot_ne_zero N t θ hδ j)).mp (sub_eq_zero.mp hzero).symm
  exact hjk (unitRoot_injective hN hδ heq.symm)

/-- On `‖w‖ ≤ 1/2`, `stageUnitPoly N t θ (explicitDelta n N)` has modulus at least `1/4`. -/
lemma stageUnitPoly_norm_ge_quarter_on_half {n N t : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ ‖stageUnitPoly N t θ (explicitDelta n N) w‖ := by
  let δ := explicitDelta n N
  have hδb := explicitDelta_bounds n N (by omega)
  have hδ1 : 1 ≤ δ := hδb.1.le
  have hdiff_prod :
      ‖stageUnitPoly N t θ δ w - ∏ k : Fin N, (1 - w / rotRoot N θ k)‖ ≤
        (N : ℝ) * (2 : ℝ) ^ N * (δ - 1) := by
    unfold stageUnitPoly
    simpa using norm_prod_sub_prod_le Finset.univ
      (fun k : Fin N ↦ 1 - w / unitRoot N t θ δ k)
      (fun k : Fin N ↦ 1 - w / rotRoot N θ k)
      (M := 2) (ε := δ - 1) (by norm_num) (by linarith)
      (fun k _ ↦ by
        have hnorm := (unitRoot_norm_bounds N t θ hδ1 k).1
        have hdiv : ‖w / unitRoot N t θ δ k‖ ≤ 1 / 2 := by
          rw [norm_div]
          calc ‖w‖ / ‖unitRoot N t θ δ k‖ ≤ (1 / 2) / 1 :=
                div_le_div₀ (by norm_num) hw zero_lt_one hnorm
            _ = 1 / 2 := by ring
        calc ‖1 - w / unitRoot N t θ δ k‖ ≤ ‖(1 : ℂ)‖ + ‖w / unitRoot N t θ δ k‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 2 := by simpa using hdiv
          _ ≤ 2 := by norm_num)
      (fun k _ ↦ by
        calc ‖1 - w / rotRoot N θ k‖ ≤ ‖(1 : ℂ)‖ + ‖w / rotRoot N θ k‖ := norm_sub_le _ _
          _ = 1 + ‖w‖ := by simp [norm_rotRoot]
          _ ≤ 2 := by linarith)
      (fun k _ ↦ by
        unfold unitRoot
        split_ifs
        · simp; linarith
        · have hrew : (1 - w / (↑δ * rotRoot N θ k)) - (1 - w / rotRoot N θ k) =
              (w / rotRoot N θ k) * (1 - (↑δ)⁻¹) := by
            field_simp [rotRoot_ne_zero, Complex.ofReal_ne_zero.mpr (by linarith : δ ≠ 0)]
            ring
          rw [hrew, norm_mul, norm_div, norm_rotRoot, div_one]
          have h1 : 1 - (↑δ : ℂ)⁻¹ = (((δ - 1) / δ : ℝ) : ℂ) := by
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr (by linarith : δ ≠ 0)]
          rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
          have hdiv1 : (δ - 1) / δ ≤ δ - 1 := div_le_self (by linarith) hδ1
          nlinarith [norm_nonneg w])
  have hsmall : (N : ℝ) * (2 : ℝ) ^ N * (δ - 1) ≤ 1 / 200 := by
    dsimp [δ, explicitDelta]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    have hsub : 1 + 1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N) - 1 =
        1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N) := by ring
    rw [hsub]
    have h1 : (N : ℝ) * (2 : ℝ) ^ N * (1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N)) =
        1 / (200 * ((n : ℝ) + 1)) := by
      field_simp [hNne, h2ne]
    rw [h1]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [prod_one_sub_div_rotRoot N (by omega) θ w] at hdiff_prod
  let q : ℂ := (w * Complex.exp (-(θ : ℂ) * Complex.I)) ^ N
  change ‖stageUnitPoly N t θ δ w - (1 - q)‖ ≤ (N : ℝ) * (2 : ℝ) ^ N * (δ - 1) at hdiff_prod
  have hpow : ‖q‖ ≤ 1 / 4 := by
    dsimp [q]
    rw [norm_pow, norm_mul, show -(θ : ℂ) * Complex.I = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖w‖ ^ N ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (norm_nonneg w) hw N
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      _ = 1 / 4 := by norm_num
  have hbase : (3 / 4 : ℝ) ≤ ‖1 - q‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at htri
    linarith
  have htri2 := norm_sub_norm_le (1 - q) ((1 - q) - stageUnitPoly N t θ δ w)
  rw [sub_sub_cancel, norm_sub_rev (1 - q)] at htri2
  dsimp [δ] at htri2 hdiff_prod hsmall
  linarith

/-- At each of the `t` inner roots `u_k` (`k < t`), `u_k * deriv G u_k` is within
`1 / (200 * (n + 1))` of `-N`. -/
lemma stageUnitPoly_inner_deriv_approx {n N t : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {k : Fin N} (hk : k.1 < t) :
    ‖rotRoot N θ k *
        deriv (stageUnitPoly N t θ (explicitDelta n N)) (rotRoot N θ k) - (-(N : ℂ))‖ ≤
      1 / (200 * ((n : ℝ) + 1)) := by
  let δ := explicitDelta n N
  have hδb := explicitDelta_bounds n N hN
  have hδ1 : 1 ≤ δ := hδb.1.le
  have huk_eq : unitRoot N t θ δ k = rotRoot N θ k := if_pos hk
  have hderiv_δ :
      rotRoot N θ k * deriv (stageUnitPoly N t θ δ) (rotRoot N θ k) =
        - ∏ j ∈ Finset.univ.erase k, (1 - rotRoot N θ k / unitRoot N t θ δ j) := by
    have h := root_mul_deriv_prod_one_sub_div Finset.univ (unitRoot N t θ δ)
      (Finset.mem_univ k) (unitRoot_ne_zero N t θ hδ1 k)
    rw [huk_eq] at h
    exact h
  have hderiv_1 :
      - ∏ j ∈ Finset.univ.erase k, (1 - rotRoot N θ k / rotRoot N θ j) = -(N : ℂ) := by
    have hr := root_mul_deriv_prod_one_sub_div Finset.univ (rotRoot N θ)
      (Finset.mem_univ k) (rotRoot_ne_zero N θ k)
    rw [← hr]
    have hfun : (fun z : ℂ ↦ ∏ j ∈ (Finset.univ : Finset (Fin N)), (1 - z / rotRoot N θ j)) =
        (fun z : ℂ ↦ 1 - (z * Complex.exp (-(θ : ℂ) * Complex.I)) ^ N) :=
      funext (prod_one_sub_div_rotRoot N (by omega) θ)
    rw [hfun]
    have hhd : HasDerivAt (fun z : ℂ ↦ 1 - (z * Complex.exp (-(θ : ℂ) * Complex.I)) ^ N)
        (- ((N : ℂ) * (rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I)) ^ (N - 1) *
            Complex.exp (-(θ : ℂ) * Complex.I))) (rotRoot N θ k) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z * Complex.exp (-(θ : ℂ) * Complex.I))
          (Complex.exp (-(θ : ℂ) * Complex.I)) (rotRoot N θ k) := by
        simpa using (hasDerivAt_id (rotRoot N θ k)).mul_const (Complex.exp (-(θ : ℂ) * Complex.I))
      exact (h1.pow N).const_sub (1 : ℂ)
    rw [hhd.deriv]
    have hpow1 := rotRoot_unrot_pow N (by omega) θ k
    have hsplit : (rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I)) ^ (N - 1) *
        (rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I)) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hN, hpow1]
    calc rotRoot N θ k *
          (-((N : ℂ) * (rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I)) ^ (N - 1) *
            Complex.exp (-(θ : ℂ) * Complex.I)))
        = -(N : ℂ) * ((rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I)) ^ (N - 1) *
            (rotRoot N θ k * Complex.exp (-(θ : ℂ) * Complex.I))) := by ring
      _ = -(N : ℂ) := by rw [hsplit, mul_one]
  dsimp [δ] at hderiv_δ ⊢
  rw [hderiv_δ, ← hderiv_1, neg_sub_neg]
  let s := Finset.univ.erase k
  have hcard : s.card ≤ N := le_trans Finset.card_erase_le (by simp)
  have hprod' :
      ‖∏ j ∈ s, (1 - rotRoot N θ k / rotRoot N θ j) -
        ∏ j ∈ s, (1 - rotRoot N θ k / unitRoot N t θ (explicitDelta n N) j)‖ ≤
        (s.card : ℝ) * (2 : ℝ) ^ s.card * (explicitDelta n N - 1) := by
    refine norm_prod_sub_prod_le s
      (fun j : Fin N ↦ 1 - rotRoot N θ k / rotRoot N θ j)
      (fun j : Fin N ↦ 1 - rotRoot N θ k / unitRoot N t θ (explicitDelta n N) j)
      (M := 2) (ε := explicitDelta n N - 1) (by norm_num) (by linarith)
      (fun j _ ↦ by
        calc ‖1 - rotRoot N θ k / rotRoot N θ j‖ ≤ ‖(1 : ℂ)‖ + ‖rotRoot N θ k / rotRoot N θ j‖ :=
              norm_sub_le _ _
          _ = 2 := by simp [norm_rotRoot]; norm_num)
      (fun j _ ↦ by
        have hnorm := (unitRoot_norm_bounds N t θ hδ1 j).1
        have hdiv : ‖rotRoot N θ k / unitRoot N t θ (explicitDelta n N) j‖ ≤ 1 := by
          rw [norm_div, norm_rotRoot]
          exact div_le_one_of_le₀ hnorm (by positivity)
        calc ‖1 - rotRoot N θ k / unitRoot N t θ (explicitDelta n N) j‖
            ≤ ‖(1 : ℂ)‖ + ‖rotRoot N θ k / unitRoot N t θ (explicitDelta n N) j‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith)
      (fun j _ ↦ by
        unfold unitRoot
        split_ifs
        · simp; linarith
        · have hrew : (1 - rotRoot N θ k / rotRoot N θ j) -
              (1 - rotRoot N θ k / (↑(explicitDelta n N) * rotRoot N θ j)) =
              -(rotRoot N θ k / rotRoot N θ j) * (1 - (↑(explicitDelta n N))⁻¹) := by
            field_simp [rotRoot_ne_zero, Complex.ofReal_ne_zero.mpr (by linarith : explicitDelta n N ≠ 0)]
            ring
          rw [hrew, norm_mul, norm_neg, norm_div, norm_rotRoot, norm_rotRoot, div_one, one_mul]
          have h1 : 1 - (↑(explicitDelta n N) : ℂ)⁻¹ =
              (((explicitDelta n N - 1) / explicitDelta n N : ℝ) : ℂ) := by
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr (by linarith : explicitDelta n N ≠ 0)]
          rw [h1, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
          exact div_le_self (by linarith) hδ1)
  have hmono : (s.card : ℝ) * (2 : ℝ) ^ s.card * (explicitDelta n N - 1) ≤
      (N : ℝ) * (2 : ℝ) ^ N * (explicitDelta n N - 1) := by
    have hc : (s.card : ℝ) ≤ N := Nat.cast_le.mpr hcard
    have hp : (2 : ℝ) ^ s.card ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard
    have hcp : (s.card : ℝ) * (2 : ℝ) ^ s.card ≤ (N : ℝ) * (2 : ℝ) ^ N :=
      mul_le_mul hc hp (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hcp (by linarith)
  have hsmall : (N : ℝ) * (2 : ℝ) ^ N * (explicitDelta n N - 1) = 1 / (200 * ((n : ℝ) + 1)) := by
    unfold explicitDelta
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    have hsub : 1 + 1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N) - 1 =
        1 / (200 * ((n : ℝ) + 1) * (N : ℝ) * (2 : ℝ) ^ N) := by ring
    rw [hsub]
    field_simp [hNne, h2ne]
  dsimp [s] at hprod'
  linarith

/-- Global lower bound on `‖stageUnitPoly N t θ δ w‖` outside balls of radius `σ / 2` around all
`N` unit-scale roots (for `1 ≤ δ ≤ 5/4`). -/
lemma stageUnitPoly_norm_lower_outside_balls {N t : ℕ} {θ δ σ : ℝ}
    (hδ1 : 1 ≤ δ) (hδ2 : δ ≤ 5 / 4) (hσ : 0 < σ) {w : ℂ}
    (hw : ∀ k : Fin N, σ / 2 ≤ ‖w - unitRoot N t θ δ k‖) :
    ((2 * σ) / 5) ^ N ≤ ‖stageUnitPoly N t θ δ w‖ := by
  unfold stageUnitPoly
  rw [norm_prod]
  calc ((2 * σ) / 5) ^ N
      = ∏ _k : Fin N, ((2 * σ) / 5) := by rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ∏ k : Fin N, ‖1 - w / unitRoot N t θ δ k‖ := by
        refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun k _ ↦ ?_
        have hrew : 1 - w / unitRoot N t θ δ k =
            (unitRoot N t θ δ k - w) / unitRoot N t θ δ k := by
          field_simp [unitRoot_ne_zero N t θ hδ1 k]
        rw [hrew, norm_div, norm_sub_rev]
        have hden : ‖unitRoot N t θ δ k‖ ≤ 5 / 4 :=
          le_trans (unitRoot_norm_bounds N t θ hδ1 k).2 hδ2
        have hden_pos : 0 < ‖unitRoot N t θ δ k‖ :=
          lt_of_lt_of_le zero_lt_one (unitRoot_norm_bounds N t θ hδ1 k).1
        calc (2 * σ) / 5 = (σ / 2) / (5 / 4) := by ring
          _ ≤ ‖w - unitRoot N t θ δ k‖ / ‖unitRoot N t θ δ k‖ :=
              div_le_div₀ (by positivity) (hw k) hden_pos hden

end Erdos1116
