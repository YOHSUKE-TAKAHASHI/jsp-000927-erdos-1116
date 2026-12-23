/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Erdos1116.StagePoly
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inductive Stage Construction for Toppila's Entire Function

This module formalizes one complete inductive stage `(n, S) ↦ (n + 1, S')` of Toppila's Theorem 3
construction [To76, Section 7], packaging all prefix-polynomial asymptotics, Cauchy tail bounds,
outer modulus lower bounds, and local simple-root derivative/phase estimates into `NextStageSpec`.
-/

open Filter Topology Metric Set Complex

namespace Erdos1116

/-- Asymptotic polynomial behavior of a prefix product `P` of formal degree `D ≥ 2` and leading
coefficient `A ≠ 0`. -/
structure IsAsymptoticPoly (P : ℂ → ℂ) (D : ℕ) (A : ℂ) : Prop where
  diff : Differentiable ℂ P
  hD : 2 ≤ D
  hA : A ≠ 0
  asymp_val : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ →
    ‖P z / (A * z ^ D) - 1‖ ≤ ε
  asymp_deriv : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ →
    ‖(z * deriv P z) / ((D : ℂ) * A * z ^ D) - 1‖ ≤ ε

/-- State carried across stages `n = 0, 1, 2, ...` of the infinite-product construction. -/
structure StageState (n : ℕ) where
  P : ℂ → ℂ
  D : ℕ
  A : ℂ
  r : ℝ
  τ : ℝ
  asymp : IsAsymptoticPoly P D A
  hr : 1 ≤ r
  hτ_pos : 0 < τ
  hτ_le : τ ≤ 1
  houter : ∀ z : ℂ, 2 * r ≤ ‖z‖ → 16 * ((n : ℝ) + 1) ≤ ‖P z‖

/-- Base stage `n = 0`: `P₀(z) = 16 z^2`, `D₀ = 2`, `A₀ = 16`, `r₀ = 1`, `τ₀ = 1`. -/
noncomputable def baseStageState : StageState 0 where
  P := fun z ↦ (16 : ℂ) * z ^ 2
  D := 2
  A := 16
  r := 1
  τ := 1
  asymp := {
    diff := ((differentiable_id (𝕜 := ℂ)).pow 2).const_mul (16 : ℂ)
    hD := le_rfl
    hA := by norm_num
    asymp_val := fun ε hε ↦ ⟨1, zero_lt_one, fun z hz ↦ by
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
      have hne : (16 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
      rw [div_self hne, sub_self, norm_zero]
      exact hε.le⟩
    asymp_deriv := fun ε hε ↦ ⟨1, zero_lt_one, fun z hz ↦ by
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
      have hhd : HasDerivAt (fun w : ℂ ↦ (16 : ℂ) * w ^ 2) ((16 : ℂ) * (2 * z ^ 1)) z := by
        simpa using ((hasDerivAt_id z).pow 2).const_mul (16 : ℂ)
      rw [hhd.deriv]
      have hne : ((2 : ℕ) : ℂ) * 16 * z ^ 2 ≠ 0 := by simp [hz0]
      have h1 : (z * ((16 : ℂ) * (2 * z ^ 1))) / (((2 : ℕ) : ℂ) * 16 * z ^ 2) = 1 := by
        rw [div_eq_one_iff_eq hne]
        push_cast
        ring
      rw [h1, sub_self, norm_zero]
      exact hε.le⟩
  }
  hr := le_rfl
  hτ_pos := zero_lt_one
  hτ_le := le_rfl
  houter := fun z hz ↦ by
    rw [norm_mul, norm_pow]
    have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
    rw [h16]
    norm_num at hz ⊢
    nlinarith

/-- Helper: `‖exp (i φ) - 1‖ ≤ |φ|` for all `φ : ℝ`, proved directly via trig identity. -/
lemma norm_exp_ofReal_mul_I_sub_one_le (φ : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ≤ |φ| := by
  have hsq : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (φ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq φ
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have h1 : φ = 2 * (φ / 2) := by ring
      nth_rw 1 [h1]
      rw [Real.cos_two_mul]
      have h2 := Real.sin_sq_add_cos_sq (φ / 2)
      linarith
    nlinarith
  have hle : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |φ| ^ 2 := by
    rw [hsq, sq_abs]
    have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (φ / 2)), ← sq_abs (φ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have habs := sq_le_sq.mp hle
  rwa [abs_of_nonneg (norm_nonneg _), abs_abs] at habs

/-- Helper: closeness of a product of three factors near `1`. -/
lemma norm_mul_three_sub_one_le {a b c : ℂ} {ε : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1 / 4)
    (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) (hc : ‖c - 1‖ ≤ ε) :
    ‖a * b * c - 1‖ ≤ 5 * ε := by
  have hnb : ‖b‖ ≤ 5 / 4 := by
    have := norm_sub_norm_le b 1
    rw [norm_one] at this
    linarith
  have hnc : ‖c‖ ≤ 5 / 4 := by
    have := norm_sub_norm_le c 1
    rw [norm_one] at this
    linarith
  have hrew : a * b * c - 1 = (a - 1) * b * c + (b - 1) * c + (c - 1) := by ring
  rw [hrew]
  calc ‖(a - 1) * b * c + (b - 1) * c + (c - 1)‖
      ≤ ‖(a - 1) * b * c + (b - 1) * c‖ + ‖c - 1‖ := norm_add_le _ _
    _ ≤ ‖(a - 1) * b * c‖ + ‖(b - 1) * c‖ + ‖c - 1‖ := by
        linarith [norm_add_le ((a - 1) * b * c) ((b - 1) * c)]
    _ = ‖a - 1‖ * ‖b‖ * ‖c‖ + ‖b - 1‖ * ‖c‖ + ‖c - 1‖ := by simp
    _ ≤ ε * (5 / 4) * (5 / 4) + ε * (5 / 4) + ε := by
        have h1 : ‖a - 1‖ * ‖b‖ ≤ ε * (5 / 4) := mul_le_mul ha hnb (norm_nonneg _) hε0
        have h2 : ‖a - 1‖ * ‖b‖ * ‖c‖ ≤ (ε * (5 / 4)) * (5 / 4) :=
          mul_le_mul h1 hnc (norm_nonneg _) (by positivity)
        have h3 : ‖b - 1‖ * ‖c‖ ≤ ε * (5 / 4) := mul_le_mul hb hnc (norm_nonneg _) hε0
        linarith
    _ ≤ 5 * ε := by linarith

/-- Helper: closeness of a product of two factors near `1`. -/
lemma norm_mul_two_sub_one_le {a b : ℂ} {ε : ℝ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1 / 2)
    (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) :
    ‖a * b - 1‖ ≤ 3 * ε := by
  have hnb : ‖b‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le b 1
    rw [norm_one] at this
    linarith
  have hrew : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [hrew]
  calc ‖(a - 1) * b + (b - 1)‖ ≤ ‖(a - 1) * b‖ + ‖b - 1‖ := norm_add_le _ _
    _ = ‖a - 1‖ * ‖b‖ + ‖b - 1‖ := by simp
    _ ≤ ε * (3 / 2) + ε := by
        have h1 : ‖a - 1‖ * ‖b‖ ≤ ε * (3 / 2) := mul_le_mul ha hnb (norm_nonneg _) hε0
        linarith
    _ ≤ 3 * ε := by linarith

/-- Multiplying an `IsAsymptoticPoly P D A` by a scaled `stageUnitPoly N t θ δ (z / r)` yields an
`IsAsymptoticPoly` of degree `D + N` and nonzero leading coefficient. -/
lemma isAsymptoticPoly_mul_stage {P : ℂ → ℂ} {D N t : ℕ} {A : ℂ} {θ δ r : ℝ}
    (hP : IsAsymptoticPoly P D A) (hN : 1 ≤ N) (hδ1 : 1 ≤ δ) (hr : 0 < r) :
    ∃ A' : ℂ, IsAsymptoticPoly (fun z ↦ P z * stageUnitPoly N t θ δ (z / (r : ℂ))) (D + N) A' := by
  let w : Fin N → ℂ := unitRoot N t θ δ
  let G : ℂ → ℂ := stageUnitPoly N t θ δ
  let c : ℂ := ∏ k : Fin N, (- ((r : ℂ) * w k)⁻¹)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hwk_ne : ∀ k : Fin N, (r : ℂ) * w k ≠ 0 :=
    fun k ↦ mul_ne_zero hr_ne (unitRoot_ne_zero N t θ hδ1 k)
  have hc_ne : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ neg_ne_zero.mpr (inv_ne_zero (hwk_ne k))
  refine ⟨A * c, ?_⟩
  have hdiff_Gscale : Differentiable ℂ (fun z : ℂ ↦ G (z / (r : ℂ))) :=
    (stageUnitPoly_differentiable N t θ δ).comp (differentiable_id.div_const (r : ℂ))
  have hG_asymp : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ →
      ‖G (z / (r : ℂ)) / (c * z ^ N) - 1‖ ≤ ε := by
    intro ε hε
    let η : ℝ := min (1 / 2) (ε / ((N : ℝ) * (2 : ℝ) ^ N))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    let R : ℝ := (r * δ + 1) / η + 1
    refine ⟨R, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hquot : G (z / (r : ℂ)) / (c * z ^ N) =
        ∏ k : Fin N, (1 - ((r : ℂ) * w k) / z) := by
      dsimp [G, stageUnitPoly, c, w]
      have hzn : z ^ N = ∏ _k : Fin N, z := by rw [Finset.prod_const, Finset.card_fin]
      rw [hzn, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hwk : unitRoot N t θ δ k ≠ 0 := unitRoot_ne_zero N t θ hδ1 k
      field_simp [hr_ne, hwk, hz_ne]
      ring
    rw [hquot]
    have hsmall_term : ∀ k : Fin N, ‖((r : ℂ) * w k) / z‖ ≤ η := by
      intro k
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      have hwb := (unitRoot_norm_bounds N t θ hδ1 k).2
      have hnum : r * ‖w k‖ ≤ r * δ + 1 := by nlinarith
      have hR : (r * δ + 1) / η ≤ ‖z‖ := by dsimp [R] at hz; linarith
      calc r * ‖w k‖ / ‖z‖ ≤ (r * δ + 1) / ‖z‖ := div_le_div_of_nonneg_right hnum hz_pos.le
        _ ≤ (r * δ + 1) / ((r * δ + 1) / η) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hR
        _ = η := div_div_cancel₀ (by positivity)
    have h1 : (∏ k : Fin N, (1 - ((r : ℂ) * w k) / z)) - 1 =
        (∏ k : Fin N, (1 - ((r : ℂ) * w k) / z)) - ∏ _k : Fin N, (1 : ℂ) := by simp
    rw [h1]
    have hpb := norm_prod_sub_prod_le Finset.univ
      (fun k : Fin N ↦ 1 - ((r : ℂ) * w k) / z)
      (fun _ : Fin N ↦ (1 : ℂ))
      (M := 2) (ε := η) (by norm_num) hη_pos.le
      (fun k _ ↦ by
        calc ‖1 - ((r : ℂ) * w k) / z‖ ≤ ‖(1 : ℂ)‖ + ‖((r : ℂ) * w k) / z‖ := norm_sub_le _ _
          _ ≤ 1 + η := by rw [norm_one]; linarith [hsmall_term k]
          _ ≤ 2 := by linarith [min_le_left (1 / 2) (ε / ((N : ℝ) * (2 : ℝ) ^ N))])
      (fun _ _ ↦ by norm_num)
      (fun k _ ↦ by simpa using hsmall_term k)
    rw [Finset.card_univ, Fintype.card_fin] at hpb
    calc ‖(∏ k : Fin N, (1 - ((r : ℂ) * w k) / z)) - ∏ _k : Fin N, (1 : ℂ)‖
        ≤ (N : ℝ) * (2 : ℝ) ^ N * η := hpb
      _ ≤ (N : ℝ) * (2 : ℝ) ^ N * (ε / ((N : ℝ) * (2 : ℝ) ^ N)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h20 : ((2 : ℝ) ^ N) ≠ 0 := by positivity
          field_simp [hN0, h20]
  refine {
    diff := hP.diff.mul hdiff_Gscale
    hD := by linarith [hP.hD]
    hA := mul_ne_zero hP.hA hc_ne
    asymp_val := ?_
    asymp_deriv := ?_
  }
  · intro ε hε
    let η : ℝ := min (1 / 2) (ε / 3)
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨R₁, _hR₁pos, hR₁⟩ := hP.asymp_val η hη
    obtain ⟨R₂, _hR₂pos, hR₂⟩ := hG_asymp η hη
    refine ⟨max R₁ R₂ + 1, by positivity, fun z hz ↦ ?_⟩
    have hz1 : R₁ ≤ ‖z‖ := le_trans (le_max_left R₁ R₂) (by linarith)
    have hz2 : R₂ ≤ ‖z‖ := le_trans (le_max_right R₁ R₂) (by linarith)
    have hrew : (P z * G (z / (r : ℂ))) / ((A * c) * z ^ (D + N)) =
        (P z / (A * z ^ D)) * (G (z / (r : ℂ)) / (c * z ^ N)) := by
      rw [pow_add]
      ring
    rw [hrew]
    calc ‖(P z / (A * z ^ D)) * (G (z / (r : ℂ)) / (c * z ^ N)) - 1‖
        ≤ 3 * η := norm_mul_two_sub_one_le hη.le (min_le_left _ _) (hR₁ z hz1) (hR₂ z hz2)
      _ ≤ 3 * (ε / 3) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = ε := by ring
  · intro ε hε
    let η : ℝ := min (1 / 4) (ε / 10)
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨R₁, hR₁pos, hR₁⟩ := hP.asymp_val η hη
    obtain ⟨R₂, _hR₂pos, hR₂⟩ := hP.asymp_deriv η hη
    obtain ⟨R₃, _hR₃pos, hR₃⟩ := hG_asymp η hη
    let R₄ : ℝ := 2 * (r * δ + 1) / η + 1
    refine ⟨max (max R₁ R₂) (max R₃ R₄) + 1, by positivity, fun z hz ↦ ?_⟩
    have hz1 : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith)
    have hz2 : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith)
    have hz3 : R₃ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
    have hz4 : R₄ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₁pos hz1
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hsmall : ∀ k : Fin N, ‖((r : ℂ) * w k) / z‖ ≤ η / 2 := by
      intro k
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      have hwb := (unitRoot_norm_bounds N t θ hδ1 k).2
      have hnum : r * ‖w k‖ ≤ r * δ + 1 := by nlinarith
      have hR : 2 * (r * δ + 1) / η ≤ ‖z‖ := by dsimp [R₄] at hz4; linarith
      calc r * ‖w k‖ / ‖z‖ ≤ (r * δ + 1) / ‖z‖ := div_le_div_of_nonneg_right hnum hz_pos.le
        _ ≤ (r * δ + 1) / (2 * (r * δ + 1) / η) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hR
        _ = η / 2 := by
            have hpos : r * δ + 1 ≠ 0 := by positivity
            field_simp [hpos, hη.ne']
    have hfac_ne : ∀ k : Fin N, 1 - (z / (r : ℂ)) / w k ≠ 0 := by
      intro k h0
      have hwk0 : w k ≠ 0 := unitRoot_ne_zero N t θ hδ1 k
      have heq : z = (r : ℂ) * w k := by
        have h1 : (z / (r : ℂ)) / w k = 1 := (sub_eq_zero.mp h0).symm
        have h2 : z / (r : ℂ) = w k := (div_eq_one_iff_eq hwk0).mp h1
        rw [mul_comm]
        exact (div_eq_iff hr_ne).mp h2
      have hnorm1 : ‖((r : ℂ) * w k) / z‖ = 1 := by rw [← heq, div_self hz_ne, norm_one]
      have hle := hsmall k
      have hη_le : η ≤ 1 / 4 := min_le_left _ _
      linarith
    have hG_ne : G (z / (r : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hfac_ne k
    have hhdG : HasDerivAt (fun ζ : ℂ ↦ G (ζ / (r : ℂ)))
        ((deriv G (z / (r : ℂ))) * ((r : ℂ)⁻¹)) z := by
      have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ / (r : ℂ)) ((r : ℂ)⁻¹) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((r : ℂ)⁻¹)
      simpa [Function.comp_def] using
        ((stageUnitPoly_differentiable N t θ δ (z / (r : ℂ))).hasDerivAt).comp z h1
    have hhdProd : HasDerivAt (fun ζ : ℂ ↦ P ζ * G (ζ / (r : ℂ)))
        (deriv P z * G (z / (r : ℂ)) + P z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) z :=
      (hP.diff z).hasDerivAt.mul hhdG
    rw [hhdProd.deriv]
    have hlogG : (z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) / G (z / (r : ℂ)) =
        ∑ k : Fin N, 1 / (1 - ((r : ℂ) * w k) / z) := by
      have hdG := (hasDerivAt_prod_one_sub_div Finset.univ w (z / (r : ℂ))).deriv
      change (z * (deriv (fun u ↦ ∏ k : Fin N, (1 - u / w k)) (z / (r : ℂ)) * (r : ℂ)⁻¹)) /
          G (z / (r : ℂ)) = _
      rw [hdG, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let P_erase : ℂ := ∏ j ∈ Finset.univ.erase k, (1 - (z / (r : ℂ)) / w j)
      have herase : G (z / (r : ℂ)) = (1 - (z / (r : ℂ)) / w k) * P_erase := by
        dsimp [G, stageUnitPoly, P_erase]
        exact (Finset.mul_prod_erase Finset.univ (fun j ↦ 1 - (z / (r : ℂ)) / w j)
          (Finset.mem_univ k)).symm
      have hprod_ne : P_erase ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
      rw [herase]
      have h1_ne : 1 - ((r : ℂ) * w k) / z ≠ 0 := by
        intro h0
        have := norm_sub_norm_le (1 : ℂ) (((r : ℂ) * w k) / z)
        rw [h0, norm_zero, norm_one] at this
        have hle := hsmall k
        have hη_le : η ≤ 1 / 4 := min_le_left _ _
        linarith
      change (z * ((-(w k)⁻¹ * P_erase) * (r : ℂ)⁻¹)) * ((1 - (z / (r : ℂ)) / w k) * P_erase)⁻¹ =
        1 / (1 - ((r : ℂ) * w k) / z)
      have hwk0 : w k ≠ 0 := unitRoot_ne_zero N t θ hδ1 k
      field_simp [hfac_ne k, hprod_ne, hr_ne, hwk0, hz_ne, h1_ne]
      have hsub : z - w k * (r : ℂ) = -(w k * (r : ℂ) - z) := by ring
      rw [hsub, div_neg]
    have hlogG_approx :
        ‖((z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) / ((N : ℂ) * G (z / (r : ℂ)))) - 1‖ ≤ η := by
      have hNne_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNpos_r : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hrew1 : (z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) / ((N : ℂ) * G (z / (r : ℂ))) - 1 =
          ((∑ k : Fin N, (1 / (1 - ((r : ℂ) * w k) / z) - 1)) / (N : ℂ)) := by
        have h2 : (z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) / ((N : ℂ) * G (z / (r : ℂ))) =
            ((z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) / G (z / (r : ℂ))) / (N : ℂ) := by
          rw [div_div, mul_comm (G (z / (r : ℂ))) (N : ℂ)]
        rw [h2, hlogG, Finset.sum_sub_distrib]
        have hsum1 : (∑ _k : Fin N, (1 : ℂ)) = (N : ℂ) := by simp
        rw [hsum1, sub_div, div_self hNne_c]
      rw [hrew1, norm_div, Complex.norm_natCast]
      refine (div_le_iff₀ hNpos_r).mpr ?_
      calc ‖∑ k : Fin N, (1 / (1 - ((r : ℂ) * w k) / z) - 1)‖
          ≤ ∑ k : Fin N, ‖1 / (1 - ((r : ℂ) * w k) / z) - 1‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin N, η := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            let u := ((r : ℂ) * w k) / z
            have hu : ‖u‖ ≤ η / 2 := hsmall k
            have hη_le : η ≤ 1 / 4 := min_le_left _ _
            have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - u‖ := by
              have := norm_sub_norm_le (1 : ℂ) u
              rw [norm_one] at this
              linarith
            have h1_ne : 1 - u ≠ 0 := norm_pos_iff.mp (by linarith)
            have hrew_u : 1 / (1 - u) - 1 = u / (1 - u) := by
              field_simp [h1_ne]
              ring
            rw [hrew_u, norm_div]
            calc ‖u‖ / ‖1 - u‖ ≤ (η / 2) / (1 / 2) :=
                  div_le_div₀ (by positivity) hu (by norm_num) hden_ge
              _ = η := by ring
        _ = η * (N : ℝ) := by simp [mul_comm]
    let E_P := P z / (A * z ^ D)
    let E_dP := (z * deriv P z) / ((D : ℂ) * A * z ^ D)
    let E_G := G (z / (r : ℂ)) / (c * z ^ N)
    let E_dG := (z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹)) / ((N : ℂ) * G (z / (r : ℂ)))
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by linarith [hP.hD])
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hDNpos : (0 : ℝ) < (D : ℝ) + (N : ℝ) := by positivity
    have hdecomp :
        (z * (deriv P z * G (z / (r : ℂ)) + P z * (deriv G (z / (r : ℂ)) * (r : ℂ)⁻¹))) /
          (((D + N : ℕ) : ℂ) * (A * c) * z ^ (D + N)) - 1 =
        (((D : ℝ) / ((D : ℝ) + (N : ℝ)) : ℝ) : ℂ) * (E_dP * E_G - 1) +
        (((N : ℝ) / ((D : ℝ) + (N : ℝ)) : ℝ) : ℂ) * (E_P * E_G * E_dG - 1) := by
      dsimp [E_P, E_dP, E_G, E_dG]
      rw [pow_add]
      have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [hP.hD])
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hDNne : ((D : ℂ) + (N : ℂ)) ≠ 0 := by exact_mod_cast hDNpos.ne'
      have hznD : z ^ D ≠ 0 := pow_ne_zero D hz_ne
      have hznN : z ^ N ≠ 0 := pow_ne_zero N hz_ne
      push_cast
      field_simp [hP.hA, hc_ne, hG_ne, hDne, hNne, hDNne, hznD, hznN]
      ring
    rw [hdecomp]
    have hterm1 : ‖E_dP * E_G - 1‖ ≤ 3 * η :=
      norm_mul_two_sub_one_le hη.le (le_trans (min_le_left _ _) (by norm_num)) (hR₂ z hz2) (hR₃ z hz3)
    have hterm2 : ‖E_P * E_G * E_dG - 1‖ ≤ 5 * η :=
      norm_mul_three_sub_one_le hη.le (min_le_left _ _) (hR₁ z hz1) (hR₃ z hz3) hlogG_approx
    let α₁ : ℂ := (((D : ℝ) / ((D : ℝ) + (N : ℝ)) : ℝ) : ℂ)
    let α₂ : ℂ := (((N : ℝ) / ((D : ℝ) + (N : ℝ)) : ℝ) : ℂ)
    change ‖α₁ * (E_dP * E_G - 1) + α₂ * (E_P * E_G * E_dG - 1)‖ ≤ ε
    have hw1 : ‖α₁‖ = (D : ℝ) / ((D : ℝ) + (N : ℝ)) := by
      dsimp [α₁]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hDpos hDNpos)]
    have hw2 : ‖α₂‖ = (N : ℝ) / ((D : ℝ) + (N : ℝ)) := by
      dsimp [α₂]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hNpos hDNpos)]
    calc ‖α₁ * (E_dP * E_G - 1) + α₂ * (E_P * E_G * E_dG - 1)‖
        ≤ ‖α₁ * (E_dP * E_G - 1)‖ + ‖α₂ * (E_P * E_G * E_dG - 1)‖ := norm_add_le _ _
      _ = ((D : ℝ) / ((D : ℝ) + (N : ℝ))) * ‖E_dP * E_G - 1‖ +
          ((N : ℝ) / ((D : ℝ) + (N : ℝ))) * ‖E_P * E_G * E_dG - 1‖ := by
          rw [norm_mul, norm_mul, hw1, hw2]
      _ ≤ ((D : ℝ) / ((D : ℝ) + (N : ℝ))) * (5 * η) +
          ((N : ℝ) / ((D : ℝ) + (N : ℝ))) * (5 * η) := by
          have h35 : ‖E_dP * E_G - 1‖ ≤ 5 * η := le_trans hterm1 (by linarith)
          gcongr
      _ = 5 * η := by
          have : (D : ℝ) / ((D : ℝ) + (N : ℝ)) + (N : ℝ) / ((D : ℝ) + (N : ℝ)) = 1 := by
            field_simp [hDNpos.ne']
          linear_combination (5 * η) * this
      _ ≤ 5 * (ε / 10) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ ε := by linarith

/-- Top-level stage parameters `t_n`, `N_n = t_n^3`, `θ_n`, and `δ_n` so type unification stays
compact without unfolding cubic degree arithmetic. -/
def stageT (n D : ℕ) : ℕ := 50 * (n + 2) * D

def stageN (n D : ℕ) : ℕ := (stageT n D) ^ 3

noncomputable def stageTheta (ψ : ℝ) (A : ℂ) (D : ℕ) : ℝ :=
  (ψ - Complex.arg (-A)) / (D : ℝ)

noncomputable def stageDelta (n D : ℕ) : ℝ :=
  explicitDelta n (stageN n D)

lemma stageT_ge_200 (n : ℕ) {D : ℕ} (hD : 2 ≤ D) : 200 ≤ stageT n D := by
  unfold stageT
  nlinarith

lemma stageN_ge_8 (n : ℕ) {D : ℕ} (hD : 2 ≤ D) : 8 ≤ stageN n D := by
  unfold stageN
  have ht := stageT_ge_200 n hD
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ (stageT n D) ^ 3 := Nat.pow_le_pow_left (by omega) 3

/-- Output of one inductive stage `(n, S, ψ) ↦ next : StageState (n + 1)` together with all
quantitative geometric and analytic witnesses needed for root counting at stage `n + 1`. -/
structure NextStageSpec (n : ℕ) (S : StageState n) (ψ : ℝ) where
  next : StageState (n + 1)
  t : ℕ
  N : ℕ
  θ : ℝ
  δ : ℝ
  σ : ℝ
  ht_eq : t = 50 * (n + 2) * S.D
  hN_eq : N = t ^ 3
  hδ_bounds : 1 < δ ∧ δ < 5 / 4
  hσ_pos : 0 < σ
  hσ_lt_gap : σ < (δ - 1) / 4
  hσ_lt_quarter : σ < 1 / 4
  hr_step : 4 * S.r < next.r
  hτ_step : next.τ ≤ S.τ / 2
  hD_step : next.D = S.D + N
  hcauchy : ∀ z ∈ closedBall (0 : ℂ) (2 * S.r),
    ‖next.P z - S.P z‖ ≤ S.τ / 2 ∧ ‖deriv next.P z - deriv S.P z‖ ≤ S.τ / 2
  hfactor : ∃ G : ℂ → ℂ, ∀ z : ℂ, next.P z = S.P z * G z
  hroots : ∀ k : Fin N, next.P ((next.r : ℂ) * unitRoot N t θ δ k) = 0
  hdisjoint : ∀ j k : Fin N, j ≠ k →
    Disjoint (closedBall ((next.r : ℂ) * unitRoot N t θ δ j) (σ * next.r))
             (closedBall ((next.r : ℂ) * unitRoot N t θ δ k) (σ * next.r))
  hannulus_large : ∀ z : ℂ, 2 * S.r ≤ ‖z‖ → ‖z‖ ≤ 2 * next.r →
    (∀ k : Fin N, z ∉ ball ((next.r : ℂ) * unitRoot N t θ δ k) (σ * next.r / 2)) →
    4 * ((n : ℝ) + 1) ≤ ‖next.P z‖
  hlocal_deriv : ∀ k : Fin N,
    let z_k := (next.r : ℂ) * unitRoot N t θ δ k
    let ε_n := 1 / (10 * ((n : ℝ) + 1))
    deriv next.P z_k ≠ 0 ∧
    next.τ ≤ (ε_n / 8) * ‖deriv next.P z_k‖ ∧
    4 * ((n : ℝ) + 2) ≤ (1 / 4) * ‖deriv next.P z_k‖ * (σ * next.r) ∧
    (∀ z ∈ closedBall z_k (σ * next.r),
      ‖deriv next.P z - deriv next.P z_k‖ ≤ (ε_n / 4) * ‖deriv next.P z_k‖)
  hinner_phase :
    let M_scale : ℝ := ‖S.A‖ * (N : ℝ) * (next.r) ^ (S.D - 1)
    ((n : ℝ) + 1) ≤ M_scale ∧
    ∀ k : Fin N, k.1 < t →
      let u_k := rotRoot N θ k
      let z_k := (next.r : ℂ) * u_k
      ‖(u_k * deriv next.P z_k) / ((M_scale : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) - 1‖ ≤
        1 / (20 * ((n : ℝ) + 1))

/-- Unit-scale selection of `σ > 0` isolating all `N` distinct roots `w_k` of `stageUnitPoly` with
small variation of `deriv G` and `u ^ D`. -/
lemma exists_unit_scale_sigma (n D : ℕ) (hD : 2 ≤ D) {t N : ℕ} {θ δ : ℝ}
    (_ht : 2 ≤ t) (hN : 8 ≤ N) (hδb : 1 < δ ∧ δ < 5 / 4) :
    ∃ σ : ℝ,
      0 < σ ∧
      σ < (δ - 1) / 4 ∧
      σ < 1 / (1600 * ((n : ℝ) + 1) * (D : ℝ)) ∧
      (∀ j k : Fin N, j ≠ k → 4 * σ < ‖unitRoot N t θ δ j - unitRoot N t θ δ k‖) ∧
      (∀ k : Fin N, ∀ u ∈ closedBall (unitRoot N t θ δ k) σ,
        ‖deriv (stageUnitPoly N t θ δ) u - deriv (stageUnitPoly N t θ δ) (unitRoot N t θ δ k)‖ ≤
          ‖deriv (stageUnitPoly N t θ δ) (unitRoot N t θ δ k)‖ / (400 * ((n : ℝ) + 1))) ∧
      (∀ k : Fin N, ∀ u ∈ closedBall (unitRoot N t θ δ k) σ,
        ‖u ^ D / (unitRoot N t θ δ k) ^ D - 1‖ ≤ 1 / (400 * ((n : ℝ) + 1))) := by
  let w := unitRoot N t θ δ
  let G := stageUnitPoly N t θ δ
  have hδ1 : 1 ≤ δ := hδb.1.le
  have hG'_cont : Continuous (deriv G) :=
    ((stageUnitPoly_differentiable N t θ δ).contDiff (n := 2)).continuous_deriv (by norm_num)
  have hper_k : ∀ k : Fin N, ∃ ρ > (0 : ℝ),
      (∀ j : Fin N, j ≠ k → 4 * ρ < ‖w j - w k‖) ∧
      (∀ u ∈ closedBall (w k) ρ,
        ‖deriv G u - deriv G (w k)‖ ≤ ‖deriv G (w k)‖ / (400 * ((n : ℝ) + 1))) ∧
      (∀ u ∈ closedBall (w k) ρ,
        ‖u ^ D / (w k) ^ D - 1‖ ≤ 1 / (400 * ((n : ℝ) + 1))) := by
    intro k
    let pairs := (Finset.univ : Finset (Fin N)).erase k
    have hpairs_pos : ∃ ρ₁ > (0 : ℝ), ∀ j : Fin N, j ≠ k → 4 * ρ₁ < ‖w j - w k‖ := by
      have hne_all : ∀ j ∈ pairs, 0 < ‖w j - w k‖ := fun j hj ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hj).1
          (unitRoot_injective (by omega) hδ1 heq)))
      have hnonempty : pairs.Nonempty := by
        have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by simp; omega
        obtain ⟨j, hj, hjk⟩ := Finset.exists_mem_ne hcard k
        exact ⟨j, Finset.mem_erase.mpr ⟨hjk, hj⟩⟩
      obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image pairs (fun j ↦ ‖w j - w k‖) hnonempty
      refine ⟨‖w j₀ - w k‖ / 5, by linarith [hne_all j₀ hj₀], fun j hjk ↦ ?_⟩
      have hjm : j ∈ pairs := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      have hle := hmin j hjm
      have hp := hne_all j₀ hj₀
      linarith
    obtain ⟨ρ₁, hρ₁, hgap⟩ := hpairs_pos
    have hd_ne : deriv G (w k) ≠ 0 :=
      stageUnitPoly_deriv_at_unitRoot_ne_zero (by omega) hδ1 k
    have hεG : 0 < ‖deriv G (w k)‖ / (400 * ((n : ℝ) + 1)) :=
      div_pos (norm_pos_iff.mpr hd_ne) (by positivity)
    obtain ⟨ρ₂, hρ₂, hcG⟩ := Metric.continuousAt_iff.mp (hG'_cont.continuousAt (x := w k)) _ hεG
    have hpow_cont : Continuous (fun u : ℂ ↦ u ^ D / (w k) ^ D) :=
      (continuous_pow D).div_const _
    have hpow_at : (w k) ^ D / (w k) ^ D = 1 :=
      div_self (pow_ne_zero D (unitRoot_ne_zero N t θ hδ1 k))
    have hεP : (0 : ℝ) < 1 / (400 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨ρ₃, hρ₃, hcP⟩ := Metric.continuousAt_iff.mp (hpow_cont.continuousAt (x := w k)) _ hεP
    let ρ : ℝ := min ρ₁ (min (ρ₂ / 2) (ρ₃ / 2))
    have hρ_pos : 0 < ρ := lt_min hρ₁ (lt_min (by positivity) (by positivity))
    refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
    · intro j hjk
      calc 4 * ρ ≤ 4 * ρ₁ := by linarith [min_le_left ρ₁ (min (ρ₂ / 2) (ρ₃ / 2))]
        _ < ‖w j - w k‖ := hgap j hjk
    · intro u hu
      have hdist : dist u (w k) < ρ₂ := by
        rw [mem_closedBall] at hu
        have : ρ ≤ ρ₂ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have h1 := (hcG hdist).le
      rwa [dist_eq_norm] at h1
    · intro u hu
      have hdist : dist u (w k) < ρ₃ := by
        rw [mem_closedBall] at hu
        have : ρ ≤ ρ₃ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      have h1 := (hcP hdist).le
      rwa [hpow_at, dist_eq_norm] at h1
  choose ρ_fn hρ_pos hρ_gap hρ_G hρ_P using hper_k
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ ρ_fn huniv_ne
  let cap : ℝ := min ((δ - 1) / 8) (1 / (3200 * ((n : ℝ) + 1) * (D : ℝ)))
  have hcap_pos : 0 < cap := by
    dsimp [cap]
    have h1 : 0 < (δ - 1) / 8 := by linarith [hδb.1]
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    exact lt_min h1 (by positivity)
  let σ : ℝ := min cap (ρ_fn k₀)
  have hσ_pos : 0 < σ := lt_min hcap_pos (hρ_pos k₀)
  have hσ_le_all : ∀ k : Fin N, σ ≤ ρ_fn k := fun k ↦
    le_trans (min_le_right _ _) (hk₀_min k (Finset.mem_univ k))
  refine ⟨σ, hσ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : σ ≤ (δ - 1) / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [hδb.1]
  · have h1 : σ ≤ 1 / (3200 * ((n : ℝ) + 1) * (D : ℝ)) :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hlt : 1 / (3200 * ((n : ℝ) + 1) * (D : ℝ)) < 1 / (1600 * ((n : ℝ) + 1) * (D : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  · intro j k hjk
    calc 4 * σ ≤ 4 * ρ_fn k := by linarith [hσ_le_all k]
      _ < ‖w j - w k‖ := hρ_gap k j hjk
  · intro k u hu
    exact hρ_G k u (closedBall_subset_closedBall (hσ_le_all k) hu)
  · intro k u hu
    exact hρ_P k u (closedBall_subset_closedBall (hσ_le_all k) hu)

/-- Local derivative non-vanishing, lower bounds, and Lipschitz oscillation on
`closedBall ((r' : ℂ) * wk) (σ * r')` around any simple unit-scale root `G wk = 0` (`1 ≤ ‖wk‖`).
Abstracted over `(G, P', wk)` so typechecking never unfolds `stageUnitPoly`. -/
lemma stage_local_deriv_at_root (n : ℕ) (S : StageState n)
    (G P' : ℂ → ℂ) (wk : ℂ) {σ r' τ' m_dG R_val R_der : ℝ}
    (hP'_def : ∀ z : ℂ, P' z = S.P z * G (z / (r' : ℂ)))
    (hG_diff : Differentiable ℂ G)
    (hGw : G wk = 0)
    (hdGw_ne : deriv G wk ≠ 0)
    (hwk_norm : 1 ≤ ‖wk‖)
    (hσ_pos : 0 < σ) (hσ_q : σ < 1 / 4)
    (hσ_D : σ < 1 / (1600 * ((n : ℝ) + 1) * (S.D : ℝ)))
    (hσ_dG : ∀ u ∈ closedBall wk σ,
      ‖deriv G u - deriv G wk‖ ≤ ‖deriv G wk‖ / (400 * ((n : ℝ) + 1)))
    (hσ_pow : ∀ u ∈ closedBall wk σ,
      ‖u ^ S.D / wk ^ S.D - 1‖ ≤ 1 / (400 * ((n : ℝ) + 1)))
    (hm_dG_pos : 0 < m_dG)
    (hm_dG_le : m_dG ≤ ‖deriv G wk‖)
    (hR_val : ∀ z : ℂ, R_val ≤ ‖z‖ →
      ‖S.P z / (S.A * z ^ S.D) - 1‖ ≤ 1 / (1600 * ((n : ℝ) + 1)))
    (hR_der : ∀ z : ℂ, R_der ≤ ‖z‖ →
      ‖(z * deriv S.P z) / ((S.D : ℂ) * S.A * z ^ S.D) - 1‖ ≤ 1 / 2)
    (hr'_ge1 : 1 ≤ r')
    (hr'_R2 : max R_val R_der ≤ r' / 2)
    (hr'_R5 : (128 * ((n : ℝ) + 2)) / (‖S.A‖ * m_dG * σ) ≤ r')
    (hτ'_bound : τ' ≤ ((1 / (10 * ((n : ℝ) + 1))) / 8) * ((1 / 2 : ℝ) * ‖S.A‖ * m_dG)) :
    deriv P' ((r' : ℂ) * wk) ≠ 0 ∧
    τ' ≤ ((1 / (10 * ((n : ℝ) + 1))) / 8) * ‖deriv P' ((r' : ℂ) * wk)‖ ∧
    4 * ((n : ℝ) + 2) ≤ (1 / 4) * ‖deriv P' ((r' : ℂ) * wk)‖ * (σ * r') ∧
    (∀ z ∈ closedBall ((r' : ℂ) * wk) (σ * r'),
      ‖deriv P' z - deriv P' ((r' : ℂ) * wk)‖ ≤
        ((1 / (10 * ((n : ℝ) + 1))) / 4) * ‖deriv P' ((r' : ℂ) * wk)‖) := by
  have hD2 : 2 ≤ S.D := S.asymp.hD
  have hA_pos : 0 < ‖S.A‖ := norm_pos_iff.mpr S.asymp.hA
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one hr'_ge1
  have hr'_ne : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'_pos.ne'
  have hwk_ne : wk ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hwk_norm)
  have hP'_eq : P' = fun z ↦ S.P z * G (z / (r' : ℂ)) := funext hP'_def
  have hP'_deriv : ∀ z : ℂ,
      deriv P' z = deriv S.P z * G (z / (r' : ℂ)) + S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) := by
    intro z
    rw [hP'_eq]
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ / (r' : ℂ)) ((r' : ℂ)⁻¹) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((r' : ℂ)⁻¹)
    have h2 : HasDerivAt (fun ζ : ℂ ↦ G (ζ / (r' : ℂ))) (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) z := by
      simpa [Function.comp_def] using (hG_diff (z / (r' : ℂ))).hasDerivAt.comp z h1
    exact ((S.asymp.diff z).hasDerivAt.mul h2).deriv
  let z_k : ℂ := (r' : ℂ) * wk
  let Base : ℂ := S.A * (r' : ℂ) ^ (S.D - 1) * wk ^ S.D * deriv G wk
  have hBase_norm : ‖Base‖ = ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D * ‖deriv G wk‖ := by
    dsimp [Base]
    simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
  have hBase_pos : 0 < ‖Base‖ := by
    rw [hBase_norm]
    have h1 : 0 < ‖wk‖ := lt_of_lt_of_le zero_lt_one hwk_norm
    have h2 : 0 < ‖deriv G wk‖ := norm_pos_iff.mpr hdGw_ne
    positivity
  have hBase_ne : Base ≠ 0 := norm_pos_iff.mp hBase_pos
  have hzk_div : z_k / (r' : ℂ) = wk := mul_div_cancel_left₀ wk hr'_ne
  have hzk_norm : r' / 2 ≤ ‖z_k‖ := by
    dsimp [z_k]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
    have : r' * 1 ≤ r' * ‖wk‖ := mul_le_mul_of_nonneg_left hwk_norm hr'_pos.le
    linarith only [this, hr'_pos]
  have hzk_Rval : R_val ≤ ‖z_k‖ :=
    le_trans (le_max_left _ _) (le_trans hr'_R2 hzk_norm)
  have hderiv_zk : deriv P' z_k = S.P z_k * (deriv G wk * (r' : ℂ)⁻¹) := by
    rw [hP'_deriv z_k, hzk_div, hGw, mul_zero, zero_add]
  have hratio_zk : deriv P' z_k / Base = S.P z_k / (S.A * z_k ^ S.D) := by
    rw [hderiv_zk]
    dsimp [Base, z_k]
    rw [mul_pow]
    have hrpow : (r' : ℂ) ^ S.D = (r' : ℂ) ^ (S.D - 1) * (r' : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hrpow]
    field_simp [S.asymp.hA, hr'_ne, hwk_ne, hdGw_ne]
  have hzk_approx : ‖deriv P' z_k / Base - 1‖ ≤ 1 / (1600 * ((n : ℝ) + 1)) := by
    rw [hratio_zk]
    exact hR_val z_k hzk_Rval
  have hη_small : 1 / (1600 * ((n : ℝ) + 1)) ≤ (1 / 1600 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hderiv_zk_ge : (9 / 10 : ℝ) * ‖Base‖ ≤ ‖deriv P' z_k‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - deriv P' z_k / Base)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    have hq : (9 / 10 : ℝ) ≤ ‖deriv P' z_k / Base‖ := by linarith only [htri, hzk_approx, hη_small]
    rw [norm_div] at hq
    exact (le_div_iff₀ hBase_pos).mp hq
  have hBase_ge_simple : ‖S.A‖ * m_dG ≤ ‖Base‖ := by
    rw [hBase_norm]
    have h1 : (1 : ℝ) ≤ r' ^ (S.D - 1) := one_le_pow₀ hr'_ge1
    have h2 : (1 : ℝ) ≤ ‖wk‖ ^ S.D := one_le_pow₀ hwk_norm
    have h3 : 1 ≤ r' ^ (S.D - 1) * ‖wk‖ ^ S.D := one_le_mul_of_one_le_of_one_le h1 h2
    calc ‖S.A‖ * m_dG = ‖S.A‖ * 1 * m_dG := by ring
      _ ≤ ‖S.A‖ * (r' ^ (S.D - 1) * ‖wk‖ ^ S.D) * ‖deriv G wk‖ := by
          have ha : ‖S.A‖ * 1 ≤ ‖S.A‖ * (r' ^ (S.D - 1) * ‖wk‖ ^ S.D) :=
            mul_le_mul_of_nonneg_left h3 hA_pos.le
          have hb := mul_le_mul ha hm_dG_le (by positivity) (by positivity)
          simpa [mul_assoc] using hb
      _ = ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D * ‖deriv G wk‖ := by ring
  have hL_ge_half : (1 / 2 : ℝ) * ‖S.A‖ * m_dG ≤ ‖deriv P' z_k‖ := by
    have hp : 0 ≤ ‖S.A‖ * m_dG := mul_nonneg hA_pos.le hm_dG_pos.le
    linarith only [hderiv_zk_ge, hBase_ge_simple, hp]
  have hdP_pos : 0 < ‖deriv P' z_k‖ :=
    lt_of_lt_of_le (by positivity) hL_ge_half
  refine ⟨norm_pos_iff.mp hdP_pos, ?_, ?_, ?_⟩
  · calc τ' ≤ ((1 / (10 * ((n : ℝ) + 1))) / 8) * ((1 / 2 : ℝ) * ‖S.A‖ * m_dG) := hτ'_bound
      _ ≤ ((1 / (10 * ((n : ℝ) + 1))) / 8) * ‖deriv P' z_k‖ :=
          mul_le_mul_of_nonneg_left hL_ge_half (by positivity)
  · have h1 : 128 * ((n : ℝ) + 2) ≤ r' * (‖S.A‖ * m_dG * σ) :=
      (div_le_iff₀ (by positivity)).mp hr'_R5
    have h2 : ((1 / 2 : ℝ) * ‖S.A‖ * m_dG) * (σ * r') ≤ ‖deriv P' z_k‖ * (σ * r') :=
      mul_le_mul_of_nonneg_right hL_ge_half (mul_nonneg hσ_pos.le hr'_pos.le)
    have h1' : 128 * ((n : ℝ) + 2) ≤ 2 * (((1 / 2 : ℝ) * ‖S.A‖ * m_dG) * (σ * r')) := by
      have heq : r' * (‖S.A‖ * m_dG * σ) = 2 * (((1 / 2 : ℝ) * ‖S.A‖ * m_dG) * (σ * r')) := by ring
      rwa [heq] at h1
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    linarith only [h1', h2, hn_pos]
  · intro z hz
    let u : ℂ := z / (r' : ℂ)
    have hz_eq : z = (r' : ℂ) * u := by dsimp [u]; rw [mul_comm, div_mul_cancel₀ _ hr'_ne]
    have hu_ball : u ∈ closedBall wk σ := by
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hz
      have hrew : u - wk = (z - z_k) / (r' : ℂ) := by
        dsimp [u, z_k]; field_simp [hr'_ne]
      rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
      exact (div_le_iff₀ hr'_pos).mpr hz
    have hu_norm_ge : (3 / 4 : ℝ) ≤ ‖u‖ := by
      have htri := norm_sub_norm_le wk (wk - u)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      have hub : ‖u - wk‖ ≤ σ := mem_closedBall_iff_norm.mp hu_ball
      linarith only [htri, hub, hwk_norm, hσ_q]
    have hz_norm_eq : ‖z‖ = r' * ‖u‖ := by
      rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
    have hz_norm_ge : (3 / 4 : ℝ) * r' ≤ ‖z‖ := by
      rw [hz_norm_eq]
      have := mul_le_mul_of_nonneg_left hu_norm_ge hr'_pos.le
      linarith only [this]
    have hz_half : r' / 2 ≤ ‖z‖ := by linarith only [hz_norm_ge, hr'_pos]
    have hz_Rval : R_val ≤ ‖z‖ := le_trans (le_max_left _ _) (le_trans hr'_R2 hz_half)
    have hz_Rder : R_der ≤ ‖z‖ := le_trans (le_max_right _ _) (le_trans hr'_R2 hz_half)
    have hGu_le : ‖G u‖ ≤ 2 * ‖deriv G wk‖ * σ := by
      have hdG_on : ∀ v ∈ closedBall wk σ, ‖deriv G v‖ ≤ 2 * ‖deriv G wk‖ := by
        intro v hv
        have hd := hσ_dG v hv
        have htri := norm_sub_norm_le (deriv G v) (deriv G wk)
        have h400 : ‖deriv G wk‖ / (400 * ((n : ℝ) + 1)) ≤ ‖deriv G wk‖ :=
          div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith only [hd, htri, h400]
      have hmvt := (convex_closedBall wk σ).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hG_diff x) hdG_on (mem_closedBall_self hσ_pos.le) hu_ball
      rw [hGw, sub_zero] at hmvt
      calc ‖G u‖ ≤ 2 * ‖deriv G wk‖ * ‖u - wk‖ := hmvt
        _ ≤ 2 * ‖deriv G wk‖ * σ :=
            mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hu_ball) (by positivity)
    have hu_pow_le : ‖u‖ ^ S.D ≤ 2 * ‖wk‖ ^ S.D := by
      have hp := hσ_pow u hu_ball
      have htri := norm_sub_norm_le (u ^ S.D / wk ^ S.D) 1
      rw [norm_one] at htri
      have h400 : 1 / (400 * ((n : ℝ) + 1)) ≤ (1 : ℝ) :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hq : ‖u ^ S.D / wk ^ S.D‖ ≤ 2 := by linarith only [hp, htri, h400]
      rw [norm_div, norm_pow, norm_pow] at hq
      have hwpos : 0 < ‖wk‖ ^ S.D := pow_pos (lt_of_lt_of_le zero_lt_one hwk_norm) S.D
      exact (div_le_iff₀ hwpos).mp hq
    have hDpos : (0 : ℝ) < S.D := Nat.cast_pos.mpr (by omega)
    have hdSP_le : ‖deriv S.P z‖ ≤ 4 * (S.D : ℝ) * ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D := by
      have hd := hR_der z hz_Rder
      have htri := norm_sub_norm_le ((z * deriv S.P z) / ((S.D : ℂ) * S.A * z ^ S.D)) 1
      rw [norm_one] at htri
      have hq : ‖(z * deriv S.P z) / ((S.D : ℂ) * S.A * z ^ S.D)‖ ≤ 3 / 2 := by
        linarith only [hd, htri]
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow] at hq
      have hden_pos : 0 < (S.D : ℝ) * ‖S.A‖ * ‖z‖ ^ S.D :=
        mul_pos (mul_pos hDpos hA_pos) (pow_pos (lt_of_lt_of_le (by positivity) hz_half) S.D)
      have h1 : ‖z‖ * ‖deriv S.P z‖ ≤ (3 / 2 : ℝ) * ((S.D : ℝ) * ‖S.A‖ * ‖z‖ ^ S.D) :=
        (div_le_iff₀ hden_pos).mp hq
      have hzpow : ‖z‖ ^ S.D = r' * ‖u‖ ^ S.D * r' ^ (S.D - 1) := by
        rw [hz_norm_eq, mul_pow]
        have hrp : r' ^ S.D = r' ^ (S.D - 1) * r' := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hrp]
        ring
      rw [hzpow] at h1
      have h2 : r' * ((3 / 4 : ℝ) * ‖deriv S.P z‖) ≤
          r' * (3 * (S.D : ℝ) * ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D) := by
        calc r' * ((3 / 4 : ℝ) * ‖deriv S.P z‖)
            = ((3 / 4 : ℝ) * r') * ‖deriv S.P z‖ := by ring
          _ ≤ ‖z‖ * ‖deriv S.P z‖ := mul_le_mul_of_nonneg_right hz_norm_ge (norm_nonneg _)
          _ ≤ (3 / 2 : ℝ) * ((S.D : ℝ) * ‖S.A‖ * (r' * ‖u‖ ^ S.D * r' ^ (S.D - 1))) := h1
          _ ≤ (3 / 2 : ℝ) * ((S.D : ℝ) * ‖S.A‖ * (r' * (2 * ‖wk‖ ^ S.D) * r' ^ (S.D - 1))) := by
              gcongr
          _ = r' * (3 * (S.D : ℝ) * ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D) := by ring
      have h34 : (3 / 4 : ℝ) * ‖deriv S.P z‖ ≤
          3 * (S.D : ℝ) * ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D :=
        le_of_mul_le_mul_left h2 hr'_pos
      linarith only [h34]
    have hterm1 : ‖deriv S.P z * G u‖ ≤ (1 / (200 * ((n : ℝ) + 1))) * ‖Base‖ := by
      rw [norm_mul, hBase_norm]
      calc ‖deriv S.P z‖ * ‖G u‖
          ≤ (4 * (S.D : ℝ) * ‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D) * (2 * ‖deriv G wk‖ * σ) :=
            mul_le_mul hdSP_le hGu_le (norm_nonneg _) (by positivity)
        _ = (8 * (S.D : ℝ) * σ) * (‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D * ‖deriv G wk‖) := by ring
        _ ≤ (1 / (200 * ((n : ℝ) + 1))) * (‖S.A‖ * r' ^ (S.D - 1) * ‖wk‖ ^ S.D * ‖deriv G wk‖) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hden_pos : 0 < 1600 * ((n : ℝ) + 1) * (S.D : ℝ) := mul_pos (by positivity) hDpos
            have h1 : σ * (1600 * ((n : ℝ) + 1) * (S.D : ℝ)) ≤ 1 :=
              ((lt_div_iff₀ hden_pos).mp hσ_D).le
            have h2 : (8 * (S.D : ℝ) * σ) * (200 * ((n : ℝ) + 1)) ≤ 1 := by
              have heq : (8 * (S.D : ℝ) * σ) * (200 * ((n : ℝ) + 1)) =
                  σ * (1600 * ((n : ℝ) + 1) * (S.D : ℝ)) := by ring
              rwa [heq]
            exact (le_div_iff₀ (by positivity)).mpr h2
    let term2 : ℂ := S.P z * (deriv G u * (r' : ℂ)⁻¹)
    have hratio_term2 : term2 / Base =
        (S.P z / (S.A * z ^ S.D)) * (u ^ S.D / wk ^ S.D) * (deriv G u / deriv G wk) := by
      dsimp [term2, Base]
      rw [hz_eq, mul_pow]
      have hrpow : (r' : ℂ) ^ S.D = (r' : ℂ) ^ (S.D - 1) * (r' : ℂ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hrpow]
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu_norm_ge)
      field_simp [S.asymp.hA, hr'_ne, hu_ne, hwk_ne, hdGw_ne]
    have h3_approx : ‖term2 / Base - 1‖ ≤ 5 / (400 * ((n : ℝ) + 1)) := by
      rw [hratio_term2]
      have hf1 : ‖S.P z / (S.A * z ^ S.D) - 1‖ ≤ 1 / (400 * ((n : ℝ) + 1)) := by
        refine le_trans (hR_val z hz_Rval) ?_
        exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hf2 : ‖u ^ S.D / wk ^ S.D - 1‖ ≤ 1 / (400 * ((n : ℝ) + 1)) := hσ_pow u hu_ball
      have hf3 : ‖deriv G u / deriv G wk - 1‖ ≤ 1 / (400 * ((n : ℝ) + 1)) := by
        have hd := hσ_dG u hu_ball
        have hrew : deriv G u / deriv G wk - 1 = (deriv G u - deriv G wk) / deriv G wk := by
          field_simp [hdGw_ne]
        rw [hrew, norm_div]
        have hdpos : 0 < ‖deriv G wk‖ := norm_pos_iff.mpr hdGw_ne
        exact (div_le_iff₀ hdpos).mpr (by
          calc ‖deriv G u - deriv G wk‖ ≤ ‖deriv G wk‖ / (400 * ((n : ℝ) + 1)) := hd
            _ = (1 / (400 * ((n : ℝ) + 1))) * ‖deriv G wk‖ := by ring)
      have hle4 : 1 / (400 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc ‖(S.P z / (S.A * z ^ S.D)) * (u ^ S.D / wk ^ S.D) * (deriv G u / deriv G wk) - 1‖
          ≤ 5 * (1 / (400 * ((n : ℝ) + 1))) :=
            norm_mul_three_sub_one_le (by positivity) hle4 hf1 hf2 hf3
        _ = 5 / (400 * ((n : ℝ) + 1)) := by ring
    have hterm2_diff : ‖term2 - deriv P' z_k‖ ≤ (6 / (400 * ((n : ℝ) + 1))) * ‖Base‖ := by
      have hrew : term2 - deriv P' z_k = ((term2 / Base - 1) - (deriv P' z_k / Base - 1)) * Base := by
        field_simp [hBase_ne]
        ring
      rw [hrew, norm_mul]
      have h1600_le : 1 / (1600 * ((n : ℝ) + 1)) ≤ 1 / (400 * ((n : ℝ) + 1)) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [hn0])
      have hsub : ‖(term2 / Base - 1) - (deriv P' z_k / Base - 1)‖ ≤ 6 / (400 * ((n : ℝ) + 1)) := by
        calc ‖(term2 / Base - 1) - (deriv P' z_k / Base - 1)‖
            ≤ ‖term2 / Base - 1‖ + ‖deriv P' z_k / Base - 1‖ := norm_sub_le _ _
          _ ≤ 5 / (400 * ((n : ℝ) + 1)) + 1 / (1600 * ((n : ℝ) + 1)) :=
              add_le_add h3_approx hzk_approx
          _ ≤ 5 / (400 * ((n : ℝ) + 1)) + 1 / (400 * ((n : ℝ) + 1)) :=
              add_le_add le_rfl h1600_le
          _ = 6 / (400 * ((n : ℝ) + 1)) := by ring
      exact mul_le_mul_of_nonneg_right hsub hBase_pos.le
    have hcomb : deriv P' z - deriv P' z_k = deriv S.P z * G u + (term2 - deriv P' z_k) := by
      rw [hP'_deriv z]
      dsimp [term2, u]
      ring
    rw [hcomb]
    have hden_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖deriv S.P z * G u + (term2 - deriv P' z_k)‖
        ≤ ‖deriv S.P z * G u‖ + ‖term2 - deriv P' z_k‖ := norm_add_le _ _
      _ ≤ (1 / (200 * ((n : ℝ) + 1))) * ‖Base‖ + (6 / (400 * ((n : ℝ) + 1))) * ‖Base‖ :=
          add_le_add hterm1 hterm2_diff
      _ = (1 / (50 * ((n : ℝ) + 1))) * ‖Base‖ := by
          field_simp [hden_n.ne']
          ring
      _ ≤ (1 / (50 * ((n : ℝ) + 1))) * ((10 / 9 : ℝ) * ‖deriv P' z_k‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hderiv_zk_ge]
      _ = ((1 / (50 * ((n : ℝ) + 1))) * (10 / 9 : ℝ)) * ‖deriv P' z_k‖ := by ring
      _ ≤ ((1 / (10 * ((n : ℝ) + 1))) / 4) * ‖deriv P' z_k‖ := by
          have h1 : (1 / (50 * ((n : ℝ) + 1))) * (10 / 9 : ℝ) ≤
              (1 / (10 * ((n : ℝ) + 1))) / 4 := by
            have ha : (1 / (50 * ((n : ℝ) + 1))) * (10 / 9 : ℝ) =
                (1 / 45 : ℝ) / ((n : ℝ) + 1) := by
              field_simp [hden_n.ne']; ring
            have hb : (1 / (10 * ((n : ℝ) + 1))) / 4 =
                (1 / 40 : ℝ) / ((n : ℝ) + 1) := by
              field_simp [hden_n.ne']; ring
            rw [ha, hb]
            exact div_le_div_of_nonneg_right (by norm_num) hden_n.le
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Phase alignment of `u_k * deriv P' (r' * u_k)` along `exp (i ψ)` across the `t` inner roots
`k < t`. -/
lemma stage_inner_phase_estimates (n : ℕ) (S : StageState n) (ψ : ℝ)
    {t N : ℕ} {θ δ r' R_val : ℝ} (P' : ℂ → ℂ)
    (ht_eq : t = 50 * (n + 2) * S.D) (hN_eq : N = t ^ 3)
    (hθ_eq : θ = (ψ - Complex.arg (-S.A)) / (S.D : ℝ))
    (hδ_eq : δ = explicitDelta n N)
    (hP'_def : ∀ z : ℂ, P' z = S.P z * stageUnitPoly N t θ δ (z / (r' : ℂ)))
    (hr'_ge1 : 1 ≤ r') (hr'_Rval : R_val ≤ r')
    (hr'_R6 : ((n : ℝ) + 1) / (‖S.A‖ * (N : ℝ)) ≤ r')
    (hR_val : ∀ z : ℂ, R_val ≤ ‖z‖ →
      ‖S.P z / (S.A * z ^ S.D) - 1‖ ≤ 1 / (1600 * ((n : ℝ) + 1))) :
    let M_scale : ℝ := ‖S.A‖ * (N : ℝ) * r' ^ (S.D - 1)
    ((n : ℝ) + 1) ≤ M_scale ∧
    ∀ k : Fin N, k.1 < t →
      let u_k := rotRoot N θ k
      let z_k := (r' : ℂ) * u_k
      ‖(u_k * deriv P' z_k) / ((M_scale : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) - 1‖ ≤
        1 / (20 * ((n : ℝ) + 1)) := by
  intro M_scale
  have hD2 : 2 ≤ S.D := S.asymp.hD
  have ht200 : 200 ≤ t := by rw [ht_eq]; nlinarith
  have hN8 : 8 ≤ N := by
    rw [hN_eq]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ t ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hδ1 : 1 ≤ δ := by rw [hδ_eq]; exact (explicitDelta_bounds n N (by omega)).1.le
  let w := unitRoot N t θ δ
  let G := stageUnitPoly N t θ δ
  have hA_pos : 0 < ‖S.A‖ := norm_pos_iff.mpr S.asymp.hA
  have hr'_pos : 0 < r' := lt_of_lt_of_le zero_lt_one hr'_ge1
  have hr'_ne : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'_pos.ne'
  have hG_diff : Differentiable ℂ G := stageUnitPoly_differentiable N t θ δ
  have hP'_eq : P' = fun z ↦ S.P z * G (z / (r' : ℂ)) := funext hP'_def
  have hP'_deriv : ∀ z : ℂ,
      deriv P' z = deriv S.P z * G (z / (r' : ℂ)) + S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) := by
    intro z
    rw [hP'_eq]
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ / (r' : ℂ)) ((r' : ℂ)⁻¹) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((r' : ℂ)⁻¹)
    have h2 : HasDerivAt (fun ζ : ℂ ↦ G (ζ / (r' : ℂ))) (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) z := by
      simpa [Function.comp_def] using (hG_diff (z / (r' : ℂ))).hasDerivAt.comp z h1
    exact ((S.asymp.diff z).hasDerivAt.mul h2).deriv
  have hM_ge : ((n : ℝ) + 1) ≤ M_scale := by
    dsimp [M_scale]
    have hrp : r' ≤ r' ^ (S.D - 1) := by
      calc r' = r' ^ 1 := (pow_one _).symm
        _ ≤ r' ^ (S.D - 1) := pow_le_pow_right₀ hr'_ge1 (by omega)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have h1 : ((n : ℝ) + 1) ≤ r' * (‖S.A‖ * (N : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hr'_R6
    calc ((n : ℝ) + 1) ≤ r' * (‖S.A‖ * (N : ℝ)) := h1
      _ = ‖S.A‖ * (N : ℝ) * r' := by ring
      _ ≤ ‖S.A‖ * (N : ℝ) * r' ^ (S.D - 1) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
  refine ⟨hM_ge, fun k hk ↦ ?_⟩
  intro u_k z_k
  have hwk_eq : w k = u_k := if_pos hk
  have hzk_div : z_k / (r' : ℂ) = w k := by
    dsimp [z_k]
    rw [hwk_eq]
    exact mul_div_cancel_left₀ u_k hr'_ne
  have hderiv_zk : deriv P' z_k = S.P z_k * (deriv G u_k * (r' : ℂ)⁻¹) := by
    rw [hP'_deriv z_k, hzk_div]
    have hG0 : G (w k) = 0 := stageUnitPoly_apply_unitRoot N t θ hδ1 k
    rw [hG0, mul_zero, zero_add, hwk_eq]
  let φ_k : ℝ := 2 * Real.pi * (S.D : ℝ) * (k.1 : ℝ) / (N : ℝ)
  have hphase_id : (-S.A) * u_k ^ S.D =
      (‖S.A‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((φ_k : ℂ) * Complex.I) := by
    have hargA : (‖-S.A‖ : ℂ) * Complex.exp ((Complex.arg (-S.A) : ℂ) * Complex.I) = -S.A :=
      Complex.norm_mul_exp_arg_mul_I (-S.A)
    rw [norm_neg] at hargA
    have huk_pow : u_k ^ S.D =
        Complex.exp (((S.D : ℝ) * θ : ℝ) * Complex.I) * Complex.exp ((φ_k : ℂ) * Complex.I) := by
      dsimp [u_k, rotRoot, φ_k]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hDθ : ((S.D : ℝ) * θ : ℝ) = ψ - Complex.arg (-S.A) := by
      rw [hθ_eq]
      have hDne : (S.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hDne]
    rw [← hargA, huk_pow, hDθ]
    calc (‖S.A‖ : ℂ) * Complex.exp ((Complex.arg (-S.A) : ℂ) * Complex.I) *
          (Complex.exp (((ψ - Complex.arg (-S.A) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ_k : ℂ) * Complex.I))
        = (‖S.A‖ : ℂ) * (Complex.exp ((Complex.arg (-S.A) : ℂ) * Complex.I) *
            Complex.exp (((ψ - Complex.arg (-S.A) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((φ_k : ℂ) * Complex.I) := by ring
      _ = (‖S.A‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((φ_k : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          have hexp_eq :
              (Complex.arg (-S.A) : ℂ) * Complex.I + ((ψ - Complex.arg (-S.A) : ℝ) : ℂ) * Complex.I =
                (ψ : ℂ) * Complex.I := by
            push_cast
            ring
          rw [hexp_eq]
  have hquot_factor :
      (u_k * deriv P' z_k) / ((M_scale : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
        (S.P z_k / (S.A * z_k ^ S.D)) *
        Complex.exp ((φ_k : ℂ) * Complex.I) *
        ((u_k * deriv G u_k) / (-(N : ℂ))) := by
    rw [hderiv_zk]
    have hM_cast : (M_scale : ℂ) = (‖S.A‖ : ℂ) * (N : ℂ) * (r' : ℂ) ^ (S.D - 1) := by
      dsimp [M_scale]; push_cast; rfl
    rw [hM_cast]
    have hzpow : z_k ^ S.D = (r' : ℂ) ^ (S.D - 1) * (r' : ℂ) * u_k ^ S.D := by
      dsimp [z_k]
      rw [mul_pow, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hzpow]
    have hSA_eq : S.A * u_k ^ S.D =
        - ((‖S.A‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((φ_k : ℂ) * Complex.I)) := by
      linear_combination -hphase_id
    have h1 : S.A * ((r' : ℂ) ^ (S.D - 1) * (r' : ℂ) * u_k ^ S.D) =
        (r' : ℂ) ^ (S.D - 1) * (r' : ℂ) * (S.A * u_k ^ S.D) := by ring
    rw [h1, hSA_eq]
    have hAne : (‖S.A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp1 : Complex.exp ((ψ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hexp2 : Complex.exp ((φ_k : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hrp_ne : (r' : ℂ) ^ (S.D - 1) ≠ 0 := pow_ne_zero _ hr'_ne
    field_simp [hAne, hNne, hexp1, hexp2, hrp_ne, hr'_ne]
  rw [hquot_factor]
  have hzk_Rval : R_val ≤ ‖z_k‖ := by
    have hzk_n : ‖z_k‖ = r' := by
      dsimp [z_k, u_k]
      rw [norm_mul, norm_rotRoot, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
    rwa [hzk_n]
  have hf1 : ‖S.P z_k / (S.A * z_k ^ S.D) - 1‖ ≤ 1 / (200 * ((n : ℝ) + 1)) := by
    refine le_trans (hR_val z_k hzk_Rval) ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hf2 : ‖Complex.exp ((φ_k : ℂ) * Complex.I) - 1‖ ≤ 1 / (200 * ((n : ℝ) + 1)) := by
    refine le_trans (norm_exp_ofReal_mul_I_sub_one_le φ_k) ?_
    have hφ_nonneg : 0 ≤ φ_k := by dsimp [φ_k]; positivity
    rw [abs_of_nonneg hφ_nonneg]
    dsimp [φ_k]
    have hk_lt : (k.1 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hk.le
    have hN_eq_t3 : (N : ℝ) = (t : ℝ) ^ 3 := by rw [hN_eq]; push_cast; rfl
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * Real.pi * (S.D : ℝ) * (k.1 : ℝ) / (N : ℝ) ≤
        2 * Real.pi * (S.D : ℝ) / ((t : ℝ) ^ 2) := by
      rw [hN_eq_t3]
      calc 2 * Real.pi * (S.D : ℝ) * (k.1 : ℝ) / (t : ℝ) ^ 3
          ≤ 2 * Real.pi * (S.D : ℝ) * (t : ℝ) / (t : ℝ) ^ 3 := by gcongr
        _ = 2 * Real.pi * (S.D : ℝ) / (t : ℝ) ^ 2 := by
            field_simp [ht_pos.ne']
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have ht_def : (t : ℝ) = 50 * ((n : ℝ) + 2) * (S.D : ℝ) := by rw [ht_eq]; push_cast; ring
    have ht32 : (32 : ℝ) ≤ t := by
      have : (200 : ℝ) ≤ t := by exact_mod_cast ht200
      linarith only [this]
    have ht_lin : 50 * ((n : ℝ) + 1) * (S.D : ℝ) ≤ t := by
      have hD0 : (0 : ℝ) ≤ S.D := Nat.cast_nonneg S.D
      linarith only [ht_def, hD0]
    have h2 : 2 * Real.pi * (S.D : ℝ) / (t : ℝ) ^ 2 ≤ 1 / (200 * ((n : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * Real.pi * (S.D : ℝ) * (200 * ((n : ℝ) + 1))
          ≤ 2 * 4 * (S.D : ℝ) * (200 * ((n : ℝ) + 1)) := by
            have hpos : 0 ≤ (S.D : ℝ) * (200 * ((n : ℝ) + 1)) := by positivity
            have hp : 2 * Real.pi ≤ 2 * 4 := by linarith only [hpi4]
            have hm := mul_le_mul_of_nonneg_right hp hpos
            linarith only [hm]
        _ = 32 * (50 * ((n : ℝ) + 1) * (S.D : ℝ)) := by ring
        _ ≤ (t : ℝ) * (t : ℝ) := mul_le_mul ht32 ht_lin (by positivity) (by positivity)
        _ = 1 * (t : ℝ) ^ 2 := by ring
    exact le_trans h1 h2
  have hf3 : ‖(u_k * deriv G u_k) / (-(N : ℂ)) - 1‖ ≤ 1 / (200 * ((n : ℝ) + 1)) := by
    have hd : ‖u_k * deriv G u_k - (-(N : ℂ))‖ ≤ 1 / (200 * ((n : ℝ) + 1)) := by
      dsimp [G]
      rw [hδ_eq]
      exact stageUnitPoly_inner_deriv_approx (n := n) (N := N) (t := t) (by omega) θ hk
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (u_k * deriv G u_k) / (-(N : ℂ)) - 1 =
        (u_k * deriv G u_k - (-(N : ℂ))) / (-(N : ℂ)) := by
      rw [div_neg, div_neg]
      field_simp [hNne]
      ring
    rw [hrew, norm_div, norm_neg, Complex.norm_natCast]
    calc ‖u_k * deriv G u_k - (-(N : ℂ))‖ / (N : ℝ)
        ≤ (1 / (200 * ((n : ℝ) + 1))) / 1 :=
          div_le_div₀ (by positivity) hd zero_lt_one (by exact_mod_cast (by omega : 1 ≤ N))
      _ = 1 / (200 * ((n : ℝ) + 1)) := by ring
  have hle4 : 1 / (200 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc ‖(S.P z_k / (S.A * z_k ^ S.D)) * Complex.exp ((φ_k : ℂ) * Complex.I) *
          ((u_k * deriv G u_k) / (-(N : ℂ))) - 1‖
      ≤ 5 * (1 / (200 * ((n : ℝ) + 1))) :=
        norm_mul_three_sub_one_le (by positivity) hle4 hf1 hf2 hf3
    _ ≤ 1 / (20 * ((n : ℝ) + 1)) := by
        have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        have hsimp : 5 * (1 / (200 * ((n : ℝ) + 1))) = 1 / (40 * ((n : ℝ) + 1)) := by
          field_simp [hden]; ring
        rw [hsimp]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Main single-stage inductive existence theorem: given `(n, S, ψ)`, constructs the next stage
`NextStageSpec n S ψ`. -/
lemma exists_next_stage (n : ℕ) (S : StageState n) (ψ : ℝ) :
    Nonempty (NextStageSpec n S ψ) := by
  have hD2 : 2 ≤ S.D := S.asymp.hD
  let t : ℕ := stageT n S.D
  let N : ℕ := stageN n S.D
  let θ : ℝ := stageTheta ψ S.A S.D
  let δ : ℝ := explicitDelta n N
  have ht200 : 200 ≤ t := stageT_ge_200 n hD2
  have hN8 : 8 ≤ N := stageN_ge_8 n hD2
  have hδb := explicitDelta_bounds n N (by omega)
  have hδ1 : 1 ≤ δ := hδb.1.le
  obtain ⟨σ, hσ_pos, hσ_gap, hσ_D, hσ_sep, hσ_dG, hσ_pow⟩ :=
    exists_unit_scale_sigma n S.D hD2 (t := t) (N := N) (θ := θ) (δ := δ) (by omega) hN8 hδb
  have hσ_q : σ < 1 / 4 := by linarith only [hσ_gap, hδb.2]
  let w : Fin N → ℂ := unitRoot N t θ δ
  let G : ℂ → ℂ := stageUnitPoly N t θ δ
  have hP'_cont : Continuous (deriv S.P) :=
    (S.asymp.diff.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨B_P0, hB_P0⟩ := (isCompact_closedBall (0 : ℂ) (2 * S.r)).exists_bound_of_continuousOn
    (S.asymp.diff.continuous.norm.add hP'_cont.norm).continuousOn
  let B_P : ℝ := max 1 B_P0
  have hB_P_pos : 0 < B_P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_P : ∀ z ∈ closedBall (0 : ℂ) (2 * S.r), ‖S.P z‖ ≤ B_P ∧ ‖deriv S.P z‖ ≤ B_P := by
    intro z hz
    have hb := hB_P0 z hz
    simp only [Real.norm_eq_abs, Pi.add_apply] at hb
    have hsum : ‖S.P z‖ + ‖deriv S.P z‖ ≤ B_P :=
      le_trans (le_abs_self _) (le_trans hb (le_max_right _ _))
    have hn1 : 0 ≤ ‖deriv S.P z‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖S.P z‖ := norm_nonneg _
    exact ⟨by linarith only [hsum, hn1], by linarith only [hsum, hn2]⟩
  have hG_diff : Differentiable ℂ G := stageUnitPoly_differentiable N t θ δ
  have hG'_cont : Continuous (deriv G) :=
    (hG_diff.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨L_G0, hL_G0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hG'_cont.norm.continuousOn
  let L_G : ℝ := max 1 L_G0
  have hL_G_pos : 0 < L_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL_G : ∀ u ∈ closedBall (0 : ℂ) 1, ‖deriv G u‖ ≤ L_G := fun u hu ↦ by
    have hb := hL_G0 u hu
    rw [Real.norm_eq_abs, abs_norm] at hb
    exact le_trans hb (le_max_right _ _)
  have hG_lip : ∀ u ∈ closedBall (0 : ℂ) 1, ‖G u - 1‖ ≤ L_G * ‖u‖ := by
    intro u hu
    have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hG_diff x) hL_G (mem_closedBall_self zero_le_one) hu
    have hG0 : G 0 = 1 := stageUnitPoly_zero N t θ δ
    simpa [hG0] using hmvt
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ (fun k ↦ ‖deriv G (w k)‖) huniv_ne
  let m_dG : ℝ := ‖deriv G (w k_min)‖
  have hm_dG_pos : 0 < m_dG :=
    norm_pos_iff.mpr (stageUnitPoly_deriv_at_unitRoot_ne_zero (by omega) hδ1 k_min)
  have hm_dG_le : ∀ k : Fin N, m_dG ≤ ‖deriv G (w k)‖ := fun k ↦ hk_min k (Finset.mem_univ k)
  let μ_out : ℝ := ((2 * σ) / 5) ^ N
  have hμ_out_pos : 0 < μ_out := by positivity
  let η_asymp : ℝ := 1 / (1600 * ((n : ℝ) + 1))
  have hη_asymp_pos : 0 < η_asymp := by positivity
  obtain ⟨R_val, _hR_val_pos, hR_val⟩ := S.asymp.asymp_val η_asymp hη_asymp_pos
  obtain ⟨R_der, _hR_der_pos, hR_der⟩ := S.asymp.asymp_deriv (1 / 2) (by norm_num)
  have hA_pos : 0 < ‖S.A‖ := norm_pos_iff.mpr S.asymp.hA
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let R1 : ℝ := 4 * S.r + 1
  let R2 : ℝ := 2 * max R_val R_der + 1
  let R3 : ℝ := (4 * B_P * L_G * (2 * S.r + 1)) / S.τ + 1
  let R4 : ℝ := 2 * ((32 * ((n : ℝ) + 2)) / (‖S.A‖ * μ_out) + 1) + 1
  let R5 : ℝ := (128 * ((n : ℝ) + 2)) / (‖S.A‖ * m_dG * σ) + 1
  let R6 : ℝ := ((n : ℝ) + 1) / (‖S.A‖ * (N : ℝ)) + 1
  let r' : ℝ := max (max R1 R2) (max (max R3 R4) (max R5 R6))
  have hr'_ge1 : R1 ≤ r' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr'_ge2 : R2 ≤ r' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr'_ge3 : R3 ≤ r' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hr'_ge4 : R4 ≤ r' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hr'_ge5 : R5 ≤ r' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hr'_ge6 : R6 ≤ r' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR1_le : 4 * S.r + 1 ≤ r' := hr'_ge1
  have hr'_gt4 : 4 * S.r < r' := by linarith only [hR1_le]
  have hr'_ge_five : 5 ≤ r' := by
    have hSr : 1 ≤ S.r := S.hr
    linarith only [hR1_le, hSr]
  have hr'_pos : 0 < r' := by linarith only [hr'_ge_five]
  have hr'_ge_one : 1 ≤ r' := by linarith only [hr'_ge_five]
  have hr'_ne : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'_pos.ne'
  have hr'_R2 : max R_val R_der ≤ r' / 2 := by
    have : 2 * max R_val R_der + 1 ≤ r' := hr'_ge2
    linarith only [this]
  have hr'_R5 : (128 * ((n : ℝ) + 2)) / (‖S.A‖ * m_dG * σ) ≤ r' := by
    have : (128 * ((n : ℝ) + 2)) / (‖S.A‖ * m_dG * σ) + 1 ≤ r' := hr'_ge5
    linarith only [this]
  have hr'_R6 : ((n : ℝ) + 1) / (‖S.A‖ * (N : ℝ)) ≤ r' := by
    have : ((n : ℝ) + 1) / (‖S.A‖ * (N : ℝ)) + 1 ≤ r' := hr'_ge6
    linarith only [this]
  let P' : ℂ → ℂ := fun z ↦ S.P z * G (z / (r' : ℂ))
  obtain ⟨A', hP'_asymp⟩ := isAsymptoticPoly_mul_stage S.asymp (N := N) (t := t)
    (θ := θ) (δ := δ) (r := r') (by omega) hδ1 hr'_pos
  have hP'_deriv : ∀ z : ℂ,
      deriv P' z = deriv S.P z * G (z / (r' : ℂ)) + S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) := by
    intro z
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ / (r' : ℂ)) ((r' : ℂ)⁻¹) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((r' : ℂ)⁻¹)
    have h2 : HasDerivAt (fun ζ : ℂ ↦ G (ζ / (r' : ℂ))) (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) z := by
      simpa [Function.comp_def] using (hG_diff (z / (r' : ℂ))).hasDerivAt.comp z h1
    exact ((S.asymp.diff z).hasDerivAt.mul h2).deriv
  have hSP_lower_half : ∀ z : ℂ, r' / 2 ≤ ‖z‖ →
      (1 / 2 : ℝ) * ‖S.A‖ * ‖z‖ ^ S.D ≤ ‖S.P z‖ := by
    intro z hz
    have hR : R_val ≤ ‖z‖ := le_trans (le_max_left _ _) (le_trans hr'_R2 hz)
    have hv := hR_val z hR
    have hη_half : η_asymp ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have htri := norm_sub_norm_le (1 : ℂ) (1 - S.P z / (S.A * z ^ S.D))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    have hquot_ge : (1 / 2 : ℝ) ≤ ‖S.P z / (S.A * z ^ S.D)‖ := by
      linarith only [htri, hv, hη_half]
    rw [norm_div, norm_mul, norm_pow] at hquot_ge
    have hz_pos : 0 < ‖z‖ := by linarith only [hz, hr'_pos]
    have hden_pos : 0 < ‖S.A‖ * ‖z‖ ^ S.D := mul_pos hA_pos (pow_pos hz_pos S.D)
    have h1 := (le_div_iff₀ hden_pos).mp hquot_ge
    linarith only [h1]
  have hP'_large_outside : ∀ z : ℂ, r' / 2 ≤ ‖z‖ →
      (∀ k : Fin N, z ∉ ball ((r' : ℂ) * w k) (σ * r' / 2)) →
      16 * ((n : ℝ) + 2) ≤ ‖P' z‖ := by
    intro z hz hout
    have hSP := hSP_lower_half z hz
    have hz_ge1 : 1 ≤ ‖z‖ := by linarith only [hz, hr'_ge_five]
    have hz_pow : r' / 2 ≤ ‖z‖ ^ S.D := by
      calc r' / 2 ≤ ‖z‖ := hz
        _ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ S.D := pow_le_pow_right₀ hz_ge1 (by omega)
    have hG_low : μ_out ≤ ‖G (z / (r' : ℂ))‖ := by
      refine stageUnitPoly_norm_lower_outside_balls hδ1 hδb.2.le hσ_pos fun k ↦ ?_
      have hk := hout k
      rw [mem_ball, dist_eq_norm, not_lt] at hk
      have hrew : z / (r' : ℂ) - w k = (z - (r' : ℂ) * w k) / (r' : ℂ) := by
        field_simp [hr'_ne]
      rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
      exact (le_div_iff₀ hr'_pos).mpr (by linarith only [hk])
    dsimp [P']
    rw [norm_mul]
    have hr4 : (32 * ((n : ℝ) + 2)) / (‖S.A‖ * μ_out) ≤ r' / 2 := by
      have : 2 * ((32 * ((n : ℝ) + 2)) / (‖S.A‖ * μ_out) + 1) + 1 ≤ r' := hr'_ge4
      linarith only [this]
    have hmul1 : 32 * ((n : ℝ) + 2) ≤ (r' / 2) * (‖S.A‖ * μ_out) :=
      (div_le_iff₀ (mul_pos hA_pos hμ_out_pos)).mp hr4
    have hmul2 : (1 / 2 : ℝ) * ‖S.A‖ * (r' / 2) ≤ (1 / 2 : ℝ) * ‖S.A‖ * ‖z‖ ^ S.D :=
      mul_le_mul_of_nonneg_left hz_pow (by positivity)
    have hmul3 : ((1 / 2 : ℝ) * ‖S.A‖ * (r' / 2)) * μ_out ≤ ‖S.P z‖ * ‖G (z / (r' : ℂ))‖ :=
      mul_le_mul (le_trans hmul2 hSP) hG_low hμ_out_pos.le (norm_nonneg _)
    have hmul1' : 16 * ((n : ℝ) + 2) ≤ ((1 / 2 : ℝ) * ‖S.A‖ * (r' / 2)) * μ_out := by
      have heq : (r' / 2) * (‖S.A‖ * μ_out) = 2 * (((1 / 2 : ℝ) * ‖S.A‖ * (r' / 2)) * μ_out) := by ring
      rw [heq] at hmul1
      linarith only [hmul1]
    exact le_trans hmul1' hmul3
  have hP'_outer : ∀ z : ℂ, 2 * r' ≤ ‖z‖ → 16 * (((n + 1 : ℕ) : ℝ) + 1) ≤ ‖P' z‖ := by
    intro z hz
    have hout : ∀ k : Fin N, z ∉ ball ((r' : ℂ) * w k) (σ * r' / 2) := by
      intro k hk
      rw [mem_ball, dist_eq_norm] at hk
      have hwk : ‖(r' : ℂ) * w k‖ ≤ (5 / 4 : ℝ) * r' := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
        have hwle := le_trans (unitRoot_norm_bounds N t θ hδ1 k).2 hδb.2.le
        have hm := mul_le_mul_of_nonneg_left hwle hr'_pos.le
        linarith only [hm]
      have hσr : σ * r' / 2 < r' / 8 := by
        have hm := mul_lt_mul_of_pos_right hσ_q hr'_pos
        linarith only [hm]
      have htri := norm_sub_norm_le z ((r' : ℂ) * w k)
      linarith only [hz, hwk, hk, hσr, htri, hr'_pos]
    have h1 := hP'_large_outside z (by linarith only [hz, hr'_pos]) hout
    have heq : 16 * (((n + 1 : ℕ) : ℝ) + 1) = 16 * ((n : ℝ) + 2) := by push_cast; ring
    rwa [heq]
  let ε_n : ℝ := 1 / (10 * ((n : ℝ) + 1))
  have hε_n_pos : 0 < ε_n := by positivity
  let τ' : ℝ := min (S.τ / 2) ((ε_n / 8) * ((1 / 2 : ℝ) * ‖S.A‖ * m_dG))
  have hτ'_pos : 0 < τ' := lt_min (div_pos S.hτ_pos (by norm_num)) (by positivity)
  have hτ'_step : τ' ≤ S.τ / 2 := min_le_left _ _
  have hτ'_le1 : τ' ≤ 1 := le_trans hτ'_step (by
    have := S.hτ_le
    linarith only [this])
  let S' : StageState (n + 1) := {
    P := P'
    D := S.D + N
    A := A'
    r := r'
    τ := τ'
    asymp := hP'_asymp
    hr := hr'_ge_one
    hτ_pos := hτ'_pos
    hτ_le := hτ'_le1
    houter := hP'_outer
  }
  have hcauchy : ∀ z ∈ closedBall (0 : ℂ) (2 * S.r),
      ‖S'.P z - S.P z‖ ≤ S.τ / 2 ∧ ‖deriv S'.P z - deriv S.P z‖ ≤ S.τ / 2 := by
    intro z hz
    have hzr : ‖z‖ ≤ 2 * S.r := mem_closedBall_zero_iff.mp hz
    have hu1 : z / (r' : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
      have hSr : 1 ≤ S.r := S.hr
      exact div_le_one_of_le₀ (by linarith only [hzr, hr'_gt4, hSr]) hr'_pos.le
    have hG1 : ‖G (z / (r' : ℂ)) - 1‖ ≤ L_G * (2 * S.r / r') := by
      calc ‖G (z / (r' : ℂ)) - 1‖ ≤ L_G * ‖z / (r' : ℂ)‖ := hG_lip _ hu1
        _ = L_G * (‖z‖ / r') := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
        _ ≤ L_G * (2 * S.r / r') :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hzr hr'_pos.le) hL_G_pos.le
    have hdG1 : ‖deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹‖ ≤ L_G / r' := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hL_G _ hu1) hr'_pos.le
    have hr3_bound : B_P * L_G * (2 * S.r + 1) / r' ≤ S.τ / 4 := by
      have h1 : (4 * B_P * L_G * (2 * S.r + 1)) / S.τ ≤ r' := by
        have : (4 * B_P * L_G * (2 * S.r + 1)) / S.τ + 1 ≤ r' := hr'_ge3
        linarith only [this]
      have h2 : 4 * B_P * L_G * (2 * S.r + 1) ≤ r' * S.τ := (div_le_iff₀ S.hτ_pos).mp h1
      exact (div_le_iff₀ hr'_pos).mpr (by linarith only [h2])
    have hτ_quarter_le_half : S.τ / 4 ≤ S.τ / 2 := by
      have := S.hτ_pos
      linarith only [this]
    obtain ⟨hPz_le, hdPz_le⟩ := hB_P z hz
    constructor
    · have hrew : S'.P z - S.P z = S.P z * (G (z / (r' : ℂ)) - 1) := by dsimp [S', P']; ring
      rw [hrew, norm_mul]
      calc ‖S.P z‖ * ‖G (z / (r' : ℂ)) - 1‖
          ≤ B_P * (L_G * (2 * S.r / r')) :=
            mul_le_mul hPz_le hG1 (norm_nonneg _) hB_P_pos.le
        _ ≤ B_P * L_G * (2 * S.r + 1) / r' := by
            have : B_P * (L_G * (2 * S.r / r')) = (B_P * L_G * (2 * S.r)) / r' := by ring
            rw [this]
            apply div_le_div_of_nonneg_right _ hr'_pos.le
            have hBL : 0 ≤ B_P * L_G := mul_nonneg hB_P_pos.le hL_G_pos.le
            linarith only [hBL]
        _ ≤ S.τ / 4 := hr3_bound
        _ ≤ S.τ / 2 := hτ_quarter_le_half
    · change ‖deriv P' z - deriv S.P z‖ ≤ S.τ / 2
      rw [hP'_deriv z]
      have hrew : deriv S.P z * G (z / (r' : ℂ)) + S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) -
          deriv S.P z =
          deriv S.P z * (G (z / (r' : ℂ)) - 1) + S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹) := by
        ring
      rw [hrew]
      calc ‖deriv S.P z * (G (z / (r' : ℂ)) - 1) + S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹)‖
          ≤ ‖deriv S.P z‖ * ‖G (z / (r' : ℂ)) - 1‖ + ‖S.P z‖ * ‖deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹‖ := by
            simpa [norm_mul] using norm_add_le
              (deriv S.P z * (G (z / (r' : ℂ)) - 1))
              (S.P z * (deriv G (z / (r' : ℂ)) * (r' : ℂ)⁻¹))
        _ ≤ B_P * (L_G * (2 * S.r / r')) + B_P * (L_G / r') :=
            add_le_add
              (mul_le_mul hdPz_le hG1 (norm_nonneg _) hB_P_pos.le)
              (mul_le_mul hPz_le hdG1 (norm_nonneg _) hB_P_pos.le)
        _ = B_P * L_G * (2 * S.r + 1) / r' := by ring
        _ ≤ S.τ / 4 := hr3_bound
        _ ≤ S.τ / 2 := hτ_quarter_le_half
  refine ⟨{
    next := S'
    t := t
    N := N
    θ := θ
    δ := δ
    σ := σ
    ht_eq := rfl
    hN_eq := rfl
    hδ_bounds := hδb
    hσ_pos := hσ_pos
    hσ_lt_gap := hσ_gap
    hσ_lt_quarter := hσ_q
    hr_step := hr'_gt4
    hτ_step := hτ'_step
    hD_step := rfl
    hcauchy := hcauchy
    hfactor := ⟨fun z ↦ G (z / (r' : ℂ)), fun _ ↦ rfl⟩
    hroots := fun k ↦ by
      dsimp [S', P', G]
      rw [mul_div_cancel_left₀ _ hr'_ne, stageUnitPoly_apply_unitRoot N t θ hδ1 k, mul_zero]
    hdisjoint := fun j k hjk ↦ by
      refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
      rw [mem_closedBall] at hzj hzk
      have htri : dist ((r' : ℂ) * w j) ((r' : ℂ) * w k) ≤ 2 * (σ * r') := by
        have ht1 := dist_triangle_left ((r' : ℂ) * w j) ((r' : ℂ) * w k) z
        linarith only [ht1, hzj, hzk]
      rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr'_pos] at htri
      dsimp only [w] at htri
      have hpos_σr : 0 < σ * r' := mul_pos hσ_pos hr'_pos
      have hsep : 4 * (σ * r') < r' * ‖unitRoot N t θ δ j - unitRoot N t θ δ k‖ := by
        have heq : 4 * (σ * r') = r' * (4 * σ) := by ring
        rw [heq]
        exact mul_lt_mul_of_pos_left (hσ_sep j k hjk) hr'_pos
      linarith only [htri, hsep, hpos_σr]
    hannulus_large := fun z hz1 _hz2 hout ↦ by
      by_cases hhalf : ‖z‖ ≤ r' / 2
      · dsimp [S', P', G]
        rw [norm_mul]
        have h1 : 16 * ((n : ℝ) + 1) ≤ ‖S.P z‖ := S.houter z hz1
        have hw_half : ‖z / (r' : ℂ)‖ ≤ 1 / 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
          exact (div_le_iff₀ hr'_pos).mpr (by linarith only [hhalf])
        have h2 : (1 / 4 : ℝ) ≤ ‖stageUnitPoly N t θ (explicitDelta n N) (z / (r' : ℂ))‖ :=
          stageUnitPoly_norm_ge_quarter_on_half (n := n) (by omega) θ hw_half
        calc 4 * ((n : ℝ) + 1)
            = (16 * ((n : ℝ) + 1)) * (1 / 4 : ℝ) := by ring
          _ ≤ ‖S.P z‖ * ‖stageUnitPoly N t θ (explicitDelta n N) (z / (r' : ℂ))‖ :=
              mul_le_mul h1 h2 (by norm_num) (norm_nonneg _)
      · have hhalf' : r' / 2 < ‖z‖ := lt_of_not_ge hhalf
        have h1 := hP'_large_outside z hhalf'.le hout
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith only [h1, hn_nonneg]
    hlocal_deriv := fun k ↦
      stage_local_deriv_at_root n S G S'.P (w k)
        (fun _ ↦ rfl) hG_diff
        (stageUnitPoly_apply_unitRoot N t θ hδ1 k)
        (stageUnitPoly_deriv_at_unitRoot_ne_zero (by omega) hδ1 k)
        (unitRoot_norm_bounds N t θ hδ1 k).1
        hσ_pos hσ_q hσ_D (hσ_dG k) (hσ_pow k)
        hm_dG_pos (hm_dG_le k) hR_val hR_der hr'_ge_one hr'_R2 hr'_R5 (min_le_right _ _)
    hinner_phase :=
      stage_inner_phase_estimates n S ψ S'.P rfl rfl rfl rfl (fun _ ↦ rfl)
        hr'_ge_one (le_trans (le_max_left _ _) (le_trans hr'_R2 (by linarith only [hr'_pos])))
        hr'_R6 hR_val
  }⟩

end Erdos1116
