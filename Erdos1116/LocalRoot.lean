/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Erdos1116.Statement
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Local Simple-Root Perturbation and Divisor Counting Bridge

This module establishes two reusable analytic ingredients:
1. A quantitative Banach-contraction / mean-value inverse function lemma on closed discs in `ℂ`:
   around any exact zero `f z₀ = 0` with `L = deriv f z₀ ≠ 0` and uniform derivative control
   `‖deriv f z - L‖ ≤ ε * ‖L‖` (`0 ≤ ε ≤ 1/4`) on `closedBall z₀ ρ`, `f` is injective, non-critical,
   and takes every value `a` with `‖a‖ ≤ ‖L‖ * ρ / 2` at a unique simple root `w` satisfying
   `‖(w - z₀) - a / L‖ ≤ (4 * ε / 3) * (‖a‖ / ‖L‖)`.
2. Exact bridge lemmas relating `aPointCountOn f U a` (defined via `MeromorphicOn.divisor`) to
   finite sums over zeros of `f - a` on any bounded subset `U ⊆ closedBall 0 R`.
-/

open Filter Topology Metric Set
open scoped Classical

namespace Erdos1116

section LocalContraction

/-- Mean-value linear approximation error on a closed disc where `deriv f` stays within
`ε * ‖deriv f z₀‖` of `deriv f z₀`. -/
lemma local_linear_approx_on_closedBall {f : ℂ → ℂ} {z₀ : ℂ} {ρ ε : ℝ}
    (hf : Differentiable ℂ f)
    (hderiv : ∀ z ∈ closedBall z₀ ρ, ‖deriv f z - deriv f z₀‖ ≤ ε * ‖deriv f z₀‖)
    {x y : ℂ} (hx : x ∈ closedBall z₀ ρ) (hy : y ∈ closedBall z₀ ρ) :
    ‖(f y - f x) - deriv f z₀ * (y - x)‖ ≤ ε * ‖deriv f z₀‖ * ‖y - x‖ := by
  let L := deriv f z₀
  let g : ℂ → ℂ := fun z ↦ f z - L * z
  have hhas : ∀ z, HasDerivAt g (deriv f z - L) z := by
    intro z
    have h1 : HasDerivAt f (deriv f z) z := (hf z).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ L * w) L z := by
      simpa using (hasDerivAt_id z).const_mul L
    exact h1.sub h2
  have hg_diff : ∀ z ∈ closedBall z₀ ρ, DifferentiableAt ℂ g z :=
    fun z _ ↦ (hhas z).differentiableAt
  have hg_deriv : ∀ z ∈ closedBall z₀ ρ, ‖deriv g z‖ ≤ ε * ‖L‖ := by
    intro z hz
    rw [(hhas z).deriv]
    exact hderiv z hz
  have hconv : Convex ℝ (closedBall z₀ ρ) := convex_closedBall z₀ ρ
  have hbound := hconv.norm_image_sub_le_of_norm_deriv_le hg_diff hg_deriv hx hy
  have hrew : g y - g x = (f y - f x) - L * (y - x) := by
    dsimp [g]
    ring
  rwa [hrew] at hbound

/-- Under `ε ≤ 1/4` derivative variation around `L = deriv f z₀ ≠ 0`, `f` is injective on
`closedBall z₀ ρ`. -/
lemma local_injOn_closedBall {f : ℂ → ℂ} {z₀ : ℂ} {ρ ε : ℝ}
    (hf : Differentiable ℂ f) (hL : deriv f z₀ ≠ 0) (hε : ε ≤ 1 / 4)
    (hderiv : ∀ z ∈ closedBall z₀ ρ, ‖deriv f z - deriv f z₀‖ ≤ ε * ‖deriv f z₀‖) :
    InjOn f (closedBall z₀ ρ) := by
  intro x hx y hy hxy
  have herr := local_linear_approx_on_closedBall hf hderiv hx hy
  rw [hxy, sub_self, zero_sub, norm_neg, norm_mul] at herr
  have hLpos : 0 < ‖deriv f z₀‖ := norm_pos_iff.mpr hL
  by_contra hne
  have hyxpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have h1 : ‖deriv f z₀‖ * ‖y - x‖ ≤ (1 / 4 : ℝ) * ‖deriv f z₀‖ * ‖y - x‖ := by
    calc ‖deriv f z₀‖ * ‖y - x‖
        ≤ ε * ‖deriv f z₀‖ * ‖y - x‖ := herr
      _ ≤ (1 / 4 : ℝ) * ‖deriv f z₀‖ * ‖y - x‖ := by
          gcongr
  nlinarith [mul_pos hLpos hyxpos]

/-- Under `ε ≤ 1/4` derivative variation around `L = deriv f z₀ ≠ 0`, `deriv f z ≠ 0` everywhere on
`closedBall z₀ ρ`. -/
lemma local_deriv_ne_zero_on_closedBall {f : ℂ → ℂ} {z₀ : ℂ} {ρ ε : ℝ}
    (hL : deriv f z₀ ≠ 0) (hε : ε ≤ 1 / 4)
    (hderiv : ∀ z ∈ closedBall z₀ ρ, ‖deriv f z - deriv f z₀‖ ≤ ε * ‖deriv f z₀‖)
    {z : ℂ} (hz : z ∈ closedBall z₀ ρ) :
    deriv f z ≠ 0 := by
  intro hzero
  have h1 := hderiv z hz
  rw [hzero, zero_sub, norm_neg] at h1
  have hLpos : 0 < ‖deriv f z₀‖ := norm_pos_iff.mpr hL
  linarith [mul_le_mul_of_nonneg_right hε hLpos.le]

/-- Quantitative simple-root existence and first-order location estimate via Banach contraction. -/
lemma local_exists_root_in_closedBall {f : ℂ → ℂ} {z₀ a : ℂ} {ρ ε : ℝ}
    (hf : Differentiable ℂ f) (hρ : 0 < ρ) (hz0 : f z₀ = 0) (hL : deriv f z₀ ≠ 0)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hderiv : ∀ z ∈ closedBall z₀ ρ, ‖deriv f z - deriv f z₀‖ ≤ ε * ‖deriv f z₀‖)
    (ha : ‖a‖ ≤ ‖deriv f z₀‖ * ρ / 2) :
    ∃ w ∈ closedBall z₀ ρ,
      f w = a ∧ w ∈ ball z₀ ρ ∧
        ‖(w - z₀) - a / deriv f z₀‖ ≤ (4 * ε / 3) * (‖a‖ / ‖deriv f z₀‖) := by
  have hLpos : 0 < ‖deriv f z₀‖ := norm_pos_iff.mpr hL
  let S := closedBall z₀ ρ
  have : CompleteSpace S := (isClosed_closedBall).completeSpace_coe
  let rawT : ℂ → ℂ := fun z ↦ z - (f z - a) / deriv f z₀
  have hrawT_maps : ∀ z ∈ S, rawT z ∈ S ∧ ‖rawT z - z₀‖ ≤ (3 / 4 : ℝ) * ρ := by
    intro z hz
    have hz_ball : ‖z - z₀‖ ≤ ρ := mem_closedBall_iff_norm.mp hz
    have herr := local_linear_approx_on_closedBall hf hderiv (mem_closedBall_self hρ.le) hz
    have hrew : rawT z - z₀ = a / deriv f z₀ - ((f z - f z₀) - deriv f z₀ * (z - z₀)) / deriv f z₀ := by
      dsimp [rawT]
      rw [hz0, sub_zero]
      field_simp [hL]
      ring
    have hnorm : ‖rawT z - z₀‖ ≤ (3 / 4 : ℝ) * ρ := by
      rw [hrew]
      calc ‖a / deriv f z₀ - ((f z - f z₀) - deriv f z₀ * (z - z₀)) / deriv f z₀‖
          ≤ ‖a / deriv f z₀‖ + ‖((f z - f z₀) - deriv f z₀ * (z - z₀)) / deriv f z₀‖ := norm_sub_le _ _
        _ = ‖a‖ / ‖deriv f z₀‖ + ‖(f z - f z₀) - deriv f z₀ * (z - z₀)‖ / ‖deriv f z₀‖ := by
            simp
        _ ≤ (‖deriv f z₀‖ * ρ / 2) / ‖deriv f z₀‖ + (ε * ‖deriv f z₀‖ * ‖z - z₀‖) / ‖deriv f z₀‖ := by
            gcongr
        _ = ρ / 2 + ε * ‖z - z₀‖ := by
            field_simp [hLpos.ne']
        _ ≤ ρ / 2 + (1 / 4 : ℝ) * ρ := by
            have : ε * ‖z - z₀‖ ≤ (1 / 4 : ℝ) * ρ :=
              mul_le_mul hε hz_ball (norm_nonneg _) (by norm_num)
            linarith
        _ = (3 / 4 : ℝ) * ρ := by ring
    exact ⟨mem_closedBall_iff_norm.mpr (hnorm.trans (by linarith)), hnorm⟩
  let T : S → S := fun x ↦ ⟨rawT x.1, (hrawT_maps x.1 x.2).1⟩
  have hlip : LipschitzWith ⟨1 / 4, by norm_num⟩ T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (rawT x.1) (rawT y.1) ≤ (1 / 4 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    have herr := local_linear_approx_on_closedBall hf hderiv y.2 x.2
    have hrew : rawT x.1 - rawT y.1 = - (((f x.1 - f y.1) - deriv f z₀ * (x.1 - y.1)) / deriv f z₀) := by
      dsimp [rawT]
      field_simp [hL]
      ring
    rw [hrew, norm_neg, norm_div]
    calc ‖(f x.1 - f y.1) - deriv f z₀ * (x.1 - y.1)‖ / ‖deriv f z₀‖
        ≤ (ε * ‖deriv f z₀‖ * ‖x.1 - y.1‖) / ‖deriv f z₀‖ := by gcongr
      _ = ε * ‖x.1 - y.1‖ := by field_simp [hLpos.ne']
      _ ≤ (1 / 4 : ℝ) * ‖x.1 - y.1‖ := by gcongr
  have hlt1 : (⟨1 / 4, by norm_num⟩ : NNReal) < 1 :=
    Subtype.mk_lt_mk.mpr (by norm_num)
  have hcontr : ContractingWith ⟨1 / 4, by norm_num⟩ T := ⟨hlt1, hlip⟩
  let x₀ : S := ⟨z₀, mem_closedBall_self hρ.le⟩
  obtain ⟨wSub, hwFix, _, _⟩ := hcontr.exists_fixedPoint x₀ (edist_ne_top x₀ (T x₀))
  let w := wSub.1
  have hwMem : w ∈ closedBall z₀ ρ := wSub.2
  have hwRaw : rawT w = w := congrArg Subtype.val hwFix
  have hfw : f w = a := by
    have h0 : (f w - a) / deriv f z₀ = 0 := by
      dsimp [rawT] at hwRaw
      linear_combination -hwRaw
    have h1 : f w - a = 0 := (div_eq_zero_iff.mp h0).resolve_right hL
    exact sub_eq_zero.mp h1
  have hwBall : w ∈ ball z₀ ρ := by
    rw [mem_ball_iff_norm, ← hwRaw]
    exact lt_of_le_of_lt (hrawT_maps w hwMem).2 (by linarith)
  have herr := local_linear_approx_on_closedBall hf hderiv (mem_closedBall_self hρ.le) hwMem
  rw [hfw, hz0, sub_zero] at herr
  have hw_dist : ‖w - z₀‖ ≤ (4 / 3 : ℝ) * (‖a‖ / ‖deriv f z₀‖) := by
    have htri : ‖deriv f z₀ * (w - z₀)‖ - ‖a - deriv f z₀ * (w - z₀)‖ ≤ ‖a‖ := by
      have := norm_sub_norm_le (deriv f z₀ * (w - z₀)) (deriv f z₀ * (w - z₀) - a)
      rw [norm_sub_rev (deriv f z₀ * (w - z₀)) a] at this
      simpa using this
    rw [norm_mul] at htri
    have h34 : (3 / 4 : ℝ) * ‖deriv f z₀‖ * ‖w - z₀‖ ≤ ‖a‖ := by
      have hε_le : ε * ‖deriv f z₀‖ * ‖w - z₀‖ ≤ (1 / 4 : ℝ) * ‖deriv f z₀‖ * ‖w - z₀‖ := by gcongr
      linarith
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hLpos).mpr (by linarith)
  have hfirst : ‖(w - z₀) - a / deriv f z₀‖ ≤ (4 * ε / 3) * (‖a‖ / ‖deriv f z₀‖) := by
    have hrew : (w - z₀) - a / deriv f z₀ = - ((a - deriv f z₀ * (w - z₀)) / deriv f z₀) := by
      field_simp [hL]
      ring
    rw [hrew, norm_neg, norm_div]
    calc ‖a - deriv f z₀ * (w - z₀)‖ / ‖deriv f z₀‖
        ≤ (ε * ‖deriv f z₀‖ * ‖w - z₀‖) / ‖deriv f z₀‖ := by gcongr
      _ = ε * ‖w - z₀‖ := by field_simp [hLpos.ne']
      _ ≤ ε * ((4 / 3 : ℝ) * (‖a‖ / ‖deriv f z₀‖)) :=
          mul_le_mul_of_nonneg_left hw_dist hε0
      _ = (4 * ε / 3) * (‖a‖ / ‖deriv f z₀‖) := by ring
  exact ⟨w, hwMem, hfw, hwBall, hfirst⟩

end LocalContraction

section DivisorBridge

/-- Pointwise evaluation of the divisor summand for an entire function `f`. -/
lemma divisor_toNat_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} {a z : ℂ}
    (hf : Differentiable ℂ f) (hz : z ∈ U) :
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z) =
      analyticOrderNatAt (fun w ↦ f w - a) z := by
  have han : AnalyticOnNhd ℂ (fun w ↦ f w - a) U :=
    fun w _ ↦ (hf.sub (differentiable_const a)).analyticAt w
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hz]
  unfold analyticOrderNatAt
  cases analyticOrderAt (fun w ↦ f w - a) z <;> rfl

lemma divisor_toNat_of_notMem {f : ℂ → ℂ} {U : Set ℂ} {a z : ℂ} (hz : z ∉ U) :
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z) = 0 := by
  rw [(MeromorphicOn.divisor (fun w ↦ f w - a) U).apply_eq_zero_of_notMem hz]
  rfl

lemma divisor_toNat_of_ne {f : ℂ → ℂ} {U : Set ℂ} {a z : ℂ}
    (hf : Differentiable ℂ f) (hza : f z ≠ a) :
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z) = 0 := by
  by_cases hz : z ∈ U
  · rw [divisor_toNat_eq_analyticOrderNatAt hf hz]
    unfold analyticOrderNatAt
    have h0 : analyticOrderAt (fun w ↦ f w - a) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr hza))
    simp [h0]
  · exact divisor_toNat_of_notMem hz

lemma divisor_toNat_of_simple_root {f : ℂ → ℂ} {U : Set ℂ} {a z : ℂ}
    (hf : Differentiable ℂ f) (hz : z ∈ U) (hza : f z = a) (hd : deriv f z ≠ 0) :
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z) = 1 := by
  rw [divisor_toNat_eq_analyticOrderNatAt hf hz]
  unfold analyticOrderNatAt
  have han : AnalyticAt ℂ (fun w ↦ f w - a) z := (hf.sub (differentiable_const a)).analyticAt z
  have hd_sub : deriv (fun w ↦ f w - a) z ≠ 0 := by
    simpa [deriv_sub_const] using hd
  have h1 : analyticOrderAt (fun w ↦ f w - a) z = 1 :=
    han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr hza) hd_sub
  simp [h1]

/-- On any bounded subset `U ⊆ closedBall 0 R`, the divisor summand of an entire function `f` has
finite support. -/
lemma finite_support_divisor_toNat {f : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hf : Differentiable ℂ f) (hU : U ⊆ closedBall (0 : ℂ) R) (a : ℂ) :
    (Function.support fun z : ℂ ↦
      Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z)).Finite := by
  have han : AnalyticOnNhd ℂ (fun w ↦ f w - a) (closedBall (0 : ℂ) R) :=
    fun w _ ↦ (hf.sub (differentiable_const a)).analyticAt w
  have hfin := han.meromorphicOn.divisor_support_finite_of_subset
    (isCompact_closedBall (0 : ℂ) R) hU
  refine hfin.subset fun z hz ↦ ?_
  rw [Function.mem_support] at hz ⊢
  intro hzero
  exact hz (by simp [hzero])

/-- Lower bound on `aPointCountOn f U a`: any finite set `S` of simple `a`-points inside `U`
contributes at least `S.card` to `aPointCountOn f U a`. -/
lemma aPointCountOn_ge_card_of_simple_roots {f : ℂ → ℂ} {U : Set ℂ} {R : ℝ} {a : ℂ}
    (hf : Differentiable ℂ f) (hU : U ⊆ closedBall (0 : ℂ) R)
    (S : Finset ℂ) (hSU : (S : Set ℂ) ⊆ U)
    (hroot : ∀ z ∈ S, f z = a ∧ deriv f z ≠ 0) :
    S.card ≤ aPointCountOn f U a := by
  unfold aPointCountOn
  let F : ℂ → ℕ := fun z ↦ Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z)
  have hfin : (Function.support F).Finite := finite_support_divisor_toNat hf hU a
  rw [finsum_eq_sum F hfin]
  have hS_sub : S ⊆ hfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    have hF1 : F z = 1 :=
      divisor_toNat_of_simple_root hf (hSU hz) (hroot z hz).1 (hroot z hz).2
    omega
  calc S.card
      = ∑ z ∈ S, 1 := by simp
    _ = ∑ z ∈ S, F z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        exact (divisor_toNat_of_simple_root hf (hSU hz) (hroot z hz).1 (hroot z hz).2).symm
    _ ≤ ∑ z ∈ hfin.toFinset, F z := Finset.sum_le_sum_of_subset hS_sub

/-- Upper bound on `aPointCountOn f U a` by splitting into an inner domain `V` (covering
`U ∩ closedBall 0 R₀`) and a finite set `T` of simple roots covering all outer `a`-points in
`U \ closedBall 0 R₀`. -/
lemma aPointCountOn_le_add_card_of_split {f : ℂ → ℂ} {U V : Set ℂ} {R R_V R₀ : ℝ} {a : ℂ}
    (hf : Differentiable ℂ f) (hU : U ⊆ closedBall (0 : ℂ) R)
    (hV : V ⊆ closedBall (0 : ℂ) R_V)
    (hinner : ∀ z ∈ U, z ∈ closedBall (0 : ℂ) R₀ → z ∈ V)
    (T : Finset ℂ)
    (houter : ∀ z ∈ U, z ∉ closedBall (0 : ℂ) R₀ → f z = a → z ∈ T ∧ deriv f z ≠ 0) :
    aPointCountOn f U a ≤ aPointCountOn f V a + T.card := by
  unfold aPointCountOn
  let FU : ℂ → ℕ := fun z ↦ Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z)
  let FV : ℂ → ℕ := fun z ↦ Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) V z)
  have hfinU : (Function.support FU).Finite := finite_support_divisor_toNat hf hU a
  have hfinV : (Function.support FV).Finite := finite_support_divisor_toNat hf hV a
  let W : Finset ℂ := hfinU.toFinset ∪ hfinV.toFinset ∪ T
  have hsumU : (∑ᶠ z : ℂ, FU z) = ∑ z ∈ W, FU z := by
    rw [finsum_eq_sum FU hfinU]
    refine Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left) ?_
    intro z _ hznot
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hznot
    exact hznot
  have hsumV : (∑ᶠ z : ℂ, FV z) = ∑ z ∈ W, FV z := by
    rw [finsum_eq_sum FV hfinV]
    refine Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left) ?_
    intro z _ hznot
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hznot
    exact hznot
  have hsumT : T.card = ∑ z ∈ W, (if z ∈ T then 1 else 0) := by
    rw [← Finset.sum_filter]
    have hfilt : W.filter (· ∈ T) = T := by
      ext z
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hz ↦ Finset.mem_union_right _ hz
    simp [hfilt]
  rw [hsumU, hsumV, hsumT, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hzU : z ∈ U
  · by_cases hzB : z ∈ closedBall (0 : ℂ) R₀
    · have hzV : z ∈ V := hinner z hzU hzB
      have heq : FU z = FV z := by
        dsimp [FU, FV]
        rw [divisor_toNat_eq_analyticOrderNatAt hf hzU,
            divisor_toNat_eq_analyticOrderNatAt hf hzV]
      omega
    · by_cases hza : f z = a
      · obtain ⟨hzT, hd⟩ := houter z hzU hzB hza
        have h1 : FU z = 1 := divisor_toNat_of_simple_root hf hzU hza hd
        simp [hzT, h1]
      · have h0 : FU z = 0 := divisor_toNat_of_ne hf hza
        omega
  · have h0 : FU z = 0 := divisor_toNat_of_notMem hzU
    omega

end DivisorBridge

end Erdos1116
