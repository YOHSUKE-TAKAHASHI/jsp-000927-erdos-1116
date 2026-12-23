/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Data.EReal.Operations

/-!
# Erdős Problem 1116 (JSP-000927) — Problem Statement

For a meromorphic (or entire) function `f : ℂ → ℂ`, let `n(r, a)` count the number of roots of
`f(z) = a` in the disc `|z| < r` (or closed disc `|z| ≤ r`), counted with multiplicity.
Erdős (recorded as Problem 1.25 in Hayman [Ha74]) asked whether there exists a meromorphic
(or entire) function `f` such that for every pair of distinct finite complex values `a ≠ b`,
`limsup_{r → ∞} n(r, a) / n(r, b) = ∞`.

Sakari Toppila [To76, Theorem 3] and A. A. Gol'dberg [Go78] answered this affirmatively by
constructing an entire function `f : ℂ → ℂ` with this property.

This file provides:
1. The exact definitions `aPointCount` and `UnboundedCountRatio` matching
   `FormalConjectures/ErdosProblems/1116.lean` (open disc `|z| < r` with multiplicity via
   `MeromorphicOn.divisor`),
2. The closed-disc definitions `aPointCountClosed` and `UnboundedCountRatioClosed` (`|z| ≤ r`,
   matching the convention of [To76, p. 565] and Hayman–Lingham),
3. The general bounded-set divisor counting functional `aPointCountOn` unifying both conventions.

## References
* [Ha74] W. K. Hayman, *Research problems in function theory: new problems*, London Math. Soc.
  Lecture Note Ser. 12 (1974), 155–180 (Problem 1.25).
* [To76] S. Toppila, *On the counting function for the a-values of a meromorphic function*,
  Ann. Acad. Sci. Fenn. Ser. A I Math. 2 (1976), 565–572 (Theorem 3).
* [Go78] A. A. Gol'dberg, *Counting functions of sequences of a-points for entire functions*,
  Sibirsk. Mat. Zh. 19 (1978), 28–36.
-/

namespace Erdos1116

/-- General counting function of `a`-points of `f` on a set `U ⊆ ℂ`, counted with multiplicity
via the positive part of `MeromorphicOn.divisor (fun w ↦ f w - a) U`. -/
noncomputable def aPointCountOn (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ) : ℕ :=
  ∑ᶠ z : ℂ, Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) U z)

/-- `n(r, a)` for `f`: the number of roots of `f(z) = a` in the open disc `|z| < r`, counted
with multiplicity (matching `FormalConjectures/ErdosProblems/1116.lean`). -/
noncomputable def aPointCount (f : ℂ → ℂ) (r : ℝ) (a : ℂ) : ℕ :=
  ∑ᶠ z : ℂ,
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) (Metric.ball (0 : ℂ) r) z)

/-- Closed-disc `a`-point counting function `n_closed(r, a)` on `|z| ≤ r` (matching the closed-disc
convention of Toppila [To76, p. 565]). -/
noncomputable def aPointCountClosed (f : ℂ → ℂ) (r : ℝ) (a : ℂ) : ℕ :=
  ∑ᶠ z : ℂ,
    Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) (Metric.closedBall (0 : ℂ) r) z)

/-- Division-free form of `limsup_{r → ∞} n(r, a) / n(r, b) = ∞` for open discs `|z| < r`:
for every `M : ℕ` and `R : ℝ` there exists `r > R` with `0 < n(r, b)` and `M * n(r, b) < n(r, a)`.
Matches `FormalConjectures/ErdosProblems/1116.lean`. -/
def UnboundedCountRatio (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
    0 < aPointCount f r b ∧ M * aPointCount f r b < aPointCount f r a

/-- Division-free form of `limsup_{r → ∞} n(r, a) / n(r, b) = ∞` for closed discs `|z| ≤ r`. -/
def UnboundedCountRatioClosed (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
    0 < aPointCountClosed f r b ∧ M * aPointCountClosed f r b < aPointCountClosed f r a

lemma aPointCount_eq_on (f : ℂ → ℂ) (r : ℝ) (a : ℂ) :
    aPointCount f r a = aPointCountOn f (Metric.ball (0 : ℂ) r) a := rfl

lemma aPointCountClosed_eq_on (f : ℂ → ℂ) (r : ℝ) (a : ℂ) :
    aPointCountClosed f r a = aPointCountOn f (Metric.closedBall (0 : ℂ) r) a := rfl

end Erdos1116
