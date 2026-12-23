# JSP-000927 / Erdős Problem #1116 — Complete Lean 4 Formalization

Complete, self-contained Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) formalization of **Sakari Toppila's 1976 solution** (`[To76, Theorem 3]`; independently proved by **A. A. Gol'dberg** `[Go78]`) to **Erdős Problem #1116** (**Justin Sun Prize `JSP-000927`**, recorded as Problem 1.25 in Hayman `[Ha74]`).

## Problem Statement

For a meromorphic (or entire) function $f : \mathbb{C} \to \mathbb{C}$, let $n(r, a)$ denote the number of roots of $f(z) = a$ in the disc $|z| < r$ (or closed disc $|z| \le r$), counted with multiplicity. Erdős asked whether there exists a meromorphic (or entire) function $f$ such that for every pair of distinct finite complex values $a \ne b \in \mathbb{C}$,

$$\limsup_{r \to \infty} \frac{n(r, a)}{n(r, b)} = \infty.$$

Toppila `[To76, Theorem 3]` and Gol'dberg `[Go78]` answered this affirmatively by constructing an entire function $f : \mathbb{C} \to \mathbb{C}$ with this property.

## Target Theorems

All target declarations live in `namespace Erdos1116` (`Erdos1116/Statement.lean` and `Erdos1116/Proof.lean`):

1. **`Erdos1116.erdos_1116`** *(matches `FormalConjectures/ErdosProblems/1116.lean` verbatim)*:
   ```lean
   noncomputable def aPointCount (f : ℂ → ℂ) (r : ℝ) (a : ℂ) : ℕ :=
     ∑ᶠ z : ℂ,
       Int.toNat (MeromorphicOn.divisor (fun w ↦ f w - a) (Metric.ball (0 : ℂ) r) z)

   def UnboundedCountRatio (f : ℂ → ℂ) (a b : ℂ) : Prop :=
     ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
       0 < aPointCount f r b ∧ M * aPointCount f r b < aPointCount f r a

   theorem erdos_1116 :
       ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
         ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b
   ```
2. **`Erdos1116.erdos_1116_meromorphic`**:
   Establishes `∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧ ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b`.
3. **`Erdos1116.erdos_1116_closed_disc`**:
   Establishes the closed-disc convention $|z| \le r$ (`aPointCountClosed` / `UnboundedCountRatioClosed`, matching `[To76, p. 565]`) simultaneously for the same entire function `toppilaEntire`.
4. **`Erdos1116.erdos_1116_limsup_top`**:
   Establishes `Filter.limsup (fun r : ℝ ↦ (((aPointCount f r a : ℝ) / (aPointCount f r b : ℝ) : ℝ) : EReal)) Filter.atTop = ⊤` for all $a \ne b \in \mathbb{C}$.

## Proof Architecture

| Module | Contents |
| :--- | :--- |
| `Erdos1116/Statement.lean` | Canonical definitions `aPointCount`, `UnboundedCountRatio` (matching `FormalConjectures/ErdosProblems/1116.lean`), closed-disc counterparts `aPointCountClosed`, `UnboundedCountRatioClosed`, and unified `aPointCountOn`. |
| `Erdos1116/LocalRoot.lean` | Quantitative Banach-contraction inverse function lemma on closed discs (`local_exists_root_in_closedBall`, `local_injOn_closedBall`, `local_deriv_ne_zero_on_closedBall`) and exact `MeromorphicOn.divisor` counting bridges (`aPointCountOn_ge_card_of_simple_roots`, `aPointCountOn_le_add_card_of_split`). |
| `Erdos1116/StagePoly.lean` | Perturbed rotated $N$-th roots-of-unity stage polynomial $G(w) = \prod_{k < N} (1 - w / w_k)$ with $N = t^3$, $t$ inner roots on $|w| = 1$ and $N - t$ outer roots on $|w| = \delta_n > 1$; exact factorization for $\delta = 1$, derivative approximation $u_k G'(u_k) \approx -N$ for $k < t$, and lower bounds on $|w| \le 1/2$ and outside root isolation discs. |
| `Erdos1116/StageStep.lean` | Single-stage inductive construction `(n, S_n, ψ_n) ↦ NextStageSpec`: asymptotic polynomial propagation (`IsAsymptoticPoly`), Cauchy tail control on $|z| \le 2 r_n$, annulus lower bounds outside root balls, and phase alignment of $u_k P_{n+1}'(r_{n+1} u_k)$ along $e^{i \psi_n}$ across the $t_n = 50(n+2) D_n$ inner roots. |
| `Erdos1116/Proof.lean` | Infinite-product locally uniform limit `toppilaEntire`, differentiability via `TendstoLocallyUniformlyOn.differentiableOn` and `.deriv`, dense rational phase schedule $\psi_n = 2\pi q_n$, simultaneous separation radius $Q_n$ placing all $t_n$ inner $a$-roots strictly inside $|z| < Q_n$ and all stage-$n$ $b$-roots strictly outside $|z| \le Q_n$, and proofs of all four target theorems. |

## Reproduction & Axiom Audit

- **Toolchain**: `leanprover/lean4:v4.33.1` (`lean-toolchain`)
- **Dependencies**: `mathlib` `v4.33.1` (`lakefile.toml`, `lake-manifest.json`)

```bash
lake exe cache get
lake build
```

All target theorems depend solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero custom axioms (see `verification/AXIOM_AUDIT.txt`).

## References

- `[Ha74]` W. K. Hayman, *Research problems in function theory: new problems*, Proceedings of the Symposium on Complex Analysis (Canterbury, 1973), London Math. Soc. Lecture Note Ser. 12 (1974), 155–180 (Problem 1.25).
- `[To76]` S. Toppila, *On the counting function for the $a$-values of a meromorphic function*, Ann. Acad. Sci. Fenn. Ser. A I Math. 2 (1976), 565–572 (Theorem 3, pp. 569–570), https://www.acadsci.fi/mathematica/Vol02/vol02pp565-572.pdf.
- `[Go78]` A. A. Gol'dberg, *Counting functions of sequences of $a$-points for entire functions*, Sibirsk. Mat. Zh. 19 (1978), 28–36, 236.

## Attribution

- **Mathematical solvers**: Sakari Toppila (1976) and Anatolii Asirovich Gol'dberg (1978).
- **Lean 4 formalization**: Yohsuke Takahashi (`@YOHSUKE-TAKAHASHI`, AI-assisted with Gemini).
