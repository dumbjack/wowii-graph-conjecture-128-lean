# Written on the Wall II — Conjecture 128 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 128** (`WrittenOnTheWallII.GraphConjecture128.conjecture128`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 128 claimed that for every finite connected bipartite graph $G$ with bipartition $(X, Y)$ satisfying $|X| \le |Y|$,

$$\mu(G) \ge \min\{\mathrm{freq}(\delta(G)),\,\mathrm{freq}(\sigma(G)),\,\Delta(Y)\},$$

where $\mu(G)$ is the matching number, $\mathrm{freq}(k)$ is the number of vertices of degree $k$, $\delta(G)$ and $\sigma(G)$ are the smallest and second-smallest entries of the degree sequence, and $\Delta(Y)$ is the maximum degree in $Y$.

The theorem `WrittenOnTheWallII.GraphConjecture128.conjecture128` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $6$-vertex double star on `Fin 6` with adjacent centers $0, 1$, leaves $2, 3$ attached to $0$, and leaves $4, 5$ attached to $1$:

- **Bipartition**: $X = \{0, 4, 5\}$ and $Y = X^c = \{1, 2, 3\}$, both independent sets with $|X| = 3 \le 3 = |Y|$.
- **Connectivity**: Every vertex reaches $0$ in at most $2$ steps.
- **Degree sequence**: $[1, 1, 1, 1, 3, 3]$, so $\delta(G) = \sigma(G) = 1$ with $\mathrm{freq}(1) = 4$, and $\Delta(Y) = \deg(1) = 3$. Hence the right-hand side evaluates to $\min(4, 4, 3) = 3$.
- **Matching number**: Every edge is incident to either $0$ or $1$, so any matching contains at most $1$ edge incident to $0$ and at most $1$ edge incident to $1$, giving $\mu(G) \le 2 < 3$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.matchingNumber`, `SimpleGraph.degreeSequence`, and `WrittenOnTheWallII.GraphConjecture128.conjecture128` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 128: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
