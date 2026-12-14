# Sharp stabilization thresholds for a modular recurrence

[Read the two-page research note](A330715.pdf) · [Lean 4 proof](A330715.lean) · [Verification output](verification.txt) · Archived on Zenodo: [doi:10.5281/zenodo.25191423](https://doi.org/10.5281/zenodo.25191423)

For arbitrary positive integers $a_1,a_2,a_3,c$, define for $n\ge4$

$$
a_n=a_{n-2}+c+(a_{n-1}\bmod a_{n-3}).
$$

**Theorem.** From index $T(c)$ onward, the remainder always equals a single subtraction. Thus

$$
a_n+a_{n-3}=a_{n-2}+c+a_{n-1}.
$$

The threshold is the earliest one that works for every positive initial triple at the given increment.

| Increment | First guaranteed index | Initial triple that fails one step earlier |
|---|---:|---|
| 1 or 2 | 9 | (1, 1, 1) |
| 3 or greater | 11 | (1, 1, c−1) |

For example, with increment 3 and starting values 1, 1, 2 the first ten terms are 1, 1, 2, 4, 5, 8, 8, 14, 17, 18. At step 10, dividing 17 by 8 leaves 1. Subtracting 8 only once would give 9. From step 11 a single subtraction suffices forever.

## Reproducing the proof

With Lean 4.10.0 installed, run

```sh
lean -j1 A330715.lean
```

Only Lean's Init library is imported. The file prints the axiom dependencies of both results. The theorem `Stabilization.stabilization` gives the uniform bound. The theorem `Stabilization.sharp` constructs counterexamples one index earlier for each positive increment. Section 5 of the PDF gives separate informal arguments for a direct formula and an upper bound for longer lags.

## Context and status

[OEIS A330715](https://oeis.org/A330715) fixes all three starting values and the increment at 1. Colin Barker recorded formulas for this case in 2019. [Left to Solve](https://lefttosolve.com/p/oeis-a330715) credits @eltociear and @YevhenDiachenko0 for the fixed-parameter solution, dated 11 December 2026. Their [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a330715.lean) concerns a different linear identity and a closed form.

This independent research note studies the parameterized recurrence and its sharp thresholds. Codex developed the argument and Lean file with input from Claude and Hermes. The note has not undergone journal peer review. No priority claim is made. References to earlier treatments are welcome.

## How to cite

Vít Pechlát, *Sharp stabilization thresholds for a modular recurrence (generalizing OEIS A330715)*, Zenodo, 2026. https://doi.org/10.5281/zenodo.25191423

Follow-up with varying increments: https://doi.org/10.5281/zenodo.25191676
