# Exact correlation gaps under limited independence

[![check](https://github.com/Jehu-Lara/limited-independence-gaps/actions/workflows/check.yml/badge.svg)](https://github.com/Jehu-Lara/limited-independence-gaps/actions/workflows/check.yml)

Lean 4 proof and checking program for the paper

> Reperta Laboratory and Jehu Lara, *Exact correlation gaps under limited independence*, version 1.4, 25 December 2026 ([PDF](paper/Reperta-Mathematics-11-v1.4.pdf)).

**No person has checked the proofs.** The statements, proofs, programs and text were produced by an AI system under the direction of Jehu Lara. Another AI system (GPT-6.3 Astra) read the proofs of version 1.3 and found no false theorem. Version 1.4 corrects the errors of detail that it found, gives a new proof of the exact ranges in Proposition 2, and says which parts were known before.

## Result

For a set function `f` on `n` elements and a vector `x` of marginals, compare the largest expectation of `f` over all laws of a random subset with marginals `x` with the largest expectation over the `t`-wise independent ones. Let `G_t(n)` be the supremum of the ratio over all nonnegative monotone submodular `f` and all `x`, and let

    b_t(n) = sum_{j=0}^{t} (-1)^j C(n,j) / n^j.

* **Theorem 1.** If `t` is odd and `b_t(n) >= (1 - 1/(n-1))^(n-1)`, then `G_t(n) = 1/(1 - b_t(n))`. For instance `G_3(4) = 16/11`, `G_3(5) = 25/17`, and `G_5(n)` is determined for `6 <= n <= 19`.
* **Theorem 3.** An exact formula for `G_{n-1}(n)`, for every `n >= 3`.
* **Proposition 4.** For `t = 3` the formula of Theorem 1 fails for every `n >= 12`. The cases `6 <= n <= 11` are open.

The case `t = 2` is different. The value for five elements is in the companion repository [pairwise-gap-five](https://github.com/Jehu-Lara/pairwise-gap-five).

## Lean

| Paper | Lean theorem | File |
|---|---|---|
| Theorem 1, one law for all functions | `LimitedGap.replace_law` | `lean/Final.lean` |
| Theorem 1, the value | `LimitedGap.gap_odd` | `lean/Final.lean` |
| Proposition 5 | `LimitedGap.gap_le` | `lean/Final.lean` |
| the values above | `LimitedGap.three_four`, `three_five`, `five_six`, `five_range` | `lean/Final.lean` |
| Theorem 3, even `n >= 4` | `LimitedGap.gap_top_even` | `lean/Top.lean` |
| Theorem 3, odd `n >= 5` | `LimitedGap.gap_top_odd` | `lean/Top.lean` |

To know what has been proved, read the definitions in `lean/Defs.lean` (one page, standard Mathlib vocabulary) and the statements of these theorems. Everything else is checked by Lean. The known case `n = 3` of Theorem 3 and Propositions 2 and 4 are not formalized.

The project is pinned to Lean 4.27.0 and Mathlib v4.27.0.

```
lake exe cache get
lake build
```

The expected axioms, printed during the build, are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

`lean/altered` contains variants with a deliberate error. `python check/altered.py` runs Lean on them and stops if one of them is accepted.

## Program

`python check/verify.py` uses only the Python standard library and exact fractions. It is independent of the Lean files. It checks the properties of the truncated law of Lemma 10 for `n <= 7`, the ranges in Proposition 2, the values in Theorem 3 for `n <= 8` against random marginals, the inequality and the three values in the proof of Proposition 4, and Lemma 6 on about 2,400 random laws. It takes less than a minute.

## License

Apache License 2.0, see `LICENSE`.
