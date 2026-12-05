# `E4` moment developments (standalone)

This directory holds the Lean 4 developments behind the technical report
[`papers/goldbach-cubic-eighth-moment.md`](../../papers/goldbach-cubic-eighth-moment.md).

**Toolchain.** Every file here is a **single self-contained file** that begins with `import Mathlib`
and nothing else. They were checked with **Lean 4.36.0** and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, which is *not* the toolchain pinned by the repository's
top-level `lakefile.toml` (Lean `v4.33.1`, Mathlib `0df444a3…`). They are therefore kept out of the
main build, and are reproduced with

```sh
lake env lean <absolute path to the file>
```

Each file compiles with `exit 0`, contains no `sorry`, and the kernel reports
`[propext, Classical.choice, Quot.sound]` for every theorem quoted in the report.

| file | lines | what it proves |
| --- | ---: | --- |
| `E4MomentA1.lean` | 2,381 | **A1**: `E₄(P,A) ≤ C·M^ε·n⁴·|A+A|` — the sumset refinement of Hughes–Wooley (4.2). Strictly stronger, since `|A+A| ≤ 2M−1`. |
| `E4AverageB1.lean` | 2,702 | **B1**: `E_{A∈C([M],n)} E₄ ≤ C·M^ε(n⁴ + n⁸/M³)`, with a matching lower bound, so the order is exact. The upper bound is stated relative to the A1 interface (which A1 supplies). |
| `CubicEnergyE3.lean` | 2,564 | `E₃ = ∫|K|⁴ ≪_P M^η n²`, the cubic additive energy. |
| `QDSumHyp.lean` | 1,797 | `Σ_{s∈U} ∫|H_s|²|K|⁴ ≪ M^η n⁴`, **with a constant independent of `U`**. |
| `DiffLayerHEst.lean` | 2,286 | the omitted-layer fourth moment: `∫|H|⁴ ≪ M^η(n⁴ + d_U³)`, unconditional. |
| `DiffLayerTheorem1.lean` | 6,870 | **Theorem 1**, unconditional: `E₄ ≪ M^ε((1+|U|)·n⁴ + d_U³)` for every `U ⊆ A−A`. |

The line counts are counted by LF bytes; `DiffLayerTheorem1.lean` is 6,870 lines (340,183 bytes).

**What this does not do.** None of these files proves the mother problem `E₄ ≪ M^ε|A|⁵` or the
"blue team" eighth-moment lemma. The gap in both cases is stated in §4 of the report: it is a
uniform control of the measure of the large values of `|K_A|` on minor arcs, which we do not have.

**Verifying.** From the repository root:

```sh
for f in lean/e4-moment/*.lean; do lake env lean "$f" || echo "FAILED: $f"; done
```

or see `VERIFY.md` at the repository root for the general verification instructions.
