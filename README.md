# Upper Bound on the Hypercube `C₁₀` Edge Turán Density (`< 27/100`) and Negative Resolution of Pejić's Question

Standalone Lean 4.35.0 formalization over Mathlib proving that the asymptotic edge Turán density of the `10`-cycle `C₁₀` in the `n`-dimensional hypercube `Qₙ` satisfies

$$\pi_\square(C_{10}) \le \frac{566{,}231}{2{,}097{,}152} < \frac{27}{100} < \frac{1}{3} \le \pi_\square(C_6),$$

thereby negatively resolving Marko Pejić's open question *"Is $\pi_\square(C_{10}) = \pi_\square(C_6)$?"* ([arXiv:2608.12237](https://arxiv.org/abs/2608.12237), Section 4) and sharpening Pejić's `Q₃` flag-algebra upper bound `0.3755` down to `566231 / 2097152 ≈ 0.2699999809 < 0.27`.

## Headline Theorems

All 10 headline results are specified in [`Challenge.lean`](Challenge.lean) (over Mathlib only, with zero `_private` constants), proved without `sorry` or `native_decide` in [`Solution.lean`](Solution.lean) using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and listed in [`comparator.json`](comparator.json):

| Theorem (`HypercubeC10Turan.*`) | Statement |
| --- | --- |
| `hypercube_c10_edge_density_le_exact_const` | For every `n ≥ 4` and `C₁₀`-free subgraph `G ≤ Qₙ`, `edgeDensity G ≤ 566231 / 2097152 + 123879 / (n - 3)`. |
| `hypercube_c10_edge_density_lt_third` | For every `n ≥ 1,955,987` and `C₁₀`-free `G ≤ Qₙ`, `edgeDensity G < 1 / 3`. |
| `hypercube_c10_edge_density_lt_twenty_seven_hundredths` | For every `n ≥ 6,494,827,315,204` and `C₁₀`-free `G ≤ Qₙ`, `edgeDensity G < 27 / 100`. |
| `hypercube_c10_asymptotic_exact_bound` | For every `ε > 0`, there exists `N` such that every `C₁₀`-free `G ≤ Qₙ` (`n ≥ N`) has `edgeDensity G < 566231 / 2097152 + ε`. |
| `hypercubeTuranDensity_c10_le` | `hypercubeTuranDensity (@IsC10Free) ≤ 566231 / 2097152`. |
| `hypercubeTuranDensity_c10_lt_twenty_seven_hundredths` | `hypercubeTuranDensity (@IsC10Free) < 27 / 100`. |
| `conder_c6_lower_bound` | For every `n ≥ 1`, there exists a `C₆`-free subgraph `G ≤ Qₙ` with `1 / 3 ≤ edgeDensity G` (Conder 1993). |
| `hypercubeTuranDensity_c6_ge` | `1 / 3 ≤ hypercubeTuranDensity (@IsC6Free)`. |
| `pejic_c10_lt_c6_turan_density` | `hypercubeTuranDensity (@IsC10Free) < hypercubeTuranDensity (@IsC6Free)`. |
| `pejic_c10_ne_c6_turan_density` | `hypercubeTuranDensity (@IsC10Free) ≠ hypercubeTuranDensity (@IsC6Free)`. |

Under the hood, `HypercubeC10Turan/Averaging.lean` proves the unrounded finite-`n` master inequality for every `n ≥ 4` and `C₁₀`-free `G ≤ Qₙ`:

$$\operatorname{edgeDensity}(G) \le \frac{566{,}231}{2{,}097{,}152} + \frac{486{,}807{,}195\,n}{8{,}192\,(n-1)(n-2)} + \frac{162{,}269{,}065}{32{,}768\,(n-3)} + \frac{3{,}900{,}509}{65{,}536\,(n-2)} + \frac{1{,}122{,}558}{65{,}536\,(n-3)},$$

where `566231 / 2097152 = 1698693 / 6291456`.

## Proof Architecture

1. **Definitions (`Challenge.lean`, `HypercubeC10Turan/ChallengeDefs.lean`, `HypercubeC10Turan/Defs.lean`)**:
   Defines `QVert n := Fin n → Bool`, `hypercubeGraph n`, cycle predicates `HasC6`/`IsC6Free` and `HasC10`/`IsC10Free`, edge count and density `edgeCount`/`edgeDensity`, asymptotic edge Turán density `hypercubeTuranDensity` via `Filter.limsup`, and oriented `k`-subcube embeddings `OrientedSubcube k n`.
2. **Conder's `C₆`-free lower bound (`HypercubeC10Turan/ConderLowerBound.lean`)**:
   Formalizes Marston Conder's explicit edge 3-coloring `c(u, i) = (#{j < i : u j = true} - #{j > i : u j = true}) mod 3` of `Qₙ`, proves that every color class is `C₆`-free by projecting any 6-cycle onto its 3 active axes and verifying the finite `Q₃` obstruction inside Lean's kernel, and extracts a color class of edge density `≥ 1 / 3` for every `n ≥ 1`.
3. **Two-tier zero-density subcube obstructions (`HypercubeC10Turan/ZeroDensity.lean`)**:
   * *`P₅`-dirty `Q₃` subcubes*: any `Q₃` subcube containing a 5-edge path between adjacent vertices cannot share an endpoint edge with a direction-disjoint active pair without creating a `C₁₀`, giving at most `12 · n² · 2ⁿ` dirty oriented `Q₃`-subcubes (`O(1 / n)` fraction).
   * *`B₅`-dirty `Q₄` subcubes*: any `Q₄` subcube containing a 5-edge bridge path stepping across an axis `j`, traversing the complementary `Q₃`, and returning along `j` uniquely determines the external bridge direction on that antipodal pair in a `C₁₀`-free graph, giving at most `32 · n(n-1)(n-2) · 2^{n-3}` `B₅`-dirty oriented `Q₄`-subcubes (`O(1 / (n - 3))` fraction).
4. **Pure-kernel `Q₄` Kronecker SDP and 14 graph-invariant verification shards (`HypercubeC10Turan/KroneckerSDP/{Core,Sound}.lean`, `Core.lean`, `CertData.lean`, `CertU2Check.lean`, `CertTablesCheck.lean`, `FastEval.lean`, `CertMath.lean`, `Shard*.lean`)**:
   Evaluates an integer flag-algebra test function scaled by `S² = 65536` (`DENOM = 6,291,456`, `TARGET_NUM = 1,698,693`) combining a rank-4 `Q₁ → Q₂` PSD block (`D₁ = 3,900,509`) and a rank-7 `Q₂ → Q₃` PSD block across all 6 `Q₂` isomorphism classes (`765` clean extension rows, `D₂ = 1,122,558`), certified via single-multiplication Kronecker dot products in Lean's kernel (`decide +kernel`, zero Mathlib imports on the checker chain). Across all `1,969` `P₅`-clean `Q₃` subgraphs (`80` `Aut(Q₃)` orbits: `24` pruned immediately by `8 · ub ≤ 1,698,693` and `56` surviving canonical roots), all 14 `Shard*.lean` modules certify every `B₅`-free clean `Q₄` assembly using depth-4 unpacked lookup tables, a pure-`Nat` `B₅` trie, and 2D `(XMin, XMax)` face bucketing.
5. **Symmetry, soundness, averaging, and separation (`HypercubeC10Turan/Geometry.lean`, `Sound.lean`, `Averaging.lean`, `Main.lean`)**:
   Bridges `SimpleGraph (QVert d)` to bitmask evaluators, establishes full `Aut(Q₄) = S₄ ⋉ (ℤ/2ℤ)⁴` invariance, lifts clean bounds to arbitrary `Q₄` subcubes via penalty `G_DIRTY = 486,807,195`, averages over all `OrientedSubcube 4 n`, and deduces all finite-`n`, `ε`-asymptotic, and `Filter.limsup` separation theorems.

## Building and Verification

Requires Lean `v4.35.0` (pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)):

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

## References

* Marko Pejić (2026), *On the Turán Density of `C₁₀` in the Hypercube*, [arXiv:2608.12237](https://arxiv.org/abs/2608.12237).
* Marston Conder (1993), *Hexagon-free subgraphs of hypercubes*, *Journal of Graph Theory* 17(4), 477–479 ([doi:10.1002/jgt.3190170405](https://doi.org/10.1002/jgt.3190170405)).
* Alexandr Grebennikov and João Pedro Marciano (2025), *`C₁₀` Has Positive Turán Density in the Hypercube*, *Journal of Graph Theory* 109(1), 31–34 ([doi:10.1002/jgt.23217](https://doi.org/10.1002/jgt.23217), [arXiv:2402.19409](https://arxiv.org/abs/2402.19409)).
* Maria Axenovich and Ryan Martin (2006), *A note on short cycles in a hypercube*, *Discrete Mathematics* 306(18), 2212–2218 ([doi:10.1016/j.disc.2006.05.008](https://doi.org/10.1016/j.disc.2006.05.008)).
* Fan R. K. Chung (1992), *Subgraphs of a hypercube containing no small even cycles*, *Journal of Graph Theory* 16(3), 273–286 ([doi:10.1002/jgt.3190160311](https://doi.org/10.1002/jgt.3190160311)).
* Rahil Baber (2012), *Turán densities of hypercubes*, [arXiv:1201.3587](https://arxiv.org/abs/1201.3587).

## License

MIT License — see [`LICENSE`](LICENSE).
