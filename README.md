# Partial Results on DeLaVina WOWII Conjecture 189

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/wow189-even-distance-traceability
- **License:** Apache-2.0

## Build and Check

```bash
lake build
lake build Wow189Traceability.Verify
lake build Wow189Traceability.Sanity
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library). The optional audit modules `Wow189Traceability.Verify` (299 explicitly listed declarations) and `Wow189Traceability.Sanity` (50 theorems: 26 concrete non-vacuity witnesses, 20 positive tests, and 4 negative tests) build via the commands above. To run the Palomar `Challenge`/`Solution` kernel equivalence check locally, invoke the external Palomar `comparator` binary against `comparator.json` in this directory (for example, `comparator comparator.json`, comparing the `Challenge` and `Solution` targets configured in `comparator.json`). Computational benchmarks and profile checks accompany the manuscript (companion page and archive at https://mathdiscoveries.org/results/wow189-even-distance-traceability).

## Scope and Prior Work

Conjecture 189 of DeLaViña's *Written on the Wall II* remains open in general, and no novelty claim is made for any result. The 26 compared theorems are numbered `T1–T24, T26, T27` matching `Challenge.lean` (label `25` is unused). All proofs live under `Wow189Traceability/` (`Solution.lean`) with `0 sorry`, `0 native_decide`, and standard axioms `{propext, Quot.sound, Classical.choice}` only; `Challenge.lean` intentionally holds 26 `sorry` placeholders for the Palomar Comparator interface.

The grouping below is disjoint and totals `2 + 10 + 2 + 6 + 6 = 26`, matching the companion paper. Relative to Easwar and Johari (`arXiv:2609.11719`, read in full; Theorem B covers (1) `diam(G) <= 2` [Theorem 2.3], (2) `n <= 2 sigma(G) + 2` [Lemma 2.5 and Theorem 4.1], (3) `n = 2 sigma(G) + 3` with `G` 2-connected [Theorem 4.2], and (4) `G` having a cut vertex [Theorem 5.11]):

- **Recover Easwar–Johari (2):** `T1` (`diam <= 2`, Theorem 2.3) and `T22` (cut vertex, Theorem 5.11).
- **Corollaries of Easwar–Johari Theorem B (10):** `T2, T5, T8, T9, T10, T11, T15, T21` follow in a few lines, together with `T3` (triangle-free graphs: bipartite, or the nonbipartite exceptions `C_5, C_7`) and `T4` (finite `C_4`-free class: `sigma <= 2`, `n <= 9`; an exhaustive census logged in the companion archive finds 11 isomorphism classes, all with `n <= 7`), which reduce via Theorem B.
- **Classical criteria plus cut-vertex or even-distance arguments (2):** `T6` (Chvátal–Erdős independence-connectivity criterion on 2-connected graphs plus Easwar–Johari Theorem 5.11 for cut vertices) and `T12` (Ore-type longest-path argument combined with the even-distance bound at the `n - 2` boundary).
- **Short counting, direct transfer, or one-step alternative reduction (6):** `T13, T14, T24` admit short derivations by Easwar–Johari's path-position counting, `T27` is a direct `sigma`-regular boundary count, `T26` (a bare odd cycle spans `G`) is a direct forward-and-backward transfer argument along the cycle, and `T19` (`diam <= 5`) admits a one-step alternative mathematical derivation from `T20` (in this Lean package, `Wow189Traceability/Geodesic/M023.lean` proves `T19` directly by excluding a six-edge geodesic and `Wow189Traceability/Cases/C20.lean` invokes `T19` to prove `T20`).
- **No checked derivation in the logged searches (6):** `T7` (`n <= 2 sigma(G) + 1 + min(delta(G), floor((sigma(G) + 1) / 2))`), `T18`, `T20`, and `T23`, plus `T16` and `T17` (for which longer elementary proof sketches have been proposed but remain unchecked). Against all four parts of Easwar–Johari Theorem B, `T7` contains `n <= 2 sigma(G) + 2` when `min(delta(G), floor((sigma(G) + 1) / 2)) >= 1`, contains `n = 2 sigma(G) + 3` when `>= 2`, and goes strictly beyond Theorem B on 2-connected graphs of diameter `>= 3` with `n >= 2 sigma(G) + 4`, which its bound permits only when `delta(G) >= 3` and `sigma(G) >= 5` (`min(delta(G), floor((sigma(G) + 1) / 2)) >= 3`, hence `n >= 14`). Verified computationally in the companion archive (not formalized in Lean), the 5-regular circulant `C_14(1,6,7)` (`C_7[K_2]`) meets `T7` with equality outside all four parts of Theorem B (and also satisfies `T6` with `alpha = 3`, as well as `T13`, `T14`, and `T24`), and the 16-vertex 6-cycle blow-up `H_16` (bag sizes `(2,3,3,3,2,3)`, empty even bags, clique odd bags, complete consecutive joins) meets both the even-distance hypothesis and `T7` with equality while simultaneously escaping Theorem B, Chvátal–Erdős (`alpha = 7 > kappa + 1 = 5`), and Bondy–Chvátal traceability closure (`max nonedge degree sum = 14 < n - 1`; the construction was suggested by an AI referee of an earlier draft, and no novelty claim is made for it). Computational verification of Conjecture 189 across all 11,989,763 connected graph isomorphism classes on `2 <= n <= 10` vertices is recorded in Christian Rolando (2026, `https://doi.org/10.5281/zenodo.24662163`, Proposition 3(1); logged in the accompanying literature search archive). Additional background and disambiguation references:

- Google DeepMind (2025; WOWII Conjecture 189 specification added October 23, 2026), *Formal Conjectures*, `https://github.com/google-deepmind/formal-conjectures` (Lean 4 statement of WOWII Conjecture 189 as an open target; no proof is taken from it).
- E. DeLaViña (2007), *Some history of the development of graffiti*, DIMACS vol. 69, pp. 81-118, `https://doi.org/10.1090/dimacs/069/06`.
- Ø. Ore (1960), *Note on Hamilton circuits*, `https://doi.org/10.2307/2308928`.
- V. Chvátal and P. Erdős (1972), *A note on Hamiltonian circuits*, `https://doi.org/10.1016/0012-365X(72)90079-9`.
- L. Pósa (1976), *Hamiltonian circuits in random graphs*, `https://doi.org/10.1016/0012-365X(76)90068-6`.
- J. A. Bondy and V. Chvátal (1976), *A method in graph theory*, `https://doi.org/10.1016/0012-365X(76)90078-9`.
- R. Diestel (2017), *Graph Theory* (5th ed.), `https://doi.org/10.1007/978-3-662-53622-3`.
- M. Roucairol and T. Cazenave (2024), *Refutation of spectral graph theory conjectures with search algorithms*, `https://arxiv.org/abs/2409.18626` (disambiguation only: Fajtlowicz's Graffiti 189, not WOWII Conjecture 189).
- S. Mukwembi (2013), *Minimum degree, leaf number and traceability*, Czechoslovak Math. J. 63(2), 539-545, `https://doi.org/10.1007/s10587-013-0036-y` (distinct Graffiti.pc leaf-number variant; companion archive).
- P. Mafuta (2023), *Connected domination number and traceable graphs*, `https://doi.org/10.47443/ejm.2023.027` (distinct connected-domination variant; companion archive).

## Prior Work and Antecedents

- **Rohun Easwar and Shaurya Johari**, *"Conditions for traceability under a bound on the size of even-distance sets"* (`https://arxiv.org/abs/2609.11719`) — Read in full. Theorem B proves Conjecture 189 for diameter at most 2 (Theorem 2.3), n <= 2 sigma + 2 (Lemma 2.5 and Theorem 4.1), 2-connected graphs with n = 2 sigma + 3 (Theorem 4.2), and graphs with a cut vertex (Theorem 5.11). T1 and T22 recover Theorems 2.3 and 5.11; T2, T5, T8, T9, T10, T11, T15, and T21 follow from Theorem B in a few lines; T7 gives an order-degree threshold reaching beyond Theorem B on 2-connected graphs of diameter >= 3 with n >= 2 sigma + 4 (permitted only when delta >= 3 and sigma >= 5, n >= 14; illustrated computationally in the companion archive by C_14(1,6,7), which also satisfies T6, and by the 16-vertex 6-cycle blow-up H_16, which meets both the even-distance hypothesis and T7 with equality while escaping Theorem B, Chvatal-Erdos, and Bondy-Chvatal traceability closure).
- **Christian Rolando**, *"A 17-vertex counterexample to Graffiti conjecture 72, and computational checks of four open WOWII conjectures"* (`https://doi.org/10.5281/zenodo.24662163`) — Read in full and recorded in the accompanying literature search archive. Proposition 3(1) exhaustively verifies Conjecture 189 across all 11,989,763 connected graph isomorphism classes on 2 <= n <= 10 vertices and Section 4 confirms Conjecture 189 remains open.
- **Google DeepMind** (2025), *"Formal Conjectures: Written on the Wall II Conjecture 189 specification"* ((external online repository)) — Lean 4 statement of Written on the Wall II Conjecture 189 as an open formalization target; no proof or lemma is taken from it.
- **Ermelinda DeLaViña** (2007), *"Some history of the development of graffiti"* (`https://doi.org/10.1090/dimacs/069/06`) — Historical survey of Graffiti and Graffiti.pc conjectures.
- **Øystein Ore** (1960), *"Note on Hamilton circuits"* (`https://doi.org/10.2307/2308928`) — Classical degree-sum condition for Hamiltonicity and traceability.
- **Václav Chvátal and Paul Erdős** (1972), *"A note on Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(72)90079-9`) — Classical connectivity-independence traceability criterion (alpha(G) <= kappa(G) + 1) contextualizing T6 alongside Easwar-Johari Theorem 5.11.
- **Lajos Pósa** (1976), *"Hamiltonian circuits in random graphs"* (`https://doi.org/10.1016/0012-365X(76)90068-6`) — Classical path-rotation operation.
- **J. A. Bondy and Václav Chvátal** (1976), *"A method in graph theory"* (`https://doi.org/10.1016/0012-365X(76)90078-9`) — Classical degree-sum closure technique.
- **Reinhard Diestel** (2017), *"Graph Theory (5th ed.)"* (`https://doi.org/10.1007/978-3-662-53622-3`) — Standard textbook reference for graph connectivity and Hamiltonian paths.
- **Milo Roucairol and Tristan Cazenave** (2024), *"Refutation of spectral graph theory conjectures with search algorithms"* (`https://arxiv.org/abs/2409.18626`) (`arXiv:2409.18626`) — Cited solely for disambiguation: its Table 1 entry '189 R' refers to Fajtlowicz's original Graffiti, not DeLaViña's Written on the Wall II Conjecture 189.
- **Simon Mukwembi** (2013), *"Minimum degree, leaf number and traceability"* (`https://doi.org/10.1007/s10587-013-0036-y`) — Distinct Graffiti.pc traceability variant logged in the accompanying literature search archive: treats minimum degree vs. spanning-tree leaf number rather than even-distance counts.
- **P. Mafuta** (2023), *"Connected domination number and traceable graphs"* (`https://doi.org/10.47443/ejm.2023.027`) — Distinct Graffiti.pc traceability variant logged in the accompanying literature search archive: treats connected domination bounds rather than even-distance counts.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
