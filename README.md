# mathoverflow-345357

Lean 4 formalization resolving Question 1 (affirmatively) and Question 2 (negatively) of [MathOverflow 345357](https://mathoverflow.net/questions/345357) ("On NCR for finite dimensional algebras", asked by Mare on November 6, 2019) over every field `K` of arbitrary characteristic.

## Main results

The formalization sits in `namespace Mathoverflow345357` across [`Mathoverflow345357.lean`](Mathoverflow345357.lean) and six supporting modules in `Mathoverflow345357/` (`34,075` lines total, each strictly under `10,000` lines; `32` tactic-free public definitions and `17` universe-polymorphic exported theorems depending only on `propext`, `Classical.choice`, and `Quot.sound`), with a companion paper in [`paper/mathoverflow_345357.pdf`](paper/mathoverflow_345357.pdf):

- **Cartan determinant invariance** (`hasCartanDet_exists_unique`, `Mathoverflow345357/DefsAndCartan.lean#L942`): every finite-dimensional `K`-algebra has a uniquely determined integral Cartan determinant.
- **Self-injective cyclic Nakayama algebras and Question 1** (`truncatedPolynomial_isGreatAlgebra`, `cyclicNakayama_ncr_imp_pncr`, `cyclicNakayama_cartanDet_eq_stableMesh_minor`, `cyclicNakayama_isGreatAlgebra_iff`, `cyclicNakayama_isUnimodularGreatAlgebra_iff`, `question1_infinite_nontrivial_great_families`, `Mathoverflow345357.lean#L4370`--`#L4497`): `K[X]/(X^n)` is great and unimodularly great for all `n >= 1`; for `e >= 1` and `L >= 2`, `CyclicNakayamaAlgebra K e L` is great iff `e = 1`, `L = 2`, `L = 3`, `(e, L) = (2, 4)`, or `(e, L) = (3, 4)`, and unimodularly great iff `e = 1`, `L = 2`, `L = 3`, or `(e, L) = (2, 4)`, giving infinite non-local, non-commutative (and for `L = 3, e >= 3`, non-symmetric) great families answering Question 1 affirmatively.
- **Loewy-length-3 spectrum and sporadic counts** (`cyclicNakayama_loewyThree_cartanDet_spectrum`, `cyclicNakayama_sporadic_basicNCR_card`, `Mathoverflow345357.lean#L4573`--`#L4618`): exact `{0, 1, 2, 3}` Cartan-determinant distribution and `3 x 3` transfer-matrix basic NCR counts for `N_K(e, 3)`, together with exact counts `45` for `N_K(2, 4)` and `412` (with determinant `-1` non-NCRs) for `N_K(3, 4)`.
- **Brauer tree algebras and Question 2** (`brauerTreeAlgebra_isSymmetric_and_finrank`, `brauerTreeAlgebra_ncr_imp_pncr`, `brauerTreeAlgebra_isGreatAlgebra_iff`, `brauerTreeAlgebra_isUnimodularGreatAlgebra_iff`, `brauerTreeAlgebra_three_edges_mult_one`, `brauerStar_algEquiv_cyclicNakayama`, `brauerTreeAlgebra_sharp_finrank_thresholds`, `mathoverflow_345357`, `Mathoverflow345357.lean#L4672`--`#L5165`): for any finite ribbon Brauer tree `T` with `e` edges and exceptional multiplicity `m >= 1`, `BrauerTreeAlgebra K T` is great iff `e = 1`, `(e, m) = (2, 1)`, or `(e, m) = (3, 1)` (and unimodularly great iff `e = 1` or `(e, m) = (2, 1)`), with sharp dimension thresholds `6` in general (failing at dimension `7` for `(2, 2)`) and `13` for multiplicity `1` (failing at dimension `14` for `(4, 1)`), answering Question 2 negatively.

## Module layout

- `Mathoverflow345357/DefsAndCartan.lean` (`4,289` lines): public definitions, Cartan determinant existence and uniqueness, projective dimension, Schanuel's lemma, and split stable-tube engine.
- `Mathoverflow345357/StableTubeClassification.lean` (`4,470` lines): cyclic transfer-matrix determinant formula, complete algebraic tube classification, Loewy-3 spectrum, and sporadic counts.
- `Mathoverflow345357/MeshTubeEngine.lean` (`4,456` lines): Auslander--Reiten mesh data and Ferrers-staircase minimal left approximations.
- `Mathoverflow345357/CyclicNakayama.lean` (`3,744` lines): connected self-injective cyclic Nakayama algebras and `K[X]/(X^n)`.
- `Mathoverflow345357/BrauerTreeStructure.lean` (`6,074` lines): symmetric Frobenius Auslander--Reiten theory, Green walk, symmetric trace, and canonical string modules.
- `Mathoverflow345357/BrauerTreeKrause.lean` (`5,850` lines): Krause string order, Auslander--Reiten mesh maps, radical factorization, and Heller syzygy.
- `Mathoverflow345357.lean` (`5,192` lines): Brauer tree stable-tube assembly, star and line families, sharp dimension bounds, and exported main theorems.

## Build and verify

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Specification checking uses [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and [`comparator.json`](comparator.json).

## License

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
