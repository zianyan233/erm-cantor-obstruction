# A Cantor Obstruction to Universal Learning by Empirical Risk Minimization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25144032.svg)](https://doi.org/10.5281/zenodo.25144032)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · [Preprint](paper/main.pdf) · [Source](paper/main.tex) · [Proof audit](AUDIT.md) · [Independent check](review/REVIEW.md)

When does **every** empirical risk minimizer learn every fixed realizable distribution? Hanneke and Xu put the qualitative question this way on [page 4 of their NeurIPS 2024 paper](https://proceedings.neurips.cc/paper_files/paper/2024/file/d2e48b68e0b91f8b1c2ac8acb929c5e5-Paper-Conference.pdf#page=4):

> We leave it an open question whether there exists a nice characterization that determines the universal learnability by ERM.

This is the unnumbered question just before §1.2, not their Question 1 on rates. A successful choice of tie break is not enough: the learning property must hold for every universally measurable empirical minimizer.

## Main theorem

For a jointly Borel family of binary classifiers with a nonempty standard Borel parameter space and Polish inputs, failure is equivalent to the following obstruction:

> On a copy of Cantor space one teacher gives a constant bit. Given any nonempty finite set of anchors and any disjoint compact subset of that copy, some classifier keeps the bit on the anchors and flips it on the whole compact subset.

If learning fails, there is **one fixed distribution** with a genuine target such that, for every prescribed sequence $0 \le r_n < 1$, an ERM chosen for that sequence has expected error **at least** $r_n$ at every $n \ge 1$. This is a lower bound, not a claim of equality. It does not say that every tie break fails.

For arbitrary measurable spaces the paper gives a separate necessary and sufficient finite-test condition retaining measurable interpolation. This criterion assumes that the source expectations are well-defined. It does not assume Borel parametrization or the existence of a measurable maximum-risk choice. An outer-measure envelope variant is proved separately.

## Read or reproduce

- [Classification for Borel families](lean/AnchorPattern/Selectors.lean#L384) and [prescribed lower bounds on expected error](lean/AnchorPattern/Arbitrary.lean#L564).
- [Measurable-space criterion](lean/AnchorPattern/Arbitrary.lean#L485) and [outer-envelope variant](lean/AnchorPattern/Charges.lean#L468).
- [Exact finite checks](verification/exact.py), [expected report](verification/exact.json), [kernel dependencies](verification/axioms.txt).

With Python 3, Lean 4.33.1 and the pinned Mathlib checkout:

```sh
(cd lean && lake exe cache get)
bash verification/replay.sh
```

The script first runs the exact finite checks, then builds the six Lean modules and probes all 188 named lemmas and theorems. It rejects any dependency outside the standard three axioms and compares both reports with the archived outputs. With a configured Lean 4.33.1 environment and an absolute `LEAN_PATH` for the pinned Mathlib and its dependencies, the offline alternative `bash verification/replay.sh --local` rebuilds the six project modules sequentially in a fresh directory. The finite checks are stress tests, not evidence in place of the infinite proof.

The preprint is not a conference publication. The named conference is the source of the open question. See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
