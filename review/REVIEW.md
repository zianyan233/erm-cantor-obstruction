# Independent internal proof review

This review concerns the frozen candidate identified below. The release
retains its Lean sources and verification scripts byte for byte. The
manuscript and description have been edited to identify the source
question more precisely and to spell out the quantifier order of the
lower bound. The additional [type inspection](extract.lean) and
[its output](extract.txt) are supplied here. This is a reproducibility
and scope check, not journal peer review.

## Frozen candidate 962b8ebad07cd451776c1f41541cefbc3b8c08c088a01e68ffe256a484e81525

Internal adversarial check: PASS, with the scope below. Official NeurIPS
paper sha256 ec0cd182fd4343fcb0e858a993e7c279a985a6337ef5850e8f32b1e14a261b86.
Read pp. 2–4 and Appendix A p.13 against the frozen types and manuscript.
The intended target is the qualitative, unnumbered question, not the
paper's Question 1 on rates. Definition 2 and Remark 1 put the ERM choice
inside the distribution quantifier. A varying violation for infinitely many
sizes can be diagonalized since the rules are arbitrary sequences. This
does not give common constants across P or a common speed across all laws.

1. The source assumes universal measurability on p.2 and minimization on
all samples in Definition 8. Current formal types regularRule, rulesFor,
Minimizes, approximate and Universal (separate extract.txt) impose exactly
these requirements using tuple data. The infimum need not be attained.
An n=0 rule is harmless when H is nonempty; no conclusions about
existence in arbitrary spaces follow from a vacuous universal quantifier.
For nonempty H and nonempty X in the Borel case, selection yields a
baseline for every n; even for X empty a constant map suffices.
2. The general criterion isn't claiming the Cantor equivalence without
joint Borel evaluation. It requires the source expectations to exist.
The tilt ensures completion-measurability under each finite list of
tests via an equivalent realizable law, without presuming jointly
measurable evaluation. A universal output rule may be pulled back along
a fixed-coordinate insertion using pushforward of finite measures.
The countable maximizing domain and Fubini ignore only measurable
null sets, not the whole union of all charts. A bad law fails for an
actual rule; arbitrary outer-measure projection is not used as if
it implied a selector.
3. In the Borel proof, universal selection uses a single branch
construction on actual cylinders, not measure-dependent hulls.
Only finite battery conditions and integer scores require selection;
all-compact disagreement is not fed to a Borel selection lemma.
Joint measurability also implies that universally measurable parameter
selections yield universally measurable prediction maps with a test
feature as an extra coordinate, by pullback and product composition.
The score has one bit of tie-breaking and cannot sacrifice a training
mistake, even on inconsistent inputs.
4. Hahn and tensor steps use domination by one probability, which is
sufficient for countable additivity of setwise ultralimits. Countable
test families supply measurable union events. A fixed plan is chosen on
each positive compact tuple set; the limit passes through this closed
relation, not the classifiers. The selector depends on the anchors only,
so varying a transversal does not vary the selected classifier.
5. Collapse = first one law with a teacher, then each strict subunit
lower envelope, then one learner, then all positive n. This is not
exact prescribed equality, a universal bad learner for every envelope,
or every rule failing. The Cantor-law construction is diffuse with
constant label, although these two refinements are not separate fields
of Collapse. A learned all-ones tie can succeed in the source's Example 5;
the paper correctly states that this example admits a bad ERM rather
than that all ties fail.

25 entries including SHA256SUMS; all hashes matched. Freshly extracted
offline replay 23.760s exit 0, exact.json and 188 axiom probes identical.
Second independent run with the missing two pinned Mathlib modules both
separately compiled after comparing source blob IDs to HEAD 0df444a3:
six units with warnings-as-errors (2.781,2.859,2.511,2.594,2.590,2.732 s)
and final driver exit 0, fresh outputs byte-identical. Extra Lean type
inspections in extract.txt. No release or priority adjudication here.
