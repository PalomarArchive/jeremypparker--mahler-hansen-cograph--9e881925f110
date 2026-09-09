# Literature searches for three sharp Hansen-cograph theorems

- Mahler search completed: 2026-08-24
- Face-count and full-flag searches completed: 2026-09-09

## Scope of the novelty claim

This report records the literature searches supporting the three
`original-proof` entries in `formalization.yaml`. The exact claims searched
for are the following. If `G` is a finite nonempty cograph and `H(G)` is the
Hansen polytope of its stable-set polytope, of dimension
`d = |V(G)| + 1`, then:

1. `vol(H(G)) vol(H(G)^polar) >= 4^d / d!`, with equality exactly when
   `G` is threshold;
2. `H(G)` has at least `3^d` nonempty faces, with equality exactly when
   `G` is threshold;
3. `H(G)` has at least `2^d d!` full flags, with equality exactly when
   `G` is threshold.

No earlier statement or proof of any of these exact all-cograph theorems was
located. The designation `original-proof` therefore means *first presented
here to the author's knowledge after the searches documented below*. It is
not an assertion that any literature search is exhaustive.

## Search method

The 2026-08-24 Mahler search used Google Scholar and publisher, DOI, arXiv,
thesis, and survey records. The 2026-09-09 extension searched arXiv, journal
and publisher sites, general scholarly web indexes, the reference lists and
forward-looking discussions in the closest papers, and recent results through
that date. Exact titles, abstracts, theorem statements, and relevant sections
were checked in the primary text wherever it was available.

The principal query families were:

- `"Hansen polytope" cograph Mahler`, `"Hansen polytopes" volume product`,
  `threshold graph Mahler Hansen polytope`;
- `"Hansen polytope" cograph "3^d"`, `"Hansen polytopes of cographs"`,
  `Kalai 3^d Hansen split cograph`;
- `"Hansen polytope" cograph "full flag"`, `"Hansen polytopes" flags
  threshold`, `Kalai flag conjecture Hansen`;
- combinations of `Hansen`, `Hanner`, `cograph`, `P4-free`, `split graph`,
  `threshold graph`, `unconditional`, `locally anti-blocking`, `twisted
  prism`, `C-body`, and `stable-set polytope`.

Negative search results were checked against broad surveys and recent papers,
but are used only as corroboration. The novelty assessment rests mainly on
the scopes of the closest positive results.

## Essential class distinctions

Three distinctions prevent superficially broader theorems from subsuming the
results formalized here.

### Hansen polytopes and graph models of Hanner polytopes are different constructions

The Hansen polytope used here is the twisted prism

`H(G) = conv(({1} x STAB(G)) union ({-1} x -STAB(G)))`.

It originates in Hansen's construction from independence systems.[^1] A
different line of work associates a graph to the coordinate structure of an
unconditional or Hanner polytope. Cographs occur in that second model as the
graphs encoding Hanner recursion. This does **not** imply that applying the
Hansen construction to a cograph produces a Hanner polytope. The exact
Hansen-specific theorem is instead

`H(G) is Hanner  <->  G is threshold`,

proved by Freij, Henze, Schmitt, and Ziegler.[^2]

This distinction also matters in Sanyal--Winter and Chor: the cograph attached
to an equality-case locally anti-blocking polytope encodes its Hanner
structure; it is not the input graph in the Hansen stable-set construction.

### Split graphs and cographs overlap only in the threshold graphs

Freij--Henze--Schmitt--Ziegler work with split graphs. Cographs are precisely
the graphs with no induced four-vertex path `P4`. Their Corollary 17 observes
that a split graph with no induced `P4` is threshold.[^2] Hence a graph that
is both split and cograph is threshold. The all-split theorem and the
all-cograph theorem are therefore not nested extensions of one another: their
intersection is exactly the already-sharp threshold family.

### Locally anti-blocking polytopes and Hansen twisted prisms are different classes

The stable-set polytope is anti-blocking, but taking its Hansen twisted prism
is not an operation that preserves the locally anti-blocking class. In the
standard terminology it is the `C`-body

`C(K) = conv((K x {1}) union (-K x {-1}))`.

Artstein-Avidan, Sadovsky, and Sanyal explicitly distinguish `C`-bodies from
locally anti-blocking bodies: the `C`-bodies are not in general locally
anti-blocking, although they share some structural properties. In their
interpolating family `C_lambda(K)`, the `lambda = 0` member is locally
anti-blocking while `lambda = 1` is the `C`-body.[^3] Consequently the recent
locally anti-blocking `3^d` and flag theorems do not automatically apply to
Hansen polytopes.

## Search 1: sharp Mahler bound

### Closest direct source: Freij--Henze--Schmitt--Ziegler (2013)

Theorem 8 proves that `H(G)` is Hanner exactly for threshold `G`.[^2] This is
the relevant equality-class background, since Hanner polytopes attain the
conjectured symmetric Mahler minimum. It does not prove that a nonthreshold
cograph has strictly larger Mahler volume, nor a Mahler lower bound for all
cographs.

Section 5 gives computer calculations, only through dimension 10, for the
special split-graph family obtained by adjoining a threshold graph to an
induced `P4`. It reports

`vol(H(G_d)) vol(H(G_d)^polar)
   = (4^d / d!) (1 + (d-4)! / d!)`

and says that the formula is expected in all dimensions.[^2] This is finite
experimental evidence, not an all-dimensional theorem. Moreover, the
retained induced `P4` puts this family outside the cographs.

### Other Hansen-polytope sources

- Hansen (1977) supplies the foundational independence-system construction
  and facet theory, not the cograph Mahler theorem.[^1]
- Sanyal--Werner--Ziegler (2009) use perfect-graph Hansen polytopes to study
  and refute stronger face/flag conjectures. They describe the examples as
  interesting for Mahler but prove no all-cograph volume-product result.[^4]
- Chappell's thesis studies twisted prisms and Hansen polytopes, including the
  two-level/perfect-graph relationship, but no cograph Mahler lower bound or
  threshold equality theorem was located.[^5]
- Aprile--Cevallos--Faenza prove a vertex--facet product inequality for
  Hansen polytopes. That is a face-number product, not the polar volume
  product.[^6]

### Hanner, unconditional, and general Mahler sources

Reisner's sharp unconditional result and the graph representation of
Hanner/CL spaces were screened carefully.[^7] They do not cover the
non-Hanner Hansen polytopes arising from nonthreshold cographs. Kim's local
minimality theorem near Hanner polytopes likewise does not state the discrete
all-cograph theorem.[^8]

The survey by Fradelizi, Meyer, and Zvavitch was checked as a broad account of
known Mahler cases; no Hansen-cograph result was located.[^9] The 2025 paper
of Faifman, Vernicos, and Walsh is particularly useful recent corroboration:
when discussing Hansen examples close to the Mahler and flag minima, it still
points specifically to the split-graph computations of Freij et al.[^10]

### Mahler assessment

No earlier proof or statement of the sharp Mahler inequality for every Hansen
polytope of a cograph, including the threshold equality characterization, was
located in the 2026-08-24 search.

## Search 2: sharp `3^d` face-count bound

### Closest direct source: the split-graph theorem

Freij--Henze--Schmitt--Ziegler is the decisive prior result. For a split graph
on `d-1` vertices, Theorem 15 proves

`s(H(G)) = 3^d + p_G(C,S)`,

where `p_G(C,S)` is a nonnegative combinatorial count. Corollary 17 sharpens
this to `s(H(G)) = 3^d + 16 l` and proves `l = 0` exactly for threshold
graphs.[^2]

Thus the inequality and equality statement were already known for **split**
graphs. They were not stated for cographs. By the class-intersection fact
above, the split result reaches the cograph class only on threshold graphs,
where equality was already known because `H(G)` is Hanner. It supplies no
inequality for nonthreshold cographs such as nonsplit disjoint-union/join
constructions.

### Recent broader `3^d` classes

Sanyal and Winter prove `s(P) >= 3^d` for every proper locally anti-blocking
polytope, with equality exactly for generalized Hanner polytopes; the paper
also gives the unconditional case.[^11] Chambers and Portnoy independently
prove the inequality for polytopes invariant under reflection in `d`
orthogonal hyperplanes, i.e. the unconditional setting.[^12]

Neither theorem states a result for Hansen polytopes of cographs. General
Hansen twisted prisms are `C`-bodies rather than locally anti-blocking bodies,
as explained above, and nonthreshold cograph Hansen polytopes are not Hanner
or unconditional merely because their input graphs are cographs.

The occurrence of cographs in Sanyal--Winter's equality proof does not close
this gap. Their graph `G_P` is reconstructed from two-dimensional coordinate
sections of a locally anti-blocking minimizer. Cograph structure there
characterizes a generalized Hanner polytope; it is not a theorem about the
Hansen polytope `H(G)` formed from `STAB(G)`.[^11]

### Older and recent status checks

Sanyal--Werner--Ziegler formulate the `3^d` conjecture and use Hansen
polytopes as examples, but their Hansen results refute stronger conjectures B
and C rather than proving conjecture A for all cographs.[^4] A recent 2026
paper on related reflexive Cayley/Hansen constructions still cites only the
split-graph result when stating what is known for Hansen polytopes.[^13]

### `3^d` assessment

No earlier proof or statement of the `3^d` nonempty-face bound for every
Hansen polytope of a cograph, with equality exactly for threshold graphs, was
located in the search completed 2026-09-09. The closest direct theorem is the
incomparable split-graph result of 2013; the closest broad modern theorem is
for a geometric class that does not contain general Hansen `C`-bodies.

## Search 3: sharp full-flag bound

### Closest direct Hansen evidence: finite computation for a special split family

Freij--Henze--Schmitt--Ziegler state Kalai's full-flag conjecture and examine
the same family `G_d = P4` with an appended threshold graph. A complete
computer enumeration for `d <= 10` gives

`ff(H(G_d)) = 2^d d! (1 + 4 (d-4)! / d!)`.

They explicitly call this experimental evidence and say they expect the
formula in all dimensions.[^2] They do not prove the flag conjecture for all
split graphs, all cographs, or even this special family in arbitrary
dimension. The examples again contain an induced `P4`, so are not cographs.

Sanyal--Werner--Ziegler study flag-vector conjectures and Hansen examples, but
their results concern stronger conjectures that fail. No `2^d d!` theorem
for the Hansen-cograph class was found there.[^4]

### Recent full-flag theorems for other geometric classes

Faifman--Vernicos--Walsh prove

`|Flags(P)| >= 2^d d!`

for unconditional polytopes. Their limiting argument does not retain a full
equality characterization, although they derive a necessary condition.[^10]

Chor subsequently proves the bound for all proper locally anti-blocking
polytopes and characterizes equality by generalized Hanner polytopes.[^14]
This is the closest broad theorem and was checked in full, including its
definition of locally anti-blocking and the role of cographs in its equality
proof. It does not mention Hansen polytopes. As with the `3^d` result, its
cograph is the coordinate-section graph of an equality-case polytope, not the
graph fed into Hansen's stable-set twisted prism. The `C`-body distinction
therefore remains decisive.

The 2025 Faifman--Vernicos--Walsh discussion of near-minimizers again points to
Freij et al.'s split-graph experiments rather than to an all-Hansen or
all-cograph flag theorem.[^10]

### Full-flag assessment

No earlier proof or statement of the `2^d d!` full-flag bound for every Hansen
polytope of a cograph, with equality exactly for threshold graphs, was located
in the search completed 2026-09-09. The closest Hansen-specific work is a
dimension-10 computation for a noncograph family. The strongest recent
theorems apply to unconditional or locally anti-blocking polytopes, not to
general Hansen twisted prisms.

## Search limitations and wording used in the metadata

The searches covered the obvious terminology, the direct citation network,
major relevant surveys, and publications/preprints visible through 2026-09-09.
They cannot rule out an uncatalogued result, a theorem phrased in substantially
different language, or an inaccessible source. For that reason the metadata
does not claim absolute priority. Each entry says only that no prior theorem
was located and that the proof is original to the author *to the author's
knowledge after the documented search*.

## Sources

[^1]: A. B. Hansen, “On a certain class of polytopes associated with independence systems,” *Mathematica Scandinavica* 41 (1977), 225–241. [doi:10.7146/math.scand.a-11716](https://doi.org/10.7146/math.scand.a-11716).

[^2]: R. Freij, M. Henze, M. W. Schmitt, and G. M. Ziegler, “Face Numbers of Centrally Symmetric Polytopes Produced from Split Graphs,” *Electronic Journal of Combinatorics* 20(2) (2013), P32. [doi:10.37236/3315](https://doi.org/10.37236/3315); [arXiv:1201.5790](https://arxiv.org/abs/1201.5790). Relevant portions: Theorem 8, Theorem 15, Corollary 17, and Section 5.

[^3]: S. Artstein-Avidan, S. Sadovsky, and R. Sanyal, “Geometric Inequalities for Anti-Blocking Bodies,” *Communications in Contemporary Mathematics* 25(3) (2023), 2150113. [doi:10.1142/S0219199721501133](https://doi.org/10.1142/S0219199721501133); [arXiv:2008.10394](https://arxiv.org/abs/2008.10394). Relevant portions: introduction §1.2 and the `C_lambda(K)` construction.

[^4]: R. Sanyal, A. Werner, and G. M. Ziegler, “On Kalai's Conjectures Concerning Centrally Symmetric Polytopes,” *Discrete & Computational Geometry* 41 (2009), 183–198. [doi:10.1007/s00454-008-9104-8](https://doi.org/10.1007/s00454-008-9104-8); [arXiv:0708.3661](https://arxiv.org/abs/0708.3661). Relevant portion: Section 5.

[^5]: T. Chappell, *Twisted Prisms of Order Polytopes*, master's thesis, Freie Universität Berlin, 2015.

[^6]: M. Aprile, A. Cevallos, and Y. Faenza, “On 2-Level Polytopes Arising in Combinatorial Settings,” *SIAM Journal on Discrete Mathematics* 32(3) (2018), 1857–1886. [doi:10.1137/17M1116684](https://doi.org/10.1137/17M1116684).

[^7]: S. Reisner, “Minimal Volume-Product in Banach Spaces with a 1-Unconditional Basis,” *Journal of the London Mathematical Society* s2-36(1) (1987), 126–136, [doi:10.1112/jlms/s2-36.1.126](https://doi.org/10.1112/jlms/s2-36.1.126); and “Certain Banach Spaces Associated with Graphs and CL-Spaces with 1-Unconditional Bases,” *Journal of the London Mathematical Society* s2-43(1) (1991), 137–148, [doi:10.1112/jlms/s2-43.1.137](https://doi.org/10.1112/jlms/s2-43.1.137).

[^8]: J. Kim, “Minimal volume product near Hanner polytopes,” *Journal of Functional Analysis* 266 (2014), 2360–2402. [doi:10.1016/j.jfa.2013.08.008](https://doi.org/10.1016/j.jfa.2013.08.008).

[^9]: M. Fradelizi, M. Meyer, and A. Zvavitch, “Volume Product,” 2023. [arXiv:2301.06131](https://arxiv.org/abs/2301.06131).

[^10]: D. Faifman, C. Vernicos, and C. Walsh, “Volume growth of Funk geometry and the flags of polytopes,” *Geometry & Topology* 29 (2025), 3773–3811. [doi:10.2140/gt.2025.29.3773](https://doi.org/10.2140/gt.2025.29.3773); [arXiv:2306.09268](https://arxiv.org/abs/2306.09268). Relevant portions: Corollary 1.4 and §10.

[^11]: R. Sanyal and M. Winter, “Kalai's `3^d` conjecture for unconditional and locally anti-blocking polytopes,” *Proceedings of the American Mathematical Society* 153(1) (2025), 279–290. [doi:10.1090/proc/16909](https://doi.org/10.1090/proc/16909); [arXiv:2308.02909](https://arxiv.org/abs/2308.02909). Relevant portions: Theorems 3 and 4 and the minimizer graph in §4.

[^12]: G. R. Chambers and E. Portnoy, “A Note on Kalai's `3^d` Conjecture,” *Electronic Journal of Combinatorics* 33(3) (2026), P3.24. [doi:10.37236/13956](https://doi.org/10.37236/13956); [arXiv:2211.09215](https://arxiv.org/abs/2211.09215).

[^13]: A. Mori, K. Mori, and H. Ohsugi, “Facet Numbers of Non-Centrally Symmetric Reflexive Polytopes Arising from Posets,” *Discrete & Computational Geometry* (2026). [doi:10.1007/s00454-026-00879-x](https://doi.org/10.1007/s00454-026-00879-x).

[^14]: A. Chor, “Kalai's flag conjecture for locally anti-blocking polytopes,” preprint, 2025. [arXiv:2507.22284](https://arxiv.org/abs/2507.22284). Relevant portion: Theorem 1.4 and the equality proof.
