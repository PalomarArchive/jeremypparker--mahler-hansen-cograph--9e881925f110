# Literature search for the Hansen-cograph Mahler theorem

Search date: 2026-08-24

## Claim investigated

For every finite cograph G, the normalized Mahler volume of its Hansen
polytope is at least 1, with equality if and only if G is a threshold graph.

Equivalently, in dimension $n = |V(G)| + 1$,

$$
    \mathrm{vol}(H(G)) \mathrm{vol}(H(G)°) >= 4^n / n!,
$$

with equality exactly for threshold graphs.

## Search strategy

Google scholar was searched for combinations of the following terms:

- "Hansen polytope" cograph Mahler
- "Hansen polytopes" cographs Mahler
- "Hansen polytope" "Mahler conjecture"
- "Hansen polytopes" "volume product"
- cograph "Mahler conjecture" Hansen
- threshold graph Mahler Hansen polytope
- "Hansen polytope" "Hanner polytope" cograph
- "Hansen polytopes of cographs"

## Closest prior work
### Freij–Henze–Schmitt–Ziegler (2013)

Ragnar Freij, Matthias Henze, Moritz W. Schmitt and Günter M. Ziegler, Face numbers of centrally symmetric polytopes produced from split graphs, Electronic Journal of Combinatorics 20(2) (2013), #P32, doi:10.37236/3315.

This is the closest prior source located.

The paper studies Hansen polytopes associated with split graphs and contains two results or discussions especially relevant to the present search.

Hanner characterization

Its Theorem 8 proves

$$
H(G)\text{ is a Hanner polytope}
\quad\Longleftrightarrow\quad
G\text{ is a threshold graph}.
$$

This is closely related to the equality case in the present formalization because Hanner polytopes have the conjecturally minimal symmetric Mahler volume.

It does not, however, establish that every non-threshold cograph has strictly larger Mahler volume, nor does it prove a Mahler lower bound for all cographs. The implication

$$
H(G)\text{ not Hanner}
$$

does not by itself give a strict Mahler inequality.

Experimental Mahler-volume calculations

Section 5 is explicitly devoted to experimental results on related conjectures.

For a special family of split graphs built from an induced $P_4$ together with a threshold graph, the authors report computer calculations in dimensions up to 10 and give the formula

$$
\frac{4^d}{d!}
\left(
1+\frac{(d-4)!}{d!}
\right).
$$

They state that they expect the displayed formulas to hold in all relevant dimensions.

This is computational evidence rather than an all-dimensional proof.

Moreover, the family is built from $P_4$ and retains an induced $P_4$. It therefore lies outside the cograph class. Consequently these calculations neither state nor prove the theorem formalized in this repository.

#### Assessment

This paper supplies important background and a result used to understand the equality class, but no statement or proof of the all-cograph Mahler theorem was found in it.

### Sanyal–Werner–Ziegler (2009)

Raman Sanyal, Axel Werner and Günter M. Ziegler, On Kalai's Conjectures Concerning Centrally Symmetric Polytopes, Discrete & Computational Geometry 41 (2009), 183–198, doi:10.1007/s00454-008-9104-8.

This paper studies centrally symmetric polytopes obtained from graphs, including Hansen polytopes associated with perfect and self-complementary graphs. Its primary concerns are Kalai-type face and flag conjectures.

Hansen polytopes also appear as examples of centrally symmetric polytopes whose behavior is close to that of cubes/Hanner polytopes, making the paper relevant to the surrounding Mahler context.

No theorem asserting the symmetric Mahler inequality for Hansen polytopes of all cographs, and no cograph/threshold equality theorem of the form investigated here, was located.

### Faifman–Vernicos–Walsh (2025)

Dmitry Faifman, Constantin Vernicos and Cormac Walsh, Volume growth of Funk geometry and the flags of polytopes, Geometry & Topology 29 (2025), 3773–3811, doi:10.2140/gt.2025.29.3773 .

This is useful because it is recent literature that simultaneously engages with:

the Mahler conjecture;
Hanner polytopes;
combinatorial extremal questions for polytopes; and
Hansen polytopes.

The paper develops a Funk-geometric framework interpolating between Mahler-type volume questions and flag-enumeration questions.

In its discussion of examples close to Hanner polytopes, it explicitly refers to Hansen polytopes of split graphs and cites Freij–Henze–Schmitt–Ziegler . The authors describe those examples as being only slightly worse than Hanner polytopes with respect to several extremal conjectures, including the Mahler conjecture.

No all-cograph Hansen-polytope Mahler theorem is stated there. In particular, this recent discussion still points back to the split-graph work of Freij et al. rather than citing a theorem establishing the cograph result investigated here.

This is not proof that no such result exists elsewhere, but it is useful corroborating evidence about the state of the directly related literature as of 2025.

## Other literature specifically concerning Hansen polytopes
### Hansen (1977)

A. B. Hansen, On a certain class of polytopes associated with independence systems, Mathematica Scandinavica 41 (1977), 225–241, doi:10.7146/math.scand.a-11716 .

This is foundational literature for the graph/independence-system construction underlying Hansen polytopes.

It predates the modern formulation of the result investigated here and does not contain the all-cograph Mahler inequality with threshold equality characterization.

It is relevant as the origin of the polytope construction, not as a source of the principal theorem.

### Chappell (2015)

Thomas Chappell, Twisted Prisms of Order Polytopes, Master's thesis, Freie Universität Berlin, 2015 .

The thesis studies twisted prisms and includes a chapter on Hansen polytopes, viewed as twisted prisms of independent-set polytopes.

A principal result in that discussion is:

$$
H(G)\text{ is two-level}
\quad\Longleftrightarrow\quad
G\text{ is perfect}.
$$

The thesis discusses Hanner and weak-Hanner phenomena and mentions the Mahler conjecture as motivation for studying such classes.

However:

no result for cographs was located;
no threshold-graph equality characterization of Mahler volume was located;
no Mahler-volume lower bound for Hansen polytopes was located.

Thus the thesis is directly relevant Hansen-polytope background, but does not contain the theorem investigated here.

### Aprile–Cevallos–Faenza (2018)

Manuel Aprile, Alfonso Cevallos and Yuri Faenza, On 2-Level Polytopes Arising in Combinatorial Settings, SIAM Journal on Discrete Mathematics 32(3) (2018), 1857–1886, doi:10.1137/17M1116684 .

This paper contains a section specifically on Hansen polytopes and proves an extremal inequality for them.

For a (d)-dimensional Hansen polytope in the class considered, the relevant quantity is

$$
f_0(P) f_{d-1}(P),
$$

the product of the number of vertices and number of facets. The authors prove a bound of the form

$$
f_0(P)f_{d-1}(P)\le d,2^{d+1},
$$

with an equality characterization for the corresponding extremal graph cases.

This result can appear superficially close to the present theorem because it:

concerns Hansen polytopes;
is an extremal product inequality; and
has an equality characterization.

It is nevertheless a different invariant. It concerns face numbers, not

$$
\operatorname{vol}(P)\operatorname{vol}(P^\circ).
$$

No Mahler-volume theorem for all cographs was located in the paper.

### Aprile (2018 thesis)

Manuel Francesco Aprile, On some problems related to 2-level polytopes, PhD thesis no. 9025, EPFL, 2018 .

The thesis contains the same Hansen-polytope line of work as the Aprile–Cevallos–Faenza paper. In particular, it gives the vertex/facet product inequality for Hansen polytopes of perfect graphs.

The thesis itself identifies the relevant chapter as joint work with Cevallos and Faenza that appeared, with modifications, in the associated publications. It should therefore not be regarded as independent evidence for a different Mahler result.

No occurrence of a Mahler-volume theorem for Hansen polytopes of cographs was located.

## Hanner-polytope and cograph literature screened for possible overlap
### Reisner (1987)

Shlomo Reisner, Minimal Volume-Product in Banach Spaces with a 1-Unconditional Basis, Journal of the London Mathematical Society s2-36(1) (1987), 126–136, doi:10.1112/jlms/s2-36.1.126 .

This is an important source for the symmetric Mahler problem in the unconditional setting. It establishes the sharp volume-product result for the relevant unconditional class, with Hanner-type extremizers.

The present theorem is not an immediate instance of that result: Hansen polytopes of arbitrary cographs are not thereby shown to be unconditional or Hanner.

In particular, Freij et al.  show that, within the Hansen-polytope construction, being Hanner is equivalent to the graph being threshold. The present theorem applies to the larger cograph class and requires a separate argument for its non-Hanner members.

No result specifically asserting the Hansen-cograph theorem was located in Reisner's paper.

### Reisner (1991)

Shlomo Reisner, Certain Banach Spaces Associated with Graphs and CL-Spaces with 1-Unconditional Bases, Journal of the London Mathematical Society s2-43(1) (1991), 137–148, doi:10.1112/jlms/s2-43.1.137 .

Graph descriptions of Hanner/CL-type spaces can lead to cographs or (P_4)-free graph conditions.
However, the graph associated with a Hanner body in this line of work is a representation of the body's recursive unconditional structure. It is not the Hansen construction obtained by taking the twisted prism of the stable-set polytope of the same graph.

Accordingly, a correspondence between cographs and Hanner polytopes in this representation does not imply

$$
G\text{ cograph}\Longrightarrow H(G)\text{ Hanner}.
$$

Indeed, the latter implication would contradict the sharper Hansen-specific characterization in Freij et al. , where (H(G)) is Hanner exactly for threshold graphs.

No prior statement of the theorem investigated here was located in this source.

### Kim (2014)

Jaegil Kim, Minimal volume product near Hanner polytopes, Journal of Functional Analysis 266 (2014), 2360–2402, doi:10.1016/j.jfa.2013.08.008 .

Kim studies local minimality of the volume product around Hanner polytopes in Banach–Mazur distance.

The paper also uses graph representations of standard Hanner polytopes, making it relevant to searches involving the terms cograph, P4, Hanner, and Mahler.

Again, these graphs encode Hanner polytopes and should not be confused with the graph input to the Hansen stable-set-polytope construction.

The paper does not state a Mahler theorem for Hansen polytopes of all cographs.

### Kincses (2016)

János Kincses, On the Helly Dimension of Hanner Polytopes, in Convexity and Discrete Geometry Including Graph Theory, Springer Proceedings in Mathematics & Statistics 148 (2016), 145–154, doi:10.1007/978-3-319-28186-5_12 .

This paper concerns the Helly dimension of Hanner polytopes and related sums.

It was screened because searches for "Hansen polytope" frequently produce false positives involving the similarly named Hanner class.

No Hansen-polytope, cograph Mahler-volume, or threshold-equality result relevant to the present theorem was located. It is therefore considered a terminology-related false positive rather than close prior work.

## Other Mahler-volume literature screened
### Alexander–Fradelizi–García-Lirola–Zvavitch (2021)

Matthew Alexander, Matthieu Fradelizi, Luis C. García-Lirola and Artem Zvavitch, Geometry and volume product of finite dimensional Lipschitz-free spaces, Journal of Functional Analysis 280(4) (2021), 108849, doi:10.1016/j.jfa.2020.108849 .

This paper studies Mahler volume products of polytopes associated with finite metric spaces.

Its main convex bodies are unit balls of finite-dimensional Lipschitz-free spaces. It also discusses Hanner bodies and Hansen–Lima terminology.

These are not Hansen polytopes obtained as twisted prisms of graph stable-set polytopes.

No result establishing the all-cograph Hansen-polytope theorem was located.

The paper is recorded because searches combining Hansen, Hanner, graphs/finite structures, and volume product can return it, and the terminological distinction is important.

### Fradelizi–Meyer–Zvavitch (2023)

Matthieu Fradelizi, Mathieu Meyer and Artem Zvavitch, Volume Product, arXiv:2301.06131 .

This survey covers the Mahler volume-product problem, known special cases, Hanner polytopes, unconditional bodies, local minimality results, and related developments.

It was checked as a broad survey capable of revealing standard or well-known prior results omitted from searches narrowly focused on Hansen polytopes.

No discussion of Hansen polytopes or a Mahler theorem for cographs was located in the survey.

This negative result is not by itself evidence of priority, but it supports the conclusion that the theorem investigated here is not a standard named result in the general Mahler literature.

## Conclusion and limitation

No previous statement or proof of the exact all-cograph theorem above
was located in this search.

Accordingly, this repository records the theorem as an `original-proof`
in its Palomar metadata. This is a priority claim only to the extent
supported by the search described above: it means that no prior result
was found and that the theorem is first presented here to the author's
knowledge. It is not a claim that the literature search is exhaustive.