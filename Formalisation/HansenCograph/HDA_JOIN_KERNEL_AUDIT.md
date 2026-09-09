# Cograph HDA join-kernel audit and next formal target

This is a mathematical design/audit note.  It is deliberately separate from
the active Lean build targets.  In particular, it does **not** certify the
currently edited Lean declarations: only a successful build followed by the
narrow provenance command can do that.

## The scalar join kernel

For a graph `G` on `n` vertices and `S ⊆ V(G)`, put

```
w_G(S) = nu(G[S]) nu(G[S^c]),
d_G[i] = sum_(|S|=i) w_G(S),
Q_n(d)(x) = sum_i d[i] x^i (1-x)^(n-i) / (i! (n-i)!).
```

Thus `q_G = Q_n(d_G)`.  The coefficient-level identity being added to
`Invariant.lean` is, for `s ⊆ V(A)` and `t ⊆ V(B)`,

```
qCoeff(A join B, s union t)
  = qCoeff(A,s) qCoeff(B,t)
      / (choose(|s|+|t|,|s|)
         choose(|A|-|s|+|B|-|t|, |A|-|s|)).
```

It follows by expanding `qCoeff`, using the induced-join isomorphism and
`nu(A join B) = nu(A) nu(B)`, then applying the factorial/binomial identity
to the selected and complementary cardinalities.  Equivalently, the
unnormalized section arrays obey

```
d_(A join B)[i+j] += d_A[i] d_B[j],
d_(A union B)[i+j] +=
  choose(i+j,i) choose(a+b-i-j,a-i) d_A[i] d_B[j].
```

The join's scalar kernel is therefore `1`; its complement has the nontrivial
union kernel.  That asymmetry is exactly why scalar section data cannot
close the cograph HDA induction at a join.

## Coupled complementary deletion tensor

The next reusable lemma should be an identity, not a positivity assertion.
For `G` of order `n`, define

```
E_G[i,h] = sum_(v in V(G)) d_(G-v)[i] d_(complement(G)-v)[h],
R_G[i]   = sum_h E_G[i,h].
```

The precise target is

```
sum_v N(complement(G)-v) q_(G-v)(x) = 2 Q_(n-1)(R_G)(x).    (TD)
```

It is a finite-sum rearrangement: `N(H) = 2 sum_h d_H[h]`, so the
coefficient of `x^i (1-x)^(n-1-i)/(i!(n-1-i)!)` on the left is exactly
`2 R_G[i]`.  Once (TD) is formalized, the HDA residual has the exact form

```
F_G(x) = n Q_n(d_G)(x) - 4 Q_(n-1)(R_G)(x) / N(complement(G)).
```

This isolates all same-vertex primal/complementary-deletion coupling in the
nonnegative tensor `E_G`; it neither proves HDA nor assumes perfection.

The independent exact canonical-cotree checker was rerun with

```
python cograph_cotree_exact_search.py 7 --validate
```

and returned `SELF-CHECK PASS through 7`.  This compares the tensor residual
with the direct same-vertex deletion sum, checks the scalar recurrence against
induced-subgraph arithmetic, and includes the `K2` normalization.  It is a
finite audit of (TD)'s intended normalization, not a formal proof.

For a cotree operation `op` (union `0`, join `1`), the intended subsequent
tensor recurrence has an `A`-deletion term

```
E_A[i,h] d_B[j] d_(complement(B))[s]
  T_op^(a-1,b)(i,j) T_(1-op)^(a-1,b)(h,s),
```

and the symmetric `B`-deletion term, accumulated at `(i+j,h+s)`.  Here
`T_join = 1` and `T_union` is the displayed binomial kernel.  Thus at a join
the complementary factor is a union kernel; any formal proof must retain the
two indices and may not collapse to an independent scalar recurrence.

## Adversarial positivity audit

The following exact `Fraction` computations were reproduced from the
canonical-cotree checker.  Each nonzero exit status is the expected discovery
of a counterexample, not a script failure.

```
python cograph_cotree_exact_search.py --column-cone 10
  -> E3 = U(x,x,x), central column beta = (-1/2, -1/2)

python cograph_cotree_exact_search.py --mass-column-cone 10
  -> J(x,U(x,x,x,x,x,x)), beta_0 = -3/50176

python cograph_cotree_exact_search.py --central-tail-cone 10
  -> E3 = U(x,x,x), central-tail beta = (-1/2, -1/2)
```

Consequently, neither independent column positivity, deletion-mass column
positivity, nor symmetric central-tail positivity can be used as a universal
cotree invariant: all three reject threshold equality bodies.  The next
formal target (TD) intentionally contains no such false positivity premise.

As a deliberately weaker stress test, the exact vertex-join correction and
residual lift audit passed every unlabeled cograph through order nine
(`python cograph_cotree_exact_search.py --vertex-join 9`, counts
`1,2,4,10,24,66,180,522,1532`).  This is finite evidence only.  It neither
proves a universal leaf-lift cone theorem nor removes the need for the coupled
tensor in a general join.

## Formalization order after the active build

1. Define finite section arrays and the coupled deletion tensor over a graph
   and a selected vertex-deletion convention.
2. Prove (TD) by `Finset` sum reindexing and
   `N_eq_two_factorial_mul_integral_q`'s finite coefficient normalization.
3. Export the two-index join recurrence using the public scalar coefficient
   kernels, keeping the complement operation explicit.
4. Only then investigate a genuinely nonlocal cone or correlation transform.
   The three refuted column/tail cones must not be revived as induction
   hypotheses.

## Immediate API blocker

The needed same-vertex complement identification already has the elementary
proof

```
inducedFinset(G complement, S) = complement(inducedFinset(G,S)),
```

but it is currently a private theorem in `Cograph.lean`, where it was added
only for perfectness.  Before defining `E_G`, promote that fact to the
induced-subgraph interface (or reprove it there) and define

```
deleteVertex(G,v) = inducedFinset(G, univ.erase(v)).
```

The corresponding public `deleteVertex_compl` lemma is a direct instance of
the displayed induced-complement theorem.  Its role is not cosmetic: it fixes
the two deletion factors of `E_G` on the same subtype and prevents an
accidental comparison of unrelated vertex-deletion types in the tensor sum.
