# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Completeness of the multiorbital bivariate chromatic polynomial

## Original statement

    Does there exist a finite group $G$ with faithful actions on two finite undirected simple graphs $\Gamma_1$ and $\Gamma_2$ such that
    \[
    F_{\Gamma_1}(G;x,y)=F_{\Gamma_2}(G;x,y)
    \]
    as bivariate polynomials, but the two graph actions are nonisomorphic? An isomorphism of the two actions is a graph isomorphism $\phi\colon\Gamma_1\to\Gamma_2$ satisfying $\phi(g\cdot v)=g\cdot\phi(v)$ for every $g\in G$ and $v\in V(\Gamma_1)$.

## Source or original work

    Melanie Gerling, The Multiorbital Bivariate Chromatic Polynomial: A Subgroup-Lattice Refinement, arXiv 2609.01866, version five, November 2026. Conclusion, page twenty-five, paragraph on completeness.

## Definitions and assumptions

    The same group $G$ acts by graph automorphisms on both graphs, with an injective action homomorphism in each case. For any such action on $\Gamma$ and any $h\in G$, form $\Gamma/h$ by identifying vertices in each cycle of $h$. Retain loops and replace parallel edges by a single edge. For integers $0\le y\le x$, $P_{\Gamma/h}(x,y)$ counts colorings from $x$ colors, of which $y$ are designated. Two adjacent vertices may share a color only if it is outside the designated set. A loop therefore excludes every designated color at its vertex.
    
    The multiorbital bivariate chromatic polynomial is
    \[
    F_\Gamma(G;x,y)=\sum_{H\le G}\frac{1}{|H|}\sum_{h\in H} P_{\Gamma/h}(x,y),
    \]
    where the outer sum runs over all subgroups of $G$. At any admissible pair of color parameters, $P_{\Gamma/h}(x,y)$ also counts the generalized proper colorings of $\Gamma$ fixed by $h$. Equality of these subgroup sums at every integer pair $0\le y\le x$ is equivalent to polynomial equality. For each fixed $y$ there are infinitely many admissible $x$, and then each coefficient in $x$ agrees at infinitely many $y$.
