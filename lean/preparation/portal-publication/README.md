# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Full-rank criterion for higher-dimensional boundary-format hypermatrices

## Original statement

    For vectors $c_i\in K^{k_i+1}$, form the $R\times C$ matrix $M(c)$ over $K$ by contracting the last $s$ axes.
    $$
    M(c)_{ab}=\sum_{j_1=1}^{k_1+1}\cdots\sum_{j_s=1}^{k_s+1}
     A_{abj_1\ldots j_s}\prod_{i=1}^s(c_i)_{j_i}.
    $$
    View the entries of $A$ in $K$ when taking these sums. In the geometric definition of Cayley’s second hyperdeterminant, $A$ is nondegenerate if there is no tuple $(x,y,c_1,\ldots,c_s)$ of nonzero vectors, with $x\in K^R$ and $y\in K^C$, at which the multilinear form $x^{\mathsf T}M(c)y$ vanishes on every replacement of any one vector by an arbitrary vector in its space. Write $\mathrm{ND}(A)$ for this nondegeneracy condition.
    
    Does this higher-dimensional analogue of the three-dimensional slice criterion hold for every such $A$?
    $$
    \mathrm{ND}(A)\quad\Longleftrightarrow\quad
    \forall (c_1,\ldots,c_s)\in\prod_{i=1}^s\bigl(K^{k_i+1}\setminus\{0\}\bigr),\quad
    \operatorname{rank}_K M(c)=C.
    $$

## Source or original work

    Brandon Koprowski and Joel Brewster Lewis, February 2026 preprint, Section Five, Other Formats subsection, page twenty-eight.

## Definitions and assumptions

    Let $F$ be any field and let $K=\overline{F}$ be its algebraic closure. Let $s\ge 2$, and let $d,k_1,\ldots,k_s$ be nonnegative integers. Write $R=d+\sum_{i=1}^s k_i+1$ and $C=d+1$. Take any hypermatrix $A$ over $F$ of format $R\times C\times(k_1+1)\times\cdots\times(k_s+1)$. The first axis is a boundary axis and the second is any chosen axis to retain as the matrix columns, with the axes numbered accordingly.
