# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liu–DeBrota Conjecture One on equality for equiangular quantum measurements

## Original statement

    Let \(d,n\) be positive integers with \(d\le n\le d^2\). For a POVM \(E=(E_i)_{i=1}^n\) with \(n\) nonzero effects on \(\mathbb C^d\), let \(S(E)\) be the Gram matrix of its positive semidefinite square roots,
    \[
    S(E)_{ij}=\operatorname{tr}\!\bigl(\sqrt{E_i}\sqrt{E_j}\bigr).
    \]
    Fix any equiangular POVM \(F\) with the same dimension and number of effects, and fix any unitarily invariant norm \(\lVert\cdot\rVert\) on \(\mathbb C^{n\times n}\). Suppose that the following equality holds for every \(\gamma\in\mathbb R\).
    \[
    \lVert S(F)-\gamma I_n\rVert=\lVert S(E)-\gamma I_n\rVert.
    \]
    Then there exists an equiangular POVM \(G\) with \(n\) effects on \(\mathbb C^d\) such that \(S(E)=S(G)\).

## Source or original work

    Yizhou Liu and John B. DeBrota, Relating measurement disturbance, information and orthogonality. arXiv:2105.02074v2, 18 November 2021. Physical Review A 104, 052216 (2021), DOI 10.1103/PhysRevA.104.052216. Page four, Section Four on orthogonality, Conjecture One and Equation Twenty-Four, immediately after Theorem One and its corollary.

## Definitions and assumptions

    The effects of a POVM on \(\mathbb C^d\) are positive semidefinite operators with \(\sum_{i=1}^n E_i=I_d\). All \(n\) effects here are nonzero. An equiangular POVM is a POVM of rank-one effects with equal trace \(d/n\) and constant Hilbert–Schmidt inner product between effects with distinct indices. For such a POVM the common inner product is
    \[
    \operatorname{tr}(F_iF_j)=\frac{d(n-d)}{n^2(n-1)}\qquad(i\ne j).
    \]
    This condition on distinct indices is vacuous when \(n=1\). The norm is a norm on the complex vector space of matrices and is invariant under multiplication on either side by unitary matrices. The comparison is conditional on the existence of the equiangular reference \(F\) at the chosen \(d,n\).
