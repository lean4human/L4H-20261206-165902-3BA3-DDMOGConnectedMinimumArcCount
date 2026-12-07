# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum arc count of a connected difference distance magic oriented graph

## Original statement

    For every positive integer $n$, determine the minimum arc count of a connected nontrivial difference distance magic oriented graph (DDMOG) on $n$ vertices, recording when no such graph exists. At each feasible order, determine whether this minimum differs from $MS(n)$, the minimum over all DDMOGs on $n$ vertices with no isolated vertices.
    
    The Lean target gives an exact coefficient formula for both answers. Index the vertices by their labels $1,\ldots,n$. For each set partition of these labels into $k$ blocks, take the product of $1+t x_j^i x_i^{-j}+t x_i^j x_j^{-i}$ over pairs $i<j$ in the same block. Let $c_{n,m}$ be the coefficient of $t^m x_1^0\cdots x_n^0$ in the sum of these products with weights $(-1)^{k-1}(k-1)!$. For $n>1$, the proposed minimum is the first $m$ with $c_{n,m}>0$ among $0\le m\le\binom n2$. If there is no such $m$, or if $n=1$, the formula returns no minimum. The target requires attainment and the universal lower bound. At feasible $n$ the proposed test for a difference from the value in Table 2 is $c_{n,MS(n)}=0$.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, Question 1.15, arXiv:2611.10196v1.

## Definitions and assumptions

    A graph is a simple orientation with no isolated vertices. Connectivity refers to the underlying undirected graph. A DDM labeling is a bijection onto the integers 1 through n for which all incoming minus outgoing label sums have the same integer value.
