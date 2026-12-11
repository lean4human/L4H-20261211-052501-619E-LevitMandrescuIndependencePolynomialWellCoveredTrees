# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Levit–Mandrescu conjecture on recognizing well-covered trees by their independence polynomials

## Original statement

    Let $G$ be any finite connected simple undirected graph and let $T$ be any finite well-covered tree. Suppose that $I(T,x)=I(G,x)$ as polynomials. Is $G$ necessarily a well-covered tree? The conjecture asserts that it is.

## Source or original work

    The conjecture of V. E. Levit and E. Mandrescu is reproduced as Conjecture Four dot Three on page twenty of Iain Beaton and Ben Cameron, On the largest real root of the independence polynomial of a unicyclic graph, arXiv version two, June 2022. The authors refute it by the counterexample in Figure Fifteen and the family associated with Theorem Four dot Four on pages twenty and twenty-one. Their references sixteen and seventeen credit the works of Levit and Mandrescu from 2005 and 2008.

## Definitions and assumptions

    All graphs are finite, simple and undirected. A vertex set is independent if no two of its vertices are adjacent. An independent set is maximal if it is maximal under inclusion. A graph is well-covered if all its maximal independent sets have the same cardinality. A tree is a connected acyclic graph, and connected graphs are nonempty. For any graph $H$, let $i_k(H)$ denote the number of independent vertex sets having exactly $k$ vertices. Its independence polynomial is $I(H,x)=\sum_{k=0}^{|V(H)|} i_k(H)x^k$. The equality in the hypothesis is coefficientwise equality for every nonnegative integer $k$, including the constant term.
