# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Levit–Mandrescu conjecture on recognizing well-covered trees by their independence polynomials

## Original statement

    Let $G$ be any finite connected simple undirected graph and let $T$ be any finite well-covered tree. Suppose that $I(T,x)=I(G,x)$ as polynomials. Is $G$ necessarily a well-covered tree? The conjecture asserts that it is.

## Source or original work

    Vadim E. Levit and Eugen Mandrescu posed the conjecture on page fifteen of the first arXiv version of On the Roots of Independence Polynomials of Almost All Very Well-Covered Graphs, dated 15 May 2003. Definitions are on page two. Iain Beaton and Ben Cameron restate the conjecture on page twenty of the second arXiv version of On the largest real root of the independence polynomial of a unicyclic graph, dated 28 June 2022. Their Figure Fifteen gives a counterexample, and Theorem Four dot Four and the following paragraph give an infinite family.

## Definitions and assumptions

    All graphs are finite, simple and undirected. A vertex set is independent if no two of its vertices are adjacent. An independent set is maximal if it is maximal under inclusion. A graph is well-covered if all its maximal independent sets have the same cardinality. A tree is a connected acyclic graph, and connected graphs are nonempty. For any graph $H$, let $i_k(H)$ denote the number of independent vertex sets having exactly $k$ vertices. Its independence polynomial is $I(H,x)=\sum_{k=0}^{|V(H)|} i_k(H)x^k$. The equality in the hypothesis is coefficientwise equality for every nonnegative integer $k$, including the constant term.

## Source attribution

Authors: Vadim E. Levit, Eugen Mandrescu

Location: Section Three, Conjecture Three dot Three, printed and PDF page fifteen. Definitions are on page two.

Vadim E. Levit and Eugen Mandrescu proposed the conjecture in their first arXiv version in 2003. Iain Beaton and Ben Cameron gave a ten-vertex counterexample in Figure Fifteen of their second arXiv version in 2022 and an infinite family in Theorem Four dot Four and the paragraph that follows.

Previous manuscript commit: `8afbf9a41f6161db6e6d4259f5e55522654270a0`

## 中文题面

设 $G$ 是任意有限连通无向简单图，$T$ 是任意有限良覆盖树。若 $I(T,x)=I(G,x)$ 作为多项式恒等，$G$ 是否必为良覆盖树？该猜想断言必然如此。

## 中文来源说明

Vadim E. Levit 与 Eugen Mandrescu 在二〇〇三年五月十五日发布的论文 On the Roots of Independence Polynomials of Almost All Very Well-Covered Graphs 的 arXiv 第一版第十五页提出猜想三点三，定义见第二页。Iain Beaton 与 Ben Cameron 在二〇二二年六月二十八日发布的论文 On the largest real root of the independence polynomial of a unicyclic graph 的 arXiv 第二版第二十页转述为猜想四点三。图十五给出反例，定理四点四及其后段落给出无限反例族。
