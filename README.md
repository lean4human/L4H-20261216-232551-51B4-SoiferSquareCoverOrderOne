# Three unit squares for a square of side just above one

## Original statement

Let $\Pi(n)$ be the minimum number of unit squares covering a square of some side $L>n$. Then $\Pi (1)=3$.

## Source or original work

Alexander Soifer lists this minimum on page 383. Dósa, Lángi and Tuza give full proofs for two and three tiles in Theorem 1.2, including coverage of the whole square.

## Definitions and assumptions

Use closed unit squares with independent rotations and translations. Overlaps and protrusions are allowed. The entire closed target must be covered.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Covering a square with unit squares

https://web.archive.org/web/20260608144240id_/https://www.openproblemgarden.org/op/covering_a_square_with_unit_squares

File SHA-256: 046dae8c2af764aa0dc8651da4d5a9a449ba53e6607f1825e37122be2aea612d

Open Problem Garden, node 37327, Discussion, first order

Alexander Soifer in [S] raises the question of the smallest number $ \Pi (n) $ of unit squares that can cover a square of side $ n+\epsilon $. He shows the asymptotic upper bound $ n^2+o(1)n+O(1) $, and the small values $ \Pi (1)=3 $, $ 5 \leq \Pi (2) \leq 7 $, and $ 10 \leq \Pi (3) \leq 14 $.
