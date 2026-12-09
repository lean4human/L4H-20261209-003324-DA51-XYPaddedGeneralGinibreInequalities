# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do the padded general Ginibre inequalities hold for the XY model?

## Original statement

    Let $p\ge 1$ be the number of sites, $E_p=\{(i,j):1\le i<j\le p\}$ the set of all pairs, and $X_p=(S^1)^p$ the space of spin configurations. The free measure $\mu_p$ is the product of the $O(2)$-invariant probability measure on $S^1$. For $e=(i,j)\in E_p$, set $\mathcal O_e(x)=x_i\cdot x_j$ and write $\mathcal O(x)^a=\prod_{e\in E_p}\mathcal O_e(x)^{a_e}$ for $a\in\mathbb N^{E_p}$.
    
    Does the following padded general Ginibre (PGG) inequality hold for every $p\ge 1$, every $m\ge 0$, every $V\in\mathbb N^{m\times E_p}$, every sign vector $\varepsilon\in\{-1,1\}^{m}$ and every even padding $u\in\mathbb N^{E_p}$?
    
    $$
    \int_{X_p\times X_p}
      \mathcal O(x)^u\,\mathcal O(y)^u
      \prod_{i=1}^{m}\left[\mathcal O(x)^{V_{i*}}+\varepsilon_i\mathcal O(y)^{V_{i*}}\right]
      \,d(\mu_p\otimes\mu_p)(x,y)\ \ge 0 \; ?
    $$
    
    Here $V_{i*}$ is the $i$th row, and evenness means $\sum_{e\ni v} u_e\equiv0\pmod 2$ for every site $v$.

## Source or original work

    Abdelmalek Abdesselam, Non-Abelian correlation inequalities and stable determinantal polynomials, arXiv:2207.07603v2, 2 August 2022, DOI 10.48550/arXiv.2207.07603. §4, Problem 2, p. 14. “For the XY model, or O(2) model, the GG inequalities were proved by Ginibre [18]. What about the padded generalizations given by the PGG inequalities?” The free model, endpoint parity and PGG collection are defined in §1, pp. 2, 5 and 6.

## Definitions and assumptions

    The row count $m$ is a nonnegative integer, the row array $V\in\mathbb N^{m\times E_p}$ has arbitrary natural entries, and $\varepsilon\in\{-1,1\}^m$. The padding $u\in\mathbb N^{E_p}$ is even when the sum $\sum_{e\ni v}u_e$ is even at every site $v$. The integral uses the product of two copies of the free measure.
