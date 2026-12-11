# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which translation-invariant periodic matrix product states admit a scaled off-diagonal matrix unit?

## Original statement

    For every positive integer $n$, can one characterize explicitly all translation-invariant states in $(\mathbb{C}^2)^{\otimes n}$ that admit a translation-invariant matrix product representation with periodic boundary conditions in which one of the two matrices is a nonzero multiple of an off-diagonal matrix unit?
    
    The following proposed characterization uses only the state coefficients and the combinatorics of binary words. For a candidate letter $b\in\{0,1\}$, write $m_p(w)$ for the number of cyclic gaps of length $p$ between successive occurrences of $b$ in $w$. A gap length counts the intervening letters. A single occurrence is followed cyclically by itself, with gap length $n-1$. Put
    $$
    S_b=\{w\in\{0,1\}^n : w\text{ contains }b,\ c(w)\ne 0\}.
    $$
    Is the existence of the representation equivalent to the existence of a letter $b$ satisfying all three conditions below?
    
    1. Every word with a gap of length zero has coefficient zero.
    2. Every word containing $b$ whose gap lengths are all positive and whose coefficient is zero has at least one gap length that occurs in no word in $S_b$.
    3. For every pair of functions $u,v:S_b\to\mathbb{Z}_{\ge 0}$, if
       $$
       \sum_{w\in S_b} u(w)m_p(w)=\sum_{w\in S_b} v(w)m_p(w)
       \qquad (0\le p<n),
       $$
       then
       $$
       \prod_{w\in S_b}c(w)^{u(w)}=\prod_{w\in S_b}c(w)^{v(w)}.
       $$
    
    The coefficient of the word containing only the other letter is arbitrary. In the third condition the integer relations can be checked on an integer basis of the kernel of the matrix whose columns are the gap count vectors of the words in $S_b$.

## Source or original work

    Petr Klimov, Richik Sengupta and Jacob Biamonte, On Translation-Invariant Matrix Product States and advances in MPS representations of the W-state, arXiv:2306.16456v2, August 31, 2023. Section Three, page fifteen, Problem One and the paragraph immediately following it.

## Definitions and assumptions

    The computational basis coefficient function $c:\{0,1\}^n\to\mathbb{C}$ is invariant under cyclic rotation. Normalization is optional. A representation uses a positive integer bond dimension $d$ and the same two complex $d\times d$ matrices $A_0,A_1$ at every site. For every binary word $w=(w_1,\ldots,w_n)$ the matrices satisfy
    $$
    c(w)=\operatorname{Tr}(A_{w_1}\cdots A_{w_n}).
    $$
    The matrix unit condition is $A_b=\lambda E_{ij}$ for some $b\in\{0,1\}$, distinct $i,j\in\{1,\ldots,d\}$ and $\lambda\in\mathbb{C}\setminus\{0\}$. Here $E_{ij}$ has a single entry equal to one at row $i$ and column $j$.
