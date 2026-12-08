# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic telescoping conjecture for complement–rotation (Table 4, row 8)

## Original statement

    For each positive integer $n$ and permutation $\pi\in S_n$, let $\operatorname{fix}_i(\pi)=[\pi(i)=i]$ and let $\operatorname{cyc}(\pi)$ count all cycles, including singleton cycles. Define
    $$
    \tau=Q^2\circ F^{-1}\circ C\circ F,\qquad
    f(\pi)=-\operatorname{fix}_n(\pi)-[\operatorname{cyc}(\pi)=1].
    $$
    Does the pointwise identity
    $$
    \operatorname{fix}_1(\pi)-\operatorname{fix}_n(\pi)
    =f(\pi)-f(\tau(\pi))
    $$
    hold for every such $n$ and $\pi$?

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). §7, Table 4, row 8, p. 36. Definitions 2.4 and 2.7–2.11, pp. 4–7. The caption reports exact checks at sizes 4 through 7.

## Definitions and assumptions

    $F$ is the Foata bijection that writes each cycle with its maximum first, orders cycles by increasing maxima, and erases parentheses. With $J(i)=n+1-i$, one-line complement is $C(\pi)=J\circ\pi$, reversal is $R(\pi)=\pi\circ J$, and rotation is $Q^2=C\circ R$. The brackets are integer-valued Iverson indicators.
