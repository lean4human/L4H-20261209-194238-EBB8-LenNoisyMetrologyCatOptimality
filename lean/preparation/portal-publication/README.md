# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Len–Gefen–Retzker–Kołodyński cat-pair optimality conjecture for full-support noisy readout

## Original statement

    Let $I=\{0,\ldots,d-1\}$ label an orthonormal basis of a single probe, and let $X$ be the set of observed outcomes. With the same classical readout channel applied independently on each of the $N$ probes, define
    $$
    M_x=\sum_{i\in I}p(x\mid i)\lvert i\rangle\langle i\rvert,\qquad
    M_{\mathbf{x}}=M_{x_1}\otimes\cdots\otimes M_{x_N}\quad(\mathbf{x}\in X^N).
    $$
    For an ordered orthonormal pair $(\zeta,\zeta_\perp)$ in $(\mathbb{C}^d)^{\otimes N}$, put $\xi=(\zeta+\zeta_\perp)/\sqrt{2}$ and $\xi_\perp=(\zeta-\zeta_\perp)/\sqrt{2}$. Its Fisher-information coefficient is
    $$
    \gamma(\zeta,\zeta_\perp)=
    \sum_{\mathbf{x}\in X^N}
    \frac{\bigl(\operatorname{Re}\langle\xi_\perp,M_{\mathbf{x}}\xi\rangle\bigr)^2}
    {\langle\xi,M_{\mathbf{x}}\xi\rangle}.
    $$
    For every $d,N,X,p$ satisfying the assumptions, does there exist a pair of distinct labels $j,k\in I$ and an angle $\theta\in\mathbb R$ such that the pair
    $$
    \begin{aligned}
    \zeta_{\mathrm{cat}}&=\cos(\theta)\lvert j\rangle^{\otimes N}+\sin(\theta)\lvert k\rangle^{\otimes N},\\
    \zeta_{\mathrm{cat},\perp}&=-\sin(\theta)\lvert j\rangle^{\otimes N}+\cos(\theta)\lvert k\rangle^{\otimes N}
    \end{aligned}
    $$
    maximizes $\gamma$ over all ordered orthonormal pairs?

## Source or original work

    Yink Loong Len, Tuvia Gefen, Alex Retzker and Jan Kołodyński, Quantum metrology with imperfect measurements, Nature Communications 13, 6971 (2022), DOI 10.1038/s41467-022-33563-8. Fixed text arXiv:2109.01160v2. Supplement, §F “Proof of Theorem 1 and convergence rate to the perfect QFI”, “A note on optimality”, printed and PDF p. 27, left column, paragraph beginning “In fact this intuition together with some numerical evidence”. Equations (S.53)–(S.54) on p. 25 and (S.59) on p. 26 define the objective and the pair.

## Definitions and assumptions

    The probe dimension $d\ge 2$ and probe count $N\ge 1$ are integers. The outcome set $X$ is finite. For every $x\in X$ and $i\in I$, $p(x\mid i)>0$, and for every $i\in I$, $\sum_{x\in X}p(x\mid i)=1$. This full-support assumption makes every denominator in $\gamma$ positive for a unit vector $\xi$.
