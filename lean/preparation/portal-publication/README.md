# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adjacent majorization for equal photon addition to both modes

## Original statement

    For $k\in\mathbb{N}$ and $0\le\lambda<1$, let $\hat{\sigma}^{k,k}_{\lambda}$ be the single-mode reduced state obtained by adding exactly $k$ photons to each mode of a two-mode squeezed vacuum with parameter $\lambda$, normalizing the resulting state and tracing out the second mode.
    
    Determine whether the adjacent majorization chain suggested by Van Herstraeten, Cerf, Guha and Gagatsos in Section V holds for every allowed pair of parameters.
    
    $$
    \hat{\sigma}^{k,k}_{\lambda}\succ\hat{\sigma}^{k+1,k+1}_{\lambda}
    \quad(k\in\mathbb{N},\ 0\le\lambda<1).
    $$
    
    The authors report a numerical counterexample in the forward direction at $k=8$ and $\lambda=0.015$.
    
    $$
    \hat{\sigma}^{8,8}_{0.015}\nsucc\hat{\sigma}^{9,9}_{0.015}.
    $$
    
    The paragraph reports the outcome of the numerical comparison. An exact decision requires a mathematical argument.

## Source or original work

    Zacharie Van Herstraeten, Nicolas J. Cerf, Saikat Guha, and Christos N. Gagatsos, Majorization theoretical approach to entanglement enhancement via local filtration, arXiv:2312.02066v2 (21 January 2026). Section V, p. 11, right column, paper.txt lines 775–783. In the paragraph beginning “In Ref. [17], it is observed”, Van Herstraeten et al. suggest the adjacent chain after citing Ref. [17] for entropy monotonicity. They report that the forward relation fails at k = 8 and λ = 0.015.

## Definitions and assumptions

    Use $\mathbb{N}=\{0,1,2,\ldots\}$ and the paper's parameter $\lambda=\tanh^2 r$ with $r\ge0$. Appendix D, Eq. (D2), gives the formula for the reduced-state eigenvalue vector $q^{(k,k)}(\lambda)$.
    
    $$
    q_n^{(k,k)}(\lambda)
    =\frac{\lambda^n\binom{n+k}{k}^{2}}{N_{kk}(\lambda)},
    \qquad
    N_{kk}(\lambda)=\sum_{m=0}^{\infty}\lambda^m\binom{m+k}{k}^{2},
    \qquad n\in\mathbb{N}.
    $$
    
    Use $0^0=1$ at $\lambda=0$. Both spectra are evaluated at the same $\lambda$. The state comparison is $q^{(k,k)}(\lambda)\succ q^{(k+1,k+1)}(\lambda)$.
    
    For probability vectors $p,q$ on $\mathbb{N}$, Section I defines $p\succ q$ by the existence of a real matrix $D=(D_{ij})_{i,j\in\mathbb{N}}$ satisfying the following conditions for all indicated indices.
    
    $$
    D_{ij}\ge0,\qquad
    \sum_{i=0}^{\infty}D_{ij}=1,\qquad
    \sum_{j=0}^{\infty}D_{ij}\le1,\qquad
    q_i=\sum_{j=0}^{\infty}D_{ij}p_j.
    $$
    
    The relation permits equality.
