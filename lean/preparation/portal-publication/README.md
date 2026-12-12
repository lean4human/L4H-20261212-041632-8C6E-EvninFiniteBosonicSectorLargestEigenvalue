# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Evnin’s conjecture on the largest eigenvalue in finite bosonic sectors

## Original statement

    Let $H_\sigma^{(N,M)}$ be Evnin’s normally ordered resonant Hamiltonian in the normalized bosonic occupation basis. Confirm or refute the conjecture that for every real $\sigma\ge 1$ and every nonempty sector of particle number $N$ and momentum $M$, its largest eigenvalue is exactly
    $$E_{\sigma,\max}^{(N,M)}=\frac{(N-1)(N+2\sigma M)}{2}.$$
    A proof must show both that this value occurs as an eigenvalue and that it bounds all eigenvalues from above.

## Source or original work

    Oleg Evnin, Quantum estimates for classical polynomial optimization, 2026. Third arXiv version, Section Two point Three, Equation Thirty-Three and footnote one, printed pages eight and nine.

## Definitions and assumptions

    Let $N,M\in\mathbb N$. A basis vector $|\eta\rangle$ has occupations $\eta_i\in\mathbb N$ for modes $0\le i\le M$, with $\sum_{i=0}^{M}\eta_i=N$ and $\sum_{i=0}^{M} i\eta_i=M$.
    
    The annihilator $a_i$ maps $|\eta\rangle$ to $\sqrt{\eta_i}\,|\eta-e_i\rangle$ for $\eta_i>0$, where $e_i$ is the unit occupation at mode $i$. Its value is zero for $\eta_i=0$. For $N\ge 2$, let $B_{j,k}=a_{j-k}a_k$ denote ordered pair annihilation into the sector of particle number $N-2$ and momentum $M-j$. Here $0\le k\le j\le M$. Define the weights by
    $$
    A_t=\frac{\Gamma(\sigma t+1)}
                 {\Gamma((\sigma-1)t+2)\Gamma(t+1)},\qquad
    c_j=\frac{1+j(\sigma-1)/2}{A_j},\qquad
    w_{j,k}=\sqrt{A_k A_{j-k}}.
    $$
    The Hamiltonian for these sectors is
    $$
    H_\sigma^{(N,M)}
    =\frac12\sum_{j=0}^{M}c_j
      \sum_{k=0}^{j}\sum_{\ell=0}^{j}
      w_{j,k}w_{j,\ell} B_{j,k}^{*}B_{j,\ell}.
    $$
    The star denotes the adjoint in the normalized occupation basis. For $N<2$, the Hamiltonian is zero. The vacuum sector is nonempty exactly when $M=0$. For $N\ge 1$, every $M\in\mathbb N$ gives a nonempty sector.
