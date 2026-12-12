# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Malkoun’s nonvanishing conjecture for finite graph amplitudes

## Original statement

    Prove or disprove Malkoun’s Conjecture A. For every finite undirected simple graph $G=(V,E)$ and every configuration $x\in C_G(\mathbb R^3)$, the graph amplitude satisfies
    $$A_G(x)\ne 0.$$

## Source or original work

    Joseph Malkoun posed Conjecture A in Section Three, page eight, of Finite graphs and configurations of points, arXiv version three, 2026.

## Definitions and assumptions

    A configuration is a map $x:V\to\mathbb R^3$ with $x(i)\ne x(j)$ whenever $\{i,j\}\in E$. Nonadjacent vertices may occupy the same point. Write $C_G(\mathbb R^3)$ for the set of these maps.
    
    Let $S_G=\{(i,j):\{i,j\}\in E\}$ and write $\bar e=(j,i)$ for the reverse of $e=(i,j)\in S_G$. For each such $e$, write
    $$
    (a_e,b_e,c_e)=\frac{x(j)-x(i)}{\lVert x(j)-x(i)\rVert_2}.
    $$
    Choose a unit vector $\psi_e\in\mathbb C^2$ in the positive eigenspace of the Pauli matrix in this direction. Explicitly, with $\mathrm i^2=-1$, require
    $$
    \begin{pmatrix}
    c_e & a_e-\mathrm i b_e\\
    a_e+\mathrm i b_e & -c_e
    \end{pmatrix}\psi_e=\psi_e.
    $$
    
    Let $P_G$ be the group of permutations of $S_G$ preserving the first vertex of every ordered edge. Choose a set $\Delta\subset S_G$ containing exactly one orientation of each undirected edge. With $\omega(u,w)=u_0w_1-u_1w_0$, the graph amplitude is
    $$
    A_G(x)=
    \frac{\displaystyle\sum_{\sigma\in P_G}\prod_{e\in\Delta}
    \omega\bigl(\psi_{\sigma(e)},\psi_{\sigma(\bar e)}\bigr)}
    {\displaystyle\prod_{e\in\Delta}\omega(\psi_e,\psi_{\bar e})}.
    $$
    The two spinors on an edge are orthogonal because their directions are opposite, so every denominator factor is nonzero. The quotient is independent of the spinor phases and the chosen orientations.

## Source attribution

Authors: Joseph Malkoun

Location: Section Three, page eight, Conjecture A. Section Two, pages three through six, defines the configuration space and the graph amplitude.

Joseph Malkoun formulates the graph conjecture. The complete graph case specializes to Michael Atiyah’s linear independence conjecture for configurations of points, identified as Conjecture One in the paper.

Previous manuscript commit: `d62ec6711b270aabdf35f17756736e7be9496637`

## 中文题面

证明或否证 Malkoun 的猜想 A。对每个有限无向简单图 $G=(V,E)$ 及每个构型 $x\in C_G(\mathbb R^3)$，其图振幅满足
$$A_G(x)\ne 0.$$
