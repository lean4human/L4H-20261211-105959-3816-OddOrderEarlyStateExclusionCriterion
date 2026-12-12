# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Escobar and Garcia’s early state exclusion conjecture for odd-order Jacobi matrices

## Original statement

    For every odd integer $n\ge 3$, let $J$ be any real symmetric tridiagonal $n\times n$ matrix with strictly positive entries immediately above and below the diagonal. Suppose that the spectrum $\sigma(J)$ is invariant under $\lambda\mapsto-\lambda$ and that the first perfect state transfer from the first site to the last occurs at time $T>0$. Write $\lambda_*=\min\bigl(\sigma(J)\cap(0,\infty)\bigr)$. Escobar and Garcia conjectured the equivalence
    $$
    \bigl(\forall \tau\in(0,T),\ (e^{-\mathrm{i}\tau J})_{00}\ne 0\bigr)
    \quad\Longleftrightarrow\quad
    \bigl(\forall \lambda\in\sigma(J)\cap(0,\infty),\ \exists k\in\mathbb Z,\ \lambda=k\lambda_*\bigr).
    $$

## Source or original work

    Mia G. Escobar and Valentin Garcia, Early State Exclusion in 7-Qubit Spin Chains, Section Four, page ten, in the paragraph immediately following Conjecture Four dot One.

## Definitions and assumptions

    Index the sites by $0,\ldots,n-1$ and write $e_j$ for the standard basis vectors. Perfect transfer at a positive time $t$ means that $e^{-\mathrm{i}tJ}e_0=e^{\mathrm{i}\phi}e_{n-1}$ for some $\phi\in\mathbb R$. The time $T$ satisfies this phase condition, and no time $t$ with $0<t<T$ satisfies it. Early state exclusion means that the first-site return amplitude $(e^{-\mathrm{i}\tau J})_{00}$ vanishes for some $0<\tau<T$. The diagonal entries of $J$ may be arbitrary real numbers, subject to the stated spectral symmetry. A nonzero real symmetric matrix with negation-invariant spectrum has a positive eigenvalue, so the least positive eigenvalue is defined here.

## Source attribution

Authors: Mia G. Escobar, Valentin Garcia

Location: Section Four, page ten, in the paragraph immediately following Conjecture Four dot One. The definitions are in Section One, on pages one and two.

Escobar and Garcia proposed the extension and list Anastasiia Minenkova as project advisor. The project dossier credits the later work by Escobar, Garcia and Minenkova with an eleven-site counterexample. 原文作者为埃斯科瓦尔与加西亚，米年科娃列为项目导师。项目档案将十一站点反例归于三人的后续论文。

Previous manuscript commit: `338fbfb66166331d0fe9a2ce0b992f5220d3c918`

## 中文题面

对每个奇整数 $n\ge 3$，取任意实对称三对角矩阵 $J\in\mathbb R^{n\times n}$，要求紧邻主对角线的上下两条副对角线上的元素严格为正。假设谱 $\sigma(J)$ 关于零对称，即在 $\lambda\mapsto-\lambda$ 下不变，并且从首站点到末站点的首次完美态转移发生在时刻 $T>0$。记 $\lambda_*=\min\bigl(\sigma(J)\cap(0,\infty)\bigr)$。埃斯科瓦尔与加西亚猜想下列等价关系成立：
$$
\bigl(\forall \tau\in(0,T),\ (e^{-\mathrm{i}\tau J})_{00}\ne 0\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall \lambda\in\sigma(J)\cap(0,\infty),\ \exists k\in\mathbb Z,\ \lambda=k\lambda_*\bigr).
$$
