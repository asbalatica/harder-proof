# Harder’s conjecture in level one

**Weijia Wang** and **Hao Zhang**. [*Harder’s congruence in level one*](https://hexagonmath.org/2612.12144v1). Hexagon 2612.12144v1, 30 December 2026. [PDF](https://github.com/asbalatica/harder-proof/blob/main/harder-proof.pdf)

We prove **Harder’s conjecture in level one**, assuming the two [upstream results](#upstream-results) stated in §1.3 of the paper. Theorem 1.1 establishes the spinor $L$-polynomial congruence of [Katsurada and Takeda, Conjecture 2.7](https://arxiv.org/abs/2606.30063v5). We remove the additional arithmetic hypotheses of their theorem and treat both irreducible and reducible residual representations, including the case $k=3$.

## Main theorem

Let $k\ge 3$ and let $j\ge 2$ be even. Let $f$ be a primitive elliptic cusp form of level one and weight $2k+j-2$. Suppose that a prime ideal $\mathfrak p$ of $\mathbb Q(f)$ lies above a rational prime $p>2k+j-2$ and divides the algebraic critical value $L^{\mathrm{alg}}(k+j,f)$, with periods as in §1.1.

Then there is a degree-two Siegel cusp eigenform $F$ of level one and weight $\mathrm{det}^{k}\mathrm{Sym}^{j}$. For some prime ideal $\mathfrak P$ of $\mathbb Q(f)\mathbb Q(F)$ above $\mathfrak p$, the following congruence holds for every prime $\ell$, including $p$.

$$
L_\ell(X,F,\mathrm{Spin})
\equiv L_\ell(X,f)(1-\ell^{k-2}X)(1-\ell^{k+j-1}X)
\pmod{\mathfrak P}.
$$

Comparing the coefficients of $X$ gives Harder’s congruence for Hecke eigenvalues (Corollary 1.2).

## Lean collaboration

[Weijia Wang’s queue](Lean/tasks/W.tsv) · [Hao Zhang’s queue](Lean/tasks/Z.tsv) · [Queue tool](Lean/queue.py) · [Task branches](https://github.com/asbalatica/harder-proof/branches) · [Pull requests](https://github.com/asbalatica/harder-proof/pulls)

Each task has one owner and one branch. The two tables define a single dependency graph. A prerequisite counts as complete when its pull request has merged into `main` and its entry files are present. The tables describe planned work.

From a fresh clone, use Python 3.10 or later, Git and the GitHub CLI signed in as the task owner. Run `python Lean/queue.py status` to see available work. Run `python Lean/queue.py claim` to reserve one ready task and create a separate working directory. Use `graph W33` for the dependencies of the final theorem or `resume Z01` to locate a previous checkout, with the same command prefix.

In the task checkout, `python Lean/queue.py submit Z01 --note "Public summary of the proof and checks"` uploads only that task’s files and opens a draft pull request. Substitute the claimed ID and actual summary. Reuse the branch until review is complete. Keep review and merging separate from submission.

## Upstream results

1. **constantterm** · [Langlands reciprocity for general linear groups over number fields](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37661-L37662). We use the statement of `galois_to_automorphic` to attach cuspidal automorphic representations to irreducible Galois representations and identify their local parameters.
2. **OpenAI** · [The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L171). In Proposition 2.3 we apply the rank-zero case to $D=B_0\times B_0^\vee$, where $B_0$ is a twist of a modular abelian variety. We use finiteness of the Tate–Shafarevich group and the $p$-part of the leading coefficient formula.

In §2 we also adapt the argument of [OpenAI, *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture*, §17](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L8698-L8767) from elliptic curves to modular abelian varieties.
