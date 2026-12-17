# Cayley-table group isomorphism is in NC

Can isomorphism of groups of order $N$, given by their multiplication tables, be tested with polynomially many processors in $(\log N)^{O(1)}$ parallel steps? In other words, is Cayley-table group isomorphism in NC?

The [manuscript by Qiao and Zhang](https://group-iso.github.io/) bounds total sequential time. Earlier parallel work handled some semidirect products of abelian groups by solving small instances of code equivalence in parallel. [Levet, SWAT 2026](https://arxiv.org/abs/2604.13953)

## Result

**Cayley-table group isomorphism is in NC.** Theorem 1.1 gives deterministic logspace-uniform circuits of size $N^{O(1)}$ and depth $(1+\log N)^{O(1)}$. On isomorphic inputs the circuits return one isomorphism and generators of the source automorphism group. [Paper (PDF)](main.pdf) · [LaTeX source](main.tex)

The proof uses the structural theorems, cohomology calculations, and recursion bounds of the Qiao–Zhang manuscript. It schedules the structural comparisons in polylogarithmically many dependent stages. The depth argument tracks the dimensions of the quotient and fiber comparisons that must run one after another. It also compresses repeated copies of the same tensor action, so a polynomial-size cochain table cannot force polynomially many successive comparisons. Section 8 assembles the component algorithms and gives the uniform circuit schedule.

Citations of the form `\cite[Lemma~E.14]{QiaoZhang}` use the numbering of the [original November 3, 2026 manuscript](https://group-iso.github.io/main.pdf), not that of the revised version in [../../polytime/paper/](../../polytime/paper/).

## Building the paper

Run `latexmk -pdf main.tex` in this directory to generate `main.pdf`. Each file in [sections/](sections/) holds one section, and [main.tex](main.tex) sets their order. This result is not formalized in Lean.
