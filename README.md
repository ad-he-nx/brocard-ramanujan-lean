# Finiteness in the generalized Brocard–Ramanujan problem

**The least coefficient height of a polynomial representing a factorial**

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

Let $P\in\mathbb Z[X]$ have degree $d\ge 2$. The equation

$$
P(m)=n!, \qquad n\ge 0,\quad m\in\mathbb Z,
$$

has only finitely many solutions. Taking $P(X)=X^2-1$ gives the classical equation $n!+1=m^2$.

How close can $P(m)$ come to $n!$? If $P$ is unbounded above, the nearest values on either side of $n!$ are both at distance $(n!)^{1-1/d+o(1)}$. If $P$ is bounded above, the nearest value is eventually the maximum of $P$ on the integers.

## Least coefficient height

Write $N=n!=\kappa u^d$, where $\kappa$ is $d$-th-power-free. The height of a polynomial is the largest absolute value of its coefficients. The monomial $\kappa X^d$ takes the value $N$ at $u$ and has height $\kappa$. For fixed $d$ and sufficiently large $n$, no degree-$d$ integer polynomial of smaller height represents $N$.

Allowing an error of at most $N^{1-1/d-\varepsilon}$ for fixed $\varepsilon>0$ leaves the minimum unchanged. For example, in degree two the errors attained at height $\kappa$ in this window are exactly the integers from $-\kappa$ to $\kappa$ when $0<\varepsilon<1/2$ and $n$ is sufficiently large. Each such error $r$ occurs for the polynomial $\kappa X^2+r$ at $u$ and at $-u$.

More generally, at small heights and shifts, every solution of $P(m)=N+r$ has a unique expression

$$
P(X)=\kappa(aX+b)^d+r,\qquad am+b=u,\qquad a,b\in\mathbb Z,\quad a\ne0.
$$

For a fixed number $s$ of factorials, the equation $P(m)=n_1!\cdots n_s!$ has infinitely many solutions precisely when $s\ge d$ and $P(X)=a(X+h)^d$ for integers $a,h$ with $a>0$ or $d$ odd.

## Statements in Lean

The eleven declarations in `BrocardRamanujan` use the numbering of [version 4](https://zenodo.org/records/25632062).

| Preprint | Lean declarations | Scope |
| --- | --- | --- |
| Introduction | `factorial_finiteness`, `classical_finiteness` | Finitely many solutions of $P(m)=n!$ for each fixed integer polynomial of degree at least two, including $n!+1=m^2$. |
| Theorem 1 | `factorial_distance`, `bounded_distance` | For a polynomial unbounded above, the nearest values on either side of $n!$ have distance $(n!)^{1-1/d+o(1)}$. Otherwise the nearest value is eventually the maximum. |
| Theorem 2 | `factorial_minimum`, `minimizing_pairs`, `two_per_error` | The least coefficient height throughout the error window is the $d$-th-power-free part of $n!$. Each attained signed error has exactly two minimizing pairs, given by formula (1). |
| Theorem 3 | `factorial_rigidity` | The unique representation in (2) for small heights and shifts. A nonzero integer encodes the signed slope $\sigma t$. |
| Theorem 6 | `shifted_minimum` | Formula (11) for the least height at $N+r$ when $N$ is a sufficiently large product of factorials and $\lvert r\rvert\leq N^{(1-\delta)/(2d+1)}$. |
| Corollary 10 | `infinitely_many_products` | The necessary and sufficient condition for infinitely many solutions with a fixed number of factorials. |
| Theorem 11 | `monic_quadratic_minimum` | The monic case of (17), including the error bound of two and the growth rate $(n!)^{1/4+o(1)}$. |

The classical result establishes finiteness without enumerating the solutions. The comparison is restricted to fixed degrees. The full development, including the estimates for growing degrees, is available with the preprint.

## Proof and verification

Luca proved that integer $abc$ implies finiteness for every fixed $P$ of degree at least two [11, Proposition 1]. The distance argument uses Luca’s change of variable and keeps track of the two highest coefficients. The [Lean proof of finiteness](FactorialHeights/Finiteness.lean) treats split and nonsplit polynomials separately. The [integer $abc$ input](FactorialHeights/OpenAI.lean) is obtained from [OpenAI’s proof](OAI/NumberTheory/ABC/Main.lean) [13].

The statements import only Mathlib. The proofs use Lean 4.35.0 with the dependencies pinned in [lake-manifest.json](lake-manifest.json). From the repository root, run

```bash
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The audit prints the axioms of each selected theorem and checks them against `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap, run `lake comparator --config comparator.json` to compare the statements and proofs.

The [source and license notes](NOTICE.md) identify the sources and compatibility changes. The [metadata](formalization.yaml) records the correspondence with the paper and the use of AI tools.

[Zenodo v1](https://zenodo.org/records/25074217) · 11 December 2026<br>
[Zenodo v2](https://zenodo.org/records/25620114) · 25 December 2026<br>
[Zenodo v3](https://zenodo.org/records/25626968) · 25 December 2026<br>
[Zenodo v4](https://zenodo.org/records/25632062) · 25 December 2026<br>
[Zenodo v5](https://zenodo.org/records/25632850) · 25 December 2026
