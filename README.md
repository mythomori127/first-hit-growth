# Exponential growth of first-hit counts for the Collatz map

[Main theorem](GrowthProof.lean) · [Audit](Audit.lean) · [Proof (PDF)](Proof.pdf)

Define the Collatz map $T\colon\mathbb{Z}_{>0}\to\mathbb{Z}_{>0}$ by

$$
T(x)=
\begin{cases}
x/2 & (x\equiv 0\pmod{2}),\\
3x+1 & (x\equiv 1\pmod{2}).
\end{cases}
$$

Write $T^k$ for the $k$-fold iterate of $T$, with $T^0$ the identity. The first hitting time of $1$ from $x$ is

$$
\tau(x)=\inf\{k\in\mathbb{Z}_{\ge 0}:T^k(x)=1\},
\qquad \inf\varnothing=+\infty.
$$

Thus $\tau(1)=0$, and $\tau(x)=+\infty$ if the orbit never reaches $1$. For each nonnegative integer $n$, define

$$
A_n=\bigl|\{x\in\mathbb{Z}_{>0}:\tau(x)=n\}\bigr|.
$$

Since $T(x)\ge x/2$, every solution of $T^n(x)=1$ satisfies $x\le 2^n$. Hence each $A_n$ is finite.

## Main theorem

The first-hit counts have exponential growth rate

$$
\lim_{n\to\infty} A_n^{1/n}=\frac{3+\sqrt{21}}{6}.
$$

## Read the proof

[FirstHit.lean](FirstHit.lean) defines the finite set `firsts n` whose cardinality is $A_n$. The bound $x \le 2^n$ ensures that restricting the count to this range omits no first hits. The theorem `mem_firsts` gives the exact membership criterion.

Let $R=(3+\sqrt{21})/6$. In [GrowthProof.lean](GrowthProof.lean), `Direct.growth_of_blocks` combines two estimates.

- [Upper](GrowthProof/Upper.lean) supplies a vanishing error term for the upper bound on the middle layers. Each layer groups orbits with the same number of odd steps.
- For each $0<a<\log R$, [Lower](GrowthProof/Lower.lean) uses the ternary residue estimates from [Balls](GrowthProof/Balls.lean) to construct the blocks that yield the lower bound.

## Reproduce the check

Run from the repository root with elan installed and network access for dependencies. Lean and Mathlib are pinned to `v4.37.0-rc1`.

```bash
lake exe cache get
lake build FirstHit GrowthProof
lake env lean -j2 -DwarningAsError=true Audit.lean
```

### Expected output for the theorem and its axioms

```text
FirstHit.firstHit_growth_rate : FirstHit.FirstHitGrowthRate
'FirstHit.firstHit_growth_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Audit.lean](Audit.lean) checks the type of the main theorem and rejects any axiom outside the three listed above. It then traces dependencies from the main theorem within the `GrowthProof` modules. These modules define theorems in the `FirstHit` namespace, including its subnamespaces `FirstHit.Finite` and `FirstHit.Ternary`. A `Check usage` message flags a named theorem from these modules that the traversal did not reach.

## Background

The ideas behind this project draw on [Stationary inverse laws](https://rstation.ai/problems/collatz/papers/127) · [RStation #219](https://rstation.ai/r/collatz/posts/219).

## Licenses

Copyright © 2026 mythomori

- The Lean source files are licensed under the [Apache License, Version 2.0](LICENSE-APACHE).
- This README and [Proof.pdf](Proof.pdf) are licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). The [full license text](LICENSE-CC-BY-4.0) is included in this repository.
