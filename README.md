# Babai's Theorem on Long Cycles in Vertex-Transitive Graphs in Lean 4

A complete, sorry-free, self-contained Lean 4 / Mathlib formalization of László Babai's (1979) theorem:

> Every finite connected vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length at least $\sqrt{3n}$.

The statement matches `LovaszConjecture.lovasz_conjecture.variants.babai` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LovaszConjecture.lean) verbatim.

## Proof Overview

The proof in [`LovaszBabai/Proof.lean`](LovaszBabai/Proof.lean) is self-contained over Mathlib (`v4.35.0-rc2`):

1. **Regularity ($d \ge 2$)**: Connectedness, vertex-transitivity, and $n \ge 3$ imply every vertex has the same degree $d \ge 2$.
2. **Degree $d = 2$**: A longest simple path closes into a Hamiltonian cycle of length $n \ge \sqrt{3n}$.
3. **3-Connectivity for $d \ge 3$** (Watkins 1970): Minimum-boundary fragments (atoms) in a connected vertex-transitive graph with $d \ge 3$ have size $1$, implying $G$ is $3$-connected.
4. **Menger's Theorem**: Proved directly by strong induction on edge count via edge deletion.
5. **Longest-Cycle Intersection ($\ge 3$)**: Using $3$-connectivity and Menger's theorem, any two longest cycles in $G$ share at least $3$ vertices.
6. **Automorphism Double Counting**: Summing $|C \cap \varphi(C)| \ge 3$ over $\varphi \in \operatorname{Aut}(G)$ gives $3n \le |C|^2$, hence $\sqrt{3n} \le |C|$.

## Verification

- Toolchain: Lean `v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero `native_decide`, verified with `lake build`, `lake env leanchecker Solution`, and Palomar Comparator.

## Reference

- L. Babai, *Long cycles in vertex-transitive graphs*, Journal of Graph Theory **3**(3) (1979), 301–304. https://doi.org/10.1002/jgt.3190030314

## License

Apache-2.0. See [LICENSE](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
