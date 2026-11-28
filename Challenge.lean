module

public import Mathlib

/-!
# The Turán graph maximises the augmented Sombor index among `k`-partite graphs

Xu, Das and Bera, *Czechoslovak Math. J.* 76(3) (2026) 1077–1110 (arXiv:2606.26509v2), Section 4, define for a
graph `Ω` "with at least three vertices and no component isomorphic to `P₂`" the **augmented Sombor index**

  `ASO(Ω) = ∑_{vᵢvⱼ ∈ E(Ω)} √((dᵢ² + dⱼ²) / (dᵢ + dⱼ − 2))`,

where `dᵢ` is the degree of `vᵢ`, and state

**Conjecture 4.1.** For any `k`-partite graph `Ω` of order `n`, `ASO(Ω) ≤ ASO(Tₙ(k))`, with equality if and only if
`Ω ≅ Tₙ(k)`. Here `Tₙ(k)` is the Turán graph, the complete `k`-partite graph of order `n` whose parts differ in size
by at most one.

(The paper prints the right-hand side as a closed formula meant to be `ASO(Tₙ(k))`. As printed, that formula has two
typos: the cross term has denominator `n − 2` instead of `2n − ⌈n/k⌉ − ⌊n/k⌋ − 2`, and one square root is missing.
Read literally it is false already for `Ω = Tₙ(k)`. We therefore state the bound as `ASO(Tₙ(k))`, which is what the
paper's text says.)

## Encoding

* Graphs are `SimpleGraph V` on an arbitrary finite vertex type `V` of order `n = Fintype.card V ≥ 3`.
* `k`-partite means `G.Colorable k`: the vertices split into `k` independent sets, some possibly empty.
* "No component isomorphic to `P₂`" means that no edge has both endpoints of degree `1`. This is exactly the
  condition under which every denominator `dᵢ + dⱼ − 2` is positive. A connected graph on `≥ 3` vertices satisfies
  it; the second theorem states that special case separately.
* `Tₙ(k)` is Mathlib's `turanGraph n k` on `Fin n` (vertices `v, w` adjacent iff `v % k ≠ w % k`).
* `aso G` is the sum, over the edge set, of `√((d_u² + d_v²)/(d_u + d_v − 2))` computed in `ℝ`.
-/

@[expose] public section

namespace AsoTuran

open SimpleGraph

open Classical in
/-- The augmented Sombor index `ASO(G) = ∑_{uv ∈ E(G)} √((d_u² + d_v²) / (d_u + d_v − 2))`. -/
noncomputable def aso {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun u v => Real.sqrt (((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
        ((G.degree u : ℝ) + (G.degree v : ℝ) - 2)),
      fun u v => by simp only [add_comm]⟩ e

open Classical in
/-- **Xu–Das–Bera, Conjecture 4.1.** Let `G` be a `k`-partite graph of order `n ≥ 3` with no component isomorphic
to `P₂`. Then `ASO(G) ≤ ASO(Tₙ(k))`, with equality if and only if `G ≅ Tₙ(k)`. -/
theorem conjecture_4_1 {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hk : G.Colorable k)
    (hP₂ : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) :
    aso G ≤ aso (turanGraph (Fintype.card V) k) ∧
      (aso G = aso (turanGraph (Fintype.card V) k) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) k)) := by
  sorry

/-- Conjecture 4.1 for connected graphs, the setting in which the paper's abstract defines `ASO`. -/
theorem conjecture_4_1_connected {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hk : G.Colorable k) (hc : G.Connected) :
    aso G ≤ aso (turanGraph (Fintype.card V) k) ∧
      (aso G = aso (turanGraph (Fintype.card V) k) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) k)) := by
  sorry

end AsoTuran

end
