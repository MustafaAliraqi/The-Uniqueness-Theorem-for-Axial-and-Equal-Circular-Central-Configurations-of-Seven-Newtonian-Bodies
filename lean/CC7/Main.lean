import CC7.Certificate
import CC7.Tree
/-! Assembly of the argument. The analytic and numerical facts enter as explicit hypotheses. -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The box carries a certificate: every solution in it would satisfy a linear system that the
multipliers show to be infeasible. -/
def Certified (S : (Fin 6 → R) → (Fin 7 → R) → Prop) (B : Box R) : Prop :=
  ∃ (rows : List (Row R × R)) (μ cmin : R),
    (∀ x m, B.mem x → S x m → Feasible μ rows m) ∧ (∀ p ∈ rows, 0 ≤ p.2) ∧
    (∀ j, cmin ≤ combine rows j) ∧ rhs rows < μ * sum7 (combine rows) + (1 - 7 * μ) * cmin

theorem certified_excludes (S : (Fin 6 → R) → (Fin 7 → R) → Prop) (B : Box R) (h : Certified S B)
    (x : Fin 6 → R) (m : Fin 7 → R) (hx : B.mem x) : ¬ S x m := by
  intro hs
  obtain ⟨rows, μ, cmin, sound, hy, hmin, hgap⟩ := h
  exact certificate_sound rows hy μ cmin hmin hgap ⟨m, sound x m hx hs⟩

/-- `S x m`: the masses `m` with gaps `x` form a solution. If every leaf of the bisection tree is
excluded, certified, or only contains regular solutions, then every solution is regular. -/
theorem main_conditional (S Regular : (Fin 6 → R) → (Fin 7 → R) → Prop) (root : Box R) (t : Tree R)
    (hroot : ∀ x m, S x m → root.mem x)
    (hleaf : ∀ L ∈ leaves t root,
      (∀ x m, L.mem x → ¬ S x m) ∨ Certified S L ∨ (∀ x m, L.mem x → S x m → Regular x m)) :
    ∀ x m, S x m → Regular x m := by
  intro x m h
  obtain ⟨L, hL, hx⟩ := covered x t root (hroot x m h)
  rcases hleaf L hL with d | c | k
  · exact absurd h (d x m hx)
  · exact absurd h (certified_excludes S L c x m hx)
  · exact k x m hx h

end CC7
