import CC7.Basic
/-! The bisection tree: its leaves cover the root box. -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [LE R] [IsLinearOrder R]

structure Box (R : Type u) where
  lo : Fin 6 → R
  hi : Fin 6 → R

def Box.mem (B : Box R) (x : Fin 6 → R) : Prop := ∀ k, B.lo k ≤ x k ∧ x k ≤ B.hi k

def Box.setHi (B : Box R) (k : Fin 6) (v : R) : Box R := ⟨B.lo, fun j => if j = k then v else B.hi j⟩
def Box.setLo (B : Box R) (k : Fin 6) (v : R) : Box R := ⟨fun j => if j = k then v else B.lo j, B.hi⟩

inductive Tree (R : Type u) where
  | leaf : Tree R
  | node (k : Fin 6) (mid : R) (left right : Tree R) : Tree R

def leaves : Tree R → Box R → List (Box R)
  | .leaf, B => [B]
  | .node k mid l r, B => leaves l (B.setHi k mid) ++ leaves r (B.setLo k mid)

theorem covered (x : Fin 6 → R) : ∀ (t : Tree R) (B : Box R), B.mem x → ∃ L ∈ leaves t B, L.mem x
  | .leaf, B, h => ⟨B, by simp [leaves], h⟩
  | .node k mid l r, B, h => by
    rcases Std.le_total (a := x k) (b := mid) with hk | hk
    · have hl : (B.setHi k mid).mem x := by
        intro j
        simp only [Box.setHi]
        by_cases e : j = k
        · subst e; simp only [ite_true]; exact ⟨(h j).1, hk⟩
        · simp only [e, ite_false]; exact h j
      obtain ⟨L, hL, hx⟩ := covered x l _ hl
      exact ⟨L, by simp only [leaves, List.mem_append]; exact Or.inl hL, hx⟩
    · have hr : (B.setLo k mid).mem x := by
        intro j
        simp only [Box.setLo]
        by_cases e : j = k
        · subst e; simp only [ite_true]; exact ⟨hk, (h j).2⟩
        · simp only [e, ite_false]; exact h j
      obtain ⟨L, hL, hx⟩ := covered x r _ hr
      exact ⟨L, by simp only [leaves, List.mem_append]; exact Or.inr hL, hx⟩

end CC7
