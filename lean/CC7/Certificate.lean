import CC7.Basic
/-! Proposition (certificate): a non-negative multiplier vector proves that the relaxed linear
system has no solution.  This is the statement every discarded box of the computation relies on. -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- one linear inequality  `a · m ≤ b` -/
structure Row (R : Type u) where
  a : Fin 7 → R
  b : R

def dot (a m : Fin 7 → R) : R := sum7 (fun j => a j * m j)

/-- `c = Aᵀ y`, where each row comes with its multiplier -/
def combine : List (Row R × R) → Fin 7 → R
  | [], _ => 0
  | p :: ps, j => p.2 * p.1.a j + combine ps j

/-- `yᵀ b` -/
def rhs : List (Row R × R) → R
  | [] => 0
  | p :: ps => p.2 * p.1.b + rhs ps

/-- masses at least `μ`, total mass one, all inequalities satisfied -/
def Feasible (μ : R) (rows : List (Row R × R)) (m : Fin 7 → R) : Prop :=
  (∀ j, μ ≤ m j) ∧ sum7 m = 1 ∧ ∀ p ∈ rows, dot p.1.a m ≤ p.1.b

theorem dot_combine_le (m : Fin 7 → R) :
    ∀ rows : List (Row R × R), (∀ p ∈ rows, 0 ≤ p.2) → (∀ p ∈ rows, dot p.1.a m ≤ p.1.b) →
      dot (combine rows) m ≤ rhs rows
  | [], _, _ => by
    simp only [dot, sum7, combine, rhs]; grind
  | p :: ps, hy, hm => by
    have ih := dot_combine_le m ps (fun q hq => hy q (List.mem_cons_of_mem _ hq))
      (fun q hq => hm q (List.mem_cons_of_mem _ hq))
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (hm p List.mem_cons_self) (hy p List.mem_cons_self)
    have split : dot (combine (p :: ps)) m = p.2 * dot p.1.a m + dot (combine ps) m := by
      simp only [dot, sum7, combine]; grind
    rw [split]
    simp only [rhs]
    grind

theorem lower_bound (c m : Fin 7 → R) (μ cmin : R) (hc : ∀ j, cmin ≤ c j) (hm : ∀ j, μ ≤ m j)
    (hs : sum7 m = 1) : μ * sum7 c + (1 - 7 * μ) * cmin ≤ dot c m := by
  have pos : 0 ≤ sum7 (fun j => (c j - cmin) * (m j - μ)) := by
    apply sum7_nonneg
    intro j
    have h1 : 0 ≤ c j - cmin := by have := hc j; grind
    have h2 : 0 ≤ m j - μ := by have := hm j; grind
    exact OrderedRing.mul_nonneg h1 h2
  have id : sum7 (fun j => (c j - cmin) * (m j - μ))
      = dot c m - μ * sum7 c - cmin * sum7 m + 7 * μ * cmin := by
    simp only [dot, sum7]; grind
  rw [id, hs] at pos
  grind

/-- **Certificate soundness.** -/
theorem certificate_sound (rows : List (Row R × R)) (hy : ∀ p ∈ rows, 0 ≤ p.2) (μ cmin : R)
    (hmin : ∀ j, cmin ≤ combine rows j)
    (hgap : rhs rows < μ * sum7 (combine rows) + (1 - 7 * μ) * cmin) :
    ¬ ∃ m, Feasible μ rows m := by
  intro ⟨m, hm, hs, hr⟩
  have h1 := dot_combine_le m rows hy hr
  have h2 := lower_bound (combine rows) m μ cmin hmin hm hs
  grind

end CC7
