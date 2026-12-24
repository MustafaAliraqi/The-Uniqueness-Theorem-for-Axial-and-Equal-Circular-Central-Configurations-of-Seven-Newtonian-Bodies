import CC7.Basic
/-! If neighbouring gaps differ by a factor of at most 15, no gap is tiny.
The factor 15 itself comes from trigonometric bounds (paper) and is a hypothesis here. -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem gap_zero (g : Fin 7 → R) (hf : ∀ i, g (i + 1) ≤ 15 * g i) (hb : ∀ i, g i ≤ 15 * g (i + 1)) :
    sum7 g ≤ 7 * 3375 * g 0 := by
  have a1 : g 1 ≤ 15 * g 0 := hf 0
  have a2 : g 2 ≤ 15 * g 1 := hf 1
  have a3 : g 3 ≤ 15 * g 2 := hf 2
  have a6 : g 6 ≤ 15 * g 0 := hb 6
  have a5 : g 5 ≤ 15 * g 6 := hb 5
  have a4 : g 4 ≤ 15 * g 5 := hb 4
  have b1 : g 0 ≤ 15 * g 1 := hb 0
  have nonneg : 0 ≤ g 0 := by grind
  unfold sum7
  grind

theorem gap_lower (g : Fin 7 → R) (hf : ∀ i, g (i + 1) ≤ 15 * g i) (hb : ∀ i, g i ≤ 15 * g (i + 1))
    (i : Fin 7) : sum7 g ≤ 7 * 3375 * g i := by
  have e : ∀ a b : Fin 7, a + 1 + b = a + b + 1 := by decide
  have z : ∀ b : Fin 7, 0 + b = b := by decide
  have h := gap_zero (fun k => g (k + i))
    (fun k => by simp only [e k i]; exact hf (k + i))
    (fun k => by simp only [e k i]; exact hb (k + i))
  simp only [z i] at h
  rw [sum7_shift g i] at h
  exact h

end CC7
