/-! Common setting: an arbitrary linearly ordered field `R` (the real numbers are one). No Mathlib. -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- sum over the seven bodies -/
def sum7 (f : Fin 7 → R) : R := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem sum7_congr {f g : Fin 7 → R} (h : ∀ i, f i = g i) : sum7 f = sum7 g := by
  have : f = g := funext h
  rw [this]

theorem sum7_add (f g : Fin 7 → R) : sum7 (fun i => f i + g i) = sum7 f + sum7 g := by
  simp only [sum7]; grind

theorem sum7_mul (c : R) (f : Fin 7 → R) : sum7 (fun i => c * f i) = c * sum7 f := by
  simp only [sum7]; grind

theorem sum7_comm (f : Fin 7 → Fin 7 → R) :
    sum7 (fun i => sum7 (fun j => f i j)) = sum7 (fun j => sum7 (fun i => f i j)) := by
  simp only [sum7]; grind

theorem sum7_nonneg {f : Fin 7 → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum7 f := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  unfold sum7; grind

theorem sum7_eq_zero_of_nonpos {f : Fin 7 → R} (h : ∀ i, 0 ≤ f i) (hs : sum7 f ≤ 0) : ∀ i, f i = 0 := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  unfold sum7 at hs
  have key : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 := by grind
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := key
  intro i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6

/-- cyclic relabelling of the summation index does not change the sum -/
theorem sum7_shift (f : Fin 7 → R) (s : Fin 7) : sum7 (fun i => f (i + s)) = sum7 f := by
  match s with
  | 0 => simp [sum7]
  | 1 => simp [sum7]; grind
  | 2 => simp [sum7]; grind
  | 3 => simp [sum7]; grind
  | 4 => simp [sum7]; grind
  | 5 => simp [sum7]; grind
  | 6 => simp [sum7]; grind

end CC7
