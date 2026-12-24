import CC7.Basic
/-! Wang's sub-threshold criterion (the algebraic core). -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- `(H m)_i` -/
def mv (H : Fin 7 → Fin 7 → R) (m : Fin 7 → R) (i : Fin 7) : R := sum7 (fun j => H i j * m j)
/-- `mᵀ H m` (twice the function `f` of the paper) -/
def quad (H : Fin 7 → Fin 7 → R) (m : Fin 7 → R) : R := sum7 (fun i => m i * mv H m i)
/-- cyclic relabelling -/
def shift (s : Fin 7) (m : Fin 7 → R) : Fin 7 → R := fun i => m (i + s)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem quad_add (H : Fin 7 → Fin 7 → R) (hsym : ∀ i j, H i j = H j i) (m y : Fin 7 → R) :
    quad H (fun i => m i + y i) = quad H m + 2 * sum7 (fun i => y i * mv H m i) + quad H y := by
  simp only [quad, mv, sum7]
  simp only [hsym 1 0, hsym 2 0, hsym 3 0, hsym 4 0, hsym 5 0, hsym 6 0,
    hsym 2 1, hsym 3 1, hsym 4 1, hsym 5 1, hsym 6 1,
    hsym 3 2, hsym 4 2, hsym 5 2, hsym 6 2,
    hsym 4 3, hsym 5 3, hsym 6 3, hsym 5 4, hsym 6 4, hsym 6 5]
  grind

/-- If `H m = κ·1`, the masses are positive, `m` minimises under one cyclic shift and `κ ≤ 3/4`,
then all masses are equal. -/
theorem subthreshold (H : Fin 7 → Fin 7 → R) (hsym : ∀ i j, H i j = H j i)
    (hge : ∀ i j, i ≠ j → (3 : R) / 4 ≤ H i j) (hadj : ∀ i, (3 : R) / 4 < H i (i + 1))
    (m : Fin 7 → R) (hm : ∀ i, 0 < m i) (hsum : sum7 m = 1) (κ : R) (hcrit : ∀ i, mv H m i = κ)
    (hmin : quad H m ≤ quad H (shift 1 m)) (hκ : κ ≤ (3 : R) / 4) : ∀ i, m i = m 0 := by
  -- ratios  ξ_i = (m_{i+1} - m_i) / m_i
  let ξ : Fin 7 → R := fun i => (m (i + 1) - m i) / m i
  have hξ : ∀ i, ξ i * m i = m (i + 1) - m i := by
    intro i
    have := hm i
    have ne : m i ≠ 0 := by grind
    exact Field.div_mul_cancel ne
  let y : Fin 7 → R := fun i => ξ i * m i
  have hy0 : sum7 y = 0 := by
    have h1 : sum7 y = sum7 (fun i => m (i + 1)) - sum7 m := by
      have : sum7 y = sum7 (fun i => m (i + 1) + (-1) * m i) :=
        sum7_congr (fun i => by simp only [y, hξ i]; grind)
      rw [this, sum7_add, sum7_mul]; grind
    rw [h1, sum7_shift m 1]; grind
  let w : Fin 7 → Fin 7 → R := fun i j => H i j - κ
  have hw : ∀ i, sum7 (fun j => w i j * m j) = 0 := by
    intro i
    have : sum7 (fun j => w i j * m j) = sum7 (fun j => H i j * m j + (-κ) * m j) :=
      sum7_congr (fun j => by simp only [w]; grind)
    rw [this, sum7_add, sum7_mul, hsum]
    have := hcrit i
    unfold mv at this
    rw [this]; grind
  let T : Fin 7 → Fin 7 → R := fun i j => w i j * m i * m j * ((ξ i - ξ j) * (ξ i - ξ j))
  -- every term is non-negative
  have hT : ∀ i j, 0 ≤ T i j := by
    intro i j
    by_cases e : i = j
    · subst e; simp only [T]; grind
    · have h1 : 0 ≤ w i j := by have := hge i j e; simp only [w]; grind
      have h2 : 0 ≤ m i := by have := hm i; grind
      have h3 : 0 ≤ m j := by have := hm j; grind
      have h4 : 0 ≤ (ξ i - ξ j) * (ξ i - ξ j) := by
        have := OrderedRing.sq_nonneg (a := ξ i - ξ j)
        grind
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 h2) h3) h4
  -- the sum of all terms equals  -2 yᵀHy
  have hS : sum7 (fun i => sum7 (fun j => T i j)) = (-2) * quad H y := by
    have split : sum7 (fun i => sum7 (fun j => T i j))
        = sum7 (fun i => (ξ i * ξ i * m i) * sum7 (fun j => w i j * m j))
          + sum7 (fun i => sum7 (fun j => (ξ j * ξ j * m j) * (w i j * m i)))
          + (-2) * sum7 (fun i => y i * sum7 (fun j => w i j * y j)) := by
      have row : ∀ i, sum7 (fun j => T i j)
          = (ξ i * ξ i * m i) * sum7 (fun j => w i j * m j)
            + sum7 (fun j => (ξ j * ξ j * m j) * (w i j * m i))
            + (-2) * (y i * sum7 (fun j => w i j * y j)) := by
        intro i
        rw [← sum7_mul, ← sum7_mul, ← sum7_mul, ← sum7_add, ← sum7_add]
        exact sum7_congr (fun j => by simp only [T, y]; grind)
      rw [sum7_congr row, sum7_add, sum7_add, sum7_mul]
    have A : sum7 (fun i => (ξ i * ξ i * m i) * sum7 (fun j => w i j * m j)) = 0 := by
      have : ∀ i, (ξ i * ξ i * m i) * sum7 (fun j => w i j * m j) = 0 := by
        intro i; rw [hw i]; grind
      rw [sum7_congr this]; simp only [sum7]; grind
    have B : sum7 (fun i => sum7 (fun j => (ξ j * ξ j * m j) * (w i j * m i))) = 0 := by
      rw [sum7_comm]
      have : ∀ j, sum7 (fun i => (ξ j * ξ j * m j) * (w i j * m i)) = 0 := by
        intro j
        have sw : sum7 (fun i => w i j * m i) = 0 := by
          have : sum7 (fun i => w i j * m i) = sum7 (fun i => w j i * m i) :=
            sum7_congr (fun i => by simp only [w, hsym i j])
          rw [this, hw j]
        rw [sum7_mul, sw]; grind
      rw [sum7_congr this]; simp only [sum7]; grind
    have C : sum7 (fun i => y i * sum7 (fun j => w i j * y j)) = quad H y := by
      have row : ∀ i, y i * sum7 (fun j => w i j * y j) = y i * mv H y i := by
        intro i
        have : sum7 (fun j => w i j * y j) = sum7 (fun j => H i j * y j + (-κ) * y j) :=
          sum7_congr (fun j => by simp only [w]; grind)
        rw [this, sum7_add, sum7_mul, hy0]
        unfold mv; grind
      exact sum7_congr row
    rw [split, A, B, C]; grind
  -- minimality forces the sum to be non-positive
  have hshift : shift 1 m = fun i => m i + y i := by
    funext i; simp only [shift, y, hξ i]; grind
  have hcross : sum7 (fun i => y i * mv H m i) = 0 := by
    have : ∀ i, y i * mv H m i = κ * y i := by
      intro i; rw [hcrit i]; grind
    rw [sum7_congr this, sum7_mul, hy0]; grind
  have hq : quad H (shift 1 m) = quad H m + quad H y := by
    rw [hshift, quad_add H hsym, hcross]; grind
  have hle : sum7 (fun i => sum7 (fun j => T i j)) ≤ 0 := by
    rw [hS]; rw [hq] at hmin; grind
  have rows0 := sum7_eq_zero_of_nonpos (f := fun i => sum7 (fun j => T i j))
    (fun i => sum7_nonneg (hT i)) hle
  have terms0 : ∀ i j, T i j = 0 := by
    intro i
    exact sum7_eq_zero_of_nonpos (f := fun j => T i j) (hT i) (by rw [rows0 i]; grind)
  -- adjacent bodies: the ratios agree
  have adj : ∀ i, ξ i = ξ (i + 1) := by
    intro i
    have h0 := terms0 i (i + 1)
    have h1 : 0 < w i (i + 1) := by have := hadj i; simp only [w]; grind
    have h2 := hm i
    have h3 := hm (i + 1)
    have pos : 0 < w i (i + 1) * m i * m (i + 1) := OrderedRing.mul_pos (OrderedRing.mul_pos h1 h2) h3
    simp only [T] at h0
    have hd : (ξ i - ξ (i + 1)) * (ξ i - ξ (i + 1)) = 0 := by
      rcases Field.of_mul_eq_zero h0 with h | h
      · grind
      · exact h
    rcases Field.of_mul_eq_zero hd with h | h <;> grind
  have e1 : ξ 1 = ξ 0 := (adj 0).symm
  have e2 : ξ 2 = ξ 0 := (adj 1).symm.trans e1
  have e3 : ξ 3 = ξ 0 := (adj 2).symm.trans e2
  have e4 : ξ 4 = ξ 0 := (adj 3).symm.trans e3
  have e5 : ξ 5 = ξ 0 := (adj 4).symm.trans e4
  have e6 : ξ 6 = ξ 0 := (adj 5).symm.trans e5
  have h0 : ξ 0 = 0 := by
    have hs : sum7 y = ξ 0 * sum7 m := by
      rw [← sum7_mul]
      apply sum7_congr
      intro i
      simp only [y]
      match i with
      | 0 => rfl
      | 1 => rw [e1]
      | 2 => rw [e2]
      | 3 => rw [e3]
      | 4 => rw [e4]
      | 5 => rw [e5]
      | 6 => rw [e6]
    rw [hy0, hsum] at hs; grind
  have step : ∀ i, ξ i = 0 → m (i + 1) = m i := by
    intro i h
    have := hξ i
    rw [h] at this; grind
  have m1 : m 1 = m 0 := step 0 h0
  have m2 : m 2 = m 0 := (step 1 (e1.trans h0)).trans m1
  have m3 : m 3 = m 0 := (step 2 (e2.trans h0)).trans m2
  have m4 : m 4 = m 0 := (step 3 (e3.trans h0)).trans m3
  have m5 : m 5 = m 0 := (step 4 (e4.trans h0)).trans m4
  have m6 : m 6 = m 0 := (step 5 (e5.trans h0)).trans m5
  intro i
  match i with
  | 0 => rfl
  | 1 => exact m1
  | 2 => exact m2
  | 3 => exact m3
  | 4 => exact m4
  | 5 => exact m5
  | 6 => exact m6

end CC7
