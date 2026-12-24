import CC7.Certificate
/-! An executable check for one certificate given by integers, and its soundness.

The data produced by `ci/export_lean.py` lists, for one box, the inequalities that receive a non-zero
multiplier, scaled to integers. `check` is evaluated by the Lean kernel (`decide +kernel`), and
`check_sound` shows that a successful check means no mass vector satisfies those inequalities.
That the inequalities are correct bounds for the box is NOT checked here. -/
namespace CC7
open Lean.Grind Std

/-- one inequality `a0 m0 + ... + a6 m6 ≤ b` with multiplier `y`, all integers -/
structure IRow where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  b : Int
  y : Int

/-- `Σ y · f(row)` -/
def sumY (f : IRow → Int) : List IRow → Int
  | [] => 0
  | r :: rs => r.y * f r + sumY f rs

def imin (a b : Int) : Int := if a ≤ b then a else b

/-- all multipliers non-negative and `64 yᵀb < Σ c_j + 57 min c_j`, where `c = Aᵀy` -/
def check (rows : List IRow) : Bool :=
  let c0 := sumY IRow.a0 rows
  let c1 := sumY IRow.a1 rows
  let c2 := sumY IRow.a2 rows
  let c3 := sumY IRow.a3 rows
  let c4 := sumY IRow.a4 rows
  let c5 := sumY IRow.a5 rows
  let c6 := sumY IRow.a6 rows
  let m := imin c0 (imin c1 (imin c2 (imin c3 (imin c4 (imin c5 c6)))))
  rows.all (fun r => decide (0 ≤ r.y)) &&
    decide (64 * sumY IRow.b rows < c0 + c1 + c2 + c3 + c4 + c5 + c6 + 57 * m)

-- negative control: `m0+...+m6 ≤ 2` is satisfiable, so this "certificate" must be rejected
example : check [⟨1, 1, 1, 1, 1, 1, 1, 2, 1⟩] = false := by decide +kernel

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

def IRow.coeff (r : IRow) : Fin 7 → Int
  | 0 => r.a0
  | 1 => r.a1
  | 2 => r.a2
  | 3 => r.a3
  | 4 => r.a4
  | 5 => r.a5
  | 6 => r.a6

def IRow.toRow (r : IRow) : Row R := ⟨fun j => (r.coeff j : R), (r.b : R)⟩

def toSystem (rows : List IRow) : List (Row R × R) := rows.map (fun r => (r.toRow, (r.y : R)))

theorem combine_toSystem (j : Fin 7) : ∀ rows : List IRow,
    combine (toSystem (R := R) rows) j = ((sumY (fun r => r.coeff j) rows : Int) : R)
  | [] => by
    simp only [toSystem, List.map_nil, combine, sumY]
    exact (Ring.intCast_zero).symm
  | r :: rs => by
    have ih := combine_toSystem j rs
    simp only [toSystem, List.map_cons, combine, sumY, IRow.toRow] at ih ⊢
    rw [ih, Ring.intCast_add, Ring.intCast_mul]

theorem rhs_toSystem : ∀ rows : List IRow,
    rhs (toSystem (R := R) rows) = ((sumY IRow.b rows : Int) : R)
  | [] => by
    simp only [toSystem, List.map_nil, rhs, sumY]
    exact (Ring.intCast_zero).symm
  | r :: rs => by
    have ih := rhs_toSystem rs
    simp only [toSystem, List.map_cons, rhs, sumY, IRow.toRow] at ih ⊢
    rw [ih, Ring.intCast_add, Ring.intCast_mul]

theorem cast_le {a b : Int} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have h0 := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub] at h0
  grind

theorem cast_lt {a b : Int} (h : a < b) : (a : R) < (b : R) := by
  have h0 := OrderedRing.pos_intCast_of_pos (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub] at h0
  grind

theorem imin_le_left (a b : Int) : imin a b ≤ a := by unfold imin; split <;> omega
theorem imin_le_right (a b : Int) : imin a b ≤ b := by unfold imin; split <;> omega

/-- **Soundness of the checker.** -/
theorem check_sound (rows : List IRow) (h : check rows = true) :
    ¬ ∃ m : Fin 7 → R, Feasible ((1 : R) / 64) (toSystem rows) m := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hy, hgap⟩ := h
  generalize hm : imin (sumY IRow.a0 rows) (imin (sumY IRow.a1 rows) (imin (sumY IRow.a2 rows)
    (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows)
    (sumY IRow.a6 rows)))))) = mn at hgap
  have low : ∀ j : Fin 7, mn ≤ sumY (fun r => r.coeff j) rows := by
    intro j
    have e0 : sumY (fun r => r.coeff 0) rows = sumY IRow.a0 rows := rfl
    have e1 : sumY (fun r => r.coeff 1) rows = sumY IRow.a1 rows := rfl
    have e2 : sumY (fun r => r.coeff 2) rows = sumY IRow.a2 rows := rfl
    have e3 : sumY (fun r => r.coeff 3) rows = sumY IRow.a3 rows := rfl
    have e4 : sumY (fun r => r.coeff 4) rows = sumY IRow.a4 rows := rfl
    have e5 : sumY (fun r => r.coeff 5) rows = sumY IRow.a5 rows := rfl
    have e6 : sumY (fun r => r.coeff 6) rows = sumY IRow.a6 rows := rfl
    have l0 := imin_le_left (sumY IRow.a0 rows) (imin (sumY IRow.a1 rows) (imin (sumY IRow.a2 rows)
      (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows))))))
    have r0 := imin_le_right (sumY IRow.a0 rows) (imin (sumY IRow.a1 rows) (imin (sumY IRow.a2 rows)
      (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows))))))
    have l1 := imin_le_left (sumY IRow.a1 rows) (imin (sumY IRow.a2 rows)
      (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows)))))
    have r1 := imin_le_right (sumY IRow.a1 rows) (imin (sumY IRow.a2 rows)
      (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows)))))
    have l2 := imin_le_left (sumY IRow.a2 rows)
      (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows))))
    have r2 := imin_le_right (sumY IRow.a2 rows)
      (imin (sumY IRow.a3 rows) (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows))))
    have l3 := imin_le_left (sumY IRow.a3 rows)
      (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows)))
    have r3 := imin_le_right (sumY IRow.a3 rows)
      (imin (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows)))
    have l4 := imin_le_left (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows))
    have r4 := imin_le_right (sumY IRow.a4 rows) (imin (sumY IRow.a5 rows) (sumY IRow.a6 rows))
    have l5 := imin_le_left (sumY IRow.a5 rows) (sumY IRow.a6 rows)
    have r5 := imin_le_right (sumY IRow.a5 rows) (sumY IRow.a6 rows)
    match j with
    | 0 => rw [e0]; omega
    | 1 => rw [e1]; omega
    | 2 => rw [e2]; omega
    | 3 => rw [e3]; omega
    | 4 => rw [e4]; omega
    | 5 => rw [e5]; omega
    | 6 => rw [e6]; omega
  apply certificate_sound (toSystem rows) ?_ ((1 : R) / 64) (mn : R)
  · intro j
    rw [combine_toSystem]
    exact cast_le (low j)
  · have hsum : sum7 (combine (toSystem (R := R) rows))
        = ((sumY IRow.a0 rows + sumY IRow.a1 rows + sumY IRow.a2 rows + sumY IRow.a3 rows
            + sumY IRow.a4 rows + sumY IRow.a5 rows + sumY IRow.a6 rows : Int) : R) := by
      simp only [sum7, combine_toSystem, Ring.intCast_add]
      rfl
    have big := cast_lt (R := R) hgap
    rw [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_mul] at big
    have c64 : ((64 : Int) : R) = 64 := Ring.intCast_ofNat 64
    have c57 : ((57 : Int) : R) = 57 := Ring.intCast_ofNat 57
    rw [c64, c57] at big
    rw [rhs_toSystem, hsum]
    grind
  · intro p hp
    simp only [toSystem, List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact OrderedRing.nonneg_intCast_of_nonneg _ (hy r hr)

end CC7
