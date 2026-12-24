import CC7.Threshold
/-! Small masses are impossible below the threshold.

`Hint / 10^6` bounds `H(θ*)` from above, where `θ*` places bodies 1-6 at the vertices of a regular
hexagon and body 7 at 330 degrees. We prove `mᵀ Hint m < 750000`, that is `f < 3/8`, on
`{m ≥ 0, Σ m = 1, m₇ ≤ 1/64}` by a sum-of-squares certificate with integer coefficients.
This replaces the face enumeration of the paper. The trigonometric inequalities
`10^6 g(angle) ≤ Hint` are not proved here (`code/verify.py` checks them with intervals). -/
namespace CC7
open Lean.Grind Std

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Hint (i j : Fin 7) : R :=
  match i, j with
  | 0, 0 => 0
  | 0, 1 => 1062501
  | 0, 2 => 764851
  | 0, 3 => 750001
  | 0, 4 => 764851
  | 0, 5 => 1062501
  | 0, 6 => 1948599
  | 1, 0 => 1062501
  | 1, 1 => 0
  | 1, 2 => 1062501
  | 1, 3 => 764851
  | 1, 4 => 750001
  | 1, 5 => 764851
  | 1, 6 => 832107
  | 2, 0 => 764851
  | 2, 1 => 1062501
  | 2, 2 => 0
  | 2, 3 => 1062501
  | 2, 4 => 764851
  | 2, 5 => 750001
  | 2, 6 => 750892
  | 3, 0 => 750001
  | 3, 1 => 764851
  | 3, 2 => 1062501
  | 3, 3 => 0
  | 3, 4 => 1062501
  | 3, 5 => 764851
  | 3, 6 => 750892
  | 4, 0 => 764851
  | 4, 1 => 750001
  | 4, 2 => 764851
  | 4, 3 => 1062501
  | 4, 4 => 0
  | 4, 5 => 1062501
  | 4, 6 => 832107
  | 5, 0 => 1062501
  | 5, 1 => 764851
  | 5, 2 => 750001
  | 5, 3 => 764851
  | 5, 4 => 1062501
  | 5, 5 => 0
  | 5, 6 => 1948599
  | 6, 0 => 1948599
  | 6, 1 => 832107
  | 6, 2 => 750892
  | 6, 3 => 750892
  | 6, 4 => 832107
  | 6, 5 => 1948599
  | 6, 6 => 0

def lin0 (m : Fin 7 → R) : R := (1062501) * m 0 + (-297650) * m 1 + (-14850) * m 2 + (14850) * m 3 + (297650) * m 4 + (-1062501) * m 5
def lin1 (m : Fin 7 → R) : R := (-812654952351) * m 0 + (1852967804852) * m 1 + (-652705087650) * m 2 + (-11358037350) * m 3 + (436405224850) * m 4 + (-812654952351) * m 5 + (2372547732984) * m 6
def lin2 (m : Fin 7 → R) : R := (-541729652938554851) * m 0 + (-541729652938554851) * m 1 + (2067864765066289553) * m 2 + (-812083312503692800) * m 3 + (369407506253067800) * m 4 + (-541729652938554851) * m 5 + (3014052291321584629) * m 6
def lin3 (m : Fin 7 → R) : R := (-320391749813242351) * m 0 + (-320391749813242351) * m 1 + (-320391749813242351) * m 2 + (1761852307756662204) * m 3 + (-480285308503692800) * m 4 + (-320391749813242351) * m 5 + (2371914484645876129) * m 6
def lin4 (m : Fin 7 → R) : R := (-1077351) * m 0 + (-1077351) * m 1 + (-1077351) * m 2 + (-1077351) * m 3 + (5386755) * m 4 + (-1077351) * m 5 + (2070554) * m 6

set_option maxRecDepth 100000 in
set_option linter.unusedSectionVars false in
/-- integer sum-of-squares identity (homogeneous of degree two) -/
theorem identity (m : Fin 7 → R) :
    771733185587684166334006242093017952730852344379899627118110720 * (3000000 * ((m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6) * (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6)) - 4 * quad Hint m)
      = 4866815210238994544422321491531281277755825530552757019570933507785 * ((m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6) * (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6))
      + 1452672864472944809151250195704320189309661533268956221440 * (lin0 m * lin0 m)
      + 544965659730941732887475128922814316346388480 * (lin1 m * lin1 m)
      + 443767471630689568464087979530240 * (lin2 m * lin2 m)
      + 612039906701954967774321071253504 * (lin3 m * lin3 m)
      + 63133176471679240735362365158211086210587074460150132736 * (lin4 m * lin4 m)
      + ((1) * m 0 + (1) * m 1 + (1) * m 2 + (1) * m 3 + (1) * m 4 + (1) * m 5 + (-63) * m 6)
        * (45580168800997576355523802875857352889858023235328204674217504273390 * (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6) - 1418774730850995812746707807219203630622799327425938382974863739575 * ((1) * m 0 + (1) * m 1 + (1) * m 2 + (1) * m 3 + (1) * m 4 + (1) * m 5 + (-63) * m 6)) := by
  simp only [quad, mv, sum7, Hint, lin0, lin1, lin2, lin3, lin4]
  grind (ringSteps := 1000000)

set_option maxRecDepth 100000 in
theorem small_mass (m : Fin 7 → R) (hm : ∀ i, 0 ≤ m i) (hsum : sum7 m = 1) (h7 : 64 * m 6 ≤ 1) :
    4 * quad Hint m < 3000000 := by
  have id := identity (R := R) m
  have hs : (m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6) = 1 := by unfold sum7 at hsum; exact hsum
  have ht : ((1) * m 0 + (1) * m 1 + (1) * m 2 + (1) * m 3 + (1) * m 4 + (1) * m 5 + (-63) * m 6) = 1 - 64 * m 6 := by grind
  rw [hs, ht] at id
  have sq : ∀ (c z : R), 0 ≤ c → 0 ≤ c * (z * z) := by
    intro c z hc
    have h : 0 ≤ z * z := by
      have := OrderedRing.sq_nonneg (a := z)
      grind
    exact OrderedRing.mul_nonneg hc h
  have s0 : (0 : R) ≤ 1452672864472944809151250195704320189309661533268956221440 * (lin0 m * lin0 m) := sq _ _ (by grind)
  have s1 : (0 : R) ≤ 544965659730941732887475128922814316346388480 * (lin1 m * lin1 m) := sq _ _ (by grind)
  have s2 : (0 : R) ≤ 443767471630689568464087979530240 * (lin2 m * lin2 m) := sq _ _ (by grind)
  have s3 : (0 : R) ≤ 612039906701954967774321071253504 * (lin3 m * lin3 m) := sq _ _ (by grind)
  have s4 : (0 : R) ≤ 63133176471679240735362365158211086210587074460150132736 * (lin4 m * lin4 m) := sq _ _ (by grind)
  have t0 : (0 : R) ≤ 1 - 64 * m 6 := by grind
  have t1 : 1 - 64 * m 6 ≤ (1 : R) := by have := hm 6; grind
  have c : 1418774730850995812746707807219203630622799327425938382974863739575 * (1 - 64 * m 6) ≤ (1418774730850995812746707807219203630622799327425938382974863739575 : R) * 1 :=
    OrderedRing.mul_le_mul_of_nonneg_left t1 (by grind)
  have e : (0 : R) ≤ 45580168800997576355523802875857352889858023235328204674217504273390 * 1 - 1418774730850995812746707807219203630622799327425938382974863739575 * (1 - 64 * m 6) := by grind
  have last := OrderedRing.mul_nonneg t0 e
  have pos : (0 : R) < 4866815210238994544422321491531281277755825530552757019570933507785 * (1 * 1) := by grind
  have big : (0 : R) < 771733185587684166334006242093017952730852344379899627118110720 * (3000000 * (1 * 1) - 4 * quad Hint m) := by grind
  have N0 : (0 : R) < 771733185587684166334006242093017952730852344379899627118110720 := by grind
  have key : (0 : R) < 3000000 * (1 * 1) - 4 * quad Hint m := by
    by_cases h : 3000000 * (1 * 1) - 4 * quad Hint m ≤ (0 : R)
    · have := OrderedRing.mul_le_mul_of_nonneg_left h (show (0 : R) ≤ 771733185587684166334006242093017952730852344379899627118110720 by grind)
      grind
    · grind
  grind

/-- Consequence for a central configuration (hypotheses as in `subthreshold`, plus minimality of
`m` against the fixed hexagon configuration `θ*` for every cyclic relabelling). -/
theorem masses_large (H Hstar : Fin 7 → Fin 7 → R) (hsym : ∀ i j, H i j = H j i)
    (hge : ∀ i j, i ≠ j → (3 : R) / 4 ≤ H i j) (hadj : ∀ i, (3 : R) / 4 < H i (i + 1))
    (m : Fin 7 → R) (hm : ∀ i, 0 < m i) (hsum : sum7 m = 1) (κ : R) (hcrit : ∀ i, mv H m i = κ)
    (hmin : quad H m ≤ quad H (shift 1 m)) (hstar : ∀ s, quad H m ≤ quad Hstar (shift s m))
    (hbound : ∀ i j, 1000000 * Hstar i j ≤ Hint i j) : ∀ i, 1 < 64 * m i := by
  intro i
  by_cases hk : κ ≤ (3 : R) / 4
  · have eq := subthreshold H hsym hge hadj m hm hsum κ hcrit hmin hk
    have : sum7 m = 7 * m 0 := by
      unfold sum7; rw [eq 1, eq 2, eq 3, eq 4, eq 5, eq 6]; grind
    have := eq i; grind
  · by_cases hi : 64 * m i ≤ 1
    case neg => grind
    have hk' : (3 : R) / 4 < κ := by grind
    have hq : quad H m = κ := by
      have : quad H m = sum7 (fun j => κ * m j) := by
        unfold quad; exact sum7_congr (fun j => by rw [hcrit j]; grind)
      rw [this, sum7_mul, hsum]; grind
    have last : ∀ i : Fin 7, 6 + (i + 1) = i := by decide
    let n := shift (i + 1) m
    have hn : ∀ j, 0 ≤ n j := by
      intro j; have := hm (j + (i + 1)); simp only [n, shift]; grind
    have hns : sum7 n = 1 := by
      simp only [n]; unfold shift; rw [sum7_shift m (i + 1)]; exact hsum
    have h6 : 64 * n 6 ≤ 1 := by simp only [n, shift, last i]; exact hi
    have small := small_mass n hn hns h6
    have mono : 1000000 * quad Hstar n ≤ quad Hint n := by
      have row : ∀ a, 1000000 * (n a * mv Hstar n a) ≤ n a * mv Hint n a := by
        intro a
        have inner : 1000000 * mv Hstar n a ≤ mv Hint n a := by
          have t : ∀ b, 1000000 * (Hstar a b * n b) ≤ Hint a b * n b := by
            intro b
            have := OrderedRing.mul_le_mul_of_nonneg_right (hbound a b) (hn b)
            grind
          have := t 0; have := t 1; have := t 2; have := t 3; have := t 4; have := t 5; have := t 6
          unfold mv sum7; grind
        have := OrderedRing.mul_le_mul_of_nonneg_left inner (hn a)
        grind
      have := row 0; have := row 1; have := row 2; have := row 3; have := row 4; have := row 5
      have := row 6
      unfold quad sum7; grind
    have := hstar (i + 1)
    grind

end CC7
