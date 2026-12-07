import Mathlib

open Finset
open scoped BigOperators

/-- The index `v` represents the paper's vertex label `v + 1`. -/
def DDMOGConnectedMinimum.label {n : ℕ} (v : Fin n) : ℤ := (v.val : ℤ) + 1

/-- Definition 1.1 uses the incoming sum minus the outgoing sum. -/
noncomputable def DDMOGConnectedMinimum.weight {n : ℕ} (arc : Fin n → Fin n → Prop) (v : Fin n) : ℤ := by
  classical
  exact (∑ u, if arc u v then label u else 0) -
    ∑ u, if arc v u then label u else 0

/-- Transport the graph across its consecutive labeling to use `Fin n` as the vertices. -/
def DDMOGConnectedMinimum.ConnectedNontrivialDDMOG {n : ℕ} (arc : Fin n → Fin n → Prop) : Prop :=
  Std.Asymm arc ∧
  (∀ v, ∃ u, arc v u ∨ arc u v) ∧
  (SimpleGraph.fromRel arc).Connected ∧
  (∃ magic : ℤ, ∀ v, weight arc v = magic)

noncomputable def DDMOGConnectedMinimum.arcCount {n : ℕ} (arc : Fin n → Fin n → Prop) : ℕ := by
  classical
  exact (univ.filter fun pair : Fin n × Fin n => arc pair.1 pair.2).card

def DDMOGConnectedMinimum.connectedArcCounts (n : ℕ) : Set ℕ :=
  {m | ∃ arc : Fin n → Fin n → Prop, ConnectedNontrivialDDMOG arc ∧ arcCount arc = m}

/-- Theorem 1.14 and Table 2 give the minimum over DDMOGs with no isolated vertices. -/
def DDMOGConnectedMinimum.paperMS (n : ℕ) : Option ℕ :=
  match n with
  | 0 | 1 | 2 | 3 | 4 => none
  | 5 => some 8
  | 6 => some 11
  | 7 => some 12
  | 8 => some 13
  | 9 => some 15
  | n => some (if n % 4 = 2 then 3 * n / 2 + 1 else (3 * n + 1) / 2)

/-- The first exponent counts arcs. The remaining exponents record the vertex weights. -/
abbrev DDMOGConnectedMinimum.LaurentPolynomial (n : ℕ) := AddMonoidAlgebra ℤ (ℕ × (Fin n → ℤ))

def DDMOGConnectedMinimum.weightStep {n : ℕ} (i j : Fin n) (v : Fin n) : ℤ :=
  (if v = j then label i else 0) - (if v = i then label j else 0)

/-- The terms for no arc, the arc from `i` to `j`, and its reversal. -/
noncomputable def DDMOGConnectedMinimum.pairFactor {n : ℕ} (i j : Fin n) : LaurentPolynomial n :=
  1 + AddMonoidAlgebra.single (1, weightStep i j) 1 +
    AddMonoidAlgebra.single (1, -weightStep i j) 1

noncomputable def DDMOGConnectedMinimum.partitionPolynomial {n : ℕ} (p : Finpartition (univ : Finset (Fin n))) :
    LaurentPolynomial n :=
  ∏ block ∈ p.parts,
    ∏ pair ∈ (block ×ˢ block).filter (fun pair => pair.1 < pair.2),
      pairFactor pair.1 pair.2

/-- Integer coefficient of arc degree `m` and weight vector zero after partition inversion. -/
noncomputable def DDMOGConnectedMinimum.connectedCoefficient (n m : ℕ) : ℤ :=
  ∑ p : Finpartition (univ : Finset (Fin n)),
    (-1 : ℤ) ^ (p.parts.card - 1) * (p.parts.card - 1).factorial *
      (partitionPolynomial p).coeff (m, 0)

/-- An answer computed from the coefficients and the bound on the number of unordered pairs.
The one-vertex connected graph has an isolate and is excluded. -/
noncomputable def DDMOGConnectedMinimum.proposedMinimum (n : ℕ) : Option ℕ :=
  if n ≤ 1 then none
  else (List.range (n.choose 2 + 1)).find? fun m => decide (0 < connectedCoefficient n m)

/-- Question 1.15 in coefficient form. Leastness gives attainment and the lower bound. -/
def wishpool_target_prop : Prop :=
  open DDMOGConnectedMinimum in
  ∀ n : ℕ, 0 < n →
    (proposedMinimum n = none ↔ connectedArcCounts n = ∅) ∧
    (∀ m, proposedMinimum n = some m ↔ IsLeast (connectedArcCounts n) m) ∧
    (∀ m, proposedMinimum n = some m →
      ∃ baseline, paperMS n = some baseline ∧
        (m ≠ baseline ↔ connectedCoefficient n baseline = 0))
