module

/-!
# Normal-play subtraction games
-/

@[expose] public section

namespace Subtraction

/-- Normal play on one heap. `L x` means a loss for the player to move.
Every legal subtraction must hand the opponent a winning position.
The quantifier includes heap zero and every heap below the least move. -/
def IsOutcome (moves : List Nat) (L : Nat → Prop) : Prop :=
  ∀ x : Nat, L x ↔ ∀ s ∈ moves, s ≤ x → ¬ L (x - s)

/-- In the sink convention a move reaching or passing zero wins.
Natural subtraction sends all such targets to the terminal heap zero. -/
def IsSink (S : List Nat) (L : Nat → Prop) : Prop :=
  L 0 ∧ ∀ x : Nat, 0 < x → (L x ↔ ∀ s ∈ S, ¬ L (x-s))

/-- A positive period, starting at heap `b` (inclusive). -/
def Repeats (L : Nat → Prop) (b p : Nat) : Prop :=
  0 < p ∧ ∀ x : Nat, b ≤ x → (L (x+p) ↔ L x)

/-- The game has an outcome sequence. For every such sequence we specify
all valid starting points and all positive periods, including nonminimal ones. -/
def Exact (moves : List Nat) (onset period : Nat) : Prop :=
  (∃ L, IsOutcome moves L) ∧
  ∀ L, IsOutcome moves L → ∀ b p : Nat,
    Repeats L b p ↔ onset ≤ b ∧ 0 < p ∧ period ∣ p

/-- The 90 fixed legal subtractions in the first family. -/
def base : List Nat :=
  [2, 5, 7, 8, 10, 11, 12, 16, 17, 19, 21, 22,
   27, 29, 33, 35, 38, 40, 41, 42, 47, 49, 52, 54,
   57, 58, 59, 60, 61, 64, 66, 68, 71, 72, 75, 76,
   77, 82, 85, 87, 91, 94, 97, 99, 100, 101, 105, 107,
   109, 112, 115, 117, 121, 123, 125, 128, 129, 133, 135, 138,
   139, 141, 143, 148, 149, 157, 159, 169, 172, 174, 179, 181,
   188, 190, 193, 196, 197, 198, 204, 209, 215, 220, 227, 229,
   234, 235, 239, 244, 247, 250]

/-- The only move that varies with the word length. -/
def longMove (n : Nat) : Nat := 256*n - 122

/-- Number of heap sizes per complete turn of the counter. -/
def turn (n : Nat) : Nat := 256 * (n * 2^n)

/-- The least excluded value rule for Sprague-Grundy values. The chosen
value is absent among the options, and every smaller value is present. -/
def IsGrundy (S : List Nat) (g : Nat → Nat) : Prop :=
  ∀ x : Nat, (∀ s ∈ S, s ≤ x → g (x-s) ≠ g x) ∧
    ∀ v < g x, ∃ s ∈ S, s ≤ x ∧ g (x-s) = v

def GrundyRepeats (g : Nat → Nat) (b p : Nat) : Prop :=
  0 < p ∧ ∀ x : Nat, b ≤ x → g (x+p) = g x

/-- Existence, a finite-state upper bound for some repeat, and
necessary conditions on all repeats of every Grundy sequence. -/
def GrundyBounds (S : List Nat) (c onset period : Nat) : Prop :=
  (∃ g, IsGrundy S g) ∧
  ∀ g, IsGrundy S g →
    (∃ b p, b+p ≤ (S.length+1)^c ∧ GrundyRepeats g b p) ∧
    ∀ b p, GrundyRepeats g b p → onset ≤ b ∧ period ∣ p

/-- Every losing position in the construction has one of these residues. -/
def offsets : List Nat :=
  [0, 1, 4, 24, 32, 74, 120, 146, 154, 164, 177, 226, 232, 242]

/-- Residues whose translation of the offsets is disjoint from the offsets. -/
def freeResidues : List Nat :=
  (List.range 256).filter fun r =>
    offsets.all fun i => !offsets.contains ((i+r) % 256)

/-- The moves 256i + 2 for i from 1 to k, listed in descending order. -/
def padding : Nat → List Nat
  | 0 => []
  | k+1 => (256*(k+1)+2) :: padding k

end Subtraction
