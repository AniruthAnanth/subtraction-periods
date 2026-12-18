module

/-!
# Exponential periods and preperiods in ordinary subtraction games

Players alternate subtracting an allowed positive number of chips from a
single heap. A player with no legal move loses. No initial outcomes are
supplied as additional data. The statements use only Lean core.

The first theorem gives explicit moves and exact timing. The second
isolates the growth assertion and keeps the base fixed across all bounds.
The remaining claims quantify the Grundy consequences, the polynomial
comparison, the freedom to enlarge the sets of moves, the first
difference, a universal prefix test and the Dagstuhl application.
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

/-- For every n ≥ 2, both move sets consist of distinct positive
integers and have largest member 256n − 122. Without move 98 the
outcomes repeat from zero with least period 256n·2^n. Adding 98 changes
the least preperiod to 256n·2^n + 178 and the least period to 256n. -/
theorem exact_timings (n : Nat) (hn : 2 ≤ n) :
    (longMove n :: 98 :: base).Nodup ∧
    (∀ s ∈ longMove n :: 98 :: base, 0 < s ∧ s ≤ longMove n) ∧
    Exact (longMove n :: base) 0 (turn n) ∧
    Exact (longMove n :: 98 :: base) (turn n + 178) (256*n) := by
  sorry

/-- Flammenkamp's exponential-period conjecture, with a single varying
largest move. The same base plus one fixed move also gives exponential
preperiod. The exponent is an integer lower bound in terms of that maximum. -/
theorem exponential_growth :
    ∃ (S : List Nat) (d : Nat), (d :: S).Nodup ∧
      (∀ s ∈ d :: S, 0 < s) ∧
      ∀ bound : Nat, ∃ c p b r : Nat, bound < c ∧ (∀ s ∈ d :: S, s < c) ∧
        2^(c / 256) ≤ p ∧ 2^(c / 256) ≤ b ∧ 0 < r ∧
        Exact (c :: S) 0 p ∧ Exact (c :: d :: S) b r := by
  sorry

/-- Every eventual period of the first Grundy sequence is a multiple
of 256n·2^n. The second sequence cannot start repeating before
heap 256n·2^n + 178. Both sequences exist and eventually repeat. -/
theorem grundy_bounds (n : Nat) (hn : 2 ≤ n) :
    GrundyBounds (longMove n :: base) (longMove n) 0 (turn n) ∧
    GrundyBounds (longMove n :: 98 :: base) (longMove n) (turn n + 178) (256*n) := by
  sorry

/-- No fixed polynomial scale bounds periods even at 91 moves.
The extra fixed move gives the same obstruction for preperiods. -/
theorem beyond_polynomial (C d N : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ N < longMove n ∧
      (longMove n :: base).length = 91 ∧ C * (longMove n)^d < turn n ∧
      Exact (longMove n :: base) 0 (turn n) ∧
      Exact (longMove n :: 98 :: base) (turn n + 178) (256*n) := by
  sorry

/-- Each move from any of 127 residue classes can be added freely,
even in combination, without changing a single win or loss. -/
theorem extra_moves :
    freeResidues.Nodup ∧ freeResidues.length = 127 ∧ 0 ∉ freeResidues ∧
    ∀ n : Nat, 2 ≤ n → ∀ E : List Nat, (∀ s ∈ E, s%256 ∈ freeResidues) →
      ∀ L : Nat → Prop,
        (IsOutcome (longMove n :: base) L ↔
          IsOutcome (longMove n :: (base ++ E)) L) ∧
        (IsOutcome (longMove n :: 98 :: base) L ↔
          IsOutcome (longMove n :: 98 :: (base ++ E)) L) := by
  sorry

/-- Each fixed number of moves at least 91 admits exponential periods.
For the stopped variant the corresponding threshold here is 92. -/
theorem fixed_cardinality (k n : Nat) (hn : k+2 ≤ n) :
    let S := base ++ padding k
    (longMove n :: 98 :: S).Nodup ∧
    (∀ s ∈ longMove n :: 98 :: S, 0 < s ∧ s ≤ longMove n) ∧
    (longMove n :: S).length = 91+k ∧
    Exact (longMove n :: S) 0 (turn n) ∧
    Exact (longMove n :: 98 :: S) (turn n + 178) (256*n) := by
  sorry

/-- The first difference caused by move 98 occurs exactly here. -/
theorem first_difference (n : Nat) (hn : 2 ≤ n)
    (L K : Nat → Prop) (hL : IsOutcome (longMove n :: base) L)
    (hK : IsOutcome (longMove n :: 98 :: base) K) :
    (∀ x < turn n + 74, L x ↔ K x) ∧ L (turn n + 74) ∧ ¬ K (turn n + 74) := by
  sorry

/-- The first 2^m outcomes determine the whole sequence for any
game with moves at most m. Some repeat has onset plus period at most 2^m. -/
theorem finite_test (m : Nat) (S : List Nat) (L : Nat → Prop)
    (hm : ∀ s ∈ S, 0 < s ∧ s ≤ m) (hL : IsOutcome S L) :
    (∃ b p, b+p ≤ 2^m ∧ Repeats L b p) ∧
    ∀ (T : List Nat) (K : Nat → Prop), (∀ s ∈ T, 0 < s ∧ s ≤ m) →
      IsOutcome T K → (∀ x < 2^m, L x ↔ K x) → L = K := by
  sorry

/-- Althöfer and Flammenkamp's question with an exact power of two.
There are arbitrarily large maxima m = 257e giving least eventual
period 2^e for both normal and sink play on the same 92 moves. -/
theorem dagstuhl (N : Nat) :
    ∃ (S : List Nat) (e : Nat), S.Nodup ∧ S.length = 92 ∧
      N < 257*e ∧ 257*e ∈ S ∧ (∀ s ∈ S, 0 < s ∧ s ≤ 257*e) ∧
      Exact S 0 (2^e) ∧ (∃ L, IsSink S L) ∧
      ∀ L, IsSink S L → Repeats L (257*e+1) (2^e) ∧
        ∀ b p, Repeats L b p → 2^e ∣ p := by
  sorry

end Subtraction
