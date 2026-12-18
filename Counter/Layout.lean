module
public import Counter.Spec
public import Counter.Logic

/-!
# A finite certificate for the 256 positions of one tile

A set bit marks a losing heap. Short moves translate the current tile
and the one immediately to its left. The variable move reads two parts
from tiles n and n−1 steps back. No hypothesis about the latter is needed.

All closed computations below are reduced by Lean's kernel.
-/

@[expose] public section

namespace Subtraction

def shortMoves (stop : Bool) : List Nat := if stop then 98 :: base else base

def mark (signal : Bool) (i : Nat) : Nat := if signal then 2^i else 0

/-- The three markers and eleven logic positions. -/
def Tile.mask (u : Tile) : Nat :=
  if u.live then
    2^0 ||| 2^1 ||| 2^4 |||
    mark u.reset 24 ||| mark (!u.request) 32 |||
    mark u.pulse 74 ||| mark (!u.input) 120 |||
    mark (!u.pulse) 146 ||| mark u.pulse 154 |||
    mark (!u.cin) 164 ||| mark u.input 177 |||
    mark (!u.input && !u.cin) 226 |||
    mark u.cout 232 ||| mark u.output 242
  else 0

def tiles : List Tile :=
  [.blank, .wrap, .head false, .head true,
   .body false false, .body true false, .body false true, .body true true, .halt]

theorem mem_tiles (u : Tile) : u ∈ tiles := by
  cases u with
  | head y => cases y <;> decide
  | body y c => cases y <;> cases c <;> decide
  | _ => decide

/-- Each shift by a legal move marks its destinations as winning. -/
def spread (w : Nat) : List Nat → Nat
  | [] => 0
  | s :: ss => (w <<< s) ||| spread w ss

/-- The positions reached by the fixed moves and the part of the long
move that comes from the tile n steps earlier. -/
def hits (stop : Bool) (prev old cur : Tile) : Nat :=
  (spread (prev.mask ||| (cur.mask <<< 256)) (shortMoves stop) >>> 256) |||
  (old.mask >>> 122)

/-- One tile passes if losing and reached positions are
disjoint and cover all 256 heap sizes in this tile. -/
def covers (stop : Bool) (prev old cur : Tile) : Prop :=
  (cur.mask &&& hits stop prev old cur) = 0 ∧
  ((cur.mask ||| hits stop prev old cur) &&& (2^256-1)) = 2^256-1

instance (z : Bool) (p o u : Tile) : Decidable (covers z p o u) := by
  unfold covers
  infer_instance

private def check (z : Bool) : Bool :=
  tiles.all fun p => tiles.all fun o => tiles.all fun u =>
    decide (Tile.follows z p o u → covers z p o u)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem checked (z : Bool) : check z = true := by
  cases z <;> decide +kernel

theorem layout {z : Bool} {p o u : Tile} (h : Tile.follows z p o u) :
    covers z p o u := by
  have hv := checked z
  simp only [check, List.all_eq_true, decide_eq_true_eq] at hv
  exact hv p (mem_tiles p) o (mem_tiles o) u (mem_tiles u) h

/-- The last 122 destinations can also see the next delayed tile.
These extra hits never strike a losing position. -/
theorem harmless (u v : Tile) : u.mask &&& (v.mask <<< 134) = 0 := by
  have h : (tiles.all fun a => tiles.all fun b =>
      decide (a.mask &&& (b.mask <<< 134) = 0)) = true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h u (mem_tiles u) v (mem_tiles v)

theorem mask_bound (u : Tile) : u.mask < 2^256 := by
  have h : (tiles.all fun a => decide (a.mask < 2^256)) = true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h u (mem_tiles u)

theorem high_zero (u : Tile) {i : Nat} (hi : 256 ≤ i) : u.mask.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (mask_bound u) (Nat.pow_le_pow_right (by decide) hi)

/-- All possible incoming moves, including the part across the boundary. -/
def incoming (z : Bool) (p o u v : Tile) : Nat := hits z p o u ||| (v.mask <<< 134)

theorem partition_bit {z : Bool} {p o u : Tile} (h : Tile.follows z p o u)
    (v : Tile) {i : Nat} (hi : i < 256) :
    u.mask.testBit i = true ↔ ¬ (incoming z p o u v).testBit i = true := by
  obtain ⟨hd,hc⟩ := layout h
  have hd' := congrArg (fun x : Nat => x.testBit i) hd
  have hc' := congrArg (fun x : Nat => x.testBit i) hc
  have hh := congrArg (fun x : Nat => x.testBit i) (harmless u v)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.and_true, Nat.zero_testBit] at hd' hc' hh
  rw [incoming, Nat.testBit_or]
  revert hd' hc' hh
  cases u.mask.testBit i <;> cases (hits z p o u).testBit i <;>
    cases (v.mask <<< 134).testBit i <;> decide

end Subtraction
