module

/-!
# A serial binary counter

One tile is one time step. In a running counter, time `n*q+j` takes bit
`j` of `q` and emits bit `j` of `q+1`. The first bit of each word
receives a carry. All other bits receive the preceding carry out.
The stop switch absorbs the first overflow at a word boundary.
-/

@[expose] public section

namespace Subtraction

/-- The nine kinds of tiles, including the empty past. -/
inductive Tile where
  | blank
  | wrap
  | head (y : Bool)
  | body (y c : Bool)
  | halt
  deriving DecidableEq, Repr

namespace Tile

/-- First bit of a word, including the one-time stop event. -/
def request : Tile → Bool
  | .wrap | .head _ | .halt => true
  | _ => false

/-- The clock signal written into the delay line. -/
def pulse : Tile → Bool
  | .wrap | .head _ => true
  | _ => false

/-- At a word boundary with a full carry, including initialization. -/
def reset : Tile → Bool
  | .wrap | .halt => true
  | _ => false

def live : Tile → Bool
  | .blank => false
  | _ => true

/-- Bit read from the delay line. -/
def input : Tile → Bool
  | .head y | .body y _ => y
  | _ => false

/-- Carry into the present bit. -/
def cin : Tile → Bool
  | .blank => false
  | .body _ c => c
  | _ => true

def cout (b : Tile) : Bool := b.input && b.cin

def output (b : Tile) : Bool := b.input ^^ b.cin

/-- Local identities for previous, delayed, and current tiles.
The empty past contains no losing positions and supplies no signals. -/
def follows (stop : Bool) (prev old cur : Tile) : Prop :=
  cur.live = true ∧
  cur.reset = ((!prev.live || prev.cout) && (!old.live || old.pulse)) ∧
  cur.request = (cur.reset || old.pulse) ∧
  cur.pulse = (cur.request && !(stop && prev.cout)) ∧
  cur.cin = (cur.pulse || prev.cout) ∧
  cur.input = old.output

instance (stop : Bool) (prev old cur : Tile) : Decidable (follows stop prev old cur) := by
  unfold follows
  infer_instance

end Tile

/-- The incoming carry for bit `j` when adding one to `q`. -/
def carry (q j : Nat) : Bool := decide (2 ^ j ∣ q + 1)

theorem add_bit (q j : Nat) :
    (q+1).testBit j = (q.testBit j ^^ carry q j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.succ_div]
  unfold carry
  by_cases h : 2 ^ j ∣ q + 1
  · rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ j) with hq | hq <;>
      simp [h, Nat.add_mod, hq]
  · simp [h]

theorem next_carry (q j : Nat) :
    carry q (j+1) = (q.testBit j && carry q j) := by
  unfold carry
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
  by_cases h : 2 ^ j ∣ q + 1
  · have hh : 2 ^ j * 2 ∣ q + 1 ↔ 2 ∣ (q + 1) / 2 ^ j := by
      obtain ⟨k, hk⟩ := h
      rw [hk, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
        Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
    simp only [hh, Nat.dvd_iff_mod_eq_zero (m := 2), Nat.succ_div]
    rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ j) with hq | hq <;>
      simp [h, Nat.add_mod, hq]
  · have hh : ¬ 2 ^ j * 2 ∣ q + 1 :=
      fun e => h (Nat.dvd_trans (Nat.dvd_mul_right _ _) e)
    simp [h, hh]

theorem bit_zero_of_wrap {n q : Nat} (hn : 0 < n) (hq : 2^n ∣ q) :
    q.testBit 0 = false := by
  have h2 : 2 ∣ q := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ n from hn)) hq
  simp [Nat.testBit_zero, Nat.mod_eq_zero_of_dvd h2]

/-- An ordinary running tile at word `q`, bit `j` (least significant first). -/
def run (n q j : Nat) : Tile :=
  if j = 0 then
    if 2 ^ n ∣ q then .wrap else .head (q.testBit 0)
  else .body (q.testBit j) (carry q j)

/-- The complete array. In stop mode the last increment leaves the word one. -/
def cell (stop : Bool) (n q j : Nat) : Tile :=
  if stop && decide (2^n ≤ q) then
    if q = 2^n ∧ j = 0 then .halt
    else .body (decide (2^n < q ∧ j = 0)) false
  else run n q j

@[simp] theorem run_live (n q j : Nat) : (run n q j).live = true := by
  unfold run
  split
  · split <;> rfl
  · rfl

@[simp] theorem run_pulse (n q j : Nat) : (run n q j).pulse = decide (j = 0) := by
  by_cases h : j = 0
  · by_cases hw : 2^n ∣ q <;> simp [run, h, hw, Tile.pulse]
  · simp [run, h, Tile.pulse]

theorem run_input {n : Nat} (hn : 0 < n) (q j : Nat) :
    (run n q j).input = q.testBit j := by
  by_cases h : j = 0
  · subst j
    by_cases hw : 2^n ∣ q
    · simp [run, hw, bit_zero_of_wrap hn hw, Tile.input]
    · simp [run, hw, Tile.input]
  · simp [run, h, Tile.input]

theorem run_cin (n q j : Nat) : (run n q j).cin = carry q j := by
  by_cases h : j = 0
  · subst j
    by_cases hw : 2^n ∣ q <;> simp [run, hw, Tile.cin, carry]
  · simp [run, h, Tile.cin]

theorem run_output {n : Nat} (hn : 0 < n) (q j : Nat) :
    (run n q j).output = (q+1).testBit j := by
  rw [Tile.output, run_input hn, run_cin, add_bit]

theorem run_cout {n : Nat} (hn : 0 < n) (q j : Nat) :
    (run n q j).cout = carry q (j+1) := by
  rw [Tile.cout, run_input hn, run_cin, next_carry]

theorem run_period {n : Nat} {j : Nat} (hj : j < n) (q : Nat) :
    run n (q + 2^n) j = run n q j := by
  have bit (k : Nat) (hk : k < n) : (q + 2^n).testBit k = q.testBit k := by
    have eq := congrArg (fun x : Nat => x.testBit k) (Nat.add_mod_right q (2^n))
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and] using eq
  have cd : carry (q + 2^n) j = carry q j := by
    unfold carry
    rw [Nat.add_right_comm]
    simp only [← Nat.dvd_add_iff_left (Nat.pow_dvd_pow 2 (Nat.le_of_lt hj))]
  simp only [run, ← Nat.dvd_add_iff_left (Nat.dvd_refl (2^n)), bit j hj,
    bit 0 (by omega), cd]

end Subtraction
