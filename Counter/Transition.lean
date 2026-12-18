module
public import Counter.Logic

/-!
# The counter trajectory satisfies the local identities

Rows count complete passes through the word. The next row is produced
one bit at a time. The proof covers both kinds of boundary, including
the absence of all negative heap sizes.
-/

@[expose] public section

namespace Subtraction

def left (stop : Bool) (n q j : Nat) : Tile :=
  if j = 0 then
    if q = 0 then .blank else cell stop n (q-1) (n-1)
  else cell stop n q (j-1)

def above (stop : Bool) (n q j : Nat) : Tile :=
  if q = 0 then .blank else cell stop n (q-1) j

theorem cell_running {stop : Bool} {n q : Nat}
    (hr : stop = false ∨ q < 2^n) (j : Nat) :
    cell stop n q j = run n q j := by
  rcases hr with h | h
  · simp [cell, h]
  · simp [cell, Nat.not_le_of_lt h]

theorem cell_late {n q : Nat} (h : 2^n < q) (j : Nat) :
    cell true n q j = .body (decide (j = 0)) false := by
  simp [cell, Nat.le_of_lt h, Nat.ne_of_gt h, h]

theorem cell_end (n : Nat) :
    cell true n (2^n) 0 = .halt := by simp [cell]

theorem cell_end_succ (n j : Nat) :
    cell true n (2^n) (j+1) = .body false false := by simp [cell]

private theorem boundary {stop : Bool} {n q : Nat} (hn : 2 ≤ n)
    (hr : stop = false ∨ q+1 < 2^n) :
    Tile.follows stop (run n q (n-1)) (run n q 0) (run n (q+1) 0) := by
  have hn' : 0 < n := by omega
  have hc : (run n q (n-1)).cout = decide (2^n ∣ q+1) := by
    rw [run_cout hn', Nat.sub_add_cancel hn']
    rfl
  have hy := run_output hn' q 0
  have hp := run_pulse n q 0
  have hl := run_live n q 0
  have hf := run_live n q (n-1)
  by_cases hw : 2^n ∣ q+1
  · have hz : stop = false :=
      hr.resolve_right (fun h => Nat.not_dvd_of_pos_of_lt (by omega) h hw)
    have hz' := bit_zero_of_wrap hn' hw
    have heq : run n (q+1) 0 = .wrap := by simp [run, hw]
    rw [heq]
    simp only [Tile.follows, hf, hl, hc, hp, hy, hz', hz, decide_eq_true hw]
    decide
  · have heq : run n (q+1) 0 = .head ((q+1).testBit 0) := by simp [run, hw]
    rw [heq]
    simp only [Tile.follows, hf, hl, hc, hp, hy, decide_eq_false hw]
    cases stop <;> cases (q+1).testBit 0 <;> decide

private theorem steady {stop : Bool} {n q j : Nat} (hn : 2 ≤ n)
    (hr : stop = false ∨ q < 2^n) :
    Tile.follows stop (left stop n q j) (above stop n q j) (cell stop n q j) := by
  have hn' : 0 < n := by omega
  rw [cell_running hr]
  cases j with
  | zero =>
    cases q with
    | zero =>
      simp only [left, above, run, Nat.dvd_zero, ↓reduceIte]
      cases stop <;> decide
    | succ q =>
      have hr' : stop = false ∨ q < 2^n := hr.imp_right (fun h => Nat.lt_trans (Nat.lt_succ_self q) h)
      simpa [left, above, cell_running hr'] using boundary hn hr
  | succ j =>
    have hl : left stop n q (j+1) = run n q j := by simp [left, cell_running hr]
    have hh : run n q (j+1) = .body (q.testBit (j+1)) (carry q (j+1)) := by simp [run]
    rw [hl, hh]
    cases q with
    | zero =>
      have h0 : carry 0 (j+1) = false := by
        rw [next_carry, Nat.zero_testBit]
        rfl
      simp only [above, ↓reduceIte, Tile.follows, run_live, run_cout hn', h0, Nat.zero_testBit]
      cases stop <;> decide
    | succ q =>
      have hr' : stop = false ∨ q < 2^n := hr.imp_right (fun h => Nat.lt_trans (Nat.lt_succ_self q) h)
      have ha : above stop n (q+1) (j+1) = run n q (j+1) := by
        simp [above, cell_running hr']
      rw [ha]
      simp only [Tile.follows, run_live, run_cout hn', run_pulse, run_output hn',
        Nat.succ_ne_zero, decide_false]
      cases stop <;> cases carry (q+1) (j+1) <;> cases (q+1).testBit (j+1) <;> decide

private theorem finish {n j : Nat} (hn : 2 ≤ n) (hj : j < n) :
    Tile.follows true (left true n (2^n) j) (above true n (2^n) j)
      (cell true n (2^n) j) := by
  have hn' : 0 < n := by omega
  have ht := Nat.two_pow_pos n
  have hr : true = false ∨ 2^n-1 < 2^n := Or.inr (by omega)
  have ha : above true n (2^n) j = run n (2^n-1) j := by
    simp [above, cell_running hr]
  rw [ha]
  have hy : (run n (2^n-1) j).output = false := by
    rw [run_output hn', Nat.sub_add_cancel ht, Nat.testBit_two_pow, decide_eq_false (by omega)]
  cases j with
  | zero =>
    have hl : left true n (2^n) 0 = run n (2^n-1) (n-1) := by
      simp [left, cell_running hr]
    have hk : (run n (2^n-1) (n-1)).cout = true := by
      rw [run_cout hn', Nat.sub_add_cancel hn', carry, Nat.sub_add_cancel ht]
      simp
    rw [hl, cell_end]
    simp only [Tile.follows, run_live, run_pulse, hk, hy]
    decide
  | succ j =>
    have hl : left true n (2^n) (j+1) = cell true n (2^n) j := by simp [left]
    rw [hl, cell_end_succ]
    simp only [Tile.follows, run_live, run_pulse, hy, Nat.succ_ne_zero, decide_false]
    cases j with
    | zero => rw [cell_end]; decide
    | succ j => rw [cell_end_succ]; decide

private theorem after {n q j : Nat} (hn : 2 ≤ n) (hq : 2^n < q) :
    Tile.follows true (left true n q j) (above true n q j) (cell true n q j) := by
  rw [cell_late hq]
  by_cases he : q-1 = 2^n
  · have hh : cell true n (2^n) (n-1) = .body false false := by
      rw [show n-1 = (n-2)+1 by omega, cell_end_succ]
    cases j with
    | zero =>
      simp only [left, above, Nat.ne_of_gt (show q > 0 by omega), he, hh, cell_end, ↓reduceIte]
      decide
    | succ j =>
      simp only [left, above, Nat.ne_of_gt (show q > 0 by omega), he, cell_end_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel, cell_late hq, ↓reduceIte]
      cases j <;> simp only [Nat.succ_ne_zero, decide_false, decide_true] <;> decide
  · have hh : 2^n < q-1 := by omega
    have hq' : q ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.two_pow_pos n) hq)
    have hn' : n-1 ≠ 0 := by omega
    cases j with
    | zero =>
      simp only [left, above, hq', cell_late hh, hn', ↓reduceIte, decide_false]
      decide
    | succ j =>
      simp only [left, above, hq', Nat.succ_ne_zero, cell_late hh, cell_late hq,
        Nat.add_sub_cancel, ↓reduceIte, decide_false]
      cases j <;> simp only [Nat.succ_ne_zero, decide_false, decide_true] <;> decide

theorem local_rule (stop : Bool) {n q j : Nat} (hn : 2 ≤ n) (hj : j < n) :
    Tile.follows stop (left stop n q j) (above stop n q j) (cell stop n q j) := by
  by_cases hr : stop = false ∨ q < 2^n
  · exact steady hn hr
  · have hs : stop = true := by cases stop <;> simp_all
    subst stop
    by_cases he : q = 2^n
    · subst q; exact finish hn hj
    · exact after hn (by omega)

end Subtraction
