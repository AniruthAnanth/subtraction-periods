# Exponential periods and preperiods in subtraction games

**Problem.** [Larsson and Saha's Conjecture 1](https://library.slmath.org/books/Book71/files/GONC6-02.pdf#page=2) and the [2002 Dagstuhl question](https://erikdemaine.org/papers/DagstuhlGames2002Open/paper.pdf#page=2) ask whether a one-heap subtraction game can have a win/loss period exponential in its largest move.<br>
**Result.** For every n ≥ 2, 90 fixed moves plus the move c = 256n − 122 give least period 256n·2ⁿ from heap 0. Adding move 98 turns that count into the preperiod, and a related family gives period exactly 2^(m/257).<br>
**Proof.** A losing heap is a NOR of the heaps that reach it, so each block of 256 heaps stores one bit of a binary counter and the long move c carries each bit to the next word ([paper](paper/subtraction-periods.pdf)).<br>
**Lean.** [Challenge.lean](Challenge.lean) states nine theorems and [Solution.lean](Solution.lean) proves them using only Lean's standard axioms ([how to check](checks/README.md)). Developed with OpenAI Codex ([disclosure](formalization.yaml)). [Apache-2.0](LICENSE).
