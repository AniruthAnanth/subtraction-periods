# Checking the proof

Run from the repository root with [Elan](https://lean-lang.org/install/) installed. The toolchain is Lean 4.37.0 with no external packages.

```sh
lake build Solution
lake env lean checks/Axioms.lean
lake env leanchecker --fresh Solution
lake comparator --paranoid --json
python3 checks/verify.py --through 8
```

- The only `sorry` holes are the nine statements in [Challenge.lean](../Challenge.lean). [Solution.lean](../Solution.lean) never imports it.
- All nine proofs use only `propext`, `Classical.choice` and `Quot.sound`.
- Comparator needs Linux Bubblewrap for its sandbox. The local macOS run used `--inadvisably-no-sandbox`. All six kernel checkers passed.
- [verify.py](verify.py) plays the games directly from their moves as a regression test. Compare `--through 14` with [expected.txt](expected.txt).
- Typeset the paper with `pdflatex subtraction-periods.tex` twice in [paper](../paper/).
