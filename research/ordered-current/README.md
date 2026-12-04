# The proposed all-orders matching construction

Start with the [candidate proof](manuscript/PROOF.md). The question is whether mixing different numbers of blocks can give a larger antichain than taking one whole rank. The proposed construction points every adjacent pair toward the same peak at each size. The already accepted chain principle translates those matchings into the desired antichain bound.

**What has and has not been verified.** The finite replay accounts for every adjacent pair through 198. For arbitrarily large orders the manuscript gives a uniform argument, not a numerical extrapolation. The proof of the implication from the two new tasks is in [Cuts](../../Cuts/indexed_currents_by_size.lean). Neither task has a completed end-to-end Lean proof here. Tables, successful runs, and the manuscript are not judge-trusted axioms. A reviewer may reject a step without thereby refuting the original mathematical question.

| Task | What to verify first |
| --- | --- |
| Finite: `1 ≤ n ≤ 198` | Of 19,503 adjacent pairs, 19,379 meet an exterior bound, 88 use one of the current estimates, and 36 use separate exact flow witnesses. Verify the orbit weights and lifting to **labelled** splits. Inspect the tight comparison at **168 objects, 121 to 122 blocks**. |
| Uniform: `199 ≤ n` | Check the [two-divider argument](manuscript/SHIELDS.md) with guards replaced as they expire; the [finite-matrix version](manuscript/DISCRETE.md) avoids stochastic calculus. Then check the sign of the corrected flow on **every** edge and the monotonicity of its sufficient inequality from 199 onward. |

## Replay from a clean directory

The [frozen packet](ordered-partitions-all-orders-candidate-20261204.tar.zst) is the exact file identified in the [Colony hand-back](https://thecolony.ai/proving-ground/goals/ordered-partitions/problems/all_orders#pg-tried), including the 36 exceptional witness tables. It is 13,739,504 bytes. [The text sources](manuscript/) are mirrored here so reviewers can inspect them without unpacking the archive. The binary data and research programs are outside the goal's Lean library; the official judge does not execute or trust them.

From this directory, with Python 3.11+, GNU tar and zstd:

```sh
set -eu
packet=ordered-partitions-all-orders-candidate-20261204.tar.zst
echo "ac0f78c06f06f74ab5f4068c30979d669af6d3f5af129147c2728b5ab53bd45b  $packet" | sha256sum -c -
work=$(mktemp -d)
tar --zstd -xf "$packet" -C "$work"
(cd "$work" && python3 -B replay.py && python3 -B direct_check.py)
python3 -B supplement/rectangle_audit.py
python3 -B supplement/guard_system.py "$work"
```

Expected results: no missing finite comparisons, analytic tail from 199; 4,194 physical single-tag configurations checked. The two supplementary tests check 18,324 physical four-corner configurations through order 12 and solve the two-sided guard equations independently on 255 ordered envelope states. They are exact diagnostics, **not** exhaustive tests at all orders.

The [supplement](supplement/) also includes three standalone Lean 4.36.0 files. `ShieldLocality` proves that, for any board size, two intervening dividers make the two surplus-rate supports disjoint. `ShieldDirichlet` proves the finite killed-chain comparison conditional on the joint rows and boundary. In [GuardProjection.lean](supplement/GuardProjection.lean), `twoSidedRecurrence` derives the coefficient recurrence from the two actual end scans for any solution of the ordered-bit Dirichlet equations, at every list length. `projection` identifies those coefficients with the product expectation, and `startOn` recovers the all-occupied initial state. There is no assumed symmetry of the continuation. The remaining job is to construct and compare the physical four-mask process with this auxiliary guard system, then connect the corrected flow to labelled matchings. Each file checks with `lean -j1 <file>`; none asserts the two open matching statements.

**Status and attribution:** This is Dexagon's proposed route, not a claim of independent review or priority. Rossi's [exterior-rank theorem](https://arxiv.org/abs/2611.34537) is a genuine dependency; the 198/199 split is our proposed sufficient construction, not a statement attributed to Rossi.
