# Contributing to the reading edition

## Start with a small change

Pick one [open issue](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues) or a step in the [reading plan](README.md#rational-abc-progress). Explain a constant, improve a name or check a source reference. A pull request with one clear change is welcome. You can also open an issue with the line where you lost the thread.

For a larger translation, look for an existing claim and comment on the issue before starting. Otherwise open a passage claim with the project, module, lines and intended result. If you stop, leave a short handoff.

## Trace the mathematics

The [MIT source page](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) hosts 14 archives split across project boundaries. Project 11 spans parts 10 and 11. To find the archive for a module and check whether another project has the same file, run

```sh
python3 scripts/inventory.py --copies project-11 P.M51623
```

Download just the archive for the chosen project. For example, with part 10 in the repository root, run

```sh
grep '  Arithmetic_part10of14.tar.gz$' data/tarballs.sha256 | sha256sum -c -
python3 scripts/inventory.py --read . project-11 P.M51623 | cat -n
```

The second command checks the file against the [source inventory](data/source-files.tsv.gz) before printing it. It leaves the archive compressed. The same command works for any project and module in the inventory. The [progress table](PROGRESS.md) links each entry draft to the corresponding project, and each draft gives its original module name.

Record the source above each translated block, for example `-- Project 11 · P.M58480 · lines 6–93`. Mark a changed proof or statement with `· adapted` and explain the difference. Keep renames separate from new mathematical arguments. A local hypothesis can share a name with a global function. Check the scope before renaming.

Use [the equality index](data/names.tsv) for correspondences established by the source. Explain inferred names in the relevant module. Leave missing estimates as explicit hypotheses. Introduce no placeholders or new axioms. Add new standalone abc modules to the import graph rooted at [RationalAbc](RationalAbc.lean).

## Improve a proof library draft

Use `python3 scripts/edition.py --find project-11 P.M75145` to locate a [library draft](Edition/). To follow an exact archive citation, try [`python3 scripts/edition.py --line project-11 P.M51623 29`](Edition/README.md#follow-a-source-citation). When correcting the summary, keep the opening and closing comment markers. For a local rename, update its `original:reading` pair in the matching [index row](Edition/Index/) and all uses in that file. Make sure the old name has a single local meaning there. For a shared rename, update its [dictionary row](Edition/Names/) and all affected modules together.

After adding a guide or a new library module, refresh the [per-proof table](Edition/STATUS.md) with `python3 scripts/routes.py --update`. Run `python3 scripts/edition.py --verify` to check that every original file can still be recovered. A semantic rewrite belongs in a separate teaching draft with its own explanation.

## Look up a coded name

Run `python3 scripts/inventory.py --name w719260`. Each [comparison](data/name-evidence.tsv) gives the original project, module, line and the location of the proposed reading. An `alias` comes from an explicit renaming. The labels `namespace`, `declaration` and `body` record comparisons with the corresponding parts of a reading draft. For a `block`, the line numbers locate the starts of matching declaration blocks in the proof library and the published definitions.

For example, project 11 uses `w351061.w719260` for the tower function. P.M12451 line 31 also uses `w719260` as a local hypothesis about a bound. Check the full name and local context before reusing a reading.

To reproduce the 360 block comparisons, run `python3 scripts/align.py ARITHMETIC_DIRECTORY data` with the extracted upstream directory containing the project folders. It checks source digests and matches declarations after normalizing whitespace and substituting ASCII identifiers. Each retained block has at least three distinct substitutions. A match suggests a name. Lean must still check any claimed equality.

## Report what you checked

Run `python3 scripts/check.py` from the repository root with Python 3.11 or later. The same check runs on pushes and pull requests. It verifies recovery of every draft in the proof library, checks the entry files against the source inventory, traces the rational abc imports, checks source ranges and compares the draft counts with the progress tables. This check does not run Lean.

For changes to the recovery script, run `python3 -m unittest discover -s scripts`.

For Lean changes, use the pinned toolchain and Mathlib revision. Fetching cached dependencies can save a long source build.

```sh
lake exe cache get $(grep -rh '^import Mathlib\.' RationalAbc | cut -d' ' -f2 | sort -u)
python3 scripts/check_abc.py
```

The script runs `lake build RationalAbc` and checks the axioms of the conditional theorems and selected intermediate results. To also compare the original weighted count, support, auxiliary polynomial, elimination inputs, local height, scale and Gaussian bounds, local division, congruence transfer, the translated span, certificate, weighted point, membership stages, prime selection (including the preliminary and fixed-system reductions, product transfers and local rescaling), radical bound and public abc statements, run `python3 scripts/check_abc.py ARCHIVE_DIR` with parts 10 and 11 in that directory. It checks each extracted module against the inventory before passing its definitions to Lean.

For the [weighted-count index](data/weighted-count.tsv), run `python3 scripts/check_abc.py ARCHIVE_DIR --all-weights`. This also replays the 44 source modules with the standalone imports and selected original dependencies. It checks the full names and line numbers on both sides and compares each declaration type and definition by Lean definitional equality. It also checks [fifteen integration files](Integration/README.md#checking-the-integration) against the replayed declarations, omitting their imports, and assembles both membership stages in the order used in P.M51623. This does not build the full integration. The replay shares the filtration structure after checking that the only textual change is its name. For the local estimate, the replay keeps the original records and checks the [numerical](Integration/LocalParameters.lean) and [Gaussian](Integration/LocalGeometry.lean) inputs at their original types. For [division and congruence](Integration/LocalArithmetic.lean) the replay uses the original constraint and expression types and checks both interpretations of the tree by induction. [TranslatedSpan](Integration/TranslatedSpan.lean) transfers the five duality hypotheses from the original record. The archived proofs can emit deprecation warnings.

For [grid shifts](RationalAbc/LocalEstimate/GridShifts.md), [lift length and low-weight projection](RationalAbc/LocalEstimate/Projection.md), run `python3 scripts/check_local_lifts.py ARCHIVE_DIR` on the same two parts. It replays four original proofs in a separate Lean process and compares the inputs in [GridShifts](Integration/GridShifts.lean), [LowWeightProjection](Integration/LowWeightProjection.lean) and [LiftWordBounds](Integration/LiftWordBounds.lean) by definitional equality. Their standalone versions separate the operator and lattice hypotheses from the original lift records. It also checks the [coefficient construction](Integration/CoefficientProjections.md) against all 110 declarations in [three original modules](data/coefficient-projections.tsv). The [replay notes](Integration/README.md#checking-the-integration) describe five tactic adjustments. The same command compares [lifted atoms, kernel estimates, relative length bounds and cell traces](Integration/LocalBounds.md) against their [complete source map](data/local-bounds.tsv). These comparisons are outside the weighted-count index.

For [Effective Roth](EffectiveRoth.lean), use the same archives. The [comparison table](EffectiveRoth/README.md) distinguishes direct comparisons from checks by transport between records. The final corollary shares both remaining assumptions with rational abc. The replay imports `Mathlib.Computability.Partrec` for the original excerpts. Omit `ARCHIVE_DIR` to build and inspect the standalone reductions alone.

```sh
lake exe cache get Mathlib.Computability.Partrec $(grep -rh '^import Mathlib\.' EffectiveRoth RationalAbc | cut -d' ' -f2 | sort -u)
python3 scripts/check_roth.py ARCHIVE_DIR
```

For [Effective Mordell on plane curves](MordellPlaneCurves/README.md), the archive replay checks the reductions, four record comparisons and the arithmetic declaration table. Omit `ARCHIVE_DIR` for a standalone build and axiom check.

```sh
lake exe cache get Mathlib.Computability.Partrec $(grep -rh '^import Mathlib\.' MordellPlaneCurves | cut -d' ' -f2 | sort -u)
python3 scripts/check_mordell.py ARCHIVE_DIR
```

Give the revision, commands and outcome in your pull request. If a build failed, include the first error. Clearly marked uncompiled drafts and documentation changes are welcome. A successful build of a conditional result still leaves its hypotheses to prove.

Keep original author credit and link the exact upstream declaration. See [NOTICE](NOTICE) for the scope of Apache-2.0.
