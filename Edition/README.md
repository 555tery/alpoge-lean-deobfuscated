# Reading the proof library · WIP

Start with the [ordinary abc predicate](P/Auxiliary/A/AbcConjectureStatement.lean), shared by fourteen projects. The [published explicit bound](Statements/AbcInequalityRationalsProved.lean) imports [a pair of inequalities](P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean). Those imports lead to 2,511 modules in all. The [rational abc guide](../RATIONAL_ABC.md) follows its main steps.

For a small complete example, read [the integrability of an antitone function on a ray](P/Auxiliary/A/AntitoneIntegrableTail.lean). The first proof splits the ray at zero. The local fact `hIntervalIntegrable` supplies the finite piece. The final proof uses `hIntegrableAtTop` to identify the limit. The original release encoded both names.

[See coverage for each of the 56 entry points](STATUS.md). For a short chain from the final statement to the cutoff calculation, run

```sh
python3 scripts/routes.py --path project-11 Statements.AbcInequalityRationalsProved P.M12451
```

The result lists original modules next to their readable counterparts. Follow any other dependency by changing the last argument.

## Look up an original module

From the repository root, use Python 3.11 or newer.

```sh
python3 scripts/edition.py --find project-11 P.M75145
python3 scripts/edition.py --restore project-11 P.M75145
python3 scripts/edition.py --verify
```

The first command gives the path to the reading draft. The second reconstructs the original Lean file and checks its SHA-256 against the [inventory](../data/source-files.tsv.gz) before printing it. The third checks every draft, including the version of each import. None of these commands downloads a source archive.

## Follow a source citation

To read project 11, `P.M51623`, line 29 in the [new notation](P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean), run

```sh
python3 scripts/edition.py --line project-11 P.M51623 29
```

The command checks the recovered SHA-256, prints the path and starting line, and shows the full passage. This one source line expands into several lines. Read the innermost application first. The coordinate substitution and its weight bound give factor membership. That supplies first-stage membership, then second-stage membership.

## Check one module in Lean

The optional Lake library uses the source directory `Edition`. The default target stays on the standalone teaching draft. After installing the pinned Lean and Mathlib dependencies, start with a small module that imports only Mathlib.

```sh
lake build +P.Auxiliary.A.AntitoneIntegrableTail
```

The plus sign selects a module. To check the published rational abc theorem, the target is `+Statements.AbcInequalityRationalsProved`. That selects its full 2,511-module dependency tree. The [project roots](Roots/) have separate names. Results of builds are welcome in pull requests, including the first diagnostic on failure.

## How to read the counts

The 15 projects contain 100,481 paths and 39,600 distinct file contents. A file can have identical text in two projects and import different versions of a lemma. We share one draft only when the original module name, file digest and all transitive imports agree. This gives 44,128 modules across the release. The 41 published statements are retained verbatim as comparison points.

The [module index](Index/) lists the original projects, old and new module names, layout changes and local name overrides. Layout records refer to one-based source lines. A triple of numbers records the line, old indentation and new indentation. A `b` triple records the line and indentation of a continuation added for readability. A `t` or `T` triple records the line and number of trailing spaces or tabs removed. An `n` triple restores omitted blank lines at the end of the file.

Run `python3 scripts/edition.py` to see how many original lines the published modules wrap. A line split in three contributes one wrapped line and two continuation lines. The count includes each shared module once. In the first automated pass, Lean parsed 52,363 proposed line edits in matching syntax trees. Only edits that still matched the exact input bytes after renaming were applied. [The first published pass](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/commit/785fd7a2) contained 25,988 wrapped lines across 4,428 modules, including 13 lines already wrapped by hand. This syntax check does not establish that the proofs elaborate.

The [name tables](Names/) record proposed readings, including names for files still in preparation. The same short string can mean quite different things in separate proofs. A local override takes priority in its own file. The [evidence table](../data/name-evidence.tsv) records the smaller set of explicit comparisons.

## What the checks establish

These drafts preserve the proof text through reversible changes to names, imports and indentation. Opening comments summarize the mathematics. The verifier removes each summary, reverses the edits and compares the recovered bytes with the upstream digest. That catches dropped tactics, changes to constants and imports from the wrong project variant. It cannot tell whether a mathematical explanation is good or whether Lean will resolve a new name in the intended scope.

The names and summaries are machine-assisted proposals. Please [report mistakes or improve a passage](../CONTRIBUTING.md). The translated library has yet to be checked by Lean. [MIT’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/) concern the original projects. Original proofs are credited to Alpöge, Anonymous and Claude. See the [license notice](../NOTICE).
