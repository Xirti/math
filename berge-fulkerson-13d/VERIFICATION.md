# Reproduction record / 核验记录

The commands below were run from the submission archive on 2026-12-07. The finite checks ran with Python 3.12 and Node.js 26.4. The Lean runner used Lean 4.19.0 in warning-as-error mode. Each command completed successfully.

| Command | Observed result |
| --- | --- |
| `verify.py --certificates` | All five primary checkers passed. The dimension-eleven check processed the eight port types. The dimension-twelve program processed all 21 parameter groups and 1,198 templates, with no candidates surviving the five-matching check. The degree-five common-triple counts were 20,791,532, 8,887,680, and 19,066,503. |
| `verify.py --supporting` | All eleven listed invocations passed, including both modes of the two-point end check and the four families of degree-four quotient checks. |
| `verify.py --lean <executable>` | All fifteen selected Lean files completed with warnings treated as errors. |
| TeX and PDF | All four sources compiled with Tectonic. The 31 pages of the resulting PDFs were rendered and inspected. Extracted text, key formulas, and page bounds were checked. |

The Python and JavaScript programs check the finite cases specified in the written proofs. The Lean run checks the files named in the runner. For the relation between the programs, the formal lemmas, and the written graph reductions, consult the [proof map](PROOF-MAP.md). The captured [tool output](verification.log) records these runs with machine-specific executable paths replaced.
