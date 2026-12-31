# A short mismatch separates long reflections: another proof of the linear bound for long-armed palindromes

[Zenodo archive](https://doi.org/10.5281/zenodo.25834760)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Another proof of the known affirmative answer to [Gregory Kucherov, Dagstuhl 11081 §5.3, p. 62](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume01/issue02/11081/DagRep.1.2.47/DagRep.1.2.47.pdf#page=16). For every word of length n over any alphabet we count all maximal occurrences with arm length m, gap 2 ≤ g ≤ m and both mismatch tests of [Kolpakov–Kucherov §2](https://doi.org/10.1016/j.tcs.2009.09.013). See [Gawrychowski et al. §2.4](https://d-nb.info/114270663X/34#page=11) and the stronger global bound of [I–Köppl, journal manuscript Theorem 4.9](https://koeppl.github.io/bin/paper/tcs19gapped.m.pdf#page=17) at α = 2. Instead of separating periodic arms and counting runs and planar points, we use a short inner mismatch to separate two longer reflections at one front position. Doubling the spacing yields a local reciprocal sum at most 146 and a count at most 292n. Ordinary centres are a separate extension. No priority or improved constant claimed.

[Gregory Kucherov，Dagstuhl 11081 §5.3，第 62 页](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume01/issue02/11081/DagRep.1.2.47/DagRep.1.2.47.pdf#page=16)已知肯定答案的另一证明。任意字母表上每个长 n 的字，按[Kolpakov–Kucherov §2](https://doi.org/10.1016/j.tcs.2009.09.013)计臂长 m、间隙 2≤g≤m、内外均不可延长的全部出现。参见[Gawrychowski 等 §2.4](https://d-nb.info/114270663X/34#page=11)和[I–Köppl 期刊作者稿定理 4.9](https://koeppl.github.io/bin/paper/tcs19gapped.m.pdf#page=17)，后者取 α=2 已有更强总界。旧证区分周期类型并计极大周期段与平面点；本稿在共享的左臂前半位置，用短臂内错配分离另两条长反射，经间距倍增得逐点臂长倒数和至多 146，总数至多 292n。普通中心另计。不主张首创或改进常数。

## Verification

Lean 4.36.0 with compatible precompiled Mathlib. Prepare a trusted native compiler and a nonempty LEAN_PATH of trusted absolute library directories separately. Check lean --version before lean -j1 Key.lean; run the independent regression with python3 -I -B check.py. Distribution wrappers may use Lake for an empty path; no offline isolation assumed. Fourteen standard-axiom reports cover exact output membership, separation, packing, rational prices, Hall's neighbourhood inequality, the full 292n bound and the 294n extension. Real prices, the general density corollary, Hall's matching step, examples and comparisons are paper arguments. Two exact enumerations agree on 8191 binary words and structured examples. PDF built separately with cached Tectonic.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Gregory Kucherov · Dagstuhl Reports 1(2) (2011), 47–66, Open Problems §5.3, p. 62](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume01/issue02/11081/DagRep.1.2.47/DagRep.1.2.47.pdf#page=16)
- [Kolpakov–Kucherov · Theoretical Computer Science 410 (2009), 5365–5373, §§2–3](https://doi.org/10.1016/j.tcs.2009.09.013)
- [Kolpakov–Kucherov · definitions and maximal output, journal text](https://users.csc.calpoly.edu/~dekhtyar/570-Fall2011/papers/GappedPalindromes.pdf#page=2)
- [Gawrychowski–I–Inenaga–Köppl–Manea · Theory of Computing Systems 62 (2018), 162–191, §2.4](https://doi.org/10.1007/s00224-017-9794-5)
- [I–Köppl · Theoretical Computer Science 753 (2019), 1–15](https://doi.org/10.1016/j.tcs.2018.06.033)
- [I–Köppl · journal manuscript, Lemmas 4.1, 4.7, Theorem 4.9 and acknowledgements](https://koeppl.github.io/bin/paper/tcs19gapped.m.pdf#page=17)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
