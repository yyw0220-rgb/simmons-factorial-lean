# Simmons’ factorial equation and a two-exponent extension in Lean 4

The equation $n! + x = x^k$ has exactly six solutions in positive integers.
In the order $(n,x,k)$ they are

$$
(2,2,2),\quad (3,3,2),\quad (3,2,3),\quad (4,3,3),\quad (5,5,3),\quad (6,9,3).
$$

For $n \ge 1$, $x \ge 2$, $r \ge 1$ and $k \ge 2r$, the equation
$n! = x^k \pm x^r$ has exactly nine signed tuples. Six come from the list
above with $r=1$ and the minus sign. The other three are

$$
3! = 2^2+2,\qquad 5! = 2^7-2^3,\qquad 6! = 3^6-3^2.
$$

Different bases count separately, so $9^3-9$ and $3^6-3^2$ give different
tuples. The restriction on the exponents matters. For example, $4! = 2^5-2^3$
lies outside the range. The theorem makes no classification for $k<2r$.

[Audit.lean](Audit.lean) states both classifications with the solution lists
written out in full. Start with `ReaderCheck.simmonsCases` and
`ReaderCheck.allCases`. The Boolean in [SimDefs.lean](SimDefs.lean) selects
the plus sign when true. When false, the formal statement uses $n!+x^r=x^k$
to avoid truncated subtraction on natural numbers.

## Authorship and verification status

**Youngwoo Yoon** requested the research and is responsible for dissemination.
OpenAI ChatGPT/Codex generated the mathematical argument, the local Lean proof
and the verification scripts. This release makes no claim of independent human
review, peer review or priority.

The recorded build used Lean 4.34.1 on Linux x86-64. The five main results in
[Simmons.lean](Simmons.lean) depend on `propext`, `Classical.choice` and
`Quot.sound`, plus **19 native decisions**. One certifies the primorial
bounds and 18 certify intervals of the finite calculation. These uses of
[`native_decide`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)
require trust in the Lean compiler and runtime. Kernel reduction alone does
not establish these 19 decisions. The external theorem `brocard_global`
has only the three standard dependencies in the recorded audit.

- [Simmons.log](Simmons.log) gives the definitions, theorem signatures and axiom lists.
- [Audit.log](Audit.log) gives the expanded statements and further axiom checks.
- [verification.json](verification.json) records the environment and build totals.

## Proof outline

1. Put $s=k-r$. Replacing the factor $x^r$ in $x^r(x^s\pm1)$ by $x^s$
   gives a product of consecutive positive integers. Since $s\ge r$, the
   product is divisible by $n!$ and has no prime divisor greater than $n$.
   See [SimCore.lean](SimCore.lean).
2. [SimHeight.lean](SimHeight.lean) applies spectral height estimates in both
   orientations. [SimGlobal.lean](SimGlobal.lean) gives $n<10^6$.
   [SimPrim.lean](SimPrim.lean) bounds the product of primes up to each
   integer from 4,096 through 1,000,000. [SimSharp.lean](SimSharp.lean) and
   [SimHeightFull.lean](SimHeightFull.lean) sharpen the cutoff to $n<32768$.
3. [SimSmall.lean](SimSmall.lean) treats $1\le n<128$ by kernel computation.
   For $128\le n<32768$, [SimRules.lean](SimRules.lean) uses prime valuations
   to exclude exponents. [SimCheck.lean](SimCheck.lean) checks the remaining
   cases using integer power gaps. The root estimates from
   [SimRoot.lean](SimRoot.lean) only supply candidates. The checks verify
   the inequalities themselves. [SimFinite.lean](SimFinite.lean) assembles
   the small cases and the 18 intervals in `SimPart00` through `SimPart17`.

## Reproduce the Lean build

Use Bash, Git, elan, Python 3.10 or newer and a checkout with LF line endings.
Run the following commands in the repository root. They fetch the pinned
sources and Mathlib cache. Leave room for the dependency trees, cached
objects and a separate build directory.

```bash
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.34.1
mkdir deps
git clone --no-checkout --filter=blob:none https://github.com/openai/math.git deps/math
git -C deps/math sparse-checkout set lean
git -C deps/math checkout --detach d8a83e95f2784780115951f4e26343f0de305676
git clone https://github.com/Tariolle/brocard-ramanujan.git deps/brocard
git -C deps/brocard checkout --detach 72a35d0473368e01b87cd0dd2b2bf1409cc1ddaf
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git deps/mathlib4
git -C deps/mathlib4 checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd deps/mathlib4 && lake exe cache get $(cat ../../mathlib-roots.txt))
```

If necessary, fetch the full cache with `(cd deps/mathlib4 && lake exe cache get)`.
The first command below checks the inputs. The second builds the 813 upstream
modules and 40 local modules in dependency order and checks the axiom reports
for the five main theorems. Use `--jobs 1` to reduce memory use. Set `--out`
to a fresh path for each run.

```bash
python3 replay.py --oai deps/math/lean --brocard deps/brocard/lean --mathlib deps/mathlib4 --check
python3 replay.py --oai deps/math/lean --brocard deps/brocard/lean --mathlib deps/mathlib4 --jobs 2 --out replay-out
```

Inspect `replay-out/logs/Simmons.log` and `replay-out/logs/Audit.log`.
Some script diagnostics and source comments are in Korean.

[SHA256SUMS](SHA256SUMS) covers every distributed file except the manifest
itself. [pins.json](pins.json) records Lean and repository revisions, SHA-256
digests for the 40 local sources, 806 OpenAI modules, seven Tariolle modules
and three Mathlib configuration files. [mathlib-roots.txt](mathlib-roots.txt)
lists the 338 direct Mathlib imports. The replay checks the Mathlib revision
for a Git checkout and checks that required cached objects exist. It does
not rebuild Mathlib or its packages from source.

The recorded build compiled the upstream and local modules in stages.
The packaged replay script reconstructs those steps. Its input checks and
axiom checks have been tested separately. A fresh end-to-end run of the
commands above has yet to be confirmed.

## Arithmetic cross-checks

These scripts recompute the finite calculations independently of the Lean
output. Lean does not consume the JSON files. For the third check, install
`gmpy2` in a Python environment of your choice.

```bash
python3 verify_small.py
python3 verify_primorial.py
python3 -m pip install gmpy2==2.3.2
python3 verify_rows.py --jobs 2
```

| Recorded output | Coverage |
| --- | --- |
| [verify_small.json](verify_small.json) | 39,724 pairs $(n,k)$ for $1\le n<128$, giving all nine tuples |
| [verify_primorial.json](verify_primorial.json) | 995,905 integers and 1,991,810 inequalities |
| [verify_rows.json](verify_rows.json) | 32,640 square checks and 364,766 higher-power gap checks |

The optional `--counts-only` mode of `verify_rows.py` skips the power checks.
The full check uses GMP integer roots. Lean and Python may share GMP for
large-integer arithmetic, so the two runs can share arithmetic dependencies.

## Sources and related work

- G. J. Simmons, “A factorial conjecture,” *Journal of Recreational Mathematics* **1** (1968), p. 38. The reference is taken from R. K. Guy, *Unsolved Problems in Number Theory*, D25.
- [OpenAI Math, pinned Lean sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) supplies the spectral height machinery.
- Florent Tariolle, [A Lean Proof of the Brocard–Ramanujan Conjecture](https://arxiv.org/abs/2612.26449), especially Lemmas 3–4, and [pinned Lean sources](https://github.com/Tariolle/brocard-ramanujan/tree/72a35d0473368e01b87cd0dd2b2bf1409cc1ddaf/lean) supply the height and prime-sum estimates.
- [Mathlib, pinned revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) provides the underlying library.
- Related work includes [Kika Zen-U Hotta on the separation of factorials from perfect powers](https://hexagonmath.org/2612.02559v1) and [Jonathan S. Hartley on factorials and factor pairs](https://github.com/jon-hartley/brocard-ramanujan-erdos393/tree/7d7d3e3ba82236373fbac559b00749d7db461d8e).
