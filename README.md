# Two-letter frequencies in superpermutations

This repository contains a Lean 4 proof of the exact frequency theorem for two
specified letters in a superpermutation. A superpermutation on $n$ letters
contains every permutation of those letters as a contiguous substring.

## The theorem

Let $n=k+2\ge4$, let $a,b$ be distinct letters, and let $S(k)$ denote the
shortest length of a $k$-letter superpermutation. The theorem
`Superpermutation.pair_frequency_exact` proves all three statements.

1. The minimum of the total number of occurrences of $a$ and $b$ is
   $2(k+1)!+k!$.
2. At that minimum, the possible ordered frequency pairs are exactly
   $((k+1)!+kj, (k+1)!+k!-kj)$ for integers $0\le j\le (k-1)!$.
3. For each such pair, the shortest length is $(k+2)!+(k+1)!+S(k)$.

With seven letters, the minimum sum is **1,560** and the 25 ordered pairs run
from $(720,840)$ to $(840,720)$ in increments of five in the first coordinate.
The specialized lower bound of **5,913** at this frequency sum uses the known
value $S(5)=153$ as a hypothesis. The file also verifies a word of length 5,913
for each of the 25 pairs. The optimization is over words with the specified
frequencies. [Five-letter minimum](https://superpermutations.com/n/5)

The proof uses rotation classes to bound the number of occurrences. At
equality, the permutations of each rotation class occur in one consecutive row. The rows
assemble into blocks indexed by permutations of the other $k$ letters.
Contracting those blocks gives a $k$-letter superpermutation. The reverse
construction attains the bound. The construction uses the recursive lift and
swaps of the marked letters by rotation class. [Johnston, Section 3](https://arxiv.org/abs/1303.4150)

Johnston's Lemma 5 also gives all 25 seven-letter witness profiles at
length 5,913. The classical word has 24 independently swappable blocks.
Counting the two marked letters gives 30 and 35 occurrences per block,
respectively, and switching a block changes their counts by five in
opposite directions. The universal frequency lower bound and the forced
structure at equality are what yield the exact classification and
shortest-length formula for arbitrary words.
[Johnston, Lemma 5](https://arxiv.org/abs/1303.4150)

A written proof in Chinese accompanies the formalization. [中文证明](proof.zh.md)

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan). The toolchain file selects
Lean 4.19.0, and the Lake configuration pins mathlib v4.19.0.

```sh
lake exe cache get PairFrequency.lean
lake env lean "$PWD/PairFrequency.lean"
```

The cache provides the dependencies. The absolute source path lets Lean resolve
the adjacent `ordinary-five.txt` fixture.

If the mathlib cache executable fails to launch on macOS with a
`__DATA_CONST` loader error, fetch the same cache with the Lean interpreter.

```sh
lake build +Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get PairFrequency.lean
lake env lean "$PWD/PairFrequency.lean"
```

The final `#print axioms` commands report the assumptions of each named
result. The general theorem and the specialization conditional on $S(5)=153$
use the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
The separate seven-letter witness check uses `native_decide`.

The standard-library Python script generates the 25 seven-letter cases and
checks literal permutation coverage, frequencies, and lengths independently.

```sh
python3 check_pair_minimum.py
python3 check_pair_minimum.py --word 12
```

The second command prints the case with 780 copies of each specified letter.
The included 153-character five-letter fixture comes from the recursive
construction implemented in the same script. [Lean source](PairFrequency.lean)

## AI assistance

OpenAI language models, accessed through ChatGPT and Codex, contributed
to problem exploration, proof development, Lean formalization, and the
scientific write-up.

## License

MIT. [License text](LICENSE)
