"""Construct the equality cases and audit their literal windows and marked letters."""

import argparse
import hashlib
import json
from collections import Counter
from itertools import permutations
from math import factorial


def join(words, max_overlap):
    result = ""
    for word in words:
        for size in range(min(len(result), len(word), max_overlap), -1, -1):
            if size == 0 or result.endswith(word[:size]):
                result += word[size:]
                break
    return result


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


def first_permutations(word, n):
    seen = {}
    for i in range(len(word) - n + 1):
        window = word[i:i+n]
        if len(set(window)) == n:
            seen.setdefault(window, i)
    assert len(seen) == factorial(n)
    return list(seen)


def recursive_donor(k):
    word = "0"
    for size in range(1, k):
        rows = (p + str(size) + p for p in first_permutations(word, size))
        word = join(rows, size)
    assert len(word) == {2: 3, 3: 9, 4: 33, 5: 153}[k]
    return word


def equality_word(n, classes_flipped):
    k = n - 2
    m = n - 1
    donor = recursive_donor(k)
    order = first_permutations(donor, k)
    classes = sorted({min(rotations(r)) for r in order})
    assert 0 <= classes_flipped <= len(classes)
    flipped = set(classes[:classes_flipped])
    a, b = str(k), str(m)
    blocks = []
    for ordinary in order:
        x, y = (b, a) if min(rotations(ordinary)) in flipped else (a, b)
        rows = [q + x + q for q in rotations(ordinary + y)]
        block = join(rows, m - 1)
        assert block.startswith(ordinary + y + x) and block.endswith(x + y + ordinary)
        assert (block.count(x), block.count(y)) == (m, m + 1)
        blocks.append(block)
    return join(blocks, k)


def contract(word, n, positions):
    """Recover ordinary blocks using the first physical representative of each permutation."""
    k = n - 2
    entries = sorted(starts[0] for p, starts in positions.items()
                     if positions[p[-1]+p[:-1]][0] != starts[0]-1)
    groups = []
    for start in entries:
        if not groups or start-groups[-1][-1] != n+1:
            groups.append([])
        groups[-1].append(start)
    assert len(groups) == factorial(k) and all(len(g) == n-1 for g in groups)
    result = ""
    previous_end = 0
    for g in groups:
        start, end = g[0], g[-1]+2*n-1
        ordinary = word[start:start+k]
        assert word[end-k:end] == ordinary
        overlap = max(0, previous_end-start)
        assert overlap <= k and result.endswith(ordinary[:overlap])
        result += word[previous_end:start] + ordinary[overlap:]
        previous_end = end
    result += word[previous_end:]
    assert set(result) == {str(i) for i in range(k)}
    first_permutations(result, k)
    assert len(word)-len(result) == factorial(n)+factorial(n-1)
    assert all(word.count(c)-result.count(c) == n*factorial(k) for c in set(result))
    return result


def verify(word, n, j):
    k = n - 2
    m = n - 1
    alphabet = "".join(map(str, range(n)))
    a, b = str(k), str(m)
    assert set(word) == set(alphabet)
    positions = {}
    for i in range(len(word) - n + 1):
        window = word[i:i+n]
        if len(set(window)) == n:
            positions.setdefault(window, []).append(i)
    required = {"".join(p) for p in permutations(alphabet)}
    assert positions.keys() == required
    assert (word.count(a), word.count(b)) == (factorial(m)+k*j, factorial(m)+factorial(k)-k*j)
    assert len(word) == factorial(n) + factorial(m) + len(recursive_donor(k))
    # Read missing links directly from actual window positions in the finished word.
    # Check both first and last representatives. No construction blocks are used here.
    for pick in (0, -1):
        gaps = Counter()
        by_class = Counter()
        for p, starts in positions.items():
            q = p[1:] + p[0]
            if positions[q][pick] != starts[pick] + 1:
                gaps[p[0]] += 1
                by_class[min(rotations(p))] += 1
        assert len(by_class) == factorial(m) and set(by_class.values()) == {1}
        assert set(gaps) <= {a, b}
        assert gaps[b] == m*(word.count(a)-factorial(m))
        assert gaps[a] == m*(word.count(b)-factorial(m))
    lower_word = contract(word, n, positions)
    return dict(j=j, counts=[word.count(a), word.count(b)], length=len(word), contracted_length=len(lower_word),
                covered=len(positions), repeated_windows=sum(map(len, positions.values()))-len(positions),
                sha256=hashlib.sha256(word.encode()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, choices=range(4, 8), default=7)
    parser.add_argument("--word", type=int, help="print the verified word for this value of j")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O to enable the verification assertions.")
    n = args.n
    if args.word is not None:
        word = equality_word(n, args.word)
        verify(word, n, args.word)
        print(word)
        return
    cases = [verify(equality_word(n, j), n, j) for j in range(factorial(n-3)+1)]
    print(json.dumps({"n": n, "marked_letters": [str(n-2), str(n-1)], "cases": cases},
                     indent=2))


if __name__ == "__main__":
    main()
