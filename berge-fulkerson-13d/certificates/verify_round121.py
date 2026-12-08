"""Verify the integer capacity certificates for remainder degree seven."""

from collections import Counter
from functools import cache
from itertools import product


CERTIFICATES = {
    (5, 4): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 4): 3, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 4): 3, (3, 4, 2): 3}),
    (5, 5): (3, {(1, 0, 3): 1, (1, 1, 1): 3, (2, 3, 1): 3, (3, 5, 1): 3}),
    (6, 5): (90, {(1, 0, 3): 30, (1, 1, 1): 90, (2, 2, 1): 40, (2, 2, 2): 35, (2, 3, 1): 90, (3, 2, 5): 36, (3, 4, 1): 40}),
    (6, 6): (3, {(1, 0, 3): 1, (1, 1, 1): 3, (2, 0, 6): 1, (2, 2, 2): 1, (2, 3, 1): 3, (3, 4, 2): 1}),
    (6, 7): (3, {(1, 0, 3): 1, (1, 1, 1): 3, (2, 3, 1): 3, (3, 5, 1): 3}),
    (7, 6): (30, {(1, 0, 3): 10, (1, 1, 1): 30, (2, 0, 6): 10, (2, 1, 2): 15, (2, 1, 3): 7, (2, 2, 1): 27, (2, 2, 2): 11, (2, 3, 1): 23, (3, 1, 6): 10, (3, 3, 2): 8}),
    (7, 7): (42, {(1, 0, 3): 14, (1, 1, 1): 42, (2, 2, 1): 28, (2, 2, 2): 21, (2, 3, 1): 42, (3, 1, 7): 12, (3, 4, 1): 28}),
    (7, 8): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 2, 2): 3, (2, 3, 1): 6, (3, 4, 2): 3}),
    (7, 9): (3, {(1, 0, 3): 1, (1, 1, 1): 3, (2, 3, 1): 3, (3, 5, 1): 3}),
    (8, 6): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 0, 6): 2, (2, 1, 1): 6, (2, 1, 2): 3, (2, 1, 3): 1, (2, 2, 1): 5, (2, 2, 2): 2, (3, 2, 2): 2}),
    (8, 7): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 4, (2, 1, 2): 3, (2, 1, 3): 1, (2, 2, 1): 5, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 1): 4}),
    (8, 8): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 2): 3, (2, 1, 3): 2, (2, 2, 1): 6, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 2): 3}),
    (8, 9): (18, {(1, 0, 3): 6, (1, 1, 1): 18, (2, 2, 1): 12, (2, 2, 2): 9, (2, 3, 1): 18, (3, 0, 9): 4, (3, 4, 1): 12}),
    (8, 10): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 2, 2): 3, (2, 3, 1): 6, (3, 4, 2): 3}),
    (8, 11): (3, {(1, 0, 3): 1, (1, 1, 1): 3, (2, 3, 1): 3, (3, 5, 1): 3}),
    (9, 7): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 6, (2, 1, 2): 3, (2, 2, 1): 4, (3, 2, 1): 4}),
    (9, 8): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 6, (2, 1, 2): 3, (2, 1, 3): 2, (2, 2, 1): 6, (2, 2, 2): 3, (3, 2, 2): 3}),
    (9, 9): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 4, (2, 1, 2): 3, (2, 1, 3): 1, (2, 2, 1): 5, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 1): 4}),
    (9, 10): (24, {(1, 0, 3): 8, (1, 1, 1): 24, (2, 1, 2): 12, (2, 1, 3): 8, (2, 1, 4): 3, (2, 2, 1): 24, (2, 2, 2): 12, (2, 3, 1): 24, (3, 3, 2): 12}),
    (9, 11): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 2, 1): 4, (2, 2, 2): 3, (2, 3, 1): 6, (3, 4, 1): 4}),
    (9, 12): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 2, 2): 3, (2, 3, 1): 6, (3, 4, 2): 3}),
    (9, 13): (3, {(1, 0, 3): 1, (3, 5, 1): 3}),
    (10, 9): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 6, (2, 1, 2): 3, (2, 2, 1): 4, (3, 2, 1): 4}),
    (10, 10): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 6, (2, 1, 2): 3, (2, 1, 3): 2, (2, 2, 1): 6, (2, 2, 2): 3, (3, 2, 2): 3}),
    (10, 11): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 4, (2, 1, 2): 3, (2, 1, 3): 1, (2, 2, 1): 5, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 1): 4}),
    (10, 12): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 2): 3, (2, 1, 3): 2, (2, 2, 1): 6, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 2): 3}),
    (10, 13): (6, {(1, 0, 3): 2, (1, 1, 1): 5, (2, 2, 2): 3, (2, 3, 1): 6, (3, 3, 3): 1, (3, 4, 1): 4}),
    (10, 14): (6, {(1, 0, 3): 2, (1, 1, 1): 5, (2, 3, 1): 5, (3, 4, 2): 3}),
    (11, 11): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 6, (2, 1, 2): 3, (2, 2, 1): 4, (3, 2, 1): 4}),
    (11, 12): (6, {(1, 0, 3): 2, (1, 1, 1): 6, (2, 1, 1): 6, (2, 1, 2): 3, (2, 1, 3): 2, (2, 2, 1): 6, (2, 2, 2): 3, (3, 2, 2): 3}),
    (11, 13): (12, {(1, 0, 3): 4, (1, 1, 1): 10, (2, 1, 2): 6, (2, 1, 3): 3, (2, 2, 1): 9, (2, 2, 2): 6, (3, 2, 3): 2, (3, 3, 1): 8}),
    (11, 14): (6, {(1, 0, 3): 2, (1, 1, 1): 5, (2, 1, 3): 2, (2, 2, 1): 5, (2, 2, 2): 3, (3, 3, 2): 3}),
    (11, 15): (6, {(1, 0, 3): 2, (1, 1, 1): 4, (2, 1, 4): 1, (2, 2, 2): 3, (3, 3, 3): 2}),
    (11, 16): (12, {(1, 0, 3): 4, (2, 0, 6): 1, (2, 3, 1): 6, (3, 3, 4): 3}),
}


def local_states(degree, maximal_rows):
    remaining_degree = 14 - degree
    other_rows = degree + 7 - maximal_rows
    spectra = []
    for y, w in product(range(1, 6), range(remaining_degree + 1)):
        if w >= 2 * y:
            continue
        occurrences = 3 * y - w
        for k in range(min(maximal_rows, occurrences) + 1):
            small = occurrences - k
            if small > other_rows:
                continue
            if w == 0 and small != 0:
                continue
            if w > 0 and 2 * small <= w:
                continue
            spectra.append((y, w, k))

    @cache
    def multisets(y, w, k, first):
        if y == 0:
            return ((),) if w == k == 0 else ()
        rows = []
        for i in range(first, len(spectra)):
            ey, ew, ek = spectra[i]
            if ey <= y and ew <= w and ek <= k:
                rows.extend((i, *rest) for rest in multisets(y - ey, w - ew, k - ek, i))
        return tuple(rows)

    stars = tuple(row for row in multisets(7, remaining_degree, maximal_rows, 0) if len(row) >= 3)
    used_spectra = {i for row in stars for i in row}
    marked = set()
    profiles = set()
    for cut in multisets(9, remaining_degree, maximal_rows + 6, 0):
        if len(cut) < 7 or any(i not in used_spectra for i in cut):
            continue
        packages = [(w, 3 * y - w - k) for y, w, k in (spectra[i] for i in cut) if w > 0]
        singleton_units = packages.count((1, 1))
        nonsingle = [pkg for pkg in packages if pkg != (1, 1)]
        if other_rows > remaining_degree:
            degree_after_units = remaining_degree - singleton_units
            if degree_after_units <= 1:
                continue
            if degree_after_units == 2 and any(w >= n for w, n in nonsingle):
                continue
        if all(w == 1 for w, _ in nonsingle) and nonsingle and all(n != 2 for _, n in nonsingle):
            continue
        available = Counter(i for i in cut if spectra[i][2] > 0)
        if sum(available.values()) >= 7:
            profiles.add(tuple(sorted(packages)))
        for counts in product(*(range(n + 1) for n in available.values())):
            if sum(counts) == 7:
                marked.add(tuple(i for i, n in zip(available, counts) for _ in range(n)))
    return spectra, stars, marked, profiles


def verify():
    remaining = {degree: [] for degree in range(5, 12)}
    verified = set()
    for degree in remaining:
        for maximal_rows in range(1, degree + 8):
            spectra, stars, marked, _ = local_states(degree, maximal_rows)
            key = degree, maximal_rows
            if not stars or not marked:
                continue
            if key not in CERTIFICATES:
                remaining[degree].append(maximal_rows)
                continue
            scale, weights = CERTIFICATES[key]
            assert scale > 0 and all(w >= 0 and spectrum in spectra for spectrum, w in weights.items()), key
            z = [weights.get(edge, 0) for edge in spectra]
            assert all(sum(spectra[i][2] * z[i] for i in row) <= 2 * scale * (len(row) - 2)
                       for row in stars), key
            least_cut_weight = min(sum(z[i] for i in row) for row in marked)
            assert maximal_rows * least_cut_weight > 2 * scale * (degree + 6), key
            verified.add(key)
    assert verified == set(CERTIFICATES)
    assert remaining == {5: [1, 2, 3], 6: [1, 2, 3, 4], 7: [3, 4, 5],
                         8: [5], 9: [], 10: [], 11: []}, remaining
    print(f"Verified {len(verified)} integer capacity certificates.")
    print("Remaining maximal-row counts:", remaining)


if __name__ == "__main__":
    verify()
