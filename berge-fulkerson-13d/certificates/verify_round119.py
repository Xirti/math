"""Verify the dependent boundary descriptions left by Round 118."""

from collections import Counter
from itertools import product

from verify_round118 import (
    admissible_profiles,
    dot,
    has_short_relation,
    projected_words,
    solve_independent_columns,
)


def check_uniformity(groups, profiles, mod_rank):
    # Every actual two-dimensional relation space containing the constant word
    # is one of these planes, even if the full projected relation space is larger.
    planes = {
        frozenset(tuple((constant + scale * value + 1) % 3 - 1 for value in word)
                  for constant, scale in product((-1, 0, 1), repeat=2))
        for word in projected_words(groups, profiles) if len(set(word)) > 1
    }
    assert len(planes) == {3: 4, 4: 1}[mod_rank]
    active = tuple(j for j, size in enumerate(groups) if size)
    for plane in planes:
        has_empty_only_word = any(any(word) and all(word[j] == 0 for j in active) for word in plane)
        assert has_empty_only_word or has_short_relation(groups, plane)


def fiber_bases(groups, profiles, empty_nullity):
    assert empty_nullity == 1
    active = tuple(j for j, size in enumerate(groups) if size)
    empty = tuple(j for j, size in enumerate(groups) if not size)
    ports = tuple(zip(*profiles))
    equations = [(1,) * len(empty), *(tuple(port[j] for j in empty) for port in ports)]
    direction = next(word for word in product((-1, 0, 1), repeat=len(empty))
                     if any(word) and all(dot(row, word) == 0 for row in equations))
    anchor = direction.index(1)
    retained = tuple(j for i, j in enumerate(empty) if i != anchor)
    matrix = [row[:anchor] + row[anchor + 1:] for row in equations]
    full_direction = tuple(direction[empty.index(j)] if j in empty else 0 for j in range(6))
    bases = []
    for residue in (1, 2):
        for used in product((0, 1), repeat=len(active)):
            active_total = dot(used, tuple(groups[j] for j in active))
            active_ports = tuple(dot(used, tuple(port[j] for j in active)) for port in ports)
            for shadow in product((0, 1), repeat=4):
                if (sum(shadow) + active_total) % 2 != 1:
                    continue
                right = (1 - sum(used), *(residue + a - b for a, b in zip(shadow, active_ports)))
                values = solve_independent_columns(matrix, right)
                if values is None:
                    continue
                coeff = dict(zip(active, used))
                coeff.update(zip(retained, values))
                bases.append((residue, tuple(coeff.get(j, 0) for j in range(6))))
    return full_direction, bases


def main():
    totals = Counter()
    projected_ranks = Counter()
    for groups, profiles, mod_rank, empty_nullity in admissible_profiles():
        if empty_nullity == 0:
            continue
        projected_ranks[mod_rank] += 1
        check_uniformity(groups, profiles, mod_rank)
        direction, bases = fiber_bases(groups, profiles, empty_nullity)
        if not bases:
            totals["no fractional boundary row"] += 1
            continue
        # In the remaining descriptions all carriers are g + N_j + t(N_a - N_b).
        # The integer repair for this entire line is proved in Round 119.
        assert direction.count(1) == direction.count(-1) == 1
        assert len(bases) == 1
        residue, coeff = bases[0]
        assert residue == 1 and coeff.count(1) == 1 and sum(abs(a) for a in coeff) == 1
        assert direction[coeff.index(1)] == 0
        totals["twin-column line"] += 1
    assert projected_ranks == {3: 1, 4: 19}, projected_ranks
    assert totals == {"no fractional boundary row": 18, "twin-column line": 2}, totals
    print("Dependent profile ranks:", dict(sorted(projected_ranks.items())))
    print("Dependent profile closures:", dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
