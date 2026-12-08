"""Verify the fractional-part profiles of private seven-crossing cuts."""

from collections import Counter
from itertools import product

from verify_round121 import local_states


PREVIOUS_REMAINDERS = {5: (1, 2, 3), 6: (1, 2, 3, 4), 7: (3, 4, 5), 8: (5,)}


def group_signs(weight, rows):
    """Counts of coefficients equal to one, above one, and below one."""
    for integral in range(rows + 1):
        for above in range(rows - integral + 1):
            below = rows - integral - above
            if below + above == 0:
                if weight == integral:
                    yield integral, above, below
            elif integral + above < weight < integral + 2 * above + below:
                yield integral, above, below


def verify():
    pure = set()
    mixed = set()
    for degree, counts in PREVIOUS_REMAINDERS.items():
        for maximal_rows in counts:
            _, _, _, profiles = local_states(degree, maximal_rows)
            for groups in profiles:
                for signs in product(*(group_signs(*group) for group in groups)):
                    integral, low, high = map(sum, zip(*signs))
                    if low + high == 0:
                        pure.add((degree, maximal_rows))
                        continue
                    complement = 14 - degree - integral - low
                    fractional = low + high - complement
                    if min(fractional, complement) <= 2:
                        continue
                    # If all fractional rows have original weight >1/3,
                    # every unit witness edge carrying them uses exactly two.
                    if low == 0 and high % 2:
                        continue
                    assert low + high == 6 and fractional == complement == 3 and low <= 1
                    residual_groups = Counter(
                        (weight - one - above, above + below)
                        for (weight, _), (one, above, below) in zip(groups, signs)
                        if above + below
                    )
                    assert residual_groups == {(1, 3): 1, (2, 3): 1}, (degree, maximal_rows, groups, signs)
                    mixed.add((degree, maximal_rows))
    assert pure == {(5, 3)}
    assert mixed == {(5, 1), (6, 2), (6, 3), (7, 4), (7, 5)}
    print("Only pure profile (5, 3) remains after the six-row reconstruction.")
    print("Mixed profiles ruled out by reconstruction:", sorted(mixed))


if __name__ == "__main__":
    verify()
