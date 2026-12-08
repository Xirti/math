"""Exact finite part of Round 118, independent of any graph enumeration."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first, *tail)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def bits(mask, width):
    return tuple((mask >> i) & 1 for i in range(width))


def rank(rows, modulus=None):
    matrix = [list(row) if modulus is None else [x % modulus for x in row] for row in rows]
    rank = 0
    for col in range(len(matrix[0])):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        base = matrix[rank]
        for i in range(rank + 1, len(matrix)):
            row = matrix[i]
            reduced = [base[col] * x - row[col] * y for x, y in zip(row, base)]
            matrix[i] = reduced if modulus is None else [x % modulus for x in reduced]
        rank += 1
    return rank


def solve_independent_columns(rows, right):
    matrix = [[Fraction(x) for x in (*row, rhs)] for row, rhs in zip(rows, right)]
    size = len(rows[0])
    for col in range(size):
        pivot = next(i for i in range(col, len(matrix)) if matrix[i][col])
        matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
        row = matrix[col]
        base = [x / row[col] for x in row]
        matrix[col] = base
        for i, row in enumerate(matrix):
            if i != col and row[col]:
                matrix[i] = [x - row[col] * y for x, y in zip(row, base)]
    if any(row[-1] for row in matrix[size:]):
        return None
    return tuple(row[-1] for row in matrix[:size])


def admissible_profiles():
    label_permutations = tuple(permutations(range(4)))
    actions = tuple(
        tuple(sum(((mask >> i) & 1) << perm[i] for i in range(4)) for mask in range(16))
        for perm in label_permutations
    )
    for masks in combinations_with_replacement(range(16), 6):
        profiles = tuple(bits(mask, 4) for mask in masks)
        owners = tuple(zip(*profiles))
        if len(set(owners)) != 4 or any(sum(owner) != 3 for owner in owners):
            continue
        # First quotient the unordered multiset of profiles by port permutations.
        if masks != min(tuple(sorted(action[mask] for mask in masks)) for action in actions):
            continue
        parity = tuple((1 - sum(row)) % 2 for row in profiles)
        if parity.count(0) not in (2, 4):
            continue
        preserving = [
            action for action in actions if tuple(sorted(action[mask] for mask in masks)) == masks
        ]
        for extras in compositions((6 - sum(parity)) // 2, 6):
            groups = tuple(rem + 2 * extra for rem, extra in zip(parity, extras))
            if 0 not in groups:
                continue
            labels = tuple(zip(masks, groups))
            if labels != min(
                tuple(sorted((action[mask], size) for mask, size in labels))
                for action in preserving
            ):
                continue
            matrix = [(1 - size, *row) for size, row in zip(groups, profiles)]
            real_rank = rank(matrix)
            if real_rank < 4:
                continue
            if real_rank == 4 and not any(
                all(dot(signs, row) == 1 - size for size, row in zip(groups, profiles))
                for signs in product((-1, 1), repeat=4) if sum(signs) == 0
            ):
                continue
            empty_rows = [(1, *row) for size, row in zip(groups, profiles) if not size]
            yield groups, profiles, rank(matrix, modulus=3), len(empty_rows) - rank(empty_rows)


def independent_empty_profiles():
    for groups, profiles, mod_rank, empty_nullity in admissible_profiles():
        if empty_nullity == 0:
            yield groups, profiles, mod_rank


def possible_rows(groups, profiles, residue):
    """Enumerate gamma where the large coordinates are all residue / 3."""
    active = [j for j, size in enumerate(groups) if size]
    empty = [j for j, size in enumerate(groups) if not size]
    small_ports = tuple(zip(*profiles))
    matrix = [(1,) * len(empty), *(tuple(row[j] for j in empty) for row in small_ports)]
    for used in product((0, 1), repeat=len(active)):
        num_active = dot(used, tuple(groups[j] for j in active))
        from_active = tuple(dot(used, tuple(row[j] for j in active)) for row in small_ports)
        for shadow in product((0, 1), repeat=4):
            if (num_active + sum(shadow)) % 2 != 1:
                continue
            right = (1 - sum(used), *(residue + u - v for u, v in zip(shadow, from_active)))
            coeff = solve_independent_columns(matrix, right)
            if coeff is None:
                continue
            gamma = [0] * 6
            for j, value in zip(active, used):
                gamma[j] = value
            for j, value in zip(empty, coeff):
                gamma[j] = value
            yield residue, tuple(gamma)


def complement(carrier):
    residue, gamma = carrier
    return tuple(residue * (1 - value) for value in gamma)


def nonnegative_integral(vector):
    return all(value >= 0 and value.denominator == 1 for value in vector)


EDGE_TYPES = tuple(
    ((large - sum(small)) // 3, small)
    for small in product((0, 1), repeat=6)
    for large in range(7)
    if 2 * large + sum(small) > 0 and (2 * large + sum(small)) % 3 == 0
)


def actual_on_types(row, edge_types):
    residue, gamma = row
    return all(residue * g + dot(gamma, small) in (0, 1) for g, small in edge_types)


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def integer_repair(remainder, repairs):
    @cache
    def search(current, slots, first):
        if nonnegative_integral(current):
            return True
        if slots == 0:
            return False
        return any(search(subtract(current, repairs[i]), slots - 1, i)
                   for i in range(first, len(repairs)))

    assert sum(remainder).denominator == 1
    return search(remainder, int(sum(remainder)), 0)


def direct_certificate(carrier, carriers, small_rows):
    remainder = complement(carrier)
    if nonnegative_integral(remainder):
        return "coefficient"
    residue, gamma = carrier
    types = tuple((g, small) for g, small in EDGE_TYPES if residue * g + dot(gamma, small) in (0, 1))
    if any(actual_on_types(other, types) and nonnegative_integral(complement(other))
           for other in carriers):
        return "alternate"
    repairs = tuple(row[1] for row in small_rows if min(row[1]) < 0 and actual_on_types(row, types))
    if integer_repair(remainder, repairs):
        return "exchange"
    return None


def check_cone_certificate(carrier, unresolved, small_rows, groups, profiles):
    residue, gamma = carrier
    remainder = complement(carrier)
    assert residue == 1 and all(value.denominator == 1 for value in gamma)
    overused, = (j for j, value in enumerate(remainder) if value < 0)
    assert remainder[overused] == -1

    # Any violated facet of R has l_overused >= 1 + sum_j R_j l_j.
    # Check that substitution proves positive half-excess for every other carrier.
    for other in unresolved:
        if other == carrier:
            continue
        other_residue, coeff = other
        assert other_residue == 1
        multiplier = 3 * coeff[overused] - 1
        assert multiplier > 0
        assert all(3 * coeff[j] - 1 + multiplier * remainder[j] >= 0
                   for j in range(6) if j != overused)

    # These are only necessary boundary conditions for cone summands.
    forbidden_groups = [j for j, size in enumerate(groups) if size and not remainder[j]]
    forbidden_ports = [port for port in zip(*profiles) if dot(port, remainder) == 0]
    fixes = [coeff for _, coeff in small_rows if coeff[overused] < 0
             and all(not coeff[j] for j in forbidden_groups)
             and all(dot(coeff, port) == 0 for port in forbidden_ports)]
    assert all(nonnegative_integral(subtract(remainder, coeff)) for coeff in fixes)
    return "cone repair" if fixes else "cone contradiction"


def localized_rows(groups, profiles, word):
    """Rows of residue ±word on the face generated by its support."""
    active = [j for j, size in enumerate(groups) if size]
    empty = [j for j, size in enumerate(groups) if not size]
    ports = tuple(zip(*profiles))
    matrix = [(1,) * len(empty), *(tuple(row[j] for j in empty) for row in ports)]
    for sign in (-1, 1):
        large = tuple(Fraction((-sign * word[j]) % 3, 3) for j in active)
        degree = dot(large, tuple(groups[j] for j in active))
        for used in product((0, 1), repeat=len(active)):
            if any(use and alpha == 0 for use, alpha in zip(used, large)):
                continue
            beta = subtract(used, large)
            for shadow in product((0, 1), repeat=4):
                if (sum(shadow) + sum(groups[j] * use for j, use in zip(active, used))) % 2 != 1:
                    continue
                if any(use and not any(bit and val for bit, val in zip(port, word))
                       for use, port in zip(shadow, ports)):
                    continue
                right = (1 - degree - sum(beta), *(use - dot(beta, tuple(port[j] for j in active))
                                                   for use, port in zip(shadow, ports)))
                values = solve_independent_columns(matrix, right)
                if values is None:
                    continue
                scaled = tuple(3 * value for value in values)
                if any(value.denominator % 3 == 0 or
                       (value.numerator - sign * word[j] * value.denominator) % 3
                       for j, value in zip(empty, scaled)):
                    continue
                small = dict(zip(active, beta))
                small.update(zip(empty, values))
                yield (*large, *(small[j] for j in range(6)))


def projected_words(groups, profiles):
    columns = tuple(zip(*[(1 - size, *row) for size, row in zip(groups, profiles)]))
    return tuple(word for word in product((-1, 0, 1), repeat=6)
                 if any(word) and all(dot(word, col) % 3 == 0 for col in columns))


def has_short_relation(groups, words):
    for word in words:
        large = tuple(-word[j] for j, size in enumerate(groups) for _ in range(size))
        relation = large + word
        if any(large) and 1 <= relation.count(1) == relation.count(-1) <= 3:
            return True
    return False


def check_rank_three(groups, profiles):
    planes = {
        frozenset(tuple((constant + scale*x + 1) % 3 - 1 for x in word)
                  for constant, scale in product((-1, 0, 1), repeat=2))
        for word in projected_words(groups, profiles) if len(set(word)) > 1
    }
    assert len(planes) == 4
    assert all(has_short_relation(groups, plane) for plane in planes)


def forced_catalogs(groups, profiles, words):
    for word in words:
        if next(value for value in word if value) == 1 and any(
            size and value == 0 for size, value in zip(groups, word)
        ):
            yield word, tuple(localized_rows(groups, profiles, word))


def check_two_directions(groups, profiles):
    """In this branch the projected kernel equals the actual kernel."""
    words = projected_words(groups, profiles)
    if has_short_relation(groups, words):
        return "short relation"

    catalogs = tuple(rows for _, rows in forced_catalogs(groups, profiles, words))
    if any(not rows for rows in catalogs):
        return "missing localized carrier"

    target = (Fraction(4, 3),) * sum(size != 0 for size in groups) + (Fraction(2, 3),) * 6
    for rows in product(*catalogs):
        if not any(nonnegative_integral(tuple(value - sum(n * row[j] for n, row in zip(counts, rows))
                                              for j, value in enumerate(target)))
                   for counts in product(range(5), repeat=len(rows))):
            return "open"
    return "joint localized cover"


def scaled_group_rows(groups, profiles, words):
    """Generate six times the row coefficients, restricting large coordinates to be uniform in each group."""
    active = [j for j, size in enumerate(groups) if size]
    empty = [j for j, size in enumerate(groups) if not size]
    sizes = tuple(groups[j] for j in active)
    ports = tuple(zip(*profiles))
    matrix = [(1,) * len(empty), *(tuple(row[j] for j in empty) for row in ports)]
    for word in ((0,) * 6, *words):
        numerators = tuple(tuple(k for k in range(4) if (k + word[j]) % 3 == 0) for j in active)
        for values in product(*numerators):
            large = tuple(Fraction(value, 3) for value in values)
            degree = dot(large, sizes)
            for used in product((0, 1), repeat=len(active)):
                beta = subtract(used, large)
                for shadow in product((0, 1), repeat=4):
                    if (dot(sizes, used) + sum(shadow)) % 2 != 1:
                        continue
                    right = (1 - degree - sum(beta), *(use - dot(beta, tuple(port[j] for j in active))
                                                       for use, port in zip(shadow, ports)))
                    empty_beta = solve_independent_columns(matrix, right)
                    if empty_beta is None:
                        continue
                    scaled = (3 * value for value in empty_beta)
                    if any(value.denominator % 3 == 0 or (value.numerator - word[j] * value.denominator) % 3
                           for j, value in zip(empty, scaled)):
                        continue
                    small = dict(zip(active, beta))
                    small.update(zip(empty, empty_beta))
                    yield scale_six((*large, *(small[j] for j in range(6))))


def scale_six(row):
    assert all((6 * value).denominator == 1 for value in row)
    return tuple(int(6 * value) for value in row)


def cover_from_scaled_rows(num_groups, rows):
    large_rows = tuple(row for row in rows if any(row[:num_groups]))
    small_rows = tuple(row[num_groups:] for row in rows if not any(row[:num_groups]) and min(row[num_groups:]) < 0)

    @cache
    def small_cover(remainder, slots, first):
        if all(value >= 0 and value % 6 == 0 for value in remainder):
            return True
        return slots > 0 and any(small_cover(subtract(remainder, small_rows[i]), slots - 1, i)
                                 for i in range(first, len(small_rows)))

    @cache
    def full_cover(remainder, first):
        large, small = remainder[:num_groups], remainder[num_groups:]
        if all(value % 6 == 0 for value in large) and small_cover(small, sum(small) // 6, 0):
            return True
        return any(full_cover(subtract(remainder, large_rows[i]), i)
                   for i in range(first, len(large_rows))
                   if all(value >= used for value, used in zip(large, large_rows[i][:num_groups])))

    return full_cover((8,) * num_groups + (4,) * 6, 0)


def check_joint_edge_spectra(groups, profiles):
    words = projected_words(groups, profiles)
    active = [j for j, size in enumerate(groups) if size]
    sizes = tuple(groups[j] for j in active)
    ports = tuple(zip(*profiles))
    code = [tuple(-word[j] for j in active) + word for word in words]
    edge_types = tuple(large + small
                       for large in product(*(range(size + 1) for size in sizes))
                       for small in product((0, 1), repeat=6)
                       if any(large + small) and all(dot(large + small, word) % 3 == 0 for word in code))
    port_types = [(0,) * len(active) + port for port in ports]
    port_types.extend(tuple(int(j == h) for j in range(len(active))) + tuple(int(j == group) for j in range(6))
                      for h, group in enumerate(active))
    candidates = set(scaled_group_rows(groups, profiles, words))
    catalogs = tuple(tuple((scale_six(row), tuple(word[j] for j in active) + word) for row in rows)
                     for word, rows in forced_catalogs(groups, profiles, words))
    open_rosters = []
    checked = 0
    for roster in product(*catalogs):
        checked += 1
        types = tuple(edge for edge in edge_types if all(
            dot(row, edge) in (0, 6) and (not dot(row, edge) or any(a and b for a, b in zip(edge, support)))
            for row, support in roster
        ))
        if any(port not in types for port in port_types):
            continue
        rows = {row for row in candidates if all(dot(row, edge) in (0, 6) for edge in types)}
        rows.update(row for row, _ in roster)
        if not cover_from_scaled_rows(len(active), sorted(rows)):
            open_rosters.append(tuple(row for row, _ in roster))
    return checked, tuple(open_rosters)


def main():
    profiles = Counter()
    certificates = Counter()
    ranks = Counter()
    two_directions = Counter()
    open_profiles = []
    joint_edge_totals = []
    for groups, boundary, mod_rank in independent_empty_profiles():
        candidates = tuple(row for residue in (1, 2) for row in possible_rows(groups, boundary, residue))
        small_rows = tuple(possible_rows(groups, boundary, 0))
        profiles["total"] += 1
        ranks[mod_rank] += 1
        if not candidates:
            profiles["no carrier"] += 1
            continue
        unresolved = []
        for carrier in candidates:
            method = direct_certificate(carrier, candidates, small_rows)
            if method is None:
                unresolved.append(carrier)
            else:
                certificates[method] += 1
        if unresolved:
            profiles["needs cone"] += 1
        for carrier in unresolved:
            method = check_cone_certificate(carrier, unresolved, small_rows, groups, boundary)
            certificates[method] += 1
    assert certificates == {"coefficient": 188, "alternate": 28, "exchange": 18,
                            "cone repair": 12, "cone contradiction": 6}, certificates

    for groups, boundary, mod_rank in independent_empty_profiles():
        if mod_rank == 3:
            check_rank_three(groups, boundary)
        if mod_rank != 4:
            continue
        result = check_two_directions(groups, boundary)
        two_directions[result] += 1
        if result == "open":
            masks = tuple(sum(b << i for i, b in enumerate(row)) for row in boundary)
            checked, open_rosters = check_joint_edge_spectra(groups, boundary)
            joint_edge_totals.append((checked, len(open_rosters)))
            if open_rosters:
                open_profiles.append((groups, masks, open_rosters))
    assert ranks == {5: 60, 4: 56, 3: 1}, ranks
    assert profiles == {"total": 117, "no carrier": 45, "needs cone": 16}, profiles
    assert two_directions == {"short relation": 46, "missing localized carrier": 6,
                              "joint localized cover": 2, "open": 2}, two_directions
    assert sorted(joint_edge_totals) == [(100, 0), (120, 4)], joint_edge_totals
    print("Profiles:", dict(sorted(profiles.items())))
    print("Carrier certificates:", dict(sorted(certificates.items())))
    print("Rank-four profiles:", dict(sorted(two_directions.items())))
    print("Joint edge spectrum checks (total, open):", sorted(joint_edge_totals))
    print("Open profile and scaled rosters:", open_profiles)


if __name__ == "__main__":
    main()
