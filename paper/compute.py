#!/usr/bin/env python3
"""Hermetic pure-Python computation for WOWII Conjecture 189.

Computes exact graph invariants (degree sequence, second-smallest degree sigma,
even-distance counts, diameter, connectivity, traceability, antipodal partners)
on benchmark and parametric graph families, runs an exhaustive labeled connected
census for 2 <= n <= 5, evaluates the Theorem 7 order-degree threshold versus
Easwar-Johari's 2*sigma+3 boundary, evaluates the Theorem 18 critical-exterior
quadratic path-length bounds, censuses the admissible distance profiles of
the pointwise inequalities used in Theorems 20 and 23, and enumerates the
connected C_4-free isomorphism classes on 2 <= n <= 9 satisfying the
even-distance hypothesis (Theorem 4).  Every numeric cell of Table tab:bench
is emitted as its own key.
"""

# Standard Library
from collections import deque
from itertools import combinations, product
from pathlib import Path

# First Party
from ouropen_emit import Emitter


PAPER_DIR = Path(__file__).resolve().parent


def build_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def bfs_distances(adj, src):
    n = len(adj)
    dist = [-1] * n
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        du = dist[u]
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = du + 1
                q.append(w)
    return dist


def all_pairs_dist(adj):
    return [bfs_distances(adj, v) for v in range(len(adj))]


def is_connected(adj):
    if not adj:
        return True
    return all(d >= 0 for d in bfs_distances(adj, 0))


def degree_sequence(adj):
    return sorted(len(nbrs) for nbrs in adj)


def second_smallest_degree(adj):
    ds = degree_sequence(adj)
    return ds[1] if len(ds) >= 2 else 0


def dist_even(adj, v, dists=None):
    if dists is None:
        row = bfs_distances(adj, v)
    else:
        row = dists[v]
    return sum(1 for d in row if d >= 0 and d % 2 == 0)


def has_hamiltonian_path(adj):
    """Exact Held-Karp bitmask DP for existence of a Hamiltonian path."""
    return find_hamiltonian_path(adj) is not None


def find_hamiltonian_path(adj):
    """Exact Held-Karp bitmask DP returning an explicit Hamiltonian path or None."""
    n = len(adj)
    if n == 0:
        return []
    if n == 1:
        return [0]
    full = (1 << n) - 1
    dp = [0] * (1 << n)
    for v in range(n):
        dp[1 << v] = 1 << v
    adj_mask = [0] * n
    for u in range(n):
        m = 0
        for w in adj[u]:
            m |= 1 << w
        adj_mask[u] = m
    for mask in range(1, 1 << n):
        ends = dp[mask]
        if not ends:
            continue
        rem = full ^ mask
        e = ends
        while e:
            lsb = e & -e
            u = lsb.bit_length() - 1
            e ^= lsb
            nxt = adj_mask[u] & rem
            while nxt:
                nbit = nxt & -nxt
                nxt ^= nbit
                dp[mask | nbit] |= nbit
    ends = dp[full]
    if not ends:
        return None
    cur = (ends & -ends).bit_length() - 1
    mask = full
    path = [cur]
    while mask != (1 << cur):
        prev_mask = mask ^ (1 << cur)
        prev_cands = dp[prev_mask] & adj_mask[cur]
        assert prev_cands != 0
        prev_v = (prev_cands & -prev_cands).bit_length() - 1
        path.append(prev_v)
        mask = prev_mask
        cur = prev_v
    path.reverse()
    assert len(path) == n and len(set(path)) == n
    assert all(path[i + 1] in adj[path[i]] for i in range(n - 1))
    return path


def graph_stats(name, n, edges):
    adj = build_adj(n, edges)
    conn = is_connected(adj)
    dists = all_pairs_dist(adj)
    ds = degree_sequence(adj)
    delta = ds[0] if ds else 0
    sigma = ds[1] if len(ds) >= 2 else 0
    de_vals = [dist_even(adj, v, dists) for v in range(n)]
    max_de = max(de_vals)
    diam = max(max(row) for row in dists) if conn else -1
    satisfies = conn and (max_de <= 1 + sigma)
    traceable = has_hamiltonian_path(adj)
    return {
        'name': name,
        'n': n,
        'm': sum(len(x) for x in adj) // 2,
        'connected': conn,
        'delta': delta,
        'sigma': sigma,
        'max_de': max_de,
        'budget': 1 + sigma,
        'diam': diam,
        'satisfies': satisfies,
        'traceable': traceable,
        'adj': adj,
        'dists': dists,
        'de_vals': de_vals,
    }


def count_antipodal_partners(adj):
    n = len(adj)
    all_v = set(range(n))
    balls = [adj[v] | {v} for v in range(n)]
    ok = 0
    for v in range(n):
        comp = all_v - balls[v]
        if any(balls[w] == comp for w in range(n)):
            ok += 1
    return ok


def complete_graph(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def path_graph(n):
    return [(i, i + 1) for i in range(n - 1)]


def cycle_graph(n):
    return [(i, (i + 1) % n) for i in range(n)]


def complete_bipartite(a, b):
    return [(i, a + j) for i in range(a) for j in range(b)]


def wheel_graph(rim):
    edges = [(0, i + 1) for i in range(rim)]
    edges += [(1 + i, 1 + (i + 1) % rim) for i in range(rim)]
    return edges


def petersen_graph():
    outer = [(i, (i + 1) % 5) for i in range(5)]
    spokes = [(i, 5 + i) for i in range(5)]
    inner = [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return outer + spokes + inner


def hypercube_q3():
    edges = []
    for u in range(8):
        for bit in range(3):
            v = u ^ (1 << bit)
            if u < v:
                edges.append((u, v))
    return edges


def crown_graph(k):
    edges = []
    for i in range(k):
        for j in range(k):
            if i != j:
                edges.append((i, k + j))
    return edges


def two_cliques_shared_vertex(k):
    edges = [(i, j) for i in range(k) for j in range(i + 1, k)]
    second = [k - 1] + list(range(k, 2 * k - 1))
    for idx_a in range(len(second)):
        for idx_b in range(idx_a + 1, len(second)):
            edges.append((second[idx_a], second[idx_b]))
    return edges


def circulant_graph(n, steps):
    edges = set()
    for i in range(n):
        for s in steps:
            j = (i + s) % n
            if i != j:
                edges.add((min(i, j), max(i, j)))
    return sorted(edges)


def diam4_two_connected_witness():
    """2-connected diam=4 graph on 12 vertices with sigma=4 and max dist_even=5."""
    edges = []
    for i in range(5):
        for j in range(i + 1, 5):
            edges.append((i, j))
    for i in range(7, 12):
        for j in range(i + 1, 12):
            edges.append((i, j))
    edges.append((5, 6))
    for m in (5, 6):
        for a in (2, 3, 4):
            edges.append((m, a))
        for b in (7, 8, 9):
            edges.append((m, b))
    return 12, edges


def section7_six_cycle_blowup():
    """16-vertex 6-cycle blow-up H_16 separating Theorem 7 from Theorem B,
    Chvatal-Erdos, and Bondy-Chvatal traceability closure.

    Bags 0..5 around C_6 have sizes (2, 3, 3, 3, 2, 3); consecutive bags
    are joined completely, even bags (0, 2, 4) are independent sets, and
    odd bags (1, 3, 5) are cliques.
    """
    sizes = (2, 3, 3, 3, 2, 3)
    bag_of = [b for b, sz in enumerate(sizes) for _ in range(sz)]
    n = len(bag_of)
    edges = []
    for u in range(n):
        for v in range(u + 1, n):
            bi, bj = bag_of[u], bag_of[v]
            if (bi - bj) % 6 in (1, 5) or (bi == bj and bi % 2 == 1):
                edges.append((u, v))
    return n, edges


def _connected_without(adj, removed):
    n = len(adj)
    start = next((v for v in range(n) if v not in removed), -1)
    if start == -1:
        return True
    seen = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in removed and w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == n - len(removed)


def vertex_connectivity_exact(adj):
    """Exact vertex connectivity kappa(G) by exhaustive cut enumeration."""
    n = len(adj)
    if n <= 1:
        return 0
    if not is_connected(adj):
        return 0
    for k in range(1, n):
        for cut in combinations(range(n), k):
            if not _connected_without(adj, set(cut)):
                return k
    return n - 1


def independence_number_exact(adj):
    """Exact independence number alpha(G) via bitmask branch-and-bound."""
    n = len(adj)
    full = (1 << n) - 1
    non_adj = [0] * n
    for u in range(n):
        m = full ^ (1 << u)
        for w in adj[u]:
            m ^= 1 << w
        non_adj[u] = m
    best = [0]

    def dfs(cands, cur):
        if cur + cands.bit_count() <= best[0]:
            return
        if cands == 0:
            best[0] = cur
            return
        lsb = cands & -cands
        v = lsb.bit_length() - 1
        rest = cands ^ lsb
        dfs(rest & non_adj[v], cur + 1)
        dfs(rest, cur)

    dfs(full, 0)
    return best[0]


def bondy_chvatal_traceability_closure(adj):
    """Compute the Bondy-Chvatal (n-1)-closure cl_{n-1}(G) outright.

    Returns (closed_adj, edges_added).
    """
    n = len(adj)
    closed = [set(nbrs) for nbrs in adj]
    added = 0
    changed = True
    while changed:
        changed = False
        for u in range(n):
            for v in range(u + 1, n):
                if v not in closed[u] and len(closed[u]) + len(closed[v]) >= n - 1:
                    closed[u].add(v)
                    closed[v].add(u)
                    added += 1
                    changed = True
    return closed, added


def verify_section7_witness(adj):
    """Exact-integer verification of all Section 7 separation properties on G."""
    n = len(adj)
    conn = is_connected(adj)
    dists = all_pairs_dist(adj) if conn else []
    ds = degree_sequence(adj)
    delta = ds[0] if ds else 0
    sigma = ds[1] if len(ds) >= 2 else 0
    de_vals = [dist_even(adj, v, dists) for v in range(n)] if conn else []
    diam = max(max(row) for row in dists) if conn else -1
    thm7_rhs = 2 * sigma + 1 + min(delta, (sigma + 1) // 2)
    kappa = vertex_connectivity_exact(adj)
    alpha = independence_number_exact(adj)
    closed, closure_added = bondy_chvatal_traceability_closure(adj)
    m = sum(len(nbrs) for nbrs in adj) // 2
    is_complete = m == n * (n - 1) // 2
    nonedge_sums = [
        len(adj[u]) + len(adj[v])
        for u in range(n) for v in range(u + 1, n)
        if v not in adj[u]
    ]
    dist3_sums = [
        len(adj[u]) + len(adj[v])
        for u in range(n) for v in range(u + 1, n)
        if conn and dists[u][v] >= 3
    ]
    max_nonedge_sum = max(nonedge_sums) if nonedge_sums else -1
    max_dist3_sum = max(dist3_sums) if dist3_sums else -1
    ej_thm_b_fails = (
        conn
        and diam > 2
        and n > 2 * sigma + 2
        and n != 2 * sigma + 3
        and kappa >= 2
    )
    ham_path = find_hamiltonian_path(adj) if conn else None
    checks = {
        'n_eq_16': n == 16,
        'delta_eq_sigma_eq_6': delta == 6 and sigma == 6,
        'all_de_eq_7': bool(de_vals) and all(d == 7 for d in de_vals) and 1 + sigma == 7,
        'thm7_equality': n == thm7_rhs,
        'diam_eq_3': diam == 3,
        'kappa_eq_4': kappa == 4,
        'alpha_eq_7': alpha == 7 and alpha > kappa + 1,
        'closure_trivial_and_incomplete': (
            closure_added == 0 and closed == adj and (not is_complete)
            and max_nonedge_sum < n - 1 and max_dist3_sum < n - 2
        ),
        'ej_thm_b_fails': ej_thm_b_fails,
        'traceable_path_found': ham_path is not None,
    }
    return {
        'n': n,
        'delta': delta,
        'sigma': sigma,
        'de_vals': de_vals,
        'thm7_rhs': thm7_rhs,
        'diam': diam,
        'kappa': kappa,
        'alpha': alpha,
        'closure_added': closure_added,
        'max_nonedge_sum': max_nonedge_sum,
        'max_dist3_sum': max_dist3_sum,
        'ham_path': ham_path,
        'checks': checks,
        'all_ok': all(checks.values()),
    }


def verify_small_connected_exhaustively(max_n):
    total_connected = 0
    total_wow189 = 0
    total_wow189_traceable = 0
    for n in range(2, max_n + 1):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m_max = len(pairs)
        for mask in range(1 << m_max):
            edges = [pairs[k] for k in range(m_max) if (mask >> k) & 1]
            adj = build_adj(n, edges)
            if not is_connected(adj):
                continue
            total_connected += 1
            dists = all_pairs_dist(adj)
            sigma = second_smallest_degree(adj)
            if max(dist_even(adj, v, dists) for v in range(n)) <= 1 + sigma:
                total_wow189 += 1
                if has_hamiltonian_path(adj):
                    total_wow189_traceable += 1
    return total_connected, total_wow189, total_wow189_traceable


def _vertex_invariants(adj):
    """Per-vertex isomorphism invariants: degree, neighbor degrees, and
    the multiset of BFS distances (unreachable counted as -1)."""
    deg = [len(x) for x in adj]
    out = []
    for v in range(len(adj)):
        row = bfs_distances(adj, v)
        out.append((deg[v], tuple(sorted(deg[w] for w in adj[v])),
                    tuple(sorted(row))))
    return out


def _isomorphic(adj_a, inv_a, adj_b, inv_b):
    """Backtracking isomorphism test restricted to invariant-matching
    vertex pairs; exact for the small orders used here."""
    n = len(adj_a)
    order = sorted(range(n), key=lambda v: -len(adj_a[v]))
    image = {}
    used = set()

    def extend(i):
        if i == n:
            return True
        v = order[i]
        for w in range(n):
            if w in used or inv_a[v] != inv_b[w]:
                continue
            if all((u in adj_a[v]) == (image[u] in adj_b[w]) for u in image):
                image[v] = w
                used.add(w)
                if extend(i + 1):
                    return True
                del image[v]
                used.discard(w)
        return False

    return extend(0)


def c4_free_classes(max_n):
    """All isomorphism classes of C_4-free graphs (every distinct pair has
    at most one common neighbor) on 1 <= n <= max_n vertices.

    C_4-freeness is hereditary, so each class on n vertices arises by
    adding one vertex to a class on n - 1 vertices; a new vertex with
    neighbor set S keeps the graph C_4-free iff no two members of S
    already share a common neighbor.  Classes are deduplicated by an
    exact isomorphism test within invariant buckets.
    """
    levels = {1: [[set()]]}
    for n in range(2, max_n + 1):
        buckets = {}
        reps = []
        for adj in levels[n - 1]:
            m = n - 1
            for mask in range(1 << m):
                nbrs = [u for u in range(m) if (mask >> u) & 1]
                if any(adj[a] & adj[b]
                       for i, a in enumerate(nbrs) for b in nbrs[i + 1:]):
                    continue
                new = [set(x) for x in adj] + [set(nbrs)]
                for u in nbrs:
                    new[u].add(m)
                inv = _vertex_invariants(new)
                key = tuple(sorted(inv))
                bucket = buckets.setdefault(key, [])
                if any(_isomorphic(new, inv, old, oinv)
                       for old, oinv in bucket):
                    continue
                bucket.append((new, inv))
                reps.append(new)
        levels[n] = reps
    return levels


def c4_free_wow189_census(max_n):
    """Connected C_4-free isomorphism classes on 2 <= n <= max_n that
    satisfy max_v dist_even(v) <= 1 + sigma; returns (orders, traceable)."""
    levels = c4_free_classes(max_n)
    orders = []
    traceable = []
    for n in range(2, max_n + 1):
        for adj in levels[n]:
            if not is_connected(adj):
                continue
            dists = all_pairs_dist(adj)
            sigma = second_smallest_degree(adj)
            if max(dist_even(adj, v, dists) for v in range(n)) <= 1 + sigma:
                orders.append(n)
                traceable.append(has_hamiltonian_path(adj))
    return orders, traceable, {n: len(levels[n]) for n in levels}


def two_connected(adj):
    """True iff the graph is connected and has no cut vertex."""
    n = len(adj)
    if not is_connected(adj):
        return False
    return all(
        is_connected([
            {w - (1 if w > v else 0) for w in adj[u] if w != v}
            for u in range(n) if u != v
        ])
        for v in range(n)
    )


def _n(d):
    return int(d <= 1)


def _e(d):
    return int(d % 2 == 0)


def _z(d):
    return int(d == 0)


def _profile_census(dim, admissible, lhs, rhs):
    """Return (admissible, violations, tight) over {0..5}^dim distance profiles.

    A profile is tight when lhs == rhs > 0.
    """
    count = bad = tight = 0
    for prof in product(range(6), repeat=dim):
        if not admissible(*prof):
            continue
        count += 1
        left, right = lhs(*prof), rhs(*prof)
        bad += left > right
        tight += left == right > 0
    return count, bad, tight


def pointwise_profile_censuses():
    """Census the pointwise inequalities of Theorems 20 and 23.

    Each admissibility predicate lists exactly the triangle and interval
    constraints quoted in the corresponding proof.
    """
    out = {}
    out['thm20_case1'] = _profile_census(
        4,
        lambda a, b, z, r: (
            5 <= a + b and (a != 5 or z == 3) and (b != 5 or z == 2)
            and abs(z - r) <= 1 and abs(r - b) <= 2
            and (a + b != 5 or z == abs(2 - a))
            and not (b == 1 and r == 3)),
        lambda a, b, z, r: _n(a) + _n(b),
        lambda a, b, z, r: _e(z) + _e(r))
    out['thm20_case1_open'] = _profile_census(
        4,
        lambda a, b, z, r: (
            5 <= a + b and (a != 5 or z == 3) and (b != 5 or z == 2)
            and abs(z - r) <= 1 and abs(r - b) <= 2
            and (a + b != 5 or z == abs(2 - a))),
        lambda a, b, z, r: _n(a) + _n(b),
        lambda a, b, z, r: _e(z) + _e(r))
    out['thm20_case2'] = _profile_census(
        6,
        lambda a, b, l, z, r, g: (
            5 <= a + b and abs(a - l) <= 1 and abs(l - z) <= 1
            and abs(z - r) <= 1 and abs(r - b) <= 2
            and (a + b != 5 or z == abs(2 - a))
            and (g > 1 or (2 <= r <= 4 and b <= 2))),
        lambda a, b, l, z, r, g: _n(a) + _n(r) + _n(g),
        lambda a, b, l, z, r, g: _e(l) + _e(z) + _e(b))
    out['thm23_witness'] = _profile_census(
        4,
        lambda a, b, d, f: (
            a <= b + 1 and 5 <= a + f and abs(b - d) <= 2
            and abs(d - f) <= 2),
        lambda a, b, d, f: _n(b) + _n(f) + _z(d),
        lambda a, b, d, f: _e(a) + _e(d) + int(
            d == 3 and ((a == 1 and b == 1) or (a == 5 and f == 1))))
    out['thm23_far'] = _profile_census(
        7,
        lambda a, b, c, d, e, f, g: (
            a <= b + 1 and (b <= 4 or a == 0) and b <= c + 1
            and c <= a + 2 and d <= c + 1 and abs(d - e) <= 1
            and abs(e - f) <= 1 and 5 <= a + f and 5 <= a + g
            and f <= g + 1 and 3 <= d + g),
        lambda a, b, c, d, e, f, g: (
            _n(b) + 2 * _n(c) + _n(d) + _n(f) + 3 * _n(g) + 3 * _z(a)
            + 2 * _z(b) + 2 * _z(d) + 2 * _z(e) + _z(f)),
        lambda a, b, c, d, e, f, g: (
            2 * _e(a) + 2 * _e(b) + 2 * _e(d) + 2 * _e(e) + _e(f)))
    out['thm23_near'] = _profile_census(
        6,
        lambda a, b, c, d, f, g: (
            a <= b + 1 and abs(b - c) <= 1 and abs(c - d) <= 1
            and 5 <= a + f and d <= f + 2
            and not (a == 5 and f == 1 and d == 3)
            and a <= g + 1 and b <= g + 1 and 3 <= d + g),
        lambda a, b, c, d, f, g: (
            _n(d) + 3 * _n(g) + 2 * int(a == 5 and f == 1) + _z(b)
            + 2 * _z(c) + _z(d) + 2 * _z(f)),
        lambda a, b, c, d, f, g: (
            _e(b) + _e(c) + _e(d) + 2 * int(a == 1) + 2 * int(a == 2)
            + 2 * _z(a)))
    return out


def main():
    res = Emitter()

    d4_n, d4_edges = diam4_two_connected_witness()
    h16_n, h16_edges = section7_six_cycle_blowup()
    benchmarks = [
        graph_stats('K2', 2, complete_graph(2)),
        graph_stats('P3', 3, path_graph(3)),
        graph_stats('C5', 5, cycle_graph(5)),
        graph_stats('C6', 6, cycle_graph(6)),
        graph_stats('W4', 5, wheel_graph(4)),
        graph_stats('K33', 6, complete_bipartite(3, 3)),
        graph_stats('Q3', 8, hypercube_q3()),
        graph_stats('Crown5', 10, crown_graph(5)),
        graph_stats('Petersen', 10, petersen_graph()),
        graph_stats('TwoK4Cut', 7, two_cliques_shared_vertex(4)),
        graph_stats('Diam4TwoConn', d4_n, d4_edges),
        graph_stats('C14_167', 14, circulant_graph(14, (1, 6, 7))),
        graph_stats('Blowup16', h16_n, h16_edges),
        graph_stats('Claw', 4, complete_bipartite(1, 3)),
        graph_stats('K25', 7, complete_bipartite(2, 5)),
    ]
    by_name = {g['name']: g for g in benchmarks}

    wow_bench = [g for g in benchmarks if g['satisfies']]
    non_wow_bench = [g for g in benchmarks if not g['satisfies']]
    res.emit('benchmark_count', len(benchmarks),
            note='Total concrete benchmark graphs evaluated from scratch')
    res.emit('benchmark_wow_count', len(wow_bench),
            note='Benchmark graphs satisfying max dist_even <= 1 + sigma')
    res.emit('benchmark_violate_count', len(non_wow_bench),
            note='Benchmark graphs violating max dist_even <= 1 + sigma')
    res.check('all_wow_benchmarks_traceable',
              all(g['traceable'] for g in wow_bench),
              detail=f'{len(wow_bench)}/{len(wow_bench)} satisfying benchmark graphs are traceable')

    # Every numeric cell of Table tab:bench is bound to one key here.
    fields = (('n', 'n', 'Order'), ('sigma', 'sigma', 'Second-smallest degree'),
              ('maxde', 'max_de', 'Max dist_even'),
              ('budget', 'budget', 'Budget 1 + sigma'),
              ('diam', 'diam', 'Diameter'))
    for g in benchmarks:
        for suffix, field, label in fields:
            res.emit(f"bench_{g['name'].lower()}_{suffix}", g[field],
                     note=f"Table tab:bench: {label} of {g['name']}")
    # Yes/No columns of tab:bench: (satisfies (1.3), traceable).
    expected_flags = {g['name']: (True, True) for g in benchmarks}
    expected_flags.update({'Claw': (False, False), 'K25': (False, False),
                           'Petersen': (False, True)})
    res.check('bench_yes_no_columns',
              all((g['satisfies'], g['traceable']) == expected_flags[g['name']]
                  for g in benchmarks),
              detail='Yes/No columns of tab:bench match computed flags')

    claw = by_name['Claw']
    k25 = by_name['K25']
    res.check('claw_violates_wow189',
              (not claw['satisfies']) and (not claw['traceable']),
              detail=f"K_{{1,3}}: max_de={claw['max_de']} > 1+sigma={claw['budget']}")
    res.check('k25_violates_wow189',
              (not k25['satisfies']) and (not k25['traceable']),
              detail=f"K_{{2,5}}: max_de={k25['max_de']} > 1+sigma={k25['budget']}")

    q3 = by_name['Q3']
    cr5 = by_name['Crown5']
    q3_partners = count_antipodal_partners(q3['adj'])
    cr5_partners = count_antipodal_partners(cr5['adj'])
    res.emit('q3_n', q3['n'], note='Order of hypercube Q_3')
    res.emit('q3_sigma', q3['sigma'], note='Second-smallest degree of Q_3')
    res.emit('q3_max_de', q3['max_de'], note='Max dist_even of Q_3')
    res.emit('q3_partners', q3_partners, note='Vertices of Q_3 with antipodal complementary ball')
    res.emit('crown5_n', cr5['n'], note='Order of crown graph K_{5,5}-M')
    res.emit('crown5_sigma', cr5['sigma'], note='Second-smallest degree of K_{5,5}-M')
    res.emit('crown5_max_de', cr5['max_de'], note='Max dist_even of K_{5,5}-M')
    res.emit('crown5_partners', cr5_partners, note='Vertices of K_{5,5}-M with antipodal complementary ball')
    res.check('q3_regular_boundary_antipodes',
              q3['satisfies'] and q3['n'] == 2 * q3['sigma'] + 2 and q3_partners == q3['n'],
              detail=f"Q_3: n={q3['n']}=2*{q3['sigma']}+2, partners={q3_partners}/{q3['n']}")
    res.check('crown5_regular_boundary_antipodes',
              cr5['satisfies'] and cr5['n'] == 2 * cr5['sigma'] + 2 and cr5_partners == cr5['n'],
              detail=f"Crown5: n={cr5['n']}=2*{cr5['sigma']}+2, partners={cr5_partners}/{cr5['n']}")

    pet = by_name['Petersen']
    res.emit('petersen_n', pet['n'], note='Order of Petersen graph')
    res.emit('petersen_sigma', pet['sigma'], note='Second-smallest degree of Petersen graph')
    res.emit('petersen_max_de', pet['max_de'], note='Max dist_even of Petersen graph')
    res.check('petersen_violates_wow189',
              (not pet['satisfies']) and pet['max_de'] == 7 and pet['budget'] == 4,
              detail=f"Petersen: max_de={pet['max_de']} > 1+sigma={pet['budget']}")

    d4 = by_name['Diam4TwoConn']
    d4_two_conn = all(
        is_connected([
            {w - (1 if w > v else 0) for w in d4['adj'][u] if w != v}
            for u in range(d4['n']) if u != v
        ])
        for v in range(d4['n'])
    )
    res.emit('diam4_witness_n', d4['n'], note='Order of 2-connected diam=4 WOW189 witness')
    res.emit('diam4_witness_sigma', d4['sigma'], note='Second-smallest degree of diam=4 witness')
    res.emit('diam4_witness_max_de', d4['max_de'], note='Max dist_even of diam=4 witness')
    res.emit('diam4_witness_diam', d4['diam'], note='Diameter of 2-connected witness')
    res.check('diam4_witness_valid',
              d4['satisfies'] and d4['diam'] == 4 and d4_two_conn and d4['traceable'],
              detail=f"Diam4TwoConn: n={d4['n']}, sigma={d4['sigma']}, max_de={d4['max_de']}, 2-conn={d4_two_conn}")

    c14 = by_name['C14_167']
    c14_thm7_rhs = 2 * c14['sigma'] + 1 + min(c14['delta'], (c14['sigma'] + 1) // 2)
    res.emit('c14_n', c14['n'], note='Order of strict Theorem 7 witness circulant C_14(1,6,7)')
    res.emit('c14_sigma', c14['sigma'], note='Degree (delta = sigma) of C_14(1,6,7)')
    res.emit('c14_max_de', c14['max_de'], note='Max dist_even of C_14(1,6,7)')
    res.emit('c14_diam', c14['diam'], note='Diameter of C_14(1,6,7)')
    res.check('c14_strict_thm7_witness',
              c14['satisfies'] and c14['traceable']
              and c14['delta'] == c14['sigma'] == 5
              and c14['n'] == 2 * c14['sigma'] + 4
              and c14['n'] <= c14_thm7_rhs,
              detail=f"C_14(1,6,7): n={c14['n']} > 2*sigma+3={2*c14['sigma']+3}, rhs={c14_thm7_rhs}, max_de={c14['max_de']}")
    # Outside every part of Easwar-Johari Theorem B: diameter >= 3,
    # 2-connected (no cut vertex), and n = 2*sigma + 4 > 2*sigma + 3.
    c14_two_conn = two_connected(c14['adj'])
    res.check('c14_diam_at_least_3', c14['diam'] >= 3,
              detail=f"C_14(1,6,7): diam={c14['diam']}")
    res.check('c14_two_connected', c14_two_conn,
              detail='C_14(1,6,7) has no cut vertex')
    # Exact independence number alpha(C_14(1,6,7)) = 3 (Theorem 6) and
    # vertex-deletion 13-path 0..12 with 2*deg = 10 > 5 = sigma (Theorems 13, 14, 24).
    c14_adj = c14['adj']
    c14_has_indep3 = any(
        all(v not in c14_adj[u] for i, u in enumerate(sub) for v in sub[i + 1:])
        for sub in combinations(range(14), 3)
    )
    c14_has_indep4 = any(
        all(v not in c14_adj[u] for i, u in enumerate(sub) for v in sub[i + 1:])
        for sub in combinations(range(14), 4)
    )
    c14_del_path_ok = all((i + 1) in c14_adj[i] for i in range(12))
    res.check('c14_extra_class_memberships',
              c14_has_indep3 and not c14_has_indep4 and c14_del_path_ok
              and 2 * c14['delta'] > c14['sigma'],
              detail='C_14(1,6,7): alpha=3 (Thm 6) and path 0..12 omitting 13 with 2*deg=10>5 (Thms 13, 14, 24)')

    # Section 7 16-vertex simultaneous separation witness H_16: exact assertions
    # (fail-closed non-zero exit on any violation) + must-fail negative controls.
    h16 = by_name['Blowup16']
    w16 = verify_section7_witness(h16['adj'])
    for check_name, passed in w16['checks'].items():
        assert passed, f'H_16 witness check failed: {check_name}'
    assert w16['all_ok']

    # Must-fail negative controls: (a) adding an internal edge inside Bag 0
    # breaks even-distance equality and independence number; (b) adding edges
    # to raise a nonedge degree sum to n-1 triggers a nontrivial closure step.
    mut_bag0 = [set(nbrs) for nbrs in h16['adj']]
    mut_bag0[0].add(1)
    mut_bag0[1].add(0)
    w16_mut_bag0 = verify_section7_witness(mut_bag0)
    assert (not w16_mut_bag0['all_ok']) and (not w16_mut_bag0['checks']['all_de_eq_7'])
    assert not w16_mut_bag0['checks']['alpha_eq_7']

    mut_closure = [set(nbrs) for nbrs in h16['adj']]
    for v_add in (5, 6, 7):
        mut_closure[0].add(v_add)
        mut_closure[v_add].add(0)
    _, mut_closure_added = bondy_chvatal_traceability_closure(mut_closure)
    w16_mut_closure = verify_section7_witness(mut_closure)
    assert mut_closure_added > 0 and (not w16_mut_closure['checks']['closure_trivial_and_incomplete'])

    res.emit('w16_n', w16['n'], note='Order of Section 7 6-cycle blow-up witness H_16')
    res.emit('w16_delta', w16['delta'], note='Minimum degree delta of H_16')
    res.emit('w16_sigma', w16['sigma'], note='Second-smallest degree sigma of H_16')
    res.emit('w16_de', w16['de_vals'][0], note='Common even-distance count de(v) across all 16 vertices of H_16')
    res.emit('w16_thm7_rhs', w16['thm7_rhs'], note='Theorem 7 order bound 2*sigma + 1 + min(delta, ceil(sigma/2)) on H_16')
    res.emit('w16_diam', w16['diam'], note='Diameter of H_16')
    res.emit('w16_kappa', w16['kappa'], note='Exact vertex connectivity kappa of H_16')
    res.emit('w16_alpha', w16['alpha'], note='Exact independence number alpha of H_16')
    res.emit('w16_max_nonedge_sum', w16['max_nonedge_sum'], note='Maximum nonedge degree sum of H_16 (< n - 1 = 15)')
    res.emit('w16_max_dist3_sum', w16['max_dist3_sum'], note='Maximum distance>=3 degree sum of H_16 (< n - 2 = 14)')
    res.emit('w16_closure_added', w16['closure_added'], note='Edges added by Bondy-Chvatal (n-1)-closure on H_16')
    res.check('h16_section7_simultaneous_separation',
              w16['all_ok'],
              detail=(f"H_16: n={w16['n']}=thm7_rhs={w16['thm7_rhs']}, delta=sigma={w16['sigma']}, "
                      f"de=7 all v, diam={w16['diam']}, kappa={w16['kappa']}, alpha={w16['alpha']}, "
                      f"cl_{{n-1}}=G (added={w16['closure_added']}, max_nonedge={w16['max_nonedge_sum']}), "
                      f"EJ Thm B fails, explicit 16-path verified"))
    res.check('h16_negative_controls_rejected',
              (not w16_mut_bag0['all_ok']) and (not w16_mut_closure['all_ok']) and mut_closure_added > 0,
              detail=f'Bag-0 edge mutant rejected; degree-sum mutant triggered {mut_closure_added} closure edges')

    c4_max_n = 9
    res.emit('c4_free_census_max_n', c4_max_n,
             note='input_param:max_order_for_c4_free_census (Theorem 4 forces n <= 9)')
    c4_orders, c4_trace, _ = c4_free_wow189_census(c4_max_n)
    res.emit('c4_free_class_count', len(c4_orders),
             note='Connected C_4-free isomorphism classes on 2 <= n <= 9 satisfying (1.3)')
    res.emit('c4_free_max_n', max(c4_orders),
             note='Largest order among C_4-free classes satisfying (1.3)')
    res.check('c4_free_census_traceable',
              len(c4_orders) == 11 and max(c4_orders) == 7 and all(c4_trace),
              detail=f'{len(c4_orders)} classes, max n={max(c4_orders)}, all traceable')

    c5 = by_name['C5']
    c6 = by_name['C6']
    res.emit('c5_max_de', c5['max_de'], note='Max dist_even of C_5')
    res.emit('c6_max_de', c6['max_de'], note='Max dist_even of C_6')
    res.check('c5_satisfies_wow189', c5['satisfies'] and c5['traceable'],
              detail=f"C_5: sigma={c5['sigma']}, max_de={c5['max_de']}")
    res.check('c6_satisfies_wow189', c6['satisfies'] and c6['traceable'],
              detail=f"C_6: sigma={c6['sigma']}, max_de={c6['max_de']}")

    max_ex_n = 5
    res.emit('exhaustive_max_n', max_ex_n, note='input_param:max_order_for_exhaustive_labeled_census')
    tot_conn, tot_wow, tot_tr = verify_small_connected_exhaustively(max_ex_n)
    res.emit('exhaustive_connected_count', tot_conn,
            note='Total connected labeled graphs on 2 <= n <= 5')
    res.emit('exhaustive_wow_count', tot_wow,
            note='Connected labeled graphs on 2 <= n <= 5 satisfying WOW189')
    res.emit('exhaustive_wow_traceable', tot_tr,
            note='Traceable graphs among WOW189-satisfying connected labeled graphs on 2 <= n <= 5')
    res.check('exhaustive_n5_all_traceable', tot_wow == tot_tr and tot_wow > 0,
              detail=f'{tot_tr}/{tot_wow} WOW189-satisfying connected labeled graphs (n<=5) are traceable')

    sigma_max = 12
    res.emit('threshold_max_sigma', sigma_max, note='input_param:max_sigma_in_order_threshold_comparison')
    sigma_rows = []
    for s in range(1, sigma_max + 1):
        ej = 2 * s + 3
        t7 = 2 * s + 1 + (s + 1) // 2
        sigma_rows.append({'sigma': s, 'ej_bound': ej, 'thm7_bound': t7, 'gain': t7 - ej})
    first_strict = next(r['sigma'] for r in sigma_rows if r['gain'] > 0)
    res.emit('thm7_first_strict_sigma', first_strict,
            note='Smallest sigma where Thm 7 strictly exceeds Easwar-Johari 2*sigma+3 (for delta >= 3)')
    res.emit('thm7_at_sigma5', sigma_rows[4]['thm7_bound'],
            note='Thm 7 order bound at sigma=5, delta>=3')
    res.emit('ej_at_sigma5', sigma_rows[4]['ej_bound'],
            note='Easwar-Johari combined bound 2*sigma+3 at sigma=5')
    res.emit('thm7_at_sigma12', sigma_rows[11]['thm7_bound'],
            note='Thm 7 order bound at sigma=12, delta>=6')
    res.emit('ej_at_sigma12', sigma_rows[11]['ej_bound'],
            note='Easwar-Johari combined bound 2*sigma+3 at sigma=12')
    res.emit('thm7_gain_at_sigma12', sigma_rows[11]['gain'],
            note='Strict order gain of Thm 7 over Easwar-Johari at sigma=12')
    res.check('thm7_strictly_extends_from_sigma5',
              first_strict == 5 and all(r['gain'] > 0 for r in sigma_rows if r['sigma'] >= 5),
              detail=f'First strict sigma={first_strict}; gain at sigma=12 is +{sigma_rows[11]["gain"]}')

    for k in (3, 4, 5, 6):
        res.emit(f'crit_plen_k{k}', k * k + k - 2,
                note=f'Theorem 18 quadratic path-length lower bound k^2+k-2 at k={k} (sigma={2*k-2})')
    res.check('crit_plen_monotonic',
              all((k + 1) ** 2 + (k + 1) - 2 > k ** 2 + k - 2 for k in (3, 4, 5)),
              detail='k=3..6 bounds: 10, 18, 28, 40')

    censuses = pointwise_profile_censuses()
    for key, (count, bad, tight) in censuses.items():
        if key == 'thm20_case1_open':
            continue
        res.emit(f'prof_{key}_count', count,
                note=f'Admissible distance profiles for {key}')
        res.emit(f'prof_{key}_tight', tight,
                note=f'Admissible profiles with lhs == rhs > 0 for {key}')
    res.check('pointwise_profiles_hold',
              all(bad == 0 for k, (_, bad, _) in censuses.items()
                  if k != 'thm20_case1_open'),
              detail='No admissible profile violates a Thm 20/23 inequality')
    res.check('thm20_case1_single_exception',
              censuses['thm20_case1_open'][1] == 1,
              detail='Without the Case 1 exclusion exactly one profile fails')

    res.save()


if __name__ == '__main__':
    main()
