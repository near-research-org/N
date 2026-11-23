import argparse
import json
from collections import Counter, deque


OBSERVED_TOTALS = {n: (1 << n) - 2 for n in range(2, 17)}


class Flow:
    def __init__(self, size):
        self.edges = [[] for _ in range(size)]

    def add(self, source, target, capacity):
        forward = [target, capacity, len(self.edges[target]), capacity]
        backward = [source, 0, len(self.edges[source]), 0]
        self.edges[source].append(forward)
        self.edges[target].append(backward)

    def maximum(self, source, target):
        total = 0
        while True:
            distance = [-1] * len(self.edges)
            distance[source] = 0
            queue = deque([source])
            while queue:
                vertex = queue.popleft()
                for neighbor, capacity, _, _ in self.edges[vertex]:
                    if capacity and distance[neighbor] < 0:
                        distance[neighbor] = distance[vertex] + 1
                        queue.append(neighbor)
            if distance[target] < 0:
                return total
            cursor = [0] * len(self.edges)

            def send(vertex, amount):
                if vertex == target:
                    return amount
                while cursor[vertex] < len(self.edges[vertex]):
                    edge = self.edges[vertex][cursor[vertex]]
                    neighbor, capacity, reverse, _ = edge
                    if capacity and distance[neighbor] == distance[vertex] + 1:
                        sent = send(neighbor, min(amount, capacity))
                        if sent:
                            edge[1] -= sent
                            self.edges[neighbor][reverse][1] += sent
                            return sent
                    cursor[vertex] += 1
                return 0

            while sent := send(source, sum(e[1] for e in self.edges[source])):
                total += sent


def requirements(n):
    limit = (1 << n) - 2
    masks = [0] * (limit + 1)
    prime = [True] * (limit // 2 + 1)
    for p in range(2, len(prime)):
        if not prime[p]:
            continue
        for multiple in range(p * p, len(prime), p):
            prime[multiple] = False
        bit = 0 if p == 2 else p.bit_length() - 1
        for multiple in range(p, limit + 1, p):
            masks[multiple] |= 1 << bit
    return masks[1:]


def solve(n, extract=False):
    required = requirements(n)
    limit = len(required)
    source, target = limit + 2, limit + 3
    network = Flow(target + 1)
    counts = Counter(required)
    for mask, count in sorted(counts.items()):
        network.add(source, mask, count)
    for mask in range(limit + 2):
        if 1 <= mask <= limit:
            network.add(mask, target, 1)
        for bit in range(n):
            if not mask & (1 << bit):
                network.add(mask, mask | (1 << bit), limit)
    total = network.maximum(source, target)
    result = {
        "n": n,
        "labels": limit,
        "required_supports": len(counts),
        "flow": total,
        "status": "matching_exists" if total == limit else "packing_failed",
    }
    if extract and total == limit:
        used = [
            {neighbor: original - residual
             for neighbor, residual, _, original in edges
             if original and original > residual}
            for edges in network.edges
        ]
        assignment = []
        for required_mask in required:
            mask = required_mask
            used[source][mask] -= 1
            while not used[mask].get(target, 0):
                following = next(v for v, count in used[mask].items() if count)
                used[mask][following] -= 1
                mask = following
            used[mask][target] -= 1
            assignment.append(mask)
        assert sorted(assignment) == list(range(1, limit + 1))
        assert all(r & m == r for r, m in zip(required, assignment))
        result["assignment_by_label"] = assignment
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("--through", action="store_true")
    parser.add_argument("--assignment", action="store_true")
    args = parser.parse_args()
    if args.n < 2:
        parser.error("n must be at least 2")
    for n in range(2, args.n + 1) if args.through else [args.n]:
        print(json.dumps(solve(n, args.assignment)), flush=True)
