"""Turn a checked propagation trace into ordinary Lean proof terms.

The generated files are disposable. The kernel checks each inference directly
against the game rules, even if this generator or the JSON file is wrong.
"""

from functools import cache
from pathlib import Path

from verify import CUTOFF, moves, read, rows, verify_tail


def needed(trace, clauses):
    """Remove propagation steps that contribute nothing to the conflict."""
    active = {0}
    result = []
    for lit, rule in reversed(trace):
        if lit in active:
            active.remove(lit)
            active.update(-x for x in clauses[rule] if x != lit)
            result.append((lit, rule))
    return result[::-1]


def dependencies(proofs, clauses, base):
    active = {len(clauses)-1}
    for j in reversed(range(len(proofs))):
        if j+base in active:
            active.update(i for _, i in proofs[j])
    return active


def row(a):
    return "[" + ",".join(map(str, a)) + "]"


def move(m):
    return f"{m[0]} {m[1]}"


def case_name(entry):
    a, b = entry["seats"]
    return f"Case{entry['k']}{a}{b}"


def head(k, a, b, start):
    return (f"(n : Nat) (hn : {start} ≤ n) :\n"
            f"    ¬ (game {k}).Team (owns {a-1} {b-1}) (start n) 0")



def finite_strategy(k, a, b, start, small):
    """Find a short forced win. Lean checks every move and every opponent reply."""
    pair = {a-1, b-1}
    ours = pair if small else set(range(5))-pair
    name = f"Lower{k}" if small else f"Play{k}{a}{b}_{start}"
    side = f"(owns {a-1} {b-1})" if small else f"(fun u => ¬owns {a-1} {b-1} u)"

    @cache
    def select(x, seat):
        best, actions = 0, []
        for m, y in moves(x, k):
            cost, _ = select(y, (seat+1) % 5)
            if seat in ours:
                if cost and (not best or cost < best):
                    best, actions = cost, [(m, y)]
            else:
                if not cost:
                    return 0, ()
                best += cost
                actions.append((m, y))
        if not best:
            won = (seat-1) % 5 in ours and not any(moves(x, k))
            return int(won), ()
        return best+1, tuple(actions)

    lines = [f"theorem {name} : (game {k}).Team {side} (start {start}) 0 := by"]
    add = lines.append
    known = {}

    def prove(x, t):
        if (x, t) in known:
            return known[x, t]
        cost, actions = select(x, t % 5)
        if not cost:
            raise ValueError(f"No strategy for {name}")
        children = [prove(y, t+1) for _, y in actions]
        var = f"w{len(known)}"
        known[x, t] = var
        add(f"  have {var} : Holds {k} {side} {t} {row(x)} :=")
        if not actions:
            add("    finish (by decide) (by decide) (by decide)")
        elif t % 5 in ours:
            (m, y), = actions
            add(f"    Five.take ({move(m)}) {row(y)} (by decide) (by decide) {children[0]}")
        else:
            ms = "["+", ".join(move(m) for m, _ in actions)+"]"
            add(f"    Five.wait {ms} (by decide) (by decide) (by decide) (by decide)")
            for (m, y), child in zip(actions, children):
                add(f"      (.cons ({move(m)}) {row(y)} (by decide) {child}")
            add("       .nil" + ")"*len(actions))
        return var

    root = prove((start,), 0)
    add(f"  exact toStart {root}")
    select.cache_clear()
    return lines


def threshold_proof(k, a, b, name, start):
    # The Fibonacci pair in seats 3 and 5 loses for every playable start.
    n0 = 2 if (k, a, b) == (1, 3, 5) else CUTOFF[k]
    lines = []
    if (a, b) == (3, 4):
        lines += finite_strategy(k, a, b, CUTOFF[k]-1, True)
        lines += [f"#print axioms Lower{k}", ""]
    for n in range(n0, start):
        lines += finite_strategy(k, a, b, n, False)
        lines.append("")
    lines.append(f"theorem {name} {head(k, a, b, n0)} := by")
    if n0 == start:
        lines.append(f"  exact Tail{name} n hn")
    else:
        lines.append(f"  by_cases h : {start} ≤ n")
        lines.append(f"  · exact Tail{name} n h")
        values = " ∨ ".join(f"n = {n}" for n in range(n0, start))
        lines.append(f"  have e : {values} := by omega")
        lines.append("  rcases e with " + " | ".join(["rfl"]*(start-n0)))
        for n in range(n0, start):
            lines.append(f"  · exact fun f => exclusive f Play{k}{a}{b}_{n}")
    return lines


def source(entry):
    k = entry["k"]
    a, b = entry["seats"]
    name = case_name(entry)
    start = entry["start"]
    nodes = rows(entry)
    clauses, rules, raw = verify_tail(entry)
    proofs = [needed(trace, clauses) for trace in raw]
    base = len(rules)
    active = dependencies(proofs, clauses, base)
    used = {abs(x) for r in active for x in clauses[r]}
    board = {v: row(nodes[v-1][1]) for v in used}

    lines = ["import Finite", "", "namespace Five", "open Longest Longest.Rules Longest.Move",
             "", "set_option maxHeartbeats 8000000", "set_option maxRecDepth 16000",
             "set_option linter.unusedVariables false", "",
             f"theorem Tail{name} {head(k, a, b, start)} := by", "  intro w"]
    add = lines.append
    for v in sorted(used):
        t = nodes[v-1][0]
        add(f"  let p{v} := Win {k} {a-1} {b-1} (n-{start}) {t} {board[v]}")
    for ix, rule in enumerate(rules):
        if ix not in active:
            continue
        c = clauses[ix]
        if rule[0] == "root":
            add("  have r0 : ¬p1 → False := fun g => g (root hn w)")
            continue
        sig = " → ".join(("¬" if lit > 0 else "")+f"p{abs(lit)}" for lit in c)
        params = " ".join(f"h{i}" for i in range(len(c)))
        add(f"  have r{ix} : {sig} → False := fun {params} =>")
        if rule[0] == "clash":
            add("    clash h0 h1 (by unfold Apart owns; intro u; omega)")
        elif rule[0] == "force":
            add(f"    h1 (force ({move(rule[1])}) {board[c[1]]} h0 (by decide) (by decide))")
        elif rule[0] == "block":
            moves = "["+", ".join(map(move, rule[1:]))+"]"
            add(f"    block {moves} h0 (by decide) (by decide) (by decide) (by decide)")
            for j, m in enumerate(rule[1:], 1):
                add(f"      (.cons ({move(m)}) {board[c[j]]} (by decide) h{j}")
            add("       .nil" + ")"*(len(c)-1))
        else:
            raise ValueError("Unknown rule")

    for j, trace in enumerate(proofs, base):
        if j not in active:
            continue
        clause = clauses[j]
        env = {-x: f"g{i}" for i, x in enumerate(clause)}
        if clause:
            sig = " → ".join(("¬" if x > 0 else "")+f"p{abs(x)}" for x in clause)
            add(f"  have r{j} : {sig} → False := by")
            add("    intro " + " ".join(env.values()))
            pad = "    "
        else:
            pad = "  "
        for u, (lit, rule) in enumerate(trace):
            args = " ".join("z" if x == lit else env[-x] for x in clauses[rule])
            expr = f"r{rule} {args}"
            if lit == 0:
                add(f"{pad}exact {expr}")
            elif lit < 0:
                add(f"{pad}have h{u} : ¬p{-lit} := fun z => {expr}")
            else:
                add(f"{pad}have h{u} : p{lit} := Classical.byContradiction fun z => {expr}")
            env[lit] = f"h{u}"
    add("")
    lines.extend(threshold_proof(k, a, b, name, start))
    add(f"#print axioms {name}")
    add("end Five")
    return "\n".join(lines)+"\n"


def generate(folder):
    names = []
    for entry in read():
        name = case_name(entry)
        (folder / (name+".lean")).write_text(source(entry), encoding="utf-8")
        names.append(name)
    return names


if __name__ == "__main__":
    generate(Path.cwd())
