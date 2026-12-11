#!/usr/bin/env python3
"""score.py SESSION: a qualified session's scores (plan §9.1), from SESSION/session.json into SESSION/score.json and
score.md, from raw wall seconds only. Per unit (a suite project from cold, from warm, and the Mathlib user path): the
ordered pairs of each round, reference arm (the first, A: stock, or main for a milestone) and comparison arm (B), their
ratios A ÷ B in run order, the median ratio and the observed min–max. The suite: in each round, the geometric mean of
the five projects' ratios, from cold and from warm separately, then the median and min–max of those over the rounds; a
round missing a project's pair leaves the suite incomplete. A claim's threshold (5× for the headline, 1× for a
milestone: the candidate faster than main) is met when all four ratios meet it, below when all four are under it, and
inconclusive otherwise. Failed attempts are counted and kept; an arm whose user instructions spread by more than 1% over
its builds is flagged for investigation. Counters explain work and scheduling; no calibration enters a score."""
import json, math, statistics, sys
from pathlib import Path

PROJECTS = ['aeneas', 'comppoly', 'compstark', 'strata', 'veil']
# The protocol's rounds: two balanced blocks, AB BA AB BA.
ROUNDS = 4


def instructions(b):
    return (b.get('window') or {}).get('counters', {}).get('instructions:u', {}).get('count')


def verdict(ratios, threshold, rounds):
    if len(ratios) < rounds:
        return 'incomplete'
    if all(r >= threshold for r in ratios):
        return 'met'
    if all(r < threshold for r in ratios):
        return 'below'
    return 'inconclusive'


def summary(ratios):
    return {'median': statistics.median(ratios), 'min': min(ratios), 'max': max(ratios)} if ratios else None


def score(state):
    a, b = state['arms']
    threshold, rounds = (5.0 if a == 'stock' else 1.0), ROUNDS
    units = []
    for unit, cache in [(p, c) for p in PROJECTS for c in ('cold', 'warm')] + [('mathlib', 'cold')]:
        builds = [x for x in state['builds'] if x['unit'] == unit and x['cache'] == cache]
        ok = [x for x in builds if x.get('ok') and x.get('window')]
        pairs = []
        for r in sorted({x['round'] for x in ok if x['round'] <= rounds}):
            w = {x['arm']: x['window']['wallSeconds'] for x in ok if x['round'] == r}
            if a in w and b in w:
                pairs.append({'round': r, 'a': w[a], 'b': w[b], 'ratio': w[a] / w[b]})
        spread = {}
        for arm in (a, b):
            ins = [i for i in (instructions(x) for x in ok if x['arm'] == arm) if i]
            spread[arm] = max(ins) / min(ins) - 1 if len(ins) > 1 else 0.0
        ratios = [p['ratio'] for p in pairs]
        units.append({'unit': unit, 'cache': cache, 'pairs': pairs, 'failed': len(builds) - len(ok), **(summary(ratios) or {}),
                      'verdict': verdict(ratios, threshold, rounds), 'instructionSpread': spread,
                      'investigate': [arm for arm, s in spread.items() if s > 0.01]})
    suite = {}
    for cache in ('cold', 'warm'):
        per_round = []
        for r in range(1, rounds + 1):
            xs = [next((p['ratio'] for p in u['pairs'] if p['round'] == r), None)
                  for u in units if u['cache'] == cache and u['unit'] in PROJECTS]
            if all(xs):
                per_round.append({'round': r, 'geomean': math.exp(statistics.mean(map(math.log, xs)))})
        geomeans = [x['geomean'] for x in per_round]
        suite[cache] = {'rounds': per_round, **(summary(geomeans) or {}), 'complete': len(per_round) == rounds,
                        'verdict': verdict(geomeans, threshold, rounds)}
    return {'arms': [a, b], 'threshold': threshold, 'rounds': rounds, 'units': units, 'suite': suite}


def markdown(s):
    a, b = s['arms']
    f = lambda x: f'{x:.2f}' if x else '–'
    rng = lambda x: f'{f(x["median"])} ({f(x["min"])}–{f(x["max"])})' if x.get('median') else '–'
    lines = [f'# Qualified session: {a} ÷ {b}, {s["rounds"]} rounds, threshold {s["threshold"]:g}×', '']
    for cache in ('cold', 'warm'):
        x = s['suite'][cache]
        per = ', '.join(f'{r["geomean"]:.2f}' for r in x['rounds'])
        lines.append(f'Suite from {cache}: median {rng(x)}, per round {per or "–"}: {x["verdict"]}'
                     f'{"" if x["complete"] else " (incomplete: a round lacks a project)"}.')
    lines += ['', '| unit | cache | median (min–max) | pairs, A/B seconds in run order | verdict | flags |',
              '| --- | --- | --- | --- | --- | --- |']
    for u in s['units']:
        pairs = ', '.join(f'{p["a"]:.0f}/{p["b"]:.0f}' for p in u['pairs'])
        flags = [f'{arm} instructions spread {u["instructionSpread"][arm]:.1%}' for arm in u['investigate']]
        if u['failed']:
            flags.append(f'{u["failed"]} failed builds')
        lines.append(f'| {u["unit"]} | {u["cache"]} | {rng(u)} | {pairs} | {u["verdict"]} | {"; ".join(flags)} |')
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    d = Path(sys.argv[1])
    s = score(json.loads((d / 'session.json').read_text()))
    (d / 'score.json').write_text(json.dumps(s, indent=1) + '\n')
    (d / 'score.md').write_text(markdown(s))
    print(markdown(s))
