#!/usr/bin/env python3
"""score.py SESSION: a qualified session's scores (plan §9.1), from SESSION/session.json into SESSION/score.json and
score.md. Per unit (a suite project from cold, from warm, and the Mathlib user path) and arm: its successful builds' raw
walls in run order, and its fast estimate, the mean of its two smallest walls, converged when the slower of the two is
within 5% of the faster. The unit's readings, reference arm (the first, A) over the other (B): the paired walls of each
round and their ratios in run order, the median of those ratios, and the ratio of the arms' fast estimates. A unit is
conclusive when both arms converged; an arm's user instructions spreading over 1% across its builds is flagged for
investigation. The suite's headlines are the geometric means over the five projects, from cold and from warm, of each
reading, conclusive only when every project is. No calibration and no cached baseline enters a score."""
import json, math, statistics, sys
from pathlib import Path

PROJECTS = ['aeneas', 'comppoly', 'compstark', 'strata', 'veil']


def instructions(b):
    c = (b.get('window') or {}).get('counters', {}).get('instructions:u', {})
    return c.get('count')


def arm_reading(builds):
    walls = [b['window']['wallSeconds'] for b in builds]
    fast = sorted(walls)[:2]
    ins = [i for i in map(instructions, builds) if i]
    spread = (max(ins) / min(ins) - 1) if len(ins) > 1 else 0.0
    return {'walls': walls, 'rounds': [b['round'] for b in builds],
            'fast': statistics.mean(fast) if len(fast) == 2 else None,
            'converged': len(fast) == 2 and fast[1] / fast[0] - 1 <= 0.05,
            'instructionSpread': spread, 'investigate': spread > 0.01}


def score(state):
    a, b = state['arms']
    units = []
    for unit, cache in [(p, c) for p in PROJECTS for c in ('cold', 'warm')] + [('mathlib', 'cold')]:
        builds = [x for x in state['builds'] if x['unit'] == unit and x['cache'] == cache]
        ok = [x for x in builds if x.get('ok') and x.get('window')]
        arms = {arm: arm_reading([x for x in ok if x['arm'] == arm]) for arm in (a, b)}
        pairs = []
        for r in sorted({x['round'] for x in ok}):
            w = {x['arm']: x['window']['wallSeconds'] for x in ok if x['round'] == r}
            if a in w and b in w:
                pairs.append({'round': r, 'a': w[a], 'b': w[b], 'ratio': w[a] / w[b]})
        fa, fb = arms[a]['fast'], arms[b]['fast']
        units.append({'unit': unit, 'cache': cache, 'arms': arms, 'pairs': pairs,
                      'failed': len(builds) - len(ok),
                      'median': statistics.median(p['ratio'] for p in pairs) if pairs else None,
                      'fast': fa / fb if fa and fb else None,
                      'converged': arms[a]['converged'] and arms[b]['converged']})
    def geomean(cache, key):
        xs = [u[key] for u in units if u['cache'] == cache and u['unit'] in PROJECTS]
        return math.exp(statistics.mean(map(math.log, xs))) if len(xs) == len(PROJECTS) and all(xs) else None
    suite = {c: {'fast': geomean(c, 'fast'), 'median': geomean(c, 'median'),
                 'conclusive': all(u['converged'] for u in units if u['cache'] == c and u['unit'] in PROJECTS)}
             for c in ('cold', 'warm')}
    return {'arms': [a, b], 'rounds': max((x['round'] for x in state['builds']), default=0), 'units': units, 'suite': suite}


def markdown(s):
    a, b = s['arms']
    f = lambda x: f'{x:.2f}' if x else '–'
    lines = [f'# Qualified session: {a} ÷ {b}, {s["rounds"]} rounds', '',
             f'Suite from cold: fast {f(s["suite"]["cold"]["fast"])}x, median {f(s["suite"]["cold"]["median"])}x'
             f'{"" if s["suite"]["cold"]["conclusive"] else " (inconclusive)"}; from warm: fast {f(s["suite"]["warm"]["fast"])}x,'
             f' median {f(s["suite"]["warm"]["median"])}x{"" if s["suite"]["warm"]["conclusive"] else " (inconclusive)"}.', '',
             '| unit | cache | fast | median | paired walls (s, run order) | converged | flags |', '| --- | --- | ---: | ---: | --- | --- | --- |']
    for u in s['units']:
        walls = ', '.join(f'{p["a"]:.0f}/{p["b"]:.0f}' for p in u['pairs'])
        flags = [f'{arm} instructions spread {r["instructionSpread"]:.1%}' for arm, r in u['arms'].items() if r['investigate']]
        if u['failed']:
            flags.append(f'{u["failed"]} failed builds')
        lines.append(f'| {u["unit"]} | {u["cache"]} | {f(u["fast"])} | {f(u["median"])} | {walls} | {"yes" if u["converged"] else "no"} | {"; ".join(flags)} |')
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    d = Path(sys.argv[1])
    s = score(json.loads((d / 'session.json').read_text()))
    (d / 'score.json').write_text(json.dumps(s, indent=1) + '\n')
    (d / 'score.md').write_text(markdown(s))
    print(markdown(s))
