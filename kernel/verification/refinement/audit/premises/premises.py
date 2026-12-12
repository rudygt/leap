"""The premise table: every zero-argument `Prop` that a statement under `layered/` or
`src/LeapRefinement/` takes as a hypothesis, with the theorem that discharges it and that theorem's status.

    premises.py props ROOT > props.tsv
        One row per premise: name, defining file, number of hypotheses taking it, discharging theorem.
    premises.py probe ROOT FAILED props.tsv > Probe.lean
        A module that imports every building module holding a discharging theorem and prints its axioms.
        FAILED lists the modules a full-tree build failed on, one per line.
    premises.py table ROOT FAILED props.tsv AXIOMS trusted-axioms.txt library-laws.txt
        The markdown table, with each status read from AXIOMS (the output of building Probe.lean). The premises in
        library-laws.txt are std library laws of the trusted base (premises §0 of
        `ideas/kernel-soundness/stateful-layer-premises.md`), which no theorem discharges.

ROOT is `kernel/verification/refinement`. The trusted base is the extraction's external axioms
(`generated/Kernel/*External.lean`), the std stand-ins (`models/KernelModel/`), and the axioms listed in
`trusted-axioms.txt`.
"""
import glob
import os
import re
import sys

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def lean_files(root, dirs):
    mods = {}
    for d in dirs:
        for p in glob.glob(os.path.join(root, d) + '/**/*.lean', recursive=True):
            mods[os.path.relpath(p, os.path.join(root, d))[:-5].replace('/', '.')] = p
    return mods


def props(root):
    files = [p for p in lean_files(root, ['layered', 'src']).values()
             if '/layered/Layered/' in p or '/src/LeapRefinement/' in p]
    texts = {f: open(f).read() for f in files}
    defs = {}
    for f, s in texts.items():
        for m in re.finditer(r"(?m)^(?:noncomputable )?(?:def|abbrev) ([A-Za-z0-9_.']+) : Prop :=", s):
            defs[m.group(1)] = f
    for name, f in sorted(defs.items()):
        short = name.split('.')[-1]
        uses = sum(len(re.findall(r"\(\s*\w+\s*:\s*" + re.escape(short) + r"\s*\)", s)) for s in texts.values())
        if uses == 0:
            continue
        thm = None
        for s in texts.values():
            m = re.search(r"(?m)^theorem ([A-Za-z0-9_.']+)[^\n]*?: " + re.escape(short) + r"\s*:=", s)
            if m:
                thm = m.group(1)
                break
        print('\t'.join([name, os.path.relpath(f, root), str(uses), thm or '']))


class Tree:
    def __init__(self, root, failed_path):
        self.mod = lean_files(root, ['layered', 'src', 'theory', 'models', 'generated'])
        self.imps = {m: re.findall(r'^(?:public )?import\s+(\S+)', open(p).read(), re.M) for m, p in self.mod.items()}
        self.failed = {l.strip() for l in open(failed_path) if l.strip()}
        self.memo = {}

    def broken(self, m):
        if m not in self.memo:
            self.memo[m] = False
            self.memo[m] = m in self.failed or any(self.broken(i) for i in self.imps.get(m, []) if i in self.mod)
        return self.memo[m]

    def locate(self, thm):
        for m, p in self.mod.items():
            s = open(p).read()
            mm = re.search(r"(?m)^theorem " + re.escape(thm) + r"\b", s)
            if mm:
                ns = []
                for l in s[:mm.start()].split('\n'):
                    a = re.match(r'^namespace (\S+)', l)
                    b = re.match(r'^end (\S+)', l)
                    if a:
                        ns.append(a.group(1))
                    elif b and ns and ns[-1] == b.group(1):
                        ns.pop()
                return m, '.'.join(ns + [thm])
        return None, None


def rows(path):
    return [l.rstrip('\n').split('\t') for l in open(path) if l.strip()]


def probe(root, failed, props_path):
    tree = Tree(root, failed)
    imports, prints = set(), []
    for name, f, uses, thm in rows(props_path):
        if not thm:
            continue
        m, full = tree.locate(thm)
        if m and not tree.broken(m):
            imports.add(m)
            prints.append(full)
    print('\n'.join('import ' + i for i in sorted(imports)))
    print()
    for p in prints:
        print('#print axioms ' + p)


def trusted(root, listed):
    names = set()
    paths = glob.glob(os.path.join(root, 'generated/Kernel/*External.lean')) + \
        glob.glob(os.path.join(root, 'models/KernelModel/**/*.lean'), recursive=True)
    for g in paths:
        txt = open(g).read()
        spaces = [m.group(1) for m in re.finditer(r'(?m)^namespace (\S+)', txt)]
        for m in re.finditer(r"(?m)^(?:private )?(?:noncomputable )?(?:unsafe )?axiom\s+([A-Za-z0-9_.'«»]+)", txt):
            names.add(m.group(1))
            names |= {n + '.' + m.group(1) for n in spaces}
    return names | {l.strip() for l in open(listed) if l.strip()}


def table(root, failed, props_path, axioms_path, listed, laws_path):
    tree = Tree(root, failed)
    log = open(axioms_path).read()
    ax = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", log, re.S):
        ax[m.group(1)] = {x.strip() for x in m.group(2).split(',') if x.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", log):
        ax[m.group(1)] = set()
    base = trusted(root, listed)
    laws = {l.strip() for l in open(laws_path) if l.strip()}
    print('| Prop | Defined in | Uses | Discharging theorem | Status |')
    print('|---|---|---|---|---|')
    for name, f, uses, thm in rows(props_path):
        if name in laws:
            print(f'| `{name}` | `{f}` | {uses} | — | library law (§0) |')
            continue
        if not thm:
            print(f'| `{name}` | `{f}` | {uses} | — | none yet |')
            continue
        m, full = tree.locate(thm)
        if m is None:
            status = 'open (theorem not found)'
        elif tree.broken(m):
            status = 'open (module does not build)'
        elif full not in ax:
            status = 'open (axioms not reported)'
        else:
            a = ax[full]
            other = sorted(x for x in a - STANDARD - base if x != 'sorryAx')
            parts = []
            if 'sorryAx' in a:
                parts.append('`sorry` in its closure')
            if other:
                parts.append('axioms outside the trusted base: ' + ', '.join('`' + x + '`' for x in other))
            status = ('open (' + '; '.join(parts) + ')') if parts else \
                ('proved (trusted base)' if a - STANDARD else 'proved')
        print(f'| `{name}` | `{f}` | {uses} | `{thm}` | {status} |')


if __name__ == '__main__':
    mode, args = sys.argv[1], sys.argv[2:]
    {'props': props, 'probe': probe, 'table': table}[mode](*args)
