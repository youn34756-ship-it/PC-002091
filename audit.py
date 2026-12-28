"""Audit declaration coverage and axiom lists in both PC-2091 build logs."""
from collections import Counter
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
sources = sorted((root / 'submission').glob('*.lean'))
names = []
for src in sources:
    code = src.read_text(encoding='utf-8')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b', code), src
    names.extend(re.findall(r'^theorem (\w+)', code, re.M))
assert len(names) == len(set(names))
assert {'pc2091', 'pc2091AlmostEverywhere', 'arithmeticDimension',
        'densityIdentity', 'rowMinimum', 'criticalLittle', 'rectangularEscape'} <= set(names)
assert len(sources) == 214 and len(names) == 675
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
pattern = re.compile(r"'BoxCount\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
for file in sys.argv[1:] or ['check_output.txt', 'lake_output.txt']:
    log = (root / file).read_text(encoding='utf-8')
    assert not re.search('warning:|error:|sorryAx', log), file
    entries = pattern.findall(log)
    assert Counter(name for name, _ in entries) == Counter(names), file
    for name, deps in entries:
        assert not deps or set(deps.split(', ')) <= allowed, (name, deps)
    print(f'{file} checked {len(entries)} axiom reports for {len(sources)} modules')
