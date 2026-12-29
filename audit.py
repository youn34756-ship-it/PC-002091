"""Audit declaration coverage and axiom lists for the PC-2091 revision."""
from collections import Counter
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b')
sources = sorted((root / 'submission').glob('*.lean'))
names = []
for src in sources:
    code = src.read_text(encoding='utf-8')
    assert not forbidden.search(code), src
    names.extend(re.findall(r'^theorem (\w+)', code, re.M))
assert len(names) == len(set(names))
assert {'pc2091', 'pc2091AlmostEverywhere', 'arithmeticDimension',
        'densityIdentity', 'rowMinimum', 'criticalLittle', 'rectangularEscape'} <= set(names)
assert len(sources) == 214 and len(names) == 675
family = sorted((root / 'submission' / 'BoxFamily').glob('*.lean'))
extra = []
for src in family:
    code = src.read_text(encoding='utf-8')
    assert not forbidden.search(code), src
    extra.extend(re.findall(r'^theorem (\w+)', code, re.M))
assert len(family) == 11 and len(set(extra)) == len(extra) == 67
assert {'allLevels', 'effective', 'directTest', 'answer', 'family', 'oneExample', 'joint', 'distinct', 'good_ratios',
        'integerCenters', 'clearFinite', 'freeFinite', 'badly', 'explicitResult', 'alternative'} <= set(extra)
if sys.argv[1:] == ['--joint']:
    for src in family:
        print(f'import BoxFamily.{src.stem}')
    for src in sources:
        print(f'import {src.stem}')
    for name in extra:
        print(f'#print axioms PCBoxes.{name}')
    for name in names:
        print(f'#print axioms BoxCount.{name}')
    sys.exit(0)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
pattern = re.compile(r"'BoxCount\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
for file in sys.argv[1:] or ['direct-axioms.txt', 'explicit-lake.txt']:
    log = (root / file).read_text(encoding='utf-8')
    assert not re.search('warning:|error:|sorryAx', log), file
    entries = pattern.findall(log)
    assert Counter(name for name, _ in entries) == Counter(names), file
    for name, deps in entries:
        assert not deps or set(deps.split(', ')) <= allowed, (name, deps)
    print(f'{file} checked {len(entries)} axiom reports for {len(sources)} modules')

family_pattern = re.compile(pattern.pattern.replace('BoxCount', 'PCBoxes'), re.M)
for file in sys.argv[1:] or ['explicit-direct.txt', 'explicit-lake.txt']:
    log = (root / file).read_text(encoding='utf-8')
    assert not re.search('warning:|error:|sorryAx', log), file
    entries = family_pattern.findall(log)
    assert Counter(name for name, _ in entries) == Counter(extra), file
    for name, deps in entries:
        assert not deps or set(deps.split(', ')) <= allowed, (name, deps)
    print(f'{file} checked {len(entries)} axiom reports for {len(family)} family modules')

# Metric.lean is a separate client of the original library.
metric = (root / 'Metric.lean').read_text(encoding='utf-8')
assert not forbidden.search(metric)
assert re.findall(r'^theorem (\w+)', metric, re.M) == ['pc2091Metric']
report = (root / 'metric_output.txt').read_text(encoding='utf-8')
assert not re.search('warning:|error:|sorryAx', report)
direct, lake = report.split('Lake build imports')
for part in (direct, lake):
    [(name, deps)] = pattern.findall(part)
    assert name == 'pc2091Metric' and set(deps.split(', ')) <= allowed
assert 'Metric kernel replay passed.' in direct
print('Metric.lean checked both saved axiom reports for pc2091Metric')
