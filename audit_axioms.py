import argparse, re, sys
from pathlib import Path

MODULES = [
    'Gaps', 'Structure', 'Period', 'Decision', 'Minimum',
    'CubeCore', 'Reachability', 'Affine', 'ReedMuller', 'KasamiTokuraDef', 'KasamiTokuraBase', 'KTMinimum', 'RMGap', 'PeriodDivisibility',
    'MinimalW', 'MainTheorem'
]

def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments, then -- ... line comments
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if i + 1 < n and text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    no_block = ''.join(out)
    return re.sub(r'--.*', '', no_block)

parser = argparse.ArgumentParser()
parser.add_argument('--static-only', action='store_true')
parser.add_argument('--stage', choices=['base', 'reachability', 'affine', 'reedmuller', 'periods', 'conditional', 'full'], default='full')
parser.add_argument('--build-log', type=Path)
args = parser.parse_args()
if args.stage == 'full':
    import tomllib
    MODULES = tomllib.loads(Path('lakefile.toml').read_text())['defaultTargets']
cuts = {'base':'Minimum', 'reachability':'Reachability', 'affine':'Affine',
        'reedmuller':'KasamiTokuraDef', 'periods':'PeriodDivisibility'}
if args.stage in cuts:
    MODULES = MODULES[:MODULES.index(cuts[args.stage]) + 1]
expected = set()
for f in MODULES:
    content = Path(f + '.lean').read_text()
    namespace = re.search(r'^namespace (\w+)', content, re.M)[1]
    stripped = strip_lean_comments(content)
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', stripped), f"Forbidden token in {f}.lean"
    names = re.findall(r'^(?:theorem|lemma) (\w+)', stripped, re.M)
    prints = re.findall(r'^#print axioms (\w+)', stripped, re.M)
    assert sorted(names) == sorted(prints), f"Axiom print mismatch in {f}.lean: {set(names) ^ set(prints)}"
    expected.update(namespace + '.' + n for n in names)

if args.static_only:
    print(f'Static check passed: {len(expected)} theorems/lemmas across {len(MODULES)} modules; zero sorry/admit/axiom/unsafe/native_decide.')
    sys.exit(0)

if args.build_log is None:
    parser.error('--build-log is required for a machine-log audit')
s = args.build_log.read_text()
assert 'sorryAx' not in s and 'error:' not in s
seen = set()
for m in re.finditer(r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", s):
    name = m[1]
    used = set(x.strip() for x in (m[2] or '').split(',') if x.strip())
    if used - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise ValueError((name, used))
    if name in expected:
        seen.add(name)
assert seen == expected, f"Missing declarations in build.txt: {expected - seen}"
print('Checked', len(seen), 'theorems/lemmas across', len(MODULES), 'modules.')
