"""Run the final acceptance commands from the project root; retain their full output."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess


here = Path(__file__).resolve().parent
root = here.parents[1]
seven = here.parent / 'n12_seven'
output = root / 'runs' / 'lean-acceptance'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
commands = [
    ('version', ['env', 'lean', '--version']),
    ('seven-build', ['build', 'PackingResearch.TwelveSevenNonempty', 'PackingResearch.TwelveSevenWitnesses']),
    ('seven-standalone', ['env', 'lean', 'PackingResearch/TwelveSevenNonempty.lean']),
    ('seven-audit', ['env', 'lean', 'evidence/n12_seven/Audit.lean']),
    ('final-build', ['build', 'PackingResearch.TwelveStripFinal']),
    ('final-standalone', ['env', 'lean', 'PackingResearch/TwelveStripFinal.lean']),
    ('final-audit', ['env', 'lean', 'evidence/n12_strip_final/Audit.lean']),
    ('root-build', ['build']),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_audit(text, audit_file):
    names = re.findall(r'^#print axioms (\S+)', audit_file.read_text(encoding='utf8'), re.M)
    found = {n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        found[name] = [a.strip() for a in axioms.split(',')]
    if len(found) != len(names) or not all(any(n.endswith('.' + s) for n in found) for s in names):
        raise ValueError('Incomplete axiom output')
    if any(set(axioms) - allowed for axioms in found.values()):
        raise ValueError('Unexpected axiom')
    return found


def run(report):
    raw = gzip.decompress((seven / 'accepted_batch_source.json.gz').read_bytes())
    expected = (seven / 'accepted_batch_source.sha256').read_text(encoding='ascii').strip()
    if sha(raw) != expected:
        raise ValueError('Batch source checksum mismatch')
    report['batch_sha256'] = sha(raw)
    for path, text in json.loads(raw).items():
        if path.startswith('PackingResearch/') and 'Half' not in path:
            if (root / path).read_bytes() != text.encode():
                raise ValueError('Batch source mismatch: ' + path)

    paths = {here / 'Audit.lean', seven / 'Audit.lean', root / 'PackingResearch/TwelveSevenWitnesses.lean'}
    for label, args in commands:
        proc = subprocess.run(['lake', *args], cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = output / (label + '.log')
        log.write_bytes(proc.stdout)
        text = proc.stdout.decode('utf8')
        report['commands'].append(dict(command=['lake', *args], exit_code=proc.returncode, log=log.name,
                                       warnings=[s for s in text.splitlines() if 'warning:' in s.lower()]))
        print(label, proc.returncode, flush=True)
        proc.check_returncode()
        if label == 'version' and 'version 4.24.0,' not in text:
            raise ValueError('Unexpected Lean version')
        if label.endswith('-audit'):
            report[label] = check_audit(text, root / args[-1])
        if label == 'final-audit':
            modules = sorted(re.findall(r'project-import: (PackingResearch\.\w+)', text))
            if 'PackingResearch.TwelveStripFinal' not in modules:
                raise ValueError('Missing transitive project imports')
            report['transitive_project_modules'] = modules
            paths.update(root / (m.replace('.', '/') + '.lean') for m in modules)
    report['source_sha256'] = {p.relative_to(root).as_posix(): sha(p.read_bytes()) for p in sorted(paths)}


if __name__ == '__main__':
    output.mkdir(parents=True, exist_ok=True)
    result = {'status': 'failed', 'commands': []}
    try:
        run(result)
        result['status'] = 'passed'
    finally:
        (output / 'result.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n',
                                          encoding='utf8', newline='\n')
