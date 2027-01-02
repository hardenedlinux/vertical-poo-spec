"""Check local Lean import closure for library and Production isolation."""
from pathlib import Path
import re

_COMMANDS = frozenset({
    "namespace", "section", "open", "def", "theorem", "structure", "class",
    "instance", "inductive", "abbrev", "opaque", "axiom", "attribute",
    "set_option", "universe", "variable", "noncomputable", "export",
})
# Single C-level regex matching nested block comment delimiters, line comments,
# identifiers, or non-whitespace symbols so we stop immediately at the first
# non-import declaration instead of scanning the entire body of every Lean file.
_HEADER_RE = re.compile(r"/-|-/|--[^\n]*|[A-Za-z_][A-Za-z0-9_'.]*|\S")
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")


def imports(source: str) -> list[str]:
    # Lean block comments nest. Only the import header needs scanning; stop as
    # soon as the first non-import top-level token appears outside comments.
    result: list[str] = []
    reading = False
    depth = 0
    for match in _HEADER_RE.finditer(source):
        token = match.group(0)
        if token == "/-":
            depth += 1
            continue
        if token == "-/":
            if depth:
                depth -= 1
                continue
        if depth:
            continue
        if token.startswith("--"):
            continue
        if token == "prelude" and not reading:
            continue
        if token == "import":
            reading = True
        elif reading and token not in _COMMANDS and _IDENT_RE.fullmatch(token):
            result.append(token)
        else:
            break
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return result



def run(repository: Path) -> None:
    repository = repository.resolve()
    files = list(repository.glob('*.lean'))
    for layer in ('VerticalPooSpec', 'Productions', 'Examples', 'Tests', 'Benchmarks'):
        files.extend((repository / layer).rglob('*.lean'))
    graph = {str(p.relative_to(repository))[:-5].replace('/', '.'): imports(p.read_text())
             for p in files}
    for root in sorted(graph):
        if not (root == 'VerticalPooSpec' or root == 'Productions' or root.startswith(('VerticalPooSpec.', 'Productions.'))):
            continue
        forbidden = ('Examples', 'Tests', 'Productions') if root.startswith('VerticalPooSpec') else ('Examples', 'Tests')
        todo = [(root, [root])]
        seen = set()
        while todo:
            module, path = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            for dependency in graph.get(module, []):
                if any(dependency == layer or dependency.startswith(layer + '.') for layer in forbidden):
                    raise ValueError('Lean layer boundary: ' + ' -> '.join(path + [dependency]))
                if dependency not in graph:
                    target = repository / (dependency.replace('.', '/') + '.lean')
                    if target.is_file():
                        graph[dependency] = imports(target.read_text())
                todo.append((dependency, path + [dependency]))
    print(f'LEAN-LAYERS-OK {len(graph)} local modules; library/Production import closures checked', flush=True)
