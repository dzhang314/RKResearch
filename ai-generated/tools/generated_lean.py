"""Emit simple generated Lean files with an explicit module interface."""

import re
from pathlib import Path

_IMPORT = re.compile(r"(?m)^import [^\r\n]+")
_MODULE = re.compile(r"(?m)^module[ \t]*$")

def module_style(source: str) -> str:
    """Normalize generator templates with a leading block of simple imports."""
    if _MODULE.search(source):
        return source
    imports = []
    end = 0
    while (match := _IMPORT.match(source, end)):
        imports.append("public " + match.group())
        end = match.end()
        new = re.match(r"\s*", source[end:])
        next_import = end + new.end()
        if not _IMPORT.match(source, next_import):
            break
        end = next_import
    if not imports:
        raise ValueError("Generated Lean must already use module style or begin with imports")
    if source[end:].lstrip().startswith("/-!"):
        raise ValueError("Write the explicit module header in templates with module documentation")
    return "module\n\n" + "\n".join(imports) + "\n\n@[expose] public section" + source[end:]

def add_kernel_array_imports(source: str) -> str:
    """Allow kernel reductions that depend on internal core Array definitions."""
    i = 0
    for m in _MODULE.finditer(source):
        i = m.end()
        break
    if i == 0:
        raise ValueError("Use module_style before adding private core imports")
    public_imports = list(re.finditer(r"(?m)^public import [^\r\n]+", source))
    if public_imports:
        i = public_imports[-1].end()
    imports = "\nimport all Init.Data.Array.Basic\nimport all Init.Data.Array.Range"
    if imports not in source:
        return source[:i] + imports + source[i:]
    return source

def write_generated(path: Path, content: str) -> int:
    if path.suffix == ".lean":
        content = module_style(content)
        if re.fullmatch(r"Short(?:Checked|Final)\d+", path.stem):
            content = add_kernel_array_imports(content)
    return path.write_text(content, encoding="utf-8")
