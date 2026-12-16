# SPDX-FileCopyrightText: Copyright (c) 2026 Objectionary.com
# SPDX-License-Identifier: MIT
"""Compare rendered terms modulo formation binding order, as phino 0.0.175 does."""

import re
import sys


def canonical(term):
    """Sort bindings recursively, preserving applications, dispatches and quoted text."""
    tokens = iter(re.findall(r'"(?:\\.|[^"\\])*"|[^\s]', term))

    def sequence(end=None):
        parts = [""]
        for token in tokens:
            if token == end:
                break
            if token in ("⟧", ")", '"'):
                raise ValueError(f"unexpected {token!r} in {term!r}")
            if token == "⟦":
                parts[-1] += "⟦" + sequence("⟧") + "⟧"
            elif token == "(":
                parts[-1] += "(" + sequence(")") + ")"
            elif token == "," and end == "⟧":
                parts.append("")
            else:
                parts[-1] += token
        else:
            if end is not None:
                raise ValueError(f"missing {end!r} in {term!r}")
        if end == "⟧":
            if len(parts) > 1 and "" in parts:
                raise ValueError(f"empty binding in {term!r}")
            parts.sort()
        return ",".join(parts)

    result = sequence().removeprefix("Φ↦")
    if not result:
        raise ValueError("empty term")
    return result


if __name__ == "__main__":
    try:
        sys.exit(0 if canonical(sys.argv[1]) == canonical(sys.argv[2]) else 1)
    except ValueError as error:
        sys.exit(str(error))
