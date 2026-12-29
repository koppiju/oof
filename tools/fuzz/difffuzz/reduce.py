"""A line-based reducer: removes chunks of lines, then single lines, as long as the oracle still gives the same
verdict. Removing a line that opens or closes a block breaks the program, so the oracle rejects it and the line
stays; the result is small, not minimal."""


def reduce_lines(text, still_fails, budget=400):
    """The smallest program found (within `budget` oracle calls) on which `still_fails(text)` holds."""
    lines = text.split('\n')
    chunk = max(1, len(lines) // 4)
    calls = 0
    while chunk >= 1 and calls < budget:
        removed_any = False
        start = 0
        while start < len(lines) and calls < budget:
            candidate = lines[:start] + lines[start + chunk:]
            calls += 1
            if candidate and still_fails('\n'.join(candidate)):
                lines = candidate
                removed_any = True
            else:
                start += chunk
        if not removed_any:
            chunk //= 2
    return '\n'.join(lines)
