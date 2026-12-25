"""Shared Lean source handling for the import and declaration audits."""


def strip_lean_comments(source: str) -> str:
    """Blank nested Lean comments without shifting source lines or columns."""
    output: list[str] = []
    index = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    escaped = False

    while index < len(source):
        char = source[index]
        following = source[index + 1] if index + 1 < len(source) else ""

        if in_line_comment:
            if char == "\n":
                in_line_comment = False
                output.append(char)
            else:
                output.append(" ")
            index += 1
            continue

        if block_depth:
            if char == "/" and following == "-":
                block_depth += 1
                output.extend((" ", " "))
                index += 2
            elif char == "-" and following == "/":
                block_depth -= 1
                output.extend((" ", " "))
                index += 2
            else:
                output.append("\n" if char == "\n" else " ")
                index += 1
            continue

        if in_string:
            output.append(char)
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            index += 1
            continue

        if char == "-" and following == "-":
            in_line_comment = True
            output.extend((" ", " "))
            index += 2
        elif char == "/" and following == "-":
            block_depth = 1
            output.extend((" ", " "))
            index += 2
        else:
            output.append(char)
            if char == '"':
                in_string = True
            index += 1

    return "".join(output)
