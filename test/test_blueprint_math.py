"""Check extraction of formulas from Verso's generated HTML without a Lean build."""

import unittest

from scripts.check_blueprint_math import MathParser


class BlueprintMathTest(unittest.TestCase):
    def test_docstring_math_is_not_ordinary_code(self):
        parser = MathParser()
        parser.feed(r'''<div class="docstring"><code>ordinary code</code>
<code class="bp_math inline" data-bp-tex-prelude-id="default">A\dparenmult</code></div>''')
        parser.close()
        self.assertEqual(parser.formulas, [(2, False, r"A\dparenmult")])

    def test_display_mode_and_html_entities(self):
        parser = MathParser()
        parser.feed('<code class="display bp_math">a &lt; b</code>\n')
        parser.feed('<code class="math inline">x &amp; y</code>')
        parser.close()
        self.assertEqual(parser.formulas, [(1, True, "a < b"), (2, False, "x & y")])


if __name__ == "__main__":
    unittest.main()
