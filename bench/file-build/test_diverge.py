"""Focused tests for source alignment and reporting, independent of the project snapshots."""
import unittest
from diverge import compare, normalized, mask_source, overlay_search_path, term_differences, term_normalized, matching_checkpoint, render_declaration
from pathlib import Path
import tempfile


def node(start=1, end=5, kind='Lean.Parser.Tactic.exact', before='⊢ True', after='no goals'):
    return dict(start=start, end=end, depth=0, kind=kind, before=before, after=after, line=1, tactic='exact h')


class ComparisonTests(unittest.TestCase):
    def test_checkpoint_localization_requires_matching_terms_on_both_sides(self):
        difference = dict(stockShape='(app f 1)', nativeShape='(app f 2)')
        row = {'stock':dict(valueShape='(app f 1)'), 'native':dict(valueShape='(app f 3)')}
        self.assertIsNone(matching_checkpoint(difference,[row]))
        row['native']['valueShape']='(app f 2)'
        self.assertEqual(matching_checkpoint(difference,[row])['field'],'value')

    def test_declaration_report_prints_structural_path_without_checkpoint(self):
        d=dict(name='F',field='value',subterm=dict(path=['value','body','argument'],reason='literal',stock='1',native='2'))
        text=render_declaration(d)
        self.assertIn('value.body.argument',text)
        self.assertIn('stock: 1\nnative: 2',text)
        self.assertIn('No matching producing checkpoint',text)

    def test_prefix_overlay_keeps_pinned_package_modules_visible(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'pinned/Pkg/Deep').mkdir(parents=True)
            (root / 'overlay/Pkg/Deep/Target').mkdir(parents=True)
            (root / 'pinned/Pkg/Deep/Import.olean').write_text('pinned')
            (root / 'overlay/Pkg/Deep/Target/Prefix.olean').write_text('prefix')
            overlay_search_path(root / 'overlay', [str(root / 'pinned')])
            self.assertEqual((root / 'overlay/Pkg/Deep/Import.olean').read_text(), 'pinned')
            self.assertEqual((root / 'overlay/Pkg/Deep/Target/Prefix.olean').read_text(), 'prefix')

    def test_prefix_mask_preserves_unicode_offsets_and_lines(self):
        raw = 'module\nnamespace Δ\ndef café := 1\ntheorem t : True := by trivial\nend Δ\n'.encode()
        a, b = raw.index(b'def'), raw.index(b'theorem')
        c = raw.index(b'end')
        result = mask_source(raw, [(0, a), (b, c)])
        self.assertEqual(len(result), len(raw))
        self.assertEqual(result.count(10), raw.count(10))
        self.assertEqual(result[b:c], raw[b:c])
        self.assertNotIn(b'caf', result)
        result.decode('utf-8')

    def test_term_checkpoint_renaming_preserves_hygienic_name_sharing(self):
        a = dict(expected='F (fun x._hyg.1 : Nat => #0)', value='F (fun x._hyg.2 : Nat => #0)')
        b = dict(expected='F (fun x._hyg.8 : Nat => #0)', value='F (fun x._hyg.9 : Nat => #0)')
        self.assertEqual(term_normalized(a), term_normalized(b))
        b['value'] = 'F (fun x._hyg.8 : Nat => #0)'
        self.assertNotEqual(term_normalized(a), term_normalized(b))

    def test_term_binders_do_not_align_with_macro_nodes_at_the_same_range(self):
        binder = dict(node(), binder=True, source='h', expected=None, value='h', binderType='True')
        macro = dict(binder, binder=False, value='dite', binderType=None)
        self.assertEqual(term_differences([binder], [macro]), [])
        changed = dict(binder, binderType='False')
        self.assertEqual(len(term_differences([binder], [changed])), 1)

    def test_macro_nodes_use_outer_source_tactic(self):
        stock = [dict(node(after='expansion'), depth=2), dict(node(), depth=1), node(0, 10, 'Lean.Parser.Tactic.tacticSeq1Indented'),
                 node(0, 1, 'Lean.cdotTk'), node(0, 8, 'Lean.Parser.Tactic.paren')]
        rows, first = compare(stock, [node()])
        self.assertIsNone(first)
        self.assertEqual([r['status'] for r in rows], ['equal'])

    def test_repeated_tactic_source_is_not_collapsed(self):
        stock = [dict(node(), depth=4), dict(node(), depth=4)]
        native = [dict(node(after='⊢ False'), depth=8), dict(node(), depth=8)]
        rows, first = compare(stock, native)
        self.assertEqual(len(rows), 2)
        self.assertEqual(first['occurrence'], 1)

    def test_inner_divergence_precedes_enclosing_tactic(self):
        stock = [node(5, 10), node(1, 20)]
        native = [node(5, 10, after='⊢ False'), node(1, 20, after='⊢ False')]
        _, first = compare(stock, native)
        self.assertEqual(first['stock']['start'], 5)

    def test_missing_record_is_not_a_goal_difference(self):
        rows, first = compare([node()], [])
        self.assertIsNone(first)
        self.assertEqual(rows[0]['status'], 'recording gap')

    def test_before_state_is_compared_even_when_both_solve_goal(self):
        _, first = compare([node()], [node(before='⊢ False')])
        self.assertIsNotNone(first)

    def test_string_literals_keep_whitespace_and_metavariable_text(self):
        a = node(before='⊢ "a  b ?m.2" = "x"')
        b = node(before='⊢ "a b ?m.3" = "x"')
        self.assertNotEqual(normalized(a), normalized(b))
        b['before'] = '\n⊢   "a  b ?m.2"   = "x"'
        self.assertEqual(normalized(a), normalized(b))

    def test_exported_have_let_flag_does_not_mask_expression_changes(self):
        a = node(before='⊢ (have x := f; P x)')
        b = node(before='⊢ (let x := f; P x)')
        self.assertEqual(normalized(a), normalized(b))
        b['before'] = '⊢ (let x := g; P x)'
        self.assertNotEqual(normalized(a), normalized(b))

    def test_goal_tags_do_not_hide_context_or_target_differences(self):
        a = node(before='case body.0\nx : Nat\n⊢ x = x')
        b = node(before='x : Nat\n⊢ x = x')
        self.assertEqual(normalized(a), normalized(b))
        b['before'] = 'x : Nat\n⊢ x = 0'
        self.assertNotEqual(normalized(a), normalized(b))

    def test_native_metavariable_ids_are_alpha_renamed(self):
        a = node(before='⊢ ?m.4 = ?m.4', after='⊢ ?m.4 = ?m.8')
        b = node(before='⊢ ?_leap_mvar.125 = ?_leap_mvar.125', after='⊢ ?_leap_mvar.125 = ?_leap_mvar.311')
        self.assertEqual(normalized(a), normalized(b))

    def test_metavariable_renaming_preserves_aliases_across_states(self):
        a = node(before='⊢ ?m.2 = ?m.2', after='⊢ ?m.2 = ?m.3')
        b = node(before='⊢ ?m912 = ?m912', after='⊢ ?m912 = ?m913')
        self.assertEqual(normalized(a), normalized(b))
        b['after'] = '⊢ ?m912 = ?m912'
        self.assertNotEqual(normalized(a), normalized(b))


if __name__ == '__main__':
    unittest.main()
