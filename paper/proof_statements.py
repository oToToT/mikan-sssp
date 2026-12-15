#!/usr/bin/env python3
"""Extract the printed contracts and bounds from the Isabelle sources."""

import argparse
from pathlib import Path
import re
import sys
import textwrap


PAPER = Path(__file__).resolve().parent
PROOF = PAPER.parent / "proof"
OUTPUT = PAPER / "proof-statements.tex"

# Print whole declarations up to the start of the proof. A change to the
# structure of a declaration or a new symbol requires an explicit review.
EXCERPTS = [
    ("spec/SSSP_Spec", []),
    ("grid_model/Grid_Public", ["grid_public_correct"]),
    ("grid_model/Grid_Correction", ["grid_correction_bill"]),
    ("scaling_model/Staged_Public", ["weight_bound"]),
    ("grid_model/Grid_Input", ["grid_log", "grid_order"]),
    ("cycle/Public_Rate", ["public_growth"]),
    ("scaling/Public_Output", ["wpub_project", "wpub_observe"]),
    ("input/Front_Restore_W", ["wpub_layout"]),
    ("input/Public_Input", ["public_max"]),
    ("scaling/Scaling_Rows", ["scale_max"]),
    ("cycle/Cycle_Price", ["cycle_limit"]),
    ("cycle/Public_Words", [
        "ram_size", "entry_units", "public_contract",
    ]),
    ("cycle/Queue_Certificate", [
        "attained", "satisfied", "scan_labels", "scan_certificate", "correct_unique",
    ]),
    ("cycle/Cycle_Lift", ["cycle_witness"]),
    ("cycle/Cycle_Mean", ["minimum_cycle_mean"]),
    ("cycle/Cycle_Output_W", ["reported_cycle"]),
    ("cycle/Cycle_Rate", ["witness_credits", "cycle_units", "witness_instruction_bound"]),
    ("cycle/Cycle_Words", [
        "witness_space", "witness_room", "witness_width", "witness_fits", "witness_width_poly",
        "witness_width_log",
        "witness_contract", "witness_ram", "witness_ram_llvm",
    ]),
    ("llvm_run/Witness_ABI", [
        "cycle_total", "input32", "input32_room", "input32_width_bound", "input32_width",
        "cycle_abi", "cycle_abi_apply", "input32_llvm",
    ]),
    ("word_ops/Array_Memory", [
        "array_base", "array_memory", "array_deposit", "memory_holds", "preserved_run",
    ]),
    ("llvm_run/Witness_Run", [
        "word_edges", "run_assn", "witness_run", "witness_storage",
        "witness_succeeds", "witness_execution",
    ]),
    ("llvm_run/Read_Witness", ["read_witness", "witness_reply"]),
    ("ram_state/Word_Store", ["bank_count"]),
    ("ram_state/Single_Memory", [
        "row_stride", "cell_addr", "rows_fit", "cell_exact", "cell_unique", "read_row",
        "flat_put", "flat_extend",
    ]),
    ("ram_state/RAM_Refinement", ["charges", "room_for"]),
    ("ram_state/RAM_Arrays", ["ram_address", "field_load", "ram_release"]),
    ("ram_state/Costed_Eval", ["atom_cost", "apply_cost", "step_rate", "debit", "invoke"]),
    ("ram_state/Meter_Arrays", ["measured_read", "measured_write", "measured_new"]),
    ("ram_state/Word_Sim", ["word_sim"]),
    ("word_ram/Word_Interface", [
        "reply_rel", "input_handle", "flat_input", "read_slots", "ram_edges", "ram_answer",
    ]),
    ("word_ram/Word_Code", ["costed_call", "word_program_refines"]),
    ("word_ram/Word_Run", ["step_run", "word_step_execution"]),
    ("word_ram/Packed_Input", ["consecutive", "packed_input"]),
    ("word_ram/Packed_Output", ["packed_arrays", "packed_answer"]),
    ("word_ram/Packed_Solver", ["packed_solver"]),
    ("graph_library/Library_Agreement", [
        "lib_es", "lib_vs", "walk_verts", "library_answer", "graph_answer", "graph_answer_iff",
        "closed_in_library", "library_cycle",
    ]),
    ("main/Mikan_Theorems", ["library_contract", "mikan_word_ram", "mikan_llvm", "mikan_library"]),
    ("word_ops/NREST_Loops", ["llvm_costed_refinement"]),
]

SYMBOLS = {
    "open": '"', "close": '"', "times": "*", "Rightarrow": "=>",
    "Longrightarrow": "==>", "longleftrightarrow": "<->",
    "longrightarrow": "-->", "And": "!!", "lambda": "%", "forall": "ALL ",
    "exists": "EX ", "and": "&", "or": "|", "not": "~", "in": ":",
    "le": "<=", "ge": ">=", "noteq": "~=", "equiv": "==", "bar": "|",
    "up": "^", "circ": "o", "alpha": "alpha", "^sub": "_",
    "lparr": "(|", "rparr": "|)",
    "nexists": "~EX ", "notin": "~:", "subseteq": "<=",
}


def declaration(source, name):
    start, = re.finditer(
        r'^(definition|abbreviation|theorem|lemma|lemmas|corollary) (\(in \w+\) )?"?'
        + re.escape(name) + r'\b',
        source, re.MULTILINE)
    lines = source[start.start():].splitlines()
    end = 1
    while end < len(lines) and lines[end].strip() and lines[end].startswith(" "):
        if lines[end].strip().split()[0] in ("by", "using", "unfolding", "apply"):
            break
        end += 1
    result = "\n".join(lines[:end])
    if result.count('"') % 2:
        raise ValueError("incomplete declaration of " + name)
    return result


def ascii_text(source):
    def symbol(m):
        return SYMBOLS[m.group(1)]

    source = re.sub(r'\\<([^>]+)>', symbol, source)
    if not source.isascii() or r'\end{verbatim}' in source:
        raise ValueError("unexpected text in Isabelle source")
    lines = []
    for line in source.splitlines():
        lines.extend(textwrap.wrap(line, 99, subsequent_indent="      ",
                                   break_on_hyphens=False, break_long_words=False) or [""])
    return "\n".join(lines)


def render():
    yield "% Generated by paper/proof_statements.py from the Isabelle theories."
    for path, names in EXCERPTS:
        source = (PROOF / (path + ".thy")).read_text(encoding="utf-8")
        excerpt = "\n\n".join(declaration(source, name) for name in names) if names else source
        yield r"\par\medskip\noindent{\small\path{proof/" + path + r".thy}}\par\nobreak"
        yield r"{\scriptsize"
        yield r"\begin{verbatim}"
        yield ascii_text(excerpt)
        yield r"\end{verbatim}"
        yield "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="fail on stale statements")
    mode.add_argument("--write", action="store_true", help="refresh the printed statements")
    args = parser.parse_args()
    body = "\n".join(render()) + "\n"
    if args.check:
        if not OUTPUT.exists() or OUTPUT.read_text(encoding="utf-8") != body:
            sys.exit("Stale proof excerpts. Run python3 paper/proof_statements.py --write")
    elif args.write:
        OUTPUT.write_text(body, encoding="utf-8")
    else:
        sys.stdout.write(body)


if __name__ == "__main__":
    main()
