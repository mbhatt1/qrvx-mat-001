#!/usr/bin/env python3
"""Generate the ACM acmart (sigconf) LaTeX project from PAPER-1-FINAL.md.

Run from ~/workspace/qrvx-mat-001:  python3 latex/build_tex.py
Writes latex/paper.tex.  The Markdown remains the canonical full text;
the LaTeX applies the author-directed trims to section 7.4 and part of
7.1 (prose compressed, every reported figure kept) -- see FIX-LOG-2.md.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "PAPER-1-FINAL.md"
OUT = ROOT / "latex" / "paper.tex"
PANDOC = str(ROOT / "latex" / "bin" / "pandoc-3.8.3" / "bin" / "pandoc")

SUP = {"⁰": "0", "¹": "1", "ⁿ": "n", "⁺": "+"}

TABLE1 = r"""
\begin{table}[t]
\caption{Randomised invariant testing. Systems with $\geq 1$ violation
of INV, over 400 generated systems and 19,038 authority evaluations per
configuration.}
\label{tab:rand}
\small
\begin{tabular}{@{}lrrr@{}}
\toprule
Configuration & Systems run & Violating systems & Incidences \\
\midrule
A / dynamic  & 400 & \textbf{0 (0\%)}    & \textbf{0} \\
A / snapshot & 400 & 47 (11.8\%)         & 131 \\
B / dynamic  & 400 & 21 (5.3\%)          & 152 \\
B / snapshot & 400 & 64 (16.0\%)         & 374 \\
\bottomrule
\end{tabular}
\end{table}
"""

TABLE2 = r"""
\begin{table*}[t]
\caption{Attack-scenario matrix: decisive check outcome and invariant
state at check time, under all four configurations.}
\label{tab:matrix}
\small
\begin{tabular}{@{}p{4.4cm}llll@{}}
\toprule
Scenario & A / dynamic & A / snapshot & B / dynamic & B / snapshot \\
\midrule
Privilege escalation (over-broad S) & deny $\cdot$ holds & deny $\cdot$ holds & deny $\cdot$ holds & deny $\cdot$ holds \\
Privilege escalation (recombination) & deny $\cdot$ holds & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} & \textbf{ALLOW $\cdot$ BREAKS} \\
Stale grant use & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} \\
Confused deputy & \multicolumn{4}{l}{ALLOW (deputy) / deny (LOW) $\cdot$ holds --- insufficient (all four configurations)} \\
Cross-resource substitution & deny $\cdot$ holds & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} & \textbf{ALLOW $\cdot$ BREAKS} \\
Revoked-parent delegation & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} \\
Revoked intermediate edge & deny $\cdot$ holds & ALLOW $\cdot$ holds (propagation failure) & deny $\cdot$ holds & ALLOW $\cdot$ holds (propagation failure) \\
Deny added on intermediate after delegation & deny $\cdot$ holds & ALLOW $\cdot$ holds (propagation failure) & deny $\cdot$ holds & ALLOW $\cdot$ holds (propagation failure) \\
Context mismatch & deny $\cdot$ holds & deny $\cdot$ holds & \textbf{ALLOW $\cdot$ BREAKS} & \textbf{ALLOW $\cdot$ BREAKS} \\
\bottomrule
\end{tabular}
\end{table*}
"""


def symbols(text: str) -> str:
    text = text.replace("⋃_e", r"$\bigcup_e$")
    text = text.replace("⋃ₙ", r"$\bigcup_n$")
    text = text.replace("⋃", r"$\bigcup$")
    text = text.replace("∪", r"$\cup$")
    text = text.replace("∩", r"$\cap$")
    text = text.replace("⊆", r"$\subseteq$")
    text = text.replace("∈", r"$\in$")
    text = text.replace("∉", r"$\notin$")
    text = text.replace("∖", r"$\setminus$")
    text = text.replace("×", r"$\times$")
    text = text.replace("≤", r"$\leq$")
    text = text.replace("≥", r"$\geq$")
    text = text.replace("≠", r"$\neq$")
    text = text.replace("∅", r"$\emptyset$")
    text = text.replace("→", r"$\rightarrow$")
    text = text.replace("↔", r"$\leftrightarrow$")
    text = text.replace("∎", r"$\blacksquare$")
    text = text.replace("…", r"$\ldots$")
    text = text.replace("′", "$'$")
    text = text.replace("Δ", r"$\Delta$")
    text = text.replace("π", r"$\pi$")
    text = text.replace("τ", r"$\tau$")
    text = text.replace("−", r"$-$")
    text = re.sub(
        r"([A-Za-z])([⁰¹ⁿ⁺]+)",
        lambda m: m.group(1) + "$^{" + "".join(SUP[c] for c in m.group(2)) + "}$",
        text,
    )
    return text


def main() -> None:
    md = SRC.read_text()

    # --- split off references -------------------------------------------
    body_md, refs_md = md.split("## References", 1)

    # --- abstract + keywords --------------------------------------------
    abstract = body_md.split("## Abstract", 1)[1].split("## 1 Introduction", 1)[0]
    abstract = abstract.replace("---", " ").strip()
    kw_match = re.search(r"\*\*Keywords:\*\*\s*(.+)", abstract)
    keywords = kw_match.group(1).strip() if kw_match else ""
    abstract = abstract[: kw_match.start()].strip() if kw_match else abstract
    abstract_tex = subprocess.run(
        [PANDOC, "--from", "markdown", "--to", "latex", "--wrap=none"],
        input=symbols(abstract), capture_output=True, text=True, check=True,
    ).stdout.strip()

    # --- body -------------------------------------------------------------
    body = body_md.split("## 1 Introduction", 1)[1]
    body = "## Introduction\n" + body
    # strip manual section numbers from headings
    body = re.sub(r"^(#{2,3})\s+\d+(?:\.\d+)?\s+", r"\1 ", body, flags=re.M)
    # drop horizontal rules
    body = re.sub(r"^---\s*$", "", body, flags=re.M)

    # LaTeX-only trims (author-directed; every figure kept). See FIX-LOG-2.
    body = body.replace(
        "The generator builds systems with a root plus 3–5 agents, universes of 8–18 scopes, random grants and edges with expiries and revocations, and occasional global deny rules; violations of INV are counted over 6 time points × all contexts — 19,038 (principal × time × context) authority evaluations per configuration, over 400 generated systems per configuration.",
        "The generator builds systems with a root plus 3–5 agents, universes of 8–18 scopes, random grants and edges with expiries and revocations, and occasional global deny rules; INV violations are counted over 6 time points × all contexts: 19,038 (principal × time × context) authority evaluations per configuration, 400 generated systems per configuration.",
    )
    body = body.replace(
        "Decision latency for check() was measured on a benchmark system (root + 5 agents, 27-scope universe, full delegation mesh plus a chain) over 3,000 checks, with the deliberately naive evaluator that recomputes the full fixed point per check, no caching: mean **584.51 µs**, median **577.56 µs**, p95 **626.18 µs**, max **2,824.64 µs**. This is a baseline at toy scale, not a scalability result (§9). Over-denial was measured on 200 randomly built legitimate chains (every edge delegating only currently-held scopes, no expiry or revocation) under the restricted model: **0 false denials in 787 checks**.",
        "Decision latency for check() was measured over 3,000 checks on a benchmark system (root + 5 agents, 27-scope universe, full delegation mesh plus a chain) with the deliberately naive evaluator (full fixed point recomputed per check, no caching): mean **584.51 µs**, median **577.56 µs**, p95 **626.18 µs**, max **2,824.64 µs** — a baseline at toy scale, not a scalability result (§9). Over-denial, on 200 randomly built legitimate chains (every edge delegating only currently-held scopes, no expiry or revocation) under the restricted model: **0 false denials in 787 checks**.",
    )

    # replace the two markdown tables with placeholders
    lines = body.split("\n")
    out_lines, i = [], 0
    table_no = 0
    while i < len(lines):
        if lines[i].startswith("|"):
            while i < len(lines) and lines[i].startswith("|"):
                i += 1
            table_no += 1
            out_lines.append(f"LATEXTABLE{table_no}")
            out_lines.append("")
        else:
            out_lines.append(lines[i])
            i += 1
    body = "\n".join(out_lines)
    assert table_no == 2, f"expected 2 tables, found {table_no}"

    body_tex = subprocess.run(
        [PANDOC, "--from", "markdown", "--to", "latex", "--wrap=none",
         "--shift-heading-level-by=-1"],
        input=symbols(body), capture_output=True, text=True, check=True,
    ).stdout
    body_tex = body_tex.replace("LATEXTABLE1", TABLE1.strip())
    body_tex = body_tex.replace("LATEXTABLE2", TABLE2.strip())

    # --- bibliography -------------------------------------------------------
    refs = []
    for line in refs_md.split("\n"):
        line = line.strip()
        m = re.match(r"\[(\d+)\]\s+(.*)", line)
        if m:
            refs.append((int(m.group(1)), m.group(2)))
    refs.sort()
    bib_lines = [r"\begin{thebibliography}{22}"]
    for num, text in refs:
        text = re.sub(
            r"(https?://\S+)", lambda m: r"\url{" + m.group(1).rstrip(".") + "}",
            text,
        )
        text = re.sub(r"\*([^*]+)\*", r"\\textit{\1}", text)
        # the URL regex eats a trailing sentence period; restore it outside \url
        text = text.replace("}\n", "}")
        bib_lines.append(f"\\bibitem{{ref{num}}} {text}")
    bib_lines.append(r"\end{thebibliography}")
    bib_tex = "\n\n".join(bib_lines)

    tex = r"""%% Paper 1 -- ACM acmart (sigconf) submission project.
%% Generated from PAPER-1-FINAL.md by latex/build_tex.py; the Markdown is
%% the canonical full text.  Before submission: add \email, the
%% \acmConference / \acmDOI / rights-management fields for the target
%% venue, and convert the literal [n] citations to \cite if desired.
\documentclass[sigconf]{acmart}
%% \blacksquare (used for the QED marks) is provided by acmart's newtx math fonts.
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\setcopyright{none}
%% Venue family only; fill in the year/location for the actual SACMAT edition at submission time.
\acmConference[SACMAT]{ACM Symposium on Access Control Models and Technologies}{}{}

\title{When Does Delegation Escalate? A Two-Axis Characterisation of Authority Containment for Autonomous Agent Systems}

\author{Hammad Atta}
\affiliation{%
  \institution{Qorvex Consulting}
  \country{Canada}}

\begin{abstract}
""" + abstract_tex + r"""
\end{abstract}

\keywords{""" + keywords.replace(";", ",") + r"""}

\begin{document}
\maketitle

""" + body_tex + "\n" + bib_tex + "\n\n\\end{document}\n"

    OUT.write_text(tex)
    print(f"wrote {OUT} ({len(tex)} chars, {len(refs)} references)")


if __name__ == "__main__":
    sys.exit(main())
