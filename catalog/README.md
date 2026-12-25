# Research catalog

[Browse papers](index.md) · [Lean proofs](formalization.md) · [Research home](../README.md)

<details>
<summary>Adding or revising a paper</summary>

Keep the project path, author credit, original dates, citations and earlier versions. Link the current PDFs from the project README. State the hypotheses that affect the conclusion and credit prior or concurrent work beside the result.

Add one record to [research.json](research.json) and link the project’s README from the appropriate subject guide. Use a short context note where a title alone could misstate priority. Group related papers by subject. Both indexes follow the order of links in the discipline and subject guides. For long guides, add a `<!-- topics -->` marker to group the papers by second-level heading.

Prioritize documented problems that independent groups have pursued over time. Cite the original formulation or a subsequent treatment, and identify the part proved here. Give independent results the same heading level. Use subheadings for genuine subdivisions and link each topic directly to its section or project. State the hypotheses, conclusion and relation to prior work. Reassess the homepage and subject guides when a new result changes the scope, significance or attribution of an existing entry. Discuss overlapping cases and alternate proofs together.

For a paper also on alphaXiv, link the numbered PDF beside its GitHub counterpart. Compare the files byte for byte before changing the link. Preserve the original date and link earlier editions by commit. For a proof correction, identify the affected step and state whether the theorem changed.

Each Lean package should open with a descriptive heading and specify the exact statement, external inputs and replay commands. Use `lean_title` for a specific formalized result and `lean_note` for its hypotheses. Keep author text outside the marked proof packages and inventory blocks.

Run `python3 tools/render_index.py` and `python3 tools/render_index.py --check` at the repository root. Review the generated links and any README checksum changes before committing.

</details>
