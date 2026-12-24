# Research catalog

[Browse papers](index.md) · [Lean proofs](formalization.md) · [Research home](../README.md)

<details>
<summary>Adding or revising a paper</summary>

Keep the project path, author credit, original dates, citations and earlier versions. Link the current PDFs from the project README. State the hypotheses that affect the conclusion and credit prior or concurrent work beside the result.

Add one record to [research.json](research.json) and link the project’s README from the appropriate subject guide. Use a short context note where a title alone could misstate priority. Group related papers under a shared question. For long guides, add a `<!-- topics -->` marker to group both indexes by second-level heading.

Write the homepage and guides by hand. Revisit the selection when a result changes the answer to an important question, when a stronger paper subsumes it or when priority changes. Give a reader the question, the previous boundary and the new statement. Treat alternate proofs and overlapping cases together.

Each Lean package should open with a descriptive heading and specify the exact statement, external inputs and replay commands. A project may add a lean_note to clarify scope. Keep project prose above the generated proof packages and the Lean introduction above its inventory marker.

Run `python3 tools/render_index.py` and `python3 tools/render_index.py --check` at the repository root. Review the generated links and any README checksum changes before committing.

</details>
