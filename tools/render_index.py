"""Check the reading guides and maintain the catalog and project navigation."""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "catalog/research.json"
LEAN = Path("catalog/formalization.md")
INVENTORY = "<!-- inventory -->"
FOOTER = "<!-- proof packages -->"
SLUG = r"[a-z0-9]+(?:-[a-z0-9]+)*"
LINK = re.compile(r'\]\(\s*(?:<([^>]+)>|([^\s)]+))(?:\s+"[^"]*")?\s*\)')


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def fragment(title):
    return re.sub(r"[^a-z0-9 -]", "", title.lower()).replace(" ", "-")


def check_links(page, text, pages):
    body = re.sub(r"(?ms)^ *(```|~~~)[^\n]*\n.*?^ *\1[^\n]*$", "", text)
    targets = set()
    for match in LINK.finditer(body):
        url = urlsplit(match[1] or match[2])
        if url.scheme or url.netloc:
            continue
        target = page.parent / unquote(url.path) if url.path else page
        target = (ROOT / target).resolve().relative_to(ROOT)
        if target not in pages and not (ROOT / target).exists():
            raise ValueError(f"Broken link in {page}: {url.path}")
        if url.fragment and target.suffix == ".md":
            source = pages[target] if target in pages else read(target)
            ids = re.findall(r'<a (?:name|id)="([^"]+)"', source)
            ids.extend(fragment(t) for t in re.findall(r"^#+ (.*)$", source, re.M))
            if unquote(url.fragment) not in ids:
                raise ValueError(f"Missing anchor in {page}: {url.geturl()}")
        targets.add(target)
    if body.count("<details>") != body.count("</details>"):
        raise ValueError(f"Unbalanced details in {page}")
    return targets


def packages(path):
    for folder in sorted((ROOT / path).iterdir()):
        if not folder.is_dir() or not re.fullmatch(r"formalization|lean(?:-.+)?", folder.name):
            continue
        doc = folder / "README.md"
        if not doc.exists():
            doc, = folder.glob("*.md")
        header = read(doc).splitlines()[0].removeprefix("# ")
        label = re.sub(r"^Lean(?: check| certificate| verification)?: ", "", header)
        yield f"[{label[:1].upper() + label[1:]}]({folder.name}/{doc.name})"


def outside_block(path, marker, *, required=False):
    """Regenerate only the marked block. Preserve notes on either side."""
    text = read(path)
    end = marker.replace("<!-- ", "<!-- /", 1)
    if not required and marker not in text and end not in text:
        return text.rstrip(), ""
    before, _, rest = text.partition(marker)
    if text.count(marker) != 1 or text.count(end) != 1 or end not in rest:
        raise ValueError(f"Check markers {marker} and {end} in {path}")
    return before.rstrip(), rest.partition(end)[2]


def project(work, title):
    path = Path(work["path"])
    paper, tail = outside_block(path / "README.md", FOOTER)
    # The author owns the manuscript text between the breadcrumb and the footer.
    paper = re.sub(r"\A\[Research\]\((?:\.\./)+README\.md\) / [^\n]+ · \[All papers\]\([^)]+\)\n\n", "", paper)
    top = "../" * len(path.parts)
    menu = f"[Research]({top}README.md) / [{title}](../README.md) · [All papers]({top}catalog/index.md)"
    parts = [menu, paper]
    proofs = list(packages(path))
    if proofs:
        parts.extend([FOOTER, "## Lean"])
        if work.get("lean_note"):
            parts.append(work["lean_note"])
        if len(proofs) == 1:
            parts.append(proofs[0])
        else:
            listing = "\n".join("- " + proof for proof in proofs)
            if len(proofs) > 3:
                listing = (f"<details>\n<summary>{len(proofs)} proof packages</summary>\n\n"
                           + listing + "\n\n</details>")
            parts.append(listing)
        parts.append("<!-- /proof packages -->")
    return "\n\n".join(parts) + (tail or "\n"), len(proofs)


def subject_order(slug):
    guide = read(Path(slug) / "README.md")
    names = re.findall(r"\]\(([a-z0-9-]+)/README\.md\)", guide)
    order = {name: i for i, name in enumerate(dict.fromkeys(names))}

    def position(work):
        folder = work["path"].partition("/")[2].partition("/")[0]
        return order.get(folder, len(order))

    return position


def groups(section, subject_position):
    # Reuse the reading order and headings of long guides instead of a second taxonomy.
    by_topic = defaultdict(list)

    def position(work):
        path = Path(work["path"])
        return subject_position(work), read(path.parent / "README.md").find(f"]({path.name}/README.md)")

    for work in sorted(section["works"], key=position):
        path = Path(work["path"])
        guide = read(path.parent / "README.md")
        target = f"]({path.name}/README.md)"
        if target not in guide:
            raise ValueError(f"Add a link to {path.name}/README.md in {path.parent}/README.md")
        headings = re.findall(r"^## (.+)$", guide.split(target)[0], re.M)
        topic = headings[-1] if headings and "<!-- topics -->" in guide else ""
        by_topic[topic].append(work)
    return by_topic


def listing(works, topic, lean):
    rows = []
    anchors = []
    for work in works:
        path = work["path"]
        name = work["title"]
        suffix = ""
        note = " · " + work["context"] if work.get("context") else ""
        if lean:
            # GitHub does not reliably expand details on inbound fragment links.
            anchors.append(f'<a name="{path.replace("/", "--")}"></a>')
            name = work.get("lean_title", name)
            suffix = "#lean"
            if work["lean"] > 1:
                note += f' · {work["lean"]} packages'
        rows.append(f'- [{name}](../{path}/README.md{suffix}){note}')
    if len(rows) == 1 and not topic:
        return [*anchors, "", *rows, ""]
    label = topic or ("Proofs by project" if lean else "Papers")
    return ["<details>", f"<summary>{''.join(anchors)}{label} ({len(rows)})</summary>",
            "", *rows, "", "</details>", ""]


def render(catalog):
    pages = {}
    guides = {Path("README.md"), Path("catalog/README.md")}
    projects = set()
    sections = catalog["disciplines"]
    index = ["[Research](../README.md) / [Lean proofs](formalization.md)", "",
             "# Research catalog", "", '<a name="featured-research"></a><a name="research-by-discipline"></a>',
             " · ".join(f'[{d["title"]}](#{fragment(d["title"])})' for d in sections.values()), "",
             "Each title opens the project with its papers, references and supporting materials.", ""]
    intro, tail = outside_block(LEAN, INVENTORY, required=True)
    formal = [intro, "", INVENTORY, ""]
    for slug, discipline in sections.items():
        if not re.fullmatch(SLUG, slug):
            raise ValueError(slug)
        guides.add(Path(slug) / "README.md")
        for page in (index, formal):
            page.extend(["## " + discipline["title"], ""])
        subject_position = subject_order(slug)

        def section_position(section):
            return min(map(subject_position, section["works"]), default=0)

        for section in sorted(discipline["sections"], key=section_position):
            for work in section["works"]:
                path = Path(work["path"])
                if not re.fullmatch(rf"{slug}/(?:{SLUG}/)*{SLUG}", str(path)) or path in projects:
                    raise ValueError(f"Invalid or duplicate path: {path}")
                projects.add(path)
                for url in work.get("links", {}).values():
                    if not re.fullmatch(r"https://[^()\s<>]+", url):
                        raise ValueError(f"Invalid public link for {path}: {url}")
                guide = path.parent / "README.md"
                guides.add(guide)
                name = re.search(r"^# (.+)$", read(guide), re.M)[1]
                text, work["lean"] = project(work, name)
                pages[path / "README.md"] = text
                # Some reproducibility bundles pin the project README as well as the paper.
                sums = path / "SHA256SUMS"
                if (ROOT / sums).is_file():
                    old = hashlib.sha256((ROOT / path / "README.md").read_bytes()).hexdigest()
                    new = hashlib.sha256(text.encode()).hexdigest()
                    updated = re.sub(rf"^{old}  README.md$", new + "  README.md", read(sums), flags=re.M)
                    if re.search(r"^\w+  README.md$", updated, re.M) and new + "  README.md" not in updated:
                        raise ValueError(f"Check the README digest in {sums}")
                    if updated != read(sums):
                        pages[sums] = updated
            topics = groups(section, subject_position)
            for page in (index, formal):
                if section.get("title"):
                    for alias in section.get("aliases", []):
                        page.append(f'<a name="{fragment(alias)}"></a>')
                    page.extend(["### " + section["title"], ""])
                for topic, works in topics.items():
                    subset = [w for w in works if page is index or w["lean"]]
                    if subset:
                        page.extend(listing(subset, topic, page is formal))
    pages[Path("catalog/index.md")] = "\n".join(index).rstrip() + "\n"
    pages[LEAN] = "\n".join([*formal, "<!-- /inventory -->"]) + tail
    for guide in guides:
        targets = check_links(guide, read(guide), pages)
        if guide.parts[0] in sections:
            for child in (ROOT / guide.parent).glob("*/README.md"):
                entry = child.relative_to(ROOT)
                if entry not in targets:
                    raise ValueError(f"Missing guide link to {entry}")
                if entry.parent not in projects and entry not in guides:
                    raise ValueError(f"Project missing from the catalog: {entry.parent}")
    for page, text in pages.items():
        if page.suffix != ".md":
            continue
        targets = check_links(page, text, pages)
        if page.parent in projects:
            for pdf in (ROOT / page.parent).glob("*.pdf"):
                if pdf.relative_to(ROOT) not in targets:
                    raise ValueError(f"Missing direct link to {pdf}")
    return pages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify the generated pages")
    mode.add_argument("--stage", action="store_true", help="generate and stage the index pages")
    args = parser.parse_args()

    catalog = json.loads(CATALOG.read_text(encoding="utf-8"))
    pages = render(catalog)
    stale = []
    for relative, expected in pages.items():
        path = ROOT / relative
        if path.is_file() and path.read_text(encoding="utf-8") == expected:
            continue
        if args.check:
            stale.append(str(relative))
        else:
            path.write_text(expected, encoding="utf-8")
    if stale:
        parser.exit(1, "Regenerate the research index: " + ", ".join(stale) + "\n")
    if args.stage:
        subprocess.run(["git", "add", "--", *map(str, pages)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
