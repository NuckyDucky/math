# math

Some AI-assisted results that I have been playing around with as a hobby. These are put here in case anyone finds them useful.

[Browse the publications catalogue](https://grantaj.github.io/math/).

## Adding a publication

1. Add the PDF and companion materials under `papers/<slug>/`. The slug should be short, unique, lowercase and hyphen-separated.
2. Append one object to [`catalogue.json`](catalogue.json), keeping the existing records. The site sorts by manuscript date automatically (newest first).
3. Commit the paper and metadata together. Do not edit the page template or JavaScript.

A minimal record (replace the values with those of the new paper):

```json
{
  "slug": "example",
  "title": "Title of the paper",
  "date": "2026-12-03",
  "subject": "Information theory",
  "summary": "A short description of the result.",
  "pdf": "paper/main.pdf"
}
```

The PDF and any companion paths are relative to `papers/<slug>/`. The project link is generated automatically. Optional fields:

- `verification`: a short, accurate statement of the scope of verification.
- `links`: an array of objects such as `{"label": "TeX source", "path": "paper/main.tex"}` or `{"label": "Lean source", "path": "src", "type": "directory"}`. Omit unavailable materials. A link defaults to a file unless its type is `directory`.

Use a date in YYYY-MM-DD format. Keep existing slugs stable: each gives a permanent catalogue fragment, such as `#two-scale`. Reuse subject names where applicable. Search appears with four or more publications; a subject filter appears when the catalogue contains more than one subject.

The catalogue uses static HTML, JSON and a small browser script with no external dependencies or build step. To preview locally, run `python3 -m http.server 8000` from the repository root and open `http://localhost:8000/` (opening the HTML directly from disk may block the JSON request). Visitors without JavaScript can follow the link to the papers directory.

## GitHub Pages

In **Settings → Pages**, select **Deploy from a branch**, then `main` and `/ (root)`. The `.nojekyll` file makes Pages serve the static catalogue and PDFs directly.
