# math

Some AI-assisted results that I have been playing around with as a hobby. These are put here in case anyone finds them useful.

[Browse the publications catalogue](https://grantaj.github.io/math/).

## Adding a publication

- Keep the manuscript and its companion material under `papers/<slug>/`.
- Add an article to `index.html`, newest first, with a stable unique ID, title, manuscript date, subject, short description and links to the available materials.
- Link to the PDF using a relative path. Link to source, build instructions and verification records on GitHub. Describe the scope of verification accurately.

The catalogue is static HTML with no dependencies or build step. Search appears automatically when there are four or more publications.

## GitHub Pages

In **Settings → Pages**, select **Deploy from a branch**, then `main` and `/ (root)`. The `.nojekyll` file makes Pages serve the static catalogue and PDFs directly.
