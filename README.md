<div align="center">

# errata

**Check what is already known to be wrong with your exact dependency version — *before* your coding agent starts guessing at a fix.**

[![CI](https://github.com/Boughzala-ayoub/errata/actions/workflows/ci.yml/badge.svg)](https://github.com/Boughzala-ayoub/errata/actions/workflows/ci.yml)
[![Python 3.11+](https://img.shields.io/badge/python-3.11%2B-3776ab?logo=python&logoColor=white)](https://www.python.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0%20(stdlib%20only)-2ea44f)](#install)
[![Offline Self-Tests](https://img.shields.io/badge/selftest-offline%20%26%20socket--blocked-58a6ff)](#verify-locally)
[![License: MIT](https://img.shields.io/badge/license-MIT-8b949e)](LICENSE)

<br>

<img src="assets/demo.gif" alt="errata known bugs, privacy-scrubbed lookup, and breaking changes demo" width="880">

</div>

---

## Why errata?

When a build breaks on a pinned dependency version, coding agents often guess workarounds from stale training data — even when the bug is **already fixed in a patch release** or has an **official maintainer answer** on GitHub.

Unlike a raw `gh search issues` call, `errata` reads your lockfile to pin the exact installed version, ignores other packages' versions pasted in dependency dumps, scrubs local paths and secrets before querying, blocks private registries, extracts fix PRs and release versions from issue timelines, and quarantines untrusted issue text against prompt injection:

1. **Reads your lockfile** to pin the exact installed version (npm, Python, Rust, Go).
2. **Scrubs your error locally** so paths, usernames, tokens, and internal hostnames never leave your machine.
3. **Searches the upstream GitHub repo's issues & discussions** and deterministically ranks hits against your exact version and OS.
4. **Extracts the actionable answer** — the maintainer's comment, upvoted workaround, merged fix PR, and the release that shipped it.

**One Python file (`errata.py`), Python 3.11+ standard library only, zero dependencies.**

---

## Install

Requires **Python 3.11+** (for `tomllib`).

### Try it immediately from any directory (no token needed, requires `uv` and `git`)

```bash
uvx --from git+https://github.com/Boughzala-ayoub/errata errata known npm:vite@7.0.0 --limit 2
```

### Global install (recommended for daily CLI and MCP use)

```bash
# uv (recommended)
uv tool install git+https://github.com/Boughzala-ayoub/errata

# pipx (recommended on Debian/Ubuntu/Homebrew Python)
pipx install git+https://github.com/Boughzala-ayoub/errata
```

> **Note:** Always install from this Git URL (`errata-cli` package metadata, installs the `errata` command). The short name `errata` on PyPI belongs to an unrelated package.

### Zero-`uv` / zero-`pipx` install (single script)

**macOS / Linux** (downloads only `errata.py` to `~/.local/bin/errata`):
```bash
curl -fsSL https://raw.githubusercontent.com/Boughzala-ayoub/errata/main/install.sh | sh
```

**Windows (PowerShell)** (downloads `errata.py` + `errata.cmd` shim):
```powershell
irm https://raw.githubusercontent.com/Boughzala-ayoub/errata/main/install.ps1 | iex
```

---

## Add as an MCP Server

After installing globally (`uv tool install`, `pipx install`, or `install.sh`), register `errata` with one command (avoid unpinned `uvx --from git+…` in MCP configs, which fetches from GitHub on every server startup):

```bash
# Claude Code (macOS / Linux, or Windows via uv tool / pipx)
claude mcp add errata --scope user -- errata --mcp

# Codex
codex mcp add errata -- errata --mcp
```

> **Windows (`install.ps1`) note:** Claude Code and Codex on Windows don't execute `.cmd` shims directly — use the `python "<path>\errata.py" --mcp` command printed at the end of `install.ps1`:
> ```powershell
> claude mcp add errata --scope user -- python "$env:LOCALAPPDATA\Programs\errata\errata.py" --mcp
> ```

<details>
<summary><b>Cursor / generic JSON MCP config</b></summary>

```json
{
  "mcpServers": {
    "errata": {
      "command": "errata",
      "args": ["--mcp"]
    }
  }
}
```

</details>

---

## Tools & Ecosystems

| MCP tool | CLI | What it answers |
|---|---|---|
| `installed_deps` | `errata deps` | Which packages and exact versions this project has installed. Reads files only, never touches the network. |
| `lookup_error` | `errata lookup "<error>"` | Has anyone hit this error with this package & version, and is there a maintainer workaround or fix release? |
| `package_errata` | `errata known <pkg>` | What is broken in your installed version (no error needed): version-matched bugs + most upvoted open issues since release. |
| `breaking_since` | `errata breaking <pkg>` | Every breaking change between your installed version and latest, extracted from GitHub Releases and `CHANGELOG.md`. |

Every answer stays compact (under 6,000 characters).

| Ecosystem | Lockfiles & manifests read |
|---|---|
| **npm** | `package.json`, `package-lock.json` (v1–v3), `pnpm-lock.yaml` (v5, v6, v9), `node_modules`, `.npmrc` |
| **Python** | `pyproject.toml`, `uv.lock`, `poetry.lock`, `requirements.txt` (with `-r` includes), `.venv` metadata |
| **Rust** | `Cargo.toml`, `Cargo.lock` (including renamed & git dependencies) |
| **Go** | `go.mod` (including `replace`, `// indirect`, and pseudo-versions) |

---

## Privacy & Prompt-Injection Defense

`errata` was hardened specifically to sit safely between private stack traces and public GitHub comments:

- **Local signature scrubber** — Full error logs never leave your machine. Stack frames, secret-like lines (tokens, keys, passwords, `Authorization` headers), local paths, usernames, emails, IPs, internal hostnames, UUIDs, and long hex/digit runs are stripped locally. Only a short error phrase (3–10 words) and up to 5 error codes (e.g. `ERR_REQUIRE_ESM`, `TS2307`) enter a search.
- **Dry-run audit (`--explain`)** — Prints every exact URL a command *would* request and fetches nothing:
  ```bash
  errata --explain lookup "ERR_REQUIRE_ESM in /Users/alice/secret-app/vite.config.ts" --package vite --repo vitejs/vite
  ```
- **Private packages fail closed** — Scopes in `.npmrc`, non-public lockfile registries, private Poetry/uv/Cargo sources, and `GOPRIVATE`/`GONOPROXY` modules are blocked locally with zero network requests.
- **Strict host allowlist** — Talks *only* to `api.github.com`, `registry.npmjs.org`, `pypi.org`, `crates.io`, and `proxy.golang.org` (redirects to other hosts are refused; auth headers are never sent off `api.github.com`).
- **Prompt-injection quarantine** — All untrusted GitHub text is wrapped in `«…»` under a fixed data-only header, internal `«`/`»` are escaped so comments cannot break out, ANSI/control/zero-width/bidi characters are stripped, and URLs found inside issues are never fetched.

---

## CLI Reference

```bash
errata deps [--path DIR] [--all]
errata lookup "<error text>" | -  [--package N] [--repo o/r] [--os X] [--limit N] [--path DIR]
errata known PACKAGE[@VERSION]    [--os X] [--limit N] [--path DIR]
errata breaking PACKAGE           [--from V] [--to V] [--path DIR]

# Global flags
--offline  --explain  --clear-cache  --json  --mcp  --selftest
```

`errata lookup -` reads error text from stdin. Packages not in your lockfile can carry an ecosystem prefix: `npm:`, `pypi:`, `crates:`, or `go:`.

---

## GitHub Token (Optional)

`errata` works without a token (`errata known npm:vite@7.0.0 --limit 2` runs unauthenticated). With a token, GitHub allows 30 searches/min (instead of 10), `errata` reads timelines for every shown issue (not just the top 2), and it searches **GitHub Discussions** via GraphQL.

Token lookup order: `GITHUB_TOKEN` → `GH_TOKEN` → `gh auth token` (if GitHub CLI is signed in). Never written to disk; set `ERRATA_AUTH=none` to disable auth completely.

---

<details>
<summary><b>Deterministic Ranking Model</b></summary>

Scores are whole numbers computed strictly from search-result fields, so identical inputs always produce identical ordering:

| Signal | Points |
|---|---:|
| Error phrase in title / body | `+40` / `+32` |
| Error code in title / body (when phrase absent) | `+26` / `+20` |
| Share of phrase words (fallback) | up to `+16` |
| Mentions exact installed version / `major.minor` (ignoring other packages in dependency lists) | `+20` / `+10` |
| No version mention: filed within 90d after release / open before / closed before | `+8` / `+4` / `-15` |
| Mentions your OS / only other OSes | `+10` / `-6` |
| `+1` reactions / comments | up to `+12` / `+4` |
| Labels (`regression`, `bug` vs `question`, `wontfix`) | `-6` to `+6` |
| State (closed completed / open / closed not planned) | `+4` / `+2` / `-6` |
| Discussion answered / unanswered | `+4` / `+2` |
| Filed by repo owner, member, or collaborator | `+2` |

Lookup results require both total score ≥ 20 and meaningful text relevance (phrase, error code, or ≥50% phrase words); otherwise results are explicitly marked `weak`.

</details>

<details>
<summary><b>SQLite Cache, ETag Revalidation & Offline Mode</b></summary>

Responses are cached in `~/.errata/cache.db` (override with `ERRATA_DB`):

| Data | Fresh for |
|---|---|
| Searches and release lists | 6 hours |
| Timeline of an open issue | 1 day |
| Timeline of a closed issue | 7 days |
| Registry metadata for a fixed version | 30 days |
| Not found / no GitHub repo | 1 day |
| Releases page exceeding 5 MB cap | 30 days |

Stale entries revalidate with `If-None-Match` (`304 Not Modified`), rate-limit buckets are tracked per API group, and `--offline` serves cached data with its exact age.

</details>

<details>
<summary><b>Honest Limits</b></summary>

- **GitHub only.** Packages hosted elsewhere stop cleanly with no GitHub repo found.
- **Large release lists.** Repos attaching dozens of binaries per release (such as `electron/electron`) hit the 5 MB REST cap on the first cold call before falling back to GraphQL; that verdict caches for 30 days so warm calls take <1 s.
- **Timeline depth.** Reads the first 100 events of an issue timeline; very long threads can hide later fixes.
- **Inferred fix releases.** When release notes don't name the PR/issue, the first release after merge is marked `"inferred from dates"`.
- **Changelogs.** Projects without release notes or `CHANGELOG.md` show `"no breaking notes"`.

</details>

---

## Verify Locally

```bash
errata --selftest
```

Runs the full offline test suite in under 2 seconds with `socket.socket.connect` patched to raise — covering every lockfile parser, scrubber privacy invariants, package-tied version matching, deterministic scoring, prompt-injection containment, rate-limit & `304` cache behavior, private registry fail-closed guards, and a full subprocess MCP session.

## License

[MIT](LICENSE) © 2026 Ayoub Boughzala
