<div align="center">

# errata

**Check what is already known to be wrong with your exact dependency version — *before* your coding agent starts guessing at a fix.**

[![CI](https://github.com/Boughzala-ayoub/errata/actions/workflows/ci.yml/badge.svg)](https://github.com/Boughzala-ayoub/errata/actions/workflows/ci.yml)
[![Python 3.11+](https://img.shields.io/badge/python-3.11%2B-3776ab?logo=python&logoColor=white)](https://www.python.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-0%20(stdlib%20only)-2ea44f)](#install)
[![Offline Self-Tests](https://img.shields.io/badge/selftest-417%20checks%20offline-58a6ff)](#verify-locally)
[![License: MIT](https://img.shields.io/badge/license-MIT-8b949e)](LICENSE)

<br>

<img src="assets/demo.gif" alt="errata lookup, known bugs, and breaking changes demo" width="880">

</div>

---

## Why errata?

When a build fails on `vite 6.4.3`, `electron 45.2.3`, or `clap 4.6.9`, coding agents burn 15 turns inventing hacky workarounds from stale training data — even when the bug is **already fixed in the next patch release** or has a **one-line maintainer workaround** on GitHub.

Give `errata` an error (or just a package name). It:

1. **Reads your lockfile** to pin the exact installed package version (npm, Python, Rust, Go).
2. **Scrubs your error locally** so paths, usernames, tokens, and internal hostnames never leave your machine.
3. **Searches the upstream GitHub repo's issues & discussions** and deterministically ranks matches against your exact version and OS.
4. **Pulls the actionable answer** — the maintainer's latest comment, top upvoted workaround, merged fix PR, and the first release that shipped it.

**One Python file (`errata.py`), Python 3.11+ standard library only, zero dependencies.**

---

## Install

Requires **Python 3.11+** (for `tomllib`). Nothing runs until invoked.

### Instant run (no install)

```bash
uvx --from git+https://github.com/Boughzala-ayoub/errata errata deps
```

### Global install (single command)

```bash
# uv (recommended)
uv tool install git+https://github.com/Boughzala-ayoub/errata

# pip / pipx
pip install git+https://github.com/Boughzala-ayoub/errata
```

<details>
<summary><b>Zero-pip / zero-uv install (macOS, Linux, Windows PowerShell)</b></summary>

**macOS / Linux** (downloads only `errata.py` to `~/.local/bin/errata`):
```bash
curl -fsSL https://raw.githubusercontent.com/Boughzala-ayoub/errata/main/install.sh | sh
```

**Windows (PowerShell)** (downloads only `errata.py` + `errata.cmd` shim):
```powershell
irm https://raw.githubusercontent.com/Boughzala-ayoub/errata/main/install.ps1 | iex
```

</details>

---

## Add as an MCP Server (1 command)

Let Claude Code, Codex, Cursor, or T3 Code check upstream errata automatically whenever a dependency errors out:

```bash
# Claude Code (if installed globally)
claude mcp add errata --scope user -- errata --mcp

# Claude Code (zero-install via uvx)
claude mcp add errata --scope user -- uvx --from git+https://github.com/Boughzala-ayoub/errata errata --mcp

# Codex
codex mcp add errata -- errata --mcp
```

<details>
<summary><b>Cursor / T3 Code JSON config</b></summary>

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

Or without global install:
```json
{
  "mcpServers": {
    "errata": {
      "command": "uvx",
      "args": ["--from", "git+https://github.com/Boughzala-ayoub/errata", "errata", "--mcp"]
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

`errata` was hardened specifically to sit safely between your private stack traces and public GitHub comments:

- **Local signature scrubber** — Full error logs never leave your machine. Stack frames, secret-like lines (tokens, keys, passwords, `Authorization` headers), local paths, usernames, emails, IPs, internal hostnames, UUIDs, and long hex/digit runs are stripped locally. Only a short error phrase (3–10 words) and up to 5 error codes (e.g. `ERR_REQUIRE_ESM`, `TS2307`) go into a query.
- **Dry-run audit (`--explain`)** — Prints every exact URL a command *would* request and fetches nothing:
  ```bash
  errata --explain lookup "ERR_REQUIRE_ESM in /Users/alice/secret-app/vite.config.ts" --package vite --repo vitejs/vite
  ```
- **Private packages fail closed** — Scopes in `.npmrc`, non-public lockfile registries, private Poetry/uv/Cargo sources, and `GOPRIVATE`/`GONOPROXY` modules are blocked locally with zero network requests.
- **Strict host allowlist** — Talks *only* to `api.github.com`, `registry.npmjs.org`, `pypi.org`, `crates.io`, and `proxy.golang.org` (redirects to other hosts are refused; auth headers are never forwarded off `api.github.com`).
- **Prompt-injection quarantine** — All untrusted GitHub text is wrapped in `«…»` under a fixed data-only warning, internal `«`/`»` are escaped so comments cannot break out, ANSI/control/zero-width/bidi characters are stripped, and URLs found inside issues are never fetched.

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

`errata` works without a token. With one, GitHub allows 30 searches/min (instead of 10), `errata` fetches timelines for every shown issue (not just the top 2), and it searches **GitHub Discussions** via GraphQL.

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
| Mentions exact installed version / `major.minor` | `+20` / `+10` |
| No version mention: filed within 90d after release / open before / closed before | `+8` / `+4` / `-15` |
| Mentions your OS / only other OSes | `+10` / `-6` |
| `+1` reactions / comments | up to `+12` / `+4` |
| Labels (`regression`, `bug` vs `question`, `wontfix`) | `-6` to `+6` |
| State (closed completed / open / closed not planned) | `+4` / `+2` / `-6` |
| Discussion answered / unanswered | `+4` / `+2` |
| Filed by repo owner, member, or collaborator | `+2` |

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

Runs **417 offline checks** in under 2 seconds with `socket.socket.connect` patched to raise — covering every lockfile parser, scrubber privacy invariants, deterministic scoring, prompt-injection containment, rate-limit & `304` cache behavior, private registry fail-closed guards, and a full subprocess MCP session.

## License

[MIT](LICENSE) © 2026 Ayoub Boughzala
