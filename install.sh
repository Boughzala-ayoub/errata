#!/usr/bin/env sh
set -eu

REPO="Boughzala-ayoub/errata"
TOOL="errata"
URL="https://raw.githubusercontent.com/${REPO}/main/${TOOL}.py"
INSTALL_DIR="${INSTALL_DIR:-$HOME/.local/bin}"

if ! command -v python3 >/dev/null 2>&1; then
  echo "error: python3 (3.11+) is required." >&2
  echo "Install Python 3.11+ via Homebrew (brew install python@3.13), https://www.python.org/downloads/, or run via uv:" >&2
  echo "  uv tool install git+https://github.com/${REPO}" >&2
  exit 1
fi

if ! python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 11) else 1)'; then
  echo "error: Python 3.11 or newer is required (found $(python3 --version 2>&1))." >&2
  echo "On macOS, upgrade via Homebrew (brew install python@3.13) or install via uv:" >&2
  echo "  uv tool install git+https://github.com/${REPO}" >&2
  exit 1
fi

mkdir -p "$INSTALL_DIR"
TMP="${INSTALL_DIR}/.${TOOL}.tmp.$$"
trap 'rm -f "$TMP"' EXIT INT TERM

if command -v curl >/dev/null 2>&1; then
  curl -fsSL "$URL" -o "$TMP"
elif command -v wget >/dev/null 2>&1; then
  wget -qO "$TMP" "$URL"
else
  echo "error: curl or wget is required." >&2
  exit 1
fi

chmod 755 "$TMP"
mv "$TMP" "${INSTALL_DIR}/${TOOL}"
trap - EXIT INT TERM

echo "Installed ${TOOL} -> ${INSTALL_DIR}/${TOOL}"

case ":$PATH:" in
  *":${INSTALL_DIR}:"*) ;;
  *)
    echo ""
    echo "Add ${INSTALL_DIR} to your PATH:"
    echo "  export PATH=\"${INSTALL_DIR}:\$PATH\""
    ;;
esac

echo ""
echo "Try it now:"
echo "  ${TOOL} known npm:vite@5.4.2"
echo "  ${TOOL} deps"
echo ""
echo "Register as an MCP server:"
echo "  claude mcp add ${TOOL} --scope user -- ${INSTALL_DIR}/${TOOL} --mcp"
echo "  codex mcp add ${TOOL} -- ${INSTALL_DIR}/${TOOL} --mcp"
