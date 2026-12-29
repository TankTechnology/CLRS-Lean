#!/usr/bin/env bash
# Elaborate one file or build a CLRSLean module from the repository root.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$PATH:$HOME/.elan/bin:$HOME/.local/bin"

usage() {
  cat <<'USAGE'
Usage: scripts/check.sh <source-or-module|tests/file.lean>
       scripts/check.sh [--build|--old|--rehash|--reconfigure] [source-or-module]

Examples:
  scripts/check.sh src/CLRSLean/FourthEdition/Chapter_02.lean
  scripts/check.sh --build CLRSLean.FourthEdition.Chapter_02
  scripts/check.sh --old FourthEdition/Chapter_02
  scripts/check.sh tests/Chapter_02_Interface.lean

Build modes target CLRSLean when no module is given. --cold aliases --reconfigure.
USAGE
}

lake_cmd=(lake)
mode=lean
case "${1-}" in
  -h|--help) usage; exit 0 ;;
  --build) mode=build; shift ;;
  --old|--rehash|--reconfigure) mode=build; lake_cmd+=("$1"); shift ;;
  --cold) mode=build; lake_cmd+=(--reconfigure); shift ;;
esac
if [[ $# -gt 1 || ${1-} == -* || ( $mode == lean && $# -eq 0 ) ]]; then
  usage >&2
  exit 2
fi

target=${1-CLRSLean}
target=${target#"$PWD"/}
target=${target#./}
target=${target%.lean}
if [[ $target == tests/* ]]; then
  if [[ $mode != lean || $target == *..* ]]; then
    echo "Use scripts/check.sh tests/file.lean to elaborate a test." >&2
    exit 2
  fi
  file="$target.lean"
else
  # Lake module names include CLRSLean, while paths include the src directory.
  module=${target#src/}
  module=${module//\//.}
  if [[ $module != CLRSLean && $module != CLRSLean.* ]]; then
    module="CLRSLean.$module"
  fi
  file="src/${module//.//}.lean"
fi
if [[ ! -f $file ]]; then
  echo "Lean source not found: $file" >&2
  exit 2
fi

if [[ $mode == lean ]]; then
  lake_cmd+=(lean "$file")
else
  lake_cmd+=(build "$module")
fi
echo "→ ${lake_cmd[*]}"
exec "${lake_cmd[@]}"
