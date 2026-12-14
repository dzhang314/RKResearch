#!/bin/sh
set -eu
test "$#" = 1 || { echo "Usage: sh reproduce.sh REPO_CHECKOUT" >&2; exit 2; }
exec sh "$(dirname "$0")/../packet/reproduce.sh" "$1" 11
