#!/usr/bin/env bash
set -euo pipefail
for j in 1 2 3 0 4 5 6 7 8; do
 echo "==== mesh $j leak"
 RK_MESH=$j RK_LEAK=1 python3 -B zr_one.py 2
done | diff -u leak_one_pair.log -
for j in 1 2 3 0 4 5 6 7 8; do
 echo "==== mesh $j"
 RK_MESH=$j RK_LEAK=0 python3 -B zr_one.py 2 3 4
 RK_MESH=$j RK_LEAK=1 python3 -B zr_one.py 3 4
done | diff -u one_other.log -
for l in 0 1; do
 for j in 1 2 3 0 4 5 6 7 8; do
  echo "==== mesh $j leak $l"
  RK_MESH=$j RK_LEAK=$l python3 -B zr_two.py 2 3 4
 done
done | diff -u two.log -
for j in 1 2 3 0 4 5 6 7 8; do
 echo "==== mesh $j pure"
 RK_MESH=$j RK_LEAK=0 python3 -B zr_multi.py
done | diff -u multi.log -
