#!/usr/bin/env bash
# cpu-id.sh: this machine's processor, as measurements compare it: the model name with the CPU family, model number and
# L3 size, which tell chips apart where the model name does not (Boat's VMs show every EPYC and Ryzen as "AMD EPYC").
set -euo pipefail
awk -F': *' '/^model name/ && n == "" {n = $2} /^cpu family/ && f == "" {f = $2} /^model[ \t]*:/ && m == "" {m = $2}
  END {printf "%s family %s model %s", n, f, m}' /proc/cpuinfo
lscpu | awk -F': *' '/^L3 cache/ {sub(/ \(.*/, "", $2); printf " L3 %s", $2}'
echo
