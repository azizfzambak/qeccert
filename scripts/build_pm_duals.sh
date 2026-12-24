#!/bin/bash
# Build certifier/pm_duals against PyMatching's own sources. Usage: scripts/build_pm_duals.sh [WORK_DIR]
# Fetches the source package of PyMatching 2.4.0 from PyPI and the Stim commit that it was built with. Nothing in them is changed.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mkdir -p "${1:-$root/build}" && cd "${1:-$root/build}" && pwd)
if [ ! -d "$work/pymatching" ]; then
    curl -sSfL -o "$work/pymatching.tar.gz" https://files.pythonhosted.org/packages/source/p/pymatching/pymatching-2.4.0.tar.gz
    echo "0c30dafa506b086f50d15530debd7b7b39228597d22c52d5ccd114bcbb0a2326  $work/pymatching.tar.gz" | sha256sum -c
    mkdir "$work/pymatching" && tar xzf "$work/pymatching.tar.gz" -C "$work/pymatching" --strip-components=1
fi
if [ ! -d "$work/stim" ]; then
    git clone -q https://github.com/quantumlib/Stim "$work/stim"
    git -C "$work/stim" checkout -q 1320ad7eac7de34d2e9c70daa44fbc6d84174450
fi
cd "$work/pymatching/src"
B=pymatching/sparse_blossom
g++ -O2 -std=c++20 -ffunction-sections -Wl,--gc-sections -I. -I"$work/stim/src" -o "$root/certifier/pm_duals" "$root/certifier/pm_duals.cpp" \
    $B/driver/mwpm_decoding.cc $B/flooder/{graph,detector_node,graph_fill_region,match,graph_flooder}.cc \
    $B/flooder_matcher_interop/{compressed_edge,region_edge,mwpm_event}.cc $B/matcher/{alternating_tree,mwpm}.cc \
    $B/tracker/flood_check_event.cc $B/search/{search_graph,search_detector_node,search_flooder}.cc
