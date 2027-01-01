set -e
lean -o Recheck.olean -i Recheck.ilean -c Recheck.c Recheck.lean
LEAN_PATH=. lean -c Main.c Main.lean
leanc -O3 -DNDEBUG -march=native -o recheck Recheck.c Main.c
g++ -std=c++20 -O3 -march=native -I../../reference/native hints.cpp -o hints
