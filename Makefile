export PATH := $(PATH):$(HOME)/.elan/bin
PY ?= python3

all: certifier/certify
	cd lean && lake build

certifier/certify: certifier/certify.cpp
	$(CXX) -O2 -std=c++20 -Wall -o $@ $<

pm_duals:
	scripts/build_pm_duals.sh

setup:
	$(PY) -m pip install -r requirements.txt
	cd lean && lake exe cache get

test: all
	$(PY) -m pytest -q tests

.PHONY: all pm_duals setup test
